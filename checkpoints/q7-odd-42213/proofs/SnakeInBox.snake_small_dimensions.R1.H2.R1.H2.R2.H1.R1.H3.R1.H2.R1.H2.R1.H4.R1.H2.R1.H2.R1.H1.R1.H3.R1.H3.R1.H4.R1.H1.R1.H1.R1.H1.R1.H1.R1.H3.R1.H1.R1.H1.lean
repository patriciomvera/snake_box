import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2730340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162451) (lf 57349) (lf 57349)) (lf 53330676293657) (lf 140200686117047) (lf 1585320401323032608)) (node (node (lf 92919001391241) (lf 100065222246416) (lf 92919001391241) (lf 92919001391241)) (lf 1035923583082487942) (lf 5436416071) (lf 140203773452463)) (node (node (lf 10268876933) (lf 105565196386356) (lf 10268876933) (lf 10268876933)) (lf 35737416572945) (lf 123709085573321) (lf 141304224522429)) (node (lf 102814874558611) (lf 1548349) (lf 68725987057693) (lf 3490073))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (lf 106113677893777) (lf 1441187619047702576) (lf 13134568224772871192612)) (node (node (lf 96217938927759) (lf 109961363914776) (lf 96217938927759) (lf 96217938927759)) (lf 96768366002312) (lf 14631420108) (lf 2056403)) (node (node (lf 47830836371463) (lf 139650191573046) (lf 47830836371463) (lf 47830836371463)) (lf 3959873587) (lf 1728659) (lf 9445881521099734106334)) (node (lf 121506572230797) (lf 68723570745373) (lf 16980353229) (lf 3244331))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (lf 55528894275589) (lf 1153027620231053472) (lf 1108016365720846534)) (node (node (lf 1204243) (lf 123155772080156) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 15906480269) (lf 2039929)) (node (node (lf 100615985488007) (lf 138551887888456) (lf 100615985488007) (lf 100615985488007)) (lf 103366241173668) (lf 1540282755446358086) (lf 1157564759124410592)) (node (lf 86441664369572614550765582) (lf 103915996946589) (lf 69825364451359) (lf 3506487))) (node (node (node (lf 40133852274697) (lf 3391869) (lf 40133852274697) (lf 40133852274697)) (lf 30239724216359) (lf 56630687948871) (lf 1941613)) (node (node (lf 15944596496389) (lf 1294366) (lf 15944596496389) (lf 15944596496389)) (lf 91277957943850287122137102) (lf 14966972615) (lf 17114816731)) (node (node (lf 88520954929289) (lf 1867876) (lf 88520954929289) (lf 88520954929289)) (lf 1107986125593821334) (lf 104576584825608357357961242) (lf 3514795)) (node (lf 35736342749213) (lf 69823350956063) (lf 122610245099679) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (lf 88521357631633) (lf 105015911309471) (lf 1153045214564942032)) (node (node (lf 7379454313395251101828) (lf 123154966773776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26940786663461) (lf 114912455614661) (lf 139654017433774)) (node (node (lf 12147990677) (lf 1474612) (lf 12147990677) (lf 12147990677)) (lf 106114751783057) (lf 114912724066449) (lf 1153060609606779068)) (node (lf 837756402579759250) (lf 33539064504349) (lf 15101305051) (lf 3359007))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (lf 123705863905425) (lf 106115691421873) (lf 129757741858980)) (node (node (lf 113810124955783) (lf 126454038577176) (lf 113810124955783) (lf 113810124955783)) (lf 1433773) (lf 6241755205) (lf 1728691)) (node (node (lf 87421443301523) (lf 125357211287616) (lf 87421443301523) (lf 87421443301523)) (lf 12148170899) (lf 14832787605) (lf 9445881518900173848766)) (node (lf 103914386137229) (lf 106115557187765) (lf 9298167940976811278492) (lf 3457327))) (node (node (node (lf 11208417415) (lf 3391859) (lf 11208417415) (lf 11208417415)) (lf 125905692598437) (lf 125907840344261) (lf 1108016365720617126)) (node (node (lf 10403094675) (lf 136349911810076) (lf 10403094675) (lf 10403094675)) (lf 12684992653) (lf 6376005711) (lf 17181909238)) (node (node (lf 6715326495144419672198) (lf 126458199326806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366241058964) (lf 122609976533143) (lf 1157563659344150720)) (node (lf 105014032031895) (lf 7084401006900703232156) (lf 105784551419033653416149022) (lf 3277117))) (node (node (node (lf 84122371432583) (lf 3539325) (lf 84122371432583) (lf 84122371432583)) (lf 56628540137479) (lf 127007486189767) (lf 1639370194458083372)) (node (node (lf 10182728842672787832836) (lf 98967321215016) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16040468655) (lf 14966972559) (lf 2072701)) (node (node (lf 87971199107220) (lf 1884262) (lf 87971199107220) (lf 87971199107220)) (lf 4228358203) (lf 14832853147) (lf 3211529)) (node (lf 53328528793625) (lf 34638307647519) (lf 140202699579551) (lf 3342663)))) (node (node (node (node (lf 1409359877) (lf 3539287) (lf 1409359877) (lf 1409359877)) (lf 106113677910169) (lf 140200551833775) (lf 1153045214564843680)) (node (node (lf 112711552966797) (lf 136349106503696) (lf 112711552966797) (lf 112711552966797)) (lf 3288670217) (lf 110514207752328) (lf 811091)) (node (node (lf 30238247673875) (lf 109963377180726) (lf 30238247673875) (lf 30238247673875)) (lf 106114751733905) (lf 941365585509941392) (lf 69827243532351)) (node (lf 1286173) (lf 35738221977629) (lf 14832853149) (lf 3195173))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (lf 8264866511433774596240) (lf 141300197744817) (lf 1892455)) (node (node (lf 114910844559501) (lf 139648178307096) (lf 114910844559501) (lf 114910844559501)) (lf 3288703013) (lf 14832771277) (lf 16712130775)) (node (node (lf 100615985504407) (lf 138551351017536) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 14765670548) (lf 141304359002305)) (node (lf 8117414157133615939724) (lf 139100906021045) (lf 53332690001999) (lf 3391797))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (lf 99517413499013) (lf 15369609413) (lf 6913040425)) (node (node (lf 12013723795) (lf 98966650126366) (lf 12013723795) (lf 12013723795)) (lf 3288719399) (lf 5302181903) (lf 8523849851)) (node (node (lf 1253401) (lf 139652339056726) (lf 1253401) (lf 1253401)) (lf 1396146124410372118) (lf 1108007568553951382) (lf 3227907)) (node (lf 8191075032088930599054) (lf 35738356244535) (lf 123710025195679) (lf 3309887))) (node (node (node (lf 110511187370119) (lf 3441023) (lf 110511187370119) (lf 110511187370119)) (lf 127005338443943) (lf 127007083520135) (lf 130307430383788)) (node (node (lf 10268876947) (lf 117659019165736) (lf 10268876947) (lf 10268876947)) (lf 12819226767) (lf 53331750412361) (lf 1711436586065690684)) (node (node (lf 32437673631771) (lf 2031736) (lf 32437673631771) (lf 32437673631771)) (lf 12819341499) (lf 16846119067) (lf 3178773)) (node (lf 18143888220177) (lf 96111964126363120197550110) (lf 9371954918371161129118) (lf 3244363)))) (node (node (node (node (lf 4630683653) (lf 3293533) (lf 4630683653) (lf 4630683653)) (lf 123708011454623) (lf 9371810785588751483038) (lf 15504023779)) (node (node (lf 43432789811215) (lf 86871619387416) (lf 43432789811215) (lf 43432789811215)) (lf 792726454291169416) (lf 181425459019852) (lf 2023651)) (node (node (lf 30238247673863) (lf 126456051843126) (lf 30238247673863) (lf 30238247673863)) (lf 1466419) (lf 5839151123) (lf 1720444884026638398)) (node (lf 88521223397525) (lf 68723839311901) (lf 15101304989) (lf 3227943))) (node (node (node (lf 1543626759) (lf 3244397) (lf 1543626759) (lf 1543626759)) (lf 29140078370853) (lf 869299194305052832) (lf 56631493189671)) (node (node (lf 7674638247921714299016) (lf 100066027552796) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7315234853) (lf 15906480325) (lf 17114783927)) (node (node (lf 118209782161559) (lf 125357748158536) (lf 118209782161559) (lf 118209782161559)) (lf 1387137825643986964) (lf 1761367) (lf 141304224751841)) (node (lf 34636831121435) (lf 139101174472885) (lf 53332689936415) (lf 3359031))) (node (node (node (lf 13745036271621) (lf 3539321) (lf 13745036271621) (lf 13745036271621)) (lf 1026915284316102788) (lf 1630279) (lf 8121000009)) (node (node (lf 1220629) (lf 117658348077086) (lf 1220629) (lf 1220629)) (lf 3154436111) (lf 14027448519) (lf 8523833403)) (node (node (lf 1261021641035644936) (lf 136354475212896) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 135802505322663) (lf 1794139) (lf 3326211)) (node (lf 8191210140077751713934) (lf 35738356211743) (lf 140202833862863) (lf 3408193))) (node (node (node (lf 110510650499205) (lf 85771570872336) (lf 110510650499205) (lf 110510650499205)) (lf 100617059360903) (lf 963883583378350214) (lf 69826438291503)) (node (node (lf 86321931657349) (lf 1376296) (lf 86321931657349) (lf 86321931657349)) (lf 1450033) (lf 53331750395921) (lf 141304224768221)) (node (node (lf 10404369013426501156891) (lf 139654620758136) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 16845889723) (lf 53332555816989) (lf 3211543)) (node (lf 53328528777233) (lf 106115691405471) (lf 1585320401457348688) (lf 3359055))))) (node (node (node (node (node (lf 155655) (lf 3277139) (lf 155655) (lf 155655)) (lf 53330676293649) (lf 106115691307167) (lf 123710025212065)) (node (node (lf 110511187435657) (lf 105562780467216) (lf 110511187435657) (lf 110511187435657)) (lf 1035927981128999046) (lf 44535120453641) (lf 131407143362735)) (node (node (lf 12147957909) (lf 109963242962996) (lf 12147957909) (lf 12147957909)) (lf 11215841098488869093392) (lf 114912858284177) (lf 139104127525053)) (node (lf 120407060603027) (lf 35738222026805) (lf 68725718491165) (lf 3522841))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (lf 123705863938193) (lf 1441187619047702560) (lf 130307497681061)) (node (node (lf 113810124972175) (lf 117657945423896) (lf 113810124972175) (lf 113810124972175)) (lf 96768365985928) (lf 1679437) (lf 2056371)) (node (node (lf 47832447049751) (lf 109964048269376) (lf 47832447049751) (lf 47832447049751)) (lf 3691405331) (lf 14698602707) (lf 9445881521099734106302)) (node (lf 121508719730843) (lf 95507501207548606221221916) (lf 14832738461) (lf 3260715))) (node (node (node (lf 13355786375) (lf 3342703) (lf 13355786375) (lf 13355786375)) (lf 10773348923201055662084) (lf 1153027620096835744) (lf 1108016365720846502)) (node (node (lf 1543675923) (lf 125354795368476) (lf 1543675923) (lf 1543675923)) (lf 12684992677) (lf 8707854109071898083468) (lf 3080313)) (node (node (lf 118208171532423) (lf 139651399532616) (lf 118208171532423) (lf 118208171532423)) (lf 103366241173652) (lf 1540282755446358038) (lf 1157564759124410560)) (node (lf 88521357615255) (lf 139100905971885) (lf 69825364418639) (lf 3522871))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 40134926016521) (lf 40134926016521)) (lf 30239321546759) (lf 56630687883271) (lf 68726792429645)) (node (node (lf 29139004497941) (lf 136350046027806) (lf 29139004497941) (lf 29139004497941)) (lf 11879702695) (lf 16040714439) (lf 17114816699)) (node (node (lf 88520954912905) (lf 136354743648356) (lf 88520954912905) (lf 88520954912905)) (lf 1107989974220062870) (lf 14967087323) (lf 3547567)) (node (lf 53328528793629) (lf 34638576148511) (lf 140202699612319) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (lf 106113677910173) (lf 140200551866551) (lf 1013431976714698912)) (node (node (lf 86321394720901) (lf 125353990062096) (lf 86321394720901) (lf 86321394720901)) (lf 22542605918217) (lf 114362699792580) (lf 1007715)) (node (node (lf 12147925125) (lf 136351522422836) (lf 12147925125) (lf 12147925125)) (lf 106114751766697) (lf 123709085556881) (lf 1139548160517701820)) (node (lf 981886983952629915) (lf 68723570860085) (lf 139103322218715) (lf 3522847))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (lf 123708011454617) (lf 106115691421857) (lf 125909249589412)) (node (node (lf 113811198828687) (lf 1245208) (lf 113811198828687) (lf 113811198828687)) (lf 1532077) (lf 7315497029) (lf 1126035161941164210)) (node (node (lf 100615582834835) (lf 126456722931776) (lf 100615582834835) (lf 100615582834835)) (lf 12550856883) (lf 14161584277) (lf 9408965512754617893054)) (node (lf 6936696433977169445004) (lf 106115557187741) (lf 1826911) (lf 3178801))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (lf 99517145063557) (lf 15369576645) (lf 9076870067985174806694)) (node (node (lf 12013707411) (lf 138548935098396) (lf 12013707411) (lf 12013707411)) (lf 15906349229) (lf 7449747535) (lf 2040054)) (node (node (lf 7895918115861830975622) (lf 1753174) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499191) (lf 135804653068439) (lf 3162371)) (node (lf 122606218076311) (lf 9298023808194401697964) (lf 105785658228184424664121374) (lf 3211583))) (node (node (node (lf 92918464454791) (lf 3359103) (lf 92918464454791) (lf 92918464454791)) (lf 10847144907794660253702) (lf 113812943986823) (lf 139104127590605)) (node (node (lf 10182836931262867980292) (lf 100066832859176) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12819226791) (lf 16040714383) (lf 68727732019293)) (node (node (lf 84122707067016) (lf 136354877866086) (lf 84122707067016) (lf 84122707067016)) (lf 4094124083) (lf 14967070931) (lf 3326223)) (node (lf 35736342749201) (lf 69823216672815) (lf 140202699514015) (lf 3490121)))) (node (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (lf 123705863954585) (lf 140200551833759) (lf 1153045214430625952)) (node (node (lf 918828891648401540) (lf 138548129792016) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318121824421) (lf 114362699792520) (lf 679987)) (node (node (lf 47830433718291) (lf 117659958689846) (lf 47830433718291) (lf 47830433718291)) (lf 864788446912544936) (lf 1008921229322190992) (lf 1720444884832075870)) (node (lf 33537319477275) (lf 68723839311925) (lf 139103053766813) (lf 3227941))) (node (node (node (lf 1543577607) (lf 3359079) (lf 1543577607) (lf 1543577607)) (lf 8265006124671624773776) (lf 106115557105825) (lf 7449927751)) (node (node (lf 114910844690577) (lf 86871887822876) (lf 114910844690577) (lf 114910844690577)) (lf 4094042157) (lf 15906513101) (lf 16712130743)) (node (node (lf 118208171548823) (lf 139650862661696) (lf 118208171548823) (lf 118208171548823)) (lf 33538661720085) (lf 14094467220) (lf 141304358969569)) (node (lf 8117414155484147122316) (lf 139100906021021) (lf 69825498701911) (lf 3424565))) (node (node (node (lf 13745036271623) (lf 3449251) (lf 13745036271623) (lf 13745036271623)) (lf 125906229502117) (lf 13758931077) (lf 8121016393)) (node (node (lf 14161207443) (lf 100066161770526) (lf 14161207443) (lf 14161207443)) (lf 4228259887) (lf 7449862223) (lf 8389615707)) (node (node (lf 18143619768341) (lf 125359358771296) (lf 18143619768341) (lf 18143619768341)) (lf 1396149973036613654) (lf 1108003719927611542) (lf 3252619)) (node (lf 8191210140627843104918) (lf 35738356244511) (lf 123710025162959) (lf 3326271))) (node (node (node (lf 110512261111943) (lf 3506559) (lf 110512261111943) (lf 110512261111943)) (lf 100616656707719) (lf 127008023109831) (lf 138554371571884)) (node (node (lf 99516339626131) (lf 123156577386536) (lf 99516339626131) (lf 99516339626131)) (lf 16040583343) (lf 53331750412305) (lf 1711436586065559612)) (node (node (lf 50029859676187) (lf 2064508) (lf 50029859676187) (lf 50029859676187)) (lf 12685107355) (lf 9224371956933029675162) (lf 3227925)) (node (lf 35736342732825) (lf 96114251527134608856825886) (lf 9371950412022486253726) (lf 3260747)))) (node (node (node (node (lf 4630814725) (lf 3342685) (lf 4630814725) (lf 4630814725)) (lf 88521223381137) (lf 1581121) (lf 15436906723)) (node (node (lf 9961593105864873598982) (lf 92369177608216) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 96768366002340) (lf 1695949) (lf 2023635)) (node (node (lf 47830433718279) (lf 1490998) (lf 47830433718279) (lf 47830433718279)) (lf 3691421747) (lf 1522266157846519826) (lf 141304358887615)) (node (lf 86322065875085) (lf 33538661785629) (lf 139103322218701) (lf 3309863))) (node (node (node (lf 2617434119) (lf 3342701) (lf 2617434119) (lf 2617434119)) (lf 29139809902597) (lf 1153027620231151792) (lf 61029808136231)) (node (node (lf 7674638256168252850316) (lf 105563585773596) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315365933) (lf 13758931085) (lf 16577781975)) (node (node (lf 100615985488019) (lf 126457259802696) (lf 100615985488019) (lf 100615985488019)) (lf 11363464594523139899412) (lf 52232641470487) (lf 141304224751809)) (node (lf 52231030448159) (lf 106115557073053) (lf 69825498701855) (lf 3408183))) (node (node (node (lf 22541666164741) (lf 3187075) (lf 22541666164741) (lf 22541666164741)) (lf 1026919682362613892) (lf 47834058006599) (lf 8120999977)) (node (node (lf 15944596496403) (lf 123155906297886) (lf 15944596496403) (lf 15944596496403)) (lf 7449468967) (lf 14966989007) (lf 17114833147)) (node (node (lf 1261025489527685128) (lf 138553498501216) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 855784546461073558) (lf 6376104027) (lf 3350935)) (node (lf 1318945) (lf 69823350956087) (lf 123710025097375) (lf 3440961))) (node (node (node (lf 92919001325701) (lf 86871082516496) (lf 92919001325701) (lf 92919001325701)) (lf 127005875364007) (lf 1035941177416278150) (lf 1648378493358686254)) (node (node (lf 99516339658901) (lf 136350717116456) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622121) (lf 53331750363153) (lf 139105067180221)) (node (node (lf 87421711769747) (lf 139654889193596) (lf 87421711769747) (lf 87421711769747)) (lf 12550824091) (lf 68725718605853) (lf 3375385)) (node (lf 53330676293661) (lf 140200686117051) (lf 1585320401457348640) (lf 3178833))))) (node (node (node (node (node (lf 141838207991812) (lf 3293523) (lf 141838207991812) (lf 141838207991812)) (lf 87046201075363972919820304) (lf 140200686117039) (lf 141302345474257)) (node (node (lf 110512261177481) (lf 109960827043856) (lf 110512261177481) (lf 110512261177481)) (lf 1035927981531652230) (lf 4899528713) (lf 140203773255855)) (node (node (lf 99516339626117) (lf 123157382692916) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783081) (lf 123709085573265) (lf 1153060609606910172)) (node (lf 120407194820755) (lf 35738222026781) (lf 12839366271999406604316) (lf 3195163))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (lf 123708011454621) (lf 1441187619047604256) (lf 130307497435301)) (node (node (lf 113811198713999) (lf 123155503644696) (lf 113811198713999) (lf 113811198713999)) (lf 483373) (lf 6241787981) (lf 1859795)) (node (node (lf 47832446984199) (lf 117660629778496) (lf 47832446984199) (lf 47832446984199)) (lf 12282405043) (lf 14430134419) (lf 9445881521099733975230)) (node (lf 103914654638229) (lf 95509714830349899919622172) (lf 16980353181) (lf 3309867))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (lf 99517413531813) (lf 1459208065542299652) (lf 1071983720075411622)) (node (node (lf 82814444134824463330082835) (lf 126454307012636) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11611185293) (lf 1695823) (lf 17181909238)) (node (node (lf 118209782210711) (lf 123159664394326) (lf 118209782210711) (lf 118209782210711)) (lf 99517749035156) (lf 1540278906820018198) (lf 1157564759124213952)) (node (lf 122606352326807) (lf 139100905971869) (lf 69825364418591) (lf 3391803))) (node (node (node (lf 40134926082057) (lf 3441021) (lf 40134926082057) (lf 40134926082057)) (lf 56628540153895) (lf 12027736546106405347334) (lf 68726792429613)) (node (node (lf 29138736029701) (lf 138549069316126) (lf 29138736029701) (lf 29138736029701)) (lf 12819243183) (lf 13893165199) (lf 16846119099)) (node (node (lf 720660063086346376) (lf 138553766936676) (lf 720660063086346376) (lf 720660063086346376)) (lf 9076653868811560468630) (lf 14832853203) (lf 3383707)) (node (lf 18144022437905) (lf 69823216705591) (lf 140202699579599) (lf 3227975)))) (node (node (node (node (lf 9798992004) (lf 3424599) (lf 9798992004) (lf 9798992004)) (lf 123705863954589) (lf 140200551866527) (lf 1153045214564941984)) (node (node (lf 95118293082253) (lf 126453501706256) (lf 95118293082253) (lf 95118293082253)) (lf 26940786663433) (lf 936859236700815496) (lf 1007699)) (node (node (lf 6641530511650192507012) (lf 139650057355316) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 97318390276241) (lf 123709085524113) (lf 1153060608667254972)) (node (lf 981886983818403986) (lf 68723570860061) (lf 123709890977949) (lf 3293473))) (node (node (node (lf 13221798021) (lf 3228003) (lf 13221798021) (lf 13221798021)) (lf 123708011454609) (lf 141300197744829) (lf 1062975421309026468)) (node (node (lf 927837190414786694) (lf 136349643374616) (lf 927837190414786694) (lf 927837190414786694)) (lf 1532079) (lf 7315628109) (lf 17114800375)) (node (node (lf 118207768879251) (lf 1572928) (lf 118207768879251) (lf 118207768879251)) (lf 12282388627) (lf 14832672917) (lf 141304359002361)) (node (lf 8117288054694580748428) (lf 139101174472891) (lf 53332690034775) (lf 3211569))) (node (node (node (lf 13356032135) (lf 3375481) (lf 13356032135) (lf 13356032135)) (lf 125906229469349) (lf 13490495621) (lf 8121016421)) (node (node (lf 14161191059) (lf 139648446742556) (lf 14161191059) (lf 14161191059)) (lf 15906218125) (lf 6375989319) (lf 2097401)) (node (node (lf 7896026202252887867526) (lf 136353804124246) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1396149973036711974) (lf 1108007568553951430) (lf 3187075)) (node (lf 122608365592731) (lf 9298023808194401632412) (lf 123710025195735) (lf 3244351))) (node (node (node (lf 110510650499207) (lf 3383707) (lf 110510650499207) (lf 110510650499207)) (lf 100617059377319) (lf 127008023060679) (lf 139104127590573)) (node (node (lf 86321931657363) (lf 105564391079976) (lf 86321931657363) (lf 86321931657363)) (lf 11745419407) (lf 8781650092566125265038) (lf 68726792364093)) (node (node (lf 87971199107208) (lf 138553901154406) (lf 87971199107208) (lf 87971199107208)) (lf 8254890043) (lf 16846151899) (lf 3522833)) (node (lf 53328528793617) (lf 69823216672799) (lf 9371954918371161194702) (lf 3162443)))) (node (node (node (node (lf 1409392645) (lf 3178845) (lf 1409392645) (lf 1409392645)) (lf 106113677910161) (lf 140200551768223) (lf 6913040483)) (node (node (lf 918828892453707908) (lf 139647641436176) (lf 918828892453707908) (lf 918828892453707908)) (lf 92919941079177) (lf 114362699776136) (lf 1666398938913718322)) (node (node (lf 30238650343447) (lf 123157516910646) (lf 30238650343447) (lf 30238650343447)) (lf 797232803100295312) (lf 1728595) (lf 1720444884832075838)) (node (lf 51129237069845) (lf 35738221912093) (lf 15101305037) (lf 3309861))) (node (node (node (lf 2617319431) (lf 3457383) (lf 2617319431) (lf 2617319431)) (lf 8265006124671490523280) (lf 141300197728433) (lf 7449927719)) (node (node (lf 6493974569610265067656) (lf 92369446043676) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315267629) (lf 14027432077) (lf 17114783975)) (node (node (lf 100615582834823) (lf 117661166649416) (lf 100615582834823) (lf 100615582834823)) (lf 1387141674136125476) (lf 120960373522580) (lf 141304358969537)) (node (lf 8117414157133615890572) (lf 106115557138605) (lf 53332690001951) (lf 3506485))) (node (node (node (lf 22541666164743) (lf 3473785) (lf 22541666164743) (lf 22541666164743)) (lf 125906229436549) (lf 15369543813) (lf 8121016361)) (node (node (lf 12013756563) (lf 105563719991326) (lf 12013756563) (lf 12013756563)) (lf 7449485359) (lf 7449731087) (lf 8389615675)) (node (node (lf 10330320810210796666888) (lf 126458870415456) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11437260579116744491030) (lf 1108007568553853078) (lf 3260675)) (node (lf 8191210140627843104910) (lf 69823350956091) (lf 140202833862871) (lf 3350935))) (node (node (node (lf 84122371432581) (lf 3539327) (lf 84122371432581) (lf 84122371432581)) (lf 127005875314855) (lf 118211393151111) (lf 1957999)) (node (node (lf 10537312403) (lf 125355600674856) (lf 10537312403) (lf 10537312403)) (lf 16040452239) (lf 53331750395977) (lf 1711436585126035516)) (node (node (lf 10404224882845128286226) (lf 2080894) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16845873339) (lf 1810525) (lf 3277077)) (node (lf 53328528777241) (lf 96114251522628260181950494) (lf 1843297) (lf 3293515)))) (node (node (node (node (lf 9463472261) (lf 3211615) (lf 9463472261) (lf 9463472261)) (lf 106113677893785) (lf 35738356260897) (lf 1876069)) (node (node (lf 87420906365063) (lf 100065759117336) (lf 87420906365063) (lf 87420906365063)) (lf 792726454291169416) (lf 1794253) (lf 2023603)) (node (node (lf 47832447000599) (lf 136351656640566) (lf 47832447000599) (lf 47832447000599)) (lf 3959857203) (lf 1761491) (lf 141304358756543)) (node (lf 103914386186389) (lf 68723570810925) (lf 123709890863261) (lf 3162411))) (node (node (node (lf 4765048839) (lf 3211631) (lf 4765048839) (lf 4765048839)) (lf 55528894308389) (lf 1153027620231151776) (lf 13208364209366475784230)) (node (node (lf 7674638256168252850312) (lf 109961632350236) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686309) (lf 15906611405) (lf 16577781943)) (node (node (lf 118208171532435) (lf 1638472) (lf 118208171532435) (lf 118208171532435)) (lf 1387141674136010772) (lf 47834326425623) (lf 141304224555201)) (node (lf 86441664369572614550798358) (lf 139101174472877) (lf 69825364451415) (lf 3424567))) (node (node (node (lf 40133852209157) (lf 3219847) (lf 40133852209157) (lf 40133852209157)) (lf 1026919682631049348) (lf 56630687899719) (lf 6778593321)) (node (node (lf 29138736029715) (lf 125354929586206) (lf 29138736029715) (lf 29138736029715)) (lf 4228243471) (lf 16040730831) (lf 16980599003)) (node (node (lf 1261025489527668744) (lf 139653010145376) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1107989974220161190) (lf 6376087635) (lf 3416479)) (node (lf 18144022470681) (lf 35738356146207) (lf 140202833862815) (lf 3506497))) (node (node (node (lf 110511187370117) (lf 92368640737296) (lf 110511187370117) (lf 110511187370117)) (lf 127005875298439) (lf 1035945575865442438) (lf 1648386740299874350)) (node (node (lf 10537345173) (lf 139649252048936) (lf 10537345173) (lf 10537345173)) (lf 35737416605737) (lf 101553310987325458780586000) (lf 141304224653533)) (node (lf 102815008792731) (lf 16845856923) (lf 68725987057741) (lf 3408153)) (node (lf 35736342700049) (lf 106115691372719) (lf 12986944728738600452128) (lf 3211601))))) (node (node (node (node (node (lf 1106053) (lf 3342675) (lf 1106053) (lf 1106053)) (lf 88521357631641) (lf 140200686117023) (lf 123709890896033)) (node (node (lf 110512261243017) (lf 117657408552976) (lf 110512261243017) (lf 110512261243017)) (lf 1384489) (lf 12101424440460528091144) (lf 131407076245678)) (node (node (lf 10537312389) (lf 126455917625396) (lf 10537312389) (lf 10537312389)) (lf 97318524493969) (lf 123709085556937) (lf 1153060609606910140)) (node (lf 120409073901723) (lf 68723839311931) (lf 12839492372788972978204) (lf 3293467))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (lf 106113677861009) (lf 1441187618913386528) (lf 129757741859012)) (node (node (lf 96217938911367) (lf 125354526933016) (lf 96217938911367) (lf 96217938911367)) (lf 163831125229612) (lf 7315529805) (lf 1859763)) (node (node (lf 84022336846697872777953286) (lf 123158187999296) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12550840499) (lf 14698569875) (lf 9445881521099197104318)) (node (lf 121508719763613) (lf 95509714816837451367415836) (lf 139103053652125) (lf 3326251))) (node (node (node (lf 11208351879) (lf 3359091) (lf 11208351879) (lf 11208351879)) (lf 95119098552453) (lf 13758963909) (lf 1108012517094375590)) (node (node (lf 10134659219) (lf 1277980) (lf 10134659219) (lf 10134659219)) (lf 15906218149) (lf 5436465223) (lf 17181909238)) (node (node (lf 118209782145159) (lf 125358687682646) (lf 118209782145159) (lf 118209782145159)) (lf 846776247694688404) (lf 1540282755446259734) (lf 1157564758855778496)) (node (lf 87421577519247) (lf 139100905906333) (lf 69825364353055) (lf 3178813))) (node (node (node (lf 79791760605864921497911300) (lf 3506557) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 56628540203047) (lf 118211393167559) (lf 68726792233005)) (node (node (lf 29139004465157) (lf 139648580960286) (lf 29139004465157) (lf 29139004465157)) (lf 11879702671) (lf 16040845519) (lf 1144052860663316666)) (node (node (lf 720660063086346376) (lf 139653278580836) (lf 720660063086346376) (lf 720660063086346376)) (lf 1531963) (lf 16846135515) (lf 3178761)) (node (lf 35736342749209) (lf 69823216705567) (lf 122609976598687) (lf 3293511)))) (node (node (node (node (lf 1089541) (lf 3490135) (lf 1089541) (lf 1089541)) (lf 88521357598865) (lf 105015642808479) (lf 9445746397716005126304)) (node (node (lf 112710479126669) (lf 1179664) (lf 112710479126669) (lf 112710479126669)) (lf 26940786647049) (lf 936859236700815496) (lf 1007667)) (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (lf 106114751766673) (lf 1008921229322191048) (lf 2089087)) (node (lf 981886983952621714) (lf 35738221977645) (lf 16980353243) (lf 3178789))) (node (node (node (lf 7231862348606289805445) (lf 3342691) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7084274890716363292816) (lf 106115691323553) (lf 129757741613220)) (node (node (lf 82209907356971112272592904) (lf 138548666662936) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12483674284) (lf 14027432133) (lf 16712130791)) (node (node (lf 87421443301511) (lf 136352327729216) (lf 87421443301511) (lf 87421443301511)) (lf 837769598330101906) (lf 14765670596) (lf 141304359002337)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 69825498701915) (lf 3375413))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125905424130181) (lf 125907571875973) (lf 6913040457)) (node (node (lf 10403111059) (lf 92369580261406) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 7449731143) (lf 2056315)) (node (node (lf 7896026205551422750854) (lf 138552827412566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396149973036711958) (lf 999917328870719638) (lf 3195139)) (node (lf 7010483411371519295630) (lf 1564735) (lf 140202833862875) (lf 3277119))) (node (node (node (lf 92919001325703) (lf 3408255) (lf 92919001325703) (lf 92919001325703)) (lf 96218610196615) (lf 118210990497927) (lf 130307497500845)) (node (node (lf 99516071190675) (lf 109962437656616) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 1712209) (lf 1711436586065690716)) (node (node (lf 87971199090824) (lf 139653412798566) (lf 87971199090824) (lf 87971199090824)) (lf 94905178124558541550665754) (lf 14967070875) (lf 3490067)) (node (lf 53330676293663) (lf 69823216607263) (lf 8265145767599913156766) (lf 3195211)))) (node (node (node (node (lf 2483200005) (lf 3277149) (lf 2483200005) (lf 2483200005)) (lf 123705863954577) (lf 7084410014100092207262) (lf 194620404039779)) (node (node (lf 25840603766799) (lf 85772107743256) (lf 25840603766799) (lf 25840603766799)) (lf 97318121808009) (lf 745551) (lf 2056439)) (node (node (lf 47830836387863) (lf 125356540198966) (lf 47830836387863) (lf 47830836387863)) (lf 864788446912544912) (lf 6107619411) (lf 1720444884831944766)) (node (lf 33537319477269) (lf 68723839311917) (lf 16980386013) (lf 3211559))) (node (node (node (lf 4764803079) (lf 3178861) (lf 4764803079) (lf 4764803079)) (lf 1351717) (lf 141300197728417) (lf 6912794663)) (node (node (lf 7674566190327676371080) (lf 98966515908636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094009381) (lf 14832738501) (lf 17114783959)) (node (node (lf 118207768879239) (lf 123158724870216) (lf 118207768879239) (lf 118207768879239)) (lf 1387141674136125460) (lf 14765555860) (lf 141304358772929)) (node (lf 1302559) (lf 106115557138589) (lf 69825498701903) (lf 3522869))) (node (node (node (lf 40133852209159) (lf 3506553) (lf 40133852209159) (lf 40133852209159)) (lf 810742502202318980) (lf 1026932878649892996) (lf 6912811049)) (node (node (lf 7748434236364146507923) (lf 109961766567966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243495) (lf 100949364644900102929432590) (lf 8523833435)) (node (node (lf 1261025489527685140) (lf 1835104) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 105015642742935) (lf 9076798001593970114710) (lf 3293443)) (node (lf 8191210140627843072142) (lf 35738356211759) (lf 123710025162911) (lf 3375425))) (node (node (node (lf 92918464454789) (lf 83572547584016) (lf 92918464454789) (lf 92918464454789)) (lf 127004935774343) (lf 127008023044231) (lf 69826438291535)) (node (node (lf 12147925139) (lf 126455112319016) (lf 12147925139) (lf 12147925139)) (lf 8781505959783715618958) (lf 44535388905489) (lf 141304224768237)) (node (node (lf 10404368998033204142098) (lf 138555109113976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819325083) (lf 68725987057755) (lf 3293461)) (node (lf 35736342732817) (lf 106115691405495) (lf 53332690051105) (lf 3342667)))) (node (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (lf 123705863938201) (lf 11806208975238779502624) (lf 59930162520101)) (node (node (lf 96216999387271) (lf 105563317338136) (lf 96216999387271) (lf 96216999387271)) (lf 92919873962120) (lf 1794255) (lf 2056419)) (node (node (lf 47832446984211) (lf 138550679928886) (lf 47832446984211) (lf 47832446984211)) (lf 3557187603) (lf 1794259) (lf 140204578824383)) (node (lf 103914386186381) (lf 68723570810909) (lf 139103322218653) (lf 3195179))) (node (node (node (lf 10134560903) (lf 3244399) (lf 10134560903) (lf 10134560903)) (lf 55528894341157) (lf 9445602264933595480224) (lf 131407143526599)) (node (node (lf 7674638256168252833928) (lf 117658213859356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685025453) (lf 14832738445) (lf 16577650871)) (node (node (lf 118209782145171) (lf 136352864600136) (lf 118209782145171) (lf 118209782145171)) (lf 99517816152213) (lf 52232641372183) (lf 141303956119745)) (node (lf 86441664369572614550798350) (lf 139101174472861) (lf 52232909938719) (lf 3473719))) (node (node (node (lf 22541666230281) (lf 3375485) (lf 22541666230281) (lf 22541666230281)) (lf 1368103) (lf 47833655336967) (lf 8120770601)) (node (node (lf 29139004465171) (lf 126454441230366) (lf 29139004465171) (lf 29139004465171)) (lf 7449600047) (lf 14027448463) (lf 16980598971)) (node (node (lf 88520954929301) (lf 126459138850916) (lf 88520954929301) (lf 88520954929301)) (lf 1107989974220161174) (lf 6376087579) (lf 3449251)) (node (lf 18144022470673) (lf 69823350956079) (lf 140202699612375) (lf 3522881))) (node (node (node (lf 110512261111941) (lf 98965710602256) (lf 110512261111941) (lf 110512261111941)) (lf 1035927981531660455) (lf 1646665) (lf 140203773452495)) (node (node (lf 99516071190661) (lf 100067638165556) (lf 99516071190661) (lf 99516071190661)) (lf 35737416605713) (lf 12396576851988690042896) (lf 141304224653501)) (node (lf 120407194837147) (lf 9224227824150620029082) (lf 53332555702301) (lf 3424537)) (node (lf 53328528744465) (lf 106115691372703) (lf 1585320401457250336) (lf 3293521))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25f60f083d90845 0x15024bfc45d0a81 0xd8a4c0c4610b62 0x20921adc35b0d3a) (w 0xd221b1c77f10a6 0x1dfe08282510782 0xd22412c32506bd 0x1c5a4c1c1050496)) (q (w 0x261e1f689858da2 0x262616182c50355 0x262e1fd8405055d 0x324c6c68d0e2d) (w 0x184a4c7c07100fa 0x218c41849918e6e 0x1d9440485469063 0x26560ad89938ef6))) (q (q (w 0x15324cbc5b50a8d 0x20224ccc6b70bca 0x21b43dc499b90da 0x55c1a7877b133b) (w 0x16ec4c3499f8636 0x268e43188609343 0x17ec37789a59046 0xd324d3c6630afa)) (q (w 0x90c15383eb04c2 0x1d343a9878f0f42 0x1e3e002874b0ea2 0x1a744d4c6a70c85) (w 0x93412286709357 0x1aa429584b9068e 0x1a6c3508720935b 0x6640648188935f)))) (q (q (q (w 0x6d41b9818e9363 0x266c3bd49b3835a 0x1a3c1a749b58a86 0x21c43e089b78e2e) (w 0x2034407875f0ec2 0x224418088fa9373 0x12824ddc06900de 0x26fe2ed89bd8ba2)) (q (w 0x324e0c6930a85 0x14c401589c381ea 0x1a8429849c58a5e 0xd3a4e4c705138f) (w 0x273609189cb8636 0x15424e7c6db0e09 0x274e09989d18d6e 0x217c4eac86d10d5))) (q (q (w 0x1b442e286f30e2e 0x5ec07981aa93af 0x276e097800c93b3 0x1a6c2aa49dd8252) (w 0x174c233854f8a9e 0x2786226853293bf 0x38c19b49e38216 0x1a4c4f3c39113cb)) (q (w 0xcb4195818c93d3 0x27b608b899693d7 0xaba4f7c21302d9 0x5b21fcc3f90806) (w 0x21b442649f18422 0x1c224f9c6c310d6 0x14c24fac6db0e62 0x218c3ec49f78206))))) (q (q (q (q (w 0x27ee42e87ee93f3 0x1c224fec407039d 0xee44fa49ff8db6 0x280e43688209403) (w 0x281e2ff8a0590d6 0x211e3b288470d29 0x1b12504c7370c19 0x214c3d94a0b8e5a)) (q (w 0x28364ce87ae8f67 0xd7a507c41306b5 0x2022508c6b90826 0x280e2a088099406) (w 0x1f74509c829104d 0x1ec250bc5ff142b 0x1afc1af4a1993f2 0x287623685529437))) (q (q (w 0x150450fc68d0e25 0x27f610889fc9443 0x1c1a511c4470a5d 0x11bc2aa4a258db6) (w 0x153a2aac6b70bd2 0xf6c38b4a2788de 0x28ae43687d69453 0x254a516c72f13fd)) (q (w 0x21743c24a2f8c9a 0x28c610e88b28f0b 0x1f5a093c779024d 0x40c45b4779933a) (w 0x28d634e83429467 0xd3251bc30b055d 0x14da16cc2dd05b2 0x81c0e842dd888e)))) (q (q (q (w 0x28ee3dc834c9473 0x1b2a51ec31b0671 0x40c4854a3f8d66 0x290e08189089483) (w 0x209c361876110ad 0x1e9440f87f4904f 0x1b22522c2a70932 0xca41a14a478d62)) (q (w 0x32525c0f71493 0x13545104a4d81ee 0x11bc00644d189a2 0x293e122834889ab) (w 0x1c22528c3cf06bd 0x101c2204a538772 0x1d6c3d34a558422 0x218c42747a7854e))) (q (q (w 0x29663618a578f62 0x14742984a5b947a 0x297e35c835e94bb 0xd6a530c98d0a81) (w 0x29961ff8a6384e6 0xee4122898b0875 0x29a61e2870894cf 0x274a535c6df055d)) (q (w 0x28144c349d38bd2 0x3f45194a6d8bfa 0x29be2d285309467 0x1644538c5a30941) (w 0x1244257849294e7 0x29de15e82ae94eb 0x1ed253cc8630f61 0x3d429b4a7b9052)))))) (q (q (q (q (q (w 0x29fe22385a314fb 0xd6a540c32d0019 0x102c1574a8384da 0x21ae515886a8817) (w 0x1f6e3ed885310a1 0x20ca515c21f02cd 0x1b5c38b483390da 0x1a6c3548360950b)) (q (w 0x2a2636e8572950f 0xa9a545c6b906c1 0x1ab436447a58f4a 0x2a3e2cb8a2c951b) (w 0x2a4610985dd0c21 0xa82549c5690c19 0x2a041b04a9584ee 0x2a5e13a86bd08e2))) (q (q (w 0x15ca54cc4b70941 0xa8a54dc5270306 0x150a54ec30b048a 0x4b40064a9f931a) (w 0xa82551c1371543 0x53c1578049060a 0x2a9654e80d1064e 0x2a9e10e80fb02dd)) (q (w 0x2aa655189dd11b1 0x32555c6bf06c1 0x2abe09a8aad8256 0x2ac623984691269) (w 0xd42559c7790845 0x1b9a3dcc7650f72 0x1ecc4324ab58ace 0x16041cf86f3066e)))) (q (q (q (w 0x214c43247b381c6 0x29360858a4c90cb 0x128255bc5810de5 0x159c3554ab9897a) (w 0x2af62d182dc9577 0x2afe08080f10019 0x1bca560c08302d9 0x14742a84ac38aea)) (q (w 0x2b1e1ed834c958b 0x2b2617582e30871 0x2b2e1ed8ab30699 0x108c4fcc9f910c1) (w 0x2b3e07c816e959b 0x73c270856f0bd9 0x112c3154ad183ae 0x2b5628f84a095a7))) (q (q (w 0x3256bc1070019 0x7bc44c4ad9818e 0x12644fd883c95b7 0x203c5304add8cf6) (w 0x1f043af876110e2 0xf6c2d9834d0f7a 0x1d86429880c8ebf 0x1a4c514854110e2)) (q (w 0x1d7e2d9875f0d1e 0x1ef2406c6db0e41 0xd343dec87110a6 0x48c44c48538e2e) (w 0x18e031887694c3 0x143d0884b0ea1 0x18ac163867295bf 0xb1c1514ae18c4e))))) (q (q (q (q (w 0xaba571c6730582 0x15d429a4ae58786 0x2b961d88ae495cf 0x75c0ec820913d5) (w 0x218437941d986be 0x26943794ae98eba 0xcd2576c60115d7 0xc941a24aef8636)) (q (w 0x2bce2d9854095e3 0x189a57ac0770545 0xf6c2124af78cd6 0x2bee18d834c95f3) (w 0x2bf61d983c7055d 0x1d6257fca050e2d 0xca406b47598eb6 0x102416182ae8eb7))) (q (q (w 0xc9441283450686 0x2c0e19586aa9603 0x1f04407c829101d 0x2c1e03c8494960b) (w 0xaba524c0f31491 0xf6c57d4b098656 0x2c3636886f29617 0x1b442dd83ed10a5)) (q (w 0x2c464d28600961f 0x28562fd8a150845 0x1bca501ca030bf5 0x28642114b13959a) (w 0x17ea58ac3371433 0x20242fd4aeb95d6 0x2c6635786c4962f 0x1bc258dc6e3055d)))) (q (q (q (w 0x2c141a84b1d93f2 0x47418d8547163f 0x1fae41487ea9643 0xfe23c1c7630f05) (w 0x82c22184410776 0xd7c087815a9647 0x2c9e2778600964b 0x1d463a987510009)) (q (w 0x10ea3a9c7651475 0x74a3b2c2eb05c6 0x17c0ad4a3b82fa 0x2cae3d388429653) (w 0xd7a255c4ab0ddd 0xd02596c27b1612 0xde43554b2f864a 0x9ec1578b2d0656))) (q (q (w 0x1f0e3b187c286f3 0x6c2598c271055d 0x1d8c3db4b3382fa 0x1ede56f82a68ec7) (w 0xa9a56fc253165d 0x1fc424c47a18f42 0x2cd61d482ae8fe3 0xebe1e083af055d)) (q (w 0x25ca59bc9f90de9 0x2cee4ba8b398e5a 0x178c59ec17f0ae5 0x19bc3144b3f8dc2) (w 0x1ec4431877c9683 0x2d1616183429687 0x28a206ac0d5065d 0x19b43144b478d1e))))))) (q (q (q (q (q (q (w 0x8040fa88ba9693 0x2d3634787169697 0x1d2e3a6874b0009 0x17ea3a6c3ff0871) (w 0x43c2a34b4f83ea 0x2d4e2f1872a96a3 0x56a5aac2930871 0x5fc2504b578232)) (q (w 0x2d6e06c815696b3 0x234a5aec6db0e45 0xf545954b5f822e 0x1c4c38b82df0cf6) (w 0x2d8602e815c9657 0xd425b1c5b312e9 0x15d42984b658636 0x163c2504b6781b2))) (q (q (w 0x14cc29884b716d3 0x2da62d08b6896d7 0xd42357c6af0d95 0x18aa5b6c5450d26) (w 0xb40064b6f88aa 0x1b441ed8b1296e3 0x2dd6209872a96e7 0x6ba5bbc0e502b9)) (q (w 0x1a3c3794b7982f6 0x1ec4430833716f7 0x29ec19b475d8eba 0x20242ff47b18f02) (w 0xc641af48618a8e 0x2df622a853694f7 0x2dfe290832d0d55 0x3d45c0c17b01ad)))) (q (q (q (w 0x2e16290832d1707 0x2e1e487827511d9 0x143a5c4c075016d 0x12d605e80b5096a) (w 0x6ba287c391118d 0x3640b44b8b82fe 0x286650c8334971b 0x2e3e1cf81e315d5)) (q (w 0xdf61be837b0d55 0x27ee24c89fb1039 0xf2a5c4c08b1711 0xbb40564b9186e6) (w 0x2e4e043816e815b 0x15125cac10f0a89 0x15021aac355160a 0xed459a4b058d1a))) (q (q (w 0x28365068336966b 0x2e5e212877906a5 0x75c0e984e516b1 0x175c30544e5937e) (w 0x2e6e2eb8ac49733 0x14ca5cec393084d 0xf8438b4b9f8a3a 0xc2459a4ba18b8a)) (q (w 0x262a5d1c441087a 0x2e9621e8443061e 0x1c1c35182bd0681 0x28405e4ba78582) (w 0x5c40b98a449753 0x5ce39f86c682e3 0x52a5d5c6190c8d 0x6d25d6c009000e))))) (q (q (q (q (w 0x1a041574baf811a 0xba415f83149763 0x15325d9c441087a 0x17342a64bb58ba6) (w 0x14942a94bb78a46 0x2eee35f813f1773 0x325dec51d0aa5 0xaf41a44bbf827e)) (q (w 0x17543924bc18886 0x22125e1c6bf0802 0xaba5e2c06500be 0x1c925e3c3ab0776) (w 0x1cfc3664bc98bba 0x12c02683609797 0x2f3e2718688979b 0x2f4633b86791489))) (q (q (w 0xa025e9c6190c85 0x2a1c1af8bd585d6 0x1040b64bd78d52 0xd7c5e68bd497b3) (w 0x2f3609c855306c2 0x3fc0b780210689 0x2f6e2e2898697ab 0x110422183fd178d)) (q (w 0x2f7e081834497bb 0x166c5f0c5070c25 0x20d6422883497c7 0x2f962e6858d0c19) (w 0x5c25f3c07d159d 0x101c4684097812e 0x2fa622c864a82e3 0x5a25f5c10f06c1)))) (q (q (q (w 0x14ca5f6c16d003e 0x15d429b4bef8046 0x2fce081834297e3 0xfe45fac2e30881) (w 0xfe25fbc3b5166a 0x2fe621e8443061e 0xfe418480a105ed 0x2fe41da8b3517ee)) (q (w 0x2fee351834297ef 0xd725fec4590c8d 0x21944284bff84f6 0x2132432c6f310a3) (w 0x165c3844c019336 0xfdc1574c038e7a 0x301e0be837e980b 0xd72604c5970e19))) (q (q (w 0xd22605c6b90802 0x2f0a606c01f0042 0x5f40d74bc38e6e 0x2f660248bd8981f) (w 0x304632f86551275 0x304e4a5845d1279 0x191a53bc2e514ed 0xc9c53b4c158086)) (q (w 0x305e22183430692 0x18aa60cc1030a65 0x1a9c1a04c1b8046 0x307e3538344983b) (w 0x184a610c51d1831 0x1d640024c238966 0x30962e6854e8eb3 0x309e30c86bb0c8d)))))) (q (q (q (q (q (w 0x2fd61fe8bf506b9 0xd82614c65b12c1 0x48c4704c2b84fa 0x2840eb4c2d9236) (w 0x10661b88418985f 0xf32205c4110815 0x9541a24c31855a 0x30d6177835c9867)) (q (w 0x1ae436d84110e46 0x20941758360986f 0x1af45ff4c39864a 0x30f635e88249877) (w 0x10664128c390831 0xd1261fc4710925 0x1c0a74b45968a 0xc044474c418012))) (q (q (w 0x1f7e3f087de9887 0x103c1ad82ed03ad 0x311e171835a988b 0x6d2624c40b1049) (w 0xaf41894c4b804a 0x30e45808418989b 0x312220cc3250686 0x1ae44124b018d72)) (q (w 0x28c2764c498802 0xc9461b8ae4989f 0x31462258258986f 0x2d2629c3450a66) (w 0x110262ac041008e 0xd7262bc21907f2 0x165c2984c598092 0xef41d682ae98b7)))) (q (q (q (w 0x31741748b5c98bb 0xff4623844098bf 0x1e2e3f0878a988f 0x2e82630c6d10e29) (w 0x1f6c2124c638da2 0x11642464c658d86 0xd3c1e7872498cf 0x24f2634c68f0d9e)) (q (w 0x4c45084c6b8cbe 0x10343924c6d864a 0x10f2637cb1b055e 0x1ca260bc3b9182e) (w 0x53a393c7270d2e 0x2612394c3250652 0xb1412c4c718b8a 0x11c0564c73804a))) (q (q (w 0x31d63598824815b 0x1b2a06ac37b01a9 0x504532437b8d62 0x15560a1855494cb) (w 0x2e2254ac0731529 0xf0c5d34b898436 0x2cb635e8b2c974f 0x2fe2272c20d09c9)) (q (w 0x1a6c5eb4bf9842a 0x13462e184d097af 0x317a5c7c581171d 0x8545fb4c5f886a) (w 0xde635e837897ef 0x123abc7570009 0x1d54002474f8e9e 0x3163b780c4800b))))) (q (q (q (q (w 0xa9a3aac79d054d 0x1e8c153476f8f3e 0xb863d482e0854f 0x12621b7c7c506dd) (w 0x1fbc24c479d8fda 0x1e8e3f984988f3f 0x12623d4c7f50931 0x1fe426b44998fee)) (q (w 0x1f16402851a89af 0x146a3f6c8030a35 0x200428d47ef900e 0x158640985608a37) (w 0x185a3f9c82d0c2d 0x212434a4617905e 0x1e2643687888d2b 0x158226bc86d09ad))) (q (q (w 0x218c1b7456190da 0x1a56431869486df 0x1e02170c84505c1 0x20a406247819052) (w 0x1db63f0876c818b 0x1e723aac85b0ea9 0x216c28d479d90b6 0x1e4642e87908a37)) (q (w 0x1dba3a7c85d0e9d 0x21743cf476f90ba 0x1dce42587728f3f 0x1e623c9c84b0f25) (w 0x212c3f247999096 0x1f9642587f28fc3 0xa9a002c8410009 0x21043d142a79082)))) (q (q (q (w 0x1dde40f87768f47 0x1e323c3c81f0f0d 0x207c3f3478d903e 0x1fce40f87fe8fcf) (w 0x1d5a3fac81f1031 0x207c3d44757903e 0x1f1640f87c48f53 0x1daa3e9c7d50fa5)) (q (w 0x2cb41ad476b8faa 0x10a62148c5e8fab 0x2a923fbc6bf1799 0x198431647f9864a) (w 0x14cc2ba86a50dea 0x1de420f47ff8a6e 0x3220fc3d9139a 0x14c429b8521089a))) (q (q (w 0xe4c46548018b2e 0x196c49c48038722 0xc743db48058cbe 0xcdc11d8807863e) (w 0x112c24a4813867a 0x2d1401082589033 0x48c1a7481f868a 0x1af4323482987b2)) (q (w 0xd3a417c275105b 0x2f6c420c8750f86 0x2116091831b07da 0x21262e785d90941) (w 0x19c4425c2cb0e11 0x217625c86a110b7 0x165c4e485310a6e 0xa7c15e825c90c7)))))))) (q (q (q (q (q (q (q (w 0x2732436c277152a 0xf341a14aa587da 0xf3635186e3168a 0x2cb612683290689) (w 0x108a5e6c40b14bd 0xf845edc6c30fb6 0x31de080800c98bf 0x1d4262fc39118bd)) (q (w 0x150c2a3851908be 0xf841ec892098f3 0x31f618d882898f7 0x32064848c7f9236) (w 0xd12641c1350019 0x19644884c858496 0x19344b44c87922e 0x2a1c139800c9913))) (q (q (w 0x216e42d87049917 0x27dc646c5210019 0x14bc25c885a991f 0x165c4e786db1923) (w 0x259432c89409927 0x6f404b81c0992b 0x107a04bc1c10132 0x28344e640998722)) (q (w 0x1f6c36141c18636 0x1f6e1cc897d083f 0x110264bc2750c85 0x10a662e8429080a) (w 0x10f4184830f1809 0xff42204c058886 0x301462e83091933 0x10a6214843c9937)))) (q (q (q (w 0x6d264ec0290681 0x19c264fc34918e6 0x29aa650c4bd058e 0x29ae38687090582) (w 0x962651c6db0e49 0xd041a18029058e 0x329638687090d46 0x329e1878309055d)) (q (w 0x10e2654c1110ea1 0x16bc5424cab879e 0x32b61938c06950b 0x32be292813d01ad) (w 0x32c6079817b0652 0xd3a659ca050bf5 0x32de0888cb58646 0x328a65cc5af0bf5))) (q (q (w 0x177c2504cbb8d6e 0x32fe349834e997b 0x1f22660c6df0e11 0xe9e1d387c9854e) (w 0x1cc42f484071975 0x1600287749977 0x9623bac5791971 0x82445d4cb9857a)) (q (w 0x4242984cc39106 0x331e235848c998b 0x288a4ccc4671331 0x42c2984cc98b42) (w 0x33362f084a09997 0xd32667c0db0ead 0x98c1a84cd18d1e 0x33563988ca299a7))))) (q (q (q (q (w 0x335e04e808d0169 0x32a266cc3e70e2d 0x3645734ca98232 0x884105887a95cf) (w 0x337608a834e99b7 0x56a513c143144d 0x27543bd428d851a 0x27544db4cdf8e2e)) (q (w 0x26de41588210f86 0x1d021d1c7c70745 0x1f1e22184390802 0x33861f982a70f9d) (w 0x179c2a74ce386d2 0x339e36a86f299cb 0x50c006438d871a 0x51c5df4ce9827a))) (q (q (w 0xb4c16a8714977f 0xb4c16a871899d7 0x33be3988a2499db 0xb4c1688cd119d5) (w 0x13fc3ce87fa99a3 0x1aec236854c8ff7 0x11143ac87e299e3 0xc941a144458032)) (q (w 0x33ce2098ca28fc7 0x33d635f81451589 0x33de16982d106a5 0x13fa67cc2b30de9) (w 0xe1c6734cfb8fe6 0x187e30f884699fb 0x1f8a002c00501d5 0x1e0c42c40eb8772)))) (q (q (q (w 0x25ec2f488e499ff 0x340627887f092f7 0x161a681c3b9165d 0x1e8c3a8881701b6) (w 0x1b6438b48178fe2 0x24b2683c3d51a0b 0x342e4ba8d098e62 0x11b43204d0d92e6)) (q (w 0x344628e85349a1f 0x1c241e783810845 0x17fc26587129a27 0xf542114d158b6e) (w 0x346628e8cc49a2f 0x108a30fc6eb0c3d 0x2d5a375c38707a6 0xad467c4b5780aa))) (q (q (w 0x346e28e8a1c99f3 0xd4268ec5e919e9 0x1afc412428b8516 0x147408485349a3f) (w 0x348e1e787169a43 0x19ea692c14506c9 0x16dc38b4d27907e 0x34ae36c87149a53)) (q (w 0x16a2696c11506a1 0x2892697c533096e 0x210c33d4d31897a 0x345e1c38d169a67) (w 0x34d617d82fd0f49 0x1c5a69bc3df0849 0x34ee3eb8d3993aa 0x1caa1fac7cf07e9)))))) (q (q (q (q (q (w 0x2efc2a847cf8d3e 0x2d146294d3d8d7e 0x314e4f1832901ee 0x1afc23781470aa5) (w 0x3506223848c9a7f 0x108a6a1c7df0845 0x341c5224d3b9a76 0x197632e893e9a8b)) (q (w 0x26744ea8b47069d 0x351e350852e968f 0x35261db81090fc5 0x1c4a678c51d19e1) (w 0xf3c21d4d4b8cea 0x30a44b84d4d8702 0x14cc25b84569a9f 0x2407b8d518a62))) (q (q (w 0x2b365668b0c9aa7 0x34e2659ccb31309 0x1b445754d558d9e 0x14ca6acc5bb1aaf) (w 0x2c4a54cc5311532 0x108a589c5810732 0x16bc3f84b1d963a 0x15d452e4d5b8b6e)) (q (w 0x17a446b4d5d81b2 0xbcc59a4d5f9286 0x8545fc8bf71746 0x358627c860097ef) (w 0xd126b1c5810bf5 0x2fdc4474d658d46 0x359e23384a097ef 0x35a63eb899d069d)))) (q (q (q (w 0xe6458984230d1e 0x35b628e89e29ad7 0x109a6b7c13d0019 0x27e42134d71966e) (w 0x119c2f3854c93f3 0x35d66b6800c9ae7 0x144a5a3c3db168d 0x2e5a6bbc49314ea)) (q (w 0x3dc2994b9784ca 0x35ee1bd8d4e9af3 0x1a1a64ecc9d0685 0xfc2464d7d85e6) (w 0x3606292800c9aff 0x28162fd8a050e25 0x6d26c1c6d10e25 0x103c5ff4d85811e))) (q (q (w 0x4241d7834297ff 0x362604e80b49b0f 0x23626bdcd7b1295 0x13743444d8b822a) (w 0x363e32c88ee9b1b 0x364608a83d9069d 0xa726c9c4b908ad 0x99c1a64d9580a2)) (q (w 0x9a41a84d9787ae 0x1e843ab8ca91b33 0x1dc0064d9b8f4a 0x363c47a4d9d80d6) (w 0x209e41385fa9b1f 0x2ea47bc64d11ed 0x109a6cfc0bd003a 0x9b41ae4da185fe))))) (q (q (q (q (w 0x22f432c88c29b47 0x369e2ef854c9b4b 0x36a649486591245 0x12826d5c3930de1) (w 0x11e26d6c5950b12 0x152602584e10a92 0x215a6d7c0cf031d 0x20dc3344db19426)) (q (w 0x36d627d85fe9b67 0x189429a4db783fe 0x2f400e80949b73 0x4040b7401d8176) (w 0x18426dec07d1b77 0x37062ed8dbf8a02 0x2a326e1c7390d91 0x3c40b447338e66))) (q (q (w 0x371e038800c9b8b 0x372603e80ff02dd 0x1cdc4c583b51781 0x372e39e8c169783) (w 0x15026e6c6b916b9 0x1acc6e14dcf8b56 0x374e2cb85369ba3 0x10a620086b90851)) (q (w 0x3062615c6bd1855 0x2f540118dd58d52 0x2b0e1c08ac297ab 0x154c2e9804308f5) (w 0x10460a4dd78aa2 0x2a3639a8a8c982b 0x17f26ecc6bd1829 0x1040b549a5934a)))) (q (q (q (w 0x1a342a14ddb86c2 0x17ec40485429bbb 0x36c66d885fe9013 0x377e2dd86d1171d) (w 0x21ba6f0c27906b5 0xe7c4c286d115d2 0x1a345754ae98b02 0x10a639884289bc7)) (q (w 0x5ba6f2c73116b9 0x1cec3644de780ea 0x1544270847a8d93 0x4bc0b64de98aa6) (w 0x37b6034820f1bd7 0x5ba6f7c5751011 0xd226f8c169007e 0x8c016816f086e))) (q (q (w 0x2bac34688089be7 0x31462268c509beb 0x962588cb110de9 0x37e61a28df7968a) (w 0x10e26fdc30f0871 0x16d42ff4dfd8776 0x18643144dff83de 0x3e403a81649c03)) (q (w 0x30d61798c3481f3 0x4ec701c1410019 0x381e62885369c0b 0xc943598c5918e9) (w 0x2e601f80b898b3 0x2c8a704c0490501 0x27d2705c3ab194e 0x17ea706c3bf0b4a))))))) (q (q (q (q (q (q (w 0x46c3ac4aff95fe 0x126463c8e0f8226 0x134426b4e118fe2 0x884653844289a3) (w 0x384e28e852e89af 0x10e2705ce0b17f1 0x2d270ac215194e 0x1cd43634e17804a)) (q (w 0x112c2974e198d66 0x387617182809c37 0x2b7a64dc22d1935 0x4146194e1f8782) (w 0x388e0a38bbc9c43 0x16b4712c5171011 0x33e42134e278aee 0x27cc38a4cf9872e))) (q (q (w 0x4742a24e298da2 0x38b660086c29c57 0x1b0c717c99d1099 0xc6c719c34f1c63) (w 0x38de30c86aa9c6b 0x38e6297802b0a61 0xd241a1832916e1 0x38f607181569c77)) (q (w 0x8040ab4e3f83ea 0xedc71d85349c83 0xf6c4dc4e438212 0xbd40eb4e458b66) (w 0x16d40f188089c8f 0x392e42686c29c93 0x3936083844d0a6d 0x1ad433f84690c81)))) (q (q (q (w 0x274a728c6191c9f 0x176439349d38a3a 0x395642b86c29ca7 0x154a72bc21102d1) (w 0xb1c12b4e598d76 0x397622587fe9cb7 0x5aa72fc3bf0e19 0x1aec50e4e61810e)) (q (w 0x398e1df8708943b 0x1242732c44b0a65 0x16943854e6788da 0x1b6c1de87069cd3) (w 0x18645694e6b8cda 0x154427085529cdb 0x282e3568a0a9cdf 0x2972738c31b19b9))) (q (q (w 0x12dc2994e738b4a 0x34bc2984e758a62 0x39de3d683029a5f 0x109273ccd690845) (w 0x16643064e7b8602 0x39fe3688a289cfb 0x14da738c3ed1ce1 0x14742a64e818b2a)) (q (w 0x153402585509d07 0x3a1e25c86709d0b 0x11d60a184750a9d 0x3a26358851d1d09) (w 0x1b12745c1430aad 0x3a3e62d8e8d8d36 0x1c92748c06102b5 0x39fa390c7211afa))))) (q (q (q (q (w 0xc6c19b4d7d8b66 0x8dc06c87fe9d27 0xcda74ac335066e 0x1bc1504e9781b2) (w 0xc6c1c883369d33 0x3a7628e8cc89d37 0x29ba719c68f1c65 0x3a8628e8e9f81fa)) (q (w 0x17ea751c3f90871 0x11c42484ea583d2 0x308e611870c9d4f 0x3aa639e822b0c19) (w 0x3992755c7430c19 0x175c5134ead81b2 0x2a4e2b78a929d5f 0x3952758c5070c15))) (q (q (w 0x3ace0ad8e558f02 0xf6475ac1e70845 0x1b444f98a289d6f 0x3ae622585369453) (w 0x149406b4ebb8206 0x3af609680ef0652 0x109a75fc5210a61 0xb34339441f883e)) (q (w 0x3b0e2908e649d83 0x182a762c6190c55 0xf6c2104ec78bb6 0x173c37085729d93) (w 0x136c26e87269d97 0x3b3e28f8eca9d9b 0x14bc768c6a10e09 0x1842769c4af0966)))) (q (q (q (w 0x84c2f94ed58456 0x1674106860a9daf 0xc6c1ed834e9db3 0x19ca76ec11d1db7) (w 0x12c47694edf8596 0x3b862928a1c9da7 0x1d7a771c087103d 0xc6c4f2475f84ca)) (q (w 0x3b9e23484929dcb 0x1232774c1fb0845 0x4dc2a7807109b6 0x3bb603881669dd7) (w 0x1532777c5b50bf5 0x16a424f856308f6 0x40c52e4ef19cea 0x3bd62258e129de7))) (q (q (w 0x5aa77bc5230aa1 0x4e45624ef98202 0x396c3134efb8d7e 0x108a72dc6a50c56) (w 0x9d414f4efd8722 0x3c060788ec29dff 0x4d4781c07102d9 0x376e09a8dda9e0b)) (q (w 0xd6a783c6bf06c9 0x21c24a4f098802 0x3c362cb852e9e17 0x3c3e2cb872f139d) (w 0x5aa788c27506c1 0xcda789c0230056 0x16ac3054f158632 0x317e0f08c5e9e2f)))))) (q (q (q (q (q (w 0x3c6612680ef0689 0x5aa78dc08702d9 0xb1412b4ee39dc6 0x2dd635c8b749e3b) (w 0x3c7e35c841306c9 0x108a790c24d15e1 0x27041a84f238726 0x10362068cac9e4b)) (q (w 0x153c2a884771b01 0x23c0d64cad8d76 0xba43444d818b3a 0x93419383409e4f) (w 0x28de1828a369e53 0x1902795c6bd06b9 0x1aec68d4f2d8d6a 0x2c0e35e8b029a37))) (q (q (w 0x3cbe1f283eb1489 0x20ba798c3c51175 0x140c6274f338c32 0x80c0f7887a989f) (w 0x2b6e1008ada9e6b 0x3cde29080f70eb5 0x128279cc3770319 0x3cf62808f3b8a0e)) (q (w 0x373279fc65312d1 0x27041a74dcd8816 0x3d064cd899d023a 0xb2c7a1c371055d) (w 0x231a7a2c7090e0a 0x3d260718f478b4a 0x30a27a5c1dd1c79 0x201c19b4f4d95a6)))) (q (q (q (w 0x1adc2918da6900f 0x3ce679c81d09b4f 0x2ade368839f156d 0x17fa7a7c39d0de5) (w 0xa727a8c4fb03da 0x3d4e03b8247061a 0x19544b4846d1755 0x288a5d5cc6b1852)) (q (w 0x334c1214f558b2a 0x1e843ab8793024a 0xae437a4f578f4a 0xbd427586869eb3) (w 0xe747ac83349eb7 0x2fd27acc9a314f2 0xf42a24bf58d46 0x21343e1899b06a2))) (q (q (w 0x11927aec12510b2 0x16cc54f4f5f898e 0x2b127b1c3db1ec3 0x27cc4c64f658d62) (w 0x17141f08e2d0a86 0x16041cc8aea9c5b 0x368e1fe8da29ecf 0x32127b4c5bb0bf5)) (q (w 0x33fc0ae4f6b8216 0x3dbe172829a9edb 0x14c2716c1171c59 0x33c0a54f718a2a) (w 0xc947b54f7384e6 0x2f4e13d8bd29eeb 0x20fa613c46d184d 0x287c2a14f778fc2))))) (q (q (q (q (w 0x3de602f815c943f 0x3bca60bc103182d 0x1ce43664f7b8b2e 0x3dfe35483449efb) (w 0x3e062cd86710e0d 0x10f27c1c2531691 0x14747324f858422 0x3e263528ad29f0f)) (q (w 0x18fe355863f0aad 0xa6a687c6191a1d 0x1ef438a4f8b848a 0x38027c7c3db1f1b) (w 0x1cd45234f918cc2 0x1b2c34e8bde9f27 0x1b442d987129f2b 0x3e6635a87249f2f))) (q (q (w 0x3e6e11581031725 0x3a8a629c52118a5 0xea47944ea38422 0x3e7e0f8815c9f3b) (w 0x3e8632184e308f1 0x151a7d1c07b02dd 0x112c29a4fa582a6 0x3e867d0882e9f4f)) (q (w 0x191a777c1e91ddd 0xa8a7d4c27708e2 0x11645ca4fab848e 0x3eb62598626972b) (w 0x19c27d7c32b06b9 0x1c227d8c4c1059a 0x1a8429a4fb38b3e 0x3ede52c83349f6b)))) (q (q (q (w 0x59a5d4c3071751 0x1a8474f4fb9810e 0x3ef626d86129f77 0x161a7dfc3e10845) (w 0x8042fd4587894a 0x1a345794fc18b66 0x2f4a7e1cd15098e 0xcac6034bd38d7a)) (q (w 0x16ac27785fe9f8b 0x3b860968ee09f8f 0x308a7e4c51d13c1 0x147462d4c238b36) (w 0x3ab628e8eac9f97 0x39aa760c4c11d81 0x1af45ff4e6b8e62 0x388e35f8e2297ff))) (q (q (w 0x2626c0c2231b01 0x1b6c1e6409983c2 0x3d367a68c6a879b 0x21b2533c73114cd) (w 0x1cbc649486d800e 0x2c4e0fd8b129927 0x326a6f9c02b1be5 0x1aec31f4c9b8e7a)) (q (w 0x191434c86488c7f 0x19261948f188c8b 0x21b26a9c5211aa5 0x196c4af486d80e6) (w 0x31c5dc4f198caa 0x3f3611e8a5a9773 0x12ee25b84bb0361 0x2eec35f8c8b0aa5))))))))) (q (q (q (q (q (q (q (q (w 0x3f3e1228d029917 0x29a2667c0e1199d 0x29a62d28109138e 0x18e5e280631141) (w 0x1c347d8cfb10369 0x3f4e30b88469fa3 0x20327eac2410671 0x167c45d4fd78e5e)) (q (w 0x3f6e25c870c9fb3 0x3f764ce899b1e49 0x15127efc50d0c25 0x33ca7f0c5190226) (w 0xdac1a64cf38d72 0x1bc0064fe386d2 0x3f9e08e81589fcb 0x3e6636d87311f31))) (q (q (w 0x5740ad80c30889 0x3fa60898542888b 0x3fae0378273053d 0x172e3cf881d0b95) (w 0x14c240ec45d0a89 0xc8c1a84fed949a 0x3fc6f34fef823e 0x4b407781689bcf)) (q (w 0x40c6fb8bde9fe3 0x3fce115816e9bef 0xa6459a82711de1 0x5ac10884331882) (w 0x1ec003816f1c72 0xedc1dc83250d3a 0x278c081824b0692 0x2542620cf6b0d52)))) (q (q (q (w 0x239a778c5bb0b6a 0x3bc677888d90b66 0x3dae4b086591279 0x1caa7fac6810c89) (w 0xfb454f4ff78d02 0xa627fcc1230b8a 0x4a40064ffb84de 0x310474c800c9ffb)) (q (w 0x10cc14b816e9fff 0x3ffc0438d52852f 0x40c14b824d0542 0x35de23e8d76852f) (w 0x1bc51b8ffb055d 0xed41d48329001a 0x31040818349068a 0xabc1388d769ff7))) (q (q (w 0x354c0968d2f093e 0xee41d4800d0a42 0x2a9c122824d1882 0x5ac024816f044e) (w 0x2a9e0818ffb052a 0xd0c71d8c210e51 0x5ac1088049154e 0x3fec081829502de)) (q (w 0x37c410887f8852b 0x34037816b026e 0x40c62083430652 0xa567fd8295052e) (w 0xa5e43d81f91165 0xa5c0f181ed10f1 0x1ad45d8864a852f 0x2a9e27d893c8ff3))))) (q (q (q (q (w 0x1c2a5d8cfbd0c19 0x101c5e44c418b3e 0x35de13a8c0a9793 0x1b0a2aec55d0fd9) (w 0x7f46d047ed90ca 0xc6c6b4842090cb 0xb247a14d6987b6 0x28e40d681af05e2)) (q (w 0x2cb46a94a3983a6 0x10c2a74b2d81ee 0x4f46564da1807e 0x2eda7a1c0090bae) (w 0x1c4a5dbc6bb08da 0x7427dec6d70b7a 0x171450f41d1842e 0x16fc2a14ffb822e))) (q (q (w 0x38cc38a45bf822e 0x40063f484649fff 0x400e2de85c31489 0x401628585050941) (w 0x14d2803c72f19e5 0x79c0ad50098d4a 0x12942fd500b822e 0xf8475a500d8bfe)) (q (w 0x1bc13982a09d6b 0x404633b8968a01f 0x16ec5a681ef1629 0x1e6c135501387c2) (w 0x193448c50158eae 0xe43ac5017922e 0x65406f81bd037e 0x1e7440a858701ce)))) (q (q (q (w 0x17fc80684cb0932 0x284c3eb87890bf6 0xbfc52240398fba 0x4842a141958ff6) (w 0x404c01c84228243 0x1c640f78985150a 0x325a01cc5bb07c2 0x350c43a41bd8c32)) (q (w 0x7bc1f08039037f 0xd8413682ae8073 0xbfe34b86a30dbe 0x1d9e033874b0ecd) (w 0x1e2612187570f29 0x358a64bc7590931 0x3e3457d4d4383f6 0x358e133867907d6))) (q (q (w 0x149435f813f0aa1 0x3f6e25b8fda9f1b 0x7c809c4b10919 0x40662238e751c72) (w 0x6d280dc6a30e09 0x1612166c2cd0596 0x1e223cec79d102a 0x205619a8337002e)) (q (w 0x407616582c1087d 0x1a3c36883371219 0x1d3c093501f8de6 0xaa415683c8824f) (w 0x408e23b8646a043 0x40962d885ad0fe1 0x2c22813c2d50cf5 0x40a61ad8bcd04da)))))) (q (q (q (q (q (w 0x1caa815c0ff1865 0x1de44be502d8816 0x3c424bec3d9069e 0x40429b4f118d7a) (w 0x7c246502f889a 0x14d2818c44d0a6e 0x4741a750338216 0x45c2a150358636)) (q (w 0x1af40de50378b8a 0x40ee0218478a073 0x191281ec0d91479 0x38ec6ea503f88b2) (w 0x37560818df10686 0x41063f887e108c9 0xd82745c4771d15 0x31c0b750438272))) (q (q (w 0x7940ad504582da 0xd74704835ea08f 0x2094704835ca093 0x278c6fb4e09864a) (w 0x41360808ff2a097 0x1e047a5504f80fa 0x3e6e7cd8294a0a3 0x151a829c11d1fb9)) (q (w 0x1d648005055823a 0x415e36886eea003 0x2d461b2845916a1 0x38aa82cc6bd0c96) (w 0xba82dc3510d26 0x150a82ec08b08aa 0x1ad46f2505f823e 0x4b4078816aa0c3)))) (q (q (q (w 0x41962cc860aa0c7 0x419e01580c90019 0x41a62d98e450a8d 0x37da835c32517bd) (w 0x2d341a64df7864a 0x216442687c313aa 0x47465f8e2aa0db 0x21344cd88590f86)) (q (w 0x41be28e8f0c997f 0x165c838c51d1c71 0x1e5c15b876ea0e7 0x41de098835aa0eb) (w 0x291283cc32506b9 0x26344bf507b85be 0xa7a83ec99b13aa 0xd9283fc07b0496))) (q (q (w 0x1092840c3cf021e 0x4e41ad50838402 0x421e17c8c64a10b 0x388a844c69d0681) (w 0x9fe140827f009a 0x1b2a23dc04d08f5 0x2acc81a508b8d5a 0x423636886f09567)) (q (w 0x39144e088410e31 0x423e2d9811d07b6 0x41a44e0863b10a5 0xf6c84785b31c8a) (w 0x15dc5e84853823a 0x423e18d8a18a0d3 0x17e2848c2370679 0x3f40b450938b66))))) (q (q (q (q (w 0x425e4e08840a12b 0x47473f90999372 0x8f419a509b87b6 0x39406e8d9aa13b) (w 0x428665487a0a13f 0x1e3a82ac5b320a9 0xcd2851c1190222 0x19dc38950a5863a)) (q (w 0x16645cc50a78b6e 0x42a63aa88369733 0x1484196813b1705 0x42ae286860a9707) (w 0x98e3d082630ea1 0x1bc2856c9c10671 0x3c8a857c6d50716 0x16045a74f238402))) (q (q (w 0xdc01a905a969f 0x1dbc3cb505b823a 0xf543d250b184d6 0x8c0b750b387be) (w 0x1cf42cf8e5ea16b 0x42de0838b7c9cbf 0xcd285cc25f06a5 0x132c52250bb8562)) (q (w 0x48c4e08828a17b 0x15f46b048298b6a 0x42fe09287509ac3 0x3a2860c3d10f41) (w 0xcd2861c74b0ee2 0x1d8c2108afb0512 0x4252862c7df0f86 0xcb45c05095843a)))) (q (q (q (w 0x39ee1018e7aa18f 0x432602a811b02b1 0x1082803c5dd200d 0x1d62865cc65032e) (w 0xbb414050cd824a 0x3c7c20981d7008e 0x3c7c45950cf841a 0x433a868c8b9119a)) (q (w 0x133c6c150cf8bba 0x435610b8612a1a7 0x3cc286bc6650de1 0x1cf46524f318772) (w 0x101c7cc4ca58772 0x82c11288da9f33 0x3ffc31d8352a1b3 0x1af435c896ea1b7))) (q (q (w 0x1f241d250dd86c2 0xe3c11f833c874b 0x437e1cb90d68f93 0x327a870cc6d11b5) (w 0x245264fc0fb076e 0x1cf422150e1a1c2 0xdb442350e38772 0x211e10e8c9e86db)) (q (w 0x191a64fc40106bd 0x348c1af50e584fa 0xaba873c6970d9e 0xd7c874c3f707fa) (w 0x43b61928a8aa1d7 0x43be11c838f0679 0x126266cc6d919b1 0xffc21e50f18dae))))))) (q (q (q (q (q (q (w 0xc6c11c878ea1e7 0x274027478f847a 0x1b641b48716a1eb 0x327e35c8c9ea1ef) (w 0x243a87cc6b906c9 0x249a87dc8b9077e 0xe2c8524fd99fb2 0xf4c1ee87a0a14b)) (q (w 0x43fe34786eea1fb 0x3c72880ccf311c1 0x3352316c62d004a 0x257278ec6b90802) (w 0x1cbc49351038e7a 0x440c49951058e62 0xe6c19e5103a20a 0x47c06251058472))) (q (q (w 0x9943888fd2818b 0x1c92388c351069e 0x22927e9c6b90802 0x1a047eb50e1a1c2) (w 0x47c65a51078d6a 0x8ac5e0843c996b 0x442633682569783 0x241a885c26508c9)) (q (w 0x2344480890d1f32 0xdb6190836c9f33 0x2572093c0c3024d 0xd6a870c90521c2) (w 0x31b4466510d8282 0x1e92887c8b91166 0x1d541d1511187ae 0x29141f185ca8747)))) (q (q (q (w 0xb3433843e39e5e 0x172e0da870b0982 0x1282889c3c50db6 0x231a2cdc58b0b36) (w 0x21e288ac92d0416 0x330e66182150416 0x3d7288bc73712ad 0xed44c551198636)) (q (w 0x447622084432237 0xc2c59a898b0879 0x22ca88ed11d060a 0x436686c88c10432) (w 0x10f4221830b1315 0xfe451b8438a23f 0x299c1938a36a243 0x448e1dc83490686))) (q (q (w 0x262c892ca370881 0x447c1de83ad224f 0x84451851298e62 0x3a8c12482a29463) (w 0x3e7436f8f809d47 0xc145d38a3714d6 0x28da5d3c3b921c6 0x3e06221843d07ee)) (q (w 0xeb462e8a371931 0x3ce40eb4c999f02 0x3dca79cc12f0152 0xcac1bf835d0386) (w 0x70e35c9029055e 0xcd27b9c3930de9 0xe3c3d250e38d1e 0x438c379512b8706))))) (q (q (q (q (w 0x44be22f8544a25b 0x3fda898c4150e4d 0x2f27fbc6b5082a 0x49489751338a06) (w 0x44d61268ec4a25f 0x104420583af149d 0x2a2e1398a8aa26f 0x447c1d583bb224d)) (q (w 0xc1c05a43ab8e6e 0x6b40da81c715fa 0x28405a511f8116 0x44e6029815aa24f) (w 0x3d2a531c13514c5 0x81c46a513b822e 0x5f4157513d9462 0x2bf40da81af011a))) (q (q (w 0x450610c88d2a27f 0xaba8a1c24d165d 0x37f28a2c40f0812 0x70a6fed0290616) (w 0x100421d83050616 0x2d7427385ee8387 0x102c81451479946 0x9bc053804ea053)) (q (w 0x452e161870ca293 0x3251cc17b1471 0x453644b80f3020a 0xcd2545c3251515) (w 0x3c428a7c38f047e 0xc947885151865a 0x2bf460782aea2a7 0x3c44353882e981f)))) (q (q (q (w 0x455e16b826aa2ab 0x3caa8accfef196a 0x5f4890515b84ea 0xc2c8aec1af2243) (w 0xc44049515f8872 0x45740d58439097e 0x245225fd12107f2 0x1cf45d35121a282)) (q (w 0x4506139910c974f 0x2fee1dc8bfb14a5 0x9347ce8a370545 0x28e60948a38a2bb) (w 0x110c8b0c30b07f1 0x28dc62b4f859f0a 0x41da62bc3bd075a 0x103c5415077a28a))) (q (q (w 0x3ccc5e781bca2c7 0xae419a41bd8d7a 0x451451d82aea2cb 0x459e67584209477) (w 0x190c5e7840f1c8d 0x2a5c8aa4e47905e 0x2f741828bc6952f 0x84c0b451699f02)) (q (w 0x2f3c321516b8262 0x45be2088f44a2db 0xbe3178ec1005d 0x26ac1ad82f3179d) (w 0x455613a91551e22 0x10628b8caaf1601 0x45ce1928b4521d6 0x2cd21d1c2bb0745)))))) (q (q (q (q (q (w 0x27fa8bac3251b46 0x1ce47d951778e5a 0x45e61248b489f67 0xedc4c18a4f097d) (w 0xabc58d840c897f 0x293e08e8156881b 0x22428bdc5e30941 0x1ac66b517d83fe)) (q (w 0x45fe33682ae99af 0x3ca460e8b49055d 0xa7c15182e315ca 0x460612680871e53) (w 0x5bc08781db1011 0x88421c518382d6 0x461e25c8672a30b 0x3ee07d83af0691))) (q (q (w 0x18228c4c7512049 0x127425986131dae 0x3b5e42d87050936 0x461a794c24d1e51) (w 0x462e31491878596 0xd241938245055d 0xc3466b518d8686 0x16342ce84a099af)) (q (w 0x22dc1df8900a31f 0x464e16d8714a323 0x40528cac6850e55 0x8948b45197806a) (w 0x19fc35a8fd6a333 0x45ee2f5917a9faf 0x255c8cdc73312e9 0x459e1ef9166a33b)))) (q (q (q (w 0x46c8cfc05702b1 0x468e22c8540a343 0x124424a84d908f9 0x469e33a8644a34b) (w 0x1caa8d4c67f08f1 0x18ba7adc1d71eb6 0x2b828d5c24f089e 0x1a6431551ad8d4a)) (q (w 0x46c6127844f235f 0xa8c14f82e30509 0x457c0e481ae850b 0x457e16b8ce28393) (w 0x42a433451b386a2 0x28dc2188faea153 0x3ebe20783648863 0x12828dac275037a))) (q (q (w 0x11646e751b78b9e 0x46e60f381569b9f 0xeaa8ddc17f0359 0x436421e43ab844a) (w 0x46f615b8ce2a1b3 0x46fe2318461192d 0x2f28d3c459234d 0x1af48da51c18146)) (q (w 0x1d36188874ca36b 0x44428e1c4790c95 0x10545ae511187a2 0x44928e2c6b50d02) (w 0x3e141de83ad07f2 0x2bf45164f858422 0x19b451251258b3e 0x4726009833ca38f))))) (q (q (q (q (w 0x70a1d2c2b70749 0xa8a0e1cc990db6 0x45c8dc51cb810a 0x473657e8708a373) (w 0x10f28e7c2370c55 0x86462b844322c2 0x41d683a826a98af 0x150a3c7c23b0f1d)) (q (w 0xb945354b1f963e 0x4746735898aa2c3 0x139c65151d38e4a 0x2ca28eac6db0e46) (w 0x7fc7bc4b2983fe 0x475e1c0833c9ef3 0xcf28ecd1051025 0x471c63751db8ec6))) (q (q (w 0x31be651841515ca 0x471e25e85630941 0x18aa879c21121e5 0x18aa884c6272212) (w 0x191a8eec44f04aa 0x30a447c51df8092 0x478e63588eea3c3 0xa828f2c32b1e55)) (q (w 0x1a0483051e7946e 0x47a63408642a0c3 0xa6a8f5c65b114d 0x9348bc8a371662) (w 0x311a7cec6191f3a 0x2f4a8f6c2110262 0x45b432351ef85d2 0x47c62348644a2db)))) (q (q (q (w 0x9d47e790e91e55 0x17444f551f3864a 0x41828fac1d7039e 0x418662e83bd1316) (w 0x44827e7cfcf21d1 0x25d2890c11d022e 0x47628fbc91b0386 0x2cc48f451f9859e)) (q (w 0x2bda8f4c6b5055e 0x45e417f4af78892 0x3f1415742ff8d3e 0x47ee4358b4c9f8b) (w 0x47f61ed8acb0846 0x469a8ffc1f31181 0x11743af51a784be 0x37343408afc8ebf))) (q (q (w 0x37363408dcca403 0x1f525aec68716b9 0x13cc2ff5203a28a 0x481e098816ca40b) (w 0x44062d585b52201 0x45fa8bdd17b19e5 0x45147e2517f8dbe 0x1c127e2c70b0cda)) (q (w 0x2382904c66b0b4e 0x1e3c19a520b8426 0x483e02a815aa41b 0x166c3068be3137d) (w 0x12cc42d52119b82 0x485611180bca427 0x2bf4384917f0e19 0x2d768ea8b5c8e1b)))))))) (q (q (q (q (q (q (q (w 0x1c128bfc3710791 0x9ec7d75213a426 0x19b48a58b489f5f 0x452e2cf870c9693) (w 0x130a90bc68117a5 0x8e419a5219811e 0x18645a49202a437 0x47ee8fd8b14a43b)) (q (w 0x63a7d7c6bd1f5d 0xbd48e1456f8ade 0x370a053c0ab014e 0x1aec68740ab8d62) (w 0x40ae192902a9a1f 0x2f2289ec1912279 0x8345cc4bc98e6e 0x42ae11490aa9733))) (q (q (w 0x40b22dfc5170b7d 0xc8c062502d8d72 0x10361d7840c818b 0x3ce25e0c7371781) (w 0xbb40534f398016 0x439e35190e6814f 0x70a8acc00322b1 0x82c0e441c38e62)) (q (w 0x25e0ef80968393 0x16941a186a90a61 0x3120efc3c50212 0x82466b40c58a32) (w 0x3ce624f8f3899af 0x12fa51cc0ed1471 0x1cf462b44bf8416 0x3f1657e8fc498af)))) (q (q (q (w 0x2c6288fc209223d 0x441c7a251c38e72 0x1947f34ca39946 0x487e1098dc0a20f) (w 0xaba910c65712d1 0x3f1434f86df22f2 0x1b742c58ed6a447 0x9d435e8e469daf)) (q (w 0x1a5c35183649c8f 0x191426f8688a44b 0x9dc02791490926 0x30bc51d514988e2) (w 0x3ddc33d4c2fa28a 0x489e0f981569eef 0x74a3dcc7b90ef5 0x47ec211522982fe))) (q (q (w 0x7ec1008896a3f7 0x56c028848ea457 0x17ac20a9194a45b 0x40ac5a29170a32b) (w 0x14143075171864a 0x2d741b88416a45f 0x2b948c64417a042 0x48ce32d88dca463)) (q (w 0x23d678c88f711e9 0x23de479865512a9 0x363a78cc65511f1 0x31ac47c4d8f900a) (w 0x41b48d38718a46b 0x27544cd85b315e6 0x468c323506d909a 0x162c2e8860ca347))))) (q (q (q (q (w 0x3b1e2808ec6a46f 0x48e6475865b122d 0xd7a91dc3db20d9 0x3291ec6990d4e) (w 0x28bc4aa523f88e2 0xd941e78718945f 0x191c32286a70cea 0x2bcc2a18459021e)) (q (w 0x16cc35e899b13aa 0x18ce3198540a483 0x33fe3618cff02ad 0xaba921c64d1185) (w 0x24ea660cae51982 0x257a922c6590c9a 0x257e92289390ca6 0x1c22922cc8912c1))) (q (q (w 0x170c80052478d3e 0x1a9c19591e8a493 0x492e13a840b1e56 0x488a926c2f30379) (w 0xf3c8435223a42e 0xa941c18814a10f 0x9b47b7835ca49f 0x46bc37f87031982)) (q (w 0xf0c192824d0c5e 0x21c49e43c3a286 0x131c3fd47039156 0x40342ff87751edf) (w 0x494e24185fea4a3 0x44c4dac9b502ad 0x14845c052558a32 0x264e4c98156a4af)))) (q (q (q (w 0x201a92cc11b006e 0x1f263e4833d0482 0x108a92dc11b0a85 0xa46e9525da166) (w 0x18642258ad32212 0x49863548bfea4bf 0x11540838535181e 0x182a931d2031c0a)) (q (w 0x1abc4b852658a0a 0x3d42908a6ea4cf 0x43d603690f4a4d3 0x49ae13e84710282) (w 0x3e62936c40123a9 0x3e662d585b30b6a 0x49be47f8dd11209 0x27d21b1c36302ad))) (q (q (w 0xa46255271a0c2 0x16942258ad32212 0xa429b4c4b8c32 0x10fc1848a6aa4e7) (w 0x44068808974a4eb 0x49de2ba8fc10bf6 0x1d8c20f828f0679 0x439a147c6c310b2)) (q (w 0x1b6c4ba90e78b66 0x49dc14783810e12 0x284c0ae8157021e 0x213442b878313aa) (w 0x49de48486c310b2 0x248293cc11719fd 0x31941ef85a513fe 0xe4469a912b1172)))))) (q (q (q (q (q (w 0x44c3ab83810706 0x5740ab805b051e 0x1b0c42c87832192 0x33ca4ffd27711fe) (w 0x3f042fd88fd0b56 0x1b6c42589ce99e7 0x1c2416587049097 0x15d442588fd21ce)) (q (w 0x233c087920319e6 0x275450991b902ae 0x216442688570f06 0x499c4ff88eb0d86) (w 0x17ec2d9910093ff 0x33ce36188571426 0x1c22895d27112e9 0xffc3ea90e7077a))) (q (q (w 0x55c087912b11c2 0x2164426878313aa 0x49c447350e78d86 0x15d4873892ca257) (w 0x499c93c89ff19e6 0x439e28b8af299e7 0xe0487d91f918b9 0x43244408bf923f3)) (q (w 0x21643c187631ef2 0x243c47588ff0d86 0x27fc93c8cf311a6 0x80449649ffa4ce) (w 0x231c1df927499e7 0x355293bc3ff111e 0x49d4384884d079e 0x22cc2d983bf0d86)))) (q (q (q (w 0x3d1c93b912b10f6 0x7fc0f481db19e6 0x43ec5fc4cf383ea 0x33cc48788d31102) (w 0x8040f481ff03ea 0x1caa4ffd26713fe 0x23342d584130cfe 0x215c5098fc10bf6)) (q (w 0x1af445d84a10d86 0xd7c4f581d297f3 0x55c2fd810f0b56 0x216442b87831426) (w 0x76405184a093d7 0x1af42fa89eb046a 0x21643c18157021e 0x215c50985fb0b56))) (q (q (w 0x24cc77e890c83b3 0x7660ec83cf0826 0x16942c785b317f2 0x15d437c85fb0b42) (w 0x216442b8a130fbe 0x3f148f042358d86 0xd7c37cc2a90d46 0x47824f5c6bd0faa)) (q (w 0xb0c7a64cf38cda 0xd7c3518cf30e16 0x1d1a6aac6bd247a 0x8d49018d550826) (w 0x55c08789ff0bea 0x1b0436188590f06 0x499c93c88e124ce 0x3f040ec88b4846b))))) (q (q (q (q (w 0x15d42d085a50b1e 0x216442b8a130fbe 0x49e446788ed0d86 0x1be637c920283b3) (w 0x1be637c8a110e8d 0x29ea6aac5f50d82 0xe442118337079e 0x43c0ec8d55116a)) (q (w 0x1f7c3c1876302ae 0x23b446786c310b2 0x49e44ff823511d2 0x34320ecc6bd24ce) (w 0x478211ac5fb0b66 0x336c53dc93d1896 0x3f0c2ff4cdb877e 0x1d642d984991aab))) (q (q (w 0x231c68685790afe 0x44c11a8cdb1dfb 0x43240ae815700b6 0x266c4ea8a131ef2) (w 0x216442688570f06 0x49e4374865f0d86 0x27fc0ec88f90836 0x312c91c41d9a4ce)) (q (w 0xe041c888b90412 0x336e47f88eb051e 0x1be20ecc1d91235 0x3d1e36085a50bea) (w 0x113457e92610a69 0x22c0838923036a 0x4ec0ac800d00ca 0x1e0c7a3810f0282)))) (q (q (q (w 0x23542d286c310b2 0x8040ed8b4b1106 0x43d27a3c1ff03d2 0x29ea87ac27d08e2) (w 0x2b4432350fb83b6 0x42dc006827d013a 0x42de5c286bd0c32 0x43ea895c31906c9)) (q (w 0x7647a383bf0cbe 0x231a4ffd26713fe 0x23e40ec89ff03ea 0x133c83d41d99236) (w 0x43a413d912a93ff 0xe041de8c5d066e 0x7644554f478d7a 0x165c28690d483b3))) (q (q (w 0x25744738943112a 0x23041c8828ea0f7 0x43562cb85a5124e 0xd7c1e782910849) (w 0xe0435e87090d46 0x43c86a892d051e 0x21643c1815d0fbe 0x33cc60442918d86)) (q (w 0x108c80d8a50a1f7 0x165c87d83810596 0x23b446788f32406 0x1af408781170522) (w 0xa4636188590fbe 0x43d44008b8515ad 0x239c4a18895119a 0x104c4f548958e8e))))))) (q (q (q (q (q (q (w 0x225451688db1182 0x4354881828f0722 0x83453d48958d82 0xa3c1c888c711c2) (w 0x22543878747125a 0x497c49448958d82 0xcf44938923047a 0x17c44a8381051e)) (q (w 0x1d8c08b810f0cbe 0x1b0c42c878302ba 0x497c8f0428f8522 0x76414788f88523) (w 0x2202147c90924ce 0x197c02f891119b6 0xa3c47588d3121e 0x1e0c0ae8157022e))) (q (q (w 0xa3e93386c310b2 0x1a8c1b08cf306f1 0x302492387090d42 0x201a1bcc5970d7a) (w 0xd7c1e7842105f6 0xcdc19e83190476 0x43bc4ab83790702 0x1af442c87630fbe)) (q (w 0x169437c4379925a 0x1be636088db1182 0xce47e2823d12c1 0x9f41b083190d46) (w 0x2340da8107001a 0x1af490182a9111e 0x2164440c763170a 0xf1c4634895918e)))) (q (q (q (w 0x165c4709203112a 0x76c0fe81f30df2 0x43240ec8379125a 0x45c36188590f06) (w 0x2256933810f051e 0x1c2c1608c150169 0x2741b086a30d4e 0x6d4083800d04fa)) (q (w 0x27ae5c283c7011a 0x165c901887f116e 0x241446881fd03e6 0x43c08b88951202) (w 0x1af414781db03b2 0x220c7ec8fde912b 0x46e40ee89271246 0x2ffc57e4a5183b6))) (q (q (w 0x41c29a81b50d52 0x38142d2844d0116 0x236c44488c1126e 0xabc1638f4c94f7) (w 0x1c2435186df17fe 0x2b5e2cb8c09248e 0xc7c4e092490a89 0x2b5c1c083370d26)) (q (w 0x1d8c318900720f6 0x29ec426899b10b2 0x21ec7ef88d695af 0x2b5e53d859715ae) (w 0xde456b81f31259 0xa3c0ed81d914a2 0x16c02f80652192 0x21643c1889502b2))))) (q (q (q (q (w 0x22021bcd2670d86 0x480c1e3859700be 0x7cc37c88c711c2 0x42b237cc1db10b2) (w 0x24a4305823d0b56 0x220c2cb925f0a1a 0x2002440c9271246 0x6d2528c00d020e)) (q (w 0x3456bc08b020e 0x165c5288bc519b7 0x33ce266900094a3 0x1a4c18f89c10a8a) (w 0x22f492f88c29e9b 0x50409d8a509fb3 0x235c92f88dc94a3 0x8f41c08fd914a2))) (q (q (w 0x29ec7a68339066e 0x22048dc81f30df2 0x266c3b181d906f2 0x432414781db109a) (w 0x56402d805f00ca 0x1b0c42c8783112a 0x33221bcd2670c62 0x16ac4df85430a2a)) (q (w 0x165c28688d10c16 0x2414481887f2372 0x19402f83791202 0x1e0c0ec889502b2) (w 0x1b0c426899b10b2 0xde614781db24ce 0x165c35e89eb2405 0x71c80280b68df3)))) (q (q (q (w 0x41c02881ad02fe 0x43c70281590116 0x233c43e88b50df2 0x46e40fe81f30b2e) (w 0x7641bc88ed11e6 0x499c36188590f06 0x1d5a147c28f03b6 0xa3c48d43798476)) (q (w 0x1be605181d6851f 0x2e1466d48818bb6 0x29ac13d9224912b 0x255a479c43f0e12) (w 0x3d1c47949eb83b2 0x3024336923294a3 0xff41fb8c5d055e 0x43c08b8a5107fe))) (q (q (w 0x49d2535c73d0b2e 0x222a53dc73d0b2e 0x43a2031c06324be 0x3f7c53d89390cda) (w 0x8f41c08c0900c6 0x16c7a68339066e 0x29ac0ac806500be 0x432439e85970c62)) (q (w 0x47d490880a680c7 0xefc62e8faf0d4e 0x45c46883ff11e6 0x165c35e8539021e) (w 0x3f7c43f488b8e7a 0x564032805f1206 0x1cf42cb80631116 0x29441ff88ce80c7)))))) (q (q (q (q (q (w 0x38e2445c10f022e 0x1cf42cb87090d42 0xdc242900091e7 0xc7c4e08545099a) (w 0x12161c083370d26 0x2944702800f11e6 0x1cf4445863107fe 0xf3c93a48f38b2e)) (q (w 0x22d42a183bf131a 0x7940ee85c510fa 0x55c0ac88f3119e 0x23a493888fd1116) (w 0x21643b1878300c6 0x1b0c42689d51336 0x21ea031c73d0b2e 0x55c08b88cf00be))) (q (q (w 0x76c10c822d02ba 0x21643c189eb00c6 0x18e14792670d86 0x110a0f2c41b23f1) (w 0x55a43ec43d22c2 0x79443e81db2242 0x245486485970e7a 0xa3c03188eb11fe)) (q (w 0x1b0c42c87830ec6 0x18e45581d924ce 0x7665d085c51bb9 0xfd20f2cf6112f1) (w 0x28fc4b8428f854e 0x222e793829c87eb 0xa72467c2e5055d 0x246a475c2c70582)))) (q (q (q (w 0x3ebc5e748f387ea 0x491c3518643105e 0x23f613a86bd0e12 0x23fe13a86bd1f41) (w 0x48fa49cc3e123f5 0x1aa4196882f1c72 0x363432149eb8d4e 0x1c2c0138fb494a3)) (q (w 0x8340838fb1036a 0xb1c14d4a6b8b2e 0x1a8c21790e90e0e 0x326413a8f1106b6) (w 0x23047e088cc8e0f 0x209a53dc5750b4a 0x8042d98ba18aea 0x489c840842299b7))) (q (q (w 0xbe46ca4f4d83e6 0x25726cac42702ba 0x55c100841d0e2a 0x2f3c1799225021e) (w 0x1b3c321882f0cea 0x1af453d8709248e 0x275442c878304ea 0x29ee42b8a13109a)) (q (w 0x23045a58bf91165 0x12f42ba85a50b1e 0x29ec36d8a250e12 0x21643c191b90722) (w 0x2e5447e4a7b8d86 0x1c2492386db105e 0x80446088db0b4a 0x1a4c11b8f4d1b2a))))) (q (q (q (q (w 0x29ec19b833d0632 0x1d8c3ef82750d7a 0x1e0c8dc884d1336 0x381247ec6c310b2) (w 0xc1c7d7829d00ee 0x230446d888915fa 0x3d346ca820103fa 0xcdc19e8319046e)) (q (w 0x1d8c8dc88fd0702 0x1b0c42c87df0f06 0x24b448482750d7a 0x29ee8488d9491fb) (w 0x2fe61c88f151e99 0xa741608b690e15 0xce48f4867f046e 0xc64353832b1356))) (q (q (w 0x39a26cac6db04ea 0xd94868840b11d6 0x1c3c13a86bd1b2a 0xe0453d48eb8db6) (w 0x574087805111d6 0x9d45fc820102ae 0x1444754d958d7a 0x3c560ab815d021e)) (q (w 0x23ac44a86a71829 0x236c13a86bd1e3e 0x447a44ac8c10b4a 0x2254702810700ee) (w 0x3c540ed81fd1112 0x225646085a511b6 0x3fdc7fa86931b9d 0x22541c08afd066e)))) (q (q (q (w 0x2fe46ca88db1182 0x1e0c3b1899b2372 0x1b0c42c884d0fbe 0x225636d82750d7a) (w 0x23ae30c824f16dd 0x1b043a388951211 0x225603188f311fa 0x19d432289ab16a1)) (q (w 0x1a344c68713079e 0x266c35e85b32482 0x21346858b5193aa 0x225449382750d86) (w 0x225603188f311fa 0x1c2c0e6869f1c8d 0x97416282c70362 0x29ac21282f9053a))) (q (q (w 0x1af41b291b5079e 0x222a0d8c20d04ea 0xce4417823709c6 0x9d418c86a71356) (w 0x165c0d888c6839b 0xe044708051039a 0x55c0ae810f14f6 0x1f7c3c18bf92372)) (q (w 0x9d436188590ec6 0x1a7c52841b18d7a 0xb1c162870b017e 0xc3413a86bd053a) (w 0x222c0428f6a9117 0x46d47d7888f228a 0x165c13a86bd06ca 0x23f603f800c9117)))))))))) (q (q (q (q (q (q (w 0xcb40e68c1511fe 0x231a0e6c6bd0d4e 0x2fe47d7888b15fa 0x1af413a87df0f06) (w 0x1b0c42c8763039a 0x130405b488b8a72 0x61c0e38671200a 0x61e36f837f0e16)) (q (w 0xc1c0508e170539 0x21e47a98187055e 0x9d400688eb14d6 0x3bfa0c3c13b0282) (w 0x4ec0069145048e 0x165c0c341c78282 0x340078485038e 0x50409d815900a2))) (q (q (w 0x266c318888b021e 0x1f7c3c18bf9109a 0x1d8c0e686bd04ea 0x61e29c86c310b2) (w 0x23820e3d24d2071 0x1b0c42c87832372 0x6c40ed81fd030e 0x22cc1659200830f)) (q (w 0x1b6c39790070e0a 0x2fe42cb8187145a 0x1f7c3c187632372 0x9d435e86c310b2) (w 0x12e40ce8534830f 0x20bc17a84e5039e 0x1a9c35489ab2036 0xf1c57e91451f5e)))) (q (q (q (w 0x6762cb8275041a 0x37320c3c1871211 0x165c39791251096 0x23cc0c3892c8363) (w 0x406a0c3c89500c6 0xbd635186a91922 0xe561c283950f49 0x12161c4839b0f49)) (q (w 0x1c1a260c4af08ad 0x1d8c0ab810f1e8e 0x76c36188590f06 0x49e446844e59932) (w 0x32640ed8c5709ca 0x2fac0ac47078e7a 0x1e0c3b18051039a 0x1cc421888590542))) (q (q (w 0x9d435e84e50d86 0x70e83081c2839b 0x24144868b511c95 0x1c1c13a8539039a) (w 0x18c29c81870386 0x1774651406391e6 0x61e36d86b50e5e 0x5e2031c0631235)) (q (w 0x45220bcc55f0f0a 0x22aa0e1c14100e6 0xcac1b2406380c6 0x9d45a841cd8816) (w 0x139618e83368863 0xf3c32586a71e55 0x287c4c684590cea 0x266c4ea85430a8e))))) (q (q (q (q (w 0x2fa42a0455f8d7a 0x1c1e38c898d0cea 0xfac1f2905b20e9 0xd3c1a88fe71d26) (w 0x1f0c3c187631336 0x296c3618859109a 0x32fa445c11d0636 0x3ffc3618675207e)) (q (w 0x267485c811d13aa 0x165c0c34895823a 0x39048dc890511a2 0x243472a88f3823a) (w 0x22547254a519202 0x222c5f4c90107b6 0xa7a445c2870c62 0xd447f3825f00a2))) (q (q (w 0x1b0c42c87c30f06 0x47418d8a5b046e 0x222e031888b14a2 0x150c0dc819302f1) (w 0x9ac28c80c50f2e 0x15c02e8369202a 0x3f9c0ab8e9305ae 0x1d8c4cd903506a2)) (q (w 0x213442b87c30f06 0x47418d86c310b2 0x24003814c818b 0x142c4df809503ae) (w 0x31740508ba9016a 0xc4493a83bf077a 0x405204ac5970e7a 0x3f742a181798a32)))) (q (q (q (w 0xfac04a89051f32 0x234443f8895079e 0x15c02e806103b6 0x3f9c0ab8ff900a2) (w 0x21343c1899b13aa 0x4741a5853910b2 0xa1c062888b0836 0x241204ac63100c6)) (q (w 0x49c445b859703ea 0x1e0c48681571c1a 0x3143618859012a 0xa1c031811d0c62) (w 0xda485840959116 0x3a4c16b905b056e 0x266c81a83511fce 0x21343e187830ec6))) (q (q (w 0xc6c52d86c310b2 0x1cf490840c5823a 0x3f748d38a1e8327 0x24147cc81b9a0aa) (w 0x3fe40ed88d10326 0x1e0c4cd89d502ae 0x4743188859109a 0x222c36181938836)) (q (w 0x18c14380c51206 0x5c204ac0950c62 0x12840fa91d524f2 0x165c2c785a1120a) (w 0x1ad47069271116e 0x31404a890d0e62 0x18c31882871116 0x296c14580c4812b)))))) (q (q (q (q (q (w 0x2d1a0b8c11d0636 0x165c486850d1e2e 0x76c72088f3120a 0x240a145c11d02ae) (w 0x3f9c0b889010326 0x18c442c87c30f06 0x1cc48308ba48327 0xa2c4808193121a)) (q (w 0x441c02f890310fe 0x55c0ed817111d2 0x21343e187831fce 0x18c404a86c310b2) (w 0x2de2031c063023a 0xfac0bc409581ea 0x266c7a08fdd0a86 0xac42134171823a))) (q (q (w 0x6e20bcc38f067a 0x16cc08e899b13aa 0x18e03192668327 0x48ea0dcc59724e1) (w 0x27541ed85b3131a 0x18c455428b909a 0x27544c6906c80c7 0x151a43fc5b3109a)) (q (w 0x4941a8888b807a 0x23462d291cc916f 0x1442474c72d1631 0x23ce25784d9200a) (w 0x1284480c4dd0c95 0xf1c25788f31662 0x1b7429a8fd10c1e 0x484c1d9869f0d42)))) (q (q (q (w 0x8342cb860f1fa2 0x187443148f38d7a 0x23cc46e490381b2 0x1282479c9171186) (w 0x40840de490589b2 0x38140ce490d9172 0x294648e88e311d6 0x3ccc47f804b1c8d)) (q (w 0x246c4708b198c32 0x12825a3c47f0e1e 0x1144323864309c6 0x1b7c36e85351662) (w 0x2de630c86970d42 0x1c24486820d11c1 0x18645a48b4716f2 0x11fc2cb870f11e6))) (q (q (w 0x38c06c853911e7 0x2d1e2e285ab00c6 0x22f446b820d1631 0x165c4318eb91222) (w 0x14e44818b471753 0x18c071870f01b2 0x27225a3c5c50b56 0x1694537853710ba)) (q (w 0x23ac702921c90bb 0x230446d85a510ba 0x3642e28b47122a 0x416242ec06301c6) (w 0x1a7c35186cf1a96 0x1b3c4cd89d51a46 0x2d1e06c88629393 0x2d244868b790e11))))) (q (q (q (q (w 0x2882486c5970c32 0x3ccc81c84590cea 0x28844df88d29443 0x1b0c426899b13aa) (w 0x2de4384920914a2 0x165c30c8b4911e6 0x38c4818b47121a 0x14e403180d90e1e)) (q (w 0x240e2cb8b7891e7 0x235c79985490339 0x24344798ba91222 0x240c384870f01c6) (w 0x3ae429c86191692 0x18c06c8597168e 0xa7428f8db8833b 0x138c1748c150942))) (q (q (w 0x3ccc81c81bd11fe 0x243a0dec6190d7a 0x6740de891d1c5a 0x48241d98b311d72) (w 0x243448187090e0a 0x14e45a386191692 0x18c071870f01b2 0x14548d1419d8b2e)) (q (w 0x216c25c85352012 0x272451085a50e0a 0x1b0c426899b13aa 0x256446086bd04ea) (w 0x38c06c819d122a 0x231a0cec85d00c6 0x1a8c5ff41bd81c6 0x3f443078afd2426)))) (q (q (q (w 0x478448e88e3041a 0x497c91a43b38b2e 0x83415492628a93 0x152448e88e32296) (w 0x165c06c81bd0766 0xece03185c50b56 0x498a307c4510941 0x1dea42ec597041a)) (q (w 0x238c08b900b0abe 0x194154827b10ba 0x24bc49f88fb2296 0x2d1c92f8549123a) (w 0x255c03183b3037a 0x10c448d419d833a 0x6744b886c3109a 0x1aa45ff8fc4833b))) (q (q (w 0x47842d28a6f0d42 0x24b471688e101b2 0x25c448d80e3118e 0x20020cec063033a) (w 0x115c7da41c38386 0x3ec40da80911882 0x83457e8c0f14d6 0x14e458c8f6a8123)) (w 0x16ac0de820d0e1e 0x767 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1918587496001439842308),(14,515044718053547161499015979150),(23,76170776127303093832450181),(28,4685909879624235917343),(49,9335092931777203462164),(72,5132014198391981572194925513253012),(74,8117414157133750182035),(75,5801001902343641559859117187842065),(76,26296534901074886576562205),(83,609136323133382041685091147919),(85,139104932864215),(86,113260906021007),(92,62870636553997930703454343),(98,299612320325443395514253123604),(106,100067639189659),(117,1139516820879220884),(124,5903665252851260727429),(125,815247201072816281),(144,12617996332616565121031),(147,16321605477540953281576964),(184,68623971400984126681762589449790734340),(185,136905708282049),(188,96725429056282854917668884),(195,9408979015306290364575),(201,124830113842983000930181145),(202,1825617434191872281639170223775790),(206,2854839792377997333215814825738549172818583577),(216,9408979015306290061469),(220,1148557008704381121),(222,85765463941141),(223,1724914395572043808),(224,26296424243129542303277076),(225,5152358506811170713003846679126164),(227,9371986446865275478185),(228,544751954893100694286822989972),(230,77078097640790622163222678),(232,68010268423848631332905102),(236,115465033918148489311936534),(239,16980025501),(242,7748727296357748973130680961056790),(282,871587465716047383480655937568),(305,143617668984422448746939432964),(319,1035946123473518759),(322,8486322021958314688646),(325,113949781466451338357907511),(326,84626615338612293112111126),(327,38083487868852574695555102),(328,76473081499807778270937209),(330,1008912431551160473),(331,711654512695975969),(339,220455974060076),(358,8744747577974843482260),(364,1396146124410445839),(366,120960038019220),(368,128452426897000134244352014),(378,1153060608130384051),(383,9335183030709866799254),(426,215426352397781691466688806934),(429,104465886920854),(433,1589788262325731348),(438,15237452002731642806327),(439,126035017979635242799349786),(444,14942101413027458990086),(445,2040023),(446,1108009767241474203),(454,1711436584052023325),(458,1819489987679600669),(465,32945590042491546430193692),(466,37479061866046405432614940),(467,37478951172067865758367772),(469,1148541612990996637),(471,103915996954781),(473,21102938995056048631944399599423734863484741165077),(481,9335083933376122888361),(486,9408969986663605567636),(497,1947346557761733558664032065798188),(506,1499256),(508,106115691282591),(517,140200551833772),(518,9408654724793481027741),(523,348491518001465396523464460059961254461596),(524,76775866208404963610247316),(527,544971293066657824),(532,1148557006153900192),(536,124830114095224165166227543),(546,693269394247027544480156811270),(570,999917328669073543),(573,1035941177416278183),(578,1819487788119474205),(588,224306412503116),(597,14020088513049064480837),(602,554659404659050867546205044872),(605,7564052382712339865754),(607,7121258456903845126292),(608,1026935627428962436),(616,68629144009654251201440942259461283910),(618,968384434159108228),(619,9445602263833949479057),(626,1387141674538803220),(647,85766269542453),(653,1751949738842415122),(679,122060220711062),(682,1148536115969646727),(686,1801492083522560018),(687,1022608294668062850242652594198),(688,124826092304153396034289690),(695,1004404982089474194),(707,12839492372788973019164),(717,139103322218702),(735,1540281106178498585),(741,626473226154834526316784754836),(775,125908712800453),(779,224307217989731),(783,1022576255403432186992226877477),(790,71335072983970160288530573),(793,12618072902607129206866),(799,619042261483807790925434208406),(802,130857387475110),(804,1031423831812808851),(814,1117002666804551721),(842,1878068121400131634),(855,2040039),(868,139104933036225),(885,11806479192865621934111),(892,67103020796430335752716433),(897,92917927051288),(899,63477573991950504935607605853692813374),(902,9445872502353861918877),(904,562214267069036816479660004715971211501590),(912,77380661420849021262217422),(915,1153061708313116862),(916,7896021713497137275014),(921,17114800353),(933,213856219611140),(934,58337607596429223751049361),(935,216055242866692),(936,218254266122244),(937,1860020734655873062),(938,213858904293420),(939,222652312633348),(940,224851335888900),(941,7748447747163028619411),(942,15385147558008749203476),(943,314467903397401870129397424169),(944,3449175),(945,3547445),(946,1153027620096827559),(947,21762140573662811898560516),(949,3350799),(950,3547409),(951,216057927548972),(953,3252501),(954,12987079838376621506589),(955,3318037),(956,2629943),(959,99517413433477),(960,3514649),(961,3547417),(962,3219739),(963,3318043),(964,30224768984008543076139012),(965,3547423),(966,3318049),(967,6287861431433450082987026082316294),(968,3219749),(969,3252517),(972,3252519),(974,3542193746400837730332),(975,216060075294796),(976,217707194990636),(977,220458121805900),(978,222105241501740),(979,224854020571180),(980,222657145061452),(984,1265544484197122068),(985,37783433305389451108917273),(987,2140029502323630850052),(988,1265541735216627734),(990,3137847),(993,3547447),(994,1824007332880343058),(995,623996741465658408674327396512),(996,762601591975086493424551100422),(999,9408947493957323702462),(1001,3350847),(1002,1040435979809554582),(1005,4612230989720118878237),(1007,3547457),(1008,3252551),(1009,103366375415956),(1010,218259904036963),(1011,3318087),(1013,3514697),(1014,563017031751532604),(1015,1837518131762454546),(1016,217709342736460),(1017,3318097),(1018,3318109),(1019,69521167673649411661299865),(1020,77077544414117043620905126),(1021,3320778767723590647824),(1023,114856402354971227422957628),(1024,1139534414272954502),(1025,1134992872366907445),(1026,125357748330537),(1027,762589200042650530362150666244),(1028,29319919527919614859411478),(1030,9445881522749001547998),(1031,3514711),(1033,762589200042650530363560067078),(1034,6247229764068414440926157362839558),(1035,2515249074903823188992562502352900),(1036,125908041670792),(1038,12618036865013211799574),(1039,8412530547011919970441),(1042,1107989974220185750),(1043,544988887534764064),(1044,103374594995273491332653087),(1046,1040455772025577638),(1047,1040455772025577641),(1048,3416421),(1049,3383655),(1050,3481959),(1056,1724912745834758166),(1058,4686035992508094652447),(1059,68916889154720540321357977),(1060,140202833862860),(1061,1153061709319733421),(1064,3121529),(1065,314473646016451012195346997273),(1069,9445872513899271258316),(1072,29319919505397767626555414),(1073,1153060608130424980),(1074,11806208974138261053457),(1077,3137857),(1078,8523422693281852891271),(1086,9445872497404247769248),(1087,113949781466451338357882935),(1088,68009715161141307633746065),(1093,12617996332613679366151),(1098,1022608292601824830011570839577),(1115,103374594981762691779411975),(1127,105015844151468),(1128,1153060609606402205),(1140,140204713124071),(1141,127008962322565),(1146,126459139391609),(1147,1035951070872805472),(1150,905316443633033350),(1151,69823804974946435258982534),(1152,74357461319990176701268134),(1153,626473528497010447154752594068),(1154,119860794851527),(1180,314465182133594508309072961556),(1199,126459139653753),(1213,9298163434072474353694),(1214,19647258425752038611853334),(1215,12618036868861838114889),(1216,12618036870511105556559),(1217,846776247090651269),(1218,1720444885033271358),(1219,14093884498192558907423),(1220,6383316631413488566420),(1221,140200686117036),(1222,1720444882952806462),(1223,110511187443849),(1224,9408852908468268966048),(1225,28412966809682178847457300),(1226,28412966809682178847457288),(1227,12618009843414641926166),(1228,1148536116574019785),(1229,3383639),(1230,3383607),(1231,18740379584583234373206036),(1232,14093884498192760234015),(1233,3416445),(1234,14056855885013754445856),(1235,37783433323428041827393568),(1236,1108016365720461478),(1237,130857387319462),(1238,8744707058774215925929),(1239,1153061708313116883),(1240,837758051981418645),(1241,544759509646406076895413289100),(1242,28412966863725374375903252),(1243,13023973324872827199510),(1244,12655038443398636167190),(1245,74959046136860937992806449),(1246,1013432525530955935),(1247,123710025072799),(1248,1540282755446104086),(1249,86321663099012),(1250,120960373203078),(1251,16846127252),(1253,1396149973036736534),(1254,11437373172956055117855),(1255,1153061709319864540),(1256,1148539965200285846),(1257,140202162249881),(1258,3383679),(1259,38388006873161902319960095),(1260,56826191963905616159858828),(1261,716156463526068356),(1262,87421443301508),(1263,1013428127551529110),(1264,115462211010693),(1265,115462211281029),(1266,11363464594523139842073),(1267,11363487112521276694553),(1268,11363568183911840456729),(1269,8523386664485035335849),(1270,12618009843414641926169),(1271,1013397337601654920),(1272,869282149525799048),(1273,3137657),(1274,1148557007965921468),(1275,120960373399705),(1276,1715907196182986784),(1277,192970331111500),(1278,77076142159802075190575246),(1279,33551012250551835888664620),(1280,1148557007965921461),(1281,29319919527919614859722784),(1282,38387896273767753061204000),(1283,1724931989905735712),(1284,9408852909568585900192),(1285,17114833145),(1286,1400652473018236948),(1287,1148518521434792086),(1288,1148518522240098454),(1289,3514721),(1290,29319919527907518889558048),(1291,1445708813008764960),(1292,19647332235247982129479712),(1293,968378385771675798),(1294,1040449725517078678),(1295,115465033918161135642271766),(1296,7748727289405724817838123871092823),(1297,120960373596361),(1298,1153061709319864508),(1299,999917328266420359),(1300,4686036011202409668663),(1301,8301741982433502462088),(1302,1148557008301686972),(1303,1035953273654157408),(1304,869283249036443676),(1305,84122639171612),(1306,135802303979668),(1307,106115355779241),(1308,67103500276667713489936531),(1309,549700692219197856098387468438),(1310,1387138925356941332),(1311,2039991),(1312,1116976830227611700),(1313,10268876852),(1314,3320765255823988736044),(1315,17181909207),(1316,103366241001619),(1317,12617949331),(1318,12147925126),(1319,10330568524683647590420),(1321,9445872513898734166197),(1322,9445881489758954447001),(1323,3088693),(1324,2531449),(1325,544965795038658580),(1326,14765711508),(1327,1148522370866495638),(1328,5829855722268025618455),(1329,855784545856987271),(1330,869295344739147911),(1331,77078355922228152618000549),(1332,140754468380829),(1334,2576175533993503016825790451154975),(1335,139102315061396),(1336,121510666289309),(1337,14832746653),(1338,112713432350856),(1339,105015844151461),(1340,3416373),(1341,435612610616132115422792332304440208072724),(1342,120959433678995),(1343,112713432014995),(1344,100617327526020),(1345,855784546259771542),(1346,1720444883154198590),(1347,116010759012502),(1348,9335052421375286984858),(1349,9408663735840825065607),(1350,17114800321),(1351,140204712927420),(1352,9445881507353287975065),(1353,1153045214363123867),(1354,1040442026653720711),(1355,8523301086195570884740),(1356,119860861976724),(1357,9224371956933029240979),(1358,869294245496037512),(1359,115465033918152339079282710),(1360,968358042658717828),(1361,118207768879236),(1362,11437553330685045284895),(1363,109957673000977),(1364,689133764974657566),(1365,968374537145335958),(1366,824242854582861956),(1367,100615582834820),(1368,1040445326731427912),(1369,215421214167891416914290016281),(1370,1144052860663341242),(1371,14020097521897922011165),(1372,130306960736462),(1373,9076816019291618558130),(1374,112713432014996),(1375,10268876934),(1376,905311496300576913),(1377,1711489367120257146),(1378,135254830145686),(1379,11437553318590417354790),(1380,869298093920936096),(1381,38385793119740276106379296),(1382,38388006873149807692054560),(1383,720662262310830213),(1384,5152286701149998147341654684778638),(1385,125909249630372),(1386,14161658060),(1387,8117414157133615865989),(1388,83023128215684),(1389,711652310518341665),(1390,4095636601008770613294),(1391,1031427681043259565),(1392,1135033015347019972),(1393,1135037411916849288),(1394,139100905971886),(1395,115461875015701),(1396,38388006895683748747452445),(1397,37783433305411993916112928),(1398,37783433305410893599178784),(1399,1387141674270367780),(1400,100617461989524),(1401,12618144956902162448454),(1402,792726454156796037),(1403,1139536614974398665),(1404,11806488200064608370720),(1405,1396149973036736550),(1407,38387896215219308503482400),(1408,1148518522441531542),(1409,9224412492627606724791),(1410,1540298698834763846),(1411,936859236566179973),(1412,100617327853740),(1413,11437553318590417379366),(1414,1711437685778513980),(1415,38388006895662307465281567),(1416,37782916796576829731733536),(1417,4612235510912603635741),(1418,19647332235247982129446932),(1419,1544788004811014176),(1421,140204578291884),(1422,37783433354935644885319712),(1423,28412966863738020437475350),(1424,28412966809694825110355993),(1425,1153027619291390109),(1426,693320777948306258237874970632),(1427,1585381974309830688),(1428,10330613552982870114321),(1429,945824577910268267328631742508),(1430,109963310866579),(1431,103366375415972),(1432,1040433780048076967),(1433,66497856896837421320347788),(1434,106115557138606),(1435,1445724207111176252),(1436,141304358969468),(1437,141303955308668),(1438,75566055071195379098968221),(1439,9408830389920510238877),(1440,1031448573240516772),(1441,2531609),(1442,99517749108884),(1445,864776896871931929),(1446,1720444882952634419),(1447,12987070831177568067609),(1448,124830114095222515898785879),(1449,77078245480485829578571935),(1450,58337681405923517195919520),(1451,10330424401798990340103),(1452,927853684095951003),(1453,1261089811427696662),(1454,77380661434359820144066734),(1455,6715326459403781218327),(1456,10330505461644010881029),(1457,139644487065687),(1458,1396146124611698710),(1459,14093623317),(1460,16980353230),(1461,139102315462804),(1462,103374594950228148538884118),(1463,125909249327237),(1464,108312969494662),(1465,38388006873149807557795872),(1466,9408965508355497320607),(1467,10330415389651463372805),(1468,626473528497010444405973524628),(1469,1711436584052031539),(1470,125908846542981),(1471,1126035161940942995),(1472,63475173286816934754680979),(1473,100615985537171),(1474,824246153520529555),(1475,8523260544995784310824),(1476,7674552683927042113669),(1477,66499000599473590939918484),(1478,87971199107093),(1479,37783433305411991298629661),(1480,9298023808193998979227),(1481,905316444572688532),(1482,1540340484101824594),(1483,255035295425001063863829135382),(1484,1013428127618293917),(1485,1108009217820975254),(1486,11806479192865219412000),(1487,14430011540),(1488,995362044612689952),(1489,9445602264933125587089),(1490,9445881489759759761553),(1491,9335065917328211648672),(1493,1108003716974190633),(1494,963857191877664901),(1495,66497856833787026402869393),(1496,1153045214430617760),(1497,77380070868302693309612176),(1498,9076811512392852299974),(1499,1040455223679312073),(1500,1108003719121903763),(1501,118210789040275),(1502,135254360244374),(1503,118209782145156),(1504,77077322904563873509220500),(1505,9408965501208202059959),(1506,900799093062967305),(1507,106115557081245),(1508,9408965512753745240223),(1509,16711950529),(1510,1148518522240204950),(1511,139654017376430),(1512,38387490413869084560539692),(1513,1071983720276615343),(1514,815239503753060485),(1515,8486452634044358377606),(1516,91819959591047),(1517,544971293200973856),(1518,9445602261084499345565),(1519,99517749035161),(1520,9445746396615486808224),(1521,9445872500153832251552),(1522,9445746396066401747101),(1523,905311496569036933),(1524,4685712041824969354593798757711897),(1526,87971199107205),(1527,115458654150789),(1528,13154549853),(1529,103366241173657),(1530,77380513828852892863684768),(1531,1153027619626934288),(1533,9445872497404247711892),(1534,1108012517094113351),(1535,1040432131183337631),(1536,3088727),(1537,1139548159779283132),(1538,9445602263833748177041),(1539,75564874335441879278280861),(1540,1153060608667295932),(1541,1148524020133937318),(1542,103366240837765),(1543,626464157218722868461999202452),(1544,126457259958313),(1545,117661166788679),(1546,1108012517093875847),(1547,9445872482560035258521),(1548,115461875736729),(1549,1031448570488758405),(1550,124807187701924),(1551,124806717800596),(1552,118210654806169),(1553,9445872500153832145056),(1554,1013430327111630998),(1555,1040457422434017446),(1556,15301812265),(1557,1040432131183132807),(1558,100066162040855),(1559,549700692145356836058130727057),(1560,9298023808193663434908),(1561,1031423832416747653),(1562,1108016912255041711),(1563,9445881522745175892149),(1564,1107986125795221654),(1565,1040435979809603759),(1566,1040435979809628310),(1567,1040445876621869191),(1569,79169199677481),(1570,8191178623676855869590),(1571,9445602261084432236694),(1572,1148524020133961878),(1573,5132021627240442073776506730184861),(1574,864788446912512165),(1575,71939277553794800009076881),(1576,905331838540906661),(1577,110513066672275),(1578,6494006103054195196039),(1580,1121500773102297223),(1581,139103322128532),(1582,139101174472878),(1583,4686017966014822866973),(1584,1720444885033402430),(1585,14093884498192089227295),(1586,544971293200875552),(1587,936859236566106183),(1588,767600205018338591858888204310),(1589,13422764073),(1590,1148518522441425049),(1591,633902378470275646072586412191),(1592,14093884498192089202719),(1593,125355601207437),(1594,1121500773102297238),(1595,84122639941766),(1596,119998505593084561550655492),(1597,1144014365272825887),(1598,11437373174605322559519),(1599,11437801028665221750815),(1600,11437801079793988935711),(1601,824242854582960260),(1602,815249400431542405),(1603,1026930678418055222),(1604,15436030053),(1605,7932991765037983121540),(1606,14161068164),(1607,990891434092576900),(1608,77380587633867778487451858),(1609,1148557008503054546),(1610,1135032463845720185),(1611,3320765255821304053764),(1612,9445872482560169549984),(1613,1139534413736370321),(1614,103366241173637),(1615,1148524020133937302),(1616,130307430523045),(1618,76472970819353782246613160),(1619,106115355779217),(1620,1787959290313760772),(1621,869298093987987519),(1622,1040453574142902404),(1623,7932901679850289528979),(1624,968373436358566035),(1625,38388006895683750760792096),(1626,1396163717401862163),(1627,1396149973036507155),(1628,1026918033095172228),(1629,1148557007630377119),(1630,1148540514956067020),(1631,13909236883231651323929),(1632,9445872497403442348204),(1633,725166955476254736),(1634,120960373399709),(1635,7674777890300112208007),(1636,139102315454665),(1637,120960373399685),(1638,1004420928229703839),(1639,1823973793681547270),(1640,14094708658021262041135),(1641,11437229051169969717255),(1642,9408979023552426025150),(1643,6383334645262242160775),(1644,1720444882952609823),(1645,66797837551691871193407513),(1646,11437260579116744433689),(1647,1265581322467524670),(1648,38083524784860919274766366),(1649,38083524784862568542208030),(1650,968387732626989206),(1651,1711436584052031547),(1652,118208171532420),(1653,1720444884831576111),(1654,1720444882952527919),(1655,1148557009039663292),(1656,127008492937417),(1657,30831113605845255811284996),(1658,122060220588191),(1659,1396146124343336982),(1660,114859759342597481028755488),(1661,14942227534160608165904),(1662,1711436584052072507),(1663,544953148775776276),(1664,14610258205025279508553),(1665,1139516820879220900),(1666,1720444882952634427),(1667,1720444882952659003),(1668,141304359002176),(1670,141295700901952),(1671,1071983720276877513),(1672,120960709066900),(1673,792359005730277234365593821216),(1674,115465402853049207104331808),(1675,11806488233050628382752),(1676,120960708944029),(1677,127008023060630),(1678,140202162446495),(1679,968378385771700374),(1680,990910128676315293),(1682,74356870862035935812698271),(1683,1783486482179801134),(1684,14093884496543492988990),(1685,1720444884026376251),(1686,11437229051169768464409),(1687,9298167939327006572692),(1688,9445881522747323556028),(1689,1837529677708247086),(1690,1819489987478298665),(1691,11806488200064138600480),(1692,1860056473280430142),(1693,38387896201692564689485856),(1694,999917328870596740),(1695,968389382095954055),(1696,936861435925414024),(1697,12987070831177568362525),(1698,7748194933777994114737284432904236),(1699,16846127300),(1700,106115154485405),(1702,1153027619290603581),(1703,16644866089),(1704,1026936177184374916),(1705,125357748822163),(1706,7748752081750438496607742378762272),(1707,38388006895683750760775712),(1708,38388006895682649101434911),(1709,1783495277937418316),(1710,14429167637),(1711,8228216240753963761694),(1712,12987070831176427241489),(1713,4686022490505305563183),(1714,138000857333908),(1715,981902929958609095),(1716,38385793119740276307787798),(1717,309514328670826706480123846678),(1718,118210990350469),(1719,968361341193601156),(1720,37782916774043986845630496),(1721,9076766473647598149791),(1722,968384432951148678),(1723,9408879915220948369577),(1724,115461875736723),(1725,15301525545),(1726,115457101809195093984813111),(1727,7674750867053080666247),(1728,8301958157414907936913),(1729,1720444885033402462),(1730,66498484090639526938181777),(1731,99517749117085),(1732,53198639737299335484866695),(1733,7895918079571503816727),(1734,139654017458350),(1735,125357748715641),(1736,11437274089915626545177),(1737,1067478469435760772),(1739,11437445232199360462895),(1740,11437445226701466550279),(1741,51509674068472335329081600336944316420),(1742,92918531629193),(1743,7674638256168252850309),(1744,122060220211335),(1745,9076667379610442653865),(1746,1026930676673224732),(1747,140202431144134),(1748,1026930679089143872),(1749,14020088513050138124341),(1750,15101305038),(1751,981886983952621719),(1752,1697910392141512736),(1753,1747456585514975276),(1754,12986944728737324990481),(1755,12986944728737324933137),(1757,87971198992517),(1758,110511657263237),(1759,9445746397715132653728),(1760,9445746389468392456351),(1761,139104933036257),(1762,87971199107219),(1763,905307647540011140),(1764,905323041642455173),(1765,9335065917328211574932),(1766,77380661434351570652618924),(1768,139104932864183),(1769,139103322013844),(1770,103366241026201),(1771,609136020865038158979241525385),(1772,1040455771018567815),(1773,9076622340863711936647),(1774,1540298698834763798),(1775,4686035998005518393373),(1776,855784546259615879),(1777,37782510954696409440813088),(1778,9408979023553499766974),(1779,815239503753126021),(1780,74357424376962982666748038),(1781,720663361822457991),(1782,87421443252359),(1783,66796730625444760787353622),(1784,87971199090823),(1785,9482513769128321556613),(1786,309514329740872988338164072470),(1787,8412539555860442194052),(1788,8412530547011919970436),(1789,7121298999746791473297),(1790,631407757716927345717142593686),(1791,12986944724889504325663),(1792,129757876101284),(1793,824246153117843588),(1794,100615985488004),(1795,8117472710526579810452),(1796,74357424264358147300638888),(1797,1153027618150523025),(1798,140204712665245),(1799,1842020078028251140),(1800,6936816844380297962602180143947780),(1801,14765711556),(1802,7121298999747663880337),(1804,140204444229815),(1805,125908847050953),(1806,1035925232349929606),(1807,1031424932129906845),(1808,1031423832416821381),(1809,118210789040263),(1810,29319919527921814218211350),(1811,4612122917624860639254),(1812,572025880273862718),(1813,12617964804669589348377),(1814,4686017978110256078873),(1815,3088695),(1816,2547833),(1817,554009278781251606),(1818,544969643463712790),(1819,9224480049372071608498),(1820,14765670533),(1821,887312492832915590),(1822,10330415389651731947542),(1823,10330613559580208341014),(1824,10330613566177009647636),(1825,8117513254468970586246),(1826,103670074941846170930438166),(1828,29319845718422569682706454),(1829,3375225),(1830,120959769223301),(1831,1148544913740783817),(1832,1148544913942110409),(1833,9445881514501254799550),(1834,2302073),(1835,869282149525799060),(1836,1040449725517054102),(1837,8449559153044570308740),(1838,114856402377489225559810108),(1839,1139540463197888669),(1840,905316444102901908),(1841,9445872513898734166173),(1842,125908175888532),(1843,1040449724913057928),(1844,1139548160517439645),(1845,1148557008569901229),(1846,127008962584740),(1847,1108003719927685270),(1848,11437553313092724842521),(1849,139102650605716),(1850,14094540948),(1851,14462468055461750177808),(1852,19647332235249081641074710),(1853,11806353092076256960529),(1854,1153045214564450461),(1855,14093884498192558989367),(1856,123708817047700),(1857,135254830145734),(1858,1108007568553951367),(1859,130307430326444),(1860,136904097587335),(1861,74357461301979076927676551),(1862,17181909203),(1863,1153060609539711124),(1864,10330505461644010897425),(1865,1387141674270367764),(1866,940927525594490895379229745202),(1867,1387190602873348146),(1868,792726454291079303),(1869,11363487113620989648916),(1870,139102650998985),(1871,139102315061401),(1872,139102650605721),(1873,567034875600269069930091192456),(1874,12986944728738600050713),(1875,1040442027995627655),(1876,9335065933273747693721),(1877,628949711434207393823413764256),(1878,125908511432725),(1879,1013428127148531847),(1880,8302034753246612496544),(1881,544953148775776264),(1882,11806488200064943775769),(1883,11806208974138932191257),(1884,125908846977172),(1885,1031445274437263513),(1886,968373436022988947),(1887,14765162643),(1888,16913375373),(1889,125907571474579),(1890,127008962543780),(1891,8302025738900263403679),(1892,11806488200064943972400),(1893,9408852908469007302810),(1894,1153061706366836926),(1895,1148541614803345562),(1896,1153060608667254995),(1897,140754468610253),(1898,9445746397715199697049),(1899,633902076238739675422775754905),(1900,8302034746649542385821),(1901,11437553318590417379350),(1902,93696436884977388666396697),(1903,138554371571901),(1904,1040449724912705683),(1905,68916188124400893555818644),(1906,11363464595622852796441),(1907,1040445877025054856),(1908,11806353092076257116189),(1909,64987400661665223802036359),(1910,7416311777694326096007),(1911,12986944727638752878617),(1912,1144031963700273247),(1913,120960708944025),(1914,125908847091913),(1915,1108007568822427798),(1916,84122706968709),(1917,122060220588185),(1918,285878493085525861362542434116540115510465404621340676),(1919,1040432130579267720),(1920,125907571515539),(1921,905311496300576903),(1922,905324141154082951),(1923,7932955736241568268438),(1924,1148524020133838998),(1925,936859236566376601),(1926,139103322128580),(1927,140204713017569),(1928,1040432131183288470),(1929,108312164221061),(1932,11275280487),(1933,905316444572688534),(1934,1148557008100139191),(1935,9408663734191356371094),(1936,1031424932129874068),(1937,96718677692073663508422681),(1938,103374594981762691779313686),(1939,139654017433777),(1940,1139536611954204808),(1941,1040435979809603750),(1942,1148548762367180998),(1943,38386715538020300621275180),(1944,1139514621720789020),(1945,1040457421293019305),(1946,711647912471830561),(1947,99516138307731),(1948,67103020661321796974485639),(1949,1013429776953229513),(1950,123709689569481),(1951,15436030025),(1952,15237433991081979469849),(1953,1040455223410417811),(1954,9445872513898734149806),(1955,6247608625407180270233084032884756),(1956,1139532205316579349),(1957,10330415389101976133654),(1959,14020088513049064284205),(1960,12986944728737324982289),(1962,123709152665801),(1963,421966752096624259329823143097241952206852),(1964,15385147558008279416877),(1965,5172633493308243056721180897829014),(1966,13909236889828251287559),(1967,12027736547755672788998),(1969,945889557857517472536567668758),(1970,136904097587350),(1971,37783433305411992103944221),(1972,12987079838376688615455),(1973,15302459513),(1974,1697874653382606856),(1975,3320778766623810576400),(1976,14765162579),(1977,14020088505352482988085),(1978,100617462030469),(1979,1472738107891236910),(1980,10330613552982870097937),(1981,1139534415212748953),(1982,16980582625),(1983,116010624778388),(1984,9445602263833748250784),(1985,1139536614974202029),(1986,9445872482559229943961),(1987,125908511432852),(1988,125908242997412),(1989,815248301188522150),(1990,122060220588179),(1991,11474446838077608960055),(1992,127008962281581),(1993,140204444410049),(1994,136901345706137),(1995,14093884498193632993367),(1997,905329640121639065),(1998,9335092958717990576297),(1999,10330307299411780313096),(2001,761196308224704645),(2002,103366625956788304536084501),(2003,1031445275041407124),(2004,9076838540037326184583),(2005,792728653515522181),(2006,1031448573509214404),(2007,8523220018653901873302),(2008,71637267518359673010102420),(2009,9335178538108174434461),(2010,138003474841748),(2011,544968543817842724),(2012,7416352313939464470676),(2013,139105066524825),(2014,1720444884026613847),(2015,11806488200064943783967),(2016,106390158035981836829073433),(2017,7748752081750438496603893685411872),(2019,1585389678407458848),(2020,118210990080133),(2021,139103322169492),(2022,4464566959640202780692),(2023,9334921801040758481065),(2024,633901773084911518938060529812),(2025,9445881521098123124919),(2026,11363649242107861958661),(2027,9408979015306290381007),(2029,1153060606586691772),(2030,15237433991081509568534),(2032,1540278906014343187),(2033,1396149423549374502),(2034,761192459464155268),(2036,12617996332616565071891),(2037,824251651548455047),(2038,120960373399686),(2039,1396163716931960851),(2040,968373436425642131),(2041,1013416029299310728),(2043,9408965504507206557855),(2044,14094852773211485429791),(2045,115465033918161135172050969),(2046,716156463525970052),(2048,30830486416546749686530052),(2049,38386900045993434027507756),(2050,123709689569425),(2052,124809335308436),(2054,1585320401457225760),(2055,824255500174696583),(2056,126452360929359),(2057,8154384229017440518280),(2058,30829305680793252013326340),(2059,1035953270835585078),(2060,945868635180155013),(2062,9445800424966601416864),(2063,940927526516756041472816939028),(2064,864795044384989340),(2065,9076838540038265684103),(2066,1783478785128718412),(2067,1648378493358686257),(2068,1148518521837527190),(2069,1031424932129742981),(2070,9408965508355497320620),(2071,120959769190533),(2072,990906280721301637),(2073,990907379897245829),(2074,11437373172956055117849),(2075,12618144951404268347417),(2076,1071983720276615337),(2077,963883583378350217),(2078,1387190602537803812),(2080,30830929165428868883472390),(2081,9076766458802244731033),(2082,87971199082632),(2083,10330316306611169271816),(2084,74357424264358147099312296),(2085,68916520255867863820468377),(2086,1013416029299212421),(2087,1013420430030217349),(2088,15827545123067422515222),(2089,15237433991081509568537),(2090,103367843486942513972305945),(2091,1711437685778645084),(2093,103374594950219900188172295),(2094,69217054412140212074381445),(2095,12617996332616565317651),(2096,1148557008704118973),(2097,118207768846472),(2098,1013431975908999325),(2099,108312298430598),(2100,2576175538225075449395465706487852),(2101,100617461989529),(2103,139103322169540),(2104,14765711493),(2105,139103322169477),(2107,824253300950163609),(2108,1107989974220185766),(2110,124826276812127629019258942),(2111,815244452427931781),(2113,11806353092076257017881),(2114,968378385771577497),(2115,860284843727527968),(2116,135802303979684),(2117,2089209),(2118,1711437685778645052),(2119,19647332235249081842434080),(2121,12987079838376689066064),(2122,106113409425558),(2123,115767265224433358701256726),(2124,115759333124481663594061846),(2125,38388006882169101775986713),(2126,11363649245956354228265),(2127,51509674068472335439780080278497861653),(2128,17531453733450004876681220),(2129,421971238504781358268365899946336314384388),(2130,1387177408666705956),(2131,14093884496543895789647),(2132,4021840609816753848364),(2133,8302034753246343667857),(2135,1711436585125765173),(2136,30829748429675369062522886),(2137,1819524072808636460),(2138,887297097791078533),(2139,23203914540434385059577962842634227543257094733969),(2141,11363464594523140005933),(2142,33551012273072582468943916),(2143,14647106637931078631428),(2144,14610114074992051601452),(2145,1033125766064871882756),(2146,1072075721353374567144484126761),(2147,63475357754257671850197139),(2148,10330568516986596392967),(2149,96718529974004235548991509),(2150,15089828495700107870212),(2151,5172583969358076896419974768468118),(2153,14093884498192559104071),(2155,14020088513049668321325),(2156,77378373754336008804220956),(2157,7748648029807154386458399899836438),(2158,6752310062980900307046),(2159,14020088513049668362285),(2160,67704494910301063121977368),(2161,1387176309222187044),(2162,9076838540037124972679),(2163,12618144956902430924870),(2164,106115691372716),(2165,9076667379610442629270),(2166,1148518522441482390),(2168,1837538475210555468),(2169,9445602263833748168857),(2171,1720444882952626235),(2172,9408695262138332397718),(2174,1783461190794838047),(2175,1711436585126035507),(2176,77380587332065571766001751),(2178,11363433064927097757716),(2180,76473007717332334281031812),(2181,807160482324201356930176049158),(2182,855784545655709831),(2183,54709649410832983379918876),(2184,1819489987813892140),(2185,631425893006340754539971584148),(2186,88521356869660),(2187,141304358510688),(2188,13909236889828251312135),(2189,1148524020670898357),(2190,9445881489759290073248),(2191,42041297915282561720822145164371886213),(2193,9408978994412616229012),(2195,53199193144132843315757192),(2196,1148557006153785504),(2198,114859316620739711664037924),(2199,12617964804669790674951),(2200,9445881514501053210783),(2201,62569327548896196110172296),(2202,1040457421158785193),(2203,77076068480927015890034836),(2204,10330320810210796642311),(2205,10330568523584068886553),(2206,725165861937610782),(2207,626464157218668824716580651153),(2208,855784545857036423),(2209,1031427681043259561),(2210,105015642783903),(2211,5192928284428498070106432943407262),(2214,6678405983748827086872),(2215,11363649248705133297709),(2216,1040432130579153043),(2217,1040432131384615062),(2218,1144041311227420822),(2219,10847144917140509089798),(2220,93702598165064096694992915),(2221,1040435979809603753),(2222,1031430429688012936),(2223,38083524784862568407949342),(2225,824254950418931862),(2226,11363685274753373192237),(2227,115464222261428487545389103),(2228,9445602261084029583517),(2229,1013410532143866004),(2230,9372054001961546399910),(2231,77380661434362018496241847),(2232,9408870902524001067156),(2233,9372053975570247237780),(2234,9076667382909313130665),(2235,1148557009912299708),(2236,1139536614974136489),(2237,9445881522746182525087),(2238,9150233644883486449689),(2239,7084410015749225414812),(2240,9335083936124767641753),(2241,378854387294603394294670352466),(2242,7121298999746992775313),(2243,138554371514557),(2244,29319956398883712532529156),(2245,9298190461722317791396),(2246,846776247426293908),(2247,123709890871453),(2248,9334903780586948034588),(2249,14093884496541143916583),(2250,9408965512752537133215),(2251,30829305680793252013350916),(2252,9445746381770603176093),(2253,16711950462),(2254,16711139424),(2255,10330505457795518857223),(2256,10330568534578782437383),(2258,8486466154740724072582),(2260,77077839584549018143350918),(2261,1062975419631083653),(2262,1135033014340387012),(2263,135805055565988),(2264,1112515015532159109),(2265,51510140578750918046434048998929317910),(2267,1148541615004565708),(2268,10330568530181138620436),(2269,66499000473372251483439244),(2270,38083524784862568542150686),(2271,31133160660864922755940356),(2272,62871780364728738858016904),(2273,139104932913377),(2274,9445881522747994398879),(2275,130307094978766),(2276,11363464594521126412293),(2277,905320293467455633),(2279,125909249589285),(2280,1148557008569901247),(2281,633902378470293669817414828225),(2282,9445881522749001294014),(2283,1387212592636002324),(2284,762589200042650528713487319046),(2285,1950091627557322772),(2286,1031448572972146821),(2287,9076838540037124710535),(2288,15302197369),(2289,109962438058056),(2290,1040435980078080166),(2291,869296994006646920),(2292,9408879933363091505321),(2293,1026904286044692504),(2294,9445602261084432228505),(2295,1040457420286337199),(2296,1071983718800367782),(2297,9335092938926110187689),(2299,5192923320879358670314356899561526),(2302,38386863053417298511839264),(2303,8264843959344669401113),(2306,12986944728737727643665),(2307,824246703410585736),(2309,123705863905310),(2310,422001312835816003955621464240004060561414),(2311,10330361346455935041543),(2313,9445872513899271258321),(2314,68009751991577410062631048),(2315,1148544913941913775),(2316,71334740861516989099909265),(2317,11363464594523139973161),(2319,9445746389468392448153),(2320,15435636777),(2321,5172640916414970042948776526864541),(2322,1130507972356915350),(2323,10330469431197724491796),(2324,67103463518288104782012566),(2325,702645111263600673),(2326,693309293558915852772340604950),(2327,77379554490089513927573649),(2328,1139510223205376148),(2330,13423149177),(2331,9445872500154771439775),(2334,124807321936022),(2335,1040442028197036164),(2337,1026906485068455964),(2338,15436906617),(2339,1153060608063275196),(2341,1148544910854815913),(2343,6247229765579793089887425762836486),(2344,7139722646575285913658079693742096),(2345,106389051217816168939388937),(2346,3468379716618840866835),(2347,6567757048903082606739),(2348,28412966638541544381030407),(2349,12617996332616565071879),(2350,122113314269277611589206048),(2354,8302034753246746378385),(2356,16979828883),(2357,8523301086194899755143),(2358,77380661434359818600587447),(2359,9335173996566737764404),(2360,1148557008704340161),(2361,120959433744517),(2362,633901772789642017670159401105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730340,get4 s2730340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x287c63c84cf1a4d 0x453c3d245498a8e 0x46c7d787570632 0x2441678549021e) (w 0x341c49e8a2112c2 0x165c06e80e50c62 0x70c4ea88590ec6 0x21344cd80d90e1e)) (q (w 0x6f41d9892d0d86 0x24606c870f0386 0x24b40e1ce2d11c1 0x1c3c3a3891b0122) (w 0x2652048c063033a 0x25c21d9c05708be 0xa4491a40918122 0x25c40ce870f0e8e))) (q (q (w 0xdc80040918122 0x3d7c8738586833b 0x240a148c7e91036 0x8943848fd10cda) (w 0x89443e45879cbe 0x1c243508a6e90bb 0x6f4479c3bf0b4a 0x240e031809101b2)) (q (w 0x244481873d12ad 0x272628a8a6e921b 0x42dc4704a218a86 0x43c08b8fb121d2) (w 0x39a42a18221059a 0x36dc3508515111e 0x1c3c29c893d14de 0x29462d283bf0b66)))) (q (q (q (w 0x17fa535c5b31441 0x54c70782350522 0x294423f8a6b0236 0x38c06c86310dd2) (w 0x266c39e841b01ca 0x1b0c42b8a13109a 0x24340de891b0b66 0x246048890300c6)) (q (w 0x25c211ac99b1441 0x483a048c9090122 0x46c1d942918236 0x150c16f898c8767) (w 0x24b22a4c549143e 0x1b0c42c87c31db6 0x242a481c971023a 0x240e048890317d2))) (q (q (w 0x243639e85970c19 0x16ac4868a6f1181 0x56c82a854703b6 0x446401a803d0a2a) (w 0x266c3c18287202a 0xc6c08e8351109a 0x21643e1903507d6 0x8f411c8f56921b)) (q (w 0xefc19a88b51443 0x436245ac31b0702 0x29464ab85f50e7a 0x22dc26785492001) (w 0x29442d99055143e 0xfac1f2890d116a 0x275481a8aa5079e 0x21343e187631336))))) (q (q (q (q (w 0x47406c86c310b2 0x37407280e30636 0xefc39e85868a93 0xf482a45878b4a) (w 0x4744cd8fdd02e2 0x21d40f248b58b66 0x1c3c81a89b90f86 0x45f20f2c5b3023a)) (q (w 0xd4006815b15ae 0x2c7a528d0150062 0x82c04a8a511ee2 0x7941f583ed11c6) (w 0xc6c08e88b50ef6 0xa1c2c389590b66 0x161e2d283bf0c62 0x21761df873d10b9))) (q (q (w 0x224421c8309227d 0xfb44718b290416 0xefc08e81e5079e 0x1dec2d2885d12b2) (w 0x21744ac85b3046a 0x23242d2858711f6 0x47406c86310a92 0x39407180911206)) (q (w 0x5c2048c06301ba 0x266c08e8fdd1116 0x1b0c0c9884c82e3 0x246048890883cb) (w 0x151211aca3f1235 0x161e28a86a517fa 0x231a445d1c312ad 0x305400648b594de)))) (q (q (q (w 0x24635780909207 0x3b6c72287bd153d 0x3a42528c5b307b6 0x100c93a4a6b83fa) (w 0x2bf628f860e8807 0x6e646681b91181 0x231c4ab81b11235 0x18c071809112ea)) (q (w 0x288618d8a208363 0x56c1eb80652029 0x2c66897903506a2 0x38342d2885d12b9) (w 0x1f0c64041b98372 0x1b0c0c3885911c2 0x25d47a48957125a 0x6c41a581b912e2))) (q (q (w 0x61e03180e30122 0x6c636d91c511a1 0x16944258dcd11a1 0x27ac78f41b98db6) (w 0xc6c6c848d184ea 0x246048897493d7 0x223a58fd05b2029 0x340288061223e)) (q (w 0x3c7c087814102b6 0x1945924b4784ea 0x1ad42098b4711f2 0x45c2da8542964b) (w 0x24b41008b2511c2 0x216442687831336 0x49a470685a50d86 0x36453785150d52)))))) (q (q (q (q (q (w 0x18c0c38091037a 0xc6c58c4b2592e2 0x1e0c4cd8201023a 0x2134496891b0f86) (w 0x37407286c310b2 0x2c6606c8a6f0a2a 0xc1c050841505ed 0x82489f868104e2)) (q (w 0x2c9458c8970968f 0x61c0de8e0d0c62 0x3daa58cc09100c6 0x2e544174b25a446) (w 0x113429a90090a2a 0x234409d8141001a 0x20be06c85a5164a 0x824468cbff227d))) (q (q (w 0x23bc5378bc50d52 0x3e9c8f048ef8b4a 0x672592c5a501b2 0x6762a185450b62) (w 0x56c4778b250a2a 0x20bc06e80d90c62 0x21643c1884d1336 0x23be10080e50d86)) (q (w 0x104c52f86a914dd 0x330c35488d0964b 0x113459485351106 0x1694006892311da) (w 0x43c09d814111de 0x38c06c882f164a 0x266c42c87831632 0x6f470686c3109a)))) (q (q (q (w 0x20be0488063030e 0x266c35a858714dd 0x190a2c3c6c3109a 0x1aa435290f90e36) (w 0x9d435a810f14de 0x6e613a85870372 0x27b4594900d1edd 0x45c2da8dff0b7e)) (q (w 0x24b447c88e10402 0x2c6406c882f0372 0x21344cd88590f06 0x383436188571426) (w 0x2440318187037a 0x56c4e4819c8373 0x161e08e891a833b 0x266c42c87830339))) (q (q (w 0x161c10086c3109a 0x24b406e80e501b2 0x6f47068b190c62 0x6e40488063030e) (w 0x61e08e8b5e80c7 0x17ba031c06312e1 0x2420cec49b093a 0x2424031c06311d2)) (q (w 0x6e61b983c88123 0x6f60138023016d 0x150a1e4c0911155 0x17be2de85878a2e) (w 0xcd4668828904d5 0x1e5c07483912196 0x1f7c3a5874f0ee2 0xc6c42689d50ec6))))) (q (q (q (q (w 0x21643e18b0b07b6 0x146482f42898d86 0x20be7188aa48e37 0x3402441c209227d) (w 0x234680685ff0eea 0x430c09385190a85 0x23a62d28b46824f 0xf3c0b681db1629)) (q (w 0x3c441ad806f0632 0x23b613a8aaf001a 0xcdc8ec868f22cd 0x21343ef876313aa) (w 0x34361803110b2 0x23b44b8897511f2 0x3c406c88c70722 0x23b61e480fd0202))) (q (q (w 0x1af429c8ddb11fd 0x11fc35486a5246a 0x23be2cb853112e2 0x255a47fc12b22a1) (w 0x23be47683c911de 0x192c02784eb0941 0x11c4223804f84fa 0x1af445e800d00e2)) (q (w 0x59c6ec800c89d7 0x1a946e984eb043e 0x13ae62d851f0a42 0x40bc0118a2b1179) (w 0x13ae6e9859709d6 0x40bc4a181d911ad 0x43c09a8131001a 0x13ac0ecc9d51336)))) (q (q (q (w 0x14842cb86c3109a 0x23b41e488ef18b6 0x200409a8eec89d7 0x13ac464893f043e) (w 0x13ae47788ed0792 0x3bb24e4d02f23c5 0x25d449e8c5f2416 0x7648aa89c9001a)) (q (w 0x165c1e486c3109a 0x13a0eccc5b0a42 0x11c42238071026a 0x13ac0ec893f1002) (w 0x316c6e986a50a3e 0xf2447788ed0d7a 0x317443e404f92ae 0x21f20ecc73d188e))) (q (q (w 0x24b4115873d1e8e 0x165c36188590ec6 0x8ac0ec44eb81b2 0x2abc2cb84eb125e) (w 0x7661e4804f0202 0x32275c6bd1bb5 0x148435484eb1e26 0x2352275cdd318b6)) (q (w 0x16ac75489330b8a 0x2abc11590b491db 0x266c42686c3125e 0x43c09888ed0a86) (w 0x316c6e9851509d6 0x13c1e4859703b2 0x2da027c90912ae 0x3a6c46941d9813a))))))) (q (q (q (q (q (q (w 0x317c45c44eb9166 0x3a6c48d48ef9ff2 0x273449049c9918e 0x48d2477cc7b11de) (w 0x27bc515c06f00e2 0x275400688ef09d6 0x21343e187631336 0x25c44f7c6c310b2)) (q (w 0x364078810101fa 0x39c06f82889633 0x22cc46988e70062 0x266c4ea88ef001a) (w 0x27bc42c884d0f86 0xa260a886310d86 0x23244dd809911c5 0x87c144891d001a))) (q (q (w 0x5ac2908f130426 0x2c6462d8dd302d2 0x21f204cc3c9009e 0x28ac0b642898e7a) (w 0x24cc55288d49377 0x26ec1158213121e 0x1b0c42c87c3001a 0x4040788099009e)) (q (w 0xe040e049bb8792 0x1b741f687090383 0x3b4c4df84a111c6 0x1cf475486131762) (w 0x25e4497891d0456 0x165c02780d91376 0x324ddc0990792 0x14846e981670046)))) (q (q (q (w 0x3fe446a49bf98b6 0x84c4f7c90f1266 0x28ae4ea899b0456 0x1a6c0b38c15137d) (w 0x24ba4dfcc5b0d4a 0x26fc1158a2b1c96 0x13c1e480991376 0x23bc27540999212)) (q (w 0x1f0c3b1899b13aa 0x13ae3618859109a 0x238c18d839112f9 0x4bc275891d1192) (w 0x3c408080fd001a 0x1902275c10f01b2 0x12bc25088ef89ba 0x15142d584590c16))) (q (q (w 0x26ee426899b0a86 0x84c4dd86c312e1 0x43c2cb8539029e 0x1a9428a869b1ba6) (w 0x13ac62d851f0a42 0x137425049bb8792 0x12c8ef49bf895e 0x316c34d86a51376)) (q (w 0x2641e4804f09d6 0xe0414489ee89d7 0x266c4ea89c1066e 0x1b0c42c884d0ec6) (w 0xa241f681c09377 0x25e4497891d11c6 0x3409788ed1376 0x364078810102be))))) (q (q (q (q (w 0x24020e0c10f0b2e 0xc6c1a884a104be 0x3aa4305890f095e 0x150c2a285ab08b2) (w 0x216442687c31336 0x218a144c213021e 0x24bc006873d08aa 0x14e40a782890d86)) (q (w 0x145434d8dd30b2e 0x316c28f85210d4a 0x238c1f689b88513 0x21343618979123a) (w 0x4bc47685431336 0x70462d85150512 0xf242cb804f09d6 0x13e4848099021e))) (q (q (w 0x1c6c38882d70f4d 0x146408f8fef196a 0x1f0c18d8fcd0f1e 0x3a4c15b884d1336) (w 0x296c36188590ec6 0x7060928cd28133 0x21643e1831b0132 0x13c4ab40998d86)) (q (w 0xa263d38d32809f 0x1d5a257d0e90fa9 0x3c32275c0df01ce 0x222c027471188ae) (w 0x12162758484809f 0x10c4145c28b1235 0x13ae361884d11f2 0x1252431c0f10a61)))) (q (q (q (w 0x222e8e8844b1d9a 0x412a476c6b924d9 0x3f52480c69b0d3a 0x3b4c28949bb81ce) (w 0x222e225888b092a 0x27be2c7851f0a5d 0x3c745ae81c51505 0x71620386b91932)) (q (w 0x47da515c2651fb9 0x18dc19b8d2d0702 0x26744cd89ed1382 0x1df43bd8f1914f2) (w 0x14e408b85b52276 0x2a964b488ab01c6 0x40d41a8839b22bd 0x1dec53c899d1d26))) (q (q (w 0x47418d81570efa 0x71478c439b81c6 0x2a94470839b1236 0x231c0fa870f12d2) (w 0x716455892d1c1a 0xe6e0ab8b431d25 0x151a552c3e92161 0x2c664cd8fdd0c6e)) (q (w 0x29e44cd89c1066d 0x3d2c592c77d0ef6 0x2d0e456811701c6 0x55a5a3c657127d) (w 0x45c0718b25964a 0x1a6c354835c9693 0x28aa5afc53316bb 0x2141504a2b8246)))))) (q (q (q (q (q (w 0x1f025cac26d0462 0x2ea6091903520a2 0xd025e2c11d1651 0x266c4144be9848a) (w 0x18449f4829933a 0x84460b4beb9122 0x226c32888a697f3 0x2ff633584a09137)) (q (w 0x1aac29a80cb065d 0x1b6c20a8f44865f 0x2ea61f68ba8982f 0x3902620c5a51cc5) (w 0xc6c1c880e30f62 0x216c25c85368f63 0xe6a62bc6db139e 0x10147294c5f823a))) (q (q (w 0x31e60f88e90880b 0x229c63dc6591141 0x328e3cc883e9903 0x1c462cb8e390e21) (w 0x315a661c22b1321 0x3aa2669c5970206 0x3c3c3358597236e 0x27dc74f81b89a03)) (q (w 0x165c516851f1d96 0x3b5c76984a08373 0x342e2cb822b0c26 0x1012691c22b1761) (w 0x27dc8bf44058d0a 0x87c26e8ecd135e 0x26be2ec8bb10c12 0x165c6618d012425)))) (q (q (q (w 0x49c49224cc38db6 0x3cfc49e4d018b2e 0x147c70d92711a4f 0x165c7878d0117fa) (w 0x93435183409a03 0x3172699c3b914a6 0x352e2cb8a2d080a 0x105c13b83170531)) (q (w 0x34114902104ba 0x40407881630d36 0x315c649861301fa 0x484c4258a2d1522) (w 0x45fc52f85970db6 0x315c30980fd02be 0x212c5168cd305ea 0x58e2cb86db2426))) (q (q (w 0x1c9a17ac5010c11 0x31c08643178d0e 0x165c6918d0a882f 0x2fa43388c088d0f) (w 0x165c42d86a30772 0x212e28386088ce3 0x2322506ca0d2069 0x1acc3634a5f9686)) (q (w 0x2d0e34b8dc29523 0x183c5fe8ed11e19 0x2d0c3844be98b2e 0x488449e4b438b2e) (w 0x3f5a669c8f918af 0xf943d24d0b8bb2 0x23140fa88a89b23 0x15fe2bf86009b2b))))) (q (q (q (q (w 0xbec2124db989ea 0x1b5c4bf8b2a9b87 0x14846e34dcd8a2e 0x1d626e3c53102ce) (w 0x496424c87fb00b2 0x1dd4071815d24aa 0x373e2d985ff201a 0x22ca6e3d02f1b8d)) (q (w 0x27746e34dd983ea 0x40bc6fb4dc7a05e 0x26e484b8a9e9bef 0x415254fc3ed0246) (w 0x266c5098b2924a2 0x216442688570f06 0x11926ffc11d0b66 0x18ec16d84cf1eee))) (q (q (w 0x1c645a6834d15e6 0x3d8c1ed8125131a 0x16946e3434d8b66 0x27541a64af381fa) (w 0xd36725899d1336 0x48326e1c3df1b85 0xc6c0e0871b07ca 0x704682878e9c2f)) (q (w 0xc6c38d8e17066a 0x2ec164801c8383 0x1e3e11392748177 0x2382682c1f5149d) (w 0x25a270bc91b1ff2 0x25d48308e319e32 0x3647d34e47925a 0x398e79891909cbf)))) (q (q (q (w 0xc4a74dc71b2185 0x1ad47184ed1857e 0x4744776d1d51daf 0x2894335892d0942) (w 0x1b6c384858f23c2 0x1d42723c9751c8e 0x39c06f86930242 0x291411c9105066a)) (q (w 0x31743ba82cf0fe2 0x40341df8381118e 0x21643b18cd90b66 0x284c2d985ff1f86) (w 0x21344cd89d510ae 0x197c6e741218d86 0x238462e91ed1156 0x1e0c1df88c71236))) (q (q (w 0x1f0c3b183810382 0x16cc2ff8fc310b2 0x266c4ea88571426 0x48609086c3109a) (w 0x242211cc2270881 0x4861dc88f90242 0x238211cc3090471 0x7d40f188ab23da)) (q (w 0xefc463891b18ba 0x8e687482389b9f 0x266c4ea81c11b9d 0x216442687c30ec6) (w 0x24241c085b30d86 0x391c09083b911f2 0x351c3844121925a 0x223c70d8aa69a8f)))))))) (q (q (q (q (q (q (q (w 0x1b3c38b83cf0f1e 0x17fc2ba87090d42 0x215c4ea8a130bf6 0x25a23c7c6c3109a) (w 0xcc40318dcf8caa 0x3647bc4f0d9156 0x1dd40758fc30ff6 0x284c48d85ff201a)) (q (w 0x37fc3c1899b13aa 0x16cc42c884d10ae 0xd7413e800c81d7 0x1dd635e90e901ee) (w 0x48d423f80eb0d85 0x3c344848a69118e 0x23e42d9878f1156 0x3ae8f08e470242))) (q (q (w 0x301487985a5052d 0x231a3c7c1db10fa 0x2644b481971896 0x70487b8f19246a) (w 0x1f0c3b1899b13aa 0xcc43618859109a 0x26647c81db0b66 0x2644708bf91211)) (q (w 0x16cc3c7891b153e 0x1694201870c8133 0x7fc47088c7111e 0x26445581e903ea) (w 0x48472391e103b6 0xcd204cc92d01d6 0x1c6c18d88b706f2 0x386c49e40eba222)))) (q (q (q (w 0x147c1e98a4509e2 0x45ec8a388e10ab2 0xf3c075891b0d72 0x284c21185ff201a) (w 0x1f7c3e187631336 0x213442b82fb05fa 0x14e4361841f10b2 0x48d2075c9cf0cd6)) (q (w 0x478407589091d76 0x3ae47c83810132 0x285425083cf1dd9 0x3ac2ba858f0b42) (w 0x1c92075c3810132 0x48636d8c171dae 0xf4406f80e71441 0x1d8c21189c9066a))) (q (q (w 0x216417d87df0f86 0x246c361831b083e 0x1a148984197918e 0x12840cb890915ca) (w 0x4842d2858f0b42 0x16ac2da910111c2 0x23e41c0809901d6 0x6c471840eb92ea)) (q (w 0x7bc0fd88e1118e 0x65e1e48e308243 0x1e0c7ee828d084d 0x47442c884d0fbe) (w 0x30dc48d41b18d86 0x22ac47c81970362 0xe044ba812101d6 0xf246e741978132))))) (q (q (q (q (w 0x2b948e28e308363 0x65c2da88e10362 0x2644ba812101d6 0x373427f40eb91f2) (w 0x42cc7e187f30f52 0x284c21185ff201a 0xc043ef899b13aa 0x2164426885705fa)) (q (w 0x4862d986c3083e 0x40ac7808ddb0019 0x65e48483251486 0x6c647c83810241) (w 0x2dc146c0690019 0x67c2f684db1712 0x45145c281cf02fe 0x70448d8131185e))) (q (q (w 0x1f0c3b1899b13aa 0x2843618859109a 0x29a41e3870d1212 0x2384463888f0b4a) (w 0x7bc0fd82031156 0x16cc0d881db0402 0x14e447c80eb0e1e 0x3ae1c0809923c2)) (q (w 0x3c6491a8e5112d1 0x1c24335858f0942 0x6c64ba86db144a 0x351c09085a50a1d) (w 0x1282090c44b032e 0x330436e8bd30d06 0x22ac1e48cdb0e12 0xd3448d86bd0242)))) (q (q (q (w 0x189c73682c715ee 0x312a090c44b0c32 0x76c0fd88c714d2 0x48d432f89690242) (w 0x478447c81b11e32 0x190204cc0eb0132 0x2644ab40eb8d7a 0x4862e28a9e8133)) (q (w 0x8747d88fbb1cd1 0x65e1df85a501fa 0x6c62d281092225 0x383a0e0c5a50b95) (w 0x1c6c866434d80b6 0xde44e088b686f3 0x1c6c42c87c30eb2 0x2dda1bcc84d1336))) (q (q (w 0x266c6aa43c780b6 0x40bc884440393aa 0x19ea27fc44b1d76 0x2634287c71305be) (w 0x11ac62745cb8d1a 0x189c37e84fe8bdb 0x48d44b4844b0c32 0x1f8c192877489ff)) (q (w 0x19ec0f2891a8cf7 0x22ac1dc91dd1f06 0x25a427f86190792 0x19546869235125a) (w 0x17d404c86e911f2 0xc9c70a467ba3c2 0x2e244ed81d68e27 0x223c44184150142)))))) (q (q (q (q (q (w 0x81c51c84ef09f6 0x1e3e1038af28eeb 0x48b23f9c8e1118e 0x486229fc4590a7e) (w 0x178c30784a10cd6 0x169427787750bd6 0x3c6427f477581fa 0x13fe8f085f50132)) (q (w 0x2b54355833f1f4d 0x2bdc3138e4f0dfa 0x186435a8e6d0792 0x1d1c4b4844b0db6) (w 0x1b0427f8f19246a 0x106c8f085f50132 0x3e1446f40998cf6 0x266c7c28e16867f))) (q (q (w 0x13d424c44ff93aa 0x231c4dd8efc8cf7 0x37b463b498d92c2 0x7e45c9888f208a) (w 0x231c70b8703127a 0x76c4ea899b02a2 0x1fce3f9893c9377 0x3a8c150827118b9)) (q (w 0x2856894897493b7 0x288613b80cf029d 0x24f251cc44b1e15 0x2bce0a887031032) (w 0x276e040831113b5 0x108a5c2c11f217d 0x36e41c887a92222 0x2fe61e8876e9713)))) (q (q (q (w 0x39da60bc6a515ed 0x6560ca876f09f2 0x712617ce0d1165 0xf2438786e91a1a) (w 0x7d46174c378662 0x38f2617c89911aa 0x3743ac4c4b823a 0x120c2a34c4f81ca)) (q (w 0x120e6dc90250bfe 0x151c2638579102d 0x205e2ff85fb201a 0x205c81284f90afd) (w 0x1d3c3b4848300ce 0x19e00880db0ea2 0x383421f831110f1 0x4702241c4070e62))) (q (q (w 0x39406247698a06 0xf4267863b2002 0x205c50f8974902f 0x151c38d8099050e) (w 0x42425f4817823a 0x1e6e3f3879a9983 0x112c24747e788ca 0x23f603988fc99b7)) (q (w 0xdc03385190009 0x55c2a185470022 0x19b43174d4782b6 0x2374816844b0492) (w 0x355636d88d311ae 0xefc470874d111d 0x222a3a6c1db118e 0x349c3818a15044e))))) (q (q (q (q (w 0x1c3c68488ab248a 0x26432986310bea 0x1b0c2778db09117 0x18c4455924515e6) (w 0x373604c8db18ca6 0x16cc496888b12e9 0x2e84938488b9b9a 0xf244544ba192d2)) (q (w 0x2e864458ba09b9b 0x1ad466a840711c1 0x2e842d585b5067e 0x222c6e680990e62) (w 0x3dac4ed888e867f 0x263227dc47f09f6 0x13ec49e8af30f1e 0x22dc2ff85fb09de))) (q (q (w 0x275427f8a130e36 0x23843e187631336 0x2a7c42c884d10ae 0x246c4ba831b0d86) (w 0x26437489691212 0x13ee445833f1b9a 0x3c04225923f0921 0x13ea27fc8eb010e)) (q (w 0xcfe496833f16c6 0x24439881c51211 0x3f720e2c33f02a2 0x21344cd89d5102e) (w 0x16cc08e86530d86 0xcfc4ba89091236 0x37448644fb838a 0x1b0c06c80e501c6)))) (q (q (q (w 0x246448380c512de 0x26414381c509f6 0x24b419f81510122 0x15d406c8eb8838b) (w 0x284c3c786011392 0x215c27788e10ec6 0x1b0c57985b510b2 0x24249228d271b62)) (q (w 0x26431886531156 0x1484431433f838a 0x40bc2498471001a 0x126227dcf6b010e) (w 0x272428b80e706f2 0x13c43ba8541118e 0x2bcc470888f0902 0x2a9c4cd88590ec6))) (q (q (w 0x20a404c84ef1472 0x17fc80686c3109a 0x71436188571426 0x13bc2ba84fb1236) (w 0x284c04c85ff0bf6 0x15fa1bcc6c310ae 0xf5c1e88a45032a 0x453c1c884270846)) (q (w 0x11fc18d89610fe6 0x264143891b1ed6 0x284c42c87630fbe 0x6560e286c310ae) (w 0x2e241c890bb084d 0x169460744818636 0x120446380fd040e 0x238427f8ff7127a))))))) (q (q (q (q (q (q (w 0x246c30c91790db6 0x16c42d685b5032a 0x1d8c50983790b56 0x1b0c42c88570fbe) (w 0x25a448481c50132 0x1b0a0cac33f1b9a 0xa2c4ba437990fe 0x25a40ca81c50d86)) (q (w 0x2c7c0ad4195867e 0x1f0c3c1899b06a2 0x37442c884d07ae 0x3143618e3501ca) (w 0x2464483811d0636 0x3e9c28a8e2a8517 0x39042d2863701b2 0x1e0c4cd88c706a2))) (q (q (w 0x216442687b10f86 0x24f4361811d0636 0x194c484891b12c2 0x544048828b0c9a) (w 0x26414381c5032a 0x26e43bd8d46832b 0x16cc1ed8193136e 0x1f9c71541c5823a)) (q (w 0x19c002851922b2 0x351c008905b0b62 0x1e0c4cd8a1302b6 0x216442688570f86) (w 0x47432c8cff0d86 0xee460e8ad280cf 0x4914693892d049a 0x22ac14a892c8517)))) (q (q (q (w 0x448c3c18b5a867f 0x1206361892d10b2 0x12040f2c1e512e9 0x26419f811d0516) (w 0x3e74496433f8bea 0xcfc48d44818516 0x11c47fe433f832a 0xba418386450466)) (q (w 0x5ac138907f0542 0x21c5c981df2462 0x19c4b0457f8206 0x15fc45592450c62) (w 0x17d437492451ed6 0x106c1988099050e 0x390457385fa80cf 0x47458c877b1042))) (q (q (w 0x31bc37f83468c6f 0x16cc720897501b2 0x16ac2da88e11caa 0x112c8d7862f0c6e) (w 0x22ac08e86a50d4e 0x349c1268ad32302 0x18de03389690132 0x22ac3248fe51e51)) (q (w 0xc9c4d686aa8c93 0x1b6c35a91e90762 0x19240e289750763 0x18644758f830c52) (w 0x19c1268637226a 0xcc404c82870dd2 0x19e0ca833f1236 0x13642508c171991))))) (q (q (q (q (w 0x21c51c89ef0922 0x30dc5b141958896 0x716361884d1632 0x314706854912dd) (w 0x47446381c51256 0x24240ca88ab03ea 0x4914693891b0516 0x7160338099050e)) (q (w 0x28547b5847f1375 0x1b0c426892d032e 0x65e03381db0132 0x6c461784831695) (w 0x398c0ff81e903b6 0x22ac0f281f50662 0x26448d81970792 0x23820cbc1c500ce))) (q (q (w 0x78c0fc888f13b6 0x3a8c51082a08363 0x24c040831102ca 0x6d40d78e690cd6) (w 0x169407e83bf16f2 0x45e449681b1118e 0x120430c88eb0792 0x26429c81c5032e)) (q (w 0x22aa0cbc06703b6 0x6c69228d27032a 0x71644788e911c1 0x3f40e284eb12e9) (w 0x80c0fd8287118e 0x65c10081b103de 0x804455809900ce 0x3ef2033c067032e)))) (q (q (q (w 0x14c20cbc5170c66 0x475a0e2c52101ee 0x1a7c804870b01b2 0x8ce83b823283cb) (w 0x76c463810f1c79 0x10a47068e6b2052 0x349c22583c31212 0x38fc463428ba48a)) (q (w 0x43c5d68c07067f 0x28dc87490eb18ba 0x19b434f86a7060a 0x93c8d58ad30546) (w 0x24240ca91b100fe 0x4914693844b0786 0x32408644838362 0xdfc37e869b1f4e))) (q (q (w 0xa4c195843b21d6 0xbfc5698c5d055e 0x43c91e8a8306b6 0x6440fa80e302ae) (w 0x19b4874844b0786 0x1a6c0cc8fa689d7 0xcac21c90eb06fe 0xbfc56982af0526)) (q (w 0x43a491e8a8306b6 0x150a149c3bf0b4a 0x3e9c0e485151de2 0x1d320e4c10f0a72) (w 0x3640ab81e903fe 0xefc149810f0392 0x19b427588c70b4a 0xa2c426899b032a)))))) (q (q (q (q (q (w 0x1b0c42c87830906 0x112c1e189090362 0x26403392451a4e 0x169419f41c98a72) (w 0x92487581e5021e 0x18bc34c86a7046e 0x112c1e189090c4e 0x1e0c0e492451a4e)) (q (w 0x6c436188590ec6 0x1e220e4c09900ce 0x5e419e831f0236 0xe44071833702ae) (w 0x21643b187830fbe 0x41c804428b8d86 0x2b4c14588c70b4a 0x3224143800f049e))) (q (q (w 0x349c22583c31212 0x24b41008067248a 0xa4e04c81b10392 0x38c14591c902b9) (w 0x21643b187830722 0x397c19c428b8d86 0x355217fc3190d52 0x16ac2da853f09ba)) (q (w 0x150c2a281410942 0x145428f800d021e 0x102c5bf86ab21f2 0xcfe1a586db0d72) (w 0x1a6c3508d1306c9 0x3bc438b88e68907 0x1c2491283cf228a 0x46e419c83810d1e)))) (q (q (q (w 0x120c7d380d914f6 0x120e17f82010a72 0x9cc1b290870539 0x574006810f00a2) (w 0x402406c80f502ae 0x1e0c34c86a70c46 0x120a275c6c310b2 0x40a43a3870d04da)) (q (w 0x1e0c3ef85f50d82 0x21344ea88590ec6 0x2b4c11b866d0d86 0xa2c46385a509d6) (w 0x80414982871912 0xf0c48481c9125a 0x349c03381b10896 0x3bc2241c099248a))) (q (q (w 0x150c1398141067e 0x3e9c28a8521001a 0x120c087815701b2 0x13ac569823705fe) (w 0x1e0c79f866b0cda 0x21344cd88590ec6 0x231c2d282930d86 0x72449682010516)) (q (w 0x349c22583c31212 0x14e40d88067248a 0xa4e04c82871912 0x189c317823703c9) (w 0xa2c46385a50526 0x1d8c0e4892d0402 0xf0c48486c310b2 0x349c64481b10896))))) (q (q (q (q (w 0x19c04c8287248a 0x479c1fb91e48363 0x22ac49680870393 0x24b20f2cf6b04ea) (w 0x7940a8809123e6 0x2460d880670132 0x2134925843112e9 0x3bfc00686c3048e)) (q (w 0x23fc2bf808710da 0x6c403380990bea 0x796048841b1ed6 0x2cbc14d82e515c9) (w 0x45140e189748527 0x3cac14982452496 0x7941e488ab064a 0x19c0d882750122))) (q (q (w 0x102c0e340918132 0x13fc12683c88387 0x70c53141c79cda 0x11e402591530792) (w 0x18642719179038e 0x6c404890391e66 0x19e29c809900ce 0x2cfa048cccf0729)) (q (w 0x5041b240998a3e 0x348c66186868363 0x36620e1c5970e7a 0x44443d08757170a) (w 0x436c65f41e587a2 0x46c23185468527 0xbfe28c8fe885cb 0x3402145c1f30515)))) (q (q (q (w 0x6e4250433f9a96 0x165c516872f135e 0x6e6787866d0cd6 0x493a1cac06712ad) (w 0x3cf424a43c3863a 0x386c4f7852111fa 0xe542cb8d270896 0x58a218ce31248a)) (q (w 0x7740ad41638e5e 0xf6c44a41dd822e 0x13ae55791548907 0x14fe352869b1f51) (w 0x15266678b610ead 0x6c22bfcd391099 0x1af483c41b184fa 0x14fc400462384ea))) (q (q (w 0x3c9c54a463398b6 0x124c32285011926 0x11c413b80730a7e 0x18cc07b810b001a) (w 0x2c540fb888e8a7f 0xf6c18d88c70722 0x24b44ba84eb1236 0x24240e181630a1a)) (q (w 0x18cc06c80fd09f6 0x14e41e4902f23c2 0xe547b585970862 0x3dac29f91e082c7) (w 0x58e218839502c6 0xd1a0e1c0c32185 0x13ee38584eb8c4a 0x19c1e481b9009d))))))))) (q (q (q (q (q (q (q (q (w 0xcfa0dcc1630862 0x19c02781b90e62 0xa72027c3950862 0xabc60a89ab05d2) (w 0x120402740679662 0x231a0dcc163246a 0x1f5c211829d83e6 0x19244ba83db0906)) (q (w 0xcfe48d83c50702 0xca419380670019 0xcfc27d40678d3a 0x6e42cb8f2116f2) (w 0x19c1ca86290762 0x45e4027824d226a 0x58c30c923511d6 0x1af435543c98862))) (q (q (w 0x19c31486fb067e 0x19e30c9179049a 0x120c3bd9227118d 0x364324811d12ea) (w 0x14ac03391431236 0x23ac1d883c90212 0x934314913522f2 0x58c91a804f0c32)) (q (w 0x122a033c1b90862 0x3dc0068f3d08e2 0xe542cb8e0713de 0x71c336804f04aa) (w 0x19c736844b0c4e 0x13e21881630c32 0x19e1c881fb1431 0x58e18187550f55)))) (q (q (q (w 0x6e64b1865111f5 0x37720e3c64f12c5 0x16cc08e88531c8a 0xe561ed908e867f) (w 0x5a41d8c0751ff9 0x83c6f68abf02de 0x1b641f287168793 0x120609c8a1c8863)) (q (w 0x1a84241c5d50a99 0x30ca27dc6bf1786 0x1754678453f8216 0x11ee23d835a8c4b) (w 0x3eaa319c07d1df1 0x21446d5463780fe 0x16041cf8aea8c93 0x98e13082628d0f))) (q (q (w 0x1d443f8857b2185 0x17442c4860a8d3f 0x98c65483508dfb 0x1bfe18d80dd01ca) (w 0x1c3634b869d180d 0x14423a6c69915c1 0x484a24ec49d093e 0x162c36e849d1c36)) (q (w 0x85c304849d8a3e 0x26c23bac58b0c1a 0x147c62d857306e6 0x1b74384858b0dba) (w 0x1dd63ba858b0c1a 0x1e260fe81e710f5 0x1dd23c7c04d06c9 0x1f9e39e87b18b9a))))) (q (q (q (q (w 0x3f4a3f9ce1b10b5 0x1f9c4a548018b9e 0x205e7be88c88fcf 0x22b2429cf7d11c5) (w 0x49bc48548639efa 0x214c2e288631692 0x17d43848381102e 0x1b742c58a530696)) (q (w 0x8ac10c81db0e7a 0x3df44bc48178fce 0x20043f3804f102e 0x238a40bc73d0dba) (w 0x48dc2d5890b14be 0x205c529860d1522 0x1cf43f387090702 0x214e0a886dd0b16))) (q (q (w 0x22b424e823918b9 0xef440b8a910c26 0x1b742c5873d0e12 0x31043f3804f10a6) (w 0x25c211cc73d0dba 0x300a24ec04f1ba2 0xc543b2835d0d2e 0x1cf412990e90876)) (q (w 0x326c68183250772 0x162c2cb8ca48b17 0x302468d8d928b17 0xaa41de828120de) (w 0x1afc09f90eb06c2 0xcb400580090e7a 0x1f9e32d894c8ecb 0x1d9447889471ba2)))) (q (q (q (w 0x119c2a64765893a 0x41cc0868c5a902f 0x1f9c4a348538a3a 0x374442e885311e2) (w 0x162c24e87650b2e 0x1d962e982f48b17 0x41cc69e85d317d1 0x1cf411c894b0a3a)) (q (w 0x162e24e858b0fcf 0x252a3f3c49d0fcd 0x3f6c338449d893a 0x1282338c73d0772) (w 0xd7c2e9842b1fb6 0x214c196813f1f1a 0x41bc33891991932 0x1cf43f3849d0d7e))) (q (q (w 0x205a1afc58b0472 0x174c6df449d8ba6 0x19c602f90468b17 0x165c3f3cbb10941) (w 0x8ac11c873d17c6 0x4e42f9481786be 0x308c62e91ed188e 0x18345d886130a22)) (q (w 0x8ac21482390e7a 0x165c1af8c9b102e 0xd7e35b84828473 0x120e1cc83a119c5) (w 0x3cb204cc5910131 0x3b9240bc67f08e6 0x440ab4853873e 0x33f43d0401182b6)))))) (q (q (q (q (q (w 0x15942d4485d99f2 0x21ea2b2c5370a66 0x218e041807d1ffa 0x218c46b83b11109) (w 0xec60b781691be2 0x14ba431c3ff1435 0x21b6250860f0b2a 0x39d2445c39d2435)) (q (w 0x3a6c09348958d52 0x95460f8b6e824f 0x23ae2bb849891d3 0x1494196813f01ad) (w 0x1b0c7178cf691e3 0xd43db48fb98ca 0xd4c008815b0642 0x32dc3c188fb069e))) (q (q (w 0x1ede36188590f86 0x3342485c20118c9 0x28cc1a1490d93e6 0x263619883810732) (w 0x52a01cc3910071 0xc6c50649ad818e 0x3fac03d800c935f 0x23fe47f8275053e)) (q (w 0x29e44cd89e91039 0x38c913877d0ef6 0x26de1c98fb6903b 0x10bc05980fd0465) (w 0x403c782816b0492 0x1340258a631fd6 0x13fc51c8491234a 0x4632119c0870896)))) (q (q (q (w 0x14a48c144ff966a 0x1e724dcc5150aea 0x27ec2e449bb895a 0x16762ce8eb08b93) (w 0x1b324e4c1f91b69 0x16545f049db8e76 0x28361f28d2a93f7 0x1de61a787792105)) (q (w 0x184a50ac5990a6d 0x3a0a50dcfdb034a 0x16243064a1d8ba6 0x297e2cc8d189443) (w 0x1d5c28b85bd24b5 0x39407180dd0b0a 0x175c67a47f58fea 0x15347e3848c94c7))) (q (q (w 0xc6c1c98e7894f7 0x190417786889523 0x29dc22142ef8c8e 0x14453d4443887a) (w 0x43c3c18a1302b6 0x29ee2a9885910ae 0x2e4a54ac08d0355 0x1a3c3f64a9f843a)) (q (w 0x176c1098f3895a7 0x2bce2e98e8495cf 0x282258fc5cd1d09 0x1a342a24a098456) (w 0x1dd639787749663 0x122c59fcfad15c1 0x95c010848e9693 0x2b8431382c70966))))) (q (q (q (q (w 0x2d2e0808532891f 0x2d6e07780ff0019 0x1d3a545c1351515 0x40d40024b6181ba) (w 0x1b40ec4b79996a 0x268c5bd909c970b 0x268c8964b7b94f2 0x3a342984b8994f2)) (q (w 0x2f8634d86ca9743 0x15f43004be38a62 0xb412d4be989ea 0x386a601c5371d72) (w 0xa412d844b1cb6 0x112c57040299806 0x2b86016927284b7 0x88405f84df0169))) (q (q (w 0x301e1848bc69807 0x2862607c5e11ded 0x2cc43774a198726 0x1ebc3b1899b10d2) (w 0x16c42788860982f 0x9a43dc815a983b 0xb5431e4c2f80ae 0x1efc3bc8691106a)) (q (w 0x99c6cb83d706aa 0x1c343654355823a 0x1de634b86c48e1b 0x183a3dfcb0921d5) (w 0x32b42a9856309c2 0x1532270c6bb0a3a 0x190635d864109ce 0x20d602b803b02b5)))) (q (q (q (w 0x168c2c88c030941 0x1aec2398bb49613 0x300e6d68ae0976b 0xaee15d82b5083d) (w 0x6aa61bc6191059 0xcf2637c0c7019e 0x63a649c0e3073e 0x14846bc418f8ad2)) (q (w 0x3941c582629933 0x28f4577888b01ba 0xc6c3e1876306a2 0x326e18d89b684c7) (w 0x1eb408d91390605 0xb4c3d2876f0eae 0x3ae2652c4270846 0x2e440da4cc38b32))) (q (q (w 0x46cc1a74b91835a 0x33d63a0843c999f 0x33de1cc81f7084d 0x183a680c5cd1ded) (w 0x11345a54d038bc2 0x344e2c885309697 0x112c73286a50c55 0x285607e8a149a57)) (q (w 0x46ac24a850715c5 0x38c58a4ae3889e 0x1c5269cc31b03e6 0x275434f8e7f09a6) (w 0x1f5c00b80df0076 0x286458a8e790b06 0xc6c5658b730846 0xe641ed8d390da2))))))) (q (q (q (q (q (q (w 0x28667be89728d3f 0x5bc29880231919 0x87c2cc8a151be2 0x34e609685529597) (w 0x34f624d849f0b51 0x14c26a3c5b31aad 0x352e2ba85811466 0x96a6aac4511d01)) (q (w 0x96e34d86991eaa 0x2b3259bcb3719ed 0x1c8a566c39907c2 0x11f480947239766) (w 0x2ece6b3855288fb 0x147474e8ac50bc2 0x33243f94d57828a 0x165c36286970d36))) (q (q (w 0x33a465647f38e72 0x35e6003810c99d3 0x9720b9c6b102e5 0xc4457a4d938616) (w 0x366623b8e2295eb 0x351a6d6cecd0c21 0x42644c24db18702 0x37362d9811d1b6b)) (q (w 0x2f765ee8c071809 0xdf435585710dcd 0x1b9e0c88a3286fb 0x32c2a8856d0d55) (w 0x34435540cb818e 0x14c4299856709c2 0x186435d851d0196 0xd8e1b1860081a3)))) (q (q (q (w 0x342270cf6d0d85 0x15c3a840098012 0x113c8d240d180ba 0x159e2dd8a6c8aa3) (w 0x5722b6c3db0e29 0x5602c80af002a 0x46b2057c9811489 0x15fa4c0ce650896)) (q (w 0xfb408a86c31c66 0x16ec1f087188aff 0x1adc8e891d494db 0x1cc435b91d2980b) (w 0x112c6b3848a980f 0x1cc46024dd19d3a 0x16ec0f485fe9bb7 0x37fe0878d1a9bbb))) (q (q (w 0x1f522bfc5bb0afd 0x143c38b4dfb9bf6 0x16dc27885f88a1f 0xa846c9829e8b6f) (w 0x381e23b8e589b27 0x1afc196813f06c1 0x29f62258a7c9c2f 0x270a5f7c10117dd)) (q (w 0x2b647b24e23820e 0x16ec7524ad99d12 0x38fe16d87a49c5f 0x35e259ec5911679) (w 0x419c2b94d798016 0x16448dd4e458a5e 0x39460ff8e909c8f 0x10e272ccd5b11a1))))) (q (q (q (q (w 0x2f1c5994e5b978e 0x1c82184c309194e 0x11546884b338dc2 0x398e15987b69cbf) (w 0x1c947a282f31019 0x2b6452e4e6b8db6 0x39ea56cc51d1c72 0x1b443434e7787b6)) (q (w 0x1a2617986888d0f 0x39ee2268bbf1a35 0x100a5b0c0e516c1 0xafc46744038b66) (w 0x4c52d437186e2 0x2e12467cb7701ca 0x2b40e74b858a12 0x3a06195817d06ca))) (q (q (w 0x22fa261c62d0985 0x3d9a316c8a301c6 0xf4c3aa4e8983f6 0x11c487243d387ba) (w 0x149c55d43dd8d7a 0x2f4c17983648a4f 0x1f8a55dc6bd04f6 0x1484355837501ee)) (q (w 0xdd619286190d7a 0xb2c3f1c0f7068d 0x9ec15782530c52 0x2f4e1ba83250c32) (w 0xd94355871f0d11 0x138c19280c7019a 0x18645e98643105a 0xb2c1a34e8d8d7a)))) (q (q (q (w 0x1282165c2530c52 0x3fb257bcaf70dba 0x11e43558af7156a 0x485c55d813f01a6) (w 0x138c74682cb055e 0xdd45e9882d0c86 0xc9430c86bd0016 0x9545b7800c86eb)) (q (w 0x190c13e8ab5801a 0x2bde35e83750c32 0x94c165852b0c55 0x2f3c38f840b0d56) (w 0x20b40258abb06ca 0xc9430c8ab504fa 0xb2e57b86bd06ea 0xdd635e847721c9))) (q (q (w 0x742416c50b2429 0x6c20e8c17f0ba2 0x2cd456f41b18d7a 0x79c4594abba1d2) (w 0x2bde09a8c2a95bf 0xc945a28bcd0831 0x2f3602586468833 0x2f4e44481eb11b5)) (q (w 0xaba746c60f0c4d 0x48d44b841cd839a 0x12843378e8c9d23 0x1af490b81cd0c32) (w 0x736006804b04fa 0xb54269855b15b9 0x1f7c21087170e2a 0x12b442689d510b2)))))) (q (q (q (q (q (w 0xe4c58686d11b56 0x1282751c84f1346 0xcac53b4ea58b2a 0x3c441ad82a11d63) (w 0x33da47fc8ff010e 0x9d447f4cf78602 0xb4c2538a4491ff 0x33f421384230dea)) (q (w 0xda41d14cf999f2 0xb5c34686ef0de6 0x266c7a090530a86 0xd45b643a3823a) (w 0x266c42c87c3006e 0x1e6c8ab4035909a 0x38c7cf479b88ca 0x33f6108843896db))) (q (q (w 0xd4c008803d16f1 0x1f0c08e8cbf149e 0xd42527c8590f06 0xc5a5bcc34f22ae) (w 0x10046bb87370baa 0x1bc218bc6bf1b46 0x10861cb8421056a 0x32fe4c282df1b05)) (q (w 0x7526bbc213240d 0x1cc44764da382fa 0x101639b840491db 0x1dd2766c6b30d91) (w 0xff454147758b9e 0x220610b88809507 0x3a3a425c5951095 0x1ce45a14e8f8e72)))) (q (q (q (w 0x23a608588e89687 0x218a400c6e11001 0x148c58f4863828a 0x2c7e2928d388a47) (w 0x2cf2692c6bf1a49 0xff455d4b3d8a3e 0x34e675d8df69577 0x19026fbc10720b9)) (q (w 0xf43cd464188e6 0x116e22d8c1c8f37 0x23ea184c2210611 0xe6459b48fb87ae) (w 0x2b8e03f8ae2966f 0xb7260ec119185d 0x193446e4c2f81ea 0x28dc7c54ebb91be))) (q (q (w 0x9d431183f721d2 0x3b041668b909daf 0x2e461cb87b6859b 0x21920cbc5bd032d) (w 0x262c3924865872e 0x16f42874ee5a22e 0x3bb687888430932 0xe7484682b915dd)) (q (w 0x213c4d188590ec6 0x275e2c089d69dfb 0x1bca618c2a91861 0x39aa2adc6d30ab6) (w 0x3ad2397c5d50e5e 0xd7277fcc6310d6 0xe7c4f24f0ba1d2 0x3c3609b800c93cb))))) (q (q (q (q (w 0xdae1b58369069d 0x2e12787c0ff0691 0x17547424b85811e 0x6fc2b64f118d6e) (w 0x3afa78ac1f307b6 0x16c43cd4ebf81ea 0x3c5e08e8e2b0a86 0x167c3098be52009)) (q (w 0x183c9224be58446 0x3c7e027894920de 0x1734305850d1a4d 0x88c02789491e3e) (w 0x174c3054f1f8b3e 0x1ce44b58f1f0a0a 0x2f96111859f17ca 0x25240278f7d12d5))) (q (q (w 0x36449c4be597ca 0x316c495838103d6 0x3104384896f11be 0x1b743ba85d10ad6) (w 0x2ec430684a10b56 0x241c5f2888d0b3e 0x13c4b5873914d2 0x6945a147759292)) (q (w 0x1ce476987751d1e 0x1dd64a4804f12d6 0x184c0d287791f65 0x25ac2cf87390eea) (w 0x25ac7478949009e 0x286a0d2c949009e 0x29742e984a11da6 0x1ec42cf906f15b2)))) (q (q (q (w 0x349a39cc1a50e72 0x6942cf92451dea 0x434a0d2c73912d6 0x15dc27e459f899a) (w 0x360a252c4a50932 0x1b0a27ec4cb0992 0x402431547399dfa 0xe4c0f58bda8eeb)) (q (w 0x241e18891ca8ef3 0x440ab871b0009 0x21343c1899b006a 0x7a43618eb310b2) (w 0x288250dc5810b6a 0x16647264a218ba2 0x2f6e1928c8494d3 0x16360bf858d0ae5))) (q (q (w 0x2f9628f85891c35 0x100a642c63b143d 0x3b4e3bd87831056 0x2b4278fc24f0545) (w 0x29c17984790096 0x792053cbcf09c6 0x2fd418a41e59b2e 0x110421e82bf0e46)) (q (w 0x1ab43a242bf8802 0x2b466f8800c8e47 0x28f201ac0330069 0x123a242caef090a) (w 0x123e30c8e6d0896 0x2f3e28f858913ed 0x1d6c0c2817b1a5d 0x20a4725475b8a42)))))))) (q (q (q (q (q (q (w 0x2fbc0108f7e97eb 0x4dc78141038206 0x2aae1928aaa9c97 0x124a690c5a51a41) (w 0x9d40e44f0388d6 0x55c1a6815c8393 0xe5c3328d70869b 0x3f40b74d7185fa)) (q (w 0x3c9e2d98cbe9e43 0x426a560c2271581 0xc8473c4f298b66 0x114c29b4f2d870e) (w 0x3a0413c82ae88a7 0x17cc0a0914506ca 0x30d661a90488be7 0x39de43a87df1ced))) (q (q (w 0xa629780291f11 0xe5c17e89f921bd 0x21ae4358dc293f3 0x1f5c3ee8a130805) (w 0x35f673b8d7c9b87 0x280a73bc3db1dd1 0x18ba740c5ad0a2e 0x4232317c2490cde)) (q (w 0x1cdc4004ee98576 0xabc58d8b029003 0x3cc627885fe9607 0x46fa799ccf90c01) (w 0x129c3774f418022 0x3d027a2c57d0bf2 0x7a44f6811705fe 0x1fc78f4f418b6a)))) (q (q (q (w 0x3d1e08b85469e3f 0x1cdc1d58bdd057d 0x1a8c2338316857f 0x1d5218bcbc309f6) (w 0x16cc51443ab87ae 0x28a626385f889f7 0x3adc08a81e71721 0x2f7608c919e9723)) (q (w 0x3ade2ee820d20c9 0x3852599c49f1665 0xd0a7a6c1ab02fa 0x20927a9c32901de) (w 0x42f27afd02b155e 0x336480685ff0566 0x3efc5368ced150a 0x215c3ef89d51426))) (q (q (w 0x7bc6328859109a 0x12cc4824a6d87c2 0x24161cf8e928967 0x2422676c5cf1411) (w 0x196449a4f61966a 0xee44844f63928e 0x12a625484aa9ecb 0x1b0c42c87df1721)) (q (w 0x2e4602789728957 0x366a7b3c5751c5d 0x2bcc25041118222 0x3e1c6bd45238a46) (w 0x3db606c8af38a72 0x3dbe35a86e10e49 0x43027b8c69b0831 0x1ddc0748cb507ae))))) (q (q (q (q (w 0x5c12187950f26 0x1e5645b81268eef 0xc265e38309224d 0x2e2a65ac201083d) (w 0x32346a84b8b8b22 0x491447f91e0991b 0x136e26d84a091ff 0x329c18783f91b45)) (q (w 0x368e3078ec4861f 0x3b162368e7b0921 0xfa48cb4f7780fe 0x3e16703800c9f07) (w 0x381a7c4c59508a5 0xf344844f8b826e 0x2f560b08bd4879b 0x19447c6c6af12d1))) (q (q (w 0x16ec1f68ae89f33 0x84410e88e1118e 0x1cec4b9873f12ae 0x3e7654689750d9a) (w 0x8dc470812f0509 0x1d8c4ea833b1342 0xe7c55b886910be 0x231a142c91b0636)) (q (w 0x3c6c06c828501fa 0x23e438186af1726 0x1cfc4ab81511f32 0x25d4366873b12e6) (w 0x24f448d8f9d151a 0xcee07e8b92850b 0x2e02381c0711bd5 0x1c0c00680ed0252)))) (q (q (q (w 0x23e41328b0f11c2 0xcee18d8be70676 0x2c3e18d8e9702d1 0x4a4006807d0aa1) (w 0x1d8c4708703161e 0x2adc574886907da 0x16cc19d88c7073e 0x1a6c34e89691296)) (q (w 0x258436586af06f6 0x255c4b98f9d050a 0x246c366873f0e76 0xa165468975127a) (w 0x255a19dc7031ff9 0x275c2a8c6cd0e7e 0x37c239fc12d1296 0x372439f800d1486))) (q (q (w 0xedc46383ed1212 0x246c6ea89090702 0x5b439fc8e11212 0x2a344ba80710e06) (w 0x24f414289db12e6 0x5a419d873e93af 0x37244eb800d01de 0x276c4b98a8d12ea)) (q (w 0xa1649e82851212 0x1b4404b83a10de5 0x159c27c83ed0b76 0x268c43a878b0b02) (w 0x252a04bc9a110de 0x25c616856786f6 0x255c44788e1118e 0x8ac1138211043a)))))) (q (q (q (q (q (w 0x276c4b9828503b6 0x28fc54689751236 0xa1655f816e812f 0x1c4c1a1407d80fa) (w 0x2d3c4638109076e 0x1dec4108bc5111e 0x4152132c26520a6 0x266c82987138c76)) (q (w 0x16045a78a051042 0x23e466088c703ea 0x4841e788e104ca 0x16cc08e86d11b6a) (w 0x1abc4b4837b1296 0x276c4b98a8d12ea 0x22ac48d855104cb 0x1cfe04b8909147e))) (q (q (w 0x12823c5c65112c1 0x3cea4ebc8491b7e 0x162c30686130b9a 0x2e062ef8b32961f) (w 0x3d3c8498cfb0f49 0x3d143d789d51e4e 0x1ed450986d10b66 0x2382660c76310d2)) (q (w 0x33042bb8f410e1a 0xd9c35789692022 0x3d141e78439194e 0x252c2d98f970e2e) (w 0x27544cd86d106f6 0x2adc4638a130f5e 0x1cd44ba876310d2 0x223c366873b12e6)))) (q (q (q (w 0x2f2c4ab88f91ef2 0x1e0439f80971156 0x15ac0ea43678f6a 0x67c47084a10a62) (w 0x377428485030352 0x27c3fd80bd016a 0x25a400690a700da 0x15f43578e4d1d7e)) (q (w 0x10b437985750aee 0xd9c1c08bc7086a 0x284c3d789d50da2 0x1d8c4348ab7118e) (w 0x1cec4b9873512ea 0x3de4447893d0d9a 0x22ac5e5895711f2 0x1ed43c0873f012e))) (q (q (w 0x25a44c0878a833f 0x24f406c86af157a 0x21a455b88c7033e 0x25cc39a89750ec6) (w 0x255c36688f90e76 0x27820cfc73f1796 0x168c3a641a9820e 0x2584365844b0052)) (q (w 0x1cec47c83310ca2 0x1cfc36686af12d2 0x218c4a54029927a 0x351c18c88e11236) (w 0x16043d98ddf1d26 0x1b4407181f5073e 0xd9c01488c686cf 0x25d44ab88ab033e))))) (q (q (q (q (w 0x1b3439d89730e6a 0xa639f80971796 0xe0421c870d146d 0xe745e8419f9d26) (w 0x2bac71389a7140a 0x1da2216c5b30da2 0x7fc44780850622 0x25842ba8a73085a)) (q (w 0x2af434d89810a62 0x36436586af12d2 0x36d41e783e5033e 0x16cc090811d11c2) (w 0x1cd44ba873b12e6 0x25a20cfc91b0ace 0x64c82990550c76 0x266c6c1837b1296))) (q (q (w 0x16cc2b3419393aa 0x246c0cf87af0326 0x25cc39a8975147e 0x351c2b341938e76) (w 0x231c0fa839f0b02 0x25d44b980290326 0x255c36687350e76 0x25c49e88ab1796)) (q (w 0x9a459040298e7e 0x20243468afe8327 0x994455419f8b66 0x99611a80970aa2) (w 0x484343911511c1 0x1cec4ba89730b66 0x1b340ed841b0e6a 0x2f2c4ab837b1296)))) (q (q (q (w 0x9944848a3f1236 0x1d9425040298052 0x1cf43d885971d3a 0x168c3a68d7284cb) (w 0x147477a844b14e6 0x2f9476384a0885b 0xf8c4ab84a30b32 0x65c58c85b30b86)) (q (w 0x10b44a5811d206a 0x358c39c893d248a 0x27544cd89690da2 0x238488a88c7109a) (w 0x1d8c4f287c31ce2 0x25cc18d86c310b2 0xf8e11b903c832f 0x32216c5d10b19))) (q (q (w 0x65c4ba41a98352 0x159e027894a832f 0x15ae06c8f4914ba 0x15ac19b458d947a) (w 0x13c4b8456b8636 0x233c85181568c77 0x1f0c18d838903ea 0xadc36188590f06)) (q (w 0x334417042b78666 0xfac16c867904ce 0x3f8c31a8a0c85b3 0x15ac15b82d9074a) (w 0x1f0c3b189d50b1a 0x1b0c42c884d10aa 0x15bc6e90636 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1918587496001439842308),(4,1040457422702567571),(8,1261025489527685125),(10,693328631907169929454030012421),(14,515044718053547161499015979150),(20,16711688264),(23,76170776127303093832450181),(26,1697904891965546503),(28,4685909879623765975069),(39,16979533911),(49,76473081297118850762317849),(51,29318849481636657039179805),(62,905311496300445829),(72,19647295278696244109811718),(74,8117414157133750182035),(75,136902150922312),(76,140202430685341),(83,345767763400611756925353383680031602245791),(85,139104932864215),(86,113260906021007),(87,56826586148181901351099326660969087020),(92,62870636553997930703454343),(93,515044718533180521813973803150),(98,299612320325443395514253123604),(101,74357276821027540949966995),(104,1787969185918369801),(106,100067639189659),(117,1071983720075411639),(124,5903665252851260727429),(125,815247201072816281),(129,99516071092357),(136,51509674068472335329081600336944357380),(144,69824827285535),(147,6936816843471500443858233213370372),(177,2140043014223769698320),(184,8376949633909195151582347344945156),(185,136904298913985),(188,96725429056282854917668884),(195,819741999438700567),(199,995397782834733202),(201,255044061059598031454329839623),(202,1139536613296382105),(203,5152356030625023183542527476539417),(206,1008928926440464542),(207,38386973855493774584840214),(210,1139537164662710374),(212,945866433203683462),(216,8523251546600273862791),(220,1117018063188721767),(222,7674732831760427630725),(223,1724914395572043808),(224,76473782489586229948162196),(225,1033125767164584837124),(226,14765432979),(227,1117018059967357001),(228,1040437629076971656),(230,5172586446448372684998147017162884),(232,68010157743385838343037070),(236,62870046294216368882516103),(238,10330568511489306730504),(239,16980025501),(242,51509674140275880401838574466934915076),(281,69219268278163375589236889),(282,2039862),(284,139103321989303),(301,1135042911153168585),(305,1072093854982382836655056953366),(306,1139534415212912833),(319,1035946123473518759),(322,87971198992518),(324,4095636594410358423596),(325,299611715862578624195939508249),(326,689131017068421252),(327,38083487868852574695555102),(328,10330568516987066195975),(329,520014102812356786808349774545902649942038),(330,1008912431551160473),(331,711654512695975969),(334,85766269313049),(339,220455974060076),(347,42039411532330251279429541902944739353),(349,544995482657988640),(351,77078097811932906299588765),(357,127008962437301),(358,623993416772076007855203000468),(366,120960038019220),(370,12618036868861837647879),(375,9372054001961546662086),(378,9445746397716005118153),(383,1540282755445891091),(388,4462608014786180301107984052879496),(391,549703714644373313368162967694),(395,77077323003650212942504105),(407,5071211535724672334564730135298228),(413,7416311780993062330500),(415,38387195238940657437827097),(422,123622995624112820179902484),(426,2089328375840462830992616904319001),(429,104465886920854),(431,1148541614467727558),(433,29319845686869884097708052),(435,762629399556626653201058471961),(437,1396149423549374486),(438,15237452002731642806327),(439,126035017979635242799349786),(440,12819341489),(442,1040455773166428295),(444,69820152100728444130148407),(445,2040023),(446,76776087812551869449257115),(454,1711436584052023325),(458,38385793119740276307689504),(461,18135916674775919785852948),(465,562209611018724086137806109663644539387929),(466,37479061866046405432614940),(467,37478951172067865758367772),(469,14351859657960319279148),(471,103915996954781),(472,5903647235698736742416),(473,3468379739159299039239),(481,762601289743627086167227383814),(483,10330415394599735599109),(484,10671562897),(486,9408969986661927780404),(489,1751935993403244575),(494,1040455772226904199),(497,1387199404939075637),(506,1499256),(508,106115691282591),(513,124834577955048838641868832),(514,1148541613930717359),(517,140200551833772),(518,9408654724793481027741),(523,6641530511650326749316),(524,9076662876011016405140),(527,544971293066657824),(528,114859759342613973703311405),(532,1148557006153900192),(534,9224385467181551575197),(536,1720444882952609847),(545,9445602263833949544608),(546,693269394247027544480156811270),(553,120960037585029),(557,3579060206902842753046),(570,999917328669073543),(573,69520835587228885514117270),(574,4665501443022380666878840074731654),(576,8523364151435908800665),(577,38085775287639561107390493),(578,93089317490890625937285126),(583,76170850062918520694800552),(588,224306412503116),(590,9076811512392852299977),(594,1010260626437822830896550051856),(596,1711436586065436741),(597,37783396267791063751843865),(599,1040437629076996246),(601,130306759336135),(602,554659404659050867546205044872),(605,7564052382712339865754),(607,7121258456903845126292),(608,1026935627428962436),(609,4787215711312213236697871265726632),(616,68629144009654251201440942259461283910),(618,968384434159108228),(619,9445602263833949479057),(621,122610177941708),(624,544953148775759880),(626,1387141674538803220),(629,71637304308265030409142420),(637,38388007003771790749605943),(638,1720444885033164879),(639,869294245563146388),(647,115465919361883271307444302),(653,1751949738842415122),(657,9076811512392852275335),(659,9076816019291618295955),(671,125906229543045),(676,1002816059321899812604786917382),(679,122060220711062),(680,16711688288),(682,1148536115969646727),(685,1711436584253612092),(686,1801492083522560018),(687,1022608294668062850242652594198),(688,124826092304153396034289690),(690,9298167931629485654164),(691,16980295801),(693,93096622707796287437578265),(694,14093884496544365289527),(695,1004404982089474194),(703,4686017983607143129113),(707,1540282755714834454),(709,9445746393866841956512),(710,93096622707793538524151833),(717,139103322218702),(718,8302034745000006516893),(719,1720444885033148487),(731,12987079838376689000521),(735,1540281106178498585),(740,29017724957496355706208286),(741,115465919361872275654205518),(758,71939277553794797391716487),(759,1540300897656692758),(761,23204081787855600190437895772152417621635981508743),(775,125908712800453),(779,224307217989731),(783,1022576255403432186992226877477),(785,1040435979809628329),(786,1148544913673740489),(790,7895909108658213396501),(791,1031437027764445353),(793,110511187476613),(795,905320293735932037),(797,16980574295),(799,619042261483807790925434208406),(800,1040455773166649551),(802,130857387475110),(804,13909408048607880814645),(814,1117002666804551721),(824,10330361345906179227665),(829,15052980062794308763721),(835,38388006895683748143300637),(836,139654017433791),(842,1878068121400131634),(847,38388006751547119590703133),(855,2040039),(868,139104933036225),(883,86321931657268),(885,11806479192865621934111),(892,67103020796430335752716433),(894,1013430326641557663),(895,8052884153005523859052699559600149),(897,905311496703254663),(899,63477573991950504935607605853692813374),(904,9335079445721226248392),(905,6936898554770341732061924385153049),(909,1540282755446136851),(912,77380661420849021262217422),(913,9482761497898582278336),(915,1153061708313116862),(916,7896021713497137275014),(919,9408979023552627572951),(921,17114800353),(924,4686036011199792324653),(933,213856219611140),(934,1135042911152996548),(935,216055242866692),(936,218254266122244),(937,1860020734655873062),(938,213858904293420),(939,222652312633348),(940,224851335888900),(941,76170591592305613681623187),(942,15385147558008749203476),(943,314467903397401870129397424169),(944,3449175),(945,3547445),(947,21762140573662811898560516),(949,3350799),(950,3547409),(951,216057927548972),(953,3252501),(954,1031445274101579924),(955,421966752096641590490151750466759366475797),(956,37783396267791063617626129),(959,99517413433477),(960,3514649),(961,3547417),(962,3219739),(963,3318043),(964,711647910324084761),(965,15301664809),(966,3318049),(967,74356280566225577106915463),(968,3219749),(969,3252517),(970,465557787439442404442638990741024547184644),(972,3252519),(973,30830486416546752706707495),(974,3542193746400837730332),(975,216060075294796),(976,217707194990636),(977,220458121805900),(978,222105241501740),(979,224854020571180),(980,222657145061452),(984,1153060607929049303),(987,299601136839274751560570314774),(988,1265541735216627734),(990,3137847),(991,9076667379610174193814),(993,3547447),(994,1824007332880343058),(995,623996741465658408674327396512),(996,762601591975086493424551100422),(999,9408947493957323702462),(1001,3350847),(1002,1040435979809554582),(1005,4612230989720118878237),(1007,3547457),(1008,3252551),(1009,846776247694688403),(1010,218259904036963),(1011,9445746396616359248032),(1013,3514697),(1014,563017031751532604),(1015,1837518131762454546),(1016,217709342736460),(1017,139104932864201),(1018,67299104185161602566683815973759426581),(1019,69521167673649411661299865),(1020,77077544414117043620905126),(1021,3320778767723590647824),(1023,114856402354971227422957628),(1024,1148541614736023735),(1025,1134992872366907445),(1026,125357748330537),(1027,762589200042650530362150666244),(1030,9445881522749001547998),(1031,3514711),(1033,762589200042650530363560067078),(1034,6247229764068414440926157362839558),(1035,1148544913740849359),(1036,125908041670792),(1038,255041944922882352690147565590),(1039,8412530547011919970441),(1042,1107989974220185750),(1043,544988887534764064),(1044,15237447501881062907935),(1046,68009641311112967805321352),(1047,4686017978109585170463),(1048,3416421),(1049,3383655),(1050,10330505465492771381255),(1056,1724912745834758166),(1058,4686035992508094652447),(1059,68916889154720540321357977),(1060,140202833862860),(1061,1153045214564819145),(1064,3121529),(1065,11363757329598631878681),(1069,9445872513899271258316),(1070,980563370873363775201135149088),(1072,29319919505397767626555414),(1074,11806479192864682352657),(1077,14130777953351474946080),(1078,1031448024357421262),(1086,9445872497404247769248),(1087,113949781466451338357882935),(1088,8301967182756440096913),(1089,76472675441731484377055377),(1093,11363757328498919055401),(1098,13758783636),(1101,1026913084218597400),(1114,139102314987548),(1115,103374594981762691779411975),(1127,84629271732816998652125189),(1128,980554901272057160655507292189),(1140,15369412741),(1141,15053106167432971141196),(1142,1148557007093506231),(1143,9076838540037863366854),(1144,968374535534575763),(1145,1153060605781057684),(1146,126459139391609),(1147,1035951070872805472),(1149,4464404830053214715926),(1150,110512261185673),(1151,8412620621752239833209),(1152,9113718503640625643673),(1153,9076838540033634934916),(1154,11363757329598631878676),(1155,905329639316291729),(1157,4464548950739855474713),(1158,11437553349376742924335),(1180,314465182133594508309072961556),(1199,126459139653753),(1213,9298163434072474353694),(1214,19647258425752038611853334),(1215,12618036868861838114889),(1216,1135033013870600340),(1217,846776247090651269),(1218,1720444885033271358),(1219,14093884498192558907423),(1220,6383316631413488566420),(1221,140200686117036),(1222,6678523079537558298685),(1223,110511187443849),(1224,9408852908468268966048),(1225,28412966809682178847457300),(1226,28412966809682178847457288),(1227,12618009843414641926166),(1228,1148536116574019785),(1229,3383639),(1230,3383607),(1231,18740379584583234373206036),(1232,14093884498192760234015),(1233,3416445),(1234,14056855885013754445856),(1235,37783433323428041827393568),(1236,1108016365720461478),(1237,130857387319462),(1238,7895918115861831000198),(1239,26296424243129542303227924),(1240,837758051981418645),(1241,544759509646406076895413289100),(1242,28412966863725374375903252),(1243,4612230989719984816164),(1244,66800936748832883622002775),(1245,4021822604766240948252),(1246,1013432525530955935),(1247,131406270963909),(1248,1540282755446104086),(1249,86321663099012),(1250,120960373203078),(1251,16846127252),(1252,12986944728737324965905),(1253,1396149973036736534),(1254,11437373172956055117855),(1255,1153061709319864540),(1256,1148539965200285846),(1257,140202162249881),(1258,3383679),(1259,77380661308243635670163616),(1260,56826191963905616159858828),(1261,16980582593),(1262,87421443301508),(1263,1013428127551529110),(1265,115462211281029),(1266,11363757328498918924313),(1267,11363487112521276694553),(1268,11363568183911840456729),(1269,11437274089915827871769),(1270,12618009843414641926169),(1271,16980336836),(1272,869282149525799048),(1273,3137657),(1274,1148557007965921468),(1275,120960373399705),(1276,37783433323410446352719904),(1277,1153045213423935648),(1278,77076142159802075190575246),(1279,33551012250551835888664620),(1280,1148557007965921461),(1281,29319919527919614859722784),(1282,38387896273767753061204000),(1283,1724931989905735712),(1284,9408852909568585900185),(1285,17114833145),(1286,1720444884026351671),(1287,1148518521434792086),(1288,1148518522240098454),(1289,3514721),(1290,123708212748441),(1291,1445708813008764960),(1292,16711950460),(1293,20771641845889830722894291787378270230),(1294,1108009217821368518),(1295,115465033918161135642271766),(1296,1153045214363123871),(1297,120960373596361),(1298,1153061709319864508),(1299,999917328266420359),(1300,12986944728738600443975),(1301,124825391327875843876003871),(1302,1148557008301686972),(1303,1035953273654157408),(1304,869283249036443676),(1305,84122639171612),(1306,135802303979668),(1307,106115355779241),(1308,1031438677367398553),(1309,549700692219197856098387468438),(1310,1387138925356941332),(1311,2039991),(1312,1116976830227611700),(1313,10268876852),(1314,3320765255823988736044),(1315,17181909207),(1316,103366241001619),(1317,12617949331),(1318,12147925126),(1319,113944468511401040792485913),(1320,38386973832963681350492182),(1321,9445872513898734166197),(1322,9445881489758954447001),(1323,3088693),(1324,2531449),(1325,544965795038658580),(1326,14765711508),(1327,123709488013469),(1328,5829855722268025618455),(1329,123709488029855),(1330,869295344739147911),(1331,77078355922228152618000549),(1332,123708548292741),(1333,10330505479785952755729),(1334,113945944516662409476710431),(1335,139102315061396),(1336,121510666289309),(1337,14832746653),(1338,112713432350856),(1339,105015844151461),(1340,3416373),(1341,62644859306504351736242423093931540505),(1342,1031445274437066899),(1343,112713432014995),(1344,100617327526020),(1345,869295345141883030),(1346,1720444883154198590),(1347,116010759012502),(1348,9335052421375286984858),(1349,9408663735840825090183),(1350,17114800321),(1351,140204712927420),(1352,37781330218940160975044630),(1353,1153045214363123867),(1354,56825896815999337094086801),(1355,8523301086195570884740),(1356,119860861976724),(1357,9224371956933029240979),(1358,869294245496037512),(1359,7416460405278592147604),(1360,968358042658717828),(1361,118207768879236),(1362,2068961777548874065597864459100166),(1363,109957673000977),(1364,689133764974657566),(1365,968374537346662550),(1366,824242854582861956),(1367,100615582834820),(1368,1040445326731427912),(1369,215421214167891416914290016281),(1370,1031448571629682822),(1371,14020097521897922011165),(1372,130306960736462),(1373,1031430430359216309),(1374,112713432014996),(1375,10268876934),(1376,905329638242435217),(1377,1711489367120257146),(1378,135254830145686),(1379,11437553318590417354790),(1380,869298093920936096),(1381,123705595469972),(1382,38388006873149805678551069),(1383,720662262310830213),(1384,720660062952112260),(1385,563016480049299507),(1386,14161658060),(1387,8117414157133615865989),(1388,136904097628375),(1389,711652310518341665),(1390,4095636601008770613294),(1391,5829873724570430832665),(1392,14765301893),(1393,9298190461172830249093),(1394,139100905971886),(1395,8301967165713808564359),(1396,38388006895683748747452445),(1397,37783433305411993916112928),(1398,37783433305410893599178784),(1399,1387141674270367780),(1400,100617461989524),(1401,118210990080041),(1402,869287647822094469),(1403,1040432131183157383),(1404,11806488200064608370720),(1405,1396149973036736550),(1406,125908243038405),(1407,38387896215219308503482400),(1408,1148518522441531542),(1409,77077544414123640489361580),(1410,1540298698834763846),(1411,936859236566179973),(1412,66800272769640569601360008),(1413,11437553318590417379366),(1414,1711437685778513980),(1415,9445746396616157896864),(1416,37782916796576829731733536),(1417,4612235510912603635741),(1418,19647332235247982129446932),(1419,1544788004811014176),(1420,15237474527328594223126),(1421,140204578291884),(1422,37783433354935644885319712),(1423,1108003719121936531),(1425,1153027619291390109),(1426,232759023736076107084845989908),(1427,1585381974309830688),(1428,10330613552982870114321),(1429,945824577910268267328631742508),(1430,109963310866579),(1431,103366375415972),(1432,1540298698364862486),(1433,9445881518899636977883),(1434,106115557138606),(1435,37782916774043986040168465),(1436,141304358969468),(1437,141303955308668),(1438,1126021967331451037),(1439,1135033015347060932),(1440,1031448573240516772),(1441,139104932864188),(1442,99517749108884),(1443,1117002666804568105),(1444,9298190461722586300612),(1445,115462211051653),(1446,1720444882952634419),(1447,12987070831177568067609),(1448,124830114095222515898785879),(1449,77078245480485829578571935),(1450,58337681405923517195919520),(1451,10330424401798990340103),(1452,927853684095951003),(1453,99516071190662),(1454,116011228913830),(1455,882809992851538068),(1456,1769943792292634630),(1457,139644487065687),(1458,1396146124611698710),(1459,14093623317),(1460,16980353230),(1461,139102315462804),(1462,10330415388002196004872),(1463,125909249327237),(1464,108312969494662),(1465,38388006873149807557795872),(1466,9408965508355497320607),(1467,10330415389651463372805),(1468,767611684168060962188527058950),(1469,126035128835757662777286697),(1470,125908846542981),(1471,1126035161940942995),(1472,9445881518899636953303),(1473,100615985537171),(1474,61964864567030738534408327),(1475,8523260544995784310824),(1476,15385147558008749203492),(1477,8080520668986331078804),(1478,87971199107093),(1479,37783433305411991298629661),(1480,8322490455),(1481,905316444572688532),(1482,37222461099447231998695658038783869080),(1483,255035295425001063863829135382),(1484,1013428127618293917),(1485,1108009217820975254),(1486,11806479192865219412000),(1487,14430011540),(1488,140754200264852),(1489,9445602264933125587089),(1490,9445881489759759761553),(1491,9335065917328211648672),(1492,38386604753960420403027993),(1493,1108003716974190633),(1494,963857191877664901),(1495,66497856833787026402869393),(1496,1153045214430617760),(1497,74356981655105213906362518),(1498,1040455223410835663),(1499,1040455223679312073),(1500,1108003719121903763),(1501,118210789040275),(1502,135254360244374),(1503,118209782145156),(1504,77077322904563873509220500),(1505,9408965501208202059959),(1506,84628386433217748785111057),(1507,106115557081245),(1508,9408965512753745240223),(1509,16711950529),(1510,9076838540034977226887),(1511,123709756448921),(1512,38387490413869084560539692),(1513,8264852992934283845665),(1514,815235655328145541),(1515,8486452634044358377606),(1516,91819959591047),(1517,824258248953725061),(1518,10330505474288394600455),(1519,99517749035161),(1520,2040019),(1521,16711909524),(1522,125909182669001),(1523,905311496569036933),(1524,12987070831176427577376),(1525,9150485859658302169097),(1526,87971199107205),(1527,115458989695109),(1528,13154549853),(1529,103366241173657),(1530,4464548962834684764191),(1531,1153027619626934288),(1532,14499433610549794291756),(1533,9445872497404247711892),(1534,1139541013222342862),(1535,1040432131183337631),(1536,3088727),(1537,123708883902597),(1538,77380661434350473288736961),(1539,77078356178959722744570049),(1540,1153060608667295932),(1541,1148524020133937318),(1542,103366240837765),(1543,1108005919286091926),(1544,126457259958313),(1545,117661166788679),(1546,1108012517093875847),(1547,93394131737687874263891990),(1548,115461875736729),(1549,1031448570488758405),(1550,31132533327436932286980103),(1551,124806717800596),(1552,118210654806169),(1553,9445872500153832145056),(1554,1013430327111630998),(1555,1040457422434017446),(1556,15301812265),(1557,1040432131183132807),(1558,100066162040855),(1559,990904631453524115),(1560,1135012671898640540),(1561,1031423832416747653),(1562,74357756485899307592335528),(1563,1040457421293019302),(1564,1107986125795221654),(1565,1040435979809603759),(1566,1040435979809628310),(1567,1040445876621869191),(1568,1153060609606557853),(1569,79169199677481),(1570,8191178623676855869590),(1571,9445602261084432236694),(1572,1148524020133961878),(1573,84628017354219986402648089),(1574,864788446912512165),(1575,1842001386330562566),(1576,905331838540906661),(1577,110513066672275),(1578,6494006103054195196039),(1579,15436677161),(1580,1121500773102297223),(1581,139103322128532),(1582,139101174472878),(1583,26296350433634148407255060),(1584,1720444885033402430),(1585,14093884498192089227295),(1586,544971293200875552),(1587,936859236566106183),(1588,767600205018338591858888204310),(1589,13422764073),(1590,1148518522441425049),(1591,6936696433976968110220),(1592,14093884498192089202719),(1593,125355601207437),(1594,1121500773102297238),(1595,84122639941766),(1596,10330505459994743455761),(1597,900803496478810136),(1598,11437373174605322559519),(1599,11437801028665221750815),(1600,1026930676404789272),(1601,824242854582960260),(1602,7748727257969004527485739950465046),(1603,1026930678418055222),(1604,15436030053),(1605,7932991765037983121540),(1606,1026930676136460420),(1607,990891434092576900),(1608,77380587633867778487451858),(1609,11363757328497979400217),(1610,1135032463845720185),(1611,3320765255821304053764),(1612,13154820243),(1613,4612230989720119058468),(1614,103366241173637),(1615,1148524020133937302),(1616,130307430523045),(1617,3006759),(1618,3568500362472524113080327141714204949563457540),(1619,106115355779217),(1620,1787959290313760772),(1621,869298093987987519),(1622,1040453574142902404),(1623,7932901679850289528979),(1624,968373436358566035),(1625,38388006895683750760792096),(1626,4464548950739721256985),(1627,1396149973036507155),(1628,1026918033095172228),(1629,1148557007630377119),(1630,1148540514956067020),(1631,1720444885033271343),(1633,1031448023216136340),(1634,120960373399709),(1635,7674777890300112208007),(1636,139102315454665),(1637,120960373399685),(1638,1004420928229703839),(1639,6287858957366981611589452087672854),(1640,14094708658021262041135),(1641,15436677288),(1642,9408979023552426025150),(1643,6383334645262242160775),(1644,1720444882952609823),(1645,1031438677367636104),(1646,11437260579116744433689),(1647,1265581322467524670),(1648,38083524784860919274766366),(1649,38083524784862568542208030),(1650,968387732626989206),(1651,1711436584052031547),(1652,1040453574142976132),(1653,1720444884831576111),(1654,9408852908469007163545),(1655,1148557009039663292),(1656,127008492937417),(1657,30831113605845255811284996),(1658,628949711434202874278854492320),(1659,11806479192864413949969),(1660,63144820480369490933441471402379542560),(1662,7121298999746992791705),(1663,544953148775776276),(1664,1108009218089869462),(1665,8449613206687204286623),(1666,84628386433217747979804692),(1667,1720444882952659003),(1668,141304359002176),(1669,1148557008704381135),(1670,141295700901952),(1671,1071983720276877513),(1672,120960709066900),(1673,120410617389204),(1674,115465402853049207104331808),(1675,11806488233050628382752),(1676,120960708944029),(1677,127008023060630),(1678,140202162446495),(1679,968378385771700374),(1680,1139528916379541661),(1681,9445746396615620960409),(1682,7932955736241568268447),(1683,15436677241),(1684,14093884496543492988990),(1685,125907571605652),(1686,11437229051169768464409),(1687,9298167939327006572692),(1688,9445881522747323556028),(1689,77380587539282838114705577),(1690,1819489987478298665),(1691,11806488200064138600480),(1692,8117472716574766203033),(1693,38387896201692564689485856),(1694,1135030266232430748),(1695,968389382095954055),(1696,936861435925414024),(1697,12987070831177568362525),(1698,7748194933777994114737284432904236),(1699,38388006895682650913603616),(1700,106115154485405),(1701,7748321630426986422324),(1702,1153027619290603581),(1703,16644866089),(1704,1026936177184374916),(1705,125357748822163),(1706,125909182554260),(1707,9335160505016356626591),(1708,38388006895682649101434911),(1709,1783495277937418316),(1710,14429167637),(1711,8228216240753963761694),(1712,12987070831176427241489),(1714,138000857333908),(1715,981902929958609095),(1716,38385793119740276307787798),(1717,309514328670826706480123846678),(1718,118210990350469),(1719,968361341193601156),(1720,37782658519626953905217568),(1721,9076766473647598149791),(1722,968384432951148678),(1723,1013410532143865992),(1724,810733705035423879),(1725,15301525545),(1726,314474552489409746191140593681),(1727,7674750867053080666247),(1728,8301958157414907936913),(1729,1720444885033402462),(1730,66498484090639526938181777),(1731,99517749117085),(1732,53198639737299335484866695),(1733,7895918079571503816727),(1734,139654017458350),(1735,125357748715641),(1736,14905541203348301398060),(1737,68915892971987167645597828),(1738,8486204919017993150497),(1739,11437445232199360462895),(1740,127008022913159),(1741,51509674068472335329081600336944316420),(1742,92918531629193),(1743,7674638256168252850309),(1744,122060220211335),(1745,1040457422635384996),(1746,1026930676673224732),(1747,140202431144134),(1748,1026930679089143872),(1749,14020088513050138124341),(1750,77380661308245834894655648),(1751,981886983952621719),(1752,57126431012789236640964640),(1753,1747456585514975276),(1754,38388006882169101574660118),(1755,12986944728737324933137),(1756,12986944719391476154397),(1757,87971198992517),(1758,110511657263237),(1760,9445746389468392456351),(1761,11843381705806361255968),(1762,87971199107219),(1763,8117472703928905965716),(1764,905323041642455173),(1765,9335065917328211574932),(1766,38388006895679900456771609),(1767,15436029993),(1768,9335083945472898498761),(1769,139103322013844),(1770,103366241026201),(1771,609136020865038158979241525385),(1772,5829873742162616893465),(1773,9408979014206107541697),(1774,12987079838375883300889),(1775,4686035998005518393373),(1776,855784546259615879),(1777,37782510954696409440813088),(1778,9408979023553499766974),(1779,815239503753126021),(1780,74357424376962982666748038),(1782,87421443252359),(1783,66796730625444760787353622),(1784,87971199090823),(1785,9482513769128321556613),(1786,309514329740872988338164072470),(1787,8449347462419258081413),(1788,8412530547011919970436),(1789,571986635831251618216702820497),(1790,631407757716927345717142593686),(1791,127008023060503),(1792,129757876101284),(1793,824246153117843588),(1794,100615985488004),(1795,1040449725516660871),(1796,74357424264358147300638888),(1797,1153027618150523025),(1798,140204712665245),(1799,1842020078028251140),(1800,6936816844380297962602180143947780),(1801,14765711556),(1802,7121298999747663880337),(1803,118209782268051),(1804,140204444229815),(1805,125908847050953),(1806,1035925232349929606),(1807,1031424932129906845),(1808,1031423832416821381),(1809,10537312390),(1810,29319919527921814218211350),(1811,4612122917624860639254),(1812,572025880273862718),(1813,12617964804669589348377),(1814,4686017978110256078873),(1815,12987079838376688607257),(1816,15436415097),(1817,554009278781251606),(1818,544969643463712790),(1819,9224480049372071608498),(1820,14765670533),(1821,887312492832915590),(1822,10330415389651731947542),(1823,1819515276245696551),(1824,10330613566177009647636),(1825,8117513254468970586246),(1826,75566055071195379098886278),(1827,8080394567646874599564),(1828,29319845718422569682706454),(1829,968384431541919879),(1830,120959769223301),(1831,1148544913740783817),(1832,10330613570575056158737),(1833,9445881514501254799550),(1834,2302073),(1835,869282149525799060),(1836,980554901272057150759902642205),(1837,7121298993149788815517),(1838,114856402377489225559810108),(1839,1031445275376517253),(1840,905316444102901908),(1841,2454332512987560175262018752946198),(1842,125908175888532),(1843,1040449724913057928),(1844,1139548160517439645),(1845,9445881522749001416924),(1846,127008962584740),(1847,1108003719927685270),(1848,11437553313092724842521),(1849,139102650605716),(1850,14094540948),(1851,96718751479049958212427805),(1852,19647332235249081641074710),(1853,1040449724913066167),(1854,1153045214564450461),(1855,14093884498192558989367),(1856,3579082731498989207584),(1857,135254830145734),(1858,1108007568553951367),(1859,130307430326444),(1860,4612235510914549817373),(1861,74357461301979076927676551),(1862,1062975421309206734),(1863,139104932864148),(1864,16644636840),(1865,1387141674270367764),(1866,940927525594490895379229745202),(1867,1387190602873348146),(1868,792726454291079303),(1869,6936816843472422781061918690951172),(1870,139102650998985),(1871,139102315061401),(1872,139102650605721),(1873,113945944534679554819080245),(1874,123709890969806),(1875,1040442027995627655),(1876,9335065933273747693721),(1877,628949711434207393823413764256),(1878,125908511432725),(1879,1013428127148531847),(1880,860288146155643045),(1881,544953148775776264),(1882,11806488200064943775769),(1883,1148541613997547677),(1884,125908846977172),(1885,1035953269224972318),(1886,968373436022988947),(1887,14765236371),(1888,16913375373),(1889,125907571474579),(1890,1040449724912951432),(1891,8302025738900263403679),(1892,11806488200064943972400),(1893,9408852908469007302810),(1894,139104932602039),(1895,1148541614803345562),(1896,864795044183654568),(1897,10367642179909597126688),(1898,9445746397715199697049),(1899,1040437629077069993),(1900,8302034746649542385821),(1901,11437553318590417379350),(1902,93696436884977388666396697),(1903,138554371571901),(1904,1040449724912705683),(1905,68916188124400893555818644),(1906,77078245480477031740571744),(1907,1040445877025054856),(1908,940872817863892763120085868576),(1909,64987400661665223802036359),(1910,123324527485177723525644364),(1911,12986944727638752878617),(1912,1144031963700273247),(1913,120960708944025),(1914,125908847091913),(1915,1108007568822427798),(1916,84122706968709),(1917,122060220588185),(1918,13909417057452846129197),(1919,38388006850631809420746777),(1920,125907571515539),(1921,936862535436533895),(1922,905324141154082951),(1923,7932955736241568268438),(1924,1148524020133838998),(1925,9076667379610442629286),(1926,968358042658816132),(1927,846776246755074181),(1928,1148541614467727495),(1929,108312164221061),(1930,314473646274561299195126587417),(1931,465523227572399233601959590800921345712153),(1932,11275280487),(1933,905316444572688534),(1934,1148557008100139191),(1935,1031434827398979717),(1936,87971467567240),(1937,96718677692073663508422681),(1938,103374594981762691779313686),(1939,14093884498192760496175),(1940,38388006895679900658098201),(1941,1040435979809603750),(1942,37781330218942360132517910),(1943,38386715538020300621275180),(1944,12986944728737727979552),(1945,517287690242321588260938783469957032673312),(1946,711647912471830561),(1947,99516138307731),(1948,67103020661321796974485639),(1950,123709689569481),(1951,15436030025),(1952,6937277362004290026742704670760985),(1953,1040455223410417811),(1954,114860939934234693262360653),(1955,12617996332615759814681),(1956,1139532205316579349),(1957,10330415389101976133654),(1958,3914975527545118032476101781102732),(1960,12986944728737324982289),(1961,103366240968851),(1962,123709152665801),(1963,421966752096624259329823143097241952206852),(1964,15385147558008279416877),(1965,5172633493308243056721180897829014),(1966,13909236889828251287559),(1967,9076829513045654282393),(1968,106115557081140),(1969,1026938376207409238),(1970,139101174472756),(1971,12987503193234671394841),(1972,12987079838376688615455),(1973,15302459513),(1974,118210989203477),(1975,9445881510652762874046),(1976,7785390790851347792020),(1977,14020088505352482988085),(1978,100617462030469),(1979,8523364146486898401413),(1980,10330613552982870097937),(1981,1139534415212748953),(1982,16980582625),(1983,116010624778388),(1984,9445602263833748250784),(1985,2068961776641626276041733942878212),(1986,8523364151432485945476),(1987,125908511432852),(1988,123708816654469),(1989,1040449725516685447),(1990,2039910),(1991,11474446838077608960055),(1992,127008962281581),(1993,140204444410049),(1994,136901345706137),(1995,14093884498193632993367),(1996,16710934569),(1997,905329640121639065),(2001,761196308224704645),(2002,103366625956788304536084501),(2007,8523220018653901873302),(2010,138003474841748),(2012,7416352313939464470676),(2014,1720444884026613847),(2016,106390158035981836829073433),(2020,118210990080133),(2021,139103322169492),(2023,9334921801040758481065),(2026,11363649242107861958661),(2029,1153060606586691772),(2030,15237433991081509568534),(2032,1540278906014343187),(2033,1396149423549374502),(2034,761192459464155268),(2038,120960373399686),(2039,1396163716931960851),(2040,968373436425642131),(2041,1013416029299310728),(2043,9408965504507206557855),(2044,14094852773211485429791),(2045,115465033918161135172050969),(2046,716156463525970052),(2048,30830486416546749686530052),(2049,38386900045993434027507756),(2050,123709689569425),(2054,1585320401457225760),(2056,126452360929359),(2057,8154384229017440518280),(2058,30829305680793252013326340),(2059,1035953270835585078),(2060,945868635180155013),(2062,9445800424966601416864),(2063,940927526516756041472816939028),(2065,9076838540038265684103),(2066,1783478785128718412),(2067,1648378493358686257),(2068,1148518521837527190),(2070,9408965508355497320620),(2071,120959769190533),(2072,990906280721301637),(2073,990907379897245829),(2074,11437373172956055117849),(2075,12618144951404268347417),(2077,963883583378350217),(2080,30830929165428868883472390),(2081,9076766458802244731033),(2082,87971199082632),(2084,74357424264358147099312296),(2086,1013416029299212421),(2087,1013420430030217349),(2089,15237433991081509568537),(2090,103367843486942513972305945),(2091,1711437685778645084),(2093,103374594950219900188172295),(2096,1148557008704118973),(2097,118207768846472),(2100,2576175538225075449395465706487852),(2101,100617461989529),(2103,139103322169540),(2104,14765711493),(2105,139103322169477),(2110,124826276812127629019258942),(2113,11806353092076257017881),(2114,968378385771577497),(2116,135802303979684),(2117,2089209),(2118,1711437685778645052),(2122,106113409425558),(2125,38388006882169101775986713),(2126,11363649245956354228265),(2127,51509674068472335439780080278497861653),(2128,17531453733450004876681220),(2130,1387177408666705956),(2131,14093884496543895789647),(2132,4021840609816753848364),(2133,8302034753246343667857),(2135,1711436585125765173),(2136,30829748429675369062522886),(2137,1819524072808636460),(2146,1072075721353374567144484126761),(2147,63475357754257671850197139),(2148,10330568516986596392967),(2151,5172583969358076896419974768468118),(2155,14020088513049668321325),(2158,6752310062980900307046),(2159,14020088513049668362285),(2160,67704494910301063121977368),(2161,1387176309222187044),(2164,106115691372716),(2166,1148518522441482390),(2172,9408695262138332397718),(2174,1783461190794838047),(2175,1711436585126035507),(2178,11363433064927097757716),(2181,807160482324201356930176049158),(2182,855784545655709831),(2183,54709649410832983379918876),(2186,88521356869660),(2187,141304358510688),(2188,13909236889828251312135),(2189,1148524020670898357),(2190,9445881489759290073248),(2195,53199193144132843315757192),(2201,62569327548896196110172296),(2203,77076068480927015890034836),(2205,10330568523584068886553),(2206,725165861937610782),(2208,855784545857036423),(2209,1031427681043259561),(2210,105015642783903),(2214,6678405983748827086872),(2215,11363649248705133297709),(2217,1040432131384615062),(2218,1144041311227420822),(2220,93702598165064096694992915),(2221,1040435979809603753),(2222,1031430429688012936),(2225,824254950418931862),(2226,11363685274753373192237),(2227,115464222261428487545389103),(2228,9445602261084029583517),(2229,1013410532143866004),(2230,9372054001961546399910),(2231,77380661434362018496241847),(2232,9408870902524001067156),(2233,9372053975570247237780),(2234,9076667382909313130665),(2235,1148557009912299708),(2242,7121298999746992775313),(2243,138554371514557),(2244,29319956398883712532529156),(2245,9298190461722317791396),(2246,846776247426293908),(2247,123709890871453),(2249,14093884496541143916583),(2250,9408965512752537133215),(2253,16711950462),(2254,16711139424),(2256,10330568534578782437383),(2258,8486466154740724072582),(2260,77077839584549018143350918),(2263,135805055565988),(2268,10330568530181138620436),(2270,38083524784862568542150686),(2271,31133160660864922755940356),(2275,130307094978766),(2279,125909249589285),(2280,1148557008569901247),(2282,9445881522749001294014),(2285,1950091627557322772),(2288,15302197369),(2291,869296994006646920),(2293,1026904286044692504),(2295,1040457420286337199),(2296,1071983718800367782),(2302,38386863053417298511839264),(2303,8264843959344669401113),(2306,12986944728737727643665),(2315,1148544913941913775),(2319,9445746389468392448153),(2320,15435636777),(2323,10330469431197724491796),(2324,67103463518288104782012566),(2325,702645111263600673),(2327,77379554490089513927573649),(2334,124807321936022),(2337,1026906485068455964),(2338,15436906617),(2339,1153060608063275196),(2345,106389051217816168939388937),(2346,3468379716618840866835),(2347,6567757048903082606739),(2350,122113314269277611589206048),(2354,8302034753246746378385),(2356,16979828883),(2357,8523301086194899755143),(2360,1148557008704340161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730340 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c132c2651295 0x65c64482b712ae 0x25a44b8841b12ea 0x49120cbc029127a) (w 0xade36d85d5180e 0x30145128ab913e9 0x7a41cd8381248a 0x1adc5c082b712ae)) (q (w 0x238408a841b1a12 0xade027894b1976 0xb6606c8f4914b9 0xade027894b056e) (w 0xd7c5c0884b1acd 0x1adc4ab91170baa 0x7a453d42e18a3a 0x342aa846f11c2))) (q (q (w 0x393435b8447185e 0xd7e28e899914e6 0x1b842ef8a9b09a9 0xd7c2508da70713) (w 0x27944638a731c9a 0xb8436188590ec6 0xc6c4b9851d1332 0x143444742e1856e)) (q (w 0x7c42d586118c22 0x1ebc1cd8b1903b6 0x4740718853073e 0x183428388488c6b) (w 0x231c11285990c26 0x18d64ab91170c6a 0x3941f9838b1d25 0x1ea48df8f410fa2)))) (q (q (q (w 0x1a3428b84611e8a 0x1e0c2a182ff0a8e 0x266c42789a30ec6 0x40d442b8a13109a) (w 0x21643e1835104ce 0x1c3618d811d0d86 0x15f41c586d50fd9 0x1d443e587f107e6)) (q (w 0x1c5e06e80e516c2 0x1c5c52d91bd1d25 0x1c342da85ad0b62 0x40d41a8826704d2) (w 0x1b0c42c87c30ec6 0xb844a5811d0c6a 0x65c38782b712e6 0x25c449e841b12d2))) (q (q (w 0x338a0cbc31b0052 0x56c2fb87ed1eb2 0x405445b905b0b6a 0x3c5c06e80e50d1a) (w 0x266c3c1884f018a 0x4741a882d7109a 0x21643e190350636 0x39b44b042678d86)) (q (w 0x99c1318237047a 0x25cc318893d023a 0x32f2131c6c310b2 0x191433f8cf106be) (w 0x231c3e1835104be 0x1b0c42c876313ca 0x24f423689730636 0x24f4131894b1bfe))))) (q (q (q (q (w 0x34c492342638e1e 0x475432385df0942 0x34b41e7825f19aa 0x55c3bd899d19ba) (w 0x11b4470811503d2 0x34244a58cbb05b2 0x106c131806320c2 0xa44b88331127a)) (q (w 0x65c35a81510636 0x252c2cd872e84c7 0x54419880631a16 0x89473e42678d6a) (w 0x76c0f88610856f 0x214c3da87811c7a 0x231a170c2b7118e 0x76c112839b073e))) (q (q (w 0x165429b899101b2 0xb844248507088e 0x25cc312894b023a 0x98c4ab911704ce) (w 0x992131c197127a 0x9960a8833100c6 0x252c510884511c1 0x2ec458785070942)) (q (w 0x231c11285990c26 0x9944b98a5913ca 0x261a132c9750636 0x151a133ce710f7a) (w 0x266c4ea8eed0b3e 0xfac1f2884d0f4e 0x36d425186c30e72 0x17444a584a1023a)))) (q (q (q (w 0x99c47085d70bb6 0x99e2d5873d12e6 0x75475f80450019 0x3b1c250817f03a6) (w 0x231c2cc8a690b3a 0x1d8c1a789e5079e 0x238442c82190f86 0x252c08e81210d86)) (q (w 0x1cf4133897319e2 0x25d4318831b04ca 0xdac16b83a484cb 0x55c0fa8351069e) (w 0x15ac4a583331bfe 0xcc437480630b1a 0x1e0c3e181510636 0x18e36188590ec6))) (q (q (w 0x43c08e8d1b1295 0x2adc88a843c84cf 0x238442789a312e6 0x99c1a783cf0afe) (w 0x1f0c18d841b00c6 0xb864b886c310b2 0x187c3e29003116d 0x90c2bb857d0eae)) (q (w 0x423406e80e50dfe 0xe047498aef0fda 0x1e943d0879305c2 0xd441a782d707ca) (w 0x1d04368873904ce 0x268c4cd806312e6 0x213c42687c30ec6 0x9944ab86c310b2)))))) (q (q (q (q (q (w 0x106c0cb826312ea 0xc6c0148971127a 0xcdc00b812680c7 0x1d8c4cd88b715de) (w 0x216442685810f86 0x1b0c09085b30fda 0x38c2093c6d10636 0x27c20cbcd1b1f72)) (q (w 0x4cc0cb8abf00e2 0x43c0cb42638422 0x1f0c10e80fd1396 0x26845748875118e) (w 0x98c47083ed0b76 0x25cc45581271296 0x3e1c7d191e0824f 0x4b409b8abf001a))) (q (q (w 0x9967c3924484c7 0x346c2a9846f157e 0x147435b826304cf 0x99e28e826685c3) (w 0x342268e672489 0x57c09681371f0e 0x1adc170826702c2 0x238472488c684cf)) (q (w 0x3984108821d021e 0x1a345bd88f91726 0x25cc361884f0fda 0x23e454f88c685c3) (w 0x2584170909d0b02 0xcdc11b80d91cba 0x213c3b189a315de 0x99c4a586c310b2)))) (q (q (q (w 0xc6c49e812712ea 0x25c44b980631156 0x26048f041278052 0x24f407e8abd1726) (w 0x231c10e802912e2 0x22ac4b98127073e 0x3f24006412780c6 0x99e09b812d157e)) (q (w 0x9961338d1b04c9 0x1232170c44b2489 0x153c17089ef09b6 0x99455f807108de) (w 0x252c74e82671a36 0x3bda132c8ab009e 0x49a170c6b70bbe 0x24f4014897104ca))) (q (q (w 0x98c0cb412780c6 0x255c115846f157e 0x122437e84a0832f 0x166450a8abd1d8e) (w 0x11c4922426381fa 0x1bf42448537157e 0x3c62132c58917ca 0x11a455f89691726)) (q (w 0x98e115826315ce 0x14dc55f80710929 0xcce2838595088e 0x238413282630942) (w 0x25cc1158975108a 0x16245044263809e 0x445c4fd884913ae 0x8ac0cb894b04c6))))) (q (q (q (q (w 0x4bc4f8419792ae 0x371c55f826380e2 0x252c1338c2484cb 0x25cc13288e1108a) (w 0x33b44ba822b1d52 0x21144b942658b12 0x2384417894a86d7 0x25d413285d10b9a)) (q (w 0x996455858919da 0x255c88b89fb13ad 0x23842cb836a874b 0x162c90f8bb11296) (w 0x25842478e3086d7 0x21a447c8763213a 0xe7c55f86f31726 0x15d42cc88c71e72))) (q (q (w 0x8ac1988ec70bb6 0x99c4ef446992e6 0x11a447088451296 0xdac39e89730da2) (w 0x2afa133c22b0636 0x111c246853700e2 0x99c25085070b2a 0x65c13283a512ea)) (q (w 0x22ac09389570456 0x24f4014897100c6 0x49e2ca82dc80c7 0x37247f88e4b0019) (w 0x3e6c6298ad0832f 0x24241158dc91486 0x38ac0108c6684cb 0x21341c0899b068e)))) (q (q (q (w 0x25d436886c30fda 0x12841d285750a02 0x1aa428a851f0a6e 0x42c4f1844d1f12) (w 0x99e02789730bea 0x1b443f683811495 0x15d42c483a512ea 0x25cc133800d038a)) (q (w 0x22ac2fa8909009e 0x25c449e806304ca 0x2ed492242678052 0x3b0c7aa85890942) (w 0x35d429280f7038a 0x18c48482671296 0x99e0148971127a 0x38c492288fd22b9))) (q (q (w 0x148a16ec00b1212 0x147416e8f550d76 0x2a4c2c48ece86d7 0xe962fa9117074a) (w 0x198c01f8cdb12c1 0x3ef41e78f2f03ae 0x231c33a83a10e2a 0x166427687ed20ae)) (q (w 0x3b1c2ed80a90aea 0x128479e84c508d6 0x268c09088e10da2 0x1b0c42689d5109e) (w 0x231a054c04f12e6 0x424447815703e2 0x1bf4298850d01b2 0x4747aa80a90b12))))))) (q (q (q (q (q (q (w 0x21643c1812111c2 0x165430544698d86 0x150c79e80a90b56 0x266c23485150a3e) (w 0xe944ba86c3109a 0x99c1b5894b023a 0x18c13288ab1212 0x2a60148971127a)) (q (w 0x14dc2d580d91369 0x99e2ca84471096 0xbd477285291689 0x445c13388490942) (w 0x147c4a5812112ea 0x1a8435485150a3a 0x4540ed85f50d36 0x4782133c21911c2))) (q (q (w 0x122a1b5ce6509fe 0x3dc296800d08d6 0x1624250840506d6 0xdae7aa89e30c0e) (w 0x26c41fd8f6f2489 0x14c470d84a11d96 0x445c424836b05ea 0xbd67aa82190bea)) (q (w 0x180c1b5ccf12489 0x4844a58f870a62 0x238413382f512ea 0x1aec16e43fb8432) (w 0xfec07b800d0a46 0xbd44ba81211296 0x242413389e31eaa 0x994455821911c2)))) (q (q (q (w 0x25c449e80630152 0x1b489940a98052 0x3465384a1013a 0x2b5c04a817d011e) (w 0xedc5c581af036a 0x8542ba8581118e 0x128434285ec80db 0x23c046800d055e)) (q (w 0x6d456b809502fa 0x5320becb8b035e 0xc3c0d0817b0172 0x140c05181d503ae) (w 0x25d4203817d14e6 0xe8c1db85ab0b66 0x252c1a5841b118e 0x242403682151156))) (q (q (w 0xd4416b84828173 0x1bbc87f86f51c66 0x16c42d987fb094e 0x7d45a786011c4e) (w 0x24f4447806d0172 0x213408e80631212 0x213c4d188590f86 0x22ac36188571426)) (q (w 0x25c44a5804f12e6 0x6dc05489570052 0x2d3c06d918880db 0x23e482d84bf118e) (w 0x35840ad81570022 0x242403681ff178a 0x1e0c3e1811d00c6 0x284c426899b10b2))))) (q (q (q (q (w 0x25cc45586c310ae 0xa44b8894b009e 0x231a036c0a912ae 0x2e606c81091a0a) (w 0x1b44708a1b1ddd 0x215c3c18a130172 0x22ac08e86c310b2 0x13c4b980631212)) (q (w 0x25c405489571296 0x28a4820406d8052 0x145428b8f451a96 0x270451588b70d1a) (w 0x30b42da85430a8e 0x21643e1834b11c2 0x21344cd884f1346 0x25cc36188571426))) (q (q (w 0x372419d40b9809e 0x23e405c821102d2 0x252c0368a431f36 0x242449e802912e2) (w 0x1b6054895700c6 0x209a05cc211032d 0x231c51381f50b56 0x3bd4084800d0aea)) (q (w 0xa1c6bd8af318a6 0x49120a6cd6d0a72 0x348ae81431a36 0x5f64848d6d11fa) (w 0x292c09e83b90eb5 0x53447c817d01ee 0x242405c88ab12ae 0x25c449e806300da)))) (q (q (q (w 0x223a05cc0a90052 0x15fc4ba413d970a 0x147468c8a731332 0x5f671d8b9e829b) (w 0x5360cb814d1155 0x16e43a88d610fe1 0x209c02980591426 0x25cc2ac8eb310ae)) (q (w 0x3042ba85a90d86 0x342988e750772 0x4546b6851d02fa 0x5340f681971156) (w 0x479a060c97112ae 0x13fc06082ad04de 0x56c06c88f900a2 0x45472a81570ce2))) (q (q (w 0x255c0f681971156 0x30148e340c192e2 0x27d436d8c0719de 0x55a0a6c41b1a12) (w 0x22ac0f481151d5a 0x238449e806d032e 0x242405489570172 0xa44b88e5500c6)) (q (w 0x7b62c088c68343 0xe041db868f0de6 0x262c12f84391a5a 0x44746868a9d0542) (w 0x268c20d857f12ea 0x213c18880850f86 0x35ec36188f910b2 0x22ac060888f0342)))))) (q (q (q (q (q (w 0xa44b8893d032e 0x2a44ab80631212 0x2e4470806d0a72 0x209c2d5836a8183) (w 0x241c53389730b02 0x231c8ae857f12ea 0x89c11080851156 0x255c0148971127a)) (q (w 0x2e4470806d0152 0x18c48480c103b6 0x262c58d837e810b 0x42427f41a1855e) (w 0x23f400682a104de 0x8c41db89831492 0x3e6c455426582a2 0x2e4054893d04ca))) (q (q (w 0x21403189090182 0x25d40cc81a0810b 0x22ac118857f09fe 0xc2c18883271f36) (w 0x2142198305146e 0x24240148971127a 0x2384054895700c6 0x55a042c0c10172)) (q (w 0x23e408a8e551eda 0x3e1a054c97103b6 0x2a605488ab1486 0x33bc5008ca10691) (w 0x2a461441a18772 0x2384060808511f2 0x25c4031806d0172 0x3222031c93d0052)))) (q (q (q (w 0x258432d88f91dae 0x216484897100db 0x3992054c08722b9 0x16d45218d391372) (w 0x1afc7af40b99212 0x2f5c73240c19296 0x2e4521816100e2 0xb2c55d80a90182)) (q (w 0x35d2042c909010a 0x2aec68f8147027e 0x231c5098b4e8153 0x25cc3618d4910ae) (w 0x2a44a5804f0b6a 0x2e52054c9711156 0x2e61db8b350866 0x1a5c51a819906fd))) (q (q (w 0x10bc1888f0b0462 0x23f415091e7153a 0x30605c83251496 0x92c4c18af50461) (w 0x584525800c82c3 0x6dc05c80c104e6 0x3067ba89088173 0x255c48480850171)) (q (w 0xa449e80631236 0x242404280a923c2 0x246c49e802912e2 0x2b4a042c95700c6) (w 0x2e64f2839f0b02 0xbbc6c6849f1ba1 0x309c13d8c5d029a 0x13c4a5846d1a1e))))) (q (q (q (q (w 0x53635e861912e2 0x252c3618c0113d9 0x534247845908da 0x24f445591e11c62) (w 0xcc44ab80631236 0x536042802912e2 0x25843478e971cb9 0x2e245bd86f3046e)) (q (w 0x216442787631346 0x25cc1cf85810d86 0x1fdc69f8a8082c3 0x4e428e8d1b0c66) (w 0x231c0b0804f1296 0x25c447c814d043a 0x18c48d893d0052 0x4912042c08512ae))) (q (q (w 0x53604382330392 0x418c3198d3f0019 0x21c0a681390a3a 0x3bd4922414d92e2) (w 0x284c2fd857502c3 0x2b142d586c310ae 0x1afc01489711a36 0x66649e80631236)) (q (w 0x347bb8f1f2489 0x8c41888199027e 0xa44b881db0322 0x246c28e8d3f12ae) (w 0x359a0ccc93d00c6 0x23c45dd8abd0306 0x66446381a901ea 0x246c49e851d1a7e)))) (q (q (q (w 0x2140a681b700c6 0xa449e80631236 0xdc7a090008307 0xde2ff900d098e) (w 0x284c008854705fe 0x213442b87831336 0x1b0c7138eb310b2 0x13c2da811712e6)) (q (w 0x53445581831296 0xa44b881db010a 0x255c031891b127a 0x389c01b89ec810b) (w 0x284c426899b0b6a 0x1e0c008815b10ae 0xb8201bc1e910b2 0x29cc2508e4d177e))) (q (q (w 0x252c1af851d1332 0x24f40ab80dd006e 0x2e4463878303d2 0x5364b988590ec6) (w 0x10040a6810f1bf9 0x18c48d91690e82 0x1d8c05c88c7010a 0x25c44ab897310b2)) (q (w 0x346c71841838052 0x66608781171296 0x38bc6ee84cb0949 0x25d43fe85bb1b06) (w 0x37402a874f0eb2 0x55c0ad8011029a 0x60c47c81990ce2 0x215c3c189d51426)))))))) (q (q (q (q (q (q (q (w 0x246c49e8859109a 0x255c4b981e900c6 0x393202ac02912e2 0x60e006814d94e6) (w 0xa44b880550d85 0x23b465e8f1c80ab 0x186c065800c8333 0x3bd452e8e390be2)) (q (w 0x15d468d8ac51cde 0x284c0ab85fb021e 0x1b0c42c88570f06 0x34fc0cc89750b76) (w 0x1afc16c851d1d3a 0x7a402a804f1296 0x255c031891b127a 0x1560148971036e))) (q (q (w 0xcb477085250fed 0x392c78d8bed001a 0x2f9c55741998272 0x255c6ef88c7212a) (w 0x6644a5804f12e6 0x1f4006419992e2 0x3203ec1350256 0x327c19686331e0a)) (q (w 0x22ac0cc897500fa 0x246c49e802900aa 0x2fca02ac08500c6 0x13c3a08c47166a) (w 0xc944b881971296 0x28dc3e3407d9892 0x23e48ba83f71f9e 0x252c6bd86bf1a3e)))) (q (q (q (w 0x3e0465c87c6832f 0x311c59a8341193a 0x2a40cb804f0e82 0x255c1928c4900fa) (w 0x2a4036407d92e2 0x246c49e802912e2 0x372400640a980c6 0x1f405481350256)) (q (w 0xa404280551212 0x255c031891b127a 0x3c1455f816880ab 0x216108813100fb) (w 0x355c13f8741188d 0xd6c35f8d1b1a3a 0x2f1c46340a987fe 0x16cc623843d169e))) (q (q (w 0x13c4b989750e82 0x320cbc97112ae 0x3640838f79027a 0x29cc25084470a6a) (w 0x2b209ec5e30bd6 0x3d6c33f8bc71bf6 0x4f45ba8c4503ae 0x1aa419680b9118e)) (q (w 0x312450889090d46 0x1d8c50981970d72 0x1b0c42c88570f06 0x2a44a5804f12e6) (w 0xd6c4ab89711156 0x2a604288f907fe 0x38c2056ce5516d9 0x17c0568909187a))))) (q (q (q (q (w 0x2a488a8215111e 0x22ac1ff841b11f2 0x1b2054c971010a 0x1b64848b352286) (w 0x252c056c6bf1aad 0x246c1b38973009e 0x1d8c470841b222a 0x25d403686c310b2)) (q (w 0x32036c91b12e2 0x40a4196830b0c6e 0x2994541806d1422 0x231a036c91b11c2) (w 0x21645e387630172 0x25cc18586c30f8e 0x2a0c4ab84292052 0xef43a0413d92e2))) (q (q (w 0x1efc18584390882 0x284c0cb894b0d7e 0x2a0c09e86c310ae 0x2d54844413d92e2) (w 0x4f44848825166a 0xd6c0548a8300da 0x21445583ff12ae 0x449a036c91b11c2)) (q (w 0xd1459a843518e6 0x1e4085853f193a 0x1e0c594888f17ee 0x3dd447c86c310b2) (w 0x2a64b888ab064a 0x3d345e38435224d 0x4f670580790116 0x65e24c90252409)))) (q (q (q (w 0x37402987590ea2 0x358471381571d66 0x41c09e888f03fe 0x1d8c50980b9118e) (w 0x1b0c42c88570f06 0x22ac1ff80a91212 0x25c40278973001e 0x1b0c52b80b880a7)) (q (w 0x23e402f8eb28153 0x223c05489091eea 0x14c0ed9115042a 0x252c006804f12e6) (w 0x43c0a281410276 0x106c04288ab00da 0x23844ab891b12e2 0x2e145ac81ce80a7))) (q (q (w 0x13a40e7406d813a 0x154029408583a6 0x14e031893d0052 0x8f43a584ad1b65) (w 0x432480f9105211a 0x2424071839f1926 0x11342868b0680ab 0xffc61e8bd68173)) (q (w 0x2424470810f13c6 0x1c5b681dd02b6 0x1b0c42c878303e2 0x231c05c888f00be) (w 0x1e4b8828714d2 0x8641d2805512e9 0x324c470831f0476 0x1e0c4b9913b13ca)))))) (q (q (q (q (q (w 0x213c4d188590ec6 0x19bc2f940559212 0x1aa4352859d0986 0x386c2508f3d0d36) (w 0x47842cc8be50896 0x3b1c006814100da 0x14e414383ff1706 0x231c11283a50b32)) (q (w 0x17e48d823900aa 0x222c70d878b0511 0x270465f85150b3e 0x3fec66c85430a8e) (w 0x17c47081170b8a 0x8942cc83a512ea 0x25cc4848055118e 0x21643b1891b0472))) (q (q (w 0x15642689d51336 0x17e02680410919 0xd6c01f804b0919 0x2f942258f3d00be) (w 0x3432d89611576 0x1b0a02fc28718a6 0x246c003805f00aa 0x3d54250400792e2)) (q (w 0x147424e8d4f17ca 0x246c003894b0d7e 0x4914224862e800f 0x34045418d670f7e) (w 0x1afc5df91551916 0x27cc6384055862e 0xffc20088e112ea 0x491202fc973079e)))) (q (q (q (w 0x1484064806d9cca 0x2144de81d28173 0x14847aa82190172 0x2e67a588c6810b) (w 0x3cdc06b890901ea 0x2e448440d78a42 0x32429884ff0b32 0x214470811701ae)) (q (w 0x148436188590f06 0xd6c139800d065a 0x252c02f8a83152e 0x1b2042c23900aa) (w 0xcb406980c722b6 0x8e402a894b00be 0x124a036c8f9010a 0x2e629885891e7a))) (q (q (w 0x35242cc8e1b1b25 0x252c02f827316ba 0x4912064c23900aa 0x32420b862322ba) (w 0x9cc0258b5d0172 0x544036800d11fa 0x8e402a894b00be 0x491202ac8f9010a)) (q (w 0x1fc0e4823915c6 0x25c400388f900aa 0x413c55640079236 0x1561158f0500fa) (w 0x14c02a80071155 0xa449e80631236 0x1562338a1c800f 0x17e020803f06b5))))) (q (q (q (q (w 0x4fc5dd8d011acd 0x4ac6e240638d7e 0x1f636887ec80db 0xbda042cd491211) (w 0xcf204fc279013e 0xe7484680b98572 0x39240f18de28193 0x4f600f800c81af)) (q (w 0x251a0a2c04f1291 0x15f48344199809e 0x1dbc3e583f08353 0x75e26284a08393) (w 0x1864236844f1691 0x7c62f1922883bb 0x3dba118c68f1b55 0x2c5c2a342338b9e))) (q (q (w 0x9968d087c88477 0x2b2a0a1c1431c0d 0xe5c3d3426781fa 0x8c6118833684df) (w 0x238213fc225057d 0x30ea156c88f0792 0xff461d42b98822 0xb665df8f84857f)) (q (w 0x393c53942dd9c72 0xbbe1ff910c85c3 0x6aa17ac1f90d0d 0x79c49c430f831e) (w 0xc7e1d781b4862f 0x1f8a1afce891171 0x3e414643678652 0x16b42c340f982ce)))) (q (q (q (w 0xa365da8a9882cf 0x114a1b5cdf31211 0x12821bfc4a114e6 0xe4c74943a38132) (w 0xef61e88f2c8773 0x151a1fbcffd02d1 0x3a21fdc12508be 0x26fc24943fda2b2)) (q (w 0x39e2202c4910c8a 0x19fc729442987b2 0x112618d90c4885f 0x2422227cf0d1959) (w 0x4b4656417d82fa 0x4cc672444f889e 0xfb40f18afe88a7 0x446c5d144598b76))) (q (q (w 0x147c689445f974a 0x120e60a8c3e88d3 0xfda244c3d911c1 0xfde1078ded1bce) (w 0x2a52247c72d1cd5 0x5fc7fb840d075e 0x4746c5417f8dc2 0x11c460a8490893b)) (q (w 0xfc02484048947 0x101623484a08093 0x12966a886a91bf1 0x129e354852b09d5) (w 0x3dfa25fc4d911dd 0x130e665810b15c2 0x2d640d6808b0a21 0x19fc2f2880c89b7))))))) (q (q (q (q (q (q (w 0x191c053864289d7 0x13fe553888e814f 0x2422281c47f0c02 0x15e471245078212) (w 0x2ff474645118b5a 0x164c2d384a08a4b 0x14ae709894a8a53 0x14c2296cb6924e1)) (q (w 0x160445f45599c8a 0x1b447c78eda8ad7 0x161e67985428af3 0x56a2c5c3d91521) (w 0x4594378458d81a2 0x1bfc3d04593873a 0x166e18d888b1d26 0x330a2cec12111c1))) (q (q (w 0xf6c54845a781b2 0x173e5b9891a8b73 0x174618d83db1629 0x178e2508f3d1e05) (w 0x39321d5c3d10755 0x463c0da45ed8b4a 0x2fc05080a31da2 0x8240158023037a)) (q (w 0x163c2ac40238116 0xedc484402b8dba 0x6f6307852e8147 0x370451089fb0941) (w 0x15635880548413 0x1d4440a86630fe1 0x1b4c06f80e71eba 0x1fb474986f50d1a)))) (q (q (q (w 0x1d8c18d839f1eb2 0xede42789a310b2 0x16040f185b5104d 0x1fb42638b048ab3) (w 0x21344cd839f076e 0x17ce0998e568be3 0xda301c0fd1579 0x266c17f86c3022e)) (q (w 0x242201bc6c3109a 0x17ac37c4607993a 0x184635085328c17 0x184e02e80e502b1) (w 0x153a229c46708a5 0x170c3ce461f9ade 0x18be2338eea8c4b 0x42ca31ac5bb14d9))) (q (q (w 0x156c67c46379dd2 0xde2da80368cdf 0x39d480c8bb90019 0xfc80946718a3a) (w 0x2ef422386710a5e 0x14744cc86b70942 0x297c48446719b4e 0x12ae1ec84aa8d0b)) (q (w 0x3cc2346c5771d01 0xb4c05746ef8b62 0x3c8c2138693063a 0x1f7419b81790aee) (w 0x1e0453c875d1336 0x8041c9877d0ef6 0x1bd663a8908815f 0x1df4057857d0eb9))))) (q (q (q (q (w 0xca619489088df3 0x57237ecde31405 0x2baa057c201015e 0x2c4237fc6d30aee) (w 0xc7a386c66309f2 0x4047c441098212 0x7cc0718178863f 0x36ac15890e28e2b)) (q (w 0xaee1c782bb084e 0x346a38bcdd51211 0xf04484472d826e 0x94612889088783) (w 0x2422122c2451211 0xd1448443418682 0x1cbe3bf8908868b 0x242239fc8251211))) (q (q (w 0xea448443438686 0xed61da89088753 0x24221a3c3471211 0x276448443498692) (w 0x1d3e4c189088e97 0x2422086c3310219 0x3cc4844105820a 0x3be077890881e7)) (q (w 0x242207bc0f71211 0x42c48440ff81fe 0x92e12589088217 0x2422192c3251211) (w 0x9344844327864e 0x94e1298908849b 0x95a12ac2551211 0xcc412e42578662)))) (q (q (q (w 0xf2e19883ca84bb 0x24221e2c3c51211 0x2cbc484475b93ee 0xebe1d789088ecb) (w 0x242206ac33101a9 0x303448447699892 0x1e7663689088eff 0x24223d9cc191211)) (q (w 0x2d1448447b59842 0x1efe57289088f7b 0x24223e2cb011211 0x30cc48447c79872) (w 0x1f465d189088f97 0x24223f1cc1f1211 0x323c48447f79962 0x1ca639489088ffb))) (q (q (w 0x2422404c81f1211 0x354c484480d9a3e 0x207e6298908902b 0x2422412c9e31211) (w 0x361c484482f9402 0x215652689089097 0x2422431cc591211 0x346448448ef9b92)) (q (w 0x23f670f890891e3 0x2422483ce3b1211 0x3af4484493994a6 0x261e71089089307) (w 0x24224c8ce431211 0x2f7c48449b19ef6 0x26e67718908936b 0x24224decd6d1211)))))) (q (q (q (q (q (w 0x3bcc48449bf95e2 0x27667f6890893af 0x24224f0cf951211 0x379c4844295852a) (w 0x27be596890893c7 0x24224f9cf9b1211 0x40cc48449f59c12 0x27ee844890893ef)) (q (w 0x2422500cbc11211 0x43b44844847908e 0x28268b989089407 0x242250acc3d1211) (w 0x454c4844a1ba29a 0x10362068908943b 0x2422510ca491211 0x2e9c4844a25a286))) (q (q (w 0x28ae6e589089453 0x2422524d1371211 0x2fec4844a4da21e 0x28d651a890894a7) (w 0x242207dc0fb1211 0x463448441df83be 0x297e8b8890894af 0x2422532cbf31211)) (q (w 0xcc41974a679a66 0x24064808908865f 0x2422311c6231211 0x23a4484498d931a) (w 0x105e198841691d3 0x24220e2c1c51211 0x32644844a699516 0x292e525890894db)))) (q (q (q (w 0x2422165c2cb1211 0x2ad448444198832 0x2a0e1988d7894f7 0xb3229fc53f1211) (w 0x2f3c48442cd8662 0x2a2e55589088663 0x2422548cd651211 0x3dfc4844a939a42)) (q (w 0x2a5e7878908952b 0x242254dcbdb1211 0x41ac48441038206 0x2a7e5ad8908953b) (w 0x2422553cf711211 0x2f54484436786ce 0x2ab67a989089557 0x24220d0c1a11211))) (q (q (w 0xfdc484445f88be 0x5fe0bf890887ef 0x2422252c4a51211 0x130c48444a7894e) (w 0x2ad666289088987 0x162a084c1091211 0x1845b6458b8246 0x100439b8dac9213)) (q (w 0x308c3f34ab98bb2 0xedc36147e78e7a 0x17c42fc43b78b02 0x215c50983b70b62) (w 0x10321dbc5810d86 0x188a2f8c3af175e 0xbb405e45f99492 0x88e1d7822305c6))))) (q (q (q (q (w 0x6f20c5c5690315 0x1a9473241bd8a3a 0x1254021885514f6 0x25e22b4ca6d0916) (w 0x16d42e28959145a 0x9be1c3826e945b 0x1aec2a686a51c9d 0x269455b4abb88da)) (q (w 0x39344e149a58b02 0x2b2e11588ee9387 0x2df24ccc51d1331 0x36c92a41018202) (w 0x29e44d1823095a7 0x288e28e8a228463 0x18a571c64d1189 0x41c400640639446))) (q (q (w 0x18e031851d1a7e 0x173456c816112d5 0x36842494161976e 0x40c429880c7001a) (w 0x277c28085d308ce 0x58425044678a3a 0x58628e8f5508ce 0x25c2233cd7f1779)) (q (w 0x391425044938c9a 0x1a5c71c841713be 0x25c2280ca230a3a 0x34045d94ae5a48a) (w 0x12820a4c5230292 0x2ba623789df184a 0x1824306850d045d 0x18c4922422f8e86)))) (q (q (q (w 0x2bc623f80068c1b 0xdcc743870b045e 0x178a0c4c1890556 0x152c01f81890ae6) (w 0x38e4297800d15d2 0x52434b86b10d6e 0x288c0318ef50a3a 0x17342808ef680c7)) (q (w 0x71406389df0942 0x320a4ca230016 0x4320c4ceaf137a 0x52403181891c72) (w 0x4dc57440638a3a 0x288c81780f1001a 0x1ac430689708293 0x320b0cef502c2))) (q (q (w 0x3d40b081898a46 0x14740a480631c9a 0x18e28e85311446 0x2ed40638f8715c9) (w 0x1474250805513be 0x52603185950b12 0x39942468da10279 0x24b209ec51d0896)) (q (w 0x4f45724161800e 0x359c02a85d3176a 0x162428e84a11e7a 0x1560a480630b2a) (w 0x23bc19d8a4302d1 0x8a44f140638422 0x52634e8344827b 0x6d2117c1e31ed1))))))))) (q (q (q (q (q (q (q (q (w 0xc3e15583bb061e 0x5219dc0250125 0x56181809b09f2 0x26e18d83911cf1) (w 0xeee24884b30c4d 0x36ac259c4ad0cd1 0x291227cc3930de6 0x78c4d245019a2a)) (q (w 0x148e19387f883c7 0x1b0a2a5c32924ad 0x1b9c0b745e38c6a 0x42bc11e84b28c6b) (w 0x21643b182a5214a 0x1fb211ec84f1346 0x3f473242a58b02 0x19a634786f08967))) (q (q (w 0x1c2e780898f1031 0xeea3f6c4b10b51 0x263c28f86a50896 0x12821ddc70b1e02) (w 0x2f942ca8f3d198e 0x340388e1b0896 0x1c2e1dd8b4b1e02 0x12345b485630fd9)) (q (w 0x4dc237862f0a9e 0x2cc150462f80e2 0x12c026851302da 0x28e42488d3d0962) (w 0x1c47538e31032a 0x2d2c780800d0e16 0x112c1dd84b31c36 0x25e477881e2809b)))) (q (q (q (w 0x2564464897711c6 0x37b43a486c51666 0x1d342b186cb1582 0x12c5b485130942) (w 0x1c475387b309b2 0x3c04006870b0c5e 0x13422584b31696 0xeec70d84b109de)) (q (w 0x3c0400680710922 0x125422583bb1696 0x112c780800d00e2 0x18f2026c3bb1696) (w 0x127448940719066 0x12c3c740b3830e 0x41546428170830f 0x266c2d9811d20a6))) (q (q (w 0x656072817193aa 0x78e2f586990f9d 0x3c2a1ddc49d14c1 0x9e619289f504f2) (w 0x12764bc812111c5 0x12ce0ab825f0f71 0x203207ac0f51d85 0x3dc0064513977e)) (q (w 0x18f67c389bd0c5f 0x112c5f28f3d0ad1 0xd341488c4e8e17 0x266c2d98a1e869b) (w 0x1c748b7474d93aa 0x268c31b478f8db6 0x21643ef8423109e 0x4741f846378d86))))) (q (q (q (q (w 0x3bb428b87d30a86 0x9441a343f195ba 0x1ece3298adc84a3 0x15dc15a8d170a01) (w 0x8048b3841f0afa 0x1b441c98b0d1b56 0x21344ea88590fbe 0xad636188571426)) (q (w 0x14062d785770bf5 0x36122d7c5bb19b1 0x177c01547b98b46 0x3324338846f1ace) (w 0x1f3e2cc8ab48ce3 0x1f4e1ec81230135 0x6fe63183e1037d 0x3a4a247c6ad091d))) (q (q (w 0x45c4c947f98702 0x20661c184e4901b 0x20ce04581050369 0x272a477c2b115dd) (w 0x19ba4c7cafb0076 0x582337c4c90726 0xe041cd49df88fe 0x8641a580b303b6)) (q (w 0xbdc1828e9093eb 0xf3c4ce835104be 0xabc0ab899f0ef6 0x1c245a1866d0dbe) (w 0x2cc4fa899f9812 0xd2c2e984e909ce 0x8640ed831b15e2 0x13a639e85971762)))) (q (q (q (w 0xc6c578873d133d 0x12cc17b499f8b2e 0x267c215843318ba 0x76c18d834b0166) (w 0x105c2a7442b8432 0x136421590730867 0x13a430484df09ba 0x165c5d882251a46)) (q (w 0x1c22215c0d90e7a 0x1c44350851d13ea 0x126c57880d90856 0x10ae39e85971762) (w 0x23221cdc1db0735 0xe6c071862d009e 0x1c2405983811efa 0x10ac29886a10a3a))) (q (q (w 0xd2c5d882250432 0x2ce39e85971a46 0x10ca1cdc5db245d 0xadc304853109b2) (w 0x228c2e990730a3a 0x2cc7be88ad009e 0x2ce39e85971a46 0x14743d8886d1ed5)) (q (w 0x2cc578873d0ace 0x25c439e86cc8167 0x1b344a640b38166 0x290c51542b78e7a) (w 0x1f9a215c0b30456 0x165c49c86dd1eca 0x86605982190e7a 0x2fac0aa8a2d19bd)))))) (q (q (q (q (q (w 0x13c1dd88ad11c6 0x5547b5894c82ab 0x10ec06c8975079e 0x76c1168f7d14a6) (w 0x2bc45148a67146e 0x1b3c7b28a8f0856 0x2cc2cb89390dbe 0xada0aac2190e7a)) (q (w 0xade57889350cbe 0xadc0278b430939 0x3d94547815511f2 0x6220aac2190166) (w 0x41bc8398fdb038a 0x24e434b86a102aa 0x2cc7b2873d0b2e 0x55612583488167))) (q (q (w 0x126c00e80a5055d 0x29608e8992803b 0x2fe20c4c98f2161 0x2de44e5879707ae) (w 0xe18d80030186 0x1d6c5708aaf154d 0x1f4a061ca9d1486 0x464c57d41c583c2)) (q (w 0x8661f5899d13aa 0xebc51086070019 0xade8a0832522c6 0xadc70281051535) (w 0xeee6ce88f8856f 0x255c4b982011739 0xd72215c92d1156 0x10ce19286b91492)))) (q (q (q (w 0x13f433b85c309a1 0x42ca21dc9d51336 0x15463d449ba1be 0x2d9c379449d914e) (w 0x134651288f88967 0x279a26cc3db1d45 0x1ce46c844dd8636 0x46a432344df87d6)) (q (w 0x32a472c44e98c86 0x5740ab8db900ba 0x23e22a7c7811426 0x4ec4d645c38cae) (w 0x176e43186f5001a 0x268c42c87df1e65 0x182642b8a13109e 0x18dc1378ceb1a6d))) (q (q (w 0x358428087a90932 0x21643ef86d10406 0x215c509884d13aa 0x11bc5de426f8d86) (w 0x207c412800d1546 0x14744f9804d1202 0x254c32c89588c6f 0x3fcc0a486c7126e)) (q (w 0x35445f7802d06d6 0x18dc3da851d1486 0x62c4c146379296 0x241c00680a30752) (w 0x290c2f987b513ae 0x28d47b285a88cef 0x10c6d08bbd0ac6 0x37c40b590950456))))) (q (q (q (q (w 0x1ed425b8a43026e 0x115431b44b793ae 0x252c3da84b70cee 0xa8e15188f88ac7) (w 0x33ba2d4c0a30691 0x12f67b2882f097a 0x23e231bc6a70685 0x40c33b424d849a)) (q (w 0x1aa41a146c7896e 0x1b1e363894a8d9f 0x252a36eca4302d5 0x252c09b8677137a) (w 0x363a363c6c70dba 0x1ed425b867708aa 0x25d2363c94b0d8e 0x246c46388e108b2))) (q (q (w 0x95612a8a9688b3 0x1b7652184b702f9 0x1b1a388c9731eca 0x1b1e2b185f5052a) (w 0x1f1a25bc4b70ced 0x268448e86bf0272 0x217c4ea85f311c6 0x3d8446485810de6)) (q (w 0x1b4407f83810146 0x1b1c2b1894b0dba 0x25e425b894b0e22 0x1ed22b1c6c71296) (w 0x158c25b8a4706d6 0x3e4c4b8436b9296 0xdae363894b06d6 0x5ac02186cf0aa5)))) (q (q (q (w 0x1d043e844b7826e 0x36c22b1cf650422 0xdac46481f90b02 0x25e47b289770146) (w 0x7e42b1889083f3 0x7e62fa83b507f2 0xd0a2b1c2110e2d 0x63c42346778d46)) (q (w 0x2a344b8418f8356 0x231c2ac88e08d8f 0x9148f0455992ae 0x280414a425384a6) (w 0x28042ac836a8d9f 0x329c19d46dd8d8e 0x15bc21c81ab1312 0x676221871d033a))) (q (q (w 0x1cac4c582c5061d 0xdac29c821d033a 0xd245008677146a 0x6765328329064e) (w 0x6860d091d11bc9 0xd2436382531315 0x25cc0ce86dc858b 0x30a20ceca350342)) (q (w 0x27f4097800d04aa 0x28d45a98329031a 0xc5417388f90cee 0x38545008295057a) (w 0x1b1c53283270692 0x636162819d19fa 0x1dfc0d581cb02c9 0x14d20d0c25918e6))))))) (q (q (q (q (q (q (w 0x6340d08a730c1e 0x33f45a985eb057a 0x1cac0ce8211052a 0x280433b8a35058a) (w 0x63653286a90692 0xabc34086cf1c61 0x6343638a65064e 0x636363834904a6)) (q (w 0x25c20cec04f06d5 0x28d44b9819d0d92 0x1b442c08458833b 0x6864ba8957118e) (w 0x29920c6c19d031a 0x6360c6819d864a 0x28dc0068ac91d31 0x2ab410e815514ae))) (q (q (w 0x63a0aac343064e 0x63e10e834918e6 0x5540c7825515a1 0x8741a18aad064e) (w 0x1ca41a14155831a 0xdac29c8df102d2 0x5562b181550456 0x37c40b780210019)) (q (w 0x2b2c40f800c831b 0x63e1158b931be2 0x39d430785050175 0xcc44da82590a66) (w 0x329c3e882f1027a 0x53c39480d31ec2 0xed4051836b0a72 0x5a46f881550752)))) (q (q (q (w 0x22205dc3f70456 0x8ac7f981031be2 0x2ee0c780bb027b 0x128209ec18f0279) (w 0x1ff46aa8605003a 0xcc403a8069094a 0x2ec21a813d1fe6 0x5541d483b50146)) (q (w 0x3f9200ec18f0456 0x63c7f989ef0206 0x314454a401d803a 0x1562034c5370a62) (w 0x2ee7b289730146 0xdac00e815514aa 0x14a09ec6cd12e2 0x1b344b8801d0cbe))) (q (q (w 0x4f41d48a3711f2 0x7e44ac413d82aa 0x11fc3668e90829f 0xfe42208a3700a6) (w 0x5541d483b50422 0x7405181a1003a 0x5547b28973027a 0x4f600e895680a7)) (q (w 0x5541b5801d0175 0x48c2c080d68177 0x238c48e88c90b6a 0xe041b587350176) (w 0x14c7b289730146 0x68205dc13d02aa 0x5547b289730146 0x2f8a05dc0bb003a))))) (q (q (q (q (w 0x40c04440d78aea 0x18c1fb8df102de 0x14c05d8155086e 0x38c200ec01d052a) (w 0x5547b082bf052a 0x238a029c01d064a 0x1da43ce810f132e 0x2322031c36b1c32)) (q (w 0x71a044c58101ae 0x25cc368897914be 0x2ee00e81551eca 0x25d40a7822f11c5) (w 0x219c4cd8a1300c6 0x232405d86f310be 0x14c044801d0702 0x5540518f6512e6))) (q (q (w 0x632031c36b08ba 0x1b3437a84370256 0x5541da90e9153a 0x34f423e4089803a) (w 0x31442b2880904f2 0x24fc026890100d2 0x28c7b2836b0a72 0xed48748a9d052a)) (q (w 0xc940aa8f61057e 0x1a60448053003a 0xafc044806312d5 0x7419281551ec2) (w 0x2244ac806900a6 0x2aac7f9405380a6 0x740958135001a 0x14c115816900a6)))) (q (q (q (w 0x14e03788f8803b 0x72031c32515ed 0x3244382401d9486 0x1be4ed897280d3) (w 0x29e44d184b31d25 0xfb442089a08113 0x231c27f89a48177 0x740ed821d044e)) (q (w 0x1b445c7801c81af 0x40e03788e10b76 0x266c44788211ea1 0x304c006854700ea) (w 0x11fc09c812b1296 0xc6c05d413d821e 0x5bc6f8813d1236 0x231c84a80fd021e))) (q (q (w 0x23842dd80d70206 0x3e3404b847f003a 0x3e8c2e140bb80de 0x3f4094812f001a) (w 0x8447c68097212a 0xbd446340978176 0x741e48097111e 0xdec4a585b300de)) (q (w 0x2a344ba85510176 0x23e204bc97100df 0x3e2c69340bb853e 0x13492240d7812e) (w 0x3e2c06b80970207 0x35e770800c812f 0x4282097c1231fb9 0x24da09ec3d707a2)))))) (q (q (q (q (q (w 0x21541a3414f8cb2 0x3a740158d6682ab 0xa22015c46f0a3a 0x1a3c5a6856d09a6) (w 0x1c541698806831f 0xcc3ef87630846 0x138467f841f10b2 0xce07183910d86)) (q (w 0x263c0d0c0170385 0x9b41d741ab9c6a 0x2d20e1c32506ba 0x10120e3c2e31012) (w 0x72e41680bd0a0a 0xaa417485712059 0x4240d689b31092 0x166400580b10a16))) (q (q (w 0x1b8425040b18a0e 0xc4c17484ed205a 0x2dc046808f1092 0x2c628381cb0162) (w 0x116022804b007e 0x6b619282451369 0x1f1409580c10019 0x6b64558a69035a)) (q (w 0xa020e5c6b90831 0x7e63e38a0317b2 0x278c00642538d72 0x21ec12981350256) (w 0x1e740ed81f703c2 0x2aba129c1ad1156 0x28cc0b782559556 0x22ac0ed825304f3)))) (q (q (q (w 0x76c45581ad03f2 0x104c39f41ad8d72 0x79c35c88b303f3 0x238a129c1ad03e6) (w 0xa0420886f50caa 0xc9486788df11f2 0x166471181b4852b 0x43e420583c1011a)) (q (w 0x433c3c481db052a 0x6b40f3832504a6 0x2342cc8108852b 0x2c214fc40b0822) (w 0xd940c38041008e 0x433c3c48295053e 0x1ae40ed841b064a 0x32058c253035a))) (q (q (w 0x2924139872f01e6 0x2c439f83610f8a 0x2c635c832504a6 0x1ae405881f911b5) (w 0x2c60d681e70402 0x2d403c864f126d 0xa044c380a112a6 0x5044aa83251c3a)) (q (w 0xc941ae8e050116 0x1d3a03cc4130d72 0x381420980790386 0x1ae4460888911b6) (w 0x70c3a7800c80f3 0x27da0c3c4130d72 0x19dc0ea8b710346 0x2dd417686a11522))))) (q (q (q (q (w 0x4141ae8c352092 0x50409d8187001a 0x1ae419285dd0826 0x79c0f980b100f2) (w 0x76c0d681fd0402 0x12842ec9264830f 0x33c0698d811d96 0x1145d6800d135a)) (q (w 0x212c1368432808b 0xc942cc80450a0e 0x61c3c486850836 0x79c0f980b100f2) (w 0x6b40a881fd0402 0x6b40f988c703b6 0x1e614e88aa808b 0x16640848fb51fed))) (q (q (w 0x5fc04590050046 0x6c471185dd111e 0x106c2098623064a 0x3403c88ab03fa) (w 0x4c420981b10276 0x8e02281db064a 0x22ac01181e711c1 0xae40c680fa80f3)) (q (w 0x76c19280790dce 0xae44254079808a 0x31bc63983488163 0xb2c19282b9075e) (w 0x76c03c80c70bf2 0x78444c4079808a 0x2b7c44b40c783e6 0x78413c40c7818e)))) (q (q (q (w 0x8c03c80c703b6 0x7dc4f1887a819f 0x31c0ed8a4d001a 0x31c57b812b019e) (w 0x1c3c192834b00f2 0x2292011c023008a 0x1e656d88db03ce 0x2c602283250161)) (q (w 0x31e0fd81ef1165 0x31c87081e11181 0x1c3c1a581510f3a 0x2292063c0b10046) (w 0x31c067d22b23fe 0x22aa011c0230162 0x30a446440b183e6 0x287447c82cb0d5e))) (q (q (w 0x2c601180b1008a 0x388c0bd82510019 0x17740e98a3b075e 0xc9420981b11f5e) (w 0x20cc0c0800c818f 0x6bc0da808d055e 0x9ec71183af0b32 0xa7c87c40d384fa)) (q (w 0x31c3c4832501a6 0x22ac02281db0046 0x29c42f840c78162 0x286c10188770c16) (w 0x76c0f88191114a 0x4143dc40d380f2 0x234250874b001a 0x7f410088890c16)))))))) (q (q (q (q (q (q (w 0x7c420683af01a6 0x1e420981b11f5e 0x76c19280b1018e 0x72a058c0450046) (w 0x2bdc54f841b0046 0x8e19280450162 0x340fb807510f5 0x1d443c40459166)) (q (w 0x1140f081eb001a 0x5a46f8816f0256 0x45aa022ca4303b6 0x5a2022c0451486) (w 0x114373807583b6 0x1b9c0ed816f04aa 0x3cd45e94045808a 0x4d4095800d13c6))) (q (q (w 0x11602281db0262 0x1d2058c6b31411 0x22aa022c0451486 0x239203ac04503ce) (w 0x70c71840c783be 0xd0c4258c3b01a7 0x189207dc507064a 0x3ec1e789850b7a)) (q (w 0x268c4ea908d095a 0x1f4361884f109a 0x1a141a188d90702 0x17d40c883250a0e) (w 0x1d401188e7018e 0x1d434d87ce80eb 0x2dc40a08de080eb 0x2e0c29a8149081e)))) (q (q (q (w 0xc942cc85071096 0x142c0ec40c78d36 0x22040e784a10336 0x1a5c21683590082) (w 0x1d207dc09d0d36 0x103c06940c7818e 0x141c425834317fe 0x1d60638075064a)) (q (w 0x31e43b82011111 0x34e0fe82031149 0x42619287c71095 0x212c06080a1038d) (w 0x1cbc045914506ba 0x5fe08280c18f96 0x42619281091c0a 0x4143e58a9b11e9))) (q (q (w 0x60635e83251c0a 0x23dc8b183af1449 0x42435e8181145e 0x34c06388ab0402) (w 0x1140ed807500f2 0x1d9453b8c5480eb 0x3cc1d7808d001a 0x1f1c8a28409020a)) (q (w 0x1acc37a80b106c2 0x1d92084c32512b2 0x23466b8c551972 0x41450d83af11fa) (w 0x2c41b087c7228a 0x80445686b30dea 0x8c0ed83250212 0x31c03c80750322))))) (q (q (q (q (w 0x302084c04501a6 0x22b450d800d0d66 0x5fa060c191064a 0x8044ac8e050d66) (w 0x4240a0813b0182 0xc9403c80d3018e 0x30603a804503b6 0x142c286918f09b5)) (q (w 0x2840828d9f0a0a 0x50417180c7801a 0x202405b40d38276 0xadc08287cb0116) (w 0x1a5c2168e05200a 0x284069835d16ba 0x212a05bc325081e 0x22b205bc0b7064a))) (q (q (w 0x2dc51f88e303ce 0x11403a81db0182 0x34e2868cd2816f 0x343e58a9b1135) (w 0x22640a0813b1436 0x21dc35781eb1152 0x6440228325115a 0x223a084c0b700ea)) (q (w 0x2de05b810903fa 0x2244084c5070161 0x2dc03a802303fa 0x4ec08488ac8277) (w 0x2dc03a80450046 0x4ee02288aa8213 0x9cc62680d30179 0x106c0068041008e)))) (q (q (q (w 0x3cc08286af03b6 0xd843e383af0eca 0x8c19286b30162 0x8e08480b70182) (w 0xebc3978a210019 0x31a023c40f228a 0x1a6c1408e1d218e 0x1cfc50a835b056e)) (q (w 0x28d2023ce23008e 0xd6c02f80fb0446 0x335c0dc40b18e7e 0x4014058914511fa) (w 0x30ac04e896b03a2 0x79c01188e3008e 0x30405b81090276 0xa740ed832500ea))) (q (q (w 0x22fa011c0451156 0x41cc49b4045809e 0x3a142a6800d0056 0x13c489402b8a3a) (w 0x1d62ad86fe808f 0x27668a85011a89 0x16d42df80111c21 0x11d2058c1e9022e)) (q (w 0x1adc5c040b78bce 0x306083837e817b 0x2aea063c6b509d5 0x85c1cd40d38bca) (w 0x3ee36d8c0681e7 0x3daa082c3251e15 0xe4c4c6410991fe 0x32e06680ca8277)))))) (q (q (q (q (q (w 0x8c2066c08b1611 0x74061417f8726 0x60635a84e88187 0xc220c3c6d122cd) (w 0x118421d418d842a 0x68e18588f88337 0x23e20d6c30d11f1 0x91447c41b9848e)) (q (w 0x71e18288f88387 0x23e20e5c31111f1 0x20447c41cf860e 0x21e04388f88103) (w 0x23e203dc07b11f1 0x1ac47c407780ee 0x1ce03988f880d7 0x23e20e8c24b11f1))) (q (q (w 0x9c447c41d584da 0x7c613b88f883b3 0x23e20fcc27511f1 0x93c47c42238492) (w 0x1fe03f88f88463 0x23e2122c27311f1 0xa6447c42478536 0x92e15088f88493)) (q (w 0xa02127c2870505 0xa1c12c4251850e 0x956143825684a7 0x108a12bc3930df1) (w 0x18aa12ccc651cc6 0xb1c12a426d849a 0x191a12ac62b0c4e 0x21c248427183f2)))) (q (q (q (w 0x9d635c897484e7 0x192213bd0e91cb5 0x9e64db86c30d1e 0xad2138c6bd04e1) (w 0x497213dc6c310a2 0x72213ec1fd10ca 0x199c58840c98192 0x2172140c4f50afa)) (q (w 0x1d5c3a88d35047a 0xf1c41d881301ba 0x1f7c1c9834d0522 0x268c42c87630f06) (w 0x15f40cb423d909e 0x1d643d6885d0606 0x39406e8b610ea2 0x8041c980750f92))) (q (q (w 0x58a0cbcf2305a6 0xb6c0c7416399d6 0x63e1a783530642 0x213c4d1855b0c11) (w 0x215c50986010992 0x10c426783f08507 0x3c9c7cb90551e8a 0x1b442d98f291b9a)) (q (w 0x437c0c742879ff2 0x63e36883db0ada 0x405214ac65b12c9 0xa6601e845d0c26) (w 0x3940ac80130671 0xa6e111824882b3 0xa7603d8e170019 0x43a214fc0870175))))) (q (q (q (w 0xa8605d8f2b0372 0x476a15bc6bf2085 0xcc27088590026 0xce07183910d86) (w 0x7e450742b983e6 0xb1635d8ac4857f 0x270a163c1f90495 0x14742d28a6f1a7e)) (q (w 0xb9e0fc8c0a85c7 0xba62ca84510a55 0x43a423c804b0fa9 0x7c3ba427184e2) (w 0x329c655401f8042 0x8618c8327069e 0x246a182c5070b51 0x252c39b89750b3a))) (q (q (w 0xc2603d904c860f 0xc2e8228c8302d9 0xc36185805f0019 0x2fc0ea808d04ed) (w 0x1c1a13bc1cb0492 0xd6c1b083cf0d4e 0x1af40fc855f021e 0x32187c9d51336)) (q (w 0x90a188c30b00a6 0x4294189c337002e 0x1e443b7838b063a 0xc760dc8248862b) (w 0xd6a19dc07b1df1 0x1a6c245028e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,6287799536547105998300531650633747),(2,1918587496001439842308),(3,1581128),(4,1040457422702567571),(8,1261025489527685125),(10,15267628019025405356243147235402071364459498959358267163197445),(14,12953264180),(15,1031445274101358725),(16,6288024878813300165131376854990870),(17,100609676443681),(20,16711688264),(21,76473634888626884974477384),(23,76170776127303093832450181),(25,4464404828952696430617),(26,1697904891965546503),(27,37783396411919996863897625),(28,4685909879623765975069),(34,1139528363938881564),(35,1139528365683712054),(36,8523377657286786998407),(38,15369576601),(39,16979533911),(41,84121834545192),(42,15101255881),(47,104465886683271),(49,1040432129505288244),(51,29318849481636657039179805),(52,9445872513899271258322),(53,79723788034088),(54,100616052613267),(55,16711688345),(56,15237506057474526461990),(57,110510113611816),(58,14020088499305101885472),(59,79723788017704),(60,1008893188150665249),(61,84121834528808),(62,572025880273715260),(63,110510113595432),(64,84122371432488),(66,106115154288692),(67,110511187370024),(68,126038264890353077132386357),(72,19647295278696244109811718),(74,8117414157133750182035),(75,968389381558837383),(76,140202430685341),(77,19647332212729982784610326),(78,4259921471596003737762564067762668464809279520),(79,71938096854073946101915783),(81,106115556941876),(82,28412966809694823700963348),(83,42207978910930187999379304043924160671),(84,4612231007312170688537),(85,139104932864215),(86,1139528916715102367),(87,20771276762515151198313905717109751816),(88,6937277360190532308390043673944089),(89,139103321989175),(91,118211392823431),(92,11363685274753373151252),(93,91270472073256),(94,1153061707776221399),(96,119860593139845),(97,120958561230900),(98,299612320325443395514253123604),(99,9445881522747994726607),(100,4237560836700894885840137040723616779854921748),(101,9076816018191837995155),(102,66800272769640569601327237),(103,1008892088639037473),(104,1787969185918369801),(105,1148544913002586313),(106,100067571884085),(107,8523364146484884848772),(117,1071983720075411639),(119,84122639949876),(121,9445746396615620681873),(122,125907571548307),(123,10000425012),(124,48362825751357528080531601),(125,9408979014206577369281),(127,84122639835188),(128,125908846583941),(129,126457327329401),(130,9076667379610039926836),(132,1026921330623299705),(133,10000310324),(134,5756068780064155664437),(136,51509674068472335329081600336944357380),(144,69824827285535),(147,123708817088660),(151,15237433991081509568543),(157,801724854700613693),(158,19647369106213181931577348),(161,1040449725516734599),(162,1139537163924217958),(164,135800693096500),(166,113263187828869),(167,1008916275814768736),(170,846774597487476788),(172,93097618525725993520513029),(176,589888),(177,945824577910070084203733909520),(179,1540284404982276118),(184,1022576859423557065249462099972),(185,136904298913985),(188,96725429056282854917668884),(190,968377283910877236),(191,15385147566805177770004),(192,77077544414125840653402246),(193,927852034694201478),(195,115464222261430136812830767),(196,51509653795967158870557896596041039911),(197,995397782834741403),(198,544751954929949145337651363976),(199,63478344881940332929771863116708503574),(201,255044061059598031454329839623),(202,8376949632397779478530741355356181),(203,2329656649020704620888816833726423636061612058143222865926),(204,1139536064412590180),(205,15237582630763155349583),(206,103366375186484),(207,38386973855493774584840214),(208,1365185175439756402694),(209,106114751766568),(210,1139537164662710374),(212,314474553005990655443782287404),(213,6287846577361904478036156840345621),(214,97318390079528),(216,8523251546600273862791),(220,95118829854760),(222,1031445275578392782),(223,38388006850631809420754975),(224,76473782489586229948162196),(225,95118829191208),(226,3210026233041367851037),(227,106114751782952),(228,19345137664825822487609374),(229,106114751537192),(230,5172586446448372684998147017162884),(231,97318524297256),(232,90718635196456),(234,100617059360808),(235,14631403599),(236,127005338427432),(238,9298199470572048031877),(239,16979828788),(241,9408911459111648346271),(242,51509674140275880401838574466934915076),(246,85770296369245),(248,127004801294376),(252,127005875298344),(260,1153045213155164319),(268,15237582629110666403887),(273,125905692565544),(279,12987079838376688607261),(280,125905155432488),(281,9445881510652964200638),(282,2039862),(284,139103321989303),(285,29319919527919614054105110),(286,513166580268939925956160554314406058786841),(290,100616522227752),(291,96768164659240),(292,792724804889280552),(293,96768164429864),(294,125905154768936),(295,1035927981061619753),(296,1035923583015108649),(297,1026915284114505769),(298,8449626707035758698537),(299,5699666614769359649473808560234516),(300,792318197547042701465830498326),(301,1135042911153168585),(302,1026915284114505781),(305,905329638645112967),(306,419274401075187452643378073531235543752724),(307,15100780697),(310,1031448572635545640),(311,38388007003771790145626129),(312,4685796232026425168583139261775912),(313,905332389907210280),(314,16577388670),(315,4219219097729119105054862579138600),(316,4612231013360290144292),(317,38388007003771789273112601),(318,1000352270494192412866270928913),(319,9408947486808216101021),(320,37782510878124768871424032),(321,933444572132135927281799888928),(322,87971198992518),(323,520014602125248725536265438531966426603545),(324,4095636594410358423596),(325,299611715862578624195939508249),(326,8523409191831168762004),(327,38083487868852574695555102),(328,10330568516987066195975),(329,520014102812356786808349774545902649942038),(330,1135032458745421865),(331,711654512695975969),(332,381130707786696944611212244686591058165778),(333,8449401514412288835624),(334,64986515060298955814387752),(335,905314795573682216),(336,571986635572952155841035804712),(337,96768030212136),(338,4612235524108890636317),(339,220455974060076),(342,10267901968),(346,940872817863892780712607522841),(347,968374537145335961),(348,544971292596740121),(349,7708108024104677745792057365340192),(351,9408879909721779388456),(354,127008492937366),(355,1040432131048800296),(357,127008962437172),(358,623993416772075996859885322293),(364,8523364151434700537988),(366,8523386672183428702354),(368,9408879933365440553117),(369,1139528916715102365),(370,12618036868861837647879),(371,9408879915220948369448),(372,125909182554198),(375,869295344537821319),(378,38388006895683748143276049),(383,1540282755445891091),(386,106113879220276),(387,9482639881463565566110),(388,1013416029299187752),(389,824246703007793284),(390,7010586994712637489284),(391,124830114095201073207369768),(392,6752228991040513671208),(393,6247705145133016491029139992936485),(394,973113962778555630047434473512),(395,314465182133594508309005803540),(398,6494033127949890265128),(399,123708816695429),(402,12282388532),(403,12550823988),(404,12013690932),(407,5071211535724672334564730135298101),(408,123709756219444),(409,123708817088665),(413,84122706944040),(415,38387195238940657437827097),(416,103366039732276),(417,103366039601204),(418,97867541938228),(419,846774597487591476),(420,103365100077108),(422,968378385771323432),(426,2089328375840462830992616904319001),(429,104465886920854),(431,450657327019078901515644575798),(433,29319845686869884097708052),(435,103365100068916),(438,15237452002731642806327),(439,126035017979635242799349786),(440,12819341489),(442,1040455773166428295),(444,69820152100728444130148407),(445,2040023),(446,76776087812551869449257115),(452,631415919036265033522105000068),(454,1711436584052023325),(458,38385793119740276307689504),(465,1148531168368648349),(466,1148541613528064160),(467,37478951172067865758367772),(469,1751935993403334700),(472,5903647235698736742416),(473,3468379739159299039239),(474,106115557072948),(475,309521583406448604964677025821),(476,11363757335096324431892),(477,80274080735272),(478,4611978784842451255318),(481,762601289743627086167227383814),(482,139100905775156),(484,10671562897),(485,9298023808194401632309),(486,9408969986661927780404),(489,1751935993403244575),(494,1040455772226904199),(497,1387199404939075637),(506,1499256),(508,106115691282591),(509,12617996332615961337863),(510,421998989709006407024954881336051130081284),(513,124834577955048838641868832),(517,140200551833772),(523,5756068781163868618805),(524,9076662876008936013876),(527,544971293066657824),(528,114859759342613973703311405),(532,19647258425752038678978582),(533,96723363737095363438747696),(534,9224385467181551575197),(535,9445881510652964102334),(536,1720444882952609847),(546,693269394247027544480156811270),(548,130868618329269356340879401),(551,1040453574142926980),(553,968387732828315801),(557,3579060206902842753046),(559,9445881489757880590388),(563,74356870943110626052440199),(564,14698127508),(573,69520835587228885514117270),(576,8523364151435908800665),(577,9076838540037796208775),(578,93089317490890625937285126),(580,86865781186615),(583,1148557009912316124),(585,16643842149),(588,224306412503116),(589,1000370404381486663642724704319),(590,8412728725735415423000),(593,9076838540037326405767),(595,8744788131264694026292),(596,1711436586065436741),(597,4612230989720118878233),(599,1040437629076996246),(602,554659404659050867546205044872),(603,74356870853012241870020660),(605,7564052382712339865754),(606,1148557006959288372),(607,1108012517094465743),(608,1026935627428962436),(609,14765039668),(616,1031427681042202664),(618,968384434159108228),(619,9445602263833949479057),(620,113945944534679554819022901),(621,36558009417785308485768611325489086597),(622,11363487113620989648921),(623,122106193817088746974535733),(626,1387141674538803220),(636,940944446718709452740103675948),(637,38388007003771790749605943),(638,1720444885033164879),(639,109960827248721),(641,12987156399570354249760),(643,10537312308),(647,115465919361883271307444302),(648,3579078225696647258134),(649,968378385771298868),(653,1751949738842415122),(657,631419243840446817494164095028),(658,1139536614974505166),(659,9076816019291618295955),(660,139103053660317),(662,1148557008704225473),(671,125906027847732),(676,1002816059321899812604786917382),(677,5866771763054439981108),(679,8701468186055689696468287898198036),(682,1148536115969646727),(686,1801492083522560018),(688,124826092304153396034289690),(691,16980295801),(692,1031438677367619636),(693,7895909093815544946774),(700,38388006954214600514904086),(703,4686017983607143129113),(707,56826565841011078508630176460699648004),(709,37782141889190203077427231),(710,119996218102213589600485394),(713,114859316620756203868667949),(717,51513832128326560638222427171619938329),(719,1720444885033148487),(723,1031448023216136213),(727,1720444883153936415),(731,12987079838376689000521),(732,38388006751547119590703126),(740,29017724957496355706208286),(741,115465919361872275654205518),(743,55010810828460884993998880),(744,38385793119740276307656724),(749,616558824106055749874933071924),(753,572023679639625759),(758,139101711081605),(759,1540300897656692758),(761,968380033428299924),(769,112713432015001),(771,103366039478324),(772,7646777934906346826828010339401760),(774,15301812327),(775,125908712800453),(776,16845930644),(777,10330505473188882989061),(779,224307217989731),(783,8191322751509248131204),(790,7895909108658213396501),(791,81922609938484),(793,110511187476613),(794,720662262310830132),(795,124807187431476),(797,16980574295),(798,1031442525657808948),(799,619042261483807790925434208406),(800,1040455773166649551),(802,130857387475110),(814,1117002666804551721),(820,1711436585125773363),(823,7708107968795214563182757754085408),(824,1148557007630516425),(829,15052980062794308763721),(834,123709487816756),(835,38388006895683748143300637),(836,139654017433791),(838,4612122917624860950560),(842,1878068121400131634),(847,38388006751547119590703133),(855,2040039),(883,86321931657268),(885,11806479192865621934111),(887,12986944724889437282336),(894,309514329740872988338835390496),(897,905311496703254663),(901,125909182521396),(902,309515538777373061912037949457),(905,6936898554770341732061924385153049),(909,1540282755446136851),(912,77380661420849021262217422),(913,9482761497898582278336),(915,1153061708313116862),(918,1040449724912705671),(921,17114800353),(924,4686036011199792324653),(934,15237582622516415488022),(936,218254266122244),(937,1860020734655873062),(938,213858904293420),(939,222652312633348),(940,224851335888900),(941,120960373170228),(942,15385147558008749203476),(943,314467903397401870129397424169),(944,3449175),(945,3547445),(946,103366375276596),(947,21762140573662811898560516),(949,3350799),(950,3547409),(951,216057927548972),(953,3252501),(955,421966752096641590490151750466759366475797),(956,37783396267791063617626129),(960,3514649),(961,3547417),(962,3219739),(963,3318043),(965,15301664809),(966,3318049),(967,9408979010907908071607),(969,3252517),(970,465557787439442404442638990741024547184644),(972,3252519),(973,30830486416546752706707495),(974,1148518520964980788),(975,216060075294796),(976,217707194990636),(977,220458121805900),(978,222105241501740),(979,224854020571180),(985,36574101625893748573020206),(986,118210654576692),(987,299601136839274751560570314774),(990,97868145918004),(991,139100905914420),(993,3547447),(1005,4612230989720118878237),(1007,3547457),(1008,3252551),(1009,124805576818740),(1010,218259904036963),(1013,3514697),(1014,9298167940976811319452),(1015,1837518131762454546),(1016,217709342736460),(1017,139104932864201),(1018,67299104185161602566683815973759426581),(1019,968361341596360756),(1020,1387212592770359316),(1021,3320778767723590647824),(1022,990876039654703156),(1023,114856402354971227422957628),(1024,1148541614736023735),(1025,1134992872366907445),(1026,125357748330537),(1030,28412966809682179250135060),(1031,3514711),(1033,762589200042650530363560067078),(1034,125357748543540),(1035,1148544913740849359),(1036,1387144423317872660),(1038,255041944922882352690147565590),(1042,115462210887732),(1043,544988887534764064),(1044,15237447501881062907935),(1047,1148557007965921332),(1048,3416421),(1050,10330505465492771381255),(1058,4686035992508094652447),(1060,140202833862860),(1061,97868213100596),(1065,11363757329598631878681),(1066,10000318516),(1069,9445872513899271258316),(1072,29319919505397767626555414),(1073,1121500773101920308),(1074,11806479192864682352657),(1077,14130777953351474946080),(1086,9445872497404247769248),(1087,113949781466451338357882935),(1089,76472675441731484377055377),(1093,11363757328498919055401),(1098,13758783636),(1114,139102314987548),(1115,103374594981762691779411975),(1127,84629271732816998652125189),(1128,980554901272057160655507292189),(1140,15369019444),(1141,15053106167432971141196),(1142,1148557007093506231),(1143,11363464595622852960301),(1144,120960708747316),(1145,1153060605781057684),(1149,4464404830053214715926),(1153,9076838540033634934916),(1154,11363757329598631878676),(1156,10330505473189151449105),(1157,4464548950739855474713),(1158,11437553349376742924335),(1199,126459139653753),(1213,9298163434072474353694),(1214,19647258425752038611853334),(1215,12618036868861838114889),(1216,1135033013870600340),(1217,968358592548855860),(1218,1720444885033271358),(1223,1396149973036736519),(1224,8117513254467359785012),(1226,28412966809682178847457288),(1228,140202162643145),(1229,3383639),(1232,14093884498192760234015),(1233,3416445),(1235,37783433323428041827393568),(1236,1108016365720461478),(1237,130857387319462),(1239,26296424243129542303227924),(1240,1139534415212519476),(1243,4612230989719984816164),(1244,68916188110876350577016884),(1245,4021822604766240948252),(1246,118210989957172),(1247,100616321007668),(1248,1540282755446104086),(1249,990902429477412998),(1250,120960373203078),(1251,16846127252),(1252,12986944728737324965905),(1253,1396149973036736534),(1254,11437373172956055117855),(1255,1153061709319864540),(1256,1148539965200285846),(1257,140202162249881),(1258,3383679),(1259,120960708714548),(1260,120960373014580),(1262,87421443301508),(1263,1646656),(1264,136900204765236),(1266,11363757328498918924313),(1268,11363568183911840456729),(1269,11437274089915827871769),(1270,12618009843414641926169),(1272,869282149525799048),(1276,37783433323410446352719904),(1277,135802303840308),(1279,33551012250551835888664620),(1282,38387896273767753061204000),(1283,1724931989905735712),(1285,17114833145),(1286,1720444884026351671),(1287,1148518521434792086),(1288,1148518522240098454),(1289,3514721),(1291,1445708813008764960),(1292,16711950460),(1299,999917328266420359),(1304,869283249036443676),(1306,135802303709236),(1310,1387138925356941332),(1311,2039991),(1312,1116976830227611700),(1313,10268876852),(1314,3320765255823988736044),(1315,17181909207),(1317,12617670708),(1319,113944468511401040792485913),(1320,38386973832963681350492182),(1324,2531449),(1325,544965795038658580),(1326,14765711508),(1329,123709488029855),(1333,10330505479785952755729),(1334,13154541620),(1335,139102315061396),(1337,14832746653),(1338,112713432350856),(1340,3416373),(1341,1031448569280774196),(1342,1031445274437066899),(1343,112713432014995),(1344,100617327526020),(1345,702645114753835061),(1346,1720444883154198590),(1347,116010759012502),(1348,9335052421375286984858),(1349,968374536339898420),(1350,17114800321),(1353,1139528916379344948),(1356,119860861976724),(1358,100616321048628),(1360,968358042658717828),(1362,2068961777548874065597864459100166),(1364,689133764974657566),(1365,689133765310586932),(1367,100615582834820),(1368,1040445326731427912),(1369,215421214167891416914290016281),(1370,120960373202996),(1371,14020097521897922011165),(1372,9408852901320436670624),(1374,112713432014996),(1375,10268876934),(1377,1711489367120257146),(1378,135254830145686),(1379,11437553318590417354790),(1382,38388006873149805678551069),(1383,720662262310830213),(1385,3468379716619109343251),(1386,14161658060),(1387,8117414157133615865989),(1388,136904097628375),(1390,4095636601008770613294),(1393,1035913684323180572),(1395,8301967165713808564359),(1397,37783433305411993916112928),(1398,37783433305410893599178784),(1399,1387141674270367780),(1400,1646785),(1404,11806488200064608370720),(1405,1396149973036736550),(1406,125908243038405),(1407,38387896215219308503482400),(1409,77077544414123640489361580),(1413,11437553318590417379366),(1414,1711437685778513980),(1416,37782916796576829731733536),(1417,4612235510912603635741),(1418,19647332235247982129446932),(1422,37783433354935644885319712),(1423,1108003719121936531),(1425,1153027619291390109),(1426,232759023736076107084845989908),(1427,1585381974309830688),(1429,945824577910268267328631742508),(1432,1540298698364862486),(1435,37782916774043986040168465),(1436,141304358969468),(1437,141303955308668),(1438,1126021967331451037),(1439,1135033015347060932),(1440,1031448573240516772),(1443,1117002666804568105),(1447,12987070831177568067609),(1448,124830114095222515898785879),(1451,10330424401798990340103),(1455,882809992851538068),(1457,139644487065687),(1458,1396146124611698710),(1460,16980353230),(1461,139102315462804),(1463,125909249327237),(1464,108312969494662),(1465,38388006873149807557795872),(1466,9408965508355497320607),(1467,10330415389651463372805),(1468,767611684168060962188527058950),(1471,1126035161940942995),(1473,100615985537171),(1475,8523260544995784310824),(1477,8080520668986331078804),(1478,87971199107093),(1480,8322490455),(1483,255035295425001063863829135382),(1484,1013428127618293917),(1485,1108009217820975254),(1488,140754200264852),(1492,38386604753960420403027993),(1493,1108003716974190633),(1494,963857191877664901),(1498,1040455223410835663),(1501,118210789040275),(1502,135254360244374),(1503,118209782145156),(1505,9408965501208202059959),(1507,106115557081245),(1508,9408965512753745240223),(1509,16711950529),(1510,9076838540034977226887),(1512,38387490413869084560539692),(1518,10330505474288394600455),(1520,2040019),(1523,905311496569036933),(1524,12987070831176427577376),(1528,13154549853),(1530,4464548962834684764191),(1534,1139541013222342862),(1537,123708883902597),(1543,1108005919286091926),(1544,126457259958313),(1545,117661166788679),(1547,93394131737687874263891990),(1549,1031448570488758405),(1550,31132533327436932286980103),(1555,1040457422434017446),(1556,15301812265),(1558,100066162040855),(1560,1135012671898640540),(1563,1040457421293019302),(1568,1153060609606557853),(1569,79169199677481),(1573,84628017354219986402648089),(1575,1842001386330562566),(1579,15436677161),(1581,139103322128532),(1582,139101174472878),(1583,26296350433634148407255060),(1584,1720444885033402430),(1586,544971293200875552),(1588,767600205018338591858888204310),(1589,13422764073),(1592,14093884498192089202719),(1595,84122639941766),(1596,10330505459994743455761),(1598,11437373174605322559519),(1599,11437801028665221750815),(1600,1026930676404789272),(1603,1026930678418055222),(1606,1026930676136460420),(1609,11363757328497979400217),(1610,1135032463845720185),(1611,3320765255821304053764),(1613,4612230989720119058468),(1615,1148524020133937302),(1617,3006759),(1618,3568500362472524113080327141714204949563457540),(1620,1787959290313760772),(1623,7932901679850289528979),(1625,38388006895683750760792096),(1626,4464548950739721256985),(1627,1396149973036507155),(1631,1720444885033271343),(1638,1004420928229703839),(1639,6287858957366981611589452087672854),(1640,14094708658021262041135),(1646,11437260579116744433689),(1648,38083524784860919274766366),(1651,1711436584052031547),(1652,1040453574142976132),(1656,127008492937417),(1658,628949711434202874278854492320),(1659,11806479192864413949969),(1663,544953148775776276),(1665,8449613206687204286623),(1667,1720444882952659003),(1669,1148557008704381135),(1672,120960709066900),(1674,115465402853049207104331808),(1675,11806488233050628382752),(1677,127008023060630),(1682,7932955736241568268447),(1683,15436677241),(1684,14093884496543492988990),(1685,125907571605652),(1686,11437229051169768464409),(1687,9298167939327006572692),(1693,38387896201692564689485856),(1695,968389382095954055),(1696,936861435925414024),(1697,12987070831177568362525),(1699,38388006895682650913603616),(1702,1153027619290603581),(1704,1026936177184374916),(1706,125909182554260),(1708,38388006895682649101434911),(1709,1783495277937418316),(1710,14429167637),(1711,8228216240753963761694),(1712,12987070831176427241489),(1715,981902929958609095),(1716,38385793119740276307787798),(1717,309514328670826706480123846678),(1720,37782658519626953905217568),(1721,9076766473647598149791),(1723,1013410532143865992),(1725,15301525545),(1726,314474552489409746191140593681),(1729,1720444885033402462),(1730,66498484090639526938181777),(1732,53198639737299335484866695),(1738,8486204919017993150497),(1739,11437445232199360462895),(1740,127008022913159),(1741,51509674068472335329081600336944316420),(1745,1040457422635384996),(1746,1026930676673224732),(1747,140202431144134),(1748,1026930679089143872),(1749,14020088513050138124341),(1751,981886983952621719),(1754,38388006882169101574660118),(1755,12986944728737324933137),(1756,12986944719391476154397),(1757,87971198992517),(1758,110511657263237),(1761,11843381705806361255968),(1762,87971199107219),(1766,38388006895679900456771609),(1767,15436029993),(1768,9335083945472898498761),(1769,139103322013844),(1771,609136020865038158979241525385),(1772,5829873742162616893465),(1773,9408979014206107541697),(1775,4686035998005518393373),(1780,74357424376962982666748038),(1782,87421443252359),(1783,66796730625444760787353622),(1784,87971199090823),(1786,309514329740872988338164072470),(1787,8449347462419258081413),(1792,129757876101284),(1793,824246153117843588),(1798,140204712665245),(1799,1842020078028251140),(1803,118209782268051),(1809,10537312390),(1811,4612122917624860639254),(1812,572025880273862718),(1813,12617964804669589348377),(1814,4686017978110256078873),(1818,544969643463712790),(1819,9224480049372071608498),(1820,14765670533),(1823,1819515276245696551),(1824,10330613566177009647636),(1827,8080394567646874599564),(1830,120959769223301),(1831,1148544913740783817),(1832,10330613570575056158737),(1834,2302073),(1836,980554901272057150759902642205),(1839,1031445275376517253),(1842,125908175888532),(1844,1139548160517439645),(1847,1108003719927685270),(1848,11437553313092724842521),(1849,139102650605716),(1850,14094540948),(1851,96718751479049958212427805),(1853,1040449724913066167),(1855,14093884498192558989367),(1857,135254830145734),(1858,1108007568553951367),(1860,4612235510914549817373),(1861,74357461301979076927676551),(1863,139104932864148),(1865,1387141674270367764),(1866,940927525594490895379229745202),(1869,6936816843472422781061918690951172),(1870,139102650998985),(1871,139102315061401),(1872,139102650605721),(1873,113945944534679554819080245),(1874,123709890969806),(1877,628949711434207393823413764256),(1878,125908511432725),(1880,860288146155643045),(1881,544953148775776264),(1882,11806488200064943775769),(1883,1148541613997547677),(1884,125908846977172),(1885,1035953269224972318),(1888,16913375373),(1890,1040449724912951432),(1891,8302025738900263403679),(1892,11806488200064943972400),(1894,139104932602039),(1897,10367642179909597126688),(1898,9445746397715199697049),(1900,8302034746649542385821),(1901,11437553318590417379350),(1902,93696436884977388666396697),(1903,138554371571901),(1907,1040445877025054856),(1912,1144031963700273247),(1914,125908847091913),(1917,122060220588185),(1918,13909417057452846129197),(1919,38388006850631809420746777),(1923,7932955736241568268438),(1924,1148524020133838998),(1928,1148541614467727495),(1929,108312164221061),(1930,314473646274561299195126587417),(1936,87971467567240),(1937,96718677692073663508422681),(1938,103374594981762691779313686),(1939,14093884498192760496175),(1940,38388006895679900658098201),(1941,1040435979809603750),(1950,123709689569481),(1951,15436030025),(1953,1040455223410417811),(1954,114860939934234693262360653),(1955,12617996332615759814681),(1956,1139532205316579349),(1960,12986944728737324982289),(1963,421966752096624259329823143097241952206852),(1964,15385147558008279416877),(1968,106115557081140),(1969,1026938376207409238),(1971,12987503193234671394841),(1973,15302459513),(1975,9445881510652762874046),(1977,14020088505352482988085),(1982,16980582625),(1985,2068961776641626276041733942878212),(1988,123708816654469),(1989,1040449725516685447),(1990,2039910),(1992,127008962281581),(1995,14093884498193632993367),(1996,16710934569),(2002,103366625956788304536084501),(2010,138003474841748),(2016,106390158035981836829073433),(2021,139103322169492),(2026,11363649242107861958661),(2030,15237433991081509568534),(2032,1540278906014343187),(2033,1396149423549374502),(2039,1396163716931960851),(2041,1013416029299310728),(2049,38386900045993434027507756),(2056,126452360929359),(2058,30829305680793252013326340),(2059,1035953270835585078),(2062,9445800424966601416864),(2065,9076838540038265684103),(2066,1783478785128718412),(2067,1648378493358686257),(2071,120959769190533),(2074,11437373172956055117849),(2075,12618144951404268347417),(2077,963883583378350217),(2090,103367843486942513972305945),(2091,1711437685778645084),(2093,103374594950219900188172295),(2097,118207768846472),(2105,139103322169477),(2110,124826276812127629019258942),(2113,11806353092076257017881),(2114,968378385771577497),(2117,2089209),(2118,1711437685778645052),(2122,106113409425558),(2125,38388006882169101775986713),(2127,51509674068472335439780080278497861653),(2130,1387177408666705956),(2131,14093884496543895789647),(2132,4021840609816753848364),(2133,8302034753246343667857),(2136,30829748429675369062522886),(2137,1819524072808636460),(2148,10330568516986596392967),(2155,14020088513049668321325),(2158,6752310062980900307046),(2159,14020088513049668362285),(2172,9408695262138332397718),(2174,1783461190794838047),(2181,807160482324201356930176049158),(2182,855784545655709831),(2186,88521356869660),(2187,141304358510688),(2188,13909236889828251312135),(2205,10330568523584068886553),(2206,725165861937610782),(2215,11363649248705133297709),(2220,93702598165064096694992915),(2229,1013410532143866004),(2230,9372054001961546399910),(2235,1148557009912299708),(2242,7121298999746992775313),(2243,138554371514557),(2245,9298190461722317791396),(2250,9408965512752537133215),(2253,16711950462),(2254,16711139424),(2258,8486466154740724072582),(2263,135805055565988),(2268,10330568530181138620436),(2271,31133160660864922755940356),(2279,125909249589285),(2293,1026904286044692504),(2295,1040457420286337199),(2296,1071983718800367782),(2302,38386863053417298511839264),(2315,1148544913941913775),(2320,15435636777),(2323,10330469431197724491796),(2334,124807321936022),(2337,1026906485068455964),(2338,15436906617),(2345,106389051217816168939388937),(2356,16979828883),(2357,8523301086194899755143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730340 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14745de8e6f08f5 0x168c4e1434f8d7e 0x2642aa84a1157a 0x16441c443539332) (w 0xd664cc814d1b4e 0xd9603f80730019 0x19121a7c139069d 0x2a721b5c47103e2)) (q (w 0x914784437f83a2 0x8c45b74389826a 0x1004289439b8c32 0x14c456183428753) (w 0x25e28e8096875f 0x974157832b0541 0x92c05d81a3038e 0x7e4543425d83f2))) (q (q (w 0x1ed2150c1390902 0x27540c7432b88aa 0x213c42687c31346 0x36ec185418f90b2) (w 0xf0612689e08617 0x3fe07f81d10691 0x160c2bd866517a1 0xfb63528254878f)) (q (w 0xa721f8c51d1bd1 0x9341a2429d83f2 0x92a1fbc8150652 0x10161ad83611d62) (w 0x283c19682450019 0x9344df44099422 0x10ce1968c9e881b 0x340d1807b0639)))) (q (q (q (w 0x1a9c354832d1606 0xc76173838903f2 0x6600d80191479 0x150a00dc38b09c9) (w 0x26a21c4c545099a 0xc7417381f90d02 0x4ac219431d8d6a 0x10d60fc8c368867)) (q (w 0x2ea035c06b1b11 0xdc41234405880a 0x19e4630443786ba 0xfb429743df87be) (w 0x16cc17243ed8896 0x3d840ea81048877 0x10041a64105876a 0x177c5fe89ce869b))) (q (q (w 0x3ee6ed80fb16d2 0x1b6c4768b6900d1 0xcba1dac0fb0a3a 0x273c38484b9075a) (w 0xcbe36d882f10b6 0x2462063c0c70a59 0x68c15743ad8472 0x1c9c21f86e30d02)) (q (w 0x88c5a0443f8e4a 0x1b8c2508681055e 0x18643928f6f0e4e 0xc3418f84a08887) (w 0x100411584331572 0x8cc250430d9002 0x2a0c44a4233885e 0xcb45e48bc30296))))) (q (q (q (q (w 0xb9c13f835b0d46 0x8cc18686b503f2 0x43444a414b8802 0xc241884233865a) (w 0x32036c22b00da 0xcb4029c05300f6 0x4ac077841884ff 0xc360e8834481df)) (q (w 0x51e12281471515 0x962188c0511d65 0x20e218fc3d9022a 0x442217c2430f26) (w 0x79c18f443382f2 0x10be21784f8863f 0x5dc36a832106dd 0xc0c3d687850ede))) (q (q (w 0xc8610e8ace82ef 0xdbe00d90a902fd 0x42a43c9824304f1 0x1d8c15d86eb21fa) (w 0x21643ef884f1346 0x10bc85242438d86 0x394121828f0daa 0x1eb41818d6106de)) (q (w 0x32d421182d3062a 0x80415d88571426 0x1f7c42789a30ec6 0x90e1c986c310b2) (w 0x1f7c15d85f71eb1 0x213c4d188590ec6 0x266c3e187770f2a 0x326c00b831b109a)))) (q (q (q (w 0x1b0c42c87630772 0x21c10f863484f3 0xd5c1b88248843f 0x10be0e5918486af) (w 0x7e409c829d0809 0x128222cc61906ea 0x21c6d380d314ea 0x4a402940d388da)) (q (w 0xeac3b8412982de 0x21643e180e90356 0x8fc00180170d86 0xfec38d90148007) (w 0x27342da812f07d2 0x45643a840e99336 0x3747c1412f8f32 0x10c02584048757))) (q (q (w 0x1ad430c8c370302 0x73c17b404383f2 0x1a040ec84150142 0x28610d8d848097) (w 0x339a0e7c01d114d 0x73c49441d98716 0xbf41cb841e839f 0x1f0c1c9859a85ef)) (q (w 0xe5e1eb83d10ec6 0x112211ec2fb0479 0x12dc0be42fb8726 0x5f64eb8a430e02) (w 0x349a0d5c1ab1935 0x10cc72041038206 0xfa6100831b1b2e 0x1056455831f11c1)))))) (q (q (q (q (q (w 0x19c20d5c1ab0771 0x36467f44338a3a 0x2b14390810f0c22 0x2f425084470d6e) (w 0x1cc24644499332 0x29cc3f684d5001a 0x14744de852f14da 0x2382230c4a1088e)) (q (w 0x246c224831f0bd2 0x1b0c42c87df0402 0x236c1a988c08893 0x112448a831f09ba) (w 0x21643ef87631156 0x1b0421987490d86 0x1d2405e8461125a 0x40c69389990866))) (q (q (w 0x418c26a41038d82 0x4e404386330aa6 0x29cc463431f8a3a 0x49140548ef506a7) (w 0xc7c455844992e6 0x1d2405e84610d6e 0x349c21989990d82 0xa0a05ec9570206)) (q (w 0x284c1cc8d430b02 0xe0c1f4410390ae 0xa0e10088cf1d26 0xc365df83250619) (w 0xc9408286070751 0xea611084b4863f 0xc7a1f4c2311bed 0x2bc405e431f8d6e)))) (q (q (q (w 0x40a230cd2700aa 0x2a24292410383f6 0x1b6c5b48e3701aa 0x43c4e844718c32) (w 0x147442c87c31396 0x1d2422186c3079e 0x3dac30c881708e2 0x147435b86c11236)) (q (w 0x31a221c46119e2 0xf8c31540c78e62 0x38da1f1c60f1a22 0xf8c370857301aa) (w 0xf8e30c851d0d6e 0x25cc1f1885306a5 0x205c48d8443018e 0xe6c22788ab0c32))) (q (q (w 0x29642308cf11ed6 0x1284004800c86a7 0x2ed47b582e90736 0x147429c83531e22) (w 0x2a02174c46119e2 0x2efc2ab90f908ee 0x18fa1a9c1f90d6e 0x190c006871f065a)) (q (w 0x18645df835306ea 0xba40fc8f6b0736 0x1184678851d0d6e 0x235c255894085d3) (w 0x40c45e43539222 0x7c423b852287c7 0x26440e183430c6e 0xc14051850714e6))))) (q (q (q (q (w 0x3d8421c44438a3a 0x101c0e582150096 0x34085830c880f 0x7e40a38e171516) (w 0x10e60f89022861b 0x1b8471b8329001a 0x186440b862b0c1e 0xba47b5839b049a)) (q (w 0x147435b846119e2 0x135453f8d6685d3 0x5364cc814d06b2 0x2d92152c39f0549) (w 0x149c69743599952 0xd140e88bbe88c3 0x51c19288550832 0x3a141278baa88e3))) (q (q (w 0x93e174851d0d6e 0x31aa17dc39705f5 0x93e174824f19e2 0xba4635843312e5) (w 0xba663582e8872f 0x22ac219c0a9118d 0x1adc174854d029a 0xe5c1278efb0a3a)) (q (w 0x186c230424f92ae 0x53442a89d90652 0x3a142a684d50c7a 0x147435b8cf1137a) (w 0x93c1cb86e905d2 0x93c02a82e8849f 0x1a607d8068849f 0x168429784511ed5)))) (q (q (q (w 0x22bc07e80a085d3 0xe0440188930aea 0x284c2118f510bf6 0x1b0c42c88570fbe) (w 0x25ec49883d903de 0x1c3c48d82e912b6 0x12842ea85ab0a3a 0x11fc12785e50bbe)) (q (w 0x168439880688143 0x5ba034c51d0db6 0x89c1cbd06318ee 0x284c7a888930102) (w 0x22bc04b86c310ae 0x284034895b12f6 0x12842ea85ab0e1e 0x1a612785e50bbe))) (q (q (w 0x21643e189eb11c1 0x93c2f4892d0d86 0x1a6034891b0143 0x31c07d861b065d) (w 0x147435b85a10e62 0x177c250806912e6 0xd6a034c24f0bca 0x1cc41da40c783f2)) (q (w 0x4e4063834e81f7 0x2efc1198f06818f 0x14c471c8d991c46 0x1e3c06380bd03f2) (w 0x175428e85a101f6 0x93c2f285df0942 0x183c68840fb88fe 0x1a407d8972844f))))))) (q (q (q (q (q (q (w 0x3ee1138f6a80d3 0x45472a815701b2 0x17942ef84a10b42 0x1e44708227849e) (w 0x93c23f85e90baa 0x275c48d88ab125a 0x177c25084bd0b42 0x1a44b9824f0bca)) (q (w 0x1e418f847080f3 0x6aa034c6b700d2 0x40c3e187630912 0x246c4ab86c310b2) (w 0x93c2ea85e900d2 0x1e648d80a1125a 0x28684a80c11541 0x76c14b8081072d))) (q (q (w 0x3040f688268183 0x1a412785e90b56 0x175404b80a112ae 0x22ac12785e50bbe) (w 0xc4405f40a180f2 0x4540e5808f0442 0x17fc470888f09de 0x7a4470408f9b6e)) (q (w 0x177c25085e9011e 0x215c50980790bca 0x93c2d5891b0d86 0x1d8c4f288c70142) (w 0x246c18d86c310b2 0x17544ab80690142 0x385c16c4079849e 0x2f409c81f90676)))) (q (q (q (w 0x93c2ea851d1156 0x100406388aa811f 0x28603c847f011e 0x183c31582231605) (w 0x2fe7b592170c32 0x17942ef851d017a 0x93c2ea807908fe 0x29cc71180fa8183)) (q (w 0x11fc2f285df118e 0x2a4060834d049e 0x255c050807900d2 0x39d203cc24f0baa) (w 0x24b2050c51d1486 0x21643ef80c1882a 0x2f4186891b0d86 0x1e405085e90baa))) (q (q (w 0x93c2f285df0942 0x128405088aa818f 0x1e412785e50bbe 0x349c22188c681f7) (w 0x17942d588270b02 0x1e4034847f049e 0x238407d81e9018e 0x17544ab824f0bd2)) (q (w 0x2282034c65f049e 0x250203cc8af1d3a 0x177c250851d05d2 0x34c034824f0bca) (w 0x17942ef84a100f2 0x326a03cc069049e 0x246c3078619239e 0x1794491808f1ed6))))) (q (q (q (q (w 0x2f403c80690bbe 0x22aa03cc24f0baa 0x175405e807901a6 0x1a40034079849e) (w 0x1a449e407980f2 0x23c0268c28811f 0x119a03cc0791156 0x141c42a84d50fda)) (q (w 0x111c73a8a6d0a5e 0x228405ec9bd1d3a 0x147435b80790142 0x17942ef84a10baa) (w 0xd4a03cc069049e 0x349c05f8911044e 0x17a42ef85e50a3a 0x1a4127870f1abe))) (q (q (w 0x2fe03c80691246 0x12c429889c3082d 0x1244245804900fe 0x111c28e846d1a36) (w 0x2fc74e84490093 0x93c2f285df0942 0x95203fc07902a2 0x30a4224861903ba)) (q (w 0x12842238e9d00f2 0x23c12785e50bbe 0x1fe034800700fe 0x2af44e1850908cd) (w 0x21ec22385a3029a 0x7fc0f48d5f1166 0x17a435b870f03ea 0x23e2f285df0942)))) (q (q (q (w 0x349c7b5824d1b45 0x23c03f85e50bbe 0x31ac127806900f2 0x1e4047807f017a) (w 0x12842ea851d0d6e 0x1a412785e50bbe 0x1a612785d512ae 0x1a9c2ab84e70c95)) (q (w 0x4e40fc82b7150e 0x58a03cc4730d76 0x72203fcd1704de 0x1d8c0bc408f85be) (w 0xdec4b840bd8fbe 0x31e1c885d0817f 0x3bd4250861b0195 0x4341f88e6f1d3a))) (q (q (w 0x32e28e84171506 0x34e18d81150851 0x255207dc5e71a05 0x306c124410d834a) (w 0x45b400691ef0462 0x7e435f861906ea 0x58e3c58968829b 0x14bc71c8e7b0195)) (q (w 0x32e35f851d14ba 0x5360a681f91c2d 0xdd47118e5f0019 0xe6c00641798c32) (w 0x69628e86bb1d16 0x6ae2788a07214d 0x7260688ca902b5 0x2b5c04580770319)))))) (q (q (q (q (q (w 0x1aec745408b8416 0x17342e981bc831b 0x8c403b8276837b 0x385c0fc8dd680ef) (w 0xe2c1ce87a083bb 0x17ec337860083db 0x1e0c4d187dd1056 0x17f2111c77d0f02)) (q (w 0x35cc0c1422789e6 0x147435f8b831a7e 0x8ce60784a08307 0x14741dd813f03b9) (w 0x181424a413f8d7e 0x3c6078805283bb 0x93e09989f10be6 0x14a12ac3f90879))) (q (q (w 0x3b60b6816901da 0x338213bc0d90eb9 0x68c12a429783b2 0x258212acb230416) (w 0x2dc00642e98c9e 0xc463578c56861b 0x6f218fc6af02c5 0x39ba197c5d31d4a)) (q (w 0x39da19dc00d026e 0x1544ab434d8722 0x35646a68cb2869f 0xdf21a9c1e90b76) (w 0x1a0c138437581aa 0x7e48b686430552 0x2f1a138c6190d7a 0x89421f87270d02)))) (q (q (q (w 0x4092154c6b50e6e 0x10ba1bec5f70b1a 0x12e200804b178e 0xcb41cbc36504b9) (w 0x313c59243b585ce 0xfc61d9845b0932 0x2ba1fcc25702ad 0x409424c80d1189e)) (q (w 0x1174100868d0b62 0x100679e8eb6815f 0x105e30c81f90c85 0x1d5c3e0880f05c9) (w 0x1ebc2c987a51b36 0x39406e817110be 0xfac2d986d10636 0x435a0b8cdcd07ca))) (q (q (w 0x3e5c2d78bd1073a 0x27a44bf42e58da2 0x1df43bd8a791336 0x2f4859907c8853) (w 0x344468882b1042 0x16cc214815d0a92 0x44c08d80e30402 0x95c5bb40bd903a)) (q (w 0xfc47078c4f00ba 0x6ac1d9857d0932 0x80436885b31a8e 0x8041fc405d8726) (w 0x1b9416483ca84af 0xb2659e8e471716 0x268c06e859302ed 0x1eec4d782d514f2))))) (q (q (q (q (w 0x3b741ed8d690af2 0x1b441c9831b023a 0x2c344dd86f082ef 0x71c5e342d58da2) (w 0x3c8212acb2304aa 0x71c62e43cb843a 0x5921fcc43d0882 0x19b4049442980a6)) (q (w 0x3ed40e040938cd6 0x9e0da839b004e 0x36bc178849f0751 0x2340b28377055e) (w 0x87404081cb085e 0x5960438f20811b 0x7060fd8a170699 0x13d407386d7192d))) (q (q (w 0x7040638d3b1b86 0x16cc0fd8391069a 0x2944092811f07b6 0x1d5c71f871881cf) (w 0x37c01d86d913aa 0x34ec3eb8241047e 0x19c06391fd0136 0xc6c0fd8391069a)) (q (w 0x9fc202403b87b6 0x19e35e81f906c2 0xa1204dc5a51105 0x19fc8f840df9bda) (w 0x45ac078830a823f 0x7840df423f8426 0x9060fb869e83c3 0x19ca13fc22b0749)))) (q (q (q (w 0xbc615186290346 0x1e0c4558c4b1235 0xdde2d985ff1056 0x22ac48d8ba911c1) (w 0x2fc4a588c712ea 0x10f608e881c8753 0x3e3422e880d11c1 0x2f47c6443f81c6)) (q (w 0x231c34389748883 0xddc10a84fe8887 0x252c46381db0752 0x25d44b88ecd017e) (w 0x24f422088aa842b 0x231c10a8975125a 0x255c4b880bf1296 0x16cc2218972842b))) (q (q (w 0xdde4ba80bf1296 0x8560ed821512ae 0x1bc49680e70469 0x252c4ab88c701cf) (w 0xea64b880bf042a 0x13fc0e08a3f1221 0xe41d488d7041e 0x231c03785b3125a)) (q (w 0x8544a5897112ae 0xfe201cc975017e 0x246c21f83ff0cae 0x2f4496873b014a) (w 0x25a44558c1301c6 0x2fc4a585b30d5e 0x7d445540bd92e2 0x231c01c80bd0383)))))))) (q (q (q (q (q (q (q (w 0xddc4ab8975127a 0xe64ab88c70382 0x2fc4a580e712e1 0x255c49e88c712ea) (w 0x2fc4a540398072 0x37e04080de817b 0xe64b8908b0071 0x8dc06c8d2b12c1)) (q (w 0xe441ca80c70076 0x2d8c0b089751236 0xee05e803908fe 0xec063c1fb02c1) (w 0x25ca01dc03908fe 0xec4b880e79416 0x1acc59c86c48077 0xee1fa803a8383))) (q (q (w 0x16041cf85cf12e9 0x83c8458970841f 0x31c01d803913be 0x231c1fa803908fe) (w 0x2f2c496403992ae 0x31e01c89710077 0x1be496806f1155 0x252c49e843d1235)) (q (w 0x25c435780bf12d2 0x83e4b88a3f018e 0x85611480810615 0x25c2114c3191629) (w 0x28644b843118622 0x9040f082ac86ef 0x25c42fa8391233a 0x83c4a588ab06ee)))) (q (q (q (w 0xe5601c80c7017e 0x1041e7822906c1 0x36455f81f700be 0x4c41e4916b111e) (w 0x46740f088e11aee 0x246c35983910bea 0x252c4558377072a 0x25c405f80c7041e)) (q (w 0x1fcc4b940418072 0x31e020803912e2 0x22aa0fbc9df0081 0x223c0ed81f301be) (w 0x714120869f11c2 0x252c48d873312ea 0x7dc0638039017e 0x37e4b88a3f12e2))) (q (q (w 0x1abc0b1825b0d95 0x1ba4020803912e2 0xe646380df018e 0x76c27f811710c1) (w 0x95443e84d711c2 0x16cc32b873b077e 0x310470686df12ea 0x11fc22e85a50e76)) (q (w 0x255c496806f12e6 0xe4357896902c2 0x10605f89711296 0x125429786a5167d) (w 0x39341f640c78896 0x2c9406c8ba081bf 0x45dc24783810b56 0xcfc08e89751676))))) (q (q (q (q (w 0x8044b986af12d2 0xe44b985a5046a 0x2fc4a5804112ae 0x37c3c5404192e2) (w 0x22ac5f08e9e82c7 0x25c401c89730082 0x7c017404186ee 0x7e083823108aa)) (q (w 0x2e0c006824505dd 0x22c1dd80cc838b 0x59c8df40cd8396 0xc6c08e905502b2) (w 0x7120fbc5b305fe 0x3340e2408b8116 0x1cd412a40cd9706 0x46942358a72841f))) (q (q (w 0x3d41b280c70922 0x1022063c6af0896 0x1d9c0ad40f59c06 0x14408789948453) (w 0x1154315802f247a 0x83c4ba402f8462 0x83e2da85b311c2 0x116c4308c4f0cf5)) (q (w 0xc6c08e80a5183a 0x27c540835c814b 0x10bc03b8bc703aa 0xb9433a83cf12c2) (w 0x21cc4708d83130a 0x8840e5808b1346 0x13bc27f880b101e 0x15d434688610a8e)))) (q (q (q (w 0x3c0e240778afa 0x1dc08b8e0f11c2 0x246c36881ab0932 0x15f449e868d014a) (w 0xe2c1ce808e80ef 0x2bac57f8a05022e 0x25d436880770476 0x29448d86b3151a)) (q (w 0x24f435789690d1a 0x1fe203bc92d041e 0xf3c408842f0ec6 0x25d46e6817120aa) (w 0x95406687351236 0x7a40ff88e1111e 0x1abc4b4892d00ee 0x2bc14087a080ef))) (q (q (w 0xef407280dd0ea2 0x47462f8c1d06aa 0x22e10083930636 0x25841118575003d) (w 0x25a4374864f02b6 0x258200fc2010d5e 0x13d41f48b110cc6 0x184057888f0afa)) (q (w 0x37400f805100ae 0xe4c357896904ae 0x1a2c038401f8402 0x2dd457688210cea) (w 0x1a8c2be84f517d2 0x283c50880af04be 0x7c08781130236 0x22c48d8b8301ea)))))) (q (q (q (q (q (w 0xe4c2d585b511c2 0x804346805d12ea 0xe40208c1300ee 0x252c4b886af12d2) (w 0xba200fc93d017e 0x104c2048107005e 0xfc4087811711c2 0x1bf4052857d1236)) (q (w 0x1a3402e8975003e 0x24f403b83930402 0x10437480391826 0x252c4b886af12d2) (w 0x8a200fc957017e 0x46fc2be870d0446 0x804713839308c6 0x19f403887ae805f))) (q (q (w 0x1d4441e914f04d2 0xc6c812879f148a 0x1f0c0f2405d8c2a 0x305c7b9914f10d2) (w 0x18618d857d0cc6 0x126402e81930eb1 0x1284262802f00c2 0x3741eb8099157a)) (q (w 0xef447080d901ca 0x317c55989751c4e 0x80419f811d01a6 0x58448d89610726) (w 0x7c23f8a3f018e 0x2fc4b4894b12ae 0x1ba401c89710d5e 0x422c4ba401f8082)))) (q (q (q (w 0x25c405f894b0b66 0x260413b8822805f 0x37c2ba85a30bf6 0x804017878b0dd2) (w 0xc4423f81610726 0x1abc00f896912ae 0x7e020803912e2 0x106c36687230d95)) (q (w 0x1ba44b8801f00de 0x7f40bb401f8082 0x3bfc84d85b90b7a 0x466c017c11d0726) (w 0xec13388ab0322 0x7c05f894b046a 0x315c02089710072 0x25d201dc9710d5e))) (q (q (w 0x1ccc48d88ab005e 0x5840c88a3f04ce 0x252c01d816308fe 0x2fc00f859912d2) (w 0x10401c89710d5e 0x1d343898fdc803f 0x204a017c5b31336 0x48448f4039830e)) (q (w 0x3cfc00f403b91ca 0x25cc28e88b48083 0x23cc4a7405d81b2 0x18606c89250c5a) (w 0x2daa02ec0e300b9 0x229c45786190c82 0x18428e805d1152 0x21643b1833701b2))))) (q (q (q (q (w 0x17600f831b0d86 0x6cc0d782210125 0x18a437b86ab01aa 0x397c02086bb0c32) (w 0xd2c46383bf0b4a 0x1b043a0874701b2 0x186071851d003e 0x1c607d80950349)) (q (w 0x7c23f80611ed5 0x8dc18d83371156 0x1b0c42c876315de 0x7c40534061803e) (w 0x2364006869b0416 0xe6c30c926914de 0x25240cc862d0afe 0x184451894512a2))) (q (q (w 0x11fc36087470e82 0x21643b1833701b2 0x18600f831b0d86 0x147402086190c81) (w 0x231c234860f1296 0x36442789a30ffe 0x22ac429831b066e 0x21643b18aef046e)) (q (w 0x18402e801f0d86 0x10600f847f1ed6 0x2cc428a808912e5 0xb5c80a803d2232) (w 0x13c08e903506a2 0x1f0c427861d0082 0x2bbc00b884d1336 0x21643b1833701ba)))) (q (q (q (w 0x3dac00f831b0d86 0xf6455801f08fe 0x33a2020c1f50a9d 0xe6c30c862b01f6) (w 0x8dc69388e11296 0x1d8c18d847f0672 0x7c2bf86c310b2 0x344488a807080bb)) (q (w 0x252c7a488e1118e 0x17407180d912d2 0x17600f857f0702 0x654062406192e6) (w 0x1c600f86c3109a 0x12ec33983cf2039 0xdd4314862b15f6 0x4454858851d0d76))) (q (q (w 0x231c4a5892d0c32 0xce411b8d2711c2 0xc6c1a5847f17ba 0x1c42bf87830f86) (w 0x3bf442c876310a6 0x1b0c42686d10432 0x16dc2e54077803e 0x6bc34a85750aba)) (q (w 0x1aec1ba87e51086 0x1e8415387a70a3a 0x231c4a58619222a 0x36406e8d2711c2) (w 0xe2c3a0821900ee 0x1744298efd0da2 0x25d42bf807100c2 0xc6c1a5847f0d82))))))) (q (q (q (q (q (q (w 0x275442c8763109e 0x1b0c42b8a13109a 0x11fc7b58381003e 0xd6202ec957003e) (w 0x172030c7a12162 0xf4455801f0cb2 0x108c1ed8974807b 0x7c36188590fbe)) (q (w 0x2be4668818880bb 0x1f0c3ef83db1616 0x1b0c42689d510b2 0xe0c4ba8201003e) (w 0x255c100805d071e 0x7c329803d1156 0x17635e8416807b 0x24b4038c14d04e1))) (q (q (w 0x11fc6938f6b1236 0x22600f803d00ef 0x3494294832d02f1 0x25cc47088c71296) (w 0x45b45a882f309c6 0x10d415a85e30066 0x1af40fc8619082e 0x8046938f6b1236)) (q (w 0x213c42689a30112 0x7c01e847f0d86 0xce455895712ea 0xca01ec65f003d) (w 0x2712019c01f0cbe 0xafc17381410d52 0x8042c982968113 0xfec41a8b310bee)))) (q (q (q (w 0xb5c80a80e90532 0x40d41a880e501ba 0x7c18d80c5023a 0x15d4281408b9336) (w 0xeca044c04b0112 0x65c06e811b06fa 0xb4c03a860904ca 0xe4c79182bb0486)) (q (w 0x2384044892d0856 0x1c3c5f486ef0162 0x21643b187830fbe 0x21344cd884f1346) (w 0x252c36188571426 0x2a4463803300d2 0x1d648d801f12e6 0x24b4470804b111d))) (q (q (w 0x1d410081e903fe 0x268c463808b1236 0x2a43e187830ec6 0x25cc42c884f109a) (w 0x25a44a5804f0d86 0x7c01980690e1e 0x12e0a2896c8067 0xca022c0451195)) (q (w 0x7c329801f0cbe 0x136a019c8ab12ae 0x4fc12440759f12 0xd72044c1f90396) (w 0x1cdc0a5408b83aa 0x2c0c0d6829a8127 0x40ec00581cd0a3e 0x10d40c092170cfe))))) (q (q (q (q (w 0x1ad430c839b082e 0x19a419b400b83f2 0x2cc11c891a812b 0x29615c801e813f) (w 0x3b6c060810f1735 0x1f7c4b486bb0066 0x1b0c42c892d0f86 0x29e00f806912ea)) (q (w 0xb62057ca6311c1 0x246c28e907324d2 0x2944638969014e 0xcc4b9809f125a) (w 0x223c11b8088813f 0x214c4848c931236 0x21643b1878308fe 0x32044c01f0d86))) (q (q (w 0x74c28a817b031a 0x2bec0878695079e 0x3c3098fd50c2e 0x1843d390b10bae) (w 0x39c45ee821911c2 0x213442789690636 0x21643b187830f86 0x7c03489750d86)) (q (w 0x14742cc82dc80c3 0x231c48d81f91c2e 0x6c03040a78112 0x89436888590ec6) (w 0x29c77e8089118e 0x1a44ba86c312d2 0x1d46744061803e 0x14742cc8b99176a)))) (q (q (q (w 0x23842eb806101b2 0x231c11280a71ce2 0x1f0c4b4847f0112 0x1a44ba86c310b2) (w 0x2bc48d4061803e 0x24b41c984d91d6a 0x1f7c019809f00c2 0x1a44ba86c310b2)) (q (w 0x1da01ec03d003e 0x25a4062891b0126 0x121a030c41b003e 0x1e34254820509ee) (w 0x25d426f83e52006 0x16ac0dd85930552 0x151c5988057106a 0xf3c16b8299202a))) (q (q (w 0xc6c08e903516ca 0x13c4b989690bea 0x21643b187830f86 0x21344cd884f1346) (w 0x7c36188570fd6 0x231c06e80e50836 0x2582030c06101c6 0x246c04980710cb2)) (q (w 0x7c4b4847f00c2 0x1d67008f6a80c3 0x5fc19e8661046e 0x21643b1896908fe) (w 0x25cc1c986c3109e 0x1d203bc01f009e 0x30411b820d059a 0x1f7c4b4847f1936)))))) (q (q (q (q (q (w 0x13c4b986c310b2 0x36405288c70b32 0x7c030892d00ee 0x1d6019803d1296) (w 0x3cc21a81b108f1 0x164c44789610632 0x1fd4859827d0cca 0x1d0c47083cf095a)) (q (w 0x38b4751807d211a 0x17d4360870f0da2 0x21643b187df12d2 0x21344cd884f1346) (w 0x13c4b983930d86 0x24b405288c70b32 0x3292044c01f1296 0xc40fe88650786))) (q (q (w 0x18640058181111e 0x1d8c3c187df12c2 0x25cc1c986c310b2 0x7e400f894b009e) (w 0x246c04489750cb2 0x1dc07280dd00ea 0x25a423f8061125a 0x7c01e894b0066)) (q (w 0x7c329801f0cbe 0x1a4490400b9156 0x1a44a440319226 0x3d0c0d2403392de) (w 0x7e45a8403d8bae 0x1d627e850e80c3 0x1de41f8d5b0a1d 0x237a044c6592151)))) (q (q (q (w 0x2452049c8db00c2 0x1b0c42789a3056a 0x1a4473409f803e 0x1a449240a791b2) (w 0x1a44ae40af9266 0x494c0ad40b1928a 0x45c4f685b503d2 0x33606888d0818f)) (q (w 0x442068c31b213d 0x247a069c31b1b2e 0x2e404a4047808e 0x23bc7644095873a) (w 0x1d424340b9871e 0x1a545bc853d0a76 0x1f9400080190026 0x296c00d87a11eae))) (q (q (w 0x1fac4ea884f0636 0x1e5c8ac883d10ae 0x213410c8763062a 0x1b0c42c87c30da2) (w 0x4344624001803e 0x385c1cb401392da 0x254473988cc8033 0xf6c0c48b0a80eb)) (q (w 0x259c034894681ab 0xe6c53e800c81bf 0x3ce6ae85fa81d3 0x3d64a5806912e9) (w 0x3b12083c0551279 0x4362368bbb06ca 0x163c6ca8b271ba1 0x284c77a85750b4a))))) (q (q (q (q (w 0x24ec00f86c310ae 0x2cc1d641118016 0x7c08892448167 0x24ac05989550223) (w 0x44400940b392da 0x4e4b680b3014a 0x1282059c0f302ad 0x33c42f385e10092)) (q (w 0x3ce00581608093 0x33c408785ab0165 0x3cc100893d1a36 0x284c42c87830016) (w 0x4c00f86c310ae 0x2ce1a7893c8027 0x3a2009c00b0026 0x252a074c61907ba))) (q (q (w 0xb8407440138026 0x19fc0f140e98c32 0x26420041119c9e 0x7c5c880128133) (w 0x1c60388f6a8027 0x2b40658f671165 0xe0c06940ad9172 0xf6c76d80b90846)) (q (w 0xa0c06c80748197 0x1f7c26e88cf0196 0x21643b187830f86 0x1a429c82010d86) (w 0x34fc48b4075803e 0x17b49348ef5001a 0x24f428e80ad0b4a 0x215c50980a50c9a)))) (q (q (q (w 0x2c03a801f0d86 0x2332056c01301e6 0x250c01880a505c6 0x14e40348075015a) (w 0x3cc00f80130016 0x4c2b3801e8027 0xe3c1c180d08027 0x34203ac31b1b2e)) (q (w 0x108c57782b107a2 0x1f7c1418075083e 0x365c10087630f06 0x1b0c42c87c30636) (w 0x3ab44a94075803e 0x4c05940ad926e 0x25cc00f85670016 0x2ce00d80c88027))) (q (q (w 0x266c2cf8fa50805 0x3ca064c5b313aa 0x32e00f801304f6 0x34649a80691285) (w 0x34e4668069117d 0x34401980491295 0x7c06580a70016 0x33fc1d5815a814f)) (q (w 0x4546968cdd119e 0x1f0c3c180a703d2 0x7c18d86c310b2 0x7e46138018814f) (w 0x254407483b48033 0x2bc05380310032 0x34c00580d10066 0x7c00980a90196))))))))) (q (q (q (q (q (q (q (q (w 0x233c09e815a8033 0x1f7c3c180511e46 0x216417c82b10546 0x326c3618cb5046e) (w 0x8040098393003e 0xc4086894a814f 0xcc0688019014e 0x66065801f0016)) (q (w 0x233c1e880dd1949 0x3c8c1c98783018a 0x213c4d182010576 0x1b0c42c87df0ec6) (w 0xd941244033803e 0x239c49081f91706 0x10cc00f40a7919a 0x4441d140c58026))) (q (q (w 0x29c0628abd11c2 0x36411b893d12d2 0xcc147801b214a 0xf3c169803705f2) (w 0x8047918cb50576 0x1d8c4d180f30726 0x1b0c42c884f0fbe 0x2a400580cb0032)) (q (w 0x7a00cc01f0026 0x193406f401b856a 0x6c32682428067 0x268c00980f300ea) (w 0x7c00c86c3109e 0x7b42bb807c8033 0x39462787510932 0x26147a281f70166)))) (q (q (q (w 0x16cc13d803705fe 0x1b4421d90a71e4e 0x268c42c87630f06 0x21344ea899b109e) (w 0x7c36188571426 0x1d62be88ea806f 0x1b4c2b082ff02e9 0x29e4cd85ad0a2e)) (q (w 0x268c42c87630129 0x27040ac4095909e 0x236c02489448153 0x10b4250404992aa) (w 0x49c76389c715aa 0x44c3a840b38b32 0x32e3a18208818b 0x252a06fc0551225))) (q (q (w 0x2c06880e980aa 0x43600f80190162 0x17bc2a0811b08c9 0x44624b85bd0a2e) (w 0x83405941138b0a 0x3a8c3fa849a8167 0x21344cd88dd022b 0x42342568eff0da2)) (q (w 0x1f4361884f1346 0x230a08dc01f0726 0x3ae408d80b3022a 0x15d4368884d1336) (w 0x213c4d1908d095a 0x7c1c9807d0d86 0x46e49e811581b2 0x1e9c3f4881b0225))))) (q (q (q (q (w 0x1d8c08d8819012a 0x21344ea81871336 0x423425688590fbe 0x1f4361884f1346) (w 0x255c052801f0726 0x1bac15d8ca48227 0x1e0c3ef839303ce 0x213c4d188590ec6)) (q (w 0x374072801f0d86 0x231c05988e081bb 0x36407180dd127a 0x25d404c88e081bb) (w 0x3960528099918e 0x1e0c06e91b9127a 0x255c00f86c310b2 0x4c00c80f30226))) (q (q (w 0x3aec00f41138016 0x2cc921411b8c62 0x15d400f8eb90236 0xaec859411b81b2) (w 0x16f42f7898502a6 0x1f7c07182d50fea 0x27544cd88590ec6 0x4234256884d0336)) (q (w 0x1f4361884f1346 0x42a2093c01f0726 0x1d8c40c80950c9a 0x213442c89d507be) (w 0x213c4d1908d095a 0x7c1c9807d0d86 0x26449e4127824e 0x264326828a8133)))) (q (q (q (w 0x21643c180dd2372 0x49c4ab801f0d86 0x3cc00c800b0226 0x2cc31640998026) (w 0x37606c805511b2 0x268c2e085c705a9 0xf843ec8d3b0227 0x38c1c981e71d6a)) (q (w 0x2ac425041278da2 0x3a0c10682c91f12 0x22f42eb8ce90d76 0x37449a893b11ae) (w 0x3d209ec0d90016 0x1ba400f813d024e 0x3cc20d80190026 0x37209ec0e30132))) (q (q (w 0x640798099024e 0x166475540dd8026 0x235c45e85d7041a 0x49c06e813f926a) (w 0x1ba400f86c10e1e 0x3cc20d80190026 0x376005809901c6 0x34c2cc8eb90065)) (q (w 0x2c09e80dd01a2 0x38c06c8099003e 0x49c32680488067 0x24dc4a280b1015a) (w 0x4c00f800b0066 0xce04c80f30032 0x3ad418b81130fb1 0x83406540498726)))))) (q (q (q (q (q (w 0x1b0402a88bf11b2 0x4fc387841b0dd2 0x1ba400f86c10092 0x64052870f0836) (w 0x3cc019800b0132 0x60c48a40498026 0x1d8c75a83b911b6 0x29442c88c10fbe)) (q (w 0x12449b89450d86 0xe4c00c801f0016 0xcc04c801301e6 0x7a00cc099021a) (w 0xce00c80e918d6 0x236c05281831181 0xbec04f801b128a 0x21643ef83931d6a))) (q (q (w 0x7c361884f1346 0x196c00f401b82c2 0x64005801a8093 0x58200dc0130066) (w 0x213c4d18937056a 0xcc00d801f0d86 0xe200dc0130016 0x2541b740338726)) (q (w 0xe642c8763109e 0x12b401c811b0229 0x2c346d58187014a 0x1b4402481610726) (w 0x213c4d188590fbe 0x17d4361884d13aa 0x118c2874039803e 0x1e9c2cf87571086)))) (q (q (q (w 0xfbc7a3888b0f4a 0x2a44e0851907ce 0x45c81b8c710b8a 0x1d8c3c186d10072) (w 0x21344ea899b10b2 0xca01cc01f0d86 0x1e0c3ef90c9012a 0x21344ea88590ec6)) (q (w 0x24f2019c01f0d86 0x4c00c801b0072 0xcc0b040398016 0x2b743f081108067) (w 0xdc0648f4500ee 0x1b447938f970b66 0x27544cd884f1346 0x1b0c42b8a13109a))) (q (q (w 0xe40198957003e 0x64009800b0036 0xce00f80f50037 0x46e201bc0e502c1) (w 0x25840b088c70b4e 0x1b0c42c87832276 0x24f40248037003e 0x6c01980190016)) (q (w 0x80417e823c8037 0x1ba420d89570856 0x21643ef80190026 0x6c00f80330d86) (w 0x2e455800b02c2 0x359c2f380b70c3d 0x14cc2c78b69089a 0x252a009c51d14ba))))) (q (q (q (q (w 0x3dac00f40198542 0xce26c86c28037 0xde00d834f1295 0xe6c22785cd065d) (w 0x252c01b89570016 0xc84006403792d2 0x3b4096813700a6 0x1260268d268073)) (q (w 0x92423b81b90019 0x1a2402981a301d6 0x421470b84af0d4e 0x7e409c8079056e) (w 0x1de005801f00d2 0x6fa01cc0390015 0xe4c44788e103d6 0x246c4b98215047e))) (q (q (w 0x2c01b8957009e 0x1b44964079803e 0x1e400589571236 0xce019801e80f3) (w 0x106c3a182091ed5 0x84c00f870f0d82 0x19640b040958016 0x211447080950133)) (q (w 0x255c027896112e6 0x1e600f8079006e 0x47c14f8c03155d 0x2c00f8f6b0212) (w 0x2564ba891b03f2 0x27e817844d03b9 0x82404f89dd02d9 0x2c04389570426)))) (q (q (q (w 0x223c42490aa813f 0x231c0f585990c06 0x30b4470897d0b16 0xc6c1a58f6b013e) (w 0x25cc1c98975012a 0x2c4ab8079009e 0x24b204ac01f006e 0x7c4ba8f6b04fe)) (q (w 0x255c03c80950016 0x40ec8f7824a80f3 0x17421a916d09c6 0x17630c86bd03f2) (w 0x17448d803312e5 0x13400f804f0a72 0x1c3c005803700f2 0x44ee8b8c8067))) (q (q (w 0x8ac422873911c2 0x7c0b0892d12e6 0x246c005803712ae 0x14e4387803300ba) (w 0x13400f804f0c3a 0x2c01b80790736 0xce021805c8003 0x1e4026805d9236)) (q (w 0x25600580370a72 0x84c04fc9dd02d1 0xee447080d9014b 0x21643e1876318fe) (w 0xe6c02789730d86 0x14e40268033003e 0x255c03c80950016 0x3c40b64095806e))))))) (q (q (q (q (q (q (w 0x2f32054c00b02d2 0x8ac49640ad83e2 0x241445d40b18016 0x32600580d901fa) (w 0x2afc05686b512e9 0x176425f8ed4815b 0x162425089750d6a 0x3fcc02985210a62)) (q (w 0x277418380ad1aaa 0xcc058892d0152 0x1341cd8001012a 0xdc00589570a72) (w 0x4914000c0790c32 0xc4c4db4053803e 0x1e4c41b84f90d1e 0x1de415d90fd07a6))) (q (q (w 0x8fc44688df03d6 0x18740258393042a 0x268c42c87630fbe 0x14e402986c3109e) (w 0xdc000800b12ae 0x11540524079803e 0xee474a88df01b2 0x1e448c831b18fa)) (q (w 0x213c3e187631346 0xe4c02986c310b2 0x14e400f80010096 0x14e005803712ae) (w 0x21144b783a51a4d 0x2a448c89dd11be 0x24ac115830900da 0x255c000804b00a6)))) (q (q (q (w 0x2c00f80370a72 0x2c00c89128003 0x9cc22680d68033 0x6401bc46d0e5a) (w 0x4c403340198016 0x2c48985e311b2 0xa740b5404b803e 0x366455f80538272)) (q (w 0x6600c801a80cf 0xc435e84590065 0x2a62019c00b003e 0x3e2c0068abf0012) (w 0xcc025851d0c82 0x64026839b0c32 0x2631880010016 0x6c004853900b9))) (q (q (w 0x109c53988028033 0x25d417c902f023e 0x101412581db155e 0x246c0fc86bd0616) (w 0x1b0c42c87df009e 0x2c043801f0012 0x81c04f401b8032 0x15d445c902f01fa)) (q (w 0x11c1c98b0d156e 0x6c2f1806111a6 0x213c42689a30032 0x2c00485390d86) (w 0x2600f86310002 0x2c0a883b704f1 0x7c361884d1052 0x326c1db83b90006))))) (q (q (q (q (w 0x1d8c3e1800b02a2 0x7c00086c310b2 0x6607a801e8007 0x54419a81a1066d) (w 0x3f404d401b8016 0x2c00f8045110e 0x16ac162894f1de2 0xb6c21287190406)) (q (w 0xe0c06a82cf05a2 0x2e4563898f0036 0x1f0c3b189d5069a 0x2164426810f0fbe) (w 0x18c400086c31c6a 0xf6c387801f0636 0x18c436184d90012 0x25ca019c01f0012))) (q (q (w 0x13c00486310006 0x120a001c01f0032 0x1a9456a800d097e 0x3a7c93485ed0d36) (w 0x7c4a780450c06 0xcc00140478016 0x2400183db06f2 0xe3188001003e)) (q (w 0x2604081cb0545 0xce00f8b910031 0x12e3b9879907f9 0x6e18d81250035) (w 0x2c0a888b71d35 0x5c426899b0f86 0x1d8c18d8337066a 0x17600f86c310b2)))) (q (q (q (w 0x40941f9857d03b1 0x2d9416b805d0b6a 0x12c3e6801b1396 0x54419a8337002e) (w 0x1d8c3e1831b0016 0x1b0c42789a310b2 0x5e000801f076e 0x48c4e68aa516c9)) (q (w 0x7c36188590f86 0x12e001892c8037 0xc6c2da88b70035 0x21344cd88590f86) (w 0x6e00f80010d86 0x28c4667810f0151 0x21643e1831b0036 0xe7400083b70d86))) (q (q (w 0x6400f80170716 0x12c01986310006 0x10c7b540178016 0xc00b8933121e) (w 0x25d200cc01f0a72 0x5c00c891b063a 0x2dc45af40198016 0x4ac09a815f0816)) (q (w 0x2ec1858405057a 0x2e1c48786b50496 0x246a00dc0871266 0x134043801b04ba) (w 0x2c00180170032 0xc7403b89508033 0x5c00c8031015e 0x5e001800b003e)))))) (q (q (q (q (q (w 0x44f4792810f02d1 0x3c9c39c88bb2162 0x2c49880c9076e 0x22dc3b18121009e) (w 0x266c18d88590f86 0x1b0c42689d50862 0x6600f80010b66 0x28c41e7838119e9)) (q (w 0x1b041db898500ba 0x4842d9870f0bea 0x7c361884d13aa 0x1d0412a401b8016) (w 0x17d436080450063 0x6c01d85390e1e 0x7c027834b0002 0x18c400180170032))) (q (q (w 0x8dc1f584848067 0x1d8c005800910fe 0xc6c42c87c3116e 0x16cc361884d1336) (w 0x224c00f86310002 0x1b0c42b8a131392 0x7c31880010b66 0x21c13182848013)) (q (w 0x84401980091282 0xd2c00c801b0076 0x400b80030016 0x2600f804f0c62) (w 0x7c38780711235 0x660258009002e 0x76c1318abf0761 0x377c17a868711a6)))) (q (q (q (w 0x21c12e83cb1172 0x16cc00c847f009a 0x243188001002e 0x13c4b9804b0016) (w 0x93c4594009803e 0xe446c4019917e 0x2684518801904aa 0x1b0c42689d50e82)) (q (w 0x42fa801f0d82 0x2400b870f0c62 0xa94005804b0dd2 0x1b4400f86310002) (w 0x8bc46a4019802e 0x215c7378a130266 0x14c4361857516d2 0x1aec45d8f8b157e))) (q (q (w 0x24c44928ea10a3a 0x18c4000801f0016 0x6400480170006 0x2aa40bd84288037) (w 0x221a019c00b11b2 0x6dc2dd8f51011a 0x9c0da81af0066 0x24d44a785a5077e)) (q (w 0x5c31880010bea 0x215c50980190012 0x87407e801f0d86 0x87401c801b0016) (w 0x9e463801b0016 0x2c0138037008d 0x252a00cc0190012 0x8bc47040278012))))) (q (q (q (q (w 0x215c50985310aea 0x93c55f801f0d86 0x4013851d012e 0x2c00d80170c62) (w 0x19c48740018032 0x14c48d4017924a 0x5c0138097157e 0x2c00180090002)) (q (w 0x4cc22982328003 0x7c0008d268007 0x13400092448013 0x600f800b0012) (w 0x316a004ce9d0025 0x31aa009cdd315fa 0x400f8017809a 0x400f8c290016))) (q (q (w 0xfdc0a4833a8003 0x14740268a43049a 0x32005c0010656 0x1aec7c58473163e) (w 0x2c0268c108033 0x25cc4eb8b690032 0x6e000851d0656 0x452386b102f9)) (q (w 0x2c0268b46803f 0x2da4195801912d6 0x400f851d13ae 0x39a2005c9730036) (w 0x129a00cc001078a 0x660008019078a 0x6e005856712e5 0x7e4b880010781)))) (q (q (q (w 0x8d449e875f12d1 0x7c02689710d5e 0xce5058974804f 0x9e4a5802712e2) (w 0x25e432b8d0b12d5 0x247457388e30242 0x1ff4061893f0032 0x374c62d89c70202)) (q (w 0x255c2cb8e8f0026 0x134521801f004e 0x24ba009c0011296 0x2c00d801300de) (w 0x40a8801d12e6 0xbc452589028017 0xe6c13684b91dbe 0x93435d86191c02))) (q (q (w 0x1cc24840138002 0x4225863d08de 0x6e00588aa8033 0xca41b386fb1c6d) (w 0x18ac07d81a5003f 0x349c35d86191c02 0x93449b857f11ae 0x6402780d10a3a)) (q (w 0x1aec69340278002 0x165c07b81bd0056 0x6401385f51f96 0x9e00d89730002) (w 0x29ea00fc001003d 0x1864700801f0872 0x14741268f3f0d76 0x7e4b980270002)))))))) (q (q (q (q (q (w 0x51c206853f0c5d 0x7c48d8001064a 0x128a00fc9730ace 0x112c31e86bb0c32) (w 0x432a8c6b12d2 0x13c4a5801f004f 0xae05f801f92e6 0x1b2a00fc01f12e1)) (q (w 0x4126844b235e 0x1efc1758436806f 0xc94268840d0bb6 0xe6000824d0d66) (w 0x266c4ca88210199 0x117448d9055023a 0x25a42d981f515a6 0xe449e8957118e))) (q (q (w 0x2c0ef88e9006e 0xac4a5801b0d5e 0x44b9801f1efa 0x8d419f81608017) (w 0x3df44ab86af12d2 0xdc3579220806f 0xac4a5801b0016 0x25cc0198973003e)) (q (w 0x4385400b803e 0x7e000854a8037 0x1ba470091870c55 0xae000824d0016) (w 0x9343f183490092 0x5c4b880011486 0x24f200bc8ab12e2 0xd1200cc94b0032)))) (q (q (q (w 0x24b2019c32901ee 0x15ac82b40378026 0x38044928661060a 0x34a403f90828073) (w 0x1f7c1ed82010842 0x275442789a310b2 0xee36886c3109a 0x2c3748969006e)) (q (w 0xe201bc9570ca6 0xdc4a289490076 0x213c4d1824d0ca6 0x5c00c800b0d86) (w 0xc1200cc0f50002 0xbc14340378002 0x27544cd884f1346 0x1b0c42b8a13109a))) (q (q (w 0x2c4ab802f823a 0x112c8d78c688073 0x1a5449e89750e92 0xe242d5879b0c72) (w 0x14647f782ff1fc2 0x293c82d80050646 0x40c7208eb30022 0x213c12686e90402)) (q (w 0x266c42c87830f86 0x47400586c3109a 0x400b80190072 0x1fc2021c00702c2) (w 0x3acc0088057025e 0x194c1008be90dde 0x284c42c87830f86 0x21344cd816710ae))))) (q (q (q (w 0x2c496811d0d86 0x223c2038d26808b 0x31c02288e112ea 0x1e0c021847f1ca2) (w 0x284c426899b10b2 0xe408e86c310ae 0x255c00080170032 0xe6083894a8033)) (q (w 0x349a021c06b0019 0x5444a580c1007a 0x1b0c42c87df08fe 0xf600b80190072) (w 0xf44a580131a4d 0x2c374803908fe 0x6c49e40138032 0xd9c16080428073))) (q (w 0x9b425c8ec10ce6 0x1864700839b0056 0x223c329821712d2 0x5443748a6b082a) (w 0x1e0c3ef811d049a 0xe400586c310b2 0x2b8002 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,9076766470348660269209),(2,1918587496001439842308),(3,1581128),(4,1139528916714905748),(5,1876092),(8,1261025489527685125),(9,9150616451400830738472),(10,15267628019025405356243147235402071364459498959358267163197445),(11,16644874264),(12,9150616508028028379176),(13,15369773257),(14,12953264180),(15,716158662482231443),(16,6288024878813300165131376854990870),(17,100609676443681),(19,125908510777385),(20,16711688264),(21,567044544534561403537988059161),(23,38388007003771790749523993),(24,628949711434202874276773863464),(25,11007057972),(26,1697904891965546503),(27,12953354397),(28,15369773128),(29,314474553374898497725472768025),(32,1062190940680626183650712690708),(38,15369576601),(39,16979533911),(42,15101255881),(47,104465886683271),(49,1040432129505288244),(52,17114521721),(58,1837537373954220110),(61,84121834528808),(62,572025880273715260),(66,106115154288692),(67,110511187370024),(68,36574027775864308964376620),(69,9076653868811560542248),(71,33550052961306060406489118),(72,19647295278696244109811718),(73,8377189818759925725963180157763614),(76,8121000000),(78,4259921471596003737762564067762668464809279520),(80,118211258556468),(81,106115556941876),(83,562193327975783148558746427845834396893209),(85,139104932864215),(89,1013420427748548756),(91,118211392823431),(93,91270472073256),(94,983126),(96,11806780985174188302391),(98,14647106621438404116484),(103,1008892088639037473),(111,1013420429291470902),(115,17114800252),(116,15101141078),(119,9076662876009137332276),(122,8456708182),(123,10000425012),(124,48362825751357528080531601),(127,846760851511083048),(129,1697925785505505309),(130,9076667382909312073768),(133,10000310324),(144,69824827285535),(148,5903674260050582601768),(157,801724854700613693),(161,1040449725516734599),(163,968374534258720808),(167,1008916275814768736),(170,846774597487476788),(176,589888),(178,905311496569036840),(185,136904298913985),(195,115464222261430136812830767),(197,995397782834741403),(198,8523395679382683246727),(199,933445177628094932869316010006),(206,103366375186484),(207,38386973855493774584840214),(212,314474553005990655443782287404),(216,8523251546600273862791),(224,140204444147836),(225,95118829191208),(227,106114751782952),(228,983009018693437312647097892868),(231,1026875694917255192),(232,90718635196456),(234,100617059360808),(235,14631403599),(239,16979828788),(240,38388006850631809420746781),(252,127005875298344),(271,8301940143016330559528),(275,106389051217826614836723729),(282,2039862),(285,29319919527919614054105110),(290,100616522227752),(291,96768164659240),(294,125905154768936),(296,1035923583015108649),(297,1026915284114505769),(300,792318197547042701465830498326),(307,15100780697),(311,38388007003771790145626129),(314,16577388670),(324,4095636594410358423596),(326,8523409191831168762004),(328,10330568516987066195975),(329,520014102812356786808349774545902649942038),(330,1135032458745421865),(342,10267901968),(355,1040432131048800296),(357,127008962437172),(375,869295344537821319),(379,4612230989719447871520),(383,1540282755445891091),(390,968387730009636996),(391,124830114095201073207369768),(399,16711974953),(402,12282388532),(403,12550823988),(404,12013690932),(408,123709756219444),(409,123708817088665),(415,38387195238940657437827097),(416,103366039732276),(417,103366039601204),(418,97867541938228),(419,846774597487591476),(425,5192774756587413884358299213881369),(427,57733181580107307199561768),(429,104465886920854),(431,450657327019078901515644575798),(433,29319845686869884097708052),(434,110510717607976),(435,103365100068916),(437,1071983718397173800),(438,15237452002731642806327),(440,12819341489),(445,2040023),(447,824242853374230568),(452,1540278906820091926),(454,1711436584052023325),(467,37478951172067865758367772),(471,114855701297622835530776628),(478,4611978784842451255318),(482,139100905775156),(483,2576175538225296837350347172691997),(486,9408969986661927780404),(497,113948637898938551393386561),(517,140200551833772),(524,9076662876008936013876),(527,544971293066657824),(536,1720444882952609847),(546,693269394247027544480156811270),(559,9445881489757880590388),(564,14698127508),(585,16643842149),(590,8412728725735415423000),(608,1026935627428962436),(609,14765039668),(616,1031427681042202664),(618,968384434159108228),(637,38388007003771790749605943),(643,10537312308),(648,3579078225696647258134),(653,1751949738842415122),(671,125906027847732),(686,1801492083522560018),(692,1031438677367619636),(703,4686017983607143129113),(707,56826565841011078508630176460699648004),(719,1720444885033148487),(740,29017724957496355706208286),(753,572023679639625759),(769,112713432015001),(771,103366039478324),(774,15301812327),(776,16845930644),(793,110511187476613),(797,16980574295),(814,1117002666804551721),(834,123709487816756),(855,2040039),(883,86321931657268),(887,12986944724889437282336),(897,905311496703254663),(921,17114800353),(936,218254266122244),(937,1860020734655873062),(938,213858904293420),(939,222652312633348),(940,224851335888900),(941,120960373170228),(944,3449175),(946,103366375276596),(949,3350799),(950,3547409),(961,3547417),(963,3318043),(973,30830486416546752706707495),(974,1148518520964980788),(976,217707194990636),(977,220458121805900),(979,224854020571180),(985,36574101625893748573020206),(986,118210654576692),(987,299601136839274751560570314774),(990,97868145918004),(993,3547447),(1005,4612230989720118878237),(1007,3547457),(1008,3252551),(1015,1837518131762454546),(1019,968361341596360756),(1021,3320778767723590647824),(1026,125357748330537),(1034,125357748543540),(1042,115462210887732),(1043,544988887534764064),(1048,3416421),(1061,97868213100596),(1066,10000318516),(1072,29319919505397767626555414),(1073,1121500773101920308),(1077,14130777953351474946080),(1144,120960708747316),(1149,4464404830053214715926),(1157,4464548950739855474713),(1158,11437553349376742924335),(1199,126459139653753),(1217,968358592548855860),(1218,1720444885033271358),(1228,140202162643145),(1229,3383639),(1233,3416445),(1235,37783433323428041827393568),(1237,130857387319462),(1240,1139534415212519476),(1244,68916188110876350577016884),(1246,118210989957172),(1257,140202162249881),(1258,3383679),(1259,120960708714548),(1262,87421443301508),(1264,136900204765236),(1270,12618009843414641926169),(1276,37783433323410446352719904),(1277,135802303840308),(1279,33551012250551835888664620),(1282,38387896273767753061204000),(1286,1720444884026351671),(1289,3514721),(1292,16711950460),(1299,999917328266420359),(1306,135802303709236),(1311,2039991),(1312,1116976830227611700),(1313,10268876852),(1314,3320765255823988736044),(1317,12617670708),(1319,113944468511401040792485913),(1329,123709488029855),(1337,14832746653),(1346,1720444883154198590),(1350,17114800321),(1353,1139528916379344948),(1358,100616321048628),(1365,689133765310586932),(1367,100615582834820),(1370,120960373202996),(1382,38388006873149805678551069),(1388,136904097628375),(1393,1035913684323180572),(1400,1646785),(1404,11806488200064608370720),(1417,4612235510912603635741),(1422,37783433354935644885319712),(1429,945824577910268267328631742508),(1435,37782916774043986040168465),(1439,1135033015347060932),(1447,12987070831177568067609),(1451,10330424401798990340103),(1464,108312969494662),(1465,38388006873149807557795872),(1471,1126035161940942995),(1473,100615985537171),(1480,8322490455),(1483,255035295425001063863829135382),(1494,963857191877664901),(1503,118209782145156),(1509,16711950529),(1512,38387490413869084560539692),(1520,2040019),(1523,905311496569036933),(1528,13154549853),(1530,4464548962834684764191),(1556,15301812265),(1558,100066162040855),(1560,1135012671898640540),(1569,79169199677481),(1579,15436677161),(1586,544971293200875552),(1596,10330505459994743455761),(1600,1026930676404789272),(1603,1026930678418055222),(1606,1026930676136460420),(1610,1135032463845720185),(1617,3006759),(1620,1787959290313760772),(1623,7932901679850289528979),(1625,38388006895683750760792096),(1627,1396149973036507155),(1631,1720444885033271343),(1638,1004420928229703839),(1640,14094708658021262041135),(1656,127008492937417),(1659,11806479192864413949969),(1667,1720444882952659003),(1674,115465402853049207104331808),(1675,11806488233050628382752),(1687,9298167939327006572692),(1693,38387896201692564689485856),(1696,936861435925414024),(1699,38388006895682650913603616),(1704,1026936177184374916),(1708,38388006895682649101434911),(1717,309514328670826706480123846678),(1720,37782658519626953905217568),(1725,15301525545),(1726,314474552489409746191140593681),(1746,1026930676673224732),(1748,1026930679089143872),(1754,38388006882169101574660118),(1756,12986944719391476154397),(1758,110511657263237),(1762,87971199107219),(1767,15436029993),(1772,5829873742162616893465),(1783,66796730625444760787353622),(1784,87971199090823),(1786,309514329740872988338164072470),(1793,824246153117843588),(1812,572025880273862718),(1813,12617964804669589348377),(1814,4686017978110256078873),(1824,10330613566177009647636),(1836,980554901272057150759902642205),(1842,125908175888532),(1855,14093884498192558989367),(1860,4612235510914549817373),(1870,139102650998985),(1881,544953148775776264),(1885,1035953269224972318),(1897,10367642179909597126688),(1900,8302034746649542385821),(1907,1040445877025054856),(1929,108312164221061),(1930,314473646274561299195126587417),(1936,87971467567240),(1939,14093884498192760496175),(1940,38388006895679900658098201),(1941,1040435979809603750),(1950,123709689569481),(1954,114860939934234693262360653),(1969,1026938376207409238),(1973,15302459513),(1982,16980582625),(1992,127008962281581),(1995,14093884498193632993367),(1996,16710934569),(2016,106390158035981836829073433),(2032,1540278906014343187),(2033,1396149423549374502),(2039,1396163716931960851),(2049,38386900045993434027507756),(2056,126452360929359),(2058,30829305680793252013326340),(2059,1035953270835585078),(2067,1648378493358686257),(2071,120959769190533),(2091,1711437685778645084),(2110,124826276812127629019258942),(2117,2089209),(2118,1711437685778645052),(2137,1819524072808636460),(2158,6752310062980900307046),(2159,14020088513049668362285),(2181,807160482324201356930176049158),(2182,855784545655709831),(2187,141304358510688),(2245,9298190461722317791396),(2250,9408965512752537133215),(2263,135805055565988),(2293,1026904286044692504),(2323,10330469431197724491796),(2338,15436906617),(2357,8523301086194899755143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2730340 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x8600080210681 0x194c8468f9112d1 0xf6000824d0016 0xf44ba911708bd) (w 0x223c11680210702 0x24b401b88c718f2 0x1e0c4d180390056 0x1b0c42c884f0f86)) (q (w 0x93400b8013023a 0x25c400080190bea 0x6600080328027 0x2ca010c0271295) (w 0x8400940278a0e 0x3f841c4910a8043 0x1f843a885191fde 0x1943d0802b823a))) (q (q (w 0xef4008829105ee 0x1f0c08e8eb311f6 0x21344cd88590f06 0x255a019c00b0d86) (w 0x30449e88c7004e 0x106c0a880278002 0x80436188590fbe 0x8432f803303e6)) (q (w 0x58200bc013002e 0x4e00b80130cbe 0x25c200bc58320ad 0x15dc3d940138026) (w 0x3d142fd86ef1e4e 0x213c4d185b31f2e 0x215c509884d13aa 0x4c48d40218da2)))) (q (q (q (w 0x2ec1b8805e8027 0x14fc0068245048e 0xc9412684d10032 0x4c1658dcf0002) (w 0x29ca009c9710002 0x147455a87f7061a 0xdec00940338002 0x1a648c591ae8073)) (q (w 0x1ba412686cb13f6 0xf600080130016 0x22aa01cc0391295 0x6c62b4043809a) (w 0x10c62b401b92ae 0x10e01e80130d5e 0x14bc06c857506c5 0x13bc59f86a51cca))) (q (q (w 0x2c374844b0ad2 0x1abc1008c570002 0xf4021811d0026 0x4c357801b0072) (w 0x582005c91b007a 0x25a401e800b0cae 0x4a005c0130d5e 0x1d4a005c00b147e)) (q (w 0x2c4c21187d70d1e 0x154a009c1fb0732 0x6e00684d5026e 0x4451801d1249) (w 0xf600083408073 0xd0a021c0010689 0x428340458002 0x12600080f6808f))))) (q (q (q (q (w 0xca2025c0010215 0x4192404d8002 0x15e000832680a7 0x1d6a02ec0010789) (w 0x4520405f8002 0x1960008a4280c3 0x1e72033c0010ec9 0x43da406b8002)) (q (w 0x1be00087bc80db 0xf32038c0010fed 0x440a40738002 0x1e600083a680ef) (w 0x1203fc0011049 0x442540058002 0x23600088628103 0x23c204ac0010c0d))) (q (q (w 0x44c140978002 0x27e00089b88137 0x275a052c0011379 0x44f040a98002) (w 0x2be0008a34815b 0x292a058c0010d09 0x420c40b98002 0x2fe00088548177)) (q (w 0x2a72060c0011525 0x41b340c38002 0x3260008aaa818f 0x77a042c0010109) (w 0x44d840cb8002 0x3460008330819b 0x130a069c0010dcd 0x405140d58002)))) (q (q (q (w 0x76000801c8147 0x18a06bc00102a9 0x40e840638002 0x8e000802281b3) (w 0x67206ec0010385 0x407f40e38002 0x3ae000821e81cb 0xeba076c00101dd)) (q (w 0x41a340ef8002 0x3ce000814681e3 0xdfa07bc0010209 0x40e740fb8002) (w 0x600080a081fb 0x32050c0d301f1 0x1c0c6de89dd1b8a 0x3e6051804481a7))) (q (q (w 0x3fe4568173113d 0x31a080cc3104a1 0x62c155837304a6 0x26e00580a90136) (w 0x24b44b885e311c1 0x15fc4bb40a992ae 0x32063c8e5123e 0x3332082c0a5144e)) (q (w 0x12405f8105016e 0x3204004c0091d3a 0xc34e809e816f 0x40998f131aa2) (w 0x2c28e806500da 0xe00580b70003 0x3204019c0a50065 0x25cc3688b13112e)))))) (q (q (q (q (q (w 0x2c1ed80010006 0xc000889c8007 0xc00088ac8007 0x444f40039296) (w 0x25ca001c003124a 0x240058d7b0076 0x35ec01d8c9480db 0x2dc406b40b78016)) (q (w 0x19d44af89ab031a 0x10c4506825f0b56 0x334415980791fc6 0x1f0c4ea8af90846) (w 0x80442c884d0fbe 0x2c03683db0a3a 0x1c402e80c10d86 0x57202ec6e90322))) (q (q (w 0x1eac048830300b2 0x1e843aa81191952 0x334415983850f6e 0x1e0c4ea8af90846) (w 0x216442687df0f86 0x3694361805987b6 0x35ec03680b700ba 0x247a02ec00b0402)) (q (w 0xcc00488b90206 0x2c02e86c3190e 0x3840e48e5880bb 0x1b650980411b72) (w 0x2a4001805d12e1 0x1d6400a87a280bb 0x1fbc2ae87ab0ed6 0x2c1008d7b0a36)))) (q (q (q (w 0x9ac6519026802b 0x345400a836d0c2a 0x1b647f18a0d0862 0x2a1408c82b300f2) (w 0x9642118cb7121a 0x1e0c3b689d51426 0x215c02c87df0f86 0x1b0c4858859109a)) (q (w 0x25344a383db0076 0x35ec100805d1226 0x2c0548003036e 0x10406d806c8007) (w 0xe001892c802b 0x254c4ad8009029d 0x1934144403b8016 0x345c73f8e2909a6))) (q (q (w 0x108c48682b30076 0x21344ea87df18ca 0x1b0c42c87c307b6 0x53a01dc00b12a6) (w 0x401d80cf0066 0x24544ac8945124e 0x2c054800312a6 0x2e404a800c8007)) (q (w 0x12c06c80428077 0x3402480ba8083 0x12e0798041177e 0xc02986bf1af6) (w 0x12a001c94b0016 0x22aa025c6bf00a6 0x3dc01d4059803a 0x17602986bf01e6))))) (q (q (q (q (w 0x216442b87830029 0x22cc46b86c303ea 0x2bc4643806d8afe 0x2c02e80c70196) (w 0x12842778d4080e3 0x16ac2f385e10bfe 0x2941b284d5020a 0x32bc0c28d2e80f3)) (q (w 0x1e4024c04d0092 0x1b0c0fa88571426 0x147400480331196 0xc02c80711ed6) (w 0x15fc47040098016 0x15d43a0835280e3 0x71c374870f012e 0x15c01b80dd055e))) (q (q (w 0x22e40518047008a 0x11602e807111a6 0x209c2d58cf11d75 0x7d40c8857f00da) (w 0x3202bc00b0b02 0x19d405c80a506d6 0x28141c09017190e 0x15c46985bb1ab2)) (q (w 0x1b4402281f50b02 0x2b8a022c00b00ba 0x15e00588c30286 0x2fc006804d01dd) (w 0x1b44052803300ae 0x213c6d289a30a3a 0x1ba402280310d86 0x24f2019c00b0e1e)))) (q (q (q (w 0x284c05c801500f2 0x216442b83810f06 0x16040fa86c300fa 0x2c0a19016802b) (w 0x134024800c809b 0x321c28e86e9014a 0x1140188033002a 0x2c374870f00ba)) (q (w 0xe00180590012 0x3e2004c00b1ed5 0xc4ab4015808e 0xc0058d7a8007) (w 0x196400340039296 0xdec00189708063 0x13ec4b940039296 0xc4b8892d009e))) (q (q (w 0x116005860c8067 0x1af407d80ed0019 0x22ac4b4891b00c6 0xce0198971008a) (w 0x1260ea840f06b5 0x25c2026c2452219 0x17600180579722 0x8413785770ff5)) (q (w 0x3d1468a8fc10bfe 0x215c4d189d51426 0x804361884f109a 0x24b436880030b66) (w 0x864b8805d0066 0x24f2019cbe100bd 0x43c83e816b010e 0x15d42fd819f1042))))))) (q (q (q (q (q (q (w 0x231c1ed81fb0066 0x25a449688ab00ca 0x1abc2d989730196 0x24b2019c0030042) (w 0xc0198969067e 0x8411a80210d5e 0x1c3c3a286cc8067 0x8601986e90042)) (q (w 0x37ba019c20701a5 0x18cc8178515021e 0xa544bb405f80fe 0x84001863b0016) (w 0x2f9c0d380d480c7 0x180c0eb8b2a80db 0x227432690df08d2 0x13ec36885b3122e))) (q (q (w 0x272038c00b008e 0x21344ea8f2705ee 0x1b4442b8a131e8a 0x16cc361884f1346) (w 0xd7c038891080f3 0x245c84690df0112 0x3d1403c8023083a 0x284c79389851a0e)) (q (w 0x213442b89a313aa 0x16cc27d86c3109e 0x1c600586d10006 0x43c471801f0141) (w 0x22446da81210436 0x22b40308d7d07b6 0x1b442d98e891192 0x351c0168bf0803f)))) (q (q (q (w 0x30c037813b04a6 0x7c48e80530046 0xc03888ad00c2 0x196c497401f8016) (w 0x8400f802d9252 0xa00fc00b00c6 0x1114310406180f2 0x1d442a0805b0d22)) (q (w 0xbfc2ff84c7046e 0x291407887a10522 0x1e0c41887611426 0x15dc1c083870dda) (w 0x21d4437887110e6 0x269c4c28cb31a76 0x1b4410089f90b66 0x17ec053882080b7))) (q (q (w 0x1c62d98bd10352 0xa44430800f0189 0x3b4c26784cb001a 0x1c44b58b2b0362) (w 0x8044fc89a71f2e 0x3a24794891d00a6 0x238c36885b312c6 0x49ac4b540718016)) (q (w 0x3c3288891001a 0x17fc3ab807509e6 0x284c14882ff0bf6 0x21c443987830ec2) (w 0x1e1c5c1807110ea 0x42cc47187a10f4e 0x16c1e783e107aa 0x2474029820113f2))))) (q (q (q (q (w 0x3a2446480471e52 0x11fc36885b312c6 0x21ac65f400f8016 0x16c007865c80b7) (w 0x16cc100806112c6 0x7c016800b0006 0x3e00580630042 0x94a00fc00b12c1)) (q (w 0x3e6400f402d80de 0x1b2a007c00f0042 0x1fc1294021815e 0x2b4010869b0586) (w 0x8600580650d96 0x8ec1b483a113fd 0x37d44d38cb3140a 0x16cc0fa85810a22))) (q (q (w 0x1aa46a8405b8da2 0x25c200ac01501b2 0x1740018059005e 0xc407e402f801e) (w 0x2c00e841b115a 0xdc02380148063 0x167c4f640158016 0x266c4ea80930512)) (q (w 0x208416f83690742 0x2d3c6598d47140a 0x1b442d988c70b02 0x3c00380030ca6) (w 0x1c0f48dd8800f 0x104006824505de 0x1e007891b00a6 0x238c00683cf0099)))) (q (q (q (w 0x160408b80411966 0x232402d805303ea 0x540038963123a 0xbc0188af100ee) (w 0x174001800f0b66 0x2bc440240078016 0x1e005800f000e 0x45c1b483a1011d)) (q (w 0x16c6a38a051966 0x21446481f50b02 0xc40038963123a 0x16cc02e86d1005e) (w 0x2c001800f0836 0x258432789688007 0xa4003c6af0016 0xe4ab800f0006))) (q (q (w 0x4745ab80110055 0x194068828c801f 0x4a40b440158a3a 0xbe02380b28057) (w 0x2045c18e030091 0x22aa018c0530082 0x228a01bc94b019a 0x228a024c0b104ce)) (q (w 0x166005804d893a 0x1f6c4628015117d 0xc024864d00b2 0x400a88de8093) (w 0x2c02680028003 0x54000894a802b 0xdc4b9864d0092 0x321a000c003003e)))))) (q (q (q (q (q (w 0x27a00ac00b01be 0x228c7b18aaf00ca 0x54029804b0082 0x196c005841b0006) (w 0x605e801f0002 0xc00e80551b51 0x22ac00080390016 0x3fc00e892c802b)) (q (w 0xc0008039002a 0x14417c82c68003 0x43c0118eb318ca 0x7e41ae83cf06c2) (w 0xa00ac0530d7a 0xde0058f6b01d2 0xe64a580b10005 0x2b62024c0ab1295))) (q (q (w 0x2b3469d85750b56 0x1244b986d10732 0x79c1f08039118e 0x5cc496800111c2) (w 0xdc4b8894b0006 0x15ec80885c88093 0x2dcc78a8d3b0b06 0x7cc00185f507b6)) (q (w 0x246a026c3990da2 0x2ac4b9804d14c6 0xc0b9892d0002 0xdc4b886af1296) (w 0xe44638049036e 0x84c032802a8003 0xde1cc81e08057 0x4741ed8293031d)))) (q (q (q (w 0x21344ea88590f86 0xe600f80010d86 0x3232024c65b003d 0x37c406981690192) (w 0x2c032821302de 0x5e3318016809b 0x10a028c1210001 0x231a016c00b005a)) (q (w 0x99c01bc8e1006e 0x25c402b80490056 0xc3a015c0010006 0x5c4b481872006) (w 0x437c46380450732 0x268c4ea80311a2e 0x213c42680230fbe 0x1b0c470891b10b2))) (q (q (w 0x22ac71680490072 0x15c368801f0056 0x25c404c800112e2 0x13401b4017803e) (w 0x5c0008a1904ce 0x3df400b402b8006 0xf1c78a40318006 0xe641de8b1d16e6)) (q (w 0x5c357896903e6 0x408e801f0da2 0x16ac6da403787b6 0x35422b84c11db2) (w 0x1664023802f0a6e 0x1444708037118e 0x22ac000811d07b6 0xc01889730056))))) (q (q (q (q (w 0x600b82350016 0x2341ae81010075 0xae35980530d5e 0x44968bcb0005) (w 0x18344b14001802e 0x1a445840038016 0x124c00140179146 0x5e00080168007)) (q (w 0x108a017ca73012d 0x2dfa018c38707a2 0xde05f800d00e6 0x19455782750175) (w 0x402980411156 0x14c208808a8073 0x1ae401b403b8d72 0x3741ab8066806f))) (q (q (w 0xd841ae803f0816 0x1040408037048a 0xde01d86b900a6 0x3d201dc00112e9) (w 0x2fd447040418002 0x3ac0b28957040e 0x4912021c8c71156 0x128479e8ee70016)) (q (w 0x116043833301a2 0x1144ab81030d85 0x13c4b980431156 0x2600480411236) (w 0x3f847f783890f35 0x293c01a80050a32 0x804720815b0022 0x266c42c87830f86)))) (q (q (q (w 0x106c013811d109a 0x1b0c42c87df02a2 0x161c715400588fe 0xd480a83510d26) (w 0x56c47d801101b6 0x47400281f3244e 0x266c42c87830f86 0x246c23f86c3109a)) (q (w 0x3dac00480410006 0x266401740058016 0x1600289708013 0x430d803712dd) (w 0xc01c80150016 0x392008c0050836 0x56557807b06ae 0xf4006803f06ad))) (q (q (w 0x12c5d680530032 0x102c20980dd002a 0x25ac0fc90dd1e56 0x14029801112f2) (w 0xe000841b0006 0x184429b919514e5 0xc845803a800b 0x7a006c1610007)) (q (w 0x344b880118cb2 0xe001892c801b 0x340018a8d12e9 0x1a44b840038002) (w 0x3402b894a801b 0x3601d80e70076 0xc00f865b12e1 0x5e00b88ac802b)))))))) (q (q (q (q (w 0x4a00cc3e31245 0x4e00183d704c2 0x1b4c52285b1044d 0x284c331838d0de6) (w 0x1f643ee8b371346 0x35c41cc8cf70602 0x7e001858103f6 0x7ec1ec81231ad5)) (q (w 0x274c04d801a804f 0xc28e8009014a 0x86c0418f208013 0xf640f78b971886) (w 0xc01988e1185a 0x9c00f82ac8037 0x258400d88c70026 0x244a5891b0016))) (q (q (w 0x24b44ab88ab12d2 0x1abc01486ad127a 0x2601d800d002a 0x19405d81391295) (w 0x3600b86b9003a 0x1b4442821b0169 0x194016808105da 0x16d402f40138006)) (q (w 0xc0400988b30032 0x1b0c20f810305f2 0x38c1c0801d0046 0x14c032802d004a) (w 0x25cc0b080030186 0x1ac0068957009e 0x7405d802d0192 0x194037840b06ba)))) (q (q (q (w 0x24029803b0d72 0x22b2006c9710006 0x2c001800d23d6 0xec00486b90d96) (w 0x8432d89788013 0x44b388b11286 0xa006c00b0006 0x25c2009c00b1852)) (q (w 0x2400ac0130e66 0xbdc3d04009801a 0x80401888fb001e 0x2c0018d7b023a) (w 0x1f7c3e187831336 0x1b0c02b8859109a 0x255c0b0891b01ea 0x600080090d82))) (q (q (w 0xc000831f12e1 0x7044b840018016 0x45c2da8df4801b 0x11340028bac801f) (w 0x11c040802d0176 0x1600186b900a6 0xe64209800f11c1 0x14463802b0b02)) (q (w 0x8046bd853912e2 0x1ba400481510836 0xec0008013001a 0x5844ab800b0006) (w 0x5401d4001927a 0x1c4b840018002 0x10022 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h52 h56 h58 h59 h64 h92 h106 h108 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2730340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3697,(R u1 Z3 1),(R u1 Z3 1)⟩,Z796,Z1586,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z184,Z3902,Z184,Z184⟩,(R Z985 u81 81),(R u52 Z1824 52),Z2850⟩,⟨⟨(R u106 Z500 106),Z4035,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1199,Z2042,Z3200⟩,⟨Z650,Z1500,Z2345,Z3437⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,Z817,(R (R Z1628 u28 28) u64 64),(R Z2566 u58 58)⟩,⟨⟨Z334,Z3928,Z334,Z334⟩,(R (R Z1040 u92 92) u116 116),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2940 121)⟩,⟨⟨Z530,Z4064,Z530,Z530⟩,(R u57 Z1248 57),(R u121 (R u106 Z2100 106) 121),Z3258⟩,⟨Z706,Z1520,(R u106 Z2372 106),Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,Z903,(R Z1657 u92 92),(R Z2641 u116 116)⟩,⟨⟨Z406,Z3952,Z406,Z406⟩,(R u85 Z1106 85),(R u101 Z1941 101),Z3052⟩,⟨⟨Z555,Z4112,Z555,Z555⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2191 u44 44) u59 59),(R Z3311 u120 120)⟩,⟨Z749,Z1543,Z2398,Z3578⟩⟩,⟨⟨⟨Z159,Z3874,Z159,Z159⟩,Z941,Z1782,Z2753⟩,⟨⟨Z470,(R (R Z3977 u56 56) u120 120),Z470,Z470⟩,Z1154,(R u101 Z1995 101),(R u121 Z3143 121)⟩,⟨⟨Z596,(R (R Z4144 u56 56) u120 120),Z596,Z596⟩,(R Z1391 u92 92),Z2299,Z3337⟩,⟨Z780,Z1563,Z2421,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,Z805,Z1591,(R Z2482 u108 108)⟩,⟨⟨Z190,Z3909,Z190,Z190⟩,Z990,Z1845,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u106 Z504 106),(R (R Z4046 u56 56) u120 120),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1216,Z2050,(R Z3207 u122 122)⟩,⟨(R Z665 u69 69),Z1506,(R u106 Z2356 106),Z3460⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,Z821,Z1634,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z344,Z3933,Z344,Z344⟩,(R u85 Z1060 85),(R u37 Z1910 37),(R u121 Z2944 121)⟩,⟨⟨Z539,Z4071,Z539,Z539⟩,(R u121 Z1271 121),(R u106 Z2150 106),Z3262⟩,⟨Z714,Z1527,Z2379,Z3540⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3835,(R u65 Z128 65),(R u65 Z128 65)⟩,Z922,Z1750,(R Z2645 u116 116)⟩,⟨⟨(R u65 Z437 65),Z3958,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1110 85),(R u37 Z1960 37),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨Z559,Z4126,Z559,Z559⟩,(R (R Z1340 u92 92) u122 122),Z2214,(R Z3316 u120 120)⟩,⟨Z762,Z1547,Z2404,Z3602⟩⟩,⟨⟨⟨Z172,Z3879,Z172,Z172⟩,Z956,Z1797,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R Z481 u42 42),Z4017,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u85 Z1159 85),(R u101 Z1999 101),Z3158⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R Z4150 u56 56) u120 120),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R u21 Z1449 21),(R u101 Z2311 101),Z3352⟩,⟨Z784,Z1570,Z2427,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3724,(R u1 Z37 1),(R u1 Z37 1)⟩,Z809,Z1597,(R Z2486 u108 108)⟩,⟨⟨Z293,Z3915,Z293,Z293⟩,(R u52 Z1008 52),(R (R Z1868 u108 108) u116 116),(R u57 Z2926 57)⟩,⟨⟨Z515,Z4053,Z515,Z515⟩,Z1225,(R Z2060 u120 120),Z3227⟩,⟨Z671,Z1512,(R u106 Z2362 106),Z3489⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,Z825,Z1641,Z2594⟩,⟨⟨Z395,Z3939,Z395,Z395⟩,(R u21 Z1077 21),(R u101 Z1933 101),(R u121 Z3028 121)⟩,⟨⟨Z544,Z4077,Z544,Z544⟩,Z1288,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3294⟩,⟨Z721,Z1533,Z2387,Z3564⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,Z926,(R u106 Z1755 106),(R u52 Z2651 52)⟩,⟨⟨(R u65 Z446 65),Z3964,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1130 21),(R u37 Z1971 37),(R u57 Z3106 57)⟩,⟨⟨Z565,Z4132,Z565,Z565⟩,(R (R Z1365 u28 28) u59 59),(R Z2219 u108 108),Z3321⟩,⟨Z772,Z1554,Z2412,Z3611⟩⟩,⟨⟨⟨Z176,Z3883,Z176,Z176⟩,Z969,Z1801,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u106 Z489 106),Z4024,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u85 Z1169 85),Z2016,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z621,(R (R Z4162 u56 56) u120 120),Z621,Z621⟩,(R u85 Z1475 85),(R u101 Z2322 101),Z3412⟩,⟨Z788,Z1574,Z2432,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3747,(R u1 Z44 1),(R u1 Z44 1)⟩,Z813,Z1603,(R u121 Z2516 121)⟩,⟨⟨Z309,Z3919,Z309,Z309⟩,(R Z1036 u92 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2936 121)⟩,⟨⟨Z520,Z4058,Z520,Z520⟩,Z1235,(R u57 Z2080 57),(R (R Z3236 u59 59) u64 64)⟩,⟨Z698,Z1516,(R u106 Z2368 106),Z3501⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3813,(R u1 Z99 1),(R u1 Z99 1)⟩,Z894,(R Z1653 u92 92),Z2610⟩,⟨⟨Z402,Z3945,Z402,Z402⟩,(R u21 Z1083 21),(R u101 Z1937 101),(R u121 Z3038 121)⟩,⟨⟨Z548,Z4106,Z548,Z548⟩,(R (R Z1312 u28 28) u58 58),Z2170,Z3302⟩,⟨Z727,Z1539,Z2391,Z3572⟩⟩,⟨⟨⟨Z152,Z3864,Z152,Z152⟩,(R Z932 u81 81),Z1765,(R u52 Z2661 52)⟩,⟨⟨Z459,Z3971,Z459,Z459⟩,(R u21 Z1141 21),(R u101 Z1985 101),(R u57 Z3118 57)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4138,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1385,Z2276,Z3327⟩,⟨Z776,Z1559,Z2416,Z3615⟩⟩,⟨⟨⟨Z180,Z3896,Z180,Z180⟩,Z979,(R Z1813 u97 97),Z2824⟩,⟨⟨Z496,(R (R Z4030 u56 56) u120 120),Z496,Z496⟩,Z1182,Z2026,Z3187⟩,⟨⟨(R Z642 u5 5),Z4166,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u85 Z1488 85),Z2333,Z3424⟩,⟨Z792,Z1582,(R (R Z2456 u44 44) u64 64),Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3703,(R u1 Z9 1),(R u1 Z9 1)⟩,Z797,Z1587,Z2465⟩,⟨⟨Z185,Z3903,Z185,Z185⟩,(R Z986 u81 81),Z1825,Z2851⟩,⟨⟨(R u106 Z501 106),Z4038,(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1205 u56 56),Z2044,Z3204⟩,⟨Z651,Z1501,Z2349,Z3439⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,Z818,(R (R Z1629 u28 28) u64 64),Z2574⟩,⟨⟨Z335,Z3930,Z335,Z335⟩,(R (R Z1041 u92 92) u116 116),Z1905,(R u121 Z2941 121)⟩,⟨⟨Z531,Z4067,Z531,Z531⟩,(R u57 Z1251 57),(R u121 Z2102 121),Z3259⟩,⟨Z707,Z1521,(R u106 Z2373 106),Z3522⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3825,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z906 u17 17),(R Z1658 u92 92),(R Z2642 u116 116)⟩,⟨⟨(R u1 Z408 1),Z3953,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1107 85),Z1957,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z556,Z4113,Z556,Z556⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2193 u44 44) u59 59),(R Z3312 u120 120)⟩,⟨Z751,Z1544,Z2399,Z3579⟩⟩,⟨⟨⟨Z160,Z3875,Z160,Z160⟩,Z944,Z1785,Z2770⟩,⟨⟨Z471,Z3978,Z471,Z471⟩,(R u85 Z1156 85),(R u101 Z1996 101),(R u121 Z3144 121)⟩,⟨⟨Z602,Z4145,Z602,Z602⟩,(R Z1392 u92 92),(R u101 Z2304 101),Z3339⟩,⟨Z781,Z1565,Z2424,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,Z806,Z1592,(R Z2483 u108 108)⟩,⟨⟨Z284,Z3910,Z284,Z284⟩,Z992,(R (R Z1865 u108 108) u116 116),(R u57 Z2923 57)⟩,⟨⟨(R u106 Z505 106),Z4047,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1219,Z2052,(R Z3209 u122 122)⟩,⟨(R Z668 u69 69),Z1507,Z2358,Z3467⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,Z822,Z1635,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z346,(R (R Z3936 u56 56) u120 120),Z346,Z346⟩,(R u85 Z1062 85),(R u37 Z1911 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z541,Z4072,Z541,Z541⟩,(R u121 Z1274 121),(R u106 Z2152 106),Z3263⟩,⟨Z718,Z1529,Z2382,Z3545⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,Z923,(R u106 Z1752 106),Z2646⟩,⟨⟨(R u65 Z440 65),Z3959,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1111 85),(R u37 Z1961 37),(R (R (R (R Z3102 u92 92) u108 108) u116 116) u122 122)⟩,⟨⟨Z560,(R (R Z4129 u56 56) u120 120),Z560,Z560⟩,Z1341,Z2215,Z3317⟩,⟨Z763,Z1548,Z2406,Z3608⟩⟩,⟨⟨⟨Z173,Z3880,Z173,Z173⟩,(R Z959 u17 17),Z1798,Z2796⟩,⟨⟨(R Z484 u42 42),Z4018,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1166 85),(R u101 Z2000 101),Z3166⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4151,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R u21 Z1452 21),(R u101 Z2313 101),Z3390⟩,⟨Z785,Z1571,Z2428,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,Z810,Z1598,(R Z2487 u108 108)⟩,⟨⟨(R Z296 u69 69),Z3916,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1016,(R (R Z1869 u108 108) u116 116),(R u57 Z2928 57)⟩,⟨⟨Z516,Z4055,Z516,Z516⟩,(R Z1230 u120 120),(R Z2061 u120 120),(R (R Z3232 u59 59) u64 64)⟩,⟨Z674,Z1513,Z2365,Z3491⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3784,(R u1 Z90 1),(R u1 Z90 1)⟩,Z827,Z1646,(R u52 Z2600 52)⟩,⟨⟨Z399,Z3940,Z399,Z399⟩,(R u21 Z1078 21),(R u101 Z1934 101),(R u121 Z3029 121)⟩,⟨⟨Z545,Z4078,Z545,Z545⟩,Z1305,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3296⟩,⟨Z722,Z1536,Z2388,Z3566⟩⟩,⟨⟨⟨Z146,Z3861,Z146,Z146⟩,Z927,(R u106 Z1756 106),(R u52 Z2655 52)⟩,⟨⟨(R u65 Z447 65),Z3965,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1131 21),(R u37 Z1972 37),(R u57 Z3111 57)⟩,⟨⟨Z566,Z4133,Z566,Z566⟩,(R (R Z1366 u28 28) u59 59),(R Z2220 u108 108),Z3322⟩,⟨Z773,Z1556,Z2413,Z3612⟩⟩,⟨⟨⟨Z177,Z3885,Z177,Z177⟩,Z970,Z1808,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z491,Z4025,Z491,Z491⟩,(R u85 Z1170 85),Z2020,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z622,(R (R Z4163 u56 56) u120 120),Z622,Z622⟩,(R u85 Z1481 85),Z2325,Z3415⟩,⟨Z789,Z1577,Z2434,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3749,(R u1 Z45 1),(R u1 Z45 1)⟩,Z814,Z1606,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨(R Z326 u5 5),Z3922,(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1889 101),(R u121 Z2937 121)⟩,⟨⟨Z521,(R (R Z4061 u56 56) u120 120),Z521,Z521⟩,(R u57 Z1239 57),(R (R Z2086 u33 33) u42 42),Z3246⟩,⟨Z702,Z1517,Z2369,Z3505⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3817,(R u1 Z102 1),(R u1 Z102 1)⟩,Z897,(R Z1654 u92 92),Z2613⟩,⟨⟨Z403,Z3946,Z403,Z403⟩,(R u21 Z1085 21),(R u101 Z1938 101),(R u121 Z3039 121)⟩,⟨⟨Z550,Z4107,Z550,Z550⟩,(R Z1313 u58 58),Z2183,Z3303⟩,⟨Z734,Z1540,Z2392,Z3574⟩⟩,⟨⟨⟨Z155,Z3866,Z155,Z155⟩,(R Z933 u81 81),Z1770,(R u52 Z2662 52)⟩,⟨⟨Z460,Z3972,Z460,Z460⟩,(R u21 Z1142 21),(R u101 Z1986 101),(R u121 Z3132 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4139,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R Z1388 u92 92),(R u37 Z2278 37),Z3328⟩,⟨Z777,Z1560,Z2417,Z3616⟩⟩,⟨⟨⟨Z181,Z3897,Z181,Z181⟩,Z980,(R Z1814 u97 97),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z497,Z4031,Z497,Z497⟩,Z1187,Z2029,Z3193⟩,⟨⟨Z645,Z4167,Z645,Z645⟩,(R u85 Z1490 85),Z2339,Z3432⟩,⟨Z793,Z1583,(R (R Z2458 u44 44) u64 64),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3704,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z801,Z1588,Z2475⟩,⟨⟨Z186,Z3906,Z186,Z186⟩,(R Z988 u81 81),(R u52 Z1828 52),Z2852⟩,⟨⟨Z502,Z4041,Z502,Z502⟩,Z1213,Z2046,(R Z3205 u122 122)⟩,⟨Z657,Z1503,(R Z2351 u42 42),Z3443⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,Z819,(R (R Z1631 u28 28) u64 64),Z2586⟩,⟨⟨Z336,Z3931,Z336,Z336⟩,(R u21 Z1046 21),(R u37 Z1907 37),(R u121 Z2942 121)⟩,⟨⟨Z532,Z4069,Z532,Z532⟩,(R u121 Z1265 121),(R u121 Z2106 121),Z3260⟩,⟨Z709,Z1524,(R u106 Z2374 106),Z3524⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R u65 Z125 65),(R u65 Z125 65)⟩,Z920,(R (R Z1734 u33 33) u42 42),(R Z2643 u116 116)⟩,⟨⟨Z429,Z3954,Z429,Z429⟩,(R u85 Z1108 85),Z1958,(R (R (R Z3099 u108 108) u116 116) u122 122)⟩,⟨⟨Z557,Z4124,Z557,Z557⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2194 u44 44) u59 59),(R Z3314 u120 120)⟩,⟨Z757,Z1545,Z2401,Z3591⟩⟩,⟨⟨⟨Z161,Z3876,Z161,Z161⟩,Z945,(R Z1788 u33 33),Z2771⟩,⟨⟨Z473,Z3979,Z473,Z473⟩,(R u85 Z1157 85),(R u101 Z1997 101),(R u121 Z3150 121)⟩,⟨⟨(R Z612 u92 92),Z4146,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1393,(R u101 Z2307 101),Z3341⟩,⟨Z782,Z1566,Z2425,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3719,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z807,Z1595,(R Z2484 u108 108)⟩,⟨⟨Z287,Z3911,Z287,Z287⟩,Z995,(R Z1866 u108 108),(R u57 Z2924 57)⟩,⟨⟨Z506,Z4049,Z506,Z506⟩,Z1220,Z2055,(R Z3210 u122 122)⟩,⟨(R Z669 u69 69),Z1510,Z2359,Z3473⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,(R u65 Z71 65),(R u65 Z71 65)⟩,Z823,Z1636,(R Z2592 u122 122)⟩,⟨⟨(R Z349 u69 69),Z3937,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1066 85),(R u37 Z1913 37),(R u121 Z3026 121)⟩,⟨⟨Z542,(R (R Z4075 u56 56) u120 120),Z542,Z542⟩,(R u121 Z1277 121),(R u106 Z2161 106),Z3291⟩,⟨Z719,Z1530,Z2383,Z3546⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R u65 Z130 65),(R u65 Z130 65)⟩,Z924,(R u106 Z1753 106),(R u52 Z2649 52)⟩,⟨⟨(R u65 Z441 65),Z3960,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1112 85),(R u37 Z1969 37),(R (R (R (R Z3104 u92 92) u108 108) u116 116) u122 122)⟩,⟨⟨Z562,Z4130,Z562,Z562⟩,(R (R Z1363 u28 28) u59 59),(R Z2217 u108 108),Z3318⟩,⟨Z766,Z1550,Z2409,Z3609⟩⟩,⟨⟨⟨Z174,Z3881,Z174,Z174⟩,Z967,Z1799,Z2797⟩,⟨⟨Z486,Z4019,Z486,Z486⟩,(R u85 Z1167 85),Z2009,Z3178⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4152,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,(R u21 Z1456 21),(R u101 Z2316 101),Z3399⟩,⟨Z786,Z1572,Z2429,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3742,(R u1 Z40 1),(R u1 Z40 1)⟩,Z811,Z1599,(R u57 Z2490 57)⟩,⟨⟨(R Z298 u69 69),Z3917,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1018,(R (R Z1870 u108 108) u116 116),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z518,Z4056,Z518,Z518⟩,(R Z1231 u120 120),Z2064,(R (R Z3233 u59 59) u64 64)⟩,⟨Z678,Z1514,(R u106 Z2366 106),Z3495⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3789,(R u1 Z91 1),(R u1 Z91 1)⟩,Z829,Z1647,(R u52 Z2601 52)⟩,⟨⟨Z400,Z3943,Z400,Z400⟩,(R u21 Z1080 21),(R u101 Z1935 101),(R u121 Z3036 121)⟩,⟨⟨Z546,Z4104,Z546,Z546⟩,(R (R Z1310 u28 28) u58 58),(R (R u106 Z2168 106) u122 122),Z3297⟩,⟨Z723,Z1537,Z2389,Z3569⟩⟩,⟨⟨⟨Z149,Z3862,Z149,Z149⟩,Z929,(R u106 Z1758 106),(R u52 Z2656 52)⟩,⟨⟨(R u65 Z449 65),Z3966,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1133 21),(R u37 Z1974 37),(R u57 Z3112 57)⟩,⟨⟨(R Z587 u44 44),Z4134,(R Z587 u44 44),(R Z587 u44 44)⟩,(R Z1367 u59 59),(R Z2221 u108 108),Z3323⟩,⟨Z774,Z1557,Z2414,Z3613⟩⟩,⟨⟨⟨Z178,Z3886,Z178,Z178⟩,Z971,Z1809,Z2806⟩,⟨⟨(R u106 Z492 106),Z4026,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u85 Z1171 85),Z2022,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z639 u5 5),(R (R Z4164 u56 56) u120 120),(R Z639 u5 5),(R Z639 u5 5)⟩,(R u85 Z1482 85),Z2329,Z3417⟩,⟨Z790,Z1579,Z2435,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3752,(R u65 Z62 65),(R u65 Z62 65)⟩,Z815,Z1609,Z2541⟩,⟨⟨Z331,Z3924,Z331,Z331⟩,(R Z1038 u116 116),(R u101 Z1891 101),(R u121 Z2938 121)⟩,⟨⟨Z522,Z4062,Z522,Z522⟩,(R u57 Z1242 57),(R u121 (R u106 Z2093 106) 121),Z3247⟩,⟨Z703,Z1518,Z2370,Z3517⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3820,(R u1 Z104 1),(R u1 Z104 1)⟩,Z898,(R Z1655 u92 92),(R Z2620 u59 59)⟩,⟨⟨Z404,Z3949,Z404,Z404⟩,(R u85 Z1103 85),(R u101 Z1939 101),(R u121 Z3040 121)⟩,⟨⟨Z551,(R (R Z4110 u56 56) u120 120),Z551,Z551⟩,(R (R Z1314 u28 28) u58 58),Z2185,Z3306⟩,⟨Z747,Z1541,Z2394,Z3575⟩⟩,⟨⟨⟨Z156,Z3868,Z156,Z156⟩,(R Z934 u81 81),Z1773,(R u52 Z2663 52)⟩,⟨⟨Z462,Z3973,Z462,Z462⟩,(R u21 Z1143 21),(R u101 Z1987 101),(R u121 Z3137 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4140,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R Z1389 u92 92),(R u37 Z2287 37),Z3331⟩,⟨Z778,Z1561,Z2418,Z3618⟩⟩,⟨⟨⟨Z182,Z3900,Z182,Z182⟩,Z982,(R Z1817 u97 97),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R u106 Z498 106),Z4033,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1193,Z2033,Z3198⟩,⟨Z647,(R u85 Z1493 85),Z2343,Z3433⟩,⟨Z794,Z1584,(R Z2459 u64 64),Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3706,(R u65 Z19 65),(R u65 Z19 65)⟩,Z804,Z1589,Z2476⟩,⟨⟨Z187,Z3908,Z187,Z187⟩,Z989,(R Z1840 u44 44),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u106 Z503 106),Z4043,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1214,Z2048,(R Z3206 u122 122)⟩,⟨Z660,Z1504,(R Z2354 u42 42),Z3447⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,Z820,(R (R Z1632 u28 28) u64 64),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z343,Z3932,Z343,Z343⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1908 37),(R u121 Z2943 121)⟩,⟨⟨Z533,Z4070,Z533,Z533⟩,(R u121 Z1268 121),(R u121 Z2109 121),Z3261⟩,⟨Z713,Z1525,Z2375,Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3833,(R u65 Z126 65),(R u65 Z126 65)⟩,Z921,(R u106 Z1749 106),(R Z2644 u116 116)⟩,⟨⟨(R u65 Z434 65),(R (R Z3957 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1109 85),(R u37 Z1959 37),(R (R (R Z3100 u92 92) u116 116) u122 122)⟩,⟨⟨Z558,Z4125,Z558,Z558⟩,(R Z1339 u122 122),(R (R Z2195 u44 44) u59 59),(R Z3315 u120 120)⟩,⟨Z761,Z1546,Z2402,Z3598⟩⟩,⟨⟨⟨Z164,Z3878,Z164,Z164⟩,Z954,Z1796,Z2773⟩,⟨⟨Z476,Z3980,Z476,Z476⟩,(R u85 Z1158 85),(R u101 Z1998 101),(R Z3155 u117 117)⟩,⟨⟨(R Z613 u108 108),Z4147,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1447,(R u101 Z2310 101),Z3351⟩,⟨Z783,Z1569,Z2426,Z3649⟩⟩⟩,⟨⟨⟨⟨Z35,Z3722,Z35,Z35⟩,Z808,Z1596,Z2485⟩,⟨⟨Z288,(R (R Z3914 u56 56) u120 120),Z288,Z288⟩,Z1001,(R Z1867 u116 116),(R u57 Z2925 57)⟩,⟨⟨Z512,Z4050,Z512,Z512⟩,Z1222,(R Z2058 u120 120),Z3211⟩,⟨(R Z670 u69 69),Z1511,(R u106 Z2361 106),Z3488⟩⟩,⟨⟨⟨Z87,Z3774,Z87,Z87⟩,Z824,Z1640,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z375,Z3938,Z375,Z375⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1932 101),(R u121 Z3027 121)⟩,⟨⟨Z543,Z4076,Z543,Z543⟩,(R Z1282 u81 81),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3293⟩,⟨Z720,Z1532,Z2385,Z3563⟩⟩,⟨⟨⟨Z139,Z3859,Z139,Z139⟩,Z925,Z1754,(R u52 Z2650 52)⟩,⟨⟨(R u65 Z443 65),Z3963,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1129,(R u37 Z1970 37),Z3105⟩,⟨⟨Z564,Z4131,Z564,Z564⟩,(R (R Z1364 u28 28) u59 59),(R Z2218 u108 108),Z3319⟩,⟨Z771,Z1553,Z2411,Z3610⟩⟩,⟨⟨⟨Z175,Z3882,Z175,Z175⟩,Z968,Z1800,Z2798⟩,⟨⟨Z488,Z4022,Z488,Z488⟩,(R u85 Z1168 85),Z2011,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4153,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1470,(R u101 Z2317 101),Z3408⟩,⟨Z787,Z1573,Z2430,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3746,(R u1 Z43 1),(R u1 Z43 1)⟩,Z812,Z1600,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨Z308,Z3918,Z308,Z308⟩,Z1027,(R u37 Z1879 37),(R u121 Z2935 121)⟩,⟨⟨Z519,Z4057,Z519,Z519⟩,(R Z1232 u120 120),(R u57 Z2076 57),(R (R Z3234 u59 59) u64 64)⟩,⟨Z683,Z1515,(R u106 Z2367 106),Z3500⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,(R u1 Z92 1),(R u1 Z92 1)⟩,Z883,Z1648,(R u52 Z2604 52)⟩,⟨⟨Z401,Z3944,Z401,Z401⟩,(R u21 Z1081 21),(R u101 Z1936 101),(R u121 Z3037 121)⟩,⟨⟨Z547,Z4105,Z547,Z547⟩,(R (R Z1311 u28 28) u58 58),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3300⟩,⟨Z724,Z1538,Z2390,Z3570⟩⟩,⟨⟨⟨Z150,Z3863,Z150,Z150⟩,(R Z930 u81 81),(R Z1761 u97 97),(R u52 Z2657 52)⟩,⟨⟨Z455,Z3969,Z455,Z455⟩,(R u21 Z1140 21),Z1983,(R u57 Z3117 57)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z4137 u56 56) u120 120),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1384,Z2222,Z3325⟩,⟨Z775,Z1558,Z2415,Z3614⟩⟩,⟨⟨⟨Z179,Z3895,Z179,Z179⟩,Z972,Z1811,Z2823⟩,⟨⟨(R u106 Z495 106),Z4027,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1180,Z2024,Z3186⟩,⟨⟨(R Z640 u5 5),Z4165,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u85 Z1487 85),Z2332,Z3418⟩,⟨Z791,Z1580,Z2439,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,Z816,(R Z1627 u28 28),Z2548⟩,⟨⟨Z332,Z3925,Z332,Z332⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1895 101),(R u121 Z2939 121)⟩,⟨⟨Z528,Z4063,Z528,Z528⟩,(R u57 Z1245 57),(R u121 (R u106 Z2096 106) 121),Z3252⟩,⟨Z705,Z1519,Z2371,Z3519⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3821,(R u65 Z116 65),(R u65 Z116 65)⟩,Z901,Z1656,Z2632⟩,⟨⟨Z405,Z3951,Z405,Z405⟩,(R u85 Z1104 85),(R u101 Z1940 101),(R u121 Z3041 121)⟩,⟨⟨Z554,Z4111,Z554,Z554⟩,Z1322,Z2188,Z3309⟩,⟨Z748,Z1542,Z2395,Z3577⟩⟩,⟨⟨⟨Z158,Z3873,Z158,Z158⟩,Z936,Z1774,(R u52 Z2667 52)⟩,⟨⟨Z465,Z3974,Z465,Z465⟩,(R u21 Z1144 21),(R u101 Z1988 101),(R u121 Z3138 121)⟩,⟨⟨Z592,Z4141,Z592,Z592⟩,(R Z1390 u92 92),(R u37 Z2291 37),Z3333⟩,⟨Z779,Z1562,Z2420,Z3619⟩⟩,⟨⟨⟨Z183,Z3901,Z183,Z183⟩,(R Z984 u81 81),Z1818,Z2849⟩,⟨⟨Z499,Z4034,Z499,Z499⟩,Z1196,(R Z2034 u56 56),Z3199⟩,⟨Z648,Z1496,Z2344,Z3434⟩,⟨Z795,Z1585,(R (R Z2460 u44 44) u64 64),Z3694⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
