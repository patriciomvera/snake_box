import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2696955 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125356405981236) (lf 57349) (lf 57349)) (lf 1417261) (lf 14966989007) (lf 62129789829168)) (node (lf 110512261177481) (lf 132504104607913) (lf 47834259308566) (lf 1153061709118619886)) (node (lf 118209782145171) (lf 16845873339) (lf 69825498701911) (lf 3309867)) (node (lf 125905692598437) (lf 117111478853765) (lf 56631426072614) (lf 3162479))) (node (node (node (lf 11074117765) (lf 123158187999296) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 1513271053890756624) (lf 679987)) (node (lf 1771031555610981269512) (lf 12550824083) (lf 123709622509769) (lf 3195139)) (node (lf 828750302635278472) (lf 12953559221) (lf 53332690051105) (lf 3211583)) (node (lf 56628540203047) (lf 1468229559387742214) (lf 132506789388457) (lf 105562780467216))) (node (node (node (lf 11208351879) (lf 131955623329876) (lf 11208351879) (lf 11208351879)) (lf 16040452263) (lf 8855446076609906966728) (lf 16577781975)) (node (lf 3422740499) (lf 30239992635415) (lf 6376087635) (lf 3326223)) (node (lf 120958896832652) (lf 1432179869768663086) (lf 9445746397716005126304) (lf 3244363)) (node (lf 1035923583082487942) (lf 44535120453641) (lf 15906676941) (lf 123155503644696))) (node (node (node (lf 79790579942186610048679940) (lf 139654083887216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 91880723694654925561987088) (lf 1744981) (lf 16846266589)) (node (lf 1237015) (lf 106115288703145) (lf 15101305051) (lf 3326241)) (node (lf 106113677861009) (lf 1153027620096901280) (lf 59380406452260) (lf 3293533)) (node (lf 128105521160357) (lf 8560262142083443753096) (lf 140203907735759) (lf 2080894)))) (node (node (node (node (lf 1204357) (lf 105565330604086) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 16040845519) (lf 132507192107217)) (node (lf 147337511018500) (lf 1466419) (lf 122609976631447) (lf 1148555360443678942)) (node (lf 963870385950048390) (lf 1548349) (lf 123710025195735) (lf 3244337)) (node (lf 125906229502117) (lf 125907840311429) (lf 9076870068535266394278) (lf 3309935))) (node (node (node (lf 1105927) (lf 139650862661696) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 132506252353743) (lf 2023635)) (node (lf 114910844559501) (lf 4094074931) (lf 123709622493337) (lf 3293443)) (node (lf 7969822190145161576584) (lf 1581245) (lf 53332622934048) (lf 3178821)) (node (lf 10847144912193109417990) (lf 118210990497927) (lf 1080992019110461608) (lf 125353990062096))) (node (node (node (lf 7305658333200028598407) (lf 126458199326806) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189333009) (lf 6107603027) (lf 8523833435)) (node (lf 14161240211) (lf 828762948696850582) (lf 16846135515) (lf 3277077)) (node (lf 53330676293657) (lf 1432213954629124142) (lf 6913040483) (lf 3178833)) (node (lf 26940786663433) (lf 43985364631560) (lf 1957999) (lf 139648178307096))) (node (node (lf 110510650499207) (lf 97318524493969) (lf 50583239802948) (lf 140754267504828)) (node (lf 47830433718279) (lf 864792845495992488) (lf 15101305045) (lf 3309861)) (node (lf 1351717) (lf 1613893) (lf 130307497435301) (lf 3318163)) (node (lf 8560081976655523119240) (lf 1794255) (lf 140203773452463) (lf 109962437656616)))) (node (node (node (node (lf 73733) (lf 123157516910646) (lf 73733) (lf 73733)) (lf 7315365933) (lf 1712209) (lf 9445818464107209818288)) (node (lf 13758472325) (lf 3959873587) (lf 8191327264458147414166) (lf 141304358904033)) (node (lf 18143619768329) (lf 1423171021246464044) (lf 140202833862863) (lf 3227955)) (node (lf 1026919682631049348) (lf 1026937276964839556) (lf 9076870067985174806694) (lf 3195259))) (node (node (node (lf 1543626759) (lf 125357748158536) (lf 1543626759) (lf 1543626759)) (lf 385063) (lf 114912724066449) (lf 2056371)) (node (lf 7674638256168252850316) (lf 103916265447589) (lf 1008925627905638552) (lf 3178761)) (node (lf 14698111123) (lf 1548461) (lf 123710025179297) (lf 3342661)) (node (lf 100616656707719) (lf 127008023044231) (lf 1941613) (lf 1245208))) (node (node (node (lf 40134925950983) (lf 126458870415456) (lf 40134925950983) (lf 40134925950983)) (lf 26941055115281) (lf 12470404365078758055954) (lf 2089211)) (node (lf 5704687635) (lf 1107986675685179542) (lf 14698569883) (lf 3277079)) (node (lf 1297089473536073752) (lf 4362477601) (lf 1876069) (lf 3293521)) (node (lf 26391030841352) (lf 119311039013061) (lf 69826438291503) (lf 1572928))) (node (node (lf 84122371432581) (lf 132503030849681) (lf 120960574963908) (lf 2089087)) (node (lf 10256632912558071889926) (lf 864792845361676440) (lf 1843421) (lf 3227943)) (node (lf 55528894308389) (lf 55531042021381) (lf 1062975421309026468) (lf 3309923)) (node (lf 385069) (lf 15906513101) (lf 1080995317645164718) (lf 125355600674856)))) (node (node (node (node (lf 565253) (lf 139650191573046) (lf 565253) (lf 565253)) (lf 12685025453) (lf 62128917192721) (lf 1007699)) (node (lf 113811198713999) (lf 12550840499) (lf 9076798001593970114710) (lf 17248821441)) (node (lf 101715631349911) (lf 12685107381) (lf 1144037465621479630) (lf 3277117)) (node (lf 56628003282983) (lf 56629748359175) (lf 132506789404873) (lf 83572547584016))) (node (node (node (lf 10134560903) (lf 117661971955796) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 132506252353737) (lf 1126035161941164210)) (node (lf 188435) (lf 103366241173668) (lf 1794139) (lf 3178765)) (node (lf 120957017735308) (lf 8523358263) (lf 141302345441489) (lf 3293511)) (node (lf 127005875364007) (lf 1035945575865442438) (lf 16175177957) (lf 105563317338136))) (node (node (node (lf 22541666230281) (lf 131956697071716) (lf 22541666230281) (lf 22541666230281)) (lf 35737416572945) (lf 14698602707) (lf 17114816699)) (node (lf 5704687621) (lf 101717107974297) (lf 53332555817045) (lf 3178785)) (node (lf 15100813465) (lf 141300197695665) (lf 59930162274341) (lf 3178845)) (node (lf 128104984289447) (lf 7969930299079227113608) (lf 1648386740300070958) (lf 1835104))) (node (node (lf 110511187370117) (lf 106114751766673) (lf 47834326425623) (lf 8523735135)) (node (lf 118207768879251) (lf 483355) (lf 1810637) (lf 3162411)) (node (lf 10773348923201055662084) (lf 117111747322053) (lf 56631493189671) (lf 3244397)) (node (lf 1433773) (lf 15906611405) (lf 62129856946257) (lf 100067638165556))))) (node (node (node (node (node (lf 155655) (lf 126455917625396) (lf 155655) (lf 155655)) (lf 3288703013) (lf 16040730831) (lf 62129789599792)) (node (lf 110512261243017) (lf 132503030800529) (lf 51682885550102) (lf 1153061709118619870)) (node (lf 118209782145159) (lf 12550824091) (lf 69825364451415) (lf 3326251)) (node (lf 99517145063557) (lf 125907571875973) (lf 60480052314150) (lf 3211631))) (node (node (node (lf 13221601413) (lf 125357211287616) (lf 13221601413) (lf 13221601413)) (lf 15906349229) (lf 123709085573321) (lf 67076786634802)) (node (lf 2951623176328392572936) (lf 837769598330101906) (lf 123709622509721) (lf 3227907)) (node (lf 972865490711134344) (lf 12953559221) (lf 53332689952801) (lf 3277119)) (node (lf 56628540137479) (lf 118211393167559) (lf 128108474212521) (lf 109960827043856))) (node (node (node (lf 11208417415) (lf 139652204838996) (lf 11208417415) (lf 11208417415)) (lf 16040452239) (lf 8855378520966094717072) (lf 16577781943)) (node (lf 10403111059) (lf 3691307031) (lf 8255168603) (lf 3178773)) (node (lf 1318945) (lf 1432213955031810102) (lf 9445746397715736690848) (lf 3260747)) (node (lf 1384489) (lf 44535120437257) (lf 15906676909) (lf 125354526933016))) (node (node (lf 79791760533807327459983364) (lf 91882494582086001678942224) (lf 6241820755) (lf 16846266557)) (node (lf 30238247673875) (lf 106115288703129) (lf 14832853205) (lf 3178789)) (node (lf 123705863905425) (lf 1153027620096835744) (lf 130307766132933) (lf 3342685)) (node (lf 128105521225897) (lf 2703450) (lf 140203907735727) (lf 98967321215016)))) (node (node (node (node (lf 1204359) (lf 109963377180726) (lf 1204359) (lf 1204359)) (lf 3020201997) (lf 14966972559) (lf 9445818464107210014928)) (node (lf 9731940485) (lf 3691421747) (lf 118211661586583) (lf 17249067249)) (node (lf 1253401) (lf 35738222026805) (lf 140202833862875) (lf 3260721)) (node (lf 125906229436549) (lf 125908377182341) (lf 8781695141208057757862) (lf 3342703))) (node (node (node (lf 1543577607) (lf 116561655005256) (lf 1543577607) (lf 1543577607)) (lf 3288719399) (lf 123709085573265) (lf 2023603)) (node (lf 6493974569610265067656) (lf 3557187621) (lf 119311307448473) (lf 3318163)) (node (lf 972878685320454280) (lf 12685058221) (lf 53332622835744) (lf 3195205)) (node (lf 100617059377319) (lf 127007083520135) (lf 1049465172316979368) (lf 126453501706256))) (node (node (node (lf 1122313) (lf 131955757547606) (lf 1122313) (lf 1122313)) (lf 62125695688745) (lf 5704933395) (lf 8523833403)) (node (lf 945853788618670227) (lf 1107986675685277862) (lf 14832853147) (lf 3326229)) (node (lf 53330676293649) (lf 1581121) (lf 194620404039779) (lf 3211601)) (node (lf 26940786647049) (lf 43985364615176) (lf 69826572574823) (lf 1376296))) (node (node (lf 92919001325703) (lf 132503030849705) (lf 990910679573217476) (lf 140754267373756)) (node (lf 47832447000599) (lf 864792845495992472) (lf 15101305045) (lf 3326245)) (node (lf 29140078370853) (lf 55531042054213) (lf 1062977070778040516) (lf 3342687)) (node (lf 8560118005452542083208) (lf 14631420108) (lf 131407143362735) (lf 116559507521576)))) (node (node (node (node (lf 2483101701) (lf 125356540198966) (lf 2483101701) (lf 2483101701)) (lf 7315234829) (lf 62128917192777) (lf 9445818464106941382832)) (node (lf 918828891648401540) (lf 3691405331) (lf 9076798002144061571222) (lf 141304358772929)) (node (lf 2214797321) (lf 106115557187765) (lf 140202699612375) (lf 3309875)) (node (lf 1368103) (lf 1630279) (lf 132506789404901) (lf 3219847))) (node (node (node (lf 2617434119) (lf 126457259802696) (lf 2617434119) (lf 2617434119)) (lf 7449468967) (lf 132506252353741) (lf 1859795)) (node (lf 7674638256168252850312) (lf 846777897163571364) (lf 977398781112287384) (lf 3211529)) (node (lf 119859250946194) (lf 4362559543) (lf 141302345474265) (lf 3162439)) (node (lf 127005875314855) (lf 963883583378350214) (lf 62129722662957) (lf 92369177608216))) (node (node (node (lf 22541666164741) (lf 131956428636256) (lf 22541666164741) (lf 22541666164741)) (lf 62125695672361) (lf 14430150867) (lf 2056411)) (node (lf 3556974597) (lf 1107986125593821334) (lf 16846119067) (lf 3293463)) (node (lf 1297089473536073744) (lf 35738221944865) (lf 59930162520133) (lf 3342673)) (node (lf 26391030824968) (lf 128107668906181) (lf 1648386740367253606) (lf 1638472))) (node (node (lf 92918464454789) (lf 106114751766697) (lf 120960776315076) (lf 69827243663455)) (node (lf 10256777027746147745798) (lf 499771) (lf 14832804045) (lf 3260711)) (node (lf 55528088969221) (lf 1459212463588810756) (lf 1062977070777794724) (lf 3342691)) (node (lf 483373) (lf 14832738501) (lf 1144046262788145326) (lf 126455112319016)))) (node (node (node (node (lf 4630814725) (lf 109964048269376) (lf 4630814725) (lf 4630814725)) (lf 15906250925) (lf 1513271053890756680) (lf 1007667)) (node (lf 113261375774854) (lf 12148170899) (lf 123709622509781) (lf 1157564758318907584)) (node (lf 119307280507017) (lf 12685107381) (lf 1144036915530088654) (lf 3309885)) (node (lf 30239321546759) (lf 56630687883271) (lf 132506789404841) (lf 1179664))) (node (node (node (lf 11208302727) (lf 123159530176596) (lf 11208302727) (lf 11208302727)) (lf 11879702671) (lf 123709085524113) (lf 17114783975)) (node (lf 221203) (lf 103366442524836) (lf 6376104027) (lf 3244301)) (node (lf 120958896832666) (lf 8523358255) (lf 9445746397716005191888) (lf 3342663)) (node (lf 127005338427527) (lf 1646665) (lf 132507057823949) (lf 109961363914776))) (node (node (node (lf 40133852274697) (lf 139653278580836) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446953) (lf 14430134419) (lf 16846119099)) (node (lf 1243022086067339268) (lf 106115288719529) (lf 191321466445914) (lf 3211553)) (node (lf 12953329809) (lf 141300197695649) (lf 59380406698052) (lf 3195229)) (node (lf 101716705222821) (lf 8560226109437932765320) (lf 140203907735783) (lf 1867876))) (node (node (lf 110512261111941) (lf 132504104607917) (lf 52232641372183) (lf 69827176546398)) (node (lf 100615582834823) (lf 1007675) (lf 1826911) (lf 3195179)) (node (lf 10773348927599370608644) (lf 125907840344261) (lf 61029808136231) (lf 3260781)) (node (lf 1532077) (lf 15906480269) (lf 62129856716849) (lf 105565196386356))))) (node (node (node (node (node (lf 141838207991812) (lf 131953475846196) (lf 141838207991812) (lf 141838207991812)) (lf 4094042157) (lf 14966972615) (lf 62129655382064)) (node (lf 7379382255801213173892) (lf 132504104607889) (lf 122610110881991) (lf 1153061709118554334)) (node (lf 819738705199775878) (lf 16845856923) (lf 1576329145255452762) (lf 3178801)) (node (lf 125906229469349) (lf 125908377247941) (lf 128108608413863) (lf 3244399))) (node (node (node (lf 13221798021) (lf 126456722931776) (lf 13221798021) (lf 13221798021)) (lf 15906218125) (lf 132505178595529) (lf 2056439)) (node (lf 2951695233922430500872) (lf 1482805) (lf 119311441666201) (lf 3252619)) (node (lf 972878685320454294) (lf 12953559213) (lf 53332555735073) (lf 3326271)) (node (lf 10846928735012546469894) (lf 127007486189767) (lf 132506789159081) (lf 116557896908816))) (node (node (node (lf 13355901063) (lf 123159664394326) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 1728595) (lf 16577650871)) (node (lf 14161207443) (lf 30239925518358) (lf 4501428942933745877018) (lf 3195157)) (node (lf 35736342700049) (lf 1432213955031810094) (lf 9445746396616225063072) (lf 3293515)) (node (lf 26940786663461) (lf 43985364631620) (lf 130307497500845) (lf 126454038577176))) (node (node (lf 79791760605864921497911300) (lf 91882494649641645491191824) (lf 5704933445) (lf 17248919741)) (node (lf 47830433718291) (lf 101716973658265) (lf 14832853205) (lf 3195173)) (node (lf 123708011454617) (lf 1153027619828400288) (lf 130307766132901) (lf 3211615)) (node (lf 6789194545579406164104) (lf 1695949) (lf 132507191861423) (lf 100066832859176)))) (node (node (node (node (lf 9798992004) (lf 116560447045686) (lf 9798992004) (lf 9798992004)) (lf 7315234853) (lf 16040714383) (lf 9445818464107210014896)) (node (lf 11611021453) (lf 3959857203) (lf 122609976533143) (lf 17249067233)) (node (lf 2214797335) (lf 35738221977645) (lf 123710025162959) (lf 3309873)) (node (lf 810742502202318980) (lf 954875284611965060) (lf 9076843046387410583718) (lf 3252619))) (node (node (node (lf 2617319431) (lf 117661166649416) (lf 2617319431) (lf 2617319431)) (lf 401455) (lf 132505178595473) (lf 2056419)) (node (lf 7674566190327676371080) (lf 4094074917) (lf 123709622395033) (lf 3326211)) (node (lf 155035032051730) (lf 12685058221) (lf 53332488618016) (lf 3227973)) (node (lf 96218610196615) (lf 127008023109831) (lf 1080992019110232232) (lf 131951059927056))) (node (node (node (lf 22541666164743) (lf 139652339056726) (lf 22541666164743) (lf 22541666164743)) (lf 62126769446959) (lf 6107619411) (lf 8255135803)) (node (lf 3556974611) (lf 1107986675685277846) (lf 14967070931) (lf 3162391)) (node (lf 1297071879269580816) (lf 4362575921) (lf 15504023779) (lf 3244369)) (node (lf 26391030841380) (lf 119310502125765) (lf 62129856897071) (lf 1474612))) (node (node (lf 110511187370119) (lf 106114751783057) (lf 120960776315090) (lf 137454792966332)) (node (lf 47832446984211) (lf 833265998702641304) (lf 15101305037) (lf 3162407)) (node (lf 55528357437477) (lf 46734143692805) (lf 1062977070778040484) (lf 3162467)) (node (lf 8560118009301034123400) (lf 14027432133) (lf 140203773255855) (lf 117659019165736)))) (node (node (node (node (lf 4630585349) (lf 126456051843126) (lf 4630585349) (lf 4630585349)) (lf 3984766962290204639244) (lf 53331750363153) (lf 9445818463007429755056)) (node (lf 148437156880390) (lf 11289668611578937106450) (lf 9076770979996205891734) (lf 17248952545)) (node (lf 17593863946248) (lf 12953559227) (lf 140202699579599) (lf 3178813)) (node (lf 30239724216359) (lf 56630687899719) (lf 128108608659657) (lf 3309947))) (node (node (node (lf 4764917767) (lf 131954818023496) (lf 4764917767) (lf 4764917767)) (lf 385039) (lf 123709085556881) (lf 1859763)) (node (lf 7674638256168252833928) (lf 103366442524850) (lf 1008925627905540248) (lf 3227913)) (node (lf 12684894363) (lf 8523358267) (lf 141302345474257) (lf 3211591)) (node (lf 127004935774343) (lf 1035941177416278150) (lf 200118633340972) (lf 98966247473176))) (node (node (node (lf 40133852209157) (lf 139653010145376) (lf 40133852209157) (lf 40133852209157)) (lf 35737416605713) (lf 14698586323) (lf 2056379)) (node (lf 5704458245) (lf 106115288719541) (lf 9224371956933029675162) (lf 3326231)) (node (lf 10805780625) (lf 35738154827808) (lf 59930162520101) (lf 3162451)) (node (lf 92919941079177) (lf 119310502109321) (lf 1648379043718676526) (lf 1736788))) (node (node (lf 110510650499205) (lf 97318390276241) (lf 1761367) (lf 8523833455)) (node (lf 10256777044238822162438) (lf 8254890043) (lf 14832804045) (lf 3309863)) (node (lf 55528894341157) (lf 1459221259681832964) (lf 1892455) (lf 3178861)) (node (lf 483375) (lf 15906480325) (lf 1144045712428351662) (lf 131952670539816)))) (node (node (node (node (lf 11074084997) (lf 116561118134336) (lf 11074084997) (lf 11074084997)) (lf 12684992677) (lf 1513262256791027728) (lf 811091)) (node (lf 1187857) (lf 12550856883) (lf 119311441764553) (lf 3162371)) (node (lf 119309428007063) (lf 1548475) (lf 1843297) (lf 3326269)) (node (lf 56628540153895) (lf 1468220762355195910) (lf 128108608430249) (lf 98965710602256))) (node (node (node (lf 13355786375) (lf 125358553464916) (lf 13355786375) (lf 13355786375)) (lf 16040468655) (lf 132505178546321) (lf 17114783959)) (node (lf 417811) (lf 1499191) (lf 6241869907) (lf 3211535)) (node (lf 990895282853200012) (lf 8523309111) (lf 8302034753247350751392) (lf 3162443)) (node (lf 127005875298439) (lf 44535120453701) (lf 16175177933) (lf 116558433779736))) (node (node (node (lf 40134926016521) (lf 131956831289446) (lf 40134926016521) (lf 40134926016521)) (lf 62125695639569) (lf 14698569875) (lf 17249034477)) (node (lf 1243039678253383684) (lf 106115288719513) (lf 191321265094740) (lf 3244321)) (node (lf 15100813457) (lf 869298094524989600) (lf 59380406698020) (lf 3244381)) (node (lf 97318121808009) (lf 8560262138234951729288) (lf 132507192058063) (lf 1884262))) (node (node (lf 92919001391241) (lf 132503030833297) (lf 51682885648454) (lf 141304358887647)) (node (lf 118207768879239) (lf 3959840795) (lf 53332690034775) (lf 3244331)) (node (lf 99517413531813) (lf 112713432342661) (lf 60480052543558) (lf 3309933)) (node (lf 1532079) (lf 8707854109071898083468) (lf 62129722499121) (lf 109963242962996))))) (node (node (node (node (node (lf 1106053) (lf 139650057355316) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 16040714439) (lf 141303419363565)) (node (lf 147335631970308) (lf 8855301943827497320616) (lf 119311441649815) (lf 1153061708850118878)) (node (lf 963853893275631750) (lf 1126003273486450842) (lf 1576329145188302934) (lf 3211569)) (node (lf 125905424130181) (lf 117111747289221) (lf 9076870068535266394310) (lf 3285391))) (node (node (node (lf 882795696314450053) (lf 131954281152576) (lf 882795696314450053) (lf 882795696314450053)) (lf 8707709976289488437388) (lf 114912858284177) (lf 2023651)) (node (lf 2951695242168969052172) (lf 33538661834789) (lf 123709622493385) (lf 3260675)) (node (lf 972878684850667656) (lf 12953559213) (lf 53332622934096) (lf 3350935)) (node (lf 10847144907794660253702) (lf 127008023060679) (lf 1080992019110461640) (lf 117657408552976))) (node (node (node (lf 13356032135) (lf 125358687682646) (lf 13356032135) (lf 13356032135)) (lf 35737416622121) (lf 5839167571) (lf 2056315)) (node (lf 12013756563) (lf 101717107859607) (lf 14967087323) (lf 3227925)) (node (lf 53328528744465) (lf 1432213955031777326) (lf 1859683) (lf 3342667)) (node (lf 22542605918217) (lf 40136872591368) (lf 1080994217999302828) (lf 131951596797976))) (node (node (lf 84122371432583) (lf 106114751783081) (lf 6241820741) (lf 140754267504860)) (node (lf 30238247673863) (lf 106115288604825) (lf 1810651) (lf 3227941)) (node (lf 123708011454609) (lf 9445602263833815416992) (lf 128108474179749) (lf 3244383)) (node (lf 8560118009301034123428) (lf 1794253) (lf 140203773452495) (lf 105564391079976)))) (node (node (node (node (lf 1089541) (lf 117659958689846) (lf 1089541) (lf 1089541)) (lf 4094009357) (lf 8781650092566125265038) (lf 8892402629997261095088)) (node (lf 13758505101) (lf 3557187603) (lf 9076798002144061571270) (lf 17249067201)) (node (lf 1677910025) (lf 1423172670715281452) (lf 140202833862871) (lf 3326257)) (node (lf 1026915284316102788) (lf 1026932878649892996) (lf 9076870068535266164902) (lf 3187075))) (node (node (node (lf 4764803079) (lf 123158724870216) (lf 4764803079) (lf 4764803079)) (lf 7449485359) (lf 123709085556937) (lf 2056403)) (node (lf 7674638247921714299016) (lf 32988906012708) (lf 1008925627905638600) (lf 3350935)) (node (lf 12550627475) (lf 1548469) (lf 141302345490649) (lf 3293509)) (node (lf 127005338443943) (lf 127007486173319) (lf 1080992018976014504) (lf 139647641436176))) (node (node (node (lf 40133852209159) (lf 125359358771296) (lf 40133852209159) (lf 40133852209159)) (lf 35737416605737) (lf 5839151123) (lf 1702429936633724986)) (node (lf 5704458259) (lf 9076626847213796245654) (lf 14967070875) (lf 3211543)) (node (lf 1297089471455625232) (lf 4362575905) (lf 15436906723) (lf 3260753)) (node (lf 22542538801160) (lf 119311039013063) (lf 69826572574767) (lf 1490998))) (node (node (lf 110512261111943) (lf 132504104607919) (lf 118761551708356) (lf 140753327849660)) (node (lf 47832446984199) (lf 864792845495894168) (lf 15101305037) (lf 3211559)) (node (lf 29139809902597) (lf 55530236715013) (lf 1044961022799544484) (lf 3195235)) (node (lf 8560118009301034107016) (lf 14832771277) (lf 1144046262788341966) (lf 123156577386536)))) (node (node (node (node (lf 303109) (lf 131953610063926) (lf 303109) (lf 303109)) (lf 11879686309) (lf 62127843385361) (lf 1007715)) (node (lf 96216999387271) (lf 12282405043) (lf 9076798002144061472918) (lf 17248952513)) (node (lf 88520954929289) (lf 12953559227) (lf 1008928926708973774) (lf 3244349)) (node (lf 25841275035655) (lf 47833655336967) (lf 128108608659625) (lf 3342715))) (node (node (node (lf 4765048839) (lf 139651399532616) (lf 4765048839) (lf 4765048839)) (lf 909359) (lf 132505178579089) (lf 1728691)) (node (lf 1204243) (lf 101167217918116) (lf 1008925627771322520) (lf 3326217)) (node (lf 103364831690892) (lf 4362526767) (lf 123709890896033) (lf 3227975)) (node (lf 100617059360903) (lf 1035945575462789254) (lf 200118431940652) (lf 100065759117336))) (node (node (node (lf 40134925950981) (lf 126459138850916) (lf 40134925950981) (lf 40134925950981)) (lf 62126769446957) (lf 14295916691) (lf 17114816731)) (node (lf 5704687641) (lf 101717107974313) (lf 1810525) (lf 3244315)) (node (lf 12953329817) (lf 141300197728433) (lf 55531981545509) (lf 3277139)) (node (lf 128104447402149) (lf 8560262142083443769540) (lf 1648386740367253550) (lf 1753174))) (node (node (lf 92919001325701) (lf 132503030833321) (lf 52232641470535) (lf 8523833439)) (node (lf 100615582834835) (lf 483379) (lf 1810645) (lf 3326247)) (node (lf 10773132750418941878276) (lf 1459221260487139332) (lf 61029808365639) (lf 3195245)) (node (lf 163831125229612) (lf 13758931085) (lf 1974385) (lf 139649252048936)))) (node (node (node (node (lf 13221568645) (lf 117660629778496) (lf 13221568645) (lf 13221568645)) (lf 11611185293) (lf 1513271052884049936) (lf 811059)) (node (lf 44532435656713) (lf 12282388627) (lf 119311441764505) (lf 3187075)) (node (lf 119307817394313) (lf 106115557138605) (lf 53332690051153) (lf 3162431)) (node (lf 56627600613383) (lf 1468229558448218118) (lf 132506789388489) (lf 100065222246416))) (node (node (node (lf 10134610055) (lf 126458065109076) (lf 10134610055) (lf 10134610055)) (lf 11745419407) (lf 132506252353681) (lf 17114783927)) (node (lf 679955) (lf 3691405351) (lf 8255152219) (lf 3244303)) (node (lf 120958896783500) (lf 8523276335) (lf 9445746397716005191840) (lf 3195211)) (node (lf 819750800968704134) (lf 40136939708425) (lf 16175177901) (lf 117657945423896))) (node (node (node (lf 40134926082057) (lf 139653412798566) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446929) (lf 981902380739747986) (lf 17249034429)) (node (lf 1243039680132431876) (lf 101717107875993) (lf 191321466445908) (lf 3277089)) (node (lf 15101075617) (lf 1153027620096901296) (lf 55531914428452) (lf 3277149)) (node (lf 101716168319113) (lf 8560262142083443769480) (lf 132507192058031) (lf 1966192))) (node (node (lf 110511187435657) (lf 106114751733905) (lf 51682885648406) (lf 9445881521099734106334)) (node (lf 118209782161559) (lf 12685107355) (lf 69825498701915) (lf 3260715)) (node (lf 95119098552453) (lf 125908377215173) (lf 60480052543526) (lf 3342701)) (node (lf 12483674284) (lf 14027448519) (lf 62129789829200) (lf 123157382692916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb42431c39508f9 0xfaa164c2c90c56 0xe1c25a82d18a26 0x2196238846d0702) (w 0x219422984550a2d 0x219614b82cc8a2f 0x11fa433c1830575 0xfdc0494869888e)) (q (w 0xc8417182b490d7 0x18f428a848e90db 0x21c61ca848290df 0x1a9437e833f03ed) (w 0x1622439c0050d46 0x171a43ac62b0c6a 0xfd415c818502fa 0x18bc33f48778c6e))) (q (q (w 0x115423648798c52 0x50417f813290f7 0x188423f487d8272 0x199c317846c90ff) (w 0x220e32886669103 0x221615c81df0569 0x12462488629092d 0x1bca24bc50d0746)) (q (w 0xb8c3f346f38f0e 0x15242be488785ca 0x1944347866a9113 0x22362dc88829117) (w 0x223e41488271046 0x1fd43fb888d0fe1 0x224e3c9873e9123 0x1f623bdc7870ef5)))) (q (q (q (w 0x1944335489582ca 0x2266191888a912f 0x19aa44dc6930a7d 0x22763468651065a) (w 0x227e41784ab1075 0x227c25684a91055 0x22860b287d0913f 0x157a024c3a90091)) (q (w 0xb7c40448a38c3a 0xb9c3f248a58fce 0x1ee2452c8a505ba 0x22943db87b305b6) (w 0x22a61d3858c914f 0x19ea455c3a70929 0x22be23e88ad8c32 0x221c3d982e10f71))) (q (q (w 0x22ce1bc846a9163 0x22d640d84ad1041 0x22de41b84ad10a9 0x22e63e984ad0fb1) (w 0x225a45dc6510cd1 0x55c3e848bd8d1a 0x230631582b4917f 0x7fa079c6cf01e5)) (q (w 0xb9c3e548c384e6 0xd9a463c7d1118b 0xfec33648c98502 0x233621c85449197) (w 0x135c467c5b10cd9 0x234e2dc866e91a3 0x19a2355c6ab0da5 0xb9c3f146d38c62))))) (q (q (q (q (w 0x1d12443c8870ff6 0x7dc1f187010ed2 0x235e0d882ce91ab 0x3246cc29b0569) (w 0xc8c33548db8752 0x7dc357870291bb 0x237e31f82cc8e07 0x157a470c1b10591)) (q (w 0xcbc33548e38c3e 0x239e32a81fe91cb 0x1fe2474c4f708d9 0x1f92475c7e305be) (w 0x23ae47582e505b2 0x23b61ee83ed07bd 0x19ba36ac6af0da9 0x11ca477c4f90b7a))) (q (q (w 0x32478c37909ea 0xcbc15a48f3853e 0xae431b847091eb 0x23e60c2837f11ef) (w 0x157a47dc28103dd 0x55c41048fd8a92 0x5643ec48ff82b2 0x240e2d8866e9203)) (q (w 0xd9a482c1590245 0xb3a483c2810d2e 0x1352484c6290c6e 0x13b429d490b8ca6) (w 0x243e31f82ce921b 0x7da488c289059d 0x6d40f647018e02 0x13c447249138b3a)))) (q (q (q (w 0x117409884d4922b 0x15242e5857c88bb 0x16fc13b8614922f 0x246e0ab812a9233) (w 0x247607e80f90019 0x1914167491f8fae 0x23d614b88f49243 0x248e07d80f70019)) (q (w 0x24962d2828103d9 0xd9a493c9231031 0x48a494c1570652 0x50c1aa492b80fe) (w 0x24be1bf856e925b 0x24c61f188930f05 0x1e62499c6510cfd 0x1e34351479980ba))) (q (q (w 0x24de00286fd126b 0x24e618d832d03fd 0xf8c00289350e81 0x24ee14582ae926b) (w 0x11f249ec78d0e81 0x17042b5493f8a02 0x250e2e0856c9283 0xa8615086550c71)) (q (w 0x7fa4a2c08f0159 0x11724a3c31d0662 0x5c42af49498ca6 0x1ab635786ac9297) (w 0x1cf2357c29b0195 0x2241f186b90f1e 0x11a430e855a929b 0x254614e8638929f)))))) (q (q (q (q (q (w 0x7fa4a9c1710399 0x111c23e4955853a 0x2566329863892af 0x7fa4adc4130a59) (w 0x3ac241495d8cb2 0x2586122835492bf 0x4524b1c25b03a1 0x1064295496581c2)) (q (w 0x25a61b5846892cf 0x124b5c4110a59 0x452351c6a50d46 0x17c1e346a580b2) (w 0x1ff41b5880092db 0x25c6381878a92df 0x143c187930d41 0xdac40549738baa))) (q (q (w 0x104430749759026 0x6e44aa82cc92ef 0x25e614b82b292ab 0xf224bdc1af03fd) (w 0x9fc1ae497d8826 0x24de49b81f692ff 0xf124c0c4150a59 0x1bf40fb49838826)) (q (w 0x1d063a083e28dfb 0x7fa4c2c31303fd 0x18c415c49878632 0x262e12d89529313) (w 0xa8a4c6c21d0569 0x10643d140c7818e 0x22c0a042a38826 0x264614482b8931f)))) (q (q (q (w 0x124c9c5c30ad9 0x120a34ec69f0d3a 0x13ec294469f81c2 0x265e0738114932b) (w 0x25c24ccc6510d01 0x19ec11b85d5066a 0x266e14582c492e3 0xad24cec38b0add)) (q (w 0x5c40e7499f8642 0x268e1c584729343 0x1fda4d2c05f1341 0x18e24d3c7ed0a02) (w 0x1f9a4d4c457053e 0x11024d5c8090366 0x55405580b3011e 0x26be2298492935b))) (q (q (w 0x26c618283030c71 0x1d924d9c04b0241 0x141e28383e31126 0x1202449c0830255) (w 0x9641aa49b581c2 0x26e612f879a936f 0x11ca4c2c31f1309 0x114c23749bb86d2)) (q (w 0x26fe30f855c937b 0x7424e0c23f0135 0x18742be49c380be 0xc841b049c58902) (w 0x18c410b82b2938f 0x19ea4e4c21b0cd2 0x1c08349cb8b96 0x17a40ff41078012))))) (q (q (q (q (w 0x86418a81fe939b 0x12524e7c36506c2 0x2746322810108b6 0x274e24c85310929) (w 0x275602f80590f45 0xc5618a832503fd 0x15fa192c3690ae1 0x1e4c39549d78a92)) (q (w 0xb3a4ecc74b0e57 0x17ca4edc045008e 0x18742c049dd880e 0x27862a6858893bf) (w 0x278e095801d056d 0x27961b2826f139d 0x15124f3c6170af9 0x7024f4c4ed085e))) (q (q (w 0xb2c166823901f6 0x27b603c812a93d7 0x17244f7c3930b21 0x27ce20b83ca93e3) (w 0x8e41b249f580ba 0x27e631882b493ef 0xe4c2c649fb8cd6 0x27fe0dc82ca93fb)) (q (w 0x28062a483950b01 0x19ea501c9df0901 0x18fc1654a058b92 0x28261b4855e940f) (w 0x11f2505c01d0575 0x19a2506c39513be 0xe542404a0f8b72 0x284e34c89149423)))) (q (q (q (w 0xaca50ac03d0b19 0xda41e54a178c6a 0x286e31a82b69433 0x28761b2823d0d01) (w 0x1250fc3f10a89 0x19042c646ad8d5a 0x288e2a685931443 0x1812512c05d0795)) (q (w 0x27dc1654a27882e 0x28a60de82ce93ef 0x28ae430825d0f5d 0xada21dc43b0165) (w 0x9041654a2d8316 0x18fc3288681145f 0x27fe32189fe9463 0xf7a519c39308f9))) (q (q (w 0x263415b4a358756 0x28de0c982c8931b 0x1a2251cc5cb0c01 0x9643d64a3b8b92) (w 0x8e41644a3d84b6 0x29062a48580947f 0x290e2d886470cd9 0x19ba522c63f10c9)) (q (w 0x28c449c4a478442 0xdfc0c74a31852e 0xec02080aa9493 0x20d412e87a29497) (w 0x293e274846c949b 0x16ee2dd837b0ad5 0x294618a823d1331 0xd92529c54d0b0d))))))) (q (q (q (q (q (q (w 0x7c2374a3f947e 0x1a0c2f1895c94ab 0x24f43964a578d0e 0x1a1a49ec37507c6) (w 0x63a342c6850c4a 0x21aa10fc021043e 0x1044e046878046 0x125e250849690d7)) (q (w 0x2912063c303018d 0x127c4de430385aa 0x2706171891a937b 0x2722489c06f1225) (w 0x190c4aa49c9865a 0xd5e1ab8a5092ab 0x12354c6a90009 0x1a9c00246a18d42))) (q (q (w 0x1a9e37c81f6800b 0x7da37cc6fb03ed 0x1c4414a41f78dfe 0xa5638982948df7) (w 0xf8a37fc73d07c5 0x1d0c1f147118e7e 0x1cf63a283e28e27 0x11421f1c74707c5)) (q (w 0x1d54228473f8eae 0x1d0e3b9854a88a3 0x152a3a2c76f0a95 0x1db42a547478ee2) (w 0x1d563cb864e8a97 0x193a3abc7910c9d 0x1e3c38f464f8f2a 0x1b363c786cc8e3f)))) (q (q (q (w 0x1cca376c78f0dd9 0x1e3c3c047338f1e 0x1a9e3c786a68edb 0x114237fc78f0dfd) (w 0x1e3c2a544518f1e 0x1b163c986c48a97 0x1d6a372c7930dc9 0x1e4c3bb475b8f26)) (q (w 0x1a863c986a08edf 0x1c4237cc7930df1 0x1e4c3a247118f26 0x1d5e3c987568e8b) (w 0x1b1a35ac78d0d69 0x1e3437346c78f1a 0x1bc63c686f08dcf 0x1cda396c78d0e59))) (q (q (w 0x1e3437d47378f1a 0x1c2e3c3870a8df7 0x123a7c7870e9d 0x1e1c0fb40058f0e) (w 0x1c4e3c3871283ef 0x1ce2397c7690e5d 0x1da43a847398ed2 0x1d863b487608ea3)) (q (w 0x1cf2354c7690d51 0x1c9c392473d8ed2 0x1b0639386c08e4b 0x1bda375c7270dd5) (w 0x1c9c35b46f78e4e 0x1b2e39386ca8d6f 0x1b8238ec7270e39 0x1c9c38746e18e4e))))) (q (q (q (q (w 0x1c9e4aa82c88e1f 0xaba3b4c1710ac1 0xfaa3b8c17111c6 0xe0400647738a22) (w 0x13a4236847308ae 0x263400e818e8eef 0x190c2c64781856e 0x1dca3c6c1b30f0f)) (q (w 0x88c33547738a16 0x18bc3c8c5c70f1f 0x2204236847307ea 0x6423cac4e90f27) (w 0x167448981eb042e 0xa6c15b4797836a 0x16941ef48e3830a 0x81c46a49138872))) (q (q (w 0xe5440149558aba 0x19443414a518ffa 0x113c1cb86a294b3 0x200a52dc47f0906) (w 0x20da52ec8050b96 0xada52fc85b06d6 0x298e14b8a618306 0x14ea3c8c7910ccd)) (q (w 0x115c0064a658852 0x29a602c81d294cf 0xd92535c171055d 0xda4238435786ae) (w 0xd5e1ab836094db 0x502537c14912b5 0x24d2538c2bb043e 0xf2a539c44b0892)))) (q (q (q (w 0x5a42af4a758826 0x29de234861d0576 0x239a53cc2210b8d 0x239e337866b0436) (w 0x29ee0cc819f126d 0xb2c0b481930399 0xad253ec29712f2 0x9b40ff4a7f8532)) (q (w 0x38c351427984f2 0x172c0ce857e9503 0x19242624a838a92 0x149429183e3150b) (w 0x155433a8622950f 0x2fc54386050c06 0x1c0c38086a90176 0x65415c8289067a))) (q (q (w 0x5a40b681730336 0x2ee08981d303a2 0x17ec1f186490cf5 0x18c43364a878a46) (w 0x23404782b90b8e 0x1cf2544c141043e 0x2a1c2938a8b89fe 0x2a1e19e87030e02)) (q (w 0x3d2546c19d13ad 0x1812547c0050da2 0xd22468c52d11a2 0xbcc548c6f90e42) (w 0xb4c24486389527 0x17240c985470d12 0x5b430081cd0aba 0x742244c6450b66)))))) (q (q (q (q (q (w 0x24d254ac1150586 0x191c3354a9781c6 0x2a6e33c852a9533 0x96c1aa4a9d8c06) (w 0x2ee05d87da953f 0x5cc0cd80cf126d 0x2a860e981d102da 0x2a8e16a80bb0f9d)) (q (w 0x29f2552c2790f3d 0x2a965528a7d8c8a 0x2a8c53f835d0176 0x2a12551c143028e) (w 0x1d0409684d909fe 0x13453986a30dae 0xcfc55080d5019e 0x2a9e3ed8a85867a))) (q (q (w 0x2a3a554c0050da1 0x74406a80cf0066 0xb543e74aab822a 0x2a92557c35d155b) (w 0x1e7a1acc35914fe 0xd6c53e8aa582b6 0x2a7420c8359155e 0xd663ea8aa3154e)) (q (w 0xf8c17c82fb0989 0x65453986ad1542 0x74406a80cf0336 0x29f629285230226) (w 0x1f8254ec7890bb1 0x25c0064aa18d1e 0xd661ac8aa0812f 0x2a8e39e877d0b6d)))) (q (q (q (w 0x1ab2553ca7308d1 0x45406a80cf01ce 0x14c02686ac955f 0xf8c558c0cf155e) (w 0x2ad62a986229567 0x1f5a55bc1950df9 0x1364234435986b2 0x29cc39883751573)) (q (w 0x17c5588a851566 0x2ec54a804d00a6 0x50c55683608177 0x136427f8528950b) (w 0x2af60d481cc9577 0x14c02680cf0d45 0x2afe55d87411556 0x1f541ac80bb150a))) (q (q (w 0x16c445d87e08177 0x2b063ed8a7d0c0a 0x1f84561c63d14b1 0xf8c26c852909f6) (w 0x2b1e26b8902958b 0x2a12564cab11589 0x7d41a34ac19582 0x2b1456487250686)) (q (w 0x188a1a1c34b1582 0x74416083478aae 0x1a12560c11503a6 0x19ac26b8a7d132a) (w 0x18042e486050ca2 0x25e24cac8bb0b62 0x8844ca880f05aa 0x22ec33583f90b8e))))) (q (q (q (q (w 0xd0c423884d0ca2 0xd643ea85f70176 0xd0e0a487d08177 0x17241448ab50c01) (w 0x130c1ba8689056a 0x1364294846909f6 0x2ac4539873107c6 0xad4026862b0826)) (q (w 0x130c06a83751582 0x1364224852908d2 0xbbc558873107c6 0x104c0e1810b057a) (w 0x6a41ce857c86b3 0x73437a87350462 0x15642a986a90d42 0x19b426b8469019e))) (q (q (w 0x2a4a4cac6010b62 0x1f3c1aa82970912 0x29cc4ca82370fa2 0x19c45558053009a) (w 0x1f6c32888d10826 0x5a415c44898686 0xd6424487d6932b 0x2ec328834311a2)) (q (w 0x2aec3f043598faa 0x1f82244cab107c6 0xd641a18489157e 0x74a05dc0bb0faa) (w 0x195433543598096 0x29f60fb87188913 0x8943434ab58622 0x19b40a084711512)))) (q (q (q (w 0x87c15c4abf89ee 0x2a22560c4f70282 0x51c544c79b09ee 0x2b160e185f70286) (w 0x2afe5608631157d 0x11b40ad849d13a9 0x114c0e184f7157e 0xdca560c5f7152a)) (q (w 0x2b262ad855d02e6 0x2b2e14b82d50569 0x2b145658ac10f9d 0x114c55f4ac18176) (w 0xe3a55fc5f70386 0xfd415c8acd804a 0x11b42388631093a 0x114c27b866b0cde))) (q (q (w 0x17dc28e869b159f 0x145a568cac10176 0x40c294800d09ae 0x125443789d109f6) (w 0x18e42a783a7091e 0x206c404849d052e 0x18f4229851d0216 0x5a414b82b88a2f)) (q (w 0x2a4c11881cd0f9e 0x2b4e1088ab49527 0xaec24e83f51599 0x13dc336846d08e2) (w 0x194422982bd05de 0xfd410085c695ab 0xd5433684711526 0x42c56a851709ee)))))))) (q (q (q (q (q (q (q (w 0x19c422985f70386 0x2b4432888d10826 0x1f5c05d8ac51582 0x8061fc866a8177) (w 0x22ca28bc3a310dd 0xcbc05d48b389e6 0x290e521867a8177 0x13641f14a938bfe)) (q (w 0xcf454387031583 0xf2a543c2530496 0xb12562c05f06d6 0x1d405a4ad18336) (w 0x1a3c1b14ad58116 0x296256bc7e10fa2 0x91456b4ad98d1e 0x17fa56bc14304b6))) (q (q (w 0x2a1c56b4adb8b62 0x1c943258340950f 0xfac21380b495af 0xb3203ac08b00ea) (w 0xb5447a4add85aa 0x1f44570c7cf15bf 0x2ec12d8a8715c7 0x2b8a543c32f0faa)) (q (w 0x56c3cd4ae384b6 0x96c3e84ae584ba 0x2aca572cae515cf 0x222c3f04ae99576) (w 0x2bb629684d715d7 0x1f74577c5e707d5 0x222c546867f09f2 0x13ec328863d0d1e)))) (q (q (q (w 0x136429487e10fb6 0x17ec55883e30972 0x96c3e88ae915da 0x2a1c3ea80bb15c6) (w 0x2a02543c32f0fae 0x2b8e1628a8181ce 0x5cc571829301bd 0x452571c6c7039e)) (q (w 0xa6c31c4aed80be 0x217c08286510a9e 0x123c24983a70752 0x1f5a578c453093a) (w 0x23a2543ca87157e 0x2b945434abf893a 0xc8c5734a878176 0xd8a05dc0bb150e))) (q (q (w 0x2b961228a878286 0xe3a573c15b06b9 0x11c4579c3f70046 0x12742364af58282) (w 0x2be6229881b15ef 0x74c2b0805306e5 0x2bf6148862295f7 0x5ec57fc6a90dd1)) (q (w 0x2c0e31e86889603 0x994383833d0df1 0x1c443834b05840e 0x2c2634b87de960f) (w 0x1c3c585c22d04c9 0x2c3610385b50efe 0x22ea587c1470292 0xcc34e4b118d1e))))) (q (q (q (q (w 0x33c2ac8115039e 0x107c234805901aa 0x1df437f87510892 0x2c4e29685b50eea) (w 0x2c3e1dd8207161e 0x50c3ef869706c5 0x2c560a487d1065e 0x2c5e55d8ab30f9d)) (q (w 0x1f8458cc6971585 0x13ec56f8b170fbe 0x2c6e388874a962f 0xaec15c829705dd) (w 0x45401981ce963b 0xb0c07a4b1f809a 0x107c02c8115039e 0x1435686d10ea6))) (q (q (w 0x33c58e8169163e 0x70c085832f162e 0x2c3c4a783710776 0x91458a852d0a52) (w 0x2c6c20f4b0f8176 0x16d43b78706962f 0x1f4a590c20704ca 0x2c34591c94f06d6)) (q (w 0x16d2586c1470292 0x81c592c6ff0eea 0x2c4c2248968964f 0x2c345918207164e) (w 0x73a586c0bb161e 0x1a5c5674b0f80a6 0x2a2619187d51512 0x2be2567c1470286)))) (q (q (q (w 0x2b3c0a4881d09ee 0x70c5444acf8776 0x2bd2544c1470286 0x207422984f7065e) (w 0x2a260a481431512 0x73c2a480370741 0x9940f9820312aa 0x1c443838735045a)) (q (w 0x175433d4af989fe 0x2554589c6170a92 0x1e0c13281f30406 0x1c12591c7110e0e) (w 0x2cae1328b298d4e 0x2a22596c0190ac1 0x2a2658681c3159e 0x2b3e32083a7091d))) (q (q (w 0x2cbe1dd84ff162d 0x2bc2598c2070b69 0x15243ea87e10c7a 0x1cac3b78b311592) (w 0xeec27d841f0e96 0x2cbc191810b1596 0x2cbe1d183ea95e3 0x22cc236849109c6)) (q (w 0x2cce4068453093a 0x641b986ad0e61 0x15840b98934966b 0x2e40738b25166a) (w 0x114c55f4b3789fe 0x16c45888843157f 0x1b0c06f4b398646 0x15840b98b3b8d3a)))))) (q (q (q (q (q (w 0x39c59b8b39166a 0x38405c8acb1666 0x2bc402c8251022a 0x14a427d82a50646) (w 0x124a578c3bb0a5a 0x2c5a59cc453093a 0x19145994b3d8776 0x20740708b371672)) (q (w 0x16412c8251022a 0xeec27d84ff167a 0x2cf634589329667 0x20643208b3f8bb6) (w 0x24ca5a0c817102a 0x2cfc3ee4b438bb6 0x2d0432287e10fbe 0x1dbc5988ac90a92))) (q (q (w 0x13ec20f874b0e56 0x7241624b3f8776 0x5cc5964b41822a 0x38c07386a1165b) (w 0x2cc4564861f1682 0x107c3a5872b0ede 0x2cfe1dd8b3f168b 0x20a4070863d1671)) (q (w 0x16412c8115103a 0x2ec5788b33167e 0x14a427d852d161a 0xdbc4b64af19512) (w 0x39c1f18af90d5a 0x2c5c02f81150172 0xd2c3e78af989fe 0x202a599c3231596)))) (q (q (q (w 0x10541288115166e 0xc8c5658b3300b2 0x206458c88169667 0xc8c27d8acb166f) (w 0x73c0b986ac967f 0x2c842da822b0efe 0x26425a3c34b040e 0x15744c8c62302d2)) (q (w 0x2d2e1b78b3a9693 0x5cc1d086ad0e75 0x15245a5856112da 0x141c26084c31692) (w 0x45405c80e7168e 0xc8c1528b4500be 0x2c6658c8836968f 0x293259fcb47167d))) (q (q (w 0x2cfc04e84151632 0x14a427d852d1666 0x1b5636a83e2949b 0x1c0a58ccb1f01ea) (w 0x91c599c3e3066a 0x1c141148264967f 0x24e25a3c6ff03fe 0x2cfc5a34b498372)) (q (w 0x80c58e832d0636 0x45405c8b1902d2 0x70c08587d300be 0x2be259fc4ff0176) (w 0x2be605d8b3f0672 0x2cfe12c84151035 0xa5c31c85db0a9d 0x194431e868b1266))))) (q (q (q (q (w 0x20dc4058b4788a6 0x25b25a6c8351056 0x3d458f80350ab2 0x81c2da87750d9a) (w 0x2d3e02f81150172 0x20a25a8c68b1585 0x20744138809168e 0x3d41b78aa8968f)) (q (w 0x45405c8b1f0ac2 0x1bec37e4aa980be 0x2d2442f46fb85ee 0x2d4e12089389693) (w 0x2a3c01a834712d9 0x130c55481730df6 0x91c12785070982 0x45405c8b4f168e))) (q (q (w 0x2ec1528b4d00be 0xd1e59f8af909f6 0x20da5a3c63d0d05 0x22ea5a6c83516a2) (w 0x20a434582291272 0x2d3e2d888271642 0xe844b6836f0d39 0x2d3c12385d7151a)) (q (w 0x16d43ba87330eda 0x45407380b9040e 0x2a3441245b580be 0x18f449985c90bb6) (w 0x2d3e41388290d16 0x2d2e05c8b4b0ac1 0x1aa45aac3330e01 0x93c5a5817316af)))) (q (q (q (w 0x39c2da8b4f048e 0x2d3402f81150172 0x293459f8af9068e 0x2c3405d82a515e2) (w 0x2a24296852909f6 0x40c080800c868f 0x17542a486228b6b 0x2a263a7841e949b)) (q (w 0x2bc64058b391019 0x107a57cc72f0e19 0x5a458e49d993b2 0x2ce601a8580961b) (w 0x8be117822b13ad 0x1ab259fc5490ab9 0x72c0b981150172 0x2ce60198b389697))) (q (q (w 0x15725a6c6a30e11 0x8b40e5861f1642 0x15825a7c1151682 0x1cc45acc3731662) (w 0x1de635186ad0ef2 0x217c2cc83a71441 0xd12510c861106e 0x15242ad4b5b85f6)) (q (w 0x6a402f81ce96bb 0x1a745a58b0e96bf 0xae2587c7750efe 0xc8c4bc4b619272) (w 0x14541f54b6385aa 0x22ec59b84c707f2 0x202440c83231116 0x202434b8816966f))))))) (q (q (q (q (q (q (w 0x1d7c06784dc96cb 0x2d9e3a087130d46 0x8b413281f30681 0x1c4c1f187230e1e) (w 0x25340514b698976 0x2e40b98a8f0062 0x94408a80b91632 0x147c25d8b6900b2)) (q (w 0x2fc22840318a42 0x1a7205fc463097a 0x2fc526494d819e 0xb543e84b198eda) (w 0x19ec17b8b1896d3 0x99459587050c96 0xb2a58cc22d0406 0x2da614b864516d2))) (q (q (w 0x2da40c98113039d 0x2c6605d81471632 0x2fc33d86fb1499 0x1c1432580b90eda) (w 0x72c1328b2b022a 0x2fe11682a50406 0x1cac37b8b5f06e5 0x2c8c3c1878b09b2)) (q (w 0x185c00c867b0baa 0x2c7c59f855d0ac2 0x2fe1168b21017e 0x2c723b6c45315ed) (w 0x219416a8a4d865e 0x38432281c30216 0xb4a57bc059022a 0x5a40e78b238326)))) (q (q (q (w 0x16408a80e115ee 0xa5c0188b19017e 0x2ec1a38b650c8a 0x39c07186a096bf) (w 0x99408a870716d3 0x2dae10181cb02e6 0x187c00c8a971681 0x2c7c593855d0ac2)) (q (w 0x25404480a2952f 0x1a8434e86bd0d72 0x2dac08a80e701c6 0x2a5c10181cb02e6) (w 0x2a5e290851f0976 0x187c2338b050ab5 0x7140e582c515c6 0x2da410182650e12))) (q (q (w 0x80c0b982650e0e 0xdcc1d083c895c7 0x1e0c3c4872b0e72 0x66c59684670baa) (w 0x73a582c2c50392 0x2c140888b418586 0x158430f86170cf6 0x2b8c5908b3f0aba)) (q (w 0x2b8e11681470a4a 0x19ec582c7850ba9 0x38c30b80190d46 0x2cfc2ae8561163e) (w 0x8b45908b6b169e 0x2b24233855a9643 0x1cc43c58b311626 0x2d040e28b4b161e))))) (q (q (q (q (w 0x45407380e31593 0x14ac5908059082a 0x2d7c1168a9715c6 0x2c3e1a380bb054a) (w 0x2c6440483231509 0x2c3c05d82a515c6 0x2a5a542c3470a42 0x2fa018c031045a)) (q (w 0x18c433540bf9642 0x2b8e1918a978572 0x1de257bcaf71012 0x1de6596856108ce) (w 0x2cc43ba86cd01e9 0x2bdc0b48b1f0ef2 0x45405c841509ae 0x39c56440f580b2))) (q (q (w 0x105408a80b901ea 0x8b429580bf00b2 0x2c3c1a380bb0062 0x12ec5994031950a) (w 0xc41278247068e 0x2cc4381877e817f 0x1b3626c80de81eb 0xcd40fb86c911aa)) (q (w 0x72c0b981150172 0x5241278247054a 0x1b2619a80f483ef 0x157459f861712e1) (w 0x2ec05f81f70d92 0xc41278247068e 0x1a2c34788268063 0x20a434b8860817f)))) (q (q (q (w 0x12ec28340bf817e 0x1b262338b3483ef 0x13723bcc3210575 0x119c1b9872d0eba) (w 0x135c1918aea8ebb 0x2a161a380310fa2 0x1f7a564c3a70b0d 0x152459c4aeb8d16)) (q (w 0x1b14366871095ef 0x205a362c41f0e96 0x2d22366c8190d16 0x191414b82d315d6) (w 0x1b361a58b1d0d9a 0x2662587c45308e1 0x2a5c1698b4916a6 0x2bdc3e78645052e))) (q (q (w 0x1b32589c0e1151e 0x2e40708a8f15ee 0x2ec0e1810b1626 0x5a4018834709ae) (w 0x72c08a80b902e6 0x2d62366ca850292 0x33c3a5872b0ede 0x7dc29586c5083e)) (q (w 0x1b1608a805300be 0x1bbc5988b3f0351 0x2e435686a10efe 0x1b1458f810f039e) (w 0xa940a48259048e 0x1dd437681a89627 0x15842af8b310a92 0x2c4c0298019039e)))))) (q (q (q (q (q (w 0xd1c05d86cd163e 0x2a1412381490062 0x38c0738b568d9b 0x91c0e58173022a) (w 0x119c59d4b13849e 0x1ab43bf8b310ac2 0x14ac4b68b449633 0x1d8426e84bb0742)) (q (w 0x2cc43ba877d0e66 0x640e78561033a 0x38c58c805301aa 0x1b345898b1f0d8a) (w 0xc41a380bb054a 0xc654282590292 0xf221a3c5b10ccd 0xa5c56e46c580be))) (q (q (w 0x1f4c3b687d48d9b 0x2a1605c8b3a8edb 0x1db256ec0250019 0x10541e5476d80be) (w 0x2c660dc82d29627 0x1f6a590c04d132d 0x5c0e740318062 0xd541798ab4968b)) (q (w 0x6a437b87309693 0x2c7c5548b3f15f6 0x2d240b68211039a 0x14c0e94aa986aa) (w 0x107c2954b4982e6 0x1d8426e8b4b8976 0xc4438c871b0e9e 0x114c24e88aa8e37)))) (q (q (q (w 0x17c02c871a8ec3 0xa940f8823103a2 0xa94554835505e6 0x1d2c5a5875c9553) (w 0x8442b08afb0e56 0x16438d8b4902da 0xa945548a9500be 0x1bba38dc35505e6)) (q (w 0x2c7c0d4872b8e22 0x5b410881cd167e 0xa9426c82f3156a 0x1c54026894c8ebb) (w 0x1d740f883111556 0x2d241aa82f3054a 0x1d7605d80310e36 0x5b410884670ac1))) (q (q (w 0x2c8400287190622 0x2d2438d875d019e 0x2ec152835505e6 0xcc542471b8062) (w 0x1db43aec1d1022a 0x1db626b82a51692 0x74a366c6450d99 0xc43b6494d82d2)) (q (w 0x2a1658681d28edb 0x1e7c552828506c5 0x2b2c190881716ca 0x2a5a54ac32100b2) (w 0x25341908b6316ca 0x2ec3e884d7152a 0x4ca38dc71b0062 0x63c54ac13f0012))))) (q (q (q (q (w 0x9bc0ff4aa5843e 0x1364559871a9553 0xc841b1471b8eda 0x23942df86551552) (w 0x1f7c19086970cde 0x135c38d83430286 0x13ec248471b8176 0x70c0858a848edb)) (q (w 0x206431e8af0950b 0x1c4435084ff01c6 0x1582559c0e109f6 0x1a8c3a64af182d2) (w 0x13402c841f019e 0x3841c9876c8e9b 0x11a40198a728edb 0xdac06a811503a2))) (q (q (w 0x27641b94afb80be 0x15841188ad293b3 0x1c62569c2f3039a 0x2b4c0b683111512) (w 0x2a1402c89d905e6 0x2d2415283550612 0xc405d87d10a5a 0x17c3ae49d98e36)) (q (w 0x2d2415289d9150b 0xa943ae49d98062 0x64c5618a208ebb 0x188c16285470a92) (w 0x130c05f80bd166e 0x1c4455984ff0982 0x107c3a584fb0d42 0xd2c5a48059009a)))) (q (q (q (w 0x1d72510c3231596 0x14b42948a211692 0xa945a489d9150a 0x1d7638d80310176) (w 0x24ca4ecc5470abd 0xa2415a4a218bc2 0x25404480a0950b 0x74c0e8816d032a)) (q (w 0x107c35e86b900b2 0x33c3a986a10d3a 0x28606a8ab11642 0x14b4050874d1555) (w 0xc405d8afb01aa 0xfaa018c75d0e36 0xd0c01840a187f2 0x1e6c1428b148e37))) (q (q (w 0xc438d81470fbe 0x1a2c44b40318176 0x1c6e0708b228177 0x1c02018c0310fb5) (w 0x16223a6c247049e 0x1f5a3aec5df0372 0xb541af40318062 0x2aae04d80ae9513)) (q (w 0x2ace328868b0d05 0x11a2561c4530931 0x19543364ad38892 0x2c561d6859095f7) (w 0x175258fc19d039d 0x11142344b238f12 0x12742298ace966f 0x161c12081fe959f))))))))) (q (q (q (q (q (q (q (q (w 0x16fc31686550b1a 0xe3a5a5c66f0cd6 0x24236846f07e6 0x2d4e32a8668969f) (w 0xf1a5abc5df0b1d 0x5b42b04b5986d2 0x2da6316858696bf 0x2ae25b5c4ff0e81)) (q (w 0xcbc54b4ab98892 0x9ee13d8aa896db 0x1262554c4150a55 0xd9a5b7c0e10726) (w 0xe9c2484b71850a 0x23b41c883dc96e7 0xf7c00f83d696eb 0x2de61c883d696ef))) (q (q (w 0x2dee1d481030921 0x5025bec45b0019 0x13cc4414b7f811e 0x24e415a4b818b7a) (w 0x87c31b82b89707 0x2c4e02d8b12970b 0xe725c3c3f5071d 0x68c1624b89806e)) (q (w 0x1bf43548a811717 0xa243114b8d8e02 0x2e463c185d6971f 0xb2a5c9c25506a9) (w 0x144c2474b958356 0x2e661068176972f 0x4ca5cdc4070769 0x1b440784b9d8186)))) (q (q (q (w 0x51c5544b9f800a 0x64c07082c89743 0x2e9621185429747 0x325d3c4050771) (w 0x1a644e34ba980da 0x2eb631f89989757 0x11ca5d7c6950ccd 0x16e43334bb189d2)) (q (w 0xd5e31f83569767 0x492514c6431451 0x28fc4e74bb581fe 0xdac1e349cf8d26) (w 0x2ede01e83b4947f 0x2ee624984950a1a 0x124a50ac03b1429 0x38423f4bbb81fe))) (q (q (w 0xd5e3478356977b 0x27925dfc68f1331 0x104c2954bc18d2e 0x2f16038812a9787) (w 0xc525e3c4190c09 0x10642964a1d943a 0x942b3818e9793 0x49401c812a9797)) (q (w 0x29261c08a48979b 0x2f3e34e872906e9 0x19b25e8c98d031d 0x192c46a4bd38b86) (w 0x64c4ef886297ab 0xe5443880e10592 0x29de1b58a7693bf 0x15b25ebc4130a4d))))) (q (q (q (q (w 0x111423f4bd98a9a 0x2926524847297b7 0x2f7619484f71115 0x2c925efc0eb08fd) (w 0x3a43564be1841a 0xf8c52d8be381ca 0xda42354be58e82 0x1a0c517895c97cf)) (q (w 0xdac2af4be98d0a 0x129c1bf846a97d7 0x29262538a4897db 0xada4f9c05b13e5) (w 0x8e40e04bef9492 0x2fce274866e97e3 0x23225fac0eb0901 0x1dc09548c985c2))) (q (q (w 0xad414d8adc97ef 0x1a125fcc4710576 0x12a42364bfb8bc6 0x2ffe1c0847297fb) (w 0x1a54600c43f0a81 0x179c1d285869807 0x61415d4c058c76 0x176c33f4c0785ca)) (q (w 0xbd457e4c098c76 0x302e048887c95fb 0x303628684230a79 0x1a12607c6411591) (w 0x1252608c5e10a22 0xca43374c138c82 0x305e1408928982b 0x22aa60cc083024d)))) (q (q (q (w 0xca433548ab8c82 0x61417082ba9837 0x307e2b48470983b 0x19b2610c37f08dd) (w 0x2ddc5bc4c2389ee 0x3096328891496f3 0x1252613c42b0a85 0x14a2614c493080a)) (q (w 0xfcc2374c2b8292 0xeb44374c2d88da 0x123c0228492985f 0x30ce1fa85c69863) (w 0x14ea61ac5b90ad9 0x45261bc41109f6 0xb9c0f64c3980b6 0x12744594c3b80d6))) (q (q (w 0x127c4744c3d88a6 0xb8c4e34c3f88a6 0x287e50f866e9883 0x310e34c81650a7d) (w 0x1852622c42f0a79 0x61415b4c478502 0x312e1bf84729893 0x30825a9c5b916a5)) (q (w 0x15342b74c4d88ae 0x242e284890a989f 0x48a628c69911b9 0x195c26a4c538096) (w 0x18bc3334c558a16 0x315e1f683f108d6 0x180a62cc07907b1 0x30c262dc25f082e)))))) (q (q (q (q (q (w 0x96c3014c5d88b2 0x318622d88aa98bf 0x2d23c0c0830f01 0x234a21bc437011e) (w 0xcbc5074c63865e 0x17943064c658ca2 0x1b420083d898cf 0x48a634c0fd0922)) (q (w 0x12ac6254c6b80da 0x31be22c849298db 0x4a2638c6330ad5 0x5640924c7380da) (w 0x19b42d8860498eb 0x31e634a88d298ef 0x2f0263dc64505a5 0x1a2c3334bc185ba))) (q (q (w 0x175a63ec6510b72 0x13a42354c7f8466 0x13a434688829903 0x32160d982ce9907) (w 0xb3a643c3e70a31 0x19144d74c898c6a 0x322e14b82b6935f 0x28823c0c781024d)) (q (w 0x1d4437a4a218a22 0xb5c15a4c8d8842 0xb5c0c28c8a991f 0x324e43f82c49923) (w 0x124424983b116f9 0x23c09c4b7d8c82 0x2e449b4c9589de 0x325e19b82c50666)))) (q (q (q (w 0x32660c282990565 0x1832461c2671185 0x19bc4a385df04d6 0x327632182ca9937) (w 0xee264fc4470901 0xf5c1f08407007a 0xf5e31d85868773 0x16242c586410765)) (q (w 0x328e25d83e29943 0x25423b0c6410ec1 0xcfc46a49518c86 0x940c64ca5867a) (w 0x160411981a4831b 0x15343c64ca78afa 0xf24088852a9953 0x32ae0a5879a8223))) (q (q (w 0x2bea656c1490f61 0x1ab257dc1ff128e 0x1aba657c0d101b2 0x11644854cb188ae) (w 0x10bc1f5490b89c2 0x13dc4204cb38846 0x13941f54cb581ae 0x11645cb4cb789ea)) (q (w 0x12ac0954b978c7a 0x1fc2574cb98106 0x124265dc121024a 0x15c265ec0ff0946) (w 0x165c65445c58b8a 0x18b419486689953 0x3bc5688178997f 0x1c0437e86a90dce))))) (q (q (q (q (w 0x287431889f69983 0xb743498361062a 0xdc24049f78c7e 0x235a50ec0ef058a) (w 0x143c65e48d78206 0x298e16b8a62997b 0x11fa4f0c1b913c1 0x171c33448ad915a)) (q (w 0x6244c94cc389da 0x114c24e8c20998b 0x176c31d8998998f 0x16c4184866c9993) (w 0x14b4302835509ae 0x332e12f84190296 0x2d5a564c54d1591 0xffc6504b57835e))) (q (q (w 0xc4c64c4ca18b16 0xef42934ccd85c2 0x334649885d6999f 0x3ec669c06b0241) (w 0x335e1bf847099ab 0xd82466c4ad1199 0x336e1948cd985ba 0x33761fd82250b8d)) (q (w 0x12ba449c4ad1125 0x337e09281210106 0x19aa670c62f08e1 0x20c0914ce389ee) (w 0x339e200854499cb 0x30aa674c6490c45 0x190c4f04c2b8a02 0x33ae31f8bbe93c3)))) (q (q (q (w 0x18d424189f11159 0x190c16482cb01c2 0x5241aa4ced8a02 0x2b1e1848ac699df) (w 0xe32630c0f918c1 0x10cc30a4cf1804a 0x12944554cf38b7a 0x287e2768a1e9157)) (q (w 0x33d6229849b149d 0xe3a67bc32911dd 0xb744f24cf987ee 0x17f62fe8b3093cb) (w 0x3132664c68b1991 0x12946304c4d8956 0x33de34b8cf698c3 0x303262bc3ef18ad))) (q (q (w 0x191446b4c0d8942 0x31963458c6491af 0x312264ac15d1929 0x166c5ab4c4985ca) (w 0x335616f8cd496af 0x1dda43dc4e310f5 0x2fc4474777894e 0x1e5e0038796911f)) (q (w 0x27da559c63f1565 0x57c4e749f782ae 0x2fa631f8be8939f 0x326a5f7c98d17dd) (w 0x189c2c74c9b8b36 0xa6c624458b8b16 0x2d3e22b8b4e8b1f 0x252a3cbc06f0f2d))))))) (q (q (q (q (q (q (w 0x13c46314c498a92 0x2a5c3178c1e99f7 0xcbc27b866b0cde 0x184c2f283ea983f) (w 0xe3c0f081db07a2 0x941fa818f0b8e 0x11b423882b503fe 0x18c432a86530442)) (q (w 0x239454b866f0c5e 0x1eea0edc4f7065e 0x1da21e8c9d50f32 0x1e663b88969158e) (w 0x19bc4eaccdd0281 0x2e459c893699fb 0x734157822d05e6 0x33fe0ce828b058a))) (q (q (w 0x33fc0e68205055d 0x73c008819d0516 0x5c467fc549033a 0x1bf42d985d69a03) (w 0x1340e74d038f0a 0x1a344994d05833e 0x30063488c009a0f 0x2392684c19d0589)) (q (w 0x19ba685c65309ce 0xfcc6784d0d87ea 0x34466578ac09a1f 0xe5422780e50901) (w 0x150421c84b29a27 0x159c1c74d158a7e 0x3268bcc2d004a 0xe542be4d1980d6)))) (q (q (q (w 0x29b268ec5491a37 0x11f41e28d1f888a 0x194431f86389a43 0x16fc196866e9a47) (w 0x138427683ea9a4b 0x10e4253853a9a4f 0x34ae01985829a53 0x1d1c1cb85cb0902)) (q (w 0x18741f1873d0d5a 0x34be01681a49a5b 0x1d9638887650a09 0x1262698c4d70a59) (w 0xb12699c63d08b2 0x176269ac0ed0526 0x1b0c06d4d378466 0xb9466f4d398d3a))) (q (q (w 0x34f6101817a9a77 0x35406b80cf1601 0x17c0e881cf0406 0x34fe07c81249603) (w 0xada6a0c0eb1925 0x60c3bc4bd197a2 0x14043f04d4385c6 0x1f7a6a3c7d71a8b)) (q (w 0x17a42c54d499786 0xa6c61d800c9a97 0x30ee13382e3056a 0xad414d81ad0019) (w 0x17a43444d4d85c6 0x14a427d8d471a9f 0xe3c1fa866c9aa3 0x50c6a884d708e2))))) (q (q (q (q (w 0x353461d85a706ba 0x127c2558d4304ce 0x18dc318862b183a 0x7fc1718321056a) (w 0xaec0be82b50532 0x241a61dc32105c6 0xc8461d815705c6 0x35366a385289877)) (q (w 0x1f626a8c1ad03c9 0x35440ff4c3b9876 0xa6c006806b1186 0xaec15b831f0626) (w 0x270218fcd4305c6 0x354661d831f03aa 0x171c07e8b111a99 0x1ac4928143024e))) (q (q (w 0x341c784d7179a 0xa6c616846f08da 0x350c17182b50c6e 0x5f40c287d91876) (w 0x351a18fcd51063e 0x18bc31484fb0d06 0xc7e190831e924b 0x273631d89cd0b21)) (q (w 0x30ee20c84151069 0x34e2673cce70a7d 0x350e07580ed01de 0x15026a6c4f10cd9) (w 0x149a6a8c43309de 0x180a6a9c4bd0982 0x32026aac22b0466 0x81c5514d578936)))) (q (q (q (w 0x1cfa6acc5ff0c06 0xa5c64744c18982 0x10c02384908e7f 0x356e2d988d4991f) (w 0x140c33d4d5d8aba 0x1cec1cf4d5f8c92 0x358e28188d49ac3 0x10d46b2c42b07d5)) (q (w 0x35a631984709acf 0x35ae35486f5034d 0x1374389c7130ebd 0x131e26385188ebf) (w 0x692564c5951591 0x25ca6b6c6a90dea 0x25ce431893f072e 0x15340d985970b11))) (q (q (w 0x25de12289769adf 0x4fa6b8ccaf07c5 0x240108d738266 0x35d634e86b08043) (w 0x2bfc0bc4d7780ca 0x1bf437881a495ff 0x35ee20986029af3 0x13e46bec4e707d5)) (q (w 0xd54199874c9aff 0x360e209893c9b03 0x15fa6c2c15b06c5 0x361e0ce82c50c3e) (w 0x116c32281010925 0x34361f98d0c9b13 0x362e0f6801d03cd 0x5026c6c6310ccd)))))) (q (q (q (q (q (w 0x2192112c2250446 0x3fc4d74d8f85b2 0xabc00b8afe935f 0x88c10d836295ff) (w 0xe5c65787429b23 0x5d41574d93872a 0x365e252892a9b2b 0x1d026ccc0b91a71)) (q (w 0xb645164d9b89fa 0x32163218c849b3b 0xe046cfc4ab08e5 0x27be0c989ee9b43) (w 0x35ba6d1c1930b21 0xf41d94d6f8c86 0x369e0b881d29b4b 0x36a62c480470b0d))) (q (q (w 0x36ae3a08737073d 0x7426d6c19d1401 0x51c5e44daf833a 0xc960b483249793) (w 0x1a7a6b0c6ad1ac1 0x164434fc2d30726 0x18845fa4db18c86 0x6342b54db3858a)) (q (w 0x19dc311418d8ada 0x36de076847e9b6b 0x7425dfc63b177d 0xb745da4db980ba) (w 0x4a607f8128976b 0x2f426ddc1550245 0x15025e8c29705b2 0x114c6ab4dbd89d6)))) (q (q (q (w 0x36561868d949aaf 0x28242384dbf9af2 0x370619b88d49413 0x4826e1c2970595) (w 0x5c0bb4dc58106 0x824108855c82ef 0xc2c18687029b8f 0x372e03f83de9b93)) (q (w 0x3736146828f14f5 0x31226e5c4a51b95 0x1a840794dcf86d6 0x35d66ba806281e7) (w 0x280e1cd80ef1405 0x74a6e8c0ff0591 0x2edc0914dd380be 0x29ec0e64bb7892a))) (q (q (w 0x375e0688b9e9bab 0xed26ecc4770c45 0x173446a4ddb808e 0x377e15683549bbb) (w 0x104c1ca81110905 0x104c28085268223 0x378e0668b8c9bc3 0x257a6f2c1690ae1)) (q (w 0x14044ef495f8a02 0x157c5cc855a9bcf 0x37a606689349733 0x37ae356873106ed) (w 0x37b60b6824f03a5 0x157a58dcb1b0841 0x29026f7c17306e2 0x2d326f8c19f0736))))) (q (q (q (q (w 0x98e1318055009e 0x1a8a5a6c05f0795 0x21a26f9c6fd0336 0x4344344df581d6) (w 0x37e616b88649bef 0x17fa6fdc0450765 0x1bf26fec603040e 0xb46d94dff8d6a)) (q (w 0x1bba6d9c0eb005e 0x1c02700c1a70df2 0x381619d8e03866a 0x3812703caf7193d) (w 0x1740e98e0982d6 0x13c460a4e0b84b2 0xdac3b84e0d8d32 0x272c30b857e9c1f))) (q (q (w 0x8dc30146178b96 0x384e27e83e29c23 0x280a70ac0ef0d45 0x8dc2bf4e178346) (w 0x66c3544e198462 0x30662528c189c37 0x228a70ec2110c09 0x129467248a386d6)) (q (w 0x388606c86a29c3f 0xbc711c03703a1 0xd46cc4e25873e 0x111c434847d1b33) (w 0x440b981d29c4f 0x38ae07786ac9c53 0x1c02716c68d14b1 0x1aa411882f30412)))) (q (q (q (w 0x3a41aa81d103a6 0x11a2717c10d021e 0xe6c3568ca3179e 0x111c71788690902) (w 0x38c612d80cf01aa 0x2f8c356839b0901 0xdd425d8ad29c67 0x327a569c73107c6)) (q (w 0x67c1cd81d10056 0x38d617b8294993f 0x38bc43484c30e81 0x38d431180cf01aa) (w 0x35422386a90d46 0x327e2a48c9f019e 0x215217ec2fd0989 0x175c4eb4e359566))) (q (q (w 0x1e2c5988b3f038a 0x1aa4701822f0efe 0x37c4123824f1c66 0x1a542788b6c9c07) (w 0x38de17b862296db 0xf8a389c71309b5 0x38ee2238e399c66 0x12c2703c39b1c0d)) (q (w 0x38f61ee83db0872 0x7325a1c6431685 0x38d44084e3f8462 0x327c12d8e029c6b) (w 0x3541528c9f888e 0x1347114e03819e 0x388e5f186ad0902 0x43c0e882310351)))))))) (q (q (q (q (q (q (q (w 0x390e1cf84809c83 0x38bc2238e250901 0x3542238e230e76 0x39044344e45819e) (w 0x1a841f186ef0976 0xdac4b4896d072e 0x3542238e231c8a 0x2db43ec4e45819e)) (q (w 0x21a408781cf02d2 0x5a45b68e349c8f 0x3814721810f039e 0x1bbc0d48e4709f6) (w 0x1ab435086a90e76 0x93c06780d5088e 0xd4408a4247848e 0x391412380e9009a))) (q (q (w 0x1ab43a98420848f 0x2b141b5896d072e 0x17dc06780d5048e 0x1f7a123ce4504b2) (w 0x21a47178ac584b6 0x390271ac0cf01aa 0x3a435086ef158a 0xe5c25d8b669c83)) (q (w 0x391606a844712d2 0xdc0e7832f1619 0x12047228d61009a 0xd2c08584471c82) (w 0x91c71a80cf01aa 0x35464f42479c06 0x13643a04b0d819e 0x1a8c6cd8c9f8a52)))) (q (q (q (w 0x3582701c14901d2 0x120408a804d00be 0x2c340a484471c06 0x33c06a82a5048e) (w 0x34d449a42478f96 0x5b459f4b0d833a 0xcdc19c8d030dfa 0x37c454686a30666)) (q (w 0x3547228d609a07 0xd440e84e03819e 0x380c590819b009a 0x2fd406a80cf1a06) (w 0x1f2c0758869088e 0x26442af4247848e 0xa524c8c467097e 0x20a217ec61b05fa))) (q (q (w 0x340e27888bd1426 0x1f4456f85291021 0x188c32386491a06 0xa94197899105fa) (w 0x1aa471d810d088e 0x39412385491bde 0x209a17ec86901d2 0x194405d866d15b6)) (q (w 0x8ac0d449919052 0xe7a56dc1cf03a6 0x284c4088ac112d2 0xae458e8b630c62) (w 0x1cec23e810b065e 0x2b6c0b4844717c6 0x39406a86a10dde 0x21a407482fd021e))))) (q (q (q (q (w 0x20443288a1285fb 0xcbc3e88acb1032 0x38ec5b1c4fd0a06 0x91c2a48def019e) (w 0xdc0e74d0385fa 0x3a402684811c6b 0x1bbc0878ada9c77 0x38ec70186a10902)) (q (w 0x390606780d5088e 0x1a0a722c2470fa1 0x204428088190d1e 0xae431586311426) (w 0x391427d8adf065e 0xbf46818e4102d2 0x284e390834485fb 0x1a8411b86790522))) (q (q (w 0x6746f88a8d058a 0x33c06a80eb10d2 0x1be46b18a129a07 0xa440e8816d045a) (w 0x66c50e804d1c76 0x111c5fa8d031c06 0x91c17e80eb10d2 0x1a644fd42478f96)) (q (w 0x345467e42fd8646 0x27ee0af869909e2 0x19b4509c6470cf5 0x33ee34a8cfa9a07) (w 0x345642d885510c2 0x380e68a88bd0fb1 0x5ec0e881f10351 0x38ba720cadb1a7a)))) (q (q (q (w 0x3a435483350e9a 0x7c41a44e2f81ca 0x1f62722c17b03e6 0x38bc1978e0309e2) (w 0xe543e88c9f1c62 0x1a8c37786e91c82 0x43408786a10d52 0x3ac12382a501aa)) (q (w 0x11f443480e901ca 0x1a643ec4c9f888e 0x38be34988109c07 0x21a40758ae1193d) (w 0x327e5f183e295c3 0x1a8c718cd9b09b5 0x354067869d0eb2 0x1d32723c4bb01d2))) (q (q (w 0x391c5704e49866a 0x96412d84209c8f 0x1b143e88e4503a6 0x327c6cd8bcf0a06) (w 0x1d2c39086a308f6 0x3a435086a90dd2 0x391c23482a501d6 0x3545708247088e)) (q (w 0x1f62722c10f019e 0x2d8c64f4e4782be 0x2b84722834b01d6 0x34f471d4b6381aa) (w 0x388e3758e230d5a 0xf8a71dc5790c45 0x91c06a80cf1c46 0x2b8425d8447054a)))))) (q (q (q (q (q (w 0x392e19c87d09c8b 0x3902726c64f0c45 0x1a8435486ef0dd2 0x17c1ca83971c9f) (w 0x140c1f14e5195a6 0x388c72884809ca7 0x394622380d5019e 0x1d340e98169056d)) (q (w 0x1aa431182890522 0x17c1ca83970e86 0xce428284c315a6 0x1f4472882bd05de) (w 0x1dac57084810216 0x3540678b631c46 0x394622382a5048e 0x52408a805f06e9))) (q (q (w 0x388c3988e510fa2 0x91c06a80cf16c6 0x111c7228469054a 0x33c7118ca29c8b) (w 0x394622382a501aa 0xa94711873106e9 0x29272ac44708d2 0x1c0412881d30416)) (q (w 0x141426186230522 0x39040ca80951ca6 0x1b6c37786e902a6 0x1a843548b010d7a) (w 0xef41cb81150e86 0x11a472a805f072a 0x388c3b584811ca2 0x111c15280d5019e)))) (q (q (q (w 0x34f40e840a58696 0x8dc1a24153839e 0x2c0610481d28417 0x388c7228e130149) (w 0x2b8406a80cf16c6 0x1f2c12382a5088e 0x91e2bd8952814b 0x81453eca7d061d)) (q (w 0x2d8e06b87cc95c3 0x1aa414a40a5814a 0x27ee19489fa852b 0x194c259842307d5) (w 0x19ac2a0853f0b82 0x1a642788e0d0652 0x1a3461244b382be 0x30963da87c10f92))) (q (q (w 0x291269ec0a50f61 0x5644664e2385b2 0x390628583ea919b 0x3916171832114e1) (w 0x22f2728c2d911e9 0x243a72ac7e1065e 0x1aac078490f85b2 0x24d272cc6f51caf)) (q (w 0x97420e4e5b86da 0xc8c34c83669cbb 0x2b2c71788189cbf 0xb8c47f832106c2) (w 0xb744e74e2f8696 0x38bc3ff88070ff2 0x38be7288808939f 0x2062730c19911a9))))) (q (q (q (q (w 0x1a2c4724e639ca2 0x1f7c3288e631ccb 0x264619789909ccf 0x1f34722c1571c89) (w 0x21b614b886c9cd3 0x1ee251bca370c2d 0x39143d84e2f9c5e 0x39ae0de858c9c8b)) (q (w 0x2bc2736c6250599 0x2bc63378a970b62 0x74a5a2c0111689 0x1d32737c011002e) (w 0xd405c8e6f1cae 0x1f4419a8339173e 0x11f401a80b9014a 0x245272bc869088e))) (q (q (w 0x194440889158d1a 0x39c414b890e9ce3 0xb4a739cc251cc6 0x64c7394e758c7e) (w 0x389c0088017039e 0x18a739c86901c2 0x1a545784e77814e 0x21544308d15065e)) (q (w 0x22f405d885295e3 0x39bc12d8af1065e 0x1f4423384d71c4e 0x1f22578c0a51cae) (w 0x39943e34d159cc6 0x96c68a8e670ca2 0x1a6417189289caf 0x2b7c16188110f6e)))) (q (q (q (w 0x39963778ada9cc7 0x39bc0e782451cc5 0x2947138011002e 0x2bc61528af110d2) (w 0x2eaa731c035173d 0x1edc40882e302ca 0x92437e4e6795be 0x11f400c8d989cf3)) (q (w 0x3666223886908d2 0x2bc41528e7b814a 0x39f606c8dd695e3 0xc3a73fcaf10f99) (w 0x3a062b087710422 0x375a741c5df0b21 0x21a4223847d006a 0x364c6744dd781b2))) (q (q (w 0x344223836b1cb6 0x15842fe81d29d0b 0x12fc3118d9302e2 0x3a1423483cb09b6) (w 0x49409088b50096 0x1dfc3b1844711fe 0xa2c1748339195e 0xd40708af1057a)) (q (w 0x39fc434844708fa 0x29469e8e7f1cfa 0x21a4223847d006a 0x641b58e4e8bfb) (w 0x1da45638770916b 0x2f0442c4ac788d2 0xe5456d4af19026 0x3645cf4e4f877e))))))) (q (q (q (q (q (q (w 0x74c0538d749d0f 0x83e102820f1d13 0x35843ccc36b0f31 0xdd2745c17119fe) (w 0x36465787311d0a 0x5ac4394e8d8516 0x1d0c54c862290e7 0xc3c10281cd033a)) (q (w 0xcf443982af0612 0x3a2c746846909ae 0x1a8c38b8dd70516 0x1a6406c80d1195e) (w 0x111c23e8035014a 0x39fc2fe834b10d2 0xd473e45fd8fb2 0x38be71787fa9533))) (q (q (w 0x6455c86d501e1 0x111c23e80351c4e 0x2d0236ac8690172 0x389c5a0c011002e) (w 0x1b5643480a50daa 0x8140e645fd8bfa 0xabc19c82c3061e 0x1a8c38b833d10e6)) (q (w 0x375c14580ed01b2 0x11f401a80a50bfa 0x1d1a2fec869088e 0x3a2e1ca8e7f8e7a) (w 0x1804031841b014d 0x1cf472640a783a2 0xca44044e8d9d16 0x94c12586fc9d1f)))) (q (q (q (w 0x9461288e789d23 0x283a73cc4f1109d 0x13c44174e93928e 0x16e42cf85729d2b) (w 0x3a6627888529d2f 0x3756186830b1ba9 0x73a74dc4f11041 0x1bf4128822b1aea)) (q (w 0xb743da4e9d8d46 0x22d2181c3030592 0x99245ac395077e 0x17fa051c41b0146) (w 0x732051c0a31cba 0x3a1a72eca7b1d3a 0x11f401a80b9014a 0x3232743c869088e))) (q (q (w 0xf2c56d825904b6 0x389c00880171cde 0x2e7a45ac395116a 0x11f401a8adb8172) (w 0x3a7e4348447191b 0x1e7425681631255 0x39cc3ff87b50ffa 0x22d474f8e6f04b2)) (q (w 0x2e407085fd014a 0x21a4223847d006a 0x273c3d848b59d0e 0x3842fe80a50fa2) (w 0x22d645a8e8710d2 0x12fc495c3330ea9 0x111c0b88d930c46 0x2adc0e649cf8516))))) (q (q (q (q (w 0x193419b8cc0956f 0x364c23486231cb6 0xa2c3568447139e 0x325a4e7c16b02e2) (w 0xbd43aa4c97833a 0x3644e74e73897e 0x2ada4e7c0ed01de 0xabc186830b0e9a)) (q (w 0x1a8c4e78ab78516 0x3b407780d90d52 0x12fc17d8754939f 0x3a1e11681d08eab) (w 0xf8c3268cc1032a 0x5ac3aa8469077e 0x74a3aac28b088e 0x11a41028e9f877e))) (q (q (w 0xabc17a8e73061e 0x188c14584470eaa 0x1c5c223828b1b26 0x383c1798e80861f) (w 0x273c187817106d6 0x36435187170d5a 0x29a187c0ed01de 0x8d411b80a78112)) (q (w 0x1a8c35d86ad0ea6 0x29a11ac6a10d66 0x25417d86230aee 0x1ab43a982351982) (w 0x1acc35186bf0d76 0x29e6b0819d0d42 0x15dc051c0890145 0x330404a82fb0c46)))) (q (q (q (w 0x16dc053822d0396 0x1aec356877f0ea6 0x5446b087090d7e 0x5ac64b86a30dba) (w 0x29e2238d610516 0x72e10282f31d39 0x67405381cd055e 0x3582053c28b1ac2)) (q (w 0x29c0b8823599fe 0x1afe19b86fc814f 0x29406c830f014d 0x1f7a053c0ef01da) (w 0xb8c3e6430f911a 0x1c5e17d86228e13 0x11f405380a51c4d 0x17f445a8869088e))) (q (q (w 0x29e45a88691682 0xd46888ccf08d1 0x1d56223886908fa 0x111c23e80351a21) (w 0x2bc43e1488d90d2 0x3645e748b59046 0xd444684690172 0x1d54434844708fa)) (q (w 0x31f44024755814e 0x36024e7c8071002 0x1cf4292862305ea 0x36ac1e58e8d1d16) (w 0x273c72b82c1033a 0x74c0e7847d04b6 0x389c0008011002e 0x17f4052844710d2)))))) (q (q (q (q (q (w 0x119c05384d909ae 0x226468a42c18eaa 0x201c18187f885eb 0xd9a17ace2f05ea) (w 0xc843d882e302ae 0x91405f89cf0fa2 0x389c008801703a6 0xc0c53a8daa8607)) (q (w 0x11f40c982f5033a 0x40088017039e 0x111c4348e2701c2 0x1d5423384d9014a) (w 0x17f405384d70582 0xb043aa8e7a8583 0x201c56f88188583 0x21840ab89e485eb))) (q (q (w 0x398a181c7c91032 0xd406c80d1046a 0x25a40b8847d10d2 0x111c05280a7111a) (w 0xb8c15d42358582 0x8d436a80a68583 0x8d631f8a58814f 0xd9e3288bb3102e)) (q (w 0x17f6346868b10a5 0x1b563ed8aeb06cd 0x19ba3aac4fb09ae 0x15042f18609128e) (w 0x39e431f81591a0e 0x213c3e1881310b2 0xe5c72d46098bfa 0x8743138a56939f)))) (q (q (q (w 0x16e42cf8e970ad6 0x3a4a4f2c651141e 0x91420886110bc6 0xcc01581d10792) (w 0x16e4328847b173e 0x1bbc1558e4e95e3 0xe5c26186a10c46 0x2bc424089cf1b26)) (q (w 0x13ec22389e51d2a 0x3a641b480d101b2 0x13ec2fe860906ce 0x2bc44e784808c13) (w 0x111c34589e50fa6 0x27963ef836909f6 0x11a430484fd0fb6 0x34406c84470eaa))) (q (q (w 0xfaa304c0a5014e 0x2ebc21487558ca6 0x1a540ac8d510a82 0x351c42a4af189e2) (w 0x216c43085b915e2 0x29423a86090f92 0x2332304c0a709f6 0x1f4c3ec88cd89e2)) (q (w 0x2d060178e3495e3 0x1f7c1b58af10f61 0x2bc622385fd158e 0x1a2c3e78b430fb9) (w 0x366c3518df11687 0x36457887df09f6 0xac0e74af181a2 0x29457880a6999f))))) (q (q (q (q (w 0x2b1c4668a5e95e3 0x333a563c5510d2a 0x2d065a084810066 0x215427e8ccf926a) (w 0x2bc43e48861158e 0x18240b880d901a2 0x182605380a5088e 0x1441e48e0b0841)) (q (w 0x24f4657874b139e 0x3641f1873d0e22 0x1c4c2344ac781a2 0x29c2808503158e) (w 0x35c2563c4470c12 0x140c56381711682 0x2b1e05384470c12 0x296445d863f1d1d))) (q (q (w 0x1f443ed83030b72 0x205a578c0bf09f6 0x2184429882713ee 0xc0c41449f78f8e) (w 0x27de57889f68607 0x1f6c26b89e508d1 0x13f427d84470daa 0x364068830313ee)) (q (w 0x1a5c4104303817e 0xca446949e58d2a 0x15c24fbc7d10fb6 0x32bc5a08169197e) (w 0x39e474d85b907c6 0x11a41b4844713ee 0x111c4f289f709ae 0xc0c28085030fbe)))) (q (q (q (w 0x32bc72986088607 0x2b1c18181711682 0xc0e05380a5088e 0x1f3a304c63f0d05) (w 0x1f824fbc7e1046a 0x27dc3ec8ac78d1a 0x12ec38949f789f6 0x148c551860495e3)) (q (w 0x2d040b582ad06aa 0x111c12d83e3195e 0x38245a04cbf89fa 0x140c1f1873d195e) (w 0x29c2238cbf13ee 0x18fc56c49f78606 0x7341538622997f 0x1a3c34c88549a23))) (q (q (w 0x13c444b4d158fa2 0x354656c863f1d1e 0x1f2440c816519b5 0x336e3e887d91aa2) (w 0x336a6a8c4f10a7d 0x1f4266dc4fb1a2a 0x1f3a705cd470d1e 0x389e56c8e0f8c7e)) (q (w 0x393e6a38e358fa2 0x29423a8cdb09f6 0x358a4fbc9f7014e 0x744311824b0c96) (w 0x144019816b0556 0x273c65784811682 0x111c49e8d2d07c6 0x336e06880d90a06)))))))))) (q (q (q (q (w 0x336c696caf108d1 0x27dc0538501088e 0xa3c35649f78606 0x16cc1468e5c99b7) (w 0x152459f84c30c46 0x2e7c2408d6107c6 0x32bc06880d906d6 0x395e22381711682)) (q (w 0x395c23484bb1c61 0x34465786a30ec6 0x27dc0b88b4101b2 0x29c05284470606) (w 0x27de07684808607 0x188c70484c31255 0x2adc0b58c970e86 0x34435186a9195e))) (q (q (w 0x364223828b143a 0x160c11b85d69257 0x188c6c98747033a 0x111c14584c315a6) (w 0x1dac2824c978f16 0x1a142b7885a8ed7 0xbcc15781691a2a 0x160c2e485cd068a)) (q (w 0x1d1c2ba819d0b5a 0x17dc1dd8d930a8e 0x130c64b8ad30c46 0x1aa465784fb0ed6) (w 0xda406880050e46 0x32bc72984470516 0x136e25d84da868b 0x1d8c495834508d2)))) (q (q (w 0x287406c80a7195e 0x366c18184470516 0x36405380d10d46 0xc0c223828b143a) (w 0x3a240e480a2868b 0x1ae420d820f0112 0x2142044c69d0e0a 0x1a0c31d866b09e2)) (w 0xa38ca2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(16,8117549280517546090629),(24,8412530502476195242009),(36,64987179143083960426365063),(58,65893984345899656381866117),(68,1132363839672443502201434058117653785526109082954917275731970393948164),(75,788210208870621316),(80,130306960736462),(81,9445881505702677889120),(82,92364815900697),(83,756656420283916329),(93,140203907580092),(95,141295700803648),(99,100067639189659),(121,3172948079714691497988),(122,4132561596759448862764),(131,117657945956485),(136,34155954870293305093595161),(148,65289927187904618030112904),(169,88255274414892394825711620),(187,1315079681447624741),(198,71335183677961894102401192),(229,1460484534958567172353773292011524),(237,140752790921397),(251,69275608653910),(256,1153058959466799292),(261,1432213958185975866),(271,125355601207437),(274,130306893258912),(279,56631627227183),(282,140754602934455),(291,33551491978487742350098473),(296,1783457341564592145),(305,18610672678221916912980718385530798089),(316,106115355779217),(317,132504104681649),(330,17531416866987303042596868),(336,1108009767241474195),(337,900799097895395409),(352,869298094323564697),(356,101167352037526),(360,1148540514956067020),(378,1144020416680345652),(382,1013430875390935221),(385,6198497868666859069481),(391,1153061707709120624),(394,12953559214),(399,8265100717857529208985),(402,1062975421307985957),(417,105559626096665),(418,6198556416563606888489),(419,140754267373677),(427,1148524020201087136),(428,75319768064036),(435,77380661326260234275913782),(476,591805464962424588981524570308),(488,900803498021822473),(491,9408911461862038323398),(497,3342426),(539,8892253978219376681096),(541,68009493737162027396350088),(552,14351972260597132320786),(558,1126021967399051411),(580,140752253845691),(584,999917878962077846),(587,1013428127551529110),(601,69219305207687468799238296),(608,14757823148216879308818),(611,1144037465621504206),(621,191321466462301),(643,69275608629334),(651,9408812373322977894601),(677,213861857525859),(709,1071984270166769830),(711,1031423831812808851),(730,118209782145156),(733,8892375604550803497161),(738,8449626711987856973988),(766,141304357847136),(772,1153061709118423223),(779,572019281996005414),(807,1819523526945357882),(834,140754603065566),(835,108313439240333),(846,213856219611140),(847,74356280534697630130487383),(848,216055242866692),(849,218254266122244),(850,184665178586136593),(851,213858904293420),(852,222652312633348),(853,3318039),(854,224851335888900),(855,945855437886111891),(858,3252489),(859,3350793),(863,1783461190459383852),(864,3350799),(866,360328107062009881),(867,3252501),(868,418874352394715142),(869,3350805),(870,968380035039142038),(873,140753327587507),(874,9408839397662943641654),(880,3350817),(882,3219749),(883,3252517),(885,3350821),(886,3186983),(888,3252519),(889,3285287),(891,3350823),(892,216057927548972),(893,1992482575181888716818),(894,217707194990636),(895,3186778),(896,222105241501740),(897,224854020571180),(900,106115288473652),(901,3285297),(903,3350833),(904,3219546),(905,6443212890),(907,53881573171250),(909,1107986125592780823),(910,3350845),(911,3187007),(914,3350847),(915,1040432681274671254),(917,2416730),(918,3252549),(919,3318085),(921,3187015),(923,3252551),(924,3318087),(926,3317850),(927,103366375415977),(928,3244122),(929,224307217989731),(930,216060880781411),(931,222108194734179),(934,1819489987478298665),(935,3285329),(936,3318097),(938,16846012620),(939,1769983931044282426),(941,3219805),(942,74357830281905344559374511),(943,6241861716),(944,1040449725718405270),(946,69275675779162),(948,486444289657053225),(950,972895723387936791),(951,3219821),(952,454900949786730537),(953,140202833862860),(955,123709353959558),(956,106115221594276),(957,3285357),(960,564565947324812474809859645590),(963,8560329705973257527462),(966,8560329705973257527465),(967,1153058959466922157),(968,9445858997602831007948),(969,9445813955008950632661),(970,9445813955009286176981),(971,69823878703367138647023751),(972,77374979080490209713233961),(1073,463922444504809545),(1074,1107986675685302422),(1075,846777897163497605),(1076,51682885672982),(1077,13825794191),(1078,106115154485401),(1079,9408812373322977894598),(1080,463922444504735766),(1081,2576009637333004807194080471728132),(1082,1071984270166614182),(1083,72544293883936524698296489),(1084,1153061708313116883),(1085,14698610901),(1086,990911775527551116),(1087,51682885394454),(1088,1153051261744644309),(1089,140754603049180),(1090,846776247694729353),(1091,833250047998459944),(1092,60480052568134),(1093,140202498072764),(1094,3579091739797755699253),(1095,8117432152837407408192),(1096,77379369779402713531711528),(1097,8301940157860812161177),(1098,106113677860960),(1099,140754602918076),(1100,140202498072757),(1101,77077323035185857238147232),(1102,1148541614803034285),(1103,977365238222061640),(1104,123705863905344),(1105,454910297179234340),(1106,833250047998476328),(1107,833201119059836952),(1108,74357498236005668642955430),(1109,8523364151435908554902),(1110,572017632124526614),(1111,572017632124526662),(1112,833265441161150488),(1113,972894631594926281),(1114,68914675180595588157063192),(1115,9371923354684687646792),(1116,119307280056392),(1117,140754603049148),(1118,140202833838268),(1119,10805780544),(1120,135802304004277),(1121,106115355779241),(1122,106115288473640),(1123,101715093749800),(1124,77380144655277889508679840),(1125,1126020866880536717),(1126,1153054010859135129),(1127,137453718962285),(1128,75564800210646127786459168),(1129,1153054011127726268),(1130,49481915940908),(1131,7932928714643804070023),(1132,103366442524819),(1133,968384434159108228),(1134,1153058958325850293),(1135,1148519072331612310),(1136,828762948092739719),(1137,1031425481885687955),(1138,140754267373749),(1139,1153042463503818926),(1140,14497259730),(1141,833250047327371304),(1142,8560262140434176327816),(1143,140753663271100),(1144,118761551667401),(1145,100617327526020),(1146,12349530293),(1147,8117526766917590098084),(1148,69219120699707186621096105),(1149,72846340790327503502999688),(1150,56631627382820),(1151,88520954478656),(1152,10805780576),(1153,140752253845613),(1154,1013428673683046536),(1155,8892199941622528811168),(1156,950360688727212182),(1157,123709756727450),(1158,9445746397715736690893),(1159,77075773324012987813666966),(1160,9076626847212990808115),(1161,72846082639502610793832584),(1162,140204511600821),(1163,572019281996062790),(1164,9445818460806795600041),(1165,972883634733392008),(1166,118207768879236),(1167,84122774044758),(1168,7932928714643804045462),(1169,100615582834820),(1170,1153039166511784031),(1171,9371635123209427206198),(1172,1153027619828400281),(1174,88515048603696),(1175,8560320698775009566884),(1176,3006554),(1177,1153061708850118878),(1178,49479231258628),(1179,2140029502323630850052),(1180,12685058222),(1181,32989040255012),(1182,450409445592702980),(1183,572010484829143110),(1184,1044961022799618244),(1185,1044961022799618212),(1186,7674768860557446594696),(1187,1548462),(1188,122060556427411),(1189,454917442998018089),(1190,90712930852872),(1191,486444291267928132),(1192,9224412492627606724791),(1193,454892702644117542),(1194,30528992912463689322709028),(1195,51682885673030),(1196,1108009767845642418),(1197,508960090381426720),(1198,140204578291884),(1199,4685909891719534927897),(1200,97311141625888),(1201,508942494772543496),(1202,83015275585544),(1203,508960090515308561),(1204,454914145604223049),(1205,114905475416096),(1206,328801260268757017),(1207,8412616116498780954676),(1208,38387896282777701094793260),(1209,172882053839365383047538598453573272616964),(1210,8412616117598292582454),(1211,8892402629997260054577),(1212,846777897297813668),(1213,1040433780048076967),(1214,508960089106333704),(1215,7121289990348245041297),(1216,436899746289025041),(1217,508960089106333764),(1218,106115557138606),(1219,103915996954796),(1220,138001327235236),(1221,4169419059958408093734),(1222,101167217918125),(1223,990895282853126277),(1224,66498004443749718245900352),(1225,1044961022799356068),(1226,103366241173541),(1227,247715573369208839),(1228,140754603131118),(1229,30240126844950),(1230,8560320698775009263749),(1231,106115221594290),(1232,454892702174330888),(1233,1031445275444158597),(1234,3726571094801937383449),(1235,9371909852130196578344),(1236,9224480046622218576019),(1237,8523260544995784310824),(1238,4868332964281059952611038222991496),(1239,8191327264458348617881),(1240,1108009767241474203),(1241,828750302635278345),(1242,83018967040070),(1243,292766963879641105),(1244,79172421034033),(1245,120960776314949),(1246,118211795779737),(1247,59380406312996),(1248,972883634532065416),(1249,328789163828887577),(1250,495452589698629654),(1251,1153027619828441248),(1252,1153022671824756909),(1253,572024230469492830),(1254,77077544414117043620905126),(1255,27204041057644087159070738),(1256,972895730301067411),(1257,74357239909522245437104278),(1258,8855504633851362640032),(1259,60480052568102),(1260,124801348304932),(1261,9076694401758298259591),(1262,1144046262788087982),(1263,6789226034488081571913),(1264,8781695141208258961583),(1265,65288783476258500376731781),(1266,141303418191936),(1267,67627347927110),(1268,9445746394416463552672),(1269,609136019352261012153253036185),(1270,7969898764533436194949),(1271,9076870067985173766183),(1272,9076838540034976899143),(1273,508946894630887441),(1274,508946894631018513),(1275,391858252256043027),(1276,138001327259829),(1277,68917073752783811505561752),(1278,9076843046387410321479),(1279,1040432681274720431),(1280,463926292795432998),(1281,463918594066268167),(1282,131400163344478),(1283,1148519072331612326),(1284,8117526774608332341284),(1285,846777897163235461),(1286,463922444504735782),(1287,1153058959735431356),(1288,463918595878494230),(1289,137997233012830),(1290,9076843046387410083975),(1291,1022420481855627428),(1292,108307264643080),(1293,124806919266468),(1294,391858251249369095),(1295,9445746394416463446176),(1296,9445881518900375199951),(1297,8892371100950437871782),(1298,360328106927792145),(1299,508966136420106257),(1300,8523224525002509566087),(1301,9372026932528314458153),(1302,1031425481885761669),(1303,9076874545743393079471),(1304,9445881487560468258997),(1305,109407715909714),(1306,70126220906302428157116551),(1307,55617339886213690410459230),(1308,572019282331623472),(1309,1148555360443547759),(1310,1080943079768596521),(1311,454910296508121096),(1312,56631627399206),(1313,8117414138988519596126),(1314,1148519072331636886),(1315,1153042463503786149),(1316,68010194880092556372541605),(1317,6494006103054195196039),(1318,864790645533081752),(1319,123709555384530),(1320,8486403092793753395252),(1321,9076870068535266418886),(1322,972894631594369157),(1323,9445881518900375175340),(1324,140754603131102),(1325,14647138180724011745284),(1326,8855473082259450224692),(1327,9371972920119111884869),(1328,828761849185247365),(1329,100617462030469),(1330,77380144799411771899838671),(1331,117112149426308),(1332,216195324518277137),(1333,454896551270432809),(1334,120960574963781),(1335,4169401060404647960601),(1336,68916889132204192324452512),(1337,46734814265348),(1338,508960089106317320),(1339,56826302738913760392159305),(1340,1080994217999302821),(1341,31131979875570177766735876),(1342,288263915149049900),(1343,103366643876021),(1344,1787959290313760772),(1345,4685981958111746252841),(1346,103366442524723),(1347,1153027620096835617),(1348,9445602263833748349104),(1349,222659628245087),(1350,495452590638030889),(1351,3173083187703512612868),(1352,567485442510143532),(1353,66497856626595601866014800),(1354,8117549280517545885829),(1355,1153042463503851684),(1356,3136266277794537996311),(1357,572018182081609760),(1358,1819523526140149806),(1359,508942496047636512),(1360,17248559230),(1361,59930095337516),(1362,564567156877839405092045127845),(1363,414377899525718020),(1364,436900845800652817),(1365,515045322516465967765447049350),(1366,106115288703030),(1367,15089819488501457166344),(1368,15089819488502061203481),(1369,140203907596471),(1370,274751466596843564),(1371,122116117895148140516155428),(1372,53332421550148),(1373,572010485097603104),(1374,727939572700668332718904606726),(1375,14430150857),(1376,224306882388053),(1377,9076798001594171441302),(1378,131945757810729),(1379,17248821374),(1380,9076870067985376272585),(1381,106115490046133),(1382,1026932878649893029),(1383,1040453574143418569),(1384,247725470047715335),(1385,15052993576342238330884),(1386,7674750854956036792453),(1387,15090008677071349792814),(1388,140204243140801),(1389,243207575561093124),(1390,108312969494662),(1391,12953510069),(1392,288263915149074478),(1393,1153042463839396004),(1394,1153027620095795233),(1395,869298094524989585),(1396,38386973823950983597916185),(1397,17249067120),(1398,328785314934104086),(1399,1148549312122929356),(1400,6443229277),(1401,125357748953229),(1402,68916889244808477935108256),(1403,56631627014151),(1404,2662705),(1405,129757137453228),(1406,441397847553171511),(1407,247606143699950350403966746630),(1408,274745968568901640),(1409,1148555359906676951),(1410,1783487032539791406),(1411,2498650),(1412,17248559216),(1413,11216124835161333661712),(1414,31133160660853375870484484),(1415,120960709206212),(1416,140203571814588),(1417,436889300592959505),(1418,74357719596934553157623974),(1419,504452641725153296),(1420,9076838516396282732694),(1421,504455940864090128),(1422,7084396500551491420312),(1423,463901000940683272),(1424,247720521641435143),(1425,1819515829558755374),(1426,61579966758956),(1427,61579966758961),(1428,167679415926828),(1429,33852284393686771224117264),(1430,59380406231045),(1431,981902929958609095),(1432,200118633340977),(1433,572006635061755948),(1434,378341955748380678),(1435,116004651442244),(1436,56631425687559),(1437,378330957209452548),(1438,1148553161084879070),(1439,59380540940324),(1440,391858250309730311),(1441,1148550411029626934),(1442,2751774725),(1443,1153061709118423255),(1444,454889953395154949),(1445,633899657944396606092508446908),(1446,360328106927792153),(1447,1026939476592099475),(1448,140203907596503),(1449,1153054011127464123),(1450,1819489987276947500),(1451,9076883578782177681577),(1452,108306794856456),(1453,1432213958991282222),(1454,59380540940356),(1455,486444289656987689),(1456,99517749117092),(1457,12080291865),(1458,1157525167309062198),(1459,418884245046476804),(1460,9261373541367982907590),(1461,217711825920095),(1462,132506252124324),(1463,9076798001593969074199),(1464,77380144655277889709932689),(1465,8523395679932774949014),(1466,574473094970082794893887996036),(1467,8560262142083443769477),(1468,574473094970082798742581878982),(1469,8191327264457543311495),(1470,8523395679932774531204),(1471,990904630581133457),(1472,1153061708514369741),(1473,101167217918126),(1474,8412665660499171803277),(1475,1067478469435760772),(1476,1468220762355195943),(1477,463901001544548359),(1478,2089231806845254059076751080964100),(1479,98414478770258),(1480,1765480330678886446),(1481,292766964148076561),(1482,9076626847213796319401),(1483,1148538315999994054),(1484,88255311515560969450618884),(1485,1076486768202145926),(1486,119859250946199),(1487,1992356458997280194564),(1488,436900845800595473),(1489,101167350997015),(1490,77379554490087314904653984),(1491,1035950524204638342),(1492,905307647540011140),(1493,1013416031379955872),(1494,140754603065527),(1495,1126032413833306332),(1496,123709555384516),(1497,1153058959735431388),(1498,7969961819877565268121),(1499,40878426359450087458638502489129951382),(1500,4990042282926429514369593045598345),(1501,74357129233564152391721113),(1502,83019436843090),(1503,140203706343617),(1504,1085473625350602905),(1505,508960090515644448),(1506,7969822190145161535621),(1507,508966138030718993),(1508,508960090381033489),(1509,1049447026616762533),(1510,972878685320454279),(1511,3689673111849440165892),(1512,8412539555860442194052),(1513,1126025815689494701),(1514,572024778681335852),(1515,508960090515800137),(1516,1062977070912282788),(1517,116004785676310),(1518,17114505409),(1519,423386199232012313),(1520,61579966758949),(1521,1842020078028251140),(1522,3468393257657514008580),(1523,990910679573217349),(1524,77380661294714143680905388),(1525,454917444139032612),(1526,8449622216635707965641),(1527,557139516457718228401803116712),(1528,1035925232349929606),(1529,1153051262080164028),(1530,391858252256043033),(1531,7969822195093433688197),(1532,66498779337639293068157062),(1533,1153061708514443439),(1534,1013430876733325465),(1535,990910679573143685),(1536,77077913344508114605703313),(1537,8892344075504718184593),(1538,9408884439714182586569),(1539,1031427680908943513),(1540,9445881521099398504670),(1541,8117549289861649940613),(1542,8302025743298712903840),(1543,8781695141208057897161),(1544,1153061708514468047),(1545,8523368657784919343254),(1546,140753327849665),(1547,9445818439364708212889),(1548,7933005276386621071510),(1549,140754267373761),(1550,1031430430157873321),(1551,140752858030261),(1552,1031443076219551945),(1553,137454792908988),(1554,684616419035742232),(1555,77379554490087314904318097),(1556,9076770979996205965462),(1557,4685909894469454929945),(1558,118761551708365),(1559,9408879927867479834831),(1560,9076798002144061571207),(1561,1080994217999245484),(1562,1085495068914892964),(1563,9445746396616224137297),(1564,328780366661992465),(1565,1080973868241920017),(1566,118211795853513),(1567,14430150809),(1568,1153027619626942617),(1569,8302034753247350628505),(1570,68010268698602297154412704),(1571,77380144848956864553558185),(1572,463926291520200745),(1573,1031445275444158665),(1574,1031441426146336915),(1575,1044962122512498852),(1576,1126023616666280117),(1577,972865490711134217),(1578,9408852908469007302810),(1579,1153040266158547149),(1580,65289669010057028514816133),(1581,508967235931873297),(1582,9076798003793396162695),(1583,508967236401635369),(1584,1040449724912705683),(1585,1153054011127726261),(1586,140203907653813),(1587,77380144848956864486310063),(1588,534855084371945943980223701127),(1589,7969898751338826875015),(1590,1031445275242733721),(1591,9076798003793396162710),(1592,1062977070777917636),(1593,65289410679057909309161607),(1594,1013428675763445910),(1595,9224362932134474285104),(1596,1085493419378966716),(1597,968374537145335958),(1598,140203907653852),(1599,1648386740367253543),(1600,1013428677710069956),(1601,140203572076757),(1602,8523224525002509721750),(1603,1144037465621381325),(1604,9076820502547864535190),(1605,101167352160420),(1606,28412966863737468936708100),(1607,999917878961823879),(1608,125906363785385),(1609,423386197419933718),(1610,123708816703633),(1612,8449455565305607004329),(1613,9445818463007362744489),(1614,1040432681274720422),(1615,405371796897062916),(1616,589329584920792349826102902918),(1617,27381194845),(1618,69825028612140),(1619,88859848212345678522023942),(1620,1040457421293019305),(1621,79171347292193),(1622,83569393803297),(1623,224855832567814),(1624,959366236768223379),(1625,123709689569481),(1626,1080985414120415257),(1627,14832804046),(1628,7859218300091782922393),(1629,554661822953447983371139596433),(1630,9408852905718818726041),(1631,140202632290487),(1632,16617114660564635238629881849370001412),(1633,633900866833304714877286711468),(1634,1044961022799421613),(1635,125908511531209),(1636,17114734823),(1637,1125962035759685649),(1638,1031430430090764457),(1639,27204041044115693741686788),(1640,567515133149659182),(1641,6789163015433339715719),(1642,824251651280019591),(1643,1031445275242807497),(1644,9445602263833748177049),(1645,1842001388075270148),(1646,131957302001805),(1647,554661822953447988319411708054),(1648,138003474981060),(1649,140754267316412),(1650,7969898756287098986646),(1651,9445746396616225054880),(1652,572011034853392434),(1653,140203706032311),(1654,69822255308813959751802967),(1655,436884902009765913),(1656,954875284611965093),(1657,9445818460807936712880),(1658,15101255893),(1659,16174915777),(1660,1026930679424852100),(1661,132506520920245),(1662,9445813955008950403232),(1663,3800484172986658922532),(1664,463926290647785513),(1665,8707854098071546609758),(1666,463893304023654407),(1667,1148553160883445982),(1668,463901001544704022),(1669,17181663413),(1670,140751247286460),(1671,995412079304810661),(1672,302086991293754122296082374694),(1673,463918595274121235),(1674,141295700672576),(1675,70427898945374174727151781),(1676,761192459464155268),(1677,495452590436966473),(1678,495452590638293065),(1679,120960573923397),(1680,66498778815166203975770182),(1681,1148542163887775922),(1682,1153054010523426989),(1683,15101305038),(1684,77380144799411771899814089),(1685,495452588557393927),(1686,432397796734812228),(1687,10846928735012546469897),(1688,121502545084448),(1689,9408839397120100843670),(1690,47832447107091),(1691,1648386740300070951),(1692,234200375970807812),(1693,554661822953434477520529596566),(1694,92369177993301),(1695,7969961814928219381907),(1696,423386197419933721),(1697,391843407640846340),(1698,139644487065687),(1699,139652338819167),(1700,1080917243191697440),(1701,9408884439712303276198),(1702,137454793007292),(1703,9408965512754148130991),(1704,1153045214564909216),(1705,53332421533776),(1706,62127776063527),(1707,123709488275652),(1708,508967237744017488),(1709,4169455108549119524910),(1710,34155881087818408913125412),(1711,69826371084375),(1712,3763460089243790000132),(1713,4685900884519474806828),(1714,1013429776953213073),(1715,123709689569425),(1716,124809335447748),(1717,30829305680793252013326340),(1718,16322195845417701916852228),(1719,1071983720276615337),(1720,49483727937542),(1721,8117549280517545934988),(1722,21761550277852453192908804),(1723,21762140573662811898560516),(1724,17531416839961858464342022),(1725,508967237542551600),(1726,14832746700),(1727,1810638),(1728,14905261978522136944672),(1729,34155844189826663410343940),(1730,1153027620096835729),(1731,495452587550908438),(1732,999917878961954963),(1733,8560118009301034123397),(1734,140753327849651),(1735,1107986125795041430),(1736,1153051809688166560),(1737,30226798337552225583816757),(1738,454899300049502253),(1739,7933005263191407771793),(1740,3468402264857574277144),(1741,217709812637783),(1742,8449433044008532385925),(1743,990909029500354713),(1744,990909029500002437),(1745,9076870067985174806567),(1746,963883583378350217),(1747,454892702644117512),(1748,9076870068535266394247),(1749,459416644847460358),(1750,3800484190580187258921),(1751,463901001410486280),(1752,589329282504676333603024257111),(1753,391843405828792327),(1754,572011035121827890),(1755,423386199232012307),(1756,328789163828887569),(1757,972861642219069576),(1758,9445746397715535364256),(1759,16782821947026167265237107175562993670),(1760,405359704484012076),(1761,1107986675685302438),(1762,7416419872882147139734),(1763,55531914371117),(1764,1842007985816510510),(1765,70125630574459423940616337),(1766,31131795439656287464644612),(1767,3800484189480675614761),(1768,968375087236694169),(1769,328789163828871193),(1770,2089249139819303473292536413569028),(1771,3468379745757845430296),(1772,4501446958981254275122),(1773,1035941177416278183),(1774,4169464116847885893676),(1775,292763116058746912),(1776,4685981954812607651913),(1777,2089231806845364757556692634509316),(1778,1062975421309026341),(1779,55617339782617703767531593),(1780,405353105199251460),(1781,3689727155044968611844),(1782,454899299512557576),(1783,454917444138770437),(1784,463926292795170823),(1785,143617668984422448746939432964),(1786,423386199433338905),(1787,423386199433158681),(1788,1107986125795172502),(1789,963883583378350231),(1790,62129789599789),(1791,145689183371308),(1792,30829748429675369062522886),(1793,17248559200),(1794,222109872169004),(1795,463926292795531271),(1797,1157542758488727616),(1798,15839535297),(1799,17114783798),(1800,62127776071727),(1801,224306882404439),(1802,14647106637931078631428),(1803,56630687752199),(1804,6913015855),(1805,14942110420226847948804),(1806,508950742452011053),(1807,7933005268139679883414),(1808,1787975784867184646),(1809,1148518522441375894),(1810,12027736542807803166761),(1811,140202632290358),(1812,55528558764037),(1813,15089828495700107870212),(1814,140204243165406),(1815,864726316451528728),(1817,123616465476733266517180420),(1818,140202631233590),(1819,67076786634811),(1820,31133160660868218203815940),(1821,4501469469831491633191),(1822,4888635183343634662821144357437576),(1823,26391433519140),(1824,1148541615004565708),(1825,98531217826241566877073414),(1826,8412706195644597207064),(1827,12953329760),(1828,1819524072808521769),(1829,12885942327),(1830,122106156801986368461291570),(1831,8191318192379988017206),(1832,12282405017),(1833,224308895670359),(1834,123709823557758),(1836,10883822211064196644870),(1837,3320796779372850855942),(1839,8301904129064598634656),(1840,3800434635039421308967),(1842,118478493701241618152095750),(1843,869294240327712792),(1844,8412706195643724668980),(1845,74357498236005667501957255),(1846,1130504673822130326),(1847,3221561349),(1848,1148517972685094966),(1850,1148518522240155798),(1851,359351473208921209955036354238706356371460),(1854,3136189716049170718726),(1855,56081804714074),(1857,74357830277398994273820838),(1858,2576081446922965011248275169624070),(1859,25841275027464),(1861,3689794720588882321479),(1862,2555831225272008593605621763751986),(1863,103916063162422),(1864,1783487578738401321),(1871,2693544428271510560804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696955,get4 s2696955 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696955 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17fc20e825d0c01 0x65469b80950112 0x1a8435e817119fe 0x1a7436c815106d6) (w 0x5c40e589528113 0x188c2a980888397 0x1e2c3a983e30986 0x111c145836b0396)) (q (w 0x11a472980d1195e 0x32bc3b1844709b6 0x1aa43518ab71b36 0xd140b882af01a2) (w 0xc0c14580d9143a 0x22605380a5088e 0xf1a0e5c4c30c45 0x160a107c39700a2))) (q (q (w 0x1a543ef4303833a 0x54c0198480868b 0x24f4374839700a2 0x1f6226dc0010e7a) (w 0x1fe22a9c651122a 0x15aa11ac807046a 0x39443d846b98c5a 0x1f4235ec7cd0f9e)) (q (w 0x1af2382c7cd1cce 0x8d235ec089014a 0x8d640387fb0d1e 0x16e43b5c5930ad5) (w 0x24f61498db49257 0x1ab400d8015039d 0x273c6b04ab79a6a 0x5946204c978032)))) (q (q (q (w 0x34543e488551052 0x36d6017815299ff 0x36d42404e098336 0x1b9435080ef0336) (w 0x36d604487cc8dcb 0xe7a718c25b0c09 0x382455b8733033a 0x2b4c1ba86eb0e52)) (q (w 0x74c2d88de4956f 0x2182569c25b0c0a 0x216c2a68ad31256 0x28441df855310be) (w 0x111c23d8ab7077a 0x1a12495c01906d2 0x2246a14ad38b92 0x24ac00c84470902))) (q (q (w 0x36d435e8089014e 0x24ac2238d2c9257 0x24ae35e8339014e 0x2bbe31d8aef1a0d) (w 0x28c31d832f1005 0x33fc40340a394b2 0x345427d80a299ff 0x284455b40a399fe)) (q (w 0x64223847b0146 0x2ade6a184808147 0x28e00c84470146 0x2caa3b5c54d0ed5) (w 0x1b9c11682510406 0x2d047048e250522 0x1cd464b89cf143a 0x94600c84470dca))))) (q (q (q (q (w 0x94449ece7f1279 0x3a42683c503088e 0x382471282910dce 0x325c4e78735143a) (w 0x1b9600c84470dca 0x140c2238d07127a 0x22643e6493d8146 0x135c67f87d11a0f)) (q (w 0x29405380a308d2 0x22449584470d7a 0xafc31140a38386 0x28c2818712857f) (w 0x70c053844708d2 0x6449e8ab68147 0x22435e84470146 0x70c053892b014a))) (q (q (w 0x280c5a28d388147 0x28c495c19d1a6a 0x70c35e80a50112 0x24f614887168147) (w 0x22455bc0191a71 0x94267fc1c3014a 0x33fc07784810dca 0x13f435e8089088e)) (q (w 0x9460e180a70146 0x1d143928b5b0c45 0x3a32372c7350e76 0x1b941cf8e8b0e2e) (w 0x2f469a8481032a 0x111c128800301da 0x28c27e85010d7a 0x34e2128c1c3014e)))) (q (q (q (w 0x2240528d351406 0x70c35e8019033a 0x318c430425184a2 0x35643ed8899017e) (w 0x2d1406d46e59322 0x1b943e647179a6a 0x1b0c38b819d1a6e 0x147c39e86ff0f12)) (q (w 0x111c128846909ae 0x140435e80a50112 0x70c05380a309fa 0x111c26d8ab684a3) (w 0x29c27e80a50112 0x188a26dc0a30386 0xe7a372c7450eae 0xccc37287351d1a))) (q (q (w 0xc07680bd0902 0x140435e844709b6 0x70c05380a309fa 0x193c15f44db84a2) (w 0x1d1c6c0871715fa 0x1484560873d0d96 0x22422384db08d2 0x140412884fd014a)) (q (w 0x70c05386bd0146 0x29404486bd1256 0x82455e40a38386 0xb5417187b684a3) (w 0x1764125860489b7 0x12ec3b246e58bfe 0x24ae44a87b08eaf 0x267a436c86d0f9d)))))) (q (q (q (q (q (w 0x136c43687b7052e 0x22405287cd0fa2 0x1d94053486d8386 0x280e16181cc933f) (w 0x1c0255bc14f06a9 0x28bc3444abd866e 0xa5c16c82b696b7 0x33fe35186be98c7)) (q (w 0x8d4460c32f1181 0x8d41718e2f15b2 0x13ec28082f50f62 0x399c11a42f59c5e) (w 0x39dc0e94d2d9c5e 0x35744aa82130836 0x398404a816d167e 0x19cc32589d70332))) (q (q (w 0x1d242a481510c46 0x36ac35a86c10dc2 0x140c3a083e30dfe 0x2e424082f51a5a) (w 0x2242238003017a 0x70c05384fb014a 0x256051836b06e2 0x1f4426d81690ef1)) (q (w 0x366c35182351682 0x25438284fb0a02 0x29404480a706e2 0x11a422380a30386) (w 0x2c347214095888e 0x1c020a8c00301da 0xa440b68e25045a 0x28745a08df10902)))) (q (q (q (w 0x1cdc0a886a301de 0x54627e8d9b0e7a 0xc841718d1506c1 0x1f44612892b0f9a) (w 0x6746d585030427 0xc0768d350902 0x24f41054235888e 0x84a105c549151a)) (q (w 0x25a4234837102a2 0x22404a80a3088e 0x84e0e180a5014e 0xa440b6833f1ac5) (w 0x1d043518a1d1682 0x54411a82130a06 0x2544b4846906e2 0x29404480a7088e))) (q (q (w 0x234204ac0a30386 0x19442ec85d30496 0x39144148991065e 0x1c943c4820b0f9a) (w 0x147c2908ac10e7a 0x29404484470a02 0x25425d84d70aa2 0x28c43681c3014e)) (q (w 0x37c46f78b0c8417 0x252109c0a30a92 0x70c053820b15e2 0x82e72887ce812b) (w 0x19b41fd82250b8d 0x1af211ac1410176 0xdc40a842f58386 0x29c223896908d2))))) (q (q (q (q (w 0x106e17a81c30146 0x111c1b8836b02a1 0xbd405181c3014e 0x38a45988b2c89b7) (w 0x158410883108ba7 0x5441e581c70666 0x1c5c69b8c5f0ba6 0x1df43c48d8109b6)) (q (w 0x2b0439e86cb0e3a 0x84c20d851f0a42 0x111c28084fd05ea 0x28c0528089014e) (w 0x171a052c1c3012a 0x14ec3338439085e 0x5463468651113a 0xad43448a2f1271))) (q (q (w 0xa5c16c863f0ca2 0x34f220dc81110aa 0x2943ec442f8386 0xcbc328823489b7) (w 0x174e2568d50846b 0x19ce0e180a5133d 0x1ad627d8ad31519 0x1f740a884ed15dd)) (q (w 0x1a3435a88b90fa6 0x1f843e6855109f6 0x29c04486730972 0x28c4b482f5014a) (w 0x70c22384db085e 0x1f7431d8a588113 0x2943ec87e10d1a 0xbd404484bb0426)))) (q (q (q (w 0xce40e180a709f6 0x38e2044c09505ea 0x25622380d5019e 0x28e1458a1d1ae1) (w 0xc52052cb630f61 0x29e1b2836104ce 0x2243e542138d26 0xd961458a1c85eb)) (q (w 0x360c296442f995e 0x19ce31f8a5689b7 0x1d1c0d085cd0b05 0xc8c54246b59b26) (w 0x25464b87cd143a 0x1f3c07584690902 0x1a3c3288609088e 0xb843e64095819e))) (q (q (w 0x34f43d880950d7b 0x35c05187b6812b 0x19443048447012a 0x25627d84fd0d1e) (w 0x391c051c9c70f99 0x27ec3ff46098d1e 0xb8430446c188c2 0x34f427d84750d82)) (q (w 0x27ec3e046098aa2 0x11d4230860901ae 0x25604a855109f6 0x351442a846113f5) (w 0x13ec23a8551012a 0xc8c60e87da812b 0x34f43d880d70f9a 0x1a3c0534095812a))))))) (q (q (q (q (q (q (w 0xbd417381570c13 0xd8238bc0950e0b 0x59468a82e70652 0x1954661471d90aa) (w 0x272446188e7199a 0xc8c72f88c904ce 0x1fdc6a2871c8ef3 0x1f4404480950e2e)) (q (w 0x1c5e518873e812b 0x10ba38ec62b14b1 0x1cfc3e7442f888e 0x1df659c8ca68e7f) (w 0x1202436c08b004d 0x2f8c08a86ad005e 0x22762238149019e 0x232616c82d71a79))) (q (q (w 0x11a400c889d07c5 0x18d42b748d1888e 0x165c62749558572 0x267e2568ce49323) (w 0xcdc4e3c579034d 0x175a4e4c47b058a 0xd542c1814f144e 0x2bfc101820d0586)) (q (w 0x1c020a7c28b055e 0xad2513c30b061a 0x35c3ff4a318612 0x20c4894a578f82) (w 0x16cc37e4913895a 0x24e40b482290aba 0xa2414882b5056e 0x152470386230d46)))) (q (q (q (w 0x13f44684291888e 0xae40f083dc91a3 0xa443118289110a 0x22120f0c4470a92) (w 0x167450e83dd0512 0x20bc1c988511ac2 0x16944428e3c8523 0x78431188530512)) (q (w 0x20bc19782910a92 0x111c23a84610962 0x130c48a83931a7a 0x19447388bf50eca) (w 0xda406780d512d2 0x1ec4468844708d2 0xfaa0f0c7e1012a 0x168c4aa42918b82))) (q (q (w 0x213c4178185065e 0xda44e789150963 0x2216328844708d2 0xae43548747171d) (w 0x6141978397072a 0x130c48a884f0962 0x22142238bf50ca2 0x644688e7117ea)) (q (w 0x2542348369019e 0x284441b44b1888e 0xcdc2d186f5034e 0x2874162856f0d52) (w 0xcbc15c82890c6a 0x206442d80eb030a 0x6406783690962 0x111c0f087b108d2))))) (q (q (q (q (w 0x78669e80950112 0x784258c8c911e9 0x27241998e4c83c3 0x350c00180bd0902) (w 0xa9404480db81b6 0x1b1c27e873d0032 0x2542348d9b0de2 0x1f3c0f0810b088e)) (q (w 0x23461cb8480910b 0x20c449853707b1 0xb9445c87d302a2 0x5461c985510fb2) (w 0x22e438e87810fa5 0x120407087d90d1a 0xb942a8844702a2 0xda444284fb0fc2))) (q (q (w 0x11a40f0836b05ea 0x1c7415b4151888e 0x19942b84537830a 0x61460385371436) (w 0xbd43f087db05ca 0x544234836909f6 0x2d6a0a8c1e1088e 0x24e46a386510c7e)) (q (w 0xa5c27d8475056a 0x26345f445379192 0x2243fb87ef0d1a 0x1c5a332c8c9052e) (w 0x232415e841b0d1a 0x22dc3c0441b8cca 0x216c234896914be 0xa5c46484471922)))) (q (q (q (w 0x1994531841b124e 0x7840a882bd0a6e 0x35c3e1415189f6 0x106e0a880a483c3) (w 0x19b4046808f0b8d 0x109c05945378282 0x1bc421780da8ccb 0x366c39e83e30d8e)) (q (w 0x6404484fd088e 0x1f3c085844708d2 0x174a06dc0950836 0x1ffc4b7868d02b2) (w 0xc2c18686be8ba7 0x130c3118557055e 0xd94351828b0eca 0x111c06884690032))) (q (q (w 0x1f6c06d80950f9e 0x54423484fb0ba6 0x174e06d841b088e 0x234235fc1510f99) (w 0xc3437e46c781de 0x1ad4240814f0616 0x130c31189c90e8e 0x1a8c3c580890eca)) (q (w 0x1a7436c828b085e 0x111c1b286a90dea 0x13c4187414f81a2 0x2f3c0a785fd0fb2) (w 0x154435f836501a2 0x6406d87cf0ba6 0x42c223809508d2 0x1f7a06dc7e10836)))))) (q (q (q (q (q (w 0x1724695414f9686 0x1a2c1cd89330902 0x1f346b887df029e 0x13f431f82bd09f6) (w 0x5543cd430f888e 0x14b4261c4190837 0x18d42c645d38286 0x3842408393193a)) (q (w 0x20c0d9859d0242 0x25a470387d30fba 0x1ad616f863f088e 0x32ac257807d0255) (w 0x1ad41ba84db0776 0x11846cd8d710e5a 0x6427e851d08ea 0xb7c2e9844708d2))) (q (q (w 0xc3c3e680890f96 0x251c44b430f814a 0x38b226dc68d09e2 0x13ec18787d90c7e) (w 0x1f8406d8151012a 0x4546d98b66812b 0x20243dc80eb01aa 0x54606a889c81b7)) (q (w 0x135c44c80db0f62 0x25456085210976 0xc3e44c87d081b7 0x2ec3cd8ccb0fbd) (w 0x2ee328832f02aa 0x301c3e5430f861e 0x36c187832f046a 0x12c404a84d70112)))) (q (q (q (w 0xc3e2238bf481b7 0x36e06d87570129 0x243a258c1851321 0x36c3e645d38362) (w 0x1ad607d88e081b7 0x9de135827703fd 0x36c052c2a50149 0x22fc1ab87d08d7f)) (q (w 0x381c0a74357914a 0x8dc1a4414f8daa 0x97c1aa860305e6 0x1b560aa879b029e) (w 0x17a42ff8947119d 0x194431f86890b92 0x3846e287d28e2f 0x1f741cd8481078a))) (q (q (w 0x1f2c0a782df0e2e 0x22422383570daa 0x119c39285210a3e 0x2b042178caf0f9e) (w 0x25426b80db0d7e 0x1f4206dc7d909f6 0x14743ab414f82be 0x188a04ac09501b6)) (q (w 0x152465340db938e 0x25604a87e086af 0xaec31881850a6d 0x202229bc32f056a) (w 0x2e7a35fc8c905c2 0x14a400c80351bee 0x21a405c846908fa 0x23d440446d5888e))))) (q (q (q (q (w 0x222a38bc4d71132 0x135c38b87fb0652 0xb6c3fd47178daa 0x34f438b86bf0ff2) (w 0x232447a87b68d7f 0x2b0238bc7b50f6e 0x1b5435f871702a2 0x35c73e4151812a)) (q (w 0x21a4223847d006a 0x2546eb81508d7f 0x1ec20a8c15101ae 0x2540a886d59bea) (w 0xd5e377835682a3 0x1e8238bc5bf1105 0x50c0aa852b0832 0x1f4438281508e8f))) (q (q (w 0x5d412b82148e0b 0x193437e830d0b66 0xcdc2a480870c46 0xf8c14586bb083e) (w 0x1a8c5e787531ac2 0x6465783bd1bae 0x11a46cc814b0172 0x11f401a85290a4e)) (q (w 0x1f8a043c869088e 0x1c5a10ac7e51ca2 0x2ec69d43bd8d16 0x1f2c23a87cd0a3a) (w 0x42c04384d708c2 0x1c1404a886901c2 0x251a05dc08902a2 0x23c05a814104d2)))) (q (q (q (w 0x223405d464d8862 0x42c04a8705010e 0x874337408782a2 0x54646487ce8177) (w 0x1f6a2e9c2970ba5 0x154a35dc7d312d2 0x1f622a9c7cd010e 0x25435f4705810e)) (q (w 0x1c5e04a86d50aa6 0x84a3a9c29f1909 0x1f2c0ac87d105ce 0x84e38b87050112) (w 0x22f42c681af128d 0x18ec27885970a9a 0x1e060858a988eaf 0x8a44a38cc919f9))) (q (q (w 0x1d5c3ed8d9516aa 0x13c4346828b0fba 0x1aa41c987d3072a 0x267c068803501b2) (w 0x240407080890f96 0x1c14223847d0f02 0x154c04a821310d2 0x1f3a043c717010e)) (q (w 0x21c3f0409585be 0x84e2e68602810f 0x1e32114c2971909 0x69a2a9cc850c6a) (w 0x2aec64f47058462 0x1ec438bc10d01aa 0x1d5e043850110d2 0x232a3c0c5b10ab9)))))))) (q (q (q (q (q (q (q (w 0x14dc0be80930c62 0x219c15d8141056a 0x1de634c87788a6f 0x2b7c40848858f82) (w 0x225e3bc87d8911b 0x1f4417a87571c8e 0x118425986c09133 0x22643e646c18ffe)) (q (w 0x19dc19f80da8fff 0xb843e840db858a 0x226436087fa9133 0xbd423a84fb0ffe) (w 0x391c5d546c18eae 0x22123ffc88d05c2 0x1d5c3ff8df51256 0x1b0617a82e10d82))) (q (q (w 0x1d5e19189f911b9 0x1f423ffc30703fd 0x7ba360c7cd0d82 0x61466685a31186) (w 0xbd444a8896910b 0x140404486c1110e 0x22563e687d1010e 0xd7244bc1570d81)) (q (w 0x48419082bb03ba 0x225444b886901c2 0xbd43608089110e 0x363a0eec7cd0fa2) (w 0x24e44bc42f58c86 0x12b62568c6a8d83 0x221e1b68011078d 0x1ab244ac339010d)))) (q (q (q (w 0xf8c44bc0cf01aa 0x227644987d29133 0xe5c240802b078d 0x54447a87ce8057) (w 0x22de3a18ce882a3 0x1f340ee889502a1 0x111c0158d7082a3 0x776043850302a2)) (q (w 0x2272464c0a502a1 0x774280890105be 0x240409041dd810e 0x14040ee87d8913b) (w 0x83415741dd810e 0x1f3c0ee88c89197 0x1a54214854083bb 0x2240ee87ca9193))) (q (q (w 0x233e65487dc83bb 0x3842408a110726 0x238623381dc91a3 0x104420b83450a81) (w 0x12c03e83c90f36 0x34444e89cf09e2 0x1aec3e988d102a2 0x111c47089011126)) (q (w 0x21c281850109f6 0x14043ec82df03ba 0x18020eec7cf010e 0x77405243458b9e) (w 0x77604487cb02a2 0x5422a9c59b0aa5 0x1ae20eec1dd0d7e 0x1ae65d985a10b72))))) (q (q (q (q (w 0x2b5a35dc20d0c09 0x1c841a046bf8462 0x79a468c6f91127 0x305a470cd8b0322) (w 0x1bdc651490f8d2e 0xa2c223847b01b6 0x221c0768934922b 0xd9404489150902)) (q (w 0x140c0a881dd088e 0x15e41cf4887810e 0x1bd433b87390c46 0x36e23d80db058a) (w 0x1f4a48ac89503b9 0x249e28e8901133e 0x221c06d848101c2 0x111c1b2828b0112))) (q (q (w 0x25560ee8151010e 0x1d0c2d981750ac1 0xcf431185d50dfa 0x1c4c3248d5f067e) (w 0x10bc351878b0516 0x255c043839501b2 0x21a4076844706ca 0x22da389c1dd02a2)) (q (w 0xdb41b58e5b0d5a 0xa2c04383950e26 0x3b44ab844706ca 0x249c0ee815110d2) (w 0x14744aa886901c2 0x118425989fa8e27 0x36c18789150f72 0x22423a84fb110e)))) (q (q (q (w 0x111c1b2828b010e 0x1c4c36a815103ba 0xb9c44e44b383ba 0x1f0407088210106) (w 0x36c1878481122a 0x2242808887105e 0x21c22383650516 0x36e25981dd02a2)) (q (w 0x208448082e719bd 0x3842178ac114ae 0x12cc06d889510d2 0x544152847508c2) (w 0x394c04340db83ba 0xc3e0a881dd085e 0xdd41f1854919d1 0xc3c4ab8e85073e))) (q (q (w 0x36421787310e76 0xd9414580db08d2 0x7740a88087088e 0x1622043c0890f96) (w 0x3a4354408993ba 0x4400c8a7481b7 0x77638b886882a3 0x7b2187c4fb1475)) (q (w 0x6044c943759b4a 0x12ce2ef8588885f 0x7b236ac14b1301 0x18420d6c26b035a) (w 0x1a545d947138bca 0x1d0e2e589e68e2f 0x7fa434c32f0575 0x264c0ff48878b86)))))) (q (q (q (q (q (w 0x22761f9838c912b 0x225245bc3e70a35 0x8e449c8c99142e 0x34620f5c1eb03de) (w 0x146c29d423980ee 0x199c1f283e707e2 0x6140f548958f22 0x17340d0857e83d7)) (q (w 0x245619487fa8b9b 0x7aa493c32b0571 0x7ae2c785a10472 0x21d4203827706e9) (w 0x6cc6428553053a 0xd1612683448473 0x245a1bac5c90b15 0x1a8c3b34553872a))) (q (q (w 0x276c00645058a0a 0x1d9e1998dc08b1f 0x25561e3802d0b01 0x180a4abc1930589) (w 0x10a46d2496f848a 0x9546b149798c26 0x260607b82ce84ab 0x24da4c8ce4706c1)) (q (w 0xe4c1ba499f8346 0x271e20c860286eb 0xf124e4c6a91c09 0xccc67f49cf8822) (w 0x279e12f8bc693b7 0x2af2326c4f90c99 0xc240a049f98666 0x285e13388e693f7)))) (q (q (q (w 0x2d2a50dc43307d5 0x271250ecb57128e 0x19aa51dc0e90736 0x5bc4394a57928e) (w 0x19bc2d8876890e7 0x11fc0708a3694bf 0x2a1602e897c946f 0x1944340840914b1)) (q (w 0x1a960a386a4951b 0x162a54cc21f1311 0x17743094abd8bba 0x230e46181ec95af) (w 0x204a577c5e9177d 0x2242c64af18b72 0x2bbe57783148113 0x1f3a50bca1706c5))) (q (q (w 0x391c0534b0d81d6 0x6ac4704b3185b6 0x2d4c13d48e185b6 0xe961d28abc9687) (w 0x2b5a4a0c37b1281 0x6f40064abd884a 0x2d2e273866a95af 0x19bc5aac5bf03fd)) (q (w 0x19ac31686550eba 0x2bec316875c96af 0xfaa5adc6430cda 0x178c5d64b638b7a) (w 0x85c2b64bcf928e 0x139c3364217831a 0x64c1ba44e78ca6 0x17240c9858a86eb))))) (q (q (q (q (w 0x19543ae81fe980f 0x164c5ec4c178c5a 0x284e509866a97b3 0x266260ec5e91759) (w 0x8ec1434c258be2 0x262a627c0b5015a 0x19544434c6b832a 0x170427c8666910f)) (q (w 0x325e39e8e04990b 0x3266333862d0319 0x45264fc873055d 0xfc43c84cc3809a) (w 0x337e0ae80b2999b 0x251c33588870cdd 0x30965468c24910f 0x264a666cccd0ccd))) (q (q (w 0x25f205dc5c30176 0x13c4443499380a2 0x33a62f489e099cb 0x13e4218808f07f9) (w 0xaba1bdc5c106f6 0xab46ea43fd82d6 0x324268845e99ff 0xa744a883070193)) (q (w 0x117e02881d0860f 0x2b22268c5131a65 0x127c4d74ac98c82 0x346614b8d9c935f) (w 0x8a235ac2df0d69 0x16641d2422985ae 0x28863468a20874b 0x2332679c69519e5)))) (q (q (q (w 0x190c3ae48cd8d2a 0x3d610380f48ebb 0x2212695c63f0d11 0xb843bc488585c2) (w 0x29e16d80a68ef3 0x2f3a0f5c2e503d5 0x18c47364bcf8d16 0x14de19785369a5b)) (q (w 0x8e2326c0810c99 0x1d1c47f42398b36 0x23fe2cd8a1c8e8f 0x236250ece6f19fd) (w 0x6b42e34cff865e 0xfd41c783d507a6 0x63c14c81ff08da 0x15a45fc80070442))) (q (q (w 0x18c4336863708e2 0xcbc15d84f7056a 0x76e60f81da835b 0x24d23a3c1570e8d) (w 0x19545aa4bf980ae 0x251c5aac66b0cde 0x10942f28612983f 0x19ac47787549a67)) (q (w 0xee61dc860a9a6b 0x225632984e11129 0x34e6312863105a5 0x32a411c84071bf5) (w 0x172c6b04d3b9ade 0x350e10886009a7b 0x289a100c2011175 0x31ae635898b1c36))))))) (q (q (q (q (q (q (w 0x48a53fc31b14fd 0x8845524d5180e2 0x342c3378a970caa 0x239619784f111ca) (w 0x27540a08a991a99 0x239434a832f09e2 0x77628081dc91cb 0xb32519ca330b19)) (q (w 0x63254cc6270c6a 0x8762a68bd9043a 0xb4a6c0c3ab0019 0xe4c070858d0c6a) (w 0x1404321893f08fe 0x8e616f82389b07 0x326a6c9cc7d0fc1 0x366634a85b909e2))) (q (q (w 0xd54122896b0c29 0x24e424481fe92d7 0x3676316866a8913 0x36960f9830b15fd) (w 0x3d26d5cded12e1 0x12f423e4db5851a 0x370639c873d073e 0x370425e80e908fd)) (q (w 0xb40d444bd8e7a 0xdfc2538bb09b8b 0x16e410e8c789bab 0x115c4744dd78b26) (w 0x305627b8c149bcb 0x184a6f7caef1115 0x9b44734df58bbe 0x21c3ea426d86c6)))) (q (q (q (w 0x190c2cc8b5691cf 0x19443c7888296af 0x24fc22689348f1f 0x113449f4df79ac2) (w 0x307c13783629bf7 0x34f445643638652 0x7fa69ec5010906 0x17e46814e078372)) (q (w 0x2d045cf4e098b62 0x1a5434588549c37 0x38a60dc88869c4b 0x18841478d610901) (w 0x38e60b786a89c5f 0x38f62a68595125d 0x39162e083850ae1 0x393610682030c09))) (q (q (w 0x79c6c582210321 0x394e3288ce28323 0x7a272bc2571c09 0x267272ec2210436) (w 0x1a7a72fc54d030e 0x19ec2e4858b10ea 0x190c2808d830c32 0x1a3460e84da8d3f)) (q (w 0x395e72b83549b07 0x1d02731cd5f07c5 0x399e23f8a5b089a 0x381472b81f1144d) (w 0x39b2739c6a91cdb 0x31da73bc5011b82 0x327263bc30906a6 0xe4c2e485910c6a))))) (q (q (q (q (w 0x39e63218483115a 0x22b273dc44f1ad5 0xdd64af8c9306ea 0x13a45f6862f1835) (w 0xcfc73d4e7d8d32 0x39ee0758c9308fe 0xdd628080eb06e9 0xb14740c0370905)) (q (w 0x15c3514e8581de 0x295e27b8a569d13 0xfb41ff8d670885 0xcd43818e628887) (w 0x3654731c33b0cf2 0xfac2f585909d17 0x194c23883ed0886 0x251c666862d0c5e))) (q (q (w 0x190c0a78cfd0a82 0x70c74588091356 0xeec2a884e909f6 0x3a2e0d78c1e9357) (w 0x17741f5827719e5 0x18b432a86530b12 0x25e2679c59b0c4a 0x9dc0ff81e90bbe)) (q (w 0xc743e7864311fe 0xc2411182af02d2 0x3a2c679866b0cce 0x13a423a89ab0b36) (w 0x18bc50449798776 0x1642746c4e91357 0x110c4bd83eb0806 0x33f42a0833107da)))) (q (q (q (w 0x1e6c12a83548887 0x50c0a7833b02ba 0x13ec7468ccd0a82 0x199a12ac55109d2) (w 0x9547458cf30f02 0x187c14682a90556 0x11c212ac4e912f2 0x18b431786530886)) (q (w 0x150467e8ccd063a 0x129c3e942a989d2 0x34a43e944438f2a 0x13ec2a882550886) (w 0xffc1f5425589d2 0x11c44bd83850b1a 0x189431786550ca6 0x7b24bcc5970a9a))) (q (q (w 0x162c65082eb007a 0x18142e482451ade 0xc744bd87df0bfe 0x25e433586670b62) (w 0x2ec1dd85410822 0x25e62cb84e90a9a 0x16342c4840707d5 0x194c238897b070a)) (q (w 0x1534312862f0caa 0x26e43ef4ca18b2e 0xc244dcc15d06aa 0x50c0a78ca10cd6) (w 0x15342cb80bb12f2 0x1f6a05dc4e90fb6 0x13ec05d89799b32 0x312e2538c4a8177)))))) (q (q (q (q (q (w 0x110e27484430fa6 0x2ee12a80bb12f2 0x1f6212ac4f70f25 0x28146d840bb8176) (w 0x1e4e31686310c8e 0xda43ef89f30f35 0x18bc154847102ba 0x1e5425384e90c4a)) (q (w 0x50c4dc814e8553 0x19ac66683090a82 0x1f3a154c4e90552 0xf9445b49798f26) (w 0xc744bd89790f22 0xaa42988cfd0662 0x1e54274867108ea 0x172445742a98886))) (q (q (w 0x1f3c6548d6f0726 0x13a465042a98552 0x184c2088d208a63 0x23fc13b85df0726) (w 0x166c3e78643128e 0x33cc33587d3063a 0x115428d431d89d2 0x129c69483a511d2)) (q (w 0x11d4338831d09d2 0xaa627482a91d16 0x35a42ce84451465 0x9541fa84b508e2) (w 0x13dc33384750f22 0x2ec15487d884ab 0xd5451e87ca8177 0x15040a1814f02ba)))) (q (q (q (w 0xaa63358ccd0612 0x2fcc2d887690f95 0xc243b887ca863b 0x11c41b487db063a) (w 0xaa627482a90c5e 0x15040a08d650125 0x1f4c4fa879a863b 0xe960ae87cb0fbe)) (q (w 0x13a45f985c30639 0x1f2c5a687d2863b 0xda41d285410822 0xe96274862f08e2) (w 0x1f4412d86790c01 0x199c2d887cb0fbe 0x375427d84e9074a 0x300a154c4fb0552))) (q (q (w 0x9640e943a582ba 0x1e6c0b883d10a37 0x375c3e587db0fa2 0xaa427483a51a52) (w 0x4341aa42a989f6 0x374a457c2ad1cf2 0x1f4c3e8825b02e2 0x129c3e587df0fb6)) (q (w 0xe141f548b78f2a 0x74c0dc88ae91ff 0x1f4412d805f19ca 0x1f2c3ef87d30f9e) (w 0x39e2457c8b71baa 0x74c0dc874d01b6 0x5c402f8335183e 0x1f6c3e987cf0fa2))))) (q (q (q (q (w 0x375c06680d30f96 0x6e460f40db89d2 0x1f3c3ae8c1e916f 0x129c2cc88e90c66) (w 0xaa445784e901b6 0x13473940db85e2 0xaa606680d30226 0x1f5405d80db0fb1)) (q (w 0x2f0c25e40bb810e 0x22be61580db9cda 0x1e4c34f859704a9 0x140428e86430366) (w 0x205c0a488ae84ab 0x14042ba82551012 0x25e60d9869e915f 0x3a2c2dc826b0321))) (q (q (w 0xbac27b8c9b183e 0x22bc2cd89790b36 0x36c3ef41918176 0x14042ba81491856) (w 0x22dc67640db8fa2 0x16e43b48812915f 0x11cc44083690b62 0x5c453449b9896a)) (q (w 0x91413888130f3e 0x166430586130b72 0x14ac2ef84111372 0x20243f28c1f0292) (w 0x147423a84f7115e 0x64417880db0a02 0x166c4bc40bb8176 0x21c05d87d481b7)))) (q (q (q (w 0x3a40868e728177 0xf1a0c8c0cd01a6 0xe5c240860b9a3e 0x39ca457c3e30d5a) (w 0x34c0c88115009e 0x296c5824979819a 0x18cc3c649b9915a 0x16743bb88e90756)) (q (w 0x44c457478d894e 0x64406680d312f2 0x1f7c3e8878d0fa6 0x399a457c4f10a06) (w 0x34c3ef87d30322 0x1e36457878d0fa2 0x1e5e62587970eed 0x19c434d878d0f9d))) (q (q (w 0x5ac731478d8176 0x1f7c12d82a903a6 0x39e2457c7d10f96 0x96c0c889c30326) (w 0x1f443e587df0fa6 0x26d448448af915e 0x15d401481bd1ac2 0x129c5278777088a)) (q (w 0x33406988af0776 0x22be17886710d36 0x1bf44058d6314b5 0x204c19d83351baa) (w 0xaa40e9817102d6 0x205c3f2819104b6 0x1a6c06988af1012 0x239c3c680bb0ce2))))))))) (q (q (q (q (q (q (q (q (w 0x64434a87d88323 0xbc6b041918176 0x34c08784830553 0x13723c6c501019a) (w 0x1cec3b1839f1bf6 0x1e3408a80e917c6 0x36c3e748af8776 0x25e6338851d0d36)) (q (w 0x25ce6af833b12e5 0xb324dacbe5089a 0x18dc222847f01c2 0x147423a84b511d2) (w 0x1da43ed49f58a02 0x19b43e585b10b72 0x3840748d2d0d92 0x3340a48c2b022a))) (q (q (w 0x1f444a385750f1a 0x166434f81b909ee 0x1a6c32189f50776 0x2d9a34fc6710a3a) (w 0xda4222802b12e6 0x12d4405847308da 0x147406680d308ea 0x30ac45785011856)) (q (w 0x1a7c40484f70292 0x17dc0698575010e 0x25e4338851d0d36 0x1b2628089b48d3f) (w 0x25e4178869f0fa9 0x2ee04380bb0322 0x19ac67e85c30a61 0x13dc0c8ce0d02be)))) (q (q (q (w 0xd2c59888111d1e 0x101420485868a63 0x23fc1c58563063a 0x343425a815f19fa) (w 0x18bc329847111d2 0x13dc60a866b1b3a 0xc7632184750652 0x1a7e2538dd50f29)) (q (w 0x335c1b48769109d 0x19ac2d8862f08e2 0x1fbc19484f7182a 0x57c1b048af8d3e) (w 0x25ce4088e8f05da 0xd2c29888af063a 0x3a2c679431d8176 0x204474784f70cd6))) (q (q (w 0x3992298c34b1662 0x53c46448af8d42 0x1e4c47484fb096a 0x2d5c33587550c5e) (w 0xca427b88b719ee 0x2ec18e834b08ea 0xd2c18e853112e6 0xf342c3414f8176)) (q (w 0x12d42e4859d063b 0x191c23888e90cf6 0x367433586250c5e 0x952298ce8f09ee) (w 0xd2c23a853101b6 0x399a12ac5010a3a 0x1404298cbc3021a 0x34c0748df692e7))))) (q (q (q (q (w 0xf4c18e4979819a 0x23a433d84b50b92 0x19ac317864708e2 0x190c19484f71b3a) (w 0x26d6280851d08ea 0x1e344bc81430229 0x3a3c176897306c2 0x34c2ba89b5102e)) (q (w 0x2ec0a782550696 0x17242cc831c84ab 0x11c4474867b096a 0x19ac312862f0c8e) (w 0x95419484f71b3a 0x11d40a7851d0a02 0x53e04387d50176 0x504112826d0d0d))) (q (q (w 0x380c0a742258652 0x25e423f42558176 0x12d44748973088a 0xc7628080d308ea) (w 0x27541e98b690cd9 0x50c23888e919ae 0x45422283930b92 0x1e3423f8483115a)) (q (w 0x15d418e83bb12f2 0x190c3ef84f70a02 0x1f3c19486970d32 0x14040698530863b) (w 0x95418e87d487a7 0x2ee05d814f010e 0x17c53a84b51375 0x3a4661414f8776)))) (q (q (q (w 0x2ee05d87cc84ab 0x3834335822519c1 0x13dc194869902be 0x26e411b88ac844b) (w 0x19ac45b8792863b 0x392c05d453189ee 0x1a641948a168d0f 0x257c0a187d909e2)) (q (w 0x35ac0168037022a 0xa2c07582c50386 0x5ac660478d867e 0x1a644c8497382e2) (w 0x26d63ec89918a3a 0x3a146b083d30639 0xca44da850112be 0xaf4075878d05da))) (q (q (w 0x1e3606680d30516 0x13dc19486990321 0x264619489908323 0x2ec34385750f19) (w 0x324c7408e7a8177 0x2ec3e6468781d6 0x1e366ef81d28177 0x111431989fd0901)) (q (w 0x26e67248354936b 0x2ec3ec8d830fc1 0x89442a49bb8f9e 0xa2c4b949f597ba) (w 0xd941cb860a92e7 0xd3c15789731ad6 0xb1406680d30226 0xcdc199828b01d6)))))) (q (q (q (q (q (w 0x17c0278d6a86cb 0xb1419b8365022a 0x3ac06680d31052 0x17a426d460b8516) (w 0x182c31d868d1332 0x35aa26dc57509ee 0xb1408a833700be 0x23a41b284450d8e)) (q (w 0x13dc26d84b51042 0x34c05d857508ea 0xa2c07583bb019a 0x644176899086cb) (w 0xaf41b28bdd10aa 0x21c3ea80bb1376 0x20dc563869e8323 0x360c40543658176))) (q (q (w 0x1f641b2868d0d3e 0x307452b43658322 0x31ac3b844db8ca2 0x11cc42d87f706d2) (w 0x20dc2538c4b0f2e 0x1a34221460b9052 0xbac3ec84f70c16 0x3340698365057a)) (q (w 0x1a7a175c0bb0322 0x218442988350bfa 0x64405d89f505d6 0x39020c8c0870faa) (w 0x320c6048a210b7a 0x1f82175c6510c76 0x389417583658176 0xbae3ec80bb0322)))) (q (q (q (w 0x210a221cbcf11dd 0x21c0c882eb1992 0x328c4ad41918176 0x43c08986ad08fe) (w 0x11141b48a750056 0xeec25a88e908e6 0x147406680d308ea 0xae0c887df09ee)) (q (w 0x1aa41568e3f144d 0xbae12d804d06aa 0x171a154c2a90901 0x352c4a38c231cba) (w 0x23a466b83cd06f2 0x167427b865108e2 0x1f4c2ce89b5079b 0x18ec0a481150096))) (q (q (w 0xf322fecbdd0fa2 0x13dc23888e907aa 0xf3431b8e74879b 0x17f40d980e10fa6) (w 0xbac3e543d58366 0x3340698149022a 0x96c3c642eb8fa2 0x43c08687d10f96)) (q (w 0xf543ef82eb85d6 0xd940c88bdd0056 0x1f946d98d7687ab 0x182c02689348c17) (w 0x252c42c460b9996 0x12d466b860b0fea 0x113423888e906d2 0x45415484450c3a))))) (q (q (q (q (w 0x52427b851d08ea 0x64c16287ce8c17 0xaa43108445079a 0xaa60a48575022a) (w 0x20242fe828b12ad 0xaa65868bdd0552 0xaa430582eb104d 0x15d41ea8b0d0fa6)) (q (w 0x2f7432880cd01a6 0x1f5401583650322 0x33243f0402b810e 0xae3e6802b0176) (w 0x140c2268c8d0639 0x1a7436180dc8177 0x37400b82ae81bb 0xae01587b08323))) (q (q (w 0x36da154cadb1a79 0x188415742eb889e 0x120c0198962863b 0x11fa1b2c39700a2) (w 0xf3606e8adb089e 0x96c737850106ca 0x2e43998e4286cb 0x18c6ba86b1089e)) (q (w 0x39bc0e681d3005a 0x38c21eacccb04b6 0x199c2a285b10822 0x2fdc66a800c8bfb) (w 0x14f2305c15905be 0x164420888ff0812 0x285401e83cb0b5e 0x3ec0de81230096)))) (q (q (q (w 0x11cc1b483bb0c86 0x8c43e46b18952 0x18cc3588a668d87 0x11540ac86c30c16) (w 0x12a4239846d08ae 0x3dc3a946b189d2 0x1ac43ec46c385be 0x115c30546b18056)) (q (w 0x182e043889f149e 0x6f42c885eb128d 0x16bc2b188ff1a9a 0x190c2568a15007a) (w 0x564091800d02b2 0x115c319862f1762 0x2412256ca4f08aa 0x12b65d884ad003e))) (q (q (w 0x3ec0068da10fa5 0x13a430584ad0d8f 0x1ac444f8a4f08ae 0x12b63ec802b010e) (w 0x182e27d8c430fa1 0x48a358c25d1b71 0x12a403b87539202 0x3403587528f2f)) (q (w 0x12a452784570f2e 0xd2c25682e90056 0x1d4e01584a918ea 0x2ec4091801f0019) (w 0x1e5e2548a4f08ae 0x2204092869905d1 0x1b450a85af0ac6 0x13a4091879700d6))))))) (q (q (q (q (q (q (w 0x293c31986291762 0xac3a988a10952 0x11d40844753895a 0xac2548a4f08ae) (w 0xfb420183ea8213 0x13ec480853c8f2f 0x10c2c8879708fe 0x18cc22a8109008a)) (q (w 0x293c5d88629088a 0xac25484e9095a 0x2b42021c75301c2 0xcf443940ef81de) (w 0x10e02187d88213 0x1514673887b1435 0x12b634a84a909d2 0x12b23a9c3090ee1))) (q (q (w 0xac02184ad82b2 0x1e5e4df8a6a8087 0x213c2d8889f82e2 0x1dc2482cbb30cce) (w 0x2ec667494b94da 0x1dc4310828f0032 0x38ba05dc17114d6 0xa3c00c8b41173e)) (q (w 0x29ac3b880bb0c42 0x10c3ec40bb82e2 0x1e4a4abc0870faa 0x140427b866b1c52) (w 0x258e1458a6a8f27 0xd94737802d0551 0xabc0e981cd051e 0x31c461042a984b6)))) (q (q (q (w 0x25ce2dc837f0b3e 0x11aa4c8c28f1669 0x3422271c4e308aa 0x34043ed49b58516) (w 0x26fe5ee87d09377 0x8762dc85930439 0x27d63cd84150fa5 0x1da24fec0eb1369)) (q (w 0x18745044a0594da 0xc8c3e64a09888a 0x12243128e829437 0xc8c46e8d251b3a) (w 0x28ce0048b869443 0x19444cc85e314ad 0x296e27b8c1a94af 0x2ecc35c865311fd))) (q (q (w 0x1e441fa84728d73 0x2412533c6511106 0x2812482c94b0c5e 0x19bc534c62f0b62) (w 0x24141848a6d8cd6 0x187c3c08bae920b 0x13a44a58a6b0c5e 0x29a4335478182e2)) (q (w 0x13a43c0830917e6 0x29a6317846a8f03 0xc5c18a827b0e25 0x1c4e2f08bac862f) (w 0xada563c4a7149d 0xb645e88bb1004a 0xada012c4a9052e 0x18dc2de8bef159a))))) (q (q (q (q (w 0x13a452788811762 0x2b462d28d32959b 0x7fa56dc31516a9 0x1954217827718ce) (w 0x9de2d085b90c5a 0x2c163e28d1d0f75 0x2202598ce8f1a69 0x13a4254887b16c6)) (q (w 0x2fec0ff48818f62 0x11542858c5505fe 0x2e0445e878f07d6 0x1f3a3c7c4e905ff) (w 0x1f8427488bd179e 0x2d5e378878496ab 0xe3a5b1cc110fc1 0xb945d8863714c2))) (q (q (w 0xe3e27484a917fa 0x22ca13bc2770d71 0x12a443d48b38956 0x225462b83ea94c3) (w 0x13a425481650a8a 0x12a40b28ce6912b 0x12a40ac8ce696d3 0x6ec1d78590973f)) (q (w 0x18c41594baf8bd6 0xc8c17088dd030a 0x285e0af8a168567 0x2b4e0758ad31389) (w 0x108e25384230a75 0x14ee2748b691129 0x74a44ac62f149d 0x33321e8ca3d07a2)))) (q (q (q (w 0xa4244ac4e9112a 0xfaa5b4cc830a22 0x371c5924bd1990a 0x15240b88a6b167e) (w 0x2fce692848897df 0x3ac56984fb0905 0x1e0c0cc85d695a7 0x2cd43508a011a3a)) (q (w 0xc2453580bd0032 0x312459f85b11176 0x19c404381711be2 0x2f63ed85f70f96) (w 0x22ee535830919c5 0x22ec3e54bf78fe6 0xa2c3ed86511177 0x115438983ea97f7))) (q (q (w 0x2fdc40a82891a46 0xa265c086510a9e 0x643a68b410d51 0x1dc4310828d051e) (w 0xa22389c17114d6 0xa2605e8bfb1992 0xa2442b84db1025 0x1f3205ec0bd17f6)) (q (w 0x2f605e828983b6 0x269c50682c310e1 0x34043f784750fd2 0x30542d88b2c89b7) (w 0x42c3e587d101ba 0xbac74287dd0056 0xa9404384751a8e 0x2b847374bf78516)))))) (q (q (q (q (q (w 0xcfc17982eb01ba 0x2fee14580ef0a02 0x136c5fb895710a1 0x5845e044db854a) (w 0x18842268bee97ef 0x1f2c3e98c0390c6 0x30762fb84751a8e 0x2fdc0a189f50a55)) (q (w 0x1f7401587cf1782 0x1f4415284751a8e 0x336c5f749f5983a 0x300c1b7850307c6) (w 0x21445f7cc491be2 0x1fbc417885512ae 0x2f42fb84db13ea 0x29b226dc7db054a))) (q (q (w 0x1fdc535830909ee 0x36fa4abc3390516 0x17444facaf70c42 0x280468e887110c6) (w 0xf322e8c3350fd2 0x300c59a8019019a 0x14042e88c491be2 0x17462fb80870fc2)) (q (w 0x2ec18485310f9d 0x17dc3ee802b0216 0x1f843e58501054a 0x136c05e89570ba2) (w 0x1fbc27b89048177 0x2ee14487db0176 0x1134324886312e1 0x136e02e851a817b)))) (q (q (q (w 0x11b409184571751 0x2cd426b8a5e8a37 0x1f82298c0870a52 0x16c43cb45d1937e) (w 0x5c433588830612 0x2cd43a947978ca2 0x11fc5a080b90a62 0x21c29484d71412)) (q (w 0x368428d453182e2 0x50c3d8851b8956 0x282423f80e1021a 0x140429884f702e2) (w 0x17443e582890776 0x1d4e3ec87db0176 0x1f2c3f084f70f2d 0x7144eb47ef8512))) (q (q (w 0x1b1c09141c5967e 0x12ac03f84f71bca 0x50c6558cad0f9e 0x14041dd87cb0a62) (w 0x3d41558b3e8a63 0xce429840f586aa 0xf3673783cc8a63 0x1bec14a80531bd9)) (q (w 0x1fbc29882888d8f 0x1f643ed87530176 0x14c62cc8abc8177 0x3bc175833d193d) (w 0x1c6c43840ef8516 0x2024412881b141a 0x8741bf80ef182a 0x16e46c682a508e2))))) (q (q (q (q (w 0x234c184862f0c4a 0x1bee2e885011766 0x18443fe8a51139d 0x11c413d859f06d2) (w 0xc8c193821d1932 0x195431788d30b72 0x76c3fd43279766 0x19ec2e486fb064e)) (q (w 0x17442808bb30c8e 0xc5e18b8cb6864f 0x19ec2e48b430c21 0x16e418b8a0f0c8e) (w 0x135c29384110fa2 0x1f2c2e88501064e 0x64c69c43178176 0x21c450687e501c2))) (q (q (w 0x269c3f987e90672 0xc72193c4751122 0x351c5068863038e 0x217c41b8395078e) (w 0x91430841c788ea 0xc7629583550822 0x1e6a37dc42d0f35 0x1bec308888704e2)) (q (w 0x19ec2e4831d0296 0x23fc19381c70a02 0x874238836906fe 0x31f42a885f7054a) (w 0x194c323862f0b72 0x1f3446983091766 0x2ec18b84f703b6 0xca441140bb8fb2)))) (q (q (q (w 0xc2444f87da838f 0x9c62d887cb0f9a 0x216c3fb894b100d 0x161c0dd83b2862f) (w 0xac45985af0b12 0x272c18a87f30377 0x11d43fa87e707d6 0xc244a581c6863b)) (q (w 0x29740dd8314838f 0xc740e387fb07d6 0xc5c280867b0b92 0x18b431786470ca6) (w 0x9c444186670c4a 0x7120ddc30908ea 0x1f420e2ca390b96 0x2ec0dd82718646))) (q (q (w 0xc7660a87e68377 0xc740e38c150ff5 0xf943c886630c5e 0x6ee05d81bb04e2) (w 0x21fc08680191c35 0x5c45358621051e 0x6ea00cc0ef0ee2 0x58413641bb89ee)) (q (w 0x28140ed8806838f 0x216c2d8862f04e3 0x13dc445866f0cd6 0xaa18ec7d10f96) (w 0x259c42b87a9038e 0x191c28088591396 0x71c3ce43278cd6 0x201452e89670056)))))))) (q (q (q (q (q (q (w 0x19bc2d88327140a 0x191c280867b0c5e 0x343423843278cd6 0x50c6c886fb8b8e) (w 0x19ac317866f064e 0x6ec18e87cb03b6 0x6ee3e884f70176 0x96c42c87131009)) (q (w 0x20143cb8860863b 0x227c403432790b2 0x11c4314899910b6 0x171c30083f50b92) (w 0xc9c18485b10446 0x199c31783168e27 0xc2418e87131106 0x2ec0dd87cb03b6))) (q (q (w 0x357c39e431789ee 0x1c4e1aa8e570bf6 0x1c4c3fa81db0639 0x1c4e28083550a56) (w 0x1f6a3a9c1db1009 0x1e7628082890032 0xc5c18487cb0e26 0x216a18bc0bb0376)) (q (w 0x16c4317865104e2 0x1802138c66f0cd6 0x1fbe55188d5046e 0x9c63e584f704e1) (w 0x1d4e42c8a050ea5 0x370455a86f504a1 0x24fc23f80351cee 0x2f0c4e5875f089a)))) (q (q (q (w 0x191c19c834d0ea6 0x19bc33585b10c5e 0x1c4c19d852909ae 0x140419a87cb010e) (w 0xd3c3ce425184e2 0xc5c3e5827104a2 0x1f7a0ddc0bb0376 0xca43e842518176)) (q (w 0xc5e197891484e3 0x1eba389c2711ca5 0x1d4e4308a2b178e 0xd02389c7130fc1) (w 0x272a17dc9cb05f6 0x1afe1f186170d7e 0x28da3cec647068d 0x2ef2445c9cb0c32))) (q (q (w 0x18644314891888a 0x12ac23549059396 0x1eb461d891586fe 0x135c335862f038e) (w 0x11b24abc5290a56 0x19ac3178cd7096a 0x140423a852909ae 0x1c4c138850112ae)) (q (w 0x3ba4abc0bb0376 0x1e8a077c50117f6 0x19ac3178915038e 0x1f740ed802a838f) (w 0x19ac32389cb038e 0x2f0c294896709ae 0x1c4c28081bb12ae 0x50c66c41c784e2))))) (q (q (q (q (w 0x255e534866a922b 0x1f2c07789150f9d 0x1f3248ac10b010e 0x245648a81431882) (w 0x1f140a3826d0f55 0x50c33586471396 0xf8c39282fa84db 0xac27b826c8c8f)) (q (w 0x2ebc1f5426d8a02 0x273e0ce861692cf 0x1f7c48a81db04d9 0x71c13887130176) (w 0x38e415740bb8fa2 0x27e4175828b1d0a 0x1cf405e841e838f 0x9642958e050ea2))) (q (q (w 0x2f62808355049e 0xc2405d8a9f0f95 0xa2c1fe426d84a2 0x383c4cc41c7838e) (w 0x16c430082718b92 0x96c3f083fd9106 0x71e3e681c709ee 0x317c2e486850fc1)) (q (w 0xc240e384fb0a46 0x16dc51c41c783b6 0x1f7471e87d28e27 0x1c0c3bf871306ca) (w 0x21c154816902d6 0xcec19c83350aa2 0x1f2c12d81bb038e 0xc24128826d0292)))) (q (q (q (w 0x71e0ed87cd0176 0x13dc33586510fc1 0x1e4c3ee426d838e 0x284c2e583390f9e) (w 0x94413684f70a02 0x1f640dd80bb038e 0x272c3ce8a388177 0x227c31783468377)) (q (w 0x357c6ae41c79296 0x9462e585490332 0x2bca136c5cb1b0d 0x18bc47484710956) (w 0x55c4ea81411846 0x308a154c32909ee 0x5044ea821f1312 0x27e21a3c1ad06b6))) (q (q (w 0x1aa21adc35504ae 0xcec513836581a6 0x1e4e226847f01ca 0x1f423cec4f70469) (w 0x227e28e80bb0d2e 0x245657a8b850281 0x12ac23688910a35 0x29ac4c887709123)) (q (w 0x26261468a6a9297 0x29d24c8c4751c15 0x308a4ccc05706de 0x1f42502c4f713aa) (w 0x38aa504c89f0552 0x21fc7424a1385d6 0x284e17586ad1426 0x2f8c08a804d16cd)))))) (q (q (q (q (q (w 0x147455080ba946f 0x2d24593856094bf 0x2c5c5f2836f02e6 0x1d7c2948527028e) (w 0x188c6da895294d3 0x5c42a48b3f0af6 0x2b7c015880510ba 0x11fc11b80eb102e)) (q (w 0x11343248d5f127e 0x282404387c714d2 0x24fe44f8a5f0f96 0xd1e19484f7068d) (w 0x1f142e58a430389 0x13dc19483470056 0x1da406983729487 0xca470481c51006))) (q (q (w 0xd1c043802b09ee 0x1bfc2938de10e52 0x24fc52180870ebe 0x1f2c44f8a0914be) (w 0x25e23b4c51d0176 0x357c0158a5d07a6 0x19244e5844d08fe 0x297c49f8a43068e)) (q (w 0x2ec3e5889f1412 0xf4e3e887690a3a 0x185c6af81990c8d 0x200442b85cb13fa) (w 0x1a3c1a3885b0056 0xf4c42c88230f86 0x2ec3e5889f1412 0x147405d89910a3a)))) (q (q (q (w 0x74c01683cc868f 0x24521e9c17112a6 0xf4c3e6832f09ee 0x1f8419a83390e9a) (w 0x50c0a58b170776 0x1d7c39e85290a4e 0x42c3e58347010e 0x147405d868b0bee)) (q (w 0x1da634587e08c8f 0x1e2c0e686f71b89 0x25c42ea816d1bda 0x5cc14a48018672) (w 0x15ec31181cd0182 0xd3c00c88010a92 0x11fc23e803506a2 0x36aa00cc33b0672))) (q (q (w 0x3702060c8630782 0x2f4513834d048e 0x1f32123c5290676 0x14ac06082470416) (w 0x19246af83390032 0x11fc01a8769066a 0x2ec323844d08fa 0x17dc3e583470a3a)) (q (w 0x5c474f87708417 0xc24402831d106a 0x1944502879d1122 0x188c2aa81cc852b) (w 0x1bdc50982f70352 0x17643c1878b0df2 0x11fc01a8999072a 0xc762d9823708fa))))) (q (q (q (q (w 0x252c11ac2350f99 0x31dc62f8e31063a 0x11fc01a829504b6 0x1d7c22684bf08fa) (w 0x50c3288671010e 0xa5629384d70a56 0x262c0b8857b07a9 0x2a7218ec25b0c02)) (q (w 0x2ad40b68b3f1b82 0x16c43008237063a 0x11f423f866d006a 0x2a7c226830905e6) (w 0x21c26b85250ebe 0x281218ec41304b6 0xb44a583d58612 0x21c4c5817103a6))) (q (q (w 0x13dc328823504b6 0x1f7c20984190836 0x2ec1a5869b052a 0x1f2c1a3820b0a3a) (w 0x11d43458d468417 0x356c5138988846b 0xa56718898b1aaa 0x1f7c14a879d0f99)) (q (w 0x1d7c39e852d0286 0xd2c34d84fd010e 0x147405d820b046a 0x289a323c7cb068e) (w 0xf5237bc98b0462 0x1f7c20c8a9f0836 0x1f2c11a869b0ca2 0x147405d83470696)))) (q (q (q (w 0x82e10586470a46 0x107a1eaca3707c5 0x14b4352811500be 0xf8c1ea874917c6) (w 0x113c24043d58dfe 0x1ed419789148c8f 0x107c1dd833907a6 0x13dc0a1814b0e9a)) (q (w 0x1d242948527066a 0x1bfc3af873d0f92 0x1f2c1a3808714d2 0x2ec34585f70416) (w 0xcd400c43d38a3a 0x52425f87c90cf6 0x1a96226852b0a4e 0x1f823a4c20b0f61))) (q (q (w 0x2c8a060c47d0182 0x1b1c3118549097a 0xcd46af833b048e 0x3ac07280c10fc2) (w 0xd429484bf0e92 0x1a94226847d08fe 0x147405d868b07a6 0x1f2c1a3820b0bee)) (w 0x183 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,220453289377796),(12,1416263396513195526004816695702513695490121761),(16,8117549280517546090629),(18,68917073712234370348417177),(21,127005673848919),(24,8412530502476195242009),(33,8523409189080039948375),(36,64987179143083960426365063),(58,65893984345899656381866117),(67,712789),(68,628947897750361596845895303334),(74,101716168220726),(75,788210208870621316),(80,130306960736462),(81,1153027619828269108),(82,10201243701),(83,1153027619761234080),(93,1153044664204722263),(94,314470623480495998646658342944),(95,141295700803648),(96,4888625279519465160981306510336032),(99,100067639189659),(100,117661972979867),(109,72846303851795110653861975),(110,378315564046663684),(119,2576106206328619425497815376535576),(121,3172948079714691497988),(122,18611281279261533536793045428534100000),(131,117657945956485),(132,38385424153325907069779974),(136,34155954870293305093595161),(148,65289927187904618030112904),(167,37222846541993165531156261240320630809),(168,62128917127173),(169,88255274414892394825711620),(187,1315079681447624741),(198,71335183677961894102401192),(200,25389656059914327467114502),(214,14295695541),(221,77379369594747981379911728),(226,4685981960860659916841),(227,77379369982050949377990697),(229,441404996392206386),(237,17181614261),(238,572010484829167641),(240,1026904284635766837),(245,1085493416425758873),(251,69275608653910),(256,1153061709118283964),(261,68916630787698120043798615),(263,391853304319385607),(265,508963388110798895),(266,756688853662072872),(267,71335183677961894102442152),(270,8892371100948692893864),(271,125355601207437),(274,15101239489),(276,1040432131384615062),(279,56631627227183),(282,1157557601895702615),(284,596756922297743321426035941526),(296,2576145825246207129008074863730724),(298,391835709717291015),(305,18610672678221916912980718385530798089),(310,4685981958108659130390),(312,140754602025014),(315,77380513806354688419471529),(316,106115355779217),(317,132504104681649),(324,17181614132),(328,130307497607374),(330,1000289707623639046233298214953),(336,1108009767241474195),(337,900799097895395409),(340,1080989269190254745),(345,9445764411013190820009),(351,549493036112338983),(352,869298094323564697),(356,101167352037526),(360,1148540514956067020),(373,51682885427219),(378,1040432131384483990),(381,787368252549702702413459669038),(382,1013430875390935221),(383,77380661380305079072628942),(385,495452588557656105),(387,619039843447665090482226553015),(391,1148555360442638431),(394,12953559214),(395,12684099636),(398,2787764670906650249698236657973256726442745880),(399,8265100717857529208985),(402,1062975421307985957),(403,633897844075997766992914153513),(417,105559626096665),(418,572019282331312175),(419,8412674656697672458304),(427,118478530806414892184436742),(428,75319768064036),(429,14905478154053365456928),(433,1153054010523525280),(434,1823986987821056006),(435,77380661326260234275913782),(442,70126220505421030774726681),(445,125907840344209),(455,564568667850718547932641304729),(466,1085491220154384529),(476,42540184510209612712206304548660781252),(478,140203907580077),(486,232759024621524335019698618374),(488,72542928559133546862944292),(489,4888625279519465160981306510360663),(490,277327888571856605312327032836),(491,9408911461862038323398),(497,3342426),(510,9445881504598132703280),(525,10805780496),(529,77379554490089514330611913),(535,1044961022799356073),(539,8892253978219376681096),(541,68009493737162027396350088),(545,1153061708514304183),(552,14351972260597132320786),(558,1126021967399051411),(559,328789163828887559),(580,1153042463034032300),(584,999917878962077846),(587,1013428127551529110),(598,132506252386457),(600,1040457421158785193),(601,74357830281905344559308966),(608,14757823148216879308818),(609,725163660230271057),(611,1144037465621504206),(616,1148538315932745878),(621,328798509677707281),(625,120411020501188),(627,15839486140),(642,38084705520614415068610564),(643,69275608629334),(651,9408812373322977894601),(653,8117526769664489889942),(664,9445818460256972906672),(667,8855428048465824129184),(669,5192925804618746507313085320536217),(677,213861857525859),(681,4685981958111746515017),(709,1071984270166769830),(711,74356280539203979342659716),(730,118209782145156),(733,8892375604550803497161),(738,8449626711987856973988),(742,508963389318815791),(744,14295220288),(745,77075773324008039138902151),(766,5192915896564665212248757197348905),(772,1148524020200972448),(773,8302025743844843970624),(779,572019281996005414),(803,47833453608979),(806,923348435872252049),(807,1819523526945357882),(818,62569327548896196110172296),(825,9445881516150320717996),(834,140754603065566),(835,314467601055266492132563820548),(846,213856219611140),(847,1153053461103419593),(848,216055242866692),(849,218254266122244),(851,213858904293420),(852,222652312633348),(853,3318039),(854,224851335888900),(855,945855437886111891),(856,508946892819054609),(858,100616656593031),(859,3350793),(860,77380144817425070427848873),(861,508950741579571237),(862,106115288604724),(863,38387564200847579361574966),(864,828762948898242724),(865,1040432130579177619),(866,360328107062009881),(868,2576143347552223256944969869574148),(869,3350805),(870,968380035039142038),(873,140753327587507),(874,436899746289295377),(880,3350817),(882,110621361583211282659147817),(883,3252517),(885,3350821),(886,3186983),(888,3252519),(889,3285287),(891,122105677200137505590386729),(892,216057927548972),(893,5192891141390952129435868169994412),(894,217707194990636),(895,3186778),(896,222105241501740),(897,224854020571180),(898,1324114368224616454),(900,106115288473652),(901,3285297),(903,3350833),(904,3219546),(905,110016935566889366577348652),(907,1126032413363544284),(909,1107986125592780823),(910,140754602934451),(911,3187007),(914,3350847),(915,1040432681274671254),(917,2416730),(918,3252549),(919,3318085),(921,3187015),(923,3252551),(924,3318087),(926,3317850),(927,103366241099830),(928,3244122),(929,572024780225306694),(930,216060880781411),(931,725163660230246464),(934,1819489987478298665),(935,3285329),(936,3318097),(937,76775644631271956001071145),(938,16846012620),(939,1153042463839420597),(941,3219805),(942,8892375605650314944687),(943,6241861716),(944,1040449725718405270),(946,69275675779162),(947,49482385776684),(948,17248952446),(949,1085497268072390852),(950,972895723387936791),(951,3219821),(952,454900949786730537),(953,140202833862860),(955,123709353959558),(956,1013416031178530976),(957,3285357),(958,88859848212345678522023959),(960,77380144799406816110223401),(963,8560329705973257527462),(966,2398315446753523138568),(967,9445881516150522290382),(968,9445858997602831007948),(969,2576098779897420217802135575928838),(970,9445813955009286176981),(971,9445881504597327388713),(972,77374979080490209713233961),(974,1148543263600713888),(1015,4169414570103011672108),(1023,9224218811452934684826),(1073,463922444504809545),(1074,1107986675685302422),(1075,846777897163497605),(1076,12349513892),(1077,13825794191),(1078,882795696649994373),(1079,9408812373322977894598),(1080,463922444504735766),(1081,314454301432251563378183651334),(1082,1071984270166614182),(1083,72544293883936524698296489),(1084,1153061708313116883),(1085,14698610901),(1086,990911775527551116),(1087,51682885394454),(1088,9445818456958840717336),(1089,140754603049180),(1090,8449514115399096279176),(1091,140752858087598),(1092,60480052568134),(1093,55617339782623201728381015),(1094,1008912431550562358),(1095,8117432152837407408192),(1096,66498779297091501177946199),(1097,1765446242194079790),(1098,77380107919436072361828561),(1099,224855832338438),(1100,49483727708166),(1101,77077323035185857238147232),(1102,995412079304810628),(1103,8892290002614120800320),(1104,123705863905344),(1105,454910297179234340),(1106,833250047998476328),(1107,833201119059836952),(1108,74357498236005668642955430),(1109,8523364151435908554902),(1110,572017632124526614),(1111,252556090025577527100190015492),(1112,833265441161150488),(1113,959382183109795993),(1114,68914675180595588157063192),(1115,9445818460257845174439),(1116,119307280056392),(1117,77380476786732208342081586),(1118,140202833838268),(1119,10805780544),(1120,16577396917),(1121,70124818818631641123307656),(1122,106115288473640),(1123,101715093749800),(1124,8892344075504718569632),(1125,490925348289396781),(1126,132506252288153),(1127,1031433178601300070),(1128,288262265613172780),(1129,1153054011127726268),(1130,49481915940908),(1131,7932928714643804070023),(1132,103366442524819),(1133,968384434159108228),(1134,1153058958325850293),(1135,1148519072331612310),(1136,4706083587042524787242653369860265),(1137,1031425481885687955),(1138,1026944422246678688),(1139,1736791),(1140,14497259730),(1141,833250047327371304),(1142,8560262140434176327816),(1143,140753663271100),(1144,118761551667401),(1145,100617327526020),(1146,12349530293),(1147,8117526766917590098084),(1148,69219120699707186621096105),(1149,72846340790327503502999688),(1150,56631627382820),(1151,1031444175731146949),(1152,10805780576),(1153,140752253845613),(1154,4685981958111276752969),(1155,8892199941622528811168),(1156,950360688727212182),(1157,123709756727450),(1158,9445746397715736690893),(1159,1085473625417785497),(1160,9076626847212990808115),(1161,8892344063958369771673),(1163,572019281996062790),(1164,9445818460806795600041),(1165,972883634733392008),(1166,118207768879236),(1167,84122774044758),(1168,7932928714643804045462),(1169,100615582834820),(1170,1153039166511784031),(1171,99517749108900),(1172,1153027619828400281),(1173,106113677393944),(1174,88515048603696),(1175,8560320698775009566884),(1176,3006554),(1177,1153061708850118878),(1178,49479231258628),(1179,2140029502323630850052),(1180,12685058222),(1181,32989040255012),(1182,53881573171255),(1184,1044961022799618249),(1185,1044961022799618212),(1186,7674768860557446594696),(1187,1548462),(1188,122060556427411),(1189,30528476322565931942617094),(1190,90712930852872),(1191,486444291267928132),(1192,9224412492627606724791),(1193,454892702644117542),(1194,3800470672084522532871),(1195,9445723876418863530172),(1196,1108009767845642418),(1197,508960090381426720),(1198,140204578291884),(1199,4685909891719534927897),(1200,97311141625888),(1201,454896551404675113),(1202,83015275585544),(1203,74357461319995124302078087),(1204,454914145604223049),(1205,5192893616968946265236065999093792),(1206,328801260268757017),(1207,97314363261008),(1208,38387896282777701094793260),(1209,1085493418774929609),(1210,8412616117598292582454),(1211,8892402629997260054577),(1213,1040433780048076967),(1214,508960089106333704),(1215,7121289990348245041297),(1216,74355727132375418844422291),(1217,508960089106333764),(1218,106115557138606),(1219,103915996954796),(1221,4169419059958408093734),(1222,101167217918125),(1223,990895282853126277),(1224,1157478436924219456),(1225,4169401049959085973511),(1226,103366241173541),(1227,247715573369208839),(1229,30240126844950),(1230,8560320698775009263749),(1231,255033179546521786635035754500),(1232,454892702174330888),(1233,1031445275444158597),(1234,3726571094801937383449),(1235,9371909852130196578344),(1236,9224480046622218576019),(1237,9261256434024983576612),(1238,4868332964281059952611038222991496),(1239,999917329071923353),(1240,1108009767241474203),(1241,828750302635278345),(1242,463901001746030614),(1243,292766963879641105),(1244,14905541204448148529184),(1245,1026877343580725289),(1246,118211795779737),(1247,17114505280),(1248,972883634532065416),(1249,328789163828887577),(1250,495452589698629654),(1251,508967237542346769),(1252,4685765752888469012484),(1253,572024230469492830),(1254,77077544414117043620905126),(1255,4685981958111276490793),(1256,972895730301067411),(1257,74357239909522245437104278),(1258,8855504633851362640032),(1259,60480052568102),(1260,124801348304932),(1261,2398324451752210907140),(1262,1144046262788087982),(1263,6789226034488081571913),(1264,8781695141208258961583),(1265,65288783476258500376731781),(1266,141303418191936),(1267,508966138030858257),(1268,9445746394416463552672),(1269,609136019352261012153253036185),(1270,7969898764533436194949),(1271,9076870067985173766183),(1272,9076838540034976899143),(1273,508946894630887441),(1274,140213118358474378349418364937538652921879),(1275,391858252256043027),(1276,222105711337516),(1277,120957017620541),(1279,1040432681274720431),(1280,463926292795432998),(1281,247724370536202263),(1282,9224453026123966021792),(1283,1148519072331612326),(1285,846777897163235461),(1286,463922444504735782),(1287,1153058959735431356),(1288,463918595878494230),(1290,9076843046387410083975),(1291,9445746396614681395369),(1292,108307264643080),(1293,12953559092),(1294,31132238206555001039691794),(1295,9445746394416463446176),(1296,633898146418133144992566648998),(1297,8892371100950437871782),(1298,360328106927792145),(1299,1819489987679658030),(1300,8523224525002509566087),(1301,9372026932528314458153),(1302,1031425481885761669),(1303,9076874545743393079471),(1304,101167217918013),(1305,1067478469435760787),(1306,70126220906302428157116551),(1308,572019282331623472),(1309,495452589698260999),(1310,1080943079768596521),(1311,454910296508121096),(1312,56631627399206),(1314,1148519072331636886),(1315,1153042463503786149),(1316,68010194880092556372541605),(1317,6494006103054195196039),(1318,864790645533081752),(1319,123709555384530),(1320,8486403092793753395252),(1321,9076870068535266418886),(1322,972894631594369157),(1323,1153061708850143445),(1324,140754603131102),(1325,140754267316417),(1326,8855473082259450224692),(1327,7859182262495784738903),(1328,123709756711065),(1329,100617462030469),(1330,77380144799411771899838671),(1331,77380661375803128712724693),(1333,454896551270432809),(1335,4169401060404647960601),(1336,68916889132204192324452512),(1337,46734814265348),(1338,508960089106317320),(1339,56826302738913760392159305),(1340,1080994217999302821),(1341,31131979875570177766735876),(1342,288263915149049900),(1343,12550865077),(1344,1787959290313760772),(1345,4685981958111746252841),(1346,4169401049959085973521),(1347,1153027620096835617),(1348,9445602263833748349104),(1349,222659628245087),(1350,140754603131087),(1351,3173083187703512612868),(1352,567485442510143532),(1353,66497856626595601866014800),(1354,8117549280517545885829),(1355,1153042463503851684),(1356,124806919282838),(1357,572018182081609760),(1359,508942496047636512),(1360,17248559230),(1361,59930095337516),(1362,564567156877839405092045127845),(1363,414377899525718020),(1364,436900845800652817),(1365,515045322516465967765447049350),(1366,106115288703030),(1367,15089819488501457166344),(1368,15089819488502061203481),(1369,140203907596471),(1370,274751466596843564),(1371,87046201079882417162092560),(1372,53332421550148),(1373,572010485097603104),(1375,14430150857),(1376,224306882388053),(1377,9076798001594171441302),(1378,131945757810729),(1379,123709354033353),(1380,1071983720276877513),(1381,106115490046133),(1382,5192893614550836907584659813474472),(1383,1040453574143418569),(1384,77380144718335430781952169),(1385,77380660758732454125559833),(1386,7674750854956036792453),(1387,1040432130444902532),(1388,140204243140801),(1389,1153054010523525294),(1390,108312969494662),(1391,12953510069),(1392,288263915149074478),(1393,1153042463839396004),(1394,1153027620095795233),(1395,869298094524989585),(1396,38386973823950983597916185),(1397,17249067120),(1398,328785314934104086),(1399,140203236270269),(1400,1085497814538813494),(1403,56631627014151),(1404,2662705),(1405,129757137453228),(1406,441397847553171511),(1407,247606143699950350403966746630),(1408,274745968568901640),(1409,1148555359906676951),(1410,69520614010078284644802584),(1411,2498650),(1412,17248559216),(1413,11216124835161333661712),(1414,100061396803607),(1415,120960709206212),(1416,140203571814588),(1417,436889300592959505),(1418,74357719596934553157623974),(1420,9076838516396282732694),(1421,504455940864090128),(1422,7084396500551491420312),(1423,463901000940683272),(1424,247720521641435143),(1426,61579966758956),(1427,61579966758961),(1428,167679415926828),(1429,33852284393686771224117264),(1430,59380406231045),(1431,981902929958609095),(1432,77380144776884975118581814),(1433,572006635061755948),(1435,116004651442244),(1436,56631425687559),(1437,378330957209452548),(1438,1148553161084879070),(1439,59380540940324),(1441,9445818459156521648305),(1442,2751774725),(1443,1153061709118423255),(1444,454889953395154949),(1445,140754267365564),(1446,360328106927792153),(1447,1026939476592099475),(1448,140203907596503),(1449,1153054011127464123),(1450,1085491219549634614),(1451,3006759),(1452,108306794856456),(1453,596758434119240258296737095852),(1454,59380540940356),(1455,486444289656987689),(1456,99517749117092),(1457,1153054010859184254),(1458,1157525167309062198),(1459,418884245046476804),(1460,9408870925616564355285),(1461,217711825920095),(1462,132506252124324),(1463,9076798001593969074199),(1464,77380144655277889709932689),(1465,8523395679932774949014),(1466,574473094970082794893887996036),(1467,8560262142083443769477),(1468,574473094970082798742581878982),(1469,8191327264457543311495),(1470,8523395679932774531204),(1471,990904630581133457),(1472,1153061708514369741),(1473,101167217918126),(1475,1067478469435760772),(1476,1468220762355195943),(1477,463901001544548359),(1478,2089231806845254059076751080964100),(1479,98414478770258),(1480,1765480330678886446),(1481,292766964148076561),(1482,9076626847213796319401),(1483,1148538315999994054),(1484,88255311515560969450618884),(1485,1076486768202145926),(1486,119859250946199),(1487,9445746396616023728281),(1488,436900845800595473),(1489,101167350997015),(1490,77379554490087314904653984),(1491,1035950524204638342),(1492,905307647540011140),(1493,1013416031379955872),(1494,140754603065527),(1495,9076838540037728886919),(1496,123709555384516),(1497,1153058959735431388),(1498,7969961819877565268121),(1499,40878426359450087458638502489129951382),(1500,4990042282926429514369593045598345),(1501,74357129233564152391721113),(1503,140203706343617),(1504,1085473625350602905),(1505,508960090515644448),(1506,7969822190145161535621),(1508,508960090381033489),(1509,1049447026616762533),(1510,972878685320454279),(1511,140203907326135),(1512,1153058958930034894),(1513,1126025815689494701),(1514,572024778681335852),(1515,508960090515800137),(1516,1085497268072390820),(1517,116004785676310),(1518,17114505409),(1519,423386199232012313),(1520,61579966758949),(1521,1842020078028251140),(1522,3468393257657514008580),(1523,990910679573217349),(1524,77380661294714143680905388),(1525,454917444139032612),(1526,8449622216635707965641),(1527,314470623701919990021456568361),(1528,1035925232349929606),(1529,1153054010523426990),(1530,391858252256043033),(1531,1085473625350545553),(1532,3320742718581713739782),(1534,1013430876733325465),(1535,990910679573143685),(1536,77077913344508114605703313),(1538,9408884439714182586569),(1539,1044962120431427623),(1540,9445881521099398504670),(1541,8117549289861649940613),(1542,8302025743298712903840),(1543,8781695141208057897161),(1544,1153061708514468047),(1545,8523368657784919343254),(1546,140753327792321),(1547,75869172064397314860966060),(1548,7933005276386621071510),(1549,140754267373761),(1551,140753663393966),(1553,137454792908988),(1554,9445881518900308132014),(1555,77379554490087314904318097),(1556,9076770979996205965462),(1558,118761551708365),(1559,9408879927867479834831),(1560,9076798002144061571207),(1561,1080994217999245484),(1562,1085495068914892964),(1563,9445746396616224137297),(1564,328780366661992465),(1565,1080973868241920017),(1566,118211795853513),(1567,14430150809),(1570,68010268698602297154412704),(1571,77380144848956864553558185),(1572,463926291520200745),(1573,1031448024491663561),(1574,1031441426146336915),(1575,4868293345967529398097962876371080),(1576,1126023616666280117),(1577,972865490711134217),(1578,9408852908469007302810),(1579,1153040266158547149),(1580,65289669010057028514816133),(1581,508967235931873297),(1582,9076798003793396162695),(1583,508967236401635369),(1584,1040449724912705683),(1585,100617461989529),(1586,140203907653813),(1588,534855084371945943980223701127),(1590,1031445275242733721),(1591,9076798003793396162710),(1593,65289410679057909309161607),(1595,75565980802257498342400033),(1596,1085493419378966716),(1597,968374537145335958),(1598,140203907653852),(1599,1648386740367253543),(1600,1013428677710069956),(1601,140203572076757),(1603,1144037465621381325),(1604,9076820502547864535190),(1605,101167352160420),(1607,999917878961823879),(1608,125906363785385),(1609,423386197419933718),(1610,123708816703633),(1611,69825028694060),(1614,1040432681274720422),(1616,75868618608025309768155305),(1617,27381194845),(1618,69825028612140),(1619,88859848212345678522023942),(1621,79171347292193),(1622,83569393803297),(1623,224855832567814),(1624,959366236768223379),(1625,123709689569481),(1626,1080985414120415257),(1627,14832804046),(1628,7859218300091782922393),(1629,554661822953447983371139596433),(1630,9408852905718818726041),(1631,140202632290487),(1634,1044961022799421613),(1635,125908511531209),(1636,17114734823),(1637,1125962035759685649),(1640,567515133149659182),(1641,6789163015433339715719),(1642,824251651280019591),(1643,1031445275242807497),(1646,131957302001805),(1647,8301971678658546483336),(1648,138003474981060),(1651,9445746396616225054880),(1652,9408884439714383716527),(1653,140203706032311),(1655,436884902009765913),(1656,954875284611965093),(1658,15101255893),(1659,16174915777),(1660,1026930679424852100),(1661,132506520920245),(1663,12349513875),(1664,463926290647785513),(1665,8707854098071546609758),(1666,463893304023654407),(1667,140202498072628),(1669,17181663413),(1670,140751247286460),(1671,995412079304810661),(1672,302086991293754122296082374694),(1673,463918595274121235),(1674,141295700672576),(1675,70427898945374174727151781),(1676,1031424932129742981),(1677,495452590436966473),(1678,495452590638293065),(1680,66498778815166203975770182),(1681,1148542163887775922),(1682,1153054010523426989),(1683,15101305038),(1684,77380144799411771899814089),(1685,1148555359906676919),(1686,138001058816150),(1687,10846928735012546469897),(1688,121502545084448),(1691,1648386740300070951),(1692,138000991568022),(1693,596756922851208703378961391785),(1695,7969961814928219381907),(1696,423386197419933721),(1697,508967235126427693),(1698,139644487065687),(1699,139652338819167),(1700,1080917243191697440),(1703,9408965512754148130991),(1704,7969714099905612619909),(1705,53332421533776),(1707,123709488275652),(1708,508967237744017488),(1709,4169455108549119524910),(1711,69826371084375),(1712,3763460089243790000132),(1715,123709689569425),(1716,124809335447748),(1717,30829305680793252013326340),(1718,16322195845417701916852228),(1720,49483727937542),(1721,8117549280517545934988),(1722,21761550277852453192908804),(1723,21762140573662811898560516),(1724,17531416839961858464342022),(1725,508967237542551600),(1726,14832746700),(1727,1810638),(1728,1040442028197036164),(1730,1153027620096835729),(1731,495452587550908438),(1732,999917878961954963),(1733,8560118009301034123397),(1735,1107986125795041430),(1737,132506520879230),(1738,454899300049502253),(1739,7933005263191407771793),(1741,217709812637783),(1742,140752723869884),(1743,990909029500354713),(1744,990909029500002437),(1745,9076870067985174806567),(1746,247607655078599311672366743558),(1747,454892702644117512),(1748,9076870068535266394247),(1750,3800484190580187258921),(1751,463901001410486280),(1753,391843405828792327),(1757,972861642219069576),(1758,9445746397715535364256),(1759,16782821947026167265237107175562993670),(1760,122407502795161738790109190),(1761,1107986675685302438),(1763,55531914371117),(1764,1842007985816510510),(1765,70125630574459423940616337),(1766,31131795439656287464644612),(1767,3800484189480675614761),(1768,968375087236694169),(1769,328789163828871193),(1770,125909182619849),(1772,4501446958981254275122),(1773,1035941177416278183),(1774,4169464116847885893676),(1775,292763116058746912),(1777,2089231806845364757556692634509316),(1778,14497259667),(1779,55617339782617703767531593),(1780,405353105199251460),(1781,3689727155044968611844),(1782,454899299512557576),(1783,140203236491457),(1784,463926292795170823),(1785,143617668984422448746939432964),(1786,77380144830941916288123055),(1788,1107986125795172502),(1790,62129789599789),(1791,145689183371308),(1792,30829748429675369062522886),(1794,222109872169004),(1795,1040433780786299047),(1798,15839535297),(1800,62127776071727),(1801,224306882404439),(1802,14647106637931078631428),(1803,56630687752199),(1804,6913015855),(1806,508950742452011053),(1807,7933005268139679883414),(1808,1787975784867184646),(1809,1148518522441375894),(1811,140202632290358),(1814,140204243165406),(1816,508966136890007593),(1817,123616465476733266517180420),(1818,140202631233590),(1819,67076786634811),(1821,4501469469831491633191),(1822,1040457422299799716),(1826,1031448573777649828),(1827,12953329760),(1829,12885942327),(1830,62127776047141),(1831,8191318192379988017206),(1832,12282405017),(1834,123709823557758),(1836,10883822211064196644870),(1837,3320796779372850855942),(1839,8560329707623531487365),(1840,3800434635039421308967),(1843,423386198627762180),(1844,8412706195643724668980),(1845,74357498236005667501957255),(1846,14905541230836763238432),(1847,3221561349),(1848,1148517972685094966),(1850,1148518522240155798),(1854,1031448024021803201),(1855,56081804714074),(1858,423386197420032007),(1859,25841275027464),(1860,14647043579839378432006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696955 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcd432480191abd 0x113406081490f92 0x82c3e5834707a6 0x147405d868b0bee) (w 0x2d245938b2c8033 0x293440340c187aa 0x302123c16902e2 0x13f43e480c18292)) (q (w 0x17dc34580190a02 0x1f2c1a3851d0176 0xf4e3ef80198416 0x1cc46b0837316b9) (w 0x2f8c2d8803501ca 0x2d24336847d08fe 0x1d7c18e8309089a 0x14ac5e18a9f09ae))) (q (q (w 0x32b412d80870a52 0x19c43e5820b07a6 0xd2c00c869b0ca2 0xc7628e80bb068e) (w 0x2d7a060c0c10f8d 0x1bdc1b983110b66 0x1bfc39e872d0e2a 0x104c17984fd1b36)) (q (w 0x2a7c29687b11692 0x82c060875f04b6 0x13f43e583470032 0x1ed21e9c087063a) (w 0x52429182950f3a 0x30439e83d30286 0x6434d87cb0416 0x147405d83470696)))) (q (q (q (w 0x663ed831d09fa 0x218c737824f12e1 0x140423f80e50d92 0x5243c980bc8183) (w 0x1404226847f01d2 0xa560aa8a048417 0xbee30b823105f5 0x85c68185c90c1d)) (q (w 0x16e42c9854d043a 0x8763ae8938842f 0xc7633d82370ba9 0x15c1bb43478c32) (w 0xf4e209897d078a 0x1b942ec81f11545 0x1ca43c183d3072a 0x104c6ac86ff0e22))) (q (q (w 0xf5655087d087a7 0x352225ec2dd0e4d 0xb8c0d645d5913e 0x3bc25e880a85c7) (w 0x50404682e30ffa 0x1e8c41983290e8e 0x3be636810b010e 0xac0758adf1015)) (q (w 0xf6a352c8330f76 0x38f42ca816906b2 0x14c0e8435986fe 0x1f140758be30352) (w 0x1cec07786a506b2 0x17ec6e0839f0dea 0x17543ef84191396 0x8dc1c980e1006a))))) (q (q (q (q (w 0x19246af847d08fe 0x19c434d875f089a 0x14ac26b841107aa 0x1f2c44f80870a52) (w 0x264428e80bb0032 0xf4a029c51d0176 0x1d1436d40ef889a 0xf56145814d0c46)) (q (w 0x2341ea84bd1031 0x38442f810b013a 0x16c419281d287ab 0x1ebc3a9805d144a) (w 0x12fc1e943259456 0x3bc23f832507aa 0x201c1ca885f0a9a 0xca417181411a42))) (q (q (w 0x135c0a18551010e 0x1d7a077c4130a4e 0x94c0e842e3889a 0x94e35086f900ae) (w 0x94c36d86b10299 0x94e17582c3067a 0x1d1438f8e370681 0x42c0a686db0db2)) (q (w 0x15cc2a685ac864b 0xda42d881690ae2 0x174512860503a6 0x149a1e9c3bb04ba) (w 0x21c20983d58ebe 0x8dc1298324897b 0xf4c25e86491abe 0xb8c23e847f072e)))) (q (q (q (w 0x104c29380ef120a 0x642a880871612 0x1a3c3e5810b00a6 0x351c28e80bb0d2e) (w 0x147405d84750d1e 0x2f9c1e340538fa2 0x3be4318395088a 0x205c129c44517bd)) (q (w 0x21740158adf11d2 0x140402f84f701de 0x12d43fa80bf0f8e 0x1a5c1dd847500a6) (w 0x1f92192c51d0176 0xac56f88e904a6 0x1ecc4d381110fe6 0x53c3e4411188ea))) (q (q (w 0x149c26b851d08ea 0x158c61142538826 0x18a431784730b0e 0x153454988e90b92) (w 0xe4c0a787c50652 0x94c48282e308fa 0x104c043852709ae 0x12d405d868f0222)) (q (w 0x94e1dd851d08ea 0x14043e484f7029d 0x1a3c192811104a6 0x14c25a80190176) (w 0x4461dd851d08ea 0x33141978b5b16c9 0x164c2a6802b06ea 0x14042dc80ef104a)))))) (q (q (q (q (q (w 0x13dc3dc80bf104e 0x1ee402f84f7029e 0x14c25a81110fce 0x147405d84750776) (w 0x357c35f40538032 0x11ca088c5cb139e 0x53e1bf84ab09ee 0x53c3e94253906e)) (q (w 0xdd600c8053064b 0x23a2088c5010221 0x444352847f088a 0x20dc41a84b50a02) (w 0x1a5c34784750fd2 0x2ea25ec51d0176 0x1f722b1c51d1612 0x2c3423f45878056))) (q (q (w 0x161c56f8471088a 0xdfc3e581110f62 0x14c25e856314be 0x351c27b83750032) (w 0x147405d84750d1e 0x1df424140538fa2 0x44643183950c3a 0x2ea1bacba907b1)) (q (w 0x85225ec51d15d6 0x1fcc19c8217054a 0x2c041aa42158fee 0x8543f08971049e) (w 0x12fc23e88630782 0x64043875f089a 0x147405d834b0d36 0x1044029852909ae)))) (q (q (q (w 0x15dc68842158a56 0x2f4419834d0af6 0x394423e87fd042e 0x202c22684bf1abe) (w 0x1fa412983390ebe 0x14ac26b8411042a 0x1a6c00c80870a52 0x2ec029834b097a)) (q (w 0x19c00640bd8a3a 0x12f46a380bc842b 0x2f0c3e940bd88ea 0x1d7c2964217817a) (w 0x1f4c04382538826 0x53c05e821709fa 0x6f42c540bd8032 0x21c3af414f8b26))) (q (q (w 0x1edc0a7800c842f 0x37944d187c50b92 0x1f244318d5f0672 0x1f820a7c44d0f76) (w 0x18bc61140c18182 0x82c3fe832f11d2 0x12d40a780c1106e 0x16e426b851d08ea)) (q (w 0x113423e8393097e 0x15aa060c529042e 0x53e1bf859f1ad2 0x135c34585b90182) (w 0x2ec3e587df0a52 0x14c05e80190a3a 0x8246ff80628183 0x15ec0e881cd0026))))) (q (q (q (q (w 0xe4c3dd83590f8a 0x1c8473786a080c7 0x18c07280eb0692 0x16c401a8601046e) (w 0x1134336847f08fa 0x2a7c3af830905e6 0x19c432887cb04b6 0x17dc5e184190d36)) (q (w 0x14ac26b84110182 0x147405d80870a52 0x2f4029834b0032 0x11ec5ac847280c7) (w 0x12d441b805f022a 0x14043e4851d08ea 0x1a2c2dc84f7029e 0x67469b40c18fbe))) (q (q (w 0x1e241a481cd0c02 0x7c410482110e4a 0xbcc3f783e30e7a 0x1f2c060825b153e) (w 0x2f4031850109fa 0x642a8851d0176 0x21c1ea406380a6 0x5a45ec87dc817b)) (q (w 0x1f8419a874d03a6 0x3062dc83950782 0xda41078e89078d 0x11f4222844f08e2) (w 0x2f439e87410182 0x1a2c00c87cb00a6 0xf3205ec51d0176 0x524043833906a2)))) (q (q (q (w 0x113423e847f006a 0x14c03180bd0fc2 0x147405d868b0f96 0x25ca05ec7d309ee) (w 0x1f7c00c80bd0956 0x8345018348817b 0x1dbc39285b703e6 0x218c2ec87830f16)) (q (w 0x1d7c226823708fe 0x104c6bd85271c62 0x1f4a060c25b010e 0x1a6c33880c118da) (w 0x147405d834b0bee 0x154402987cb017a 0x18c65684f70032 0x16b40c640bd80a6))) (q (q (w 0x189c31d8331065e 0x17242d886891846 0x1f2c3ef8c5f1c62 0x1a6c32884fb0776) (w 0x18c05e8523046a 0x2ec029834b0032 0x32b400c83250a3a 0x243a00cc05300c6)) (q (w 0xaa4029c01905ce 0x1f3c06d87dc80c7 0x50c05387ce8177 0x19ac1848190814f) (w 0x42c043865109ee 0x1a2c1458e8505d6 0x2f63b482890fc2 0x2f605e80631c95))))))) (q (q (q (q (q (q (w 0x21c4019844f1cb1 0x30650688630222 0x1134377875b09b9 0x295a0a7c8630222) (w 0x1a2c3f087cf0c7e 0x64605e818d8fc2 0x202406d89df1049 0x21c2105c1c3114a)) (q (w 0x36c09087dd01c2 0x32ac3e7807d05be 0x113439540db8286 0x2ea088c8630222) (w 0x640e181910182 0x107a05dc0bd0216 0x1be43a78a271726 0x30636786d10d56))) (q (q (w 0xd406080b901e1 0x113423f847d0676 0x42c3e883350ebe 0x306294852b0bee) (w 0x23ac078c1ad0f99 0x640e180870182 0x64405d80bd00c6 0x30644887d2817b)) (q (w 0x83e0a1819189ee 0x352405dc0bb017a 0x1f7c26180c0817b 0x14a426b852b0176) (w 0x248c09340bd817a 0x3e0078e668183 0xe5c10bc15101b9 0xbac08580871a42)))) (q (q (q (w 0x1f7c209852709ae 0xb9429b42358176 0x621a4c7cd0553 0x3840074095812a) (w 0x33543618121001a 0x32ac3e787dd00fa 0x34841ca80950286 0x104c29384d70032)) (q (w 0x18c11a87df0fa2 0x50c0c880bd0176 0x1a5c623400f817a 0x31f472587e080c7) (w 0x14a426b800f00a6 0x1f4204acbc30fbe 0x13dc6c9405380a6 0x3c02983390177))) (q (q (w 0x21c10b87de80a7 0x3a1402982eb0216 0x13dc15440bd8516 0x135c1a44191900a) (w 0x2f40c884130a4e 0x6404a814300a6 0x1fe469d880280a7 0x29a04ac1c311d6)) (q (w 0xc7c3e640a78d2e 0x17dc105888e817b 0x206411c885e8323 0xc344b0860e8417) (w 0x82c6af89710b92 0x12fc23f80e10322 0x25463e875f089a 0x10440a784d700c6))))) (q (q (q (q (w 0x21c23a852b0a52 0x16841dd85510386 0x2562fb81eb0b72 0x154405384f70321) (w 0x640078053012a 0x29c06d80ba814f 0x14c0078019012a 0xe5446787ce812b)) (q (w 0x149c26b8d210726 0x14c04a87df0826 0xf82029c00f0032 0xdfc25580830b46) (w 0x14ac20887d3012b 0x14c007820f0032 0x100c69886b8801f 0xa04031860d0822))) (q (q (w 0x14e2dc85a10d2e 0x3852031cc911015 0x68466840a781da 0x30243ee8a011a3a) (w 0x351c3ed86510d16 0x13f428084fb08ea 0x1f7a05dc00f0bee 0x36e27e808704a6)) (q (w 0x2e4205dc0bb001e 0x347450087110466 0x1f3417281ac81db 0x135c184896a8323) (w 0x31f434581a1941e 0x1f446a385b90ca2 0x6423a85a100a6 0xdda0f5c0bb001e)))) (q (q (q (w 0x82e1e483c5002a 0x11ec1ca8d370589 0x1cb43c18d590416 0x13f42808d9b0e22) (w 0x1544107c7df0826 0x2ec14581eb010e 0x2ee00c8191001e 0x3c27d84751c9d)) (q (w 0x14040c680da83d7 0x366a05dc0bb001e 0x1f7206dc20b0e5a 0x17dc3458c0901da) (w 0x231c304418d8ca2 0x7a2105c1c30fa2 0x15d450085a70326 0x18ec6a742178776))) (q (q (w 0x9a40b482170fba 0x281463b8947055e 0x82c655807d09ee 0x643ed818d0fbe) (w 0x50c27e850109f6 0x194400780bb0a46 0x29c323420b8516 0xf141b78d9b0d46)) (q (w 0x642053c3951c2e 0x27da105c0190416 0x31f41074217889e 0x1544007808709ee) (w 0x1a82105c28b0416 0x5403086b3042e 0xe5470b83c50792 0x641058190802b)))))) (q (q (q (q (q (w 0x646316859080c3 0x18600780611a89 0x90c4d641eb83d6 0x251c69582690bda) (w 0x634655829500fa 0xeec28e87cf0fb6 0x13f428084fb0ca2 0xe2c0c3886c831b)) (q (w 0x1f409080f7001a 0x1f3c65582df19aa 0x640f5818d0286 0x351c03080bb001e) (w 0x2502030c00f08ea 0x249423640bb8c66 0x12ac27b84750d16 0x636030800f0fa6))) (q (q (w 0x1cf41ad83090529 0x6343ef8ccb0f36 0x3c4df865109fa 0x14b426b8c6c83d7) (w 0x1f4c0f580950822 0xd6a0f5c0610032 0x307a105c73d144e 0x2cc27b8de5012e)) (q (w 0x20c141843d15aa 0x50c3e98cab0956 0x7ac00c80610d16 0x19941f54097937e) (w 0x3422a8269007e 0x48c4748da1128e 0x13dc6f2864d052a 0x1f4c65584ab0106)))) (q (q (q (w 0x25c19286510286 0x26fc030801903d6 0x25e00784751a8e 0x1f7c665841b1971) (w 0x1f4c3e782df031a 0x18404b8e350ca2 0x351c00c800f09f6 0x1ab2007c475001e)) (q (w 0x69a030c0d3019a 0x25e01b83950e56 0x13dc474887708e5 0xe5405380da831b) (w 0x36e00787b0814f 0x14a423f844d09b9 0x175c20980a683d7 0x38ea053c395138a))) (q (q (w 0x332c2eb89c508ee 0x13f432780a71aee 0x1aa43c1875903d6 0x36cc6b586a10d3a) (w 0x34c06683370666 0x36c0758115058a 0x19c400c81c3010e 0x32b44df828b0ca2)) (q (w 0x632053c00f137e 0xbac59d41eb896a 0x1a2c0ed420f8022 0x85e05387cd0fbe) (w 0xeec03286b707c5 0xcbc611818d096a 0x70c28e84750f9a 0x13f410b8ccb0bee))))) (q (q (q (q (w 0x4546d98011041e 0x6404380db01d6 0x29c00789bf0ca2 0x31f40f58c2280cb) (w 0x1e7427b832f11f2 0x1940a181490f6a 0x11d432889bf014e 0x19600780190a3a)) (q (w 0x15ec1a38b57034d 0x640e187e1115a 0x3ac241803708fe 0xe7c39c86f4814f) (w 0x29c3f089cb034e 0xdc30c844d012e 0x324c241847f0462 0x3ac03280190386))) (q (q (w 0x19423a8d4701b6 0x2b6c48c88e080cb 0x14c34b82810b4a 0x15e45c78e7480a7) (w 0xdfc1ed40978326 0xa9c59f40a78b46 0x6362fd85f906aa 0xa5c16b8b951271)) (q (w 0x11dc2be41a78c7e 0xb5c0d641eb8c3a 0x113c0698d76841f 0x120c1cd847f022a) (w 0x202c5688b30842f 0x2d940888adb0502 0x135c0e18809102e 0x70c08842358a52)))) (q (q (q (w 0x2d9a088c0650032 0x14a423f844d01a6 0x1f4402987d28473 0x14a426b84110222) (w 0x6403282350a56 0x357c38840538fbe 0x44617d85cb0e42 0x26fc03280530fc2)) (q (w 0x14c007858680a7 0x8d603287ce80a7 0x94e31f868b14ad 0x454241802f0471) (w 0x8d412987de8473 0xa56171847c84a7 0x15fa153cb0d01b5 0x12fc311818d012e))) (q (q (w 0x29c3ed85490ebe 0x10443e9879b0102 0x6404384790726 0xa5407086511996) (w 0x53c6658217054e 0x19406d852b0a52 0x194404380190386 0x25e3e6805304a6)) (q (w 0x91407a8af10c1d 0x17242bb83550c46 0x357c3c9847d0676 0x16943af844d097e) (w 0x206440b880b066a 0x53c11c80e90822 0x70c043852b0a52 0x16842dc860e831b)))))))) (q (q (q (q (q (q (q (w 0x188c12280f51062 0xcec2e4857706aa 0x20dc19a8d5f0f26 0x12fc23c80e90822) (w 0x21c29582390ebe 0x3d431142178a52 0xcd43c985490676 0x14a425f87e10fb6)) (q (w 0x7543138c8884a7 0x29c2b9856b03be 0x169412985b906fe 0x6340708411042e) (w 0x1d7c23c839301d2 0x70c032814f0472 0x36c294852b0032 0x1f82053c7df010e))) (q (q (w 0x29c3af84bf1396 0x14a404382e308fa 0x1f7402980970f9a 0x38ca029c00f0056) (w 0x7ac70980d3019a 0x194469587ce812f 0x14c04b85c909f6 0x14c6a2806501b6)) (q (w 0x3c01587dd0f9a 0x5a41b488f680a7 0x19b42d88b3f0ab6 0x168c49740978a92) (w 0x14c1078234814f 0x5244df40538032 0x1f7a0a7c0db00a6 0x50c16d8329120e)))) (q (q (q (w 0x14c0a480190fa2 0x1eba0c6c23501b6 0xca444581d592fe 0x1bcc0d2421785b6) (w 0x22b411687230066 0x172c0dd82fb0c2e 0x85c414869b09ee 0x14740a7818d0bee)) (q (w 0x50c03280190386 0x36c02981470292 0xb6c0ea4065846a 0x14044df88290652) (w 0x1943ee414f8286 0x3c00c802b029e 0x36c02981470292 0x6411a820f046a))) (q (q (w 0xdfc6c083dc801f 0x397c2558083189a 0x16e40d08c7c8033 0xfb42b540538ca2) (w 0x2ec459406587e2 0x138c1ee83ff07d6 0xdfc2558083012a 0x2fcc1358df4812b)) (q (w 0x640c2802a8177 0x1a540ed40199c7a 0x13ec5ed8ac681b7 0x1f6a0a7c4e91a52) (w 0x1f2c3e686950f02 0x1a54075814e831b 0x6861ca896c829f 0x26aa0eac00f0fb1))))) (q (q (q (q (w 0x152458e809702d2 0x8d60c681d4842f 0x1f741b481a10fa5 0x18bc3e587b108e2) (w 0x13a425682350e2e 0xcd453d423583aa 0x8e65008ded06de 0x75434a81db0469)) (q (w 0xdfc2cf83b8846b 0x76c0c642538b72 0x8d4253843904a6 0x63623a81d50d2a) (w 0x320211ac5530fb5 0xf144318369088a 0x151429f841109f6 0xe5427481650952))) (q (q (w 0x75411287d084a7 0x1f9414588ba844b 0x1fdc2e48651175a 0x1fd43f885531a3a) (w 0x9ae0c687e90fc6 0x12a444a81590a89 0x1e5c3e4429589d2 0x1f0c3e387b50aa6)) (q (w 0x20da14ac4e9052a 0x71c3cb830b04a2 0x1ff4418898b02e2 0xa562748295106a) (w 0x8e642c8239064d 0x1cc41bb81710f99 0x74c0cf801b0d5a 0x68411c825b03a2)))) (q (q (q (w 0x8e6043805f1a26 0x96c0e380cd1439 0x8e441a87fd1062 0x13a40c6826b052a) (w 0x71e0ed822503aa 0x22f42fe83091259 0x1d5211cc25b0ca2 0x339c2a285fd18ae)) (q (w 0x1f7c254815909d2 0x37aa135c7cb0f62 0x74c3e6819f02de 0x6843ef825b1386) (w 0x21c68987cb00be 0x8940e3826b0aa2 0x71e3e9818d03aa 0x71a135cbe30e61))) (q (q (w 0x245c3fb41c783b6 0x21820edc7f50fe2 0xa56402885917de 0x12a462483691761) (w 0x8d43e4885b100e 0x154c1234235852a 0x6c356873106ee 0x96c4e181d3033e)) (q (w 0x344c02f81a1052a 0xe540ed82350216 0x1a34112834b010e 0x8d60ea818d038e) (w 0x254c0b8833504a1 0x1ff4418883704b6 0x63411a87e9106a 0x7540e3868d044a)))))) (q (q (q (q (q (w 0x17c12381d2846b 0x36b440c80250f92 0x1f7c12d834b10b6 0xe540ed8225046a) (w 0x6340ea81c70d1a 0x8346e987c2848f 0x357c4098aa3004a 0xce42e585531472)) (q (w 0x76c3ef825b048e 0x1a34112818d072a 0x76e11a81d5038e 0x357c11ac3351cc1) (w 0x172c0e285b30afe 0x20d441888370a92 0x8940c681db0fd2 0x76e0ea81c70d1a))) (q (q (w 0xce4123c72b0349 0x160c6af80330676 0x1fd43fb85cb138a 0x18cc6404251872a) (w 0xf142d883690ad6 0x2ce45fc42959c62 0x3bc30e844d089e 0x14f427d886310e2)) (q (w 0x104420b87af02c6 0xe5427484a9052a 0x67c00d8dea81df 0x17c0d089c303a6) (w 0x3bc3e441639a26 0x21c430825b02c6 0x84455b40ef8aa2 0x357c1f18aa30dc2)))) (q (q (q (w 0x172c51c816318b6 0x94407787df04b6 0x1544346800f010e 0xd5404f81d281df) (w 0x1d2c108820d083a 0x28e462f87111546 0x27e2e5825b1abe 0x3bc3f48835106e)) (q (w 0x71c34681db0aa2 0x7540c685ad001e 0x299a077c7dd044a 0x37620b1c4e90d1a) (w 0x3984088864b05ee 0x2a0c4eb8d5f0b66 0x34542e581c5122e 0x2f7429d41118a92))) (q (q (w 0x11d441387c70d32 0x71e25387948343 0x94179894b0ff5 0x275c6af88091cc2) (w 0x7142d98df11506 0x34543dc88230b96 0x21c0d081c70d32 0x7520d0c3bb001e)) (q (w 0x7160c680ef038e 0x201462483691b3d 0x218419c8817004a 0x68427488590f8e) (w 0x138c65983e0838f 0x31240e983690096 0x8d20edc4a702e2 0x28e44eb8d5f0b66))))) (q (q (q (q (w 0x8d612d880714ba 0xcd44eb8d5f1cc1 0x2d742d987e10b96 0x1a342538bb106d2) (w 0x9463e581d501de 0x56440989230a35 0x1f0c42d8da10672 0x71434681c704a2)) (q (w 0x75427487cb0342 0x180a0d0c18d01de 0x6ee2e581bb186e 0x1a6441381111045) (w 0x1f2c0c6800f038a 0x6ec3f0411183aa 0x13a43ef825b0472 0x6343ef41bb894e))) (q (q (w 0x42c1978216838b 0x13a40ed82350696 0x16a40d081bb0d1a 0x96c0ea818d01de) (w 0x6863e58111038a 0x7140d0809f10b5 0x3c08881bb0d1a 0x1f2c0c680ef0776)) (q (w 0x108c1f5409f83aa 0x129c1bf84e316d2 0x2fb431786670b82 0x7546ea809e8223) (w 0xc5204fc7dd01de 0x255c31b8629172a 0x13a41948a1681df 0x6865288ad2831b)))) (q (q (q (w 0x21c20c6c6990319 0x7520ddcd1d0cf2 0x19dc15f418d831a 0x1bbc14786a0838b) (w 0x386433b81a50c46 0x1f440c6809e838f 0x76e2268764831b 0x280416188711422)) (q (w 0x1f4a10bc339106e 0x8d63ef87e10aa6 0x12b40b183390fc1 0x8e60ea84a9031a) (w 0x94634a8b631101 0x244a11cc2390f61 0x6ea147cd29174e 0xa3c3e98a011746))) (q (q (w 0x1f3c3ed82df0d6a 0x1a54274809f08ea 0x8e40ea82510f62 0x12a40b187e08377) (w 0x9460dd81d502c7 0x2eb42e4869f1609 0x1f0c3db87c90d1a 0x6ec11c81d504a2)) (q (w 0x8d6338823484a3 0x302147c2031471 0xb7c11a80831b42 0x1f6c27484a90f9e) (w 0x356c12b8a38846b 0x275c6af839b1af2 0xcec19a85cb122e 0x94411a87b0852b))))))) (q (q (q (q (q (q (w 0x75404f82390376 0xe6c30d8dbe8377 0xcd44eb88890cf6 0x27d423e42358676) (w 0x71a11cc57b0906 0x22240f5839b01a6 0x71e2a4867913ae 0x94634a878f106d)) (q (w 0x94468980d31719 0x1a545b1828b1b2a 0x6ec0c681d5029e 0x36c0d0880684a3) (w 0x1a540a7833304a2 0x6ec2a48e1903aa 0x53e0ea8b55031a 0x2d8c0a782ff10b5))) (q (q (w 0x53e0ea869509d2 0x21fc2278d951391 0x43407a41a188fe 0x11e43548623144e) (w 0x16041cd81a101ca 0xce411a86750472 0x34c19d83350a92 0x3962fb8339038e)) (q (w 0x70c07286950511 0x6ec0c681d5029e 0xd92072c7db013e 0xa2c6ca89f9019a) (w 0xe6c6b640f59c2e 0x120a086c9d71112 0x4320a7c0e90736 0x152470c80cd01a6)))) (q (q (q (w 0x13dc1978096821b 0x63407a81ba812f 0xa4c0e5876481eb 0x1ca434e844f05d6) (w 0x2d741ca801b06e6 0x1a342d88ad3167e 0x152400780871906 0x25c40341a19c2e)) (q (w 0x2b1c10b40978342 0x3d404b862f0ca2 0x6340dd81d5001e 0x1a34138810c812f) (w 0x1f840dd809f0386 0x1f3a07ac1d5012e 0x13a445e87cd034e 0x75404b80f50fc2))) (q (q (w 0x1f7a04bc7db013e 0x1f6c19c81c3052a 0x27c0c680e5012e 0x13a413b8716812f) (w 0x2562d1809481cb 0x2e7c53088ff1761 0x1ec4274868d0952 0x3d604b81d50fc2)) (q (w 0x4364e282c30b05 0x2794072418d8b96 0xe540c687de8343 0x25c0d080950fa6) (w 0x3d43d8800f013e 0x1a64129418d83aa 0x2024305888a834f 0x12a427481a7104e))))) (q (q (q (q (w 0x25c0d080950fa6 0x229c3d8800f013e 0x75407a81c3031a 0x1a54072418d813e) (w 0x104412b860281cb 0x13ec019853d1af2 0x172c48289c50b06 0xe5419d8335102e)) (q (w 0x27145d185828343 0x68416f87df0b96 0x1f4c25481c3072a 0x13a400783391202) (w 0x3940c680f5012a 0x25604f809703aa 0x27142c18033048d 0xcec2e58d5f072a))) (q (q (w 0x25604a87b081eb 0x29a0c6c6990565 0x2712053cbed0c66 0xe5407588710cf2) (w 0x160c11882468343 0x1f7c2e58a3b1abe 0x70c1ca85d10342 0x20da0d0c1d501ca)) (q (w 0x69e4df88291cfa 0x7120ddc0e50fbd 0x434456857903d6 0xa2c16281bb0b96) (w 0x7540d081a701d6 0xdfc0778bec821b 0x1f3c16d87d3094e 0x4343e884e90d32)))) (q (q (q (w 0x1f32077c1d50342 0x75427487d1031a 0x61405340ef81de 0x25c0778094814f) (w 0x113428240ef813e 0x385c5fa887101a6 0x436689839501d6 0x1a341b385c10ee5)) (q (w 0x63627488611906 0x28ec12b861f15fd 0x2eb42e483fd1a36 0x1a3445e83090f9e) (w 0x686689855109d2 0x1f820d3c28d1b49 0x3c086818d0342 0x4360e181d501ca))) (q (q (w 0x13a434681110fa5 0x2540ea80ef021a 0x4363f08097013e 0x2bfc3ba834d0e25) (w 0x28e2088c1a70d4e 0x44412b830d1196 0x172c123857f0c3e 0x7c455183448223)) (q (w 0x70c2a880cd0222 0x172c6af8a3b0672 0x754072810d0fbe 0x254077809f012e) (w 0x2fd40ed8482821b 0x2062088c39501d6 0x4443e6820f1ce2 0x6143e64111801e)))))) (q (q (q (q (q (w 0x312c03187fc831b 0x1f3405387d280c7 0x29e0ea84e90222 0xce43ef80f500c5) (w 0x13a40e1810d014e 0x27c04b81d501ca 0x18e3ee809501de 0x10a04acdc71569)) (q (w 0x10e0ea8063001e 0x2ff43178c510fa1 0x25e0ea804309d2 0x27e0ea80db0085) (w 0x25c19c81d502c6 0x75402180250f9e 0x19b453c82b8804b 0x1ddc4b38938812f))) (q (q (w 0x18bc37d4097812e 0x2b8c628866f0442 0x29e27486990646 0x10c05382ef0359) (w 0xaf404f81d5004a 0x396523848881b7 0x36c3e88aad05f9 0x36e0ea804309d2)) (q (w 0x392077c25b1ba5 0x57447240e59272 0xcbc58e816907a2 0x75401280430f96) (w 0x27e06d834b013e 0x18cc22a8379012d 0x2ec4314862f0c6e 0x25e25384e9149e)))) (q (q (q (w 0x18cc177821d152d 0x129c5278acd1492 0x1a542748d250b32 0x27c012804300c6) (w 0x25c06d834b03aa 0x75404f804300c6 0x344508bcc804b 0xe3c5a78bb1070e)) (q (w 0x10c45881d50952 0x1de204fc0250386 0x3c04f87b91256 0x3e012804303aa) (w 0x21204fc1fd17e5 0x28840b38d8b007a 0xb843bc82811186 0x349404f897b0fa2))) (q (q (w 0x13a4031859b0d2a 0x42c012804303aa 0x29c3e8400f801e 0x3e007804303aa) (w 0x167434a84390175 0x13a4031800f012e 0x3e012804303aa 0x10c0ea84e91ca9)) (q (w 0x370a007c00f0672 0x1cfa042c2d70c86 0x94021800f065e 0x960d98084801f) (w 0x21633685690571 0x24e204bc38b0ae1 0x23fc042800d175e 0x18dc22b84550716))))) (q (q (q (q (w 0x2ff45d886290c5e 0x29e274854d0952 0x10a04bc18b012d 0x2b140e940bb865e) (w 0x5a43e587b100be 0x13a405d8c79163a 0x8941a58043014e 0x1f4c031800f03aa)) (q (w 0x21d411e81e8814f 0x344bd81ff142a 0x2ee315829b0532 0x13a4650832f0109) (w 0x61425880bb03aa 0x165c72f842f0086 0x18c007854d014e 0x7542748a488087))) (q (q (w 0x16542b580190b86 0x15340218e3d06fe 0x2aa2007c063001e 0x3fc45540198296) (w 0x18e0a589b68087 0x294a042c45b1771 0x2ddc00640a78bba 0x36e06986a28177)) (q (w 0x1f5a07ac1951be5 0x4d4335410d810e 0x14fc329810d1216 0x21ec3ea411189c2) (w 0x2074007881e82c7 0x4460888162830b 0x58e08a8b6f0791 0x656007849b0fad)))) (q (q (q (w 0x1e6a0d0c00f0fa9 0x11c16941a7828a 0x1a643298c1a808f 0x21c0d041ad89c2) (w 0xfac28688c88343 0x57c0a089d507f6 0x74a0ddc3291c1a 0x5c402f89a10456)) (q (w 0x6ee27881ba838b 0x1f540e3ccf50fad 0xdac5ae41cb8342 0x76e08681ca83ab) (w 0x6ee0ed81ad0375 0x17040f5c1ad07d5 0x2e7409d420f9c1a 0x14342a083ff0932))) (q (q (w 0x19ac3178655041e 0x6b434c832902be 0x16420d6c1db0c8a 0x6ea0edc54d1c0e) (w 0x2e920d6c4f1035a 0xfaa0ddc4a10a1a 0x1a646738329143e 0x594251853f0a12)) (q (w 0x309a107c4f10d32 0x142408842178a1a 0x128434c83eb0223 0x12542668518843b) (w 0x121c1db42258922 0x179c1d683d68457 0x18f42878e2c846b 0x19b4328869a8473))))))))) (q (q (q (q (q (q (q (q (w 0xbc2c042478cde 0xb657b8115005a 0x116c14f81010195 0x203c043880c8197) (w 0x94e043881e84a3 0x105c1e94185830a 0x1c0c3bf85b684e3 0xa56280890484ef)) (q (w 0xa9e226850310c5 0xaa6043800f1075 0x1be2159c51505a1 0x2f6215fc735127a) (w 0x128c2a142c38b72 0xb862e0857085a3 0xba2171c4ef1889 0x3882175c1251c3e))) (q (q (w 0xe642c142f781a2 0x143c16841a38346 0x286458742d18d26 0x2ca413042fb8226) (w 0x15fc5c4857c85fb 0xc7e14b8d2285ff 0x33e06780d50d51 0x226a17fc73705fd)) (q (w 0x134c1f5432382ca 0xc962a683ad0c72 0xc9e65884571361 0x1a821a2c0fb0ba5) (w 0x152470c4347819a 0x18c432f82b48693 0xd96451846886b3 0x11ba1b3c25b1af5)))) (q (q (q (w 0x96c0e6436f9a2e 0x101c204849086e7 0xe3e02f8b1e86f3 0xce02780330229) (w 0x58a06dc0cd01b5 0x81c1aa439780be 0x13c4cb439b8422 0xede2a68786873f)) (q (w 0x4ca1dcc0c3026d 0x1a41ed41338996 0x129c29e40698756 0xf462848c6e879b) (w 0xf321eac4e508d9 0x13bc60543cd89d6 0x90c04d43d787ce 0xbfe17f86fc8487))) (q (q (w 0x7421f0c15b16e1 0x80c59f43ed84b2 0x2d0a1fdc5b31472 0xed2137c26f062a) (w 0x90a18acb9718ba 0x13c3514243881a 0x127c24743b580aa 0x19145dd43fd88a6)) (q (w 0xffc43c886e881b 0x2ce45c543ff8806 0x19b4303866a882f 0x9be34b826e883b) (w 0x2d1a20fc63d1519 0x1a3c20f44238d1e 0x1654120858c885f 0x17cc32083a70a9a))))) (q (q (q (q (w 0x1e45d444398bde 0x113e1f28c86887b 0x3612237c63d1679 0x14542374473850a) (w 0xbc1d0446f8bc2 0x2a9a23bc3c50796 0xec460940d581aa 0xa7c08082ce88f3)) (q (w 0xa1405a447b8c8a 0x8242b0428582c2 0x11fe0a38c3888fb 0x2c3a241c6570d05) (w 0x1a2c5c0438b8716 0xf5e00483d6890f 0x1524117802d126d 0x8c1fb838c845f))) (q (q (w 0xd1e069834687ef 0x18fc34486310595 0x190c1d58e6a8913 0xad416386ae892b) (w 0x190c58c44a7852e 0x153418d8306895b 0xc1e22d84570c5e 0x4041f585bb0765)) (q (w 0x1624169840713ba 0x257432d800b0f0e 0x153414b83070c72 0x129c0fd81fd0c86) (w 0xc1c31c89b10602 0xc1e14b854d0c86 0x6242b682230571 0x15340dc81ff0447)))) (q (q (q (w 0x1d52253c307052e 0x3141d986391282 0x88c0ff84ad0202 0x129c3c38589080e) (w 0x1534321800b060e 0x2b5c2c64307852e 0x15343218a2d0b1e 0x15aa203c307052e)) (q (w 0x16e460b841d113a 0xebc25685f31272 0x6f43c38589008a 0x331414b8643092a) (w 0xebe183800d0a9a 0x62c08384ad16c1 0x101c16c8297075e 0x101e0de82d2875f))) (q (q (w 0x62c11189870571 0x16244f081bd001a 0xc1c14b854d0c86 0x32449c87fe883b) (w 0xebc69186510bd2 0x107414b854d198a 0xa5c2a682228193 0x1e1c02282d28447)) (q (w 0x62c00643af837a 0x62c4ce800c883b 0xa5c2a683af001a 0x32632180c9060e) (w 0xebe32183b11cd5 0x125656e831b0571 0x7fc24a841d0add 0x190c2c681b90446)))))) (q (q (q (q (q (w 0x3241d78307052e 0x198c31c42238a9a 0xe2415c83eb08b2 0x340c5856f0ada) (w 0xebc18382970c86 0x32411183ad0a9a 0x3242c987de8193 0xc1e22c89588447)) (q (w 0x62c1f5838905c1 0xe2621a8cde85c3 0xb84006810118f5 0xa5c2a68643060e) (w 0xeb41d880c90b0a 0x129e0c48926892b 0x1202256c47b0019 0x1cc437f8be3089a))) (q (q (w 0x374c00d83770e52 0x3272240c25b12da 0x120440e84b185aa 0x20e41c982970f7a) (w 0xb6449182ce897b 0x1fac41584bd1a32 0x165414b86430aa2 0x125406485850b2e)) (q (w 0xb644c0858e859f 0xb3a25ec2971a32 0x20b2167c495021a 0x12fe3f687bf12da) (w 0xb3c42080871095 0xb3e0648593092a 0x1f4a24ac2970961 0x15443d887cb0902)))) (q (q (q (w 0x11841c985970b2a 0x161411184bd059e 0x37a240c6430192 0x180411981a90006) (w 0x1cc42d886ed0d96 0x6c1bb85710e52 0xda44e18dd302d2 0x1efc41684bf04b6)) (q (w 0x154415e84810fda 0x1654152854d0aea 0xb3c23083930b2e 0x3242c28643097a) (w 0x161424a87d10446 0x132405040038192 0x11c2050c38b012e 0x6a61c280df89ea))) (q (q (w 0x340808cb1064a 0xeb422986390142 0x190c16780030762 0x6a2001c2970a9a) (w 0x13dc12340a188a6 0x76c19885c315be 0x126c05083eb0812 0xc9c4e8849909a6)) (q (w 0x3242c981011962 0xa5c22986390006 0x25a050c6430a9a 0x31ea0d4c38b0cc2) (w 0x32111c103037a 0x18e411181a90142 0xa5c2a6864308a6 0x190c58c81fe8143))))) (q (q (q (q (w 0xc9c25381a9852e 0x88e2a68643052e 0x2614119ca2f03b5 0xb54565898d0626) (w 0xb3e00182970c86 0x2634180823303fd 0x26a4001829711b2 0xfaa119c54d0c86)) (q (w 0x17ac32983139c8a 0xc163859103fe 0x190c4d483010446 0xcac11982b10a9a) (w 0x11c427584b48467 0x8cc15c856706de 0x3dc22b80a1052e 0x28606485950446))) (q (q (w 0xae2111c6591399 0x37c1f54233883a 0x76c0ff85eb11fe 0xc3298655094e) (w 0x190c2a682970c72 0x1154158831281bf 0x1ec407787d28563 0x5a43e587d10fbe)) (q (w 0x17ac16c82b10572 0x190c0ed81ff145e 0x165c2ca82970a9a 0x37c00180c90b26) (w 0x74c0b48b6081bf 0x1ec43e9805f04b6 0x3be3e587d10fbe 0x37a0edc1890b89)))) (q (q (q (w 0x164c07781f903fa 0xb5406485950b2e 0xa5c32181bd0596 0xac607d8a2881df) (w 0x3be14b80ef05b2 0xae42e1831b01bd 0x340c58097059e 0x28414b854d01de)) (q (w 0x2860818a28812f 0x346416c82b10019 0xb1c36040df852e 0x17ac5b040ef8372) (w 0x62c17080ef0b22 0x190c1838103001a 0x3be00182970a9a 0xac63de80870f7d))) (q (q (w 0x96c6e9832f1329 0x1f54043884b105a 0x1fb2158c2b1052e 0x61415887eb010e) (w 0x165406f80ef030b 0x25c06485970b26 0x3dc0c240df859e 0x164c2ca80df0202)) (q (w 0xb3c04b80c90b2e 0x3be08687d481bf 0x76a0c2c0df05e9 0x6a41f5832d1a1a) (w 0x12dc32a852f0a1a 0x116c4e886390932 0x37c0c280ef060e 0x3242ca8003012e))))))) (q (q (q (q (q (q (w 0x6a6321854d052e 0xc1c17084070019 0xa5c04b80df01de 0x76e0d486430a9a) (w 0xac633485330cd9 0x24e415885650571 0x126431782970bd6 0x76c28684910c86)) (q (w 0xc04b80df01de 0x24e411942b18192 0x8ce2c881b9037a 0x153414b80030562) (w 0x8ca158c1a90c86 0x76c15884b706f2 0x25c06f818501de 0xa5c06485950006))) (q (q (w 0xe0d486430a9a 0x253a04bc0d70fa9 0x59c10b40c986d6 0x1dac68782c281bf) (w 0x31fc44441858b72 0x57460041a99482 0x85e38282c483b7 0x263a115c0450455)) (q (w 0x13c41d2423382aa 0xb3e0b282d08563 0xffa053c593014d 0x1a5c56d42d18a2a) (w 0x88e316822285c3 0xd8a180c36b06c9 0x30a45db43138d2e 0xbae25282ea8637)))) (q (q (q (w 0x26a138c1c304e1 0x26e05a80ad0476 0x188a11dc2e50f99 0x21c41e42e59cfe) (w 0x2abc0278896864b 0x7f42f88d2a864f 0x13c4197814083fb 0x94e129881c865b)) (q (w 0xd8e2ca83830add 0x22a21b2c0fd0019 0xdbe320854d0b2a 0xde6043800f107d) (w 0xe16215850d0a79 0x160a1bcc3791091 0xf1a1d2c231046e 0x135c4fd43ff86ee))) (q (q (w 0x107603c8122880f 0x2dca22ac57b1159 0x18dc4f14457894a 0x2f34006448194aa) (w 0x3f42528c72892b 0x12f614b89208963 0x12c425fcd3f0019 0x130e27b8b0e8963)) (q (w 0xc3e293830f0c05 0x25b2264c4a50255 0x1fc6dd44cb86d2 0x137669c8688899b) (w 0x138e0ff895d12a1 0x252266c4a50999 0x64c26e40958a92 0x18fc2be85810b92))))) (q (q (q (q (w 0x2c604780b089bb 0x85a277c0550795 0x81c17e42178526 0x296a103c5ff0c06) (w 0x43c0e742fd99c2 0x13f61d889cc89eb 0x2432281c6490639 0x1f417445058d2a)) (q (w 0xc9228dc123024a 0x27c43014325801e 0x1d0c4e5452f878a 0x11e607e84788a67) (w 0x45e08d81170901 0x2daa08dc5130905 0x21cc27a44819502 0x26d419e80e301ce))) (q (q (w 0x117446d40e7833a 0x1a2227ac6570a26 0xe9c1ba41918322 0x267a1bac4a518c2) (w 0x8c614582c50462 0x14ee31e851318dd 0x3062258c9ed0961 0xb543e6453f81f2)) (q (w 0x150e043884285ab 0xf441f54553909a 0x4dc09981408ab7 0x2e1c0118a948ac7) (w 0xbf432a86530b72 0x11c45198d7285fb 0x4fc31784d3060a 0x159605287d4860b)))) (q (q (q (w 0x21122b4c00f0fad 0xc9442345738552 0x15de0698de8864b 0x15f619d8a271371) (w 0x39b22c1c0cd15fd 0xc43e645859516 0x305466e83048063 0xc1619484f714b6)) (q (w 0x5022c3c133026d 0xcc457458f9272 0x16a665b846c8b23 0x16ee2ee83ad0b15) (w 0x8560918d510429 0xc8469f8a0b0929 0x28d2190c1571382 0x13e443e4495942a))) (q (q (w 0x174625d875e8b8b 0x145449945d38a56 0x30ec3d645d58bce 0x359c69385448baf) (w 0x180206fc16701be 0x6741b941679bba 0x151631e848286e7 0x2aa235c8ff08d5)) (q (w 0xad43e645dd8486 0x17861d18c68856b 0x173e2e7822d0c05 0x1a02219c4330a09) (w 0x144c18a45058bc6 0xa6c3e6431587d2 0xb3c34982d08537 0xfa607e876085a3)))))) (q (q (q (q (q (w 0x1f32195c32b0f99 0xadc3e6417d82fa 0x178e43287cc856f 0x1f3215cc2b90f99) (w 0x219c3e642bb8576 0x60e0c187cc8bdf 0x1f3216bc2d70f99 0xa5c3e642d985b2)) (q (w 0xa6614c87cc852f 0x1f3218cc3190f99 0x62c3e641898312 0xbc615282f08317) (w 0xba2176c2a505d9 0xcbc3e642e9854a 0x17ce49c87cc865f 0x31a2fcc8f50f99))) (q (q (w 0x282c3e640c7854a 0x17f652287cc8bf7 0x1f32303ca2d0f99 0x238c3e6460994c6) (w 0x185e36687cc8c17 0x1f3230cca890f99 0x2b8c3e64627963a 0x18ae5c187cc8c53)) (q (w 0x1f32318ca710f99 0x31943e6464791ba 0x193e64587cc8c9b 0x1f3232dccfb0f99) (w 0x363c3e6465f9a16 0x198e6fc87cc8cc3 0x1f32332ce510f99 0x2db43e646679c46)))) (q (q (q (w 0x19d644687cc8cd3 0x1f32340c8850f99 0xbd43e642298452 0x1a363bc87cc85eb) (w 0x1f3234fcbab0f99 0x1d5c3e645378a6e 0x1a9e43487cc8d4b 0x1f32355c8e50f99)) (q (w 0x33fc3e646af9182 0x1ace53f87cc8d63 0x1f32012c0250f99 0x27c3e640e581ca) (w 0x1ad651887cc813f 0x1f32015c2a50055 0xa9417542c18582 0xd161a287cc85d7))) (q (q (w 0x1f321acc3590f99 0x129c3e6431f863e 0xe00187cc894f 0x1f32196c32d0f99) (w 0x318c3e644bd897a 0xa96152851a8d6f 0x1f3208bc1170f99 0xc843e6451b94ee)) (q (w 0x163e2c787cc8643 0x9c21b1c54d06c5 0x27bc1e442718bee 0x372465146b983a2) (w 0x1b0632886888d7f 0xc6415c46c38c76 0x114c23543198532 0x18f4561446b8936))))) (q (q (q (q (w 0xe9c62c83748d8f 0x18bc2f3868886eb 0x1b261d38641091e 0x145e229849d0a2d) (w 0x1b2e0fc821b1555 0x19fa366c23b0575 0x19fe31e86570a26 0x1f42367c0d31269)) (q (w 0x1f643e786d1835a 0xc236dc33b067e 0x2408246e18006 0x1bb621c8ac88dcb) (w 0x112c162841701e5 0xfbc19140f38c42 0x14b2167c50f059e 0x1f443ec84191956))) (q (q (w 0x129407e81228647 0xcbc15a43ef80da 0x1bce1258e108897 0x84a37ac65707d5) (w 0x11402342138496 0x257c22a8686808f 0x92e28080eb1a82 0x13dc66b445581a6)) (q (w 0xdfc2dc856b0c66 0x16d430b437f8b3e 0x95612a80608c2f 0xfaa319c6911821) (w 0xbc3564437886e 0x2be12280ae8d0f 0x103237bc4130bfd 0x3f409046f98946)))) (q (q (q (w 0xeb41f546fb80ce 0x116c08084988e0b 0x14144a347138c8a 0x35c238ac3eb11de) (w 0x2ae453a83c5005e 0x84423e47218826 0x1c8e156830088fb 0x28fa392cb250ac1)) (q (w 0x2e6400080130742 0xf8c38886eb0e6a 0x630e8beb0892 0x187634a832f0cdd) (w 0x27a2375c1a10fad 0x1c4634c84a102be 0x1c4410e815f0375 0x87607781bb8d32))) (q (q (w 0x6ee10e81bb0ad1 0x1a64274815f19cd 0x83c0774195832a 0x1f5210ec7b1032a) (w 0x65610e80d7032a 0x71a0f5ccf703d6 0x57c4ea421d801e 0x1a64276866f0b82)) (q (w 0x19aa276c32903d6 0x13b41f584e10ca6 0x6560ca86990652 0x6540b287090d3d) (w 0x13b635e85ee89c3 0x17be0ca815f0d19 0xfac2e0815f0d55 0x191c3298a1b0cde)))))))) (q (q (q (q (q (q (w 0x17bc34c819509e2 0x16ac1d689d28cd7 0x240038613020a 0x2324214827b0bca) (w 0xf9434c85c7031e 0x502004c2210a1a 0x57c2a0842b0126 0x39411080090316)) (q (w 0x13840dd82bd0c52 0x18bc3128a1b0cde 0x65427886470caa 0x14341f285ef0d32) (w 0x260e5810d0cd6 0x3d2072c62f11d1 0x47424c40f58616 0x70c1e9411d891e))) (q (q (w 0x65614b8a06831f 0xf2c1e280110d0d 0x6ee2458e748023 0x1e9a0e5c2e711f5) (w 0x2a3a13dc7a5010e 0x6b440742e7806a 0x7bc3e543d38012 0x4ac50d85fa83df)) (q (w 0x1c243ec81650946 0x59425f44298fae 0x28a245c4a30e12 0x286c15a44bf8d2e) (w 0x10a424587d889c3 0xfe458844298fae 0xf621fcca1b1a0e 0xad21f8c3f507e2)))) (q (q (q (w 0x6343e5448b8c6a 0x5942518bcc831b 0x1f5c38484290fb2 0x1294384832082cb) (w 0xb0650d82c08643 0x175a214cc610019 0x104c40b42a38546 0x58409080ff1016)) (q (w 0x87c2c345418546 0x55c35886a71cd2 0x87e50d87090d66 0x19b40a085c10125) (w 0x126427d852709ae 0x3407e8121007a 0x18dc0c581890546 0x1abc05184bf06b2))) (q (q (w 0x55c358844b0d4e 0x1f5c10f8a1b0e12 0xa6c270403d82ca 0x9e41ae421f8e12) (w 0xf40b0844b0532 0x1f5c1908a1b0e12 0x9e6151852c807b 0x1a040c188db16e9)) (q (w 0x129404185a50396 0xb020e5c7090a7e 0x2474090429b8306 0x1c2414d81570643) (w 0x1a9214dc7d7007a 0xc043ed43598e12 0xb040b487d30faa 0x72c384800d0c16))))) (q (q (q (q (w 0x1dc035851d017a 0x1f5c0b2803d0536 0x135c34b8358817b 0x55c1b040bd817a) (w 0x3407e8cd28397 0x87c50d870909da 0x135c38485368537 0x13b41b28c188583)) (q (w 0x55c16043598e12 0x87c50d83588583 0x50c0b08278843f 0x2f414d821f0582) (w 0xf60b287d7007a 0x1a2205ec0ff0cc1 0x3c43ea41619736 0xf601e8709010e))) (q (q (w 0x3742035c06b0f95 0x1c8c3b8416585ba 0x87e3cc836b08c6 0x199a13cc8ed07d5) (w 0xf54597429b81fe 0x1c0a160c453187a 0x37241aa8335049e 0x128c16843598676)) (q (w 0xd3413b8a3885a3 0xd362e589d70676 0xa5c16581ab0be5 0x1c4055435d85ae) (w 0x3dc11f800d0116 0xd744f582cb01f6 0x18fc14b85f30bfa 0xb6414b82b505b2)))) (q (q (q (w 0x50c0a58cad0f36 0x2c621a80b08157 0x1dcc09e84d30d11 0x10d469385f107d6) (w 0x292c056827d0856 0x4f6020803b011a 0x18cc21f894507d5 0x21ec29c848284fb)) (q (w 0x2cc3b9842b07d6 0x134c69542b58712 0x4e443e8773047a 0x2c05484350b1e) (w 0x1bd4695400b89d6 0x76c143823d081e 0x2b4046808f0ee6 0x18fc27582b50016))) (q (q (w 0x2341dc85628017 0x1b32054c1fb0656 0x2b631f818306ba 0x2b400680f70cc5) (w 0x2b63d883450c7e 0x22e450884470fa9 0xfb209cc7d90952 0x2f14095879b0096)) (q (w 0x3416581930272 0x3fc07d80f70fae 0xa5c3ee866701c2 0x2b43e582d90c7e) (w 0x2ae0a180ab0f62 0x7443e9804b0875 0x1a443ef825b1386 0x2c41f540ad8d0a)))))) (q (q (q (q (q (w 0x904056850b0a22 0x64c0e08bf1047e 0x69c0a18e750f96 0x2ca056c0ab052e) (w 0x1a0c29c827d050e 0x1f5c2878c8f09a2 0x1f5409e808712ba 0x1040db800b0be6)) (q (w 0x2b416980470076 0x50c1a58297034e 0x18fc33180ab0c7e 0xee05581490fb2) (w 0x103c11583cd11cd 0x10ac04c85ed0a7a 0x31541f585f30a22 0x30c0628c950276))) (q (q (w 0x1063eb8107001a 0x11401c800b11cd 0x2e3eb8041007e 0x65201cc4eb11cd) (w 0x2c16b862b0356 0xd2c14b87d70072 0x34045832c8017 0x69c00581010206)) (q (w 0x42c0a4803b0fb2 0x313a005c1430156 0x1a4431885fb0a6a 0xa5c4ff8be90be6) (w 0x9604580250006 0x4cc2f386590d11 0x22c4c781371a4e 0x195c38282228073)))) (q (q (q (w 0xe42f985e90d12 0xf5c0548025058e 0x40c3d8800d034e 0x1bac07f850f0202) (w 0x2c31f81430696 0xe665687d8804b 0x9401c403b81fe 0xb644ff862a804b)) (q (w 0x960058297004a 0x1aaa01fc12f0019 0x50c01282290006 0x1f62001c0390016) (w 0xbd400140419956 0x3ba001c00b004a 0x50c09284a90946 0x45c077400b85b2))) (q (q (w 0xb6400580ff1246 0x48407f80ee8017 0x50c005812b0952 0x3fc375400b85b2) (w 0x26600587d8804b 0x1f43e5835103a5 0x379c3d340a98096 0x52c05487ab0f46)) (q (w 0x494255849f0242 0x1adc0b487e10286 0xb64001802505ea 0x19142f140038132) (w 0xc02082d91976 0xe012800b0286 0x2e27885bf0c39 0x1f2c089894d0c4d))))) (q (q (q (q (w 0x26600187b0804b 0x2a66e981690c4d 0x142428688ef07d5 0x92055c2b10d2a) (w 0x1f5c05587df04b6 0x2640d3832f0342 0x17e416b87cb0072 0x2a2001c34b0006)) (q (w 0x17e416b87cb04b6 0x42c1a58c0d0fa6 0x960ae832f09e2 0x4c424c80470019) (w 0xa5c284890b08b2 0x5744c785b50c8a 0xcb204cc32f09e2 0x9404c83eb011e))) (q (q (w 0x1ac4006402582ba 0xa5c16b88d70c12 0x45438d81d08133 0x97c04c87cb00b2) (w 0xc14b80250f36 0x16d411440258c8a 0x11d437087cb0c12 0x18242da85e280b3)) (q (w 0x1ad454f40998c8a 0xc14b80990f96 0xe94399839c8133 0xd340bd8a910dc6) (w 0x7440098209009a 0xc42a889c3039a 0xae2026c25b05e6 0x64c63d85b50316)))) (q (q (q (w 0x1f7454f8309009a 0xb5c3e580310dc2 0x11d401287d90132 0x1bac0018297057a) (w 0x13667a87d4804b 0x197c334809f1549 0xcbc278865b0016 0x13fc44c400b8d2a)) (q (w 0x135c27b85290faa 0x225c55d83e28133 0x183c2f28afa813f 0x2d346e98411048a) (w 0xda447f8bcb0fa6 0x27c3ea84c306fe 0x1f840b48d050132 0xcbc32684e70c4e))) (q (w 0x2c3ec85b90f96 0x1f7408581a10fae 0x1f6401886e1094e 0xc1a582970016) (w 0x943ef87cb0342 0x17 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2069055869455447472104112944218152),(1,100609676443681),(2,220453289377796),(4,15101075511),(5,824251095148036121),(7,1744983),(8,1842016232959148050),(10,255041945181172799619350069264),(12,436900845800923153),(16,8117549280517546090629),(21,127003794268213),(22,3800484196624749502471),(24,8412152194057900466201),(25,328784215422476295),(28,123155503390753),(29,8265109719557211693089),(30,12953264180),(31,102814740168836),(32,123154966519841),(33,8523364151435908800665),(35,1107994922022486151),(36,64987179143083960426365063),(38,15101255764),(41,633902378027490737900384428064),(44,8523364136585521430553),(48,224853684854790),(49,436884902009708561),(50,1044961022799651021),(52,70126220870269782511984775),(53,84121834545192),(58,65893984345899656381866117),(66,4990042282926429514364092131991689),(67,712789),(68,628947897750361596845895303334),(74,3800484176285529440302),(75,14227513369),(77,62871743399174749788635270),(80,8523364137141049639047),(81,1153027619828269108),(82,10201243701),(83,9076883578784258318534),(87,7674498634683864121393),(93,70125667467947571359662214),(94,1108003718115303476),(95,141295700803648),(96,7969822202789545181316),(99,100067571884085),(100,486444291267928137),(101,118209782169747),(103,222656809082886),(106,414377899525873670),(109,218256615088134),(110,378315564046663684),(111,77379554472072916931977361),(114,16846094549),(115,4685936895723972141081),(118,38085295852459622939680841),(119,1753300),(120,14295695412),(121,2089330851418863430236513182613508),(122,1318507669546836966703999601491972),(132,38385424153325907069779974),(134,1753173),(136,1153045214363582679),(141,1153061708849963223),(142,74357129229057803179991193),(148,65289927187904618030112904),(167,463922444504342535),(168,62128917127173),(169,88255274414892394825711620),(176,631424986976103888760581185670),(177,4990022472863264430258459691393032),(178,968380035039019161),(179,34156139364753438983716908),(187,1315079681447624741),(190,95119098552372),(193,92919806599220),(194,8892371100950840639688),(196,125905692565556),(198,125905154768936),(199,72543998294614252714270737),(200,77078097870500594793889958),(208,87),(209,495452588758982663),(212,13503584177088004661318),(214,15101075639),(221,77076954050753240059232422),(226,3726571094802340061209),(227,15101239382),(229,1153027620096901273),(234,486445391383535689),(238,572010484829167641),(240,1026904284635766837),(245,132506252222517),(247,8560118009300698333224),(251,69275608653910),(254,631424986754742959876469121207),(256,1153061709118283964),(259,279807697290302658488111005712),(261,34155475110810757810733088),(263,123709488111769),(265,508963388110790697),(266,7969714099905612628113),(267,88859811125186252303917062),(270,1843413),(271,9445187876035798409257),(274,628947897159993720095716720790),(279,2089338270595290063989420543066116),(280,255033179546553311831286497284),(281,990895282383364229),(282,9408884439714182652111),(284,17114603735),(285,101716168220724),(289,16040190086),(291,8855500128052712046780),(293,38386973832958182785490948),(296,117661972742198),(297,117661972824128),(298,15089828494601804316697),(305,18610672678221916912980718385530798089),(309,1463717709329129476),(310,4685981958108659130390),(311,132506520658097),(312,1031386441974095889),(315,490947338857463852),(316,70125741290955412197654664),(317,117661972430864),(322,72845455346594921403482248),(324,17181614132),(327,4685981960860659458085),(328,130307497607374),(330,4685981958111478079561),(331,12282388532),(332,12550823988),(333,1148536114761637940),(336,1108009767241474195),(337,1080973871396167761),(338,534848132125961283850170671157),(339,572013783632502857),(340,15033172055),(345,140202699579596),(347,101167016476724),(348,103366039732276),(349,103366442385460),(351,12064612022053197168684),(352,972895731307847879),(353,132506655170724),(356,101167352037526),(359,77077323008161509956657305),(360,9408852905719422787737),(362,106115288719412),(363,101717107875892),(368,132505916678318),(369,8302034751047589240992),(370,4501464976128744243250),(371,3173159765939943784452),(372,864792845495894069),(373,532374972499518620730500759605),(374,833265997897203765),(376,864792844556238901),(379,218258762801158),(381,66498853138067005710278681),(382,5192918377281074268809871226314940),(383,272377942098587924780393283628),(384,454914145604149284),(385,495452588557656105),(386,9445813955008480739521),(387,1108009767845683378),(391,631424986975576898877453369392),(393,132505916678304),(394,77078097834465200302645448),(395,12684099636),(396,12550701108),(397,4990042280206309504225031604084886),(398,13503588686185794158686),(399,1148542163887775796),(400,7932928701997742358660),(401,8265006115322755514385),(402,15302574180),(403,15089819498398605377561),(407,1548340),(417,105559626096665),(419,216057591832582),(420,6913040431),(427,118478530806414892184436742),(428,15090008645184774283296),(429,14905478154053365456928),(433,1040457421494190213),(435,4169459609948582846505),(439,1040457422434017446),(441,4169428067157797052452),(442,69823436044572959950012569),(444,15436791910),(445,125907840344209),(450,68010194893611054184792209),(453,1031445275377049733),(455,3800358072196287201305),(459,4990022472863264430258460295430169),(461,59927746158624),(463,328793011515498503),(466,6912786479),(471,8560329705974398378119),(474,1787969185918369801),(475,8560329707622524969126),(478,140203907580077),(488,9076811514592278274198),(489,123709421002838),(496,9445818439364976771217),(497,3342426),(500,8523364153085175996551),(503,968384431541919879),(504,8744729581171271843976),(507,116561655931021),(508,140201491439668),(509,572019281996062765),(510,9076798001594171441305),(511,97926681115942210632744964),(515,87970326224957),(518,8191327264458147291289),(523,463924641380319239),(525,10805780496),(526,7969898751338826875013),(527,140754602877135),(529,1148555358832877761),(532,8523364146484884848772),(535,140202162643137),(537,1085491220154351821),(539,72845824340035836140724360),(540,76775645059170552631640265),(542,110511187443849),(545,1153061708514304183),(549,12349489204),(551,139653010940109),(552,14351972260597132320786),(554,38386973832958183658029081),(555,8523395679382079217814),(558,1126021967399051411),(559,328789163828887559),(565,69219305198682468769243342),(567,140203907539151),(569,1153054008711544977),(571,12027736550504988745796),(572,8523368657784918974599),(573,968375087236694163),(574,55529901105197),(575,436889297707253777),(576,38386973868986978797805572),(579,140203907522765),(580,9408911456361325715622),(581,124807187726388),(584,999917878962077846),(586,609136625549358438073316745351),(587,1013428127551529110),(595,125906028175412),(598,7932928714642998476932),(600,7969961824275678888089),(601,74357830281905344559308966),(606,7932928714642998607924),(608,14757823148216879308818),(609,14430150852),(611,1144037465621504206),(612,7933005276386017091720),(613,887249263464357913),(614,968384431072133265),(616,1148538315932745878),(621,328798509677707281),(622,77077212179042539022336070),(625,77077544414123640489361580),(627,15839486140),(631,360328106927661061),(634,77077138554231571474866308),(638,631419243840523382536120090759),(641,13503588680687564865627),(642,9445881521099734130863),(643,69275608629334),(651,1148536116775346377),(653,56826302378620841930334260),(663,4990044759106894406187790411268144),(664,9445818460256972906672),(665,572019281996005446),(667,8855428048465018748980),(669,1148538315999994006),(672,39881201086846614470294820926169686070),(673,139652204838999),(674,1153061707239350487),(677,213861857525859),(681,139652339761278),(685,74357239914028594380767382),(690,14228324405),(692,1753301),(697,15034138720),(699,49481580224518),(702,14905541204447678767136),(705,247606143699950350403966803974),(706,38387564173826529675354144),(709,1071984270166769830),(712,138847336004556071919163742092154506379268),(724,118761551708366),(730,118209782145156),(733,8892375605649576943782),(738,981897429447229580),(742,508963389318815791),(743,69826572320815),(744,6376104020),(745,436900296783429664),(746,9445881518899704029391),(750,72239811696543703319511174),(752,65289927291497307480203399),(753,1107986675685048372),(761,12685000756),(766,1148519072331382836),(771,1031425481684066356),(772,100616656429108),(779,968380035038740532),(780,9445602263833748308020),(789,101167016558644),(806,140203907653684),(807,101167352021044),(815,17181663284),(818,12282175540),(825,9445881516150320717996),(826,1008912425845964852),(831,1153061708313092311),(846,213856219611140),(848,216055242866692),(849,218254266122244),(851,12349374516),(852,222652312633348),(854,224851335888900),(856,12349235252),(860,4990062091780815136696132941717512),(861,508950741579571237),(862,106115288604724),(863,3505300244508382240814),(864,140204243271902),(865,140203706343646),(866,360328107062009881),(867,9408839394920943370390),(868,77077544396112542662516937),(869,586846450364727971847129333894),(871,405353105199349766),(872,15100993600),(873,140753327587507),(874,436899746289295377),(877,8523612207),(880,69822218027972258880102425),(882,819738705199677573),(883,3252517),(885,214),(886,76775645023141755612676297),(888,3252519),(889,62127776063529),(891,508967238280945737),(892,8302034750498168823961),(893,7932928701997742432391),(894,217707194990636),(895,3186778),(896,222105241501740),(901,3285297),(903,3350833),(905,999917328065290387),(906,77380661420849022000382158),(907,1126032413363544284),(910,140754602934451),(911,3187007),(912,4169401056556357287989),(914,4132525585555890995236),(915,1040432681274671254),(919,3318085),(926,3317850),(928,3244122),(931,725163660230246464),(934,1819489987478298665),(936,3318097),(942,8892375605650314944687),(943,6241861716),(947,49482385776684),(949,1085497268072390852),(950,972895723387936791),(952,454900949786730537),(957,3285357),(966,2398315446753523138568),(968,9445858997602831007948),(1073,463922444504809545),(1077,13825794191),(1078,882795696649994373),(1089,140754603049180),(1091,140752858087598),(1097,1765446242194079790),(1107,833201119059836952),(1114,68914675180595588157063192),(1115,9445818460257845174439),(1119,10805780544),(1122,106115288473640),(1126,132506252288153),(1128,288262265613172780),(1129,1153054011127726268),(1130,49481915940908),(1131,7932928714643804070023),(1133,968384434159108228),(1135,1148519072331612310),(1139,1736791),(1140,14497259730),(1141,833250047327371304),(1144,118761551667401),(1145,100617327526020),(1150,56631627382820),(1151,1031444175731146949),(1152,10805780576),(1153,140752253845613),(1156,950360688727212182),(1160,9076626847212990808115),(1165,972883634733392008),(1166,118207768879236),(1167,84122774044758),(1172,1153027619828400281),(1176,3006554),(1178,49479231258628),(1179,2140029502323630850052),(1181,32989040255012),(1184,1044961022799618249),(1185,1044961022799618212),(1187,1548462),(1188,122060556427411),(1194,3800470672084522532871),(1197,508960090381426720),(1201,454896551404675113),(1202,83015275585544),(1204,454914145604223049),(1206,328801260268757017),(1207,97314363261008),(1208,38387896282777701094793260),(1210,8412616117598292582454),(1211,8892402629997260054577),(1214,508960089106333704),(1217,508960089106333764),(1221,4169419059958408093734),(1225,4169401049959085973511),(1229,30240126844950),(1230,8560320698775009263749),(1234,3726571094801937383449),(1238,4868332964281059952611038222991496),(1239,999917329071923353),(1241,828750302635278345),(1242,463901001746030614),(1245,1026877343580725289),(1246,118211795779737),(1250,495452589698629654),(1251,508967237542346769),(1253,572024230469492830),(1255,4685981958111276490793),(1256,972895730301067411),(1259,60480052568102),(1260,124801348304932),(1261,2398324451752210907140),(1266,141303418191936),(1267,508966138030858257),(1273,508946894630887441),(1276,222105711337516),(1282,9224453026123966021792),(1283,1148519072331612326),(1287,1153058959735431356),(1288,463918595878494230),(1293,12953559092),(1297,8892371100950437871782),(1299,1819489987679658030),(1310,1080943079768596521),(1312,56631627399206),(1324,140754603131102),(1325,140754267316417),(1330,77380144799411771899838671),(1333,454896551270432809),(1335,4169401060404647960601),(1337,46734814265348),(1338,508960089106317320),(1341,31131979875570177766735876),(1342,288263915149049900),(1344,1787959290313760772),(1346,4169401049959085973521),(1347,1153027620096835617),(1349,222659628245087),(1351,3173083187703512612868),(1352,567485442510143532),(1356,124806919282838),(1357,572018182081609760),(1359,508942496047636512),(1361,59930095337516),(1365,515045322516465967765447049350),(1368,15089819488502061203481),(1369,140203907596471),(1370,274751466596843564),(1372,53332421550148),(1373,572010485097603104),(1375,14430150857),(1376,224306882388053),(1378,131945757810729),(1380,1071983720276877513),(1383,1040453574143418569),(1388,140204243140801),(1392,288263915149074478),(1394,1153027620095795233),(1395,869298094524989585),(1396,38386973823950983597916185),(1398,328785314934104086),(1399,140203236270269),(1404,2662705),(1405,129757137453228),(1406,441397847553171511),(1409,1148555359906676951),(1411,2498650),(1413,11216124835161333661712),(1415,120960709206212),(1417,436889300592959505),(1418,74357719596934553157623974),(1421,504455940864090128),(1424,247720521641435143),(1429,33852284393686771224117264),(1431,981902929958609095),(1433,572006635061755948),(1435,116004651442244),(1436,56631425687559),(1439,59380540940324),(1442,2751774725),(1445,140754267365564),(1446,360328106927792153),(1448,140203907596503),(1449,1153054011127464123),(1461,217711825920095),(1463,9076798001593969074199),(1468,574473094970082798742581878982),(1469,8191327264457543311495),(1470,8523395679932774531204),(1471,990904630581133457),(1478,2089231806845254059076751080964100),(1483,1148538315999994054),(1488,436900845800595473),(1497,1153058959735431388),(1498,7969961819877565268121),(1503,140203706343617),(1504,1085473625350602905),(1505,508960090515644448),(1508,508960090381033489),(1511,140203907326135),(1512,1153058958930034894),(1513,1126025815689494701),(1514,572024778681335852),(1515,508960090515800137),(1520,61579966758949),(1522,3468393257657514008580),(1530,391858252256043033),(1531,1085473625350545553),(1535,990910679573143685),(1538,9408884439714182586569),(1539,1044962120431427623),(1543,8781695141208057897161),(1546,140753327792321),(1551,140753663393966),(1553,137454792908988),(1554,9445881518900308132014),(1556,9076770979996205965462),(1558,118761551708365),(1559,9408879927867479834831),(1560,9076798002144061571207),(1561,1080994217999245484),(1562,1085495068914892964),(1566,118211795853513),(1567,14430150809),(1572,463926291520200745),(1577,972865490711134217),(1582,9076798003793396162695),(1583,508967236401635369),(1584,1040449724912705683),(1591,9076798003793396162710),(1595,75565980802257498342400033),(1597,968374537145335958),(1598,140203907653852),(1611,69825028694060),(1614,1040432681274720422),(1618,69825028612140),(1619,88859848212345678522023942),(1621,79171347292193),(1623,224855832567814),(1626,1080985414120415257),(1627,14832804046),(1630,9408852905718818726041),(1631,140202632290487),(1635,125908511531209),(1636,17114734823),(1637,1125962035759685649),(1640,567515133149659182),(1646,131957302001805),(1648,138003474981060),(1652,9408884439714383716527),(1653,140203706032311),(1655,436884902009765913),(1656,954875284611965093),(1658,15101255893),(1659,16174915777),(1660,1026930679424852100),(1664,463926290647785513),(1665,8707854098071546609758),(1666,463893304023654407),(1673,463918595274121235),(1681,1148542163887775922),(1686,138001058816150),(1687,10846928735012546469897),(1688,121502545084448),(1692,138000991568022),(1697,508967235126427693),(1700,1080917243191697440),(1704,7969714099905612619909),(1705,53332421533776),(1707,123709488275652),(1708,508967237744017488),(1720,49483727937542),(1722,21761550277852453192908804),(1725,508967237542551600),(1726,14832746700),(1727,1810638),(1731,495452587550908438),(1732,999917878961954963),(1738,454899300049502253),(1739,7933005263191407771793),(1742,140752723869884),(1744,990909029500002437),(1745,9076870067985174806567),(1747,454892702644117512),(1748,9076870068535266394247),(1751,463901001410486280),(1758,9445746397715535364256),(1763,55531914371117),(1765,70125630574459423940616337),(1766,31131795439656287464644612),(1767,3800484189480675614761),(1769,328789163828871193),(1773,1035941177416278183),(1775,292763116058746912),(1777,2089231806845364757556692634509316),(1783,140203236491457),(1790,62129789599789),(1792,30829748429675369062522886),(1794,222109872169004),(1806,508950742452011053),(1811,140202632290358),(1816,508966136890007593),(1817,123616465476733266517180420),(1827,12953329760),(1829,12885942327),(1830,62127776047141),(1837,3320796779372850855942),(1850,1148518522240155798),(1859,25841275027464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696955 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x182400681010bc5 0x191400582d711ae 0x2e14b81a10fae 0x14da012c6510401) (w 0x1f2c475879f02aa 0x91c2d88e3113ce 0x17dc01e832f1012 0xf9c2e240998a3a)) (q (w 0x2a665b8470813f 0x36541b58ab90ecd 0xf43d840ab8516 0x2c60aa8d50815b) (w 0x1752059c63d0235 0x12942f040c38c76 0x41e31e8314818b 0x21b208bc5150d91))) (q (q (w 0x128c167407180e2 0x4be32884228257 0xdd2098c4a50961 0x44406f4133894a) (w 0x4de0aa821481bf 0x1f2a016c5490059 0x9d43e5413984e6 0x5760bf87ca827b)) (q (w 0x1f2a0bdc17d0f95 0x9fc3e5417d84ce 0x62e14087ca82ff 0x1f2a0cac5a10f95) (w 0x168c3e541a78b2e 0x76e2cd87ca836f 0x1f2a0fdc59d0f95 0x1af43e5420185b6)))) (q (q (q (w 0x85614187ca8413 0x1f2a111c2690f95 0x7643e541e383c6 0x1f603e87ca83b3) (w 0x1f2a040c0810f95 0x1dc3e540838106 0x1ce03987ca80ef 0x1f2a037c06f0f95)) (q (w 0xb7c3e541838306 0x8ae16b87ca8453 0x1f2a0d5c1ab0f95 0x6d43e541af835e) (w 0x6ce0d987ca836b 0x1f2a0c0c1810f95 0x1ec3e54187830e 0x77e0ef87ca80f7))) (q (q (w 0x1f2a0ebc1d70f95 0x8ec3e541b18362 0x79e0f387ca8477 0x1f2a0f2c1e50f95) (w 0x7a43e541ed83da 0x6fe0e181be83d3 0xbba0e0c1c30381 0x70c2d7423d8386)) (q (w 0x99e0e185ac847f 0xbb2134c1c305e1 0x70c17442738386 0x63e2fb818e8387) (w 0x7b213ac1690571 0x6cc2c6427d8316 0xa060d8800c84ff 0xa0e0c588c51251))))) (q (q (q (q (w 0x1e2a13fc64304fd 0x3b40d4844d1c66 0x12b2076cd13072a 0x12b200ec01d03be) (w 0x9f20d4c22900ee 0xca45a541df8402 0x8241af427d8ca6 0xc042038770850f)) (q (w 0x110a158c17106d6 0x80450342b58d16 0x11439342c78366 0x11613f82010766) (w 0x6e40de803f03fd 0x6f60698be4807f 0xde213fc00f0f79 0x2ed2015c4750056))) (q (q (w 0x125405d42cf82ae 0x16542a684390806 0x2ee1d386411592 0x13d2169ccb717fd) (w 0x145c1698b9709ca 0x3414f88de85a7 0x3fc093807900da 0x50c6cb804085af)) (q (w 0x2e5c13c42d981fe 0x17245814279822e 0x162a16fc30305b7 0x49a174c3ab036a) (w 0x61c4ce42ed80ee 0x11b2177c1a70a9a 0x6cc48442f1898e 0x10e11480ff0086)))) (q (q (q (w 0x376a05dcc610175 0x60c15d42f5880a 0xcae0d981a8862b 0xa7416481ab03fd) (w 0x634327429d91be 0x53e280814e865b 0x194401285050be5 0x11bc6bf8c7c868b)) (q (w 0x14ec1e784d0869b 0x7545f088fc86bb 0xd8633f83ea83ab 0x344e882f51b11) (w 0x1ac03b811f0352 0x305427b82fc823f 0x12ca0d4ca5b0652 0x220a17ac1db035e))) (q (q (w 0x4bc65b85130522 0xfd42384291885e 0xbf632887911106 0x20321b2c50d14c9) (w 0xdd640e8009035a 0x1ce00380730bb9 0xb44095854507d5 0x11340de412b8a1e)) (q (w 0x4f411341bd90c6 0x2a62168c181011a 0x15b21bcc0ff0452 0x348a1bfc5c30302) (w 0x321c4c29f08b6 0x7ba035c06b00ee 0x48203bc21b0442 0x8a407f838900d6)))))) (q (q (q (q (q (w 0xb22110c7cf06f2 0xfdc198822703b2 0x169c2e181810ae2 0xde411480ff053a) (w 0xb240ae82808303 0x19b41518d3083b3 0x7640f78219027a 0xa7403b86510712)) (q (w 0x1de1bc822901fe 0x5a40f782451bbd 0x2084427836b11fa 0xdfc03b883b105e) (w 0x3fc14e83790302 0x1f7408f81430452 0x1de07787cf0442 0x63426b851b1025))) (q (q (w 0x104c19786a70132 0x2044405880d102e 0x3dc2f140998476 0x60611d85fc81ef) (w 0x3ec0068183056d 0xa5c31f80f70302 0x159403b823b0132 0x6c408184bc80ef)) (q (w 0x6ac31540998456 0x3de11582970596 0x1de3e7863f00ee 0x2f0c29684bb0415) (w 0x1f7c07dc3370826 0x119c39041038fa6 0x104c1a8830f0303 0x18f408187df0fa6)))) (q (q (q (w 0x42081c7d50ca2 0x38720d5c0d108ce 0x40c3e841b1840a 0x8c2081c7d900ee) (w 0x38419983510d76 0x9ec49d82a501a2 0x104c0a1814b069e 0x212c41680fb01b2)) (q (w 0x94c15e80871092 0x1b5435f835481f7 0x540a5825f0032 0x210441c83370826) (w 0x42c07d882b107e 0x40c25787d904a6 0x7dc296401580ee 0x1de20980871786))) (q (q (w 0x135c07dc32f048d 0xd44302830f0b62 0x40e20986510c7a 0x1ac437d83150019) (w 0x50c11d879b065e 0x19443388ccb00ee 0x1f4c04387d70fbe 0x1f643e880150faa)) (q (w 0x76606b87ba802b 0x5401c867100ed 0x23520f7c7d30fbe 0xcdc34485c91bfa) (w 0x82e25d84fb0666 0x29bc0a485d11785 0x20ac3de88410433 0x1f643e8801503de))))) (q (q (q (q (w 0xd1408d83ea802b 0x46e31e846f0d16 0x25d40f7cab903a9 0x20546bf8c7d1026) (w 0x35f41de42218bee 0x8a407f829d056a 0x21c3eb846f0f9e 0x13ec52c4227802a)) (q (w 0x10da00cc68b0032 0x2cc10a807d02aa 0x11bc34580ab0f52 0x1a2c0ca80528463) (w 0x14c00c823080a7 0x211a00cc7d30c7a 0x21c00c882d0156 0xdac0f7401980a6))) (q (q (w 0x2124416884703df 0x17dc02980190236 0x1f421b4019810e 0x6400a4231842a) (w 0x85421b4019844e 0xf2c3d5804b0166 0x50c2fb852503aa 0x7561b5846f0d16)) (q (w 0x27e435484170fb9 0x32418080d10aaa 0x3646ca8ab903aa 0xa2c0a587db06d6) (w 0x543eb80c9869a 0x7561138019010e 0x1e8c23780b30461 0x1f5a10ac68b105a)))) (q (q (q (w 0x5410a81d50236 0x640a58143010e 0x11bc15a82208033 0x75415a880a83ab) (w 0x1f5c237810707d6 0x2ac0f041d5810e 0x2ae0ec80c900a6 0x75405580d70f7d)) (q (w 0x6404384b7002a 0x41c1a283ea8157 0x326345863d08de 0x52402981ef0649) (w 0x3243df8849105a 0x12dc00a85f70156 0x1f443ea8019010e 0x8e437540158fb2))) (q (q (w 0x8a40944015802a 0x14e115832c8033 0x72a055c22303fd 0x5434788c50652) (w 0xfe420f83ea8193 0x41c3d880d70d1e 0x32606484b7002a 0x28a083c34d0fb5)) (q (w 0x294104869302be 0x5406486930256 0x563ea810d0faa 0x1a2c23780b30e29) (w 0x8a416b40a38ca2 0x3263e78015094a 0x14aa094c3f1048d 0x57e19184190416))))))) (q (q (q (q (q (q (w 0x50c31e86510836 0x1f443ef84c902aa 0x19440af879a8397 0x17244b7807282bf) (w 0x123404d8b030822 0x78c6e540738746 0x2e5c1f58075084e 0x20c045809f00e6)) (q (w 0x3e41f78651094a 0x1cc020815e80e7 0xaf423a82eb123e 0x18f406480830396) (w 0x1ce3e887df002a 0x1d63ef814302bd 0x61c411846711f9 0x2441be802702d2))) (q (q (w 0xea4597845b001a 0x13ec19184910926 0x1d441387470f42 0x1cc08c81550a76) (w 0x3240e584a50c7a 0x1f643ee80150106 0x1cc31e80a280e7 0x1d612f89c680e7)) (q (w 0x19ca039c0730149 0xfac33785130b7e 0x2f3c345846f1afe 0x8e403940a3856a) (w 0x95c6f140738faa 0xcdc1458cef0666 0x1cc08640c981a6 0x4662e182d080e7)))) (q (q (q (w 0x2c0a039c0730fa9 0x4640ff82410566 0x6dc0c681e906f6 0x3da0afc0810ca2) (w 0x3de03987cf0c7a 0xfac289871d060d 0x1a2c32683450a9e 0x4c20dbc63d08de)) (q (w 0x1f64665823b0836 0x4c603980150ca2 0x33c1ad8afd0e01 0x2cfc1b885b314e6) (w 0xb419b854911fa 0x464055815e83ab 0x1f6c0c68319065e 0x2ae3288ccb0f36))) (q (q (w 0x1ba41ad8dc702ed 0x1ec401681d5019e 0x5405585490072 0x1f6407b80730262) (w 0x6dc3ef40ab8fba 0x141a039c0730156 0x1cc3e840ab89b2 0x18d415c4073821a)) (q (w 0x8e403940cf8ada 0x246a039c7d5021a 0x129446280f78106 0x21c3eb801500e6) (w 0x10bc0598bd0802b 0x29208cc68f0ca2 0x941f54015802a 0x2ce347842f0166))))) (q (q (q (q (w 0x2ca098c17f15cd 0x1cc00a80b39436 0x1c8200ac7d5021a 0x1f7c3e987db06d6) (w 0x14ac055852c80e7 0x1f640d380728157 0x5a443581e882bf 0x32ac49d807d135a)) (q (w 0x104c6bf807718ee 0x5de33887d30ca2 0x16242c683b10485 0x5dc3e841b790d6) (w 0x16c41118afa82ef 0x35fc03b86051956 0x9143e9837f0826 0x8d433881770fa2))) (q (q (w 0x540af87cf0a9a 0x1f6403987df0f62 0xb22039c10d01ae 0x1ec40d980ff0452) (w 0x6ea039c073002a 0x15341bf84e30c6e 0x6cc0d383b719d2 0x43406b807282bf)) (q (w 0xd8a039c6eb0472 0x1164150800d030e 0x25041bf83eb03fe 0x6bc0da854d03f6) (w 0x129413c417786de 0x1ec41d381fb0106 0x54039818781ae 0x332400a4073821a)))) (q (q (q (w 0x35fc6f7407380e6 0x2f0a061c68f0186 0x172427d8d7b15ca 0x1a3c31d8bbf15b2) (w 0x1f7c039801515de 0x540c387d90fa6 0x61e00a8cc9021a 0x35c3d886930255)) (q (w 0x1ce0398187021a 0x5ec0eb84fd0019 0x1a9c18a848b0532 0x8ec197844b0d62) (w 0x7fc2f48da88257 0x122c14c817b001a 0x112c35886a7062a 0x61e11d863b065e))) (q (q (w 0x18ec2a68c0502ed 0x1044057417783f6 0x33742ff8601036e 0x17246bf82470b62) (w 0x7ec31d8c0f180a 0x2be0bb8081065e 0xa5c11581b31939 0x6de03980150f9e)) (q (w 0x11bc345834506c1 0x54039812a8377 0x4ae0398015030e 0x21643e1814900ed) (w 0x24c42ec41879062 0x18142ff824d03ab 0x75e26b82470b62 0x61b5800112d1)))))) (q (q (q (q (q (w 0x2ae4000832f03ad 0x63e9841306d6 0x69c0c384750aea 0xc9c1f141d78ce2) (w 0x1f1c1b581491572 0x61c0eb81d9906a 0x1f643e881a70ce2 0x31743728c6e83af)) (q (w 0x250c1f5838d0a26 0x15340c6856f046a 0x19c400041e18c76 0x61c0ec84750aea) (w 0x7843ec87d10ce2 0x4ac25b81d7057a 0x600a8073036e 0x4140bd81b503d1))) (q (q (w 0xd7422e85c70436 0x35fc1f582470a26 0x19440fd84270862 0x157a082c081065e) (w 0x4141ed836904ea 0x20405786350a8e 0x7ec09581b7057a 0x540008177074e)) (q (w 0x32040c073065e 0x1e6a037c06f00f6 0x194466587db0102 0x1f7c000801502ee) (w 0x51c20c80aa80f7 0x1ec441180810f42 0x11d4338807b104e 0x5400081770256)))) (q (q (q (w 0x176c0dd40018fb2 0x5400080730c76 0x43403980b3021a 0x1f5404387d70472) (w 0x560cf845e8003 0x96c6bd85c90d81 0x136400a8d7080e7 0x1cc27d85270fba)) (q (w 0x1f4c31e825b0826 0x43ec87df00e7 0xc24010802680f7 0x13e40fe837d0122) (w 0xe8c46d843d06aa 0x36242488a3d165e 0x14ec3288001099a 0x133402080ff094a))) (q (q (w 0xd24551402181fe 0xc2c26c8a9102ce 0x96c54f8529061a 0x19c401084fb05b2) (w 0x1f7403d80010f9e 0x1f5c3ec87df014a 0x2a043d84021810e 0x5bc02586fd0396)) (q (w 0xdcc6d7833302d6 0x70c3ee8337136a 0x96c010834b057a 0x3bc00080730002) (w 0x264a010c7d90fbe 0x59405240278732 0x1a3c6758c250482 0x18f401087d10f9e))))) (q (q (q (q (w 0x8601087d08083 0x1f5c68081190fb5 0x10401087dd010e 0x8600080870fae) (w 0x1244317839305bd 0x2a3a020c63d0926 0x9040e040739672 0x18dc02386891cea)) (q (w 0x32f437c80ff0c5e 0x84287863d0f9e 0x292023c0a50002 0x26d407080410946) (w 0x4010850f008e 0x11e07080408043 0x8608680210fb9 0x1b0c2e48d7b0fb1))) (q (q (w 0x1f4c000802104b6 0x1f3c65f87d100f7 0x843e780ff08ae 0x18044a389028103) (w 0x2462e485e90cfa 0x2dfa04fc29f013d 0x6e44a380ab82aa 0x32ac047809f1cea)) (q (w 0x32aa047ca9f0286 0x1f645e1814316fe 0x318421e8128813f 0x27c3e983a7094a) (w 0x1f646bf808f0612 0x3fc00080210696 0x144c1f584fb0f9e 0x92047c0810a2a)))) (q (q (q (w 0x23c3e88aef0d1e 0x20428a851307d6 0x115c03d40258042 0x8cc3cd407b8042) (w 0x17a403a8d7f128e 0x247436185c90bce 0x1d63ec802100f6 0xabc199816b04ed)) (q (w 0x1bcc718830914d6 0x1ee1458413013e 0x262c6ca80d101e9 0x206145896301b2) (w 0x24403d8ac90fa5 0x96c01087db1afe 0x144c28a83eb09f6 0x1d43ec80010102))) (q (q (w 0x87c3ed4025804a 0x1ee06187d080eb 0x1f7c05280250042 0x9604682b08043) (w 0x21c3eb82390041 0x1de08180768043 0x8401e86710fa6 0xb141498d748103)) (q (w 0x10416f80e1005e 0xdec1f54041833a 0x4c02085150a26 0x1f743cd83731b5e) (w 0x12941dd825b0ca2 0xa6c3e7810b0102 0x8432880011996 0xbc15f839c8027)))))))) (q (q (q (q (q (q (q (w 0x29040b985cd01e6 0x36bc0ce816d0a92 0x96c3ee87db06e6 0x11d400980810776) (w 0x8414d87cf0216 0x1da009c7d90002 0x3ea020c03d0ce2 0xfc4218813307e6)) (q (w 0x45c03f8b9707d6 0x1043e983a7094a 0x1944665803d0f36 0x4e3ec80210026) (w 0x1f42020c2db1b0d 0x4e010803d0026 0xcdc3d8800b0f9d 0x17243008211156a))) (q (q (w 0xe454f82f31606 0x84000801304b6 0x1dec2db40778ca2 0x2ad418883490e32) (w 0x2c0c2e486010422 0x1fe12d8a9f05e6 0x1f0c11b80950f89 0x16c42e086010062)) (q (w 0xd2c29484d7048e 0x2a7c12d82f30612 0x13ec15980390fb2 0x4c23a802100ee) (w 0x2cc3e840818002 0x1ea040c0810042 0x75203bc08100ee 0x91c2d88601046e)))) (q (q (q (w 0xc2429484d709b2 0x1f4412d8039153e 0x1dc27d82b307f2 0x4c01080010ce2) (w 0x4e3ec80810aea 0x73a010c03d0fa1 0x8e4009407780a2 0x11c02040138fbe)) (q (w 0x1f54009810c8083 0x11e1b481328027 0x4c3eb80a30f9d 0xab40e6407b810e) (w 0x21c08387d68103 0x2e4162408d8026 0x14472d408f8526 0x23468087dc8123))) (q (q (w 0x1f5c08d800100f6 0x4a000c0870026 0x63ea80011992 0x18f41fe8c3102c1) (w 0x30b4159849f08a6 0x1944000849f08a6 0x23661f800080f7 0x30f415982c107f9)) (q (w 0x403d849f0c7a 0x202c10c87b680f7 0x118440b88111012 0x7dc5e140958002) (w 0x2a0410b409f94de 0x27e437e86a90de2 0xcdc34485c91bfa 0x259436340a38666))))) (q (q (q (q (w 0x98a057c3930782 0x1ec3d840b380b6 0x11d4338809e80f7 0x1f4c3ef807b0292) (w 0x123a03dc7d10fb2 0x30f4159809f8582 0x1ec24e84530c7a 0x26bc3d8407b8002)) (q (w 0x3ce035891a8173 0x4bc0008cf500f5 0x127c61785a880f7 0xe7c05140f588a6) (w 0x1f440a884130292 0x19442ba863d0f9e 0x1f7c0008acf0fa6 0x407a87b100f6))) (q (q (w 0x2c3a051c7d900f6 0x64c0c840fb91fe 0xeb424c80e11336 0x4229863d0bce) (w 0x28c061807a8207 0x405c80a38472 0x39d41d888f28173 0x6cc31e85b50932)) (q (w 0x403d84530187 0x11843af8a6e820b 0x4f455541078002 0x4d41238c3303f2) (w 0x135408387a30136 0x7c1f584410972 0x2b3c58783870046 0x1944665807b02be)))) (q (q (q (w 0x28c05c8105000e 0x1f440008cb708a6 0x1b2c61941078fb2 0x135404d8135048e) (w 0x2c4c1f584410f5a 0xda41c38023003e 0x57c65b8007161e 0x214c41a81050ca2)) (q (w 0x1ec5678453020e 0x26e00080a30172 0x1b0a05cc5d30a59 0x26e03d809b0bce) (w 0x79400f8cb7161d 0x17a4271813902ba 0x30c24486350bce 0x114c04d8201058e))) (q (q (w 0x4051807b0366 0x3d43d8401f8472 0xb4c4788b2e80f7 0x26e24e848f093a) (w 0x266a00fcb51003d 0x18f404d40a39502 0xb7a061c00108a6 0x41631e89b516de)) (q (w 0x217441983671049 0x25434485c9020a 0x4229863d0ca2 0x412046c08d003e) (w 0x25640888510ca2 0x114c04a812f0119 0x18f404d801f0002 0x2046c00108a6)))))) (q (q (q (q (q (w 0xe5a04ac08d01ea 0x389c20988090292 0x18f440b880b0f6e 0x2543d8409b88a6) (w 0x3d417d839681eb 0x32dc229863d0826 0x23400f80010206 0x2b3c04a809b0fa6)) (q (w 0x1f7c046801f0002 0xb6c62f408d8fb2 0x1eec3dc86510826 0x25600f8001135e) (w 0x26e2098343072d 0x114c31e80950fa6 0x32fc00f8001011a 0x132c5874095811a))) (q (q (w 0x5241cb8cb5015e 0x20d43e38cbf104e 0x44d784530c7a 0x2560468095003e) (w 0xe407ac05f0f19 0x1f0465f882104b6 0x30c04a8853105e 0x404689af003e)) (q (w 0x38c4ed408d96a2 0x3d45768b21049e 0x217204ac0d30292 0xda44c188170082) (w 0x127c1fe89bd0726 0x1ec400f863d0002 0x8f407840418ca2 0x104071c10b0187)))) (q (q (q (w 0x10600f808d0002 0x104071807b0001 0x2d4400f808d0002 0x38426e40418fa6) (w 0x151c1cb8115015e 0x209c42e831f0006 0x1ec402f86e10136 0x26bc229863d08ea)) (q (w 0x1ee5a8801f0002 0xc41a807f1065 0x1eec3288ab300b2 0x1044d7807b1036) (w 0x4bc046801f0002 0xc24e809e8007 0x1f6400084530c7a 0x127c3d840038472))) (q (q (w 0x30b4000401f8002 0x144c1f5800108a6 0x7e00f80030a2a 0x42c3ec80391a91) (w 0xc28784fb0fa2 0x145428983eb090e 0x7e0008003003e 0x13cc347829105f9)) (q (w 0x400f8453090e 0xc28a851307d6 0x461e87d2803f 0xc28a851307d6) (w 0x6ac5604003803e 0x104c29687d50083 0xc3f040598fbe 0xf241c9871280f7))))) (q (q (q (q (w 0x1f4a03fc04b00d6 0x6ac1f1405980b2 0xa0a046c52d1576 0x48204dc7d10d2e) (w 0x1f3c04fc22901fe 0x1f43cd40af8836 0x105419c80af01c7 0x22c14240af811a)) (q (w 0x106c090879b123a 0x2bc3e888c501c6 0x1ec404684150822 0x255202cc07b00b2) (w 0x186c30f831d0732 0x32bc2338203055e 0x14a464b830d06aa 0x2aec39e878907c6))) (q (q (w 0x22e0458320811b 0x2be34b832908e5 0x1f4c04b80590fa9 0x1f3c03e809e80b3) (w 0x52c0a183390f36 0x16403d851d0072 0x3d6292804081c7 0x1fc04f410380b2)) (q (w 0x50c27d85230f9e 0x209c03e854080ff 0x149c209809b0546 0x329203fc8a700fe) (w 0x13fc33c87df1bfa 0x22c05a409f8a46 0x209c03e817f118a 0x149c20884130546)))) (q (q (q (w 0x1ec03f8143013e 0xdac23282e480fb 0xa2c65780110346 0x40c04d807c8023) (w 0x1f4c3d880e300b2 0x81a02cc7d501ae 0xcf433c8603045a 0xf8c0d5846880fb)) (q (w 0x2ae41e5805714e6 0x131202bc56b06d2 0x192c17c84ff09b2 0xdb413b8aa314e6) (w 0x151c2bf81c90796 0x1bdc6fe85b100ae 0x9c2e582131af6 0x1643ee84130aa2))) (q (q (w 0x1ec02c82670fbe 0x373c42d40278fa6 0x312202bc83710be 0x1fe40a881312ea) (w 0x26ca045cdcf0fb5 0x29d407f82dd02ae 0x87c1b587c50d36 0x1474045885701ae)) (q (w 0x373c42c408b8006 0x29ea045c08b10ba 0x373415780d105e6 0x5c41fd80d913ae) (w 0x20d441988310b96 0x9c02b807f0116 0x14ba013c00300b2 0x1f442a6825b08ce))))))) (q (q (q (q (q (q (w 0x190426b88870372 0x96c35c40578826 0x172436c8051029a 0x2dac6ac86ff05ee) (w 0x1544296852709fe 0x15a03fc4130a9a 0x15e28e80030d36 0xb743938d2d17a5)) (q (w 0x1fc26b80570652 0x1f3c320810b01fe 0x16403d8413031e 0x1f4c3ef80a5004e) (w 0x5c4020830080af 0x1a6c03a40419026 0x1f6a03ac51d0006 0x960ab879b004a))) (q (q (w 0x35ec1c98c0703a1 0x17612e8a8500ba 0x3fc16e80250e4d 0x104c0208075014a) (w 0x9c02b823f00ba 0x844392402580b2 0xdac2b08ab90ee2 0x164012885902e2)) (q (w 0x136a012c7d300ae 0x2b02013c063055a 0x232020c52106b2 0x396a020c04101ea) (w 0x12c1e583c90732 0xf8a02bc0d10242 0x17627f852306b2 0x1d61e280910791)))) (q (q (q (w 0x47403fce5b166d 0x15c03a83930732 0x34427d84ff00ba 0x22e00a82f680af) (w 0x24639e87410e9a 0x4b400a82f70dad 0x112432484c506a2 0x15c04683350122)) (q (w 0x9c20d804101a2 0xfdc4a3814080af 0x15342c9876b0eba 0x5c418040918b7a) (w 0x164013879a8137 0x244678876a804f 0x1c2048c2c30b72 0xdc00681cf02d2))) (q (q (w 0xda472d83bf0052 0x1264389844508d2 0x13fc02e80750726 0x17607f864509f6) (w 0x2cca038c1850121 0x1440cb81d302d6 0x1d043a682f708be 0x74a048c3350e7a)) (q (w 0x25c41a883c302d6 0x149c04886491572 0x104068805d011a 0x17dc02c8057004e) (w 0x3fc322807b004a 0x2f043d040278f9e 0x73a020c7a102ae 0x6aa028c051033e))))) (q (q (q (q (w 0x9940454057882a 0x1f4202ec1f303ea 0x2b0402b804117ee 0x15e01387cf004a) (w 0xe4c1cc807f0931 0x1441018b0a80ff 0x105438682f7002a 0x1fc03a8a8b16d6)) (q (w 0x14606884fb09fe 0x1741cc83a50681 0x1b7438f870b05ee 0x10540a686d90dbe) (w 0x15c02885270a52 0x1ec01285f700b2 0x1f3c07f810b0c8a 0x2fdc4124051804e))) (q (q (w 0x2f54172405d80e2 0x7440b582ab0492 0x1b6401b814d039e 0x11a437f8e5b077e) (w 0x1d41c98499088a 0x13fc27d809b0a5a 0x22d402e804080e3 0x22fc03884150083)) (q (w 0x191403d80250bee 0x9c3e780ff0216 0x15c04d80d100a2 0x50c020405d80b2) (w 0x1742938529082a 0x9c02880570136 0x942fb80590216 0x963e980a50f9e)))) (q (q (q (w 0x94013c33900f5 0x1460c087de8083 0x87c19488d310b5 0x15e2fb80bf1052) (w 0x1763e880af0f35 0x5ac356819b00ed 0x34426c8ca51582 0x104028805701b2)) (q (w 0x9402c800309ae 0x26c33c8d588083 0x146209852709fe 0x19e433b801107c5) (w 0x1f7a008c52709fe 0x42028c07b00a2 0x1ec068805d082a 0x164020802700a2))) (q (q (w 0xfaa008c7d3004a 0x183431685e500ca 0xd1c39a40258c2a 0xcc2c040418742) (w 0x4441b283ea8067 0x92028c6950866 0x15da012cbb30b72 0x8041af40578732)) (q (w 0xe2c006405d82fa 0x96329802480cb 0x11aa038c0d306ed 0x13ba03ac5090a1a) (w 0x173417f407786da 0x22e59581d080ff 0x156a01bc0370791 0x142046c4a1092e)))))) (q (q (q (q (q (w 0x14624d84e900ea 0x49a023c411008d 0x116c09b407580d6 0x10945bc40918636) (w 0x26e2cc83e5014e 0x20ea04fc1991d0d 0x17ac02240a581ae 0x6cc044858903f2)) (q (w 0x1162a681a70c86 0xca427b805d183d 0x17042e1809280bb 0x24e0d88a7c8113) (w 0xbbc0118ce11409 0x5fc3cd40238282 0x960128bb2814f 0x121407d894900c9))) (q (q (w 0x6bc2c683ad0762 0x1f7432081a70a9a 0x208a032c4f7110e 0x12d41dd8065060a) (w 0x114c47440658776 0x207c0728a5a815f 0x2f0a032c065015e 0x2c4c209807d05f6)) (q (w 0x11c41b4885d10be 0x56c04440af88a6 0x18e4063813f0276 0x69c2a6856d0cba) (w 0x13dc1c580af0c82 0x114c34d82bd0652 0x27cc03e40898fb2 0xbec2388bc306d2)))) (q (q (q (w 0x216c427841309ee 0x1ec4229808910b2 0x1943eb893b02d2 0x154403ec02b00cb) (w 0x216c125884e8113 0x22449d801700ca 0x1a8c01b82c480cb 0xcfc37e8a81076a)) (q (w 0xde145833d0826 0x24ec00b87df0fc2 0x33e40a040af819a 0x2ba011c02308e2) (w 0x196032893b02ea 0xca427b84530045 0x20844288e470ae6 0x8e1dd808900ca))) (q (q (w 0x374047833d1c01 0x29d44c1802f067e 0x114c27b847106d2 0x1f40ba827f0f7e) (w 0x8c3e387c10f92 0x8e230893b002e 0x34c20981b1006d 0x1f843ef802f819a)) (q (w 0x380405140378fb2 0xdc3d840658dfa 0x5c12540238046 0x35c49d88391086) (w 0x1154017884a806f 0xdc2a983bb00b2 0x1f6401183bb00b2 0x21c00887be805f))))) (q (q (q (q (w 0x8c01787c10f7a 0xe7c03240238776 0x24ec101822d0666 0x192017c0d306aa) (w 0xc34185839f066e 0xbe0a480d3005e 0xbe017833910a9 0x8c01783390f91)) (q (w 0x172c6fe8b8c8047 0x5c19f8413067a 0x1f7c14580cd1276 0x104c19e8092805f) (w 0xbe01787df067e 0x35ea01bc0590fad 0x1f82032c237045a 0xce4430402f805e))) (q (q (w 0xe7c3548a270192 0xcdc0a480d3019a 0x834147402f805e 0x24ec00b80cd171a) (w 0x36c37e407d8516 0x172c19e81a3067e 0x2241028d428113 0x172c19f833d00fa)) (q (w 0x8c017885310aa 0x13dc1948d02805f 0x17fc3dc85b11516 0xcf42098dfd0e02) (w 0x1943df80590672 0x1f043e482950b96 0xeec011802f0f8e 0x11fc13086048047)))) (q (q (q (w 0x104c23b8a8f0ab2 0x160c35087350e0e 0xbe06682af002e 0x152c3118d5308a1) (w 0x2c1a032c1790dc6 0x181431182611aa6 0xd423f85590aae 0xbc0278a750792)) (q (w 0xabc00b80cd00ca 0x2344325828d01ae 0x24d2017c02b0826 0x5e06682af002e) (w 0xbe20985cf005d 0xbea032c6a11125 0x114423407d89ee 0x11640f8849101e))) (q (q (w 0xeec022807d00b1 0x1142d9855c808b 0x13c1e48035022a 0x187c069802b00ca) (w 0x7c472680cd055e 0xbe209802f03e6 0x6e02a801b14e9 0x6c417985cf11a1)) (q (w 0x8c3ef8413005e 0x5242c28bc2805f 0x2e8427d8162808b 0x11602287de80ab) (w 0xf22017c7e1005e 0x5a032c399009e 0x192c14689cb09fe 0x172c6fe85cf11a2))))))))) (q (q (q (q (q (q (q (w 0x234200bc41300ca 0x173c6fe801705e6 0x1143ef84130b96 0x1f64011802f0fc2) (w 0x13fc3af40178f62 0x8e5e1895b01ae 0x8e011841300f9 0x8c017c0110fa9)) (q (w 0x1f8401587d70776 0x10601a80408047 0x1d7a011c0230fbd 0x272c5eb80d70c92) (w 0xa341798a6a808b 0x11427f88d51546 0x84c2e586f71bfa 0x5c01187e10826))) (q (q (w 0x1044b640178fbe 0x20ec27b8b0f06d2 0xaa402f811501ae 0x5c3ec40238ae6) (w 0xc2b440178f62 0x1e7a009c0170026 0x126c34c81ad01be 0x5c1b489f2802f)) (q (w 0xf4c40f40179aae 0x1160e380968083 0x33d404b40138026 0x35c67a884280fb) (w 0x10467a83748113 0x4e0d080128083 0x28e087826b07fd 0x2be00481ad102d)))) (q (q (q (w 0x152009c0130f61 0xbd202ac147082a 0x13dc1948c1f1b3a 0x1f7434b87d70c82) (w 0x20e205ace4b0026 0x2d406b883b00b2 0x25c10e87cf0776 0x217c00f8848812f)) (q (w 0x2d603d87d6803f 0x210c42a80111099 0x25c05a40118002 0xebc31a80a0812f) (w 0x8040ef81e7003a 0x1f440d981db0316 0x45417383c6803b 0x1d045b585028143))) (q (q (w 0xda405083b50f0a 0x52406980cd0152 0x743ec82bd0bee 0x76c0d985bb08a6) (w 0x7604b80130fba 0xeec00e80590fb1 0x763eb807d0fae 0x7c03d8cc91099)) (q (w 0x217c0018848803f 0x4c00e801e80fb 0x11fc2408ba0803b 0x76015801c803f) (w 0x1cbc06683770141 0x64c1c98a22812f 0x5a41b481cf12da 0x17c2dc82c30ed6))))) (q (q (q (q (w 0x1e6c19483e08153 0xbcc57040c78d2e 0x31c41189631b4e 0xcfc02f8095003e) (w 0x24da00fc7cf01a6 0x33406982f3040a 0x7144b18da70336 0x7c4278811134a)) (q (w 0x7402f801304e6 0xfac2ef8b14803f 0xca41708d9d116e 0x13dc34b827d19ee) (w 0x1642063c6411046 0x3344d2805f01a6 0x13dc18940c982e2 0x31c06481430fa2))) (q (q (w 0x31e15e80130152 0x15f406980c9012d 0x17c23080c70292 0x25e1dd802f057a) (w 0xd4c01d891114d5 0x13dc18982691042 0x50c4d28da70326 0x25c01180a5109e)) (q (w 0x4c32080a9003e 0x1f5c3ee801d00be 0x2fc0d4401f808a 0xeec2fb80951052) (w 0x3240a480c68047 0x215442d80231032 0x1f400980030152 0xeec00e801f0022)))) (q (q (q (w 0xc04440118fae 0xac00f80110dd6 0x7602d80548023 0x100c65b80250be9) (w 0x6542dc860d0c2a 0x5d46e3893a803f 0x34c066833d171a 0x1f6c145833f0a92)) (q (w 0x1a5c0c58059003e 0xeec3e887d70fb2 0x19c400885750026 0x1f3c34b805c803f) (w 0x1f4400983bb006e 0x4a00fc7d9003e 0x2d43e8801f03d6 0x8bc3978376803f))) (q (q (w 0x2cc19a8e050142 0x33406980d719de 0x8e19c833b0292 0xed41cc802d07fd) (w 0x9637e872f0d52 0x35c011830b144e 0xcec0a480cd01a6 0x15fc1e08a9a8047)) (q (w 0xd1c37781a5194e 0x1cc08a402b809e 0x80c157861f0056 0xce4011830d19de) (w 0xcec0a480cd01a6 0x1aa41cc83fe8047 0x2cc117802b8e5e 0xd5436d83351c0a)))))) (q (q (q (q (q (w 0x1aa42108064806f 0xdc0a28e050ea2 0xee06680d301ae 0x9636d80250e01) (w 0x35c01d830b069e 0xee01180cd01a6 0x15a012c30b0049 0x4b42bf8679098a)) (q (w 0x45426f8d2f194e 0x2a3c3b186ef0dae 0x35c03083470d46 0xca022c0cd01a6) (w 0x187c31080450732 0xd5410182af0c36 0xc340f881f30672 0x1f5c02680388067))) (q (q (w 0x8c06b803b0066 0x4c2fb8011003e 0x3c1ba401f816a 0x53c36740238552) (w 0x8c019c2a71a26 0x9401b4023810e 0x18840518a10804b 0xd5410182af167e)) (q (w 0x344c012830d0736 0xe54043803301a6 0x44c58d83c8804b 0x8c0198025028a) (w 0x8e1ca85f7054e 0x27141d2844d19a1 0xe540758bf5004b 0xe540128a108067)))) (q (q (q (w 0x28c1a38356804b 0x34c019802501d2 0x21c1ca85f70046 0x7e0088013003e) (w 0xb40388af904c9 0x2a3c0508415002a 0x17c04f8aed0172 0x29ec045402381ce)) (q (w 0x19ec2608622805b 0x9940e8857b0af2 0xe641a380050e0e 0xb4325828d01ae) (w 0x17c06980cd013e 0x1c3c1328014800b 0xffc39487310d3a 0xa3400282f314d6))) (q (q (w 0x35c0118147005a 0x17c04f80cd01a6 0x1c044d2802a800b 0x34c06b805f14f6) (w 0x1043ec4015819a 0x162fb800501ae 0x5ac68283471125 0x27c073800503e6)) (q (w 0x93c6e9400580be 0x1419a801502d6 0x4c05a805f013e 0xdd2002c01f0022) (w 0x50c0a286951b7a 0xf8c58d82550552 0x21c2fb82a70a02 0x1b140de84fb0822))))) (q (q (q (q (w 0x3b40514015872a 0x21c00a802501a6 0x4400f8005072a 0x163d880130bee) (w 0x46080829f0599 0x14c41f540138c8a 0x1600287d2802b 0x1406b8abf0fa9)) (q (w 0x1f82002c1a10fae 0x143d8401f8002 0x26d43b68302800b 0x3e40794023939e) (w 0x1f3a012c8c5024a 0x11ec03a402b8672 0x128c11481b301fe 0x1f5c3ee87cf000a))) (q (q (w 0x943e8402d8672 0xb400284a302b2 0x1f643eb807b0fae 0x960128004805b) (w 0x21c3ea800f0059 0x494002402d805a 0x3fc19581268067 0x114c23c87cf0452)) (q (w 0x3c00287d7093e 0xe600780b4806f 0xde01c8339006d 0xe63eb849f0049) (w 0x9201bc0370fa1 0xe4002402582ae 0x1401b800f02ae 0xce4043881c806f)))) (q (q (q (w 0xdc3eb80010a86 0x3ba01cce4b00f6 0x129407b403b806e 0xe4462803b00b2) (w 0xdc2ba802d000a 0x16402187ce8073 0xb401b80390076 0x1baa016c0050aea)) (q (w 0xac3e8403780f6 0x1201dc0370073 0xac05a4041987e 0x92021c4750057) (w 0x1163758005094a 0x9637580250009 0x1bac0228059093e 0x1f62022c03b000a))) (q (q (w 0x1f62026c005041e 0x14012804f8946 0x9601d80450dd6 0x8a42528083024d) (w 0x1bac002802501fe 0xbb408f80c08077 0xb402c849f0066 0x1401280ff0452)) (q (w 0x21403540338dd6 0x9407f8645005a 0x1f62016c6eb000a 0x62022c03b0066) (w 0x94022802d1202 0xec01986eb000a 0x1401d8033009e 0x100426340198dd6))))))) (q (q (q (q (q (q (w 0x2b3c1c08da107b2 0xe405a4025874e 0x1294017402d88ea 0xc1784033893e) (w 0x3fc2298c29135e 0xee0168645000a 0x2b1400c808106a9 0xe44024859f0326)) (q (w 0x1004062840b07be 0xea42278143044a 0x1c0368b7b07de 0x3fc32280030032) (w 0xc3446a4045800a 0xcec3cd80630093 0x27420d404f8032 0x1e4091804f00ab))) (q (q (w 0x12e426780cb001a 0x10346148519066a 0x1407f86450006 0x116016803b008a) (w 0x2aec03183350091 0x6419d87d50f36 0x10f4091814300aa 0x1407f804508b6)) (q (w 0xbc3e8803b005a 0xb603d87d90076 0x1f6401680330009 0xe1405583ea805b) (w 0xce00281590946 0x23343ee85330fbd 0x13ec4e88c610726 0x1b420e82e3001a)))) (q (q (q (w 0x5642518123011a 0x10c322800501fe 0x1c5c3ef403b805a 0x1f6c0c982711a72) (w 0x6412c8da703a2 0x32c01f8c7a808b 0xcc0068331053e 0x1e6c058809100ce)) (q (w 0xec27887d3008a 0x48c025864507a2 0x564251804301fe 0x1f4403d8005005a) (w 0xce03c8428805b 0x14016815707dd 0x105c2a38c348077 0x6740e781690212))) (q (q (w 0x2dc62980190516 0x26d4070841d001a 0x129401681570f9e 0xfe2cf80050032) (w 0xfc3e789bb0031 0x172c0118018807f 0x129401f87df0f9e 0x1f7423a80b5000a)) (q (w 0x2b241c840238076 0x8942278409018a 0x1c07e83e916fa 0x1e1d38641094a) (w 0x1f6c2c6817113b1 0xe0c070899b0326 0x26c1ee822506d2 0xe9c32080190b32))))) (q (q (q (q (w 0xcc630800d004a 0x1400184a5000e 0x24c023847c800f 0x1f6c4b1833d14fa) (w 0xb43ef833f0696 0x1400184a50176 0x8c3e780070032 0x12003c475016a)) (q (w 0x1e003802d041e 0x1401684a5059d 0x134020802f000e 0x1e2b48005805a) (w 0x1c47380050fad 0x1e61f8568800b 0x308a00cc69b0511 0x30d43168005065e))) (q (q (w 0x140c685b9032a 0x9610480f08047 0x62016c51d0031 0x660018cf5000a) (w 0xb2017c0230696 0x140018025000a 0x2600487d08007 0x8c00180258fb2)) (q (w 0x140294003805e 0xe2b480030f9e 0x273a011c0070f61 0x1f4a016c26d0902) (w 0xd2c061402f998e 0x30a019c005057a 0xa2201dc005057a 0xee002803b0d2e)))) (q (q (q (w 0xd2c00580050185 0x1400380030046 0x1844216879e807f 0x6240ff85e50c32) (w 0x189465b801d0572 0x2d4c50786d30cde 0x114c34b826f1436 0x1f4200ec0050b72)) (q (w 0x1c01d801d007e 0x7601780030046 0x130c1b48a750fbd 0xbc011801d00be) (w 0x1b4c15c401d8006 0xcc41089e51436 0x142dc838f02d2 0x2d344bb8dd28077))) (q (q (w 0x23fc2f281690ace 0x139c57d82b906d2 0x16e427b832f0986 0x1414b8005094e) (w 0x2a4428803b1022 0x8c00e800700a2 0x9201dc003005e 0x7400180070066)) (q (w 0x1e00286748007 0x640038017015d 0xbc011801d0006 0x2b2001c5690076) (w 0x140104007800a 0x6619c80b4802f 0x6e1c7801b0059 0x7600286450179)))))) (q (q (q (q (q (w 0x8e3e780218f62 0x16e41978005019d 0xb619c8842804b 0x5a017c0030fa9) (w 0x3562015c7b10056 0xce2e589cf0a3e 0x1cd45a2808f0d41 0x9b41818035073a)) (q (w 0x94201ac5cb033a 0x150c23a80030672 0xee01580030002 0xc23a803d04a5) (w 0xec01587b1000a 0x6540c680248057 0x40164025800a 0x77440c402d810e))) (q (q (w 0x64000802d101a 0x663e7802b0006 0x286c543402d8fa2 0x9bc57480050d2e) (w 0xac0178025005a 0xb610482ba804b 0x1f3c0128003003d 0xc5c01687d0803f)) (q (w 0x2b02012c005031a 0x17246ac402d9562 0x2d3201dc5511592 0x149401d87d308ce) (w 0xc07787dd005a 0x1f7c2a884d90066 0x1a41b480d4805b 0x100c2f581bf0052)))) (q (q (q (w 0x2b24376836f0b2a 0x21c01a87d30fba 0xb45e4879b01de 0xbc0018001004a) (w 0xa60158019003e 0x1b9c2e48da302a5 0xe4c2a686411ab2 0x1f7403b84ff16d6)) (q (w 0x104c5eb897d0036 0x1f7c077802900be 0x6400f8025005a 0x15440158003005e) (w 0xc00087e1000a 0x1415d40018f9e 0x6e00282b68033 0xa5a00fc00505a9))) (q (q (w 0x1450d4025800a 0xae00280308053 0x197a016c0050c0d 0x143324031800a) (w 0xd600286b08067 0x82201dc00501e1 0x14005403d800a 0xfe00281828017)) (q (w 0x185a020c0050455 0x1418a4043800a 0x11e0028286808b 0x1f62002c0050131) (w 0xc07740018002 0x240004003804e 0xcc000c7cf0006 0xe000800b0f62))))) (q (q (q (q (w 0x1f42013c087005d 0xb402140038006 0x943eb8003003e 0x82000c0270002) (w 0x11400640038016 0x6e01f801a803f 0xe3eb80030071 0x1400d80110019)) (q (w 0x4632280250082 0x74008802b0f71 0xe40018821103e 0x1a5c02340038002) (w 0xea008c0290316 0x6e3ea8003007a 0xf401f80130019 0xac0034005800a))) (q (q (w 0x400d8003001b 0x25bc0f640138fb2 0x7ec17481b50b92 0x1e00380028037) (w 0x172c1fd833d00fd 0xeec2a480110fbe 0x52008c0010fb6 0x62c34b8cf70062)) (q (w 0x7b420c80a6802b 0x7ec01e81b50036 0x1f7400a87df003e 0xd403780290022) (w 0x1e6a008c003007a 0xa41b58b130262 0x401e87db0fa6 0xc00980070022)))) (q (q (w 0x1f3c0028018800f 0xc003803d0052 0x400640058fb2 0x1f5c00280030fb2) (w 0x4473800f0003 0x1f5c19c80228003 0x1f3a001c7b1002e 0xe00183390016)) (w 0x1b443e780010012 0xdc0d080030002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h10 h14 h15 h28 h31 h38 h39 h44 h52 h58 h59 h60 h62 h64 h79 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u126 := (R (R (R Z3979 u15 15) u62 62) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696955 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4042,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1076,(R u101 Z1986 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z186,Z1226,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3259 u95 95)⟩,⟨Z554,(R u85 Z1482 85),Z2388,Z3524⟩,⟨Z922,Z1753,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3818⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4070,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),(R (R Z2035 u38 38) u39 39),(R u57 Z2928 57)⟩,⟨(R Z374 u136 136),(R u121 Z1280 121),Z2254,Z3319⟩,⟨(R Z612 u74 74),(R u78 Z1538 78),Z2439,Z3608⟩,⟨Z954,(R (R Z1791 u33 33) u39 39),Z2686,Z3903⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4120,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1168 85),Z2058,(R u121 Z3039 121)⟩,⟨(R u1 Z420 1),Z1355,(R u37 Z2287 37),Z3390⟩,⟨(R u78 (R Z723 u74 74) 78),(R u31 (R Z1574 u15 15) 31),Z2485,Z3665⟩,⟨(R Z985 u81 81),Z1825,(R u126 Z2796 126),Z3931⟩⟩,⟨⟨⟨Z162,Z4164,Z162,Z162⟩,Z1203,Z2117,(R u126 Z3192 126)⟩,⟨Z512,Z1431,(R u126 Z2358 126),Z3475⟩,⟨Z820,(R Z1655 u95 95),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3747⟩,⟨Z1030,Z1870,Z2840,(R (R Z3980 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4050,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),(R u101 Z1998 101),Z2888⟩,⟨(R (R (R Z272 u5 5) u14 14) u38 38),Z1235,Z2209,(R Z3263 u95 95)⟩,⟨(R Z564 u79 79),Z1500,Z2409,Z3547⟩,⟨Z927,Z1757,Z2642,Z3824⟩⟩,⟨⟨⟨Z88,Z4078,Z88,Z88⟩,Z1129,Z2045,(R u121 Z2937 121)⟩,⟨Z395,(R u10 Z1294 10),Z2262,Z3325⟩,⟨Z616,(R u126 (R u78 Z1542 78) 126),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3632⟩,⟨(R Z962 u17 17),Z1800,(R Z2695 u124 124),Z3910⟩⟩,⟨⟨⟨Z139,Z4126,Z139,Z139⟩,Z1188,(R u57 Z2070 57),(R u57 Z3117 57)⟩,⟨(R u65 Z450 65),(R Z1388 u95 95),(R u101 Z2310 101),Z3417⟩,⟨Z796,(R u31 (R Z1579 u15 15) 31),(R u57 Z2490 57),Z3689⟩,⟨Z995,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2806,Z3939⟩⟩,⟨⟨Z174,Z1214,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u126 (R Z3206 u122 122) 126)⟩,⟨Z521,(R Z1442 u124 124),(R u126 Z2367 126),Z3495⟩,⟨Z883,Z1712,Z2586,Z3756⟩,⟨Z1038,(R u101 Z1895 101),Z2850,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4056,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u21 Z1085 21),Z2011,Z2909⟩,⟨(R u78 Z291 78),(R u57 Z1248 57),Z2218,Z3298⟩,⟨Z570,(R (R Z1525 u14 14) u62 62),Z2416,Z3557⟩,⟨(R Z934 u81 81),(R Z1763 u97 97),Z2646,Z3867⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4106,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u31 (R u21 Z1140 21) 31),Z2050,(R u121 Z2941 121)⟩,⟨Z403,Z1325,(R Z2272 u124 124),Z3351⟩,⟨(R u78 Z651 78),(R u126 (R u78 Z1546 78) 126),Z2468,Z3641⟩,⟨Z970,Z1811,Z2753,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨Z151,Z4134,Z151,Z151⟩,Z1194,(R Z2086 u33 33),(R u126 (R u121 Z3132 121) 126)⟩,⟨(R u10 Z469 10),(R Z1392 u95 95),(R u101 Z2320 101),Z3427⟩,⟨(R (R Z800 u14 14) u15 15),(R u31 Z1614 31),Z2541,Z3694⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1855,Z2824,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨Z178,Z1218,(R (R Z2168 u74 74) u122 122),Z3211⟩,⟨(R Z533 u15 15),(R Z1446 u124 124),(R u126 (R u78 Z2371 78) 126),Z3501⟩,⟨Z898,Z1732,(R Z2592 u122 122),Z3773⟩,⟨(R u21 Z1044 21),(R u101 Z1934 101),(R Z2855 u117 117),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4064,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 Z1104 85),Z2031,(R u57 Z2924 57)⟩,⟨Z336,(R u121 Z1268 121),Z2222,(R u126 Z3306 126)⟩,⟨Z597,(R u78 Z1532 78),(R Z2432 u79 79),Z3602⟩,⟨Z943,Z1775,Z2679,Z3895⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4114,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1156 85),Z2054,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u10 (R u1 Z408 1) 10),(R (R Z1339 u74 74) u122 122),Z2276,Z3372⟩,⟨(R u78 (R Z719 u74 74) 78),(R u31 Z1560 31),Z2478,Z3649⟩,⟨Z980,(R Z1817 u97 97),(R u126 Z2790 126),Z3925⟩⟩,⟨⟨⟨Z158,Z4144,Z158,Z158⟩,Z1199,(R u121 Z2102 121),(R u121 Z3144 121)⟩,⟨(R u10 Z479 10),Z1423,Z2330,Z3469⟩,⟨(R u78 Z816 78),Z1650,Z2560,Z3742⟩,⟨Z1022,Z1866,(R (R Z2832 u39 39) u53 53),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨Z182,Z1222,Z2185,(R u31 Z3231 31)⟩,⟨Z542,(R u31 (R u21 Z1461 21) 31),(R u126 (R u78 Z2375 78) 126),Z3517⟩,⟨(R Z906 u17 17),Z1749,Z2610,Z3813⟩,⟨(R u85 Z1060 85),(R u101 Z1939 101),Z2862,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4043,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1077 21),(R u101 Z1987 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z187,Z1227,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3260 u95 95)⟩,⟨Z558,(R u85 Z1490 85),Z2394,Z3525⟩,⟨Z923,Z1754,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3820⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4071,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1111 85),Z2042,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z375 u136 136),(R Z1282 u81 81),Z2256,Z3321⟩,⟨(R Z613 u74 74),(R u126 Z1539 126),Z2444,Z3610⟩,⟨Z956,Z1796,Z2689,Z3906⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4123,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1171 85),Z2060,(R u121 Z3040 121)⟩,⟨(R u65 Z443 65),(R u31 Z1358 31),(R u37 Z2290 37),Z3412⟩,⟨Z777,(R u31 (R Z1576 u15 15) 31),Z2486,Z3666⟩,⟨Z989,Z1831,(R u126 Z2797 126),Z3932⟩⟩,⟨⟨Z163,Z1205,(R u10 Z2124 10),(R u126 Z3193 126)⟩,⟨Z515,Z1432,(R u126 Z2361 126),Z3488⟩,⟨Z821,(R Z1656 u95 95),Z2579,Z3749⟩,⟨Z1033,(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u53 53),Z2841,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4053,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1082 21),(R u101 Z1999 101),Z2906⟩,⟨(R u78 Z284 78),(R u57 Z1239 57),Z2211,(R u126 Z3292 126)⟩,⟨Z565,Z1501,Z2411,Z3548⟩,⟨Z929,Z1758,Z2643,Z3825⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4103,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1130 21),Z2046,(R u121 Z2938 121)⟩,⟨Z400,(R u10 Z1296 10),Z2264,Z3326⟩,⟨(R Z617 u74 74),(R u78 Z1543 78),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3633⟩,⟨Z967,Z1801,(R Z2697 u124 124),Z3911⟩⟩,⟨⟨⟨Z141,Z4129,Z141,Z141⟩,Z1189,(R u57 Z2074 57),(R u57 Z3118 57)⟩,⟨(R Z455 u74 74),(R Z1389 u95 95),(R u101 Z2311 101),Z3420⟩,⟨Z797,Z1606,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3690⟩,⟨Z1001,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2811,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨Z175,Z1215,(R Z2164 u122 122),(R u126 (R Z3207 u122 122) 126)⟩,⟨Z522,(R Z1443 u124 124),(R u78 Z2368 78),Z3496⟩,⟨Z894,Z1726,(R Z2588 u122 122),Z3757⟩,⟨Z1039,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2851,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4057,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1086 21),Z2028,Z2910⟩,⟨(R Z296 u69 69),(R u57 Z1251 57),Z2219,Z3300⟩,⟨(R u10 Z576 10),Z1527,Z2420,Z3560⟩,⟨Z936,Z1765,Z2674,Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4107,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1142 21),Z2051,(R u121 Z2942 121)⟩,⟨Z404,(R Z1336 u122 122),(R Z2273 u124 124),Z3352⟩,⟨(R (R Z670 u69 69) u79 79),(R u31 Z1554 31),Z2473,Z3642⟩,⟨Z971,(R Z1813 u97 97),Z2766,Z3922⟩⟩,⟨⟨⟨Z155,Z4137,Z155,Z155⟩,Z1195,(R u121 Z2093 121),(R u126 (R u121 Z3137 121) 126)⟩,⟨(R u10 Z473 10),(R Z1393 u95 95),(R u101 Z2322 101),Z3428⟩,⟨(R (R Z801 u14 14) u15 15),Z1620,Z2547,Z3696⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1858,(R (R Z2827 u39 39) u53 53),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨Z179,Z1219,(R (R Z2169 u74 74) u122 122),Z3225⟩,⟨(R Z534 u15 15),(R u31 (R u21 Z1449 21) 31),(R u126 Z2372 126),Z3503⟩,⟨Z899,(R (R Z1734 u33 33) u38 38),(R Z2593 u122 122),Z3774⟩,⟨(R u21 Z1046 21),(R u101 Z1936 101),(R Z2856 u117 117),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4067,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1106 85),(R (R Z2032 u38 38) u39 39),(R u57 Z2925 57)⟩,⟨(R (R Z352 u69 69) u79 79),(R u121 Z1271 121),Z2250,(R Z3315 u124 124)⟩,⟨Z600,(R u126 Z1533 126),(R Z2434 u79 79),Z3603⟩,⟨Z944,Z1785,Z2680,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4115,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1158 85),Z2055,(R u121 Z3036 121)⟩,⟨(R u10 (R u1 Z411 1) 10),(R (R Z1340 u74 74) u122 122),(R u37 Z2278 37),Z3375⟩,⟨(R u78 (R Z720 u74 74) 78),(R u31 Z1562 31),Z2482,Z3651⟩,⟨Z981,Z1818,Z2791,Z3928⟩⟩,⟨⟨⟨Z159,Z4147,Z159,Z159⟩,Z1200,(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨(R (R u10 Z480 10) u14 14),Z1425,(R (R (R Z2353 u14 14) u38 38) u62 62),Z3470⟩,⟨(R u78 Z817 78),Z1651,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3743⟩,⟨Z1026,Z1867,Z2837,(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨Z183,Z1223,Z2188,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z546,(R u31 (R u21 Z1462 21) 31),Z2382,Z3519⟩,⟨(R Z908 u17 17),Z1750,Z2613,Z3814⟩,⟨(R u85 Z1062 85),(R u101 Z1941 101),Z2869,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4046,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1078 21),(R u101 Z1995 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z189,Z1228,Z2201,(R Z3261 u95 95)⟩,⟨(R Z559 u79 79),(R u85 Z1493 85),(R (R Z2406 u15 15) u39 39),Z3545⟩,⟨Z924,Z1755,Z2630,Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4072,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1112 85),Z2043,(R u121 Z2935 121)⟩,⟨(R Z376 u136 136),Z1288,Z2258,Z3322⟩,⟨(R Z614 u74 74),(R u78 Z1540 78),Z2450,Z3612⟩,⟨(R Z957 u17 17),Z1797,Z2692,Z3907⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4124,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,Z2064,(R u121 Z3041 121)⟩,⟨(R u65 Z447 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3413⟩,⟨Z794,(R u31 (R Z1577 u15 15) 31),Z2487,Z3668⟩,⟨Z990,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2798,Z3933⟩⟩,⟨⟨Z164,Z1206,(R u10 Z2126 10),(R u126 Z3199 126)⟩,⟨Z516,Z1434,(R u78 Z2362 78),Z3489⟩,⟨Z822,(R Z1657 u95 95),Z2580,Z3752⟩,⟨Z1036,(R u101 Z1889 101),Z2842,Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4054,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1083 21),(R u101 Z2000 101),Z2907⟩,⟨(R u78 Z287 78),(R u57 Z1242 57),Z2214,(R u126 Z3293 126)⟩,⟨(R u10 Z566 10),Z1511,Z2413,Z3550⟩,⟨(R Z930 u81 81),(R Z1760 u97 97),Z2644,Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4104,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u31 (R u21 Z1131 21) 31),Z2047,(R u121 Z2939 121)⟩,⟨Z401,(R u10 Z1305 10),Z2267,Z3327⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u126 Z1544 126),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3635⟩,⟨Z968,Z1808,(R Z2698 u124 124),Z3914⟩⟩,⟨⟨⟨Z149,Z4132,Z149,Z149⟩,Z1191,(R u57 Z2076 57),(R u57 Z3124 57)⟩,⟨(R u10 Z462 10),(R Z1390 u95 95),(R u101 Z2313 101),Z3422⟩,⟨(R (R Z798 u14 14) u15 15),(R u31 Z1608 31),(R u121 Z2516 121),Z3691⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1846,Z2813,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨Z176,Z1216,(R (R Z2166 u74 74) u122 122),(R u126 (R Z3209 u122 122) 126)⟩,⟨Z528,(R Z1444 u124 124),(R u126 Z2369 126),Z3498⟩,⟨Z896,Z1727,(R Z2589 u122 122),Z3765⟩,⟨Z1040,(R u101 Z1932 101),Z2852,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4058,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1102 u150 150),Z2029,Z2911⟩,⟨(R (R (R Z326 u5 5) u15 15) u39 39),(R Z1256 u17 17),Z2220,(R u126 Z3304 126)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u78 Z1529 78),Z2425,Z3598⟩,⟨Z941,Z1773,Z2676,Z3871⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4110,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u31 (R u21 Z1143 21) 31),Z2052,(R u121 Z2943 121)⟩,⟨Z405,(R (R Z1337 u74 74) u122 122),(R Z2274 u124 124),Z3353⟩,⟨(R u78 Z700 78),(R u31 Z1557 31),Z2475,Z3644⟩,⟨Z972,(R Z1814 u97 97),(R (R (R Z2777 u38 38) u53 53) u62 62),Z3923⟩⟩,⟨⟨⟨Z156,Z4140,Z156,Z156⟩,Z1196,(R u121 Z2096 121),(R u126 (R u121 Z3138 121) 126)⟩,⟨(R u10 Z474 10),Z1421,Z2325,Z3430⟩,⟨(R u78 Z814 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2548,Z3697⟩,⟨Z1018,Z1859,(R (R Z2829 u39 39) u53 53),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨Z180,Z1220,Z2170,(R u31 Z3226 31)⟩,⟨(R Z538 u15 15),(R u21 Z1456 21),(R u78 Z2373 78),Z3505⟩,⟨Z901,(R (R Z1735 u33 33) u38 38),Z2594,Z3810⟩,⟨(R u21 Z1050 21),(R u101 Z1937 101),(R Z2858 u117 117),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4068,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1107 85),(R (R Z2033 u38 38) u39 39),(R u57 Z2926 57)⟩,⟨Z353,(R u121 Z1274 121),Z2251,Z3317⟩,⟨Z601,(R u126 (R u78 Z1536 78) 126),Z2435,Z3604⟩,⟨Z945,(R (R Z1787 u33 33) u39 39),Z2683,Z3901⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4116,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1159 85),Z2056,(R u121 Z3037 121)⟩,⟨(R u10 (R u1 Z414 1) 10),Z1341,(R u37 Z2281 37),Z3384⟩,⟨(R u78 Z721 78),(R u31 Z1566 31),Z2483,Z3661⟩,⟨Z982,Z1819,(R u126 Z2793 126),Z3929⟩⟩,⟨⟨⟨Z160,Z4150,Z160,Z160⟩,Z1201,(R u121 Z2109 121),(R u126 Z3186 126)⟩,⟨(R (R u10 Z481 10) u14 14),Z1426,(R (R (R Z2354 u14 14) u38 38) u62 62),Z3471⟩,⟨(R u78 Z818 78),(R Z1653 u95 95),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3745⟩,⟨Z1027,Z1868,Z2838,(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨Z184,Z1224,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3245⟩,⟨Z547,(R u21 Z1464 21),Z2383,Z3521⟩,⟨Z920,Z1751,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3816⟩,⟨(R u85 Z1066 85),Z1957,Z2875,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4049,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),(R u101 Z1996 101),Z2887⟩,⟨(R (R (R Z269 u5 5) u14 14) u38 38),Z1230,Z2205,(R Z3262 u95 95)⟩,⟨(R Z560 u79 79),(R Z1496 u95 95),(R (R Z2408 u15 15) u39 39),Z3546⟩,⟨Z925,Z1756,Z2641,Z3823⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4075,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1128,Z2044,(R u121 Z2936 121)⟩,⟨(R Z377 u136 136),Z1293,Z2260,Z3323⟩,⟨(R Z615 u74 74),(R u126 Z1541 126),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3613⟩,⟨(R Z959 u17 17),Z1799,(R Z2694 u124 124),Z3908⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4125,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1187,(R u57 Z2067 57),Z3105⟩,⟨(R u65 Z449 65),Z1375,(R u101 Z2304 101),Z3415⟩,⟨Z795,(R u31 (R Z1578 u15 15) 31),Z2488,Z3670⟩,⟨Z992,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2802 u117 117),Z3936⟩⟩,⟨⟨Z172,Z1213,(R u10 Z2135 10),(R u126 (R Z3205 u122 122) 126)⟩,⟨Z520,Z1437,(R u126 (R u78 Z2365 78) 126),Z3491⟩,⟨Z823,Z1658,Z2583,Z3753⟩,⟨Z1037,(R u101 Z1891 101),Z2849,Z4019⟩⟩⟩,⟨⟨⟨⟨Z35,Z4055,Z35,Z35⟩,(R u21 Z1084 21),Z2009,Z2908⟩,⟨(R u78 Z288 78),(R u57 Z1245 57),Z2217,(R u126 Z3294 126)⟩,⟨(R u10 Z567 10),(R (R Z1524 u14 14) u62 62),Z2414,Z3551⟩,⟨(R Z932 u81 81),(R Z1761 u97 97),Z2645,Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4105,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1133 21),Z2048,(R u121 Z2940 121)⟩,⟨Z402,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2270 u124 124),Z3328⟩,⟨(R u78 Z650 78),(R u126 (R u78 Z1545 78) 126),Z2467,Z3639⟩,⟨Z969,Z1810,(R Z2699 u124 124),Z3917⟩⟩,⟨⟨⟨Z150,Z4133,Z150,Z150⟩,Z1193,(R u57 Z2080 57),(R (R Z3129 u53 53) u62 62)⟩,⟨(R u10 Z463 10),Z1391,(R u101 Z2317 101),Z3424⟩,⟨(R (R Z799 u14 14) u15 15),(R u31 Z1609 31),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3692⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1849,Z2815,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨Z177,Z1217,(R (R Z2167 u74 74) u122 122),(R u126 (R Z3210 u122 122) 126)⟩,⟨Z532,(R Z1445 u124 124),(R u78 Z2370 78),Z3500⟩,⟨Z897,Z1728,(R Z2591 u122 122),Z3767⟩,⟨Z1041,(R u101 Z1933 101),(R Z2853 u117 117),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4061,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u85 Z1103 85),Z2030,(R u57 Z2923 57)⟩,⟨Z332,(R u121 Z1265 121),Z2221,(R u126 Z3305 126)⟩,⟨Z596,(R u126 Z1530 126),(R Z2430 u79 79),Z3601⟩,⟨Z942,Z1774,Z2677,Z3872⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4113,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u31 (R u21 Z1144 21) 31),Z2053,(R u121 Z2944 121)⟩,⟨Z406,(R (R Z1338 u74 74) u122 122),(R Z2275 u124 124),Z3359⟩,⟨(R u78 (R Z718 u74 74) 78),(R u31 Z1558 31),Z2476,Z3645⟩,⟨Z979,(R Z1815 u97 97),(R (R (R Z2778 u38 38) u53 53) u62 62),Z3924⟩⟩,⟨⟨⟨Z157,Z4141,Z157,Z157⟩,Z1197,(R u121 Z2100 121),(R u121 Z3143 121)⟩,⟨(R u10 Z475 10),Z1422,Z2329,Z3445⟩,⟨(R u78 Z815 78),Z1647,Z2551,Z3703⟩,⟨Z1019,Z1865,(R (R Z2830 u39 39) u53 53),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨Z181,Z1221,Z2181,(R u31 Z3227 31)⟩,⟨Z541,(R u31 (R u21 Z1458 21) 31),(R u126 (R u78 Z2374 78) 126),Z3506⟩,⟨(R Z904 u17 17),(R (R Z1737 u33 33) u38 38),Z2606,Z3811⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1938 101),Z2859,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4069,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1108 85),(R (R Z2034 u38 38) u39 39),(R u57 Z2927 57)⟩,⟨Z371,(R u121 Z1277 121),Z2253,Z3318⟩,⟨Z609,Z1537,Z2437,Z3606⟩,⟨Z946,(R (R Z1788 u33 33) u39 39),Z2685,Z3902⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4117,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1167 85),Z2057,(R u121 Z3038 121)⟩,⟨(R u10 (R u1 Z415 1) 10),(R u31 Z1352 31),(R u37 Z2284 37),Z3385⟩,⟨(R u78 (R Z722 u74 74) 78),(R u31 Z1571 31),Z2484,Z3663⟩,⟨(R Z983 u81 81),Z1822,(R u126 Z2794 126),Z3930⟩⟩,⟨⟨⟨Z161,Z4153,Z161,Z161⟩,Z1202,(R Z2112 u97 97),(R u126 Z3188 126)⟩,⟨(R (R u10 Z484 10) u14 14),Z1428,(R (R (R Z2355 u14 14) u38 38) u62 62),Z3472⟩,⟨(R u78 Z819 78),(R Z1654 u95 95),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3746⟩,⟨Z1029,Z1869,Z2839,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z185,Z1225,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3258⟩,⟨Z548,(R u85 Z1481 85),Z2385,Z3522⟩,⟨Z921,Z1752,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3817⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1985 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4041⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
