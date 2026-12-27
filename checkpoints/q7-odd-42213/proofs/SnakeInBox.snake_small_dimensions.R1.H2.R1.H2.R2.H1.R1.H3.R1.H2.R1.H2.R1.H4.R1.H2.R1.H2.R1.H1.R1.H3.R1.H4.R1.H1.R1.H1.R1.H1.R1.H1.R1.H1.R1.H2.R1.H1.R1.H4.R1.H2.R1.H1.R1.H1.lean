import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2752651 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539297) (lf 155655) (lf 155655)) (lf 1368103) (lf 118211393151111) (lf 1062975421309026468)) (node (node (lf 92919001391241) (lf 1335448) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 5302181903) (lf 811091)) (node (node (lf 99516339626131) (lf 11275165736) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 990910679573102740) (lf 17047683296)) (node (node (lf 8117414155484147122316) (lf 16644751446) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 17114325179) (lf 1008927827197264028) (lf 3506485))) (node (node (node (lf 2483134469) (lf 3342697) (lf 2483134469) (lf 2483134469)) (lf 100617059360903) (lf 12101532530700077023240) (lf 57731273498665)) (node (node (lf 112711552868493) (lf 10940022812) (lf 112711552868493) (lf 112711552868493)) (lf 11879702695) (lf 44535388905489) (lf 16712130791)) (node (node (lf 7822230220957683957892) (lf 139650057355316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 105015642841255) (lf 1108007568553951430) (lf 3547567)) (node (node (lf 2214830097) (lf 2031723) (lf 2214830097) (lf 2214830097)) (lf 680003) (lf 140202833862871) (lf 3506497))) (node (node (node (lf 1543577607) (lf 3187075) (lf 1543577607) (lf 1543577607)) (lf 10920940892388331929608) (lf 1695949) (lf 13429720636300764741676)) (node (node (lf 82209907429036952849072136) (lf 12080930868) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11215841098488869093392) (lf 15101206729) (lf 1007675)) (node (node (lf 972878685320454292) (lf 14362001475) (lf 972878685320454292) (lf 972878685320454292)) (lf 136901614182553) (lf 136903762026649) (lf 3277083)) (node (lf 303139) (lf 97926681079912863791333380) (lf 1585320401457250336) (lf 3244363))) (node (node (node (lf 40134926016521) (lf 10939924496) (lf 40134926016521) (lf 40134926016521)) (lf 10994736881380318609442) (lf 14027432133) (lf 140203773452495)) (node (node (lf 14161240211) (lf 1335403) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 14430134419) (lf 1720444884832075870)) (node (node (lf 1286173) (lf 126457259802696) (lf 1286173) (lf 1286173)) (lf 103915996946589) (lf 14832853147) (lf 3424553)) (node (lf 88253503491431971867082756) (lf 1630279) (lf 8634112179769926238370) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (lf 56628540153895) (lf 8486430125394151096454) (lf 13208364209916567371814)) (node (node (lf 6198790635083801870468) (lf 1245251) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218149) (lf 14027448463) (lf 2056439)) (node (node (lf 99516339658901) (lf 100067638165556) (lf 99516339658901) (lf 99516339658901)) (lf 846776247694688404) (lf 1540282755446358038) (lf 3219847)) (node (node (lf 14966841505) (lf 15033262176) (lf 14966841505) (lf 14966841505)) (lf 17114325167) (lf 53332690034775) (lf 3424567))) (node (node (node (lf 78582687194285503361908741) (lf 3342701) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8486322024707362447522) (lf 110514274869385) (lf 893035)) (node (node (lf 918828892453707908) (lf 13087506460) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745419407) (lf 12396644407632502292496) (lf 17114783959)) (node (node (lf 1252047976952643590) (lf 116560447045686) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 1107986675685277862) (lf 119311441764505) (lf 3293453)) (node (node (lf 1297089471455658000) (lf 17047683198) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 1728707) (lf 140202699612375) (lf 3227973))) (node (node (node (lf 4765048839) (lf 3416479) (lf 4765048839) (lf 4765048839)) (lf 92919941079177) (lf 1794255) (lf 130307497500845)) (node (node (lf 7674638247921714299016) (lf 1335363) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879686313) (lf 1728595) (lf 17114816731)) (node (node (lf 1269787) (lf 15302418532) (lf 1269787) (lf 1269787)) (lf 8254873627) (lf 136903761928345) (lf 3490077)) (node (lf 1351843) (lf 112713432342661) (lf 15101321433) (lf 3391821))) (node (node (node (lf 84122371432583) (lf 13087408144) (lf 84122371432583) (lf 84122371432583)) (lf 1925293) (lf 15906480325) (lf 9372022478413690945710)) (node (node (lf 46731190509587) (lf 17046683683) (lf 46731190509587) (lf 46731190509587)) (lf 6863008549520194945170) (lf 186922681647172) (lf 17114816751)) (node (node (lf 1279039888305586188) (lf 117661971955796) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 103915929829532) (lf 14698569883) (lf 3162411)) (node (lf 125905692598437) (lf 47833655336967) (lf 59930162520133) (lf 3539287)))) (node (node (node (node (lf 1597575) (lf 3506533) (lf 1597575) (lf 1597575)) (lf 88859811084653856798556166) (lf 40136939708425) (lf 131407143297191)) (node (node (lf 24740957921293) (lf 14362542166) (lf 24740957921293) (lf 24740957921293)) (lf 8707709976289488437388) (lf 16040845519) (lf 2056419)) (node (node (lf 117110136316053) (lf 116560312827956) (lf 117110136316053) (lf 117110136316053)) (lf 34638307581975) (lf 119311441748167) (lf 3293443)) (node (node (lf 14966841487) (lf 126459138850916) (lf 14966841487) (lf 14966841487)) (lf 21475344432) (lf 69825498701903) (lf 3359035))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 972891882211819716) (lf 1941739)) (node (node (lf 11745239183) (lf 123155772080156) (lf 11745239183) (lf 11745239183)) (lf 16040452239) (lf 15101206735) (lf 16577650871)) (node (node (lf 119307280490633) (lf 126456051843126) (lf 119307280490633) (lf 119307280490633)) (lf 101717107974297) (lf 136903762043081) (lf 3227925)) (node (lf 10805780625) (lf 55530505183301) (lf 14967038159) (lf 3342663))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (lf 6789194545579406164104) (lf 1679437) (lf 69826438291503)) (node (node (lf 1543675923) (lf 14228414548) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 6107619411) (lf 25502367852)) (node (node (lf 12550643867) (lf 2031683) (lf 12550643867) (lf 12550643867)) (lf 16845873339) (lf 6376087635) (lf 3227941)) (node (lf 1351717) (lf 125908377247941) (lf 123709890961569) (lf 3277139))) (node (node (node (lf 110511187370119) (lf 123154966773776) (lf 110511187370119) (lf 110511187370119)) (lf 1053944579064430754) (lf 15906480269) (lf 1958065)) (node (node (lf 46732801187861) (lf 11274838056) (lf 46732801187861) (lf 46732801187861)) (lf 169328347856916) (lf 186922681532436) (lf 17114718399)) (node (node (lf 121508719730843) (lf 15772319828) (lf 121508719730843) (lf 121508719730843)) (lf 4228309039) (lf 123709890977949) (lf 3326251)) (node (lf 99517413499013) (lf 98531217821735768159698950) (lf 13134568226422340206660) (lf 3293535)))) (node (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (lf 127005338443943) (lf 57729259970569) (lf 1108012517094375590)) (node (node (lf 95117487743109) (lf 1245291) (lf 95117487743109) (lf 95117487743109)) (lf 7449485359) (lf 1712209) (lf 1859763)) (node (node (lf 117110136283269) (lf 126455917625396) (lf 117110136283269) (lf 117110136283269)) (lf 1396149973036613654) (lf 999917878962176198) (lf 3416479)) (node (node (lf 999903581619568782) (lf 15435915366) (lf 999903581619568782) (lf 999903581619568782)) (lf 21475229728) (lf 12913288357382577635406) (lf 3375425))) (node (node (node (lf 13221666949) (lf 3424627) (lf 13221666949) (lf 13221666949)) (lf 57727112224777) (lf 972891882211819656) (lf 1941613)) (node (node (lf 13892706439) (lf 16644276252) (lf 13892706439) (lf 13892706439)) (lf 3288719377) (lf 14027432137) (lf 136905708208312)) (node (node (lf 119309428072601) (lf 139650191573046) (lf 119309428072601) (lf 119309428072601)) (lf 136901614297241) (lf 136904298930389) (lf 3277079)) (node (lf 123705863938201) (lf 55530236715013) (lf 1843297) (lf 3457353))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (lf 828759099802173576) (lf 7315497029) (lf 16040911055)) (node (node (lf 10403094675) (lf 15033720928) (lf 10403094675) (lf 10403094675)) (lf 3959873587) (lf 14430150867) (lf 25502367852)) (node (node (lf 12550627475) (lf 116561655005256) (lf 12550627475) (lf 12550627475)) (lf 12550824091) (lf 12765696389844703002650) (lf 3227943)) (node (lf 55528894308389) (lf 8412670172896167502018) (lf 1859683) (lf 3473749))) (node (node (node (lf 110510650499205) (lf 16644177936) (lf 110510650499205) (lf 110510650499205)) (lf 7315267629) (lf 6376005711) (lf 130857723101360)) (node (node (lf 10182981059645553156114) (lf 117659019165736) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 101716973740181) (lf 990910679573217476) (lf 2089209)) (node (node (lf 121508719730829) (lf 125358687682646) (lf 121508719730829) (lf 121508719730829)) (lf 69823216672815) (lf 123709890863261) (lf 3375413)) (node (lf 6641602578041397330052) (lf 127008023060679) (lf 13134568226422339960868) (lf 3408225))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195235) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239724216359) (lf 127008023044231) (lf 129757741613220)) (node (node (lf 110511187435657) (lf 11275534376) (lf 110511187435657) (lf 110511187435657)) (lf 11879686285) (lf 7449862223) (lf 811059)) (node (node (lf 117108525670547) (lf 15771959336) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163571364) (lf 1761367) (lf 3162371)) (node (node (lf 8117414157133615890572) (lf 139652339056726) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12819292335) (lf 995415378645057692) (lf 3522869))) (node (node (node (lf 2483200005) (lf 3178861) (lf 2483200005) (lf 2483200005)) (lf 127005875364007) (lf 12101532530700077006856) (lf 57731273269289)) (node (node (lf 95118293049477) (lf 92369446043676) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 53331750395921) (lf 16712130775)) (node (node (lf 47832446984211) (lf 12214362166) (lf 47832446984211) (lf 47832446984211)) (lf 855785096552530086) (lf 123709622509781) (lf 3383707)) (node (node (lf 53328528777233) (lf 2031851) (lf 53328528777233) (lf 53328528777233)) (lf 811075) (lf 15101321431) (lf 3522881))) (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (lf 10920940892388331913224) (lf 1679555) (lf 15906676941)) (node (node (lf 114908697043081) (lf 12214255651) (lf 114908697043081) (lf 114908697043081)) (lf 11879702697) (lf 123709085524113) (lf 8523833435)) (node (node (lf 972878684850651272) (lf 14362894422) (lf 972878684850651272) (lf 972878684850651272)) (lf 833265998702641304) (lf 136904298930377) (lf 3293467)) (node (lf 319523) (lf 97926681115943859833552900) (lf 1585320401457250336) (lf 3260747))) (node (node (node (lf 9740061023700435124228) (lf 92368640737296) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1433773) (lf 14832771277) (lf 140203773452463)) (node (node (lf 945853788618653843) (lf 1925283) (lf 945853788618653843) (lf 945853788618653843)) (lf 12550856883) (lf 14698569875) (lf 1720444884832075838)) (node (node (lf 10477894764999764770828) (lf 15772221512) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 103916332548268) (lf 14967070931) (lf 3457321)) (node (lf 88255274378863047984037892) (lf 47834058006599) (lf 1876069) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (lf 56627600613383) (lf 8486466154191170060422) (lf 13208337187768711561254)) (node (node (lf 7379454317793297612932) (lf 1597592) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12684992653) (lf 14966972615) (lf 2023651)) (node (node (lf 117108525703317) (lf 12080144436) (lf 117108525703317) (lf 117108525703317)) (lf 846777897163456660) (lf 1540278906820018198) (lf 3227907)) (node (node (lf 12819062927) (lf 15772418144) (lf 12819062927) (lf 12819062927)) (lf 1144019321196298414) (lf 69825498701915) (lf 3473719))) (node (node (node (lf 9463472261) (lf 3211631) (lf 9463472261) (lf 9463472261)) (lf 8486285992611741450374) (lf 119310502125705) (lf 909419)) (node (node (lf 1171471) (lf 109961632350236) (lf 1171471) (lf 1171471)) (lf 16040452263) (lf 123709085573321) (lf 17114783927)) (node (node (lf 101715631349909) (lf 117659958689846) (lf 101715631349909) (lf 101715631349909)) (lf 1107989974287311014) (lf 123709622509769) (lf 3457297)) (node (lf 10805813401) (lf 1859779) (lf 14967070935) (lf 3293509))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9597689991) (lf 9597689991)) (lf 101716705222823) (lf 1925327) (lf 1067481769849749676)) (node (node (lf 7674638256168252850316) (lf 1597603) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686289) (lf 5839167571) (lf 17114816699)) (node (node (lf 1270046982634954770) (lf 15436636262) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 11585104751532957909018) (lf 9150593986187843240136) (lf 3522845)) (node (lf 1368227) (lf 125908377215173) (lf 123710025179297) (lf 3178833))) (node (node (node (lf 92918464454791) (lf 109960827043856) (lf 92918464454791) (lf 92918464454791)) (lf 1532079) (lf 13758931085) (lf 1958125)) (node (node (lf 46732801122323) (lf 17046986878) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 186922681647124) (lf 17114816735)) (node (node (lf 88521223397517) (lf 123159530176596) (lf 88521223397517) (lf 88521223397517)) (lf 1564735) (lf 16846119067) (lf 3244331)) (node (lf 99517145063557) (lf 56630687948871) (lf 59930162520101) (lf 3359067)))) (node (node (node (node (lf 1335443) (lf 3539301) (lf 1335443) (lf 1335443)) (lf 88859811120685952352403462) (lf 44535120453641) (lf 1108016365720846534)) (node (node (lf 42333143965709) (lf 15033630816) (lf 42333143965709) (lf 42333143965709)) (lf 1433647) (lf 14966972559) (lf 2056403)) (node (node (lf 99516339626117) (lf 117659824472116) (lf 99516339626117) (lf 99516339626117)) (lf 1396149973036711974) (lf 122609976631495) (lf 3318163)) (node (node (lf 104464343318670) (lf 15772450916) (lf 104464343318670) (lf 104464343318670)) (lf 21475344416) (lf 69825364451415) (lf 3522875))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (lf 26940786663461) (lf 7969930299079227113608) (lf 1958123)) (node (node (lf 13892722831) (lf 125354795368476) (lf 13892722831) (lf 13892722831)) (lf 8781505959783715618958) (lf 123709085573265) (lf 16712130777)) (node (node (lf 119309428007061) (lf 12214689846) (lf 119309428007061) (lf 119309428007061)) (lf 136901614297269) (lf 119311441666201) (lf 3293461)) (node (lf 15100813465) (lf 42336097181701) (lf 17114587351) (lf 3375433))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (lf 828759099802173604) (lf 5436448837) (lf 13503516619794991923246)) (node (node (lf 1812111379) (lf 14362001443) (lf 1812111379) (lf 1812111379)) (lf 3691421747) (lf 5839151123) (lf 25502367852)) (node (node (lf 14698127515) (lf 2031811) (lf 14698127515) (lf 14698127515)) (lf 12819325107) (lf 8255168603) (lf 3309861)) (node (lf 29140078370853) (lf 117111747289221) (lf 15101305041) (lf 3375445))) (node (node (node (lf 110512261111943) (lf 125353990062096) (lf 110512261111943) (lf 110512261111943)) (lf 1417261) (lf 8707854109071898083468) (lf 1941713)) (node (node (lf 46732801122309) (lf 13087604776) (lf 46732801122309) (lf 46732801122309)) (lf 1387137825643986964) (lf 121510599237829) (lf 140204578824415)) (node (node (lf 121506840682645) (lf 16644735060) (lf 121506840682645) (lf 121506840682645)) (lf 8523341879) (lf 121510733455517) (lf 3178801)) (node (lf 125906229502117) (lf 118211393167559) (lf 13134568226422340206628) (lf 3318163)))) (node (node (node (node (lf 1409359877) (lf 3457383) (lf 1409359877) (lf 1409359877)) (lf 100616656707719) (lf 12101532530700077023300) (lf 1108016365720617126)) (node (node (lf 112709673787525) (lf 1925272) (lf 112709673787525) (lf 112709673787525)) (lf 4228243495) (lf 53331750412361) (lf 1728691)) (node (node (lf 6641530511650192507012) (lf 12080472116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11437260579116744491030) (lf 1108007568621101266) (lf 3449251)) (node (node (lf 122058542678158) (lf 15772467302) (lf 122058542678158) (lf 122058542678158)) (lf 1597507) (lf 123710025195735) (lf 3408193))) (node (node (node (lf 13221798021) (lf 3539315) (lf 13221798021) (lf 13221798021)) (lf 10920688686960707141640) (lf 972891882211803272) (lf 7315693645)) (node (node (lf 13892968591) (lf 139648446742556) (lf 13892968591) (lf 13892968591)) (lf 3288703017) (lf 114912724066449) (lf 2056315)) (node (node (lf 119309428007049) (lf 13423370312) (lf 119309428007049) (lf 119309428007049)) (lf 101716973658265) (lf 123709622493337) (lf 3293463)) (node (lf 123705863938193) (lf 55531042086981) (lf 53332689952801) (lf 3490121))) (node (node (node (lf 40133315338247) (lf 3539327) (lf 40133315338247) (lf 40133315338247)) (lf 828759099802157192) (lf 5167947789) (lf 16040911023)) (node (node (lf 12013707411) (lf 15302156388) (lf 12013707411) (lf 12013707411)) (lf 3691405331) (lf 14698586323) (lf 3113068)) (node (node (lf 14698111123) (lf 117661166649416) (lf 14698111123) (lf 14698111123)) (lf 16845856923) (lf 14967087323) (lf 3309863)) (node (lf 55528088969221) (lf 7822338331541218279556) (lf 6913040483) (lf 3490133))) (node (node (node (lf 92919001325701) (lf 139647641436176) (lf 92919001325701) (lf 92919001325701)) (lf 7315234853) (lf 7449747535) (lf 1007715)) (node (node (lf 86321931657363) (lf 123156577386536) (lf 86321931657363) (lf 86321931657363)) (lf 103915996995749) (lf 990910679573217428) (lf 17114800353)) (node (node (lf 6936696433977169445004) (lf 126458199326806) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 11732696719070832541742) (lf 121510330736797) (lf 3391797)) (node (lf 8412490009117514285188) (lf 118210990497927) (lf 129757741859012) (lf 3440993))))) (node (node (node (node (node (lf 1106053) (lf 3228003) (lf 1106053) (lf 1106053)) (lf 56628003282983) (lf 8486466157489772093634) (lf 1892455)) (node (node (lf 110512261177481) (lf 12080840756) (lf 110512261177481) (lf 110512261177481)) (lf 12684992677) (lf 14027448519) (lf 679987)) (node (node (lf 117110136283283) (lf 16644374568) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571348) (lf 52232641372183) (lf 3187075)) (node (node (lf 14966595739) (lf 125359358771296) (lf 14966595739) (lf 14966595739)) (lf 140200551833775) (lf 1008927826794610844) (lf 3359031))) (node (node (node (lf 4630683653) (lf 3244397) (lf 4630683653) (lf 4630683653)) (lf 127005875298439) (lf 114912455614661) (lf 57731139051561)) (node (node (lf 112710479093893) (lf 98966515908636) (lf 112710479093893) (lf 112710479093893)) (lf 11879702671) (lf 53331750363153) (lf 16712130743)) (node (node (lf 47832446984199) (lf 13087719478) (lf 47832446984199) (lf 47832446984199)) (lf 9076653869361651925158) (lf 119311441764553) (lf 3178761)) (node (node (lf 6509830173) (lf 17046683755) (lf 6509830173) (lf 6509830173)) (lf 1614019) (lf 15101321423) (lf 3547567))) (node (node (node (lf 2617434119) (lf 3375485) (lf 2617434119) (lf 2617434119)) (lf 97318121824421) (lf 1794253) (lf 15906676909)) (node (node (lf 6493974569610265067656) (lf 12215148598) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702673) (lf 14027399313) (lf 8523833403)) (node (node (lf 972878685320454280) (lf 15033172035) (lf 972878685320454280) (lf 972878685320454280)) (lf 1116994424628740264) (lf 123709622395033) (lf 3391773)) (node (lf 417827) (lf 117111747322053) (lf 193520556703776) (lf 3293515))) (node (node (node (lf 9740205138888510980100) (lf 98965710602256) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1417379) (lf 15906513101) (lf 131407143362735)) (node (node (lf 1220629) (lf 2031651) (lf 1220629) (lf 1220629)) (lf 12282388627) (lf 8043744303020015894674) (lf 1720444884831944766)) (node (node (lf 1279039888305635348) (lf 16644636744) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 103916332548252) (lf 16846151899) (lf 3506473)) (node (lf 99517413531813) (lf 56630151028807) (lf 59930430972003) (lf 3473751)))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 8486466157489704943750) (lf 13208364209916567142438)) (node (node (lf 1155085) (lf 13423018056) (lf 1155085) (lf 1155085)) (lf 15906349229) (lf 16040714439) (lf 2023635)) (node (node (lf 99516071190661) (lf 13087703092) (lf 99516071190661) (lf 99516071190661)) (lf 1499191) (lf 1540282755446259734) (lf 3252619)) (node (node (lf 14966546575) (lf 16644833376) (lf 14966546575) (lf 14966546575)) (lf 4228259873) (lf 53332690001999) (lf 3506487))) (node (node (node (lf 10000343173) (lf 3244399) (lf 10000343173) (lf 10000343173)) (lf 8486322021408760414342) (lf 114912455598217) (lf 876643)) (node (node (lf 9731956871) (lf 116558702215196) (lf 9731956871) (lf 9731956871)) (lf 12819226767) (lf 14027448521) (lf 16577781975)) (node (node (lf 119307817394325) (lf 123157516910646) (lf 119307817394325) (lf 119307817394325)) (lf 1107989974220161190) (lf 136904298930391) (lf 3522833)) (node (lf 10805813393) (lf 1613893) (lf 17114587355) (lf 3342661))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (lf 101716168335497) (lf 1794243) (lf 1957999)) (node (node (lf 7674638256168252850312) (lf 13423108168) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879653521) (lf 6107603027) (lf 16846119099)) (node (node (lf 1270064576834265106) (lf 876611) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 12819341499) (lf 8265118743802991411352) (lf 3244321)) (node (lf 1466531) (lf 117111478853765) (lf 123709890961617) (lf 3244369))) (node (node (node (lf 110510650499207) (lf 116557896908816) (lf 110510650499207) (lf 110510650499207)) (lf 1925295) (lf 15906611405) (lf 16040960177)) (node (node (lf 29139004465157) (lf 98967321215016) (lf 29139004465157) (lf 29139004465157)) (lf 29140480991253) (lf 1531270608053633044) (lf 17114816703)) (node (node (lf 103914654638235) (lf 125358553464916) (lf 103914654638235) (lf 103914654638235)) (lf 4228341815) (lf 9224371956933029675162) (lf 3260715)) (node (lf 125906229469349) (lf 56630687883271) (lf 59930430971973) (lf 3440987)))) (node (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (lf 100617059377319) (lf 57729796874309) (lf 1108016365720846502)) (node (node (lf 9887797121271134814221) (lf 15302066276) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 3288719399) (lf 16040714383) (lf 2056371)) (node (node (lf 117108525670533) (lf 123157382692916) (lf 117108525670533) (lf 117108525670533)) (lf 1396149973036711958) (lf 135804653068487) (lf 3326211)) (node (node (lf 122056529363086) (lf 16644866148) (lf 122056529363086) (lf 122056529363086)) (lf 175926021586976) (lf 69825364418639) (lf 3277119))) (node (node (node (lf 13221601413) (lf 3359091) (lf 13221601413) (lf 13221601413)) (lf 22542605918217) (lf 936859236700815496) (lf 1925347)) (node (node (lf 113811198713999) (lf 126454307012636) (lf 113811198713999) (lf 113811198713999)) (lf 1450033) (lf 14027448465) (lf 16712130745)) (node (node (lf 101715631349897) (lf 15772074038) (lf 101715631349897) (lf 101715631349897)) (lf 101717107875993) (lf 136903762043033) (lf 3211543)) (node (lf 15100813457) (lf 55531042054213) (lf 17114587343) (lf 3408201))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (lf 792726454291169416) (lf 7315529805) (lf 13503584176538449985582)) (node (node (lf 5570207763) (lf 14362632278) (lf 5570207763) (lf 5570207763)) (lf 3959857203) (lf 6107586579) (lf 3113082)) (node (node (lf 102814874558611) (lf 17046683715) (lf 102814874558611) (lf 102814874558611)) (lf 12819325083) (lf 6376087579) (lf 3326245)) (node (lf 55528357437477) (lf 125907840311429) (lf 15101272225) (lf 3391829))) (node (node (node (lf 84122371432581) (lf 126453501706256) (lf 84122371432581) (lf 84122371432581)) (lf 3288703013) (lf 1695823) (lf 1941681)) (node (node (lf 10182836931262867980292) (lf 109962437656616) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1387137825643986964) (lf 119311307415701) (lf 140204578824383)) (node (node (lf 121508719763613) (lf 139652204838996) (lf 121508719763613) (lf 121508719763613)) (lf 8523341871) (lf 123709890928845) (lf 3244337)) (node (lf 125905692565637) (lf 127007486189767) (lf 13134550210374361710628) (lf 3342687)))) (node (node (node (node (lf 2483101701) (lf 3506535) (lf 2483101701) (lf 2483101701)) (lf 127005875314855) (lf 12101424440460528091144) (lf 9076870067985174806694)) (node (node (lf 95118293082253) (lf 2031768) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 53331750412305) (lf 1126035161941164210)) (node (node (lf 7822122132367603810436) (lf 15772057652) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101717107957927) (lf 1108004270019068102) (lf 3514795)) (node (node (lf 122058542629006) (lf 16644882534) (lf 122058542629006) (lf 122058542629006)) (lf 565315) (lf 15101321435) (lf 3440961))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940892388331929636) (lf 745549) (lf 7315693613)) (node (node (lf 927837190414786694) (lf 11275624488) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288702993) (lf 15101206733) (lf 1040507)) (node (node (lf 828750302635262088) (lf 14227767363) (lf 828750302635262088) (lf 828750302635262088)) (lf 136901614280873) (lf 136903762026697) (lf 3326231)) (node (lf 123705863905425) (lf 55531042021381) (lf 193520556818512) (lf 3162443))) (node (node (node (lf 40134925950983) (lf 10201726992) (lf 40134925950983) (lf 40134925950983)) (lf 483373) (lf 7315496973) (lf 17114718383)) (node (node (lf 14161191059) (lf 15436374118) (lf 14161191059) (lf 14161191059)) (lf 12282405043) (lf 14295916691) (lf 2089087)) (node (node (lf 14698373275) (lf 123158724870216) (lf 14698373275) (lf 14698373275)) (lf 9224227824150620029082) (lf 14832853203) (lf 3375401)) (node (lf 55528894341157) (lf 8412634141899923931268) (lf 106993846205060452603936802) (lf 3539285))) (node (node (node (lf 110511187370117) (lf 10470227996) (lf 110511187370117) (lf 110511187370117)) (lf 7315234829) (lf 6375989319) (lf 1007699)) (node (node (lf 99516071190675) (lf 125355600674856) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447589) (lf 972894631594852500) (lf 2089185)) (node (node (lf 8117288054694580748428) (lf 14362173526) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12819325111) (lf 1008927827197329612) (lf 3424565)) (node (lf 8412526037914533249156) (lf 127007083520135) (lf 129757741858980) (lf 3490145))))) (node (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (lf 30239321546759) (lf 7896134315035445444742) (lf 13208364209916567371846)) (node (node (lf 110512261243017) (lf 12215058486) (lf 110512261243017) (lf 110512261243017)) (lf 11611185293) (lf 14966989007) (lf 1666398938913718322)) (node (node (lf 86321931657349) (lf 139649252048936) (lf 86321931657349) (lf 86321931657349)) (lf 828761849185206420) (lf 1540282755446358086) (lf 3195139)) (node (node (lf 14966595727) (lf 126458870415456) (lf 14966595727) (lf 14966595727)) (lf 17114325175) (lf 1826911) (lf 3408183))) (node (node (node (lf 4630814725) (lf 3309933) (lf 4630814725) (lf 4630814725)) (lf 6715398561535624495238) (lf 119310502125765) (lf 1621353597059760168)) (node (node (lf 112711552966797) (lf 100066027552796) (lf 112711552966797) (lf 112711552966797)) (lf 12819226791) (lf 12396576851988690042896) (lf 17114783975)) (node (node (lf 1252030384766599174) (lf 109963377180726) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 1107989974287311026) (lf 136903762043093) (lf 3211529)) (node (node (lf 6509830161) (lf 17047576702) (lf 6509830161) (lf 6509830161)) (lf 1630403) (lf 17114603743) (lf 3178821))) (node (node (node (lf 4764917767) (lf 3391869) (lf 4764917767) (lf 4764917767)) (lf 101716168335525) (lf 1695939) (lf 15906480301)) (node (node (lf 7674566190327676371080) (lf 548899) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318390276241) (lf 15101206673) (lf 8255135803)) (node (node (lf 7969822190145161560200) (lf 15033983072) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4228341787) (lf 136904298930329) (lf 3440925)) (node (lf 811043) (lf 125907840344261) (lf 123710025212121) (lf 3342667))) (node (node (node (lf 9740205152082650513412) (lf 100065222246416) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1532077) (lf 14832738501) (lf 140203773255855)) (node (node (lf 29139004465171) (lf 2031779) (lf 29139004465171) (lf 29139004465171)) (lf 12550824083) (lf 1744981) (lf 1720444884026638398)) (node (node (lf 1279039888305635340) (lf 139651399532616) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 103916332482716) (lf 14967070875) (lf 3522857)) (node (lf 95119098552453) (lf 56630687899719) (lf 57731139264549) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (lf 56628540137479) (lf 1646665) (lf 127008828350631)) (node (node (lf 15944059559941) (lf 14228324436) (lf 15944059559941) (lf 15944059559941)) (lf 15906218125) (lf 13893165199) (lf 2023603)) (node (node (lf 117108257235077) (lf 109963242962996) (lf 117108257235077) (lf 117108257235077)) (lf 34638307680279) (lf 12617996332616565440534) (lf 3260675)) (node (node (lf 14966841499) (lf 139653010145376) (lf 14966841499) (lf 14966841499)) (lf 175926021586976) (lf 69825498701911) (lf 3522871))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (lf 8486322024707295297670) (lf 119310502109321) (lf 1007723)) (node (node (lf 96216999387271) (lf 117658213859356) (lf 96216999387271) (lf 96216999387271)) (lf 16040583343) (lf 114912858284177) (lf 16577781943)) (node (node (lf 101715094446217) (lf 125356540198966) (lf 101715094446217) (lf 101715094446217)) (lf 101717107974313) (lf 123709622509721) (lf 3178773)) (node (lf 15100813469) (lf 46734412161093) (lf 140202699579599) (lf 3227975))) (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (lf 101716168319113) (lf 1053962173398220994) (lf 69826438291535)) (node (node (lf 7674638256168252833928) (lf 14227767331) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 797232803100295312) (lf 5704933395) (lf 1144052309766652090)) (node (node (lf 10537361555) (lf 1597547) (lf 10537361555) (lf 10537361555)) (lf 12685107355) (lf 1794139) (lf 3178789)) (node (lf 1859747) (lf 125907571875973) (lf 15101305049) (lf 3342673))) (node (node (node (lf 92919001325703) (lf 117657408552976) (lf 92919001325703) (lf 92919001325703)) (lf 1532067) (lf 14832738445) (lf 1958097)) (node (node (lf 46731190509573) (lf 100066832859176) (lf 46731190509573) (lf 46731190509573)) (lf 169328347856932) (lf 1531270608053633044) (lf 17114783983)) (node (node (lf 121506572230805) (lf 126458065109076) (lf 121506572230805) (lf 121506572230805)) (lf 8523341883) (lf 123709890978005) (lf 3309867)) (node (lf 125905424130181) (lf 98531217785703672605851654) (lf 59930162274341) (lf 3211615)))) (node (node (node (node (lf 873787397950718084) (lf 3408231) (lf 873787397950718084) (lf 873787397950718084)) (lf 96218610196615) (lf 44535120437257) (lf 1071983720075411622)) (node (node (lf 86321394720901) (lf 15436284006) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 8781650092566125265038) (lf 1859795)) (node (node (lf 117110136348821) (lf 125356405981236) (lf 117110136348821) (lf 117110136348821)) (lf 1396146124410372118) (lf 9076798002144061571270) (lf 3350935)) (node (node (lf 122058542678170) (lf 139653278580836) (lf 122058542678170) (lf 122058542678170)) (lf 175926021586976) (lf 12913288357932669026382) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3391859) (lf 11074183301) (lf 11074183301)) (lf 26940786647049) (lf 972888033719779464) (lf 2056427)) (node (node (lf 11745222791) (lf 15771861020) (lf 11745222791) (lf 11745222791)) (lf 3288719401) (lf 123709085556937) (lf 16711884985)) (node (node (lf 119307817394313) (lf 16644489270) (lf 119307817394313) (lf 119307817394313)) (lf 136901614297257) (lf 123709622493385) (lf 3227927)) (node (lf 88521223381137) (lf 46734143692805) (lf 9371954918371161194702) (lf 3424585))) (node (node (node (lf 891803995215036551) (lf 3441023) (lf 891803995215036551) (lf 891803995215036551)) (lf 828755251310133384) (lf 5436448781) (lf 17114718439)) (node (node (lf 5570224147) (lf 15033172003) (lf 5570224147) (lf 5570224147)) (lf 3557187603) (lf 102157552558725185994768402) (lf 25502367852)) (node (node (lf 120407060603027) (lf 17047249022) (lf 120407060603027) (lf 120407060603027)) (lf 16845889723) (lf 8255135771) (lf 3211559)) (node (lf 29139809902597) (lf 125908377182341) (lf 8302034753247350751392) (lf 3424597))) (node (node (node (lf 92918464454789) (lf 15771762704) (lf 92918464454789) (lf 92918464454789)) (lf 3288702989) (lf 5436465223) (lf 1712305)) (node (node (lf 10182981046450943836164) (lf 116559507521576) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 169328347742228) (lf 121510330671253) (lf 9408965512754617893054)) (node (node (lf 121506572181645) (lf 123159664394326) (lf 121506572181645) (lf 121506572181645)) (lf 69823216705591) (lf 123709890928797) (lf 3309873)) (node (lf 125906229436549) (lf 113812943986823) (lf 13134568224772871192612) (lf 3375457)))) (node (node (node (node (lf 4630585349) (lf 3539303) (lf 4630585349) (lf 4630585349)) (lf 127004935774343) (lf 12101532526851584983048) (lf 57731273498697)) (node (node (lf 112710479126669) (lf 17046896766) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 53331750395977) (lf 17114800375)) (node (node (lf 7822230218758660702340) (lf 16644472884) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 105015777091751) (lf 1108007568621101254) (lf 3522821)) (node (node (lf 1318945) (lf 139653412798566) (lf 1318945) (lf 1318945)) (lf 581699) (lf 123710025162959) (lf 3473729))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (lf 10920940888539839889416) (lf 12175328519692063703106) (lf 7315497005)) (node (node (lf 26940249612297) (lf 12080021539) (lf 26940249612297) (lf 26940249612297)) (lf 3288670225) (lf 14027432081) (lf 1007707)) (node (node (lf 972865490711117960) (lf 14228676692) (lf 972865490711117960) (lf 972865490711117960)) (lf 136901614280857) (lf 119311307448473) (lf 3195163)) (node (lf 1335331) (lf 97926090784102505085681668) (lf 193520556818464) (lf 3195211))) (node (node (node (lf 40134925950981) (lf 85771570872336) (lf 40134925950981) (lf 40134925950981)) (lf 876591) (lf 12249124497688531337228) (lf 16040714415)) (node (node (lf 12013756563) (lf 1925155) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 14698602707) (lf 69826438225983)) (node (node (lf 981886983818403986) (lf 125357748158536) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916399665309) (lf 16846135515) (lf 3408169)) (node (lf 55528894275589) (lf 8412670172895966150788) (lf 15504023779) (lf 3359063))) (node (node (node (lf 110512261111941) (lf 1245219) (lf 110512261111941) (lf 110512261111941)) (lf 11879686309) (lf 7449731143) (lf 1007667)) (node (node (lf 117108257235091) (lf 126455112319016) (lf 117108257235091) (lf 117108257235091)) (lf 101716973625493) (lf 990909030104334484) (lf 2040033)) (node (node (lf 8117414157133615939732) (lf 15772336214) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200551866551) (lf 1008927827197329564) (lf 3473717)) (node (lf 8412526040113556504708) (lf 127008023109831) (lf 125909249589412) (lf 3514795))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x141a4d5c3e70a0d 0xa4d6c3eb0b1a 0xcaa4d7c123024a 0x1fea191c3230d1e) (w 0xd84185432b907e 0xc9a4d8c11303e2 0x1af437249b385ba 0x26de2658508936b)) (q (w 0x26e6142828702f5 0x26ee368867d09d1 0x5a4dec67d0dc9 0x202a4dfc07100fa) (w 0x214c3ef49c19092 0x1e124e2c7b31387 0x212442349c790a6 0x6024e5c7f91393))) (q (q (w 0x2f24e6c46b08ce 0x1a6430a42b18562 0x19fc18a49cf8d1e 0x1c7442b878d0dca) (w 0x27463f187e70e36 0x1bc43c82bf1209 0x167422749d380d2 0x1a1428449d58b4a)) (q (w 0xe4081801693af 0x13ea4ecc4f909f6 0xb941c549db8d26 0x132c27549dd85ce) (w 0x2786354851a93bf 0x278e07e810d002d 0x146428d86ad0811 0x279e429885093cb)))) (q (q (q (w 0x93c18249e9908a 0x4040bd49eb8612 0x1a3428f49ed829e 0x167c1f985198a32) (w 0x27c61e684fc93df 0xb8c0af49f38232 0x6cc0a249f585ca 0x27e62ed860693ef)) (q (w 0x27ee2a0854912b1 0x27ec4b2853f12e5 0x223429e888e93f7 0x25724fec9fb113a) (w 0x25924ffc5490a8e 0x27fe4ff898d0a8a 0x227444685431125 0x21243a2454393fe))) (q (q (w 0x280e08884fa9403 0x28163ef88530fa5 0x1d14503c8490f35 0x282642187be8e8b) (w 0x2144505c8530fed 0x1c8c41a8686941b 0xcec19f8904906b 0x284641f877c941f)) (q (w 0x284e40d88330fc9 0x10fc3a0882f0f85 0x28564e387788e83 0x17d250bc3870645) (w 0xe1c1934a198d02 0x21243ea4a1b8d56 0x1f7a50fc7f9143b 0x1ffc3fe4a0b9416))))) (q (q (q (q (w 0x170c511c7a11443 0x289e503877a944b 0xd262ab83490299 0x1f5a2abc3f90a39) (w 0x13bc3a38a29907e 0x168c28d474782d2 0x28b633e86e09457 0x2162517c1ed0bfd)) (q (w 0xf1427c4a318e3a 0x23b41a0891e9467 0xfec28f4a0f941e 0x146228fc6a90b66) (w 0xdcc3724a3587f6 0x28e64298798946f 0x49a51dc8531089 0x271c3cc4a3d8e6a))) (q (q (w 0x29060d58192947f 0x290e45281111159 0x4a2522c68f0609 0x6ac09e47358e6a) (w 0x243c2a4891e948f 0x292e1e285009493 0xc4a526c1ab0329 0x1a8c4c14a4f8f0a)) (q (w 0x4444764a518d3e 0x1a9435c4a5391ee 0x247c088897294ab 0x1cee389873a94af) (w 0x25d23a4c71d0e91 0x1f1252cc9210222 0x98421f876f0fe6 0x297606d801694b7)))) (q (q (q (w 0x297e319865d04e1 0xc12530c21b0651 0x29960828a6385c2 0x5a533c105002d) (w 0x1f5c2784a6987f6 0x1c5c3b84a6b8e36 0x1a8c35c477184c2 0x29be26c84fa94db)) (q (w 0x141a538c6ab064d 0x86c1914a73937a 0x29de34185f494eb 0x4fa53cc5b313c1) (w 0x20f439b4a7b8356 0x42408589108e6f 0x15ec2274a439486 0x118421c4a7d8ae6))) (q (q (w 0x1c5c39e4a7f886e 0x2a0613f82708e7b 0x5a541c8490ef5 0x24da4a9c8e712a6) (w 0x1e02542c3350682 0xbcc543c7db0ffe 0x15244c04a8989da 0x14d44ad4a8b8a66)) (q (w 0x1f62546ca8b12ca 0x13b4547c80f1066 0x1712549c5f51523 0xfec28e4a95943e) (w 0x2a6610a8322952f 0x214254dc37f04e1 0x1a142774a399472 0x13c254fc2f5153b)))))) (q (q (q (q (q (w 0x1ffc3ed4a95952a 0x29a61d38a689543 0x2a8e0e481cb04ad 0x4fa552c59b1469) (w 0x168c28c4aa78372 0x2aae42988149553 0x1b0c3724aad9012 0x1a3434d8328955f)) (q (w 0x2ab6556860a9563 0x982559c6ab0651 0x87c12c4ab58ede 0x156c233844e956f) (w 0x138c0ab856c9573 0x2af6164825a9577 0xca255fc9bd0a11 0x7344628ac18d62))) (q (q (w 0x28fc1c94ac38396 0x2846508884a958b 0x212a4ecca7d13b1 0x284436a4a7d907e) (w 0x299a564c2f7158f 0x1be44c14a678232 0x2b361c983731597 0x260c567c6bd0da9)) (q (w 0xbc1844ad18df2 0x140423183670876 0x13742278017078a 0x1a72569c69b09b6) (w 0x113c1708ad58abe 0x13ec1e683c5002e 0x299e5338ad309fa 0x15ec1e281150a01)))) (q (q (q (w 0x136c26e844f002e 0x15ec5254ad393b2 0x2b6626d844f15af 0xf1421d84630a01) (w 0x136c26e844f137e 0x2b6e3258678937f 0x13f41e283cb084a 0x5a4dfc3a7137e)) (q (w 0x26fc56ec10f01fe 0x20c09f49bf874e 0x2b8631c867895bf 0x2ae627e8ab909f5) (w 0x1bac3674add95ba 0x1bae136826b0aca 0x1a72571c5fd12d9 0x9b43758ab905f2))) (q (q (w 0x2b964e3884485f3 0x223c26c82f913c9 0x25d217cc30d0686 0x2b7428d4ae78df2) (w 0x2b941894ae989b2 0x2b9635e83730daa 0x2bae447833f1221 0x221a576c6f9113d)) (q (w 0x2422577c8850666 0x2bbe5778339067e 0x72c19c893515d1 0x19e4321889495e3) (w 0xbdc15a849903b2 0x1fe43be83990b82 0x212c38c871b0f36 0x1b54072844f108e))))) (q (q (q (q (w 0x161c55c85650d76 0x21f44f2869d034a 0x226c44389d9063a 0x2bbc0e584d915e2) (w 0x223c19c892893cb 0x2bce1b9831295e3 0xdcc57acac50625 0x6941698aed15ef)) (q (w 0xcf443e8887110a 0x226c44189d9043a 0x1ae426c82010396 0x281c4234af98d42) (w 0x51a57dc393140f 0x20fc3ce4afd820e 0x159c2db4aff8ec2 0x66c0c9848b1603))) (q (q (w 0x72c1fa89be9607 0x17fa4dfc61100aa 0x76444a8b058796 0x1b3434e4b0783a2) (w 0x13f40728ac89613 0x2c3625c843a9617 0x45c56c4b0f878a 0x98c1358a6713b2)) (q (w 0x2b1c1774a67844e 0xc34118834295b3 0x220c1268b0e9623 0x2bda588c53d1622) (w 0x1af45764b13834a 0x2c5e5838ad9162b 0x163c58cc6f7113d 0x1f7c28385871637)))) (q (q (q (w 0x19fc36a88450e46 0xcdc18f8883162e 0x1ae44428b11110e 0xccc5334b1d8a7a) (w 0x14f435c81cb067a 0x2c2c3498b1c94cf 0xf1458b867f0d0a 0x221c19b8883160e)) (q (w 0x221429e86b91622 0x1a141784b0787c2 0x1f7c3be85071617 0x211442587230e36) (w 0x227c072858f0daa 0x1aec2af86c909f6 0xdac57a4b1189b6 0x694572889f0dee))) (q (q (w 0xb4429e889b1572 0x2c6255cc4db0d3a 0x13e40d2855b15ee 0x5c17483cd06a6) (w 0xc744438ab901b6 0x136c588869d05a2 0x299c4428b07089e 0x224435c8ad310fa)) (q (w 0xe9c1fc83f50a7a 0x8040e586a107c2 0x226c307861100aa 0x13ec01c8a5c94cf) (w 0x16e434e858109f2 0x2c6a52ec1610396 0x1f7c189850706d6 0x2c5436a47858f0a))))))) (q (q (q (q (q (q (w 0x1e163c28723108a 0x1f7c39187f70b7d 0x2b4e2c78ab98a0e 0xc7c37b81a5113e) (w 0x221c169878495eb 0xe9c52e84c915ea 0x1ae402a820107c2 0x221c18f819c8f0b)) (q (w 0x3643be82f105a6 0x39442580170e36 0x13e427d86d50072 0x1e1434986bb0b02) (w 0x101c224848f0916 0x72c2dc83a70a06 0x1e160b086b900aa 0x297626c85650a35))) (q (q (w 0x1a7457ac31d0685 0x2be4227823114ba 0x1e1444883ff09b2 0x183c3088055074e) (w 0x1a8435c8a671136 0x1bac1134785910a 0xc344f24a5d8396 0x8c422086b914ba)) (q (w 0x8c457a869d0a36 0x11042038af909b2 0x184402a83a70f0a 0x1a8435c8a670c1e) (w 0x27960cf819a8f0b 0x29761698ae515d9 0x2bd64428201110e 0x1be4367835b0339)))) (q (q (q (w 0x123c2458af5063e 0xe9c34989d90892 0x1ae444d80550396 0x2bd63c2887d0d42) (w 0x194c21f8a091055 0x2c1e42286d495f3 0x141c588c7df0e46 0x2c5e2c786bd162b)) (q (w 0x122c37b8b19913e 0x132426c8891080e 0xd0c18f831d0d3a 0xc7602a83e1074e) (w 0xe9c20384d913b1 0xc724ecc0550396 0x1ae430786110462 0xc765338af50d42))) (q (q (w 0x1c7442b87e714e5 0xc4c3c4878d0e36 0x2bb4539c3730b1e 0x220c10e888705a6) (w 0x27641ff8891063a 0xf84442878510fa 0xc76533889b0402 0x215c3c2c83f0fc5)) (q (w 0x28dc57ac50713b3 0x163c539867f0d0a 0x22441ff82f894e7 0x89c37c889f14e6) (w 0xbac19e833315de 0xf841d386b9063a 0x15410081cb0d42 0xbe653384e70c1e))))) (q (q (q (q (w 0x1fec18ec83f0f6d 0x170c58ec4211637 0x2c860d38061163f 0x1e2642b883f0f11) (w 0x1c2a591c6e50626 0xc3b58b25907a 0x2ca62fd8894964f 0x1d82595c6cf0d39)) (q (w 0x67c5814b2d907e 0x1fec4da85c306d6 0x1edc391871b10a2 0x16e41f0841b0f66) (w 0x2cbe448858f0dba 0x16fc0a4819f0331 0x1efc21f84d10ab2 0xdd4329882b0e12))) (q (q (w 0x215c4da86e106d6 0x222444c87ed0ff6 0x1f023f6c6bd0b1e 0x2c9621f8003164a) (w 0x17402f84d101ae 0x1f8c20f85070a1a 0x127c3f6871b0f6e 0x226443f83e1165e)) (q (w 0x2cbe448858f1112 0x26d437083750ca5 0x6b44fa4b318d7a 0x2cce193819b033a) (w 0x2ccc190837d1655 0x21fc44d89af110e 0x18e436949af9112 0x26bc013823e9657)))) (q (q (q (w 0x10fc3e0870d0e16 0x141c28684c909a2 0x217438d87610fc6 0x127c25284170fda) (w 0x1b7444488990402 0xc743f640278b1e 0xece00f83b30842 0x116439188450da1)) (q (w 0x1f04598843f10a2 0x1c2c384870d1056 0x132426889af0e0e 0x1af436e88891132) (w 0x1c8c3fb85bc882f 0x2172599c58f0fbe 0x141c590850d082e 0x2cbc01383b31666))) (q (q (w 0x9e448858f07c2 0x1fec38d87610475 0xece15f81a70b86 0xb84054816b01c5) (w 0x7e406680c9020a 0x105c00c80170116 0x74426483b310ba 0x141c28686450cea)) (q (w 0x106459985fb0bfe 0x72c1f083a7075a 0x22542c780550402 0x5ae44688830c4a) (w 0xece2c787fb0b79 0xc38387091479 0x105c06b8506882f 0x143402e805f14e6)))))) (q (q (q (q (q (w 0x1c6c3db87e3083a 0x8041f0816b0766 0x163c446888910fe 0xd5c36740d79106) (w 0x5ae172869d064e 0x5ac1d9ca73110d 0x1c2c4d78019002e 0x134421f87c10e1a)) (q (w 0x1f8c283850d0992 0x12943f6885d0e36 0x220c01380d7093e 0x226c10081cb07c2) (w 0x110444688891132 0x121424784750892 0x1541d384070916 0x9e448858f0dba))) (q (q (w 0x1a74071835b0d9d 0x8741d940d785c2 0x1adc1008605004e 0x299c17c85271122) (w 0x9e35083e10c1e 0x1c640b5c8470da9 0xece4e586d485f3 0xb4c17744178b8a)) (q (w 0x1ede41e87c08833 0x2bb23f6c2dd060d 0x163c2834027804e 0xed431c8b28935f) (w 0x211427486d1075a 0x141c3ef87230fa6 0x299e265858f0d7a 0x2c863ea88490f69)))) (q (q (q (w 0xf844478a6715d9 0xc4a533c0270c1e 0x7642fa4b2985a6 0x6541aa838a965f) (w 0x1c5c38a4b338336 0x1c5e17080e28e2b 0xeb41da8a2f1129 0x17f433a825a945f)) (q (w 0x221259ac33d03da 0x69c54a4b3794ba 0x12fc072885d1673 0x9c4366844f01ae) (w 0x72c12281e50cf2 0x916170869d1136 0xb7c34e83510605 0x2cee12d82c904e2))) (q (q (w 0x35c42580e514d5 0x1a7431c86cd0da2 0x5c13882e1048a 0x144459d81eb03ca) (w 0x221435e833d0d72 0xe9c37c8a5d113e 0x226c02a82010396 0x1b5206bc887111e)) (q (w 0x211c122c4e90cfa 0x1ed4288c7190faa 0xf8406b8059083a 0x28bc59b40d7911e) (w 0x221c447820101ae 0x13a434085f081af 0x202e38c87d51016 0x20ac32982990729))))) (q (q (q (q (w 0x16ec21f87bf0e12 0x1e6c4da86e30b16 0x211c391871910a2 0x1af431c86d1108a) (w 0xb3444f867906e6 0x126c252885d0df2 0x221c06b8499093e 0x1a84302821d0432)) (q (w 0x222444c860f0c22 0x35e013889107fe 0xc141be828504e1 0x28be16e89b3060e) (w 0xdbc1ba82bb04c1 0x2cc42dd83930732 0x1c24389882b0ede 0x133421f87bf0f8a))) (q (q (w 0x226443f860509d2 0x1e6c37c889f1112 0xb8c34e471390aa 0x9c426f86cd0edf) (w 0x17ec3218645089e 0x226c1d683b5112a 0x127c24d871294bb 0x1c6c3eb88470e32)) (q (w 0x227c35e86d51096 0x2bbc51747138df2 0x106c11c82ef110a 0x1a140728713083a) (w 0x1f5c52e84e909e2 0x1c6438d87b50efa 0xc3436a88471096 0x1a841f083a7044e)))) (q (q (q (w 0x226c30780550396 0x9c447889107fe 0x1af453380d71106 0x171206bc6f9113e) (w 0x5aa11cc7f913ca 0x162c57c416b8d7a 0x26d4371849f0936 0x5ac38c88550472)) (q (w 0xa9c111888706e6 0x1af406b82930552 0x226430286f9113e 0x28842de40d79112) (w 0x270c422423990b2 0x27963ff87e68e27 0x4045314a5d8f1a 0x299e0ec823c94c7))) (q (q (w 0x9c2535c5690d39 0x1be458c4b3785c6 0x22341fc88910996 0x9c44783e101ae) (w 0x1af42658b1481af 0x13ac069814a962b 0x1f5c21f84cd0ab2 0x1c2438d873f0f7e)) (q (w 0x2cc436a882b1096 0x16f42df849b034a 0xecc4da836f0d7a 0x226c2d5844f08a2) (w 0x1af42c388891132 0x2c1c39187eb10a2 0x2c5444883f9111a 0xe9c37c889f0d7a)))))))) (q (q (q (q (q (q (q (w 0x9c447860507c2 0x9e06b848b0b0e 0x2c8a069c3731651 0x3c427540d786e6) (w 0x15664e585c48297 0x1c260ec86250be9 0x16fc39fca230725 0x214634284e88fd7)) (q (w 0x141a58cc6430bf5 0x2bec36a4b318996 0x2cf651383929677 0xecc2df4b3f85e2) (w 0xa8412582269683 0x2d0e36582708497 0xc5a503ca070da5 0x1ffc3dd4b4594ba))) (q (q (w 0x10843b2c7650f77 0x7645714b478482 0x146a571c2ef03a2 0xed42744b498b56) (w 0x2d36514884a9697 0x18e41d686d109e2 0x13aa5a7c5fd0bfe 0x1f6c5a8c6d50cfa)) (q (w 0x1e0438d871d1096 0x1c2c001471d8efa 0x1c8c527470b8e1a 0x1c6c3eb84ea8e1b) (w 0xbc442586850e47 0x26ba3bec71d0daa 0x293e26584eb140a 0x2c225a9c151032d)))) (q (q (q (w 0x212c36a4b5589be 0x13a45abc7d70e36 0x243c1da891696b3 0x2d763b8883096b7) (w 0x1714368849915c1 0x1b42570c7f7108a 0xbe43cd4b5f88b2 0xe5a5b1c39716c3)) (q (w 0x1e645708b65856a 0x2d8e35e8b6295c3 0x72c1118b37064d 0x2da607284f096cf) (w 0x1d825b5c2dd0605 0xd5c34e432b8656 0x72c1388b6705c6 0x1c843b347618446))) (q (q (w 0x1e3e390878e8ecf 0x2db62e28b1b0839 0x9c25b7c2e1002d 0x1c843c14b718432) (w 0x1e0e59382608e43 0xf6a593c1f316d5 0x17f42ff803108d2 0x1fb25b9c1ed166a)) (q (w 0x2c6c2e24b758666 0x2de638e82f096ef 0x1be44904b7b8cfe 0x1dae3b5826096fb) (w 0x13aa5bfc6830625 0x1f0421f4b81969a 0xd841af82708f83 0xc140f58b6e9707))))) (q (q (q (q (w 0x1be44d34b6f8616 0x2e1e0a9856c970b 0x1ed25c4c6c90b5a 0xdc1824b8b9382) (w 0x2e3e017808a971b 0x1ee25c8c2850609 0x37c17447b99066 0x2e4e1998b6a81bf)) (q (w 0x1b925cac3331365 0x1c0c0014b978cfe 0x53c0cb47038e0a 0x1d8e41987628e0b) (w 0x2c525a2cb450a15 0xe1c37b4b158b1e 0x2e6e5398b7c9733 0x2d0a5cec67f0da9))) (q (q (w 0x16b437b4b438c6e 0x271c5704b9f8d92 0x2b864c1837315e6 0x1c643ea884716a1) (w 0x2b464238ad09743 0x2b36566879b0e32 0x92a5d1c153089d 0xdbc5ae424b8396)) (q (w 0x1b84372829f0ca6 0x2e9629e86b896bb 0x1f8c38d8857146d 0x1c6e4d786bd0b1e) (w 0x17fa3f1c6f9120d 0x7dc56d4ba787ae 0xc1418582e1002e 0x1af41b98b3a95b7)))) (q (q (q (w 0x764312823e9753 0x2b165628b289757 0x32a5d6c14f02fd 0x2e741784baf813a) (w 0x1c643bd88471763 0x1dee37c89388e33 0x211e2868a0b0b85 0x14025d9c2cb0195)) (q (w 0x1bb43674bb587ae 0x18dc3b0832704ce 0x192a3b0c6950d26 0x1be433c86cf04ce) (w 0x163c4834bb78c6e 0xb9434e4bb991f2 0x1af45a04bbb89ba 0x38a5dfc58f177b))) (q (q (w 0x2f0e0818bc1829e 0x244c37c8bbf1241 0x2f1e1c086f6978b 0x1b5a5e4cba916f9) (w 0x1e045d846d78d7a 0x288c2e24bb1909a 0x13925e6c3971797 0x214c3d94bcf81c2)) (q (w 0x2f4e29a86b897a3 0x1a725eac075018d 0x150435c4bd789ca 0x2f6e2a486b897b3) (w 0x3325eec2d301ad 0x54c0bf4bdf8102 0x2c4e1698b1297c3 0x2f8e0af80e10d39)))))) (q (q (q (q (q (w 0x5025f2c0e50281 0x3c45bc4be78356 0x2fa6078877c96f3 0x2f5a59ecb3d05dd) (w 0x2934581814f0642 0x22ba5ebc3a70356 0x123c3b08bd717d2 0x14d42a484070892)) (q (w 0xe9c35083390d72 0x9c2dc860f00aa 0x2f3c34e4beb89ce 0x6541aa80df0d9e) (w 0x2b825e7c3a71606 0x11242478bcf033e 0x24ac4bf840705a6 0x72c10085350a92))) (q (q (w 0xbac2dc8055074e 0xb4c5704bed89ce 0x13840af4ae19256 0x6ac570851b09be) (w 0xa9c0cd819d033e 0xd04113826b0552 0x72c1008bed0d72 0x163c5f58ae180aa)) (q (w 0x184430786a10b0e 0x229a5f6c6bd004e 0x37c5bc8a4117ba 0x144c375869d05a2) (w 0x9ac15482a715c2 0x14d435c8341044e 0xbac02a81cb0402 0x2f744954ae18d7a)))) (q (q (q (w 0x2b8635e820115c2 0x122c29a8549080d 0x2b8419c8beb0d72 0xf843508bed162a) (w 0x18443078055074e 0x2d02570c6bd004e 0x2f5c4568beb834a 0x1124245848f0ec2)) (q (w 0x1ae429a8549080e 0xe9c350833917b2 0x9c2dc860f00aa 0x6ac58988ac97db) (w 0x101c224848f179e 0x25c449485350a92 0x72c1008bd90d72 0xbac2dc8055074e))) (q (q (w 0x2f8e3678be29627 0x6ac5f1856b14d5 0x66c535c0df0ad7 0x9b415482a7033a) (w 0x2c4c1a0822704d6 0x2c4e17580550396 0x14d45748bdd1251 0x25a25eec1cb0402)) (q (w 0x152456e892914e6 0x2f742db84070ac6 0xe9c1f081cb0402 0x2b7624585b900aa) (w 0x89c5eec34117b1 0x2c4c56e826d12e2 0x15435081cb17da 0x2b8435e80270c1e))))) (q (q (q (q (w 0x2c4e26c851a95bb 0x2f8e4b8897f0a82 0x2ba61d383ff15d1 0x2ba45818a6b0339) (w 0x89c13582a9054e 0x15045ec83390682 0x183c02a86a10396 0x2bda535c0270b72)) (q (w 0xaa4153819b033e 0xd04578822705a6 0x25a429a86b90672 0x161c2c78be314d6) (w 0x72c1008ae115ba 0xbac01380550d42 0xd6c1ac869c94d7 0x2b761a08bda86b7))) (q (q (w 0x1ffc25287fd0b89 0xe644df87a112ce 0x21ec5bc82bf12ea 0x269c0d581b11176) (w 0x144c375869c8ffb 0x9ac0c9819b01be 0x183c0e58b030a27 0xa9c15482eb0b72)) (q (w 0x26fc0cf87fc937f 0x89c48382d304c6 0xd0412586b71272 0x15435081cb0672) (w 0x2f3a3feca6b004e 0x72c5bc88bb0356 0xb4c4ba89a705d6 0x2ec24dfc5b91272)))) (q (q (q (w 0x52c07887db0ffe 0x183c3b08bd71176 0x25d44c184cb0b72 0x1124245848f137e) (w 0x1ae429a8549080e 0x1a8453587fd17b2 0x9c3078055074e 0x10fc50487ee8ec3)) (q (w 0x25c5ea47db8b32 0x26fe1a783628ffb 0x2f1a504c17d0502 0xaa405e4a6b8d96) (w 0x2ba6043814695c3 0x652578c5490682 0xafc1cc4bc7829e 0xc6c52e850a979f))) (q (q (w 0x1d8637c87608637 0x144a52ec33f0d71 0xb442c3819d0ad6 0x1e1c42a8af30dca) (w 0xaa4153816b1092 0xd041b9822704d6 0x72c100833915de 0x248435e891d00aa)) (q (w 0x1be429a8a5d0d72 0x1d84013860f0d42 0xcfc5cd891282d7 0x9c1f0820115de) (w 0x2df2289c16b0ec2 0x24441f0856b962a 0x9c2898bd91737 0x1d840b589130d42))))))) (q (q (q (q (q (q (w 0x2f5614283668ec3 0x88c4948a7315cd 0x2efc5734bd78402 0x2f5c5c188ad034a) (w 0x101c22583e10396 0x5ac4b48055074e 0x29742a4851317b2 0x2f5e01386a10ec2)) (q (w 0x89c0f882a115b5 0xc1417082dd002e 0x7c60e58b6f0616 0x132c4c18ae51255) (w 0xeb441f87d709d2 0x192c36d85ff1096 0xbec37b86790c72 0x2eda3ebc2d10d2a))) (q (q (w 0x5c272869d03ee 0x2b6e4f1830717b2 0x1b3c34e80e10339 0x88c3eb8adb0df2) (w 0x98c13582a1054e 0x123c224860f0402 0x122c24281f117ae 0x1524203844b0882)) (q (w 0x72c4f1816b14ba 0x18442898761004e 0x1f5e35083a700aa 0x89a56dc2cd17bd) (w 0x21bc0d88adb145e 0x6943fc85c5094a 0x2a3456888af1092 0x2d9a568ca5d0396)))) (q (q (q (w 0x2dd41428271069a 0x21ea56dc6a10396 0x12945998b6f8362 0x1f5442487f90b8a) (w 0x6944cb83b509d2 0x132c58a89671176 0x29742a486f915a2 0x2e0c56d822716e6)) (q (w 0x123c0f88bd70fae 0x112c220848b090a 0x278c52e8549080e 0x5ac2898bd90ec2) (w 0xe9c1f086a10396 0x9c308860f00aa 0xd941338368804f 0x65c2478ba282d7))) (q (q (w 0x7c61d389d50336 0x17f21b2c5fd132d 0x112e2ff836988d2 0x107a289c54714b9) (w 0xeb4280460f8eca 0x1d9624285d68ec3 0x9c3eac6ff131d 0x27565a684e88faf)) (q (w 0x2b461da89e38db6 0x202256dc4d909f9 0x6ac5784b7390a6 0x1f5e37c87d69747) (w 0x277a5dbc339064d 0x1ae25ebc0f116ae 0x1a043034bdf8a4e 0x2c40664be38a16))))) (q (q (q (q (w 0x2fbe41f885697db 0x1862518ca311369 0x108a5f8c6a10bbe 0x29f44064b219642) (w 0x2e4a5f9c6d314fb 0x14725c6c2dd171a 0x20522e5c5210b96 0x2e0436a4a3b9476)) (q (w 0x142a5fac6bd1703 0x28ec3034bf79426 0x2fe602a83289477 0x296a5c5cb8b083d) (w 0x182a5fdc64f0ca2 0x130421d4bfd8d02 0x27164e2841e97ff 0x512600c5df0c29))) (q (q (w 0x28142854c03809a 0x301626583e713be 0x1a0c3ff881d0c15 0x3c454f47ff8fce) (w 0x142c3ff831a953f 0x1ffe5a686d88637 0x17ca406c83f1019 0x18f40ea86d914fa)) (q (w 0x2a3e54785f0980f 0x206a5f7cbef1031 0xf8430e481b9066 0x302e1b589b49813) (w 0x2a7a2fccbf30bf1 0x203a54fc7d90efe 0xb40a0480f9066 0x1a8435c4c0d828a)))) (q (q (q (w 0xc141a68bd4981f 0x88c1924bd5860e 0x304e5fe850a9823 0x2c4a60ac15106b9) (w 0x2dcc3ef4c178a46 0xf9c1da850b0bea 0xa8c54047df8bb6 0x2dce07284ea9503)) (q (w 0x13f260cc04f0c31 0x1a641814c1b8222 0x307e34c8306983b 0x2a2610c4d91835) (w 0x1c540014c2388e2 0x309635386148e2b 0x108a613c59b0a31 0x8941944c2980c2))) (q (q (w 0x30b61f3831a9857 0x332617c0b10335 0xe1454d4c31815a 0x2a6e1358366870b) (w 0xca2619c1f7060d 0x30d616e89b3054e 0x26ca61bc5db0c11 0xff421c4c398d5e)) (q (w 0x2e465c883069877 0xc8a61ec5a113c1 0x26a261fc20106d6 0xd4434e4c418dfa) (w 0x1e8e3d287a29887 0xaa40cd4c45872a 0x26ca623c3830646 0x131c0674c49870a)))))) (q (q (q (q (q (w 0x313601981829897 0x313e1f385db0c15 0x21e2517cc35145d 0x1aac6244c51857e) (w 0x314e1f3841e9893 0x10e23f3ca310fcd 0x1440624a318982 0x37434e4c55809a)) (q (w 0x20545e8841e98af 0x2f4662783b5102b 0x316600680050239 0x17ea40cc83f1031) (w 0x184a62dc643078e 0xc427e4c5d8bbe 0x318635e86e298bf 0x1ea2631c3fd1461))) (q (q (w 0x1ede1e0843f0f6e 0x7ea632c2dd1435 0xac2633c033050e 0x14457042b1892a) (w 0x319e0e48c6695c3 0x8a2116c1cb0459 0x73417442298396 0x18de31b86ce85d3)) (q (w 0x1032334c6330cd1 0xe9c202440d874e 0x10261d38408880b 0x101a2f0c3ab0bc1) (w 0xe941ec4407874e 0x13961d484e487b3 0xf6a1efc3a507bd 0xe941ee43db874a)))) (q (q (q (w 0x1b3e29589ee87bb 0x8ba113c1cb044d 0x72c115422f8396 0x102e1d3840a8457) (w 0x7ea325c6310c95 0x7240fc41fb8392 0x7f60e481fc83f3 0x2e520ffc1c903fd)) (q (w 0xd6406f49ef8d4a 0xd663518bde81bf 0x30825cac33118c9 0x7245404bdf8a52) (w 0x190631486409503 0x842109c1c30425 0xe8426b42118386 0xf0e1ce83c289af))) (q (q (w 0xfc21e0c39d0781 0xe7c1f743f1873e 0x7860e081e087df 0xefa32ac62b0ca9) (w 0x18ac32943bf873a 0x177631685dc8ca7 0x2e320f1c1c103c5 0x1a945db4b8d8666)) (q (w 0x1ff60db87fc976f 0x2952610c61f189d 0x14c45364a55866e 0x2d9e3578b66989f) (w 0x2fea0f8c1af03e1 0x1c440014bfb8c56 0x1c1e38380028e23 0xa2001c70f0005))))) (q (q (q (q (w 0x1da413040298e3e 0x9863b682608e1f 0xd2a38fc7910695 0x1ef421f434b8f26) (w 0x1db63df843e8ed3 0x10fa3c8c7c3087d 0x1f1c21f47938f8a 0x117e3e4845e887f)) (q (w 0x177226bc7d109ad 0x201c2ee47bd900a 0x177640185dc8f7f 0x1a1a3e1c8370d0d) (w 0x20ec34347c59072 0x1c7e429871e8d0f 0x1f0a22fc84908bd 0x20cc39547c39092))) (q (q (w 0x1f1641f87c48e57 0x1cb23a5c7a50e95 0x1e94014472d8f4a 0xd2e3d2834a8053) (w 0x1da2387c8410e1d 0x210c38347699082 0x1db6421876c8e0f 0x1cc22eec8430bb9)) (q (w 0x20f43a84731907a 0x1d6641e87588ea3 0x1eba3d2c83d0f51 0x20f43de47a9907a) (w 0xe41780028f5f 0x1e42130c82f04c1 0x1fcc3944791905e 0x1cce3f987328e53)))) (q (q (q (w 0x1eaa3a1c7f30e85 0x1fcc3f847ab8fe6 0x1c463f987108f7b 0x1d523c9c7f30f25) (w 0x111c00b47558f2e 0xea61d48016888f 0x5a1d2c3a5002d 0xe6c00b4797929e)) (q (w 0xe9e1d380168737 0x5a1d5c3ab002d 0x113400b44438886 0x1f1e4798016889b) (w 0x5a3e4c949002d 0x24fc00b47d19276 0x1fce4ab80168fe3 0x5a401c943002d))) (q (q (w 0x252c00b4805924a 0x20be4458016900f 0x5a419c947002d 0x21a400b4837921a) (w 0x5e45480169073 0x113a00ac015089d 0x2c227483b9196 0x46008844e8017)) (q (w 0x1782227c8e31075 0x73406f45e1839e 0x1e5e470879681bf 0xeaa1cdc8c90735) (w 0x71c3df43ab839e 0x17760e385dc8f7f 0x1f1a3d7c1c70f5d 0x236c3e447c7917a))))))))) (q (q (q (q (q (q (q (q (w 0x1f4646687d08f93 0x1fca3f8c8d10fe1 0x235440147f391d6 0x201646288049007) (w 0x20ba403c8dd100d 0x2364419482f9102 0x20de46088369067 0x5a41cc8611071)) (q (w 0x2d9c19140179142 0x1f7e30f87de9077 0x20f60ec8a7705dd 0x1e0a41fc07118c5) (w 0x75c420c2d705aa 0x10ea421c2f705e2 0x214e26088498796 0xc1c5c8802f03f5))) (q (q (w 0x2a0c4e0883c90c3 0x4400a8952907b 0x10ea434c9a30016 0x1862445c4c1079e) (w 0x22a610e88a18d5e 0x232e42d878f0629 0x17f416f864506cd 0x307c185830711c3)) (q (w 0xd9c18248e383da 0x1b2e34a86cb1722 0x296a479c38514e1 0x17d4314827908b2) (w 0xf9c48c490d8be6 0xfa43854925921e 0x24ee284850d09a6 0xec404984a108bd)))) (q (q (q (w 0xed44b3445f8c76 0x7ac183493f932e 0x2ac410d83a89287 0x280c26e83a4928f) (w 0x23c3a349498a02 0xdfc5404747877a 0x273c12c8257064a 0xc9610e86ab0cae)) (q (w 0x18521bfc9d1136d 0x177c32b894b843a 0xab4062494f8d56 0x1e9c1df49578546) (w 0x133c2668b248f4f 0x29de5bb842294e3 0x2a0c50e8a9d05e1 0x1df65bd877c953b))) (q (q (w 0x816102820b0f05 0x30da557c58b155d 0xb7c60a4b258412 0x2dde27080e296cf) (w 0x2dee080814f05c2 0x2abc631ca0d0b7d 0xb6c18a4c658b16 0x31ae2d4886898d3)) (q (w 0xe62636c27f03f5 0x8243054c6f8f46 0x31ce08b84fa98e3 0x31d62d885ab10d1) (w 0x1fca63bc207062d 0x31e64d3800b0022 0x31ee04b8079019d 0x31263ec06d1861))))) (q (q (q (q (w 0xf7263fc0ad013a 0x60c27f846b006a 0x18bc3684c81822e 0x32162d885189907) (w 0x1bda643c6c10da9 0x31f44a94c898d52 0x15ec4344c7b98f6 0xa5c14c86e298fb)) (q (w 0x1dce38787729917 0x129c3b4c7690f95 0x1364292851a8f97 0x18b631685f2991b) (w 0xc4a647c6830c15 0x18a46414c91852e 0x18ec1dd880a9907 0x325632b86789927))) (q (q (w 0x30da64bc0470c15 0x181a64cc299052a 0x11464b4c9b8906 0x32763858774992f) (w 0x17c264fc36b0625 0x1ac41964ca18bb6 0x18bc31586e09947 0xdbc36286e4994b)) (q (w 0x32a62ed8c96994f 0x1b82655c4c50869 0x11ee2c885c308f6 0x1b4a316c6290c59) (w 0xdbc1c94cad8c7a 0x32c601d83a4995f 0x8fa659c5db1069 0x443e44cb58046)))) (q (q (q (w 0x1b6a65bc00b002a 0x195c37b4cb984f2 0x136429285569977 0x32c60e48cb0997b) (w 0x194a65fc7cd094d 0x1644372482d905a 0x330e36286e29983 0x331627e84670b01)) (q (w 0x331e05984b50195 0x26ea664c015074d 0x1902665c45308aa 0x194a666c793104e) (w 0xaec55a4ccf9062 0x88c30a4cd1856e 0x2c6c2114cd38cb6 0x279c3724b1b8b86))) (q (q (w 0x6b463d4cd58f32 0x1714637880098f7 0xdee3ca837a98df 0x1e561cb8aff0481) (w 0x2b3a66bc84f159d 0x336e3cd8cd99392 0x1bda66ecc63146d 0x1b743804cdf8d22)) (q (w 0x338e3588a9699c3 0xfec26c86a90a39 0x2c7658e85c499cb 0x8fa66accd50725) (w 0x296a673c32d0402 0x13342744ce9994e 0x33b663a851899d7 0x1884592847f0c15)))))) (q (q (q (q (q (w 0x332677c2090bb6 0x205c30540b5816a 0x33ce1b589bc99e3 0x21a267ac3f90871) (w 0xf7267bc4ad0972 0x33e627d84fd08ce 0x31a67dc007020a 0x2cc25a8581035a)) (q (w 0x2bec5674cfd8892 0x33fe63189b495f7 0x186a680c6f912cd 0x18f42fc4d038cb6) (w 0x4465841d583aa 0x119c00583dc8bf3 0x207a682c4fb09fa 0x34261898d078f1e))) (q (q (w 0x1e4a503ca070725 0x1b92685c5910b16 0x162c3e04c6398c6 0x1be44aa4d0d8b22) (w 0x3446386875c9a1f 0x31e21c7caff071d 0x265a57fc9a7002a 0x149c27d4c798df2)) (q (w 0x288c2df4d1389b2 0x345e24686f69a2b 0x5a08ec1730239 0x33220b9c1170232) (w 0xc52664c3f307f6 0x27ca68cc799138e 0xf2421d4d1b89b2 0x145a68fc4bb1a3b)))) (q (q (q (w 0x3322690c3f30b62 0x323428e8567078a 0xb8408280e309fa 0x10da2b3cd1b09b2) (w 0x1472691ca7f07be 0x4140b94d2589b2 0xe9c2b9844e82e7 0x22dc2b34d27802e)) (q (w 0x349a2b3c01316f6 0x5cc27e8d13078a 0x13646908d1b1a4a 0x5ce35185310ace) (w 0x186430982ab044d 0x22de03c8d1e8acf 0x347e03684c50871 0x1782693ca1f09e1))) (q (q (w 0xc421845e18c6a 0xf7c2184d298872 0xcae19582409a57 0x1e52696c10509f9) (w 0x287c2754d2f8412 0xea2699c5bf1a63 0x1af43704d3589c2 0x136454b81729a6f)) (q (w 0x32a0b9c5310d46 0x304254bc2c50162 0x2e0c1824c118706 0x2b40624d39822e) (w 0x34f61f084389a77 0x126c20d847d0b85 0x35060f085f49a7f 0x326a6a1cc99072d))))) (q (q (q (q (w 0x18ec2f84c9b87ca 0xb0c13843b18762 0x351633c8a6b0592 0x35126a3c3f10835) (w 0x1eac4134d458cae 0x26ea413c6410782 0x272450e863b0776 0x1dce3b982c09377)) (q (w 0x35261b8820d0625 0x19526a5c20f062d 0xac0654d4d9056 0x80412c4d4f819a) (w 0x354e2d485169aa3 0x184a6aac27b03c1 0x1f5c30a4d578cae 0x1a7c36e86130faf))) (q (q (w 0x1bb41ab86369ab3 0x1614222857e9ab7 0x33401580a88aff 0x6942df402b8196) (w 0x65415680bc8b0b 0x4340a34d5d832e 0x1abc6154d5f80fa 0x358655084ee9857)) (q (w 0x10226b1c34f02bd 0x14bc5154d65809e 0x30660268c189457 0x17026b3c6430c05) (w 0x282c28449cb9396 0xbe442a4a0b8b7e 0x26d46b5c6bd1ad3 0x35be33e8b409adb)))) (q (q (q (w 0x14726b8c3e30f81 0x1c41d44d739562 0x146c24584089aeb 0x13846bcc51d1aef) (w 0x6c40a24d7b8d46 0x50a6bfc0691afb 0x19f45054d8180b2 0x307c2ff4d839682)) (q (w 0x15662ac86da9b0b 0x361e1838b9103f5 0x13fa6c4c09d019d 0x2ff44d54d8b89b6) (w 0x19140f985fc97fb 0x3ec08387c69b1b 0x184c01386149b1f 0x364e1c18bb69b23))) (q (q (w 0x36564d58a051695 0x2c526cbc5df0bf9 0x10543054d9987ce 0x1fdc36a85bd0cf6) (w 0x270c4e485111036 0x132c4d587e10fca 0x1d409e441587ce 0x177c2fd4d9b820e)) (q (w 0x3126cfc6391b3b 0x368611380b10542 0x36426d1c2010645 0x182a6d2c6a10bbe) (w 0x14c435c4da79426 0x187c1da8a929b53 0x148c5374dab8bb6 0x270c5558be29b5b))))))) (q (q (q (q (q (q (w 0x2fbe5f786e297c7 0x13c2593c361164d 0x13445054daf876a 0x32e41cc4db18b12) (w 0x36ce2ef869c9973 0x1f0a6dac2d305e1 0xe427d4db78d7a 0x28742744db989f2)) (q (w 0x2bf603d8afc9b77 0x27426dec6ff1289 0x2b3a6dfc58f06e6 0x163c2c249d593aa) (w 0x370e54382f09b83 0x1402501c53b1405 0x222a6e2c115079a 0x1a9c65d488b80fa))) (q (q (w 0x371e1fa86129977 0x66a6e4c6a70cc2 0x7b418540bb8176 0x14a453c4dcb8676) (w 0x20d45834dcd89b2 0x373e1d183a105a6 0x175a3b2c59f0ec9 0x1a9c6a24dd18962)) (q (w 0x1226244819a9a8b 0x29da6e9c0f105e1 0x1ab428e4dd5894a 0x376614481f89baf) (w 0x155a6edc0870285 0xf2c27e45578d5a 0x2ee2d280ba9bbb 0x377e1fc84c11a51)))) (q (q (q (w 0x204a695cd291a55 0x122c28e4de18e42 0x149c28d4de38a36 0x379e0d88ade9bcb) (w 0x4f26f4c33f0609 0x13f26f5c1b10102 0x9626f6c4fb08ce 0x331427d4def859a)) (q (w 0x346668c8392998b 0x2c326f8c2bf072d 0x1af451b43c98792 0x37d637f89509be7) (w 0x14026fbc2d30f85 0x100428c4df98aea 0x5b60b68d629bf7 0x358e35184d91bc9))) (q (q (w 0x146424384df0021 0x14c421c8a7f0a3a 0x17fa6f2c04d0d46 0x19240fc4dfd87b6) (w 0x356632b8d589bff 0x38064f288591be5 0x343c1d0839f0e35 0x824539471b9282)) (q (w 0x380e2c78df29a1f 0x38161b580ab0335 0xf7c703c4ad0875 0x15a42b084fa87bf) (w 0x382e1fe84369c13 0x175a706c5a31469 0xf1c2194e0f896e 0xb0c11744b7896e))))) (q (q (q (q (w 0x42708c25b04ae 0x13ea552c6cf154a 0x12dc5524e1389ba 0x377225bc07107f6) (w 0x177c2ff4aa589ba 0x385e2d285d69c2b 0xc526e1cdc309d9 0x137c28d4e1986e6)) (q (w 0x387635e8be89c37 0x186270fc4e10aad 0xfe435185671bca 0x373a710c5df1bcb) (w 0x242c37c89550d7a 0x388e04388609b9f 0x248c3518a5d1b9d 0x37d44a289230e36))) (q (q (w 0x373c29a871a9b9f 0x1c6e6fa89451246 0x248e25f809f019d 0x1dca38dc71b1111) (w 0x25423b9c94d118e 0x744301471b8e36 0x25360d28392918f 0x29be088852914dd)) (q (w 0x1ae25a4c4df1691 0x37642fd4dcf8672 0x37d634b8dd98bfe 0x1c6c712c33912a1) (w 0x2a9607f8aa49c4f 0x502714c0710289 0x19143014e2b8372 0x2e663558b989c5b)))) (q (q (q (w 0x2552717c66b0bf5 0x1f0a718c6f9162a 0x38c449e42ed85da 0x1c6c352839f17b2) (w 0x24f638d8e2512a2 0x14d438d86b10d71 0x24f44a08e2712a2 0xca249ec9511b7a)) (q (w 0x4441834dbd843a 0x389e0d981409c4b 0x38c601880390285 0x1ac4026804f1ae5) (w 0x1a9419c8bd89c67 0x22a434c83289c6b 0x2c4e3588b129c6f 0x373a71cc5351b9d))) (q (q (w 0x38f62a48e3b8d4a 0xc1a71fc66b0bf9 0x512720c1ed01fa 0x388c0a14e43810e) (w 0x39160dc813c9c47 0x38a723c28703f1 0x19142fe4e4982ae 0x1aac1c3832c9c97)) (q (w 0xcbc0f687ec9c9b 0x394627a85fe9c9f 0x10ca729c07f04ad 0xe045b34e5580f2) (w 0x9c45a18b8316cf 0x1fc272bc2cb058a 0x34d272cc0fd021a 0x1ab428c851b0806)))))) (q (q (q (q (q (w 0x3ec08387f09a6b 0x15e404f817c9cb7 0xdb406887829cbb 0x1e0e1898d49062e) (w 0x96271cc6b11c71 0x2f6a72fc2190586 0x1a9c3094e618d42 0xf9c11a841e9cc7)) (q (w 0x1ab465e4e659842 0x1dbe357876e997b 0x399e32b86a70c35 0xdde1bb837914b5) (w 0xa14734c03b03f1 0xa8412b4e6b8bf6 0x3cc38a4e6d84b6 0x544174e6f81d6))) (q (q (w 0x39c644d800b0022 0x39ce26e81050e2d 0x9c273ac35502bd 0xb41284e77869a) (w 0x21041784e79806e 0x1aa426f8d529083 0x39d673a81949aa7 0x1a342a080ff09f9)) (q (w 0x39f60868b909cf7 0x4f40a080830a95 0x3a0629785189cff 0x78a519c5751465) (w 0x1c443a8812518ee 0x1b6a741cab50ed6 0x272454182ef04f6 0x98c135836284f7)))) (q (q (q (w 0x3a1e23b83ee9d0b 0x7060e081c505dd 0x1f7a744c7990721 0xd5c62b47df8996) (w 0x2fde5fb860a98af 0x21fa745c02d04b5 0xf9c3054e8d972a 0x3a462a08c1a9d1f)) (q (w 0x28bc3e980e513bd 0x233c46984cb106a 0x71435c8bd90a6a 0x1a940e388df037e) (w 0x23a435e887f0666 0x4644a141bf9d1a 0x6fe0df88e4838f 0x17d2467c5251a35))) (q (q (w 0x132c6db48df876a 0x346e262843a9287 0x3042600c2231801 0x6f40664c118d5e) (w 0x28b42844db7898e 0x3a3634d8306945b 0x135a749c1f707b5 0xcfc43f44d78f22)) (q (w 0x3a563c486e28f23 0x29b274bc46907b5 0x14d443f47918f22 0x3945a747918f22) (w 0x2f643478e2490ff 0x1af42c786e094db 0x1af42c780d69c4b 0x7140e186f911d2))))) (q (q (q (q (w 0x1e4446981bf1186 0x37aa06bc6ff11ae 0x190c1ed41bf8676 0x17120e1c5fd0bfe) (w 0x86468141c5894a 0x35e06b88e48f23 0x1854461c48d080d 0x235e037813c91a7)) (q (w 0x340e03d81e704b5 0x213c37c8acf11d1 0x22fc47281c10e42 0x1a845ec40d781ae) (w 0x1e0455084ea8383 0x23962a28ae8917f 0x50409e80870a95 0x1d86072876091d3))) (q (q (w 0x26ba574c087027d 0x11ee23d84770cfa 0x335a600c6af1801 0x18dc34e4e998e42) (w 0x37e1ad80df02a6 0x1eba444c93d1111 0xe8c3df47af8746 0x17761d185dc8f7f)) (q (w 0x396249ec52b1c19 0x14fc5524e0d8222 0x387e2998e1e954b 0x20fa429c53710a5) (w 0x1a846c8483f8a8a 0x39663508da89b23 0x34926d9c6a11b65 0x15144454e9b8d62)))) (q (q (q (w 0x39760dd8e5c9117 0x29b2720c33b1c81 0xcd446b4a6d867e 0x35ce3588d729d3b) (w 0x12da6bdc00d1af5 0x4444a444b78a66 0x2cee0d28b3a9293 0x1d1a672c52519c9)) (q (w 0x110467e474781de 0x185c345861a99fb 0x186e1708e408c2f 0x33ea592c6211649) (w 0xe46914cfb89ba 0x21443c4e41886e 0x1cc4a94e9f920a 0x3408e4ea1920a))) (q (q (w 0x176c597411d800a 0x17e600a85f8965f 0xbba176c2ed09d9 0x8f2751c2d30e42) (w 0x188464c829f1a22 0x1c4264ccb250412 0xc5c0128c9701a2 0x27044e382f30bea)) (q (w 0xb4c3af875d1506 0x7642ed830d0e36 0x344606b82090c42 0xefc35f84cf0d0d) (w 0x7c20884590e22 0x204c2fa85f3121a 0x8fc11e80431d46 0x1c6c55a87ab1a22)))))))) (q (q (q (q (q (q (q (w 0x18843058cef061a 0xb4c64c85db0412 0x35c592862b03b2 0x1b1c26a86868f57) (w 0xefc538868689ab 0x11643e087a50d82 0x13343d343bf81ae 0x1b1c26a86870e06)) (q (w 0x116413c87ab077e 0x204c2fa85f30822 0x33bc186871b1d46 0x10c11e8b250c56) (w 0x824310860b047e 0x20d21dfc0d70bb6 0x48c18787150f7e 0x14244da83e907ce))) (q (q (w 0x1c6c4e189e70a0e 0xedc58380d7061a 0x132c5ac84cb076a 0x13560ef82f2861f) (w 0xed4363cb2109d1 0x2a1c17b47a78996 0x203c73285f49643 0x1f4c3ec8aab0f72)) (q (w 0x2c962ed84cb1696 0x32661798de10be9 0x2e0633f86851701 0x35c16087731939) (w 0x2dfe5bf86088ee7 0x176c64ec3e70c0d 0x32de4c98cb699df 0x3446037821b04ad)))) (q (q (q (w 0x48600680050241 0x165e3b687ef0b2d 0x14823f7c3e70a15 0x57a732c6a909be) (w 0x3a8e0cd819d0356 0x3a9609182db062d 0x272450e8b5f09d1 0x1c0c39780f496bf)) (q (w 0xcec47440f581ae 0x3aa607e81409d4f 0x1ba637786e90d39 0x2b92377c6630ded) (w 0x5441c4eab85a6 0x21de43b80110016 0x3ab6091812501e9 0x5fc156828b1ced))) (q (q (w 0xab60cb8a4d02fa 0xc5418980450251 0x3abe02a85189cef 0x3952758c04f0a31) (w 0x1ec41f74e55879a 0x164c2ca8a5a9d67 0x1a5c27f4eb581ae 0x2d7606b8b5c9d6f)) (q (w 0x210a5fdc0d717f5 0x35c102484381ae 0x243606b890c840b 0xa381c0d70e05) (w 0x35c383400381ae 0x29c606b8a708e0f 0x1c2a38ac0d70e29 0x35c388470b81ae))))) (q (q (q (q (w 0x2ad606b8ab48e23 0x1daa3b8c0d70ee1 0x35c387476b81ae 0x98606b82608e1f) (w 0x33a249dc0d71275 0x35c52d4ce981ae 0x334606b8cd094b7 0xdda3c1c0d70f05)) (q (w 0x35c420437781ae 0x39be06b8e6e9083 0x260206bc0d71d05 0x2242741c89d0a52) (w 0x3a0e74185270a82 0x3ae6037821b04b1 0x223a75dc6a11261 0x254a75ec9690a6a))) (q (q (w 0x84275fc0fb020e 0x2ad23adc7110eb6 0xaf452d4ec18e22 0x3a0c75e4ec38f96) (w 0x252e2ef894a9d7b 0x3b164bc81d911f1 0x19e2763c08704b5 0x9fc33c4ec98cd2)) (q (w 0x1c443a94ecb8512 0x16246994ecd83c6 0x254c03781449d9f 0x1a844cf4ed195fa) (w 0x35a47124ed38d3e 0x1c5421f4ed58d7a 0x34402384771daf 0x26dc2de80250776)))) (q (q (q (w 0x288427584e90a0e 0x215c42c8a1d0f0a 0x3b662c784cb10aa 0xe4c1cc836d19a1) (w 0x126c1f1841a9db7 0xde474a8b289dbb 0x146a74ac20d0ca2 0x3b862708edf8d62)) (q (w 0x6060c081850305 0x296a0c2c1d905e5 0xbc12942f38c76 0x19fc5bc4ee384b2) (w 0x72c5b84ee597ae 0xcc461a4b718c2e 0x3842b4815e9dcf 0x3bae758813e9dd3))) (q (q (w 0x3bb669a84090a31 0xbbc17880231d99 0x28f63838a3c9d9b 0x2daa130c26106f5) (w 0x100c30c437b865e 0x2b7a777c6ad043e 0x34407a4adf8a66 0x16342c487c09de3)) (q (w 0x2cde10a8b369de7 0xcdc3528323064e 0xc8c59b88f29deb 0x4341988c32966f) (w 0x3be61d78ed69def 0x14026dec6af1b79 0x3bee1e6810f0a7e 0x252a77ec6830e11)))))) (q (q (q (q (q (w 0x13c203494b8d5e 0x3c060ec82429dff 0x184a781c1110281 0xfba782c61500aa) (w 0xc3a1f7c7c10f52 0x2ca2783c6bd0b1e 0x2a0c20c4f098412 0x764786c75f1e17)) (q (w 0x1c547594f0f847a 0x333e3b88cce9d67 0x17f2788c03907b5 0x39a42fd4f1383a2) (w 0x18c41348e698bfa 0x41c09e4f158c6a 0x3c6609185089e2f 0x3c6e00680531d45))) (q (q (w 0x3c7600680511d45 0x364478fc6ff1315 0xe9a790c6350c66 0xe9a06cc03901b2) (w 0x6dc09f810701f6 0x3c8679089a29e47 0x5fa792c6ff1345 0x1be44d1418f831e)) (q (w 0x25fc6cc89629e4f 0x266c29a85491e53 0x25c444d898b1e42 0x3c9479389a71346) (w 0x279c4de89aa9e4b 0x150444d4f2b9386 0xe42792c9a31e4a 0x336c1c84f2d944e)))) (q (q (q (w 0x3cc615a8f2f86e6 0x3c9452a8935134e 0xd9a792c9a31e4e 0x3cce18183070212) (w 0x188410481d91e1d 0x258c04184389e1f 0x29cc1f083e71136 0x19dc351898b12fe)) (q (w 0x3c844cd86b90dfe 0x262c19f889a9317 0x264c787891d1317 0x9b413482cf056a) (w 0x240c790899b0412 0x264c4c58f149327 0x240c790899b0412 0x9a61368269059e))) (q (q (w 0x9a449a83391135 0x9a449a86a50d72 0x3ca44b842699e4a 0x266c2a085350a92) (w 0x3c7c134889b1e42 0x9b638a87b084d3 0x1cd2167c3b5165d 0x9a44d147358e0e)) (q (w 0x262e1f38bfc84d3 0x264e1f681251825 0x9a61348f27134d 0xc4a539c0fb1bd5) (w 0x1e3c5558bfd991e 0x323e34783029827 0x359628e8d65027d 0x1032787c0eb1479))))) (q (q (q (q (w 0x15428e4f1580aa 0x270c555898a9e43 0x3c9602a84089317 0x24d2592c6231649) (w 0x1a8c5e94f278d4a 0x24d411c8df297a7 0x9a433c84991c6a 0x25fc2c786310c66)) (q (w 0x8e637c89a717a6 0x279c35c8df31e4d 0x16f44b187f70a92 0x8e44b88b1507ce) (w 0x126431a8d911336 0x18c431982690cf2 0x269c5e9897f0b1e 0x3aac5c242398df2))) (q (q (w 0x24d4481891d0412 0x8e419c8341067e 0x18d43198d911336 0x327211cc89b1e3e) (w 0x1e1440c89ab0d02 0x9a62c78e2510ae 0x13a2318c58f0b79 0x42c2c046338996)) (q (w 0xe6231ac4f909fa 0x161c757489b9a2a 0x27444eb88ca9207 0x2d345a548cb9be6) (w 0xbba49ac6d1123b 0x258e1698f09142a 0x34ba4b8c1d905dd 0x28e41c8497f86e6)))) (q (q (q (w 0x269e02984089337 0x27462fa8d550be1 0xc4a50ac2d505dd 0x193c3704b4d85b2) (w 0x148c2eb4b858b22 0x141a291c5770b46 0x2f4e1f384d10b26 0x3342411c70f1045)) (q (w 0x1da42544d158e22 0x13741728bc28953 0x76c1de85f48ed3 0x34be24f85c49787) (w 0x1c2a661c36f1985 0x1c2a6aac76b040e 0x1b043694f1f89a6 0xdd41b78ab49e4f))) (q (q (w 0x2d7e2658b5e9e53 0x3a3a79ac0310a01 0x4545da4e8f8402 0x3cde0348a7a976b) (w 0x3a9a518c0871461 0x19ec3044f398212 0x3c5e03d8f169e77 0x1daa79ec1250e15)) (q (w 0x8cc5944f3f86da 0x83c4c94f418722 0xa6c14f86089327 0x39dc00187388c13) (w 0x1ce601883da8007 0x28627a1c2e51781 0x3d165a58a19876a 0x6527a3c1a71be1))))))) (q (q (q (q (q (q (w 0x14cc5744f4980a6 0x3d36079870a9e97 0x1f2211cc2391345 0x13a24d1c1130202) (w 0x11fc69b4f4f8776 0x10327a8c5950a0e 0x10d4066848f015a 0x3d56024823e9ea7)) (q (w 0xe427abc3730dc5 0x76417b4f598536 0x3d7616c8ab49eb7 0x379a559c3311565) (w 0x89430c4f5f8a8a 0x32d600d8cb49ec3 0x3d8e00d80230485 0xbda559c2dd1565))) (q (q (w 0x3cc7874f6583a6 0x1b0c21f4f0f9112 0x1b9c372847f1ecf 0x28f64448a3c9ed3) (w 0x398a7b5c0ad00ad 0xcb2731c6570bbe 0x34451e4f6d8d56 0x1b6a7b8c0471edf)) (q (w 0xb141594f7388b2 0x3dde33f86d09eeb 0x3d52743ce870b79 0x10411f4f558086) (w 0x3d567aa850b008a 0x1902723c0331c8d 0x18527bcc6db08b2 0x3dee35385df0cae)))) (q (q (q (w 0x3df61f4805d083d 0x31a27bfc2090c19 0x8e41384c698246 0x20ee11c883a84e3) (w 0x2e0a517c239145d 0x8e40f84b838472 0x2a0611c8a8083e3 0x31221c2c2390709)) (q (w 0x8e44794c498472 0xc9611c832491e7 0x42005c2390015 0x8e400a40118472) (w 0x341611c8d04802b 0x351269cc2391a71 0x8e46644d458472 0x12de11c84b69993))) (q (q (w 0x38826f2c2391bc9 0x8e472b4e218472 0xab611c82ac9caf 0x3bd22fcc2390bf1) (w 0x8e45b84ef58472 0x8e611c8b3696e3 0x171259bc2d91069 0x1c540d2843f08a6)) (q (w 0x3e06012888901ea 0x8fa59bc6c1166d 0xdc455a4da39b46 0x2c00a88049f07) (w 0x3e1e50287ee9f0b 0x36127c4c08717fd 0x7a47254d8583da 0x3e3613d8ecc9f17))))) (q (q (q (q (w 0x8e2716c1e91c59 0x326c2cb4239870e 0x96a2a9c67b0aa6 0x1f1a2cbc3db00f6) (w 0x3bca64dc00b002a 0x176c2f94f8f8776 0x3e4e1c482709f23 0x3e5605c8e750335)) (q (w 0x1a5416f8a5f0ded 0x297e04b803c8d2b 0x2ba27cbc67f05dd 0x9d41c84ae98a8a) (w 0x23927ccc2ef1d9a 0x3e5c36a48e58372 0x28c62a28a309f2f 0xc1a7cdc3e90a15))) (q (q (w 0x3e227cec1cd0392 0x176c2fa4f898a8a 0x21f407888849f3f 0x1a9c1c486ee9f43) (w 0x3e6e0928f9a8ddf 0x3e8e0d581b31161 0x3e960d581b110bd 0x38527d3c1ab11d1)) (q (w 0x15140a14fa983da 0x41c4194fab810e 0xb241384fad81f6 0x3ec612a8faf8586) (w 0xdea7d9c74f03c5 0xdf41384fb583da 0x6ac79c4fb78706 0xdee0f2837a9e73)))) (q (q (q (w 0xab27dcc0b11481 0x44c4174fbb829e 0x27da7dec87d0202 0x7741774fbf8a8a) (w 0x3f0e15c80c09f83 0x3e1264dc0111935 0x1a644544f858022 0xb746de4fc59b7a)) (q (w 0x31a414d82109f8f 0x2cac2fe42119d4a 0x2a667db8a988537 0x38a27e4cfaf04b1) (w 0xedc77c4fcb8a8a 0x3be603d87d0876f 0x95a7e6c0131f75 0x21c7df4fcf843e))) (q (q (w 0x3f4614f86529f7f 0x4f27e9ca1d1e9d 0x3f5607280f11f46 0x36f421582e31f91) (w 0x9c2215c21d1f8a 0x38b47e4cfb716a6 0x322e64583909faf 0x3b0607580f31d81)) (q (w 0x23724e2c9c50a0d 0x27127ecc1cd1b7a 0x42447249c587ce 0x1ffe3ff814a91cb) (w 0x393c567891d1329 0x389c2a38543123e 0x23045ba88e69fb7 0x1a945174fdd8392)))))) (q (q (q (q (q (w 0x3f6c4c689151fbf 0x3edc4d94fdb9fba 0x2e0c18581e5148a 0x1bfc48f4fe1988e) (w 0x161c0d78fe11fc7 0x18627f2c0e51fba 0x3f7c44e48d391a6 0x3f6c7ee8fe51f42)) (q (w 0x224c26580e50b1e 0x163c07284cb1fb6 0x284e50987ee9fb7 0x3f7e0dc85470281) (w 0x22727f2cb7d123d 0x28ba7f3c9a9172a 0x3f947f386a501ca 0x3947ee8fdb1fcf))) (q (q (w 0x3f860d78fe09fb7 0x30d44d98b83031d 0x2e4454c8b82831f 0x21a42bc818f148a) (w 0x6bc7f085a50b3a 0x22720c7c2dd1fba 0x26345de819f11d2 0x39428184e7031e)) (q (w 0x17540a1418f9fb6 0xed44e28059027a 0x3f1c4ce8fab12ca 0x175672789950996) (w 0x67c5058f711571 0x3bc2ea8ea7131a 0x139c0c788b9113a 0x3f6c18684cb0a06)))) (q (q (q (w 0x33643f0418f81ca 0x3f7451745d5936e 0x63e0c780e50d4a 0x2bc444249c59fc6) (w 0x3944928bbd033e 0x87471b4a99962a 0x1a9458a83e11532 0x247c7ed89c5122a)) (q (w 0x3947ee8fe7031e 0x3edc5c1837a831f 0x34c46e0437b8706 0x19ec48649c58996) (w 0x2a667d78e78921b 0x63c698c4cb17e9 0x38dc50d89a89c6f 0x72c1bd4e4f85ba))) (q (q (w 0x1a9416e89ef0652 0x19dc12c437b9c9e 0x3f41c3889e9cf3 0x1f4c35d8cb29d4f) (w 0x180434e8cb71702 0x111c1d2880709d6 0x251c1d5844d0886 0xca410d81cb0996)) (q (w 0xa041468ea71d16 0x3f1c180834d04e2 0x30d419481cb17aa 0xc0616e89ef0d4a) (w 0x8e41388c570fe5 0x2e4c7da81e50bc2 0x86c5ea8301171a 0x27bc61a83290396))))) (q (q (q (q (w 0x1a941bd8e371f8e 0xc0616e818f1c9e 0x2c541bdc6ff1229 0x2e3648f8947924a) (w 0x96262bc1ab1d39 0xb242158cb39dfe 0x1ae4157848d04e2 0x1a6419189cf1152)) (q (w 0x10ae352832905c6 0x315e1808c571109 0x20dc0f38e53128d 0xca41728fb718ae) (w 0x230421583230d4a 0x251e2818301123e 0x2c540a285471229 0x6ac41b892500de))) (q (q (w 0x2a6262bc10715ba 0x315c08f4a999182 0x139c21589471532 0xb8c17288c10a06) (w 0xc0448f86a50652 0x251c50b8920928f 0x8745c649478602 0x2b744424a998602)) (q (w 0xc0448f86a51532 0x17645a74947928e 0x2d3e3058a998cf6 0xc0448f894716f9) (w 0x2df44e2837a928f 0xc044a3891f114a 0xcbc48f418f831e 0x63e0c78301866e)))) (q (q (q (w 0x26da197c91d159d 0x25924a3c58f1c02 0x22725c6c4cb065e 0x196c30a4c5791ca) (w 0xf9c5c585f49c03 0x924700899d0bb6 0x27ac1838b8303a2 0x53c071868d0d2e)) (q (w 0x16403d895305c2 0x239c08488d7027a 0x2e2e2b8886893d7 0x25941da89eb1139) (w 0x3e9a4f5cc57035e 0x139c4f5889d0212 0x37044c649eb8a06 0x25944268fab1442))) (q (q (w 0xcbc36a80e5113a 0x132c4f588b917ea 0x2d0c5b34c578d7a 0x315c6204b6784e2) (w 0x7160d381c49c6f 0x35141b88d431339 0x161c2c4849914b6 0x3b742c285c5190e)) (q (w 0x1ed43fc8817109a 0x18e431e863b0f36 0x2d2c56885111542 0x69447384cb076a) (w 0xf841d684349a87 0x270c514850b09d2 0x1564422884b0932 0x393e0d284cb0db6)))))))))) (q (q (q (q (q (q (w 0x1b543a3867b1a81 0x1714407884d0f96 0x13a43fc87d91542 0xe526a0c1a50a22) (w 0x296c1b88e538572 0x20043fb87a3166e 0x126426285c510f2 0x182c1068a5a9d17)) (q (w 0x1f944e4881b190e 0x26741f0850b0fc2 0x17a47458d45086a 0x3bcc3a88d41075a) (w 0x393c31c863d0c76 0x282c6d885870b1a 0x69447382310996 0x26346a18965010e))) (q (q (w 0x315c4d488b91c6e 0x24dc4f5889d0e36 0xef46a045e9831e 0x18ec77987510e16) (w 0x16342c484cb0c7a 0x13ac7c084e89a83 0x212c4268a291442 0x16242c68d410db6)) (q (w 0x19c7e14d418996 0x3a2c3938ab50902 0x1c1c38888790932 0xef46f5863d086a) (w 0x14445b986db075a 0x1cb450e89c91926 0x19ec35f86c107c2 0x2d0455c88010ff2)))) (q (q (q (w 0x8c42658d410b7e 0x350c4b28087034a 0x26a445c8e37131a 0x27ac44e871b18ae) (w 0x24dc2f481250246 0x3efc4b24481831e 0x27ae2d288688bd3 0x3da262bc5ad10d1)) (q (w 0x1fe438a8a1d1e9e 0x163c76c8ad301de 0xdcc4e28dc118ca 0x2d2a4e2c1a50996) (w 0x165a632c4cb1f0e 0x2e0c2fe84690586 0x4241858c1f1b0a 0x25922cbc1ed11ca))) (q (q (w 0x1544ce83e71462 0x270c12b8fcf0a16 0x2dcc4a987d300de 0x139c2cb88e3021a) (w 0x186c0f688e70996 0xc1c60f88e08b2f 0x22742cb899491c3 0x1ec4a94597931a)) (q (w 0x106a472c8d7027a 0x120c2a983b708aa 0x1b6c33d86bf193a 0xf9c28383e70daa) (w 0x1ee44268fcf133a 0x2fd403789c31556 0x254c3e987d91542 0x2394072810d16e6))))) (q (q (q (q (w 0x22740d985e90c36 0x26342cb8123024a 0x7b449b871b0996 0xdc45b24553932a) (w 0x117413e8a5b04b6 0x21340b48c870db6 0x2a8403787a30e96 0x4345b989530fba)) (q (w 0x282c2c688e301ca 0x3ce445c81a51b62 0x7b428184e70c36 0x9f644e84cb0b72) (w 0x1d022cbc3ad0a21 0x1b6c22e83490b1a 0x5a40b285850daa 0x2a843a587f9109a))) (q (q (w 0x2dcc76787dd143a 0x22e40d288e301ca 0x9f4091889d1e72 0x132c27385530b72) (w 0x63c28189370e36 0x31fa13ec481132a 0xa8c0cd445d80d6 0x143e4e1850e8903)) (q (w 0x3be22a9c91d0da9 0x1bfc13e45e985c2 0x1b0431e82f28e83 0x154c56882930d7e) (w 0xbce084830b1706 0x1dec48ec4cb065d 0x28c613e818f124e 0x154a5b2c07b1cd9)))) (q (q (q (w 0x27a46f94c7f8996 0x163c649c6d513d3 0x1d0435e8c7f12ba 0x1be44c74c7f9462) (w 0xbcc3da8edc9a83 0x132c1da8d410a22 0x1c6c68081091f3a 0x154a179c27d031e)) (q (w 0x203c6a1c5f50cf6 0x132c1da8b4b0fb2 0x31fc17981d11a02 0x4f2179c74104fa) (w 0x17a618388d70bd2 0x251c09181251389 0x1c6c48e88ab12ba 0x20441c49c5831e))) (q (q (w 0x1e9c252825b00de 0x7841408019003a 0x10fc149875504e2 0x18f431d85f514b6) (w 0x2b4433d86bf0d82 0xc1c16f82e10aa6 0x1c6c1188f9d0616 0x2d2c3ec880f031e)) (q (w 0x14443da8edd0996 0x1bc3f94839876a 0x1be47d7825b18ff 0x1be4166887a9a8b) (w 0x3b4c52e813104b6 0x1e9c20f84a507ce 0x18f43aa81e1003a 0x17c41d885f5087e)))))) (q (q (w 0x20e42a9867b0d7e 0x9f40c7871b0462 0x132c5a587d9101e 0xed428887b51dba) (w 0x17c40e88d428be3 0x35045a587d9101e 0x17c613e84cb076a 0x26b421f89930e29)) (w 0xeab 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6287759922768338584462920419164164),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(19,1121523314164293729),(20,130868728892618215167950853),(21,515044718053547161499015979150),(90,62871780364736985262334088),(93,1013423728363954336),(105,1396185707164639270),(107,28317776298909169624835092882556359134184931999748),(108,7342691439533838475398),(111,628947897233753656649103679643),(122,19949194611137382822494212),(142,8154415732221512163463),(144,954862087519248519),(165,1531270608053510173),(181,12685050012),(182,981888633421389970),(185,9187446939738720083996),(192,8228238752157111845004),(194,11363649242107862130708),(199,6752269496495165317172),(223,815244451555475601),(224,1121523315103957145),(225,8449626715836416032900),(226,193520556646417),(227,7859141737249454235781),(234,4501473983876278100009),(240,10773132750418941878276),(241,10773348923201055662084),(248,1013422079700615325),(252,810742502202318980),(253,1026915284316102788),(254,1026919682362613892),(255,1026919682631049348),(258,2150190453584585897409895756611588),(264,767611684168205080125381959686),(265,10847144912193109417990),(275,819750800968704134),(276,1035927981531660455),(277,1035923583082487942),(278,1035927981128999046),(279,1035927981531652230),(284,9408668240540165546146),(290,208930026987588),(293,833265998501306502),(304,38085074311363111413989420),(308,38387453524891685003911241),(310,1472713363241877508),(312,102266259734690),(317,229251731570733),(318,5030493198350200099577706125631540),(333,1711493767650115706),(342,549711874340253388804092797076),(344,131401304367238),(359,881444743842984925567394422825),(372,837769598330101906),(374,8458606640825314068308624958464037),(377,2230324997752327645478837287114027159417167924),(380,3416186),(384,101717107875892),(391,38387896201704660861001783),(397,2109625640725028670359478737354774),(398,3449161),(401,104465954168998),(402,9408879910273145970824),(405,13023869716791220813832),(407,572012683718180937),(420,155039394127890),(421,15975429841075831193626),(428,136903627808952),(429,1108009767241474203),(434,9372008963212332482660),(436,1031448573240713380),(443,2576128490155799620174094440783916),(445,136901278040116),(447,38386863152510234679238678),(450,1148522920622260386),(455,163281637867552),(461,80273342496835),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,124804368744580),(472,13134550210374361784393),(473,2891898),(475,2150158272886700121074969509773318),(479,59488956659663841706005026728650768388),(480,11953940561512800755716),(481,11953940565911115702276),(484,972890232943870085),(492,1026937276964864197),(493,954875284611965060),(494,1026932878649892996),(495,564565947730744439868826386564),(503,2150187984958800258232302042628102),(504,12027736550504854511622),(514,1035945575865450695),(515,963883583378350214),(516,1035941177416278150),(517,1035945575462789254),(518,1035945575865442438),(522,31133418946813200335183910),(523,67076719509536),(524,169328482099236),(533,616563962926237348230384107682),(543,15053020595190753755202),(545,923326993851793540),(547,932334193106534532),(549,125909249663140),(550,986377388634980484),(551,119860593524899),(558,53199119397689495685046407),(559,15385039463372227321873),(573,7748752081750438496603893685411872),(576,999896435800670350),(580,999914030134444192),(596,262472305868950137102397882384),(603,8449622213886123122823),(618,11363649242107861958661),(619,2150158273189152981948456065581074),(626,981902380739747986),(647,15237433991083321770006),(648,27985092676),(649,1121531562246447257),(652,122060287959238),(655,1148536666665328775),(657,8302003224201131196573),(673,14563409992),(681,549494685581328457),(683,1040450275608510665),(684,59380138115104),(691,74357461319984127709347974),(693,75262273535774199879614516),(703,123160135106716),(706,193520556818461),(715,27986010197),(741,9076811512392852226209),(746,572008835561725974),(750,216060880781411),(752,15436906723),(756,4056937537374920180467807206670408),(760,20463074837583422367871675128384442788795780767796),(764,981897982156251301),(772,13208337187768711503919),(775,10957834394281592782856),(779,130857387475110),(781,1031423831812808851),(790,1603340298196131876),(792,1585336894333050960),(793,186922815889476),(794,554663032026972182470398083225),(795,139654822838458),(800,1639370194458083372),(805,130307430383788),(809,1648378493358686254),(810,1648386740299874350),(820,1144045712428351662),(835,1945622115810689074),(842,631423777164660392066855305378),(867,31435207625812043975131144),(869,9408969982265559056532),(871,123709488226505),(875,25502408812),(884,1148549311787319474),(885,16846151855),(887,1148555359436914863),(897,1751936540138848260),(898,999903581619593363),(899,1769950938648330244),(900,107598124629397786098835497),(901,1787965337157812228),(902,1860020734655873062),(903,1751958533056086060),(904,1823994134176776196),(905,3121495),(906,1842008532686258180),(907,945855437886095507),(908,27984830484),(909,1491011),(910,20737335316),(911,15237560078127449128986),(912,3547445),(913,231452902572052),(916,3318029),(917,3481873),(918,3547409),(920,3252501),(921,3318037),(922,3173137230899041058820),(923,3252503),(924,954875284611965065),(925,3318039),(926,3350807),(927,23689936928),(928,4563997777466211679826919346053172),(929,3318043),(930,2629917),(931,30528513261074680861827077),(932,3514653),(933,3547421),(936,3252517),(938,267918644895784199447479418080907264428498130846236676),(940,3252519),(941,252559716987521837668862312452),(944,990910679572062229),(945,3481897),(946,68010194893611054185111712),(947,3547433),(948,117110270566547),(949,1783483730447679532),(950,14499618272979467206722),(951,9224412492627606724791),(952,1842030525603495980),(953,1176501089039917271056484411686916),(957,136901412503606),(958,5704687636),(961,421967749342159458715783104809592705564676),(962,3449175),(964,3137847),(967,3547447),(968,1108012515215138985),(969,14942340130748496445506),(970,31434358922440823179313160),(971,80273342496875),(977,3547457),(978,3252549),(979,31435797944143150066507784),(980,3252551),(981,886396201694690895436865437737),(983,218259904036963),(987,2150183033198643116711202311913476),(988,3481929),(989,3514697),(990,3318111),(991,224307217989731),(992,14610298737421724516418),(993,1878068121400131634),(994,1896082519909613618),(995,756685010740740136),(996,1026900988382969956),(997,262470492148165809933201719312),(1000,900800198816596040),(1002,139654687866976),(1003,75264709141078651300274302),(1005,311992929939422362203222278210),(1007,31133566489239492302766102),(1009,136900472979496),(1011,188574767759422),(1013,53332622688288),(1014,828762948898160788),(1015,12618036865013211799574),(1016,954843394345042004),(1017,1143994578694602878),(1022,7674552683927042113669),(1023,4501491989479634149405),(1025,963850593599782998),(1026,819735405523927094),(1027,1035908187637710950),(1029,15385071003414905397316),(1030,3449189),(1031,3481957),(1034,13245230659421577183240),(1036,3449191),(1037,3481959),(1041,1643872141999194156),(1043,32946918275626545650696196),(1046,1783486482179801134),(1047,83572682702980),(1049,1008886589873487968),(1050,1860053722890649650),(1051,810728206269186100),(1053,1040435979876753580),(1054,15385052987364913618985),(1055,1040455222470844551),(1056,6247244621162274576897000062631940),(1057,6247244621162274576897001472032774),(1059,29319919505397767626555414),(1060,8449581680390435315848),(1064,186922681532467),(1065,1031448024021803144),(1072,68915560935102388437680265),(1076,136354073264332),(1083,981897982155816976),(1087,8449626689444714070101),(1092,67),(1093,1031448023216103557),(1101,53332622573600),(1104,1040455772025577638),(1108,1040455772025577641),(1115,972890232943943813),(1119,169880251416596),(1121,1076477972109123718),(1123,129757741613093),(1125,4685896380920115945494),(1127,968391031363379333),(1129,74357461319992925010313350),(1131,6789163015433339699335),(1135,107598235323386772274618404),(1136,69217976870959230708056212),(1137,8449437547607555801236),(1138,74960189979122442171482258),(1140,5030592243528567713127237730640020),(1145,9408668240540568223906),(1153,972895728220299359),(1158,484582529485472254924809638596553153560612),(1166,572012683852423241),(1169,7563957791726800871560),(1170,8486403092793753395252),(1178,4501491998275928735817),(1181,983027757818548728225922727940),(1182,123709488177287),(1183,9371972920119111884869),(1185,15385156568508351029298),(1187,4685909891720541560854),(1188,544758907138954726934582444164),(1189,1071983720276615337),(1190,175928370511901),(1191,1148544913941913769),(1193,136349240836228),(1195,7047444454062500708488),(1201,3800308532601191473188),(1208,1387164214124494889),(1215,314468205850073573737623715848),(1221,124825428261900238379884582),(1225,108211478896886720403791879),(1229,25703202864),(1233,8412530535465772695652),(1235,1035941177416278159),(1237,12618036868861838114889),(1238,12618036870511105556559),(1239,12618144956902162448454),(1240,828761848849604741),(1241,1107989974287311029),(1242,210015244501054),(1243,1540282755446382614),(1244,6383316631413488566420),(1245,229254953082957),(1246,1720444882952806462),(1247,103915929829531),(1248,3416421),(1249,3383639),(1250,2497955716212072323946098971985678048780804148),(1251,3383607),(1252,3416445),(1253,1715924790650994720),(1254,7564052382712138514580),(1255,130857387319462),(1256,7221260807318735326679160785797124),(1257,1116976829422428209),(1258,69824693289028),(1259,1540282755446104086),(1260,3137879),(1261,1130524467246309524),(1262,1144019320726470803),(1263,186922815889428),(1264,1148539965267435730),(1265,59379332825156),(1266,3514711),(1267,3383679),(1268,209465488687159),(1269,1117016417613070540),(1270,6936791011218812985484),(1271,136901949841589),(1272,7969952822025367224453),(1273,7969952822025367494789),(1274,981885336094474395),(1275,1013428675763445896),(1276,13208364209916567396422),(1277,119307279958088),(1278,14563311688),(1279,119307280056392),(1280,3416349),(1281,8302025742199402438809),(1282,2810197),(1283,67077457559584),(1284,544750745672169203825070211212),(1285,3579091736498884837398),(1286,3137889),(1287,101715093651496),(1288,3121461),(1289,13245226163519336554518),(1290,169328750534692),(1291,140200082071718),(1292,107598235323379625314820132),(1293,140200082071730),(1294,3416405),(1295,2892117),(1296,3514721),(1297,2892097),(1298,1445708813008764960),(1299,2629941),(1300,3449173),(1301,1108009217821393049),(1302,115465033918161135642271766),(1303,9076626847213997539476),(1304,272256469452188417870378876241570945220660),(1305,8302007727800893153481),(1306,999917878962102407),(1307,1720444884831944759),(1308,3137857),(1309,14056914437307206746182),(1310,243207025469734916),(1311,2629943),(1312,855770251199193230),(1313,689132662241525788),(1314,1112492474403037332),(1315,828748653367820424),(1316,977380085454143540),(1317,8117540287063462060180),(1318,999885439275049102),(1319,4685909891720541683732),(1320,136905774579798),(1321,6198795141428650868776),(1322,136903694672041),(1323,1116976830227316788),(1324,9371635122109512581172),(1325,262470492037476332793191841836),(1326,1121531561642467481),(1327,59243416400319521383055493),(1328,9076626847213796270215),(1329,846777897163399315),(1330,959370087072440467),(1331,89464348029142593159110694),(1332,7933005284632488460420),(1333,1148553160883421371),(1334,1121513417351659673),(1335,990910129817165977),(1336,262468981064678267941168398340),(1337,6789163013784072249489),(1338,855785096552456327),(1339,31435650338658765123092488),(1340,140202229817554),(1341,972863841443676296),(1342,3121509),(1343,972890232944377992),(1344,105015844151461),(1345,3416373),(1346,101716168220726),(1347,2793781),(1348,25692699239112873404039188),(1349,119310501748822),(1350,119307279974472),(1351,12581165904211053658180),(1352,1607831801718931476),(1353,257522057164249056065618214932),(1354,3579051200253008281620),(1355,936844940499099788),(1356,1031414481265795092),(1357,103915594285212),(1358,1878047778421514260),(1359,15643221817860978671645),(1360,3514709),(1361,101166412488840),(1362,1031441426146336915),(1363,8302007697010741903496),(1364,123709555400902),(1365,3383655),(1366,13171443699621292458022),(1367,1720444883154198590),(1368,116010826260646),(1369,1148518522441482393),(1370,1819512527466643500),(1371,8523224521153614774407),(1372,3579091736498885148704),(1373,9224371956933029240979),(1374,828757450534715528),(1375,115465033918152339079282710),(1376,968375087236792486),(1377,118209849352246),(1378,279253417023815712),(1379,2531450),(1380,67073766359060),(1381,136903559987286),(1382,1121513960731238432),(1383,3113087),(1384,486444290798141513),(1385,4685909891720340357152),(1386,9076816019291618558130),(1387,7969952819276588228756),(1388,67073766473764),(1389,972895731307806868),(1390,1121531560635736217),(1391,7933005263191407755409),(1392,113260906021007),(1393,762642399162034643079933607977),(1394,69822679760934),(1395,136903425769556),(1396,8301940149613870915732),(1397,1121512867863625780),(1398,16711352446),(1399,136901613240372),(1400,9187383865151929393300),(1401,1396185707164614694),(1402,1724930340168548422),(1403,571987392601571360),(1404,274854729019115366590001463342),(1405,8523333664),(1406,65288783422205409042309253),(1407,1144034165945630846),(1408,9371954918370892693659),(1409,76775054650753708889211022),(1410,1031448573777617060),(1411,3375226),(1412,9076816018191502762162),(1413,169330361147412),(1414,972890232944361608),(1415,972894631259349128),(1416,2809978),(1417,999917878962200759),(1418,572010484829167686),(1419,572010484829143110),(1420,125909249663172),(1421,257520848090832965900827885576),(1422,31435650338658765257310216),(1423,257520848090832965900962103304),(1424,187470289600532),(1425,38387896201690914952200230),(1426,31133566489239492303028265),(1427,8449437548707872874653),(1428,1396149973036736550),(1429,25503309946),(1430,3449129),(1431,107598235332395619655786537),(1432,1540282755446382662),(1433,9371945888628964851854),(1434,9187509997278986576008),(1435,1860040527677186103),(1436,3579051200253008183313),(1437,67076719362077),(1438,279252317310844960),(1439,279252317310812180),(1440,67076719624224),(1441,1148555905367113890),(1442,26297162157928486757777430),(1443,257515709381291302889053274120),(1444,135254628827351),(1445,1531279404348096585),(1446,1396149973305188390),(1447,7261669664215086706823643070251028),(1448,208930026987540),(1449,999903583431557277),(1450,9076816018191838306482),(1451,2793594),(1452,67075914219588),(1453,8412616116498780954676),(1454,945824577910286286126261583916),(1455,1878068120661958733),(1456,2629754),(1457,69823149506592),(1458,6789190041979644485765),(1459,77075957791451526288654493),(1460,186926976639044),(1461,846777897297813668),(1462,29319402933507811283566600),(1463,1144002826306830352),(1464,8781690619463803961513),(1465,186926976639058),(1466,1121496924677243028),(1467,968371786755506323),(1468,46732801359901),(1469,118209647976595),(1470,136901278285876),(1471,886458763938104537795170590758),(1472,5704671252),(1473,851279847053607069),(1474,14093884496543895789647),(1475,9224371956933029675165),(1476,1148538865957093533),(1477,9150598491985956929693),(1478,9150485850311178772565),(1479,7379454324941129851014),(1480,828761849185280148),(1481,1121499673590669476),(1482,140200014946457),(1483,1720444882952634419),(1484,1148555359906676919),(1485,75263454586813207378845748),(1486,3113011),(1487,1148553160883396798),(1488,27985092628),(1489,9187383865151728066708),(1490,1121531561441304760),(1491,1031448573777313925),(1492,8523276320),(1493,89464237222577360865640456),(1494,8117414157133615890579),(1495,62870636653085369849487502),(1496,28723027988),(1497,7674624745369370738828),(1498,8449599696438547423365),(1499,1121500773102272665),(1500,9371909852130196578344),(1501,9224480046622218576019),(1502,69825498693664),(1503,69825498636320),(1504,945853788819980435),(1505,107598235323386772274356229),(1506,9187442417990170476576),(1507,999887088743768206),(1508,1121495266953166880),(1509,176478126473248),(1510,436893148481191968),(1511,175924612169745),(1512,2109625644956453574011460675485704),(1513,12618144960200965808201),(1514,7047484998006233858196),(1515,549486988999696413),(1516,1121531561441165465),(1517,1121531560635859097),(1518,1121531561441042585),(1519,968391031027835033),(1520,8117553784115428565140),(1521,124825649627337670324174870),(1522,972878685320454165),(1523,972878685119127700),(1524,67075913981981),(1525,67076719624221),(1526,7674638264415596716168),(1527,1616862093402554430),(1528,1121523316177813670),(1529,23958863980),(1530,69824693288980),(1531,257522661627167870579594543126),(1532,9076694401758298259591),(1533,314470321470415540720478142508),(1534,886458763716739087169086742566),(1535,1013428676904648840),(1536,1071983720276615343),(1537,7969822193993922060423),(1538,3800421139085892173844),(1539,4501473983878291365929),(1540,9076870067985174544455),(1541,210019539738718),(1542,972878685320454277),(1543,136904701575352),(1544,1040432681274720431),(1545,1072180899449401205105204060198),(1546,9224227824150620029085),(1547,1108009218291196117),(1548,1108012517093875847),(1549,7969952822025031950489),(1550,1022420481855627428),(1551,1022418282630906004),(1552,13208332683068834390054),(1553,1067447680156934276),(1554,1148548762367180966),(1555,1013430327178879174),(1556,99135754491495030840434705),(1557,1040432681274720391),(1558,2109625640725028683870277619466262),(1559,999903582626250897),(1560,7674638256168252801159),(1561,8449437547608159715461),(1562,1107986675685302447),(1563,13208364209916567396390),(1564,1040435979876753589),(1565,8523368653936024158343),(1566,1148541614534877394),(1567,101167351193639),(1568,16644841598),(1569,9076816013242291151026),(1570,238048428556320),(1571,999900284628361376),(1572,9408668240540769550498),(1573,8301827554674377588872),(1574,66497856797758229383905413),(1575,136903627710648),(1576,136349105922089),(1577,99135754595085519187116040),(1578,6494006103054195196039),(1579,1148554259388285132),(1580,954848893111279751),(1581,125909249663177),(1582,1108016365720871110),(1583,7969952822021810364549),(1584,210015244632126),(1585,4686022487209387999264),(1586,3800484190580992712726),(1587,125355601207437),(1588,1396163717401862163),(1589,9408956492909435797708),(1590,1026918033095172228),(1591,53331683049504),(1592,108202698242201285109932073),(1593,8117540287063797440669),(1594,136354408882380),(1595,11437229051169969717255),(1596,136904499511396),(1597,74961075566961964667256977),(1598,9150580475938649784477),(1599,76773025234156882953797758),(1600,4624934147632914851794182187778205),(1601,3113067),(1602,118761685901510),(1603,3113019),(1604,9408965508355497582782),(1605,14094753694022032146479),(1606,1108007568553976009),(1607,1112492474403037348),(1608,11437229051170506792998),(1609,69827176415287),(1610,1148547662855405744),(1611,13208337187768711176199),(1612,257522057164172478927826354196),(1613,981897982156013608),(1614,108202919607636519910301769),(1615,1396220891536703526),(1616,13134568226422474448964),(1617,968378385771675814),(1618,210015244607582),(1619,210015244501051),(1620,13208337187768912502791),(1621,905332389907144840),(1622,208915397386285),(1623,175930383753248),(1624,108312969494662),(1625,529900603873446858035872211110),(1626,10920940888539839766533),(1627,1026940575633997924),(1628,208928684482592),(1629,1148555359436914878),(1630,127008023158985),(1631,14610186140833836236816),(1632,14093884496543492988990),(1633,210015244632123),(1634,67707889651730002742575252),(1635,932341890627543180),(1636,65894390187793823386845316),(1637,1711554781082427469),(1638,269902968788186869195566759980),(1639,33551602663459632861003820),(1640,1819512527466668073),(1641,1108012517094252719),(1642,572024229194088480),(1643,3539071),(1644,3416191),(1645,2629759),(1646,4686022487209387941920),(1647,9408947493957323702462),(1648,16644833407),(1649,7969961829224622252167),(1650,1148536116775297159),(1651,6004202366610951594307411272564744),(1652,63473212927221098099327446318045315116),(1653,186923084324932),(1654,1117011469273759942),(1655,108202919607636520111628361),(1656,15348159500319019548710),(1657,1720480069539577939),(1658,8523368657784785150088),(1659,136354073288905),(1660,68916741670855888258367620),(1661,8412688192242479177875),(1662,8265136754348713410696),(1663,572010485298741280),(1664,136902620463176),(1665,6789194547778630656133),(1666,564566552341255224669725327508),(1667,2941239),(1668,1616826354777866278),(1669,122408425186410819356295234),(1670,119688342092277903713206338),(1671,38387195238940657773371433),(1672,6789226070776663449735),(1673,1121517267924459668),(1674,262463237744567271133242507268),(1675,77078245480477032680317118),(1676,279253416822439958),(1677,972888033585143944),(1678,7969930301278451204229),(1679,972888033719361671),(1680,9076770979996205965513),(1681,68916741666347340694356100),(1682,1108004270019092678),(1683,194069507112980),(1684,972891882211819653),(1685,68916741666351189388239046),(1686,7969952822025031950483),(1687,1585320400316342304),(1688,69824827531284),(1689,3579091735399373209620),(1690,8523395679932774629508),(1691,210015244632158),(1692,64382089111547529435299997),(1693,6493974569610130817159),(1694,972891882211311687),(1695,871608923411475773052359835680),(1696,136904231075936),(1698,41375994352604803378990231624279425150),(1699,54504960150234700186573878032471719942),(1700,1396172513025081391),(1701,11437445226701466550279),(1702,1765480330611507246),(1703,7674638256168252850309),(1704,828759099801927719),(1705,1148538315999994054),(1706,17613609726801645310645872814238875652),(1707,1148553160413692102),(1708,140204444541154),(1709,16846110911),(1710,8191282198221545406598),(1711,65289410679069454651039877),(1712,1932090974889607188),(1713,136904097587413),(1714,40878426359450087458638502489129951380),(1715,125907840303268),(1716,3137658),(1717,3137663),(1718,8523595838),(1719,53332622860320),(1720,980480550969046753614878007362),(1721,7969961822626411634854),(1722,63778253305456582278062212),(1723,609136020532996765652469997702),(1724,74357424381469331744686214),(1725,9187514495383337762963),(1726,972878684850626696),(1727,972878684850626695),(1728,972878684850651145),(1729,436900846740176918),(1731,68915560935102388437680260),(1732,62870636653085369849487496),(1733,990912328840544404),(1734,125909249466541),(1735,6198813158030546354216),(1736,1121527164602957921),(1737,1121496924476006553),(1738,31133566520765790011670601),(1739,129757876101284),(1740,4685936918815998386249),(1741,6789122481387425898629),(1742,129757876101316),(1743,127008962543725),(1744,450660955346235410771977764998),(1745,732917934022602852660360282120),(1746,1121527164602982497),(1747,12654934865557425012774),(1748,1121531561575522488),(1749,31133566480230643780583444),(1750,1013430876867567764),(1751,1531279404348022804),(1752,436899197472735254),(1753,9224493560170953719986),(1754,169328482099220),(1755,8301827550826086908040),(1756,990910679573217413),(1757,229253879316548),(1758,1040432681274720425),(1759,12655038445049581330454),(1761,3136315825087020679188),(1762,8117540287063193264261),(1763,9076870067985174880457),(1764,1148544913740783817),(1765,8449455562006065258644),(1766,140202162692249),(1767,1121531561642483865),(1768,8302034753247350743200),(1769,1387155418031472669),(1770,31435650307130816536387592),(1771,1040450275608510662),(1772,8449626707038980866180),(1773,7969898764534040174740),(1774,8449581680390569533588),(1775,8523409190731657060485),(1776,2924853),(1777,1108004270019068111),(1778,75264155684704446714396840),(1779,972888030699487377),(1780,9187325324955051303060),(1781,828755250437587089),(1782,972894631594926228),(1783,828755251309977736),(1784,1441185968370745361),(1785,210015244501047),(1786,8449559153044570308740),(1787,15385134050509878386741),(1788,8302007727800557535380),(1789,999917878962151559),(1790,69219342056134121580953732),(1791,71637304344289428509073540),(1792,1108012517094187174),(1793,1720444883154165815),(1794,122056528617487),(1795,972891332455989384),(1796,986407079945396372),(1797,8523368650087397916807),(1798,815235655193903188),(1799,68010268698602297154412704),(1800,69520023849408354581545094),(1801,990910679572709523),(1802,127008962543780),(1803,8302025743848535875744),(1804,1396185707164614678),(1805,1108007568822436055),(1806,69824693051421),(1807,1040449724912705683),(1808,75264155698215245596508328),(1809,564565947324812474809859645588),(1810,1720444884026662999),(1811,1013428675763445908),(1812,7969898764533436194951),(1813,8302007711854417354900),(1814,125907236135081),(1815,131407009300676),(1816,972885833756647557),(1817,7969961814929762754695),(1818,136903493345433),(1820,136903627563161),(1821,136903694672025),(1822,136902688039065),(1823,131407009300644),(1824,68916741666347340694462600),(1825,7969898764534040232089),(1826,8301863581822666047624),(1827,98967322140813),(1828,8080619758073603588243),(1829,125909249400996),(1830,140200014921894),(1832,8449626718586067517589),(1833,1441185968773398545),(1834,65289853509024612403519621),(1835,9408654726442077364369),(1836,1121523315238314168),(1837,7822126636516986896468),(1838,8301958157414907936913),(1839,1040432680737775752),(1840,1121523314298650777),(1841,140203236565190),(1842,1148539965468762310),(1843,140203236311206),(1844,8707894651362471149736),(1845,71335072983966311997833381),(1847,15089819494550180372486),(1848,119860593524888),(1849,117110136324243),(1850,67103426629303556788863118),(1851,93702007797182400056147986),(1852,941353488532947080),(1853,9187591054926460166291),(1854,6789217068525815013509),(1855,5030592243528567713122289458512017),(1856,1013431976379072665),(1857,14564368470),(1858,12685050031),(1859,871608318874778997689204400134),(1860,27649359920),(1862,950360688592978068),(1863,108205022536460922799185993),(1864,9187437930889862357145),(1865,69218825511269061470101669),(1866,4686022490505305563183),(1867,1067469673342738564),(1868,2531455),(1869,972895731307823287),(1871,1117003217700716560),(1872,9150490364358582894632),(1873,67103426624814250611327118),(1874,1396163716931960851),(1876,7969822201690503454867),(1877,69822679785510),(1878,215421516141055859897210675204),(1879,999917878961823879),(1880,999917878961578119),(1881,252563344724350999821138575364),(1882,2576128491667288936085707345477676),(1883,1022438075987951764),(1884,6789226074625289691271),(1885,1121532109115932726),(1886,136903760986196),(1887,1116979029519540358),(1888,2150145887743171664255145149112326),(1889,17614096561584327188257083268694155310),(1890,8412679160296561352741),(1891,7416419876731041906841),(1892,76775497444674020832575662),(1893,130855843766437),(1894,6247229765881803170348101124898822),(1895,29319808824936074953621524),(1896,614083548268970821759007924370),(1897,136905774579814),(1898,69826371133527),(1899,262470492037476332790507159556),(1901,14906410421715883860000),(1902,99135754568063921825587268),(1903,999917878962176183),(1904,999917878961954963),(1905,828759099802173573),(1906,47834460495901),(1907,1107986125795221657),(1908,116010960257179),(1909,67103352950413652806238343),(1910,549710667369995835211026317444),(1911,1040455773166313607),(1912,19949194611138482535448580),(1913,119687567288493311217205314),(1914,9187334333253415149730),(1915,8449433044008532385925),(1917,990909029500002437),(1918,107598124516805045628854313),(1919,963883583378350217),(1920,89464348029142593159110664),(1921,7969952807730373984409),(1922,1108016365720846471),(1923,4685909891720541708343),(1924,11437445230550093045801),(1925,229251865813028),(1926,163281168146468),(1927,3136189716049103593478),(1928,954875284611965077),(1929,129757741858853),(1930,1035945575865442471),(1931,6789163015433608175749),(1932,12617996332616565317651),(1933,67103426665348848495566983),(1934,67103426624814251550908551),(1935,14647106653327127003140),(1936,9076770979996205637767),(1937,534850247008262335703626612870),(1938,1035941177416278183),(1939,25502253115),(1940,1819524075560099884),(1941,124826276812127629019258942),(1942,20737146928),(1943,8523276336),(1944,11879309367),(1945,56221839829148782371831961),(1946,8117540287059636330629),(1947,7969700589106596290695),(1949,13208422760010325221414),(1950,119989097627488584571437060),(1951,14610298722576773791788),(1952,96725502829749450922336293),(1953,945856537599049875),(1954,107606942200102011332534308),(1955,1441205211233591313),(1956,999908529421893767),(1957,7933005268139679883412),(1958,119989023840511190087385094),(1960,14094852773211485651023),(1961,4665484110048257434146167671890056),(1962,846840451219166216171825692679),(1963,1720444884832075831),(1964,175925082054695),(1965,1387164214124421140),(1966,14905446623357811671084),(1967,1013420427345821841),(1968,9076838540037124972679),(1969,10920940892388331790341),(1970,1387137825308483604),(1971,123315119627687931564097602),(1973,891803995416363143),(1974,1148522370866495654),(1975,243207025671061508),(1977,25501999173),(1978,8781505959233355653262),(1979,25502253107),(1980,1711567976228495404),(1981,140203236565158),(1982,99135754523020228232028167),(1983,108202919607636518030991401),(1985,14905446627756328017964),(1986,981897982156128310),(1988,1013420430231675033),(1989,125909249401001),(1990,8458527406012527060337071401091078),(1991,8032096676863346030010875498766402),(1992,13134568226422474448932),(1993,1148522920823586978),(1994,67103426701361150826791047),(1995,208927879241764),(1996,53175367061162517051377537936527605766),(1997,12617964804669790674951),(1998,101167217795220),(1999,13134550211474074664996),(2000,810733705034899477),(2001,88520954478620),(2002,88520953921552),(2004,1040457421158785193),(2006,8264848494286016135264),(2007,102266461036706),(2008,6862949995027451101320),(2009,14315123785353289572356),(2010,1031427681043259561),(2011,105015642783906),(2012,7010550964266418249873),(2013,549711874340253388804025647251),(2014,815235105438089244),(2015,1013420429426368665),(2016,1387164214124494893),(2018,1040440377923264681),(2020,67102135280663800927486109),(2021,8301940157860208124039),(2022,67103500276666613709832339),(2023,8523224517304988532871),(2024,1648378493358686271),(2025,1878056575655624781),(2026,55616233018501828744486933),(2027,4645221503857792689093037780107421),(2028,828762948092846182),(2031,9187491959789122166932),(2034,12080627764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752651,get4 s2752651 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752651 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbcc4e285f11a01 0xbce518874104fa 0x17f41d6863913c5 0x24bc0f68c1f0bfe) (w 0x2cd22f8c1090996 0x235c60f883300f6 0x26140d581ed0c36 0x6ac2f448398212)) (q (w 0x20e4783895f03da 0x2d946a245e98212 0xc1c5c1835f05c2 0x20e60848f9d0616) (w 0x17a441c81ed18f1 0x9f40c785f10dfe 0x23846e545e985e6 0xf9c5a745f183da))) (q (q (w 0x3f3c12b89310402 0x20143e9806f1556 0x17c4072810d09d6 0x249c49781ed0c36) (w 0x3c1c63c48398996 0x257c37f88d7930a 0x2fd44cb45f18be2 0x17f24e2c4cb11c3)) (q (w 0x1a2c0e14a319d2e 0x139c37d89c50a26 0x235e46b895e8387 0x3f3c12b8e8f133d) (w 0x1be44b387f300de 0x13ac3e98aab1532 0x4340e188d71a62 0x132c2f880e501fa)))) (q (q (q (w 0x9f417985e91072 0x3944e241c3831e 0x151c37d81b30282 0x20e40e181ed11ae) (w 0xbcc13e818f0bd2 0x4245c1830a8387 0xf7e22083de85e7 0xa847208055045d)) (q (w 0x21c7638257060e 0x2b74350868f0a92 0x261c5698ed28bd3 0x10ec1d68a930bb6) (w 0x152426581b30cee 0x132c470819f0d42 0x388c0a280e50d3e 0xf7c206805504b2))) (q (q (w 0x7440f58d2307c2 0x1a3c3508b350bd2 0x2b7404385490d16 0x63c28184e70386) (w 0x2a845a541c384fa 0x2d2a2f8c8110bd3 0x1247594839943e 0x17f401c8e9691af)) (q (w 0x1a3c18388e18bfe 0x83c18d49c58d16 0x1af4649431b87da 0x221c569c58f1533) (w 0x70c449818f169f 0x70c13e8aed0e82 0x9f61ba89b48387 0xc2c16f81e504e1))))) (q (q (q (q (w 0x11723a0cb83060a 0x1be44cf445d858e 0x31e61bd891e96cb 0x247c63c8f0716f9) (w 0x70c487818f1212 0x1ae434f8920831f 0x324e0728bf498f3 0x1bec49081b315e2)) (q (w 0x67c5a046fb8996 0x2bc62c786bd028a 0x247a547ca8f09d1 0x1bec48a8af118f2) (w 0x70c48f8a49010e 0x70c442818f081e 0x70e37e898c831f 0x28147cd46fb9352))) (q (q (w 0x1b42502c4cb1696 0x2a3c550867b109a 0x292631d83bb09d2 0x63c507833d1139) (w 0x11643db4af18462 0x1f7442784e90da2 0x340637c891e98f3 0x8c40c78a0f1109)) (q (w 0x3f44a9418f95e2 0x2e2e2bc8b8a95e3 0x350e32183c70c05 0x315a6a2c2df04e1) (w 0xed45474c578b6a 0x36161538e00951f 0xbb26e0c5df1ab1 0x1fbc3ef87e1143a)))) (q (q (q (w 0xbb62ed83b50996 0xdcc18a8dbb0f0d 0x3ebc65947df85a6 0x3f1417189cf091a) (w 0x2cc2659c21d1b7a 0x16541f18df313b2 0x1bf45c689a893b3 0x2e347df889c971b)) (q (w 0x132c3ef4dbb932a 0x322e1ba8c8a8fbf 0xb4c1d680e51b85 0x2a147c481b915d2) (w 0x2fa445c889d150b 0x1bf44d486bd0996 0x26546dd818f171a 0x21c0dc814495d3))) (q (q (w 0x2e364b285b913fe 0x2fa6550884d0db5 0x10326ddc3e10a0d 0x370e21b843b090a) (w 0x10aa71bc64d0c2d 0x1bfc5744e4f843a 0x239c7dd88e495d3 0x34440f48fb691cb)) (q (w 0x3ec083895314ea 0x173c2e488e711ca 0x3ec71345c98372 0x22e40dc85c91da2) (w 0x2af22e4c6bd17ae 0x10be71681e9085e 0x2ba40c785c91139 0xf1c21a45c99882)))))) (q (q (q (q (q (w 0x3a8402980b90022 0xcd444e48e592a6 0x1fbc3d745c98b92 0x164c3e189e50f82) (w 0x1e1c3c683af0b2a 0x132c18a87df06fe 0xdfe1b986bd05a6 0x35a3d7ca831f19)) (q (w 0xc541778c8706e2 0x1e3c39089c904f6 0x1f7e16987e90fc2 0x2af63d187211f31) (w 0xdfc092812319ae 0x3e321bfc2d306e6 0x34463f487e10e42 0x8c44b2837f1881))) (q (q (w 0x63c49b89510bc6 0x22745428b8c9cdb 0xb4c5bc88b90996 0x39b4207818f126e) (w 0x277a2e4cae90b92 0x3bd2542c7811542 0x1bfc2e44ae99f6e 0x2e3634585fe8b93)) (q (w 0x39bc3da8edd087d 0x154c50285110d7e 0x28162658a49076a 0x144417785ef0db5) (w 0x39b61698a831392 0x80410e8c211339 0xed42888817142e 0x3b2c2718cf69d17)))) (q (q (q (w 0xc9c37686f10d3a 0x17840f3895305ca 0x21c1928eb904b6 0x8e41648e8b12ca) (w 0x265447383350d56 0x129e0d384a6864b 0x39bc2df85bd0f9e 0x1d544c989ad0b12)) (q (w 0x1bb607980eb0996 0x26dc18b847d11ad 0x2cc23aac4cb0a16 0x1c2c3d88ef31d0e) (w 0x1bb43aa81251cde 0x205c07580f3140a 0x1df43c387e10ff2 0xc9449b82d31cda))) (q (q (w 0x254426589951492 0x26340c7889d0e02 0x314c4b243258b92 0x144402c80870f6a) (w 0x38b40f483ad04b6 0x253c11c899d0592 0x2c723aac8e7066a 0x26740d384a507ce)) (q (w 0x9340408f7b10f2 0x6ac474813f00b2 0x140c273840f0a96 0x7bc47247cf931a) (w 0x54c0a78fb119ee 0x8040cb819b02a2 0x1e1c18a831706d6 0x142c2c383ed0f5e))))) (q (q (q (q (w 0x8c426587df136e 0x3ac2f188e712a2 0x2de445c877d01e6 0x11544f147df85a6) (w 0x2af463c48d788a6 0x181c306867b0622 0x10f446b85bd0a0a 0x205c6a486ed0caa)) (q (w 0x20c44d687870ff2 0x4947378d110f5e 0x178c4a882310fbe 0x21c3be80f301d6) (w 0x227426581ab12ca 0x63c1698b791172 0x315c5358270887b 0x8642138d431c5a))) (q (q (w 0x195c7bd8e63048e 0x4fc21e899d0d4e 0x259404381ab11d2 0x2de407288b90f9e) (w 0x1d5449b82d30efa 0x1c0436e889d064a 0x140c27388e7131a 0x24e2123c5c9031e)) (q (w 0x265a192c92f065e 0xc94783877d140a 0x163c2ea43258996 0x21c7ea8bf4884f) (w 0x1af44c382ed12ba 0x23644c2898f1c9e 0xbb61a084cb0a06 0x319421ecadd12cd)))) (q (q (q (w 0x23ac4cb8e4f133e 0xd0428182ed084e 0x3f5427542ed8d4a 0x212c4ae8a29010e) (w 0x263c35e8acf0aa6 0xd040c784cb130a 0x327414e8c208bab 0x393c76e899f14b6)) (q (w 0x18f447587b5102e 0x1af435f86c10a22 0x154c1da8ad10cf6 0x1bb62658a490a06) (w 0x11c4258f0f0e45 0x1c8e2658b15159e 0x1a9444486ed0879 0x175439189970682))) (q (q (w 0xbb60c7830d05da 0x1f0c17785eb0da5 0x257221eca831392 0x80412c80870aa6) (w 0x1e1c1c88af3056a 0x1af41b9843d0f36 0x24b44c2898f05a6 0x3943be443d8996)) (q (w 0x152404381430bab 0x1c8a376c34112ce 0x163c2138acf13d2 0x22240c783250dda) (w 0x17240c782ed087a 0x390a176c2470682 0xbb2192c95d0a86 0x30da176c2470df2))))))) (q (q (q (q (q (q (w 0x1724449443d97de 0x1c8c213475585da 0x63c1868aed0e47 0x21547018aec8f87) (w 0x63c3e188871cda 0x91c1768755112a 0x1d565fc83a685db 0x374a3e1c4cb1b29)) (q (w 0x1f3e169814b150e 0x161c1d68c471fad 0x270c514850709d2 0x2b3c422884b0356) (w 0xf9c45888d90996 0x295419b89ff17ae 0x10bc57447df8d7a 0x393c4c387df0a9a))) (q (q (w 0xcdc28184e7131e 0x63c37c88d914aa 0x10be2e4824705da 0x14442ec820119e1) (w 0x7a41d685fd04a6 0x2ba41648e2d0c8a 0x259c659899f07ce 0x1be419b850311d6)) (q (w 0x91c17686a515ba 0x63c217830d0e46 0x17fc1e7882e8fbf 0x286c53a869905ca) (w 0x220411c81e9070e 0x1c8c3ef854d113e 0xcdc186850309ce 0x91c176842f14aa)))) (q (q (q (w 0xc92217c18f0b92 0x2de4118837f1f46 0x178c1a08d4105a6 0x17244968893031e) (w 0x10bc38d82ed048e 0xdfe150822e864b 0x216a2e4c7231271 0xdcc7018045157a)) (q (w 0x3ac1698eab128e 0xfa43d747238efa 0x12942e28b1d0ff2 0x4f443d8059034e) (w 0x1bb445d81ab1bd6 0x1df407280eb0e46 0x132c2e482d30f9e 0x1be41a0871b0462))) (q (q (w 0x2bb22e4c18f0bc6 0xc942e488870e46 0x63c118842f0e36 0x63e17685e3048e) (w 0x1902123c0590289 0xeb46cf42ed9046 0x10be1c08b52864b 0x30822e4c4b110d1)) (q (w 0xf8421a4641902e 0x1c8e0a9817c8ddb 0x94a3d7c387176d 0x3b5a3efc1c90396) (w 0x38da411c3ed07d6 0x7420f48d787c2 0x23a605980cc91cb 0x251e10783ed1689))))) (q (q (q (q (w 0x3e0a4a7c2d31c31 0x394c3b8499386da 0x27a6700827093c7 0x3edc196869905c6) (w 0xcdc72749ff8d5e 0x292607888ba940b 0x251a543caab077d 0xfa45a24947824a)) (q (w 0xf845a24b53840e 0x1854309820117df 0x30de029840697f3 0x199424884951665) (w 0x199641c85bc892b 0x2a1a41cc4a51851 0x17cc40988090ece 0x202616985db03b2))) (q (q (w 0x2a4a461c8c30acd 0xe741db4a878d06 0x210e7b28842876f 0x185a614c64d1b21) (w 0x152447a4c538cb2 0x2dc1384c799106 0x32763128994816f 0x17fa678c07112a5)) (q (w 0x2a8a688c3cf03ee 0xefa466c8cd010e 0x27043b1881b1786 0x7642ed87870f16) (w 0x16744fa4aa385a6 0x314a6cac19b0326 0x196457f4c5387ea 0xb145f64d9f8cae)))) (q (q (q (w 0x33c603e8cf097db 0x3c226e3c6591b8d 0x2a8e1b986211546 0x2e5a70cc6211f21) (w 0x2bdc1c98b979472 0x9fc2fe4e2d86e6 0xdbc5fd4e379cd2 0x3e4a721c6e50dc2)) (q (w 0xf9c68743818702 0x393e66982709a1f 0x5ea729cfb70335 0x3edc41d4e6d851e) (w 0x3a1e24e85c29077 0x502745c3390289 0x1f847aa4e8f8672 0x3a3c4964e978ebe))) (q (q (w 0x1c45e087f29d3b 0x3a860d5813f00fa 0x3a9e0d38de710f5 0x374a759c5ad1935) (w 0xb8c5db4ed185a6 0x3d8a76ccfb704e2 0x74c1774ef98ece 0x2e5e5cb8b3e9e73)) (q (w 0x386070856909c9 0xd76171876f06ba 0xb4c1b98f2d05e1 0x1dbe03489528ad3) (w 0x396a5a9c12516a5 0x16a47324e5b8216 0x2c4e2948b129ccb 0x29d277bc2dd1ded)))))) (q (q (q (q (q (w 0x18845974a75866a 0x3b1e1a08ec6965f 0x148a75cc3351d71 0x1abc6694523835e) (w 0x29c61d08a7099a7 0xb3a07ac88901e9 0x222477842cf8c4a 0x2d9e5c18b669de3)) (q (w 0x28ba3a0cf9d0e81 0xe743db4f2d9f3a 0xfbe1cf83ee873b 0x3e5234ac68f0d29) (w 0x198424a47b7801a 0x208e1cf8822892b 0xc3a18dc1250635 0x6ac156430f8d7a))) (q (q (w 0x3b3e2688ece855b 0x2022000c0010421 0x7641df42118c42 0x20266528b5c877f) (w 0x11725aec61f19dd 0xed4592445d835a 0x1a560e68694964b 0x3f323dbc4490f6d)) (q (w 0x6dc0a34ca581f6 0x3d3e37f892c99df 0x3da61a08337110d 0xefe5558763077d) (w 0x3f224f5c59d13d5 0x2bc2617cfb7185e 0x6cc7138c0d1c52 0x1f4a578c5450662)))) (q (q (q (w 0x182a609c7dd1826 0x132c6994f719a0e 0x3e0e0a981969f03 0x21f25cbcb970725) (w 0x20f43af4f87834a 0xb745c88c489f1b 0x4fa7c8c8e70662 0x188c6164f9380ea)) (q (w 0x3c44534c2d8412 0x3e7652489209f2b 0x2ff2240c4811665 0x1fa43f2878f1036) (w 0x206e0a7817a8fcb 0xf6a5fec3ed1479 0x385a212c42508c2 0x1a6419344ab8956))) (q (q (w 0x39ac6cb4e178d16 0x5742b64e6b8bbe 0x8e619a82389f4f 0x1934196836b0dcd) (w 0xf8430c86170d32 0x1abc4e189e7135e 0x195c6124fab8b1e 0x30960e581cf11d6)) (q (w 0x196c72f8eff16e1 0x189448b4b7184d6 0x13745e04e5f91da 0x12ce25985d69f63) (w 0xf5c5d380370a01 0x7340e583289f77 0x20ee357883b1f7f 0x3f0e04b81150305))))) (q (q (q (q (w 0x16947e2c0b30335 0x3f362ef8b049f8f 0x3324fac9f50325 0x3f3e059819b090e) (w 0x181419b8fd90855 0xa8c138442b843a 0x19344e7832c9faf 0x19f44de86e106d6)) (q (w 0x279c357858f1f56 0x3f6623083dc9f57 0xbc27d5c21d1f55 0x40c5d64fdb85aa) (w 0x3f7615f8242975b 0x113c00880150749 0x20b27f0c3d707a2 0x1434516893b08fe))) (q (q (w 0x142414f89bc88ff 0x35a14fc47f145a 0x8ea06bc1d903a6 0x1e2455f423b83a6) (w 0x163c1b9894f1b7e 0x270c4f3829e88ff 0xe4c1b78cd0853f 0xb4c06b47898732)) (q (w 0x3da06bc30d0e36 0x1cbe44487030e5e 0x7440ec8fcd1129 0x24ee2698f18905b) (w 0x1422516c68505dd 0x2afe3978f6f09a6 0x20ca6cac0ad1b29 0x31a6dfc0ff021e)))) (q (q (q (w 0x49463b4f19815a 0x20f43b082f698ef 0x3f8e07687108ec3 0x25c27f3c341181d) (w 0x3b426a4fe985a6 0x64c580819a89ab 0x1a72580c0b11f9e 0x32d40c24fcf89b6)) (q (w 0x386440987670e42 0xb4c31081d90422 0x1a9475d42118412 0xc5c3408f709c33) (w 0x356446e4b45968a 0x8246104ebb839e 0x3fae34f898e9ee3 0x1db2227c44f0751))) (q (q (w 0xb140154fed893e 0xadc1cb4fef84c6 0x3f760308fdc9fe3 0x3fc2015c0b30055) (w 0xd3c0c94ff186ea 0x3fd616282709fe7 0x1cba7fbc0e505ed 0x14fc27c4ff99276)) (q (w 0x14fc6ee4ffb8796 0x4441988a2e9ffb 0x4006034813c9fff 0x279c4e1847b0b85) (w 0x3fbe0588fee88f7 0x1b82801c2bb0731 0x11c1f74fd19fa2 0x2c021f7c5070a12)))))))) (q (q (q (q (q (q (q (w 0xcc47965005858a 0x4026011872ea00f 0x3cf26edc53f1bb5 0x2d744cc4f3d8246) (w 0xa746a6500b8c56 0x402c5ae8c210eda 0x12be25788e88edb 0x1fca474c3cb0869)) (q (w 0x73c5824d4d815a 0xdbc102500b8392 0x403e08584faa01b 0x10c25c4c4db1711) (w 0x227a808c43b009e 0x3cf46a5501394b2 0xdb44c9876b0e22 0x31fe07f8c7e9a97))) (q (q (w 0x405625684b90015 0x2aac5f183110c19 0x284e509860a8c1b 0x101a5f1c24f0875) (w 0x405e309861500aa 0xcb2014c1db0051 0x3443975019844a 0x267c1088996a037)) (q (w 0x40760d28b3c8423 0x28f280fc4d11571 0x69c42f502187d2 0x289c4b8485f834a) (w 0x23ba513c1a50732 0xbba811c90706e6 0xc54092875b03be 0x1e3c3908b2918d2)))) (q (q (q (w 0x15842be502585a6 0x60c0bd84630b9a 0x1a1454945cd819e 0x76431283b51932) (w 0x7645f9862c9527 0xc8a316c62f0c52 0x38e44d0462f9e4a 0x196462e4f259266)) (q (w 0x40a669483a4a04f 0x2262815cb0b09d5 0x3b2a792c97d1e4a 0x98c22084b90cd2) (w 0x2bbc0d28bc89d97 0xcfc452837b067e 0x2f261018d5486f7 0x1e3c39080d705dd))) (q (q (w 0x15bc2eb40d785a6 0x16942594d558b3a 0x169424485d68967 0xd5416582708913) (w 0x3f1c05981951b6e 0xd560de84b117da 0x163c5028f2b12dd 0x234475e853513fa)) (q (w 0x69c2e1502d92e6 0x14742d88408a05f 0x1be436b8974a063 0xde4106843c8daf) (w 0x124c02580bc86f3 0x89a025c1971482 0x2f630a861300aa 0xbc421eca110db1))))) (q (q (q (q (w 0xabc1c546d981e2 0x40ce02a832c8717 0x39a281ac3b51941 0x147281bc5fd050e) (w 0x1a5c30e50398d62 0x121400884088c3b 0x171422b8168a077 0x2e262b98b8888af)) (q (w 0x141a81ec3cb0c05 0x317246bcd3711ae 0x20c4874c5d8d42 0x1547bd503f90ca) (w 0x1a6c6f650419cc6 0x2afe7fc8abea087 0x3fe60fb8c1f174d 0x1f2a822c15906cd))) (q (q (w 0x45c6d647cb8572 0x195c37187f29b5b 0x62460150478c9a 0xca44f78e0d1d5e) (w 0x28bc352833905ba 0x1a9446889691d7a 0x1a9452e4a2f8672 0x412616e87ae9d5f)) (q (w 0x412e79587f70b09 0x2edc796836b1486 0x27f416e82eb12de 0x1bfc4b589750b1e) (w 0xce47579049145e 0x8947064a2f8d4a 0x28bc16e83291e5a 0x2e5a517c6a50672)))) (q (q (q (w 0x1ebc4ba81a50b1e 0x24442a38ebd12d6 0xce4193836b145e 0x22b419c8c0f0d4a) (w 0x1a9419482251cb6 0x3b525cbc0e50672 0x1a6472dcd910c9a 0x38ec2a38ebd12d6)) (q (w 0x1fc25cbcae7172e 0x30a469b481b9036 0x1a403a881a9d5f 0x4f4436883b013a) (w 0x25b240dc19f034e 0x18e45d582851b2e 0xe4c36b80591036 0x1e8c3b389c9027a))) (q (q (w 0x22b442d88550356 0xdac1008b3b136a 0x1af45cb83270652 0x23dc75e858f13fa) (w 0x14d446885491966 0x1bfc4b5883b1c76 0xce45738a2f1222 0x1c8457146d78d4a)) (q (w 0x19343358e2510b6 0x1b5c16886991b22 0x25ac517891115ce 0x32cc47b8ebd0dfe) (w 0x14d419c88d10a92 0xe3c12146d79c76 0x2b9a121c2bf00c2 0x1af4583438f8b1e)))))) (q (q (q (q (q (w 0x262c61f8f2a9037 0xce437c89751036 0xe3c36b896f0c46 0xb2468187f08daf) (w 0x29d41938ef505ca 0x28be19c86a511a2 0x3ebc75c8ee30fe1 0x234417282e30642)) (q (w 0x1fdc8168ae68643 0x38ec517836b0b86 0xa1c0d880ce94eb 0x1294436808104b6) (w 0xe3c53a4ae38932 0xce436b88f715c6 0x22b4539886c871f 0x2ba2539c1a5034e))) (q (q (w 0x3c5c3f84a7591a2 0x67c0d28a73115a 0x29cc164838e94e7 0xc84194821b14ea) (w 0x23dc3528339145e 0x27f471d43218dae 0xc8637f896b0642 0xc861908ebd1c75)) (q (w 0x34da1c7c3330d71 0x118476446d78b0e 0x192c33c4a2f8882 0x72c0e7861894e7) (w 0x235435683f914eb 0x10c4790902895c7 0xfe43568e1f0a66 0x2ba674c897095cf)))) (q (q (q (w 0x9947994b0785a6 0x73613781c9039a 0x1d6a132cde111bd 0xa5402280d10046) (w 0x253c20c82f10466 0x1e8c3c787210722 0xb4c755904710b6 0x3c004801306e6)) (q (w 0x8ce46e86bd1192 0x4c40283391585 0x1852137c00f0012 0x73c0e588dd0466) (w 0x1f7a3adc8eb0d46 0x82445e83411e62 0x20dc137875b1d56 0x3c004801314ba))) (q (q (w 0x1be447585350d46 0x7641b9896284df 0x73619f81cc8eb7 0x258e7848d071ee1) (w 0xad42c78f2b1d11 0xd0437f87df11b2 0x258e1b98963117a 0x201435283391f7d)) (q (w 0x2b0e00780090026 0x4c4668b070f8d 0x1f1a466c00f0012 0x258c46683410eb6) (w 0x2b0c00780090026 0x20dc13788d511d6 0x4c004800f039a 0x8cc47548cd8df2))))) (q (q (q (q (w 0x239c35086151d76 0x2b0c46e81cb039e 0x239c0e68837119a 0x8ce0098009001e) (w 0x1a84466c66b0c29 0x73c0e485fd0396 0x258e1048ae491bb 0x1f1c4758b0785a6)) (q (w 0x38f456e86f9100a 0x2e5e00780090026 0x23ac3e38d0f11b1 0x1be41a086ff100a) (w 0x1f441ed8bd91c6a 0x3c0048013172e 0x7242ff85fd08d2 0x83c7cc4b97839e))) (q (q (w 0x1c840698c691e12 0x1b4c42787a30f1e 0x2b0c1b986bd05a6 0x201c5cb869f11d6) (w 0x236c2fe863911ba 0x23240e781c90466 0x73441b826f11aa 0x4c004800f11ce)) (q (w 0x3c46941cd9102 0x17f2007c1cf0396 0x2c4a119c1cf0392 0x14a426c86b12062) (w 0x23261f2841a84df 0x383a469cded07b9 0x3cc00148dd8af2 0x296a561c2d301d6)))) (q (q (q (w 0x3d2c1a2447d88fa 0x3ac7a64b978282 0x32ce24f8a5a987f 0x14646ae848f0329) (w 0x341e37c87f29a07 0x112a6aec4850811 0x16f20e7c1cf0392 0xefc3bf444b9a4e)) (q (w 0x14021dfc2d30ef2 0x15dc6d64d278aee 0x37863448b869b5b 0x1482554c52f1551) (w 0xb4c68c4e0f8b66 0x3ae629384fc9d13 0x13e275dc09d02f5 0x150431a4ec98a7a))) (q (q (w 0x349e29d8d268c6b 0x1ede2d281b30f6d 0x2a3a77ac6c91f9d 0xe5a547c67d0cf6) (w 0x13f278bccd11326 0x2a3c3684f31821e 0x3f40868802951f 0x39160848e449e67)) (q (w 0x3d2e037807b1005 0x1b6a7a6c06d1e31 0x34aa7b8c79b1392 0x27247cb4f9987ea) (w 0x1c745c082f49f7f 0x27245ce897085eb 0x69c5e7471d9506 0x2f3e5418fbe973b))))))) (q (q (q (q (q (q (w 0x13a27dfc6391b2d 0x286650e89c11432 0x150419f8a450d71 0x40a634686b89f9f) (w 0xcfc6c3803b09fa 0xbee7e782fb0a82 0x8fa7e7c5412051 0x8240a180590c1e)) (q (w 0x188c528893907ce 0xeb44b386b91c6a 0x267c7e78e911bba 0xcfc0e882fb181e) (w 0xf7217dc9070a82 0x1a347488ded1bb6 0x183e2a0833f0d72 0x234e2a088d31d21))) (q (q (w 0xbec0f681eb0c1d 0xbee490897514b2 0x2e92307c06b156d 0x19ac6ce4a598d42) (w 0x376e1ff9026956f 0x227a748c62312cd 0x37d217dc9a905f6 0x12d406350298796)) (q (w 0x3f3c27e502d8166 0x3f3e2a0810f0076 0x259c814d0291bb9 0x824786823ea063) (w 0x411e71a89389e1b 0x7440a180591e1a 0x15044838c0f133e 0x1e6c5ce8b6ea093)))) (q (q (q (w 0x241c07282f71506 0x40c4311904896df 0x303c4cf81d116de 0xbac4838fcf03fa) (w 0x91c7864b6f8a82 0x17ec1e589670c46 0x38d45ec89390d16 0x7e414481d116de)) (q (w 0x3f3c0fe8c0f133e 0x91e2a082eb120e 0x35325b7c1ab0305 0x6c409f80c501fe) (w 0x20c748823e9a9b 0x2e7443d8d4d00b2 0x1dfc54187630f36 0x150448382090832))) (q (q (w 0x3f845a48efe9d23 0x4d460c84950ace 0x1e6a09ac3cb0bbe 0x353443d8b9d1e16) (w 0x24e42a08907026a 0x36746d286b50672 0xa241438e91133e 0x7440fe81f904fe)) (q (w 0x91c19c893905d6 0x12945e58b9c848f 0x67c0d8887b092b 0x405421d46b5827e) (w 0x136c35a89671797 0x1ad6087854109fa 0x2d1610483e71689 0xbc01d86b5120d))))) (q (q (q (q (w 0x26a444f87d5048e 0x51463f8140848f 0xeb41f38b6c8d6b 0x39ec0cf8a51094a) (w 0x1ad45ec887b12ce 0xbc04080870fe6 0x303c4cf805900de 0x264a35ac3410a82)) (q (w 0xd240b24b6d857a 0xaf44c9874315b2 0xe643c0874905a6 0xbdc541879b0726) (w 0xad46a88ea48693 0x21ec42f83990692 0x2a0c4e3879b1afe 0x42c45d82f70ef2))) (q (q (w 0x39407f810f0fe6 0x2f6449c8a510286 0x15040e889a51c6a 0x1bfc4c786b50682) (w 0x211a123c2471352 0x3ae21a4c58d0936 0xdc75c46b589b2 0x227a423c4d90076)) (q (w 0x91e4ba82fb048e 0x14742ad848b1fc1 0xbee35684d91a6a 0x1ab430984910a2d) (w 0x145e2b988ba8923 0x29462bd85730015 0x31fe0648187019d 0x22826a6c5db1931)))) (q (q (q (w 0x13746964d518bbe 0x39ee0a7817c9a5b 0x60a652c1ab1949 0xf0a4dfc17d137e) (w 0x6841cc43c388a6 0x35360ec8d4c9d23 0x297275cc59b1c35 0x16ac7f04f0b8a6a)) (q (w 0x3cc61e68f309e1b 0x2ab27e7c57309f5 0x18842ed8b2f0412 0x2ab41dc83be955b) (w 0x349a556c2d312e2 0xa847b54d278216 0x40560568b031602 0xce4818c5410281))) (q (q (w 0x137408284faa093 0x19fc34287fea09b 0x3b4c3eb8c5c8fff 0x1f421d47d78bbe) (w 0x3b4e2d18eec98bb 0x2ffa776c9b903f1 0x2ad2827c5450106 0x1602828cff11a16)) (q (w 0x2212829c4410892 0x2a82ac1a7207e 0x37e2664ccc907e6 0x2a645774df987a2) (w 0x4166083813ea0af 0x2d2a82dcf711d21 0x2884408505d8d0a 0x418629a8fe6a0bf)))))) (q (q (q (q (q (w 0x2dfa831c0050235 0x305a5bfc78f1032 0x161c5a050658d62 0x41a62018e9aa0cf) (w 0xd6a1d9c3b30b79 0x2dfc42b506b81c2 0x92a5bfc6e310b6 0x41b6309861500aa)) (q (w 0x38a06fc0e101bd 0x159434e40e185ce 0x13f206dc0db0a36 0x136406d84fb05f6) (w 0x376a06dc5df0d5a 0x190c6ce42fb8d5a 0x36a6edcfe10acb 0x3784290506f800e))) (q (q (w 0x41c635885209bc3 0x101a76fc5331dbd 0x386a839ce632082 0x242283ac6a30a6a) (w 0x1a7c35289211c06 0x41e633d86d4a0ef 0x287427580e51bcd 0x41ee2a484cb10aa)) (q (w 0x35d283ec0250739 0x2942394d7580fa 0x41fe1d784e8814b 0x3c627e8cfd10dc9) (w 0x10c1f8508180d2 0x30ba841c41b0846 0x126c2de4c2f835a 0x35426b50858b22)))) (q (q (q (w 0xedc27444d78aa2 0x375e2018dd68aa3 0x421e35882e50651 0x23a603983f711d1) (w 0x193c4d58f1f0f81 0x43c62f4f1f8b1e 0x3cd60878f3498bf 0x2a9a844cdcd1241)) (q (w 0x415c35c4aa78216 0x1a8c6b185872112 0x2ad282bc529123e 0x6d42eb5089853a) (w 0x2e1e2b98b86a117 0x15b2831c00d20c5 0x1c8a06cc4f901b2 0xdcc7a347238ae6))) (q (q (w 0x3c4585814a9e8f 0x1fe450e88010e42 0xd423583da8297 0x22ac084888c9617) (w 0x163c23d508d921e 0xd341408fd688f7 0x12ee25d8f4c9faf 0x5441968ae10325)) (q (w 0x18143b64f4d85c6 0x11042428a728edb 0x1e46161879116e2 0xd646c886991a72) (w 0x2966350833d14b2 0xee42688ca91e3d 0xec42fa89ab0a1a 0x215c4e087851032))))) (q (q (q (q (w 0xf9c2ed858f10aa 0x2392539c61f04d2 0x1142688f1f0772 0x26ac5ae850d0762) (w 0xf9c539861f1842 0x1e1442a89c10b1e 0x176c42b8819063a 0x2041a08dee91cb)) (q (w 0x101c2458d1694e7 0x1abc1fe8f6096bb 0x2b562718ad496e3 0xcb2584c4e31611) (w 0x1abc1118c01055e 0x5462d8406855f 0x342ef88a1091a 0xc12246c4e309c2))) (q (q (w 0xc7e16e834d063e 0xf6c450cdc70029 0xbf42ff85fd08d2 0x177c357835d1872) (w 0x138426e8693000e 0x123430a4ca989c6 0x1abc06e8ca9063e 0x11a445040dd8bbe)) (q (w 0xbfc47085ff0bfa 0xd5c38b81051872 0x37434e835b0d9a 0x37616e85df0d5e) (w 0x177c1118d8d04e1 0x392a18fc0dd0026 0xabc194827105fe 0xc7c06e801305ba)))) (q (q (q (w 0xc221adc6af0bbe 0x12360f985fd051a 0x37418f835b13d2 0xb742ef86af0026) (w 0x9c42728c4281bb 0x238432284490612 0x7dc68885fd080e 0x72c11283a7000a)) (q (w 0x1abc30a86131802 0xc7e06e82dd0bbe 0xe44708b710749 0x177c0f9848d0bfe) (w 0x38ba01cc0dd05ba 0x1a74272844507b6 0x2dc4112832d06ae 0x37416e85df0d5e))) (q (q (w 0xe94717435b863e 0xc7c06e85df06b6 0x38fa1adc03904e2 0xc7c2ef835b03ee) (w 0x38fa157c2dd055e 0x177c18f82af0392 0xc7e805800e855f 0x136c7f08b190021)) (q (w 0x101c19683570d3a 0x363413882dd0c22 0xabc18f85df19a6 0xe921adc6590d5e) (w 0x38ba246c5ff174e 0x1864112848d1962 0xc7c06e85df06b6 0x12321adc6af055e))))))))) (q (q (q (q (q (q (q (q (w 0x184c11283a703ee 0xc7c06e85df0c2a 0x38ba18fc6af055e 0xabc18f835b0796) (w 0x19ac30942af8bbe 0x7dc65883a70bf6 0x1abc2ef80dd091a 0x72c4668232863f)) (q (w 0x8ce35785df063e 0xc7e35784031ec1 0xe941ea86590015 0xe41388b551c5e) (w 0x18643098a750446 0x8cc06e82dd0d5e 0x88e2ef82af063e 0xf540058b551c9d))) (q (q (w 0xe41d381f70bfe 0x8cc06e82dd0d5e 0x88c1ff85df063e 0x73c6fe4039855e) (w 0xfe401c80090392 0xabc18f82330446 0x1abc80c40398bbe 0x198477a801081bb)) (q (w 0x2de40788b80839f 0x8ce7f085fa8447 0x25cc48f8b791171 0x13e42b99062855f) (w 0x38521adc4db09fa 0x177c7f082331bfe 0x18461718a80891b 0x26d434ecbcf10a9)))) (q (q (q (w 0x228637f88930b1e 0x10da466c2bf1d21 0x296a4f4c3a7074a 0xe4c36d829708aa) (w 0x29d665c8c870732 0x2a0622084450b6d 0x238c30a82191705 0x7b447089c51b96)) (q (w 0x502471c33b0bbe 0x9e43694b5593fa 0x151c7454b718722 0x2c842764b798366) (w 0x15bc2ba886889db 0x2e0615482269643 0x3c2a600c1510331 0x18143eb4c398d46))) (q (q (w 0x310e2d190648faf 0x3f1a654c5ab20e9 0x4647fc4d17836a 0x28ce29b8a329b8f) (w 0x2a9a6f7c4e10a39 0x136c5c34aa78a76 0x12461ff8490970f 0x28ba315c62b199d)) (q (w 0x72c5734a2f88d2 0x234e08888d28397 0xd22573c4411f31 0xed450c434987c6) (w 0x333e3108d4c9433 0x1f2a1aac5a506a9 0x188c5a2425f84be 0x2d166f18d648f97))))) (q (q (q (q (w 0x12525cbc533172d 0x97c7614495834e 0x2b0e4448ac284bf 0x231a53acc8314e9) (w 0xeb436d8bcf0c72 0x320c83e48c79392 0x1592641c4e909d6 0x3e8c2eb4d4d878e)) (q (w 0x2f26b2c5b90a8a 0x2f633c86150542 0x1852641cb5f1905 0x1a9c3488b430542) (w 0x37fe25884969bfb 0x177c7d481ed1461 0x10fc2c98fd09463 0x19b412d48319062))) (q (q (w 0x28c447185fd0062 0xcec2ef8fa903da 0x20c67b3883091c7 0x201254dc2631535) (w 0x38be1d383a92072 0x392e351833d1b51 0x1faa727c6bf0da9 0x1c44169827b1326)) (q (w 0x287427480251d5a 0x282c3fc81250246 0x3b0e26585bf1a66 0x8f277ac2750be5) (w 0xf3c2ff4c919922 0x12ee04f84ba9e17 0x2f2709c1031c25 0x184c0fb81ed084a)))) (q (q (q (w 0x36746cb85df0d5a 0x10960d08df0817b 0x25926f8c33d181d 0x13c7694f1f8dfe) (w 0x14bc0d98c0d028a 0x3e2c1384ed39552 0x107a7b0c69905c6 0x3e0a1e1c4210786)) (q (w 0x3e0e2d68f678356 0x3582780c6251e01 0x1f482c4d618d02 0x2a1e5438a889f17) (w 0x2a260a985710ad9 0x3d063c787a31e81 0x2eda7ccc5331bcd 0x114c1ce4fc785ca))) (q (q (w 0x3f461de83be873b 0x26aa6a5cd491a95 0x19ac6cb4ff99de6 0x2fda81ccda52033) (w 0x1e525fbc3ed024a 0x1340624795857e 0x8ac02882cb013a 0x385c1948d931f6e)) (q (w 0xce435286990bbe 0x32c460c8a2ea0b3 0x17f46238ca5019e 0x119c54084611c6e) (w 0x376458583db08d2 0xce46cd86a520b2 0x2aac4d6876c88d3 0x15247454c479386)))))) (q (q (q (q (q (w 0x136c2b78a029963 0x317c0178e8ca0b3 0x16d480a4c5f8222 0x41960d89000a02b) (w 0x13ac26684cf076d 0xb74560507589e2 0x14bc2708c3c9583 0x41f62c38df2987b)) (q (w 0x2602014c0950051 0x1a045a540958dfe 0x1cf473b508f8762 0x1334267843f06ee) (w 0x189453b43778d0a 0x2a3425283b500c2 0x42460d389791122 0xaec31e8f710731))) (q (q (w 0xa3c238864a9ee3 0x9f62c7827c88e3 0x3d5a49ac63b1269 0x424e490864d0d7a) (w 0x140284ac2d91a31 0xb2c7fa509787a6 0x1ae41a088849feb 0x2a6449050998d46)) (q (w 0x221284dc5870b66 0x426e84d89091c72 0x427642d87a31e8d 0xfec66483c9106d) (w 0x146470d84e11aea 0x426c35188c10a36 0x16ec82843c9910a 0x2a3c6f9849f0c7a)))) (q (q (q (w 0x2134490841b190e 0x1be43d189e70f72 0x1f743e987d91542 0x245c72f8b5b1696) (w 0x4264476890b1236 0x1bfc48a83c9121e 0x37d423580c69217 0x1420080530022)) (q (w 0x12644328f23036e 0x107c20d883900b2 0x10061f088ed1182 0x246437c90931b49) (w 0x279c3dc84010c46 0x23b427487d30fb2 0x24541e4890f2132 0x1ae41bd8e1b0dfe))) (q (q (w 0x132428c83e11216 0x244484d86a30a36 0xdc53d43c9a0ae 0xeb42ff8df5005e) (w 0x2bbc1bd890b0792 0x132434b83e10d72 0x4264351851b0a32 0x221482b89112136)) (q (w 0x1104224857c86f7 0x37d40178b048793 0x288423d44018d2e 0x4fa23dc7990f42) (w 0x290c7a38865036e 0x216c59d87a3114a 0x248435e8e0306e6 0x245471a8d011212))))) (q (q (q (q (w 0x22141bd89130dfe 0x2b4c490457d89ce 0x38f456e89090d3e 0x244c37f8915110a) (w 0x380c5be48c186f6 0x242e27487d313ce 0x22964528a4319dd 0x159a48bc1a518dd)) (q (w 0x10da48dceff1832 0x1bfc48a857d1736 0x3372582c37b1226 0x1be449086bd0b1e) (w 0x1bfc48a8b0520aa 0x243c1bd891315de 0x380a582c885141e 0x40fc7f28b5ba13a))) (q (q (w 0x244c57786ff122a 0x2e6e4428a0f06f6 0x15f448884cb1215 0x245458283ad1736) (w 0x283c1bd89130dfe 0x4fa2becaef110a 0x3c1c5ad8a431f4a 0x1bfc48a86f91242)) (q (w 0x2214507837b1226 0x3692485c57d15de 0x137467c84fd026a 0x1a8403a8069106e) (w 0x2d6c488891910ca 0x1bfc48a8f071a1e 0x283c1a0837b1226 0x4bc2078aef0672)))) (q (q (q (w 0x15f44858b7d110a 0x40fc83d88a4826b 0x242483b8b5b10ca 0x1bfc48a8e3b0d72) (w 0x243c37c8921110a 0x15f61bd8913026a 0x243c2be88c111d9 0x1bfc2b589148afb)) (q (w 0x244c09a8c0f124a 0x15ae2be840f06f6 0xdcc631819f0281 0x248448486bd0b1e) (w 0x15ac52186f91c76 0x244c37f8915026a 0x2f1209ac88506f6 0x245409a81a506f6))) (q (q (w 0xdcc4a641358dfe 0x14240128ef086f7 0x28743c289df09d2 0x9cc404885510ae) (w 0xf8c49283e71076 0x2fac4848aef07d2 0x1af42c78f07162a 0x132c37f8915121e)) (q (w 0x14d448985411222 0x34ba1f1cb7d026a 0xdac57d456b8ff2 0x15ae4dd856a8afb) (w 0x407a41bcaab0ed9 0x29f465048658b12 0x390c31e8cad114b 0x187c35e858f11ca))))))) (q (q (q (q (q (q (w 0xf8e1f188849183 0x4d41f185491109 0xf8e04e8bb2826b 0x3a02442ccad1011) (w 0x7e2472c3ff0b3e 0xf1c4458ecb1f12 0x41c7c948ed9a86 0x242e53a85c49213)) (q (w 0x11562de84550da1 0x1c3a09ac135123d 0x1624485490f86e2 0x242a488c1a50b0a) (w 0x1e941e04913834a 0xa3e1478c228783 0x269a3d2c04d045d 0x180c4bc4915891e))) (q (q (w 0x1e3c3b38c909233 0x177c6c6491f8406 0x3074728830a9243 0x269e3469006924b) (w 0x4fc0a080810689 0x31a41b88f3e94fb 0x1d4c3a8873301ee 0xe4a0f1c02303c6)) (q (w 0x40543e44733834e 0x54c0a78271196e 0x236c520819b02a2 0x1d4604f809d035a) (w 0xe044978e03132d 0xf72582c8db1f6e 0x2df627d84ff0a7a 0x2e6e2ce85a5196d)))) (q (q (q (w 0x2ece2d885ab196d 0x30e02780c3092d 0x30c02b84850199 0x15cc5f040c38546) (w 0x53c03487c88547 0x2e6c0d681930ea2 0x25c44a809f1766 0x158c07d80e08ea3)) (q (w 0x63465b82710f92 0x236c05980b1015a 0x25c44a809f013a 0xe0456789968ac7) (w 0x2c1442a89c911b6 0x261404e85630ea2 0x27c5d989791736 0xb9c0bc8c148ac7))) (q (q (w 0x9c43e486cd1576 0x2cc05880ad196e 0x25c04f809d11b6 0x158c0d6819b0ac6) (w 0xe2c15380c282f3 0x236c1c08fb704e2 0x30c1358b328187 0x30e46d83811f6e)) (q (w 0x6521c5c6ff1329 0x6b40618cb702a6 0x2740bc8563013e 0x30c5e387c88187) (w 0x30e2b18097035a 0xd4c07181770ad9 0x9c43e484e306ae 0x2c4056818b196e))))) (q (q (q (q (w 0x158c0bc80c30166 0x236c04e809f012e 0x1c847a084188187 0x5e62d78c6a82ef) (w 0x4d20c5c575212d 0x3d441f743538d96 0x6147e88cce87df 0x4544f8418585a6)) (q (w 0x138e3368e36822b 0x2a222b1cac71e71 0x1164413456d8b3a 0x1aa42d48e1a8cdb) (w 0x1d462ba8a4a8d97 0x10c2413c5450222 0x124c0c948db87ee 0x11b43254a4b832e))) (q (q (w 0x2a261fc8d2888db 0x192a55dc04d0645 0x14dc3a8464b84c6 0x2c167ff81348ea3) (w 0x2be11080af0565 0x111a110c2e51c91 0x12942254b9b805a 0x219c2c386ff125a)) (q (w 0x4ac09780cf1a6a 0xeb41ed84610686 0x7e413f82890bf6 0x249c47080371c8e) (w 0x23142ef80e51c42 0x284417b444b9252 0x3da460744618da6 0x17f41468e6c9423)))) (q (q (q (w 0x74434e49b99372 0x19ac49c85fd1c4a 0x24b46c8864d0df2 0x1bfc09a892b0bbe) (w 0x2ecc1758aee9767 0x34b42464bb3981e 0x201406d8f851fc2 0x13646eb8491118a)) (q (w 0x2e9a06dc5df1422 0x36e2ef80db108e 0x1bfc3358d911259 0x177c2fe848d8bbe) (w 0x7d42468e688923 0x28442ef849103ee 0x177c6c88f4e891b 0x229c0c08d348923))) (q (q (w 0xbac111844b1cd6 0x2c2c1ed846715de 0x1234248866b0bf6 0x2ecc71080db1252) (w 0x284460788c50bbe 0x24e42ef8e5a81b7 0x221a0c0cf4f1b82 0x36c0c0892b0a6a)) (q (w 0x1f7c7b08dbc81b7 0x177c66983370ce2 0x112e58480148303 0x1504246ced5113d) (w 0x1f7e190888e8923 0x22ea248cebd0922 0x21542338e2516de 0xeb401d851107b6)))))) (q (q (q (q (q (w 0x17ec2fe8e6b206e 0x36443268e3d0cd6 0x88c27385df1ab2 0xe409a877d01ca) (w 0x35646c8864d091a 0x2e3c2e6448d8bbe 0x177c2fe8e6b206e 0x30bc2d58e709423)) (q (w 0x6b450886450c86 0xc7c446849510ba 0x220c43e88910a62 0x139c0e684e30cb2) (w 0x4d43be80e50446 0x19346ac8491091a 0x177c6c881810072 0x21bc7d2846889c7))) (q (q (w 0x2a3445788f9092a 0x12342718e3d0a6a 0x73424884e70446 0x364432685b90302) (w 0xe409a85df1ab2 0x224436b8d34891b 0x227c5e788551c4a 0x7440e48039026a)) (q (w 0x17ec2ef85fd0076 0x35642468e3b0cd6 0xee2ef8d910c9a 0x12362df8bcf0ff1) (w 0x2a01dc03b01b5 0x14e4449449187aa 0x3b6444944e39c6a 0x118635e84608daf)))) (q (q (q (w 0x3004005848f204d 0x1b341ae45718ae2 0x171c2b8816b0b06 0x15c601c85df0ba2) (w 0x4d445d8fa108c1 0x160e0d789be88c3 0x4d423087ff0db1 0x5ac1ae86bb111e)) (q (w 0x14b47db85710b06 0xdc13886d70a8e 0x19140e481d11c8e 0x38546ec8b190c72) (w 0x356401c86a11b3a 0x72627185df19a6 0x14d427484cb12ed 0x2b3c42588931452))) (q (q (w 0xeb437f898f12d6 0x177c6ac84e30392 0xd7637f88928393 0xec06d81c91c76) (w 0xec0c0894a8077 0x3fc717403b81b6 0x2dd206dc4d919f2 0x2a0c3b0418183a2)) (q (w 0x1af456c41c983b2 0x138e2f4878088c3 0x2a843bf880f1e89 0x1a0454345718f02) (w 0x1a5c2ab45839526 0x174671c88928b8f 0x12fc63f802d0115 0x38d4449408b8142))))) (q (q (q (q (w 0x174449645e992d6 0x224c19c8e608ba3 0x6c465846d792ba 0x1b5c49646d98106) (w 0x1d8674c8f5a8daf 0x20c23ffc3b51079 0x39bc35e8f51126a 0x215437c8f7d131e)) (q (w 0x13b441e87b50fc2 0x251430284cb076a 0x17a431281d91312 0x24b42e889770dae) (w 0x224a276c03b130a 0x23ec46c8a0520c2 0x224a276c92d09da 0x3f444945d1821a))) (q (q (w 0x3cb461585d11066 0x4d416e83330d42 0x1c22276c92d09da 0xbdc40787811ac2) (w 0x17460ec80f1153e 0x1c22276c6ff09d9 0x19922f4c84b101a 0x351a36bc4cb0b1e)) (q (w 0x343402e87b90f52 0x199436387d90b22 0xed4312893509d2 0x221a332c6d70d7a) (w 0xbba363c92b1872 0x1ea60ec86d78ae2 0x1a1426586c7026a 0x1af45ac892f0c4a)))) (q (q (q (w 0xec4978929076a 0xaec53346c78ef6 0x3d4446b88090402 0x1c743af87e110aa) (w 0x18143bd86bd0b1e 0xec497862509da 0x341408780da9063 0xd0c6548dd71bc6)) (q (w 0x24ac1ac852709b2 0xec35082eb1062 0x1b1c118840f118a 0x221c57781c081b7) (w 0x36e36380db1063 0x1dea363c8310d8d 0x76406d868508c2 0x36e363803b125e))) (q (q (w 0x3940a385351255 0x13c404081b10996 0x71451488671696 0x144436a87f91096) (w 0x2f7449483b50d7a 0x1a844438f690ef6 0x23bc01d892f09da 0x196c52c40db81b6)) (q (w 0x118608b874104c6 0x40c363cbeb114d 0x12b425c8f848ef7 0x138460c88049063) (w 0x33d4544851d0d2e 0xfe435085ab1062 0x36c493892b0a62 0x24ac29883f90a32)))))))) (q (q (q (q (q (q (q (w 0x24a246bc0db124e 0xfd458a8f85078a 0x24d621d843907c2 0x279c4268f511109) (w 0x13a43e98aa11386 0x22162c786bd0996 0x125c126804d1701 0xf147c2865918a6)) (q (w 0xeb44428929174a 0x24bc35086050862 0x24e441889350076 0x36c49388d70df2) (w 0x3e1c55c494b89da 0x2b5c26484dd1aea 0x28462c788c509fa 0x2844016877b074d))) (q (q (w 0x10a458a8f851252 0x252c1f0804f07ea 0x163c35e88c5126a 0x13b446b86f91272) (w 0x10a606d89271062 0x1dee4938549110d 0x1fdc4e189e707dd 0xeec69584990c62)) (q (w 0x132c58a888507c2 0x249c49789331252 0x19bc30b43ef8b1e 0xd0c039821f0872) (w 0x113408b810b07fa 0x15cc08a8e1316fa 0x2e9422288c50076 0x1b1c26d89270d42)))) (q (q (q (w 0x153c22283ef022b 0x1af42c7877b0852 0xec30286f91272 0x10a646b84ed01b6) (w 0x10a42c3811509d9 0x1be449c86bd0a7a 0x19e208ac0db124e 0x93412582270c96)) (q (w 0x19646298935009a 0x2a0408a85b71062 0x2e9429e86f91272 0x13b42dc803b0d42) (w 0x235c28180db124e 0x2b9c2db41158852 0x13b42dc803b0df2 0x36c49388310ef6))) (q (q (w 0x45421488d70a06 0x93606d877a8497 0x93437c83ef1271 0x454125854f088a) (w 0xec30280db11ae 0x1a7471240db89da 0x41744b8411583b2 0x28a471288f912f2)) (q (w 0x2114425872113ce 0x3452125cacf109e 0x15c47be8a67142a 0x18940ec875f0f6a) (w 0x24fc4c189070a22 0x3cc1258997134a 0x2242126c77d01d6 0xce44418895022a))))) (q (q (q (q (w 0x16fc6978d0a822b 0x1a84013851c87df 0x7642c1402789da 0x1b52214c3b50c4a) (w 0x29446dc45838bd2 0x19641ff86168bd3 0xb746088d388c63 0x19c477183a68c97)) (q (w 0x13b46c888a9063e 0xc7e06d8337210e 0x92a34ece3901b5 0x364421581350c9a) (w 0x36c01d869905ba 0x3ccc796424b89da 0x193412681350857 0x13b444486f90076))) (q (q (w 0xce434e821d0402 0x10aa126c6a101b6 0x160c09a442b8672 0x9346c885d90856) (w 0xce461584ed0d42 0x36c10e88f9076a 0x1af435083290d3a 0x1a7412580db0672)) (q (w 0xec34e897912b6 0xbbc514905c8497 0x76436a85711096 0x17d2126c625026a) (w 0x36bc34080e50302 0x212c514880d1696 0x36c312824d0daa 0xdac4f74181876a)))) (q (q (q (w 0x604441424d95f6 0x1a6418f41818d7a 0x8740e6831f9b7a 0x2252215c0db066e) (w 0x92c448842b0302 0x606125888d0076 0x341442e82cb0115 0x27fc5ce8d631ce2)) (q (w 0x18c438e879b1692 0xd6426c802715de 0x3af444187df20d2 0xec35081cd112a) (w 0x22440c080db09da 0x36c46a8a04804f 0xd64468831e8117 0x36c19b821d0116))) (q (q (w 0x704190408b8302 0x22c013824b8672 0x92a013c0db0302 0xec47e8883123a) (w 0x206a045c02701b6 0x13b401380db1f56 0x1a147aa8abe8303 0x1e144b882f70772)) (q (w 0x215c3b38721107a 0x764312885b10aa 0x26d41b58e168497 0x92c712864d1b22) (w 0xec06d8e35112a 0x2fac0c0808b09ce 0x13b4013858f0d7a 0x11d4603862a863f)))))) (q (q (q (q (q (w 0x37435b882f0bd2 0x1a6434b85d9063e 0xdac1b7864d1b22 0x92c4da8e2504fa) (w 0x225443e86250ed2 0xec30284e71c6a 0x9c2c78beb01b6 0x60404586bd09da)) (q (w 0x3cc7b7829e8117 0x1b543be83e9108a 0x222404587df162a 0x9c2c780db0c0a) (w 0x2022045c4ed0d7a 0x9cc38e847710aa 0x20ec58a83b311ea 0xce40e087df140a))) (q (q (w 0x163c06d8605111a 0x1a840138503001e 0x22c01d895f0d7a 0x192c2a6408b89da) (w 0x1ae400784ed0b72 0x3e35080db0666 0x22ac00781091e59 0x13b42c7850317d6)) (q (w 0x36c19986bd004e 0x606350808b026a 0x2fac45989a31e59 0x70461587df123a) (w 0x13b4013858f0076 0x36c19982dd0d7a 0x604350808b026a 0x3c5f5887c8303)))) (q (q (q (w 0x1af404581350302 0x13b401385030b1e 0x2fac2c78890801f 0x3ef2013c6bd09da) (w 0x9c16e8f2d1856 0xccc72c8e610d42 0x3c3a013c00f01b6 0x13ac2848047808e)) (q (w 0x38ea045c4cb162a 0x22a0c0c891151a 0x270c51481810b1e 0x1f7c36a88451096) (w 0x161c757408b8d7a 0x279c2ab85190d2e 0x13b435e86d5108a 0x22c00783f90a62))) (q (q (w 0x3c20780db09da 0x602045c027026a 0x22c65e80db081e 0x1da4662424b801e) (w 0x45213ec0e31c12 0xec27e86971852 0x39465e853d09da 0x220c4168e9905ee)) (q (w 0x1a840078ba5066e 0x4d406d808b1c6a 0x137413e4115804e 0x37408a83cd105e) (w 0xbdc4b880e505a2 0x20b4450836b1d32 0xcdc12588951106 0x22c5d28e350a7a))))) (q (q (q (q (w 0xec3508027026a 0x3c06d84ed0b72 0x9e60c87f2801f 0x36c44f8339181d) (w 0x25c2045c6f9001e 0x3f43f941159dfa 0xb747968e7d1856 0x20ec4838115026a)) (q (w 0x1f64390880f140a 0x24fc2658b4b0fba 0x1524190898312ce 0x36c35081c10d3a) (w 0x3c01d8997184a 0x227c04586b70df2 0x227a007c6f9001e 0x3f46f5403b8a92))) (q (q (w 0x183c12d81eb0fe6 0x71443d82cd0102 0x265c5a58a1d0ff2 0x23ac2dc854d11c6) (w 0xec4b384cb09ce 0x22e3ea833d1306 0x24fa06dc547113d 0x21ea08ac511118e)) (q (w 0x4543fc81c51bd6 0xd044b3877d01ca 0x4d406d898f0a9a 0xee273803b0116) (w 0xee01d8fe7113d 0x17f483589cd1d25 0x19ac1388b830bf6 0x177c3508d8d0cb6)))) (q (q (q (w 0x36e55b87d68117 0x303c08ac33f113d 0x15946cf87d68497 0x9f627483ad127e) (w 0x153c35f8b570996 0x159c34b8716853f 0x366c83287f3029e 0x2cc445d83e10212)) (q (w 0xec18686a10b0a 0x6c43e989c3067e 0x28743fc81c510f6 0x263c007854912ce) (w 0x227c4c1824b0a8e 0x361c04587d6863f 0x366c83287f305c2 0xcfc0d888eb0212))) (q (q (w 0x10ae3c98f168117 0xc3438d8d2f1972 0x22c45d44eb990e 0x21ec18f858d1226) (w 0x1e8c3fc884d038a 0x1c6c3ee8a1d1542 0x259c01d84e7061a 0x152414f898f001e)) (q (w 0x260c125889f0a8e 0x265c1d680da8117 0x259c0458b4b09d2 0x260c265889f0a92) (w 0x36d4007408b8496 0x4d44c18a8501b7 0xf6c6ec424b8116 0x3ce448f876a853f))))))) (q (q (q (q (w 0x2d2c2b88a150fba 0xc7e169862503b2 0x20d459886bf1ae1 0x132c186871b1386) (w 0x13b43e9827c89db 0x1efc22884451de6 0x30fc18f8e6f0c0a 0x1c6c12582d316a6)) (q (w 0x22c09a830d12ce 0x260c265803b120e 0xa7a13ec00f134a 0x1f5c13e88c3000a) (w 0x30fc18f89970bbe 0x1c6c350896716a6 0x241c26584e7134a 0x4d4169830d0076))) (q (q (w 0x260c125800f0116 0x37c4dc8e6884fb 0x177c3eb866b0356 0x37e007830d0d42) (w 0x2a845988f8f09d1 0x34ac3c087e107c2 0x1c6c3378971179e 0xb4c18684cb134a)) (q (w 0x265c0ec8549001e 0x3947ce827d01be 0x139c4c1889f0496 0x22c09a803b120e) (w 0x1a5c75040df9b22 0x3e7413e85490d32 0x22c44f824b01ca 0x1c6c7538ec2863f)))) (q (q (w 0x394007830d134a 0x22c09a824b01e2 0x227c13e85491306 0x1c6c06f84511de6) (w 0x260c007830d134a 0x2fbc2b340df863e 0x30fc79e803f040e 0x1c6c350831f01be)) (w 0xec48389830996 0x3cc00782d3061a 0x1f5404581350496 0x77))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,6287759922768338584462920419164164),(5,119860593524869),(7,16711999542),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(19,628947897418293135186141937790),(20,4828476134962264234462901205556925385846882309),(21,515045625780947561594479673489),(28,127008962437301),(29,9372067512759622811733),(35,3136266277794537988117),(37,470469809105262994231984783497),(74,15101247574),(82,71334740861516989099909253),(87,71938096854073946101915783),(90,62871780364736985262334088),(91,837764099563708551),(93,1013423728363954336),(94,589330793846625478553500041397),(97,1026907036435193956),(105,1396185707164639270),(107,71946615422695656987404639681611186180),(108,340319257460493890709275695937201821098118),(109,1387245589930352660),(110,1040435979809603719),(112,945858736420978835),(122,1918587496001439842308),(138,1144051206966386814),(142,8154415732221512163463),(144,954862087519248519),(154,1474612),(165,194069506990109),(181,12685050012),(182,981888633421389970),(185,9187446939738720083996),(187,1950092727203307561),(188,1148554259388358860),(192,1121513967241052232),(194,31133566480215799031472148),(197,8302007727800557142149),(199,761166618121920597),(223,815244451555475601),(224,1121523315103957145),(225,17114792032),(226,193520556646417),(227,7859141737249454235781),(228,1032508491654038717615017730089),(229,69823399128566814393819289),(230,163),(231,5172623587672345500868573914349703),(234,4501473983876278100009),(240,10773132750418941878276),(241,421967749281364232151374739157195912609813),(248,1013422079700615325),(252,810742502202318980),(253,1026915284316102788),(254,1026919682362613892),(255,1026919682631049348),(258,2150190453584585897409895756611588),(264,628943061603883831368224251945),(265,10847144912193109417990),(272,8080619760822382657683),(273,5704687645),(275,819750800968704134),(276,1035927981531660455),(277,1035923583082487942),(278,1035927981128999046),(279,1035927981531652230),(281,8707894651365021622478),(284,9408663730893022838937),(285,89462466222551896017911816),(289,31434764813860839438417937),(290,208930026987588),(291,139649050722388),(294,1121496924676939808),(303,2150158271677774314972788484948017),(304,38085074311363111413989420),(306,93393356942914879471820836),(308,38387453524891685003911241),(310,1472713363241877508),(311,69521167687169556727668870),(312,102266259734690),(317,229251731570733),(327,130302598029444),(333,1711493767650115706),(335,567044850123850723992247009412),(337,8080633274370245238932),(342,67103500285673813031723156),(343,1117009267901300786),(344,131401304367238),(359,107598198429891477224464425),(372,837769598330101906),(374,32947139744644019507281964),(377,55617266207344130883035289),(378,46732801245204),(380,3416186),(381,127008962699471),(384,101717107875892),(391,4685896380921659596855),(397,31435871731117794429165575),(398,3449161),(400,1121512867729973332),(401,104465954168998),(402,127008961830981),(405,13023869716791220813832),(407,572012683718180937),(420,3579060206902842753046),(421,15975429841075831193626),(425,9408969982263881269300),(426,8301967167362874613896),(428,136903627808952),(429,66196658576715274691739783),(430,16711352416),(434,9372008963212332482660),(436,1031448573240713380),(443,421971238626545149600637189147828372824108),(444,314473646274736963223181254703),(445,1441221706256932893),(447,1035927981732978822),(448,140200551743650),(450,1148522920622260386),(453,15302664292),(455,1121531561642483893),(461,80273342496835),(462,262473514794769751731304177668),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,124804368744580),(472,13134550210374361784393),(473,67076719624272),(475,262470492295739760873408970758),(479,93393320049403090404974596),(480,14647165196274395291652),(481,6653432566578965862610439078215684),(484,123160135106767),(492,1026937276964864197),(493,954875284611965060),(494,1026932878649892996),(495,68916741666350639430566020),(497,7674624745370176069774),(503,1002837821979234539649605582880),(504,12027736550504854511622),(512,567040921078029975302104744073),(514,1035945575865450695),(515,963883583378350214),(516,1035941177416278150),(517,1035945575462789254),(518,1035945575865442438),(522,31133418946813200335183910),(523,67076719509536),(524,169328482099236),(530,1441185968370720785),(531,572010484829167638),(532,3726625148993387438100),(533,435579043755355389315240134569050794958880),(535,1148539963320828061),(542,20737638508),(543,15053020595190753755202),(545,923326993851793540),(547,932334193106534532),(549,74357276762474696936931475),(550,986377388634980484),(551,65894242622850078675615876),(554,14021110830164813267021),(555,106395950313612731599790100),(558,779215654804922503),(559,15385039463372227321873),(560,41376907169988990083243874501101068385),(564,1557201814360723281321034660685444820598453335925510578321),(566,130307430523052),(568,15906668685),(573,11843381705806361255968),(574,2150170653798176453410861072367660),(575,4685909891718528278550),(576,9371945888629166178446),(580,8302025743848468627616),(582,436900844458508320),(584,1031444175261311109),(586,53331213230097),(595,101553347880813606199689249),(596,262472305868950137102397882384),(597,8302025743848468717728),(599,7637857366808617689224),(601,8302025743848468381841),(603,8449622213886123122823),(605,7564070381717485133959),(618,11363649242107862032389),(619,2150170652589545835751205056823317),(625,1391667815899611209),(626,981902380739747986),(629,517287690242274546539372097997271048986656),(647,15237433991083321770006),(648,27985092676),(649,1121531562246447257),(651,9371941405372919562268),(652,122060287959238),(655,1148536666665328775),(657,1013428127954239645),(673,14563409992),(680,6896281735733863701920086403203078),(681,549494685581328457),(683,1040450275608510665),(684,59380138115104),(689,549468294953148457),(690,127008962617540),(691,74357461319984127709347974),(692,571987392802979860),(693,3726679198787596525600),(694,1126023616599310493),(702,12818833440),(703,123160135106716),(706,193520556818461),(715,27986010197),(739,1040456322989613257),(740,1117016417277452492),(741,9076811512392852226209),(742,36059609722020470617676920475280834696),(744,30528513220562077035601949),(746,9999917109),(750,216060880781411),(752,15436906723),(756,7969952822025702842501),(760,1607840598013395017),(764,981897982156251301),(772,13208337187768711503919),(774,1022571721747150195295640870967),(776,860288146155643045),(779,130857387475110),(781,1031423831812808851),(782,9076870067984168173734),(789,4095636594410358423596),(790,481942341511716905),(791,69520835587228885514125495),(792,127008023109798),(793,186922815889476),(794,616561847453757594453954560153),(795,139654822838458),(800,15348154995619142377510),(809,1648378493358686254),(810,1648386740299874350),(818,172881056735836762354703747563479139631145),(820,1144045712428351662),(822,4021840607618468773892),(835,1945622115810689074),(842,9408839381174900383916),(858,1121514519011033236),(867,6715317471448866209846),(869,140202431152343),(871,123709488226505),(875,31435797935129351929872420),(876,1121506820416020625),(884,1148549311787319474),(885,16846151855),(886,936859236566106183),(887,1148555359436914863),(893,16644030560),(897,1751936540138848260),(898,999903581619593363),(899,1769950938648330244),(900,107598124629397786098835497),(901,1787965337157812228),(902,1860020734655873062),(903,1751958533056086060),(904,1823994134176776196),(905,3121495),(906,1842008532686258180),(907,945855437886095507),(908,27984830484),(909,1491011),(910,229254952820777),(911,15237560078127449128986),(912,3547445),(913,8080633258976881049740),(916,3318029),(917,3481873),(918,3547409),(919,3099179116718851145732),(920,3252501),(921,175928370511889),(922,3173137230899041058820),(923,3252503),(924,954875284611965065),(925,3318039),(926,3350807),(927,23689936928),(928,6789217066326523355284),(929,3318043),(930,2629917),(931,30528513261074680861827077),(932,3514653),(933,3547421),(936,1013427027905683604),(938,609126650177158998776142250116),(940,3252519),(941,4685936921012873895977),(944,572012681570361364),(945,3481897),(946,68010194893611054185111712),(947,3547433),(948,117110270566547),(949,1783483730447679532),(950,59485508650031222213458178638443257922),(951,9150274191577006022788),(952,1842030525603495980),(953,1176501089039917271056484411686916),(958,5704687636),(961,421967749342159458715783104809592705564676),(964,14906410433264178503712),(967,3547447),(968,40878588655869047007023972055757717673),(969,14942340130748496445506),(970,31434358890913976117501960),(971,80273342496875),(977,3547457),(978,1035927981531652233),(979,31435797944143150066507784),(980,31435797935129351929872425),(981,886396201694690895436865437737),(983,1148554806459515033),(987,1013423726082072711),(988,3481929),(989,3514697),(990,3318111),(992,14610298737421724516418),(993,3800484194429417726025),(994,1896082519909613618),(995,756685010740740136),(996,1026900988382969956),(997,31133049917338539434254358),(999,382851051994652701),(1000,900800198816596040),(1002,139654687866976),(1003,1121527164602982526),(1005,311992929939422362203222278210),(1007,136903426236500),(1009,136900472979496),(1010,103669226418631032005124134),(1011,188574767759422),(1013,53332622688288),(1014,828762948898160788),(1015,12618036865013211799574),(1016,954843394345042004),(1017,1143994578694602878),(1022,7674552683927042113669),(1023,126034354072502719557836841),(1025,963850593599782998),(1026,819735405523927094),(1027,1035908187637710950),(1028,115457101795687044351639596),(1029,15385071003414905397316),(1030,3449189),(1031,3481957),(1034,13245230659421577183240),(1036,3449191),(1037,3375231),(1041,262474421489161483201370275844),(1043,8301994212603360354457),(1047,83572682702980),(1049,1008886589873487968),(1051,68623951121052518839671852177870626882),(1052,99135754568056224505733137),(1054,15385052987364913618985),(1055,1040455222470844551),(1056,6247244621162274576897000062631940),(1057,762603103169222970812420751366),(1059,1121514519010779269),(1060,8449581680390435315848),(1064,186922681532467),(1065,1031448024021803144),(1071,85771571437601),(1072,68915560935102388437680265),(1074,436899197473046560),(1076,136354073264332),(1083,981897982155816976),(1087,8449626689444714070101),(1092,67),(1093,1031448023216103557),(1101,53332622573600),(1106,14056905430107952029764),(1115,972890232943943813),(1119,169880251416596),(1120,172881056756119171958539907943962600046658),(1121,4990064567660894311008860789604486),(1123,229263542886453),(1124,99135754595081671299113028),(1125,4685896380920115945494),(1126,175924612145169),(1127,968391031363379333),(1129,616563056195096252048049643652),(1133,7969930302377963323527),(1134,68010268680581851062206621),(1135,107598235323386772274618404),(1136,8449626715836416032917),(1137,571997516975338931219116343449),(1138,1040455223410811033),(1140,69218862422775455957721223),(1142,628943061641223229214865916057),(1145,9408668240540568223906),(1153,972895728220299359),(1156,7969714102104837202053),(1157,940940827135368202111934808096),(1158,484582529485472254924809638596553153560612),(1159,14352044305545041469484),(1160,940940827135368200462667366429),(1161,940940827135368202111934808093),(1162,126457260597391),(1163,53331683049501),(1164,8707827080874311843926),(1165,4990044759108665712519609887031433),(1168,127008962420909),(1169,7563957791726800871560),(1170,69219010019235597269770404),(1181,1540282755446136851),(1182,123709488177287),(1183,9371972920119111884869),(1185,15385156568508351029298),(1187,3800421137435417001991),(1188,544758907138954726934582444164),(1190,175928370511901),(1191,1396185707164639254),(1193,136349240836228),(1195,7047444454062500708488),(1201,572013781216280617),(1208,1387164214124494889),(1215,314468205850073573737623715848),(1221,124825428261900238379884582),(1225,1819512527802261548),(1229,25703202864),(1235,950360138837074068),(1237,12618036868861838114889),(1238,12618036870511105556559),(1239,12618144956902162448454),(1240,828761848849604741),(1241,1107989974287311029),(1242,210015244501054),(1243,1540282755446382614),(1244,69219341880469543971930260),(1245,229254953082957),(1246,1720444882952806462),(1247,66497561681378247422673036),(1248,3416421),(1249,3383639),(1250,74659618924862195027583140),(1251,3383607),(1252,3416445),(1253,1715924790650994720),(1255,130857387319462),(1256,7221260807318735326679160785797124),(1257,1116976829422428209),(1258,69824693289028),(1259,1540282755446104086),(1260,4685864854624353722423),(1261,1130524467246309524),(1262,1144019320726470803),(1263,186922815889428),(1264,1148539965267435730),(1265,1012731670111999233893572280337),(1266,3514711),(1267,3383679),(1268,65289410579971019784634500),(1269,136354543165644),(1270,6936791011218812985484),(1271,136901949841589),(1272,7969952822025367224453),(1273,7969952822025367494789),(1274,65893467756002448489283726),(1275,1013428675763445896),(1276,13208364209916567396422),(1277,119307279958088),(1278,14563311688),(1280,3416349),(1281,8302025742199402438809),(1283,67077457559584),(1284,544750745672169203825070211212),(1285,3579091736498884837398),(1286,3137889),(1287,101715093651496),(1289,2109625644049759195789689912344598),(1290,169328750534692),(1291,140200082071718),(1292,15385052987366054633508),(1293,140200082071730),(1294,3416405),(1295,2892117),(1296,3514721),(1297,2892097),(1298,1445708813008764960),(1299,30528955852337957577236509),(1300,3449173),(1301,1108009217821393049),(1302,169330361147428),(1303,9371981930071911170222),(1304,69823915646403678127333508),(1305,1013427028241260745),(1306,999917878962102407),(1307,1720444884831944759),(1308,3137857),(1309,14056914437307206746182),(1310,243207025469734916),(1311,2629943),(1312,855770251199193230),(1313,689132662241525788),(1314,1112492474403037332),(1315,828748653367820424),(1316,9371648620261259255829),(1317,113812205469850),(1318,999885439275049102),(1319,4685909891720541683732),(1320,995412629462950021),(1321,6198795141428650868776),(1322,136903694672041),(1323,1116976830227316788),(1325,262470492037476332793191841836),(1326,1121531561642467481),(1327,59243416400319521383055493),(1328,9076626847213796270215),(1329,846777897163399315),(1330,959370087072440467),(1331,89464348029142593159110694),(1332,7933005284632488460420),(1333,1148553160883421371),(1334,1121513417351659673),(1335,990910129817165977),(1336,32039670540121858879045636),(1337,1121489227089125521),(1338,114859759184965447629422624),(1339,31435650338658765123092488),(1340,140202229817554),(1341,972863841443676296),(1342,614083548195233385059802316945),(1343,972890232944377992),(1344,1144037465621446861),(1345,3416373),(1347,257522056684620191652699734036),(1348,8523368657784785150085),(1349,119310501748822),(1350,119307279974472),(1351,14020011941960398577737),(1352,1607831801718931476),(1354,3579051200253008281620),(1355,936844940499099788),(1356,8523595831),(1357,12685009052),(1358,1878047778421514260),(1360,3514709),(1361,38387195256953955764576297),(1362,1031441426146336915),(1363,1013427024684064904),(1364,123709488152729),(1365,3383655),(1366,31133566426180849974550569),(1367,1720444883154198590),(1368,116010826260646),(1369,1148518522441482393),(1370,1819512527466643500),(1371,131407143542980),(1372,3579091736498885148704),(1373,855785096552194183),(1374,8782530966338594028248931724574726),(1376,968375087236817062),(1377,767548819398283230912360652806),(1378,279253417023815712),(1379,2531450),(1380,67073766359060),(1381,136903559987286),(1382,1121513960731238432),(1383,3113087),(1384,486444290798141513),(1385,69825498636343),(1386,9076816019291618295955),(1387,7969952819276588228756),(1388,67073766473764),(1389,972895731307806868),(1390,1121531560635736217),(1391,7933005263191407755409),(1392,113260906021007),(1393,127007083225174),(1394,69822679760934),(1396,572012681570435113),(1397,1121512867863625780),(1398,16711352446),(1399,136901613240372),(1400,9150598480989296959641),(1401,1396185707164614694),(1402,1724930340168548422),(1403,571987392601571360),(1404,274854729019115366590001463342),(1405,8523333664),(1406,65288783422205409042309253),(1407,1144034165945630846),(1408,5152286701149666042906179533938824),(1409,76775054650753708889211022),(1410,9076757451601916141620),(1411,572013781216305193),(1414,972890232944361608),(1415,972894631259349128),(1416,2809978),(1417,999917329071923353),(1418,572010484829167686),(1419,572010484829143110),(1420,125909249663172),(1421,257520848090832965900827885576),(1422,31435650338658765257310216),(1423,257520848090832965900962103304),(1424,1117016417478811854),(1425,38387896201690914952200230),(1426,3800484190580992712745),(1427,8449437548707872874653),(1428,1396149973036736550),(1429,25503309946),(1430,3449129),(1431,13134545706772720951337),(1432,1540282755446382662),(1433,9371945888628964851854),(1434,9187509997278986576008),(1435,1860040527677186103),(1436,3579051200253008183313),(1437,67076719362077),(1438,279252317310844960),(1439,279252317310812180),(1440,67076719624224),(1441,1148555905367113890),(1442,4990042280206309504225031604084884),(1443,257515709381291302889053274120),(1444,135254628827351),(1445,1531279404348096585),(1446,1396149973305188390),(1447,819738703588761687),(1448,208930026987540),(1449,26297162171439285639913479),(1450,6789122479188066598984),(1453,4685909891718528180241),(1454,631424986976031819071848169606),(1455,1878068120661958733),(1456,2629754),(1457,69823149506592),(1458,136904633729126),(1459,9408654724793481052317),(1460,186926976639044),(1461,846777897297813668),(1462,14905446627756126642193),(1464,1711543788449021997),(1465,186926976639058),(1466,1121496924677243028),(1467,968371786755506323),(1468,1121520014555553928),(1469,118209647976595),(1471,314473646274736963220564008998),(1473,851279847053607069),(1474,14093884496543895789647),(1475,1126021967331893405),(1476,140202431127709),(1477,1117016417478754461),(1478,135805055565988),(1480,828761849185280148),(1481,1121499673590669476),(1482,140200014946457),(1483,614083246664763774398312423572),(1484,1148555359906676919),(1485,7637681711578803675270),(1486,175928370339857),(1487,1148553160883396798),(1488,27985092628),(1489,9187383865151728066708),(1490,1121531561441304760),(1491,1031448573777313925),(1492,8523276320),(1493,89464237222577360865640456),(1494,8117526762517664342163),(1495,62870636653085369849487502),(1496,28723027988),(1498,8449599696438547423365),(1499,1121500773102272665),(1500,9371909852130196578344),(1501,9224480046622218576019),(1502,69825498693664),(1503,69825498636320),(1504,945853788819980435),(1505,107598235323386772274356229),(1507,999887088743768206),(1508,2150098843603716459575852614696964),(1509,8043753304170949574789),(1510,436893148481191968),(1511,27984830500),(1512,2109625644956453574011460675485704),(1513,12618144960200965808201),(1514,7047484998006233858196),(1515,549486988999696413),(1516,1121531561441165465),(1517,1121531560635859097),(1518,1121531561441042585),(1519,968391031027835033),(1521,65289669010055928265121957),(1522,972878685320454165),(1523,972878685119127700),(1524,2793580),(1525,67076719624221),(1526,936844940499099784),(1528,1121523316177813670),(1529,23958863980),(1530,69824693288980),(1531,257522661627167870578587910151),(1532,4990062091780815168226278605471766),(1533,314470321470415540720478142508),(1534,31133049908330788611571716),(1535,1013428676904648840),(1536,8191210155471317213326),(1537,7969822193993922060423),(1538,3800421139085892173844),(1539,4501473983878291365929),(1540,9076870067985174544455),(1541,210019539738718),(1542,972878685320454277),(1543,136904701575352),(1545,103064763508823717417771046),(1547,1108009218291196117),(1548,1108012517093875847),(1549,7969952822025031950489),(1550,1022420481855627428),(1551,1022418282630906004),(1552,13208332683068834390054),(1554,15503483006),(1555,1013430327178879174),(1557,1040432681274720391),(1558,255041945254959779763485745174),(1559,8191178622027722629265),(1560,7674638256168252801159),(1561,8449437547608159715461),(1562,1107986675685302447),(1563,963883583378350223),(1564,136903627546777),(1565,8523368653936024158343),(1566,1148541614467260563),(1567,14647097636781151133702),(1568,16644841598),(1569,123709488275639),(1570,238048428556320),(1571,562167407583662236450322718366854871064642),(1572,9408668240540769550498),(1573,8301827554674377588872),(1574,66497856797758229383905413),(1575,136903627710648),(1576,136349105922089),(1577,127007486189734),(1578,6494006103054195196039),(1579,140204377366732),(1580,954848893111279751),(1581,125909249663177),(1582,7969930299079092543621),(1583,65289853400927223210385541),(1584,210015244632126),(1585,4686022487209387999264),(1586,3800484190580992712726),(1587,125355601207437),(1590,1026918033095172228),(1592,108202698242201285109932073),(1593,8117540287063797440669),(1594,136354408882380),(1595,11437373169107428777991),(1596,1121515615501746216),(1597,74961075566961964667256977),(1598,9150580475938649784477),(1600,4624934147632914851794182187778205),(1601,567654133250246493398491649119592932556872),(1602,118761685901510),(1603,3113019),(1604,9408965508355497582782),(1605,1720550988039798831),(1606,1108007568553976009),(1607,1112492474403037348),(1609,81922139791442),(1610,1148547662855405744),(1611,13208337187768711176199),(1612,257522057164172478927826354196),(1613,981897982156013608),(1614,1117018058960478249),(1615,1396220891536703526),(1617,968378385771675814),(1618,999920074092650643),(1619,210015244501051),(1620,136903896260761),(1621,905332389907144840),(1622,208915397386285),(1623,175930383753248),(1625,17614238560735380225243086713983975468),(1626,10920940888539839766533),(1628,208928684482592),(1629,1148555359436914878),(1631,14610186140833836236816),(1632,14093884496543492988990),(1633,210015244632123),(1634,67707889651730002742575252),(1635,932341890627543180),(1637,1711554781082427469),(1638,269902968788186869195566759980),(1640,1819512527466668073),(1641,127008761110703),(1642,572024229194088480),(1643,3539071),(1644,3416191),(1645,2629759),(1647,9408947493957323702462),(1648,16644833407),(1649,7969961829224622252167),(1650,1148536116775297159),(1651,6004202366610951594307411272564744),(1652,63473212927221098099327446318045315116),(1653,186923084324932),(1654,1117011469273759942),(1656,1117003218775326857),(1657,1720480069539577939),(1658,8523368657784785150088),(1659,136354073288905),(1660,68916741670855888258367620),(1661,8412688192242479177875),(1662,8265136754348713410696),(1663,572010485298741280),(1665,67103352950413652873314438),(1666,564566552341255224669725327508),(1667,1121476580557750398),(1668,1616826354777866278),(1669,122408425186410819356295234),(1670,119688342092277903713206338),(1671,38387195238940657974698025),(1672,1031448572972146821),(1673,1121517267924459668),(1674,262463237744567271133242507268),(1675,123708951216273),(1676,279253416822439958),(1677,972888033585143944),(1678,7969930301278451204229),(1679,972888033719361671),(1680,9076770979996205965513),(1681,68916741666347340694356100),(1682,1108004270019092678),(1683,1013427027301343385),(1684,972891882211819653),(1686,972894630655205523),(1687,1585320400316342304),(1688,69824827531284),(1689,3579091735399373209620),(1690,8523395679932774629508),(1691,210015244632158),(1692,64382089111547529435299997),(1693,6493974569610130817159),(1694,972891882211311687),(1695,871608923411475773052359835680),(1696,136904231075936),(1697,125907840344228),(1698,815249950523097250),(1700,1396172513025081391),(1701,421967749342211455522458759613479662010372),(1702,127008962617545),(1703,7674638256168252850309),(1704,1040457421293019302),(1705,1148538315999994054),(1706,8302021240249244057760),(1707,1148553160413692102),(1708,140204444541154),(1709,16846110911),(1710,1035942826683719814),(1711,65289410679069454651039877),(1713,136904097587413),(1714,68010268698597898839072796),(1715,125907840303268),(1716,3137658),(1717,3137663),(1718,8523595838),(1719,53332622860320),(1721,7969961822626411634854),(1722,7785431311701242953865),(1723,609136020532996765652469997702),(1724,74357424381469331744686214),(1725,9187514495383337762963),(1726,972878684850626696),(1727,972878684850626695),(1728,972878684850651145),(1729,436900846740176918),(1730,1108012517094318255),(1732,62870636653085369849487496),(1733,990912328840544404),(1734,125909249466541),(1735,6198813158030546354216),(1736,1121527164602957921),(1737,1121496924476006553),(1738,557130448407167381872800047239),(1739,129757876101284),(1740,4685936918815998386249),(1741,6789122481387425898629),(1742,129757876101316),(1743,1076487319165960318),(1744,450660955346235410771977764998),(1745,732917934022602852660360282120),(1746,1121527164602982497),(1747,12654934865557425012774),(1748,1121531561575522488),(1749,31133566480230643780583444),(1750,1013428127954018461),(1751,1531279404348022804),(1752,436899197472735254),(1753,9224493560170953719986),(1754,169328482099220),(1755,8301827550826086908040),(1756,990910679573217413),(1757,1540340480276619346),(1759,8265100695865148883040),(1761,69521204585161854402232454),(1762,8117540287063193264261),(1763,1031441425005715589),(1764,1148544913740783817),(1765,8449455562006065258644),(1766,140202162692249),(1767,1121531561642483865),(1768,8302034753247350743200),(1769,1387155418031472669),(1770,31435650307130816536387592),(1771,1040450275608510599),(1772,8449626707038980866180),(1773,8523427206229543993549),(1774,8449581680390569533588),(1775,8523409190731657060485),(1776,67103500542410881387511965),(1777,1108004270019068111),(1778,75264155684704446714396840),(1779,972888030699487377),(1780,9187325324955051303060),(1782,972894631594926228),(1783,1108004270018969747),(1784,1121523315305259177),(1785,210015244501047),(1786,8449559153044570308740),(1787,15385134050509878386741),(1788,8449622214436684669076),(1789,999917878962151559),(1790,77078282337941328869294242),(1791,8781663611061588770958),(1792,1108012517094187174),(1793,1720444883154165815),(1794,122056528617487),(1795,972891332455989384),(1796,986407079945396372),(1797,8523368650087397916807),(1798,815235655193903188),(1799,1148553159339819206),(1800,69520023849408354581545094),(1801,990910679572783251),(1802,127008962543780),(1804,136905774383158),(1805,1108007568822436055),(1806,69824693051421),(1807,1040449724912705683),(1809,564565947324812474809859645588),(1811,1013428675763445908),(1812,7969898764533436194951),(1813,8302007711854417354900),(1814,572008833413857312),(1815,65289927088805083517845558),(1816,972885833756647557),(1817,7969961814929762754695),(1818,136903493345433),(1820,136903627563161),(1821,136903694672025),(1822,136902688039065),(1823,131407009300644),(1824,68916741666347340694462600),(1825,7748194942240954539450896461873196),(1826,8301863595017074057352),(1829,1121514518205604009),(1830,140200014921894),(1831,3113051),(1833,8191178622027722653838),(1834,65289853509024612403519621),(1835,9408654726442077364369),(1838,8301958157414907936913),(1840,1121523314298650777),(1841,140203236565190),(1842,140202431144134),(1843,140203236311206),(1847,15089819494550180372486),(1848,119860593524888),(1849,117110136324243),(1850,67103426629303556788863118),(1851,93702007797182400056147986),(1852,941353488532947080),(1853,8117288054694178087052),(1855,5030592243528567713122289458512017),(1856,1013431976379072665),(1857,14564368470),(1858,12685050031),(1859,12986944728737727643665),(1860,279253417023766550),(1861,9187451426842921345160),(1862,950360688592978068),(1863,9187451426842921345172),(1864,175925081907217),(1866,4686022490505305563183),(1867,125732122554547016065908743),(1868,2531455),(1869,972895731307823287),(1870,616561847379731896039025410102),(1871,1117003217700716560),(1873,67103426624814250611327118),(1874,1396163716931960851),(1876,7969822201690503454867),(1877,69822679785510),(1878,215421516141055859897210675204),(1880,999917878961578119),(1881,9408843893572164190248),(1882,2576128491667288936085707345477676),(1883,1022438075987951764),(1884,1108009218089877719),(1885,56825896815999337094086801),(1886,136903760986196),(1887,1116979029519540358),(1888,2150145887743171664255145149112326),(1890,8412679160296561352741),(1891,9187383869000824160409),(1892,9187469457737461080260),(1893,9371981930072179581093),(1894,6247229765881803170348101124898822),(1895,3579078225700204052500),(1896,1387155418165714973),(1897,68010010381126072934875289),(1899,262470492037476332790507159556),(1900,9187302803108221173913),(1901,14906410421715883860000),(1902,99135754568063921825587268),(1903,8191322758109136871577),(1904,999917878961954963),(1906,47834460495901),(1907,1107986125795221657),(1908,116010960257179),(1909,67103352950413652806238343),(1910,445709195115306919975552450692),(1911,1040455773166313607),(1913,119687567288493311217205314),(1914,107598382910851810972803117),(1915,1031424932129742981),(1916,15975348768584748933125),(1917,990909029500002437),(1918,107598124516805045628854313),(1920,89464237222577361335427080),(1921,7969952807730373984409),(1922,1108016365720846471),(1923,4685909891720541708343),(1924,11437445230550093045801),(1925,1031448572972007557),(1926,8449613206687674122437),(1927,3136189716049103593478),(1928,954875284611965077),(1929,129757741858853),(1930,1035945575865442471),(1932,7674566190327542120583),(1933,67103426665348848495566983),(1934,67103426624814251550908551),(1935,15101132872),(1936,9076770979996205637767),(1938,7181353014),(1939,25502253115),(1940,1819524075560099884),(1941,124826276812127629019258942),(1942,1107986675685302420),(1943,8523276336),(1944,7969952822025367265413),(1945,7896021699202881994838),(1946,8117540287059971874949),(1947,7969700589106596290695),(1948,1387137825644060713),(1949,13208422760010325221414),(1950,14647106643980540108804),(1953,945856537599049875),(1955,11806488217656794357777),(1956,999908529421893767),(1957,7895967656007152246870),(1958,609128766018722270408867029136),(1959,136901412257846),(1961,4665484110048257434146167671890056),(1963,1720444884832075831),(1964,175925082054695),(1965,1387164214124421140),(1966,14905446623357811671084),(1967,1013420427345821841),(1969,10920940892388331790341),(1970,1387137825308483604),(1971,999919526551462041),(1973,891803995416363143),(1974,1148522370866495654),(1975,243207025671061508),(1976,55528357437472),(1977,25501999173),(1978,8781505959233355653262),(1979,25502253107),(1980,1711567976228495404),(1981,140203236565158),(1982,99135754523020228232028167),(1983,108202919607636518030991401),(1984,3579091736499086163988),(1985,1148538314254688409),(1987,85772108308513),(1989,7969898751339095335045),(1990,10957834409674621231145),(1992,9408956470916921106580),(1993,7969714099905478402181),(1994,6715317451105015078933),(1995,208927879241764),(1996,968384431072116881),(1997,12617964804669790674951),(1999,13134550211474074664996),(2000,810733705034899477),(2001,88520954478620),(2002,88520953921552),(2003,9224371956933029675195),(2004,1040457421158785193),(2006,8264848494286016135264),(2007,102266461036706),(2008,959364587702091923),(2009,14315123785353289572356),(2010,1031427681043259561),(2011,105015642783906),(2012,7010550964266418249873),(2013,8449626720235536687237),(2014,815235105438089244),(2015,127008962281581),(2016,1387164214124494893),(2017,66498779238544706290983045),(2018,999912929481719953),(2019,1121500773102067859),(2020,67102135280663800927486109),(2021,8301940157860208124039),(2022,1040457422299799716),(2023,8080646798916378140820),(2025,1878056575655624781),(2026,55616233018501828744486933),(2027,105016045478050),(2028,1026935627428962436),(2029,169328750534676),(2030,10920940906132227260433),(2031,9187491959789122166932),(2032,1031444175731146949),(2033,122406174444905658178486278),(2035,1121523315305160857),(2036,1387164214258737193),(2037,1121532111934701664),(2038,973052910991602402545413726274),(2039,7674764365205163180177),(2040,1441221702901375008),(2041,855787845599887502),(2042,102266460979345),(2043,169334790332452),(2044,65803722637912206327439342975991750722),(2045,8449599694789079015577),(2046,8449568167941815607444),(2048,6789122479188067098759),(2049,175924880678944),(2050,628941247698933842577433174152),(2052,3099219652963989602310),(2053,125908377215139),(2054,21103644623539124252712787714802597892),(2055,8117540287063797244057),(2056,972891882211803271),(2057,1143996227424780340),(2059,74357719596934553090506952),(2060,131407143542948),(2061,3099179117818564100100),(2062,3578947602616963858461),(2064,26296830121038208045301764),(2065,1144014372185038888),(2066,71946534327728328598774704618162470952),(2067,1108012517295775942),(2068,567041827846181653771925487748),(2069,1531393203801333780),(2070,932333093527847048),(2071,1585320401457250321),(2072,9187437916593795047572),(2073,9076694405056833142919),(2074,107598382910852910686052425),(2075,8707894651362471116941),(2076,1121523316177535073),(2077,8486484173537817460935),(2078,1062975420436652196),(2080,140203236565127),(2081,972894631259168916),(2082,851274898043265171),(2083,9372067502859924521014),(2084,9187437916044039233684),(2085,314467903397433403023907340317),(2086,990910679572979859),(2087,1013420430231543953),(2089,123160135065756),(2092,1013430326977274009),(2093,59376849362961),(2095,2924897),(2096,1121523315238051993),(2097,810733705035423879),(2098,828746454008995975),(2099,122603734573088),(2101,9076816015442857910427),(2102,74357719596934551144153265),(2103,571997517233665424539738456211),(2104,999917328870719671),(2105,9408879935014238273736),(2106,102762605759835960454053894),(2108,3113059),(2110,210021687222327),(2111,1531270608053706825),(2112,7674566194725924208775),(2113,6653437518339196800118881595760708),(2114,1585336894332985417),(2115,968375087236694163),(2116,14905469169393964777511),(2117,8302034753247350751377),(2118,900801843922632732),(2119,107606942200102011332567113),(2120,564566250035490858982976069649),(2122,279255616181239830),(2123,8117540287063461625989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752651 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4c4b386250f51 0x74471f408b801e 0x177c00782d305de 0x37e04589970fae) (w 0x912103d0190fad 0x1f5c3358d9d075a 0x1e04550808b132e 0x22e06f8721109e)) (q (w 0x37e01d9061113d 0xea045c08b120e 0x22e04581351872 0x28c47d480311669) (w 0x393c48542458bbe 0x22e045889e8497 0x37c13ec5c71bc9 0x22c298800f061a))) (q (q (w 0x2f7444f403b8076 0x1a8401d89750117 0x13ec07f834281bf 0xc7e26e830d209a) (w 0x6cc43d8b9d131d 0x2a0c3cd813f1bce 0xb4c0ec80ff05de 0x241c18681350686)) (q (w 0x15c652e889e89db 0x3f344cb80df09da 0x1a845d2853d048e 0x13b6007803b12ea) (w 0x25d4350853d0ae1 0x314c57f45718076 0x5ac11385730af6 0x3418685711d0a)))) (q (q (q (w 0x2e9429e80df063e 0x3c01d89750d42 0xb840828308863f 0x1e6c5ce87d48ae3) (w 0x20c4b8887b1506 0x1a845d2830d0686 0x37c4838fcd132e 0x15c409a82d309da)) (q (w 0xec4ba8247063e 0x1b43f9431f801e 0x76464c44ed80f2 0xff468f457185a6) (w 0x160e01d89750a7a 0x160c4f483cd1a35 0xec4ba853d11d6 0x4641a14583863e))) (q (q (w 0x263a2e3cefb0a02 0x174c2fac499122e 0x27a42e38a511176 0x10ec21b83fd07ea) (w 0x241c43d82bf11d6 0x2bfc2fa85168c1f 0xafc28bc5d3095a 0x10e41e2890710f6)) (q (w 0x183c1e689e907fa 0x1a845d280df0b06 0x23ac18f800f061a 0x174e01d89750a7a) (w 0x13ec08581170685 0x2bfc2fa84db1176 0x241c43d82bf095a 0x27a41fe8439078a))))) (q (q (q (q (w 0x37c2c1860f079a 0x3c18686a1174a 0x25d429e88eb063e 0xf1637f85d30076) (w 0x171c34b8c190751 0x2e94007830d1d92 0x145a2c1c53d0d42 0x23ac216858308c6)) (q (w 0x21ec15f803b12ea 0x241c18f83c509da 0x1f444f442d81be 0x14f421883fd0fe6) (w 0xc7c1e2803b12ea 0x1c444f442d885a 0x25d421683cd0fe6 0xc7e1e2831f0076))) (q (q (w 0x404a1a3c34714b5 0x2b621e2c03b05d6 0x18940ec85710cf6 0x3c169831f12ce) (w 0xf341038996879b 0xec12383c5026a 0x37c48343c581ca 0xf161d683c501bf)) (q (w 0x2fe2013c031004d 0xaec52d84511b3e 0x2694186871b0d42 0x2fc44cb43cd801e) (w 0x142c4b8820107c2 0x271c4e18a83062e 0xf341cc87990f36 0x34646d8837106da)))) (q (q (q (w 0xb4c18f89670692 0x3bcc2c24349801e 0x8c397870b1a5e 0x2a0c51080db05de) (w 0xc3438d879b0f42 0xc7c4b3803b134a 0x4fa06dc00f05a6 0x2e7443d81b1004e)) (q (w 0x1a841a4812301b6 0x2d4c01d89750a82 0x3c169831f12ce 0x242403483a8804f) (w 0x22ec43d80db827e 0x9c0cf81a5034e 0x1a5c264813511d6 0x150427d84db09ba))) (q (q (w 0x344c4c180df113e 0xec4ba83c5131e 0xcfc74684fa804f 0x11443c940df8a82) (w 0x9c06f889e8693 0xec1238975078a 0x45409a40278dfe 0xec123820681bf)) (q (w 0x213c83c8708822b 0x25c43bf8721101e 0x37e4cb80df05a6 0x241a103c9931a31) (w 0x1ae408a80df0116 0xc7c4b3800f0d42 0x25d401384f3075a 0x149c27c40278076)))))) (q (q (q (q (q (w 0x375c3f9408b89b2 0x227c26c80ff021e 0x25d401386b50a4e 0x11bc78c40df8076) (w 0x367c33788c31236 0x1a5c26d8d910cb2 0xc3435084fd0a02 0x1e6c5ce887b0362)) (q (w 0xcfc09a89070e3a 0x263c4ba8fe70382 0x38544cb80df0dfe 0xec18f8027048e) (w 0x243208ac89f001e 0x321c2c68589056e 0x22ec2c28a2715b2 0x203c42781150216))) (q (q (w 0x1c743bf87210ff2 0x4d416981d905de 0x241c31281c1067e 0x1bfc4c7889f1fce) (w 0x25d4007830d0e36 0x38544cb831f12ce 0x260c01d8247004e 0x150444f402781be)) (q (w 0x9e01d8975004e 0x17a467c403b8df2 0x2c5289096822b 0xc7e1b690948383) (w 0xf1609283e90a19 0x1af45f5846110f9 0x178c37c80270b1e 0x224c1ac88911102)))) (q (q (q (w 0xf364478c0f0a72 0x177c6d281ed1c7d 0x14e444983cd112a 0x40921e6c88f181e) (w 0x1e8c55e8391052a 0x11fc42d80450246 0x9c1b98e031d56 0xf3409a82d30df2)) (q (w 0x303c44885391126 0xc3438d860506b2 0xa564478231001e 0x3c37c8ad3004d) (w 0x384c2bd8e70879b 0x17a469a882f0b56 0x80443e8dd70c62 0x1af41b98eab1676))) (q (q (w 0x3af426c86f901be 0x220400783cd1122 0x37e19e8135111e 0x2cfc01180e70e69) (w 0xd0406f442da03a 0x18543268f5681bf 0x2b94422820113ce 0xd72230c6bd159e)) (q (w 0x25a206fc34101be 0x37c14a8bdd20c2 0x1ccc43644ed8d42 0x80442d8a730f46) (w 0x1bfc4b58eab1c06 0x2f7400784ed06e6 0x13b635080df052a 0x1c42279c2011d55))))) (q (q (q (q (w 0x3f044c981250046 0xc5c75282ef05e2 0x1c6c3c787211652 0xea18bc2d3061a) (w 0x196c3c844ed89da 0x290c456874104c6 0x9c35e858f17d6 0x3af428180df0df2)) (q (w 0x25ac6f889fd081e 0x13b409a888f0a26 0x73444788e30d42 0x4d46f889fd081e) (w 0x2f7414a44ed89da 0x37e06f86a109da 0x1e6c42a8c8b2049 0xc3438d8df70d0e))) (q (q (w 0xdcc35e84cb05a6 0x179421e8418852b 0xa5635e82950bce 0x261421ec5df08c1) (w 0x1814169818f052a 0x3c4c482310d42 0x26120c7c6f9004e 0x2b742a188e30aa6)) (q (w 0x1af40c781351be2 0x25dc26586f9004e 0x139c35086ff1126 0x9a0c7c1cd01be) (w 0xf340c7429588c2 0x144e783803a89db 0x69c28bcba90075 0x13cc0134571801e)))) (q (q (q (w 0x21bc00786f914e6 0x6fa279c1350ae2 0x6fe539821f1e66 0x21bc0d384a5082d) (w 0x1be401386bd037e 0x63c2768a8d09e6 0x11456141bf9fce 0x6fc1e6889089db)) (q (w 0x1be414a418f831e 0x1a842fb81d1183e 0x42141bb41bf801e 0x18ec31e86f9004e) (w 0x1a1434080e5037e 0x203451084e91b5e 0x212c426878f1452 0x3c186871b109e))) (q (q (w 0xed444c833d0a06 0x22342738245112a 0x14b444980df1c96 0x6fe0c78c391be2) (w 0x6fe0df8acf0075 0x213c3c784ed129d 0x9161b98eab159e 0xb4c18a84ed0625)) (q (w 0x1df4122803a852b 0x63c28181bf026a 0xa5206fc00f01be 0xc9436d418f8f1e) (w 0x1e6c0dfc9c90a22 0x3c1b98026864b 0x3c6c78e8bf086ef 0xdde37c837689db))))))) (q (q (q (q (q (q (w 0x21542ca862b0dc5 0x11840df830f05b2 0xc941c882bb056e 0x1a8430289850bbe) (w 0x1af406f88fb06ee 0x3c37c80270a86 0x15044b5853512ee 0x25ac265855306ba)) (q (w 0x14d42a1854112ee 0x1be401386bd06ba 0xc3e0bb8cd6837f 0x1a840df8a5d026a) (w 0x37c47d837706ba 0x6fe37c8027001e 0x18ac57c85550e3d 0x1bfc0df43258906))) (q (q (w 0x13ce026861c837f 0x6fa296c4db1f9d 0x42022aac891079a 0x19c406745718362) (w 0x369446180830b07 0x3c18686a10bbe 0x2c522e3c1bf01be 0x1be421c802707c2)) (q (w 0x174e0df85490106 0x25b42e9851312bd 0x6c40df800f0b8e 0xc3a289c5550ae2) (w 0x9c09a85d386e6 0x1a8447e86f914ba 0x171c2a080df001e 0x15540d885710a26)))) (q (q (q (w 0x297433590368a27 0x171e2ef86a10a92 0x306405686710199 0x177c6d285c71186) (w 0x37c007830d0d42 0x145a2e3c1b1037e 0x171c06188b3034a 0x15540df800f0a26)) (q (w 0x144e81c81be8187 0x9c3bc89e71c05 0xa7c0e782d305de 0x99c0f982e9026a) (w 0x37c007830d0d42 0x340df8da50bbe 0xf6c55b41cf83a2 0x73c0fc833f17b2))) (q (q (w 0x369406f86a10a26 0x351437441cf837e 0x4b46f4429f8cc6 0x36cc1ab8351032e) (w 0x196c13882df20d6 0x2f64272829f1502 0x1a840fc833f14ba 0x177c0e685b901be)) (q (w 0xa7e22281bf1b4a 0x18dc37a86f309d9 0xba411984e51b66 0xa7c133864903e6) (w 0x36942ef800f061a 0x1114220800d037e 0x8cc1b48e148467 0xc3435088c3039e))))) (q (q (q (q (w 0x177c2aa80df001e 0x30ea0e7c1bf1b4a 0x1bc40ce42339832 0x17e4013815b0b5a) (w 0x36744f383c71c06 0x7e417782890ef2 0x144c1fa83a703a2 0xb4c11985670562)) (q (w 0x73c2a48a5d026a 0x37c007830d0d42 0x36942ef8555039a 0xf3c62e41cf837e) (w 0x73c00288c30a92 0xc3435085df1b4a 0x15540df80df001e 0x8ce6f48134839f))) (q (q (w 0x21cc158cb5b0075 0x37c06181cf11fa 0x23f2061c1bf001e 0x6fc00780df0562) (w 0x150419f8c0e839f 0x3c1c187896d026a 0x257c37c802706e6 0x23f40e78873098a)) (q (w 0x15540df80df001e 0x19bc6d241cf8186 0x30e06181cf037e 0x36742fe829f07b5) (w 0x345ec89210cd6 0xcfc73088c3000a 0x177c0df8da501be 0x1554350800f061a)))) (q (q (q (w 0x9a0e7c0c312f2 0x4d40078d590ba6 0x23e44bc85df039e 0xea061c0df0186) (w 0x3c06f88f9061e 0x1a844618d90839f 0x6fc06f800f061a 0x2c44ab82b2853f)) (q (w 0x36845c1865b058a 0x307c4308de918ce 0x424832829f0d32 0x21bc59d81b1115e) (w 0x3af401390910d7a 0xcfc52e8e610df2 0x1a841bb81cf026a 0x15540df81cd061a))) (q (q (w 0x37c47c80c30bc6 0x30e0df83cd001e 0x3c186853104f9 0x32bc7f8862a839f) (w 0xfc4267826c84fb 0x106c332805d00be 0x75413e85bb0846 0x1af44da86e31982)) (q (w 0xed4312830d0e36 0x181401d88550f6a 0x220c44c8377001e 0x30c2818c3901be) (w 0x9b61da8511037e 0x30e413681cf1119 0x902136c0df0186 0x73c020888d0c4a)))))) (q (q (q (q (q (w 0xc6439b82db0252 0xadc1018d0d0626 0x1b44656862b0c76 0x1af44da86e31982) (w 0x3c186871b0c0a 0x37c441889906ee 0x2cb43cc89e7138e 0x1e6c4e48c870f3a)) (q (w 0x6fc06185031872 0x39c2094c26d0076 0x45c6f6852d1bc6 0x9c35e8b3b10fa) (w 0x3af444786f909b2 0x6fc3508c390252 0x4a61bb80c30a06 0x3ec5bb869908c1))) (q (q (w 0x15c40658443031a 0x242425f809f1a6a 0x18c429a8ca91936 0x80444188631146) (w 0x7343508eab061e 0x67c4a682d30186 0xe4415a8393034e 0xddc0948135037e)) (q (w 0xc92065c00f01be 0x1b8c7e08451053a 0x279c5418c9b136a 0x1e643cd86311952) (w 0x32c10089011106 0x9c35e8eab061e 0x4a409a82d30df2 0x37c186871b0c0a)))) (q (q (q (w 0x9e1bb80c3001e 0xb4c187843d11f9 0x37c3508c39026a 0x9c1bb80c3001e) (w 0x19346b586e2801f 0x1af400788951b4a 0xec0138377037e 0x9e0d28a94801f)) (q (w 0xee05883890331 0xec5b38b831d75 0x2d9a061c101029e 0x32e01d817b013a) (w 0x2a206fc00b089d 0x2a606680c70506 0x2bca094c3af1d69 0x4406f41bf8d0a))) (q (q (w 0xdcc35e8b3a81bf 0x256a136c8af039f 0x25a213ec53d0a4e 0x9f613e89590a62) (w 0x3c4a14ec2e70895 0xa7e5038b3d0c72 0x384a158c33d0269 0x138428d42b38aee)) (q (w 0xb4c1b98b3e858b 0xf1c5f18d4285cf 0x3c5469142e98972 0x3b1c12c81eb07be) (w 0xc3e043833d001e 0x366a192c36d121d 0x3fd46a7433d835a 0x137c2d58fa686a3))))) (q (q (q (q (w 0xda67a4840c86af 0x2b5a1bbcf030269 0x16d475943cd8216 0xfc62da8fc4879f) (w 0xfd61f985331909 0x357221ec3f31909 0x2745d780c5009e 0x2eb43e3444b922a)) (q (w 0x12fc067444f9f86 0x13967278a7488c3 0x4d2276cdad0269 0x2b7c6bd4117822e) (w 0x27c2b88d8f0f8e 0x228c4318909097e 0x3c0cf81a5034e 0x373c81145138a6a))) (q (q (w 0x220c29a851315f6 0x144e37c89070d46 0x220a28bcba911dd 0x2b5a2aac4e714a6) (w 0x1a3452e45678a7a 0x4d444185411bda 0x9dc1a345558aaa 0x59414b85890b1a)) (q (w 0xe4c1cc858502d2 0x2ec43cd87f90e92 0x42c53d42778e32 0x240447882771146) (w 0xd1e441854108a2 0x220c2a080e514f5 0x2ae41f380668b8f 0x1c2c3818ef30e4a)))) (q (q (q (w 0x27243fb891280cf 0x1fa43f089c30f46 0x219455c850b0b1a 0x39c03383ed0082) (w 0x37b426485c71146 0x1641a380e50036 0x23fc228890111e2 0x19e4418541001e)) (q (w 0x1ebc47782d3128d 0x23c455c8ef30e16 0x241c00788ff1202 0x16245f545c7977e) (w 0x3b42e388230d7e 0x3c47f890101ce 0x107c62387b28b8f 0x23f4432861f1182))) (q (q (w 0x23d41d683d107ce 0x228c2bd85670a02 0x410c6f684c90b8e 0x114448088f101ca) (w 0x220c2a0800f11fe 0x163441b45c780ce 0x129420f8b1b0f66 0x218c432861f1182)) (q (w 0xf4403483e711fa 0x14043e388f5075a 0x15ec0e085671c26 0x9dc1a388a30216) (w 0x240447880670b8e 0x23fc22284510882 0x23e44418541001e 0x37b470980da80cf)))))))) (q (q (q (q (q (q (q (w 0x228c431810b0af6 0x19c0cf81a5034e 0x22f42aa88830a82 0x231c28840678a26) (w 0x1f0c3f088fd0383 0x251c61f8ef31356 0xce447a88ef05a6 0x240447881411bce)) (q (w 0x132c228800f11fe 0x1df40d38863033e 0x19c47b851311f2 0x2d2c46388fc868f) (w 0x11162658a1d0a22 0x15561f38b150fc5 0x3c47f834718f2 0x19c47b851311f2))) (q (q (w 0x3c2aa88fe868f 0x155463c81408aab 0x23e40cf8347141e 0xd1e03388f70a26) (w 0x155647c8bbf0fc5 0x30fa1a3c3470a26 0xd1c4414567928e 0x171e0848134868f)) (q (w 0x1e8c4788ecf1215 0x26b4550884d0fba 0x23fc26587d31386 0x277c50e87f9001e) (w 0x4d22f2c0e511f2 0x69445181090efa 0xd1c07288830bca 0x19e289806711ee)))) (q (q (q (w 0x42445181a50495 0x21344d6877d026a 0x2a843d189c30ff2 0x277c3ee87d3143a) (w 0x3c47f88f10996 0x1d2422b424b81ca 0x9dc38c8bb10ff2 0x294c08588a3034a)) (q (w 0x2404478824b11ee 0x16ac64d424b81ca 0x23dc26c851b1bc6 0x32a421e8c9a84ef) (w 0x93428b43478a6a 0x37ea126c8a3034a 0x241c3658c9b0b5e 0x42407e87c7049a))) (q (q (w 0x9dc3be8135021a 0x92c47c86a30a6a 0x4d2084c0e500ce 0x424441424b93de) (w 0x9361a388828213 0x297409a427780ce 0x34bc28887f8887b 0x9de13b88f5075e)) (q (w 0x14d46bd80db1689 0x228c4318883068e 0x22f40cf81a5034e 0x3e4a1a3c6a3001e) (w 0x1afc66644578362 0x2d2c65c84170ab2 0x1fe43d18a1d1392 0x218c25281c51002))))) (q (q (q (q (w 0x37ec26487c708ae 0x35ec23a85b11bc6 0x24044788ca91936 0xd1c13b86a3001e) (w 0x14d447a80670212 0x19c126888311ee 0x156c2d88c9a849b 0x93468980671ac6)) (q (w 0x14f4694424d8212 0x10e4038888284ef 0xd1e243848b0a7a 0x23ba170c2e10269) (w 0x144e483876915a6 0x9dc1a387c70df2 0x16e42c0824d11f2 0x156c64d84870916))) (q (q (w 0x35bc55c427780ce 0x144e2da8512868f 0x3cda28bc14f0e2d 0x69c43188830a82) (w 0x23fc47a83e7068e 0x1ff444145af801e 0xd1c3e381a710c6 0x121c24985870a26)) (q (w 0x9dc47a83e70b5e 0x16e42ad8c9b0b02 0x93447c810900ce 0x9de2c3800f11fe) (w 0x67c4418a0f2061 0x144e2a088828927 0x218a2d7c6bf1681 0x6940d388a301b6)))) (q (q (q (w 0x13744418555033e 0x22f413b851309f6 0x23ba13bc24d0212 0xf3c4838ad31d1e) (w 0x88c45188830356 0x241c6cc8c788a27 0x3c47f83cf0a26 0x1a941998f2c8a27)) (q (w 0xf3c4838ad311de 0x9dc47b8513026a 0x93447c810900ce 0xd450480c484ef) (w 0x113c17587c71e6a 0x67c2498ca50a02 0x228c13b85411e6e 0x69c4318883034a))) (q (q (w 0x5c452643cf8212 0x1f1c03a8cfc82e3 0x2740b8817b029e 0x6944518f370b72) (w 0x150413b80b3079e 0x218c0cf88830212 0x199c7ba4171834e 0x5c41c08c0104e2)) (q (w 0x2cc45e8ad3120e 0x9dc79b822d11de 0x694451824d11f2 0x220c08485412092) (w 0x3c0d38863033e 0x3dac242857082e3 0xe241c08229013a 0x31e44778f07120e)))))) (q (q (q (q (q (w 0x1a479b819b0672 0x3c45e87c720ca 0x220c0d288a3033e 0x8a60d388630166) (w 0x329411484b50ff9 0x2cc0b888f70792 0x93447c82770b72 0x218c0d288a30212)) (q (w 0x3120b8c883034e 0x1f8a0ccc1991fae 0x22f476c88ef15a6 0x8b633786f68453) (w 0x23bc4a38d490ee5 0x8b41b583870722 0x1b545dc867f0d3e 0x1fe442685bd190e))) (q (q (w 0x1444550879b0f0e 0x33c1d684990c66 0x9cc1428281007a 0x4d43be80eb0452) (w 0x157c0cc80b11706 0x1d404b817d02f6 0x3c47f88bd0032 0x132c451815310c6)) (q (w 0x3524160401991f2 0x11143cd87870722 0x3c47f813f18f2 0x18ec77941999106) (w 0x180447e87c315a2 0x66404188f507b6 0x2743ba817b051a 0x1df41c08c3f04e6)))) (q (q (q (w 0xb4434c89dd128e 0x38c47781351dda 0x15743e382210a2e 0xab41b580ad0162) (w 0x132c00c8f67032a 0x22f448088f111ee 0x218c0cf800f11fe 0x326c0a98883034e)) (q (w 0x6647c81a51146 0x326c00c85410a59 0x694451888302e2 0x9dc126810900ce) (w 0x18ec25185588033 0x93400c855480cf 0x69433f8b3e8033 0x43c0c541099676))) (q (q (w 0x213c5a841718a76 0x1d2c0b4417b8fba 0xd8409a418b82f6 0x7960f281348333) (w 0x4d2110c33f0269 0xc1c09a42298606 0x9364d88134845b 0x4d213bc9b30269)) (q (w 0xccc09a4281860a 0x44608881348607 0x4d2182c3090269 0x27b409a43078616) (w 0x46e175811a8613 0x4d208fc2eb023d 0x40409a41138226 0x3f607e81348203))))) (q (q (q (q (w 0x4d2082c1050269 0x46409a410d821a 0xbfe17f81348233 0x4d2185c33b0269) (w 0xcc409a41eb83d6 0xb7616e81348663 0x4d216fc2df0269 0x7b409a433386be)) (q (w 0x7ce0f9813483db 0xd0a0fbc1f70269 0xbac1a2433b85d6 0x7e617581f8867f) (w 0x7fa0fec2eb03f9 0xbac0b541ff85d6 0xd0e175836282d7 0x4d217ec2fd0269))) (q (q (w 0x2e4c09a434596d6 0xd86796813486bf 0x4d21b1cb350269 0x2dd409a43899706) (w 0xf3e5ca81348793 0x4d21edcc1b0269 0x2e4409a444597be 0x124e5ea8134889f)) (q (w 0x4d2289cc490269 0x30cc09a4517986a 0x157660e81348aab 0x4d22afcc1f0269) (w 0x252409a45e596f6 0x17a664081348bcf 0x4d22faccfb0269 0x34e409a45f793e6)))) (q (q (q (w 0x18066af81348bf3 0x4d20b9c1730269 0x372c09a460f964e 0x18c650181348c3b) (w 0x4d231bce0d0269 0x388c09a41c7838e 0x198e38b81348c97 0x37d2332ce730269)) (q (w 0x233c09a466785d6 0x19c63f681348cd7 0x4d2343ca6f0269 0x395c09a461b8c36) (w 0x1a8653681348d3b 0x482368cea90269 0x323c09a412185d6 0x1bc677381348dd3))) (q (q (w 0x4d2379cef70269 0x1a5409a46f59566 0x1c0e1758fa08d2b 0x4d238bcfbd0269) (w 0x298c09a471f96ce 0x1cbe7da81348e4b 0x4d2399ca450269 0x271409a42f385e6)) (q (w 0x1cde57881348e6b 0x4d23a0cf910269 0x371c09a47739a22 0x1dee1758dd88eeb) (w 0x4d23c0c2eb172d 0x30e409a47859c8a 0x1ea646981348f23 0x26fa3d7d04d0269))))))) (q (q (q (q (q (q (w 0x34b409a47bf85d6 0x1f5653281348f8f 0xaba01cc0390269 0x363409a42af85d6) (w 0xd6e175835a8faf 0x4d23f1c2eb20c5 0xbac47647eda0b2 0x2f605e8134905b)) (q (w 0x11a2418cac10269 0xbac200446985d6 0x20d662f81348803 0x4d21c7c38f0269) (w 0x269c09a48379e66 0x21861758a7c9077 0x40a2431c9250269 0x209c09a42eb85d6))) (q (q (w 0x21b64908134904f 0x4d2061c0c30269 0x31cc09a40cb8196 0x4d6187813490e7) (w 0x25ba187c3350279 0x20da440c973001e 0x220e0a0814500e2 0x3c2a090c1210281)) (q (w 0x41c52f48858bbe 0x228e3cd8e909143 0xcce16f83330609 0xe22454c5b30a31) (w 0xe5a01dc0cb0076 0x2b3a065c0c11c0a 0xcc413b48b39396 0x230633e8bea917b)))) (q (q (q (w 0x52461c4d91465 0x1b3c28c801301b2 0x14ac3448db90236 0x4206cc8c309b2) (w 0xfec29586cf184e 0x166c06c8e1a918b 0x343d786cf002a 0x254a06cc8c30a56)) (q (w 0x136429586a31b72 0x168c60b80d9127a 0x13e446283a481b3 0x14ac77d80ff039a) (w 0x148a3d7c8c309b2 0x13ec3d780d90982 0x5206cc4d90a56 0x3642ba856f0d9e))) (q (q (w 0x10cc7588b9a8a47 0x27c422344f789ee 0x239c1f984d909ee 0x148c06c852b127a) (w 0x2c842cf86ff0982 0x25fa06cc0d90dfe 0x1a0c63844f7857e 0x3bd2291caab0626)) (q (w 0x1a3c116427984f2 0x15d63128a188adf 0x1ebe5418a1d2055 0x230e0388533027d) (w 0x3947628ba3115d 0x2cfc59e820f085a 0x25ec4a08af71a32 0x22441b982d3001e))))) (q (q (q (q (w 0x21bc0858de6885b 0x10b40d281a7115e 0x9f437c89831122 0x7e213ec969081e) (w 0x17ec27e80370512 0xde345868d171a 0x2242216cba91255 0xfba27ec92b1c76)) (q (w 0x1e2436a884d1442 0x2c1c27e478999b6 0x3c4bd86f91306 0xb3c4bc44fd91f2) (w 0x21bc4258469101a 0x22bc24a86d50356 0x3af474185490446 0x235427e88910302))) (q (q (w 0x24ac2dc86bd0dba 0x6064c088f9160e 0x6044bd800f1301 0x11a61da85d08303) (w 0x7e11f801f165d 0x13f6104837316fd 0xd8e30d8f4b06c5 0x8040d38a7310dd)) (q (w 0x25dc1698eab053e 0x260435e8373012a 0x3fca1b1c98106c6 0x3f5c7d7812d00a2) (w 0x8b41148e1104ae 0x186c0f68f4b04b6 0x9143be45d191aa 0x1ae475e85d1048b)))) (q (q (q (w 0x3c1b1868b0d32 0xd8e4c0830d0682 0x204409e8aa116d1 0x6c412d81d111be) (w 0x7144378081059a 0x187c1da85110ff2 0x25a4122843d151a 0x2544bb834117ba)) (q (w 0x2604007897b0bb6 0x128c0478a708ba3 0x16445fa84170316 0x318c43788af007e) (w 0x67c0d881ab106e 0x1af44be81450286 0x1acc1b9834112ee 0x2541b189790ba2))) (q (q (w 0x129459c408f9302 0x2044ad886f076a 0x25e44bb808f010e 0x2d8a047c09506c6) (w 0xad4166886f034e 0x2040d881468b23 0x714047886f01ca 0x256c1da85110ff2)) (q (w 0x164435984e7026a 0xdcc1b189790ba2 0x2544bb89810682 0x71c32587a8811f) (w 0xd0404789690222 0x1744359868f0d1a 0x23e4c0836312f2 0x6ac0858afd19f1)))))) (q (q (q (q (q (w 0x914136896904fa 0x174434686b3011e 0x2544bb836312f2 0x2602047c9810682) (w 0x137467c41358df2 0x9b61928fb2838f 0x23c13ec1351305 0x1a9456e895a811f)) (q (w 0xc964c0808f1256 0x23c4958a551301 0x16460e882f486c7 0x174607882cd04b6) (w 0x74417a80e5061d 0x22bc0db82cd04b6 0xd8c75e80810ba2 0x26041a0808f1256))) (q (q (w 0x2d2c1d6891885eb 0x18e43fc8a1d0a22 0x105c2ac81c50cfa 0x25e40f484a5034e) (w 0x260c50e82391696 0x71433e86bd0ff2 0x23c49588d5082e 0x69c4c083631d7a)) (q (w 0xc9417a886f094a 0x20da11cc09512ee 0x8e41b082dd14c2 0xd04047892b0d4a) (w 0x203c7cf408f9302 0x9dc1b58b628473 0x21bc15f819f0302 0x25dc04788f90362)))) (q (q (q (w 0x26043528339012a 0x2b3217ac9811596 0xbd44958981033e 0x25dc0c0827c85eb) (w 0xdda0c0c08f012a 0x88417a89691d7a 0x41fc52d427d9302 0x8f434282d90576)) (q (w 0xdcc5728aaf170a 0x1d9c4f38a290412 0x213c422884b1256 0xe2456782931b26) (w 0x25f4116823303a2 0x188c110894111aa 0x1af42e3808f11f2 0x2604007897b0302))) (q (q (w 0x24aa119c09512ee 0x8cc16882dd12c6 0x60413e81351306 0x3c4bd808f11f2) (w 0x2bdc56542339302 0xb4416e892b0412 0x25ec04788f90302 0x22bc0d28981001e)) (q (w 0x9f604a89770466 0xad415f80c510dd 0x62c028808d188a 0x4c441b8ebd02f6) (w 0x124c21e832901ca 0x23e4352827706d6 0x260411082f5011e 0x8cc45781a50302))))) (q (q (q (q (w 0x10b413e809512ee 0x22bc0d281351306 0x23e04a89770466 0x23c4ad8a8d1105) (w 0x26040c0822105ea 0x2561708fb0811f 0xc8a062c2e10501 0x11c406741359f6e)) (q (w 0x8ce0858ffc8303 0x402c6ba853f1091 0x118c2c0427d954a 0x119424280de85b3) (w 0x14fc1e585fb086e 0x402c6ba84db0d2e 0xe9a13ec27d154a 0xbd621d843100e2))) (q (q (w 0xeac21b80870ef5 0xf6c552900b074e 0x14fc13e8f310796 0xc961a08e78861f) (w 0xdc35c812b06d1 0x382c6ee83db064a 0x118c00885610ab6 0x2a9479882f5095a)) (q (w 0xfec13e8ffb2016 0x14fc038843700aa 0xdac08440378796 0x22e44c680e5033a) (w 0x156c2b08053006e 0xc3c0388011086e 0x118c6ee823307b6 0xbd425684c11ff6)))) (q (q (q (w 0x2a9429f827d1e62 0x17ea01bd00b0796 0x8ce1e5812b8ce6 0x40f412786b91139) (w 0x8cc34580370ce6 0x136c6ee802d0112 0x118c26084c50b02 0xdc1e584370862)) (q (w 0xb42008ddc8113 0x227203fc3cb00fe 0x7e2119c0371ac6 0x1be435c8ecb05d2) (w 0x10ec017889d1a86 0x14542c082d91a86 0x3641fc82330ab6 0x8ce04480370796))) (q (q (w 0x414a127c0371139 0x93c007840d0dfe 0x1602044c0890466 0x1a5c0398c5b10a6) (w 0x1f8c1ad8ddd05d6 0xdc1e58089000a 0x13747dd811a8113 0x22427c85010d2e)) (q (w 0x42044c0370796 0xea462d80731c0e 0x384c34b84db0cce 0xf2c80584f9176a) (w 0x12b447442338112 0x137406f86670752 0x236a13ec3cb2016 0x10c216cc011095a))))))))) (q (q (q (q (q (q (q (q (w 0x40c1d383ab0256 0xb64805827d1bba 0x224119857b0ae6 0x1fc5e541038796) (w 0x22411985730206 0x1dcc223407f8796 0x14b434b80df05b2 0x402c08b8ad71bba)) (q (w 0x2261e5807f0f8e 0x10c427c84c10b01 0x402c1d384430752 0x2241e5807f0f8e) (w 0xb6425c90108113 0x1dcc34b85f68207 0xf2c08180888467 0x180a044c07f0466))) (q (q (w 0x93c35c867305fe 0x8cc22690110d16 0x136c6ee87c72016 0x4ac1e5807f0112) (w 0x8cc044844d2022 0xf2c805807f0f8e 0x137426d80de80ff 0x19140f986028113)) (q (w 0x40e3458cde81bf 0x18e42ac412b8b6a 0x8247bd899c8467 0x103c4fe424f8402) (w 0x19e203fc07f09ce 0x8417b427d8cbe 0x865008a8302c6 0x1c520b1cfe11fb1)))) (q (q (q (w 0x7cc18242d98086 0xbae252902e85d3 0xbd634e8097198d 0x2412187c6ff1209) (w 0x6618788fb0032 0x106a187c6a5071d 0x330a192c3af093e 0xd6e66682ed0906)) (q (w 0x14821b1c03f20e9 0x41d21b4c6b109c2 0xcc41b04377987e 0xf6e23c84e4871f) (w 0x132c50e89c91905 0x14442f78bce8803 0x374a216c9c90db6 0x13bc342867d158e))) (q (q (w 0x21a2218cbb11542 0x1c0c44744638b36 0x254c24387fc88cb 0x66c0a9814f0b6e) (w 0x8e43ec44798326 0x8e66d783b50c3e 0x120e3128eef0031 0xd2a243c02d15b5)) (q (w 0x1cbc00c434b85aa 0x136e03087948927 0xb62272c61f2069 0xb66211841b0036) (w 0x106c00d804301e9 0x39bc410401b8846 0x68e0d185588087 0x13be00584911acd))))) (q (q (q (q (w 0x6a425080bf0839 0x14143a687c1076e 0x3e6c51b8f3d0b26 0x21541c98391129e) (w 0x1e6c3c387b50fc2 0x132c07980eb19b2 0x276478386bd17ae 0x12420f40bf8efa)) (q (w 0x10c607884308353 0x62250c1b11f89 0x14d44c6425b84b6 0x141634c828089f3) (w 0xa020f6c1ed0031 0xb8411645158d36 0x2b8c4f4452d81fa 0x31607e80c48ab7))) (q (q (w 0x164e1da84a51529 0x26722cdc0ad12a5 0x120e50c861f0906 0x50c02785150a39) (w 0x16de02788a88a2b 0x17460d8849510f1 0x7344548a6912ca 0x14545078005001a)) (q (w 0x23c2db813f0d52 0x16840d98eea8a2b 0x16dc28a898c8b6f 0x7442414515811e) (w 0x18741838505132a 0x20ec290430b8616 0x73416e83310eaa 0x13aa241c005001a)))) (q (q (q (w 0x271c4e48a210f32 0x1712275c7870f1a 0x2b406684990e7e 0x141615a82bf10f2) (w 0x16de69787db0b7d 0x35439e89931ced 0x41fc3fa87bd0d0a 0x166644487db0b32)) (q (w 0x410400d86231339 0xebc4ca80d51182 0x28744dd8ccb20fe 0x321c2cc842b1392) (w 0x272418e8cb920ea 0x1fe43fd87a3143a 0x222427585b71002 0x6e36e803f1342))) (q (q (w 0xe0206ac9c91c9d 0x2b40cd80cd0596 0x17140e2849910f2 0x6e06a801a875f) (w 0x30206ac505072d 0x2b443c82bf00c2 0x3541b5819b0156 0x1e8c396801b0936)) (q (w 0x7341d788010ff2 0x12d4434401b941e 0xec05680cd02a6 0x22e443c869d1246) (w 0x4ec00d81a5034e 0x263454681cd0272 0x24dc29489730a5e 0x6e04786a90906)))))) (q (q (q (q (q (w 0x174415f80610195 0x1e8c396830b0032 0x12940e288010ff2 0x6c8328879034e) (w 0x263429489730b66 0x23c28a8a8d0a5e 0x1a746c4871e8037 0x1bc00c40cb97da)) (q (w 0x3561048b4680df 0x249a185c00f1af5 0x621d7c92f006e 0x387c2ad425784ae) (w 0x2632215c5330a06 0xcc42894483801e 0x1794800895289d7 0x1dc2282cd9b0b8e))) (q (q (w 0xe4c1cc836f0576 0x8c80d45139fe2 0x22741c3824a8a2b 0x3c44e455b879e) (w 0x20cc0d280168b33 0x16de7c38892802f 0x22e42e8c1a110f1 0x1a402683290d4a)) (q (w 0x26022f7c33105ba 0x39452b89a91a62 0x3b4c2f7813d16f2 0x156c0cf87b71f96) (w 0x254a2f7c1cd0662 0x4f45bc810d01fa 0x1bfc434461b8662 0x3f42218447089a)))) (q (q (q (w 0xd9a30ec1cd021a 0x198c0ac80c5089e 0x31603a854712a6 0x113c0e88fb71b45) (w 0x21e232fc2dd0ce2 0x151c45c81a1018a 0x186c30e8e271076 0xcc40cf82dd0bde)) (q (w 0x2aec2278fb6818b 0x15bc13b45ef85ba 0x254c126802f1f6e 0x1e1441d8f430bde) (w 0x171c0e683311fbe 0x68445840c5818a 0x1bc4179885f10e2 0x4f403a802f0ade))) (q (q (w 0x734198819f021a 0x3d0c4194277818a 0x171c09e883b0bde 0xd8230dc1cd0662) (w 0xcc44c6861d8d4a 0x34c44bb4667818a 0x35fc27c867392d6 0x39408880fd002e)) (q (w 0x22c40d088710cce 0x156c0cf898f0c36 0x13e613b80c50662 0x22bc84683e7149d) (w 0x22d445c85350a92 0x22ec00b8c2b1afe 0x171c07e8a4310be 0xcc42ad82dd01ca))))) (q (q (q (q (w 0x5e0d28277018a 0x5c30e81a51171 0x11e213bc33109f2 0x21e42f783830162) (w 0x73416e85290bf2 0x50409e81a7018a 0x13e400b861d033e 0x11e613b855b0662)) (q (w 0x11e443c85051cfd 0x69c00b861d04ee 0x314198819f09f2 0x3160d38892802f) (w 0x117462a8c6d06bd 0x1c5c1c4860f013a 0xca428b8fb70226 0x2274352824b0c3a))) (q (q (w 0x5840cf82dd039a 0x9de00b80c510ba 0x5c22ec6ff1139 0x11742db427784ee) (w 0x227213bc01704ee 0x5e13b8303002e 0x4060a7810102fd 0xb9a13bc1cd0749)) (q (w 0x1aa470743a581ca 0xd5e366835688f3 0x217227cc5b11bf5 0x6dc48440c5818a) (w 0x12ee0d684ba8a0b 0x12ca2adc4411bb5 0x14fc79844b3836a 0x17be03a88a08b6f)))) (q (q (q (w 0xbb21a8c00906a1 0x6d46ca42ed8c52 0xde63288378836b 0x2fda1d0c3a109ad) (w 0x18a466644d7841e 0x4e00980c28c37 0x295a010c0ed0041 0x4dc02540c396e6)) (q (w 0x4de1be8f4c8097 0x36a30ec6bd1915 0x6b401d40db836e 0x2600482f48077) (w 0x2f5a17ac3410031 0xb1c00c43418d7a 0xb261648018858f 0x620f3c1e70031))) (q (q (w 0xcdc00c41e583ca 0xb361668018866f 0x62161c2c30031 0x21400c40818102) (w 0x21e0438018810b 0x6203dc07b0031 0x1ac00c407780ee 0x1ce039801880d7)) (q (w 0x620f5c1eb0031 0xc0400c4335866a 0x85610a80188603 0x6210bc2170031) (w 0x87c00c42198432 0x87610e8018843f 0x620f4c1e90031 0x92400c41ef83de))))))) (q (q (q (q (q (q (w 0x86e10d80188493 0x62158c2b10031 0x94400c425384a6 0x96612c801884a3) (w 0x89a00cc2550031 0x8c411542278462 0x7ee11881fa8457 0x7f20fcc23103f1)) (q (w 0x8c419d41fd8462 0x8c6118833e84ab 0x7e219dc1ed0bfd 0xa262fd85ff0512) (w 0x14d419fc2f50d71 0x21465545ff8d46 0x10de0438436810b 0x89a314c6a71aad))) (q (q (w 0x17468a4667854e 0x1ace1da85108cfb 0x51c12d80e50b21 0x21dc16680810362) (w 0x2b3c4268a21038a 0x201478388028b23 0x1fcc2c8830f0f22 0xe9c21b87d10df2)) (q (w 0x18d43f882f5088e 0x113413b83a90886 0x254c37f8833039a 0xf9c58a8d06886f) (w 0x152440187d1088f 0x18d43f884370a6a 0x201c13b86ff1066 0x73422684430752)))) (q (q (q (w 0x1fc221bc953001e 0x200c41987d1088e 0x14d42a385490a82 0x111e4a9800f100e) (w 0x3a5c4ef8a151d81 0x1c84514861d0996 0x1e6c42a8803180e 0x18842ed884f1096)) (q (w 0x2b3c38e8e2f03b2 0xe6c1448b070f92 0x1af421b83ab0f2e 0x1fc440386f90fe6) (w 0x9dc1d484430c6a 0x1bfc00781cd089a 0x200a13bc953088e 0xc3c3c8880515a6))) (q (q (w 0x1be441987f304ee 0x9de22389530dfe 0x20f45438e971e1d 0x7641da84cb18ca) (w 0xe9c30942898eb6 0x1fcc1d58657184a 0xe9e13b882e8737 0xeae3f986a70735)) (q (w 0xca20ddc1bb1895 0x33a21bc6b1066a 0x110e04c82c700ee 0x1182223c21b074d) (w 0xb2412d444d859a 0xb24161827088c3 0x2eac33e8a668a8f 0x6a411f45918c4a))))) (q (q (q (q (w 0x6a63da875f00ba 0xb5453884e305dd 0x107c668849f08ee 0x7641da8f010846) (w 0x3ac07987110c4a 0xb5436b44238852 0x186223bc62503b2 0x1dfc40787090bb2)) (q (w 0x3d6410944e3876a 0x267435684e31fd2 0x1d5c3cd808f07ca 0x1c4466883e10e0e) (w 0x6a423b85910402 0x1d7c1da81d90c4a 0x268421480eb01e6 0x28b45a542139112))) (q (q (w 0x2cbc40787d90efe 0x1ec420982132106 0x6a421184291cde 0x1ed41da81d90c4a) (w 0x84e44489a10ebe 0x1c844078efd05dd 0x29c427487dd0fb2 0x84c20d83250936)) (q (w 0xed44d087b50352 0x10a4079862503b2 0xfec10d8d728353 0x21c29981431d7e) (w 0x8c40434213866a 0x3e5a1f2c141027e 0x1f745508721109a 0x104e043843887f7)))) (q (q (q (w 0xe9a211c59f08c5 0x2e00a80110016 0x3d947ad83c10ed5 0xf06056822a802b) (w 0x10a60a28abb074d 0xe9a231c06f074d 0x86c191447781f6 0x34946f1862e89c7)) (q (w 0x5122c8c6b109b2 0x38cc23b46138102 0x371223bc1450282 0x13847a1462f94a2) (w 0x3860aa80e08c6b 0x31c20aac69718b5 0x1c84555884f20f2 0x327c644467d8ef2))) (q (q (w 0x3dfc638864d0d06 0x1b5e10489c71556 0x185a19fc69f067d 0xe6a1fec3fd043e) (w 0x33142db8e0901c6 0x1b7430a89cf0d2e 0xe6e32b83fd0d4e 0x34922dbc2cd04b5)) (q (w 0x1f8c20446159aee 0x1ae2204c4411bda 0x24540cd47098562 0x7e2397c5190e5b) (w 0xb8c2a3473d9d96 0x10de19a843704b2 0x11123a6c3c71619 0x4342aa43d787ae)))))) (q (q (q (q (q (w 0x1d5e0f686a08aab 0xb4c14f819f0289 0x17f23adc3730d7a 0xc1a3b8c25b0cea) (w 0x3a6a3bdc10d03d6 0x211c1e4477f8eaa 0xcdc35c478d8232 0x32414381fe8f2b)) (q (w 0xb3402980550032 0x1e5e00284c51a3e 0x349230ac4d90c29 0x3c26c8d79009e) (w 0xc424347b18d46 0xc9c153822a8063 0x121e1729087054f 0x6467db819107c5))) (q (q (w 0x20cc17282a70651 0x1a94007807100fa 0x2f444b542a78672 0xb941948e350402) (w 0x164037807b1066 0x187c35283e705ea 0x263a3dec00f130e 0x38ec496833f1752)) (q (w 0x5140378dbe8f8f 0x1f1a3e4c2f50282 0x1ae23e3c7c9033e 0x19ca3e4c1ed0e6a) (w 0xcbc4c7467381ca 0x25ac17a86b90d3e 0x257417a87c9130a 0xcbe3e3896b0996)))) (q (q (q (w 0x5040a2806f1f59 0xcbc3e788b11f46 0x24b43e3896b0996 0x95a197c2f51c76) (w 0x9621bfc25b06fe 0x184619183290c22 0xc8c3e3c21504e1 0xe16479838505c6)) (q (w 0x286c50b82e5088d 0x8bc03784608f93 0x1f4613182f5001e 0x1f443edc2c904a5) (w 0x1f8e17a87c90fa3 0x3d0a3e8c2f50fa1 0x191445885fd0d2e 0x1ef41e4898517ae))) (q (q (w 0x86c41984610262 0x263c35e87d10fb6 0x25ac4ae82f50fc6 0xe9a098c32f0a82) (w 0xb7c1708271042e 0xbd446c8673045a 0x1ef610a8ed88793 0xf243e8c373017d)) (q (w 0x25742818989128a 0x24b4197854112d6 0x350446c81310f7a 0xe9c03782568793) (w 0x1f6e1e482f50a5a 0x263a3f1c2f504ad 0xb0c797804b0702 0x20cc0a78253056a))))) (q (q (q (q (w 0x22c43f1806f0102 0x132c17a88d90f9e 0x4c4197854112d6 0x24b2025c7db0792) (w 0x4c41e4804b026a 0x36aa025c2f511b2 0x261401f8c651e1e 0xb7417281e9074e)) (q (w 0x1a9419183291f6e 0x3c4c388d9125a 0x992098c1d10996 0x261417785db0c3e) (w 0x7440f281e905a6 0x54405b83a6826b 0x2de0cb819b029e 0xdac1c080bf131d))) (q (q (w 0x270c5988587016e 0xbbc4588fa30ef2 0x23644a282d30f9e 0x3c4c383e71312) (w 0x17c446f42658996 0x7b44c285db0c3e 0x261c4ae813504ca 0x15044b584cb001e)) (q (w 0x4d602581d1065e 0x9967ea8dab1309 0x9243de81e503d2 0x74409a892d0262) (w 0x3c4c388d90096 0x25ac265895d05ea 0x992025c32f0a82 0xbd40e881eb03de)))) (q (q (q (w 0x132c007898712ba 0x1ec197854112d6 0x1ef412b41318096 0x1ec46c82f508c2) (w 0x4c41bf81310096 0x3c025800500f6 0x38c46e1404b85ea 0xbd40078503000a)) (q (w 0x4c60258549010e 0xdfc02a86770871 0x3c12b825b1c7a 0x4d62a4808705ea) (w 0x1ae44c7868b0eb5 0x21c17a833f03da 0x7be02581350a92 0x7fc38486731fd5))) (q (q (w 0x15412c814304fe 0x3c69183df081a 0x4d42a4808705ea 0x99608881428493) (w 0x38a40a1819f0749 0x98c13f8259045e 0x1a7c4c7826503fe 0x24b40f78249174a)) (q (w 0x152404382f5001e 0x140c0258131026a 0x19ca025c04b1c7a 0x1e644e38f090222) (w 0x3e8c0d88871084a 0x24b41b98143028a 0x2f6c34f86a5131e 0x12c00789870a06)))))))) (q (q (q (q (q (q (w 0x3cbc4c741318a92 0x24b443882bf0df2 0x12c09882a70106 0x82475582208263) (w 0x12c0988339125a 0x4c66a0800f130e 0x2c1209ac3e71559 0xd820f7c6a511b2)) (q (w 0x140c35281ef0ce6 0x7be11086f9131e 0x30b418d81230aa1 0x2f4c60984cb13b2) (w 0x188c1f383730fca 0x13dc43841ff8412 0x50c0cf81b100b2 0x25ac2a081110282))) (q (q (w 0x8840f7892d03fe 0x257402586231312 0x263c00789870262 0x8dc1e141ef8df2) (w 0x1c543d683910832 0x1ee43cc8db5196a 0x4940918a830ec6 0x1f2c3c3878b138e)) (q (w 0xdcc16980d3017e 0x26244a28209026a 0x3c4c383e70c46 0x176433d829a817f) (w 0x38d44a1896a81a7 0x2fc49689c901a6 0x257437c898f03de 0xeda069c04b0262)))) (q (q (q (w 0x38d420f896b01d6 0x181c10582350c9e 0xf9c31189890c16 0x2fc496800f130e) (w 0x4c44ae86f9131e 0x12a209ac1ef0096 0x90421082bf08a6 0x3dbc105805d1efa)) (q (w 0x1a0428589ab0b2a 0x1f8440b8bd3026a 0x75c069875f0f6a 0x25c4177898503a2) (w 0xf9c3118989128a 0x7bc05f800f130e 0x4c44ae86f9131e 0x13411540d38096))) (q (q (w 0x3e8c6c9813d0652 0x3c71a896b01e2 0x39416883390d4a 0x1be44c780bf125a) (w 0x12c09881ef12ba 0x2fc74c80d2817f 0x205a05fc6f9131e 0x75c102860b0e32)) (q (w 0xbdc34182d705aa 0x26244a28f6505e2 0x3c4c383e70c46 0x2fc025813112ba) (w 0x1be44c78e9903de 0x2fe0f686708097 0x1b6a069c04b1319 0x40c60441318bda))))) (q (q (q (q (w 0x264c5a6413586d6 0x34ea0f7c2bb19a2 0x184412b41ff80d6 0x1ce10d8073045f) (w 0x318211ac0770b6d 0x1e5211bc3750ca2 0xbda124c6a50a7a 0x99626581d9117e)) (q (w 0x11f213fc62f074d 0x1b8c4fc8d370c12 0xa6e35e85db17f6 0x2fcc31e81dd0be5) (w 0x195c1fe42a78c7a 0x9c40f2825a85ab 0x3802177c217009a 0x12dc1d3432f8432))) (q (q (w 0xbbc129433f9116 0xdd6258800a85df 0xe96172811b2085 0xe9a1e0c0b10781) (w 0xf2603783c380f6 0xf7e30881e7088d 0xd821fec2e50791 0x86c418440d81fa)) (q (w 0x34c4bb44258602 0x111e0f282f28873 0x221a23ec9230015 0xf0c12d44a9802e) (w 0xbcc19982c305de 0x7b4507852d0b8e 0xbce059800a85df 0xf0e50784470e3d)))) (q (q (q (w 0x14cc1fa86cb0015 0x3e0c1f8800a888f 0x79423044f78362 0x95c02a837e83cb) (w 0x176621c88928b6f 0x8b22f8c4bd0015 0xcbc470827105be 0x7342ef886d03da)) (q (w 0x27416380ce8be7 0x1a4437742c7835a 0x962303c6a7065e 0xeaa10cc2c30432) (w 0xcbc6e48271053a 0x21b40f68d4d110a 0xb5435386dd0bbe 0xa762c38a6a84b3))) (q (q (w 0x146434983e10dad 0x8aa16ac6a90a36 0x40cc37b8f6d0556 0xaa6154822a8557) (w 0xc12155c69b0555 0xba2089c113189a 0xaac28c42e98332 0x10a2155c6a91dbe)) (q (w 0x54c01d432f981a 0x144154403b8b5a 0x1974028822a8553 0x1a4c34d86f71c9a) (w 0x3b7c48a43ab8d52 0x328a1d5c3ab08f2 0x3ce411e82d10402 0x19b436d442983a6)))))) (q (q (q (q (q (w 0x16cc1d5460984f6 0x111c0aa8a788757 0x116417641558a66 0x27247bc851088b3) (w 0x1b6c012866c8c17 0x964e48ba10a22 0x199a308c05d076d 0x3ce2317cf7b2082)) (q (w 0x30f419f466785a6 0x144464384588cdb 0x66a22cc9c90db6 0xeae2d981b70756) (w 0x2c36485a91975 0xbec31780bd0c86 0x1d41d340bd8cae 0x3fd4056814f019e))) (q (q (w 0x30bc0cb80a7097e 0x6b427b842f0336 0x2403a847c8b53 0x19c62c68e868013) (w 0x1132339c1ed0031 0x186c7934681813e 0x112c838425d84ba 0x9de08782768897)) (q (w 0x37b2348c1b71245 0x1b5e26c85290222 0xf22371c087161d 0x1bde10e8437210e) (w 0x3323adc3350279 0xbce0d6892305e6 0x1e2e0408763859a 0xbcc3d6c4b50015)))) (q (q (q (w 0x1d6a3dec2cd1246 0xb941e483a7020e 0xcd435884e3064e 0xf8c2d88e52820f) (w 0x7340d684b50166 0x16ec289843e89c7 0x1082289c58b093e 0x17ba308c41b0c22)) (q (w 0x1241d4823f03a2 0xeb41db8411007e 0x14841b484c909d2 0x162c289861107c2) (w 0x1260e686b10b0e 0x8fe02e820b047d 0xbb679c897105d9 0xda619b83351139))) (q (q (w 0xc8c13982e30f8d 0xcdc6d443a9864e 0xe0405b44118d62 0x17be0e68097013a) (w 0xa52308c1ad0f79 0x1f1e1b98393147e 0x41e1b581ab020d 0x21e237bc1cd0ded)) (q (w 0x1e2e24c84a50f16 0x21e23e3c7c705cd 0x1d8e67b8e9f0ec6 0x1e6a14cc2990c55) (w 0x3a0c80740218042 0x1f3e26c8503113a 0x3ca23edc769074d 0xea60e6836b0752))))) (q (q (q (w 0xc9a3f1c4510015 0x7347db827105c6 0x1fc62d5800a85c7 0xe9a2d8c5b11e19) (w 0xe9a3f9d065067a 0x1efa3fac8c31f16 0x28bc1ea82cb023e 0x12fc04f8a9708e6)) (q (w 0x138c0d6800b0c86 0x1a8c007830b1692 0xb940c88ca2823f 0x2a5c11583a71dc2) (w 0x2c04f88b70976 0x73426284e3035a 0x646351800f1692 0x1a8c007800d090d))) (q (q (w 0x16ac2258c2e801b 0xc2e0e681ad09be 0x15b21eac06b074d 0x112e26f8eb90d12) (w 0x2aa42eb87650be2 0x121e0dc852f0b46 0x11da2f8c0810d01 0x1a061b48c0d06d2)) (q (w 0x31a309c1bd0c25 0xc8a063c9151aba 0x2a344c2e3042a 0x21a22b9c57b0ae6) (w 0x161c5de4765998e 0x3fdc6b1191a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,6287759922768338584462920419164164),(4,5172554243986944112202939708252212),(5,14631420108),(6,9187446923794593243177),(7,2040039),(8,119860593524871),(9,77077212075463598836686900),(10,419245489859181751221487988160039064076292),(11,12281348129),(12,792724804889280552),(13,631424380373024951038085087284),(15,59156649663194098976360092661241380869),(16,11843048403695915188229),(18,1878056025899728940),(19,3579051200253008257044),(20,4828476134962264234462901205556925385846882309),(21,515045625780947561594479673489),(24,972895731307323525),(27,125908377215129),(28,127008962437172),(29,77077101404006355901227060),(33,13318932063474063417350),(35,3136266277794537988117),(36,76902240428881920064158471762152778499561190157806954034101093729409568153618),(37,1121519462786007127),(51,454916893846011921),(53,79723788034088),(55,84121834545192),(57,9076703408957552648232),(59,79723788017704),(61,84121834528808),(63,15369674953),(64,84122371432488),(66,905332389907144744),(67,110511187370024),(68,117112150016204),(69,1121517267924459716),(71,14362550358),(74,959353042226012212),(82,71334740861516989099909253),(84,515044717463179285298995593348),(87,71938096854073946101915783),(90,62871780364736985262334088),(91,67102393526068135914086532),(93,1013423728363954336),(94,631419243951203861272698716201),(95,8449437548705657290792),(97,12544902946952722399284),(98,123155504037921),(99,569512871704780454913102643334),(101,631412290155629643059306758196),(105,123155570753623),(106,2109625638609076444636702149255176),(107,71946615422695656987404639681611186180),(108,123709488275657),(109,534853873785721179591352139921),(110,1040435979809603719),(111,125907236134964),(112,945858736622305427),(122,1918587496001439842308),(126,84122639949876),(128,8117414157133615882292),(129,1148548762098712766),(130,117107988783156),(131,7932924196748846948392),(132,436883252272406548),(134,84122639835188),(136,117108257234996),(137,66497856856305024539598900),(138,564565947767651439914572292244),(139,117108525670452),(140,117107988668468),(141,5756068780064155664437),(142,8154415732221512163463),(143,23204115247140507140061188321353419300399469436981),(144,534854176828846334940351094837),(148,172881056593825229180821824692001907785772),(149,1148548762098589886),(152,208914256535621),(154,631423777755140872549398274111),(155,74356538807131808950624400),(165,194069506990109),(170,1148543813490909337),(177,65894316423338275531956356),(181,12684853301),(182,981888633421389970),(184,1013427027905290373),(185,9187446939738719027228),(187,1950092727203307561),(188,1148554259388358860),(189,28991725588),(192,71637267464309880411791496),(194,31133566480215799031472148),(197,382823562458857484),(199,130869393196104343083196437),(200,616559429491383842711257882665),(204,103915459944500),(209,486442091438907409),(212,69124886197237511982590446160440631337),(218,68009087940328049276493959),(221,8301827553025110147208),(223,1396185709043703846),(224,229263543017525),(225,17114792032),(226,193520556646417),(227,68916741670850387210559620),(228,1032508491654038717615017730089),(229,69823399128566814393819289),(230,163),(231,69825498374173),(234,4501473983876278100009),(240,10773132750418941878276),(241,421967749281364232151374739157195912609813),(242,828757448319205416),(243,95118829854760),(244,125905692565544),(245,90718635196456),(246,125905154768936),(247,122112945239815046927032358),(248,1013422079700615325),(249,125905692565556),(251,125905155432500),(252,774709854475821097),(253,1026915284114505769),(254,1026911433608568873),(255,6493974569610130808872),(258,2150190453584585897409895756611588),(259,122105418738546643319390230),(264,628943061603883831368224251945),(265,74961333821382844891734056),(266,100617059360808),(267,96218475716648),(268,1040432680737505320),(269,100616522227752),(270,127005875298344),(271,127004801294376),(272,136901614051380),(273,5704687645),(275,819750800901324841),(276,846777896962129972),(277,1035923583015108649),(278,828760198978109492),(279,9076626847212990693416),(280,1116994424627699753),(281,130298638106656),(282,828752501121523752),(283,210015244574767),(284,3800484189480675475476),(285,89462466222551896017911816),(287,89464348038160787060326407),(289,31434764813860839438417937),(290,572004437380751413),(291,139649050722388),(292,1121513418693992488),(293,136901949841460),(294,828757449729155124),(295,9408956496197231910951),(296,6789194543930004275240),(297,828759099600830504),(298,833265996822650921),(299,828753601908244520),(300,77077544427629490158862376),(301,828759099466383400),(302,114851642617571366025052219),(303,2150158271677774314972788484948017),(304,38085074311363111413989420),(306,3726634162789711945748),(308,38387453524891685003911241),(310,262473513798528459466831339524),(311,69521167687169556727668870),(312,102266259734690),(315,959350843269857414),(316,13134550210374361554989),(317,229251731570733),(318,1062963875161702575),(319,65289853500017410397323398),(320,846777896961998900),(324,2576123542325499992177972234068009),(327,130302598029444),(330,93694924242954495960981525),(332,4095636594410358448172),(333,4259929638372424429939190039788397352238661676),(334,1148553160883134559),(335,69219341650732079926100000),(337,8080633274370245238932),(339,4501473983878291431469),(340,126455045546025),(341,347129557299729430860924514370621873004585),(342,67103500285673813031723156),(343,1117009266289844274),(344,136901613223976),(345,1013428677709635731),(353,11879702568),(354,1108007568621101203),(355,7674624743720103247912),(356,11879686184),(358,11879456808),(359,107598198429891477224464425),(362,8377266582831528379413276458934313),(364,8296317647994327530687072294838290),(366,12282388532),(367,12550823988),(368,12013690932),(369,1107986675685245100),(371,571987392802848788),(372,8449410521610939695156),(373,1585320401457192977),(374,762604010232545085105524555817),(375,8449338455220539523112),(377,8043717261627418091656),(378,136901614051368),(380,3416186),(381,127008962699471),(382,103916265316404),(383,101715899752500),(384,101717106917416),(385,136901614297140),(386,846774597487591476),(387,846777896022474804),(388,6936696433976699617332),(389,569518614692899599638619988113),(391,136903694671924),(395,130870131137938629398536230),(397,31435871731117794429165575),(398,3449161),(399,32439284269078),(400,1121512867729973332),(401,104465954168998),(402,99135754568062822179741766),(405,13023869716791220813832),(407,65289004850700932552532114),(408,101717107744820),(409,842263300809064500),(410,101717107744808),(411,136901614297128),(413,1031448572635545640),(414,828748653367795845),(415,8449622213886123122834),(416,572004987136548893),(417,103916332482613),(418,846777897297674292),(419,436900846740488224),(420,14942785995908504469570),(421,15975429841075831218202),(424,7674683292164526555269),(425,9408969982263881269300),(426,8301967167362874613896),(427,120960977658043),(428,136903627808952),(429,519972560360672178024530102026839299309612),(430,16711352416),(431,1121499673590530100),(432,1107986675685031988),(433,102763675765571676409503764),(434,9372008963212332482660),(436,12416639016),(442,123709689569484),(443,8052958443916097734495101457440774),(444,38387896246749454301323311),(445,1441221706256932893),(447,69520023849405603923410984),(448,140200551743650),(450,9408668240540165488680),(452,851275997957562420),(453,15302664292),(455,1107986123915952180),(461,347126400261530127876133889532154992558120),(462,262473514794769751731304177668),(464,262472003489934794403223273493),(466,4381527898809696953380541612195893),(467,9798992004),(468,1000329907469719609495763017768),(469,5172583966336020624312384185573417),(471,7859132714651801419830),(472,13134550210374361784393),(473,67076719624272),(475,262470492295739760873408970758),(479,93393320049403090404974596),(480,1035919733248090153),(481,77075441197039722376364072),(482,12617996332615961337863),(484,84122438541352),(486,7969952819276588228761),(487,140200014716980),(490,657605269384101928),(491,8449577176787116400692),(492,1026937276964864197),(493,14020966700132256464928),(494,1026932878649892996),(495,609122116668396912625144889384),(497,7674624745370176069774),(498,614083548896218667060020019253),(503,1002837821979234539649605582880),(504,1148531717184946321),(506,118211393167513),(509,22884556836),(510,824257148368265256),(512,1032478868691259581998532509768),(514,1035945575865450695),(515,963883583378350214),(516,38219686406716653011963690286304133173),(517,1035945575462789254),(518,9076626847212118368308),(520,1121514518205620264),(521,7969930299079226761256),(522,31133418946813200335183910),(523,67076719509536),(524,169328482099236),(529,1117016417613045964),(530,968374534258720808),(531,572010484829167638),(532,51181281963333589622364007778818039849),(533,69823399088004176815374468),(534,229254953082933),(535,1148539963320828061),(536,46733808017437),(539,64986515060303904690470952),(540,123159664861280),(542,1121531561642238004),(543,15053020595190753755202),(545,7674624745369370665000),(546,968391031027605556),(547,1148536116171317401),(549,1013430327178879133),(550,7563885725885284810792),(551,828760199582089268),(554,14021110830164813267021),(555,972861642084851845),(556,1878056025899515948),(558,1843352),(559,15385039463372227321873),(560,828757450198941736),(561,689131016531509288),(562,954848893110493205),(564,3726625148993387438109),(566,130307430523052),(568,15906668685),(571,534855083523314630902953484420),(572,140202162667718),(573,11843381705806361255968),(574,65894058020277164241461384),(575,4685909891718528278550),(576,9371945888629166178446),(577,15503982688),(579,1013430876867109017),(580,8302025743848468627616),(582,436900844458508320),(584,1031444175261311109),(585,1031427681042202664),(586,53331213230097),(592,999912929481662609),(595,101553347880813606199689249),(596,83566508015649),(597,8302025743848468717728),(599,7637857366808617689224),(601,1013430876934627473),(603,8449622213886123122823),(605,923348435066822791),(618,11363649242107862032389),(619,31435871780660140451487751),(621,31434764813860839572635665),(625,968387731620339857),(626,13134568225872584286281),(629,9408663730892553003060),(630,1013428127953821748),(631,1031444175261040773),(633,74357719596926305678991495),(635,9408758316379996889233),(636,118761685901447),(638,38387896273771601955577897),(642,972863841443651717),(647,15237433991083321770006),(648,27985092676),(649,53171695959888906963168605208712855593),(650,3099219652964123844614),(651,1107986675685253172),(652,122060287959238),(655,1148536666665328775),(657,8377402720568368475406257415856166),(662,828752501658509364),(673,14563409992),(675,102266460979240),(680,6896281735733863701920086403203078),(681,549494685581328457),(682,8449437545957214429236),(683,1040450275608510665),(684,59380138115104),(685,1040457422635442381),(686,1022420481855488052),(687,1022418281489924148),(689,549468294953148457),(690,127008962617540),(691,65965028594442885849791366539604541461),(692,571987392802979860),(693,3726679198787596525600),(694,1126023616599310493),(695,1112490274037334068),(696,936832844864520327),(697,121510330744989),(698,15385039467770273931300),(702,12818833440),(703,123160135106716),(705,8818480503926320889992),(706,193520556818461),(712,569517707998593444808683356343),(713,30528955996465788962897937),(715,27986010197),(716,1892504),(717,1116972981668667524),(724,631416522429119547930167156881),(727,53332622925856),(728,1031446924644491461),(731,69520577260744911948415016),(739,86321931657268),(740,1117016417277452492),(741,9076811512392852226209),(742,36059609722020470617676920475280834696),(744,136349105791005),(745,69822679785513),(746,9999917109),(748,15034138720),(750,216060880781411),(752,15436906723),(754,118208037281844),(755,544758907138869153592584994868),(756,4624934147632914851794180778467380),(759,9408839364680615075981),(760,7563885732483227066408),(761,609136323244053498928696819752),(762,8412688192242478899252),(763,7969952822025367101492),(764,64382089098034530724585524),(767,136903627317288),(768,65289410679057909309022260),(771,1148544913472086056),(772,1032556844406543650889256026116),(773,1878201162441334828),(774,1022571721747150195295640870967),(775,8449437548707335872564),(776,981871040161447976),(777,8302007711854148853800),(778,74357424381469331946012806),(779,130857387475110),(781,32946918338680239438708780),(782,210028196782127),(788,140203236540614),(789,4095636594410358423596),(790,481942341511716905),(791,9408879935012694573097),(792,8302025742199402209332),(793,186922815889476),(794,968374535735902355),(795,689132665597231156),(800,15348154995619142377510),(805,564565947324812473158914441268),(809,1648378493358686254),(810,1648386740299874350),(815,6004048859929685124468638841380872),(817,945840594076459060),(818,117108324327476),(819,1387138925357015081),(820,1144045712428351662),(821,968391031362986036),(822,9408870925616027345049),(824,12986944724889436946449),(825,8449401510561984184360),(830,11400556268543296331817),(832,65289927183388373817696296),(835,990910129816936500),(836,9076653869361651875880),(840,7563957790077264994440),(842,9408839381174766108724),(846,9408636703796895031348),(848,1121513416210718772),(857,229254953082953),(858,1121514519011033236),(867,6715317471448866209846),(869,140202431152343),(871,123709488226505),(872,7969822190145161551924),(875,968391031631585332),(876,1121506820416020625),(881,7969952819276588195880),(884,1112492474402897972),(885,16846151855),(886,936859236566106183),(887,1148555359436914863),(888,1107986125392388148),(889,1031424930250530868),(890,1148518521434742836),(891,8523364137141049434152),(893,16644030560),(897,702645110458195989),(898,999903581619593363),(899,1769950938648330244),(900,1121531561641410600),(901,1787965337157812228),(902,1860020734655873062),(903,1751958533056086060),(904,1823994134176776196),(905,3121495),(906,1842008532686258180),(907,684629065969598492),(908,27984830484),(909,1491011),(910,229254952820777),(911,9408623198495906701364),(912,3547445),(913,8080633258976881049740),(914,846777895552704564),(916,3318029),(917,3481873),(918,8486502182988188991648),(919,69521425955105635021865120),(920,3252501),(921,1112492474402766900),(922,74659618924862195027443764),(923,9150598480989296730164),(924,954875284611965065),(925,3318039),(926,628943060755671405290886438953),(927,23689936928),(928,9408956470915042017332),(929,3318043),(930,2629917),(931,30528513261074680861827077),(932,3514653),(933,3547421),(934,1031443075682607240),(936,1013427027905683604),(938,609126650177158998776142250116),(939,9187509990130280988712),(940,3252519),(941,6752228991040647921704),(944,572012681570361364),(945,9150566955790159380496),(946,74961444515354237941719180),(947,3547433),(948,117110270566547),(949,1783483730447679532),(950,59485508650031222213458178638443257922),(951,9150274191577006022788),(952,8449626700440837095464),(953,1031448572971753524),(954,1031441425005322292),(957,6936804518167793008680),(958,5704687636),(959,40878142403239150834437712644406395012),(960,614083246664763763402726342709),(961,421967749342159458715783104809592705564676),(962,8301863581822665949236),(964,314473646127131468941089906720),(965,614084151735684356859524358184),(966,9187446939737511731252),(967,3547447),(968,136903627317300),(969,14942340130748496445506),(970,1121531561642483752),(971,564565947324636809682494070824),(977,3547457),(978,1035927981531652233),(979,31435797944143150066507784),(980,616563056195096252046170423348),(981,886396201694690895436865437737),(982,119860794851473),(983,229253879078932),(984,9187451444438664544393),(987,1013423726082072711),(988,3481929),(989,3514697),(990,8043501078399138463784),(991,66497266479428222669914165),(992,14610298737421724516418),(993,3800484194429417726025),(994,1896082519909613618),(995,4685860351023115575328),(996,1148519072331235368),(997,31133049917338539434254358),(999,1117013668297089181),(1000,314468809722822692427899789365),(1002,959370087072161844),(1003,125909249400884),(1005,959367336481046660),(1007,136903426236500),(1009,14631419981),(1010,103669226418631032005124134),(1011,188574767759422),(1013,53332622688288),(1014,1013430326977044532),(1015,12618036865013211799574),(1016,122609976590540),(1017,6789108968389184995473),(1018,534855084150400344968112799890),(1021,64987622022585857348476960),(1022,7674552683927042113669),(1023,126034354072502719557836841),(1028,115457101795687044351639596),(1029,15385071003414905397316),(1030,3449189),(1031,3481957),(1034,13245230659421577183240),(1036,3449191),(1037,3375231),(1041,262474421489161483201370275844),(1043,8301994212603360124980),(1046,628943061641223229214865694773),(1048,968375087236694068),(1050,65289853400911828973822004),(1052,99135754568056224505733137),(1053,950360136957984820),(1055,1040455222470844551),(1056,6247244621162274576897000062631940),(1057,762603103169222970812420751366),(1059,1121514519010779269),(1064,186922681532467),(1071,85771571437601),(1072,614083548195143309218628640821),(1073,69219010019235597269631028),(1074,436899197473046560),(1076,136354073264332),(1078,127008962355252),(1081,8117540287063797243956),(1087,8449626689444714070101),(1088,14227914836),(1092,67),(1101,53332622573600),(1105,228701640040465),(1106,14056905430107952029764),(1108,140202229817542),(1113,572010485298888736),(1118,1107989974219956276),(1120,53332622860317),(1124,99135754595081671299113028),(1125,4685896380920115945494),(1126,175924612145169),(1134,68010268680581851062206621),(1135,107598235323386772274618404),(1136,8449626715836416032917),(1138,1040455223410811033),(1153,972895728220299359),(1160,940940827135368200462667366429),(1161,940940827135368202111934808093),(1162,126457260597391),(1163,53331683049501),(1169,7563957791726800871560),(1181,1540282755446136851),(1183,9371972920119111884869),(1187,3800421137435417001991),(1190,175928370511901),(1191,1396185707164639254),(1193,136349240836228),(1215,314468205850073573737623715848),(1221,124825428261900238379884582),(1225,1819512527802261548),(1229,25703202864),(1237,12618036868861838114889),(1238,12618036870511105556559),(1239,12618144956902162448454),(1242,210015244501054),(1243,1540282755446382614),(1244,69219341880469543971930260),(1245,229254953082957),(1246,1720444882952806462),(1248,3416421),(1249,3383639),(1251,3383607),(1252,3416445),(1256,7221260807318735326679160785797124),(1257,1116976829422428209),(1258,69824693289028),(1259,1540282755446104086),(1260,4685864854624353722423),(1261,1130524467246309524),(1263,186922815889428),(1264,1148539965267435730),(1265,1012731670111999233893572280337),(1266,3514711),(1267,3383679),(1269,136354543165644),(1274,65893467756002448489283726),(1275,1013428675763445896),(1277,119307279958088),(1278,14563311688),(1285,3579091736498884837398),(1286,3137889),(1287,101715093651496),(1289,2109625644049759195789689912344598),(1292,15385052987366054633508),(1294,3416405),(1295,2892117),(1296,3514721),(1297,2892097),(1298,1445708813008764960),(1299,30528955852337957577236509),(1300,3449173),(1301,1108009217821393049),(1303,9371981930071911170222),(1306,999917878962102407),(1308,3137857),(1309,14056914437307206746182),(1310,243207025469734916),(1312,855770251199193230),(1313,689132662241525788),(1315,828748653367820424),(1316,9371648620261259255829),(1317,113812205469850),(1318,999885439275049102),(1323,1116976830227316788),(1325,262470492037476332793191841836),(1332,7933005284632488460420),(1333,1148553160883421371),(1339,31435650338658765123092488),(1340,140202229817554),(1343,972890232944377992),(1345,3416373),(1348,8523368657784785150085),(1349,119310501748822),(1350,119307279974472),(1351,14020011941960398577737),(1352,1607831801718931476),(1355,936844940499099788),(1356,8523595831),(1357,12685009052),(1358,1878047778421514260),(1360,3514709),(1361,38387195256953955764576297),(1363,1013427024684064904),(1364,123709488152729),(1365,3383655),(1367,1720444883154198590),(1368,116010826260646),(1370,1819512527466643500),(1372,3579091736498885148704),(1373,855785096552194183),(1374,8782530966338594028248931724574726),(1378,279253417023815712),(1380,67073766359060),(1383,3113087),(1384,486444290798141513),(1385,69825498636343),(1386,9076816019291618295955),(1388,67073766473764),(1391,7933005263191407755409),(1392,113260906021007),(1394,69822679760934),(1396,572012681570435113),(1397,1121512867863625780),(1398,16711352446),(1399,136901613240372),(1401,1396185707164614694),(1402,1724930340168548422),(1403,571987392601571360),(1405,8523333664),(1408,5152286701149666042906179533938824),(1409,76775054650753708889211022),(1411,572013781216305193),(1415,972894631259349128),(1416,2809978),(1417,999917329071923353),(1418,572010484829167686),(1419,572010484829143110),(1420,125909249663172),(1422,31435650338658765257310216),(1423,257520848090832965900962103304),(1424,1117016417478811854),(1425,38387896201690914952200230),(1426,3800484190580992712745),(1429,25503309946),(1430,3449129),(1431,13134545706772720951337),(1433,9371945888628964851854),(1435,1860040527677186103),(1437,67076719362077),(1438,279252317310844960),(1440,67076719624224),(1441,1148555905367113890),(1442,4990042280206309504225031604084884),(1444,135254628827351),(1445,1531279404348096585),(1447,819738703588761687),(1450,6789122479188066598984),(1453,4685909891718528180241),(1454,631424986976031819071848169606),(1455,1878068120661958733),(1456,2629754),(1458,136904633729126),(1462,14905446627756126642193),(1464,1711543788449021997),(1471,314473646274736963220564008998),(1474,14093884496543895789647),(1475,1126021967331893405),(1476,140202431127709),(1477,1117016417478754461),(1478,135805055565988),(1484,1148555359906676919),(1486,175928370339857),(1487,1148553160883396798),(1488,27985092628),(1490,1121531561441304760),(1491,1031448573777313925),(1492,8523276320),(1496,28723027988),(1498,8449599696438547423365),(1499,1121500773102272665),(1501,9224480046622218576019),(1502,69825498693664),(1503,69825498636320),(1504,945853788819980435),(1505,107598235323386772274356229),(1507,999887088743768206),(1508,2150098843603716459575852614696964),(1510,436893148481191968),(1511,27984830500),(1513,12618144960200965808201),(1515,549486988999696413),(1516,1121531561441165465),(1522,972878685320454165),(1523,972878685119127700),(1524,2793580),(1525,67076719624221),(1526,936844940499099784),(1530,69824693288980),(1534,31133049908330788611571716),(1535,1013428676904648840),(1537,7969822193993922060423),(1538,3800421139085892173844),(1541,210019539738718),(1542,972878685320454277),(1545,103064763508823717417771046),(1552,13208332683068834390054),(1559,8191178622027722629265),(1560,7674638256168252801159),(1563,963883583378350223),(1567,14647097636781151133702),(1568,16644841598),(1569,123709488275639),(1575,136903627710648),(1576,136349105922089),(1579,140204377366732),(1580,954848893111279751),(1581,125909249663177),(1584,210015244632126),(1592,108202698242201285109932073),(1594,136354408882380),(1595,11437373169107428777991),(1597,74961075566961964667256977),(1598,9150580475938649784477),(1603,3113019),(1609,81922139791442),(1610,1148547662855405744),(1611,13208337187768711176199),(1614,1117018058960478249),(1617,968378385771675814),(1618,999920074092650643),(1619,210015244501051),(1620,136903896260761),(1623,175930383753248),(1625,17614238560735380225243086713983975468),(1629,1148555359436914878),(1631,14610186140833836236816),(1634,67707889651730002742575252),(1635,932341890627543180),(1641,127008761110703),(1642,572024229194088480),(1645,2629759),(1648,16644833407),(1649,7969961829224622252167),(1650,1148536116775297159),(1651,6004202366610951594307411272564744),(1652,63473212927221098099327446318045315116),(1653,186923084324932),(1654,1117011469273759942),(1656,1117003218775326857),(1657,1720480069539577939),(1658,8523368657784785150088),(1659,136354073288905),(1660,68916741670855888258367620),(1662,8265136754348713410696),(1663,572010485298741280),(1665,67103352950413652873314438),(1666,564566552341255224669725327508),(1668,1616826354777866278),(1669,122408425186410819356295234),(1671,38387195238940657974698025),(1675,123708951216273),(1676,279253416822439958),(1678,7969930301278451204229),(1679,972888033719361671),(1680,9076770979996205965513),(1682,1108004270019092678),(1683,1013427027301343385),(1687,1585320400316342304),(1688,69824827531284),(1689,3579091735399373209620),(1690,8523395679932774629508),(1691,210015244632158),(1694,972891882211311687),(1695,871608923411475773052359835680),(1697,125907840344228),(1700,1396172513025081391),(1701,421967749342211455522458759613479662010372),(1703,7674638256168252850309),(1704,1040457421293019302),(1705,1148538315999994054),(1706,8302021240249244057760),(1709,16846110911),(1713,136904097587413),(1714,68010268698597898839072796),(1715,125907840303268),(1716,3137658),(1717,3137663),(1718,8523595838),(1722,7785431311701242953865),(1724,74357424381469331744686214),(1726,972878684850626696),(1727,972878684850626695),(1728,972878684850651145),(1729,436900846740176918),(1730,1108012517094318255),(1733,990912328840544404),(1737,1121496924476006553),(1739,129757876101284),(1740,4685936918815998386249),(1747,12654934865557425012774),(1749,31133566480230643780583444),(1754,169328482099220),(1755,8301827550826086908040),(1757,1540340480276619346),(1764,1148544913740783817),(1766,140202162692249),(1768,8302034753247350743200),(1770,31435650307130816536387592),(1771,1040450275608510599),(1775,8523409190731657060485),(1776,67103500542410881387511965),(1777,1108004270019068111),(1779,972888030699487377),(1782,972894631594926228),(1783,1108004270018969747),(1785,210015244501047),(1788,8449622214436684669076),(1789,999917878962151559),(1790,77078282337941328869294242),(1791,8781663611061588770958),(1793,1720444883154165815),(1804,136905774383158),(1806,69824693051421),(1807,1040449724912705683),(1811,1013428675763445908),(1812,7969898764533436194951),(1813,8302007711854417354900),(1814,572008833413857312),(1816,972885833756647557),(1818,136903493345433),(1820,136903627563161),(1822,136902688039065),(1824,68916741666347340694462600),(1825,7748194942240954539450896461873196),(1830,140200014921894),(1831,3113051),(1834,65289853509024612403519621),(1838,8301958157414907936913),(1841,140203236565190),(1842,140202431144134),(1843,140203236311206),(1847,15089819494550180372486),(1850,67103426629303556788863118),(1853,8117288054694178087052),(1855,5030592243528567713122289458512017),(1856,1013431976379072665),(1857,14564368470),(1860,279253417023766550),(1861,9187451426842921345160),(1863,9187451426842921345172),(1866,4686022490505305563183),(1867,125732122554547016065908743),(1868,2531455),(1870,616561847379731896039025410102),(1873,67103426624814250611327118),(1874,1396163716931960851),(1877,69822679785510),(1878,215421516141055859897210675204),(1883,1022438075987951764),(1884,1108009218089877719),(1886,136903760986196),(1887,1116979029519540358),(1894,6247229765881803170348101124898822),(1896,1387155418165714973),(1899,262470492037476332790507159556),(1901,14906410421715883860000),(1902,99135754568063921825587268),(1904,999917878961954963),(1906,47834460495901),(1908,116010960257179),(1913,119687567288493311217205314),(1916,15975348768584748933125),(1920,89464237222577361335427080),(1922,1108016365720846471),(1923,4685909891720541708343),(1927,3136189716049103593478),(1928,954875284611965077),(1935,15101132872),(1936,9076770979996205637767),(1938,7181353014),(1940,1819524075560099884),(1941,124826276812127629019258942),(1943,8523276336),(1947,7969700589106596290695),(1948,1387137825644060713),(1949,13208422760010325221414),(1950,14647106643980540108804),(1953,945856537599049875),(1955,11806488217656794357777),(1959,136901412257846),(1961,4665484110048257434146167671890056),(1963,1720444884832075831),(1965,1387164214124421140),(1966,14905446623357811671084),(1967,1013420427345821841),(1969,10920940892388331790341),(1971,999919526551462041),(1973,891803995416363143),(1976,55528357437472),(1977,25501999173),(1979,25502253107),(1981,140203236565158),(1984,3579091736499086163988),(1985,1148538314254688409),(1987,85772108308513),(1989,7969898751339095335045),(1990,10957834409674621231145),(1994,6715317451105015078933),(1996,968384431072116881),(1997,12617964804669790674951),(2001,88520954478620),(2002,88520953921552),(2011,105015642783906),(2012,7010550964266418249873),(2015,127008962281581),(2019,1121500773102067859),(2020,67102135280663800927486109),(2025,1878056575655624781),(2026,55616233018501828744486933),(2027,105016045478050),(2028,1026935627428962436),(2029,169328750534676),(2030,10920940906132227260433),(2032,1031444175731146949),(2033,122406174444905658178486278),(2036,1387164214258737193),(2038,973052910991602402545413726274),(2039,7674764365205163180177),(2042,102266460979345),(2043,169334790332452),(2044,65803722637912206327439342975991750722),(2048,6789122479188067098759),(2049,175924880678944),(2050,628941247698933842577433174152),(2052,3099219652963989602310),(2054,21103644623539124252712787714802597892),(2059,74357719596934553090506952),(2062,3578947602616963858461),(2064,26296830121038208045301764),(2067,1108012517295775942),(2070,932333093527847048),(2073,9076694405056833142919),(2077,8486484173537817460935),(2080,140203236565127),(2081,972894631259168916),(2082,851274898043265171),(2083,9372067502859924521014),(2085,314467903397433403023907340317),(2087,1013420430231543953),(2093,59376849362961),(2095,2924897),(2098,828746454008995975),(2099,122603734573088),(2102,74357719596934551144153265),(2103,571997517233665424539738456211),(2104,999917328870719671),(2105,9408879935014238273736),(2110,210021687222327),(2111,1531270608053706825),(2114,1585336894332985417),(2116,14905469169393964777511),(2117,8302034753247350751377),(2119,107606942200102011332567113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752651 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da46718d2104fd 0x9fe29284d90d62 0x25ca292c6bd0f11 0x2d2400547898446) (w 0x1a6c1548ca29007 0x21a2154c91520e2 0x112e29586cf0896 0x14ac3678eb90015)) (q (w 0x9c60e682708a57 0xe22367c1cd1685 0x7342fc4389839a 0x1a760e6869c8bf3) (w 0x3eda156c1cd0559 0x73438f4805839a 0x201e0e68fc88e3f 0xd52410c1cd185d))) (q (q (w 0x73469a4355839a 0x20ce0e6906e905f 0x35d21c0c1cd0701 0x7347eb4837839a) (w 0x1d560e68754907b 0x3fd2424c1cd1bf9 0x73406d4853839a 0x179e0e685e681b7)) (q (w 0x32a437c1cd14d1 0x73427540cb839a 0x197e0e6865e89d7 0xbba05bc1cd016d) (w 0x7341e142ef839a 0x1dfe0e6877e8787 0x151a21bc1cd086d 0x7341c24547839a)))) (q (q (q (w 0x9660e68258870b 0x16a201dc1cd0075 0xaa40cd41cd839a 0x16a607f83c88553) (w 0xaaa438c14b0b89 0x16cc1c38a790d26 0x39d415442ab8a66 0x3b843588eb90366)) (q (w 0xaa674089150a5e 0x21de4d48dcd1139 0xa441cdcd1351 0xe16980e701da) (w 0x69444e8ba91105 0xaba445c8b9110b 0x228644582af85a6 0x1e3c39080031b69))) (q (q (w 0x2b3c572884f041e 0x3104001c2d306e6 0x263445c89510a06 0x27d2450c99d1142) (w 0xdac43c8ca30362 0x22cc6b684a51692 0x3c8445c81a512ca 0x3a0c2c38d2500a6)) (q (w 0x2c4c35884d90a06 0x228449b889d04de 0x14e4c6889d1106 0x16fc842879b0a25) (w 0x6940a587af10e2 0x126c464414b81e2 0x22e4029878884df 0x6cc0908d0280a7))))) (q (q (q (q (w 0x1d2c0b281490b46 0x22742978acf109e 0x25cc07888790342 0x184c6218c411172) (w 0x14bc4508937066a 0x2632090c89d00a6 0x59615788b9110a 0x24dc24dc3350ded)) (q (w 0x14e029889d02ca 0x14920b2cdcd12e5 0x6944b289a112a2 0x21dc4c680531172) (w 0x28aa029c8b90f12 0x48444e86ad09b2 0x3a64768451380a6 0x24dc4d4851312e6))) (q (q (w 0x2274090849b0dfa 0x14a090c0531172 0x168415445139886 0x144c4b98e1d1352) (w 0x14c45c88a1126e 0x359a154c121113a 0x2b244ca83ad03a2 0x21a407884690862)) (q (w 0x144c4728eb912e6 0x25942e986bd126e 0x2274029852f1172 0x310415486ad0242) (w 0x1f1c4b9405380a6 0x22e40d285031116 0xb2433c41219352 0x85417186690c8e)))) (q (q (q (w 0xfd40438335086e 0x1fec02942158d62 0x1cf2154c8b9034a 0x10de3a68d4300fa) (w 0x3c421b87611329 0x21a410a82a912e6 0x24dc3588b4919ee 0x14cc4d483f50242)) (q (w 0x48645c889d00a6 0xb1425c8d1d12a5 0x14cc2d9851f088e 0x227402980870d52) (w 0x1d3210ac98d0242 0x29e422382c5106e 0x3c40c289950b66 0x14cc45c888b12e6))) (q (q (w 0x616354889d00a6 0x8540c282ab126d 0x2274029899d0242 0x20dc67a4121931a) (w 0x14cc5a4855719ee 0x4840c2ce1f0d5a 0x72a090c89d00a6 0x399c6a9869719ee)) (q (w 0xeb421841cb8c52 0x2274299808717fe 0x48406c89731172 0x20b44ca421580a6) (w 0x1ac410a8f5b0a56 0xc42789370e42 0x254428189a9159e 0x25cc45c80f1113a)))))) (q (q (q (q (q (w 0x2674029812101b2 0x254a06cc1210dfa 0x36470f883f1512 0x14c29981210982) (w 0x24545264053913a 0x366270814f0a42 0x268407283631d7d 0x50407d83c881e3)) (q (w 0x28348424121828a 0x3d9c4344215970a 0x138406d42a998ea 0x3641e440db968a) (w 0x26d407885870eb6 0x1ac408389e71452 0x85449b88451096 0x6ac35e8245159e))) (q (q (w 0x26a44b280530a06 0x22742948973133a 0x90402e837681e3 0xe3421482050ed6) (w 0x124372836b06de 0x279c514831d046e 0x212c3d187670e42 0x3ac079884f108a)) (q (w 0x14945678215126e 0x21e435e82450efa 0x25cc0788623092a 0x26844a885030a52) (w 0x26a44b28053113a 0x53c6814049933a 0x21841e4806f18ea 0x1f3c340813f0af6)))) (q (q (q (w 0x14c44e810b0356 0x1a04122893680bb 0x140c02e89730356 0x2d12078c053113a) (w 0x2c1c49b81ab0d62 0x14c44e810b09b2 0x1ac406d4107933a 0x9143be893701ca)) (q (w 0x25cc24a88791f4a 0x26a402480f1020e 0x14c0b0889d0a06 0x10b4136404992ca) (w 0x1fe40c7827b179e 0x1df407982d31002 0x39940ff80c681e3 0x10bc2a387bd0bde))) (q (q (w 0x1d6c49b40c78b66 0x1fe45d080f101ca 0xf240638879038a 0x140c0d585b301b2) (w 0x1aa44b280531342 0x227429489730092 0x419419e8952818f 0x8c41c383aa820f)) (q (w 0x12540728879020e 0x14c2d980d90efa 0x25cc02486a912ca 0x31e063889d0a52) (w 0x3665e781d30c15 0x25cc1e485d5027d 0x6ac2d98dcd058a 0x63e3548053113a))))) (q (q (q (q (w 0x227218ec0c70092 0x1df20b2c04902ca 0xe1c118836397ca 0x22740d585b30e5e) (w 0xc74063804900a6 0x254a024c98d02ca 0x1c6038812f0c6a 0x3ec4378a7f19d9)) (q (w 0x14c0d587811f16 0x104a063c89d0a66 0x4be29984ad07e6 0x22740438213018d) (w 0x6dc0a240c780a6 0x1e647a388790106 0x8241188af3138e 0x14cc029830d05a6))) (q (q (w 0x2a445974165913a 0x338c21984c9075a 0x39407d8ebf10de 0x10dc0388995027e) (w 0x25cc67b886908ee 0xfd413f8b491f16 0x227429980530356 0x26a40b289370d62)) (q (w 0x26744c68049018e 0xaac75f878080e3 0x14cc02981ab0a3e 0x1c402480c7113a) (w 0x4fc27c8ebe8093 0x6e429784871716 0xf22038c89d00a6 0x2aa40388915178e)))) (q (q (q (w 0x12402981b90b46 0x138c6284071913a 0x5041b582310722 0x167c6fd8ebf0e5e) (w 0x2b3c42787a31716 0x1c424386fd1352 0x12444e852f0372 0x2374225407180a6)) (q (w 0x1c40dc852f0b46 0x12644e80530092 0x24dc28182451351 0x14a44b980490936) (w 0x3c40e24071913a 0x189c0208042818f 0x1ed418c841b083a 0xf642cb85e30f0e))) (q (q (w 0x1e1c14a4041875a 0x102021c77d085a 0x3dec30183e10402 0x399414682850932) (w 0x1ef42e682c7132a 0x13dc1b580430102 0x31c43c85f10bde 0x151c138877d01ca)) (q (w 0x1c42d9842f0c0e 0x26844a885030356 0x25944c6860500a6 0x25cc024849b126e) (w 0x2652020c89d0a52 0x25ca021c42d0382 0x140c4d4805d048a 0x12444e849b126e))))))) (q (q (q (q (q (q (w 0x31f2020c041031e 0x2d2426c87cf1bc6 0x1ffc0d4405d8d5a 0x10444e85030c4a) (w 0x172038c98d12ca 0x18bc382405d8a52 0x8c44d481070b66 0x6ac024830d0ba6)) (q (w 0x732063c89d00a6 0x26a42d980f1870e 0x21e4063893719c2 0x1df424a899501ca) (w 0x227402e897300e2 0x26344b2804900a6 0xffc5c540418082 0x14c44e84871552))) (q (q (w 0x122020c0410092 0x10644e8041030a 0x1261fc85330395 0x2c045857b0811) (w 0x176190892880a7 0x1c640b86c10f55 0x96c3018a2f0e71 0x98c164864503d2)) (q (w 0x94c3d2825a8117 0x22c4028688818f 0x3446da40fb866e 0x1e1c3908abd129e) (w 0x2b3c10782f9109e 0x3aac35e82d306e6 0x178c1ac8337110e 0x34600788971112)))) (q (q (q (w 0x59644785030489 0x3440b280fb110d 0x346351800f113e 0xe8c5a086df1475) (w 0x1af457d8acf073e 0x14a07dc6230a4a 0x34945a48de30b62 0x3c26c85271ac6)) (q (w 0xb2c41040538d46 0x35e20b2c5ab0616 0x1a6434b851d2066 0x1a8c08f84671632) (w 0x19a433c885306fa 0x190c0d6809f152e 0x3c0b2800b097e 0x1adc171411f89c6))) (q (q (w 0x19a433c82cb023e 0x190c04f84bf152e 0x221c27181650016 0x217443e81ad160e) (w 0x14c44784950296 0x225c446889f1126 0x1bfc06888891132 0x296a029c6a3001e)) (q (w 0xec41d040d18b16 0x77c4de8841170a 0x83c42a8721101a 0x213c4258ad90f8a) (w 0xdcc7558e9505f2 0x1af456782a705a6 0x139c1ac8337110e 0x176c44c88890a06))))) (q (q (q (q (w 0x47e00788970c3e 0x10fc65785bb05b1 0x13c4847829b19d2 0x2154514880d046e) (w 0x133c3cd87b5102e 0x1acc10a884b099a 0x1af45678553054e 0x222408f888f076a)) (q (w 0x223430f85db1132 0x22541ae800f112e 0x341208fc053113e 0x2b240728b491bc6) (w 0x76444f86a30d7a 0x13640298895023e 0x1f020a5c0410a4e 0x30fc27181650fc6))) (q (q (w 0x8e41378ceb0e06 0xed444b88991112 0x21741ae888d111e 0x1eec5508fdd047e) (w 0x221c40988110ece 0x52c4478aa3059e 0x227c44a862303b2 0x14c08f8897111a)) (q (w 0x10437c8041001e 0x1bac1158ca280a7 0x46c1d28bbb1ab6 0x2c6628b0f005a) (w 0x348413f8d631692 0x338c007807f0bc2 0x14c43518ba504aa 0x83c28a402d89b2)))) (q (q (q (w 0x36d4572894f0832 0x1e5444382d30006 0x1a8c28184e7005a 0x3c44b88890a62) (w 0x1b5442787210f1e 0x52001c5b90d7a 0x10c40b481d708b6 0x3e1c43e82f71fb6)) (q (w 0x2e7442e819108ca 0x223c12288870822 0x226429885030006 0x213c3a587210f46) (w 0x1b5442289e7046e 0x3c44b889f0d7a 0x104029835d081e 0x1642001c0410df2))) (q (q (w 0x5619c8e8b0312 0x5a425f808d0ae1 0xb64538867034a 0x267c4b386230cf9) (w 0x2e740168a991b6a 0x1c645d8879b0e92 0x37b4072810b002a 0x378c2c383e10022)) (q (w 0x358c69286150f62 0x14d4351800f09b2 0x36a008cca90bfe 0x36c43340159f4a) (w 0x12540cf80e51f2a 0x24c449480fb0efa 0x140c2e98f25124e 0x292400a887a805b)))))) (q (q (q (q (q (w 0x1df424a822301ca 0x3c016896712ea 0x442ff85350d46 0x174c49840119c72) (w 0x2a6471c892c802b 0x1bfc4c78d630b0e 0x3e8c74e402d8022 0x1df470e85d301ca)) (q (w 0x263c2ff802d12d6 0x1be400885350dfe 0x1c740388ad88023 0x8444cb863d03b2) (w 0xfd4654800b086e 0x3c16985d3133e 0xb62ff80110a6a 0x24bc7cc81d91fed))) (q (q (w 0x2c5ce843710ce 0xfd465487a30e42 0x24e435e86d5109e 0x3c2ff8e39005a) (w 0x3d3a008c0110a6a 0x1be40088e39005a 0x66a001c0410006 0x54413840118782)) (q (w 0x1064f5908a805b 0x192423940538976 0x2bc0164071814e 0xf8c6a789531496) (w 0xb632c84b50166 0xa8c366828b0685 0x2ea057cb870e46 0x76456440bb8706)))) (q (q (q (w 0xb3463d40fb932a 0x123c61b411b898a 0x2cc054411f9606 0x52e21389a88153) (w 0x1fdc369845505d9 0x2c020b2c8450ef2 0xf2409e41698102 0x62657a86e0830b)) (q (w 0x63e1f38623163d 0x166a0c8c6231315 0x379c0cd80ff021e 0x694512837a821f) (w 0x3b43618ed68353 0xb9c66a847b093e 0x163c0d2837b0352 0x11fc092812306e6))) (q (q (w 0x69c39f82ea8353 0x1c4484486e68397 0x39c02286c513ce 0x33543cc81df03ba) (w 0x40741738e2d1d12 0xdcc16981a506f6 0x260456989a8808b 0x163c825420f8006)) (q (w 0xca41fe822e8423 0x84e19a86af043a 0x2b410ec0ff04ed 0x163c0d28bbc845f) (w 0x8e600189811352 0xcd40d587690309 0x2c544b9823f8216 0x26044b289a907ce))))) (q (q (q (q (w 0x227410789370006 0x2672122c2391172 0x24dc44e82450426 0x12940c74245841e) (w 0x288c5ce418f80c2 0x8947b5425585d6 0x47c6798506844b 0x47e4f389c307c2)) (q (w 0x21a2131c0750edd 0x15ca016c923005a 0xb2c3df826f99fa 0x1c8c4da836b005a) (w 0x98c11283a7012e 0x21e445c810b0ed2 0x83c49b811f13ce 0x259412282551f4a))) (q (q (w 0x26a42c7889d0472 0xb600189810b72 0x2c541f48f0f0ef9 0x259410789730296) (w 0x47e4d480031302 0x1efc16589230ec9 0x89644e810b0e46 0x26a408f802d1035)) (q (w 0x47e1c19004805b 0x8962dc826f0449 0x9c405681511481 0x25c04e8953100a) (w 0x1da4131811f044a 0x26741f38b1512e6 0x95443c8fa5005a 0x24dc4d4858f113a)))) (q (q (q (w 0xc4c08965041e 0x8e445c82450b72 0x5460d3818e805b 0x42c0c7ccf1027d) (w 0x103c4b989fb0ed2 0x11c3be42458356 0x22e41228b150296 0x227400189810472)) (q (w 0xb410789371352 0xe4c076826c805b 0x1e8c38c8bcf08be 0x20043fc86c114b6) (w 0x71420b82bd0572 0x6944d08951122e 0x26042c68589126e 0x11e4b284a50006))) (q (q (w 0x1132076c0a1019d 0x8cc148414b8136 0x110c04c81e70932 0x2c40ae8270841f) (w 0x12840cd819710d2 0x12d401542338362 0x83c1c082328057 0xb3404081b10296)) (q (w 0x59c3a283928297 0x654046836b0292 0x23605681ff0336 0x9c443480a10899) (w 0x65c058815902b6 0x2040d884a10336 0x744100801883ff 0x7fc1b58b3d158a)))))))) (q (q (q (q (q (q (q (w 0xb340a5808d074e 0x21e40d8808102d6 0xb444e8587008e 0x24dc16981a502c2) (w 0x1c8418b8ecc8033 0x48c092831104ea 0x1fac44d848d1002 0x254400c85851b06)) (q (w 0x24dc16981a51342 0x32ca00cc0031302 0x32ec35d84170ac6 0xc7c4ce836b06e2) (w 0x26844a887cb1d12 0xc4c08965005a 0x3b6a023c2d3034a 0x3bcc3c98f3d0042))) (q (q (w 0x98c0ad886908a2 0x2b40a4821d027a 0x2544250819b032e 0x16242c381a51342) (w 0x6c400189810b1a 0x75c5e44021913a 0x2cf456282730d82 0x841b583811676)) (q (w 0x125443c80470246 0x25442c385890b1a 0xb4c0d2802d1342 0x259449b8ee512e6) (w 0x6411880031302 0xdc40eb80d68043 0x123436088010246 0x2fac2c28d830fd6)))) (q (q (q (w 0x268449b80190042 0x660d280031302 0x79c19a84610709 0xcd43e4838500f6) (w 0x12fc2c18b988043 0x2c411986cf0136 0x1d41c381b10336 0x33c3378b9e808f)) (q (w 0x99c165809902be 0x1aac0038075008e 0x1e1c381b1032e 0x191c83981fd0521) (w 0x214c43480110142 0x5640ad8e4d04e2 0x2b400383a705ca 0xfc40cd81970162))) (q (q (w 0x5ac24a88790362 0x64010838702c2 0xc4b2889d005a 0xa5c15d8260800f) (w 0x2fac3f5889b0d82 0xc3401080070b0e 0x1b7444e89a10032 0x2ae2003c1a5005a)) (q (w 0x39fa008c1a51182 0xe6200cc77d01ca 0x2023c39316da 0x3cf407b84d30fde) (w 0x2a0c6da84190046 0x1e643cd89c71386 0x1e4c3988759008e 0x62c685891de6))))) (q (q (q (q (w 0x1e3c38c81e3179d 0x20043fc863b0c7e 0x1842011cd2f0ab2 0xf14804408d8102) (w 0x270c6da84191276 0x170c40087f70e42 0x8c04688790002 0x25442738b890f16)) (q (w 0x2594016889d1342 0xc4c080071172 0x30fc77985be8003 0x1f843fc8f9b1a5e) (w 0x25cc265877d0086 0x25944d089510002 0x81a000c0031302 0x199c6da84190a2a))) (q (q (w 0x1e6c4e38a8318ee 0x8e1698edb0f32 0x1ff41f1836b016d 0x200425a80b302ee) (w 0x1e4c2288d2f10d2 0x16242c6849510f2 0x6ac4b289510b0e 0x427380231712)) (q (w 0x1c49b802d1172 0x26840018981113a 0x27c73d81068133 0x6ac23a88690ae6) (w 0x145438c40d78216 0x360c24687f9024a 0x21e406b87931a5e 0x8c04c82550b5e)))) (q (q (q (w 0x26844a884e71712 0x41188965113a 0xb44c080071172 0xd8a011c9370006) (w 0x8c401189730a96 0x16e444e81ab0002 0x24dc00180071172 0x1df407288608003)) (q (w 0x2345c489730a96 0x22e42dc802d113a 0x21e40cf8003000e 0x15ca011c001034e) (w 0x10bc6528853198e 0x26608585ef020e 0x227403a80970449 0x22e40d38879033e))) (q (q (w 0x15ec0be4097800e 0x2640a78c57013e 0x42c832809712a6 0x1c45c802d113a) (w 0x40d38879033e 0x25ca04cc0230462 0x8c11880990032 0x40cf81a710f2)) (q (w 0x62dc8003113a 0x227400388b9047e 0x1cac05580c08033 0x2e742c3879f0336) (w 0x18425282bf04aa 0x98c04f82248047 0x1da4011887909ee 0x259444e81ab070e)))))) (q (q (q (q (q (w 0xb400388b90002 0x8444e40198032 0x2660008021805a 0xa5c15d81d908b1) (w 0x1fac44d848d0ff2 0x161c07840ab8b7e 0x26424a88790156 0xb444e801912e6)) (q (w 0x400388b912ca 0x15c404b87da8033 0xe1c27b84bf013e 0x1c45c8001005a) (w 0x227400c81a710f2 0x2d2c0ec83fa812f 0x8ac2b289950133 0xb940be8e4d08ce))) (q (q (w 0x132c09f8263029e 0x3afc04b89730a96 0x27c25f8571152e 0xe1c7c184f7011a) (w 0x640cf81a710f2 0x259400388b90002 0x260401685b9113a 0x1b0459d40018006)) (q (w 0x1e3c98a5b1326 0x13544c98f3d1d11 0x11c3cd8a8304f6 0xb4c0338ef30f26) (w 0x218200cc58d0b12 0x21e40d88797043a 0x26044d089510032 0x1fc4ca8003126e)))) (q (q (q (w 0x444e853f010e 0x59c073814c808f 0x213c390874b05e2 0x18ec04987430db6) (w 0xdc416980071326 0x9ec15e88a2811b 0x236169808d0127 0x25e43c81b1021d)) (q (w 0xe6c55a8d491339 0x3943608711138e 0x1e6410081dd03be 0x42459d8123024a) (w 0x3a244a68ac5167a 0x26042dc89a112a2 0x265449b82d30006 0x227429f88b900fe))) (q (q (w 0x143a060c02d0002 0x77c42283e11e7a 0x33dc56c86d50826 0x25442a786bf09a2) (w 0x24dc16980031302 0x1fc4ca889d0a7e 0x39c6a540d78002 0x1c8438c899d09aa)) (q (w 0x20043fc8cbb0f1e 0x127443485c10d92 0x1dac06b808d08ea 0x260401689a112a2) (w 0x1fc4ca82d30006 0x2274000853f0dc6 0x24dc1b6837106d6 0x25c49b82d30126))))) (q (q (q (q (w 0x315c02380c106d6 0x429f802d0dc6 0x51a023c8b9113a 0x6c4046cd7f043a) (w 0x289c15f88790106 0xb4c45c80470462 0x265444e853f126e 0xf92023c00100fe)) (q (w 0x14fc023810b0356 0xf92023c89d0002 0x67c0d288b90216 0x444e853f008e) (w 0x114c5148632808f 0xdb41ed825f1096 0x1fe41c983990b8a 0x24e2c685890f36))) (q (q (w 0x2724288842d0c11 0x16fa04bc77d01e6 0x254404b87f90126 0xb4c000840f1342) (w 0x26040238973126e 0xe040ff40938006 0x1314041811b058e 0x4f411887630b5a)) (q (w 0x24c0d388790106 0x1df415780e50356 0x227449b804712e6 0x872023c001005a) (w 0x21c19a814300e6 0x14fc01680470d56 0x332039c89d0002 0x13140d8813f045e)))) (q (q (q (w 0xe6443c82b50106 0x6945e7879b119a 0x76444e853f1172 0x403f899500e6) (w 0x444e84e7048a 0x840234073808e 0x100433f80968043 0x21e45ce879b0e3a)) (q (w 0x161c2c4858d039a 0x22e4000840f113a 0x1cc4b980210446 0xb41c380031302) (w 0x1f846dd4093808e 0x1efc2338043086a 0x13dc179809f0596 0x2ac0d388790106))) (q (q (w 0x6ac7c18cf70126 0x11c000889d070e 0x1df407284cb005a 0x25cc01082231172) (w 0x6001898100e6 0x860528071016d 0x2046db822f10c1 0x21e40d9853b059a)) (q (w 0x1bf44d48ba90342 0x2274000898d126e 0x1c8c2e485d6805b 0x14ec0b8803513d6) (w 0x42c69385770372 0x2a9c15983c88087 0x2274000898d0a76 0xab2016c02d1172))))))) (q (q (q (q (q (q (w 0x1f44620404782a6 0x25444b2802d12e6 0x44c689811342 0x3592038c9370006) (w 0x1de45c589e720fa 0x39475f8db507ee 0x22e4000898d113a 0x24e595867880e7)) (q (w 0x25cc218807307c9 0x6cc37e89a9005a 0x10ec1d68413126e 0x1c42a280870982) (w 0xb6000898d113a 0x6cc71385a90289 0x44c6853b066a 0x2652038c89d005a))) (q (q (w 0x9440e881e91b56 0x86c19188050592 0x3f5445c813d1d7e 0x435e8bd71f46) (w 0x1c44b984cb066a 0x22740168213133a 0x31044b280031302 0x3082039c001131a)) (q (w 0x26541da861f102a 0xc9c10088051372 0x38c34686971562 0x3e8c45c814f1d7e) (w 0xcd400086bd17ae 0x1bc02c807112e6 0x84c4ce83e705ca 0x227401680730792)))) (q (q (q (w 0x31044b280031302 0x27da038c001131a 0xcd40388545010e 0x44c6889d005a) (w 0x5bc05c8194805b 0x1ce1f380d480e3 0x44c681b31139 0x8744e98568814b)) (q (w 0x2940a2814101ca 0x14ec49b802d0462 0x2ae44e8001131a 0x26a4060c0010385) (w 0x11c43440ab8156 0x2f4c1db404793d6 0x132c60987e509d2 0x1f444d440d587ce))) (q (q (w 0x24dc4b289a112a2 0xc4c080ab12e6 0x1ce31180728157 0x2aa038c0711d7d) (w 0x2ae000898d0dfa 0x260429d8ee512e5 0x44c6889d0006 0x39e66d88cc81af)) (q (w 0x21e401688b91352 0x26540e4864081e3 0x11ac10081f90c06 0x15c47b5828f0142) (w 0x260407f821d04c6 0x259401686230006 0x2274263804102e2 0x214a050c001131a))))) (q (q (q (q (w 0x28bc26e80e302b2 0x410c2358263152e 0x10140508501027e 0x35c00184b30082) (w 0x267405280f1098e 0x22e444e8001131a 0x125c3268c608143 0x2114205836b13ce)) (q (w 0x1edc2d28d170166 0x25cc0508b21159e 0x26a400189811dca 0x263407884c71172) (w 0x21e2050c89d0002 0x2964d4802d01ce 0x339a06ec1b501b9 0x87409f904300b2))) (q (q (w 0x2154372836b01ba 0x764312871d0ebe 0x175c2ad8587132a 0x355435e86af0082) (w 0x2ac7728973098e 0x26044b2802d1352 0x2940de80d70006 0x44c688b90142)) (q (w 0xd2c31540d7913a 0x318413981490c3a 0x20140ca87a313ce 0x2cc427884506d6) (w 0x2b3c23a85a51a2e 0x3b944b980d71642 0x181435e80a5037a 0xc4c089a90142)))) (q (q (q (w 0x2ac000898d113a 0x1d7a050c0c11172 0x11a052cf010392 0x26541e889eb1ba2) (w 0x15dc693810b014a 0x259403081b90a76 0x2634050802d057e 0x1ed2023c89d0002)) (q (w 0xf41d6841f05f2 0xc8c05181f50276 0x2e475f822b074e 0x1af403083e71d46) (w 0x201c1338ca50892 0x26540dc80bb0b4a 0x44c680a10512 0x11c4b9889d0156))) (q (q (w 0x2594016899d0c46 0x28e00189811352 0x2d7c5e9861b0da5 0x1e643cd89c31392) (w 0x9cc051836b0722 0x11d42d280bb100e 0x254414482bf0372 0x28400189810d7a)) (q (w 0x11c4b98001131a 0x2594016899d0c46 0x28e055889d1352 0x2a744e18f0f0fdd) (w 0x254c3da87b3007e 0x841d68491083e 0x3d9c43484bd0c86 0x188c1f381b9061a)))))) (q (q (q (q (q (w 0x26044b284cb005a 0x2ac000898d0006 0x86050889d194a 0x2f4c11b835b0da5) (w 0x279c79589c916be 0x9cc3cc879b1386 0x1af41b588050722 0x393c0e98e42807f)) (q (w 0x1d9c4e488591fba 0x11443f487e113ca 0x25442c389eb1356 0x11c4b986bd0996) (w 0x26044b2802d0c46 0x296000898d0006 0x6e401080a30911 0xa2401f899500c2))) (q (q (w 0x2ac44e80a1057e 0xc4c08001131a 0x25cc05289511342 0x25940168623008e) (w 0x902010c9a9133a 0x1d9c1398391201a 0x3ac07988070f46 0x2b3c3be80bb109e)) (q (w 0x25cc05280211716 0x254403082bf008e 0x263405081b91342 0x26a444e80ab0002) (w 0x2594016899d0c46 0x1da41318aa68043 0x263444e80a10156 0xb2c0dd403f8002)))) (q (q (q (w 0x32944108263013a 0x28741d684e88147 0x27c32187e108e6 0x28c2c389eb1356) (w 0x25cc2658289132a 0x2ac05089a9007e 0x188c0018981113a 0x131c4b2802d133a)) (q (w 0x44c6802110f2 0x2cc1f18820807f 0x2962bc8b8b13d6 0x8443c84c7007e) (w 0x44c680a10372 0x58a010c89d0156 0x10c2eb80af0962 0x6e429d8d270216))) (q (q (w 0x2274000898d0142 0xa0c41e8182807f 0x19142ea867903e2 0x1abc05081b9204e) (w 0x12c422080ab113a 0x8432c8001131a 0x3c041da8f8c815f 0x2bc4b940c18c4a)) (q (w 0x177c6698807007e 0x263405081b90042 0x2be055889d0002 0x35e1c88a3918c1) (w 0x66c61b8ae11aa1 0x405c32680d706d6 0x3044ca85df015e 0x84357803f12e6))))) (q (q (q (q (w 0x21e415f896500c2 0xb405080030372 0x22744d48001131a 0x156c64e403f8156) (w 0x16740108965008e 0x44c6802d13d6 0x19346b48d36808f 0x3044ca85df202e)) (q (w 0x161c2d2804712e6 0x18401086af0d7a 0xc43c82bf12ca 0x26a4000898d005a) (w 0xdbc09440478156 0x18741c8880909d2 0x1e8c4f38a2904e6 0x211442584cb100e))) (q (q (w 0x25cc23a80bb109e 0xfc2bb8b8b159e 0x254443c82bf008e 0x26044b2802d1342) (w 0x26a400181b90d7a 0x2ac000898d0142 0x860108605113a 0x39743df818d07c5)) (q (w 0x27ac04f85711d7e 0x2840dc80ab0146 0x263401084c7113a 0x8426380a50002) (w 0x44c680a10372 0x263437e889d0156 0x6845d440218002 0x11e5b088cc807f)))) (q (q (q (w 0xe44678836b0e09 0x1c442787a3027e 0x35945c582bf159e 0x5842608545005a) (w 0x84000898d0372 0x9944ca4071913a 0x39475f883f086e 0x25cc01680031302)) (q (w 0x21e403889eb079a 0x263407885451352 0x28644e80210002 0x1a3405381370685) (w 0x53c7a1817d02fe 0x24dc050813f19e2 0x27ac2d285790ba6 0x26a42a2802d00e2))) (q (q (w 0x263407881b910f2 0x1c644e80210002 0x25cc21883ad209d 0x20c45c83551642) (w 0x44c680710042 0x1d3407d40a1913a 0x4fc07280a10082 0x20c2618545005a)) (q (w 0x1c40de86bd0042 0x26a444e8001131a 0x2e2c0298ebe805b 0x130c2a28355027e) (w 0x1c40de80210106 0xb444e8001131a 0x6000898d0dfa 0x20417a85410119))))))))) (q (q (q (q (q (q (q (q (w 0x25d444f887b0362 0xb671e889e8043 0x1e52020c08f1121 0x6ac09040538d4a) (w 0x2360d58e8e80e3 0x2862a082f500e1 0x227a051c00f112e 0xbd45ec869f00e2)) (q (w 0x29e1d78886814b 0xb4c79e85671809 0x153402940ab8996 0x2ff42834053910e) (w 0x127c20e40af8a12 0x162477983b700c6 0x1fe44d589ad038a 0x1c9c26587b50fc2))) (q (q (w 0x9ec30540638e0e 0x30fc4148063085a 0x132c16989471cde 0x1e1a031c0f301d6) (w 0x3ce43c1882501b2 0x251c104867d0156 0x1df407984cb05a6 0x163420a40ab964a)) (q (w 0x393c0e9861b040a 0x2f3c83f86db190e 0x3ac2658a1d1392 0x2ee592877d01e6) (w 0x1e0c0f780650475 0x1e1c3af8727173a 0x25c38887070f36 0x132c16989470412)))) (q (q (q (w 0x223a032c0f301d6 0x288c0e2405d80ba 0x47c1ef82e2812f 0xf52060c2cd04b6) (w 0x265a03bc0c100ee 0x369a060c96700fe 0x1a1419689af0402 0x1f9a06bc2d10d06)) (q (w 0x1a1406b89af06d6 0x36625f800a81af 0x131472a8d1f074d 0x193c1f5818881bb) (w 0x1be400040e38b2a 0x3c637f800081cf 0x16ba06ec3e101b9 0x6a445a40f78b12))) (q (q (w 0x25bc71a80a31262 0x3c4cc8897133e 0x400180411112 0xbc480484188147) (w 0x4943bc80fb85a6 0xdcc23f8f2b0246 0x1041f3858f0022 0x28445340ff8006)) (q (w 0x163c00880ff110e 0xc02083e70002 0x18e400c83648143 0x22ec34581a30022) (w 0x2945ec81a7094a 0x91c010854105ea 0x28444f8939134a 0x28c00083e71112))))) (q (q (q (q (w 0x312050c0030082 0x16e45df819f00ee 0x163c008887d0ed2 0x1a9471a8337113e) (w 0x28c1f380010142 0x17203bc0030082 0x28c03b897501fe 0x1c445340778002)) (q (w 0x28e823889e8143 0xdac0cf8fc7065d 0x1f8207fcd6d177a 0x2ba434289af0e3a) (w 0x1432084c0030082 0xf9c35e858f1622 0x2b62085c0030082 0x972087ca3d03ae))) (q (q (w 0x21143fb816508aa 0x134c087820b0322 0x163c4448bd3135e 0x193c32886bd1a1e) (w 0x1041f382690212 0x42e08586230006 0x27940b28859194d 0x1af42c7810b1386)) (q (w 0xc02082690ca2 0x1a9406b810b8c46 0x188c1f38d0f110e 0x1dc000800f112e) (w 0x35e00180410b1e 0x3c00a833901fd 0xc020858f00ee 0x35e00080d70a82)))) (q (q (q (w 0xf9c0858685162d 0xc020807701ae 0x25bc687805c81af 0x406b80ff801e) (w 0x35e001804100ee 0x199c4218fe31325 0x694562867d06e2 0x19f407d410b8412)) (q (w 0x1f2c09181250216 0x188c4d2888905a6 0x4007899f07ce 0x1dc06b80030082) (w 0x406b89750146 0xe9a03bc0010df2 0x16343b640d7838e 0x6445d410b8b12))) (q (q (w 0x30405181a7014a 0x163c010889f134a 0x1dc4fe80011112 0x225200cc0030082) (w 0x221a010c88d00fe 0x3ea052c88d0492 0x48c092885b0e42 0x84022847f1be6)) (q (w 0x1dc4448899113e 0x104a022c0030082 0x21c12d85b70cee 0xbd454c824712ce) (w 0x4007830d008a 0x11603b89fd0032 0xbd471a8beb0141 0x11405180a50d7a)))))) (q (q (q (q (q (w 0x1dc00089fd0032 0x25d4569805c8033 0xc02080010032 0x227a00cc0010df2) (w 0x40078897160e 0x3c2e9899e808b 0x1d7c00f40a18002 0xc5c38e83bf1026)) (q (w 0x3040ec86211fd2 0x2841048b07134a 0x42200fc0030082 0x1da45ce885d01ba) (w 0x2fac38e887d0f36 0x84443858f0d7a 0xc020888d113e 0x3c71a89308043))) (q (q (w 0x29671a80a68143 0x1cec16b812713ad 0x4247948ae907da 0x163c35e82a7136a) (w 0x18b42ed80030082 0x1f8442a80a30c42 0x8405080a50e3a 0x1dc4fe8001003e)) (q (w 0x7e00086f90032 0x25bc02e8b0712e9 0x7c37c8001001e 0x176200cc0010032) (w 0x400c801f8dfe 0x18c3be40198006 0x3c4cf89a507ce 0x10478388890002)))) (q (q (q (w 0x437c80190006 0xf9c31180aa8043 0x4007899f134a 0xc0208f071112) (w 0x1f841928ff880c7 0x1de1f384cb0f6a 0x6401086f900c5 0xb340b440218002)) (q (w 0x69c43a82e3100a 0x22c4cf8bbf033e 0x10400c84e70df2 0x24c42dc840f0006) (w 0x225c17a80211c32 0x2d92031c001001e 0x18c4c885530d7a 0x6400084cb001e))) (q (q (w 0xc9a031c0030082 0x18e42fd8699100a 0x272428886db075a 0x139c17a800f0116) (w 0x2c5449c86a5081e 0xc020806307ce 0x28600080210032 0x201416681b102d1)) (q (w 0x1fe40e2887b05c6 0x24e404586a50142 0xf9c58a800f132e 0x14c17a804100c6) (w 0x139c2dc840f0042 0x1be400080030032 0x205c3b640a18002 0x14442c4858d0c76))))) (q (q (q (q (w 0x2841da87c315a2 0x222403183e7162a 0x6400180410996 0x2c5481089b680c7) (w 0x7044cf87e10b1e 0x400789910df2 0x3ac26580990042 0xc020877d01e6)) (q (w 0xa7a050c01900c6 0x1a5c341867b0b76 0x3d0c64b842106d6 0x1fbc61f80591f8e) (w 0x1dc09e83a71356 0x41943da87e1102e 0x3e9405d8339067a 0x265c49c887b1492))) (q (q (w 0x2224000889f134a 0x26424a82230042 0x18c311877d01ca 0x132c05083e7162a) (w 0x39c00180410032 0x860008003003e 0x21451483ad0c65 0x2b3c1f080c51096)) (q (w 0x22342ec8b15177e 0xc02080190042 0x457680010dfe 0x3ac07980ae80c7) (w 0x163c0e0877d0fc2 0x3c44b84cb008a 0x6444f8063112a 0x1be400080030082)))) (q (q (q (w 0xc00080f10bb2 0x16fc25385bc808b 0x18ca03bc7cd1de6 0x2161dd863b17d2) (w 0x3a5c4d68c3f00ed 0x21421687e10ff2 0x99431081d90996 0x6401080631132)) (q (w 0x225c02280030082 0x7c4448001001e 0x24c2022c0010006 0x1be471e899f15a6) (w 0x104000800f12c2 0x18e02280210006 0x2b4c2c787e1015d 0x132c4af89670382))) (q (q (w 0x3cc07580630042 0x6400180410efa 0x1524043814280c7 0x11400082f500c6) (w 0x18e00c877d01ca 0x259c04cc02d1271 0x437c80628143 0x267c71e801480c7)) (q (w 0x84000800f12c2 0x1c4c05740a3808a 0x4050858f159e 0x3cc07580210996) (w 0x6400180410efa 0x192052c0630146 0x28c05285d3134a 0x18c3be80211112))))))) (q (q (q (q (q (q (w 0x1be400c80030082 0x10402280d30002 0x390404640638006 0x2b4c1f088b51262) (w 0x15240438b150682 0x139c0078961133e 0x178c02280d30042 0xc020801900c6)) (q (w 0x30fc65f40658002 0xfb41d9877d034e 0x2c542c780e3177e 0x8426588890d7a) (w 0x18c02280d3010a 0x23600180410032 0x15243be80711491 0x417a802112ce))) (q (q (w 0x1940468019008a 0x21d436c801480cb 0x40078961133e 0x1da00ac0450042) (w 0x26b474b8c3f0c5a 0x1fe45ce80150c42 0x10b43be879b0fc2 0x132c444806503b2)) (q (w 0x11406980850042 0xc020801900c6 0x607880010df2 0xe00583570a8d) (w 0xfba00ac4bd06e9 0x3dcc20d4019834a 0x19840954021893e 0x2b41d340459b92)))) (q (q (q (w 0x2242b6800a80c7 0x14dc3a884ab13b6 0x200a032c1af0aee 0xe9a038c53307ea) (w 0x10aa03bc07d1c3e 0x1de41f80771bbe 0x2cca03ec069074d 0x37bc1d340859fde)) (q (w 0x2263568dd707fe 0x197a046c0010ead 0x262c09e875d00b2 0xdac19182010362) (w 0x21e431183310422 0x163c01c899d02a2 0x1ac33940a38002 0x29600082c3042e))) (q (q (w 0x1dfa055c0010e11 0x1a8c055400d801a 0x13d406f40af8a4e 0xf2c5c68ba48177) (w 0x30600082b103da 0x417787d706cd 0x157c183822d05be 0x40f68111141e)) (q (w 0x1c02073c89d01c7 0x3f82075c6dd0b72 0x375c1d388330112 0xf5c222852909b2) (w 0x21443c40898002 0x24545d4819f0342 0x1fb428c88b92076 0x2244c6842309da))))) (q (q (q (q (w 0x1b7418685290dae 0x3ac0478001006e 0x25600080948113 0x175a078c68d1e09) (w 0x14ec0dc857713d6 0x2ea405985d081e7 0x27ac3db840b1bfe 0x13f432680f31172)) (q (w 0x12c428186bd133a 0x3ce00087ed0016 0x2ed431880f10bcd 0x42ef853b0aee) (w 0x416c0e88fbe81e3 0x3ee0d082bf0486 0x3ec43c80b30109 0x3c445c81b313d6))) (q (q (w 0x1b7418680f30cb2 0x12c401b896506e6 0x4446fc87ed0016 0x407580d30a76) (w 0x2cc240802a810b 0x6cc4f5803f10f2 0x196443680f11172 0xc340428623133a)) (q (w 0x37e43f6800b0dba 0x3ac069853b0222 0x224000803712ca 0x1eb201fc89d01ce) (w 0xe9c03480cb0d22 0x44434e8009012a 0x2160008b890356 0x2d7435d88490125)))) (q (q (q (w 0x18bc3538657090a 0x21b48398e632082 0x5e44f040898002 0x10474184d90dae) (w 0xafc03940938002 0x148a039c4a500c2 0x25343cc80d3938e 0x3fb420b40e78412)) (q (w 0x31c432a867b1056 0xc3438d8aab0c1a 0x3ae1f388650c46 0x1ecc801802114b5) (w 0xdb40758799108a 0x21942c680e706e2 0x21445c81a50022 0x188c1f3807310f2))) (q (q (w 0x26a44d0830d0e36 0x40fb8ba68043 0xd4c09c8cc481cf 0x39c4a9819b012a) (w 0x123c5ae84490d26 0x18bc35390730916 0x26742ef8e632082 0x2594088830d0042)) (q (w 0xdc28184391352 0x26a404986fd0002 0x3d7201bc03f01c6 0xfe18c83150406) (w 0x8b201bc0371139 0x24e00082e1020a 0x43588111071d 0x95c41e8aba81c7)))))) (q (q (q (q (q (w 0x410d830104a6 0x21e404a87f281cf 0x163c05181511172 0xe44ce807f12ca) (w 0x26044d48331017e 0x24dc088874101c6 0x389a051c001006e 0xcc405185d90a76)) (q (w 0xdc49b811101c6 0x21a201bc001113a 0x66c0cb80b902ba 0xdc21e888c8147) (w 0x161c6b140b98002 0xf8463840f1936a 0xc4c3418d2501e7 0x216c42b878f1032))) (q (q (w 0xdcc104862301e2 0xd643c88aef112e 0x3c600086a3001e 0xdc03f86a30171) (w 0xdc07880ae8173 0x1e4444f40af8172 0x2bc05cc0010df2 0xdc2738ebd0082)) (q (w 0x2a6c33a80c6815f 0x1a2c2b785fd022e 0x7b415880ab0dd2 0x3c60008037001e) (w 0x21f442e80a50711 0xdcc2c782110396 0x218c3ba8093074e 0x3c44b82b103da)))) (q (q (q (w 0x176404680c1111a 0x401b85390a06 0x234057888715da 0x2d52046c03701e2) (w 0x223411080c19f4a 0x502078c0011a1e 0x21d411080fb836e 0x58408b80f1112e)) (q (w 0x45ad800f09ce 0x343c0e788aa81e3 0x4241bd88b48213 0x380c42d87a301e2) (w 0x140c00f80f1801e 0x2bc01b808d00fe 0x225c68785d8803f 0x14e403fc50313fa))) (q (q (w 0x3c273801f0a82 0x7e04680af006e 0x1be444f82470d41 0x426000803709ce) (w 0x1f2c34186851425 0x422087c3e70412 0x3e940a0401f803e 0x12c2c781510022)) (q (w 0x44457781090dfe 0x24c42f180a707ce 0xdc4438541001e 0x7c04680af0002) (w 0xd8405d8804803f 0xc0c352830f0496 0x7e000801f006e 0xb7435285270019))))) (q (q (q (q (w 0x2272006c0010606 0x96a01bc001141e 0x4bc0438d430006 0x1482001c00103da) (w 0x8b4470869720ce 0xb342a3885f05be 0x17cc037825b0b6e 0x15fc00181ed0e6a)) (q (w 0x1af400f85b905de 0x1ec1bf404b8002 0x12c4d4408d874e 0xc39a85f3011a) (w 0x7c177852d0afe 0x227400085b903da 0x2e82025c041006e 0x71411687f901ca))) (q (q (w 0xb342a3887905be 0x17cc046806f04b6 0x14b42bf800312ca 0x1aa44b9889d05de) (w 0x16e400f80370096 0xe000804103da 0x2ea40d38f9910f1 0x26a40e788b90b8e)) (q (w 0x1542025c001126e 0x1a0c34282db192e 0x28a45798319155e 0x212c3c78aab13ce) (w 0x29e1b9884f108a 0x188c10a80af959e 0xaa205dc6bd0412 0xccc32182711b0a)))) (q (q (q (w 0x1ab42ef85c71b2e 0x426000886d05f6 0x215463a85970ac9 0x196c0288c611666) (w 0x100c78286190c9a 0x1ab408481f7074e 0x6ac05d899d0bbe 0xdcc59d88b90bca)) (q (w 0x24dc4d489650d7a 0x7c02589731342 0x1fd2025c0010006 0x14cc2e381ab0bca) (w 0xcac0e240bb8002 0x11f2084c061057e 0xec2f78263198e 0x6dc42985b30bca))) (q (q (w 0x46e00085c70666 0xe4c3cc867f0e19 0xc1208fc1a51676 0x4cc34d8ee9069e) (w 0x65c396872f08f2 0x16cc0d8811f06d6 0x486000811b1172 0x248c00584b50169)) (q (w 0x55c42982710276 0x198c07081b701b6 0x11e205ac00109c2 0xdac2d981b10e5a) (w 0x138405a88b9023e 0xbfc17e801b074e 0x21e409081f303ee 0x5544b286230212)))))))) (q (q (w 0x24dc05e899d0412 0xc00f804b0d52 0x171c5f3401b8002 0x22e400085330097) (w 0x26a41b986bd1676 0x25c7a340b582aa 0x171c2f2810710f2 0xdcc35e8b3b1172)) (q (w 0x17941d340978002 0x6dc0fb900101b7 0x25c4d485c70236 0x44b2810910f2) (w 0x1c3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,9150616484936673837096),(3,17614238560734473457059868201753870365),(4,5172554243986944112202939708252212),(5,14631420108),(6,9187446939737511723049),(7,2040039),(8,436900846740488221),(9,77077212075463598836686900),(10,15101280465),(11,12281348129),(12,1002837821979234539649605582877),(13,614087478421654771562214858838),(15,1876181),(16,41210388401425706850928720753027637289),(17,57429879826687771636138001),(18,1878056025899728940),(19,3579051200253008257044),(20,4828476134962264234462901205556925385846882309),(21,62569438229367236443996305),(22,1144051208040145022),(24,972895731307323525),(27,16644513832),(28,127008962437172),(29,9408825852231861542964),(31,1000349247404596392922376904726),(32,1753174),(33,9150598487584621666437),(34,1148544912465666238),(35,67072960995345),(36,9408956497307482267801),(37,972878685119127604),(41,616561847306179132763601813544),(46,136903425425462),(49,80274080784516),(50,1013427027636887700),(51,454916893846011921),(53,79723788034088),(55,84121834545192),(56,1108003719524982937),(57,31133418915280304348667921),(59,8523409190731657060505),(61,84121834528808),(62,689131017068421252),(63,4665508871567318144168050104393769),(64,84122371432488),(66,1148535013505179793),(67,110511187370024),(68,940911507401316645562870054953),(69,628943061641164679669790122024),(70,569508035374330716687237693480),(71,14362550358),(73,117110337732755),(74,117108525662355),(75,5030569951538739956627105991024681),(76,1144051208039678006),(80,1144051203006070838),(81,74961592089314526011588743),(82,1031420531667165224),(83,518611430832136244506332579974539439956006),(84,515045625780875495203341926532),(85,136905708208168),(87,21103644626026188149678248524685697062),(90,614087478421726830255764414519),(91,8191210147224980004996),(92,16711868542),(93,118210990153881),(94,631419243951203861272698716201),(95,8449437548705657290792),(96,55616233072538426330546192),(97,12544902946952722399284),(98,123155504037921),(99,69520023849412203543560232),(101,77076695566629534834950196),(104,21103644608692609047026881622062776364),(105,1022569908321378652671854321702),(106,11601851327384144250604490246502247942785698250758),(107,68916741670850387210453124),(108,119860794867857),(109,968360240541106228),(110,7969952817073873887303),(111,125907236134964),(112,2765604138992956173432696375935338126074257446),(113,118211795673241),(115,851280945893924904),(117,37726416104848278357923327492869380526376971739168),(118,62871706577759590912499848),(120,5050854845788916383960594194554921),(121,108206203128081640210227241),(122,1918587496001439842308),(123,53332421566496),(125,7969822188495894118545),(126,84122639949876),(127,616558217318468843966497890345),(128,8117414157133615882292),(129,1148548762098712766),(130,117107988783156),(132,3837359656630367862801),(133,59485508650031222471748629415198269506),(134,84122639835188),(135,31435871731112846156963862),(136,117108257234996),(137,66497856856305024539598900),(138,564565947767651439914572292244),(139,117108525670452),(140,117107988668468),(142,8154415732221512163463),(143,436883252406698013),(151,968387732828266536),(152,208914256535621),(154,631423777755140872549398274111),(168,31133418946813199529615377),(182,981888633421389970),(185,9187446939738719027228),(189,28991725588),(192,71637267464309880411791496),(194,6789122479188067106856),(197,382823562458857484),(199,74961370714858347658641554),(204,103915459944500),(223,1396185709043703846),(225,17114792032),(226,193520556646417),(231,69825498374173),(234,4501473983876278100009),(240,10773132750418941878276),(242,828757448319205416),(245,90718635196456),(246,125905154768936),(249,125905692565556),(251,125905155432500),(253,1026915284114505769),(266,4686022490508124348489),(268,1040432680737505320),(269,100616522227752),(271,127004801294376),(272,136901614051380),(275,819750800901324841),(276,846777896962129972),(277,1035923583015108649),(278,828760198978109492),(282,828752501121523752),(291,139649050722388),(292,1121513418693992488),(293,136901949841460),(294,828757449729155124),(295,9408956496197231910951),(299,828753601908244520),(300,9408879935013364596776),(301,828759099466383400),(305,1116976830026489993),(312,12483674284),(316,13134550210374361554989),(318,1062963875161702575),(320,846777896961998900),(332,4095636594410358448172),(334,1148553160883134559),(344,136901613223976),(353,11879702568),(354,1108007568621101203),(358,11879456808),(362,8377266582831528379413276458934313),(366,12282388532),(367,12550823988),(368,12013690932),(372,8449410521610939695156),(375,1031410636598706216),(380,3416186),(381,127008962699471),(385,136901614297140),(386,846774597487591476),(387,846777896022474804),(388,6936696433976699617332),(391,136903694671924),(397,31435871731117794429165575),(401,104465954168998),(408,101717107744820),(413,1031448572635545640),(415,8449622213886123122834),(418,846777897297674292),(419,436900846740488224),(420,14942785995908504469570),(424,7674683292164526555269),(428,136903627808952),(431,1121499673590530100),(432,1107986675685031988),(436,12416639016),(444,38387896246749454301323311),(448,17114325164),(452,103915527053364),(453,15302664292),(462,262473514794769751731304177668),(467,9798992004),(468,1000329907469719609495763017768),(472,13134550210374361784393),(475,262470492295739760873408970758),(481,9408623190248964653096),(487,140200014716980),(494,1026932878649892996),(497,7674624745370176069774),(515,963883583378350214),(518,9076626847212118368308),(522,31133418946813200335183910),(530,968374534258720808),(540,123159664861280),(543,15053020595190753755202),(546,968391031027605556),(551,828760199582089268),(554,14021110830164813267021),(555,972861642084851845),(558,1843352),(561,689131016531509288),(566,130307430523052),(568,15906668685),(572,140202162667718),(576,9371945888629166178446),(577,15503982688),(585,1031427681042202664),(586,53331213230097),(596,83566508015649),(599,7637857366808617689224),(603,8449622213886123122823),(619,31435871780660140451487751),(621,31434764813860839572635665),(626,13134568225872584286281),(629,1148518521837396020),(631,1031444175261040773),(633,74357719596926305678991495),(636,118761685901447),(642,972863841443651717),(648,27985092676),(651,1107986675685253172),(662,828752501658509364),(673,14563409992),(675,12483698728),(681,549494685581328457),(682,8449437545957214429236),(684,59380138115104),(686,1022420481855488052),(693,3726679198787596525600),(696,936832844864520327),(697,121510330744989),(698,15385039467770273931300),(702,12818833440),(706,193520556818461),(713,30528955996465788962897937),(715,27986010197),(716,1892504),(731,69520577260744911948415016),(739,86321931657268),(741,9076811512392852226209),(748,15034138720),(750,216060880781411),(752,15436906723),(754,118208037281844),(756,4624934147632914851794180778467380),(761,609136323244053498928696819752),(762,8412688192242478899252),(763,7969952822025367101492),(764,7859141735599918260276),(767,136903627317288),(768,65289410679057909309022260),(775,8449437548707335872564),(776,981871040161447976),(779,130857387475110),(793,186922815889476),(795,689132665597231156),(805,564565947324812473158914441268),(809,1648378493358686254),(818,117108324327476),(821,968391031362986036),(822,9408870925616027345049),(824,12986944724889436946449),(835,990910129816936500),(842,9408839381174766108724),(846,1148515222295814196),(848,1121513416210718772),(858,1121514519011033236),(867,6715317471448866209846),(869,140202431152343),(871,140204578291884),(872,7969822190145161551924),(875,968391031631585332),(886,936859236566106183),(887,1148555359436914863),(888,1107986125392388148),(889,1031424930250530868),(890,1148518521434742836),(893,16644030560),(901,1787965337157812228),(903,1751958533056086060),(904,1823994134176776196),(906,1842008532686258180),(907,684629065969598492),(909,1491011),(911,1148513574035103796),(914,846777895552704564),(916,3318029),(918,8486502182988188991648),(920,3252501),(921,1112492474402766900),(922,74659618924862195027443764),(923,9150598480989296730164),(928,9408956470915042017332),(931,30528513261074680861827077),(938,74356280539203979342659716),(947,3547433),(949,1783483730447679532),(950,59485508650031222213458178638443257922),(952,8449626700440837095464),(953,1031448572971753524),(957,6936804518167793008680),(959,4990007617582904154594447344156804),(962,8301863581822665949236),(966,9187446939737511731252),(967,3547447),(968,136903627317300),(969,14942340130748496445506),(977,3547457),(979,31435797944143150066507784),(980,616563056195096252046170423348),(982,119860794851473),(987,1013423726082072711),(988,3481929),(992,14610298737421724516418),(993,3800484194429417726025),(1002,959370087072161844),(1003,125909249400884),(1007,136903426236500),(1014,1013430326977044532),(1016,122609976590540),(1017,6789108968389184995473),(1026,12819292332),(1029,15385071003414905397316),(1030,3449189),(1031,3481957),(1036,3449191),(1041,262474421489161483201370275844),(1043,8301994212603360124980),(1047,1040453574210543748),(1048,968375087236694068),(1050,65289853400911828973822004),(1052,99135754568056224505733137),(1053,950360136957984820),(1054,12819341489),(1059,1121514519010779269),(1064,186922681532467),(1065,12483698833),(1078,127008962355252),(1079,968384434159108228),(1081,8117540287063797243956),(1087,8449626689444714070101),(1088,14227914836),(1092,67),(1101,53332622573600),(1106,14056905430107952029764),(1108,140202229817542),(1118,1107989974219956276),(1125,4685896380920115945494),(1126,175924612145169),(1135,107598235323386772274618404),(1136,8449626715836416032917),(1153,972895728220299359),(1160,940940827135368200462667366429),(1161,940940827135368202111934808093),(1169,7563957791726800871560),(1183,9371972920119111884869),(1187,3800421137435417001991),(1215,314468205850073573737623715848),(1225,1819512527802261548),(1229,25703202864),(1242,210015244501054),(1245,229254953082957),(1248,3416421),(1251,3383607),(1252,3416445),(1256,7221260807318735326679160785797124),(1257,1116976829422428209),(1258,69824693289028),(1260,4685864854624353722423),(1263,186922815889428),(1265,1012731670111999233893572280337),(1267,3383679),(1278,14563311688),(1285,3579091736498884837398),(1287,101715093651496),(1292,15385052987366054633508),(1294,3416405),(1295,2892117),(1296,3514721),(1300,3449173),(1303,9371981930071911170222),(1306,999917878962102407),(1313,689132662241525788),(1315,828748653367820424),(1318,999885439275049102),(1323,1116976830227316788),(1325,262470492037476332793191841836),(1333,1148553160883421371),(1339,31435650338658765123092488),(1349,119310501748822),(1350,119307279974472),(1351,14020011941960398577737),(1355,936844940499099788),(1357,12685009052),(1360,3514709),(1363,1013427024684064904),(1364,123709488152729),(1365,3383655),(1370,1819512527466643500),(1372,3579091736498885148704),(1373,855785096552194183),(1383,3113087),(1385,69825498636343),(1386,9076816019291618295955),(1391,7933005263191407755409),(1394,69822679760934),(1397,1121512867863625780),(1398,16711352446),(1399,136901613240372),(1403,571987392601571360),(1422,31435650338658765257310216),(1424,1117016417478811854),(1425,38387896201690914952200230),(1426,3800484190580992712745),(1430,3449129),(1435,1860040527677186103),(1437,67076719362077),(1444,135254628827351),(1445,1531279404348096585),(1447,819738703588761687),(1453,4685909891718528180241),(1464,1711543788449021997),(1471,314473646274736963220564008998),(1486,175928370339857),(1487,1148553160883396798),(1488,27985092628),(1490,1121531561441304760),(1492,8523276320),(1499,1121500773102272665),(1502,69825498693664),(1503,69825498636320),(1504,945853788819980435),(1505,107598235323386772274356229),(1508,2150098843603716459575852614696964),(1510,436893148481191968),(1516,1121531561441165465),(1525,67076719624221),(1526,936844940499099784),(1530,69824693288980),(1537,7969822193993922060423),(1541,210019539738718),(1542,972878685320454277),(1552,13208332683068834390054),(1560,7674638256168252801159),(1568,16644841598),(1575,136903627710648),(1579,140204377366732),(1580,954848893111279751),(1581,125909249663177),(1584,210015244632126),(1592,108202698242201285109932073),(1603,3113019),(1609,81922139791442),(1610,1148547662855405744),(1618,999920074092650643),(1629,1148555359436914878),(1634,67707889651730002742575252),(1648,16644833407),(1650,1148536116775297159),(1656,1117003218775326857),(1659,136354073288905),(1660,68916741670855888258367620),(1662,8265136754348713410696),(1663,572010485298741280),(1668,1616826354777866278),(1669,122408425186410819356295234),(1676,279253416822439958),(1683,1013427027301343385),(1687,1585320400316342304),(1688,69824827531284),(1689,3579091735399373209620),(1694,972891882211311687),(1695,871608923411475773052359835680),(1697,125907840344228),(1703,7674638256168252850309),(1713,136904097587413),(1717,3137663),(1718,8523595838),(1726,972878684850626696),(1727,972878684850626695),(1728,972878684850651145),(1733,990912328840544404),(1737,1121496924476006553),(1740,4685936918815998386249),(1766,140202162692249),(1770,31435650307130816536387592),(1776,67103500542410881387511965),(1779,972888030699487377),(1785,210015244501047),(1811,1013428675763445908),(1812,7969898764533436194951),(1813,8302007711854417354900),(1814,572008833413857312),(1816,972885833756647557),(1820,136903627563161),(1824,68916741666347340694462600),(1842,140202431144134),(1855,5030592243528567713122289458512017),(1857,14564368470),(1874,1396163716931960851),(1878,215421516141055859897210675204),(1883,1022438075987951764),(1886,136903760986196),(1901,14906410421715883860000),(1902,99135754568063921825587268),(1913,119687567288493311217205314),(1916,15975348768584748933125),(1923,4685909891720541708343),(1928,954875284611965077),(1935,15101132872),(1938,7181353014),(1943,8523276336),(1947,7969700589106596290695),(1949,13208422760010325221414),(1950,14647106643980540108804),(1953,945856537599049875),(1961,4665484110048257434146167671890056),(1963,1720444884832075831),(1967,1013420427345821841),(1969,10920940892388331790341),(1976,55528357437472),(1979,25502253107),(1981,140203236565158),(1984,3579091736499086163988),(1987,85772108308513),(2012,7010550964266418249873),(2025,1878056575655624781),(2028,1026935627428962436),(2049,175924880678944),(2070,932333093527847048),(2080,140203236565127),(2082,851274898043265171),(2093,59376849362961),(2095,2924897),(2102,74357719596934551144153265),(2105,9408879935014238273736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752651 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1a6c2708555074d 0x1cb40cd8479015a 0x47c1b585b30362 0x42443c80e11172) (w 0x2f44ce82090c46 0x2d44b280971352 0x7c001801b126e 0xe44e89810002)) (q (w 0x674114815d02d9 0x151c02886950146 0x96c12b8c570702 0x21c6a1808d03ca) (w 0x40f6852d04b2 0x30c50f81c48037 0x1bc6bf814310f2 0x152c39a85f3011a))) (q (q (w 0xdc296801b12ca 0x132c44e85b903da 0x25cc49b8ad31352 0x40018503003e) (w 0x1f5c34c82e88037 0x1dcc05b40978002 0x41c081ab0206 0x1fe415d80248147)) (q (w 0x2d60d285851136 0x277c27480ef0739 0x213448940b78996 0x1f7455087a3017b) (w 0x69407b85c5016e 0x1e8c8018024816f 0x163405b88010ff2 0x1bb2012c1a5016a)))) (q (q (q (w 0x69c0a78ab919e2 0x214c15288790326 0x33dc32183c70cf2 0x28c2c385ad18ae) (w 0x1c7c1c0826b0cba 0x22e42e381ab012e 0x26842f1840f004a 0x400f89730996)) (q (w 0x1c7c1c08fb8812f 0xe9c170814f05d2 0x1a7401d8f370012 0x2600081ab0b8e) (w 0x26743fc89c90111 0x2b4c4d48073038a 0x2264b28503126e 0xedc07587d30c65))) (q (q (w 0x105409281230b1a 0xaa051c0f7021e 0x410411382a10882 0x44368f7b20e6) (w 0x267431180a28057 0x69408f83710056 0x21e40d880091172 0x25c4b2854b0112)) (q (w 0x16e438d801b049e 0x24dc56989a9113a 0x140c00f89731342 0x157443f40038006) (w 0x6b40654009860e 0x4004401b8002 0x2bdc50e88508013 0x21c3b8402b8f36))))) (q (q (q (q (w 0x302044c00103da 0x2245ad81cf1486 0x1ae404789750d16 0x2bac4fe87910df2) (w 0x103c00f805d111e 0x1a2c05540978002 0x415885490112 0x2245a7889e8113)) (q (w 0xac462786f90082 0x12a044c0010006 0x2d600082210a92 0x2b4c4d280251175) (w 0x229a012c40f016a 0x1af42c78beb0096 0x1be404780250142 0x178c2a482210f22))) (q (q (w 0x103c04b80890e36 0x1fc2012c0010006 0x1dcc1d38a3509f2 0x146a025c00118b6) (w 0x37cc02585870d2e 0x1b5442289e70bca 0x2e435e81cf10fa 0x12e00086a30a62)) (q (w 0x12c0208ad315d9 0x960018025110e 0x163c17780111159 0x25644ba80ff07ce) (w 0x1e44047801f1102 0x8b2025c0010df2 0x14416f8481025a 0x161c12d82570a8e)))) (q (q (q (w 0x234055801100de 0xbbc29687351176 0x259c1f3801f03da 0x1be44cf8791011e) (w 0x4001800f0442 0x2c42c38a4c8113 0x1c940a78389082a 0x25e00085c70fe6)) (q (w 0x69408f83710145 0x1cc43d80971176 0x259c04482090c46 0x1be456989a5133e) (w 0x23c012800f0096 0x400182210f22 0x249c6cc89388113 0x1be402580891262))) (q (q (w 0x940078791011e 0x36a025c0010006 0x8d40638a9b014a 0x28840e2885d059a) (w 0xac40048acf109a 0x3c1c02086bd03da 0xc007888f110e 0x2ba004c001003e)) (q (w 0x85400482090c46 0x225c44c88870d7a 0x944468003001e 0x2bb400f804b111e) (w 0x3ea001c0030096 0x502004c0010b8e 0x1e41d340258a6a 0x1bfc4b9404b80da)))))) (q (q (q (q (q (w 0x1b6001801f12d6 0x8b203cc0010331 0x412640898002 0x25e0008280811f) (w 0xc1a050c0010609 0x418440a38002 0x2be0008116814b 0x412058c00101f9)) (q (w 0x408640b78002 0x30600081188173 0x782063c00105c1 0x407c40cb8002) (w 0x38600082dc81b7 0x7ca075c00105bd 0x40fb40f98002 0x3f60008a5681f7))) (q (q (w 0x2baa07fc0010689 0x41af41038002 0x41e000824a820b 0x2bba086c00106c1) (w 0x41c441178002 0x46e00083ce8233 0x113a090c0010889 0x406141278002)) (q (w 0x4a600085168187 0x17a2095c0010bc9 0x42fa412d8002 0x4de00085f68267) (w 0x180209cc0010bf1 0x40b941498002 0x536000860e8297 0x19920a7c0010c95)))) (q (q (q (w 0x433541558002 0x56e000868682af 0x3d20aec0010d39 0x435040f58002) (w 0x58e0008eac82bf 0x1bca0b2c0010da1 0x437a41678002 0x5ae000871682d3)) (q (w 0x1cd20b6c0010e65 0x439b416f8002 0x5ce000874082e3 0x1e420bbc0010f09) (w 0x43d441798002 0x5fe00087d482fb 0xe20c4c00113a1 0x441840398002))) (q (q (w 0x6460008834831b 0x20ea0c9c001061d 0x441341978002 0x66e00088728333) (w 0x18da0cec0010fd9 0x419841a18002 0x6a600083028347 0x171a0d7c0010441)) (q (w 0x408841b58002 0x4e00080128223 0xac206fc00101bd 0x40f641b98002) (w 0x6f60008a0e8377 0x4020e0c00103d5 0x400b41018002 0x71e00084ea802f))))) (q (q (q (q (w 0x14b20e4c0010de1 0x424941cb8002 0x2fe00080be839b 0xf0a0e9c0010ef5) (w 0x420641d78002 0x77600081e483b3 0x10920efc0010675 0x43c641e18002)) (q (w 0x79600084a883c7 0xea089c0010225 0x436b403b8002 0x600088bc83cf) (w 0x6f40e584b70119 0x117444941e98376 0x17642ff898c83d7 0x238434b85ca83db))) (q (q (w 0x14bc0f48c0302de 0x1bc12b85b7003e 0x6ec0de81cb011a 0x1046988c4082df) (w 0x3940f686ff02de 0x96c2a380eb0112 0x6f40e5808d00de 0x7ac0dd86050006)) (q (w 0x2632046c06d0006 0x5be00185d902f2 0xafc0cf8adf10f1 0x2c44d48f2f1752) (w 0x67e37f866d067e 0x6d409f850500f9 0x2aac0798aa880fb 0x2b945678683108a)))) (q (q (q (w 0x67c4b286230412 0x3ce37f8c410dfe 0x21e451480c31ebd 0x3cbc56782bf1096) (w 0x35209fc4cb0dfe 0x2764087831b0246 0x1bfc4d089650c46 0x132c1048373027e)) (q (w 0x1bfc62040d58082 0x34e10480d2821f 0x5bc07980d5021d 0xc0f5806d011a) (w 0x5240b283a6811b 0x120c4c340d59c52 0x13ba079c08d0006 0x168c5a4882f01f6))) (q (q (w 0x3ee35682fb0a5e 0x2672087c1d10141 0x275207dc6ff01f6 0x177c26581df075a) (w 0x4fe37f86fd1352 0x1a340da8bc1074d 0x177459b41498d1e 0x165432982991056)) (q (w 0x21144f389b518c2 0x3cbc56782b70576 0x132c2f18373027e 0x26a403680fb0082) (w 0x1bfc046899d0dfa 0x166444b406d81e6 0x24da036c08d00da 0xc036892d0dfe))))))) (q (q (q (q (q (q (w 0x19fc6848f3a8007 0x31c1d3406d96fe 0x20bc05c8456811b 0x223c07381a081e7) (w 0x2fc0e681bb003e 0x41a07dc00306d2 0x22e0458271069a 0x6ec0b381cb074d)) (q (w 0x227409fc00306d2 0x22a0b7c00303c2 0x2a6c0b786f9189e 0x78409f816b02c2) (w 0x2fc0e68039003e 0x4fa045c00306d2 0x7340dd889d01ce 0xb4029416b8006))) (q (q (w 0x4fc37f86f917ea 0x104265816b01ce 0xc3400f80fb0116 0x2fc07281cd0376) (w 0x25ca029c00306d2 0xc00f87df003e 0x5c2be80008117 0x227400180bf8d62)) (q (w 0x32425a80d881cf 0xe545d0879a8193 0xa2c0648879057e 0x14402680ff107a) (w 0xe9c07280f91cca 0x5cc0e3875502d2 0x59c0d1800103b2 0x1ac400b805301c2)))) (q (q (q (w 0x39c4d4808b0006 0x444e40d9913a 0xc35880d906d6 0x31640a6880481b3) (w 0x8ac71c8003003e 0x41c086818d0252 0x6a435880530072 0x10406cc00301b2)) (q (w 0x2a6c0a4810c81cf 0x201455d83230456 0x324c04b8127027a 0x3845df84390366) (w 0x36400b80530072 0xc0d181670996 0x14c08d89a880a7 0x39c001808b113a))) (q (q (w 0x1bfc5df85d880a7 0xc02980d9002e 0x20f4517408b81ce 0x3e406f81051e22) (w 0x2edc6c98805021a 0x38400f889f005a 0x6a437c86a50072 0xe04580530006)) (q (w 0x6440e98175028d 0x44426c812f19f2 0xc0ad85730a52 0x6540a98610803f) (w 0xb60d680ad00d6 0x33e4038868f029d 0x4840f385291c62 0xe600184d90222))))) (q (q (q (q (w 0x14e05b80c1074d 0x1ae06081c10111 0x390200fc1bd003d 0x50c05880b910de) (w 0x1c60018533010e 0x1c2045c7530311 0x1e3c0df4071837a 0x342c40087f91fa6)) (q (w 0xac76d40198032 0xed41048e2d0032 0x133c5e48b228033 0x13a464381db0d0a) (w 0x215450e89c90aea 0x1af41da83731be6 0x1c442f5808a8057 0x16c4e08a191016))) (q (q (w 0x29dc3fc80ef01d2 0x69425281c50b26 0x1264618405b876a 0x2c405c8027074e) (w 0x2040d8813d01ca 0x137c6f04027859a 0xe9c04788048117 0x1ac4070812b064e)) (q (w 0x28a047c1e106d2 0x5fc1d380c10382 0x246048818a812f 0x28e1d8905f1a5d) (w 0xb41d381c10469 0x7146f9885d0b0e 0x4ac3fc8855110e 0x22341da8511011e)))) (q (q (q (w 0x14c40bc8ebd112a 0xc0dc86a30d72 0xb02016c04119c2 0x212c1ca880d04f2) (w 0x342c567879b0eee 0x15ac288837900b6 0x21f42ed83b50c3e 0x226444a8897111a)) (q (w 0xc3438d800f1d7a 0x3e1c1b98cff0d7a 0x14c401681790006 0x33840dc86a30d72) (w 0x342c1d48b3a80b7 0x21f4443856b17d6 0x222475e8895111a 0x3c9429886a30372))) (q (q (w 0x16c00181e50d7a 0x6e435181790d72 0x14a016c02d19c2 0x16e08683290436) (w 0x224a016c02d0081 0xb4670897702f2 0x149c0578cf8805b 0x52a047c00309b2)) (q (w 0x2232058cce102c2 0x2c4047884702be 0x73c44340b199c2 0x3060d780b790fa) (w 0xb40ab800d06b2 0x249a006c0b119c2 0x22ac44680e3039e 0x2172006c0b1001a)))))) (q (q (q (q (q (w 0xdcc10480c509b6 0x225c4438cfd0c42 0x338400781af112a 0xd41ac8003005a) (w 0x1ad408a81e30062 0x1364057819b011e 0x342078ce10a4e 0x6a406040318006)) (q (w 0x3840f1877e806b 0xe405b85270d46 0x33842938133006a 0x3420780310006) (w 0x131469e80d2801b 0x314422812b0096 0xdcc3108ba90daa 0x45c44a88970d7a))) (q (q (w 0x14c4016800f035e 0x1a8c35c800319c2 0x1ae2018cce10a62 0x1a8c2988031006a) (w 0x36044bf403199c2 0xd40868926806b 0x2443582bf034e 0xc4af8621036a)) (q (w 0x26d4481822a806b 0x7244f3818d06d6 0x1b5449388450002 0x1af401a88ab039e) (w 0x25844468535035e 0x1a8c016800f0062 0x18ec068400199c2 0x7545478c870056)))) (q (q (q (w 0xed444c80a70d7a 0x824036864f0ca2 0xc1b988950c42 0x221c08188970057) (w 0x3c0d481af0e36 0x4006802d19c2 0x6d40d580248063 0x2224015402599c2)) (q (w 0x223c670800f112e 0x22c064402b805a 0x214c04e83e3023a 0x154028885d0932) (w 0xdf4402822b009a 0x43409488390b8a 0x1fe42c38107031a 0x1a8c2888bbd0f6a))) (q (q (w 0x223c44a83b50c42 0x221c001800f112e 0xb4670802b03ca 0x340008031004a) (w 0x4a462c822a804b 0x64443818d021a 0x225444c889710fa 0xc7c38889111e)) (q (w 0x4018802502f2 0x3384351802d001e 0x5e46704001801a 0x602080011126) (w 0x9f2006c0031329 0xb0c2b9846d095a 0x4e40cd812719f2 0x66001806b015e))))) (q (q (q (q (w 0x62012cad30001 0x14f45d2868d0d1e 0x6612486c70372 0x57c34681c102f9) (w 0xae00181b917b2 0x1a941938d6b1815 0x6e42c7888701c2 0xb400c802a805b)) (q (w 0x338400086bd0b1e 0x6ac06a4019804a 0xae44388a70a92 0xac016c0171779) (w 0x249a015c6bd17d6 0xc49789310f86 0x3c2c7802b005a 0x40dc802b80ba))) (q (q (w 0x6667080250032 0x36c02f83b90051 0x2ad43988f3d0e52 0x321c09188890ed6) (w 0x216c3d18b7116b6 0x163c6f988551392 0x43a012c3730d7a 0x464591823d05a2)) (q (w 0x9414982b70406 0x25403e89fd0c4a 0x1d9c4e48a2108aa 0x215442c88cb036e) (w 0x37cc1b9887910b6 0x227407e89a116b6 0x26545f588b909ce 0x9600186bd0b1e)))) (q (q (q (w 0x9449b8017177d 0x152a012c0190002 0x50409e8f4319e2 0x22e40d181ab032e) (w 0x2b4c6498beb126e 0x140c4b9889d0996 0x9435e80010b1e 0xa609381fa804b)) (q (w 0xb60d7816d17b1 0x1a34142813703f5 0x14f45ec815f005a 0xb60018111035e) (w 0xc629e8193110e 0x2bc04a80dd18e1 0x2dc42e85db0c42 0x3c0168895112e))) (q (q (w 0x2064001830d0a7a 0xc45ad8df310ae 0x9400c80010b1e 0x3c42a0807e8063) (w 0xd6273800f0002 0x24c4004815110cd 0x15040c986c7124e 0x7945de4009801e)) (q (w 0xc401a81170012 0x9400c80010b1e 0x45c01540098d7a 0x4012800915a6) (w 0x66070805a8013 0x2400085030bb1 0x2629780768003 0x96001838b0001)))))))) (q (q (q (q (q (q (q (w 0x429d81bd1c4d 0x2bc032402b8222 0x51460684628063 0x14bc0de81b302ca) (w 0x244ce40358002 0x1bfc31286211e3e 0x34c079899c8013 0xafc5678879108a)) (q (w 0x168c55483e11e5e 0x429786ff0012 0x261b98035004a 0x24da01ac1b51c55) (w 0x400486ff017e 0x26000804108ba 0x6cc29d81110281 0xae015889c8073))) (q (q (w 0x352025c5531e3d 0x2d2c44e89650a86 0x6cc567884b1452 0x22740de80010b72) (w 0x2401589730996 0x41140aa402b804a 0x25c02983a7024e 0x68c01c404d80d6)) (q (w 0x28414381fa80a3 0xc05781830226 0x21e404184ae80ab 0x22e47978047056a) (w 0x1af40cc80310016 0xc600081b3033a 0x161c4e9899b1369 0x3f641d385d7154e)))) (q (q (q (w 0x6cc02185771a4e 0xc000853b0266 0x21e40598d4e8087 0x1edc15a82bf01ae) (w 0x161c2eb8b211e5e 0xc402180151ada 0x14ec088819d0366 0x22741b9802b0002)) (q (w 0x11c433c40158006 0x6cc4b28083019e 0x154c00184c7113a 0x21e44f38f570c9a) (w 0x2b3c15a82bf108a 0x544b984cb1e5e 0x9435e8001126e 0x200ac0090056))) (q (q (w 0x5c4025402b80a2 0x5401589730996 0x94000889d0d7a 0x1a6c02a40098012) (w 0xa40444015825a 0x1bfc00440258006 0x1d3c06540018002 0x6e401b40098e1e)) (q (w 0x21c29f81428053 0xae27380fd037a 0x2a2c03881110285 0x260444e8029010e) (w 0x56c36585808063 0x7e74181e7003e 0xde0da81b70279 0x20401b80271171))))) (q (q (q (q (w 0x14443fc81c510f2 0x259400f8973076a 0xa400685b90062 0x44c0889d1352) (w 0x7e00089a90386 0x13ec66280c715a9 0xd2018c053074e 0x227201ac89d0052)) (q (w 0x6d4523402b8056 0x22740438029006f 0x16343fc80bc8087 0x34cc5d08aa10f46) (w 0x132c07280c302f6 0x42023c1a501ee 0x264a025c58d07d6 0xb6c0748d190122))) (q (q (w 0x1f8433f82f880a3 0x208c385850b128e 0x1e4c3e08f3d00a2 0x3dc265874700ce) (w 0x39fa028c04b034a 0x11c02888790362 0x1c6c4c680431172 0x24dc4d08503001a)) (q (w 0xac4b9889d0052 0x44d486fd003e 0x6d404a81848057 0x10e014889d0356) (w 0x16e40d581410a96 0x7c01580290a06 0x3292023c89d036a 0x1bc2d383a70b9e)))) (q (q (q (w 0x263401a817700f6 0x227401489a9008e 0x288448940358002 0x205c40e87a31392) (w 0x1624051876d103e 0x176c00881a50096 0x11e00083e70c3e 0x263444e80290071)) (q (w 0x259401a88b9008e 0x1c6c006801f0056 0x7431e8008806b 0x107c46f84e5041a) (w 0x2cdc3dc880f1842 0x13a43e987d91556 0xd44b984cb076a 0xac4b2861f07ce))) (q (q (w 0x268400f800d0bb6 0x2cdc4f14009926e 0x5ec3e989930f46 0x1c5407489df0122) (w 0x19c3a3843f0f26 0x760d280f70996 0xb3426283ad1ea5 0xae04381b1004e)) (q (w 0x1f844e481310a21 0x4941f684d70a16 0x229201ac4cb0bb6 0x18ec2ac86db08a6) (w 0x14608d889c8073 0x2600080091352 0x1bc1d380c70099 0x15a029c1bd00f6)))))) (q (q (q (q (q (w 0x1341f08187043e 0x29ac2c38011027a 0x8640ee827101d6 0x44401486a700a6) (w 0x26744d48657113a 0x10c45c801f0012 0x165c21a40118002 0xd1c2df83e10ff2)) (q (w 0x2e7c0d2858719ee 0x1b3c1c088b91976 0x21c10c81dd03ae 0x220444e80290d4e) (w 0x267432b801f0022 0x10e00089a90012 0x71443c80811af9 0x152c5a58a1d0ff2))) (q (q (w 0x2274014899512ca 0x220426585b90a06 0xc00f80090022 0x2600086fb0086) (w 0x4273824702bd 0xac49f80268023 0x22ec025801d10f6 0x187c3d3401d806e)) (q (w 0x21c43d8967094a 0x44cb80590102 0x6e400e401f8006 0x265c01a85db134a) (w 0x444ba8179003e 0x3c4cf86ff131e 0x10400180010012 0x2449c871b02f2)))) (q (q (q (w 0x2aa00ec001113e 0x1be400e401f8a92 0x7c44f401d8012 0x2400e86a512ce) (w 0x7e00486f90002 0x1a940dc801912e9 0x1be40008009003a 0x5e444f40198012)) (q (w 0x16fc0858983004f 0x15ac28887f9102e 0x24fc4aa801d002e 0x3c4cf8019081e) (w 0x400f89970012 0x5e00486f90006 0x5c4c786ff0011 0x2600486f90002))) (q (q (w 0x26a200bc0011351 0x259c4ba8019805a 0x760048001113e 0x63a00fc6f912e5) (w 0x259405781ab012a 0xa644e801f13fa 0x33940ab85e10061 0x260402484d90d52)) (q (w 0x7400f89fd12ca 0x47a015c89d0006 0xb600483710406 0x1b5435f867114b5) (w 0x2724510863b190e 0xafc3cd87a120b6 0x240d28f71119a 0xc46f388788063))))) (q (q (q (q (w 0x27f44b288b9005a 0x3444481111342 0xac00e801f131a 0x24dc00e8029113a) (w 0x7408d801d0df2 0x3600e86f9113a 0x444f801912cd 0x1bf400640198012)) (q (w 0x1be444e400d8032 0x7600f89748033 0x1eb2006c001001a 0x6b40ae801b1246) (w 0x227c00889a8803f 0x24c1d340118002 0xa609d807500d2 0x1d4034808d0049))) (q (q (w 0x13ca012c0090276 0xc06b8cf9009e 0x33475b906c8057 0x4442b880ad08d6) (w 0xd625f86570d4e 0x13fc429846b019d 0xe9c26e815502b2 0x12fc088813d006a)) (q (w 0x214c0ac8154806b 0x11bc2b880cf074e 0x2e7c00584bf006a 0x3b201ac6570d4e) (w 0x65201bc2cb097e 0x362c2b0815500c6 0xdc1ee800b0b5a 0xc08880350702)))) (q (q (q (w 0x110425a80a8806b 0xa40154035806a 0x195c3538111006a 0xf4c04d803c8053) (w 0xf61138616806f 0x2c2d686c90dde 0x240028657080e 0x2cc53583508087)) (q (w 0xdc02184b50b6a 0x1a9c088802900ea 0x9401540298cae 0x195c3538111006a) (w 0x12fc5f6803c804b 0x1432b84070086 0xbc019902d0012 0x8a002c029004a))) (q (q (w 0x240d380790702 0x2400180148047 0x5620785730046 0x2c745e682010269) (w 0xafc25280610212 0x16d400486a7034e 0x1cc4ce8657002a 0x265449b80410c4a)) (q (w 0x1be46e68879131a 0xc00480850356 0x6c400240158032 0x8424a899d10f2) (w 0x37344c689370082 0x4004840f0df2 0x862d98d62800b 0x225c01080470081))))))) (q (q (q (q (q (w 0x224c43e889d001e 0x3400a8005112a 0x1600188890022 0x44002811b0031) (w 0x14000801c800b 0x1437f89a8800b 0x1600286fd0002 0x2e422b88cd10f1)) (q (w 0xb5443788b90f32 0x16cc45480bb058a 0x259449b8049133a 0x2400b889d0d52) (w 0x364c0889d151a 0x3431080491339 0x25944ca8981113a 0x360018009002e))) (q (q (w 0x6a008cb9d0011 0x3d200ac083098a 0x270475289df1786 0x1e643cd89c7143a) (w 0x176c10484d70022 0x4600280090996 0x66052846f0201 0x282c4008ef902c5)) (q (w 0x2426585bf1f02 0xd24005401b800a 0xdac4c98b9f008a 0x3d8c79e400b8d4e) (w 0x2874596803f13be 0x1e743c98ef3138e 0xe5c25187990f36 0x16242c6800b179a)))) (q (q (q (w 0x444ce86570036 0x21e415f81a71ee2 0x26544d08161002a 0x14004889d12a2) (w 0xe400340118006 0x3dc7b8802d0096 0x3252003c009034a 0x6e00184c50302)) (q (w 0xad4429829d1135 0x1a9c32b801b8036 0x20c0d88007133a 0x694016803110f2) (w 0x25444d080111172 0x2594001889d132a 0x5c49b898d001a 0x545ce88788023))) (q (q (w 0x2c18a401d8012 0x16347798f771e7a 0x16fc2f683bd0b12 0x27244dd8a210c66) (w 0x1e6c3d089c7143a 0x69c7b8801d0f32 0x25444d0801510f2 0x2654310899d0cae)) (q (w 0x2e0018009000a 0x21e404181b10035 0x22e40d2802d0062 0x267435386570016) (w 0x268444e80110c42 0x344b2899512a2 0x2400b8937131a 0x1846ea400b8006))))) (q (q (q (q (w 0x98c00f400d8012 0x32008c1b50076 0x4ac0088879034e 0x22744ca8625076a) (w 0x240018005002e 0x1afc2668552801b 0x1fe476d8d3f0f26 0x15ac288879b0f6a)) (q (w 0x268400688b9034a 0x18941da893712a2 0xc0048005132a 0x36005898d1302) (w 0x27c00c8a970231 0x440098c57097e 0x244445c889d0362 0x213476e883910f2))) (q (q (w 0x2a843d187b90ff2 0x18cc3ee87d9143a 0x2c1da8625001a 0x5c4c6899512a2) (w 0x14400180050012 0x2e00b86fd002e 0x360058001004d 0x3600686f90015)) (q (w 0x1c44f80b51175 0x259c3108955134a 0x3c4cf8997164a 0x400689830016) (w 0x26400180050012 0x260c4c78b2512ce 0x340078997133e 0x400480050016)))) (w 0x600586f90006 0x86ff0015 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h15 h28 h30 h32 h44 h46 h58 h59 h62 h64 h75 h79 h116 h120 h122 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752651 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3764,(R u1 Z9 1),(R u1 Z9 1)⟩,Z936,Z1809,(R Z2592 u122 122)⟩,⟨⟨Z184,(R Z3921 u12 12),Z184,Z184⟩,(R u85 Z1104 85),(R u37 Z1971 37),(R u57 Z2926 57)⟩,⟨⟨Z491,Z4028,Z491,Z491⟩,Z1331,(R Z2169 u122 122),(R u128 (R (R Z3313 u96 96) u126 126) 128)⟩,⟨⟨Z722,(R Z4130 u60 60),Z722,Z722⟩,(R u79 Z1595 79),(R Z2379 u126 126),Z3569⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R u1 Z41 1),(R u1 Z41 1)⟩,Z979,(R Z1843 u44 44),Z2651⟩,⟨⟨Z289,Z3942,Z289,Z289⟩,(R u85 Z1156 85),Z2024,(R u121 Z3027 121)⟩,⟨⟨Z510,Z4049,Z510,Z510⟩,Z1378,(R Z2222 u75 75),Z3339⟩,⟨⟨(R u32 Z791 32),(R Z4156 u60 60),(R u32 Z791 32),(R u32 Z791 32)⟩,(R u37 (R u1 Z1677 1) 37),Z2414,Z3618⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1014 u28 28),(R u101 Z1889 101),(R Z2776 u56 56)⟩,⟨⟨Z378,Z3984,Z378,Z378⟩,(R Z1205 u56 56),(R u120 Z2054 120),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R Z614 u75 75),Z4083,(R Z614 u75 75),(R Z614 u75 75)⟩,Z1440,Z2265,Z3446⟩,⟨(R u21 (R u1 Z836 1) 21),Z1735,(R (R Z2459 u46 46) u64 64),Z3665⟩⟩,⟨⟨⟨Z160,Z3899,Z160,Z160⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),Z2849⟩,⟨⟨(R u65 Z450 65),Z4007,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z671,Z4107,Z671,Z671⟩,Z1543,(R u101 Z2311 101),Z3510⟩,⟨Z904,Z1765,Z2537,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,Z945,Z1814,(R Z2616 u59 59)⟩,⟨⟨Z188,(R Z3926 u12 12),Z188,Z188⟩,(R u85 Z1109 85),(R u101 Z1988 101),(R u121 Z2935 121)⟩,⟨⟨Z497,Z4034,Z497,Z497⟩,(R Z1339 u122 122),(R (R Z2193 u44 44) u59 59),Z3320⟩,⟨⟨(R u79 Z760 79),Z4135,(R u79 Z760 79),(R u79 Z760 79)⟩,(R u79 Z1599 79),Z2383,Z3575⟩⟩,⟨⟨⟨Z61,Z3817,Z61,Z61⟩,Z984,Z1848,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3948,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1167 85),(R Z2035 u56 56),(R u121 Z3037 121)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4054,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R Z1391 u75 75),Z2253,Z3378⟩,⟨⟨(R (R Z799 u12 12) u15 15),(R Z4166 u60 60),(R (R Z799 u12 12) u15 15),(R (R Z799 u12 12) u15 15)⟩,(R u101 (R u65 Z1703 65) 101),Z2420,Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1018,(R u101 Z1895 101),Z2798⟩,⟨⟨Z402,Z3991,Z402,Z402⟩,(R u120 Z1221 120),Z2064,(R u121 Z3143 121)⟩,⟨⟨Z618,Z4088,Z618,Z618⟩,(R u21 Z1467 21),Z2269,Z3456⟩,⟨(R u85 (R u65 Z862 65) 85),Z1751,(R u128 Z2467 128),Z3672⟩⟩,⟨⟨⟨Z172,Z3905,Z172,Z172⟩,(R u85 Z1064 85),(R u101 Z1937 101),Z2858⟩,⟨⟨Z466,Z4015,Z466,Z466⟩,Z1282,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u128 Z3239 128)⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z4114,(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,(R (R Z1552 u96 96) u126 126),(R u101 Z2320 101),Z3517⟩,⟨Z922,Z1774,Z2547,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3782,(R u65 Z27 65),(R u65 Z27 65)⟩,Z959,Z1822,Z2639⟩,⟨⟨Z261,(R Z3930 u12 12),Z261,Z261⟩,Z1128,(R u101 Z1998 101),(R u121 Z2939 121)⟩,⟨⟨Z501,Z4039,Z501,Z501⟩,Z1358,Z2198,Z3325⟩,⟨⟨(R u79 Z770 79),Z4141,(R u79 Z770 79),(R u79 Z770 79)⟩,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2390,Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,Z989,(R Z1865 u116 116),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u79 Z334 79),Z3952,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1171 85),(R u120 Z2045 120),(R u121 Z3041 121)⟩,⟨⟨Z606,Z4058,Z606,Z606⟩,Z1423,Z2257,Z3415⟩,⟨(R u79 Z808 79),Z1724,(R u79 Z2426 79),Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1036,Z1905,Z2824⟩,⟨⟨(R u1 Z408 1),Z3996,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1235,(R u57 Z2076 57),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u79 Z647 79),(R Z4097 u60 60),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u85 Z1482 85),(R u37 Z2287 37),Z3491⟩,⟨Z883,Z1755,Z2474,Z3703⟩⟩,⟨⟨⟨Z176,Z3909,Z176,Z176⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1941 101),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z478,Z4020,Z478,Z478⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u128 Z3246 128)⟩,⟨⟨Z707,Z4119,Z707,Z707⟩,(R u32 Z1558 32),Z2359,Z3525⟩,⟨Z926,Z1791,(R Z2562 u58 58),Z3755⟩⟩⟩,⟨⟨⟨⟨Z35,Z3787,Z35,Z35⟩,Z969,Z1834,(R Z2644 u116 116)⟩,⟨⟨Z285,(R Z3934 u12 12),Z285,Z285⟩,(R u21 Z1133 21),Z2011,(R u121 Z2943 121)⟩,⟨⟨Z505,Z4043,Z505,Z505⟩,(R (R Z1366 u28 28) u59 59),(R Z2218 u75 75),Z3331⟩,⟨⟨(R u79 Z774 79),Z4148,(R u79 Z774 79),(R u79 Z774 79)⟩,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z2408 u15 15),Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1005,(R Z1869 u116 116),Z2753⟩,⟨⟨(R u79 Z344 79),(R Z3958 u60 60),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u32 Z1190 32),(R u120 Z2049 120),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z610,Z4064,Z610,Z610⟩,Z1430,Z2261,Z3427⟩,⟨Z816,Z1728,Z2435,Z3656⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,(R Z1040 u116 116),(R u37 Z1911 37),(R u120 Z2838 120)⟩,⟨⟨(R u65 Z437 65),Z4000,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1248 57),(R u121 Z2093 121),(R u62 (R (R (R Z3183 u30 30) u46 46) u58 58) 62)⟩,⟨⟨(R u79 Z656 79),Z4103,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u85 Z1490 85),(R Z2299 u46 46),Z3501⟩,⟨Z898,Z1759,Z2488,Z3712⟩⟩,⟨⟨⟨Z180,(R Z3915 u60 60),Z180,Z180⟩,(R u21 Z1080 21),(R u37 Z1960 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R Z482 u12 12),Z4024,(R Z482 u12 12),(R Z482 u12 12)⟩,Z1317,(R Z2164 u122 122),(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z717,Z4125,Z717,Z717⟩,Z1571,Z2370,Z3563⟩,⟨Z930,Z1799,(R Z2567 u58 58),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3767,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z941,Z1811,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z185,(R Z3922 u12 12),Z185,Z185⟩,(R u85 Z1105 85),(R u37 Z1972 37),(R u57 Z2927 57)⟩,⟨⟨Z492,Z4029,Z492,Z492⟩,(R Z1336 u122 122),Z2170,Z3317⟩,⟨⟨Z723,Z4132,Z723,Z723⟩,(R u79 Z1596 79),(R Z2380 u126 126),Z3570⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3810,(R u1 Z43 1),(R u1 Z43 1)⟩,Z980,(R Z1844 u44 44),Z2657⟩,⟨⟨Z290,Z3943,Z290,Z290⟩,(R u85 Z1157 85),Z2026,(R u121 Z3028 121)⟩,⟨⟨Z528,Z4051,Z528,Z528⟩,(R Z1388 u75 75),Z2250,Z3341⟩,⟨⟨Z792,(R Z4157 u60 60),Z792,Z792⟩,(R u37 (R u1 Z1678 1) 37),(R u79 Z2415 79),Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1015 u28 28),(R u101 Z1890 101),(R u120 Z2791 120)⟩,⟨⟨Z392,Z3985,Z392,Z392⟩,(R u120 Z1215 120),Z2055,(R u57 Z3117 57)⟩,⟨⟨(R Z615 u75 75),Z4084,(R Z615 u75 75),(R Z615 u75 75)⟩,(R Z1441 u96 96),Z2266,Z3447⟩,⟨(R u21 (R u1 Z842 1) 21),Z1737,(R (R Z2460 u44 44) u64 64),Z3666⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3900,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1060 85),(R u101 Z1933 101),Z2850⟩,⟨⟨(R Z455 u75 75),Z4008,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u121 Z1274 121),(R u121 Z2109 121),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z692 u30 30),Z4109,(R Z692 u30 30),(R Z692 u30 30)⟩,(R (R Z1548 u96 96) u126 126),(R u101 Z2313 101),Z3512⟩,⟨Z906,Z1770,Z2541,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,Z946,Z1815,(R Z2618 u59 59)⟩,⟨⟨Z191,(R Z3927 u12 12),Z191,Z191⟩,(R u85 Z1110 85),(R u101 Z1995 101),(R u121 Z2936 121)⟩,⟨⟨Z498,Z4036,Z498,Z498⟩,(R Z1340 u122 122),(R (R Z2194 u44 44) u59 59),Z3321⟩,⟨⟨(R u79 Z764 79),Z4136,(R u79 Z764 79),(R u79 Z764 79)⟩,(R Z1601 u96 96),Z2385,Z3577⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,(R u65 Z62 65),(R u65 Z62 65)⟩,Z985,Z1853,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z300,Z3949,Z300,Z300⟩,(R u85 Z1168 85),Z2042,(R u121 Z3038 121)⟩,⟨⟨Z603,Z4055,Z603,Z603⟩,(R Z1392 u75 75),Z2254,Z3395⟩,⟨(R u79 Z804 79),(R u101 (R u65 Z1704 65) 101),(R u79 Z2421 79),Z3639⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1020,(R u101 Z1896 101),(R Z2804 u126 126)⟩,⟨⟨Z403,Z3992,Z403,Z403⟩,(R u120 Z1224 120),(R u57 Z2067 57),(R u121 Z3144 121)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4090,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R Z1470 u30 30),Z2270,Z3458⟩,⟨(R u85 (R u65 Z868 65) 85),Z1752,Z2468,Z3689⟩⟩,⟨⟨⟨Z173,Z3906,Z173,Z173⟩,(R u85 Z1066 85),(R u101 Z1938 101),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z469,Z4016,Z469,Z469⟩,Z1288,(R (R (R Z2140 u44 44) u46 46) u58 58),(R u128 Z3240 128)⟩,⟨⟨Z699,Z4115,Z699,Z699⟩,Z1553,(R u101 Z2322 101),Z3521⟩,⟨Z923,Z1782,Z2548,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3783,(R u65 Z31 65),(R u65 Z31 65)⟩,Z962,Z1825,(R Z2641 u116 116)⟩,⟨⟨Z262,(R Z3931 u12 12),Z262,Z262⟩,Z1129,(R u101 Z1999 101),(R u121 Z2940 121)⟩,⟨⟨Z502,Z4040,Z502,Z502⟩,(R (R Z1363 u28 28) u59 59),Z2207,Z3326⟩,⟨⟨(R u79 (R Z771 u75 75) 79),Z4143,(R u79 (R Z771 u75 75) 79),(R u79 (R Z771 u75 75) 79)⟩,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2394,Z3596⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,Z990,Z1866,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u79 Z335 79),Z3953,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1180,Z2046,(R u128 Z3084 128)⟩,⟨⟨Z607,Z4059,Z607,Z607⟩,Z1424,Z2258,Z3418⟩,⟨(R u79 Z810 79),Z1725,(R u79 Z2427 79),Z3652⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1037 u116 116),(R u37 Z1906 37),(R Z2829 u56 56)⟩,⟨⟨(R u1 Z411 1),Z3997,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1239 57),(R u57 Z2080 57),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u79 Z648 79),(R Z4098 u60 60),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u85 Z1484 85),(R u37 Z2290 37),Z3495⟩,⟨Z894,Z1756,(R u128 Z2475 128),Z3707⟩⟩,⟨⟨⟨Z177,Z3910,Z177,Z177⟩,Z1076,Z1957,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z479,Z4021,Z479,Z479⟩,(R (R Z1312 u28 28) u58 58),Z2154,Z3251⟩,⟨⟨Z710,(R Z4121 u60 60),Z710,Z710⟩,(R u32 Z1560 32),Z2362,Z3545⟩,⟨Z927,Z1796,(R Z2563 u58 58),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3789,(R u1 Z37 1),(R u1 Z37 1)⟩,Z970,(R Z1839 u44 44),(R Z2645 u116 116)⟩,⟨⟨Z286,(R Z3935 u12 12),Z286,Z286⟩,(R u21 Z1140 21),Z2016,(R u121 Z2944 121)⟩,⟨⟨Z506,Z4044,Z506,Z506⟩,(R Z1367 u59 59),(R Z2219 u75 75),Z3333⟩,⟨⟨(R u79 (R Z775 u75 75) 79),Z4149,(R u79 (R Z775 u75 75) 79),(R u79 (R Z775 u75 75) 79)⟩,Z1659,Z2409,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3841,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1010 u28 28),(R Z1870 u116 116),(R u62 Z2770 62)⟩,⟨⟨(R u79 Z346 79),Z3960,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u32 Z1193 32),Z2050,Z3105⟩,⟨⟨Z611,Z4080,Z611,Z611⟩,Z1434,Z2262,Z3428⟩,⟨Z818,Z1729,Z2444,Z3658⟩⟩,⟨⟨⟨Z148,Z3886,Z148,Z148⟩,(R Z1041 u116 116),(R u37 Z1912 37),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z440 65),Z4002,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1251 57),(R u121 Z2096 121),(R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u79 Z657 79),Z4104,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u85 Z1493 85),(R u101 Z2304 101),Z3505⟩,⟨Z899,Z1760,(R u57 Z2490 57),Z3713⟩⟩,⟨⟨⟨Z181,Z3917,Z181,Z181⟩,(R u21 Z1083 21),(R u37 Z1961 37),(R u57 Z2923 57)⟩,⟨⟨Z486,Z4025,Z486,Z486⟩,Z1319,(R Z2166 u122 122),(R u128 Z3296 128)⟩,⟨⟨Z718,Z4126,Z718,Z718⟩,(R Z1579 u15 15),Z2373,Z3564⟩,⟨Z932,Z1800,(R (R Z2588 u116 116) u122 122),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R u65 Z19 65),(R u65 Z19 65)⟩,Z943,Z1812,Z2594⟩,⟨⟨Z186,(R Z3923 u12 12),Z186,Z186⟩,(R u85 Z1107 85),(R u101 Z1985 101),(R u57 Z2928 57)⟩,⟨⟨Z495,(R Z4031 u60 60),Z495,Z495⟩,(R Z1337 u122 122),Z2188,Z3318⟩,⟨⟨(R u79 Z754 79),Z4133,(R u79 Z754 79),(R u79 Z754 79)⟩,Z1597,(R Z2381 u126 126),Z3572⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R u1 Z44 1),(R u1 Z44 1)⟩,Z982,Z1845,Z2663⟩,⟨⟨Z291,Z3944,Z291,Z291⟩,(R u85 Z1158 85),Z2029,(R u121 Z3029 121)⟩,⟨⟨Z532,Z4052,Z532,Z532⟩,Z1389,Z2251,Z3351⟩,⟨⟨(R u32 Z793 32),Z4160,(R u32 Z793 32),(R u32 Z793 32)⟩,(R u101 (R u65 Z1692 65) 101),(R u79 Z2417 79),Z3620⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1016,(R u101 Z1891 101),(R u120 Z2792 120)⟩,⟨⟨Z400,Z3986,Z400,Z400⟩,(R u120 Z1218 120),(R u120 Z2056 120),(R u57 Z3118 57)⟩,⟨⟨(R Z616 u75 75),Z4085,(R Z616 u75 75),(R Z616 u75 75)⟩,(R Z1442 u96 96),Z2267,Z3452⟩,⟨(R u21 (R u1 Z847 1) 21),Z1749,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3668⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3901,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1061 85),(R u101 Z1934 101),Z2851⟩,⟨⟨Z459,(R Z4011 u60 60),Z459,Z459⟩,(R u121 Z1277 121),Z2112,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R Z4111 u60 60),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,(R (R Z1549 u96 96) u126 126),(R u101 Z2316 101),Z3514⟩,⟨Z920,Z1771,Z2542,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,Z954,Z1817,(R Z2619 u59 59)⟩,⟨⟨Z247,(R Z3928 u12 12),Z247,Z247⟩,(R u85 Z1111 85),(R u101 Z1996 101),(R u121 Z2937 121)⟩,⟨⟨Z499,Z4037,Z499,Z499⟩,Z1341,(R (R Z2195 u44 44) u59 59),Z3322⟩,⟨⟨(R u79 Z765 79),(R Z4138 u60 60),(R u79 Z765 79),(R u79 Z765 79)⟩,(R u32 Z1614 32),Z2387,Z3578⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,(R u65 Z63 65),(R u65 Z63 65)⟩,Z986,Z1857,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u79 Z331 79),Z3950,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1169 85),(R u120 Z2043 120),(R u121 Z3039 121)⟩,⟨⟨Z604,Z4056,Z604,Z604⟩,(R Z1393 u75 75),Z2255,Z3399⟩,⟨(R u79 Z805 79),Z1712,(R u79 Z2424 79),Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1023,(R u101 Z1898 101),Z2806⟩,⟨⟨Z404,Z3994,Z404,Z404⟩,(R u120 Z1227 120),(R u57 Z2070 57),(R u121 Z3150 121)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4091,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R u85 Z1475 85),Z2271,Z3471⟩,⟨(R u85 (R u65 Z873 65) 85),Z1753,Z2472,Z3691⟩⟩,⟨⟨⟨Z174,Z3907,Z174,Z174⟩,(R u85 Z1068 85),(R u101 Z1939 101),(R u120 Z2889 120)⟩,⟨⟨Z476,Z4017,Z476,Z476⟩,Z1296,(R (R Z2141 u44 44) u58 58),(R u128 Z3241 128)⟩,⟨⟨Z700,Z4116,Z700,Z700⟩,(R u32 Z1554 32),Z2325,Z3522⟩,⟨Z924,Z1785,Z2553,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,Z967,Z1830,(R Z2642 u116 116)⟩,⟨⟨(R Z271 u5 5),(R Z3932 u12 12),(R Z271 u5 5),(R Z271 u5 5)⟩,(R u21 Z1130 21),(R u101 Z2000 101),(R u121 Z2941 121)⟩,⟨⟨Z503,Z4041,Z503,Z503⟩,(R (R Z1364 u28 28) u59 59),Z2213,Z3327⟩,⟨⟨(R u79 (R Z772 u75 75) 79),(R Z4145 u60 60),(R u79 (R Z772 u75 75) 79),(R u79 (R Z772 u75 75) 79)⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2399,Z3610⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3833,(R u65 Z68 65),(R u65 Z68 65)⟩,Z992,(R Z1867 u116 116),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z336,Z3954,Z336,Z336⟩,Z1182,(R u120 Z2047 120),(R u128 Z3085 128)⟩,⟨⟨Z608,Z4060,Z608,Z608⟩,Z1428,Z2259,Z3424⟩,⟨(R u79 Z812 79),Z1726,(R u79 Z2428 79),Z3653⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1038 u116 116),(R u37 Z1908 37),(R Z2830 u56 56)⟩,⟨⟨(R u1 Z415 1),Z3998,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 Z1242 57),(R u57 Z2083 57),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z650,Z4101,Z650,Z650⟩,(R u85 Z1487 85),(R u37 Z2291 37),Z3496⟩,⟨Z896,Z1757,(R u128 Z2480 128),Z3708⟩⟩,⟨⟨⟨Z178,Z3911,Z178,Z178⟩,(R u21 Z1077 21),Z1958,(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R Z480 u12 12),Z4022,(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R Z1313 u30 30) u58 58),Z2158,Z3252⟩,⟨⟨Z713,Z4123,Z713,Z713⟩,(R u32 Z1562 32),Z2366,Z3547⟩,⟨Z928,Z1797,(R Z2565 u58 58),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3791,(R u1 Z38 1),(R u1 Z38 1)⟩,Z971,(R Z1840 u44 44),Z2646⟩,⟨⟨Z287,(R (R Z3937 u12 12) u60 60),Z287,Z287⟩,(R u21 Z1142 21),Z2020,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z507,Z4045,Z507,Z507⟩,Z1369,(R Z2220 u75 75),Z3337⟩,⟨⟨(R u79 (R Z776 u75 75) 79),(R Z4151 u60 60),(R u79 (R Z776 u75 75) 79),(R u79 (R Z776 u75 75) 79)⟩,(R u37 (R u1 Z1666 1) 37),(R u79 Z2412 79),Z3616⟩⟩,⟨⟨⟨Z87,Z3854,Z87,Z87⟩,(R Z1011 u28 28),(R u37 Z1875 37),(R u62 Z2771 62)⟩,⟨⟨(R Z349 u69 69),Z3982,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u32 Z1196 32),(R u120 Z2051 120),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R Z612 u75 75),Z4081,(R Z612 u75 75),(R Z612 u75 75)⟩,Z1435,Z2263,Z3430⟩,⟨Z821,Z1732,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3661⟩⟩,⟨⟨⟨Z151,(R Z3895 u12 12),Z151,Z151⟩,(R u21 Z1046 21),(R u37 Z1915 37),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z441 65),Z4004,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1265 121),(R u121 Z2100 121),Z3211⟩,⟨⟨(R u79 Z660 79),Z4105,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1496,(R u101 Z2307 101),Z3508⟩,⟨Z901,Z1761,Z2511,Z3715⟩⟩,⟨⟨⟨Z182,(R Z3918 u12 12),Z182,Z182⟩,(R u21 Z1086 21),(R u37 Z1969 37),(R u57 Z2924 57)⟩,⟨⟨Z488,Z4026,Z488,Z488⟩,Z1325,(R Z2167 u122 122),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z719,Z4127,Z719,Z719⟩,(R u79 Z1591 79),(R Z2376 u126 126),Z3566⟩,⟨Z933,Z1801,(R (R Z2589 u116 116) u122 122),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,Z944,Z1813,(R Z2615 u59 59)⟩,⟨⟨Z187,(R Z3924 u12 12),Z187,Z187⟩,(R u85 Z1108 85),(R u101 Z1986 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z496,Z4033,Z496,Z496⟩,(R Z1338 u122 122),(R (R Z2191 u44 44) u59 59),Z3319⟩,⟨⟨(R u79 Z759 79),Z4134,(R u79 Z759 79),(R u79 Z759 79)⟩,(R u79 Z1598 79),Z2382,Z3574⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R u1 Z45 1),(R u1 Z45 1)⟩,Z983,Z1846,(R (R Z2669 u56 56) u60 60)⟩,⟨⟨Z293,Z3945,Z293,Z293⟩,(R u85 Z1166 85),(R Z2034 u56 56),(R u121 Z3036 121)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4053,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R Z1390 u75 75),Z2252,Z3352⟩,⟨⟨(R u32 Z797 32),Z4161,(R u32 Z797 32),(R u32 Z797 32)⟩,(R u101 (R u65 Z1698 65) 101),(R u79 Z2418 79),Z3632⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1017,(R u101 Z1894 101),(R u120 Z2795 120)⟩,⟨⟨Z401,Z3989,Z401,Z401⟩,Z1220,(R u120 Z2057 120),(R u57 Z3124 57)⟩,⟨⟨Z617,Z4086,Z617,Z617⟩,(R u21 Z1461 21),Z2268,Z3454⟩,⟨(R u21 (R u1 Z849 1) 21),Z1750,Z2462,Z3670⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3902,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u85 Z1062 85),(R u101 Z1936 101),Z2852⟩,⟨⟨Z465,(R Z4012 u60 60),Z465,Z465⟩,(R u121 Z1280 121),Z2117,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z4113,(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,(R (R Z1550 u96 96) u126 126),(R u101 Z2317 101),Z3515⟩,⟨Z921,Z1773,Z2545,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,Z956,Z1818,Z2636⟩,⟨⟨Z258,(R Z3929 u12 12),Z258,Z258⟩,(R u85 Z1112 85),(R u101 Z1997 101),(R u121 Z2938 121)⟩,⟨⟨Z500,Z4038,Z500,Z500⟩,Z1353,(R Z2196 u59 59),Z3323⟩,⟨⟨(R u79 Z766 79),Z4140,(R u79 Z766 79),(R u79 Z766 79)⟩,(R u32 (R (R Z1627 u28 28) u30 30) 32),Z2388,Z3579⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,Z988,Z1859,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z332,Z3951,Z332,Z332⟩,(R u85 Z1170 85),Z2044,(R u121 Z3040 121)⟩,⟨⟨Z605,Z4057,Z605,Z605⟩,Z1422,Z2256,Z3412⟩,⟨(R u79 Z807 79),Z1723,Z2425,Z3645⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1029,(R u101 (R Z1904 u69 69) 101),Z2823⟩,⟨⟨Z405,Z3995,Z405,Z405⟩,(R Z1229 u96 96),(R u57 Z2074 57),(R Z3155 u126 126)⟩,⟨⟨(R u79 Z645 79),Z4093,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u85 Z1481 85),Z2276,Z3488⟩,⟨(R u85 (R u65 Z875 65) 85),Z1754,(R u128 Z2473 128),Z3696⟩⟩,⟨⟨⟨Z175,Z3908,Z175,Z175⟩,(R u85 Z1069 85),(R u101 Z1940 101),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z477,Z4018,Z477,Z477⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2142 u46 46) u58 58),(R u128 Z3242 128)⟩,⟨⟨Z704,Z4117,Z704,Z704⟩,(R u32 Z1557 32),Z2356,Z3524⟩,⟨Z925,Z1788,Z2560,Z3752⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3786,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z968,Z1831,(R Z2643 u116 116)⟩,⟨⟨Z284,(R Z3933 u12 12),Z284,Z284⟩,(R u21 Z1131 21),Z2009,(R u121 Z2942 121)⟩,⟨⟨Z504,Z4042,Z504,Z504⟩,(R (R Z1365 u28 28) u59 59),Z2217,Z3328⟩,⟨⟨(R u79 (R Z773 u75 75) 79),Z4147,(R u79 (R Z773 u75 75) 79),(R u79 (R Z773 u75 75) 79)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2406 u15 15),Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1001,(R Z1868 u116 116),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u79 Z343 79),Z3956,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u32 Z1187 32),Z2048,(R u128 Z3097 128)⟩,⟨⟨Z609,(R Z4062 u60 60),Z609,Z609⟩,Z1429,Z2260,Z3425⟩,⟨Z814,Z1727,Z2429,Z3654⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3883,(R Z139 u75 75),(R Z139 u75 75)⟩,(R Z1039 u116 116),(R u37 Z1909 37),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z421 1),Z3999,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u57 Z1245 57),Z2086,(R (R u62 (R (R Z3182 u30 30) u46 46) 62) u64 64)⟩,⟨⟨Z651,Z4102,Z651,Z651⟩,(R u85 Z1488 85),(R u37 Z2296 37),Z3500⟩,⟨Z897,Z1758,Z2483,Z3710⟩⟩,⟨⟨⟨Z179,Z3913,Z179,Z179⟩,(R u21 Z1079 21),(R u37 Z1959 37),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨(R Z481 u12 12),Z4023,(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2161,Z3263⟩,⟨⟨Z715,Z4124,Z715,Z715⟩,Z1566,Z2368,Z3550⟩,⟨Z929,Z1798,(R Z2566 u58 58),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3792,(R u1 Z39 1),(R u1 Z39 1)⟩,Z972,(R Z1842 u44 44),Z2650⟩,⟨⟨Z288,(R Z3939 u12 12),Z288,Z288⟩,(R u21 Z1144 21),Z2022,(R u121 Z3026 121)⟩,⟨⟨Z509,(R Z4047 u60 60),Z509,Z509⟩,Z1372,(R Z2221 u75 75),Z3338⟩,⟨⟨Z777,Z4153,Z777,Z777⟩,(R u37 (R u1 Z1672 1) 37),Z2413,Z3617⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,(R Z1013 u28 28),(R u37 (R Z1888 u5 5) 37),(R u62 Z2773 62)⟩,⟨⟨Z370,Z3983,Z370,Z370⟩,(R u32 Z1199 32),(R u120 Z2053 120),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R Z613 u75 75),Z4082,(R Z613 u75 75),(R Z613 u75 75)⟩,Z1436,Z2264,Z3443⟩,⟨Z830,Z1734,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3663⟩⟩,⟨⟨⟨Z157,Z3896,Z157,Z157⟩,(R u21 Z1052 21),(R Z1931 u46 46),(R u120 Z2842 120)⟩,⟨⟨(R u65 Z449 65),Z4006,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1268 121),(R u121 Z2102 121),Z3231⟩,⟨⟨(R Z669 u69 69),Z4106,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1532,(R u101 Z2310 101),Z3509⟩,⟨Z903,Z1763,(R u121 Z2516 121),Z3716⟩⟩,⟨⟨⟨Z183,(R Z3920 u12 12),Z183,Z183⟩,(R u85 Z1103 85),(R u37 Z1970 37),(R u57 Z2925 57)⟩,⟨⟨Z489,Z4027,Z489,Z489⟩,Z1328,(R Z2168 u122 122),(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨Z720,Z4128,Z720,Z720⟩,Z1592,(R Z2378 u126 126),Z3568⟩,⟨Z934,Z1808,(R (R Z2591 u116 116) u122 122),Z3763⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
