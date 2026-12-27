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
private def s2715630 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1387137825643986964) (lf 14967070935) (lf 12080930868)) (node (lf 936845489248256136) (lf 581699) (lf 1958065) (lf 936845489248256136)) (node (lf 10403111055) (lf 745549) (lf 3326211) (lf 10403111055)) (node (lf 6789194545579406164104) (lf 186922681532436) (lf 3342667) (lf 6789194545579406164104))) (node (node (lf 13221568645) (lf 1396149973036613654) (lf 129757741858980) (lf 15033876534)) (node (lf 5704425477) (lf 117111747322053) (lf 2056419) (lf 5704425477)) (node (lf 29140078370853) (lf 14832738445) (lf 3326235) (lf 29140078370853)) (node (lf 7315234853) (lf 122610110881991) (lf 3293535) (lf 7315234853))) (node (node (lf 13356032135) (lf 136351858475176) (lf 9076870067985174806694) (lf 15034122324)) (node (lf 3691175943) (lf 56630687948871) (lf 136905708208312) (lf 3691175943)) (node (lf 6641602578041397330052) (lf 184723389923404) (lf 3309873) (lf 6641602578041397330052)) (node (lf 11879702695) (lf 136904298930389) (lf 3178861) (lf 11879702695))) (node (node (lf 110512261177481) (lf 103916332482716) (lf 7315693645) (lf 17047683198)) (node (lf 155037179535378) (lf 1646665) (lf 1720444884832075838) (lf 155037179535378)) (node (lf 100616656707719) (lf 1728595) (lf 3408193) (lf 100616656707719)) (node (lf 1466419) (lf 123709890977949) (lf 3441021) (lf 1466419)))) (node (node (node (lf 1597573) (lf 101716973625493) (lf 1013431976714764496) (lf 1835171)) (node (lf 10403094675) (lf 1630403) (lf 130857723101360) (lf 10403094675)) (node (lf 122056126677134) (lf 1794253) (lf 3514795) (lf 122056126677134)) (node (lf 828759099802173576) (lf 119311307415701) (lf 3391829) (lf 828759099802173576))) (node (node (lf 13221666949) (lf 105015642742935) (lf 61029942616135) (lf 13423370312)) (node (lf 99516339626131) (lf 125907571875973) (lf 1859763) (lf 99516339626131)) (node (lf 55528088969221) (lf 6376005711) (lf 3309863) (lf 55528088969221)) (node (lf 11611185293) (lf 8191327264458147414166) (lf 3391845) (lf 11611185293))) (node (node (lf 4899020807) (lf 12685107379) (lf 57731139051561) (lf 15302656100)) (node (lf 12282159251) (lf 127007486189767) (lf 8523833435) (lf 12282159251)) (node (lf 56628003282983) (lf 123709085573265) (lf 3506485) (lf 56628003282983)) (node (lf 16040452263) (lf 1117015867454570708) (lf 3342703) (lf 16040452263))) (node (node (lf 112709673787525) (lf 8523341871) (lf 15906676909) (lf 112709673787525)) (node (lf 120407060603027) (lf 12101532530700077023240) (lf 9408965512754617893054) (lf 120407060603027)) (node (lf 127005875298439) (lf 5839151123) (lf 3178821) (lf 127005875298439)) (node (lf 3959873587) (lf 123709890863261) (lf 3383707) (lf 3959873587)))) (node (node (node (lf 1335443) (lf 828761849185206420) (lf 8634112179769926238370) (lf 2031651)) (node (lf 14161207443) (lf 46734412161093) (lf 811091) (lf 14161207443)) (node (lf 999903581216882830) (lf 1053962173398220994) (lf 3277077) (lf 999903581216882830)) (node (lf 1417379) (lf 972894631594852500) (lf 3539285) (lf 1417379))) (node (node (lf 4765048839) (lf 9076626847213796245654) (lf 13208364209916567371814) (lf 15436636262)) (node (lf 117108525670533) (lf 125908377182341) (lf 16712130791) (lf 117108525670533)) (node (lf 95119098552453) (lf 14027448519) (lf 3457321) (lf 95119098552453)) (node (lf 15906218125) (lf 9076798001593970114710) (lf 3539301) (lf 15906218125))) (node (node (lf 4899282953) (lf 16845889723) (lf 909419) (lf 2031840)) (node (lf 14429642887) (lf 127007083520135) (lf 1144052309766652090) (lf 14429642887)) (node (lf 30239724199943) (lf 114912724066449) (lf 3424567) (lf 30239724199943)) (node (lf 3288703017) (lf 16846135515) (lf 3539315) (lf 3288703017))) (node (node (lf 112710479093893) (lf 140200551866551) (lf 69826438291503) (lf 112710479093893)) (node (lf 121506572230797) (lf 119310502125705) (lf 17047683296) (lf 121506572230797)) (node (lf 1384489) (lf 14698602707) (lf 3408201) (lf 1384489)) (node (lf 12148170899) (lf 69825364451415) (lf 3539327) (lf 12148170899)))) (node (node (node (lf 2483200005) (lf 34638307680295) (lf 13134550210374361710628) (lf 16644374568)) (node (lf 3556941843) (lf 55530236715013) (lf 2056439) (lf 3556941843)) (node (lf 1368227) (lf 14832771277) (lf 3490073) (lf 1368227)) (node (lf 1532067) (lf 1540282755446358086) (lf 3473751) (lf 1532067))) (node (node (lf 11208351879) (lf 136901614297269) (lf 1108016365720846502) (lf 15034024008)) (node (lf 954848892909928580) (lf 1630279) (lf 16577781975) (lf 954848892909928580)) (node (lf 125905424130181) (lf 16040714439) (lf 3244331) (lf 125905424130181)) (node (lf 7449485359) (lf 123709622509769) (lf 3506535) (lf 7449485359))) (node (node (lf 110512261111943) (lf 103916399665309) (lf 1958123) (lf 16644882534)) (node (lf 188437) (lf 127008023044231) (lf 25502367852) (lf 188437)) (node (lf 88859811120685952352403462) (lf 15101206729) (lf 3391803) (lf 88859811120685952352403462)) (node (lf 97318390276241) (lf 14698569883) (lf 3219847) (lf 97318390276241))) (node (node (lf 13892722831) (lf 1144019321196298414) (lf 131407143362735) (lf 13892722831)) (node (lf 990895282651873428) (lf 936859236700815496) (lf 3227907) (lf 990895282651873428)) (node (lf 10920940892388331913224) (lf 1744981) (lf 3162443) (lf 10920940892388331913224)) (node (lf 6863008549520194945170) (lf 15101321435) (lf 1835164) (lf 6863008549520194945170))))) (node (node (node (node (lf 1106053) (lf 169328347742228) (lf 14967038159) (lf 1597603)) (node (lf 936845489248239752) (lf 680003) (lf 1941713) (lf 936845489248239752)) (node (lf 12819062927) (lf 12175328519692063703106) (lf 3350935) (lf 12819062927)) (node (lf 828759099802173604) (lf 119311307530437) (lf 3178833) (lf 828759099802173604))) (node (node (lf 11074117765) (lf 11437260579116744491030) (lf 125909249589412) (lf 125356540198966)) (node (lf 5704687637) (lf 125907840344261) (lf 2056403) (lf 5704687637)) (node (lf 55528357437477) (lf 15906480269) (lf 3178789) (lf 55528357437477)) (node (lf 11879686309) (lf 119311441649815) (lf 3318163) (lf 11879686309))) (node (node (lf 7305658333200028598407) (lf 136351858458792) (lf 57731273498697) (lf 16644735060)) (node (lf 5838659591) (lf 56630687883271) (lf 2056315) (lf 5838659591)) (node (lf 8412490009117514285188) (lf 123709085573321) (lf 3375413) (lf 8412490009117514285188)) (node (lf 12819243183) (lf 136903762026697) (lf 3211631) (lf 12819243183))) (node (node (lf 900812293645844612) (lf 103915929829532) (lf 7315693613) (lf 900812293645844612)) (node (lf 10537361555) (lf 12101532530700077023300) (lf 1720444884831944766) (lf 10537361555)) (node (lf 127005875314855) (lf 5839167571) (lf 3473729) (lf 127005875314855)) (node (lf 3691421747) (lf 121510733455517) (lf 3506557) (lf 3691421747)))) (node (node (node (lf 1204359) (lf 103915996881045) (lf 1859683) (lf 15302156388)) (node (lf 12013707411) (lf 1728707) (lf 1007715) (lf 12013707411)) (node (lf 122058542629014) (lf 1695939) (lf 3547567) (lf 122058542629014)) (node (lf 828759099802157192) (lf 121510330671253) (lf 3424597) (lf 828759099802157192))) (node (node (lf 13221798021) (lf 7010591510958326464662) (lf 61029942616103) (lf 1835075)) (node (lf 117108525670547) (lf 125908377247941) (lf 1728691) (lf 117108525670547)) (node (lf 55528894341157) (lf 6375989319) (lf 3326247) (lf 55528894341157)) (node (lf 15906218149) (lf 9076798002144061571222) (lf 3424613) (lf 15906218149))) (node (node (lf 40134925950983) (lf 12685107355) (lf 1621353597059760200) (lf 15436873830)) (node (lf 14429642899) (lf 113812943986823) (lf 8523833403) (lf 14429642899)) (node (lf 30239321546759) (lf 14027448465) (lf 3522869) (lf 30239321546759)) (node (lf 12819226767) (lf 1117012018962530504) (lf 3482023) (lf 12819226767))) (node (node (lf 95118293082253) (lf 69823216705591) (lf 1067481769849749676) (lf 95118293082253)) (node (lf 12550627475) (lf 12101532530700077006856) (lf 2089209) (lf 12550627475)) (node (lf 6715398561535624495238) (lf 14430150867) (lf 3227975) (lf 6715398561535624495238)) (node (lf 3691405331) (lf 121510330736797) (lf 3408255) (lf 3691405331)))) (node (node (node (lf 1597587) (lf 846776247694688404) (lf 1876069) (lf 2031779)) (node (lf 14161240211) (lf 55530505183301) (lf 811059) (lf 14161240211)) (node (lf 303139) (lf 5436448837) (lf 3375385) (lf 303139)) (node (lf 1532077) (lf 990909030104334484) (lf 3359063) (lf 1532077))) (node (node (lf 10134560903) (lf 9076653869361651826838) (lf 13208337187768711561254) (lf 2031683)) (node (lf 117110136348821) (lf 7822338331541218279556) (lf 16712130775) (lf 117110136348821)) (node (lf 125905692598437) (lf 14966989007) (lf 3522857) (lf 125905692598437)) (node (lf 1433647) (lf 123709622509781) (lf 3359079) (lf 1433647))) (node (node (lf 9740205152082650513412) (lf 12550824091) (lf 876643) (lf 17047486590)) (node (lf 14429905047) (lf 127008023109831) (lf 25502367852) (lf 14429905047)) (node (lf 56628540203047) (lf 15101206733) (lf 3473719) (lf 56628540203047)) (node (lf 1369121227842879528) (lf 14967070931) (lf 3252619) (lf 1369121227842879528))) (node (node (lf 918828891648401540) (lf 12819292335) (lf 13503516619794991923246) (lf 918828891648401540)) (node (lf 121508719730829) (lf 119310502109321) (lf 3162371) (lf 121508719730829)) (node (lf 26940786663461) (lf 14430134419) (lf 3424585) (lf 26940786663461)) (node (lf 12550856883) (lf 69825364418639) (lf 1835152) (lf 12550856883)))) (node (node (node (lf 9463472261) (lf 1396149973036711974) (lf 13134568226422339960868) (lf 15033860148)) (node (lf 5704425491) (lf 55531042086981) (lf 2023651) (lf 5704425491)) (node (lf 1466531) (lf 14832738501) (lf 3522841) (lf 1466531)) (node (lf 1053944579064430754) (lf 1540282755446358038) (lf 3490135) (lf 1053944579064430754))) (node (node (lf 13355835527) (lf 136901614297257) (lf 1071983720075411622) (lf 125357748158536)) (node (lf 1237015) (lf 47834058006599) (lf 16577781943) (lf 1237015)) (node (lf 99517413499013) (lf 13893165199) (lf 3309867) (lf 99517413499013)) (node (lf 4228243495) (lf 136904298930391) (lf 3539303) (lf 4228243495))) (node (node (lf 92918464454789) (lf 103915996946589) (lf 1925347) (lf 139653412798566)) (node (lf 1543675913) (lf 7896134315035445444742) (lf 3113068) (lf 1543675913)) (node (lf 100617059377319) (lf 123709085524113) (lf 3440955) (lf 100617059377319)) (node (lf 11879686313) (lf 16846119067) (lf 3375485) (lf 11879686313))) (node (node (lf 792713258540826760) (lf 516145) (lf 9372022478413690945710) (lf 792713258540826760)) (node (lf 990895282651873420) (lf 972888033719779464) (lf 3252619) (lf 990895282651873420)) (node (lf 101716705222823) (lf 186922681647172) (lf 3195211) (lf 101716705222823)) (node (lf 1482805) (lf 123710025162959) (lf 15436316774) (lf 1482805))))) (node (node (node (node (lf 1204357) (lf 101716973740181) (lf 9371954918371161194702) (lf 13423108168)) (node (lf 1812127763) (lf 811075) (lf 1941681) (lf 1812127763)) (node (lf 14966841499) (lf 1695949) (lf 3416479) (lf 14966841499)) (node (lf 792726454291169416) (lf 121510330785989) (lf 3342673) (lf 792726454291169416))) (node (node (lf 13221601413) (lf 105015777091751) (lf 129757741613220) (lf 126456051843126)) (node (lf 46732801122309) (lf 125908377215173) (lf 2056371) (lf 46732801122309)) (node (lf 29139809902597) (lf 8707854109071898083468) (lf 3211559) (lf 29139809902597)) (node (lf 12685025453) (lf 135804653068487) (lf 3514795) (lf 12685025453))) (node (node (lf 1122313) (lf 11585104751532957909018) (lf 57731273498665) (lf 15034138710)) (node (lf 5838921751) (lf 98531217785703672605851654) (lf 1040507) (lf 5838921751)) (node (lf 1368103) (lf 14027448521) (lf 3391797) (lf 1368103)) (node (lf 12819226791) (lf 136904298930377) (lf 3285391) (lf 12819226791))) (node (node (lf 86321394720901) (lf 8523341883) (lf 13429720636300764741676) (lf 86321394720901)) (node (lf 12550643867) (lf 12101424440460528091144) (lf 17114816735) (lf 12550643867)) (node (lf 127004935774343) (lf 6107603027) (lf 3522881) (lf 127004935774343)) (node (lf 3959857203) (lf 123709890928845) (lf 3539325) (lf 3959857203)))) (node (node (node (lf 1335431) (lf 846777897163571364) (lf 6913040483) (lf 15436374118)) (node (lf 14161191059) (lf 1859779) (lf 1007699) (lf 14161191059)) (node (lf 122058542629006) (lf 1794255) (lf 3383707) (lf 122058542629006)) (node (lf 10994736881380318609442) (lf 990910679573217476) (lf 3473749) (lf 10994736881380318609442))) (node (node (lf 1105927) (lf 9076653869361651925158) (lf 61029808136231) (lf 1835203)) (node (lf 117110136283283) (lf 117111747289221) (lf 1126035161941164210) (lf 117110136283283)) (node (lf 88255274414894044026257412) (lf 7449731143) (lf 3375401) (lf 88255274414894044026257412)) (node (lf 12684992653) (lf 9076770979996205891734) (lf 3457381) (lf 12684992653))) (node (node (lf 2751537157) (lf 16845873339) (lf 1621353597059530792) (lf 1835115)) (node (lf 118209782145171) (lf 127008023060679) (lf 17114816699) (lf 118209782145171)) (node (lf 56628540153895) (lf 123709085556937) (lf 3359031) (lf 56628540153895)) (node (lf 16040583343) (lf 14967087323) (lf 3359091) (lf 16040583343))) (node (node (lf 112710479126669) (lf 69823216672815) (lf 1957999) (lf 112710479126669)) (node (lf 14698373275) (lf 114912455614661) (lf 2089185) (lf 14698373275)) (node (lf 8486285992611741450374) (lf 14698586323) (lf 3342663) (lf 8486285992611741450374)) (node (lf 12282405043) (lf 1008927827197264028) (lf 3441023) (lf 12282405043)))) (node (node (node (lf 873787397950718084) (lf 846777897163456660) (lf 13134568226422340206660) (lf 17046986878)) (node (lf 7748434236364146507923) (lf 55531042054213) (lf 679987) (lf 7748434236364146507923)) (node (lf 319523) (lf 7315497029) (lf 3408153) (lf 319523)) (node (lf 1532079) (lf 990910679573102740) (lf 3408215) (lf 1532079))) (node (node (lf 11208302727) (lf 9076653868811560468630) (lf 131407143297191) (lf 2031811)) (node (lf 117110136283269) (lf 8412634141899923931268) (lf 16712130743) (lf 117110136283269)) (node (lf 99517145063557) (lf 16040730831) (lf 3162411) (lf 99517145063557)) (node (lf 3288719399) (lf 119311441764553) (lf 3424615) (lf 3288719399))) (node (node (lf 92918464454791) (lf 16845856923) (lf 1007723) (lf 126459138850916)) (node (lf 118209782145159) (lf 118211393151111) (lf 25502367852) (lf 118209782145159)) (node (lf 56628540137479) (lf 123709085556881) (lf 3506487) (lf 56628540137479)) (node (lf 11879702697) (lf 16846151899) (lf 3449251) (lf 11879702697))) (node (node (lf 9731956871) (lf 140200551833775) (lf 16040911055) (lf 9731956871)) (node (lf 846763051944411276) (lf 972891882211819716) (lf 3187075) (lf 846763051944411276)) (node (lf 10920940888539839889416) (lf 14698569875) (lf 3457353) (lf 10920940888539839889416)) (node (lf 12282388627) (lf 1576312102422495310) (lf 2031760) (lf 12282388627)))) (node (node (node (lf 10000343173) (lf 1396149973036711958) (lf 130307497435301) (lf 16644472884)) (node (lf 46732801122323) (lf 55531042021381) (lf 2023635) (lf 46732801122323)) (node (lf 1859747) (lf 15906480325) (lf 3162395) (lf 1859747)) (node (lf 3288703013) (lf 1540278906820018198) (lf 3539287) (lf 3288703013))) (node (node (lf 11208417415) (lf 136901614280873) (lf 1108012517094375590) (lf 16644636744)) (node (lf 3691175955) (lf 56630687899719) (lf 16577650871) (lf 3691175955)) (node (lf 125906229502117) (lf 14966972559) (lf 3326251) (lf 125906229502117)) (node (lf 7449468967) (lf 136903762043081) (lf 3211625) (lf 7449468967))) (node (node (lf 110510650499205) (lf 103916332548268) (lf 2056427) (lf 2031723)) (node (lf 172041) (lf 8486430125394151096454) (lf 2089087) (lf 172041)) (node (lf 96218610196615) (lf 14027399313) (lf 3350935) (lf 96218610196615)) (node (lf 11879686289) (lf 9224371956933029675162) (lf 3391869) (lf 11879686289))) (node (node (lf 936828446616682632) (lf 21475344432) (lf 1958125) (lf 936828446616682632)) (node (lf 8117414155484147122316) (lf 972891882211819656) (lf 3260675) (lf 8117414155484147122316)) (node (lf 101716168335497) (lf 186922681647124) (lf 3244363) (lf 101716168335497)) (node (lf 169328347856932) (lf 15101321431) (lf 2031772) (lf 169328347856932))))) (node (node (node (node (lf 1335429) (lf 103916265447589) (lf 15101305041) (lf 1835043)) (node (lf 10134659219) (lf 1614019) (lf 1712305) (lf 10134659219)) (node (lf 104463940632718) (lf 1679555) (lf 3449251) (lf 104463940632718)) (node (lf 828755251310133384) (lf 121510599237829) (lf 3375445) (lf 828755251310133384))) (node (node (lf 11074183301) (lf 101717107859607) (lf 1892455) (lf 16644489270)) (node (lf 10182981059645083369476) (lf 117111478853765) (lf 1859795) (lf 10182981059645083369476)) (node (lf 55528894308389) (lf 5436465223) (lf 3227943) (lf 55528894308389)) (node (lf 12684992677) (lf 9076798002144061571270) (lf 3375461) (lf 12684992677))) (node (node (lf 2751537159) (lf 12819341499) (lf 57731273269289) (lf 16644751446)) (node (lf 47832446984199) (lf 118211393167559) (lf 1007675) (lf 47832446984199)) (node (lf 30239724216359) (lf 114912858284177) (lf 3424565) (lf 30239724216359)) (node (lf 11745419407) (lf 1008925627905638600) (lf 3309935) (lf 11745419407))) (node (node (lf 95117487743109) (lf 8523341879) (lf 15906676941) (lf 95117487743109)) (node (lf 14698127515) (lf 12101532526851584983048) (lf 17114816703) (lf 14698127515)) (node (lf 127005875364007) (lf 5704933395) (lf 3547567) (lf 127005875364007)) (node (lf 3557187603) (lf 123709890928797) (lf 3359103) (lf 3557187603)))) (node (node (node (lf 1597575) (lf 846777897163571348) (lf 15504023779) (lf 1925283)) (node (lf 10403111059) (lf 1613893) (lf 1007667) (lf 10403111059)) (node (lf 122058542596238) (lf 1794243) (lf 3326217) (lf 122058542596238)) (node (lf 1433773) (lf 990910679573217428) (lf 3490133) (lf 1433773))) (node (node (lf 4764803079) (lf 9076653869361651925142) (lf 13208364209916567371846) (lf 15302418532)) (node (lf 99516339626117) (lf 125907840311429) (lf 17114800375) (lf 99516339626117)) (node (lf 99517413531813) (lf 7449862223) (lf 3408169) (lf 99517413531813)) (node (lf 15906349229) (lf 9076798002144061472918) (lf 3506533) (lf 15906349229))) (node (node (lf 40134925950981) (lf 12819325083) (lf 893035) (lf 1925344)) (node (lf 12282159239) (lf 118210990497927) (lf 16846119099) (lf 12282159239)) (node (lf 56627600613383) (lf 14027432137) (lf 3408183) (lf 56627600613383)) (node (lf 1450033) (lf 14832853203) (lf 3391859) (lf 1450033))) (node (node (lf 112711552868493) (lf 12819325111) (lf 69826438291535) (lf 112711552868493)) (node (lf 103914386186381) (lf 110514274869385) (lf 2040033) (lf 103914386186381)) (node (lf 8486322024707295297670) (lf 14295916691) (lf 3375433) (lf 8486322024707295297670)) (node (lf 12550840499) (lf 1826911) (lf 3506559) (lf 12550840499)))) (node (node (node (lf 1409359877) (lf 1499191) (lf 13134568226422340206628) (lf 15033761832)) (node (lf 1220629) (lf 46734143692805) (lf 1666398938913718322) (lf 1220629)) (node (lf 1351843) (lf 14027432133) (lf 3473689) (lf 1351843)) (node (lf 1925295) (lf 1761367) (lf 3424599) (lf 1925295))) (node (node (lf 13355786375) (lf 101717107974313) (lf 1108016365720846534) (lf 17047249022)) (node (lf 810733704834072708) (lf 8412670172895966150788) (lf 17114783927) (lf 810733704834072708)) (node (lf 125906229469349) (lf 14966972615) (lf 3195179) (lf 125906229469349)) (node (lf 4228259887) (lf 136903762043093) (lf 3457383) (lf 4228259887))) (node (node (lf 110510650499207) (lf 9224227824150620029082) (lf 1941739) (lf 16644866148)) (node (lf 963870385950048390) (lf 127007486173319) (lf 3113082) (lf 963870385950048390)) (node (lf 88859811084653856798556166) (lf 14027432081) (lf 3522871) (lf 88859811084653856798556166)) (node (lf 11879702673) (lf 14967070875) (lf 3187075) (lf 11879702673))) (node (node (lf 11745239183) (lf 17114325175) (lf 16040911023) (lf 11745239183)) (node (lf 990878240020267148) (lf 7969930299079227113608) (lf 3195139) (lf 990878240020267148)) (node (lf 10920940892388331929608) (lf 8043744303020015894674) (lf 3539273) (lf 10920940892388331929608)) (node (lf 12550824083) (lf 123710025195735) (lf 12080873524) (lf 12550824083)))) (node (node (node (lf 11074084997) (lf 1396146124410372118) (lf 129757741859012) (lf 139650057355316)) (node (lf 3556941829) (lf 97926681079912863791333380) (lf 2023603) (lf 3556941829)) (node (lf 1351717) (lf 13758931085) (lf 3195163) (lf 1351717)) (node (lf 7315267629) (lf 1540282755446259734) (lf 3211615) (lf 7315267629))) (node (node (lf 13355901063) (lf 101717040857256) (lf 1108016365720617126) (lf 139651399532616)) (node (lf 5838659603) (lf 47833655336967) (lf 16711884985) (lf 5838659603)) (node (lf 125906229436549) (lf 8781650092566125265038) (lf 3211569) (lf 125906229436549)) (node (lf 7449600047) (lf 123709622493385) (lf 3228009) (lf 7449600047))) (node (node (lf 110512261111941) (lf 103916332548252) (lf 1941613) (lf 2031851)) (node (lf 153933104447496) (lf 8486466157489704943750) (lf 1720444884832075870) (lf 153933104447496)) (node (lf 127005338443943) (lf 15101206673) (lf 3375425) (lf 127005338443943)) (node (lf 11879653521) (lf 123709890978005) (lf 3416479) (lf 11879653521))) (node (node (lf 936845489248256140) (lf 565315) (lf 1958097) (lf 936845489248256140)) (node (lf 990895282651824268) (lf 972891882211803272) (lf 3293443) (lf 990895282651824268)) (node (lf 101716168319113) (lf 1531270608053633044) (lf 3293515) (lf 101716168319113)) (node (lf 169328347856916) (lf 15101321423) (lf 17046929534) (lf 169328347856916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8ca331c2bd0731 0x852115c22b093e 0x4ee057813b04b6 0x852119c1ed045d) (w 0x138a332c0af026a 0xd8c1cd4667898a 0x134c246837a8cd3 0x19b62ef85a88cd7)) (q (w 0x15bc337c5e90b25 0x111c173839f0ce3 0x17a42a64673857a 0x19de2ef85dc8ceb) (w 0x3f618f831b01f9 0x19e624f84a90871 0x87233dc66f0a25 0x17b42aa84e3091e))) (q (q (w 0x165c2cd85070a12 0x19fe24a839a8cfb 0xdf2340c4a3071d 0x17a42f3468386c6) (w 0xeba343c5db0d0b 0xb1c1d4c3a9093a 0xa9c1c843af87f6 0x10ba345c0b50d13)) (q (w 0x17a42c3442f881a 0x17642bd468d8b26 0x14342e684968d1f 0x1a462ea85468b9b) (w 0x16662db85cb0b31 0x10622dbc6750a85 0x9dc11746938922 0x177c2c44695896e)))) (q (q (q (w 0x150e28685428d2f 0x162a34cc2cd0759 0xa841c6469b8baa 0x1a7e16783a88d3b) (w 0x10a350c26709c5 0x176428f404382ca 0x1a8e097819a8a3f 0xe52352c49f041d)) (q (w 0x12d426046a78542 0x14ec2d1857e8d53 0x83a355c18d0606 0x4bc10a46ad83e2) (w 0x634281853c8d5f 0x1ac61b5838e8a7b 0xbf2359c4930831 0x66a35ac2fb062e))) (q (q (w 0x177c2a246b78346 0x184c31a80148a8b 0x163c2d285488c6b 0x16b42e5858c8d73) (w 0x1af620c837f0d77 0x8aa35fc2cf0759 0x9c40cd46c182b6 0x1b0e2d2858e84e3)) (q (w 0x632362c5e90b65 0x5940c4453b8a76 0xdd407483dc8d8f 0x1b2625e823081d3) (w 0x7fc348c6910bc1 0x1b362ea85e08d97 0x135a348c69109ad 0xf4425646cf898a))))) (q (q (q (q (w 0x1b4e1f586a68da3 0x6541ea84e509a1 0x19d42ed4197832e 0x131413384d70436) (w 0x1b56133821a89cb 0x108a1ebc3d70809 0x133c2564405854a 0x1b661a782fe8daf)) (q (w 0x1a3c2e146db8542 0x135a2e1c4730606 0x8fc26046dd8bb6 0x17542cb46df8962) (w 0xe64370c5ed0b2f 0x15ce2ea85728dc7 0x15462f685d50aa1 0x13e2372c4e30436))) (q (q (w 0x429c86e78ba6 0x4373857c8dd3 0x177426b46e78606 0x1a8c10846eb8a0a) (w 0x1bb60f181fc8d47 0x62a377c1ed0421 0x78c10d46f180b6 0x1bd609384188de7)) (q (w 0x43c084824f04f1 0x14062818500849f 0x62a281c1f10129 0x8f409b8421090a) (w 0xdec24684d68def 0x177628285890bba 0x16a41bd84910829 0x66a282c5050b12)))) (q (q (q (w 0x844107826f034e 0x12b22c4c1ed0466 0x16942cd45a983e6 0xbfa37dc5550df3) (w 0x2a435646fd80ba 0x1bfe0f9819a8d5b 0xe62380c467083d 0x5ec0b5470386c6)) (q (w 0x1bec10f417b8382 0x146e285851a8e0b 0xdea383c4010755 0x1a6c2f04709852a) (w 0xa3c26983810e17 0x1c36210842308be 0x123626b848d06f9 0x141c28485e10b1e))) (q (q (w 0x2284c5470a92 0xdf227cc4fb09f2 0x178424a85070b16 0x13ee28484d703fe) (w 0x42a2a3c44905cd 0xdc436b458f81ca 0x151e02885468e1f 0x162c28385e109ad)) (q (w 0x13ee05184fa8a0f 0x8ba18ac31509a5 0x162e08c81670dfe 0x14ca37fc1ed0419) (w 0x142c2ab45338a16 0x1c460af819a8aaf 0x632285c50b0a95 0x8e4377454b8dd2)))))) (q (q (q (q (q (w 0x123c28481fe8dd3 0x187a27dc4fb0146 0x14e40c6450989d6 0x187e249821a8a73) (w 0x134c389c70b06f9 0xb9a38ac48f092a 0x15f4181471780a2 0x96c12c819a8afb)) (q (w 0x129412686a28e33 0x39c1ee46a388ba 0x1c76013820e8e37 0x80238fc1a7041d) (w 0x172c2ba47218146 0x28c2fb45178a2e 0x1b5424786a08aeb 0x1436286854d0bce))) (q (q (w 0x8ca2a6c2390dfd 0x123c27145f78472 0x1c9634b85148e47 0x13ce27a84f30001) (w 0xe7227ac5cb0a61 0x142c39045318e0a 0x1c8624784d68e0b 0x13020bdc11902f5)) (q (w 0xac421147278786 0x49c22481748e53 0x1cb6035807e8e57 0x1472397c72103fd) (w 0x77403f451d8bae 0x1cce15883948e63 0x12b239ac0510e55 0x25239bc36f03ea)))) (q (q (q (w 0x1cba39cc0ab01c6 0x14b22a4c5e30a92 0x39c07c472f8bd2 0x1cf61b583aa8e77) (w 0x94e12a82530959 0x956181868f0b3d 0xe72125c24b04b9 0x1a3e111859f8df6)) (q (w 0x98a37dc1a704c1 0x7fa12fc25f0326 0xff420442638b6e 0x108c18e84208b6f) (w 0x1d0627786528e7f 0x169a3a1c36b0721 0x13ac3a045e98bd2 0x32407581108e8b))) (q (q (w 0xedc26040eb84de 0x1d2603b80808e8f 0x10f23a5c5d50bd9 0x16aa3a6c4b1081e) (w 0x1532366c4d50d9a 0xe9a38ec1ed0e3a 0xeb23a7c37107ee 0x1d4625e80cd06e6)) (q (w 0x1d4e334868d06f9 0x1c4e262871309ad 0x1d5601f80410461 0x1d5e23784710d55) (w 0x10e2338c67105cd 0x1a341ce4759881e 0x1d6e1b182bd0d06 0x124c2d285b90865))))) (q (q (q (q (w 0x166e1ce868f0b36 0x16aa26cc70b09b1 0x1aec20a45ab8baa 0x150e2a185e68b73) (w 0x16ca2f3c74b0b69 0x1b3420d45b38e5e 0x16b62e585ac8d1f 0x1bea2e5c4b10981)) (q (w 0x1aee108820f048e 0x95a37dc1670459 0xecc39e472f81ca 0x7400f82148e7b) (w 0x10642f485928e97 0x103415e8295073a 0x70e0e186b68b27 0xdea2f4c0370879))) (q (q (w 0x12a410644d989b2 0x1d7625482108d6f 0x10f2280c5010001 0x8c23afc40f0972) (w 0x1dc087476182d2 0x1d9603a80808ec7 0x982138c27504e1 0x4fc1084767832a)) (q (w 0x8cc0e282308ed3 0x1034218476b83da 0x1dbe25d82328edb 0x8423b8c2d105f9) (w 0x13b4330471f8e3e 0x1dd612684ac8ee7 0x43a2b2c5670ac9 0x159e139822b038e)))) (q (q (q (w 0x20a3bbc2710465 0x8c07f477986be 0xaf420684328ef7 0x16263b585888efb) (w 0xcfa3bbc4b70eed 0xe403d477f80f2 0xc05c4039806a 0x1e0e01e822c8f03)) (q (w 0x107a2dac5d50b69 0x10da2eac4670546 0xd8c3a94785881e 0x1e1e26284e08ea7) (w 0x45c01181a90285 0x7e608d81f88f13 0x11ea22ec45d09a1 0xa2416f445988b2))) (q (q (w 0xb7614482dc85bf 0xb6a208c28d0821 0xa2c1bb42db8512 0xade14382b686ef) (w 0xad2159c2870565 0xee41d742b5850e 0x5ae08c816a875f 0x5b20b7c11902dd)) (q (w 0x115c235416d8232 0x50e08b814288af 0x17da0a0c1170281 0x12cc3a3446b896a) (w 0x70e08b81c288f7 0x562232c44f08c9 0x4540ab4159822a 0x55e13f829e822b))))))) (q (q (q (q (q (q (w 0x11ca14fc2810589 0x44c09642c588a2 0x4b611c871c8227 0x1aa2239c4430ef9) (w 0x12ec2c544d18476 0x17de22887568b17 0x227fc4ff0001 0x13f400044f789ee)) (q (w 0x13f629a818c8003 0x9120c6c5370319 0x156c12245358ab2 0x14de2bc8302848b) (w 0xc0a2acc57b0605 0x1604181455b8afe 0x15e62e784968607 0x14d224bc5d1092d))) (q (q (w 0x177c2bc45358bbe 0x14662d285188af3 0x14da27ec5d709f9 0x176427b45378bae) (w 0x6362ec818c89ef 0x149a2acc5d90ab1 0x174c2b545278ba6 0x15ee2e985be8ad7)) (q (w 0x1682000c5c50001 0x168c27f457f8b46 0x156e2d1855a89ff 0x14aa290c55d0a41) (w 0x1574287452b8aba 0xc2e18580148a1f 0x52145c28b0029 0xa2400a4287850e)))) (q (q (q (w 0xa3614680148513 0x52183c3070029 0x18bc00a430f861e 0x160631480148abb) (w 0x522d0c6370029 0x18b400a45a38c62 0x4e0098310802b 0xc422d2c6030621)) (q (w 0x3c18840098012 0xc4630785a4801f 0xa32208c11d0821 0x182c2ae428d823a) (w 0x160630285808abb 0x168a2d0c6150b41 0x182400a45a38c1a 0x162e2c5822a802b))) (q (q (w 0x7f2221c4430b25 0x152a2c9c1270d66 0x7fc09281e703ca 0xa9417f41258406) (w 0x7c0a145a586b2 0x164a2dfc2110e3e 0x18d22c9c5450cda 0x197c004800f0026)) (q (w 0x173e25d843c8b8b 0x155c10e45d182c6 0x8b22ebc5f10ba7 0x98410745d98d76) (w 0x133625284cd0e3e 0x177e0f681350421 0x10e2301c67d0cd1 0x78410e460582c6))))) (q (q (q (q (w 0x183e013820c8c17 0x18561b383650dcd 0x5260a4814f0a95 0x252042c08501c1) (w 0x38c0f883730196 0x7ac10e454b8152 0x125410e4629817a 0x600085108c5b)) (q (w 0xe3a288c14d0865 0x2d41c7462f8166 0x14414a82ea8c63 0x19402e80828c6f) (w 0x1ace02b87648d53 0xad234fc0d10d3d 0x3fc1c9831f004a 0x34435f46bb8166))) (q (q (w 0x1b9e26384d68d7f 0x1ace35486b30c69 0x1c760db81b909c1 0x105a2c1c5370b05) (w 0x6d4110445388a6 0xa6c28241b7836e 0x4053450588c2 0x29e02882e88003)) (q (w 0x1352229c44f08a5 0xac143474788c6 0x6600c81748eaf 0x1d96094804d02f1) (w 0x1df61b583b50d31 0x13823abc1170ead 0xc6c1f6478b8996 0xd2c03f478d8722)))) (q (q (q (w 0xb4c19f478f80f2 0x100c03c834b08ea 0x1e460098288867f 0x10e23c9c5c90589) (w 0x1b3a3cac47702ce 0x19dc36747978bca 0x13c23cdc5610f33 0x3541d644f189ba)) (q (w 0xdea3cec4bd059e 0xa64173479f86ca 0x1e8e0a681748f43 0x1e961a2834f0b89) (w 0xe3c1c8831b0569 0x1ea600280ad0f4f 0x1eae03c834b00f9 0x10fa3d6c46109a5))) (q (q (w 0x118c34747af88ee 0x2415a468f8246 0x1ec61c783910636 0x8322ddc5570b75) (w 0x8423d9c11b022e 0xb3c3c844a5894a 0x1e2407a4791858e 0x75c03f47898426)) (q (w 0x157c33a821c8f6b 0x1ee61b5868a8f6f 0x1eee1638403074d 0xb3c3dec05705f9) (w 0x10dc0e4816a859f 0xd7417e41c9887a 0x116c20847bf80ae 0xbf401082f48823)))))) (q (q (q (q (q (w 0x1f0615b82f488b7 0xe423e1c6750441 0x183c10747c5815a 0xf461e8845c8c1f) (w 0x137a3e3c3730515 0x1b407f47c9898a 0x75c03b807e8f97 0x1bee13986fa8f9b)) (q (w 0x1f3e0598719041d 0x84a3e8c07500f5 0x118420a47d383e2 0x1b0c1bd44158526) (w 0xa6c33545af8b5e 0x19ae33b869708c2 0x6e040801b00fd 0x8b226cc46109b1))) (q (q (w 0x11b421847d582b6 0x135c261848b09d2 0x130e26e87448917 0x139e273825108b9) (w 0x1d82274c5790bd5 0xd42f447618976 0x1f5e3ae84228bd3 0x55e279856902ad)) (q (w 0x15a6234813d0841 0x107a3ecc40f0841 0x70403d47db881e 0x1f760b5807b80ee) (w 0x1d323efc36b0759 0x1e0c23547e182d2 0x10ca3c1c1ed096a 0xb3417a47e38b32)))) (q (q (q (w 0xef426047e5877a 0x1fa614a86bc8fcf 0x1382358c3b30d61 0x2bc3b445e78bce) (w 0x1fb606a87de8fd7 0x12b23f7c0c50739 0x78c0ff47f1881e 0xe34014838e8fe7)) (q (w 0xbfc24184248feb 0x1fe6277862a8fef 0x1fee05882a70729 0xeb23fec2c9086d) (w 0x6ac0a047ff8972 0x1a6625c86989003 0x1f02401c2a50721 0x9fc37a47c188b6))) (q (q (w 0x142c2d84285850a 0xeac19b83ac8deb 0x12cc1db83aa900b 0xe3c18d8390900f) (w 0x202e0ef81889013 0x12223c6c78d071d 0x1314350480d88ee 0x20462778632901f)) (q (w 0x204e1d3803f0755 0xb5606882d50751 0x12cc1b583b71025 0x20560ef81849027) (w 0xea41998371001d 0xef417e86b5075a 0xeb601a803d0966 0xbfa40bc2b30845))))) (q (q (q (q (w 0xff434f4819868a 0xd361a684089037 0x108a40ec36f071d 0xffc204481f881e) (w 0x208e1f484089043 0x10f2412c2670439 0xb3425981c9075a 0x2046408862a875b)) (q (w 0x20a413c3890421 0x1c1a414c35700da 0xdc41d5470786e2 0x108c400841e86e3) (w 0x8d2415c4a71003 0x11f420f482d897a 0x20c60b18230905f 0x562419c47d0841))) (q (q (w 0x6a40a045278a4e 0x20d623484208353 0x1bba41bc237041d 0x108a377c237026e) (w 0xb643e348398712 0x1f1e25c83a90756 0x10e16c80750085 0x20ee1f4806d01ed)) (q (w 0x20f609b81ef0419 0x20fe0af81d50311 0x16a23bec4b90ef9 0x9b435545a98976) (w 0xac0a0484184d6 0xd1e1a3877e9087 0x27604e80a50a01 0x22e045820503f1)))) (q (q (q (w 0x296013801d0301 0x16c09881d90309 0x7e61f2869c8303 0x292102c3630885) (w 0xa3c21240a5834a 0x110e1da87b8834b 0x56c34ec2730455 0x1d660b387588f73)) (q (w 0x84237dc4bb0df5 0x4fc15948458956 0xdac1da8802908f 0x10e02a80429093) (w 0x1382303c4ef0c0d 0xaca425c2670aa2 0x57c3d7484d863a 0x181e30386108f5f))) (q (q (w 0x184621c833905b5 0x1e5a3acc4bb0eb1 0xd6c354484f8a16 0x1e0e11c87828d53) (w 0x206a403c36b100d 0xefc2d2481b8772 0x214611b85de8b4b 0x1fc23f3c4b10fcd)) (q (w 0x12f43f647f18962 0x10e06880428fdb 0x10fa31bc4490c6d 0x1ea221dc43b0936) (w 0x1842fa443f86de 0x16431a47a98c32 0xc7c07d48538c32 0x11c0ba48558636)))))))) (q (q (q (q (q (q (q (w 0x181c0ab414f829e 0x1ae635c820282af 0x106233dc67b0fdd 0x1d6a37ac2010dea) (w 0x187c2184857818a 0x216606280de8c3f 0xe721cdc0bf0735 0x55c1bd485b857a)) (q (w 0x1a5c18a837a82af 0x674089485d8cee 0x6760f688368227 0x99c0f187b704f9) (w 0xcc01b83a88f6f 0x12e4166874e906f 0x15b62b6829e8e9f 0x181c1f883f30d55))) (q (q (w 0xd541a4800890bf 0x218625383928693 0x4922fbc6070bed 0x181c0a441258c0e) (w 0x13ce30384f28293 0x185227bc60709ed 0x181c28046158c0e 0x13e630384f88a03)) (q (w 0x14ea27fc60709fd 0x181c29e453b8c0e 0x14e630385388a7b 0x63227ec60709f9) (w 0x181c355418d8c0e 0x630380008d57 0x272420c6071081 0xa9c17d409d8c0e)))) (q (q (q (w 0x13fc29481148c0f 0x181620786048a53 0x1df416682270875 0x68c24447e78fce) (w 0x10343f441a38356 0x12bc258865a8357 0x240078014895f 0xc0a3f4c64f0026)) (q (w 0x7c0c148638a02 0x6bc07f48658312 0x46438848678362 0x1bfa434c43b0e23) (w 0x6e416246ff846e 0x21b6148886290d7 0x872418c4bb1061 0x1102437c1e3018a))) (q (q (w 0x12ec3024441828a 0x21c601b82da8c0b 0x21ce21c8041086d 0x21d62be856b053d) (w 0x15b243bc5f709c1 0x14f43c9456d8a02 0x1084421841e8a7b 0x193e277864e8f27)) (q (w 0xee01f803b049d 0x93e01480890511 0xbe2421c62d0fdd 0x41407c4879890e) (w 0x21ee24f820c820b 0x175a43ec05102f1 0x314407867d0cfe 0x1c2c38445d784ce))))) (q (q (q (q (w 0x7f233fc4d30cfb 0xa541bf470b824e 0x22060f281fc90ff 0xf9c1fe83b30811) (w 0x1e7e14a879e8767 0x5e227ec4fd0b81 0xd02091c12303a2 0xc9e19381d18b06)) (q (w 0xdbc0fa80c90e71 0x16de1dc85b68b07 0x13e239cc35b0811 0x1352441c5390296) (w 0x99429d4885898e 0xd8c42e488784d2 0x1cce05887329113 0x5ce13e81730de5))) (q (q (w 0x6ee0dd81bf0861 0x1a4a218c0210565 0x193c32f4693852a 0x11c06180de8c9f) (w 0x1bce14d837a8cbf 0xfcc1cc832d0f91 0xbe41ac83c8865b 0x6d40ac439985f6)) (q (w 0x37a0acc17502f2 0x99c27043c9808e 0x5d408981769117 0x131444483028227) (w 0x14a0bbc3f107e6 0xd6417a402f805e 0x149e293853880a7 0x6229cc1690879)))) (q (q (q (w 0x14940ac4017802e 0x223609082028033 0x5e2264c4c90605 0x123c269488f833e) (w 0x8e01181a89123 0x12e15f804b05cd 0x162a0cdc64f0335 0x193c2c441a98c9e)) (q (w 0x162e32787188b13 0x9c20e1c64f0385 0x193c3bb42718c9e 0x2632780088e33) (w 0x4a007c64f001d 0x193c3d840138c9e 0x1ec632787ce8eef 0xeb23c8c64f0f21))) (q (q (w 0x193c1a443ad8c9e 0x1f3e32788688693 0x1732327c64f0e21 0x8aa2e6c4c703d2) (w 0x3c2d14711819e 0xe72434c0090026 0xca417148938572 0x1a3442d42e38656)) (q (w 0x1a3609b87d68653 0x136a099c1331069 0x105a3ebc42508be 0x123c0fe4895881a) (w 0xafc1ce489789ae 0x46c08b82109133 0x31e06388989137 0x1aba44cc137103d)))))) (q (q (q (q (q (w 0x9d613a82710b16 0x1abe0ea81db0335 0x66a44ec1370dfd 0x1bfa44fc27304de) (w 0xa7427c46ff825e 0x20c425485d089f3 0x228e0b087109143 0x622360c89f0d81)) (q (w 0x6f408a48a58d5e 0x21b614b886c822b 0x229e06480cf0029 0x22a604d80a10a01) (w 0x22920dfc1bf0589 0x228441882f103e6 0x6840fe48a182c6 0x1384435827c8343))) (q (q (w 0x227c2c7819a90d7 0x229638e827c8b1f 0x183608d88310c19 0x17620cec58b0339) (w 0x1ba430945d983da 0x1f52300c1170c02 0x83c38f858b113e 0x18d23eac1ed096a)) (q (w 0x8ca418c0cf0192 0x85409786a5113e 0x1f5441885670b16 0x166423945678bbe) (w 0x13bc30e459990b6 0x18041f785671157 0x184421e48ad812e 0x22be1e284c08c23)))) (q (q (q (w 0x16042ae85990b45 0x33c064814502c6 0x176445781350176 0x17f425a86e90b12) (w 0x180445685750dde 0x17e22bac363012e 0x15d4328861b0faa 0x6722bac0970c02)) (q (w 0x12dc13a822d02b6 0x6763ea81ed0cc2 0x41213ac5090c39 0x4163b582330b16) (w 0x1a9438f86c10b15 0xfe42e283e9020a 0x177c2b3883107fe 0x25c32881ed0c02))) (q (q (w 0x18043ea41058bfa 0x19a43cc85948a13 0x12d430085890176 0x4162ba8105012e) (w 0x416082861b1156 0x104425680910515 0x1e0c11681630acf 0x17fc266871904e2)) (q (w 0x12d4374871f026a 0x7b4377819d0bfa 0xf1c260419d812e 0x4140ce8274899b) (w 0x1bfa082c0970c02 0x676139889f0b16 0x41413ac3630e25 0x1b142f1848a8aeb))))) (q (q (q (q (w 0x1d4c2c386c307de 0x58c32c836306fa 0x2ec13b822d028a 0x198434a84b703da) (w 0x122e0f681050aea 0x162c0ad819d0459 0x5225bc4b503da 0x2a425b800d09de)) (q (w 0x22bc45344b7815e 0x58c2d181ab0b02 0x33c44f855d045a 0x7b408f84b506c6) (w 0x153444e87b3025e 0x142405480af096e 0x6720d5c48b020a 0x6ac23582310232))) (q (q (w 0x67624584b503da 0x159a0d5c4810875 0x12de0ad81630d46 0x29611480a5113d) (w 0x12d425b84b50bb1 0x4d40f6820f0dde 0x70c0c442298dd2 0x1e0c0b08033048e)) (q (w 0x1804374820f0452 0x29405c422983da 0x4bc13840a5810e 0x294096854d0b42) (w 0x21c25a81ed045a 0x2e61bc80b8814b 0xe740c582b910f1 0x1d6c2c3863f0cde)))) (q (q (q (w 0x13ac1b1865b06fa 0x82c05c801d0052 0x2940b180870176 0x6742ba81050452) (w 0x2e2052c3790916 0x8a404380a5025a 0x1e02052c48b033a 0x9843d940b9810e)) (q (w 0x2e405281910332 0x67424583790452 0x11ac13b85fe814b 0x122c0ce8575014a) (w 0x2e6455861a814b 0x13bc1e340a5814a 0x22844388188820b 0x73419c819b03b6))) (q (q (w 0x8ac33c85d10982 0x12d411881f30952 0x8ec11b861c8323 0x1b3a052c0a50333) (w 0xcc06b419d8cfa 0x82e10a8187010e 0x1be41bf80c71151 0x153c2aa869702ee)) (q (w 0x214c0c4422986c6 0x39404782378d5e 0x202a130c61302e2 0x3e4190807300c2) (w 0x432039c26101ea 0x1af2138c1c7038a 0x834107811f012e 0xd8c0ce863c84ef))))))) (q (q (q (q (q (q (w 0x7543d48188833b 0xc8630981710b16 0xbe4245c855056d 0x21c06b8853007e) (w 0x82c130812f00e6 0x5c41ac83210cca 0x1ce209839706f2 0x23c10782710b15)) (q (w 0xf406b81f1010e 0x184c2eb83ef00e6 0x17f43138397033a 0x10e2039c0a50ca2) (w 0xf842e2408f88ee 0x19bc449843a81af 0x106432c85a708ee 0xd8c0c1811f040a))) (q (q (w 0x184c2c581d5052a 0x784249814504ee 0x175c114821d0442 0xd8c31e8295018a) (w 0x714087419d84ce 0x162c19081c7838e 0x38c11b420b8c26 0x8de309817101ca)) (q (w 0x18d401d848b0731 0x7bc10780a910a6 0x42408581cb04f2 0xde43328171046e) (w 0x82c26e8413072e 0xee31385d707de 0x22a40f584f906fd 0xd8c20682c30af2)))) (q (q (q (w 0x1ab431a41cb8d2e 0xe740e5865902ca 0x14140bb86f90afa 0x514110854f0aaa) (w 0xfcc10586650076 0x3142eb83ef07e2 0x13144088363033a 0x1cc052862704ce)) (q (w 0x1fba01dc7730bfa 0xec32840738fc6 0x6761ff85c48077 0x72e1b183290e11) (w 0x166c15e87a90c79 0x8de13387728417 0x51432786590416 0x96c0ea818b0306))) (q (q (w 0x184c0b8858b04b2 0x60c01a86348417 0x199435780a90316 0x184c105883d042a) (w 0x1a5c341420b826e 0x82c2fe42618a9e 0x194432b862706c6 0xec0528627018a)) (q (w 0x82e0f0820c8077 0xea138c67d09ad 0x1a1c407427789de 0x13ac329427989ae) (w 0xca642684208643 0x18e21ccc5af0831 0x9dc266439d89de 0x122e01d839706f2))))) (q (q (q (q (w 0x195225bc2bd0fdd 0x25c31d862310ae 0x188425b864a899b 0xa541bf85870cde) (w 0x9dc31c84b106c6 0x12c41088097099a 0xec052848b093e 0x12de45483028917)) (q (w 0x872266c4930ba5 0xbc3f744f98a9e 0x31428c86f901be 0xc0c14d8398805f) (w 0x12433845099152 0x6cc29480c7057e 0x8740f0820f0b16 0x3141b182290442))) (q (q (w 0x189420683988093 0x175a1ccc29506c6 0x2842fd82670092 0x88a024c0970136) (w 0x210429584e1022a 0xfc423184610606 0x1fbc334841b0576 0x19bc34285ad018e)) (q (w 0x161c2c684930aae 0x1241bf86bd0b22 0x31410284af098a 0x45c40883630732) (w 0x130414a84b1023e 0x122c01d80a502e2 0xde41cb8277078e 0x9dc32482770c72)))) (q (q (q (w 0x1084014884c8093 0x127c10881158846 0x41426042058936 0xde40248137040a) (w 0x166a024c03b072e 0x1e2a102c2c302aa 0x88e26581e909d2 0x1eba13cc4c504f1)) (q (w 0x66a1ccc83f05e2 0x83c10a81ef025e 0x172a245c58b0837 0x182a1ccc4b10732) (w 0x47c0bb82110a9e 0x103410285091152 0x180c1f883f306c6 0x192a0bbc097018a))) (q (q (w 0x17e424581770732 0x18a20bbc609012e 0xbe280802f0aaa 0x99c324817704e9) (w 0x12405288110c42 0x9dc19082770076 0xbcc37b41778076 0x130409b868d0eba)) (q (w 0x9d609b8211093e 0x57410f858b0415 0x5402c8187028a 0x9842fc80a9015e) (w 0x25c3108609018a 0x29413a84ef026e 0xee0bb803b0092 0x99c2eb82290441)))))) (q (q (q (q (q (w 0xfa40094049818a 0xec455417787c2 0x82e2dc837a830f 0xee01d81870c35) (w 0x61e06281cb0c79 0x118434285cd10ed 0xdec105858708c6 0xba0e5c4c5081a)) (q (w 0xa74181850f1152 0x61c17081cb0536 0x81430183f107e6 0x20441b18267018a) (w 0x8f4052862702e2 0x5443e1402f8076 0x138443582c50abe 0xc43f7418784ce))) (q (q (w 0x17b42ab85970442 0x131428340318be2 0x131406281868397 0x156c45485c70062) (w 0xdec1be829b0606 0xfcc40883630396 0x314133860307e2 0xec11e80a50c4e)) (q (w 0xec11e8657005e 0xc62768650805f 0xbc11e81878cc2 0x10c40c2402f8076) (w 0x120c2438353084a 0x20520e5c3cb0812 0x5140b885f50f52 0x1dca102c5570442)))) (q (q (q (w 0x694024420b8bae 0x102433081450906 0xb841e584ed0396 0x18d2024c379072e) (w 0x6c02a80f30fa6 0x77c03c808100fe 0x196203fc0970bea 0x1fc386875b081e)) (q (w 0xf841f484c50b8a 0x13b40248661080e 0xfbc2fe8137018a 0x189c408823d0ca2) (w 0x1944313820b047a 0xa3c3eb4049847a 0x8142c885e506f6 0x8f40628363026e))) (q (q (w 0x1fc133818680ff 0x8f431380490c7a 0xbe01d80a5005e 0x2e201dc6710fdd) (w 0xfa406b402f805e 0x119c15184248093 0x66c327808e80ff 0x203c3708702814b)) (q (w 0x229206bc3f30576 0x11b421d41a584d2 0x8160b181908397 0x218a105c0e30c69) (w 0x58c3084229857e 0x9de28a80de84eb 0xa2214ec5e70ed9 0x13f423242bb8eaa))))) (q (q (q (q (w 0x33c25a8274858b 0xd4e07380f684eb 0xe6608b81190305 0x58c2e882f10311) (w 0x72e15c81ca85e3 0x66a203c1e31049 0x12a40f98431811e 0x121e25d889f046a)) (q (w 0x14c2102c23b0409 0x10e421b81450572 0xae40a2874c8917 0x9fe13f886c895f) (w 0x10ea274c88d0249 0x4fc21144fd88ea 0xf421e45078552 0xaa409c881e807b))) (q (q (w 0x13f616484fc8a13 0x1ff2287c1d70e91 0x111444a452988ea 0x72e0a281ca8a57) (w 0x6a22aec7950335 0xf641bb41a9913e 0x1c8c0ff43d98126 0x157c2b086850a8a)) (q (w 0xf6412b456184fa 0x1d3a2b3c1f30b52 0x12ec3ca45758772 0xa0e14186148af3) (w 0x106a2b6c2810ad9 0x226c2c4441b8f66 0xa0614088748b03 0x55a111c26b0445)))) (q (q (q (w 0x14442c41578506 0x162627786208507 0x6722c6c0651061 0x1d8c2c7419d87f2) (w 0x16ec2194599913e 0x1cc24985308867 0xc5c1594073818a 0xd0c410459b85da)) (q (w 0x20fc43887ce8687 0xa322d0c19508ee 0x168e00780130012 0xac439480270729) (w 0x46c08c82308b4f 0x1f208dc4bb0352 0x40607381010692 0x6a61ff8079021d))) (q (q (w 0x1e408783330101 0x8ec30681908667 0x17420c8c163084e 0x4021a4c28d0512) (w 0x4c143410180ca 0xac41558311001e 0xba4149822887ff 0x13dc00c422985d6)) (q (w 0x3a607480128033 0xad4012802100f9 0x1f603a807c8527 0xbae18b8335001d) (w 0x43a18bc36d0719 0x1dc199810707ae 0x11cc2d9872a8667 0x87c2488432866b))))))))) (q (q (q (q (q (q (q (q (w 0x1ce03984950a62 0x112409482990831 0xaf40628072843f 0x21c05b4073829a) (w 0x98e131886e87af 0x1ca20cc3110515 0x75c0cd4073888e 0x80e04b82028867)) (q (w 0x137a239c1d71019 0x75c19941bf837e 0xbe615282f88667 0x14c608b811d0809) (w 0x101a2d6c2bd0e2d 0xdc17a45af818a 0x33c11a403785fe 0xd141a780088b67))) (q (q (w 0xe6e1b4839a8b73 0xb6a2e3c17f05fd 0x173621b84390082 0x1af22d9c1690b65) (w 0x112414a86f5092a 0x1b3422945d3824e 0x114e22a844f024e 0x1e1222ac0b50ed1)) (q (w 0x13bc32e45d988ea 0x179e069873c8bbf 0x68a2efc5df0c99 0x63c182834f08b2) (w 0x11660a388828347 0x11d41d1875505b5 0x17ee21c843d0462 0x9b613681530539)))) (q (q (q (w 0x10e421b804102d5 0x126424f872e853b 0x1cac0da81788bff 0x14a0bcc12700a2) (w 0x4c00482870f22 0xe9a0dac3b9001e 0x3341434601894e 0x774041460381aa)) (q (w 0x12c43c2460b86ba 0x185625588088c1b 0x186e09f875d0e51 0xe9a30ec0b30d61) (w 0x1b72311c2890516 0x8e4260463b898a 0x193e27786408c7f 0x195643281db113d))) (q (q (w 0x21fa131c1e304c5 0x10f232dc5d30922 0x10e2332c119023a 0x34308467188fa) (w 0xfd2308c11d0232 0x19e63cf825584aa 0x19f608e81170841 0x1aaa1a6c3e90699)) (q (w 0x45c39f432b8656 0x28c32d4683823a 0x18761f3861c8cb7 0x722343c3b70721) (w 0xf0c1c6468d8962 0xa0c392887e8d2b 0x26427b46a386c6 0x1abe33b889689ef))))) (q (q (q (q (w 0x151433b87210e15 0x1abe2a286ae8d63 0x1a5c336869306f5 0x1af602a86c68d27) (w 0x1982360c2d30bb1 0xa9441546c78e82 0xfac3d580088dbb 0x1b7440146e187c6)) (q (w 0x1bbe2dc82fe8dbb 0x1a1a37fc36b0d0d 0x1a1e1b5802b004e 0x722381c0510f45) (w 0xf8c004403d807a 0xdbc3e2470987d6 0x1c4e1df84088e17 0x92e07b824b01fd))) (q (q (w 0x14a38bc40107fd 0x120c17f4053859a 0x1c861f1838e8e33 0xa9440184a70845) (w 0xf9c38947238786 0xdbc056838e8e27 0xc1418683ec8e4b 0x1e4416380088e57)) (q (w 0x34406586228e5f 0xc05b46238f8e 0x155c2da861e8e7f 0x179e25e85e68b6b) (w 0x11621ecc3d904a5 0x16d42f6461f83d2 0x5ea2dac4e10be2 0x1d2621b84390082)))) (q (q (q (w 0x94c25683db08b9 0x1b0625c86c087b7 0xe9a3a7c4670fb5 0x1d4e25983b706d6) (w 0x138a038c0710649 0xb643ff41bf837e 0x7d4066823089c7 0xb2c17c4755897a)) (q (w 0x21c14442f980b2 0x1d6e3a98813100e 0x1cfa38dc3e30e35 0x93c1ee473f8016) (w 0xf8c1a9424f871a 0x58c0c0848686a7 0xa9c301877c8303 0x9418f82b28ec7))) (q (q (w 0x10f4177881e804b 0x12c4207817d02fe 0xbbe04f84f682ff 0x1a615680690649) (w 0xab625d82d10a71 0x1b5a192c3750da1 0x89c28144f786ea 0x8d2281c1ed041e)) (q (w 0x12ec0b38759039a 0x4c2ea82da839b 0x103c2e783390da3 0x1b5e1ba83730016) (w 0x7b41238225041d 0x91e2948012844b 0x108c210831d0566 0x12ec2b3876f040e)))))) (q (q (q (q (q (w 0xdbc2518005081e 0x2461ba809106e6 0x24411286d70871 0x23620784bb011a) (w 0x8d419c80cd0da1 0x133c00585cf0872 0x7b404684ad04a2 0x91a048c4bb081e)) (q (w 0x4542118421063a 0x2b4043876f0412 0x133c12880910a06 0x2342568253049a) (w 0x2360f6840f0976 0x103c0b385690335 0x20d2048c08d0022 0x734118819b0412))) (q (q (w 0x23400881ed010e 0x89625d840f0122 0x4f421081af0425 0x2441128431048f) (w 0x103c25d8011011a 0xddc3ba408d83da 0x11a418682130336 0x141c21082db022a)) (q (w 0x5a41448003027e 0x10e421b87590232 0x2340f6840f0976 0x45415682868123) (w 0x4f412384230052 0xa604681ed081e 0xddc18482b3105d 0xfc11a8251095a)))) (q (q (q (w 0x12ec15681690b9e 0x24404681ed081e 0x894143882e844b 0x66c048808d081e) (w 0x4fc41942258052 0x896048840f044a 0xfc144850705b5 0x59c23c81cd0b9e)) (q (w 0x2340f6840f044a 0x45c41941cd8122 0x2462078091039a 0x3a0e6c5310c21) (w 0x12b41b683ff0e02 0xb6c01f823504a2 0x15a40cd81ed086a 0x2440e6840f0af2))) (q (q (w 0xa1a01fc4750976 0x20ba112c4230e52 0x10f40b482250eae 0x734046840f007e) (w 0x89201fc4bb0122 0x10dc0b48289027e 0x734046840f0872 0x20ba0e6c4bb0122)) (q (w 0x2440e6803f054a 0x11f421b403f881e 0x4fc3ab8289083e 0x12ec207808d044a) (w 0x464338867c8123 0x24625d840f0122 0x46625d82d90a71 0xa1c15784750011))))) (q (q (q (q (w 0xa40cd870f105e 0x10f421b866502ce 0x24404681ed0976 0x59e207803f0232) (w 0xabc004870f0ab9 0xa4144813f0846 0x24404681ed0976 0x59c169840f0232)) (q (w 0x1a0c40b4029807e 0xb340148007022e 0xfc08c809102ce 0x12ec2d94029881e) (w 0xe341f1873e807f 0x1f6a046c36d0722 0x70a048c323063e 0xa1c17d411783e6))) (q (q (w 0x67c26a41678512 0x1ae41bf419f84fa 0xf7c1f285c4839b 0x3142cf8220844b) (w 0x394086424786c6 0x9461fe85e6849b 0x7e2156c0b50c35 0xee402941f9877e)) (q (w 0xabe1b6871a80a7 0x16b2184c4b90c45 0x114429e430d888e 0x6d618881b4863b) (w 0x1a4a188c4470e05 0x1c0c04339852a 0xdde0c785a08303 0x3fa218c4bb0bf5)))) (q (q (q (w 0x69e011824b034e 0xa7221ac2a30e9d 0x70624484390382 0x103c44c81370651) (w 0xc0c1f881be8653 0x6d20dfc4c90b92 0x14c36085750546 0x6d60c7876680a7)) (q (w 0x18e223cc2a90845 0x1c8c322864b00e6 0xac405a86ff103e 0xb5c2ec44a3827e) (w 0x12c42078701001e 0x1326055881c8977 0x4fc09b859b0381 0x1f6420784b9086e))) (q (q (w 0x8f42e541c18fb6 0x13405082768a07 0x9de140856d1112 0x19dc444819f0d55) (w 0x1fbc2ce85950aca 0x51c0a6814b04ee 0x175c11083f307e2 0x52e062836304ce)) (q (w 0x13602680a101bd 0x123c10c819f08b1 0x1ed210cc1eb03d2 0x864110427786be) (w 0x8664088267043a 0x12a40f981330335 0x14e60be82fc891f 0x1f0229ec36310fd))))))) (q (q (q (q (q (q (w 0x1c122aec2f50636 0x196c2e985910926 0x1fea2b3c0a3024e 0xd34397456d87ce) (w 0x39c1f083dc869b 0x155c2b281728aeb 0x58c178843082e7 0x10c6035860a85e3)) (q (w 0x7222cdc6fb0b15 0xd9c13f459f85b6 0x9fe1c0837d06ca 0x115a1b2c1ed0d91) (w 0x1ef20d8c1b10646 0x118433f432385a2 0x102c22081748703 0x1106224821f0252))) (q (q (w 0x168633a866f1085 0x1e9a219c1dd0865 0x10122d6c36b0eb6 0x1016253882b003e) (w 0x1e822d9c06b0e61 0xae422045c9809e 0x5ba027c5c9009e 0xee41a6416f806a)) (q (w 0x11062078568869b 0x132c0f4826b0a69 0x1adc41c821484d7 0x43407787cc8997) (w 0xf8c39d40ef80ee 0x17262778656821b 0x5ce28581730dd9 0x1a222e9c1eb0c3d)))) (q (q (q (w 0xfe42ba45d98162 0x179e1f286a68aeb 0xbd22fdc5570c59 0xcf408342cb8596) (w 0xb3422d41078216 0xd4019822a867b 0x179e1df85e68067 0x3c403180cf020d)) (q (w 0x1e43c780810036 0x7418540f18696 0xe6424782f0820f 0x103c2bc823b0902) (w 0xe6627b801285e3 0x6421eac3d508b9 0xdcc3f8419184ea 0x103c08c875703ea))) (q (q (w 0x9d617884d08233 0x10840ff845f1121 0x1b0c08f850b0bc6 0xd8c1bf81cd0b22) (w 0x25414342f18146 0x121c0f9825302d2 0x17e204ac5790336 0x2542348421034e)) (q (w 0xe1c1c182b1114e 0x103c30484b10712 0x92a04ac3c10052 0x7c2fc85f30dc2) (w 0x20042348023004e 0xf0404a87db103e 0x1fc2011c40f0052 0x190204ac4cf079e))))) (q (q (q (q (w 0x69e277816989f6 0x8e01480b90046 0x46430183d50f8d 0x11a420f84210056) (w 0x46620784c30326 0x119c0f9870f0fd1 0x1b0408c87930336 0x103c2bc80290962)) (q (w 0x46601184ef0c12 0x95c1e9859904bd 0x227c07684cf0b52 0x169c1ec40ed83e6) (w 0xcec0758111002a 0x17cc07687e9066e 0x10e421b803f044e 0x227c233847d03e6))) (q (q (w 0x103c2bc87930336 0x80a01fc0290c12 0x3c1b6838f109e 0x132400a87e105ae) (w 0xbc432082ab0bf2 0x1084147811f0056 0x12c401f8469083e 0x194c08c86450b96)) (q (w 0xa405c840f0986 0x12b2011c02309de 0x7f432081e1070a 0x1084147811f05e2) (w 0x64c23483d1083e 0x194c36785e50a16 0xfb416480f08057 0x7cc21b80950fd2)))) (q (q (q (w 0x227c233847d090a 0x17cc01587930336 0x182408c86450046 0x12c4261857909de) (w 0x162401480b9081e 0x8c13a86048047 0xe8c0c840238b12 0x8b411584a90ba2)) (q (w 0x13440b1823b0962 0xae44881fe8053 0x5201fc4a70d31 0x17cc3df835d08b6) (w 0x18e416683bd0ea2 0x7403140958ace 0x1ddc03783570106 0xcfc24384e30fd2))) (q (q (w 0x73c0a280d30e0e 0x14bc43e81750be6 0xb8422480510d62 0x5c409386090962) (w 0x25432083b706d6 0x1be31080230c92 0x1d8c3f3847f0fc9 0x254320806f0c72)) (q (w 0x8c32486210c12 0x18e41ae85f280df 0x5415386fc812b 0x17e42c185f30646) (w 0x18e404a81690786 0xe040df40958c42 0x194c04e84c5065a 0x16542f584eb0096)))))) (q (q (q (q (q (w 0xa540e685930ae2 0x1934315842706c6 0x1bd204ec449024e 0x14940f2840b05de) (w 0xae40ac85270b9e 0x5e421385470096 0x49c0288175028a 0x2fc00c404b8892)) (q (w 0x173a05fc0df0cbe 0x1e3c16d870910c2 0x64016801500ca 0xa6405f80970132) (w 0x5142c1804b051e 0x21f40ba8123039e 0x109c28a852f0ae2 0x49c326862b0c42))) (q (q (w 0x144322844905c2 0x19042f981270d5e 0x1bc3228649013a 0x662fc80950046) (w 0x10c06981810691 0x58c3aa86090be6 0x195445340238476 0x81404a82e10052)) (q (w 0x8ec0b186090046 0x6631080190c2e 0x17e2011c8a70c41 0x166c2fc4029815e) (w 0x7b43048023025a 0x188400c80b90472 0x5405485f88047 0x12c42c087610052)))) (q (q (q (w 0x2e401181ed0472 0x2200cc6210032 0x62011c3e907c2 0x11fc21d401989de) (w 0x8fc02c816505fa 0x1c243fa402985a2 0xf6407e88468087 0x66c2c5841f0842)) (q (w 0x12c42b4847708fa 0x11fc17e404b881e 0x85c3a6868d006a 0x23a037c40f0032) (w 0x8437b409582be 0x27620783291132 0x115a05fc5190a91 0x5ec0d540eb835e))) (q (q (w 0x7c4056821281db 0xe5405a823e81e3 0xdac1db838c81fb 0x46609b84ca8223) (w 0x1a1421c846d1115 0x1b3c27285db028a 0x1912096c741098a 0x174c110415989de)) (q (w 0x1e5a0b1c811043a 0x100c3a9417382e6 0xdb4390417585a6 0x5ee240808282f3) (w 0x1dc20b9c26702e5 0xfc1d641818bd2 0xfe00c8217077a 0x18320c8c35105fd))))) (q (q (q (q (w 0x64e2ae806f80de 0x862037c06f0f81 0x144c2ab81ab809a 0x16842ce855f0bb6) (w 0xd8c13380c50fde 0x38c05480f6835f 0x1bc00a831f0bf2 0xae422d82f50326)) (q (w 0x17cc1ae8323035e 0x13bc320864d0c2e 0x2e40ac85030e82 0x1340b1406f8032) (w 0x1be275806e8327 0x100400a85b90679 0x129c1d380d10196 0x12c41668217075a))) (q (q (w 0x1bc2778019007e 0xbea01fc0b90a06 0x1062037c2d10bd2 0xfac2fc41bf8012) (w 0x1bc34682c9037e 0x129c1b6836f070a 0x12c42818019042e 0x736385801480df)) (q (w 0x4c0f2c3e30bf1 0xb440e682a1002a 0x736037868b0592 0xa840f2872b0025) (w 0x3cc3c741fd8e16 0x17cc071878901da 0x73400c821703fa 0x4c05681f10016)))) (q (q (q (w 0x130428182a503ca 0x3b638582a10962 0xc64079c345001d 0x7fe27e800e83fb) (w 0xbd417e82a1006a 0x3b400a81e503fa 0x2e4037868b039a 0x17ca037c4ef007e)) (q (w 0x1a2c14382d10f7e 0x1824392836d062e 0xe3415081fe81db 0x3b4258843d094e) (w 0xbf435a80f2839b 0x3b607681cd006a 0x1a3400a84a70d15 0x140c00c821701da))) (q (q (w 0xa9c07e40ed8e4a 0x5416880ec81e7 0x12c426080f30e4a 0x3b600c82170a06) (w 0x129c1b682eb086d 0x3b2079c38f072a 0x2e401f84ef00de 0x144224803a807f)) (q (w 0x185c31c86450c92 0xe5414782b10077 0x18c405a836106d6 0x140c00c82b9002a) (w 0x129c0e4406f8e4a 0x6410b84b10c62 0x722076c06f0a06 0x12c403780ed051a)))))))) (q (q (q (q (q (q (q (w 0x1c942818019042e 0xc7c2f4807c80df 0xe5407984a7056a 0x17e400180b30f4e) (w 0x3b6258806f0be6 0x13041c782091065 0x12ea079c40f0962 0x207a07ec47507fe)) (q (w 0x3f20e4c3950412 0x3b430680f306da 0xffc0e440ed80de 0xa3c01d40fd8b96) (w 0xb6416b836d01fa 0xd8407682b900de 0xa0a01dc0190a06 0x185c31c86450cf6))) (q (q (w 0xd8401d8395012e 0xb6415c85030032 0x151a01dc06f01da 0x191432482830a2e) (w 0x140c00c86170c72 0x1bc07682d90572 0xe3c04b838d051e 0x3cc21c40fd8076)) (q (w 0x10401d80fd081e 0x13bc258806f01da 0x17e201dc03f0172 0x6c00a404189de) (w 0xe44253874910e6 0x17cc1a580790526 0x10fc3f48475042e 0x12c4260801909de)))) (q (q (q (w 0xdbc1e887f080df 0xa7400a819503e2 0x128c3f4847510e6 0x6410b84b10c2e) (w 0x140c275806f081e 0x2cc1f183eb09de 0xfc05c803b0082 0x1061aa84088077)) (q (w 0x12da01ec03d0751 0x35c1c082bf07e2 0x1a8c1b181af0bae 0x1924320864d0c2e) (w 0x204432284c50c72 0xf6300803c80df 0x222c06bc32f04a9 0x1a5c28286850f3e))) (q (q (w 0xae42a385710ade 0x85c40883ef007a 0x112414a84c5072e 0x151c1938636807b) (w 0x1a5c28285730f3e 0x203c076c5eb0bda 0x185c14a8449007a 0x12c431c86410c9a)) (q (w 0x1bc32480191022 0x140c277803b007e 0x6405c84eb0e82 0x8404185f2807b) (w 0x207c2418485004a 0x103c184813f0842 0x1be277860907de 0x82410380ff0bf1))))) (q (q (q (q (w 0x2443a7831b0fb2 0x2ec38387e908ce 0x155c28d86770356 0x203c2f885eb0aca) (w 0x13bc320864d0c2e 0x6428184b10982 0x1bc36084eb0e82 0x12c104811480df)) (q (w 0x6bc15c85f90c1a 0x1914320864d0c2e 0xf4207806f0c22 0x13bc27584c10e82) (w 0x12c4281803f0076 0x1fba01dc0b90032 0x155c2cb8221095e 0x99c44585f10bda))) (q (q (w 0x17c201ec019018a 0x99c445803d0bf6 0xea01ec019018a 0x131401e403f820a) (w 0xae40a28246807b 0xf4236860d0872 0x1914261874104ce 0x12c401f83c50c82)) (q (w 0xfe207803b0032 0xa741d183a1038d 0x85c258860d0872 0x2e404e840f0032) (w 0x3ea025c03b077a 0xc6c2fc858b01ca 0x1c3c3f480910e9e 0x1b0423b819b03de)))) (q (q (q (w 0x103c258804b0882 0xec1dd80b90c12 0xa54076403f807e 0x16fc3ee404b8892) (w 0x34414680af00ca 0x12a425383b1097e 0x85c258843b086e 0x2e42a5803b0032)) (q (w 0x1a5c282867880df 0x1bc15c82e70ae2 0x222c1f7846d065e 0xa541cb84c5101e) (w 0x17cc2fc80510892 0x193432486170096 0xec1de83bb0c72 0x12e3a280191022))) (q (q (w 0x1af400a81350de1 0x17e42f9854b03be 0xeec05c804b047a 0xec1dd86410076) (w 0x18a40a5404b807e 0x222c11185f10aae 0x99c26283631022 0xb40d9816a80df)) (q (w 0x1b9c0cf828110be 0x19d433b88890abe 0x10ec0a282210a9e 0x85c408842708da) (w 0xfc41f98267098a 0x13342f8402d8572 0x6bc016888b00de 0x1d0426282670bae)))))) (q (q (q (q (q (w 0xb84326861709d6 0xb63228019018a 0x16f42ac829b09b1 0x175c1f983f1089a) (w 0x1d141b18811098a 0xb840168171005e 0x19341e386450c92 0xfc01d8019084e)) (q (w 0x122a016c4ef0096 0xb4327402f8816 0xfe249821e805b 0x19b433b821d0432) (w 0x17c42f585650aae 0x193401e888b0c92 0x6413384c5018a 0x7a40a3831c807b))) (q (q (w 0x14cc10e82210246 0xfc0b1404b8aae 0x31c000403f843a 0x6408849503d6) (w 0x8a2017c02f092d 0x12441b4841503a2 0x13c1418001005e 0x154c2aa84f50a32)) (q (w 0x16c42f28747007e 0x112402585770b3a 0x11b40628811084e 0xcc4287400180a2) (w 0x21cc14e859f00c6 0x192420784a30c1a 0x17cc01e846d0002 0x175c13383f307e2)))) (q (q (q (w 0x185c2758741098a 0xde405c82170962 0x19141e186390c9a 0xb41e08019076e) (w 0x92441340018076 0x46444c8137014a 0x17e2017c40f0882 0xf0430480b90b16)) (q (w 0x17e201ec03b005a 0xf420d803f8166 0xb41e0823d012a 0x12e25880b90076) (w 0xc1419880eb0911 0x1ebc0ea847706ee 0x12a401f820f007a 0x411e802f0096))) (q (q (w 0x18241e180b90962 0xec01683c1076e 0xb600781be8003 0xbe04d80a102ad) (w 0x8fc0bf87190fb5 0x40fd8019042e 0x11fc306403b8b96 0x7dc1cc403d85da)) (q (w 0x5400880a5007f 0x4cc01d803d0302 0x10d4294823f0a12 0x85c258840f0b96) (w 0xee00c800103f6 0x17e201ec1790bf1 0xec15b803d0156 0xc92002c013000a))))) (q (q (q (q (w 0x85c34a83910116 0xdd425884c10032 0x12e0b480008077 0x4c01f80050076) (w 0x17642fc40058962 0xb4400a800906da 0x59a01dc04b000a 0x10f40b2817d0c0e)) (q (w 0x8fc025803b0cca 0x7ec00c8217000a 0x14a425884c10002 0x10043f440058962) (w 0x6410b80288077 0x40fd84b10982 0xf7404482868053 0x6201fc38d0fea))) (q (q (w 0x79401f83ef04f2 0x168c0148745007a 0x12c253811d0942 0xd1429c4005800a) (w 0x85c11f82c909fa 0x130400081fb0032 0x101a002c0050962 0x642014c4c51096)) (q (w 0x5a415085f300c2 0x85c36f80050002 0x13bc00c800103f6 0xf0c1e28640800b) (w 0x1600084fb000a 0xdac1db81750085 0x1a842a187f2807b 0x16b43d383ef012e)))) (q (q (q (w 0x641db836b007a 0x5a42628001000a 0x13ac00086090e82 0x4b2002c4ef0bf2) (w 0x640f184b10986 0x564002840f0002 0xf60d084d4800b 0x153a01fc4ef0c99)) (q (w 0x42d780438f32 0x13ac00287410032 0x1611e80b88003 0x1fa00cc11f0e19) (w 0x12e1a782a30b8e 0x2e200dc4330035 0x54c110404f8c1e 0x22630e80b880df))) (q (q (w 0x2e2045c0b30171 0x7c405c409188d6 0x16442f2848c812b 0x27612d80b88137) (w 0x2e2052c12f0171 0x84405c40b3841a 0x3ae09d80b8818f 0x2e2076c2330171)) (q (w 0x8e405c40f3841e 0x41610980b881fb 0x2da08cc2150171 0x2bc05c40b783f6) (w 0x2a605480b8815f 0x2e2056c0ad0171 0x82405c40b5816a 0x47e09a80b8823b))))))) (q (q (q (q (q (q (w 0x2e2096c1ed0171 0x96405c412f83de 0x4d609b80b88267 0x2e209bc13d0171) (w 0x7ec121413b827e 0x4fe0fd823e827b 0x9720a0c1fb0281 0x153405c414783f6)) (q (w 0x55e2c080b88297 0x2e20b1c58b0171 0x1d2c05c41678dd2 0x5fe38f80b882eb) (w 0x2e20c0c76b0171 0x152c05c41918eba 0x6ae35d80b88343 0x2e20d9c68b0171))) (q (q (w 0x1fac05c41bf8f62 0x7260fd882a838f 0x2e20e6c4430171 0x1dbc05c41e590f6) (w 0x7b635680b883d7 0x2e20f7c6a50171 0xab405c41f18a0e 0x7f60fd83d683ef)) (q (w 0x92a0ffc7250171 0x1c2c05c420383f6 0x2360fd808c840b 0x2e2103c1fb0e7d) (w 0x70405c420988aa 0x8361b280b88383 0x1012107c4a50171 0x211405c421183f6)))) (q (q (q (w 0x85642880b88427 0x2e210cc63f0171 0x3c405c42278996 0x7ee0fd86dc81e3) (w 0x2e2114c4410171 0x3041e440b98c5e 0x8e620784788467 0x131427080d70ccd)) (q (w 0x4bc099810481af 0x6460c88422847b 0xae2a286770055 0x7f20fcc36b03f1) (w 0xdac1dc873d0fea 0x441278012847f 0x7f405b83af0752 0xdac1dc84990fea))) (q (q (w 0x13bc31a41fd83f2 0xfdc0fe83708487 0x7fc04383af0026 0x21e0fc83b90016) (w 0xee425987f50c69 0x7e6043881b06d6 0x8fc40d81cd0485 0x21e04383fd03f2)) (q (w 0xe3c04383590765 0xeba043c36b0772 0xf941ef80130196 0x20dc08340cb810e) (w 0xc2a083c38b05ee 0xb1c1b581070d12 0x21c1dc881b0c26 0xfec27783590196))))) (q (q (q (q (w 0x21e04384ef044a 0x1b1410d84930a21 0x41e24f80c68197 0x223a0e6c4490671) (w 0x99c2da41218242 0xc641f641f9829a 0x7fe241841e83fb 0xa9417a83590bf1)) (q (w 0x741088802844b 0x1fda02fc2a500be 0x2124152801d004e 0x9c3ad85fc804f) (w 0x502013c8490a62 0x13ac26081a30096 0xbfc00f85fd00fe 0xe941f681fd00fe))) (q (q (w 0x21c1668027079a 0x1caa013c225054a 0x17f400082df09de 0xfb2013c225004e) (w 0x129c02c85d50b4a 0x81c046880303f6 0xe15280270006 0x129c1b785a7016d)) (q (w 0xa94001838d072a 0x16440c800e8007 0xdb40e4828b0baa 0xe3439984c9094e) (w 0x9e00182a50a62 0x724145834505f1 0xa94298836f005a 0x3c1a282ca8097)))) (q (q (q (w 0xa340ff82f480b3 0x12c40180ab0512 0xfac1f180590a62 0x12e1528003004e) (w 0xf8c025805f0ddd 0xe1528003004e 0xb402c81f10615 0x1b4c4018179094e)) (q (w 0xc10285310116 0xd641f64027854a 0xc1c14582f5071a 0xc10285310512) (w 0xda025c027054a 0x6ca02cc059069e 0x12a02fc1f1094e 0xc02f82a500b2))) (q (q (w 0x9e01385fc8097 0x1304241811d0849 0xc3c01b849b004e 0x200c102853100be) (w 0xa94001804b06da 0x12c187803703fe 0x14c4001820500be 0xdb40164003854a)) (q (w 0x4dc212402786de 0xf0c328402d88d2 0x1f32001c003077e 0xfac3e5403780da) (w 0x185c27786188097 0x17e25a821880b3 0x1fe03280af01fd 0x2362e2800110d1)))))) (q (q (q (q (q (w 0x58c0f6804f0c69 0x228c09686130f72 0x2bc10a40ab8332 0x18d2055c0ab1062) (w 0x3fe02c805b00aa 0x2f605e80c109e5 0x16208ec18b00b1 0x16ec2884135826a)) (q (w 0xee201803a826f 0x43c08580750415 0x43e1df856c8217 0x3d20a0c4b502ad) (w 0x3d603281750202 0xe2080c03500f9 0x1ac00a814b0386 0x9bc05780a902c6))) (q (q (w 0x5041188181113e 0x182432884b50122 0x8b201cc5f3025a 0x227c0b1801f00f6) (w 0x5fc07980c700ca 0x194445384b5015e 0x4b42f980390c12 0x1dc0328276803f)) (q (w 0x1ee27788308073 0x2bc07a40398072 0x184a03dc16300f6 0x7c01c807b09de) (w 0x1ee27785f48073 0x7a01cc01f0072 0x13bc00f407b80f6 0x674036807c81e7)))) (q (q (q (w 0x16cc44f85990066 0xce1af861300ea 0x15d43e6806d0b89 0x2ac24c849d02da) (w 0x3b40f5822b0352 0x18d203ec03306be 0x227c0b180eb03da 0x184c019807d04e6)) (q (w 0x7c01c807b01e6 0x17e427785fc803f 0xc041fa401f803e 0x7c07e85fc8073) (w 0x166404e807e80f7 0x40431a407d8216 0x1b43e6816300fe 0x6a4024807d033a))) (q (q (w 0x1f61af812d046a 0x1e3c081804901f5 0x58c03581dd0b66 0x2ae1af8273113e) (w 0x17fc03687cd0335 0x1d403e819d0b66 0x1fc31a88310216 0x67203ec0ab06be)) (q (w 0x3bc03b827700da 0x6a03fc35f02c6 0x6a403c8831049a 0xd7c1f48049033a) (w 0x38c05480f881df 0x1fc077807d01e7 0x7c07e85f50156 0x7c07e861300f6))))) (q (q (q (q (w 0x7e00f80fd0ca2 0xea03dc40305a9 0xfa4020403b87fa 0x6e003801a8083) (w 0x9b203ec44f0589 0x11442e1407f88e2 0x3be26281a48157 0x16207ac1d900b1)) (q (w 0x4c402c40fb83b6 0x29605280588203 0x162081c23b00b1 0x75402c410b83be) (w 0x18603080588263 0x16202dc05b00b1 0x47c02c405580aa 0x5060cc8058823f))) (q (q (w 0x1620a5c15b00b1 0x57c02c415b82ba 0x57e0b2805882bb 0x16209cc13900b1) (w 0x58402c416582fa 0x16002805882c3 0x1620bac18300b1 0x61402c41798312)) (q (w 0x5ae0b8816a80b3 0x50a0b6c17102d9 0x5c4120414382e2 0x18e0b8806282fb) (w 0x4fa09ec1710279 0x4d4211413f82e2 0x56121801482e3 0x1940bfc10b0ef1)))) (q (q (q (w 0x3d402d80828303 0x58400a406780ce 0x3ec098819a8307 0x3c004801481f7) (w 0x84c1c940098026 0x4e00e8062801f 0x61604c81e70401 0x4720c4c7090ff5)) (q (w 0x81c16e418b8216 0x13020ccc3051012 0xac43a141a3800a 0x6a615186d8834b) (w 0x6ce15d87ed0029 0x70e05a868702cd 0x1d5411781c502d9 0x5e20e2c1f5019a))) (q (q (w 0x45e1158231022e 0x1f420bcc31303a1 0x5407a806b00aa 0x62a0e4c5830b32) (w 0x11c43c3418b80b6 0x62400a41d584d2 0x1f240dd832a8313 0x10342fb84e1085e)) (q (w 0x4ac20b41bb898a 0x4ae23186cd08c6 0xd40cd80a50239 0x57404741d982b6) (w 0x77e154801483b7 0x18520ecc1d902e9 0x60a0f3c1f5016e 0x832080c1170202)))))))))) (q (q (q (q (q (w 0x3560a0816101aa 0x14d208bc0790011 0x63407084c703d2 0x3860e9853f0a3e) (w 0x44003800d0029 0x361ac85b6800f 0x1ce417e83e10699 0xee4003835b00c2)) (q (w 0x60e09c82388023 0x20a059c12f0165 0x412041c06b01ea 0x1c3a07ac0af0ef6) (w 0x148c0894105825e 0x5e00b80bd01b6 0x16205ec07d09a5 0x45c04040db826a))) (q (q (w 0x45e08580819052 0x20a4040834b0011 0x45c2fa418d8216 0x5208bc7a50f52) (w 0x7cc11741eb8b06 0x7b6003889f0336 0x1c5a0f9c4010011 0x13bc32541f58806)) (q (w 0x16609c805883f7 0x12cc000800b0389 0x4e602a80148017 0x1fca0e2c1610461) (w 0xf8c00441fd8d22 0x13ec32141ff87d6 0x1e743dd81888403 0xed41b584bd0b06)))) (q (q (q (w 0x66e003819a8313 0xc2a0b1c00702c5 0x1c0df4205800e 0x81e003889e837f) (w 0x1662105c0070b1d 0x1c219420d800e 0x72600381c88423 0x3ea0d9c0070365)) (q (w 0x1c0ec40fb800e 0x1fcc06c8406800f 0x155c28582510c4e 0x13b433086cf0bca) (w 0x8120ecc2010ca2 0xfac0cc420580f6 0x36427c41118222 0x131413381fd0dd6))) (q (q (w 0x5bc08e419983c6 0x159c320416f82ea 0x66431041fd8c92 0x13bc23d81030ca6) (w 0x4420ccc4ef02d2 0x201c3ef803b03ea 0xedc23d813f01a6 0x664259800106d6)) (q (w 0x189201dc4ef02d2 0x1922088c64b04a2 0xa140a441f584a2 0x48c4408185043e) (w 0x7d4093840d0e6a 0x16ac08884470b12 0x17842ef85330a16 0x14436781730bca))))) (q (q (w 0xec1ce81d90002 0x7643a081d90332 0xe7427781fc8223 0x7640cc803b0222) (w 0x20b201dc1d909d6 0x1cdc273819702da 0x1b6c00e80b703ce 0x201c38380090f1a)) (q (w 0x104406987bb0312 0x4fc3ce80010006 0xdac1de84b30e4e 0xec0cc81a7010e) (w 0x760ec84eb03b2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2040039),(1,15369674953),(2,136901613223976),(3,56221839806623085169639464),(4,14631420108),(5,9187446923794593243177),(6,123709823836361),(7,66498779274586697919266868),(8,68010268676076049458667560),(9,900801848285380649),(10,9798992004),(11,49183545462248624233640705936926629909),(12,8449626666350674223124),(13,936850986806395013),(14,1761333),(15,1499188),(17,1013431426018943109),(18,116561655931021),(19,117112150016204),(20,572017629507002390),(21,229255422582804),(22,125907236134964),(23,56494340003890612084253992977556480006),(24,2089208),(25,614086268352128003419696930951),(27,936861434180247697),(28,1576312102153994317),(30,14020912671778255814701),(31,2039915),(32,8302034751047588880529),(33,2547839),(36,1117016417478754461),(37,7859236316688510255249),(38,1261054627659563013),(39,846777896961876020),(41,1040457423105220809),(42,79723788034088),(44,8449401510561984847912),(45,79723788017704),(47,136903694671924),(48,110510650499112),(49,900795251014271017),(51,936843839980740648),(52,71334740884036637108084869),(55,11437445230550092996630),(56,71334740861516989099909253),(57,463918595274367017),(61,118761685901447),(62,4021840609816753848364),(63,38387896246749454301323311),(64,8043717261627418091656),(65,7674624743720103247912),(66,155037179535383),(67,123709488275657),(68,1013428127953821748),(69,117108525670452),(70,119860593524838),(71,1108012517094187174),(72,1121500773102043188),(74,12013690932),(77,28991725588),(78,103915459944500),(82,95118829191208),(83,12101532530700077023273),(84,86321663205428),(85,33551455035463848864268334),(86,117107988783156),(87,86321663090740),(89,846779546632224820),(90,117107988668468),(92,8117540287063797243956),(94,114852454319345504799277100),(95,18858024980),(99,828760198978109492),(101,8377402720568368475406257415856166),(106,968374534258720808),(107,945824577319918409376216924222),(109,8449401510561984184360),(112,69288159438554674403110907441311973394),(116,75566055071188231870718099),(117,828757449729155124),(118,9076653869361651695668),(119,210028196782127),(120,959370085729984564),(121,990895282651815988),(122,8117414167029220417588),(125,12483698728),(126,136901614297140),(127,1116972981668618280),(128,4989928379747507508227386628964392),(129,136901614297128),(130,9076816018191838306356),(131,1112490274037334068),(133,11879456808),(134,986405429000249492),(135,1013427027636887685),(137,6004316231099598000573751083728900),(138,8449626715836416032917),(139,1117012567845478440),(140,846777896022474804),(141,1040432681274671254),(142,828759099466383400),(143,90718635196456),(144,89464532510094128935411720),(145,10920940921525658525704),(146,6247244621162274576897001472032774),(149,4501473983878291431469),(150,12282388532),(151,12550823988),(152,11879702568),(153,103916399468596),(154,125905154768936),(155,93997819861729392307134505),(156,657605269384101928),(157,125905155432500),(158,136351857418281),(160,101717106917416),(161,1026915284114505769),(163,103916332482613),(164,2150190453584585897409895756611588),(165,100617059360808),(167,10920940922624901677063),(171,9076626847211917049908),(172,16711860310),(173,96218475716648),(174,127005338427432),(175,127004801294376),(176,100616522227752),(177,103915527053364),(178,101716033871912),(179,1121496923536261172),(180,15034122293),(181,819750800901324841),(182,1035923583015108649),(183,69520023849412203543560232),(184,1031448572635545640),(185,69822679785513),(186,828759099600830504),(187,1013431426018943123),(188,3911115112128344268866),(189,1076474669882769544),(190,136351858475049),(191,1013389640147730472),(192,8301741978034516303912),(193,1040457421493936168),(195,2031742),(197,828752501121523752),(198,981871040161447976),(200,8449491592452016078900),(201,6288240255593688089911211581579286),(205,12483674284),(206,136354543165644),(207,1711543788449021997),(208,118208037281844),(209,1121531561641410600),(210,8449581681490282053765),(212,1031443075682607240),(213,564567156693471051244406808628),(215,38387305874368004245348393),(216,15906668685),(217,4990007617582904154594447344156804),(218,12685009052),(219,1396146124343336982),(221,4259929638372424429939190039788397352238661676),(223,7859141735599918260276),(224,589330793846625478553500041268),(225,9187446939737511731252),(226,74355727132375417770532904),(227,8449437545957482864692),(228,549709759494818799651061268520),(229,127001042673703),(230,15385039467770273931300),(232,3911115112128344326210),(234,210015244574767),(237,1108012517094187048),(239,1031434828808077446),(242,1112492474402897972),(245,959367336481046660),(246,9076626847213527859350),(247,1112492474402766900),(248,1031448572971753524),(249,122609976590540),(251,1031441425005322292),(252,38387896273771601955577897),(253,16711991398),(255,121510330744989),(256,16644735029),(257,8117342097889706475573),(258,972895730904744068),(259,12819292332),(260,8449568153646620778548),(261,8191178623127905345686),(262,8191178622027387027601),(263,1130504672546816052),(264,12483698833),(273,4685968444562810036279),(275,69219010019235597269631028),(276,127008962355252),(277,855785096552431766),(281,1261038134985129991),(283,136354541854775),(286,842263300809064500),(290,15495814495159382851610),(291,3210116313280856645670),(304,170979897286676),(305,391847256133115924),(309,1878070867561734170),(312,549494685581328457),(319,102762605759835960454053894),(320,262474119257666047147497807878),(335,12027736546106405347334),(343,1126021967331893405),(345,954875284611965060),(346,1026932878649892996),(359,7969961828125110313095),(369,12101532538946816909380),(385,15053020595190753755202),(390,12101528030948740333609),(392,10920936402533539455012),(394,208915397189701),(400,16711942270),(409,628941247698933842576762085512),(410,255046176679795866753950859272),(417,1013430876934627529),(419,8781650092015966797969),(425,986405426919800972),(461,188022797295635),(462,16711745608),(493,9372053999211693621403),(536,905318643394551944),(538,127008962617545),(541,130857387475110),(553,481942341511716905),(556,2150098843603716459575852614696964),(562,1639370194458083372),(569,1062976519612522641),(573,136903627808952),(626,69822679760934),(628,762603103169222970812420751366),(632,16644833407),(634,3481897),(637,696373),(638,127007486189734),(639,1823994134176776196),(640,1842008532686258180),(645,3547445),(646,1860056471401062438),(647,114360954527880),(653,3547417),(654,3186971),(656,3350811),(661,13134568225872583925796),(665,3547433),(667,14352044320389790793794),(669,1819512527466643500),(670,12544240881519320178708),(674,3416373),(680,3137847),(683,3547447),(684,14499618272979467206722),(685,14942340130748496445506),(688,4685896367175616561172),(690,3547457),(693,3252551),(697,3449161),(698,1126023616599310493),(701,3252585),(702,14610298737421724516418),(703,3318111),(705,117110270566547),(708,16711598134),(710,9150409305613543809165),(715,3449175),(720,15237402456538739040278),(725,3449189),(727,1396185709312139317),(738,136354073264332),(740,15302664292),(742,74357719596934553090506952),(745,262463237633895815541051154436),(746,125909249663177),(747,69825297309751),(750,27985092676),(755,1013427027905683604),(756,1108012517093875847),(788,170428463505427),(797,3375231),(807,16711843924),(815,1261055727171174407),(817,12618036868861838114889),(819,210015244501054),(820,1540282755446382614),(821,229254953082957),(825,255044061059611549399232200712),(826,3383607),(827,3416445),(832,1130524467246309524),(834,3383679),(839,4501473983876278100009),(843,3416405),(845,3449173),(846,828762948495523990),(847,999917878962102407),(848,1720444884831944759),(852,8301940153461960220805),(853,262470492037476332793191841836),(856,229254952820777),(857,74961075566961964667256977),(863,9076770979996205916295),(864,127008962699471),(866,3383655),(867,2080894),(869,209460522270740),(871,3113087),(874,1396185707164614694),(881,1724930340168548422),(882,38387896201690914952200230),(883,3113019),(885,3416186),(889,1531279404348096589),(892,3514711),(904,855785096552431751),(905,8302034749398523125917),(906,59379332571156),(910,1720444884831576111),(916,1031448573777313925),(918,7674638263315883761806),(930,2039934),(931,208915397386285),(939,108312969494662),(943,1040457422433992870),(946,10920940921525859852293),(953,16644841598),(956,1013406682913538184),(959,8781650092566125265041),(963,210015244632126),(972,3416191),(973,2629759),(975,1531279404750774345),(980,136352931848232),(982,208915397386317),(987,571987392802979862),(992,68916741666351189388239046),(998,114360954527884),(1004,129757876101284),(1005,129757876101316),(1015,1540278906820018231),(1020,2039875),(1026,9076770979996205965462),(1031,210015244501047),(1032,67),(1037,123709488177287),(1041,8302034751047790600349),(1042,1396185707164614678),(1044,923334691171475592),(1048,136351724003460),(1053,8301958157414907936913),(1069,12618036865013211799574),(1070,1878068120527716429),(1071,2576128491667288936085707345477676),(1075,1067474069576982676),(1081,1108016365720846471),(1088,169328750534692),(1090,25502253115),(1091,1819524075560099884),(1092,1878068120661958733),(1093,1720444884832075831),(1107,123157584470148),(1108,1842018981268070406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715630,get4 s2715630 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715630 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x52201dc19d0811 0x3fc0c640b79102 0x133c0d6814681a7 0x4461578353021a) (w 0x20c28788310415 0x26401e80e0827f 0x98c0dc85450cee 0x99c3db80290a9e)) (q (w 0x13140f180c50b5e 0x160c08880d28053 0xf604b80a30c86 0x102206fc0bf01bd) (w 0x1e40e481770796 0x20c396806701fe 0x37c05d8067841a 0xfc40148627007a))) (q (q (w 0xfbc00e86470cba 0x42c328835f0bfa 0x60409f403d8bea 0xf401480450c4e) (w 0xd7c276866107e2 0x74323865d0bea 0xf62fe83ef0ca2 0x386101858d0419)) (q (w 0x1d42e2806900c5 0x1cb4433808100f2 0xf9c08880e103ba 0xfbc04b80a30c86) (w 0x19442fe85f506be 0x1a601e81730c4e 0x8407380710b89 0x4c031886701ee)))) (q (q (q (w 0x1ac03c87790092 0xcc009c1dd0e5a 0x1a406f80bb041a 0x17d41af81730c4e) (w 0x1441f786510bfa 0x1dcc01e813d0c7a 0x3fc0c0403d8ca2 0x802034c0c91062)) (q (w 0x67441480ff0b06 0xd7c085806900ce 0x191c2eb86270bea 0x19442fe803d003a) (w 0x4a033c6510ee6 0xdc0b6401386be 0x83408d822b033a 0xd7c0198013040e))) (q (q (w 0x3dc1f38642806f 0x39406f80970146 0x4c03287cd0336 0xdc05d80cf1062) (w 0x189c2fe85f506be 0x194400e86470bae 0x1dcc033813d007a 0xfe410640138ca2)) (q (w 0x6340418069006f 0x191c2eb86270bfa 0x144022803d003a 0x4c2fa835f0c7a) (w 0x4e32887730ca2 0x19441ac87130401 0xf600985fd07de 0xd6408b8083006d))))) (q (q (q (q (w 0x17d43d480690bea 0x19e08781ea806f 0x4f42fa80330402 0x19842eb8627006e) (w 0x194401e801d0c8e 0x13a2019c0130bfa 0x19a4134859d0a16 0x19c0e786430ac2)) (q (w 0x2ec06480cf0d66 0xdc05f865f0066 0x197431985d70c4e 0x4c32883590bfa) (w 0x198401e801d0c8e 0x1c4a018c0310bea 0x19441ac85e7033a 0x190c04b85fd0026))) (q (q (w 0x137a009c0310146 0x9cc19940318dc6 0x175c1f880288067 0x1941a9818c8053) (w 0x564009403780b6 0x4040f6403d803a 0xce085811d0066 0xce019805b0271)) (q (w 0x13bc32680290c41 0x13ac3298013007a 0xda014c01309de 0x160c01988a70162) (w 0x40c2fc85f302d2 0x13ac00e8029096a 0x7ea00ec01309de 0x2da014c0130002)))) (q (q (q (w 0x103419a812b0a16 0xce04c859d024e 0x15cc1868179014d 0xfc41f986cf0bc2) (w 0x1f201bc2bd088e 0x3bc333812104ca 0x19dc2f784d5062a 0x165437c85650a66)) (q (w 0x111c339839f0b3a 0x1b2a032c4c5057a 0x19e33186cf092a 0x17bc09080ef0249) (w 0x1594299850b0056 0x19c2ce85950df2 0x111c02880c301b2 0x19404f80328057))) (q (q (w 0xdc01580df073e 0xaf42238051098a 0xae01e801d0052 0xaa019c7f90025) (w 0xae0098033007e 0x1922019c0030739 0x14aa01bc03309de 0x16ac44081bb08c2)) (q (w 0x178428586c50d0a 0xfc436785e50bb6 0x1034222812b024e 0x1d9427f403f898a) (w 0xe6c333827b110e 0x14bc2ca85eb029e 0x49c01e803f0d62 0x103400e84450256)))))) (q (q (q (q (q (w 0x1314014802b006e 0x11143fc84530026 0x74014802b006e 0x193c009401d8026) (w 0xb04018401d803a 0x72014c3f308de 0x4e009874509f6 0x2200ec3f70011)) (q (w 0xd0c34080270aea 0x9e1f383bf0bce 0x440d483fb0039 0x52008c3b900c2) (w 0x10b4445401d819a 0x43402580088057 0xc600981048013 0x4c40ad805501b5))) (q (q (w 0x4c0d140378026 0xfe05a81a4807b 0x32a016c3890059 0x4ec394404b8cea) (w 0x2b406340658026 0x4c01f4067812a 0x17d408580da807f 0x17f2022c013008a)) (q (w 0x4c32386510112 0x19e009806680d3 0x22c078810d01a5 0x1b3c330406b8026) (w 0xaf42d085db09da 0xc03480c50c7a 0x136a038c651046e 0x10ec15c85a10bb6)))) (q (q (q (w 0x1ac23e816302ba 0x1f6422f85fd0bea 0x4d411b80710cb2 0x4c3288069018a) (w 0xd416b843a80d7 0x1074239403580c6 0x127c0838393037e 0x18e009808b093a)) (q (w 0xd421c850f02d5 0x2201ac5cd10e6 0xd423b847502c6 0x5f42fa835f00c6) (w 0x1941f3808b042e 0x19643288397081e 0x18f4035806900e6 0xe2fe80130006))) (q (q (w 0x4c001801f0c4d 0x68410281fe8007 0x17e4009836b0172 0x13bc00183b7007e) (w 0x12140b740098006 0x41c210808b036a 0x1401e81e50936 0x4c0018001026a)) (q (w 0x240ac8002806b 0x17cc01b81628013 0x4d403380150bf2 0x4c001800503ee) (w 0xd409a82270782 0xd60098003000a 0x7ea019c0330005 0xd4000803300e6))))) (q (q (q (q (w 0xc2c480090006 0x55c01682068013 0x13bc02f88a70122 0x3f40968209096a) (w 0xe00980090006 0x260c1815f0029 0x5434f807b03e5 0xb600985d503e2)) (q (w 0xce00981330165 0x5405780210321 0xcc07d8007023a 0x1e00981350342) (w 0x146c34d823304fd 0xd626b809b0bc2 0xde02b805d0029 0x27201ec4ef0c85))) (q (q (w 0x4c063403f8026 0x17600980ea80af 0x46202fc01301d9 0x4c04540638026) (w 0x19e009809480cb 0x4ba034c0130259 0x4c0ab406b8026 0x1e6009816280e3)) (q (w 0x68203dc01302cd 0x4c0d540818026 0x22e00981be8107 0x71a027c013009d) (w 0x4c0f240918026 0x25e0098112812b 0x22204cc01303dd 0x4c0e040898026)))) (q (q (q (w 0x276009820e8137 0x2e204fc0130451 0x4c05440a38026 0x2a600980fc814f) (w 0x8f2056c013015d 0x4c00240af8026 0x2c60098134800b 0x3ca059c013023d)) (q (w 0x4c00f40b58026 0x2de0098140803f 0x3a052c0130149 0x4c0b8400f8026) (w 0x2fe00980d48173 0x3d2061c0130385 0x4c00b40c78026 0x4e00980da802f))) (q (q (w 0xee425480670059 0x326277877280cf 0xf6a025c14d0095 0x31c07c80150126) (w 0xb640cd807900d6 0x27c207875f011e 0x5c1be408f8972 0x24e10d8221092a)) (q (w 0x1e00280070bf1 0xdc35f81df05fd 0xb42f984a706ba 0xb625983bd0102) (w 0x24e29685870125 0x2f2063c6eb0a9d 0x19dc42e8563033e 0x6205ec52f09ea))))))) (q (q (q (q (q (q (w 0x129c05e8311002e 0x12c1f782b90762 0x12540f480bb0a1a 0x31c36a82210126) (w 0x104c22381f908e2 0x53400186411022 0x99c000864b000e 0x1e32884b3098a)) (q (w 0x1c31c802d0bf1 0x1e32883210ca2 0x17cc15e80610c71 0x4740ba8145048e) (w 0xcc32980fb04ce 0x1904058800509d6 0x5e000864b0006 0x98434b885d005d))) (q (q (w 0x88401482c30a9e 0x31413384c5035e 0xc84039814d06c6 0x204420985f9002e) (w 0x1904000864b0c9a 0x194400386450006 0x13bc00885f4800f 0x21428e85c08023)) (q (w 0x16141a0401788ca 0xba414b82910a02 0x10ac216804505ce 0x190c408814502aa) (w 0xe200cc63d0006 0x134c29d807d0afe 0x36413f4029833e 0x7a401485e10d36)))) (q (q (q (w 0x6411086d50182 0x203c0ea878708de 0x18f432e84c50826 0x1e642a786290ae2) (w 0x13bc00183970c86 0x1e642f58267000e 0x17f43cd80070022 0x912008c00709de)) (q (w 0x7a4442821d002e 0x13bc0088772802f 0xc40464011800e 0x76c3ec819b08ce) (w 0x103c04f86c10972 0x13bc00880b10cb2 0x2b400a4011800e 0x1d7c04782d90033))) (q (q (w 0x540338090805b 0x13bc0be881b0102 0x88406c80348063 0x203a01cc4c504ce) (w 0x157c2f886e70052 0x153c33a85570cee 0x7e4238846f0072 0x534018863d088e)) (q (w 0x131413383970826 0xc32185fd0cba 0xa600384ef0022 0x26c2f4802502f5) (w 0x24422f80150fb6 0x1b5406c81e10e2a 0x103c13380030442 0xd7c0a280430972))))) (q (q (q (q (w 0x12404085f5005a 0xa432c80530d82 0xc26e86430bfa 0x1c00884ef02fa) (w 0x4600384ef0ee6 0x98434b8889005d 0x91c11082c30a9e 0x42c0094025818a)) (q (w 0x940a285f50f52 0xb8426282670826 0x190c2eb83f30cba 0x121400940298006) (w 0x2ba009c0b10fb2 0x574004819b014e 0xbcc20440098162 0x2427e80130092))) (q (q (w 0x1964207809f0172 0x17f42eb83ef0052 0x20441ac84ef0c8e 0x67c00b885e8013) (w 0x157c2ed85571112 0x16742ca859702a6 0xaf442d82470b42 0xd8c06284c504ce)) (q (w 0x162009c5d707e2 0x3ec0cd802102ba 0x45423380af0566 0x103c04f87d90172) (w 0x18f42fe80130cb2 0x13bc321865d0c8e 0xc20980b10012 0x2600380111022)))) (q (q (q (w 0x15d2009c14d0049 0x10f40468499093a 0x112c04b401789fa 0xa042de8523008e) (w 0x13d405085590a6e 0x153c2a982611112 0x10d400b81450442 0xfcc0098659081e)) (q (w 0x6bc2eb82b907e2 0x197432385fd018a 0x131413388110826 0xc004803d05c2) (w 0x1c27780070022 0x12423a877e8027 0xfbc1af80410076 0x175c15c86590bea))) (q (q (w 0x18f42fe81af00e6 0x190c32e86470796 0x2400984ef002f 0x32400380110006) (w 0x16c0c04003800e 0x26057819a800f 0xc31084ef0c4d 0x148404288248007)) (q (w 0x1aac18181e904d6 0xe00f80028023 0x15408480e70319 0x50a009c0d100ea) (w 0x2cc02b4021809e 0x1e7c33580d6804b 0x8401940298d2e 0x1b92010c00300d6)))))) (q (q (q (q (q (w 0x4a424a836708b2 0x19dc0e6837b0dce 0x99c40785eb0d2e 0x62016c4c5052a) (w 0x2cc0c54019814e 0xbe1f78013002a 0x1ec03880b30039 0x12cc00280bf0032)) (q (w 0x17ac017880e803b 0x18842f980810bba 0x11ec3208295003a 0x1426083bd0c72) (w 0x13c432486450966 0x6ca002c5f90006 0x4dc110401d8186 0xeac1d380bb0572))) (q (q (w 0x17c4350402f829a 0x884017855707de 0x72017c267029a 0x188403480a90016) (w 0x201426280bb005e 0xdac1db80a303fe 0x1924222840d0966 0x1427880010c96)) (q (w 0x1d5c004400b8006 0x143c17f84310032 0xef41ae8037059e 0x125413840098102) (w 0x2431c84c509ca 0x192400586410be6 0x13c4000864b029a 0x1882002c003000a)))) (q (q (q (w 0x17e40028009803e 0x52c34e40058c8a 0x584388400b816e 0xac110401d816e) (w 0x31433a86850b42 0x192c31d8267000a 0x194400484c50002 0x1600185c90003)) (q (w 0x543e082c70045 0xee40408823001a 0x26001881b06b2 0x2006c065004d) (w 0x4c00a402389de 0xff40044007800e 0x4e00080870bfa 0x17d404083fd000d))) (q (q (w 0x562fe8001000f 0x15c401682e30069 0x131406c85dd0d1e 0x64a013c2951022) (w 0x155c28d8677033e 0xae2f885eb0aca 0x209402681230ba5 0x153c28a852f0442)) (q (w 0x190c013802b0052 0x99c32e8811098a 0x2242fe402780a2 0x18f40008015004e) (w 0x427780050026 0x5600f86268027 0x4e000801309de 0x2431e8449000d))))) (q (q (q (q (w 0x14000808907fa 0x427785fd0026 0x1c0118646800f 0xaf42d0863a800f) (w 0x42fe800d0c7a 0x261338007018a 0x168411081cb0f0d 0x18ec009c6750d0a)) (q (w 0x99c06280090cb2 0x2dc3138009800e 0x88421687868047 0x9e33a86850b42) (w 0x156c13e854103a5 0x176c2c387470de6 0x1403f80270abe 0xd8c2628267018a))) (q (q (w 0x1c2eb83f107e6 0x12240d8817e8053 0x10ec1af810b02ca 0x6f412382b90bea) (w 0xfcc3c3846d0156 0x176c3d685d707e2 0x18cc01486590026 0x189c06282670cba)) (q (w 0x13140118643016e 0xc0028001000e 0xa7c454853c805b 0x88400887ef02a2) (w 0x17ac2f685570b2e 0xc0c2b5802d0be2 0x161c3a387ad0afa 0xa432c80130bb6)))) (q (q (q (w 0xd8c2eb83f307e2 0x18cc32e80230c86 0x142628267018a 0x4605b8627000e) (w 0xb62158429048d 0x17c442f855700dd 0x1eb4016888b0446 0x103401385db0e8e)) (q (w 0x142628267018a 0x9e00385d706c6 0x22a40e882bf05c9 0x113414a853d01ba) (w 0x1eb42be83030af6 0x4c2ed856f0b0e 0xfcc1f880270cb2 0x4401186430bae))) (q (q (w 0x189c0628267098a 0x19740038005016e 0x2400a40118c66 0x5601380288013) (w 0x74c38e8551036d 0x1c06284c504fa 0x1d1c2ad854104ce 0x4c2af85db0f5a)) (q (w 0xfcc1f880150cb2 0x1406282670bae 0x190c26286330cba 0x20c2002c0070012) (w 0x264031805f0166 0x20c2004c01d0032 0x6403c800b004a 0x26034801d0012)))))))) (q (q (q (w 0x18c41881c50031 0x29401f805d012a 0x189c0348009040e 0x1600885fd000a) (w 0x1e404584ab0105 0x50c00740098006 0x1f3400d806d056a 0x240c7819500ee)) (q (w 0xf9c03285f506be 0x3a2004c003001a 0xfc41d8143013a 0x1acc05380b501c6) (w 0xe00180490d52 0x8440ee80790041 0x11b41a3800303ae 0xae444585f507de))) (q (w 0x6bc1ac802b0bae 0x17f40048643002e 0x4133817d098a 0x31432e8005072e) (w 0x13bc00f80070c4e 0xe0c380018002 0xc27580010d8d 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h15 h16 h28 h30 h32 h44 h46 h58 h59 h62 h64 h79 h116 h120 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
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
  have good : Claims4 f s2715630 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1312 u28 28) u58 58),(R u79 Z2421 79),Z3984⟩,⟨(R Z404 u80 80),(R u37 (R u1 Z1672 1) 37),(R u128 (R u120 Z2894 120) 128),(R Z404 u80 80)⟩,⟨(R u79 Z761 79),(R u37 Z1875 37),Z3327,(R u79 Z761 79)⟩,⟨Z1036,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3670,Z1036⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1366 u28 28) u59 59),(R (R Z2589 u116 116) u122 122),(R Z4056 u48 48)⟩,⟨(R u12 Z474 12),Z1749,(R u121 Z2939 121),(R u12 Z474 12)⟩,⟨Z894,(R u101 Z1940 101),Z3449,Z894⟩,⟨(R u21 Z1083 21),Z2201,Z3755,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1445 u76 76) u96 96),Z2646,(R Z4115 u48 48)⟩,⟨(R u12 Z520 12),Z1782,(R (R Z3102 u116 116) u122 122),(R u12 Z520 12)⟩,⟨Z930,(R (R (R Z2035 u8 8) u48 48) u56 56),Z3550,Z930⟩,⟨(R u85 Z1156 85),Z2261,Z3810,(R u85 Z1156 85)⟩⟩,⟨⟨Z186,(R (R Z1550 u96 96) u126 126),(R u62 Z2770 62),(R Z4166 u60 60)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1818,(R (R Z3233 u59 59) u64 64),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z970,Z2064,Z3615,Z970⟩,⟨Z1235,Z2359,Z3876,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1328,(R Z2483 u80 80),(R Z4000 u48 48)⟩,⟨(R u65 Z437 65),(R u101 (R u65 Z1698 65) 101),(R u120 (R Z2908 u116 116) 120),(R u65 Z437 65)⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 Z1891 101),Z3337,(R (R u79 Z772 79) u80 80)⟩,⟨(R Z1040 u116 116),Z2158,Z3708,(R Z1040 u116 116)⟩⟩,⟨⟨(R u65 Z70 65),Z1384,Z2600,Z4080⟩,⟨Z491,Z1754,(R u121 Z2943 121),Z491⟩,⟨Z899,(R u37 Z1960 37),Z3505,Z899⟩,⟨(R u85 Z1108 85),Z2218,Z3776,(R u85 Z1108 85)⟩⟩,⟨⟨(R u12 Z150 12),(R u85 Z1478 85),Z2663,(R Z4133 u48 48)⟩,⟨(R u79 Z550 79),Z1797,(R u57 Z3117 57),(R u79 Z550 79)⟩,⟨Z943,Z2046,Z3569,Z943⟩,⟨(R u85 Z1168 85),(R Z2272 u76 76),Z3825,(R u85 Z1168 85)⟩⟩,⟨⟨Z286,(R u32 Z1562 32),(R u120 Z2792 120),Z286⟩,⟨Z651,(R Z1843 u44 44),Z3263,Z651⟩,⟨Z982,(R u57 Z2080 57),Z3632,Z982⟩,⟨(R u57 Z1248 57),Z2370,Z3881,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1338 u122 122),Z2537,(R Z4011 u60 60)⟩,⟨(R u65 Z447 65),Z1723,(R u57 Z2926 57),(R u65 Z447 65)⟩,⟨(R u79 Z776 79),(R u101 (R Z1904 u69 69) 101),Z3417,(R u79 Z776 79)⟩,⟨(R u85 Z1061 85),(R Z2167 u122 122),Z3715,(R u85 Z1061 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1391,(R Z2616 u59 59),Z4090⟩,⟨Z503,Z1758,(R u121 Z3027 121),Z503⟩,⟨Z921,(R u101 Z1985 101),Z3512,Z921⟩,⟨(R u85 Z1112 85),Z2222,Z3783,(R u85 Z1112 85)⟩⟩,⟨⟨(R u12 Z161 12),(R u85 Z1488 85),(R u37 (R u21 Z2716 21) 37),(R (R Z4138 u48 48) u60 60)⟩,⟨(R u79 Z556 79),Z1801,(R Z3155 u126 126),(R u79 Z556 79)⟩,⟨Z953,Z2050,Z3575,Z953⟩,⟨(R u32 Z1193 32),(R u101 Z2310 101),Z3841,(R u32 Z1193 32)⟩⟩,⟨⟨Z291,Z1592,Z2824,Z291⟩,⟨Z706,Z1853,(R u128 (R (R Z3313 u96 96) u126 126) 128),Z706⟩,⟨Z989,(R u121 Z2102 121),Z3653,Z989⟩,⟨(R u121 Z1271 121),Z2394,Z3886,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1352,(R Z2565 u58 58),(R Z4031 u60 60)⟩,⟨(R u12 Z462 12),Z1728,(R u121 Z2935 121),(R u12 Z462 12)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1933 101),Z3437,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1069 85),(R (R Z2191 u44 44) u59 59),Z3721,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1424,(R Z2642 u116 116),(R Z4105 u48 48)⟩,⟨(R Z507 u76 76),Z1765,(R u121 Z3039 121),(R Z507 u76 76)⟩,⟨Z925,(R u101 Z1996 101),Z3521,Z925⟩,⟨(R u21 Z1133 21),Z2254,Z3791,(R u21 Z1133 21)⟩⟩,⟨⟨Z177,Z1532,(R u101 (R u85 Z2742 85) 101),(R Z4151 u60 60)⟩,⟨(R u16 (R u12 Z566 12) 16),Z1811,(R u62 (R (R (R Z3183 u30 30) u46 46) u58 58) 62),(R u16 (R u12 Z566 12) 16)⟩,⟨Z962,(R u120 Z2054 120),Z3591,Z962⟩,⟨Z1220,(R u101 Z2320 101),Z3868,Z1220⟩⟩,⟨⟨(R u79 Z335 79),(R Z1601 u96 96),Z2851,(R u79 Z335 79)⟩,⟨(R Z720 u80 80),(R Z1867 u116 116),Z3321,(R Z720 u80 80)⟩,⟨(R Z1015 u28 28),Z2117,Z3661,(R Z1015 u28 28)⟩,⟨Z1282,(R u79 Z2412 79),(R (R Z3952 u14 14) u48 48),Z1282⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u79 Z2426 79),Z3992⟩,⟨(R Z405 u80 80),(R u37 (R u1 Z1677 1) 37),(R u128 (R u120 Z2899 120) 128),(R Z405 u80 80)⟩,⟨(R u79 Z764 79),(R u37 (R Z1888 u5 5) 37),Z3328,(R u79 Z764 79)⟩,⟨(R Z1037 u116 116),Z2145,Z3689,(R Z1037 u116 116)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1367 u59 59),(R (R Z2591 u116 116) u122 122),Z4057⟩,⟨(R u12 Z475 12),Z1750,(R u121 Z2940 121),(R u12 Z475 12)⟩,⟨Z896,(R u101 Z1941 101),Z3488,Z896⟩,⟨(R u85 Z1103 85),Z2205,Z3756,(R u85 Z1103 85)⟩⟩,⟨⟨Z139,(R (R Z1446 u76 76) u96 96),Z2650,(R Z4121 u60 60)⟩,⟨(R u12 Z521 12),Z1785,Z3105,(R u12 Z521 12)⟩,⟨Z932,Z2042,Z3563,Z932⟩,⟨(R u85 Z1157 85),Z2263,Z3820,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z1552 u96 96) u126 126),(R u62 Z2771 62),(R Z191 u76 76)⟩,⟨(R u79 Z645 79),(R Z1839 u44 44),(R (R Z3234 u59 59) u64 64),(R u79 Z645 79)⟩,⟨Z971,(R u57 Z2067 57),Z3617,Z971⟩,⟨(R u57 Z1239 57),Z2362,Z3878,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1331,Z2488,Z4002⟩,⟨(R u65 Z440 65),(R u101 (R u65 Z1703 65) 101),(R u57 Z2923 57),(R u65 Z440 65)⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 Z1894 101),Z3339,(R (R u79 Z773 79) u80 80)⟩,⟨(R Z1041 u116 116),Z2161,Z3710,(R Z1041 u116 116)⟩⟩,⟨⟨(R u65 Z71 65),Z1388,Z2601,(R Z4085 u48 48)⟩,⟨Z492,Z1755,(R u121 Z2944 121),Z492⟩,⟨Z901,(R u37 Z1969 37),Z3506,Z901⟩,⟨(R u85 Z1109 85),Z2219,Z3778,(R u85 Z1109 85)⟩⟩,⟨⟨Z151,(R u85 Z1481 85),(R (R Z2668 u56 56) u60 60),(R Z4134 u48 48)⟩,⟨(R u79 Z551 79),Z1798,(R u57 Z3118 57),(R u79 Z551 79)⟩,⟨Z944,(R u120 Z2047 120),Z3570,Z944⟩,⟨(R u85 Z1169 85),(R Z2273 u76 76),Z3830,(R u85 Z1169 85)⟩⟩,⟨⟨Z287,Z1566,(R Z2804 u126 126),Z287⟩,⟨(R u79 Z656 79),(R Z1844 u44 44),(R u128 (R u120 Z3295 120) 128),(R u79 Z656 79)⟩,⟨Z983,(R u121 Z2093 121),Z3645,Z983⟩,⟨(R u57 Z1251 57),Z2373,Z3882,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1339 u122 122),Z2541,(R Z4012 u60 60)⟩,⟨(R u65 Z450 65),Z1724,(R u57 Z2927 57),(R u65 Z450 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1906 37),Z3432,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1062 85),(R Z2168 u122 122),Z3716,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1392,(R Z2618 u59 59),(R Z4097 u60 60)⟩,⟨Z504,Z1760,(R u121 Z3028 121),Z504⟩,⟨Z922,(R u101 Z1986 101),Z3515,Z922⟩,⟨Z1129,Z2250,Z3784,Z1129⟩⟩,⟨⟨(R Z164 u8 8),(R u85 Z1490 85),(R u37 (R u21 Z2719 21) 37),(R Z4140 u48 48)⟩,⟨(R u79 Z557 79),Z1808,(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),(R u79 Z557 79)⟩,⟨Z954,(R u120 Z2051 120),Z3577,Z954⟩,⟨(R (R Z1205 u8 8) u56 56),(R u101 Z2313 101),Z3854,(R (R Z1205 u8 8) u56 56)⟩⟩,⟨⟨(R Z296 u69 69),(R u79 Z1596 79),(R Z2829 u56 56),(R Z296 u69 69)⟩,⟨Z717,Z1859,Z3317,Z717⟩,⟨Z990,(R u121 Z2106 121),Z3654,Z990⟩,⟨(R u121 Z1274 121),Z2399,(R (R Z3909 u8 8) u48 48),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1363 u28 28) u59 59),(R Z2567 u58 58),(R Z4041 u48 48)⟩,⟨(R u12 Z463 12),Z1729,(R u121 Z2936 121),(R u12 Z463 12)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1936 101),Z3439,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2193 u44 44) u59 59),Z3722,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1429,(R Z2643 u116 116),Z4106⟩,⟨Z512,Z1770,(R u121 Z3040 121),Z512⟩,⟨Z926,(R u101 Z1997 101),Z3524,Z926⟩,⟨(R u21 Z1140 21),Z2255,Z3792,(R u21 Z1140 21)⟩⟩,⟨⟨Z179,Z1543,(R u101 (R u85 Z2745 85) 101),Z4153⟩,⟨(R u12 Z567 12),Z1813,(R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64),(R u12 Z567 12)⟩,⟨Z967,Z2055,Z3593,Z967⟩,⟨(R u120 Z1221 120),(R u101 Z2322 101),Z3873,(R u120 Z1221 120)⟩⟩,⟨⟨(R Z400 u80 80),(R u32 (R u16 Z1614 16) 32),Z2858,(R Z400 u80 80)⟩,⟨(R Z721 u80 80),(R Z1868 u116 116),Z3322,(R Z721 u80 80)⟩,⟨Z1020,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3663,Z1020⟩,⟨Z1288,Z2413,(R Z3954 u14 14),Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1317,Z2429,Z3994⟩,⟨(R u1 Z417 1),(R u37 (R u1 Z1678 1) 37),(R u128 (R u120 Z2900 120) 128),(R u1 Z417 1)⟩,⟨(R u79 Z766 79),(R u101 Z1889 101),Z3331,(R u79 Z766 79)⟩,⟨(R Z1038 u116 116),Z2148,Z3696,(R Z1038 u116 116)⟩⟩,⟨⟨(R u65 Z68 65),Z1372,(R (R Z2593 u116 116) u122 122),Z4058⟩,⟨Z479,Z1752,(R u121 Z2941 121),Z479⟩,⟨Z897,Z1957,Z3500,Z897⟩,⟨(R u85 Z1104 85),Z2213,Z3763,(R u85 Z1104 85)⟩⟩,⟨⟨Z141,(R Z1470 u30 30),Z2651,(R Z4124 u48 48)⟩,⟨(R u12 Z522 12),Z1788,(R u62 (R u57 Z3106 57) 62),(R u12 Z522 12)⟩,⟨Z936,(R u120 Z2043 120),Z3564,Z936⟩,⟨(R u85 Z1166 85),Z2266,Z3823,(R u85 Z1166 85)⟩⟩,⟨⟨Z284,(R u32 Z1557 32),(R Z2776 u56 56),Z284⟩,⟨(R u79 Z647 79),(R Z1840 u44 44),(R u128 Z3240 128),(R u79 Z647 79)⟩,⟨Z972,(R u57 Z2070 57),Z3619,Z972⟩,⟨(R u57 Z1242 57),Z2366,Z3879,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1336 u122 122),(R u57 Z2490 57),Z4004⟩,⟨(R u65 Z441 65),(R u101 (R u65 Z1704 65) 101),(R u57 Z2924 57),(R u65 Z441 65)⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 Z1895 101),Z3341,(R (R u79 Z774 79) u80 80)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2164 u122 122),Z3712,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z88,Z1389,Z2613,(R Z4086 u48 48)⟩,⟨Z495,Z1756,(R (R u121 Z2945 121) u122 122),Z495⟩,⟨Z908,(R u37 Z1970 37),Z3508,Z908⟩,⟨(R u85 Z1110 85),Z2220,Z3780,(R u85 Z1110 85)⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1482 85),(R (R Z2672 u56 56) u60 60),(R Z4135 u48 48)⟩,⟨Z554,Z1799,(R u121 Z3144 121),Z554⟩,⟨Z945,Z2048,Z3572,Z945⟩,⟨(R u85 Z1170 85),(R u101 Z2304 101),Z3833,(R u85 Z1170 85)⟩⟩,⟨⟨Z288,Z1571,Z2806,Z288⟩,⟨(R u79 Z660 79),Z1845,(R u128 (R u120 Z3298 120) 128),(R u79 Z660 79)⟩,⟨Z985,(R u121 Z2096 121),Z3651,Z985⟩,⟨(R u121 Z1265 121),(R Z2379 u126 126),Z3883,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1340 u122 122),(R Z2562 u58 58),Z4016⟩,⟨Z455,Z1726,(R u57 Z2928 57),Z455⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1911 37),Z3433,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1066 85),(R Z2169 u122 122),Z3718,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1393,Z2639,(R Z4098 u60 60)⟩,⟨Z505,Z1761,(R u121 Z3029 121),Z505⟩,⟨Z923,(R u101 Z1987 101),Z3517,Z923⟩,⟨(R u21 Z1130 21),Z2251,Z3787,(R u21 Z1130 21)⟩⟩,⟨⟨Z173,(R u85 Z1493 85),(R u37 (R u21 Z2720 21) 37),Z4141⟩,⟨Z558,Z1809,(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),Z558⟩,⟨Z956,Z2052,Z3578,Z956⟩,⟨(R u120 Z1215 120),(R u101 Z2316 101),Z3861,(R u120 Z1215 120)⟩⟩,⟨⟨(R u79 Z331 79),Z1597,(R u120 Z2838 120),(R u79 Z331 79)⟩,⟨(R Z718 u80 80),(R Z1865 u116 116),Z3318,(R Z718 u80 80)⟩,⟨(R Z1013 u28 28),(R u121 Z2109 121),Z3656,(R Z1013 u28 28)⟩,⟨(R u121 Z1277 121),(R (R Z2404 u15 15) u48 48),(R (R Z3915 u8 8) u60 60),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1364 u28 28) u59 59),Z2586,(R Z4047 u60 60)⟩,⟨Z469,Z1732,(R u121 Z2937 121),Z469⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1937 101),Z3441,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1077 21),(R (R Z2194 u44 44) u59 59),Z3724,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1435,(R Z2644 u116 116),(R Z4111 u60 60)⟩,⟨(R u12 Z515 12),Z1773,(R u121 Z3041 121),(R u12 Z515 12)⟩,⟨Z927,(R u101 Z1999 101),Z3525,Z927⟩,⟨(R u21 Z1142 21),Z2257,Z3794,(R u21 Z1142 21)⟩⟩,⟨⟨Z180,(R (R Z1548 u96 96) u126 126),(R u101 (R u85 Z2746 85) 101),(R Z4156 u60 60)⟩,⟨(R u16 (R u12 Z576 12) 16),Z1814,Z3211,(R u16 (R u12 Z576 12) 16)⟩,⟨Z968,(R u120 Z2056 120),Z3613,Z968⟩,⟨(R u120 Z1224 120),Z2325,Z3874,(R u120 Z1224 120)⟩⟩,⟨⟨(R Z401 u80 80),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u128 (R u120 Z2887 120) 128),(R Z401 u80 80)⟩,⟨Z722,(R Z1869 u116 116),Z3323,Z722⟩,⟨Z1023,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3665,Z1023⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u79 Z2415 79),(R (R Z3958 u14 14) u60 60),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1325,(R u128 Z2475 128),(R Z3999 u48 48)⟩,⟨(R u65 Z434 65),(R u101 (R u65 Z1692 65) 101),(R u128 (R u120 Z2905 120) 128),(R u65 Z434 65)⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1890 101),Z3333,(R (R u79 Z771 79) u80 80)⟩,⟨(R Z1039 u116 116),Z2154,Z3707,(R Z1039 u116 116)⟩⟩,⟨⟨(R u65 Z69 65),Z1375,Z2594,(R Z4062 u60 60)⟩,⟨(R Z484 u14 14),Z1753,(R u121 Z2942 121),(R Z484 u14 14)⟩,⟨Z898,(R u37 Z1959 37),Z3501,Z898⟩,⟨(R u85 Z1107 85),Z2217,Z3775,(R u85 Z1107 85)⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1475 85),Z2657,(R Z4130 u60 60)⟩,⟨Z532,Z1796,(R u62 (R u57 Z3112 57) 62),Z532⟩,⟨Z941,Z2044,Z3566,Z941⟩,⟨(R u85 Z1167 85),(R Z2271 u76 76),Z3824,(R u85 Z1167 85)⟩⟩,⟨⟨Z285,(R u32 Z1560 32),(R u120 Z2791 120),Z285⟩,⟨(R u79 Z648 79),(R Z1842 u44 44),(R u128 Z3241 128),(R u79 Z648 79)⟩,⟨Z980,(R u57 Z2074 57),Z3620,Z980⟩,⟨(R u57 Z1245 57),Z2368,Z3880,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1337 u122 122),(R u121 Z2516 121),Z4008⟩,⟨(R u65 Z443 65),Z1712,(R u57 Z2925 57),(R u65 Z443 65)⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1898 101),Z3359,(R (R u79 Z775 79) u80 80)⟩,⟨(R u85 Z1060 85),(R Z2166 u122 122),Z3713,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1390,(R Z2615 u59 59),Z4088⟩,⟨Z502,Z1757,(R u121 Z3026 121),Z502⟩,⟨Z920,(R u37 Z1972 37),Z3509,Z920⟩,⟨(R u85 Z1111 85),Z2221,Z3782,(R u85 Z1111 85)⟩⟩,⟨⟨Z157,(R u85 Z1487 85),(R u37 (R u21 Z2710 21) 37),(R Z4136 u48 48)⟩,⟨(R u79 Z555 79),Z1800,(R u121 Z3150 121),(R u79 Z555 79)⟩,⟨Z946,(R u120 Z2049 120),Z3574,Z946⟩,⟨Z1182,(R u101 Z2307 101),Z3835,Z1182⟩⟩,⟨⟨Z289,(R u79 Z1591 79),Z2823,Z289⟩,⟨Z705,Z1848,(R u128 (R u120 Z3307 120) 128),Z705⟩,⟨Z988,(R u121 Z2100 121),Z3652,Z988⟩,⟨(R u121 Z1268 121),Z2382,Z3885,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1341,(R Z2563 u58 58),(R Z4025 u48 48)⟩,⟨Z459,Z1727,(R (R (R u57 Z2929 57) u58 58) u59 59),Z459⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1932 101),Z3436,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1068 85),Z2170,Z3719,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1422,(R Z2641 u116 116),Z4102⟩,⟨(R Z506 u76 76),Z1763,(R u121 Z3038 121),(R Z506 u76 76)⟩,⟨Z924,(R u101 Z1995 101),Z3519,Z924⟩,⟨(R u21 Z1131 21),Z2252,Z3789,(R u21 Z1131 21)⟩⟩,⟨⟨Z174,Z1496,(R u101 (R u85 Z2736 85) 101),(R Z4145 u60 60)⟩,⟨(R Z562 u76 76),Z1810,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64),(R Z562 u76 76)⟩,⟨Z959,(R u120 Z2053 120),Z3579,Z959⟩,⟨(R u120 Z1218 120),(R u101 Z2317 101),Z3866,(R u120 Z1218 120)⟩⟩,⟨⟨(R u79 Z334 79),(R u79 Z1598 79),(R u120 Z2839 120),(R u79 Z334 79)⟩,⟨(R Z719 u80 80),Z1866,Z3319,(R Z719 u80 80)⟩,⟨(R Z1014 u28 28),Z2112,Z3660,(R Z1014 u28 28)⟩,⟨(R u121 Z1280 121),Z2409,(R Z3944 u14 14),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1365 u28 28) u59 59),(R (R Z2588 u116 116) u122 122),Z4049⟩,⟨(R u12 Z473 12),Z1735,(R u121 Z2938 121),(R u12 Z473 12)⟩,⟨Z883,(R u101 Z1938 101),Z3443,Z883⟩,⟨(R u21 Z1080 21),(R (R Z2195 u44 44) u59 59),Z3752,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1441 u76 76) u96 96),(R Z2645 u116 116),Z4113⟩,⟨(R u12 Z516 12),Z1774,(R u128 Z3097 128),(R u12 Z516 12)⟩,⟨Z929,Z2009,Z3546,Z929⟩,⟨(R u21 Z1144 21),Z2260,Z3795,(R u21 Z1144 21)⟩⟩,⟨⟨Z183,(R (R Z1549 u96 96) u126 126),Z2753,(R Z4157 u60 60)⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1817,(R (R Z3232 u59 59) u64 64),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨Z969,(R u120 Z2057 120),Z3614,Z969⟩,⟨(R u120 Z1227 120),Z2356,Z3875,(R u120 Z1227 120)⟩⟩,⟨⟨(R Z403 u80 80),(R u37 (R u1 Z1666 1) 37),(R u128 (R u120 Z2893 120) 128),(R Z403 u80 80)⟩,⟨(R Z723 u80 80),(R Z1870 u116 116),Z3325,(R Z723 u80 80)⟩,⟨Z1029,(R (R Z2141 u44 44) u58 58),Z3668,Z1029⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u79 Z2417 79),(R Z3960 u14 14),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
