import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2695528 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131951059927056) (lf 155653) (lf 155653)) (lf 1433773) (lf 936859236700815496) (lf 9298240007368015970476)) (node (node (lf 11342585993) (lf 13087719478) (lf 11342585993) (lf 11342585993)) (lf 106114751783081) (lf 53331750363153) (lf 16980599003)) (node (node (lf 12282159239) (lf 16913186902) (lf 12282159239) (lf 12282159239)) (lf 4228341787) (lf 104576584825608357357961242) (lf 3178789)) (node (lf 1466531) (lf 1153027620096835744) (lf 1153045214430625952) (lf 3473751))) (node (node (node (lf 4630618117) (lf 14227767331) (lf 4630618117) (lf 4630618117)) (lf 7315234853) (lf 1053962173398220994) (lf 1657386792662171696)) (node (node (lf 1187857) (lf 123158187999296) (lf 1187857) (lf 1187857)) (lf 7084346957107568115856) (lf 132505178546321) (lf 210014909087806)) (node (node (lf 10738647176) (lf 2064491) (lf 10738647176) (lf 10738647176)) (lf 4362575917) (lf 123709890978005) (lf 3178801)) (node (lf 125905424130181) (lf 55531042086981) (lf 1044961022799544484) (lf 3506533))) (node (node (node (lf 2617319431) (lf 2064547) (lf 2617319431) (lf 2617319431)) (lf 7449485359) (lf 13758931085) (lf 9445818463007429755056)) (node (node (lf 14161191059) (lf 15302418532) (lf 14161191059) (lf 14161191059)) (lf 12282388627) (lf 14430134419) (lf 1157563658807279808)) (node (lf 10805797015) (lf 4362592303) (lf 6510338127) (lf 3473729)) (node (lf 100617059377319) (lf 1630279) (lf 136905372803273) (lf 3482023))) (node (node (node (lf 22541129293831) (lf 100067638165556) (lf 22541129293831) (lf 22541129293831)) (lf 1450033) (lf 16040730831) (lf 1859763)) (node (node (lf 12147925125) (lf 16644636744) (lf 12147925125) (lf 12147925125)) (lf 103366241058964) (lf 52232641372183) (lf 3547567)) (node (lf 1581217) (lf 1441187619047702560) (lf 53332555735073) (lf 3195211)) (node (lf 1333091880732491784) (lf 40136939708425) (lf 2056427) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 11275624488) (lf 1335429) (lf 1335429)) (lf 1433763) (lf 1044949476249731208) (lf 7584210991)) (node (node (lf 7379454313395251101828) (lf 123157516910646) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132504104607919) (lf 123709085573321) (lf 139105067049149)) (node (node (lf 14429642899) (lf 131956428636256) (lf 14429642899) (lf 14429642899)) (lf 12685107355) (lf 14967070875) (lf 3309863)) (node (lf 55528357437477) (lf 680003) (lf 1876069) (lf 3211615))) (node (node (node (lf 10000343173) (lf 15033172003) (lf 10000343173) (lf 10000343173)) (lf 11879686285) (lf 7315529805) (lf 132507057856721)) (node (node (lf 82209907429036952849055752) (lf 131954281152576) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8855301943827497287824) (lf 8855446076609906966672) (lf 141304224751857)) (node (node (lf 14698373275) (lf 2064632) (lf 14698373275) (lf 14698373275)) (lf 139100906021045) (lf 139103322218709) (lf 3506485)) (node (lf 6641602578041397330052) (lf 97926681115943859833552900) (lf 7449665575) (lf 3424615))) (node (node (node (lf 4765048839) (lf 11274838056) (lf 4765048839) (lf 4765048839)) (lf 7449600047) (lf 8707854109071898083468) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 16107724912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 29140480991253) (lf 1531274456545771540) (lf 3187075)) (node (lf 14966841505) (lf 12953575611) (lf 123710025195735) (lf 3178821)) (node (lf 819750800968704162) (lf 47833655336967) (lf 1117024664621449416) (lf 3391859))) (node (node (node (lf 40134925950981) (lf 109963242962996) (lf 40134925950981) (lf 40134925950981)) (lf 35737416622097) (lf 13893165199) (lf 16712130743)) (node (node (lf 954862087049461892) (lf 125358553464916) (lf 954862087049461892) (lf 954862087049461892)) (lf 1396149973036711958) (lf 1540282755446259734) (lf 3326217)) (node (lf 15101075617) (lf 106115691421873) (lf 1585320401457250336) (lf 3391821)) (node (lf 128104447402121) (lf 1477220814650114056) (lf 13429734148749317144620) (lf 92368640737296)))) (node (node (node (node (lf 1597575) (lf 12215148598) (lf 1597575) (lf 1597575)) (lf 1925307) (lf 1679555) (lf 909359)) (node (node (lf 1216014783430647814) (lf 131953610063926) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 132503030833321) (lf 123709085573265) (lf 1153060609606910172)) (node (node (lf 14429905047) (lf 15772450916) (lf 14429905047) (lf 14429905047)) (lf 16845856923) (lf 1810525) (lf 3457321)) (node (lf 55528894341157) (lf 1728707) (lf 1603336999258325028) (lf 3440993))) (node (node (node (lf 11074117765) (lf 1925155) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 7315496973) (lf 141303419314385)) (node (node (lf 7674638247921714299016) (lf 13423370312) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3959857203) (lf 5704933395) (lf 141304224686273)) (node (lf 4093911061) (lf 139100905971885) (lf 1135030266232520916) (lf 3424567)) (node (lf 30239724216359) (lf 117111478853765) (lf 196819963920422) (lf 3178861))) (node (node (node (lf 10134610055) (lf 117659019165736) (lf 10134610055) (lf 10134610055)) (lf 11879702671) (lf 7449747535) (lf 2056439)) (node (node (lf 46732801122323) (lf 2064579) (lf 46732801122323) (lf 46732801122323)) (lf 1387137825643986964) (lf 121510330785941) (lf 3293443)) (node (lf 999903581619536014) (lf 12819325111) (lf 15101321423) (lf 3227975)) (node (lf 1384489) (lf 98530627489893313900199942) (lf 1117024664621220008) (lf 3187075))) (node (node (node (lf 9731907719) (lf 125356405981236) (lf 9731907719) (lf 9731907719)) (lf 62125695672361) (lf 53331750412361) (lf 140754200477928)) (node (node (lf 1252030384766599174) (lf 16644735060) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 100617327796375) (lf 999917328870719638) (lf 3522833)) (node (lf 123708011454609) (lf 106115557105825) (lf 141302345490593) (lf 3375445)) (node (lf 128104984289417) (lf 110514274869385) (lf 132507057823949) (lf 9664225296)))) (node (node (node (node (lf 1089541) (lf 1335363) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 1794255) (lf 62129856946257)) (node (node (lf 13892722831) (lf 13087801408) (lf 13892722831) (lf 13892722831)) (lf 106114751733905) (lf 132506252353741) (lf 1153060608667254972)) (node (node (lf 87970997764232) (lf 16107044971) (lf 87970997764232) (lf 87970997764232)) (lf 4362575931) (lf 53332555767885) (lf 3195179)) (node (lf 99517413531813) (lf 55530505183301) (lf 128108474179749) (lf 3539297))) (node (node (node (lf 13221798021) (lf 16107462768) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 15906513101) (lf 9445818464107210014896)) (node (node (lf 1543675923) (lf 14362894422) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 14430150867) (lf 141303956119745)) (node (lf 6241624085) (lf 35738356244535) (lf 53332690034775) (lf 3350935)) (node (lf 2751782919) (lf 7822338331541218279556) (lf 132506789388457) (lf 3375473))) (node (node (node (lf 13355901063) (lf 15771959336) (lf 13355901063) (lf 13355901063)) (lf 12819226767) (lf 7449731087) (lf 2056419)) (node (node (lf 46732801122309) (lf 125357748158536) (lf 46732801122309) (lf 46732801122309)) (lf 103366241173668) (lf 117112082825364) (lf 3416479)) (node (lf 6509830161) (lf 35738356260913) (lf 1843297) (lf 3424585)) (node (lf 10920688686960707141640) (lf 118211393151111) (lf 1007723) (lf 3383707))) (node (node (node (lf 110510650499205) (lf 16644472884) (lf 110510650499205) (lf 110510650499205)) (lf 62126769446953) (lf 62127843418185) (lf 2056315)) (node (node (lf 14429642899) (lf 14362173526) (lf 14429642899) (lf 14429642899)) (lf 1107986125593821334) (lf 9076798001593970114710) (lf 3211543)) (node (lf 417827) (lf 869299194305052832) (lf 1013431976714698912) (lf 3539285)) (node (lf 1044931881915957384) (lf 114912455598217) (lf 132507057627309) (lf 117657408552976))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644177936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417379) (lf 8560226109437932765320) (lf 1957999)) (node (node (lf 13490069641) (lf 109963377180726) (lf 13490069641) (lf 13490069641)) (lf 97318524493969) (lf 62127843385361) (lf 16980598971)) (node (node (lf 14429642887) (lf 125359358771296) (lf 14429642887) (lf 14429642887)) (lf 8254906427) (lf 14967087323) (lf 3227941)) (node (lf 1859747) (lf 1597507) (lf 1859683) (lf 3490135))) (node (node (node (lf 2483200005) (lf 14228414548) (lf 2483200005) (lf 2483200005)) (lf 7315365933) (lf 1679437) (lf 13577312605488510795824)) (node (node (lf 26939175854089) (lf 125357211287616) (lf 26939175854089) (lf 26939175854089)) (lf 8855301943827497320616) (lf 132506252353681) (lf 210014908956734)) (node (node (lf 10738630792) (lf 2064619) (lf 10738630792) (lf 10738630792)) (lf 4094074925) (lf 139103322218715) (lf 3375413)) (node (lf 125906229502117) (lf 55531042021381) (lf 1062975421309026468) (lf 3539301))) (node (node (node (lf 4764803079) (lf 98967321215016) (lf 4764803079) (lf 4764803079)) (lf 4228243495) (lf 15906611405) (lf 1007715)) (node (node (lf 10403111059) (lf 1925187) (lf 10403111059) (lf 10403111059)) (lf 12550824083) (lf 1744981) (lf 1157561459784024256)) (node (lf 12819112091) (lf 4228341815) (lf 6376087639) (lf 3506497)) (node (lf 96218610196615) (lf 47834058006599) (lf 136905372803241) (lf 3506545))) (node (node (node (lf 40133315338247) (lf 105565196386356) (lf 40133315338247) (lf 40133315338247)) (lf 35737416622121) (lf 14027448463) (lf 1728691)) (node (node (lf 14295408773) (lf 16913072200) (lf 14295408773) (lf 14295408773)) (lf 1499191) (lf 1540282755446358086) (lf 3383707)) (node (lf 1843361) (lf 11806208975238779502624) (lf 1585320401457348688) (lf 3244363)) (node (lf 97318121824421) (lf 44535120437257) (lf 1941613) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 12080021539) (lf 1597573) (lf 1597573)) (lf 1532079) (lf 745551) (lf 7584211023)) (node (node (lf 3020038157) (lf 125356540198966) (lf 3020038157) (lf 3020038157)) (lf 132503030849681) (lf 132505178595529) (lf 141304224653501)) (node (node (lf 118209782145171) (lf 16644833376) (lf 118209782145171) (lf 118209782145171)) (lf 12819325083) (lf 14698569883) (lf 3375401)) (node (lf 29139809902597) (lf 811075) (lf 59930162520101) (lf 3318163))) (node (node (node (lf 11074084997) (lf 15033720928) (lf 11074084997) (lf 11074084997)) (lf 15906250925) (lf 6241755205) (lf 132507057856689)) (node (node (lf 114910844690577) (lf 16644571200) (lf 114910844690577) (lf 114910844690577)) (lf 8855301943827363070096) (lf 1728595) (lf 141304224751841)) (node (lf 119859250946194) (lf 106115557138605) (lf 139103322218701) (lf 3522869)) (node (lf 8412490009117514285188) (lf 117111747322053) (lf 196819964149830) (lf 3457383))) (node (node (node (lf 10134560903) (lf 13087604776) (lf 10134560903) (lf 10134560903)) (lf 7449468943) (lf 1695823) (lf 811059)) (node (node (lf 1220629) (lf 2031683) (lf 1220629) (lf 1220629)) (lf 33538661720085) (lf 1531270608053633044) (lf 3195139)) (node (lf 855771900466610318) (lf 106115691372719) (lf 15101321435) (lf 3227973)) (node (lf 783718705347707014) (lf 4899528711) (lf 1117024664621449384) (lf 3539315))) (node (node (node (lf 40134926016521) (lf 116560312827956) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446959) (lf 16040845519) (lf 16577650871)) (node (node (lf 1237015) (lf 14227955796) (lf 1237015) (lf 1237015)) (lf 1396146124410372118) (lf 118211661586583) (lf 3293455)) (node (lf 12953329809) (lf 141300197744829) (lf 1585320401323032608) (lf 3359055)) (node (lf 97318121808009) (lf 1477224663142154248) (lf 13429734148749316948012) (lf 98965710602256)))) (node (node (node (node (lf 1335443) (lf 12885426211) (lf 1335443) (lf 1335443)) (lf 1053944579064430754) (lf 1794253) (lf 132507191861423)) (node (node (lf 9731956871) (lf 16644489270) (lf 9731956871) (lf 9731956871)) (lf 106114751766673) (lf 123709085556937) (lf 1153060609606910140)) (node (node (lf 118209782145159) (lf 131956697071716) (lf 118209782145159) (lf 118209782145159)) (lf 9224227824150620029082) (lf 53332555817045) (lf 3506473)) (node (lf 55528894275589) (lf 1859779) (lf 1603340847750348836) (lf 3473761))) (node (node (node (lf 13221601413) (lf 1335403) (lf 13221601413) (lf 13221601413)) (lf 12684992653) (lf 100344827939109294114897932) (lf 141303419314353)) (node (node (lf 7674638256168252850312) (lf 14227767363) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3557187603) (lf 6107619411) (lf 141304224555201)) (node (lf 6241394709) (lf 864795044787683500) (lf 1135030266232520908) (lf 3473719)) (node (lf 3154452519) (lf 125907571875973) (lf 1612349146315407398) (lf 3244397))) (node (node (node (lf 11208351879) (lf 123156577386536) (lf 11208351879) (lf 11208351879)) (lf 16040468655) (lf 6375989319) (lf 2023651)) (node (node (lf 3556941829) (lf 116561655005256) (lf 3556941829) (lf 3556941829)) (lf 11363464594523139899412) (lf 121510330671253) (lf 3318163)) (node (lf 999903581216882830) (lf 12819292335) (lf 14967070935) (lf 3342663)) (node (lf 22542605918217) (lf 118211393167559) (lf 893035) (lf 3219847))) (node (node (node (lf 11342520455) (lf 12080472116) (lf 11342520455) (lf 11342520455)) (lf 35737416605713) (lf 62127843434569) (lf 17181909238)) (node (node (lf 1252047976952643590) (lf 16913170516) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 855784546461073558) (lf 1108007568553951382) (lf 3391763)) (node (lf 1335331) (lf 141300197728433) (lf 141302345474209) (lf 3391829)) (node (lf 792726454291169416) (lf 128107132035271) (lf 132507057823917) (lf 13087408144)))) (node (node (node (node (lf 1409359877) (lf 1597603) (lf 1409359877) (lf 1409359877)) (lf 7315267629) (lf 1925327) (lf 62129856946225)) (node (node (lf 11745222791) (lf 109964048269376) (lf 11745222791) (lf 11745222791)) (lf 132504104607913) (lf 123709085556881) (lf 8255168575)) (node (node (lf 87970997764232) (lf 16108052592) (lf 87970997764232) (lf 87970997764232)) (lf 4094124085) (lf 6510321749) (lf 3244331)) (node (lf 125905692598437) (lf 55531042054213) (lf 130307497435301) (lf 3375461))) (node (node (node (lf 7231862348606289805445) (lf 2031651) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433647) (lf 14027432077) (lf 8892402629997261095088)) (node (node (lf 82814444134824463330082835) (lf 15033172035) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550840499) (lf 14698586323) (lf 141303419248833)) (node (lf 6241624077) (lf 4362592315) (lf 6510338139) (lf 3375425)) (node (lf 3691372583) (lf 8412634141899923931268) (lf 136904835899593) (lf 3408241))) (node (node (node (lf 13356032135) (lf 131952670539816) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 100949364644900102929432590) (lf 2056403)) (node (node (lf 12147925139) (lf 13422649416) (lf 12147925139) (lf 12147925139)) (lf 103366241173652) (lf 990909030104334484) (lf 3449251)) (node (lf 6510092321) (lf 35738221944865) (lf 53332690051153) (lf 3457353)) (node (lf 1333091880732508196) (lf 927851487757353094) (lf 1941739) (lf 3408255))) (node (node (node (lf 11342520453) (lf 16912908340) (lf 11342520453) (lf 11342520453)) (lf 62125695639569) (lf 44535388905489) (lf 1007707)) (node (node (lf 1237127) (lf 15772336214) (lf 1237127) (lf 1237127)) (lf 1107989974220062870) (lf 1794139) (lf 3293463)) (node (lf 811043) (lf 1153027620231151792) (lf 1153045214564941984) (lf 3359063)) (node (lf 1044931881915941000) (lf 128106595131529) (lf 139104127590605) (lf 123154966773776))))) (node (node (node (node (node (lf 1106053) (lf 16912613392) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 1044945627757707400) (lf 925807)) (node (node (lf 110512261177481) (lf 116560447045686) (lf 110512261177481) (lf 110512261177481)) (lf 132503030849705) (lf 62128917192721) (lf 141304224768221)) (node (node (lf 14429905047) (lf 15033262176) (lf 14429905047) (lf 14429905047)) (lf 12819341499) (lf 14832853203) (lf 3309861)) (node (lf 1351717) (lf 565315) (lf 827491) (lf 3539287))) (node (node (node (lf 4630683653) (lf 14362001443) (lf 4630683653) (lf 4630683653)) (lf 11879686309) (lf 5436448837) (lf 1657386792661942320)) (node (node (lf 82209907429036952849072140) (lf 12885778496) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8855234388183685070992) (lf 8855446076609906966728) (lf 210014103650366)) (node (node (lf 12550627475) (lf 16644964464) (lf 12550627475) (lf 12550627475)) (lf 106115557187765) (lf 139103053766869) (lf 3391797)) (node (lf 125905692565637) (lf 97926090784102505085681668) (lf 1062977070777794724) (lf 3359079))) (node (node (node (lf 2617434119) (lf 100066832859176) (lf 2617434119) (lf 2617434119)) (lf 7449468967) (lf 14832738445) (lf 1007699)) (node (node (lf 12013723795) (lf 1925315) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 1531274456545771588) (lf 9482761497348356702400)) (node (lf 14966595739) (lf 4228309039) (lf 6376054863) (lf 3522881)) (node (lf 100616656707719) (lf 5302198343) (lf 132506789159081) (lf 3539313))) (node (node (node (lf 40134925950983) (lf 12080144436) (lf 40134925950983) (lf 40134925950983)) (lf 26941189333009) (lf 14966972615) (lf 1126035161941164210)) (node (node (lf 14295670933) (lf 117661971955796) (lf 14295670933) (lf 14295670933)) (lf 34638307581975) (lf 1540282755446358038) (lf 3178761)) (node (lf 12953329809) (lf 1441187619047604256) (lf 1585320401457348640) (lf 3293515)) (node (lf 92919941079177) (lf 1477224663142154308) (lf 62129722662989) (lf 9663963152)))) (node (node (node (node (lf 1204359) (lf 12080930868) (lf 1204359) (lf 1204359)) (lf 1925295) (lf 12175328519692063703106) (lf 7584210991)) (node (node (lf 112161729937549) (lf 12214689846) (lf 112161729937549) (lf 112161729937549)) (lf 106114751766697) (lf 114912858284177) (lf 141304224522429)) (node (node (lf 12282159239) (lf 16913268832) (lf 12282159239) (lf 12282159239)) (lf 16845889723) (lf 16846119067) (lf 3408169)) (node (lf 55528894308389) (lf 1614019) (lf 1603340847750594628) (lf 3375457))) (node (node (node (lf 13221568645) (lf 15301640227) (lf 13221568645) (lf 13221568645)) (lf 12684992677) (lf 7315497029) (lf 141303419347153)) (node (node (lf 6493974569610265067656) (lf 16913006656) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466419) (lf 5839167571) (lf 141304224751809)) (node (lf 4093861909) (lf 139101174472885) (lf 139103053717709) (lf 3359031)) (node (lf 8412526040113556504708) (lf 125907840344261) (lf 196819964149798) (lf 3506535))) (node (node (node (lf 11208302727) (lf 109962437656616) (lf 11208302727) (lf 11208302727)) (lf 11879702695) (lf 5436465223) (lf 679987)) (node (node (lf 3556941843) (lf 2031811) (lf 3556941843) (lf 3556941843)) (lf 1387141674136125476) (lf 12544200348022960848916) (lf 3227907)) (node (lf 999887088542466190) (lf 12953575607) (lf 123710025162959) (lf 3342661)) (node (lf 819747502366670982) (lf 5839118407) (lf 1080992018976014504) (lf 3252619))) (node (node (node (lf 9740061023700435124228) (lf 117659824472116) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 35737416605737) (lf 16040714383) (lf 141303956300009)) (node (node (lf 47832446984211) (lf 15772319828) (lf 47832446984211) (lf 47832446984211)) (lf 1396149973036613654) (lf 135804653068487) (lf 3457297)) (node (lf 15100813457) (lf 141300197744817) (lf 123710025212113) (lf 3490127)) (node (lf 128104984289445) (lf 1477224663142137864) (lf 13429720636300764741676) (lf 100065222246416)))) (node (node (node (node (lf 1597587) (lf 12886237248) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 1925325) (lf 131407344681134)) (node (node (lf 96216999387271) (lf 16912924726) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607917) (lf 132505178579145) (lf 1153060609606779068)) (node (node (lf 10134659209) (lf 16644866148) (lf 10134659209) (lf 10134659209)) (lf 1548349) (lf 6510321755) (lf 3522857)) (node (lf 88253503491431971867082756) (lf 1613893) (lf 130307766132933) (lf 3490145))) (node (node (node (lf 11074183301) (lf 1925283) (lf 11074183301) (lf 11074183301)) (lf 15906349229) (lf 14027432133) (lf 141303419117745)) (node (node (lf 7674638256168252833928) (lf 14228676692) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959873587) (lf 5839151123) (lf 141303956250849)) (node (lf 6241624097) (lf 1135012671898730668) (lf 1135030266232471756) (lf 3506487)) (node (lf 30239321546759) (lf 125908377247941) (lf 136905372803301) (lf 3309933))) (node (node (node (lf 13355835527) (lf 125355600674856) (lf 13355835527) (lf 13355835527)) (lf 12819226791) (lf 7449731143) (lf 2023635)) (node (node (lf 5704425477) (lf 117661166649416) (lf 5704425477) (lf 5704425477)) (lf 1387141674136010772) (lf 120960574963908) (lf 3326211)) (node (lf 1318945) (lf 864796144299327662) (lf 14967038159) (lf 3375433)) (node (lf 26940786663433) (lf 113812943986823) (lf 909419) (lf 3416479))) (node (node (node (lf 13490004103) (lf 15772057652) (lf 13490004103) (lf 13490004103)) (lf 62126769446957) (lf 62128917192783) (lf 16712122600)) (node (node (lf 1237139) (lf 123159664394326) (lf 1237139) (lf 1237139)) (lf 1107989974220161190) (lf 1108003719927611542) (lf 3490067)) (node (lf 303139) (lf 141300197728417) (lf 141302345375905) (lf 3473749)) (node (lf 1044931881915957412) (lf 128106595147913) (lf 139104396091597) (lf 109960827043856)))) (node (node (node (node (lf 2483101701) (lf 13422362659) (lf 2483101701) (lf 2483101701)) (lf 4094009381) (lf 1794243) (lf 62129722499121)) (node (node (lf 13892706439) (lf 116561118134336) (lf 13892706439) (lf 13892706439)) (lf 132503030800529) (lf 132506252353737) (lf 7449862207)) (node (node (lf 10738647188) (lf 2031723) (lf 10738647188) (lf 10738647188)) (lf 35738221977645) (lf 6510321741) (lf 3309867)) (node (lf 99517145063557) (lf 46734143692805) (lf 1062977070778040516) (lf 3391845))) (node (node (node (lf 1105927) (lf 2031779) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 14832738501) (lf 9445818464107209818288)) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 14295916691) (lf 1157563659344281824)) (node (lf 10478164998020239933460) (lf 35738356211759) (lf 53332690001999) (lf 3408193)) (node (lf 3691307015) (lf 8412670170696942895236) (lf 136904835899561) (lf 3441009))) (node (node (node (lf 7305658333200028598407) (lf 16644374568) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452239) (lf 14027448519) (lf 2056371)) (node (node (lf 14295408787) (lf 15772221512) (lf 14295408787) (lf 14295408787)) (lf 99517749035156) (lf 120960574849172) (lf 3482023)) (node (lf 53330676293649) (lf 11806208975238779502624) (lf 53332690051105) (lf 3490121)) (node (lf 1333088032240467976) (lf 963883583311200390) (lf 1958123) (lf 3441023))) (node (node (node (lf 13490004101) (lf 105565330604086) (lf 13490004101) (lf 13490004101)) (lf 62126769446929) (lf 62128917192781) (lf 1007675)) (node (node (lf 1499287) (lf 131955757547606) (lf 1499287) (lf 1499287)) (lf 9076653868811560468630) (lf 6376104027) (lf 3490077)) (node (lf 1351843) (lf 1153027620231151776) (lf 9445746397716005126304) (lf 3408215)) (node (lf 876591) (lf 128107132035209) (lf 139104127590573) (lf 125353990062096))))) (node (node (node (node (node (lf 1204357) (lf 11274616867) (lf 1204357) (lf 1204357)) (lf 1925293) (lf 1044949476249747592) (lf 7584211023)) (node (node (lf 13490266249) (lf 117659958689846) (lf 13490266249) (lf 13490266249)) (lf 106114751783057) (lf 101553901283135817486237712) (lf 141304224768189)) (node (node (lf 12282159251) (lf 15772418144) (lf 12282159251) (lf 12282159251)) (lf 12685107379) (lf 14832853147) (lf 3227943)) (node (lf 29140078370853) (lf 581699) (lf 1053967672365564066) (lf 3440987))) (node (node (node (lf 4630814725) (lf 14362632278) (lf 4630814725) (lf 4630814725)) (lf 12685025453) (lf 6241787981) (lf 1657386792527724592)) (node (node (lf 82209907429036952849072136) (lf 15772155968) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8855301943827497320592) (lf 8855378520966094717072) (lf 1720442135247568958)) (node (node (lf 14698111123) (lf 16913399920) (lf 14698111123) (lf 14698111123)) (lf 139101174472891) (lf 123709890928845) (lf 3473717)) (node (lf 125906229436549) (lf 97926681079912863791333380) (lf 7449894951) (lf 3408231))) (node (node (node (lf 4764917767) (lf 105564391079976) (lf 4764917767) (lf 4764917767)) (lf 4228243471) (lf 15906480269) (lf 1007667)) (node (node (lf 14161240211) (lf 16107044931) (lf 14161240211) (lf 14161240211)) (lf 33538661834789) (lf 12544200348022960848916) (lf 3162371)) (node (lf 12819112087) (lf 106115691405495) (lf 12913153249393756520526) (lf 3547567)) (node (lf 100617059360903) (lf 5839069255) (lf 136904835670185) (lf 3359091))) (node (node (node (lf 22541129293829) (lf 13087703092) (lf 22541129293829) (lf 22541129293829)) (lf 62125695688745) (lf 16040714439) (lf 16712130775)) (node (node (lf 117110136283269) (lf 123159530176596) (lf 117110136283269) (lf 117110136283269)) (lf 1396149973036711974) (lf 1540278906820018198) (lf 3293449)) (node (lf 15100813457) (lf 1441187618913386528) (lf 12986944728738600452128) (lf 3342667)) (node (lf 128104984289447) (lf 12101424440460528091144) (lf 62129722662957) (lf 10939924496)))) (node (node (node (node (lf 1335431) (lf 12214255651) (lf 1335431) (lf 1335431)) (lf 1532067) (lf 1695949) (lf 909391)) (node (node (lf 112161729912964) (lf 15772074038) (lf 112161729912964) (lf 112161729912964)) (lf 97318390276241) (lf 132506252353743) (lf 139104127525053)) (node (node (lf 14429642887) (lf 15301697636) (lf 14429642887) (lf 14429642887)) (lf 12550824091) (lf 9224371956933029675162) (lf 3424553)) (node (lf 55528088969221) (lf 1630403) (lf 1603340847750594596) (lf 3408225))) (node (node (node (lf 10000375941) (lf 15302156388) (lf 10000375941) (lf 10000375941)) (lf 11611185293) (lf 7315628109) (lf 141303419347121)) (node (node (lf 7674566190327676371080) (lf 13422362691) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3691421747) (lf 6107603027) (lf 141304224686305)) (node (lf 6241624091) (lf 139101174472877) (lf 1008927827197329612) (lf 3408183)) (node (lf 1368103) (lf 125908377215173) (lf 196819158614054) (lf 3539303))) (node (node (node (lf 13355786375) (lf 116559507521576) (lf 13355786375) (lf 13355786375)) (lf 12819243183) (lf 6376005711) (lf 1666398938913718322)) (node (node (lf 5704425491) (lf 2064451) (lf 5704425491) (lf 5704425491)) (lf 1387141674136125460) (lf 1531274456545656852) (lf 3252619)) (node (lf 999903581619568790) (lf 12953575599) (lf 15101321431) (lf 3211591)) (node (lf 819750800901554310) (lf 5839052807) (lf 1117020815994978472) (lf 3449251))) (node (node (node (lf 9740205138888510980100) (lf 123157382692916) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 26941055115281) (lf 1712209) (lf 140754200477928)) (node (node (lf 47832446984199) (lf 131955623329876) (lf 47832446984199) (lf 47832446984199)) (lf 11437260579116744491030) (lf 1108007568553951430) (lf 3490065)) (node (lf 15101075617) (lf 141300197744801) (lf 123710025212065) (lf 3178833)) (node (lf 128104447385737) (lf 128106595147973) (lf 139104396091621) (lf 105562780467216)))) (node (node (node (node (lf 873787397950718084) (lf 1597475) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 1695939) (lf 1974385)) (node (node (lf 11745239183) (lf 12885450816) (lf 11745239183) (lf 11745239183)) (lf 132503030833297) (lf 114912724066449) (lf 1139548160517701820)) (node (node (lf 10805764233) (lf 16913301604) (lf 10805764233) (lf 10805764233)) (lf 35738222026805) (lf 6241869909) (lf 3162411)) (node (lf 88255274378863047984037892) (lf 46734412161093) (lf 130307766132901) (lf 3514795))) (node (node (node (lf 13221666949) (lf 16107044899) (lf 13221666949) (lf 13221666949)) (lf 15906218125) (lf 14832771277) (lf 9445818464107210014928)) (node (node (lf 1204243) (lf 14362001475) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 6107586579) (lf 141303956250817)) (node (lf 4093812749) (lf 1564735) (lf 1826911) (lf 3522871)) (node (lf 3691323431) (lf 125908377182341) (lf 132506789388489) (lf 3342701))) (node (node (node (lf 11208417415) (lf 11275165736) (lf 11208417415) (lf 11208417415)) (lf 11745419407) (lf 5302181903) (lf 2023603)) (node (node (lf 5704687637) (lf 123158724870216) (lf 5704687637) (lf 5704687637)) (lf 103915996881045) (lf 120960574963860) (lf 3350935)) (node (lf 4362346513) (lf 1581121) (lf 1008928926708973774) (lf 3408201)) (node (lf 26940786647049) (lf 118210990497927) (lf 876643) (lf 3359103))) (node (node (node (lf 9731907717) (lf 131953475846196) (lf 9731907717) (lf 9731907717)) (lf 35737416572945) (lf 53331750395977) (lf 17181909224)) (node (node (lf 12282159251) (lf 125358687682646) (lf 12282159251) (lf 12282159251)) (lf 1107989974220161174) (lf 1108007568553853078) (lf 3162391)) (node (lf 319523) (lf 141300197630113) (lf 1153045214564942032) (lf 3490133)) (node (lf 1044928033423917192) (lf 128107132035269) (lf 139104396091565) (lf 116557896908816)))) (node (node (node (node (lf 4630585349) (lf 13423108168) (lf 4630585349) (lf 4630585349)) (lf 3020201997) (lf 1925339) (lf 1657386792662171728)) (node (node (lf 927837190414786694) (lf 117660629778496) (lf 927837190414786694) (lf 927837190414786694)) (lf 132504104607889) (lf 123709085524113) (lf 210014909087838)) (node (node (lf 10067542152) (lf 2031851) (lf 10067542152) (lf 10067542152)) (lf 4362575925) (lf 6241820749) (lf 3326251)) (node (lf 125906229469349) (lf 55530236715013) (lf 1062977070778040484) (lf 3457381))) (node (node (node (lf 1543577607) (lf 2064419) (lf 1543577607) (lf 1543577607)) (lf 4228259887) (lf 15906480325) (lf 9445818464106941382832)) (node (node (lf 10403094675) (lf 15301640259) (lf 10403094675) (lf 10403094675)) (lf 12550856883) (lf 14698602707) (lf 1157563659344281792)) (node (lf 10478164998020239884300) (lf 4362592311) (lf 6510338135) (lf 3440961)) (node (lf 88858040197222780681601030) (lf 8412670172895966150788) (lf 128108474212521) (lf 3457393))) (node (node (node (lf 1122313) (lf 16912810024) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 14966989007) (lf 1859795)) (node (node (lf 117110136283283) (lf 131954818023496) (lf 117110136283283) (lf 117110136283283)) (lf 846776247694688404) (lf 1761367) (lf 3514795)) (node (lf 1319057) (lf 1441187619047702576) (lf 53332689952801) (lf 3162443)) (node (lf 1333091880732508168) (lf 1646665) (lf 1925347) (lf 3473791))) (node (node (node (lf 110512261111941) (lf 12214362166) (lf 110512261111941) (lf 110512261111941)) (lf 91882494649641645491191824) (lf 62128917192777) (lf 8255135803)) (node (node (lf 1761431) (lf 16644751446) (lf 1761431) (lf 1761431)) (lf 4228358203) (lf 6376087635) (lf 3522845)) (node (lf 1368227) (lf 1153027620231053472) (lf 1153045214564843680) (lf 3424599)) (node (lf 10994736881380318609442) (lf 1044949476249747652) (lf 8855504637150434525356) (lf 15771762704))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x138a495c3c709c5 0xbea496c3cd0a7a 0x1e42179c2f30cae 0xae417b42fb8f9e) (w 0x24c625684e4925f 0x1e72499c6450d45 0x24de3dd89358faa 0x1d5449cc7d90ef5)) (q (w 0x16bc32582ea9277 0x1b7436f87ab0e6a 0x6dc27487810f06 0x1f6439646dd878e) (w 0xd140d882e6927b 0x1c0438d819703fe 0x1b1c36686c90d9e 0x1814350493f8006))) (q (q (w 0x17bc01b83ba9283 0x1a0434884d509ae 0x191c17449438976 0x1f7439a86a3128b) (w 0x1dfc3c186db0dbe 0x15442a58420928f 0x252e32684e49293 0x2536348865b09ad)) (q (w 0x1f5a4a7c4ad0991 0x3ec00b49518fb2 0x195427b495381ea 0x15341e984f189e2) (w 0x25561d884d889ef 0xafc095495781ce 0x190c35349598582 0x1b8c3eb86a492b7)))) (q (q (q (w 0x21ec2f7887092bb 0x17bc474495f90ee 0x22824b0c8ef11e6 0x22b24b1c6ad0d56) (w 0x25964b1890d0d72 0x194434849678cee 0x25ae0b1812092d3 0x25b61a4834f0425)) (q (w 0x16aa4b7c1610241 0x39426b49718b0a 0x25d62e3867692e7 0x210c43d89778d56) (w 0x25e643c886910de 0xd744aec95d0e75 0x1dec3ec877092f7 0x242c0b488aa92fb))) (q (q (w 0x256e4ad85aa92ff 0x1e324c0c7d50e79 0x26163eb89838fb2 0x25f426549878ad2) (w 0x1b8c3e3864e9313 0x1b8c3eb86a28f8f 0x1e3c2b3498b8e76 0x1e342b4498d8db2)) (q (w 0x58c4b788a0931f 0x1f043c049918242 0x24f439149938f56 0x265e4ba8882932b) (w 0x1dca4ccc6490b21 0x26763c7899b8faa 0x211c45585bd1145 0x26862df859c933f))))) (q (q (q (q (w 0x138c4c1c9830ef5 0x26963cb87949347 0x26a62b489a78e86 0x260439249ab86c6) (w 0x26be4d28566935b 0xb424d8c66b05ed 0x1dca4d9c6d90e4a 0x6c168498d931a)) (q (w 0x1b7c39482d0936b 0x153c27949b78eee 0x26ee322869e9373 0x1e3c2b549bd89c6) (w 0x13524dfc7730db2 0x12b426349c18756 0x270e4d48366898f 0x1a8a4e2c3d709e1))) (q (q (w 0x1f6439d49c7867e 0x1b8c39d83649393 0x1be407849cb8fae 0x273e49e873a939b) (w 0xb6a4e8c5c10ced 0x1be407949d38cae 0x275614682128df3 0xd924ebc3ab09b9)) (q (w 0xa6c1c049d9867e 0x277639682e693b7 0x1a7a4efc49d0b01 0x39443449e18c8e) (w 0x1f643dc49e391a6 0x18944f3c7a513cb 0x27ae334867493d3 0x39447849ed8b8e)))) (q (q (q (w 0x17bc34c49ef90f2 0x1b4e36986fa93e3 0x47a37dc65d0d25 0x1b7c37e49f381ca) (w 0x23cc072887a8dfb 0x21dc07288ee93eb 0x1c743c5876493ef 0x19ca4fcc1ff081a)) (q (w 0x71417c49fb8cce 0x27fe334867293fb 0x280606f82bd05b5 0x115e22b84591379) (w 0xdea22cc5c70ce9 0xf5c00b49bd8536 0x281619b82f69407 0x1a52503c32d0d29))) (q (q (w 0x1c7a504c511062a 0x135a38fc1ff0dae 0x24cc2714a0b8972 0x283e0e282f2941b) (w 0x192c2c84a11869a 0x285634182129427 0x1e5636f87950ad1 0x101a50bc6050d49)) (q (w 0x84a50cc405086a 0x1f543924a1b844a 0x20f44668016943b 0x287e2fa8698919b) (w 0x28863bb87970e51 0xabc4dbc9b70995 0x1e7c3e087749447 0x289e2c884cb144b)))))) (q (q (q (q (q (w 0xbca514c3d709e9 0x27243eb4a2b8382 0x272e4e586a49393 0x26b41b34a2d8c0a) (w 0x28c64df84ce945f 0x218a3bbc7970eed 0x280a519c86f02de 0x5bc44f4a03871e)) (q (w 0x198c27a4a3591ea 0x28e62b88694946f 0x28ee0be817f03ed 0x271251ec5e30d31) (w 0x153c2784a3f8a92 0x290e3ec87a49483 0x19ec3514a458f36 0x29262f78636948f))) (q (q (w 0x292e32a866305f1 0x16ba526c6470d45 0x2fc0a54a45948a 0x29462958576949f) (w 0x7fa529c64d0995 0x27943eb471d8e3a 0x279635286250faf 0x181437187a50b55)) (q (w 0x6640fd4a558b0a 0xa443204a57851a 0x24cc2724a598bee 0xba436c872e94b7) (w 0x22e44a94a5d8e4a 0x254a52fc0ff104e 0xbe24a9c8b51046 0x6044088a618cd6)))) (q (q (q (w 0x273c1b04a6382fe 0x9e451782d494cb 0xcfc1b04a67831a 0x1c9436c873d14d3) (w 0x227a535c2af059e 0x29b618f89010d5a 0x159a537c0830235 0x20c0904a7182b2)) (q (w 0x29d6342866494e7 0x1cb453bc33f05cd 0x1cec1b04a798dc6 0xcfc53282e694f7) (w 0xc7c53ec2af14cb 0x1c943ea870c94ff 0x9e416681db0e4b 0x32c08f4a81831a))) (q (q (w 0x1cfa542c0eb1507 0x1802543c70f0f9e 0x14242ab4a89887e 0x199434284d69517) (w 0x29e653c873a8d0b 0x2992546c3af0b41 0x138a547c31f02b6 0x1b8c3bd8a918a7e)) (q (w 0x2a5632682ce9527 0x283254bc18503b5 0x1b6c36f87dd0f06 0x14fc17387310e6a) (w 0x1f3c3bf46df867e 0x138c506c7dd0eff 0x191c32689c71533 0x1d6236fc53f0dbe))))) (q (q (q (q (w 0x2a763c88a9b8f9e 0x2a862b48a9f87d6 0x1cc63ee87cf0e61 0x1b32551c6a305ce) (w 0xc38d8aa58f9a 0x16841188600954f 0x8c40fd4aa98b3a 0x84a555c6010456)) (q (w 0x1f3c3874aad8662 0x2ab2558c7bd155f 0x2a943b14aad8652 0x772552c40d0006) (w 0xabc1664ab3804e 0x2ade3e68762956b 0x1dc255cc2b905b9 0x1f543ab4abb9526))) (q (q (w 0x1b8c4ee4abd8ee6 0x167255fc78d13bb 0x17ec2cf4ac18bf6 0x2b1632582e69587) (w 0x1642563c2af05cd 0x26143514ac9831a 0x1b5636b86d49597 0x1684115862f1511)) (q (w 0x18be0cf859f03f6 0x1b5e06581551461 0x1e7426286490b19 0x84a3cec6d90ee6) (w 0xb7416d8351045a 0x1b02544c2b9125e 0x26942b14acd86ae 0x2b463cb8782959f)))) (q (q (q (w 0x6340ed4ad38e6a 0x2b5e19f8ac695ab 0x146c56cc0d70991 0x1b8c56ec77115b7) (w 0x6342c94adf8ef6 0x15944d3836095c3 0x268e4d1856495c7 0x226a572c64d0989)) (q (w 0x138a573c8a30736 0x26b41b04ae9895a 0xbaa576c2cf15d7 0x1e5c3ae4aef95a6) (w 0x2bce242856895e3 0xa57ac39b0989 0x1322366c6cf0d9a 0xbb2367c4ad1576))) (q (q (w 0xe6c4384abb81d6 0xe6c4414af790d2 0x32c2674af99116 0x2bf615c82d895f7) (w 0x199217dc2fb0e1d 0x1b8438a4aff861a 0x1cde37087368e2b 0x11fc1f54b0185ce)) (q (w 0x1cae370872a9607 0x2bf2553caa703fd 0x2a742b54b058346 0x2c2623f83e4960f) (w 0x103238dc71b03fd 0xc9410947638ec6 0x1efe3e087be9617 0x15ac3138b0d8f26))))))) (q (q (q (q (q (q (w 0x15ac54e83e4961f 0x2c4623f839b153b 0x28c2589c39b07c9 0x11fc5184b158a36) (w 0x2c6613c8ad4962f 0x1f1258dc9350e19 0x1b863a286270dc2 0x1cfc36d870f03b5)) (q (w 0x1c3e01a82da8db7 0x1d6a58ec22d05b5 0x2af4265475b8f82 0x11fc24287f4963f) (w 0x1b643b984ce9643 0x167a592c3951647 0xc7c5334b278bfa 0x2cae28d85649653))) (q (q (w 0xa596c5190989 0x1322363c6c90d8e 0x1b3a364c6d90ee6 0x146c26446d98a36) (w 0x1c42598c0cb165f 0x12b454847118f82 0x2a4e549878c9667 0x131259acaef09cd)) (q (w 0x1e345954b37872a 0x14fc548877b0dc6 0x268a59cc4ad0dc7 0x26043b94b3b8a7e) (w 0x2cf615782ea9303 0x77259fc53309b5 0x260c2b44b41831a 0xedc26e498389d2)))) (q (q (q (w 0x2d1629f88509687 0x2d1e1b289a70ad5 0x2d2628d815b1675 0x129236cc0d70db1) (w 0x2d2e05980ad0876 0x1cb45a6c7d90e15 0x2d3e04080b28e5b 0x12b428d89bf15b5)) (q (w 0x2d4e0af812096a3 0x3ac1754b558106 0x2d6606584c896af 0x13ca575caeb0599) (w 0x95c04f4b5b8972 0x2d7e043812296bb 0xd8a5b0c0eb09cd 0x9dc1b34b6384fa))) (q (q (w 0xbbc56984e696cb 0x2b4e1958b0a85df 0x2d3a585c22d0669 0x273c1764b4f853a) (w 0x153c2bc49cf86ca 0x2da61ca84dc96cf 0x77a5b5c45d0af1 0x12e426c4ab19562)) (q (w 0x2dbe3ec879a96db 0xbda5b8c15506c1 0x192c2c74b7381fa 0x19242d54b7585a2) (w 0x2b4a5bcc4e716ef 0x2dee1bf837d050e 0x14a4339865509a9 0x1a4c2cb82d896fb))))) (q (q (q (q (w 0x19dc33986510cae 0x197411282d896ff 0x2ca5c0c22b0d26 0x181434f4b83812e) (w 0x2e1e3e787dc970b 0xfb25c4c6b50ce1 0x1c3c57e4abd957a 0x1524277470f8572)) (q (w 0x130427a4b8b897e 0x23325c6c66b0216 0x2d343bd4b8f8216 0x24c44be84c89723) (w 0xcb44918ad29727 0x2e5e3cb87ac972b 0x132a5ccc7830b62 0x18142d84b9b95ce))) (q (q (w 0x2e7e4c984e6973b 0x2e5c3ae4ba18b62 0xaec0d582d88ebb 0x1f543d34b97840a) (w 0x16402d82f89747 0x183c30889f8974b 0x2ea632485ae974f 0xfa25d5c0390355)) (q (w 0x1f3c3de4bad9276 0x2ec63d48621175f 0xbdc5d9c2550395 0x18925dac6631496) (w 0x2ec42d64bb78f72 0x2ee602681209763 0xbe417b8ba51765 0x139a5d9c10509ea)))) (q (q (q (w 0x12b41e3894f12fa 0x48c01582dc92fb 0x24dc3104bbb81c2 0x1e5c3d685ae977b) (w 0x16aa3c1c7830c96 0x18143104bbf8c0a 0x2f0e075897c9783 0x2e663028b9909c5)) (q (w 0xbba5e2c6430b55 0x4aa177c4e70f06 0x16023c1c14b0a96 0x2f262958bc78926) (w 0x2f2e46e85c11235 0x1a4a5e6ca250b19 0x2e1c3d44bcf8bc6 0x2f4629b857e970f))) (q (q (w 0x252643388751291 0x25b25e9c2d70b45 0x2f561be8381052a 0x1dca3d5c7c10f55) (w 0x2bdc26547739746 0x15fa5d1c3df095a 0x153c2bf4bd7891e 0x2f6e0828a6297b3)) (q (w 0x15342bf4bb39766 0x2d343d24bdd891e 0x234c2e088ee8f4b 0x6bc07582f8969b) (w 0x1e7e3e0879e97bf 0x2f8609080290239 0xb7416d83051615 0x1d665d787589617)))))) (q (q (q (q (q (w 0x2b4c4b6824d06fd 0xa4c4b64baf8656 0x97a5f1c37d0702 0x2ebc4b68287012e) (w 0x2ebe5f1832b15a6 0x32c34a865d05b5 0x2f9626284cb0a22 0x61432e8bcf0b25)) (q (w 0xe025f3c2e105b6 0xa541094be98456 0xdf41c083470696 0x2fb65d484e697d7) (w 0x1a4a5f7c3470425 0x18144774bf18bde 0x23f41e388de97e7 0x2fde30285ac97eb))) (q (q (w 0x139c2c88b6f0ef5 0x1dee2c283c70736 0xaec50dc24f1435 0x2dbe1c082db05c2) (w 0xb625fcc0e509b1 0x198416e4bfb8cc2 0x2ffe25c8bf897fb 0x23a600c4390b01)) (q (w 0x1b540014447888e 0x300e2a484f08dab 0xbba602c06b07d9 0x24c0594c07878e) (w 0x302e0d382dc9813 0xae4497825505f1 0x25ee302897a981b 0x19443418c0d0425)))) (q (q (q (w 0x18943ac83ea981f 0x16b23acc4830c0a 0x2c7416e4c118b0a 0x304e13c897a963b) (w 0x2dfc118852b0bfd 0xb6432886930d2a 0xfa260ac6730cae 0xcdc1794c17963e)) (q (w 0x1a9460dc1af1833 0x15c62b88120983b 0x307e13c82771001 0x1d12610c5730245) (w 0x95c0a847458e8e 0x58c611c35305e6 0x309e12682f2984b 0x30a61e385850b5d))) (q (q (w 0x2a22615c6790d2d 0xf1c5d04a89981a 0xebc0d54c2d8c0a 0x249a617c2dd09b2) (w 0x23ba618c80504f6 0x2b2619c7f704f6 0x199261ac04d00a6 0x25b41bf4c378182)) (q (w 0x15c17a4c3982d2 0x30f65c386a49877 0x2f6a3d4c7cf0f51 0x14a426b47cf85c6) (w 0xcbc1938212987f 0xd2c613837e9883 0x2e4e2568b929887 0x48c622c02d09b1))))) (q (q (q (q (w 0x22a2623c65501c6 0x312e3f78c4984f6 0x1a42626c0fd0239 0x14a45be8c4f8b2a) (w 0x103455b874a98a3 0x2eac16e474b874e 0x253433185f70bde 0x394294897309ba)) (q (w 0x2c742cd85fe956f 0x2534331843f05ba 0x394294897309ba 0x166c2ed894c8b37) (w 0x166e55b80e50a52 0x2ade19582950701 0x2eae34886590b45 0x2dbc32e85db0d25))) (q (q (w 0x2dbe196837d05b6 0x314e471839b122d 0x7325aec05316b9 0x5fc0e441cd82fe) (w 0x18562ee86148393 0xf6a1eec38f07b9 0xe4c2c343db871e 0xefe1c683be8b0f)) (q (w 0xeea1dcc38d0771 0xe341de43bb871a 0x73e0bf81ce877b 0x17fa0e5c17f0395) (w 0x176c30045ff8bb6 0x6ae0be81aa8c03 0x6b20d4c17d0351 0x19a449741ad82fa)))) (q (q (q (w 0x315e334867098ab 0x286a62cc6670ce9 0x1ad44e84a1b82fa 0x17b62e985ec98b7) (w 0x17a22f5c5d30bd5 0x5dc0df45e98ba6 0xea61c283a8837f 0xf421d3c385074d)) (q (w 0x5d40ca43d1870e 0xe961c283a4832b 0x28420cbc175032d 0x19a45b94a11821a) (w 0x2df63558b7c96e7 0x2aaa5c0c3311701 0x83c5cb4aab8bb6 0x2f8e0b28be2972f))) (q (q (w 0x2ed2628c6ab18a1 0x10744a14bb58caa 0x115e2a284569287 0x2eba5d3c5d5174d) (w 0xb8c5d94baf82ca 0x24fe0ba893e9767 0xa368c6d10005 0x1bcc05d40038d96)) (q (w 0x2ee37a80ba8d97 0x7fa379c71703fd 0x1d7c20641ff8e32 0x1c5e3b0840c8deb) (w 0x103238cc7650819 0x1da4219440d8ece 0x1d7e3b5845a8867 0x140222dc76d08b5)))))))) (q (q (q (q (q (q (q (w 0x1f2432745018f0e 0x193e3e5864e8ec3 0x1b2a3afc7d90ebd 0x1f5421946cb8faa) (w 0x1d863ea87608867 0x1bba376c7c10dd9 0x1e5c05d46ef8f2e 0x116e3cb845a8177)) (q (w 0x1bc237fc7470dfd 0x1f4437b46f18e8e 0x1bce3e886f28def 0xa37ac7d10de9) (w 0x1f4c0ff40038fa6 0x1c5e3e9871683ff 0x1c1a381c7cd0e05 0x1f343a847078f9a))) (q (q (w 0x1b9e3c586e68e8f 0x1b42375c78b0dd5 0x1e2c38c46d18f16 0x1ba639c86e88e33) (w 0x5a39cc8c5002d 0xe4400b4417882e 0xe361c680168723 0x5a3a8c817002d)) (q (w 0xe3c00b43838706 0xe4e1c98016871f 0x5a208c411002d 0x212c00b441d883a) (w 0x1d9e46080168ecb 0x5a3b4c8b1002d 0x226400b476b916a 0x1e1e46880168edb)))) (q (q (q (w 0x5a3c5c8c9002d 0x220400b47979172 0x1f2645e80168f83 0x5a3e5c867002d) (w 0x5421040178fe6 0x1f3640d8420802b 0x1082005c00b0841 0x20d43e640118022)) (q (w 0x1ce641a87388843 0x1d422c3c1830b0d 0x20641c1475182e6 0xe4e0c183928707) (w 0x1d9a3b2c8090ec9 0x207c3b44767905e 0x1dae411876a8ed3 0x1e1a3b6c8150ed9))) (q (q (w 0x20e43c547879082 0x1e5e41387968f17 0x1f223e0c8110f81 0x20343e547c99056) (w 0x5e3f380168f97 0x18ba3e6c4131285 0x19ac5d9462f8b7a 0x1f4e0c68b748fa3)) (q (w 0x1f5608080f70ed9 0x1f660c68a130599 0x137425e83b10721 0x2a9a3f3c52909ae) (w 0x62c3f9c2b30562 0x6aa40bc2d5059e 0x206e16e8b1d0056 0x1f6650e89350fb1))))) (q (q (q (q (w 0x2c00880151199 0xecc204484b923e 0xe32433c5b7093a 0x2332440c10101ee) (w 0xba244cc10101ee 0x17cc19a48b18e6e 0xb8416e859f0576 0x22d62dc819f17fa)) (q (w 0x22e63028c1d1821 0x22f62ff82350d29 0x135c26e843f0cb6 0x6b2460c529129a) (w 0x1362462c1f7044a 0x38c3b248c9872a 0x171420348d181ba 0x10b44fc4943893a))) (q (q (w 0x163c2c885d30436 0x2dd61e388689427 0xb725d9c60510ed 0x317615c8c1d833a) (w 0x15da45ec8bd0d21 0x12f41c64c5f891e 0x22f2630c4dd12e6 0x1d92631c4d5087e)) (q (w 0x24c2632c10101ee 0x3dc3e54c67928e 0x28bc1664c698202 0xa1c1498bee945f) (w 0xdfa5f7c38106fa 0x31041438c6b8696 0xe5426d4bef97de 0x31be18a836698db)))) (q (q (q (w 0xaec638c03505b1 0x93c1098c73972e 0x2dbc1c0837d1702 0x31de3a483a498eb) (w 0x2a9625884af1549 0xfb263cc47f07d9 0x6142c84b07960e 0x1314065864905c2)) (q (w 0x8c42ff4c7b899e 0x266c49a8c7a98fb 0xb642218c7c98f7 0x194432b86930d2a) (w 0x266c52982ce98ff 0x8ac50a4a53943a 0x2a9a50ac6990d2a 0x31d2640c1b30372))) (q (q (w 0x8c40d54c75865a 0x197416c82db006a 0x1b0a641c6990d2a 0x31cc16d4c8586ae) (w 0xa1c1094c738576 0x6dc2d64c878526 0x291a644c5850c0a 0x11f42064a478a76)) (q (w 0x179430f4c8b88ea 0x323e32d84f4991b 0x15a2648c1b71821 0xd9a649c6250d3a) (w 0x17543104c9584f2 0x5d40ed4c978ba6 0x4240644c9982ee 0x321c4014c9b8982)))))) (q (q (q (q (q (w 0x324a64ec83d123e 0x17b2649c7990f8a 0x15923dac7190f6a 0x144c29d8a47130a) (w 0x328615b82e8993f 0x444651c34d05ed 0x3296449866b0572 0x1592653c5130989)) (q (w 0x32ae2898ca98a76 0x1322656c5111479 0x1e344cd89511266 0x32a2657c5650f1e) (w 0x32c66458ca98a2a 0x3042659c441011d 0x6dc2d74cb58c0a 0x32e61ea8400996f))) (q (q (w 0x135a65dc52d1381 0x154c4254cbd81ce 0x4442798cbf8aaa 0x330625c8cbb0cd6) (w 0x1db2661c585177d 0x33160058011002a 0xbaa663c64705cd 0x43c4e24cc9836a)) (q (w 0x28a60878a28938b 0x2332665c55509e1 0x2e3a666c109021e 0x9043504b8f8226) (w 0x1ec42f54ccf847e 0x334e2e986f519a3 0x1bcc3904cd58436 0x1bd43b7427f84fe)))) (q (q (q (w 0xd0c1734487890e 0x17ae10d85ea8deb 0x1d3237ac2b50de9 0xe1401283a50daa) (w 0x1c8615c82da874b 0x16ba3b7c5d70b1d 0x8fc1734cd78c96 0x5dc0ba81dc99b3)) (q (w 0x337602385ae99b7 0x906120823d1821 0x337266fc32d0e41 0x16142c64cdd808a) (w 0x338e1968afc99c3 0x174c2f5871f0f6d 0x17642ea869e99cb 0x33a633e86a299cf))) (q (q (w 0x3372675c42f0b19 0x178c3484ced8b0a 0x15a4228869e99df 0x174c3b74cf18a82) (w 0x33ce01c838c8edf 0x77267ac5f70355 0x443b34cf78046 0x2e5267cc00b002a)) (q (w 0x33ca67dc32d1082 0x3ac2784cf382fa 0x33fe08882fc99fb 0x3312680c53709e1) (w 0xf046804cc5914e 0x174c2eb858c9a03 0x341633e86a09a07 0x341e26c843d0a65))))) (q (q (q (q (w 0x1d8a684c015071d 0x9b438e4d0b8e8e 0x443cb4d0d84c6 0x343e47d80150016) (w 0xd94688ca8703bd 0x19ac5c784f29a27 0x37c58e8c2e971f 0x23c2617c957057a)) (q (w 0x2a7c2b54d158a36 0x262e4c58360953f 0x1a5a68bc3510425 0x30f46484d198d06) (w 0x333465f84f09a37 0x347e3d281de9a3b 0x6dc2c88b1b03b9 0x1a044254b1b8b0a))) (q (q (w 0x324422a85ae9a43 0x163a691c1b70b0a 0xf042784d258436 0x122c24a884a9a4f) (w 0x136421e83ba9a53 0x1c06f8d2b89ae 0x34be20c85329a5b 0x33ca698c6830d25)) (q (w 0x1cdc3d74d338022 0x1c6269bc2e71a6b 0x1d8a69cc5410a76 0x2a8a69dc5410a76) (w 0x132a69ec67d056a 0x12bc6534d3f9336 0x27764ee870a994f 0x2a1e0ef8a8706b9)))) (q (q (q (w 0x340a6a0c7e30d49 0x269c2b24d43926a 0x6dc68f85ae934f 0x96c5694d458b0a) (w 0x5945f18baf16f6 0xa54144821295a7 0x6040be82d8852b 0xf4c1eb8d0896f7)) (q (w 0x54008878a975f 0x24f41744d099236 0x2c342b34d478e76 0xf4c2aa84ee9a93) (w 0x28641df84049a97 0x35364ce84ce9433 0x344a2c3c5df0b0d 0x77a6a7c33f036e))) (q (q (w 0x9dc62442fb85f6 0x2a5e5578a969893 0xb8c2758a631769 0x298e4ce84c889d7) (w 0x31c416d4d518aca 0x354e4d2856498e3 0xbb25e7c315179d 0x44c2784d559a6a)) (q (w 0x261434f411387ae 0x33d416c49858aca 0x194432b869318e2 0x355e120836499eb) (w 0xf426acc43f0775 0x6ec1734d5b8092 0x6f41754d5d867a 0x114422685aa9abf))))))) (q (q (q (q (q (q (w 0x35860c282dc88a3 0xe1c1c283e5115d 0x35960e082f49ac7 0x14c26b3c2210329) (w 0x19da298c5350826 0x2caa29ac5c10d6e 0x12242bf4b2b82b6 0x27a6b5c5511ad3)) (q (w 0x152c0a7814d04b2 0x1aac33942598832 0xbc222808e9adb 0x111605780b30452) (w 0x1d926b7c46507b9 0x47409080db00ea 0x1f407081229ae3 0x1d926b8cd711ae7))) (q (q (w 0x35cc6b880f501f6 0x15bc51c4d719086 0x28e635786908adf 0x13726bac6691ad9) (w 0x17bc3484d778a52 0x3a400680889af3 0x2f8408e81211af7 0x310414a8c6a9afb)) (q (w 0x22f25f5cbeb064e 0x1f843524d7f8b2a 0x1d661e387589b03 0xf6a6c1c3090255) (w 0x3fc4dc4d85809e 0x361e2f886409373 0x13926c4c3c71541 0x47a6c5c78d1272)))) (q (q (q (w 0x15926c6c2f9009a 0x1eac6614d8b9b16 0x268a6c8c7811b1f 0x4142794d93878e) (w 0x2fae3588bea9b2b 0x19ca6cbc0770245 0x1aa43394d998d5a 0x41452584f49b37)) (q (w 0x367e24286269b3b 0x19d26d0c0750721 0x12145874da38b76 0x11941ed4b0f84fa) (w 0x369e27a8da589e6 0x4826d4c6670982 0x1c40af8dab81f6 0x36be07a87649b5b))) (q (q (w 0x15aa6d8c0db0ec9 0x4826d9c625161a 0x31fa6dac0710206 0x14446c54cf599ea) (w 0xe42cc81aa9b6f 0x47402581229b73 0x1b1c3a483a69b77 0x1d2658e81aa874f)) (q (w 0x17f434b4dbd85ba 0x2ea65d4892a9b7f 0x370604b846f0165 0x24ac3028ad11b01) (w 0x370e1a98b729b03 0x13d26e2c5b50ce1 0x30ec62a4dc78972 0x371261dc2b90cd2))))) (q (q (q (q (w 0x290c6144dc98d52 0x37361e384e89b97 0xbca6e7c0570395 0x2b2c2b24dd1835e) (w 0x374e305869e9597 0x1d7a6eac22119a5 0x24e430583c308ae 0x264c2d5445792a2)) (q (w 0x37226ebc4e90ebf 0x187a6ecc5ef12d2 0x12e426a47d78fae 0x377658e8db89bb7) (w 0x377e2c2839b144d 0x5960b28c8706f1 0x13526f0c12b02a5 0x290c5bc4de3875e))) (q (q (w 0x11bc3124b799272 0x379e3aa83ea9bcb 0x5426f4c5290d31 0x1a826f5c2f300a6) (w 0x2f342654ded970e 0x5c60b88bee9bdf 0x133a5f7c4ad1859 0x16142c74df18736)) (q (w 0x37d624e857e9be7 0x13fe27e84ff0991 0x37de0bb817905cd 0xba26fcc2af059d) (w 0x1ae42bd4dfb867e 0x135401b84d69bfb 0x1ccc3d585ae9bff 0x380e0b78dfc9c03)))) (q (q (q (w 0x142c702c0ff09e5 0xf6a703c6670a12 0xaf46794e098b8e 0xe0a705c2e105b6) (w 0xcfc4a34e0d817e 0x32dc42449478a7e 0xf9423f88c70b86 0x1d6c1c58385070e)) (q (w 0x37fc7064e0f8f56 0x142e283850b09ae 0x15ea706c6ab119d 0x384e3558e1182c6) (w 0xe1c5998e159176 0x2cae29f8b2a9c2f 0x385c49c878d1c2a 0x385646785070a12))) (q (q (w 0x385e70a850b1165 0x219270cc6ad140d 0x22ec4678e190db2 0x225c28588b31c06) (w 0xe1c70388b71c2e 0x142e28385090a1a 0x232a286ca21059d 0x12742bb450b8a16)) (q (w 0xe141c38b089c0f 0x29a60ad8a689613 0x59c2bc4e17863e 0x1abc251857c9c33) (w 0x387623785789c37 0xfa25b5c54d16d5 0xe0a70fc11b00be 0x123c710c0150016)))))) (q (q (q (q (q (w 0x15fc23181509c47 0x389606b82ce88c7 0x2b22713c1610239 0x6a2714c38b070a) (w 0x5840914e2b8462 0x38be043811e9c5b 0x32da718c0d70995 0x388a719c38b070e)) (q (w 0xebc26c4e238932 0x22c645887849c6b 0x37fc32d8d830d29 0x38de1c186ab0a52) (w 0x24f417480eb023d 0xabc18f83610e76 0xb467982df10ca 0x22da71cc38301c6))) (q (q (w 0x137425c85111676 0xc2419f8e3909b2 0x22ec071812b02b6 0xe0c1c483871c6e) (w 0x13344c083609c6f 0xe141c480d7063e 0x260463888649303 0x56c184833f1303)) (q (w 0x38e644b812b0a36 0x22bc6b1847f118d 0x38a445f85bb0b6a 0x13143ba875b0f3e) (w 0xd9a71dc3850712 0x38e41c14e3d8e8a 0x232c44b8e371166 0x260271cc87f0a16)))) (q (q (q (w 0x15fc24887f102ae 0x58c2888551067e 0xc4434a852b0016 0x22ec3558d830256) (w 0x230c71b88b31c72 0xe0c465850b10fe 0xc3c0954311912e 0x132a187c50b0622)) (q (w 0x12442bf43118ee2 0x38de39587a29303 0xdf271cc65509b1 0xc241858e3f82c2) (w 0x142c18786ad0256 0x119427a430f9196 0x5bc08e450b89e6 0x390e33384f29c83))) (q (q (w 0x2fc27981450239 0x51633380c3018e 0x2cea537c15f14dd 0xb3a722c389070e) (w 0x3662723c7c70e46 0x20408c4e498ca2 0x146c7224e4b82be 0x135c2888e449c9b)) (q (w 0x58c45d8e4d1166 0x31c05f811d02aa 0x1c340f040c38186 0x30c0a288b6818f) (w 0x1362061c8cb061e 0x135a0a2c4d7087a 0x30c467430f9a0e 0x341e6a383608187))))) (q (q (q (q (w 0x388a722c27706c9 0x1ae433b4e239186 0x25045c385aa9c9b 0x393e1c583870c0a) (w 0x1d82728c33706fd 0x1642794e53855e 0x29543cd4e5589de 0x396621f85fe9caf)) (q (w 0x12fc0958309172d 0x22fc7148e5510ca 0x21243338005001a 0x43c1ec84f0972f) (w 0x396e295801107b3 0x396c2bb846f1ac5 0x1aac72a84bf1186 0x22bc72dcb091176))) (q (q (w 0x2e5c2da85bb118e 0xcfc50b4b978cce 0x36646cd8897118e 0x2e5c29b86671cbb) (w 0x1eac49a8af10fbe 0x212471987a70f5a 0x199c3ef8e5c972f 0x22fc1c385371b1e)) (q (w 0x363e2e188c70b7a 0x330c3d68af11cb5 0x22fc45788c71b1e 0x2e5c2de85c70b86) (w 0x30c43f8387119e 0x12e472a4b978cce 0x30f42d54d8f8cce 0x225c302833f1cb7)))) (q (q (q (w 0xe1c35486ad118e 0x2e5c62c4e5d8716 0x397e35488ce972f 0x1682730c5ef0b3d) (w 0x13d2561cac30772 0x24dc30f4e6380ae 0x19446284e658b1a 0x225a628c6770ce6)) (q (w 0xc24196812b1c2a 0x385670688c3182a 0x3854733c5b50ced 0x31467068c511166) (w 0x144423785370aed 0x2b4426283e515d2 0x1e9c3d6899b15e2 0x19dc2e188491c66))) (q (q (w 0xe141c483871c2a 0x360c6f44e159c1a 0x442a885769b07 0x1f346c185f50c52) (w 0x23026c1c529001a 0x19dc6c18e6981ca 0x230c6288e151166 0x22ec70683df001a)) (q (w 0xeec21f869098a3 0x14a43398b7d0ca2 0x37a25bece0d07be 0x4409585fb0612) (w 0x2df470985510a12 0x3834002800d1186 0x19ba184c8bb0a52 0x25346bb86550b2a))))))))) (q (q (q (q (q (q (q (q (w 0x2ba429b8e1296fb 0x266c7184d83870e 0xe141c48d830efa 0x314443288b31176) (w 0x3ac0b181509b07 0xc2c06b855112fa 0x14ac0958011013a 0x22cc6c185110a0e)) (q (w 0x230c62888650612 0x25aa184c8bb001a 0xc244674c5180e6 0x1cdc53b4309916e) (w 0x16cc3238d838f5e 0xe2c1c386051c9e 0x19da2d9c33f036e 0x37f2709c8bb1c1a))) (q (q (w 0x2f2400885090a0e 0x21226fec1691ad6 0x17042e388c70b66 0x233c6fe88971c26) (w 0xc244578e0d1186 0x21fc0618b971176 0xc260db86de8187 0x37f61c483871521)) (q (w 0x2b445cb88b70186 0x171c4248e330f5a 0x2a42709c87f0cee 0xe1c71987ad15a2) (w 0xa7431f4e158712 0x11fc30187f1118e 0xf942d5846f0902 0x383c1c58385070e)))) (q (q (q (w 0x37f43c0875b0f56 0x384c4578e151092 0x30c43f8b97116e 0x233c35688968c7f) (w 0x14fc30286a5067e 0x397c4638a91141a 0xb3a6fec389070e 0x37f431f4e0f8196)) (q (w 0x21fc5cb88b70186 0x18fe03981f88187 0xde25cbc4b91975 0x5542b24dfd92da) (w 0x30e06188ca9c27 0x271270acc010d31 0xeb42004e318a9e 0x447114e4f8926))) (q (q (w 0x39ae1d784dc9c47 0x13040644e6d81ca 0x32607c80db057a 0x28fe27b8a3f0021) (w 0x34c2710c0111c41 0x230c7114d318bde 0x39be21b8e23891e 0x15fa461c8c31c41)) (q (w 0x388673788c30aa2 0x28fa433c07d10cd 0x1d408183d71c9e 0x393e25e8e34947f) (w 0x230a286c50d0995 0x39c62a88e6f8a96 0x1a42739c1630b01 0x10d421c84d50cb6))))) (q (q (q (q (w 0x39de03e84009ceb 0x233a73cc31f15d9 0x38347394e7b8a56 0x2efa73dc8cb1cf6) (w 0x2efe521838b070e 0x225a6fdc2af1bf5 0x39c42bf4e7d8b66 0x16cc44b81691ce3)) (q (w 0x9f424186249cff 0x5bc3f888971d03 0x25d44578e7102da 0x21fc3028e7f1092) (w 0x2efc3dc8e7b1196 0x16042a58e20977f 0x2efc46381630afe 0x8d43004bbf9cf6))) (q (q (w 0x232c7068bbe9c43 0x39c606e8382977f 0xf9c3aa8a431c65 0x124445787f100d6) (w 0x148c73dc8c30912 0x39fe2378385070e 0x11bc1c283871cf5 0x16ec0b684a69cf7)) (q (w 0x1a4411a86290bfe 0x39ec20c86810d2a 0x21fc3378e7f0af6 0x232c46786ab177e) (w 0x38cc4f386229cf7 0x231c3f8827b0c0a 0x178c4618e230922 0x30c43f86910a1e)))) (q (q (q (w 0x30e46586ab08de 0x9ec719806b1a3d 0x124446388af0fe2 0x148c4618e230912) (w 0x194432a81b70186 0x2efc43f88cf1cf6 0x30c22f8e6e8187 0x29543aa40c3977e)) (q (w 0x1eb45788d628c47 0xf7c68fc5ab14ab 0x388e302838b070e 0x11bc7118975115d) (w 0x232c0618849177e 0x39ee2e186769cdf 0x30c4248e6f118e 0x30e4658e0d1196))) (q (q (w 0x124c457846f1c45 0x2efc0618499118e 0x33d41968e7c8187 0x24d471488650ce6) (w 0x22fc71988cf0f4e 0x21fc2e385bb1092 0x21fc52a8e32977f 0x22ec5df88af08fe)) (q (w 0x188c6b14a558186 0x2efc457847f070e 0x16f445f80c31176 0x188e33b8a551092) (w 0x233a52ac2790c49 0x39725dfc6230d5a 0x185c5df86c10a7e 0x21fc31180c31176)))))) (q (q (q (q (q (w 0x24ac49d8d62977f 0x24ee1c488af08fe 0x31626a0c7371a81 0x16cc4248d638b8e) (w 0x233c31186ad112e 0x16ce5df88b710fe 0xe2c1c386051a3d 0x22ec457862388fe)) (q (w 0x1a922d9c5b30186 0x38c7384bbf930e 0x3836043881a9a3f 0x231c711c6a913a1) (w 0x24aa72ec8cf0b66 0x27ec45b8e6f8a7e 0x212471987ad15a2 0xe2435b86770b86))) (q (q (w 0x231c06188bb10fe 0x38ce72e88af0b66 0xe1c4fd86df116d 0x38cc44b80c31176) (w 0x170c424887f036e 0x2d6a061c5b3118e 0x397c061487f81fe 0x231a061c5b3118e)) (q (w 0x30c33b85b31cbe 0x56c1b040c39196 0x1d422f84008b67 0x48a719c10309e2) (w 0xf6c2774e5d805a 0x39f60ad8aec9ce3 0x13ca73fc0e51415 0x482741c4bf0aa6)))) (q (q (q (w 0x12fc2794e858292 0x3a2616082f89d0f 0x38ae2d08e2b0b39 0x3747274e8b8cbe) (w 0x3a3603a81209c9f 0x27ac4654e8f8202 0x14fc49d4e918186 0x24ee0618d751176)) (q (w 0x233a6c6c1011b19 0x9e45164e939276 0x55419b836f112e 0x13c02d812105e6) (w 0x13cc29b846507b6 0x30c082884909ea 0x14dc3028e5a86df 0x2e9417b84f1066e))) (q (q (w 0x4141b78bb50cc6 0x16ec4638e93116e 0x19a42da85bd0ce6 0x30c1c58819070e) (w 0x27c272dc8cb1d22 0x19ac17e4e918d5e 0xe1c6c88a909d2b 0x396c6c8c8bf0712)) (q (w 0x16342888cee9d2f 0x3a66164876099df 0x397e72f89ff0185 0x19c274dcd9b119d) (w 0x397c4654e9d8d52 0x22da74bce97118e 0xbca74fce9716da 0x347c02d804f1d0a))))) (q (q (q (q (w 0x12e427984f51d3e 0x22dc06181050cd6 0x146c71d4e9f9d2e 0x119402d8e091092) (w 0x219433a84f309ea 0xbcc17b8c550cc6 0x382606181050cd6 0x38ee74781490225)) (q (w 0x19ac12a84590396 0x3a6e74d85cc9d43 0x11fc0aa80cb1629 0x7a44638121023e) (w 0x3a844578e9b0b86 0x41433583850cea 0x396c4658e090186 0x13c2750ce97116e))) (q (q (w 0x3a8e5d2804d1d0a 0x231a750cea11165 0x22bc74d85c30c46 0x231c72b8e288c47) (w 0x188c22c85c11092 0xbe415c867510ca 0x41433583871d42 0x232c72d88bf0186)) (q (w 0x188e74f8e97116e 0x30c72bcd75119d 0x188e31188bb1cb7 0x135274bc05b1a3d) (w 0x188c4654e9b8a52 0x3a7e07282dc8c47 0x3a860168037023d 0x19ac026804f1b39)))) (q (q (q (w 0x13cc1f88e849b3b 0xb042608b8d05ee 0x16ba1f8c1050cd2 0xe2e1c58387035e) (w 0x19d25c6c4f3116d 0x2d6a742c6690b86 0x14944614ea58cd6 0x13d426b814508ca)) (q (w 0x30c33584b909e6 0xebc45f4465919e 0x212445b8a811276 0x6bc02d81c509ea) (w 0xe0c1568d9b118e 0xc7c3118ea10582 0x225c15c88650cc6 0x233c06186691b32))) (q (q (w 0x14dc29f8b8c9187 0x1fc413e84851356 0x230c17983371b5a 0x21941c1831f02b6) (w 0x3a8433182b90582 0x225c6ba88bb0c46 0x19a46cd88c71b32 0xe2a461c8cf0186)) (q (w 0xe1c54887810f56 0x3a5c232438b8712 0xe2c45b84b909ea 0x233c3348d751176) (w 0xbe21c5c0c31196 0x232c334838b1186 0x3a4c463438b8186 0x41445b8e8508cb))))))) (q (q (q (q (q (q (w 0x20641c588810762 0x230e46580c30c46 0xfa40af806b0fe1 0x212471487a115e2) (w 0x2ae409188651186 0xb41d888bf115e 0x22046798d1f076e 0xe1c1c5810101ee)) (q (w 0x188c06183851032 0x19d42da84648717 0xe2c3118ea1077a 0xe1c5b080c30cd2) (w 0x397c46344658712 0x22ea45fcb090fe3 0x1e043ad88bf1cae 0x119645780c308ca))) (q (q (w 0x292c5da8ea305ed 0x16f4463836f0cc6 0xef433a86730b6a 0x119445b81051d42) (w 0x19a41c586231032 0x38ec1c1436f8186 0x22cc45d83f11c12 0x30c0828ea10716)) (q (w 0xdbc0618e570c46 0x22dc6c887f08707 0xe0e72d88bb0706 0xe0c1c5c6691b45) (w 0xdbe46580c306de 0xb721c1c27706b9 0x4821dec19f01b6 0x58c08e43f1810e)))) (q (q (q (w 0x188e0aa812088cb 0x6a23f8ce0d023d 0x49418948af845e 0x230e0cf8ab8917f) (w 0xbaa03cc0790801 0x543b5493b9296 0x252e47680110016 0x26ae06d80e10ed5)) (q (w 0x2a060cf82bb05b1 0xefa4eac28113a9 0xfa2584c03709a6 0x2d8661483c703a6) (w 0x10be21784fd0819 0x13f61a1834513f1 0x6fa5c6c0390351 0x347e2d585af048a))) (q (q (w 0x364606880d90da9 0x42185c30b0255 0x1a5a704c4890926 0x2f4e32f865b17a6) (w 0x342648d800b1a11 0x2d74706c0fd05e5 0x1fce3f982ce96bb 0x13620a6c30b0299)) (q (w 0x2c72185c65501ba 0x4142784e2981c2 0x270629389c09c77 0x1c0c0778cc9032d) (w 0x395e38e871b0da2 0x9e453b872d1931 0x14fc52d4e5b906e 0x14fc4984e5f867e))))) (q (q (q (q (w 0x3a16175873515a2 0x9e42d787a51931 0x5dc2da8837078e 0x1ab441f4e9382f6) (w 0x203c62a880a9d2f 0xd9453b831f066e 0x5dc3a2873706ce 0x20c40e4ea382f2)) (q (w 0x2bcc2b487e508fe 0x4740aa8ea30f32 0x201a751c53f023e 0x9f413c87e50102) (w 0x32c08f8ea31d4f 0x1c546494ea39026 0x5d40bb81d91a26 0x1ec6d487509927))) (q (q (w 0x201a754c08700e6 0x1f942428ea91926 0x17c08e815502be 0x324e065811f1d4e) (w 0x20dc6498ea31049 0x3a5c409883f0d52 0x20a4355883e9927 0x1c440ec4c939926)) (q (w 0xbac03d8733100e 0x3f407a880f0ea2 0x3ac0ba817902ee 0x20fa751c04b00be) (w 0x3a9c41b8ea98d52 0x3a8e74b88131d46 0x2b4474b8e5f1025 0xbac39b87e30e6a)))) (q (q (q (w 0x48a72fc17902ee 0x397c4148ea782c6 0x3f407f880f104a 0x1ca272fcea301d6) (w 0x397c6494d539aa6 0x12b43bd4c938196 0x30a44c984e88ef7 0x1e345954e5f878e)) (q (w 0x3a8e29f89311272 0x1d42755c0e11815 0xae416d80bd0202 0x20c41a98aad0e1e) (w 0xc3461b4ead82e6 0x71410987510b0e 0xae441881730332 0x36c3a8430d8cd2))) (q (q (w 0xd4c556870f05b6 0x1d4615c81731062 0x304261bc6691b31 0x307c302848513d2) (w 0x366c6d688370fca 0x201c0bb8d751052 0x1d4461b8813105a 0x19a475682f9061a)) (q (w 0x2ab416d870f05b2 0xae40b9883106a6 0xc340d18d16861b 0x5cc1a98aad05b2) (w 0x3152186c2b91062 0x7ca186c30d01fa 0x2e7c2d74751844e 0x2e7e1a58d6493d3)))))) (q (q (q (q (q (w 0x5ec0bb83c70b5d 0xc36186883e9a2f 0x3072756c10509e9 0xe6c2c84c1d81ce) (w 0x3ac60bd81751d5f 0x3262759c11105f1 0x38462e4eb584f6 0xc36186883a9d6f)) (q (w 0x139275cc5e30b1d 0x367409049bb9376 0x3af635589fa9d77 0x9e464c4ebf9076) (w 0x3b0e2948e7e9d83 0x3b160bc817714ed 0x181440e85c1106d 0x5ec0bb85ad1a2e))) (q (q (w 0x207475888209d8f 0x16d42e0859b105a 0x5ce35581730b86 0x30541968a771025) (w 0x1e9c39b893502e6 0x1aac33b8ec70f5e 0x2094418817902ee 0x5ce186880f1d7e)) (q (w 0x20ea2cdc66305b9 0x17fc349417382e6 0x14fc72f48318a56 0x2bbc2724c1582ee) (w 0x27ca75fc53f15df 0x2c4c1f5882100be 0x11fc07587ad15e2 0x20dc60a8c29078e)))) (q (q (q (w 0x16f42e1881d105a 0x5cc41481770b8e 0x5ce33b89fb104a 0xcb44f9c1610701) (w 0x345c40e4c1584c2 0x204c13c88370b82 0x1c443d58c99182a 0x19dc0b988070e66)) (q (w 0x204c1968e3e82e7 0x5cc6fb83371d8a 0x20920b9c30d101e 0x20ec0b98c1593f6) (w 0x3b26356883a82e7 0x181441d86a9106d 0x29dc39987ab0b5a 0x204c0bd817902ee))) (q (q (w 0x5cc186880f1d92 0x1aa472d881282e7 0xc360bc81770d5a 0xee261ecc3d0b59) (w 0x5cc41f4e5b887e 0x3b2629b8b8482e7 0x3b2e33a86571d3d 0x30ba766c4810ad5)) (q (w 0x5846fe4c2f897a 0x3b3e1928a809bfb 0x462768c05f023d 0x1cac1664ed380e6) (w 0x2b662888ad89dab 0x77251ec3151479 0xc541bd4ed780be 0x3b6e29f85629db3))))) (q (q (q (q (w 0x3ac640e8eb11059 0x3b7641d8c37107d 0x2b446fb869b15d1 0x1e9c3d687370ec2) (w 0x5e41e38d170f5e 0x3b6234dc4ad02f6 0x3264166833704c2 0x1cdc38a872b1bee)) (q (w 0x5cc405817502f2 0x3b643d78ec69db3 0x1a6c40e85c7100e 0xf1c36c469b9076) (w 0x20ec34d86769db3 0x20da34dcedd101e 0x35c1684ec19d82 0x5dc56b872f143a))) (q (q (w 0x1a6c409817502f2 0x207234dc1731016 0x27fc4074e939d26 0xb4234dc83b0d36) (w 0x202c0ba81791926 0x1c4464c4edd82e6 0x20dc13c8edd0e4e 0x1164495881c9dbf)) (q (w 0x24e456b880f0cd2 0x5dc76e8723127a 0x14fc0b9880b095a 0x20a44098edf100e) (w 0x1a6c35586ad0d52 0x19da34dc83f1076 0xb32414c83f0d5a 0x29dc3978a1d063e)))) (q (q (q (w 0x5e40bb8669101e 0x204c0b9880b02ea 0x136a76fc66f1052 0x32c5b44ee18cb6) (w 0x29dc4d9872e96d3 0x202c0ba817902ee 0x27ac40749b382e6 0x204c76f8c931366)) (q (w 0x1cac3d748299052 0x5e476382d11367 0x20a40b9880b02ea 0x3b1e33486731926) (w 0x3a4e41485bb1d25 0x324c1ca8e390ce5 0x24d416885910196 0x30a43d787a70e56))) (q (q (w 0x171c2de881d105a 0x5ec0ba817902ee 0x208441481731016 0x5844094c938d36) (w 0x17c1ac80cb0236 0x326416882cd01d6 0x1cac6fb82eb19b6 0x5e40bb87370e2a)) (q (w 0x203c0b9880b02ea 0x336e64988071d8e 0xc3476fc6550ce5 0x3b1c4078c93100e) (w 0x5841bf4ee3907e 0xcdc1308ec51026 0x24f43888df71932 0x32c16887230e4e)))))))) (q (q (q (q (q (q (q (w 0x16441ca8ee309b2 0x5d40bc8cdb0f46 0xc3434d882102f6 0x3b1c4078c93100e) (w 0x1a6e0b9880b107e 0x9843f2816b06fd 0x37dc64c8eb5066e 0x345c3d787370e2a)) (q (w 0x3a4c41b881d1026 0x1a6c41685b50b76 0x203c6498807061a 0xc3641f88291d8e) (w 0x160234dc2831705 0x19ec3b047e588be 0xc36186883a903b 0x33c422686451521))) (q (q (w 0x324e11585fe9053 0x305266dca210991 0x33c67548c15861a 0x232268bc6b71cf5) (w 0x24d416985910196 0x16b43d787a70e56 0x20b44098605063e 0x5dc4fd85bd0d5a)) (q (w 0x202c0bd817502f2 0x12e4678883702e6 0x2fda0bac30d104a 0x9e464c870b1486) (w 0x5d44038d991026 0x20dc333817b02ee 0x20fc186882519e2 0x5e618f82d482eb)))) (q (q (q (w 0x209433381750ce9 0x33c47604175861a 0x203a0bdc7270e22 0x202c0bb89eb15ae) (w 0x5ce391893d02e6 0x20842de85c71d61 0x5ec403817302ea 0x30520b9c7270f3e)) (q (w 0x3b740b988131d2e 0x1ec0914173982a 0x1904230861482eb 0x17c54141778c72) (w 0xc3601c83b882f7 0x201e2fa84990c81 0x15fa405c52b1c29 0x30fa407c16d0946))) (q (q (w 0x98431c48138972 0x209618a83809043 0x20ea416cb871709 0x10f4584417382e6) (w 0x20ee25c8e42906f 0x39d241fc0e51355 0x1aa46ec48c9886e 0x10be2e9842e9357)) (q (w 0x30ba3e6c5250f99 0x346d44a838026 0x2fde0728c609613 0x5c23dac5d30f69) (w 0x103c69741718d66 0x115e2a28456982b 0xaa615482010555 0x34b2155c2bd0779))))) (q (q (q (q (w 0x11cc22b43bd897a 0x101401b8a1888af 0x144c28c840c985f 0x2b262c28ac898c3) (w 0x132a64cc0151a65 0x33745534cf19d32 0xb3411f82ff0172 0x2b1c17581db05a2)) (q (w 0xabc39b87150e56 0xb32553c173036e 0x1cac55381db0432 0x8660db82af0e2a) (w 0x90412489dd03b5 0x1b42120cc91036e 0xbac0128cdd0172 0x24d449e82d10b22))) (q (q (w 0xabc386870b143a 0x6342c282e30186 0x8624eec173036e 0x30c157872b136a) (w 0x186c2f5421985c6 0x1e8c2c8858f085a 0x27740ee81db0432 0x6dc38e86f30f62)) (q (w 0x63415782410b0a 0x9060b98c910baa 0x12de33f84b70c9d 0x31da4dac42d19a5) (w 0x12dc32786c7095e 0x86c12089b50cfe 0x163c1f0842d0c36 0x30c10c87a30b22)))) (q (q (q (w 0x32442ea8d2305c6 0x16bc0ee804303b6 0x8660b98585036e 0x131225bc19305a1) (w 0x12b41cd861b957a 0xe9e0b983a68c9f 0xc542648a2105a9 0x19fe34886930a22)) (q (w 0x26d632b881b1d4d 0x259c33985c30b6a 0x3a724b3c0cb1142 0x1dcc61449dd8b86) (w 0x2af65b08590954f 0x1dd4521875b0f3e 0x16142568af50ee2 0x31de4fd889e96c3))) (q (q (w 0x183c2d54d2396c2 0x16340c48cd3078a 0x225c3cf87ab0b22 0x12b463b4d2d8b0a) (w 0x259c69687751736 0x348c28b851b0a3e 0x1aa430b889d15ce 0x16d445185c3108e)) (q (w 0x3a7a4b3c5c11136 0x195432b8bf91bba 0x259c5cdc0e50ce6 0x24ea4b3c6a90b86) (w 0xc3249dc93d1272 0x26ac2ce859f087a 0x259c33b430d8bde 0x170c62b49678d52)))))) (q (q (q (q (q (w 0xb4471b859098ef 0x34b607087d49a47 0xeea562cac50b59 0xe42697c0390b32) (w 0x198c015881b00e6 0xf1c2d54d3382fa 0x33e26ecc5851b53 0x140744cf99222)) (q (w 0xf1c2734ddd801a 0x385669a82ea9bef 0x12fc27c4e439852 0x3b415b82ea9ceb) (w 0x365e0708d969cf7 0x3a4e07c80db0239 0x1d2607287491d3d 0x3a5e072807b1c59))) (q (q (w 0x104420e838d167d 0x5f40728d33167f 0x3a660ac88029a67 0x1f22754c1c303e5) (w 0xef2758c0fb01ea 0x18fc6994eb58556 0x67c1968e9703f2 0xdc40f581228c7f)) (q (w 0x18fc04383bc83d7 0x3940f5819f03f2 0x2754754821283d7 0xc3c59f841f00e6) (w 0xc940c08663057a 0xb8416e832b065a 0x38b231fce9701ca 0x79631f80e503ca)))) (q (q (q (w 0x13641c681611b75 0x3a5c16d82bd0cc6 0x2cfe072863f02fa 0x38b2699c60304bd) (w 0x79459f81eb03de 0x237a0f2c0e50c7e 0x15ea0f5c4850902 0x19146e9463f8fca)) (q (w 0x189410d87b48fcb 0x261c5c24b3f8c3e 0xabc6a3835e930f 0x1140794d47867e) (w 0x13c26e9c2e905ce 0x13c274bc05700b6 0x27e2760c04b009e 0x16442c7842d0bce))) (q (q (w 0xec403c4ec582e6 0x19ec2a1869e80f3 0x126c248800a9d8f 0x22f42fe86909dbb) (w 0x15a421385649dc7 0x3b963338e9c884f 0x205a5d3c173174d 0x5cc640481782e6)) (q (w 0x284e0b98a129903 0xa363c1730d8d 0x5cc552400382e6 0x1b560b986d4954b) (w 0x1b42366c1730d99 0x5cc38e46d182e6 0x1c7e0b9871e8e3b 0x1bca38dc1730e35))))) (q (q (q (q (w 0x5cc0ff46f382e6 0x27e60b989f883ff 0x9fa686c1731a19 0x5cc1d2427f82e6) (w 0x33960b98ce4874b 0x1fca27ec17309f9 0x5cc6c847f382e6 0x5ce0b98e569b23)) (q (w 0x23ba72bc6671b35 0x31da773c8f30d52 0x1b4438e4ee98d52 0x1b4438481be9dd7) (w 0x27e2384c0b919ba 0x3a72139c48704e6 0x6344284eed8cd2 0x21c0fd4eef91ee))) (q (q (w 0x2040f94ef18b8e 0x3bd60d781f29de7 0x3bde47184811009 0x249277cc6150c75) (w 0x16fc2dc88e108fe 0x24940d78cb49df7 0x32d604385c503e6 0x1a0c17c81c10425)) (q (w 0x18ea77ec6510cba 0x30f277fc231044a 0x1b92780c5850c0a 0x1b443824f038d8e) (w 0x1c6c38381be9e0b 0x3c1e2a286a4837f 0x1892784c47f13c9 0x16f44f54f0b88fe)))) (q (q (q (w 0x3c3e29f86a49e1b 0x5400580110f91 0x1b542064f11920e 0x2e4023844d1e27) (w 0x24c42b180250742 0x269426484c509c6 0x1f743f0899b0efe 0x113629f84ad0fb6)) (q (w 0xd841b383391a19 0x11c41e183e49e2b 0xbac32585ac9e2f 0x13ca78cc7371486) (w 0x42e260866b0216 0x100278dc18d05a1 0x5bc2c04f1d886e 0x195408282f69e3f))) (q (q (w 0x4147524f218cc6 0x3c8e1ed84f09d4b 0x1d8a4e6c0031399 0x3892792c53d0a72) (w 0xe5c7894e25863e 0xb401b81229e4f 0x19a46cd4f298772 0xec407184dc9e57)) (q (w 0x3cbe07384da9e5b 0x1a4a798cd991245 0x2fe2799c5db0bc2 0x36ec16d8e0b0cc6) (w 0x6dc7214f3581ca 0x48405e81229c87 0x1cb639681de9e6f 0x176c2f086931245))))))) (q (q (q (q (q (q (w 0x2b1a1b4c36906da 0x18147854f39836e 0x3b40778f129e77 0x176c1d7859c9e7b) (w 0x1adc73345df8bbe 0x1ab44914f3f923e 0x3d0e3338da29e83 0x39c27a2cf41123d)) (q (w 0x39c63338d8f0972 0x2f42693cd270b61 0x16ec2ef4bd188de 0x3d1e2dd86768bbf) (w 0xb3c7a4c64b1b51 0x1de43b8872b1486 0x237425680d70992 0xc542948f4711da))) (q (q (w 0x176c34885111e66 0x2b3c3e14f4b8bc2 0x23727a6cf0b08fe 0x14bc29f8f4d0bbe) (w 0x107c20d84151e22 0x1a443028f4b0a22 0x343a2efc5e10bb6 0xcb443a85df13f6)) (q (w 0x105413089231e66 0x3cfc48d841f0836 0x177e488891f1e8a 0x90279fc3c11985) (w 0x3ce416683430446 0x290c49e8a1d055e 0x1c3449a858f0e16 0x3cca120c585031a)))) (q (q (q (w 0x373c17b4f458d5a 0x4141794dcf85ea 0x2d827a8c88f1e9f 0x1a444914f538736) (w 0x107c20a85e10a5e 0x33ec1be4f558bb6 0x19dc5cd8f5502de 0xda610683691e82)) (q (w 0x8344918cfb1e65 0xda61b4891e99f7 0x3cc24abc9570e91 0x76a798c91f0cd2) (w 0x223c0db8f558482 0xda443a818d1e62 0xda642c85df04c2 0x3d322efc0e30245))) (q (q (w 0x25d478888dd0a7e 0x107c20d84150a52 0x17842ed86910a22 0x2372798c9fb11f6) (w 0x7c42e381211786 0x23b429780d71c9a 0x14441b8841f082a 0x21d42f085db0d22)) (q (w 0x27ec47d8f4519f6 0xda4491891f0d5a 0x246c30282611e62 0x248c48f86ad0536) (w 0xf1c1f2436986d2 0x105639281e086e3 0x2f0e0f087250599 0x24c267dc18d055e))))) (q (q (q (q (w 0x17843484f3181d6 0x35b44914f458bb6 0x167c5c6859c9e9b 0x3d5e07684e4971b) (w 0x3402c80551bc1 0x36c07a811c9eb3 0x15c0298de09eb7 0x37408e4f5d801a)) (q (w 0x2ee602b8bb89ebf 0xe3a7b0c1050241 0x2d4a7b1c037017e 0x1d227b2c08301fa) (w 0x147c3b147498572 0x29da3b1c6cd0a2e 0x74c53b4f678c9a 0x14fc43f88fa9ed3))) (q (q (w 0x2934173487f8a6e 0xc7c1af4f6b92a2 0x3dbe25c8e9a9edb 0x3dc629484b91bfd) (w 0x3db27b9ca4b09e5 0x1aac4914f758e8a 0x21c07e896a9eef 0x3dee19b8e0c9ef3)) (q (w 0x6527bec05907b9 0x88c2c74f7f8046 0x294c3d3421d843a 0xc5c18e871e9f03) (w 0x2544499892a9f07 0x3e1e39d8f859272 0x1ce24d6c9ad06bd 0x36b40918f37006a)))) (q (q (q (w 0xa9c04081f702be 0xda410682070d52 0x1ce6491891f0cee 0x3d5219ac33505b1) (w 0x101a7aac1b7031a 0xf041e388dd0106 0x199c48388fb0dbe 0x19dc33a86b50c6a)) (q (w 0xa8c1508369114e 0xda40db820d040e 0x27ac44746df90b2 0x1b7e39c86df1f13) (w 0x1ce61e886d50ea5 0x247a001c0030df1 0xf1c5d446df8dbe 0x1be781806e8df3))) (q (q (w 0x2ea61e780ef17d9 0x290c5f6ccd705cd 0x2aec0904cd78e6e 0x17c3d7873702da) (w 0x6dc19f8d451852 0x229c13089ff111e 0x244431982a110b2 0x185c5e583c70b6a)) (q (w 0x8341b482070546 0x3b543f142a18dbe 0x14fc5488933063e 0x2aec7ba87849577) (w 0xab415c8875031a 0x98417982f9066e 0x229c1e38309111e 0xc2444780fd06d2)))))) (q (q (q (q (q (w 0x24441b488a7078e 0xc2444786690b6a 0x2f2c1e382a1120e 0x83410382a30c2e) (w 0xda445388590dbe 0xa8c31989fa8543 0x23ec36f820d040e 0x23b2150c3690542)) (q (w 0x21fc2ae864515ea 0x266c4a883651282 0x1f143dd87b90e8a 0x35b44838f0b1e12) (w 0x16f448882611246 0xda445385c711ba 0xa842e1891b0c0a 0x3d422aec6670dbe))) (q (q (w 0x157443fc337067e 0x2bd22aec369114e 0x2aee29488ed095a 0x248c3558f450a22) (w 0x266c3dc8f0b120e 0x9846d487a71486 0x24442c285c711ba 0x170c48d86050b7a)) (q (w 0x13c2150c6df0542 0x157447d46df81fe 0x5541b242a18542 0x3b5632b82d88abb) (w 0x247a781c66b1ee5 0x16c73142a18542 0x24e452186f89cc7 0x3d1602d83da8df3)))) (q (q (q (w 0x247c10689eb039d 0x3d727a8c2a103ce 0xd5419f8caf0a6e 0x229c20f8211041a) (w 0x3d440e2888f06d2 0x3d4628d82a10196 0x247c7a88ecb11d9 0x56c15081e303ce)) (q (w 0x247a7a8c369114e 0x3ddc15081e70cee 0x3d444834f75923e 0x195c33a4f519eea) (w 0x79c48f8f5105ba 0x27620f1c2a103c6 0x27661b488a704c2 0x229c15081af14f1))) (q (q (w 0x78c43a82af06d2 0x27640aa8bb883c7 0x83417181cf03c6 0xa840f38f890542) (w 0x18cc4f541e3923e 0xda410382a3123e 0xa8410681e30392 0x78c0e486690ce6)) (q (w 0x72648f82a1041a 0x78e56a87a51821 0xb6a0f3cf410ced 0xc7c43a820781ca) (w 0x56c3a28361062a 0x195c19f86a50fc6 0x229c4f58675111e 0x1aa448d860503ce))))) (q (q (q (q (w 0x241c62c88fb0a7e 0x2caa150c6770d56 0x18ce3f08369934a 0x223c19f89d98d4a) (w 0x229c47686750cd2 0x1aa448d860503ce 0x241c62c88fb0a7e 0x79e15086770d56)) (q (w 0x1e343218a431b51 0x181423f8569130e 0x79c49142a18a7e 0x29e60c281fa83cf) (w 0x1eb27a0c2af15d5 0xf1c661847f159e 0x25d42e188dd1236 0x2f2a7a8c53f03ce))) (q (q (w 0x1c8c52186f91912 0x21640c681b7059a 0xabc0f3853f1ea2 0x1ca43bb894e9ea3) (w 0x23b47bac0d7059e 0x14447a889070a52 0x17842ed8691062a 0x223c157866711f6)) (q (w 0xcb443a8d990cd2 0x2b3a7a8c6ad1e66 0x241c3d6853f08fe 0x18141e38f4b0b62) (w 0x216448d88dd036e 0x79c2de85b50b76 0x17842ed86910a22 0x2b3c7a88910959f)))) (q (q (q (w 0x19a4333888f11f6 0x3ccc19688751b32 0xf1c6614acf8d5a 0x2b3e56789229e97) (w 0x2ed2731ce630395 0x3dcc27984f100b6 0x3b6e23f8eda9ea3 0x269476d8abb120d)) (q (w 0x37643d387ad1336 0x23ea55dc6050a22 0x17843488abb13f6 0x23742de89110bb6) (w 0x79c2e1891b0b8e 0x279c6d44abb9246 0x1a940d7887e9ee7 0x21fe52189511822))) (q (q (w 0x2c4a7bbc5690f1a 0x13c41e08cc30eba 0x14dc73888ed01fe 0x16f4488841b1eee) (w 0xa8447d847f0c0a 0x241c56788a702b6 0x170c48d8abb0d56 0x79c42c85c711ba)) (q (w 0x27fc447475d9246 0x2b3c453830910b3 0x2f2c47d83c70eba 0x351442c48ed83ce) (w 0x128c3ff806b04ee 0x23ec1e388ed120e 0x2f2c3ae8acf114e 0x18f40f385b51222)))))))))) (q (q (q (q (q (q (w 0x7242ed891b0bba 0x1aa449141c993f6 0x3d620e4c91b0392 0x198c1ed8ba506aa) (w 0x14dc07f84f309e2 0x107c20d8211041a 0x1ffe4d383668bbb 0x19a4447833f1a35)) (q (w 0x1d74302853f0ce6 0x24440e48acf114e 0x216647d81e70b76 0x23b60c6831f145d) (w 0x322407588b9111d 0x191452189511b16 0x18142b289850f1a 0x3d740e548b98a7e))) (q (q (w 0xcfc44780fd05e6 0x1a5c18a8c13066e 0x14fc0ad88b90a22 0x23ec42c86c10aae) (w 0x106c108820d0bc2 0x185c0e885db083e 0x2b3c45385590eba 0x79c2dd89110392)) (q (w 0x144463786968aaf 0x21fc39d878d0aca 0x1b0448885db0bc2 0x56c2ac861713f6) (w 0x72413c85bb0c0a 0x229c2ab81e70eba 0x27c6f045db959e 0x2ed45f0835502be)))) (q (q (q (w 0x271427984c10722 0x199c2ed853701fe 0x84410688350aae 0x1d740e8841f0836) (w 0x17743ca409f959e 0x23ec78586670f86 0x1d7413c82a10c0a 0x237423f8acf114e)) (q (w 0x27e204fc1c9013e 0x8462f3820d8bca 0x2b3c453815b013d 0xd565218c88813f) (w 0x241a20dca991709 0xd7a04fc09f1e9a 0x31fc3a2841f862a 0x322443a87af1246))) (q (q (w 0x19a4447833f1eaa 0x9e430b81e70cda 0x1d7456788a70392 0x36a22abc09f1222) (w 0x1f7432485db8f52 0xf1c3028b850836 0x177603881208837 0x248c3a2841f1e65)) (q (w 0x6dc1e385b10f5e 0x199c44788fb067e 0x181404f866d0cd2 0x79c2ab85bb11ba) (w 0x2b3c45381c904f2 0x634166409f8eba 0x79e4e4835e8393 0x132a02ac05507b5))))) (q (q (q (q (w 0xd40d445578736 0x16446b3858c8bc3 0x1e5664085ae8ebb 0x16422d4c5a903bd) (w 0x341241ac18f0746 0x182c31248598676 0x127c2bc4875889e 0x223e13c835e90ff)) (q (w 0xf92453c5190ad5 0x1c72227c44f08a6 0x247a45cc3410676 0x2f144a0409f813e) (w 0x25aa47dc60511bb 0x6bc2d849078102 0x334a48dc2f31223 0x190c2d6491f9956))) (q (q (w 0x269e3028b851247 0x1be254cccb10ad1 0x3bc3664abb836e 0x2ea60de8ba8959f) (w 0x90e12182490b59 0x7ca124c0e3023d 0x25ba5dac1af030a 0xe6c63d4bcb810e)) (q (w 0x26661cd899898df 0x2b6a63dc15d1c89 0xde2655ce250c9a 0x266c6554cb182c2) (w 0x3643664cab8e56 0x359e0c4871c9a8b 0x4c41af4e718e32 0x3cce07786d48263)))) (q (q (q (w 0x33ae1d08ceb0989 0x24627a6c04903b9 0x9e40ef4f598c3e 0x3dde19f86a09ebb) (w 0xf8600f83e1074d 0xb527c4c18d02f1 0x277a7c5c31d0322 0x1d43c34f8d8d5e)) (q (w 0x19027c8c0db1f1f 0xe9a7c9c5ef0b6e 0xf841e381b71566 0xe741e18f1287c3) (w 0xcb435983809567 0xf340d989f89f2b 0x269c60d8a169f2f 0x303e04f8c0e9f33))) (q (q (w 0xd1c1a5817f0425 0x3e6e04f82f705f2 0x33da7cec0d50ec5 0x175c3e34cf78036) (w 0xe5c2064f9f8bb2 0x996132871a9f43 0x39027d1c16f1f29 0xc7416a4fa581d6)) (q (w 0x19ec2064fa7830e 0x115635286a308aa 0x11c7d4c36f1399 0x3eae1a6837c808f) (w 0x33a27d6c60d0d49 0x61c49f4ce98686 0x1c6a7d7c18d055e 0x9927d8c27104ce)))))) (w 0x16dc2d2426584de 0x26f8bde 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3173137230899041058820),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,657604719426961424),(35,319785261900906500),(42,113263121064079),(55,21763099804354644795244548),(60,7859249834636969386117),(79,235),(93,129660319644891343849947155),(97,1491011),(99,1873523836016951304),(100,118209647952019),(133,122060220588179),(137,999917328266616967),(152,11806208975237974073365),(162,117112082899092),(166,67103426629303556386209934),(178,70729281746455554384216209),(184,76473192180267822683013265),(185,28317776298909169624835092882556359134184931999748),(186,92919471177861),(187,9445818463007429492910),(188,1387144422915080212),(189,10066501641),(202,10773132750418941878276),(203,10773348923201055662084),(212,810742502202318980),(213,1026915284316102788),(214,1026919682631049348),(223,262460819745340580137078677510),(228,11363649245956354228265),(229,95668787273862),(230,100066833784966),(231,100067236438150),(241,4058738588918745473062),(242,1008923427472842921),(243,1724914395572043824),(245,1080973868241920017),(255,1769972931565568044),(259,117110606307506),(262,18777556485582551763053622968556306476),(264,2292182188181463838263381710028846),(268,7261835529137961282731621747032068),(270,1603336999258267693),(288,1337624618357661737),(289,196819158556719),(292,117108055801989),(300,68010157747887788702957702),(306,14610298719827592028177),(311,9335137994714801275044),(313,1248986025796747394734326425294449235749904430),(319,277330607695589446404865884176),(330,8892384591956164354210),(336,508960090045882400),(340,1080969475564830864),(341,125906229469331),(375,26297162157932335384018966),(377,104465886920854),(381,1589797059492626440),(388,3579060201954503745577),(389,135803981824147),(390,626472924403049034315885871304),(391,9298167939327208341652),(392,1855529781224308756),(410,76169411023214990914322596),(426,1860048775289430057),(436,1932097572295057473),(439,67),(440,1477228511902638148),(449,96716463925156081215733777),(453,136904567234743),(454,887298196832829572),(455,896305396087570564),(456,950348591616016516),(457,124804368744580),(466,25390246441303524251942918),(467,247610980104290664207699984388),(468,11953940565911115702276),(476,954875284611965060),(477,1026932878649892996),(478,1026937826452086931),(479,1026937276964839556),(488,12027664488512367419398),(492,122060220784775),(493,113263121064070),(494,117661570228358),(496,402910939549096276053692783582317092421638),(504,110512261300374),(518,15053020595190753755202),(520,923326993851793540),(522,1391638675888308232),(523,932334193106534532),(525,549501283255115849),(526,986377388634980484),(527,1441255788969967664),(528,119860593524899),(531,1585320401457225760),(535,15053034108739421585474),(537,126034501605920164077404172),(546,66800826099900788803485832),(547,130303671771268),(550,7768425352015874300990411751727170),(551,1477232909882040388),(552,196819158704207),(554,1010274528383776625181474701374),(555,1860048774350102601),(556,136905708085417),(557,129661352860747545828704270),(561,77379554490082365961142422),(562,15100723348),(579,2271892346101135253292025345753104),(603,11363649242107861958661),(611,12544200349122673803284),(629,7933050320630171631750),(632,122060220711062),(635,1013428127551529110),(638,262470492037476332793527459884),(639,1531276106215890964),(640,126941712488478997090025498),(645,1108003719927685270),(646,25692699239116721896177684),(664,138553499295956),(666,136905372541121),(683,12544240880419607224340),(686,1441240395807178800),(695,9335178524913900683425),(696,1157548814258847880),(707,1868003),(717,116010624778388),(724,10920972430230577029128),(729,1441205211435089980),(749,1896075922839887945),(750,87970997739655),(751,117108726890629),(752,810742502202318997),(756,1639371844329701420),(757,1639371844329504817),(758,1639370194458083372),(767,1080994217999302828),(768,1135039063399170220),(778,16040706222),(781,27808430166968156451012616),(785,10067443745),(791,5213203265182545509298726564601992),(793,1724931989436014657),(799,1153045214430617760),(807,30528771538038851413549064),(831,5192923331761277002917761473871892),(834,636377653827592101486417821844),(845,7674633757517434462344),(867,1751936540138848260),(868,1878051627853299732),(869,126033542186047456325828627),(870,1787965337157812228),(871,3579082729299831734292),(872,1823994134176776196),(873,3318039),(874,1842008532686258180),(875,48664761806122536823029828),(876,436896998315573301),(877,1445681871416770596),(878,3468379739160842674198),(879,14899929286),(880,1445717610041311280),(881,3579060210201981927456),(883,3318025),(884,3350793),(885,3318031),(886,3481873),(887,3514641),(888,3547409),(889,1751958533056086060),(890,170428262178854),(891,3186967),(892,1860038328989589542),(893,1153060608666992819),(894,3514653),(895,3547421),(897,3252517),(899,3252519),(900,59484940650940550557662526767108366340),(903,103366375415941),(904,3481897),(906,3547433),(907,14499618272979467206722),(908,14942340130748496445506),(909,1783483730447679532),(910,1819512527466643500),(911,1842030525603495980),(912,103366375415956),(914,2531625),(917,3547445),(918,1400645875143065608),(920,3137847),(923,3547447),(924,212949263467218831024366600196),(930,3547457),(931,3252551),(932,8412674664949647474820),(933,2150183033198643116711202311913476),(936,6973648475517619568776),(940,4169356013961335676936),(941,3481929),(942,881501563282706316697627066372),(943,188573626941510),(944,1878068121400131634),(945,262471398990104467993576652804),(946,756685010740740136),(947,1026900988382969956),(948,900800198816596040),(949,954843394345042004),(950,864771401797632064),(951,195720251220004),(953,2941269),(955,3514709),(957,3726634162791054082070),(959,3449175),(961,557140422303465144792414044302),(963,138548264091780),(965,1080944183911415920),(970,59485102989450378726519544947023167492),(971,963850593599782998),(974,15385071001765033975876),(975,3481957),(978,2941225),(980,3449191),(981,3481959),(986,32946918338680239438708780),(991,3481969),(992,819735405523927094),(995,1860053722890649650),(996,1008886589873487968),(997,810728206269186100),(998,9445872508950864896200),(999,14429905059),(1000,968389380887953576),(1001,107605761626495690282967060),(1002,864791743903596608),(1003,1724940787072729168),(1004,15385039458423552778281),(1010,1720437186371412047),(1011,76472860084835697019748486),(1016,8412620620654405927060),(1017,51177427936563469212387987540404125700),(1023,29319919527907518755242016),(1027,77380587593332632860598448),(1029,9445872500153832145056),(1031,1153054010859307153),(1033,1139534415213011092),(1035,51177427936563469212387987541813526534),(1037,8412530547011919970441),(1038,1878054926790836274),(1040,9445818464107210014769),(1042,1153027619291398205),(1044,945892588104166460805685567520),(1046,197370525392990),(1048,5192923331761425220963724221186220),(1050,13134536697925339521029),(1051,125359158239381),(1053,1121518367436087446),(1055,99515802632276),(1061,136354073264332),(1068,210014103412795),(1075,1085493419378811013),(1082,1657386791655301168),(1087,8302034753246343725201),(1088,887309742778802308),(1095,11806425149670295044137),(1100,136351724003460),(1107,12986944723789992796192),(1111,810740302977540228),(1112,1544768760739938326),(1114,76171218997795045942567060),(1116,1819512527936544812),(1118,77380587633869427754893516),(1119,9224227824150620029075),(1120,77380587588826834210037908),(1121,1031424932129874068),(1122,574473093641759578005508784260),(1124,1153060607123661005),(1126,136349240836228),(1128,959359089606967336),(1134,14094924823110485590078),(1142,30527775260717240165933088),(1149,1720571877820776510),(1155,123706400751761),(1160,196823789453382),(1165,13208724541320620523590),(1167,58488303714312155546491362517404975136),(1169,196820836663334),(1173,1540282755446358089),(1174,1540284404713799759),(1175,1107989974220185750),(1176,1540282755446382614),(1177,210013029818430),(1178,3416421),(1179,3023205),(1180,3383639),(1181,15237433991081509568534),(1182,3383607),(1183,3456759802112509794809503356636015011421011972),(1184,210014909112382),(1185,8892344063958369771656),(1186,1396183508611162134),(1187,12654903331561725681686),(1188,1013432525396541492),(1189,981901280825409620),(1190,9445872506202152935572),(1191,1531274456680013844),(1192,3383679),(1193,116558367064148),(1194,959382182840926341),(1195,68916630976875698041798824),(1196,119859049816219),(1197,14094924821460144406590),(1198,176478999003198),(1199,1067452075250319412),(1200,1067469667436363860),(1201,1157564209166024768),(1202,141303955062848),(1203,9335174030108285902912),(1204,1153060609405583580),(1205,15100723336),(1206,1053948428495978658),(1207,12953239688),(1208,196819964174406),(1209,120960574963893),(1210,140754200109225),(1211,1139547610023534761),(1212,810700714317086760),(1213,34155622684767196247621664),(1214,3394592769464282038292),(1215,136350247157824),(1216,9445746397715132317841),(1217,29319919505397767626555414),(1218,4501501003276764282912),(1219,4501514514075646296096),(1220,1544781406935744532),(1221,4501428928088392564768),(1222,12581116359116990316576),(1223,1855536379099480096),(1224,82472499675200),(1225,2941271),(1226,2548021),(1227,9445854462113405796406),(1228,13134536690778379984932),(1229,3416405),(1230,2892117),(1231,1049444273005002792),(1232,8707894651363880632489),(1233,29319919527919614859722784),(1234,3514721),(1235,1720571877820973094),(1236,1445708813008764960),(1237,1139547611097506012),(1238,1391648023146627120),(1239,15827743316089871400992),(1240,968378385771675798),(1241,2941237),(1242,9113718516834765176980),(1243,25692699239112873404039188),(1244,135255031472338),(1245,14094852763866106617878),(1246,9445818439365111021737),(1247,1535780805421957152),(1248,1013427028241260745),(1249,29319919473864323226796064),(1250,122060220735623),(1251,1720442134173589559),(1252,3137857),(1253,4058707070319363227680),(1254,2435213424755130548228),(1255,19647332212727234408218646),(1256,140754200436937),(1257,135802303979668),(1258,8633945523490613698722),(1259,990909029768831124),(1260,33249039131138801390854206),(1261,9445818439364976648352),(1262,1139547611433148585),(1263,9445818456959310438560),(1264,210014103650355),(1265,900801844728102964),(1266,4169459608299785142320),(1267,3023207),(1268,3615953696699328020502),(1269,16712007863),(1270,136902688039081),(1271,136349441753140),(1272,9445872508951536042172),(1273,140750441906352),(1274,138548465008692),(1275,1080945831702069300),(1276,262470492037476332793191841836),(1277,17181909207),(1278,9076622340864785694855),(1279,17181909175),(1280,117110606307475),(1281,7933005284632488460420),(1282,1107986125593690175),(1283,9445872513898734166197),(1284,1153060609605738557),(1285,120960709206164),(1286,3137879),(1287,855784545856962695),(1288,106115154387079),(1289,59152694578462176571797440854736879652),(1290,633901773306272447823716139170),(1291,210014304976958),(1292,70126110207819738898301060),(1293,1053947328648847525),(1294,3416373),(1295,9445872508950931939516),(1296,2793781),(1297,25692699239113973116993556),(1298,2924885),(1299,30528992889958886600376340),(1300,1108003719927636103),(1301,855784546259771542),(1302,4169387534761620537376),(1303,19647258416744840498020384),(1304,29319845709414273399390228),(1305,810736450055700532),(1306,963858837386477632),(1307,1108003719122149526),(1308,9335178533710866424028),(1309,127554691555464),(1310,1153060607592603709),(1311,8634107674520226177159),(1312,123709488152726),(1313,3383655),(1314,196269402800166),(1315,210013231210558),(1316,77380587593335931865440464),(1317,116010759012502),(1318,210013029646387),(1319,7010483406423381401742),(1320,9445872500154973159629),(1321,15384967400829514850324),(1322,13577312605486631624745),(1323,8560158544446727987336),(1324,77380587593332631719485609),(1325,14094852755069543628822),(1326,1391646373409341462),(1327,10134519894),(1328,968374537145335958),(1329,1589821251701587988),(1330,2398346975799809458208),(1331,279804976653788186213557207060),(1332,1441205211435073591),(1333,2398346975800010735636),(1334,9482747967847440818229),(1335,110510986133649),(1336,12986944728738600452113),(1337,110511657238673),(1338,77682819070750989487849650),(1339,1396151622304153638),(1340,1044931881915711525),(1341,1855518784765788192),(1342,2398346975800010784800),(1343,292764215905927200),(1344,1031427681311695017),(1345,959377233696587923),(1346,9126993941),(1347,160950945671128946658892840968),(1348,74357571806784438798565524),(1349,1008928926440472731),(1350,8560320698775009566884),(1351,3578961114515559039014),(1352,1540284404713799750),(1353,1589824000614875206),(1354,1387154318989631508),(1355,1896106156053831718),(1356,1010265461698437987236542169120),(1357,3449161),(1358,29319845686892427106353184),(1359,29319845686892427106058248),(1360,29319919473868721944264712),(1361,4501428926438655279142),(1362,262468981064678267941168398340),(1363,1535783004109611046),(1364,623994323983129723818510745796),(1365,76171182140357687318487176),(1366,9335106447525834768546),(1367,3449129),(1368,1661854653530554376),(1369,144294679154210597108698960016868626284550),(1370,1387141674270367780),(1371,9445818439364506919072),(1372,100617461989524),(1373,15237433991082717667369),(1374,7261984150550913094631922929795113),(1375,1589804757013643302),(1376,9335097462319832735940),(1377,626467786025566783427505848452),(1378,13209264933137824538662),(1379,1396149973036736550),(1380,1603336997244936233),(1381,4501442454832206561312),(1382,1157563658807279681),(1383,119989097627488584571437060),(1384,3514711),(1385,9445786914167115235473),(1386,10920927384338698674214),(1387,1396151622304178214),(1388,1531345375045763125),(1389,1531277205324841013),(1390,1855536378495516725),(1391,1544788004206952501),(1392,13134568224770857803817),(1393,29319919527907518889558048),(1394,1531274456545656883),(1395,8412616123095850721344),(1396,1540282755446382662),(1397,19647332235247982129479712),(1398,19647332235247982129446932),(1399,28412966863738020437475350),(1400,3514697),(1401,12987016787982039646225),(1402,12544240884268099321929),(1403,8412616116498780954676),(1404,8412616117598292582454),(1405,1531305793096949828),(1406,103366375415972),(1407,9076816013242425368754),(1408,1950092727203282982),(1409,12101573072442572193800),(1410,1031427681043259565),(1411,29319845686892426971840520),(1412,1121514518138241171),(1413,9298023809293577765012),(1414,3023201),(1415,34156139337732941200752657),(1416,279804977834523939713378205728),(1417,12101519022650443767878),(1418,3579051200253008281620),(1419,279803768724205352552310767636),(1420,89464680070542517336350758),(1421,3726548577903312142344),(1422,99517749108884),(1423,1481731012152557588),(1424,900799097895395409),(1425,1878051627853185044),(1426,1878109352683544596),(1427,9335097462319832473764),(1428,34155880939179279103819796),(1429,1585320400987529281),(1430,12544222866021097775172),(1431,1531277205324840980),(1432,1531305793432494162),(1433,1540284404713824326),(1434,26297162157928486757777430),(1435,1531332181376016466),(1436,436896998315573280),(1437,3579082729299630407712),(1438,1396146124611698710),(1439,7464206541841843005539712053641282),(1440,10920927384338228887560),(1441,1031445275242299525),(1442,963862685744357416),(1443,29319845686888028522807328),(1444,3579060210201981927489),(1445,4868332964281059952614886513688712),(1446,9187528003976283455560),(1447,8892267485169968095374),(1448,3579060210201847570464),(1449,10067517576),(1450,13490110609),(1451,1396198901304148006),(1452,1531305793096949842),(1453,1108007568553975958),(1454,927845989125062799),(1455,110512261300372),(1456,30528771538038850943746089),(1457,96718234826099057001496593),(1458,11806208974137992675345),(1459,1013430876867526816),(1460,120960573808661),(1461,8302025743298712887456),(1462,118211795779732),(1463,77380587377131808972079252),(1464,1441240395807178812),(1465,136901949841586),(1466,900818887359651892),(1467,196819964026950),(1468,1860047125082587158),(1469,12617949347),(1470,5192923331458787924176897119510676),(1471,9445872513349582291125),(1472,1153060604975915181),(1473,7674638264415596716168),(1474,210014909112414),(1475,3137895),(1476,1121531563320606945),(1477,1108009218089869510),(1478,71335183677961894102401192),(1479,9150584977888808198276),(1480,2810153),(1481,3468402264857574031380),(1482,869298644079460514),(1483,1139528917520589001),(1484,4169387546857590800422),(1485,9445854490153905987752),(1486,196820165247014),(1487,9076667379610442653865),(1488,4058675554468357259286),(1489,841868142126996347231526092820),(1490,1107994922022486151),(1491,4095582550115855319084),(1492,1612476688925908999),(1493,77380587570812985120686244),(1494,1544774809060671496),(1495,579421832775745762476176982148),(1496,4169459615997574381606),(1497,131953475838004),(1498,792726452276879397),(1499,1855545176266244144),(1500,11208491143),(1501,99517749002373),(1502,1607847196761096240),(1503,4058720597062372016160),(1504,202317723697200),(1505,18135842874297623232413704),(1506,196820836663366),(1507,9445746396615486808224),(1508,9445872500153832251552),(1509,110513871986838),(1510,1535786853340037188),(1511,1153060609605869629),(1512,1153045210403168337),(1513,626468994951359375908892221589),(1514,77380144839928223479644320),(1515,9445818456959444705440),(1516,1153045214095081632),(1517,118209782243382),(1518,9445818456958974943392),(1519,1107986125592780823),(1520,10738647173),(1521,9445786914167584997521),(1522,841876607301413200737071677508),(1523,881490688558545369538071666756),(1524,9445800424966467199136),(1525,76473450475217251263070368),(1526,13209264911147591983142),(1527,4169356020560083337238),(1528,9445872513900143747260),(1529,131955623321684),(1530,1080981571735781447),(1531,8117526758669507674244),(1532,117112082825397),(1533,124807187701924),(1534,124806717800596),(1535,118211795779765),(1536,9445800442560800989344),(1537,1013430327111630998),(1538,12101424440460393652241),(1539,26297162171443134266130454),(1540,7674638256168252801159),(1541,1031423832416747653),(1542,1107986125795221654),(1543,76473819180408546650243222),(1544,196819964174374),(1545,34155622684767196247564320),(1546,138553499295951),(1547,25692699261640218597556232),(1548,100616455241791),(1549,100615380787239),(1550,959366238378991749),(1551,1080943079768596521),(1552,1157548814124613768),(1553,999899734335553686),(1554,1013431974231400598),(1555,855784546394038422),(1556,1612344197774909478),(1557,1139540462862303355),(1558,4169356018910815895574),(1559,70126110207819738898407560),(1560,1135039057156775977),(1561,8855391997672062066729),(1562,6494006103054195196039),(1563,139104932602039),(1564,77379886544978794094362786),(1565,1121500773102297223),(1566,495449841389256742),(1567,1139534415078768788),(1568,9335106449725394895010),(1569,9445602261084432236694),(1570,959382179284066437),(1571,135803981529221),(1572,1080969466973855761),(1573,8855301925678172479529),(1574,12282232980),(1575,77380587633865579531305157),(1576,123706400751751),(1577,1135032463845400645),(1578,1121500773102297238),(1579,140754200363191),(1580,16712007895),(1581,136905372737737),(1582,824258248953725061),(1583,9445818456959444811983),(1584,123314344747336099095494722),(1585,5192923331761425261497770068058322),(1586,824251100920053800),(1587,3468379745758382317590),(1588,824257697989820468),(1589,9445602261084499468448),(1590,990909030103941189),(1591,126037453485803870320500809),(1592,103366241173637),(1593,1026924081684324520),(1594,5192923326925279062997258722361504),(1595,1153058409979240617),(1596,12101573072442572177416),(1597,11806353092076256960529),(1598,1080994217999302821),(1599,77380587620358628872519861),(1600,262463237744544753136515039236),(1601,77380587534779238151790760),(1602,1157561459784024129),(1603,8633945523490613641361),(1604,1612350795784052777),(1605,123314603042287727034376258),(1606,13577312605488041033805),(1607,1130538760830238870),(1608,1612349146516611113),(1609,1080994217999302833),(1610,11806425149670160670752),(1611,202317723689008),(1612,8634058124478226407589),(1613,968371786755506323),(1614,1116998822943662096),(1615,436899197338763296),(1616,1396149973036482579),(1617,1107991623487602838),(1618,1117010918041362486),(1619,1531277205727518788),(1620,193520556793888),(1621,15976758422209103929397),(1622,1153060605445120093),(1623,29319919527918514005606420),(1624,106115624304816),(1625,108313439215748),(1626,886440030126236442478723235941),(1627,1612342547366469673),(1628,7674777890300112208007),(1629,1139527817807634633),(1630,990909030104211589),(1631,136354408882380),(1632,9335169512216416821431),(1633,196820165500998),(1634,981897982156210240),(1635,1396183508611162150),(1636,11437229051169969717255),(1637,118211393142934),(1638,136353871487108),(1639,210014908588079),(1640,1747458235386396716),(1641,33853944744784538091667500),(1642,33853944744784538091667505),(1643,15976740392965643886630),(1644,11437229051170506792998),(1645,1391662868097286164),(1646,196819158228999),(1647,1139516820879220884),(1648,195720318328900),(1649,1139516820879220900),(1650,33853944681723146380099628),(1651,25636462686),(1652,210013029621815),(1653,107606942186589563183054925),(1654,196819359555591),(1655,881490688558824548731148017732),(1656,8458606640825314068308624958464037),(1657,108312969494662),(1658,77380587620352029118341288),(1659,1333088032240345093),(1660,1026940575633997924),(1661,30527590802285351592599560),(1662,122060220710935),(1663,9076766462650871070886),(1664,118207567093831),(1665,195720251220036),(1666,210014103388219),(1667,19647332235249081641074710),(1668,1080983771162443888),(1669,12064648055249806393410),(1670,14905446628855839596585),(1671,981902380337037398),(1672,1445681871416770568),(1673,19647332181198188725927944),(1674,136353669718109),(1675,136905372475561),(1676,1139540462862303419),(1677,4058738611459673481257),(1678,1117010918779699332),(1679,108209707982415902366040070),(1680,1139548711078707404),(1681,30528992813381748808515604),(1682,13134536697922923634724),(1683,13208868674100882423846),(1684,1117025213370474697),(1685,8412674679794329354372),(1686,7084373982552213594176),(1687,1049450876786745509),(1688,9445872508951535780027),(1689,7010555477762455486575),(1690,2941239),(1691,1616826354777866278),(1692,14942340134597927993410),(1693,14610298741271156064322),(1694,423372453793161254),(1695,1878047779361161236),(1696,170981440864318),(1697,229255355867204),(1698,119989023840511190087385094),(1699,2398346975800010866710),(1700,13614134027244725207072),(1701,1108003719927685321),(1702,1589821251701473300),(1703,2398324453952777879560),(1704,29319919527918515347783700),(1705,1391665617480417312),(1706,1616826354777767958),(1707,108210667226615785902694432),(1708,1067478469435760772),(1709,12027664488512367419431),(1710,1396151622304153647),(1711,1396146124410241031),(1712,99517748903973),(1713,136903627710633),(1714,9076653868811560542377),(1715,122105418945716624359235621),(1716,9445746397715132653728),(1717,1153045213558153376),(1718,139104933036257),(1719,122609909424262),(1720,905315894816047144),(1721,110513066606725),(1722,139104932864183),(1723,1139534415078654100),(1724,9445872513900143747292),(1725,524947029589566521212081873028),(1726,64080447947945132722143376),(1727,5192923331761425261500518847054021),(1728,4169387546857590825022),(1729,1616828004045307942),(1730,113263121064073),(1731,77380144830940816776732848),(1732,29319919505397767827881992),(1733,29319919527919614859411478),(1734,1107986125593673863),(1735,1121518367436087431),(1736,15089819494550180372486),(1737,29319919527919614859747360),(1738,1108007568553951415),(1739,99516540919941),(1740,139104933036225),(1741,139104933036273),(1742,118209782030471),(1743,13577312604388260708369),(1744,7785431311700773118084),(1745,136905708314825),(1746,74356870952117275618099334),(1747,9076766473647127969926),(1748,1612349146315546697),(1749,10738532487),(1750,1187975),(1751,756687759519809576),(1752,6678478041342865866792),(1753,34156213124709237045723168),(1754,118208238592135),(1755,66796730625444760787353622),(1756,1049447026616762533),(1757,10738630791),(1758,8412530547011919970436),(1759,9335178527112722612397),(1760,6494042131851214127185),(1761,136901480038575),(1762,1153058410315260133),(1763,1108003720128938134),(1764,1139547611433148645),(1765,1860042177280286758),(1766,1540282755446284310),(1767,9076653868811560534184),(1768,104465886789671),(1769,93702007797182400056147986),(1770,33853944744784538091667493),(1771,4058725100662469214230),(1772,1612349146516873289),(1773,120960709206212),(1774,116560313360519),(1775,3726625153942531899412),(1776,67103426624814250410000526),(1777,1031445275242807497),(1778,1657439569421647920),(1779,1855527031841275912),(1780,9445872506202488479932),(1781,8191210153272293900423),(1782,197370525368382),(1783,32644723813297375276466196),(1784,12544240884268099248148),(1785,195720318328868),(1786,9445818456959444656288),(1787,1540278906820042774),(1788,1387141674270367764),(1789,1396151622304178198),(1790,8633945524590058242210),(1791,120960574963845),(1792,170980635361318),(1793,1121520017173348545),(1794,135254830145746),(1795,9445818456959444811977),(1796,8634089656273023344775),(1797,887312492832915590),(1798,12752183462),(1799,1387190602873348146),(1800,140752589668572),(1801,1585355586030780508),(1802,1616822506151526422),(1803,1441205211435032629),(1804,1013431976714698897),(1805,76473450434700800018350225),(1806,1013431976714305617),(1807,99137820842124492247973956),(1808,1135039063399170237),(1809,139104932995273),(1810,1387155418836803634),(1811,12953239700),(1812,99517749108869),(1813,70126147164355531113824388),(1814,12953223304),(1815,110512261218452),(1816,123709488177287),(1817,7933032307332180639879),(1818,1031441426750709908),(1819,2924853),(1820,135803981824148),(1821,122060220711095),(1822,1950094376806252576),(1823,140750441922748),(1824,123708011364500),(1825,30528587007531224846901270),(1826,11806208975237504303121),(1827,36875853429412795251048468),(1828,139105067278529),(1829,92918800089233),(1830,136904768757953),(1831,125908377215123),(1832,1153027619291398207),(1833,15385134050509878386741),(1834,1108007568553951367),(1835,139104932995287),(1836,1080994217999245484),(1837,1067469673342738564),(1838,108312633966725),(1839,3726665689087957319702),(1840,9335137996365948010660),(1841,9076766473645383286951),(1842,34156213174253781957345348),(1843,140754200436965),(1844,77380587588826834210037941),(1845,1031445275242733716),(1846,1031445275242733749),(1847,1540284404713799753),(1848,17614319690372888063741565640026431525),(1849,140752589652176),(1850,9076798003793328914582),(1851,936859236700815493),(1852,2398355981899552522260),(1853,1396163716931960851),(1854,29318849481640505531318292),(1855,120960709206197),(1856,13577312605486161862673),(1857,135254628819094),(1858,29319661241959791200616470),(1859,1108007568822427798),(1860,1107986124788383891),(1861,70126147096801536703266948),(1862,110511657238663),(1863,110513200824455),(1864,9335137994716412084412),(1865,118209648001171),(1866,7932955736241568268438),(1867,122060220457095),(1868,136349106315297),(1869,1139534415078768836),(1870,1139547611433148648),(1871,117110136520868),(1872,13221675141),(1873,436896998315532310),(1874,122060220833975),(1875,15100706952),(1876,6494042136800291520647),(1877,125906229543045),(1878,1108003719927611575),(1879,13134536697925339783204),(1880,123155436830816),(1881,1108003718115508390),(1882,959376683940782227),(1883,100617462030469),(1884,1603411766250586148),(1885,968374535937245319),(1886,139104932864215),(1887,29319661228448992318504982),(1888,122060220211335),(1889,1139534415213011125),(1890,484580867991042345405566264820243863289892),(1891,210014103625815),(1892,210021687181425),(1893,1121523864859746468),(1894,12986944727637813362705),(1895,1031430430090764457),(1896,10067542025),(1897,761196308023378055),(1898,135802303979684),(1899,1333140808999944228),(1900,436896998315597877),(1901,12987016787981905879113),(1902,8634089656273022886021),(1903,17181909203),(1904,1130524467044843668),(1905,77380587633869427217891501),(1906,1139547611097530583),(1907,1157562007659872340),(1908,1139547611097129129),(1909,262463237744553761983627837444),(1910,1139547611097530551),(1911,8412679160296561352741),(1912,1121506819946389668),(1913,792726454291169425),(1914,792726454156722215),(1915,1135017066924613713),(1916,72846488539933675269521582),(1917,9150634525178538500177),(1918,626473528607483716876891340950),(1919,8892402627796626940069),(1920,508962289538809894),(1921,999917327058518166),(1922,1319590975911280644),(1923,1720435536634175550),(1924,34156213124710336087703600),(1925,13577312605487772540976),(1926,136904567087273),(1927,1720435537305329726),(1928,1008926177124515936),(1929,262470492037476332790507159556),(1930,1000352269719158943043713048608),(1931,12101501009351378804804),(1932,15976740414955406540822),(1933,11363649242107862130708),(1934,8154384229017440518280),(1935,1153045214430625985),(1936,118211661512887),(1937,8191322755910046236806),(1938,119687567288493311217205314),(1939,17614096571487847391846150224063021060),(1940,954875284611965088),(1941,139104932995255),(1942,120960574890117),(1943,8117526774614708363397),(1944,1540314091997552725),(1945,123615875086332472095555588),(1946,117110606307488),(1947,10738622600),(1948,1396149973036736553),(1949,1657386791789469744),(1950,2150158273491163044391432973639684),(1951,196825936961637),(1952,19647332235249081842434080),(1953,136904567349449),(1954,113263121064103),(1955,140754200338633),(1956,1612349145577234483),(1957,1612350795784314953),(1958,10920792269752002215943),(1959,118210252169382),(1960,74357129229042957759561878),(1961,3726656681889508171817),(1962,454893802491346985),(1963,12617996332616565317651),(1964,13577884562641187070032),(1965,12148015251),(1966,10920981434130827100168),(1967,117108727005331),(1968,118209782218888),(1969,7342691439533838475398),(1970,13490380945),(1971,1396161518579933222),(1972,93694149344588813329276937),(1973,15238406772449782194214),(1974,1441187619047645232),(1975,1139534415213011140),(1976,1139534415213011077),(1977,1661888742216622153),(1978,3394592769463409877042),(1979,1720442135247331383),(1980,123708548505769),(1981,12282282047),(1982,117661570228375),(1983,10773132750418941878293),(1984,13245145088279206862868),(1985,15089914069593136472110),(1986,1860038328989589566),(1987,1445707163271503934),(1988,11363649248705133223956),(1989,11363649248705133256724),(1990,9335137992517053128864),(1991,1135017616814973060),(1992,9298064336190518141060),(1993,77380587593330982452273328),(1994,9335065917328211706016),(1995,17614096576439003012277372519050453031),(1996,14094924861596077269086),(1997,9076667379610442629270),(1998,262471398990104467993778077702),(1999,227056332455986),(2000,1010191111911886874112713859138),(2001,1139534413736353968),(2002,123708011347991),(2003,11363487112520941248532),(2004,243207025469734916),(2005,1153027620096893088),(2006,1720437186371239983),(2007,421967748591690496340153399992239440052228),(2008,14610330271413866733609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695528,get4 s2695528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99411e806f03b9 0x76c1b786cd0e36 0xe9a7d9c36f1902 0x3ed626484cb0856) (w 0x2427d0cfa10989 0xc0c3e34091848e 0xf24559430385ce 0x10c7a64ab3872e)) (q (w 0x11401f81dc8087 0x1eca01fc04309ce 0xc445740438d9a 0xb1c3e340318b46) (w 0x6040bf82f4858f 0x22be02f81de8f67 0xb527a6c1690af5 0x3eca7dbc1870646))) (q (q (w 0x3b405d4fb98562 0x3ce434e85b08177 0x1941f44fbb836e 0x22e41af4fbd8792) (w 0x3f060db85b09f7f 0x16727e1c1010f0d 0x3f42324fc58cb2 0x3e760678f9c9f8f)) (q (w 0x772650c0ed1941 0x39ec36a8027003e 0x3f2e2fe81a89f93 0x25b2109c09f0425) (w 0x27c544496d813e 0x18be04f862e9513 0x2f52554c09f1551 0x27c50d4bd5813e)))) (q (q (q (w 0x2f8e04f8be29437 0x310261cc09f1871 0x27c5564c41813e 0x2e04f800a955b) (w 0x285263ac09f18e9 0x27c6434a15813e 0x4604f8010990f 0x2b4a00ac09f0029)) (q (w 0x27c14a4ad3813e 0x2fae04f8bea852b 0x28fa5d7c09f175d 0x27c0b24a3f813e) (w 0x5c604f817082cb 0x38224eac09f13a9 0x27c76e4e09813e 0x37f604f8dfc9dbb))) (q (q (w 0x3bf264cc09f1931 0x1bd4132409f813e 0xdbc366806f03aa 0x99615a830283ab) (w 0xc0e1b780b91399 0x47437ac0f50f0d 0x3bf66e881dc939b 0x1c727e6c00b0f95)) (q (w 0x2dec63a4fcf867a 0x33127e9c32d1fa3 0x148c29581631ad6 0x3f5e6b987869fab) (w 0x3f5a7ecc0db0ed9 0x1f027edc0f501f6 0x29527eec00b002a 0x543c34fdf8c0a))))) (q (q (q (q (w 0x1224704800b1fc3 0x1b446b34fe38926 0x3f960e08b949acf 0x3f3600a80111f99) (w 0x1692519c0d71465 0x17ce2dc819b0be6 0x1d927f3c7bf0c41 0xdfa7f4c00b002a)) (q (w 0x66c0fd4feb93aa 0x1a0c4184fed9bfa 0x2e044ea8a151d9e 0xcb47ca89db0502) (w 0xdf41a389d49063 0x275463549db8702 0x31ae4ed83271882 0x2747f7c14d02a1))) (q (q (w 0x337468f4ff181f6 0x2c0088fe099bb 0xc5c18e871c9a3f 0x3fce1e484e69fc3) (w 0x3fd60c0817d05b9 0x3fca7fbc5850b21 0x2040914ff381de 0x3fee3b98dd89ff3)) (q (w 0x84a507c101141d 0x2bf27fec2850522 0xd441094fff833e 0x364181435186a6) (w 0x400624287ee8607 0x1ec3fe82ab002d 0x2252801c0730102 0x6441664fc39f86)))) (q (q (q (w 0x17f40465005863a 0x3fa2803c03b0bf6 0x40265e48fe98022 0x3f72805c3f111c5) (w 0xd1c1094fdd8022 0x403e1d18f12a01b 0x276e4ed8c431881 0x28aa418c6b31061)) (q (w 0x3e82808caad06a2 0x4627d0cf9d0daa 0x3e82809c07301f6 0x25b27d0c0d5019e) (w 0x405671f8381051a 0xcbc19389d51871 0x403280bc6b3202a 0x2dec418434b8696))) (q (q (w 0x70c03981f2a01b 0x7e42dc81aca033 0xe74793501b83e6 0x40767d084ca9e4f) (w 0x4044083810d0f91 0x20ac62e8721163a 0x183435047218572 0x407e1a88e0ca023)) (q (w 0x40866d486431281 0x402e48681632015 0x3e82811c08712d5 0x161467550258cf6) (w 0x2cfa813c9351336 0x5845f5502988de 0x405e0b19016a057 0x40b6357848f0af9)))))) (q (q (q (q (q (w 0xd7a48dc3371235 0x1834310502f999e 0xf1c5d684e2a063 0x16e42f78fc4a067) (w 0x122c30a50359af2 0x40e61a1871aa06f 0x175c2ea81af0b59 0x5f455c880ca077)) (q (w 0x40fe07e8a88a07b 0x41066fb89931851 0x2ab2390c7211219 0xb6c4948899184a) (w 0x6745b982b90196 0xae458e82dd06a2 0x35d443d4c258196 0x40f4612904390f2))) (q (q (w 0x1c844374c258196 0x14dc065853f184a 0x25c44c98df68e43 0x1892612c3df16ea) (w 0x3adc44c5045961a 0xe6c76890329d6f 0x12b475b8e2f11c2 0x32c39088c3122a)) (q (w 0x3dc6ba87869da3 0x2ae40ce90478202 0x32c334903d1512 0x3dc59587c8a093) (w 0x24e43c690490202 0x2a240ce80eb1262 0x40f476886691572 0x2dd2390c7210196)))) (q (q (q (w 0x146c0ad8b3b08b2 0x21e4334904310de 0x1db2390c4ad0e42 0xd4408382f51fca) (w 0x24a2083c2b9021a 0x32c4558ed199be 0x3dc66f87869fcb 0x2ae40ce87d50202)) (q (w 0x40f47f286691512 0x5d46344fe58196 0xa82821ce4102de 0x3ba44ed887702aa) (w 0x1164434887b0d5a 0x19a4821886f01fa 0x40f47f2887910c6 0x2e7c5ca49db8196))) (q (q (w 0x1c8639089da973f 0x38bc4708d611bbd 0x3adc46189150572 0x146c53148c3895a) (w 0x298e25689db9656 0x1d460cc87511da9 0x283c0e282f906a2 0x38406d88cd00e6)) (q (w 0x230c41e82b91d6e 0x35d468f48c38e42 0x104420b8a631e22 0x358607080db083a) (w 0x132a63bc6b518ed 0x35845444eb79e4e 0x3f417c817f038a 0x230c33482b90e42))))) (q (q (q (q (w 0xb6c5568b0a9187 0x40407088cc9617 0x35864558ed1017a 0xcac5ca834b1455) (w 0xc4c05f88cc8657 0x28ac1798213038a 0x6647cd834b0ca2 0x35841958c7115fa)) (q (w 0xae441e88ab1da2 0x2c740ce81068657 0x19a415c8ab905b6 0x3592083c32b1a5a) (w 0xb6c58e8b950696 0x2e7a515c6690572 0x36643c34b9f8572 0x2f40808b9f0e1e))) (q (q (w 0xcac33481071456 0x2dec1b58672820f 0x19a408388150f66 0x2ab445641078656) (w 0x30457f821286d7 0x3ffc3b681990b0e 0x2c2c1b5870f15fa 0x7140bf8c0d18aa)) (q (w 0xae4195866905f2 0x3e6c0cc8afc8183 0xbe40bf80c1173e 0x230c1958669020e) (w 0x1f844d340c18572 0x41e3c08ad10f56 0xcae4388aa71745 0x2e8c1b5c7731985)))) (q (q (q (w 0x21a42de8b7510e2 0x31dc22c8c5710ee 0x298c437887b0d56 0x30443c87210cd2) (w 0x21a47fd84ca8f67 0x16f42e3887115ee 0x1ab47748c571766 0x205643c84ad10f6)) (q (w 0x218a461c51b1725 0x1c8406087b3102a 0x1c8607d88cc8183 0x32c51347b381ea) (w 0x205616c82db030a 0x28ae248849b1095 0x1eca57fc15d1d99 0x2c2e47081631ae6))) (q (q (w 0xde405980971729 0x11bc24288030532 0x128c2c04b95907a 0x212c5568a1e973f) (w 0x2d3c2a8854b012e 0x20f470d86af0946 0x1dc449c8df68947 0x2d3e1cd84cb143f)) (q (w 0x2c2c8114ba3895a 0x2e8c696c8e118ef 0x212a099c90b0266 0x2ed48204d618aa2) (w 0x2ed614284ad0ef6 0x36c16e81850ef5 0x1ec03988cd057a 0x238441e8aad176a))))))) (q (q (q (q (q (q (w 0x35962a8902c976b 0x1a6434085f51096 0x3e343578bb50d2a 0x3fcc80e4bb582c6) (w 0x1cf449c84571336 0x1dea70dc4ad0e76 0x23842c485c914f2 0x9f4401808114f3)) (q (w 0xd8a766c92504c2 0x3b3470dc33f1c36 0x23841cd8925062a 0x27e41258e809d9b) (w 0x1bc422b87bf014a 0x132c3bc87710eea 0x4e419083190276 0x12b4241827d1c36))) (q (q (w 0x1eca052c5170a3e 0x392c09dc2e1033a 0x92c0658ba28497 0xe6c76680a51006) (w 0x2ed4492851711c2 0x31da5d1c90b0a22 0x4cc4858ba307be 0x3aa446641339252)) (q (w 0x46406d80e105ae 0x49e09382589747 0xb7442581ef100d 0x233415e80db024e) (w 0xa145d1807b00e6 0x1abc0b1883d155a 0x17d442542599252 0x96434a86990d02)))) (q (q (q (w 0x58c49486af1aca 0x964052892484b3 0xe6c483880302ae 0x4cc075902311c2) (w 0x242c44980c30a22 0x238450f8af48267 0x14ac42585511bea 0x12b43578bb50a46)) (q (w 0xa0c53c480782c6 0x3841ef824b155a 0x20448387b31616 0x1834106424b907a) (w 0x189c19083190a86 0x1efc1b189311d02 0x1dd43a2893908ae 0x2bd424187790ee2))) (q (q (w 0xcfc13e8157095a 0x224c061824b1006 0x83640389251a5a 0x58c49484a304b1) (w 0x966309863c8497 0x128e556868f050a 0x36c0708ff11199 0x123c2518be7100f)) (q (w 0x148c295884b0aa2 0x58c41e86af0496 0x181474044a39252 0x249469689071006) (w 0x1efc10680eb0946 0xe6c57a87750f3e 0x242c49484ad1a5a 0x11fc4df41338266))))) (q (q (q (q (w 0x4ec08e420d95ea 0x128e29f8d8a8277 0x2cec3c7902708a9 0x2cac64f853f089a) (w 0x56c28d84ad067e 0x24d46758454920f 0x1e3c32186d51336 0x113459d86a301aa)) (q (w 0x298c5958c9f0a7e 0x56c28d84ad067e 0x3a8c07680ef137f 0x14fc4a38930943f) (w 0x30c50f813294f3 0x5bc41841339126 0x22ac41e890b1063 0x55428d8d8a9617))) (q (q (w 0x32c0aa813a9747 0x14fc2568b931b16 0xdb46044bb5865a 0x5642378b951006) (w 0x1cc3c785650ac6 0x132446689251336 0x384358851b0a7e 0x4ec80a80cb01b6)) (q (w 0x22ac1968b0b02c2 0x20f425689290266 0xa0c0f941338182 0x24540cf88032006) (w 0x2c2e2a18fa08277 0x404c08c807b1199 0x30263578d78972b 0x2ab409d81af17dd)))) (q (q (q (w 0x168a09dcd2d107a 0x55c0528395200e 0x1ecc03d813b0142 0xaac0b18d2d172a) (w 0x30244928bfd05c2 0x14440cf82dd0cba 0x18145e240a1922a 0x1eac3f088fa814b)) (q (w 0x92c3c08ad1124a 0x34b43d98df7078e 0x12b428880a101c2 0x167a050c33f1252) (w 0x1322125c5ef0b72 0x266c4988ff31616 0x1cec39e893908ae 0x4ec0ab827d06c6))) (q (q (w 0xc5419f84ad1a5a 0x2ff4125892505c2 0x34b209dc915033e 0x13243b889391bee) (w 0x12b4050813b0196 0x28644980c31252 0x22ac76789d51f45 0x24a448a883d0142)) (q (w 0x22ac0ad84a28143 0x242c256851b176a 0x2332050c9290142 0x58c5ca80e118a2) (w 0x266c59b413b8556 0x15ac2f1878f0b46 0x200c4928485161e 0x146c5fe8e4b0496)))))) (q (q (q (q (q (w 0x84a251c19f02b6 0x160c5408b0f964e 0x6bc0e185af155a 0x15ac2708efb03ee) (w 0x1cc521878f0aca 0x132446687711336 0x56c25180cb01c2 0x146c155883d095a)) (q (w 0x67c075813b1216 0x168c21e83b88277 0x2c9c2fe85bf0d2e 0xb646fe80e10cba) (w 0x3b3c4ea82e117f6 0x28409d88ab065a 0x4cc48a819f1252 0x286060883d0986))) (q (q (w 0x2ab45408bfb161d 0x4ce0fb81fb049a 0x4ee0cf80870b7e 0x1f02251c0ed1e4d) (w 0x3ec4b54a8181ea 0x1ad433b4b0f80e6 0x2c3c3c34b378b86 0x2ed606d80e1172b)) (q (w 0x132c7f98f071f39 0x266c56887df15ea 0x330c3d387ad0f56 0x314619f83c70c0a) (w 0xb7432b867312ca 0x238c6298927176a 0x2cdc2ac8589095a 0x34b64b68e3e98ef)))) (q (q (q (w 0x27360b190131399 0x225463b819d176a 0x2ed605080c10186 0x24b42068ba90da9) (w 0x1ec039878698ef 0x24e42568e6e9beb 0x243428d8af50ee2 0x2ed62568bb511c6)) (q (w 0x19d433b86530c5d 0x245c1558df50b7a 0x3c925dac0a1176a 0xefc2044e1b8d9a) (w 0x30bc02d81ce877f 0x3bc40fb82dd049a 0x116432b80870b8e 0x103c22e83be9cdf))) (q (q (w 0xe5420443bf9432 0x16144868a270aea 0x32c456891714c6 0x7e43f8812106ee) (w 0xefc1ee805b00b2 0x39bc0c2819d1432 0x194c32b86770c5e 0x2ed42e38459010e)) (q (w 0x30425684df0986 0x56c15043778142 0x222443e88910aeb 0xe6c628462f9106) (w 0x12b446b88a11212 0x146c0ad820c976b 0x3c5c6618dd4841b 0x1eac65385910b1a))))) (q (q (q (q (w 0x266c49a90270eb6 0xf1c495877d0f02 0x14fc256839b0b0a 0x327c2268a1698a3) (w 0x237c28d815b067e 0x2ed429f8c511136 0x170c226c0c30c5e 0x195c6b682e1065a)) (q (w 0x3a74226462f85ba 0xcb432b8d6d0c5e 0x132a317c2e105ba 0x2ed61e3836b86d6) (w 0x12b44418af91122 0x1a4421c8e7298a3 0x17c4b54ca7917a 0xf1c6fb83e901d6))) (q (q (w 0x1da2751c4ad0736 0x24e43ad8ea3161e 0x144426487710eea 0x2cdc6b68651194e) (w 0x1132751c4ad0d56 0x19da754c9dd1b32 0x1134766c5c30d52 0x3a8c7548ed5065a)) (q (w 0x18bc06580db01c2 0xf9429c84a28c5f 0xf1c495892d1bee 0x24e454d84ad1fe6) (w 0x11fc2b5878d0f22 0x244c28d84a382b6 0x228c6b689dd1206 0xb8416e832d0cae)))) (q (q (q (w 0x1d143e2453991b2 0x55c74083631d53 0x406413082830ffa 0xc54556833f0c0a) (w 0x20c463f89131146 0x20bc3558b371ada 0x244c25188a29da3 0x240c28d89dd1b32)) (q (w 0x36c07087671da2 0x2cec0ad88a28947 0xf1c2518ed5065a 0x1d9c76889030a36) (w 0x222c29c80db01c2 0x30c256862f11b2 0x2f9c5128be48947 0x113c00d87628a73))) (q (q (w 0x1ddc57483e915ea 0x1e6c3d0893915e2 0x1dec2c880ed01de 0x12b42c283c71bbe) (w 0x35b4226462f8736 0x5845b7444d93ba 0x128c0be844d0d5a 0x113606080a106ee)) (q (w 0x3b6a3b1c1570ff5 0x1c2461447a1933a 0x164406a879b1486 0x12b42c28ddf0ef6) (w 0x744317839b0186 0x8ec0c280c10186 0x5f41bb89d3155a 0x19dc0f78ea68e13)))))))) (q (q (q (q (q (q (q (w 0x1b524cec8d70d56 0x268c06a80cf079e 0x146c0ad8a63120e 0x220c44d899d0a7e) (w 0x11344e9832d0e12 0xddc25180c3095a 0x34b2226c0c10142 0x235c531889b0d5a)) (q (w 0x241e19b8e3e8e13 0x3a8c38484ad1bbd 0x113406580db05ae 0x6740cc818502fa) (w 0x30405083770946 0x1c265498eda889b 0x12b428d83c71226 0x23646b6890313ba))) (q (q (w 0x27763dc8e80933b 0x3ac0b68b790ffa 0x7bc302811f0246 0x1aac59b86771226) (w 0x2d244814a25878e 0xcb44518a251527 0x28961e384ad13a6 0x2d263558b3718fd)) (q (w 0x228c3fe86a915a5 0x1c240ad81591226 0x240c29f851b1346 0xf1c51282d71692) (w 0x5f422688d9133a 0x28406084ad0946 0x1a2c2cf42d786ee 0x67c51d8132889b)))) (q (q (q (w 0x1cc1c98ac28267 0x67c155813300f6 0x28426182d70b7a 0x379420442d786ee) (w 0x289c52183950f72 0x24242c28cc30c0a 0x1aa435584ad1672 0x128c37189028947)) (q (w 0x48413080cb02aa 0x16c02c81f90fe2 0x28641df83c107ba 0x39bc3558185033a) (w 0x21c32b81330cee 0xddc16b85c708b2 0x30425684df0986 0x170c5c440a18142))) (q (q (w 0xdde4c98dd885af 0x128e6fb8a0d1281 0x1802371c2170c41 0x195c11a843f05ae) (w 0xb7417085a10b3e 0xb5e0cf85bd17fa 0x16842cf80371cb5 0x1c26329865705ba)) (q (w 0xbba4c9c19f0cea 0x30424cec3cf037a 0x3bc6c549a39a6a 0x146c067815b137e) (w 0x38824dfc53f095a 0x1684506c59f075a 0x116462d86531daa 0x16b2512c19f0b8e))))) (q (q (q (q (w 0x1f2a51dc6090376 0x2eb46fb4ac381ea 0x21ea59cc86916ea 0x2f342624b498142) (w 0x231646281f89713 0x13125d6cea906c9 0x2bdc66185110ee6 0x16f443b8ca710e2)) (q (w 0x35b433b8ecd0ca2 0x25dc3558b75095a 0x7dc2e18876979b 0x6140d7805f0c32) (w 0x410459c83e50b1a 0x2bdc2c2877b184a 0x21a443c84ad10e2 0x2f345a44b3996ea))) (q (q (w 0x2ce25e6c0a110f2 0x1df43c089350eb6 0x2f34437853f1262 0x3c5c6304b398142) (w 0x1b544cd875b15ea 0x40cc00e877d0f02 0x2f96256862f1256 0x14fc59c80ed01de)) (q (w 0x21bc06088610186 0x2bdc4348871179a 0x30bc08f4b398142 0x2ccc49883c101d6) (w 0xcfc50b87dd0efe 0x1ab443b88630a7e 0x171c04386771d9a 0x218443c84c31672)))) (q (q (q (w 0x2f344378b490182 0x18cc50b4b338142 0x1ab443b8863067e 0x16f429f86771d9a) (w 0x30443088791666 0x2845e6886f1692 0x30667784c48143 0x3c9a319c01f0995)) (q (w 0x1f844ad4b338a8a 0x138c3c08ad10f56 0x256e1e685450c1e 0x27fc4448b371121) (w 0x67c38486709673 0x36c4664b498b7a 0x1ec0398392979b 0xaac2dc81330496))) (q (q (w 0xeb42d24133833e 0x140c297424b8be2 0x1eac7a482e88557 0x37dc3c287810e6e) (w 0x148c2958fcc8a5f 0xdf42fe896c8be3 0x266c6784be78d26 0x12b46fb877b0efa)) (q (w 0x16423bdc5850736 0x24d43b084cb0592 0x64c51142c99336 0x1fcc1a0902e984b) (w 0x1cac16a8f8b0326 0x294c39e87db0ef2 0x3d43c54cef8996 0x34b6135903099e3)))))) (q (q (q (q (q (w 0x37963bd8f7911c5 0x402c1cd8f811bb1 0x35c6f280eb0c0a 0x27326f2c559112a) (w 0x25024e6c16302ea 0x32c167872312a2 0x3794157833f139a 0x132c7bc8c529bcb)) (q (w 0x35c16787290eee 0x9d47754e3f895a 0xd7c022823d0746 0x29dc1748ca10996) (w 0x287449e87770e7a 0x32c16787230e52 0x38fc44a833f139a 0x12b46f286470cfa))) (q (q (w 0x1bd211ec8cf0142 0xc7c11e46f581f6 0x11741ee423d8142 0x1dc26f2c4050812) (w 0xb1e2658a27058e 0x38fe2a283cd1bad 0x24a435a823d124d 0x2974167423d922e)) (q (w 0x273481180cb01d6 0x16924e6c895055e 0x6862df81a10766 0x38922edc5db0fb9) (w 0xba43978a5d943a 0xabc751c33f1cb7 0x3b47638eb69da3 0x14bc4a8877701de)))) (q (q (q (w 0x256c47187230e52 0x273406b8e250c0a 0x225418f82af067e 0x16f405084ad13d6) (w 0x190c25149cd919e 0x1eac1798da9066e 0x37dc5f78781035e 0x249a251c605095a)) (q (w 0x8f449486b5139a 0x4041d98de4847b 0x273604385bf1132 0x2a025f7c6530b41) (w 0x6bc6144a8181f6 0xdde1bb892a9d6f 0x298a76dcba5071d 0x3bc60508eeb81ae))) (q (q (w 0x28411e8eeb1219 0x2b6c5108e24847b 0x26244954a21855e 0x73a4c4c4ad0736) (w 0x7ec0fb824d849a 0x7ec02f90329df7 0xa442f9819b072a 0x11bc13086249e0f)) (q (w 0xf1c5bc8de69e2f 0x16f433a4f498c0a 0x8f44b289289f03 0x17c79383e89f1b) (w 0x8f611e88ac9f43 0x5540af900116a1 0x226c04381211fcb 0x3ac56f89309ff7))))) (q (q (q (q (w 0x14fc0508adf895a 0x190c3af4fff9f1a 0x1d7e20d83c71256 0x12b4800c6050a7e) (w 0x400c5e588e2a007 0x1adc7c689271ffe 0x3e6211ec929047a 0x1e0456887ab0fc2)) (q (w 0x3e3613e87589797 0x3ffe02f80811006 0x200c56d84811319 0x2d424c6c15502d6) (w 0x2cdc4944b5182b2 0x315e2de8c56a00f 0x314c25680d706d5 0x245c4ba88e3078e))) (q (q (w 0x14321b5c6770b7a 0xdac493500b863e 0x401c494823d0142 0xdac778890c86d7) (w 0x17c60b436b915a 0x5bc72081210196 0x24e429b8f30a00f 0x32c3cd8e031c82)) (q (w 0x2e246f7858d0a22 0x3c925c4c585095a 0x61416947078e0e 0x3cc64ba88d89c07) (w 0x3cc4809c5bd0ced 0x3ac5688df69e63 0xf1c7a590070f5a 0x249c2de891718a6)))) (q (q (q (w 0x238c2568b371c9a 0x406476c890ca033 0x8f4050897511c6 0x3c4a11ec92906d6) (w 0x2821b5c3cf079a 0x35c5da501981ae 0x2ed6492839b095a 0x2ed25c3cb87142d)) (q (w 0x8f4050890b0d5e 0x5ec8194bb591c2 0x14fc1cd84ad1312 0x5ee5da88e101fa) (w 0xabc1cd84ad2015 0x242c35988ab2032 0x31e25dac23d0142 0x47402f80cb163e))) (q (q (w 0x12b40b08adf12de 0x3bac45586b1124a 0x224c5da839b0a7e 0x238411e80a102f6) (w 0x6bc7bd894082f7 0x25446d485b10c86 0x16c630283c71486 0x22ac07e8fff12d5)) (q (w 0x2b7e35789250d66 0x24941e38bcb09c5 0x2ed677588aa963f 0x12b407e8b1f0d62) (w 0x238456f890b0a7e 0x24fc00e83e895bf 0xc7418b87370eb6 0x132c28687790eea))))))) (q (q (q (q (q (q (w 0x106a511c2af1446 0x288c79385430cf6 0x256c29780ef01da 0xcfc25683c70c0a) (w 0x249446580d71797 0x8f435988ab0d5e 0x396a7ffc8e10142 0x3bac4854e5b81d6)) (q (w 0x2b7c4498fff203b 0x40b60bd80a1047a 0x22ac35890011249 0x12b47ff890b205a) (w 0x5ec56f889311c2 0x408a0bdc0a1047a 0x224c157833f1cb6 0x28435988ab1ef2))) (q (q (w 0x3bc44854adf847a 0x6447624e5b95be 0x1c6433e8a3b0e3a 0x144c49a87610f56) (w 0x38fc3be87810a32 0x14fc25689311726 0x38fe3028585055e 0x1ea425b867b18ed)) (q (w 0x1cac81387610efe 0x285c3f187db0fba 0x1614157853f095a 0x18923bfce3f01da) (w 0x32d40fd4c77890a 0x1a6c6208dfd045e 0x11bc4018299016a 0x1e3c2b2856302b2)))) (q (q (q (w 0x146c3b8899b1486 0x284256816115b6 0x14fc043883d047a 0x2b7c72d88ab1216) (w 0x2b7e7688892845f 0x408c26f80eb139a 0x132a4e6c6b31156 0x266c1688fb5004e)) (q (w 0x2ed44854027943a 0x3fb25dac915139a 0x200c14c869b1882 0x15942b1815908de) (w 0x146c4cd878f02c2 0x242c29f8bb515b6 0x8bc48a85bf139a 0x20f411e80a1095a))) (q (q (w 0x9f41b2422f810e 0x12b4510469b82ba 0x5ee117817a939b 0x65a117c6e106bd) (w 0x1b8616782d1063a 0x403a559c5131565 0x20743ed4bb58742 0x30961d18c24903b)) (q (w 0x1a6a458c8b11261 0x32d6242815d1352 0x22ac359853f1215 0x191c1638cee9cb7) (w 0xb1e1598bb50c96 0x103438d85e51a59 0x1cac25b86d50d9a 0x14343bc831d062e))))) (q (q (q (q (w 0x29743dd8bb50996 0x2d3c47042c7858e 0xb4a25bcf79095a 0x242a5a7ca270c96) (w 0x28456f9019096e 0x148c295884a896f 0x33be80b88aa976b 0xa3c80f4fed907a)) (q (w 0x9841b181571006 0xc7c5a7818503e6 0xfa4179805f066e 0x1cac521875b1d6e) (w 0x1de43b887750e8a 0xfc4470839b0996 0x1384075883d095a 0xa3e4858fed01ae))) (q (q (w 0x15ec6b585231095 0xe6c5a7c8e11792 0xa3c44982af2016 0x3fb425b80d702c6) (w 0x8f405084ad1216 0x2cd2147c53702f6 0xa3a75bc1bd079e 0x3de4470428f8a7e)) (q (w 0x242c5e488e09fdb 0x8f425b8cee9fff 0x24aa25bc90b107a 0x3fb2807c7711272) (w 0x152c42549899312 0x11545744fed9ad6 0xe8c49c89510daa 0x389428687230742)))) (q (q (q (w 0xcfc07780ed063e 0x12b44c48893055e 0x242c14788cb0142 0x242c6779019096e) (w 0x1dfa147c83d047a 0xce47e74455867e 0xc9c4b68fea896f 0x26260b09015065e)) (q (w 0xa3c7788fcf9156 0xa3e0bd883d047a 0x3b447f5c0fd1125 0x40d42518924a02b) (w 0x132c26483950a22 0x12b46fb877d1336 0x58c44983f111c2 0x8f4147891502f6))) (q (q (w 0x28480c90151da2 0x126469044a39216 0x2cfa690cd651812 0x1d543dc83e5072e) (w 0x348449285b10c0a 0x2454465857d08de 0xd4423681508afb 0x17bc2478a590c6e)) (q (w 0x16c4492446d8b72 0x1324425877108da 0x15f428885230a56 0x20f425685450a86) (w 0xfc44708537122a 0x3ac44980d702c6 0x58c5a7446d89c2 0x13fc599457d9216)))))) (q (q (q (q (q (w 0x1c1437087290eee 0x402c2be839d0da2 0xabc07780ed2032 0x12b429b84a308da) (w 0x5ec46580a103a2 0x11b6485823d051e 0x14441ca9035163d 0x266c06b8b930996)) (q (w 0x3de447089310efa 0x3fac449890b095a 0x1a444cd8ad88947 0x3c1c271809f0efa) (w 0x2c7c2dc85ef078e 0x20f42568f7911c2 0x13fe13e897a813f 0x224c25180eb013d))) (q (q (w 0x1a0c7fe409f9216 0x17bc6908c090c82 0x3fb2251c83d0b72 0x58c470857d1ffe) (w 0x40645e5457d9216 0x58c46584a3124a 0x11b404f890b0afa 0x5ec050828f122a)) (q (w 0x336c71244a3847a 0x128c370c51101ae 0x12b4236809f055e 0xa3c48a817b0142) (w 0x8f44858cef047a 0x8f47e78ef1107a 0x1a4204fc17b107a 0x5ee2fd83ad1f8a)))) (q (q (q (w 0x3a043fd808116a5 0x235c2d886050f72 0x259433480fd08b2 0x8f435586a91212) (w 0xfc446b428f813e 0x14345768f2702aa 0x3ac07780ed063e 0x22ec25690191da2)) (q (w 0x28415785430a8a 0x25941478889067e 0x11b604f823d0d56 0x235c1e1867b1e4d) (w 0x25441f88ae9138e 0x2bb439181551272 0x406418f8e250a1a 0x319c07580ef01da))) (q (q (w 0xa3c44482af067e 0x12b44b288bb08da 0x8f404f86ab0142 0x2bca236c53f051f) (w 0x230c14744a382ba 0x128a236d01908da 0x128e242827d208a 0x1db2461cef1051d)) (q (w 0x3fea52cc0f501f6 0x3ac46188a92006 0x1aa435680a108da 0xa3e147823d013e) (w 0x1d7a236cecd11bd 0x11ec036475f8c0a 0x1b9420683e907ca 0x297436386d50eae))))) (q (q (q (q (w 0xdbc7938a23184a 0x3b4270847b855e 0x15142a18ed101de 0x406405081d1095a) (w 0x1a9c2d38ad68dcb 0x19ec39b87e10ec2 0x11ec3c2877d15a2 0x3b41e3895b15d2)) (q (w 0x11b437288b101de 0x25d459c82af067e 0x27c05081d1095a 0x3bac80c828f047a) (w 0x16c4188446d8142 0x315c6ba89030736 0x31444454311895a 0x185c18886770b7a))) (q (q (w 0xa3c04f823d07be 0x11b4800846d2032 0x27fc4cb4311895a 0xc46188828f013e) (w 0x11b425686e50ebd 0xb1c798447b8622 0x150c76880ef01da 0xa3c04f84ad0a8a)) (q (w 0x30c050846d2032 0x11ee23d831105c6 0x11ec50b8a5d0fb5 0xcfc05082af08da) (w 0x24d406043118622 0x1dec3be86791336 0x16141cd84ad1bee 0xb2433c80c088db)))) (q (q (q (w 0x25c2060c99b126a 0x1d5c3d38b130c32 0xe6c2c28def0182 0x3ac3ab8e1e8593) (w 0x16141cd846d0182 0xb3a23dc3c7095a 0x2c342b445a79412 0xe6c06045b18c3e)) (q (w 0x11dc38340c18b0a 0x1e9c1f2892b19ba 0x186606087570efa 0x1b961e386d90141) (w 0x25d444d881f1311 0x1b9614786e50e0f 0x2441780e908f5 0x130c0b089890026))) (q (q (w 0x20ac4c4447b858a 0xa3c23d85bd1c9a 0xb244cf447b8142 0x2cdc06b88a90cee) (w 0x744256847b1142 0xa3c3728707078e 0x9440a5447b8142 0x1d43b280bf1882)) (q (w 0x2f8408e837d06fe 0x1dfc07583370242 0x2fe0b088091c7e 0x4746dd807d1b5d) (w 0x58405f80cb0246 0x17042dd885b10aa 0x2fe1b7884d0cee 0xe8c372ca430431))))))))) (q (q (q (q (q (q (q (q (w 0x9041688d230e46 0x1c1e157818d0b0a 0xf843bb85190991 0x12b4167850d0e52) (w 0x62c7d74519855e 0xdec13081db0ec3 0xcdc1a18519062a 0x1c343be8f391522)) (q (w 0x3b407780270e5e 0x1c1c0db82af095a 0x86469a81d48a33 0x6347aa824103ba) (w 0x14623bdc1b7055e 0x2fc0db8aef01ae 0xabc1b784ad0a7e 0x8441d08b88817f))) (q (q (w 0x19f410e83cd13f2 0xb3c6618a3b0cf6 0x1cac52187c70f3e 0x13243bc87710eea) (w 0x2154288858501ae 0x316c7a3885b194e 0xdbc256884d10a6 0x2fc3398651055e)) (q (w 0x85c0c5893e817f 0x3ce40ef81dd0686 0x484397870d00be 0x3b40778161004e) (w 0x6dc15784ad01d6 0x10ac3a542178e0e 0x9c26484cb0002 0x1cbc1e685431336)))) (q (q (q (w 0x3adc1758b3515de 0xdbc2568707042e 0x3ada000c1b7055e 0x35c000421781de) (w 0x401a000c47b017e 0x12b4236839b01d6 0x321c6bd40bf878e 0x146619783271872)) (q (w 0x26447208be117ce 0x19440b7880901d6 0x25f23bfc8531ada 0x2de439180d70b4e) (w 0x16d442d86050efe 0x393432880bf10aa 0xb1426188531ada 0x2fe1e383df055e))) (q (q (w 0x24e45218fbb09c5 0x392434a45a7927a 0xb3c26483150a22 0x1f1e1278a148eff) (w 0x1c8c3b880d70efd 0xf1c76c80bf0b4e 0xabc23d84ad0002 0x14645f18d7a8003)) (q (w 0x132455984ca817f 0x1ca449c87771522 0x138a458c4ad0e46 0xf2459a48c395a2) (w 0x1ddc31941b5836a 0x76c0ee872903aa 0x3ce41a1876105a2 0xdbc013872f0e1a))))) (q (q (q (q (w 0x75638381b7055e 0x22a418a851113e1 0xf1c80082cf0d9e 0x2bbc07681d51162) (w 0xabc10b836f0a7e 0x1c1c45181b7095a 0xb3c09784c88c67 0x1cbc50e899b0d96)) (q (w 0xabc25680ed1cf6 0x18fc2a58cc48d97 0xc54288880b0af6 0x1dc416784c902c6) (w 0x7541e385a70e46 0x35c31988a10d96 0x44238217036e 0x623d84ad055e))) (q (q (w 0x254427280eb1f31 0x2b74319c9391486 0x1b3e0c68dde8d97 0x1322458c4811809) (w 0x22423d0c4ad0f42 0x3e5a4bec88b0b6a 0x269c763869f0cfa 0xe8444885e70c0a)) (q (w 0x63456485c10b1e 0x161429f88451106 0x290c4a8879f186e 0x2b6c36c87710eea) (w 0x1a7e33b847b095a 0x1b6644185bb1115 0x3b6433b869f186e 0x2fa234fc00106de)))) (q (q (q (w 0x19fc65385ff0d1e 0x5bc62d85bb1792 0x222444186d9031a 0x36643288669108a) (w 0x16aa4c8c4ad0cee 0x266c3d5877f0c96 0x1e143be87810e56 0x2f8405f81208eff)) (q (w 0x1dfc6fb80eb1c82 0x5bc726897d0c0a 0x211444488110d9e 0xf7c16284ad0986) (w 0x1a7c61b8991078e 0x2fe000847b01ae 0x21f234fc51b0f41 0x600080bf13fe))) (q (q (w 0x1e8c3cd87150dc9 0xabc2c2818d0b1e 0x1b9649e8264817f 0x17042ff822b13e5) (w 0x21a422186770b76 0x110e16d86950d26 0x1dfe5488ec706d5 0x28cc6538d6b0be1)) (q (w 0x2b443ef877f10de 0x1e9c3d687ab204e 0x21c443b84ad1912 0x16ec2e088431766) (w 0x21a406780d50cee 0x19a4221832d10c2 0x32c6cc86510cae 0x110e000836f08f6)))))) (q (q (q (q (q (w 0xcb46cc8b7f19e9 0x1dc41aa88768f43 0x21a433b84c90b82 0x33d4438884310c2) (w 0x194434a85110cd2 0x3d1c5bf88689323 0x265e6cc84ad1322 0x144428d8ca710dd)) (q (w 0x16b43d3899b0992 0x21c42e085851766 0x21a40db8f470cee 0x265c196884310c2) (w 0x110c6cc86510cd2 0x110e000847b095a 0x2af229cc39b0a71 0x1e0449a875b0f56))) (q (q (w 0x2bdc54885850efa 0x12b4421886f10e2 0x31d24cbc3c707be 0x35b44cb8ff502c2) (w 0xb6c2cb86fa933f 0x400443b459785c2 0x165c50ac86f1413 0x19c4256899f1b92)) (q (w 0x372450445979ada 0x165c196886f132e 0x2d822cbc4ad1ada 0x267e1ef887115ee) (w 0x40046168fa510dd 0x267c2c4895f1447 0x210c4308511036e 0x12b44e986930d2a)))) (q (q (q (w 0x28ce2cb86690ca2 0x21c44cb8fa52081 0x257c5c64a5d895a 0x1624726886f2002) (w 0x16d4511887692bf 0x21840db8a5d12be 0x28cc197832d1086 0x12b42cb86530cd2)) (q (w 0x288e5c0896c8b2f 0x210a519cf9506fa 0x33d44388af716c2 0x5bc5f34a5d87be) (w 0x2dfc5f8880d142a 0x12b434a851114ba 0x48252ecd990ca2 0x5bc0758be10a32))) (q (q (w 0x16d443b8a15185a 0x21840db832b12be 0xcbc1968843101a 0x3664329866914ba) (w 0x110c1ef85970196 0x423d84ad0986 0x1dfc07689308657 0x110e30284ad0a7e)) (q (w 0x110c4508fd5194d 0x409c56887df106a 0x1e9c3d687ab126a 0x1614302887d1922) (w 0x19cc45186510cd2 0x11ec42384ad1e8e 0x400c45445199152 0x35b4450889b12ce))))) (q (q (q (q (w 0x15142a18fa08b2f 0x2bc456884e312d6 0x1eb407580ef01da 0x6dc4508fc11742) (w 0x21f41e390010c0a 0x146444d85970cd2 0x211c43189671152 0x11ec25680010656)) (q (w 0x35c0ea400186de 0xcae10b8aef01da 0x3441a186cd1f61 0x346c10b8f5501b2) (w 0x181425682af0e0e 0x1464365887c8a33 0x12b433a85bb1146 0x211c35488a906de))) (q (q (w 0x258c29f847b0d5a 0x35c34f45198002 0x1a7e3df8f0a8b2f 0x218c28c85971135) (w 0x258c35686a91152 0x20d422145198002 0x24d48138ad10fbe 0x32243d387ad0f56)) (q (w 0x72a221c585095a 0x3a3c3ea82f9181a 0x1e3470982b91ae6 0x110c43e851b0c66) (w 0x226c33a85bb1146 0xdbc25685192002 0x1ab442386a91152 0x44b1853f08f6)))) (q (q (q (w 0x47406581d48a33 0x85c57780eb01da 0x400429f82af1fca 0x3f622cbc4ad036e) (w 0x2964090811d00ea 0x4114579477f9ae6 0x57c3f78c49090a 0x165c431877f02aa)) (q (w 0x21f480086051136 0x211c29f85190cd2 0x1aa435689631152 0x623d84ad0002) (w 0x3fa223dc64b144d 0xe1479345198a46 0x1cac3cf87d28b2f 0x1dfe26487790eea))) (q (q (w 0x1f5616a8a3d0fa5 0x37ba4afc5bb0cdd 0x29664878a158736 0x29760008d991149) (w 0x13942d682e50d4d 0x1a9e3be87a70fb6 0x266c32b8b5905b5 0x21cc5038511065a)) (q (w 0x175c334888d1ca6 0x1ab432884ad0bb2 0x1764256853f0d4e 0x19a444685d70baa) (w 0x13242888f4c940f 0x3e7c35387710a6e 0x12b41578e5301ae 0x1a9e2eb85d50bb2))))))) (q (q (q (q (q (q (w 0x5bc4188b7f1fa1 0x21cc418c32d0d5a 0x223450389050d4e 0x22943568a5d0cd2) (w 0x25b2000c0011066 0x17de349837b0bee 0x21bc43b8c5b10d1 0x281e11681a88d4f)) (q (w 0x1b3a4b3c96710c5 0x5847d54a5d81ae 0x263628d898c9567 0x20f41be8a230701) (w 0x288e43c8161065a 0x354255ec0fd1885 0x20f44b64ad982b2 0x16747e585a095bb))) (q (q (w 0x2bce03a88cc95d3 0xb6c08c81a7057a 0x69c2d04b0d85c2 0x122c3204b138766) (w 0x1a0414a83ad1932 0x34c432c859f0b3a 0x2ea58fc5ef17e2 0x132401382cf025e)) (q (w 0x266c15784ad01ae 0x4be55988928177 0x862559c3c11431 0x24d438887ab106a) (w 0x6342c2872f0e66 0x241c79c4b33855e 0x1f8c4d349079666 0x2d3e33c8aa29673)))) (q (q (q (w 0xdf45f3853f066e 0xabc41e81610afa 0x21740db8907122a 0x288c097891d013e) (w 0xabc195412f8002 0x27c42e84ad036e 0x1b2c449432b923a 0x1acc48584ad0656)) (q (w 0x269a195c6b1124a 0xf82365ca4312a2 0x1e34263856308fa 0x146c365870b0ee2) (w 0x3ac0768b0d0196 0x41c54884e5079e 0x6dc221891502c2 0x247404f885d095a))) (q (q (w 0x32c3b88b2e87c3 0xf844498cdf0c66 0xdbc256832b10f2 0x242c358892511c2) (w 0x40978e5b0d66 0x1c8c49e8e7a825f 0xabc10b82cf03aa 0x2af20eac4ad036e)) (q (w 0x754449832b82c2 0x247404f885d01ae 0x21e441e8c41062a 0xf86000812f065a) (w 0x200c2b180831b81 0x35444cd81590f1e 0xdd4485851b15b6 0xf843598e5b06e6))))) (q (q (q (q (w 0x238443c8c4101ae 0xcb400084ad107a 0x20f45ea412f825e 0x242c29f898c86e7) (w 0x24521bac4ad02de 0x186c32783950b4a 0x1a6403584830a22 0x814112822b193a)) (q (w 0xdcc49285d115ba 0x12b41ba837d0702 0x2172115c1d107be 0x4bc1158373813e) (w 0x45118001123a 0x310c2d388928457 0x3d241f580eb0eaa 0x3274492806b0906))) (q (q (w 0x12b456e837f0512 0xdcc43c8375078e 0xcbc193832d1882 0x20f448e812f0456) (w 0x4004485422b8002 0x8ac35886b3124a 0x4be0978001095a 0x24d42648cad0fa5)) (q (w 0x27a115ca1d1336 0x152c4ac4375923a 0x2c7a1f0c1510296 0x3c643b844438b6e) (w 0x3e4a263c4c90ef2 0x443b444e5893a 0x118a30dc0150016 0x34c414a44638aa2)))) (q (q (q (w 0x241e1d68ac08fa7 0x6000812f1155 0x13243bc872b02f1 0x5e61458b82825f) (w 0x2bca4acca631205 0x3bac000498d80fa 0x2af6357901c9447 0x17045118d7511ad)) (q (w 0x2ccc79c4ac19dda 0x23644418add867e 0x144406b877e95e7 0x1aa434986950bc6) (w 0x26564ca8f388eff 0x222c157833f1c4a 0x170433786510efe 0x42568ac115e6))) (q (q (w 0x1704776477f8d52 0x21944398a1e961b 0x21c458688610002 0x1dfc353c6a710d2) (w 0x1e7c6f9477f8c2e 0xb5433f87270bc6 0x3b5c08c4a1f831a 0x12b406b8a1e961b)) (q (w 0x1cd450e80ba963f 0xcfc10b8f390e5e 0x194458f888b055e 0x30c57985c10cde) (w 0x1aa400084ad1582 0x293205dc77f062a 0x29941b0877f9392 0x2ec3534ac1867e)))))) (q (q (q (q (q (w 0x288c2be40bb8c2e 0x2bce55e80008d4f 0x2c7e0ed83511ba1 0x2ec43c8af30d4d) (w 0x2e34116859e8177 0x17bc328865317e2 0x19bc353c5b50d52 0x2ec3548af38b6a)) (q (w 0x2d665118878965f 0x2d865c682250b3d 0x89c19983051b9d 0x194c32c866117e2) (w 0x127431b825316c2 0x16dc2f7890b09ca 0x41ab8b5911c2 0x15f205dc0bb165e))) (q (q (w 0x12b405d88931442 0x2af459788790002 0x2ee0008b2f10f2 0x1462113ca231085) (w 0x14666b583059792 0x213462d822710a5 0x265a05dc0bb10ba 0x89e2ac80bb1446)) (q (w 0xc0a4cbc3c70611 0x11b406087571f7a 0x1aa425686cf0736 0x35d4481430385c6) (w 0x12b452e43038606 0x389252ec0bb1443 0xf1c2d38abd8e46 0x297444585a7855e)))) (q (q (q (w 0x2ec00084ad0606 0x35d44374303844e 0x1b1c668858c94bb 0x3bc076851f126a) (w 0x63c61490410f4e 0x18bc2c281b70312 0x2bdc52e8861133e 0xc0c439886510e2)) (q (w 0xf7c30b84ad044e 0x265c43742278176 0x1aa457982268607 0x11b42c28618844f) (w 0x215c35484ad078e 0x11b6171839b1092 0x11b42c6cd7510a5 0x21144e6800088db))) (q (q (w 0x58c5e8446d88da 0x1d5c3be83e509c6 0x11b442983c70182 0x210c35484ad0736) (w 0x30457988548183 0x30605d86a9044e 0x30443c901d0001 0x205c3088da8844f)) (q (w 0x6142d183951f7a 0x290c3ad8fb705aa 0x1de43b887750e56 0x192c06b831f0992) (w 0x27c432c85110dc2 0x232c48e84ad17e2 0x288448a85ef0002 0x3e9c40b446d8d5e))))) (q (q (q (q (w 0x290c1e387948c33 0x19fc3b881870316 0x132432582b30562 0x12b428886e10d12) (w 0x17bc00088cb123a 0x11b43578a21122a 0x305c0348c808c5f 0x192c15982b10b5e)) (q (w 0x294c28683c70f4e 0x8541168bab072a 0x18bc6bc86830666 0x232c48e8357095a) (w 0x288448a85ef0002 0x35c23683150d5e 0x30442e822710f2 0x3f453740bb8176))) (q (q (w 0x89e4ff88908183 0x89a236c7bb0c41 0x12b4097422795ba 0x2b744ff88888a1b) (w 0x40c6850d0a36 0x143477589028a1b 0x2286c0d70002 0x178c2364227844e)) (q (w 0xdaa115c6990456 0xacc6618ec70ede 0x391c52189510f3e 0xb5433c87230e4e) (w 0xe841158315143e 0x181451383850746 0x9e40c684ad0b0a 0x634097422b8002)))) (q (q (q (w 0x4bc288822a825f 0x4be00084ad044e 0xc7c0ea8d751115 0x405d812f121e) (w 0x300445e412f8a1a 0x2ef46f941d58d22 0x4be06b812e844f 0x215c4ff84551089)) (q (w 0x216c00088551092 0x24f465082c68457 0x391c4ad87230cf6 0xabc19f82171c4a) (w 0x161418f8d75108a 0x4256822b10a6 0x215442d884910ae 0x4be05d812f01ae))) (q (q (w 0x3f82115c0fd0241 0xfc1af81b10da2 0x1c4439e8ad71942 0x1c9c50e893d1272) (w 0x309419f82d10e46 0xfe0c684ad055e 0x1c8c16882b31f71 0x20c11542c78e16)) (q (w 0x22240aa81570ff6 0x9e418f803f14ce 0x235c48188bb120a 0x405d8a231212) (w 0xfe06b812f0d56 0xfc1b5ceeb10a5 0xfe000812f0d56 0x2097c7191171)))))))) (q (q (q (q (q (q (w 0xf3c5cc43a1863e 0x1cf47b644558372 0x3b4407680ef004e 0x220c236c2af067e) (w 0x237c46b82791aea 0x4256836f1e8e 0x2ec01f8a230b12 0x14347a3884c8a1b)) (q (w 0x1cc450b450d807e 0x35c286462f9e72 0x1f6c2b086c88a1b 0x181450b89e51396) (w 0x10a43da456184f2 0x1a2652a86210cff 0x2222363c38b11ad 0x22ec13c86c708da))) (q (q (w 0x12b4511890910a6 0x35c35585890002 0xfe05d803f0a1a 0x28ec41a8d6703b5) (w 0x2abc650846d9752 0x24e45218265126a 0x1cec39e873f127a 0x161413c84ad06be)) (q (w 0xcfc2b04265836e 0x21dc25689ff10c2 0x1faa286c53f0002 0x128c363c0eb14de) (w 0x27fc5d9886114f2 0x21dc434850d0196 0x2522286c53f0002 0x35ac2f8857b1792)))) (q (q (q (w 0x21a4286886f02c6 0x143601f88430176 0x21bc2f8ca630001 0x32d436346c98d56) (w 0x1b1e29f833f14f2 0x2ecc25180c10fd5 0x1b2406586c710c2 0x14fc43b800110d2)) (q (w 0xfc28686ab10de 0x1cac7d3403f8176 0x143621c88bc8183 0x1a42363c715115d) (w 0x3e9c344450d8a1a 0x1de43ba872b0f7e 0xc1c5b9468984f2 0x1a542fe833306a2))) (q (q (w 0x79c4a043078d22 0x197433c8b73066e 0x253c288831f060e 0x15142a188890d12) (w 0x9e4302875f1796 0x22ec41589051206 0x1b3c1ab8a231212 0xd7a0f3c4ad0002)) (q (w 0x1de434487450d3a 0x3dcc64b430784f2 0x168a199c5d50bae 0x169c448422d845a) (w 0xabc71245a7895a 0x181476386888d3b 0x1b3c3b8895108ae 0x1b26000836f095a))))) (q (q (q (q (w 0x14443af85371c21 0x35d42d386c9129e 0x35c00084ad03ce 0x2f2c6ba884483cf) (w 0xf1c80082c910a6 0x216c4248857095a 0x79e06b800103ce 0x2422164c0651605)) (q (w 0x79c35580011dd6 0x1ed445c822e8b4f 0x3043e2422f8e32 0x30613c8625045e) (w 0xd4410982bf16e5 0x1b26754835e845f 0x8543da88b90c42 0x1fec0af8c23045e))) (q (q (w 0xc7c38c80c10906 0x1a244a780fd0a3e 0x14dc2a285431112 0x2414302875f1796) (w 0x1b3c80188bb1056 0x413c86ab095a 0x115c3058bb68dc3 0x8545c6445788e6)) (q (w 0x205e23c83e48f2b 0x79c2d380d70dc1 0x40f386ab06d6 0x3c2c1b487c283cf) (w 0xdae2568a0886d3 0x16042bf852b1291 0x29522d3c1630d56 0x21842378fc113ce)))) (q (q (q (w 0x2ecc5ba8d750b4e 0x21dc421836b10de 0x401f83df03ce 0x5744e1403f8176) (w 0xdae4d682d483cf 0x169e01f83a110f1 0x2bb2370c9511499 0x21647cb477f8efe)) (q (w 0x290c4a88cc31d8e 0x179c2f283a3058e 0x78c1138a270372 0x2474256818d0b0a) (w 0x21e400082791196 0xfc492860510ba 0xf3434442c78176 0x24e44a884e31d8e))) (q (q (w 0x1d2a457c6050ee2 0x1d2e4ad836b0316 0x55c20080831005 0x29541b383c108de) (w 0x24e43df873d09c6 0x18643918727143a 0x10ac28b874b0682 0x22bc26584c9072a)) (q (w 0x232c48e84ad08aa 0x181400088e104f2 0x144470e80c088ab 0x58c26584c90856) (w 0x14dc2a285430d12 0x181416383a108aa 0x24742568a231216 0x249443c885d1196)))))) (q (q (q (q (w 0x35c00080bb007e 0xb3a163c03f10f2 0x1cf44a88a1d149a 0xb3a1d0c35f0e76) (w 0x1156157833f135a 0x61c3a087b51fcd 0xdae13c836b06be 0x22e40c384151f4d)) (q (w 0x1c6406083e306d6 0x150c18384cb072e 0x115c2d386050ebe 0x232c48e84ad0d9e) (w 0xb1c000827910f2 0x2ec01f892510ba 0x30603888cc8177 0x2ea0dac0ef0369))) (q (q (w 0xb1e01f887901ae 0x3aaa183c0331965 0x3f4540436b8572 0x92e2db824a882b) (w 0x13922d3c16d10fd 0xe2455244e58d5e 0x1a2610d8ce48c33 0x1ba1d3c385074d)) (q (w 0x34093406f86de 0x1b3e4bb8a24824f 0x842006c00d1fe1 0x3bc4ce42118ba6) (w 0xc362da830c8e97 0x86243fcff51511 0x10644034219831a 0x1dbe3b78ec4900f)))) (q (q (w 0x1a5411a89d10bfd 0x19dc2ca8dff0776 0x1a4432a84d5087e 0x1aac33986510a52) (w 0x1656196900c846b 0x3a72006c4190019 0x74c6e545ff8b82 0x155c6ef8c170ee2)) (q (w 0x167c54b873e915f 0x3724329830c92ef 0x1e7c73d846c861b 0x1c5449c8a430dca) (w 0x1de43b887750e6e 0x11b62c281b7095a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139094060081216),(1,3173137230899041058820),(5,119860593524869),(6,122059683528839),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(19,567607605098280528745254893184366885879814),(24,71335072983970160288530573),(31,9335173996571569872981),(33,1643850149081956356),(35,319785261900906500),(42,113263121064079),(55,2656412220204165152772),(60,7859249834636969386117),(72,1216014784571498502),(79,1116985623434682453),(80,761166616981053492),(82,196820836687942),(93,9334863241594775707668),(95,3984951613723754438660),(96,1116972981668618372),(97,1491011),(99,1873523836016951304),(100,118209647952019),(131,188573828235302),(133,122060220588179),(137,999917328266616967),(147,8302021209458690121872),(151,262470492037476332793661743148),(152,11806208975237974073365),(153,1139543212245295273),(157,9335083936124767641762),(162,117112082899092),(166,67103426629303556386209934),(178,7121298999747663904913),(184,9335065917328345809041),(185,28317776298909169624835092882556359134184931999748),(186,92919471177861),(187,9445818463007429492910),(188,8892267488468502978696),(189,77380587552798586611278025),(202,10773132750418941878276),(203,10773348923201055662084),(208,1062975419631083653),(212,810742502202318980),(213,1026915284316102788),(214,1026919682631049348),(218,26297162171439285639913479),(223,262460819745340580137078677510),(228,11363649245956354228265),(229,95668787273862),(230,100066833784966),(231,100067236438150),(234,633901773896658352168423358624),(241,4058738588918745473062),(242,1008923427472842921),(243,29319919473864323226796049),(245,1080973868241920017),(255,1769972931565568044),(259,117110606307506),(262,34155881083312062117519425),(264,279807395833728110513388732462),(265,102266259734690),(267,391858251249369095),(268,886454532365473789395949920260),(270,1603336999258267693),(275,4169459615997775708196),(277,12282232968),(278,8707894651363545030829),(279,1121496924207546530),(282,139104932864213),(286,1135000021944164437),(288,1337624618357661737),(289,196819158556719),(292,117108055801989),(293,1085493418036633764),(294,100067437764742),(300,77380144848943670346776751),(306,153825244167947132848524596785877063491625),(311,9335137994714801275044),(313,1248986025796747394734326425294449235749904430),(319,277330607695589446404865884176),(327,1157518020081016917),(330,1085473625552068770),(336,508960090045882400),(340,1080969475564830864),(341,1008928926910283980),(355,1139509673046237269),(356,99136086609449551411879943),(363,76171514145718367237251220),(375,26297162157932335384018966),(377,104465886920854),(381,1589797059492626440),(385,554651542471795288803748773929),(386,5192923324204937773005101417627688),(387,13221855373),(388,3579060201954503745577),(389,135803981824147),(390,9335174030110769184968),(391,9298167939327208341652),(392,761166616981053505),(405,140750441865391),(409,508965587604021296),(410,76169411023214990914322596),(421,869299743725289634),(424,105015642783906),(426,1860048775289430057),(436,279807697917595554630884401200),(437,125906363785349),(439,67),(440,1477228511902638148),(441,1116950987543322664),(442,136350783955029),(443,4058738611461351424073),(449,96716463925156081215733777),(453,136904567234743),(454,887298196832829572),(455,896305396087570564),(456,950348591616016516),(457,124804368744580),(464,28412155116929533650272276),(466,25390246441303524251942918),(467,30225949719762040749342724),(468,11953940565911115702276),(476,954875284611965060),(477,1026932878649892996),(478,1026937826452086931),(479,70126110207823037634510980),(488,12027664488512367419398),(492,122060220784775),(493,113263121064070),(494,117661570228358),(496,68009087940328049544970382),(504,110512261300374),(518,15053020595190753755202),(520,923326993851793540),(522,10134519862),(523,932334193106534532),(525,549501283255115849),(526,986377388634980484),(527,1441255788969967664),(528,119860593524899),(531,1585320401457225760),(535,15053034108739421585474),(537,126034501605920164077404172),(545,633901773564567404400195633314),(546,66800826099900788803485832),(547,130303671771268),(550,77682819007702244307476644),(551,1477232909882040388),(552,196819158704207),(554,2398346975800010866708),(555,508954591950872624),(556,136905708085417),(557,129661352860747545828704270),(561,9445746389467654258838),(562,15100723348),(566,56660635495091068636844880730484244521),(573,30528513261094473547677716),(579,2271892346101135253292025345753104),(593,4169459609949992132625),(603,14905446628856175190060),(611,272374617072950614888013807636),(626,9335137994716411928752),(629,7933050320630171631750),(632,122060220711062),(635,1013428127551529110),(638,262470492037476332793527459884),(639,34155622684767196247490577),(640,126941712488478997090025498),(645,1108003719927685270),(646,77380587633869427754893521),(652,633901772974235565242793066536),(663,33248670142206433546395670),(664,138553499295956),(666,136905372541121),(668,5192923313020897940780125247914057),(683,12544240880419607224340),(686,1441240395807178800),(688,2292152473993153198446593788157972),(695,9335178524913900683425),(696,1157548814258847880),(698,508960090045882433),(702,1153060609471545416),(707,1868003),(710,9335173998220837388328),(714,9335065917328211648672),(715,262470492295739760873408970758),(717,116010624778388),(723,1013431976714641553),(724,10920972430230577029128),(728,34156213174251582665654304),(729,1441205211435089980),(749,1724939136999809097),(750,87970997739655),(751,117108726890629),(752,810742502202318997),(756,1639371844329701420),(757,1639371844329504817),(758,1639370194458083372),(760,1139464037877850132),(761,1085493417432424617),(763,633901773896662836524113854626),(767,1139547611433148617),(768,1135039063399170220),(778,16040706222),(780,32039670540121858879045636),(781,981897982156275784),(785,10067443745),(791,4169387533111883374633),(793,15237834825744614350930),(799,1153045214430617760),(807,30528771538038851413549064),(831,32946918338681888840368172),(834,636377653827592101486417821844),(836,4132561606655657517102),(845,11806425167262682431505),(846,1387155418836820021),(847,15680241429890661425200),(851,76473745681695617137934504),(867,1950133958419488806),(868,1661864000788856880),(869,227056735207462),(870,1787965337157812228),(871,9187509996730573037737),(872,1823994134176776196),(873,3318039),(874,1842008532686258180),(875,48664761806122536823029828),(876,9187527987482803634230),(877,1445681871416770596),(878,3468379739160842674198),(879,14899929286),(880,227055459876915),(881,13577312605488510509093),(883,3318025),(884,3350793),(885,3318031),(886,3481873),(887,3514641),(888,3547409),(889,1751958533056086060),(890,16912670852),(891,3186967),(892,1860038328989589542),(893,1153060608666992819),(894,3514653),(895,3547421),(897,3252517),(899,3726625139097782788116),(900,74659729681894429093699748),(903,103366375415941),(904,3481897),(906,3547433),(907,14499618272979467206722),(908,14942340130748496445506),(909,1783483730447679532),(910,1819512527466643500),(911,1842030525603495980),(912,136349576478852),(914,2531625),(917,3547445),(918,1400645875143065608),(920,3137847),(923,3547447),(924,212949263467218831024366600196),(930,3547457),(931,3252551),(932,8412674664949647474820),(933,391858251719172103),(936,9113506819064171118728),(940,4169356013961335676936),(941,3481929),(942,881501563282706316697627066372),(943,508958440778514505),(944,51509734935509093791522631834990166022),(945,1008885487811174433),(946,756685010740740136),(947,1026900988382969956),(948,900800198816596040),(949,954843394345042004),(950,864771401797632064),(951,59152937974807478921969944492704645156),(953,2941269),(955,3514709),(957,2150185503637706845378692901814276),(959,794785917376331066018887893012),(961,557140422303465144792414044302),(963,138548264091780),(965,1080944183911415920),(970,71335183677961894102368301),(971,963850593599782998),(974,15385071001765033975876),(975,3481957),(976,9445872513347166314664),(978,2941225),(980,3449191),(981,3481959),(985,16644235396),(986,32946918338680239438708780),(991,3481969),(992,819735405523927094),(995,77380587498734498214191266),(996,1008886589873487968),(997,810728206269186100),(998,9445872508950864896200),(999,14429905059),(1000,968389380887953576),(1001,633901773564567400001813487778),(1002,59156893428488453847937601113900220436),(1003,1724940787072729168),(1004,15385039458423552778281),(1010,1720437186371412047),(1011,76472860084835697019748486),(1016,8412620620654405927060),(1017,51177427936563469212387987540404125700),(1023,29319919527907518755242016),(1027,9150584973488815341717),(1029,9445872500153832145056),(1031,1153054010859307153),(1033,1139534415213011092),(1034,465520165232136353016965644356),(1035,12101573061447455916100),(1037,8412530547011919970441),(1038,1724932539460239410),(1040,9445818464107210014769),(1042,1153027619291398205),(1044,945892588104166460805685567520),(1046,197370525392990),(1048,9335174021312259989666),(1050,13134536697925339521029),(1051,125359158239381),(1053,1121518367436087446),(1055,99515802632276),(1061,136354073264332),(1068,210014103412795),(1075,1085493419378811013),(1082,1657386791655301168),(1087,1107986125795016852),(1088,887309742778802308),(1095,11806425149670295044137),(1100,136351724003460),(1107,12986944723789992796192),(1111,2048738797228353630626723425230868),(1112,12101501001654058950673),(1114,76171218997795045942567060),(1116,1819512527936544812),(1118,77380587633869427754893516),(1119,9224227824150620029075),(1120,77380587588826834210037908),(1121,1932095923027591238),(1122,70126110063686956488917124),(1124,1153060607123661005),(1126,136349240836228),(1128,959359089606967336),(1134,14094924823110485590078),(1142,30527775260717240165933088),(1149,1720571877820776510),(1155,9335097462319832735945),(1160,196823789453382),(1165,13208692997978602389567),(1167,58488303714312155546491362517404975136),(1169,196820836663334),(1173,1540282755446358089),(1174,1540284404713799759),(1175,1107989974220185750),(1176,1540282755446382614),(1177,210013029818430),(1178,3416421),(1179,3023205),(1180,3383639),(1181,15237433991081509568534),(1182,3383607),(1183,3456759802112509794809503356636015011421011972),(1184,210014909112382),(1185,8892344063958369771656),(1186,1396183508611162134),(1187,12654903331561725681686),(1188,1013432525396541492),(1189,981901280825409620),(1190,9445872506202152935572),(1191,1531274456680013844),(1192,3383679),(1193,116558367064148),(1194,959382182840926341),(1195,68916630976875698041798824),(1196,68917036309786682035019796),(1197,47834259382334),(1198,176478999003198),(1199,1153058410315161801),(1200,1067469667436363860),(1201,1157564209166024768),(1202,141303955062848),(1203,9335174030108284944436),(1204,1153060609405583580),(1205,15100723336),(1206,106115691282594),(1207,12953239688),(1208,196819964174406),(1209,120960574963893),(1210,140754200109225),(1211,794828840404892098370480709670),(1212,810700714317086760),(1213,34155622684767196247621664),(1214,9187527987483609169974),(1215,136350247157824),(1216,9445746397715132317841),(1217,29319919505397767626555414),(1218,4501501003276764282912),(1219,4501514514075646296096),(1220,1153060605781156002),(1221,4501428928088392564768),(1222,136352931922057),(1223,1855536379099480096),(1224,2854839792544475440376689006871573689245532180),(1225,75264192591701743681052841),(1226,1391646373409366057),(1227,3579060203603771187241),(1228,13134536690778379984932),(1229,3416405),(1232,8707894651363880632489),(1233,170981440921638),(1234,3514721),(1235,1720571877820973094),(1236,1445708813008764960),(1237,1139547611097506012),(1238,1391648023146627120),(1239,15827743316089871400992),(1240,968378385771675798),(1241,2941237),(1242,9113718516834765176980),(1243,25692699239112873404039188),(1244,135255031472338),(1245,14094852763866106617878),(1246,9445818439365111021737),(1247,2150185511194673953719777780752405),(1248,1013427028241260745),(1250,122060220735623),(1251,1720442134173589559),(1252,3137857),(1253,4058707070319363227680),(1255,19647332212727234408218646),(1256,140754200436937),(1257,135802303979668),(1258,869296994543542434),(1259,990909029768831124),(1260,33249039131138801390854206),(1261,3579060210201981886484),(1262,15200626083972602404881),(1263,9445818456959310438560),(1264,210014103650355),(1265,900801844728102964),(1266,4169459608299785142320),(1267,3023207),(1268,3615953696699328020502),(1269,16712007863),(1270,136902688039081),(1271,136349441753140),(1273,140750441906352),(1274,138548465008692),(1275,1080945831702069300),(1276,262470492037476332793191841836),(1277,17181909207),(1278,9076622340864785694855),(1279,17181909175),(1280,117110606307475),(1281,7933005284632488460420),(1282,1107986125593690175),(1283,851279296895164548),(1285,120960709206164),(1286,5111761501465225093724939937620132),(1287,104465886945415),(1288,106115154387079),(1289,59152694578462176571797440854736879652),(1290,32644723813297375276507156),(1291,210014304976958),(1292,70126110207819738898301060),(1293,105015844151461),(1294,3416373),(1297,1139464037877850165),(1299,30528992889958886600376340),(1300,1108003719927636103),(1301,1117016417277452433),(1302,4169387534761620537376),(1303,19647258416744840498020384),(1304,29319845709414273399390228),(1305,633901772974109457307273543840),(1306,963858837386477632),(1307,1108003719122149526),(1308,9335178533710866424028),(1310,1153060607592603709),(1311,1031448024156020871),(1312,123709488152726),(1313,3383655),(1314,196269402800166),(1315,210013231210558),(1316,77380587593335931865440464),(1317,116010759012502),(1318,210013029646387),(1319,7010483406423381401742),(1320,9445872500154973159629),(1321,15384967400829514850324),(1322,13577312605486631624745),(1323,8560158544446727987336),(1324,564533302859307631613791772692),(1325,14094852755069543628822),(1327,10134519894),(1328,968374537145335958),(1329,436896998315532308),(1330,2398346975799809458208),(1331,279804976653788186213557207060),(1332,1441205211435073591),(1333,2398346975800010735636),(1334,9482747967847440818229),(1335,110510986133649),(1336,12986944728738600452113),(1337,110511657238673),(1338,77682819070750989487849650),(1339,1396151622304153638),(1340,3579060210200840953878),(1341,1855518784765788192),(1342,2398346975800010784800),(1343,292764215905927200),(1345,959377233696587923),(1346,9126993941),(1347,160950945671128946658892840968),(1348,9076622342513583374484),(1349,1008928926440472731),(1350,8560320698775009566884),(1351,3578961114515559039014),(1352,1540284404713799750),(1353,564568361449772499232023429185),(1354,1387154318989631508),(1356,1010265461698437987236542169120),(1357,3449161),(1358,29319845686892427106353184),(1359,29319845686892427106058248),(1360,29319919473868721944264712),(1361,4501428926438655279142),(1363,1535783004109611046),(1364,76171182117838041390874820),(1365,76171182140357687318487176),(1366,1139514621721690274),(1367,3449129),(1368,1661854653530554376),(1369,70126110207819734737518663),(1370,1387141674270367780),(1371,9445818439364506919072),(1372,100617461989524),(1373,15237433991082717667369),(1374,1855529780083335218),(1375,1589804757013643302),(1376,3468280652822214918176),(1377,810730955048255540),(1378,13209264933137824538662),(1379,1396149973036736550),(1380,1603336997244936233),(1381,4501442454832206561312),(1382,1157563658807279681),(1383,119989097627488584571437060),(1384,3514711),(1385,1153027619626958993),(1386,10920927384338698674214),(1387,1396151622304178214),(1388,29319919527918515347685393),(1389,1531277205324841013),(1390,3726625144595475243049),(1391,9150404762425725722646),(1392,13134568224770857803817),(1393,29319919527907518889558048),(1394,1531274456545656883),(1395,8412616123095850721344),(1396,626467786025566774630070681732),(1397,19647332235247982129479712),(1398,19647332235247982129446932),(1399,28412966863738020437475350),(1400,3514697),(1402,12544240884268099321929),(1404,8412616117598292582454),(1405,1531305793096949828),(1406,103366375415972),(1407,12986944727637813633041),(1408,1950092727203282982),(1409,12101573072442572193800),(1410,1031427681043259565),(1411,29319845686892426971840520),(1412,1121514518138241171),(1413,462801633210464800051949072153440669573126),(1414,89466414285207456702578724),(1415,15100878983),(1416,279804977834523939713378205728),(1417,8560320698774204096645),(1418,3579051200253008281620),(1419,279803768724205352552310767636),(1420,89464680070542517336350758),(1421,3726548577903312142344),(1422,99517749108884),(1423,732915817959602118987337768996),(1424,900799097895395409),(1425,1878051627853185044),(1426,1878109352683544596),(1427,9335097462319832473764),(1428,34155880939179279103819796),(1429,1585320400987529281),(1430,12544222866021097775172),(1432,1531305793432494162),(1433,11474329724142641127465),(1434,26297162157928486757777430),(1435,136905372737705),(1436,1945751859189497894),(1437,3579082729299630407712),(1438,1396146124611698710),(1439,7464206541841843005539712053641282),(1440,10920927384338228887560),(1441,1031445275242299525),(1442,963862685744357416),(1443,29319845686888028522807328),(1444,77380439965325850861543593),(1445,4868332964281059952614886513688712),(1446,9187528003976283455560),(1447,9260688897455719596070),(1448,3579060210201847570449),(1449,10067517576),(1450,13490110609),(1451,1396198901304148006),(1453,1108007568553975958),(1454,927845989125062799),(1455,110512261300372),(1457,96718234826099057001496593),(1458,11806208974137992675345),(1459,1013430876867526816),(1460,120960573808661),(1461,8302025743298712887456),(1462,118211795779732),(1463,77380587377131808972079252),(1464,1441240395807178812),(1465,136901949841586),(1466,900818887359651892),(1467,196819964026950),(1469,12617949347),(1470,5192923331458787924176897119510676),(1471,9445872513349582291125),(1472,1153060604975915181),(1474,210014909112414),(1475,197369921257534),(1477,1108009218089869510),(1478,71335183677961894102401192),(1479,9150584977888808198276),(1480,2810153),(1481,3468402264857574031380),(1482,1135030812498083972),(1483,1139528917520589001),(1485,9445854490153905987752),(1486,196820165247014),(1487,9445818456959310102673),(1489,48662843331225323368497174),(1490,1107994922022486151),(1491,4095582550115855319084),(1492,1612476688925908999),(1493,77380587570812985120686244),(1494,1661864000788758560),(1495,65894390187793823386845316),(1496,4169459615997574381606),(1497,131953475838004),(1498,1139547060267884750),(1500,11208491143),(1501,99517749002373),(1503,4058720597062372016160),(1504,202317723697200),(1505,18135842874297623232413704),(1506,196820836663366),(1507,9445746396615486808224),(1508,9445872500153832251552),(1510,1116992223390515332),(1511,1153060609605869629),(1513,626468994951359375908892221589),(1514,9445818439364976591008),(1515,9445818456959444705440),(1516,1153045214095081632),(1517,118209782243382),(1518,9445818456958974943392),(1519,1107986125592780823),(1520,10738647173),(1521,1153027620096721041),(1522,1182076985717155296462739690624171767935156230),(1523,633901773896608793328585293984),(1525,9335137974922383736992),(1526,13209264911147591983142),(1527,1112516666678870180),(1528,9445872513900143747260),(1529,131955623321684),(1530,1080981571735781447),(1531,8117526758669507674244),(1532,117112082825397),(1533,124807187701924),(1534,124806717800596),(1535,118211795779765),(1537,1013430327111630998),(1539,26297162171443134266130454),(1540,9335178533710396661980),(1541,1031423832416747653),(1542,1107986125795221654),(1543,76473819180408546650243222),(1544,196819964174374),(1545,34155622684767196247564320),(1546,138553499295951),(1547,25692699261640218597556232),(1548,100616455241791),(1549,100615380787239),(1550,959366238378991749),(1551,1080943079768596521),(1552,1157548814124613768),(1553,999899734335553686),(1555,855784546394038422),(1556,1612344197774909478),(1557,1139540462862303355),(1558,4169356018910815895574),(1559,70126110207819738898407560),(1560,1135039057156775977),(1561,8855391997672062066729),(1562,6494006103054195196039),(1563,139104932602039),(1564,9445746381770133438626),(1565,1121500773102297223),(1566,495449841389256742),(1567,1139534415078768788),(1568,1139516821281816738),(1570,959382179284066437),(1571,135803981529221),(1573,8855301925678172479529),(1574,12282232980),(1575,77380587633865579531305157),(1577,1135032463845400645),(1578,1121500773102297238),(1580,16712007895),(1581,136905372737737),(1582,824258248953725061),(1583,9445818456959444811983),(1584,123314344747336099095494722),(1585,5192923331761425261497770068058322),(1586,824251100920053800),(1587,3468379745758382317590),(1588,824257697989820468),(1589,77380587377132908953485472),(1590,990909030103941189),(1591,126037453485803870320500809),(1592,103366241173637),(1593,1026924081684324520),(1595,13577312605487772336145),(1596,12101573072442572177416),(1597,11806353092076256960529),(1598,1080994217999302821),(1599,77380587620358628872519861),(1600,262463237744544753136515039236),(1601,77380587534779238151790760),(1602,1157561459784024129),(1603,869296994543485073),(1604,1612350795784052777),(1605,123314603042287727034376258),(1606,13577312605488041033805),(1607,1130538760830238870),(1608,1612349146516611113),(1609,1080994217999302833),(1610,11806425149670160670752),(1611,202317723689008),(1613,968371786755506323),(1615,436899197338763296),(1616,1396163717401862163),(1617,1107991623487602838),(1618,1117010918041362486),(1619,77380587633869427754934492),(1620,193520556793888),(1621,15976758422209103929397),(1623,29319919527918514005606420),(1624,106115624304816),(1626,4169401061503622692881),(1627,1612342547366469673),(1628,7674777890300112208007),(1629,1139527817807634633),(1630,990909030104211589),(1631,136354408882380),(1632,9335169512216416821431),(1633,196820165500998),(1634,981897982156210240),(1635,1396183508611162150),(1636,11437229051169969717255),(1637,118211393142934),(1638,136353871487108),(1639,210014908588079),(1641,33853944744784538091667500),(1642,33853944744784538091667505),(1643,15976740392965643886630),(1644,11437229051170506792998),(1648,195720318328900),(1649,1139516820879220900),(1651,25636462686),(1652,210013029621815),(1653,107606942186589563183054925),(1654,196819359555591),(1656,1080946932690485360),(1657,108312969494662),(1658,77380587620352029118341288),(1659,1333088032240345093),(1660,1026940575633997924),(1661,30527590802285351592599560),(1662,122060220710935),(1663,9076766462650871070886),(1664,118207567093831),(1665,195720251220036),(1666,210014103388219),(1667,19647332235249081641074710),(1668,1080983771162443888),(1669,12064648055249806393410),(1670,14905446628855839596585),(1671,981902380337037398),(1672,1445681871416770568),(1673,19647332181198188725927944),(1674,136353669718109),(1675,136905372475561),(1676,1139540462862303419),(1677,4058738611459673481257),(1678,1117010918779699332),(1679,138553096519884),(1681,30528992813381748808515604),(1682,13134536697922923634724),(1683,13208868674100882423846),(1684,1117025213370474697),(1685,8412674679794329354372),(1686,1657386792527601711),(1687,1049450876786745509),(1688,9445872508951535780027),(1689,7010555477762455486575),(1690,2941239),(1691,1616826354777866278),(1692,14942340134597927993410),(1693,14610298741271156064322),(1694,423372453793161254),(1695,1878047779361161236),(1696,170981440864318),(1697,229255355867204),(1698,119989023840511190087385094),(1699,2398346975800010866710),(1700,13614134027244725207072),(1701,1108003719927685321),(1702,1589821251701473300),(1703,2398324453952777879560),(1704,29319919527918515347783700),(1705,1391665617480417312),(1706,1616826354777767958),(1707,108210667226615785902694432),(1708,1067478469435760772),(1709,12027664488512367419431),(1710,1396151622304153647),(1711,1396146124410241031),(1712,1117016417613070540),(1713,136903627710633),(1716,9445746397715132653728),(1717,1153045213558153376),(1718,139104933036257),(1719,122609909424262),(1720,905315894816047144),(1721,110513066606725),(1722,139104932864183),(1723,1139534415078654100),(1724,9445872513900143747292),(1725,524947029589566521212081873028),(1726,64080447947945132722143376),(1727,5192923331761425261500518847054021),(1728,4169387546857590825022),(1729,1616828004045307942),(1730,113263121064073),(1731,77380144830940816776732848),(1732,29319919505397767827881992),(1733,29319919527919614859411478),(1734,1107986125593673863),(1735,1121518367436087431),(1736,15089819494550180372486),(1737,29319919527919614859747360),(1738,1108007568553951415),(1739,99516540919941),(1740,139104933036225),(1741,139104933036273),(1742,118209782030471),(1743,13577312604388260708369),(1744,7785431311700773118084),(1745,136905708314825),(1746,74356870952117275618099334),(1747,9076766473647127969926),(1748,1612349146315546697),(1749,10738532487),(1750,1187975),(1752,6678478041342865866792),(1753,34156213124709237045723168),(1754,118208238592135),(1755,66796730625444760787353622),(1756,1049447026616762533),(1757,10738630791),(1758,8412530547011919970436),(1759,9335178527112722612397),(1761,136901480038575),(1762,1153058410315260133),(1763,1108003720128938134),(1764,1139547611433148645),(1766,1540282755446284310),(1768,104465886789671),(1769,93702007797182400056147986),(1770,33853944744784538091667493),(1771,4058725100662469214230),(1772,1612349146516873289),(1773,120960709206212),(1774,116560313360519),(1775,3726625153942531899412),(1776,67103426624814250410000526),(1777,1031445275242807497),(1778,8560253131035562279046),(1779,1855527031841275912),(1780,9445872506202488479932),(1781,8191210153272293900423),(1782,197370525368382),(1784,12544240884268099248148),(1785,195720318328868),(1786,138549807693961),(1787,1540278906820042774),(1788,1387141674270367764),(1789,1396151622304178198),(1790,869298093988085922),(1791,120960574963845),(1792,170980635361318),(1793,11363937476332505939988),(1794,135254830145746),(1795,9445818456959444811977),(1796,1013429776953188487),(1797,887312492832915590),(1798,12752183462),(1799,1387190602873348146),(1800,140752589668572),(1802,1616822506151526422),(1803,1441205211435032629),(1804,1013431976714698897),(1805,2150175607069896720337864199553028),(1806,1013431976714305617),(1808,1135039063399170237),(1809,139104932995273),(1810,1387155418836803634),(1811,12953239700),(1812,99517749108869),(1813,70126147164355531113824388),(1814,12953223304),(1815,110512261218452),(1816,123709488177287),(1817,7933032307332180639879),(1818,1031441426750709908),(1819,2924853),(1820,135803981824148),(1821,122060220711095),(1822,1950094376806252576),(1824,123708011364500),(1825,30528587007531224846901270),(1826,11806208975237504303121),(1829,92918800089233),(1830,136904768757953),(1831,125908377215123),(1832,1153027619291398207),(1833,15385134050509878386741),(1834,1108007568553951367),(1835,139104932995287),(1836,1080994217999245484),(1837,9482766000938252165184),(1838,108312633966725),(1839,3726665689087957319702),(1840,9335137996365948010660),(1841,9076766473645383286951),(1842,34156213174253781957345348),(1843,140754200436965),(1844,77380587588826834210037941),(1845,1031445275242733716),(1846,1031445275242733749),(1847,616563056158162221608379687076),(1848,17614319690372888063741565640026431525),(1849,140752589652176),(1850,9076798003793328914582),(1851,936859236700815493),(1852,2398355981899552522260),(1853,1396163716931960851),(1854,29318849481640505531318292),(1855,120960709206197),(1856,13577312605486161862673),(1857,135254628819094),(1858,29319661241959791200616470),(1859,1108007568822427798),(1860,1107986124788383891),(1861,70126147096801536703266948),(1862,110511657238663),(1863,110513200824455),(1864,9335137994716412084412),(1865,118209648001171),(1866,7932955736241568268438),(1867,122060220457095),(1868,136349106315297),(1869,1139534415078768836),(1870,1139547611433148648),(1871,117110136520868),(1872,13221675141),(1873,3136239256746529800214),(1874,122060220833975),(1875,15100706952),(1878,1108003719927611575),(1879,13134536697925339783204),(1880,123155436830816),(1881,1108003718115508390),(1882,959376683940782227),(1884,1603411766250586148),(1885,968374535937245319),(1886,139104932864215),(1887,29319661228448992318504982),(1888,122060220211335),(1889,1139534415213011125),(1891,210014103625815),(1892,210021687181425),(1893,1121523864859746468),(1894,139104932995241),(1895,1031430430090764457),(1897,761196308023378055),(1898,135802303979684),(1899,1333140808999944228),(1901,74356280534697629862477956),(1902,1013429776952729733),(1903,17181909203),(1904,1130524467044843668),(1905,77380587633869427217891501),(1906,1139547611097530583),(1907,1157562007659872340),(1908,1139547611097129129),(1911,8412679160296561352741),(1913,792726454291169425),(1914,792726454156722215),(1915,1135017066924613713),(1916,72846488539933675269521582),(1917,8560108998253152895110),(1918,89467521238471766490513416),(1919,8892402627796626940069),(1920,508962289538809894),(1921,999917327058518166),(1922,1319590975911280644),(1924,34156213124710336087703600),(1925,13577312605487772540976),(1926,136904567087273),(1927,1720435537305329726),(1928,1008926177124515936),(1929,262470492037476332790507159556),(1930,1000352269719158943043713048608),(1931,1657439573716639854),(1933,11363649242107862130708),(1934,8154384229017440518280),(1935,1153045214430625985),(1936,118211661512887),(1937,8191322755910046236806),(1938,119687567288493311217205314),(1940,954875284611965088),(1941,139104932995255),(1942,120960574890117),(1943,8117526774614708363397),(1945,123615875086332472095555588),(1946,117110606307488),(1947,10738622600),(1948,1396149973036736553),(1949,1657386791789469744),(1950,2150158273491163044391432973639684),(1951,196825936961637),(1952,19647332235249081842434080),(1953,136904567349449),(1954,113263121064103),(1955,140754200338633),(1957,1612350795784314953),(1959,118210252169382),(1960,74357129229042957759561878),(1961,3726656681889508171817),(1962,454893802491346985),(1963,12617996332616565317651),(1964,13577884562641187070032),(1965,12148015251),(1966,10920981434130827100168),(1967,117108727005331),(1968,118209782218888),(1969,7342691439533838475398),(1970,13490380945),(1971,1396161518579933222),(1972,93694149344588813329276937),(1973,15238406772449782194214),(1974,1441187619047645232),(1975,1139534415213011140),(1976,1139534415213011077),(1978,3394592769463409877042),(1979,1720442135247331383),(1981,12282282047),(1982,117661570228375),(1983,10773132750418941878293),(1984,136905708314793),(1985,15089914069593136472110),(1986,1860038328989589566),(1987,1445707163271503934),(1988,11363649248705133223956),(1989,11363649248705133256724),(1990,4169356013962476527624),(1991,1135017616814973060),(1992,9298064336190518141060),(1996,14094924861596077269086),(1997,9076667379610442629270),(1998,32039965697034236815646726),(2001,1139534413736353968),(2003,11363487112520941248532),(2004,243207025469734916),(2006,1720437186371239983),(2009,49183585957740771079483117211096236036),(2010,56494218272293882079899336603882012676),(2011,1387137825308483604),(2015,122113314174702019414458412),(2016,1612349144436236329),(2017,1134990129024237622),(2019,15100993684),(2020,67963069564367755959508250516208795654),(2022,981897982156111924),(2025,77380587534764394274947232),(2027,9298064336191256412294),(2029,1135017619163971735),(2030,981897982156128310),(2031,1657386790648553513),(2032,14905446628856040955950),(2033,1135030815786934473),(2036,981897982156013608),(2039,8191336241416805433486),(2041,12617964804669790674951),(2042,12148039828),(2043,195719848296484),(2044,92919471177873),(2048,508960090045956169),(2049,508960090045980745),(2050,11363649248705133297709),(2052,5192923324204827092540659160317992),(2055,1535779155818987593),(2056,1720442135448633391),(2057,140754200338601),(2059,1139534413736255650),(2061,596741507091464576815783280772),(2064,115465624150921099094859838),(2066,56494684819709154781658723718304800774),(2067,1878056575655624781),(2068,7464444227236449143186432589398082),(2069,1139543209829392546),(2075,1085498915863208110),(2076,14610298722576773791788),(2077,24026341483),(2079,1107986125795115156),(2082,1589832798251384880),(2083,1121520014555537540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695528 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b962568aa70aad 0x6bc52a89e71821 0x100417c846f133b 0x1f245d2810100ea) (w 0xb6c40a80db072a 0x240c2c282b90e1e 0x1c3e33486750b76 0x18143878dc31559)) (q (w 0x35b446b882b1212 0x19a415c85f11e56 0x1c3e01f8001095a 0x3b1c310833b0421) (w 0x1d144a887bf06be 0x1de43b887750896 0x14ac11d84c91fba 0x9e430285110a46))) (q (q (w 0x22446538315155a 0x316c3288cf50db2 0x1aac6b686771e8e 0x204444185f11112) (w 0x1b660618001095a 0x205616289910ce5 0x241448182651211 0x12b440a831514c6)) (q (w 0x10ba132c001067e 0x132c39b87151f92 0x11b43d78bb10992 0x20560b18d6a885f) (w 0x1dc45218c891a12 0x33e24c8c4ad0992 0x148c2958991102a 0x35b43288ca70a22)))) (q (q (q (w 0x10bc780426584ca 0x242413c8c890c0a 0x298c4ad874b120a 0x6dc19f84ad0b0a) (w 0x413286ab12b2 0x12b429f856084cb 0x1f8c3258b00885f 0x15863028a17187a)) (q (w 0x1b647118f4704c9 0x256601f870f0186 0x3ec3a0855d0241 0x76c3e4871100ea) (w 0x3b544e9818501b6 0x1a2c4bb835e8abb 0x242413c855d062a 0x19d43298b1314c6))) (q (q (w 0x16ec4ac86ab036e 0xcfc0618e2304ca 0xfc38780010db2 0x55c13b8a8684cb) (w 0x25ac3fa805f0abb 0x36c3b480fb1b5a 0x58c5dd81ab05ba 0x195c67a83150662)) (q (w 0x6dc2f888d71b36 0xcfc26186a9061a 0x1c3c13280010db2 0x298c46b4959807e) (w 0x295418a86c892ef 0x15fc2e6846f16fe 0x235c29b867702c6 0x6dc302842f0ac2))))) (q (q (q (q (w 0x256446f8279067e 0xfc38786d90002 0x1aac4bb442f84ca 0x996132842f0002) (w 0x21146ba8a6310a5 0x58c28c8ca6885f 0x19cc3288a6310a6 0x1fa228cce231e8e)) (q (w 0x29e465a80eb16aa 0x146435588530a7e 0x10bc19f8e2310b6 0x9960008265109a) (w 0x10be1ef8af9182d 0x12b46ef81d30dc9 0x14662568a9283a7 0xf1c28c839b115d))) (q (q (w 0xc3436cc001095a 0x364a387c4c307be 0x242429f815b0a36 0x2c12457d003095a) (w 0x2dcc6e18351155a 0xae436c88af1056 0x222236cc0010e1e 0x425686d913b6)) (q (w 0x10ba387cd750db3 0x185c186897d03a6 0xf1c1ef84ad0986 0x36c006841683a7) (w 0x148c295811d1fba 0x58c5dd857b082a 0x74c448875f0a6e 0x20446b686570cee)))) (q (q (q (w 0x12b436c86ab0e1e 0x10be4cb890283a7 0x6dc1e386e50a31 0xf7c00084c3061a) (w 0x11e40348f128a33 0x188433f86248db3 0x4d426787750f7e 0x19fe1af83650642)) (q (w 0x19fe33f8d3f0e79 0x155a387c9971211 0xccc4cb890308da 0x22be3878279095a) (w 0x19fa4acc9970001 0x30b42a180ed0b2e 0x6dc3a58d810c0a 0x22bc22b83330b12))) (q (q (w 0x12b428c870f04f2 0x40e9833f06de 0x164c3258f688a33 0x1b542068429142a) (w 0xe6c60b83e500d2 0x1e7c3ad87790e6e 0x1b9233fc5570eea 0xf1c33f46e5836e)) (q (w 0x340c49585430a8a 0x24e43cf8ca11fe6 0x1de43b887750e6e 0xcfc256839b0aae) (w 0x15743fe467f8002 0x17c06d87671b5a 0x58c4b5811d1776 0x6dc1e382ef01d6)))))) (q (q (q (q (q (w 0x195c67a83150cfe 0xcfc1b784ad1ada 0x74c28c86ab0002 0xf7c261830d0abb) (w 0x3ac363896a8cff 0x6dc49586dd0f0a 0xccc48c46c7895a 0x1ff62cb84ca8667)) (q (w 0x266c6508ff30666 0x1cec39e893d1272 0x1514199c4ad06be 0x1b1e19f86c70a86) (w 0x36b408e80db0f15 0x6dc1e382ef01d6 0x9e460f816d1b2e 0x15745bf83150d8e))) (q (q (w 0xcfc28c86ab0cfe 0x74e00084ad03a6 0x266c186855710a9 0x24ac3af877d10b6) (w 0xf7c25684c30a7e 0x74c422858d0a33 0x14660e985188abb 0x8846508f050329)) (q (w 0x1de400e8a150e6e 0x155c6ef8585182e 0x12b43a583c70736 0x1fa40388db0832b) (w 0x9f44b58bbb023a 0x14bc19980eb02c6 0xc543af86050a86 0x21541868b7f10b6)))) (q (q (q (w 0x35b432b895b032a 0xcfc28c88530d56 0xf7c0e988490aba 0x130c01f82c504ca) (w 0xc420cac001095a 0x9962e381d391b6 0xc42199c88d0621 0x21cc0504519920a)) (q (w 0x44f681d28abb 0x74e0ca80010666 0x288c33b86ab0a31 0xcce0ca800104ca) (w 0x3b3429f8bb313b1 0x74c19f833312f2 0x74e0ca81d10002 0x282199c9050141))) (q (q (w 0x1aac199451991b6 0x74c16285f10cee 0x74e0ca800104ca 0xc442e985d714b1) (w 0x1e7c68183108cff 0x12b41cd85570eea 0x22be18688908d8f 0x19fe25685bd0cfd)) (q (w 0x35d448c90011209 0x12b4188888d1dd2 0x1f6c67349778002 0x21cc4828e530a7e) (w 0x12b418885d90bae 0x6540e989770002 0x25dc355867692ef 0x40ca81d30cfe))))) (q (q (q (q (w 0x1b1e363800092ef 0x264c363890f0621 0x433f84c307be 0x6560ca81d312ee) (w 0x329a0e9cd6b2011 0x74a33fc6810a46 0x1c4410c41d382c6 0x324c1c046c79486)) (q (w 0x152c6b049778d26 0x247404f80ba92f3 0x6541ba40bb832a 0x6542f8890a86eb) (w 0x15640ca857c9323 0x264e4c883df0d5e 0x14e464188071769 0x3f40b18c23155a))) (q (q (w 0x24e41ba892b0a6e 0x12b42c485570ee2 0x1abc44980bb107a 0x6544c988e11322) (w 0xb640d18c0e86eb 0x309a29cc2b917e2 0x123c309863d1436 0x148c1dc884b0b46)) (q (w 0x303c3298d790a56 0x2ab41948331181a 0x17bc1b588990a72 0x1abc4c98375122a) (w 0x224c05d883d0986 0x2f321bac991032a 0x58c7e38be11d1e 0x224c05d853981fa)))) (q (q (q (w 0x1d7a31ec991032a 0x23841ba8925095a 0x23821bac1950c7a 0xd446f548079bbe) (w 0x233440389150346 0xb6c638818501b6 0x58c6118aad05b2 0x18f41ba853701fa)) (q (w 0x12b444982b91322 0xdd60ca80bb107a 0x17c448586af0af9 0x17c60ca892507be) (w 0x169c105824f0f05 0x111405782290546 0x38446680930166 0x20c537849f01b6))) (q (q (w 0xd5439d40af82c6 0x4d423684c88453 0x9e4114836506be 0x232c48e84ad10ba) (w 0x42f88375067e 0x65448e809f032a 0x200c0ab8a2c826b 0xcfc63380eb015e)) (q (w 0xd5c42e892504f2 0x8470e80a88453 0x13247da801f0a22 0x1d044cd86ed0996) (w 0x200c0ab83650e7a 0x3ac07680ef015e 0xd5c1ef88cb095a 0x58c42e892504f2))))))) (q (q (q (q (q (q (w 0x1efc81485788043 0x131c39985110a3e 0x840db860505da 0x8a429b85450a86) (w 0x58c19f88cb095a 0x264c4c8885d124a 0x20f409a89150276 0x65400083750176)) (q (w 0x1de466b87708043 0x23843728374815f 0x24741b981950042 0x145c2cb4135832a) (w 0x2bc07684cb0992 0x6dc3a5895b05de 0x2454099885d078e 0x2ec48e84ad026a))) (q (q (w 0x23840008375067e 0x2ee0ca89250042 0x1b543ad88170819 0x305c26580690eea) (w 0x3b407784e10b2e 0x6dc2a182ef095a 0x247425683c70ebe 0x115c1ba833f1196)) (q (w 0x238405d800104f2 0xfa2010c1950042 0xdca05dc3e50db2 0x860ca891d0042) (w 0x1002099c03d1199 0x48209ac123106e 0x168c1fd83b31102 0x17f43498659164e)))) (q (q (q (w 0xdf41a3834b1436 0x1dfc1b041958702 0xa8e1308ef48453 0x32221a3c67b13f1) (w 0x21fa1aac1b71aaa 0x84065803f01fa 0x3ac5d143738cd2 0x1fb4041811f0246)) (q (w 0x12b444886050946 0x307c6a743758a7e 0x47402f808302aa 0x111653c80eb023e) (w 0x3ac3f4815f0239 0x111442d8a79196a 0x32c29f8375067e 0x353a1bac0011c46))) (q (q (w 0x47c08e805f02aa 0xecc2dd8404888b 0x1f241e0890300fa 0x3ec07a82ef06aa) (w 0x6dc13c844501d6 0x214c4448909067e 0x12b40008e2306ea 0xbbe1b980210196)) (q (w 0x222c1aac51b1ea5 0x26fc46c43759106 0xdbc1ba899711b6 0x1116261830d0002) (w 0x2154077839b17c9 0x111442b884d108a 0xc3429f836f0172 0x29e41ba44458986))))) (q (q (q (q (w 0x29e442243758002 0x130c186844506ea 0x9e41b443758002 0x444188910c0a) (w 0x11160db856086d3 0x2564236c33f11be 0xda6000853f06d2 0xda4426875f10b5)) (q (w 0xda6256853f06ea 0x3d4c3a5895b1f39 0x12b4261830d1206 0xcfc48288d706de) (w 0x4c41b243758002 0xf1c0db8b9c8263 0x9e4098873b1486 0x222419f83751212))) (q (q (w 0xdcc1b488d710a6 0xbbe01082ef0002 0x146c59d80471b15 0xb8c06a80cf02b6) (w 0x429f8021095a 0xda649e8f6a808f 0x1d1418c8d0d0261 0x146c368879915c6)) (q (w 0x14fc06a8b2b02b6 0xcfc63380b901de 0x14fc00080471126 0x2474465885d1216) (w 0x364a023c02105de 0xca463940b9895a 0x32c4da8d6c85df 0xdce01f80470042)))) (q (q (q (w 0x301a05dc5970175 0x2c2c6334375836e 0x131e17180c3095a 0x15860b184150239) (w 0x9e40db86db0261 0x169e19f884d11be 0xdd4232c0eb08c9 0xdd619f80cb095a)) (q (w 0x216c30284650a5d 0x158419f85a706ea 0x195c60582dd030a 0xdcc6b68f47061a) (w 0x8406584ad0986 0xfc00080470d56 0xdce19f862e807f 0x2f5a1bac60d1395))) (q (q (w 0x11962958bb512f2 0x16042bd849912f1 0x11c232c16308ca 0x5bc7e9452f807e) (w 0x1cdc3d58bec8ac3 0x1d7a2d3c7850f02 0xb6c5568c230a6e 0x17c641e82b901fa)) (q (w 0x1a8c2a184e10175 0x2a6c7f984c7204a 0x1cfc49c89511336 0xcfc098873b0e7a) (w 0x33c05dc5f11126 0x249413c82c708ae 0x58c2be80010a5e 0x156401080cb095a)))))) (q (q (q (q (q (w 0x2174465891d008e 0x248c4a044c7807e 0x1814297c1b709c3 0x1cec2beca4312a2) (w 0x14e4449833f0262 0x14e642e88ab04f2 0x14e447084570175 0x247406584ad02c6)) (q (w 0x1acc45582791196 0x131c357892510ba 0xfc06782c7008e 0x35046ae403f8042) (w 0x82023c33f0c22 0x2ee01f855d01ae 0x6741df8f7d1431 0x4ec4f6811f1cde))) (q (q (w 0x99428c8ff5010e 0xfc16284c309be 0x405d80210196 0x56c28d80b88043) (w 0x416283330a7e 0x2e601f80bb0042 0x37641cd8d430f4d 0x8418885d5121e)) (q (w 0x2e435589751692 0xfc05d84c30002 0x9d4135871e8003 0x247404f803e8043) (w 0x152c2bd40018002 0x198417b403f8a46 0x3ec561409f8ca6 0x2ee0758dfa8173)))) (q (q (q (w 0x63450e89350fa9 0x22e41ba871c84cb 0xb540c987f2858f 0x1a0445e43339f16) (w 0x14942968fe886eb 0x14668228568898f 0x15ea29cc03509b9 0x1acc4bf8bc912f2)) (q (w 0xbe22aec8ab1216 0x15a22f8c18102fe 0x2640a8463d9052 0x148c295894a8d47) (w 0x54422f80b28db3 0x1f1c1c040998132 0x14b442546db86fa 0x14446a946e58a4a))) (q (q (w 0x1a0465d884a8ddb 0x11e430f474b8cb6 0x1e0e13a88b88eff 0x1f1e18c83210e39) (w 0x1e0e1b0878306cd 0x150c259867b0a01 0x10342f2877e8a03 0xc8c38e477f9d8e)) (q (w 0x12444a547d58636 0x201e38f877e8fe7 0x108400880150719 0x138a40bc3b7076a) (w 0xd7a1c3c3870712 0x61c0b942cb8596 0x1cc452d4173831a 0x14fc19f8dfb128e))))) (q (q (q (q (w 0xc8418c82c69053 0x205a163c78304f2 0xabc0b947838976 0x3f320b9c2e30186) (w 0x3d5a4a3c5250a5a 0x6c45634959896a 0x14744fc497f868a 0xf8604983e09323)) (q (w 0x264e13c827d0fd1 0x267e06e80e30f91 0x1c8204ac0950159 0x3322390c0dd01c6) (w 0xe3474d49b581de 0x2c00a84210722 0x18fc3e684990022 0x1abc29489df0b02))) (q (q (w 0x31b24e1c163137f 0x273613287d90196 0x27663ec8b6905a9 0x276e06680d30da1) (w 0xb524f3c3bb1d35 0x17c06581e10e4a 0x3f4392c121023a 0x276c3ea49f1863e)) (q (w 0x26b64d681c893b7 0xabc0e44a09863e 0x286e4ed8f1a942b 0x255e32a865712ad) (w 0xe9250fcb9b0ced 0x13521d2c2d50566 0x1e2a510c5250976 0x34c10c4a2381ba)))) (q (q (q (w 0x287438887ab1e36 0x2896157872f0e66 0x542516c50f1095 0x25c04c814b1516) (w 0x19740cc82d89477 0xa6c4de85f712da 0x3945b745f7865a 0xc7c43e49bd82c2)) (q (w 0x37fc6ac84d494b3 0x3d544174a5b8d22 0x297613082951012 0x20244178a251e71) (w 0x29741bf833712da 0xe0252ec32f064e 0x52a315c6930c56 0x1f044b68c410136))) (q (q (w 0x29740958811082a 0xc2c315832f064e 0x14b40b08c470776 0x195435387cd14b6) (w 0x27fc4e886770ca2 0x33dc78d409b9b32 0x37cc3d187150e56 0x6dc157818d017e)) (q (w 0x7243268a90817f 0x1e8c3cd872b1272 0x6bc0758e5e9023 0x1b3252ec2f505ee) (w 0xd0c38d827f00ce 0x39ec4da897f0436 0x289405f8ac703ba 0xabc0db82411eaa)))))))) (q (q (q (q (q (q (q (w 0x1b360c682e30186 0xabc05f8bcf0391 0x30a43d28b4092ff 0x194432a8a5a9503) (w 0xbac3248e00950f 0x31f43494a8b966a 0x26fa32ec2e10cba 0xe545704a9382de)) (q (w 0x2a5e32d85e309b6 0x196c3258eb91471 0x24d429489cd0392 0x2a5c34a49cd831a) (w 0x32c4e683151bd2 0x273649a852904ca 0x136a16ace3705a9 0x9622f0c5a30bc2))) (q (q (w 0x9661938c41052a 0x30a24e6ca1d1399 0xe7c2c84a39836e 0x2f7c614418f831e) (w 0xf1c49c8a4309d2 0x14a46ff89e6952f 0x441c684d493cf 0x38c06e88c90842)) (q (w 0x23042c0867f0cb6 0x19fe294816f194e 0x107404ac0710129 0x2a960b7863e9183) (w 0x2a9433f4aa78a52 0x2541c6467f8a52 0x310418380dd050e 0x1a5477184d71bfe)))) (q (q (q (w 0x212c34084bb1442 0x2a942c088c9094e 0x25641e852902de 0x279a143c3151c1d) (w 0x14a428688c90cb6 0x14a45be8c3e860f 0x1a046278a208a1b 0x2a96210839093cf)) (q (w 0x2b0e3d7872b12fd 0x37da579c16f17d5 0xa246204af78c9a 0x26564ca897e95f3) (w 0x15aa580c7c71e29 0xd92582c4770a3a 0x2c0419e826384c6 0x46c25e8da0867b))) (q (q (w 0x3b82580cf2d09ae 0x99613286910196 0x3ec585c0f50719 0x2c067968b0109ba) (w 0x3f32131c34104c5 0x966196880d04b2 0x3102145c28b0425 0x3b1c38c432b8656)) (q (w 0xb1c6548718964f 0x191431942c7884e 0x19143af4633970a 0x6dc365441b8836) (w 0x2cae5bd880c8ebf 0x81a597c1af0d95 0x40fa32ec0e50cba 0xe943ec4b3581ca))))) (q (q (q (q (w 0x4621d2c18d0392 0x256479947d980e2 0x14742b14387870e 0xf344b84b4188fa) (w 0x24e431e49718c0e 0x9b41b3463d92a2 0x9c427e4b498642 0x125c2468fe896b3)) (q (w 0x2d8603b8768892f 0x288a5b4c6051d8d 0x3f44b74a2381c6 0x21c2df840896df) (w 0x3bcc00b4b79875e 0x24007817d02fe 0x3b45674b7b8026 0x174c2ea8f58959f))) (q (q (w 0x2e0e32f890696fb 0x18ca2fbc6b10bed 0x16fc546463392a2 0x445c18cba951b) (w 0x2884202845d07ba 0x2e0e1d7808716f2 0x21a25c4c00b0721 0x210c43088711472)) (q (w 0x2e6e25a8fa89733 0x211a116c22d0bc1 0x14dc20d45e182d2 0x2e860718e8a973b) (w 0x207a33fc6b30cfd 0x334a5d1c8391e96 0x10a667083e50852 0x1c6c3688acf1abd)))) (q (q (q (w 0x25ca19cc339096e 0x25448104ba58b36 0x168a5dbc6051486 0x21e25dec1a7076e) (w 0x211a5e5c915017e 0x2f3642e88430136 0x22aa5e8c67711c1 0x2f2a5ebc6a90d62)) (q (w 0x2f7e5eb8bcd0cee 0x22a25e5cbcb10b9 0x14fc5ef8be58836 0x2f2c33b86ad12c6) (w 0x2f2c33b86ad1136 0x72411f89da9797 0x19479c8ad51e36 0x2a0439b87150e56))) (q (q (w 0x28e40db82af0f5e 0x2b5648a885d10f2 0x1944561cac31471 0x2f4433b8ad497bf) (w 0x396c20d4ad586de 0x2fa65eb88e1124a 0x2f9629f8be51135 0x2f5c5f489630d5a)) (q (w 0x2f2c2e98ad492c7 0x276c0e44ad592c6 0x20f48154bcb9e36 0x2fa420d892497d3) (w 0x242c45588930a7e 0x258c5e88ad50cee 0xcfc18f8ae295ab 0x2b8e4298b4502b6)))))) (q (q (q (q (q (w 0x2bae18f815b15d5 0x2f4643789971085 0x242c470899710b9 0x2b8c561842e97d3) (w 0x10be5e8865109be 0x2134434833f1329 0x14442178ac391b2 0x2fa43378651150e)) (q (w 0x106c42d442f95aa 0x2a1e26f8853168a 0x1c3c48182411631 0x2a1c18181b7132e) (w 0x237c29f83728607 0xc0c46b884d10d2 0x2b542178be90d52 0x13a46768b9a8607))) (q (q (w 0x9943be87a71256 0x1a45cd4265878e 0x78449584e919da 0x24e45218f8506b2) (w 0x1e8c3cd88110e2a 0x1a629f83c7031a 0x38f21accdd10df1 0x14543c2860f19aa)) (q (w 0xf1c59d8a9106ee 0xdce0ad853f0836 0x12ac16686ed09a9 0xc7c0ad83730c9a) (w 0xe6429f818d06de 0x1a42c88df3072a 0x217443c8585031a 0x10be48588e1122a)))) (q (q (q (w 0x1ffc19d83411425 0x56c22582290966 0x29647ee80cb06e6 0x1954288852d09b2) (w 0xe642f1866f04ca 0x37cc35487cd072a 0x1a44488591031e 0x16140c6853f0836)) (q (w 0x218442288831116 0xc0c21789eb1112 0xc0e56a835706de 0x26c45188a50d99) (w 0x173c3548bcd0c2e 0x962217c3030b9a 0x2f542b1868f08de 0x296c288852d02c2))) (q (q (w 0x14fc3288655134a 0x218c5cc8d990f5a 0x1f34217886f101a 0x173c2e686a913fe) (w 0x26c43042598606 0x96435489ff10fa 0x26e18185cf0b9a 0x966259881d148d)) (q (w 0x64c1cc844b1e79 0x17d42c78ce11fd2 0x10be2c288570bc6 0x13a626f851115c5) (w 0x13a434c82871299 0x1c8c3cd8259085e 0x161419f88291f0a 0x137c4298b4510aa))))) (q (q (q (q (w 0x34d456b4287855e 0x240c217c1b71472 0xa1e1b78287132e 0x21bc4218b750611) (w 0x173435487cd050e 0xa1e04d83030b9e 0xabc19f853f169d 0x21344348ac3036e)) (q (w 0x1734354828711ae 0xa1e04d83030b9e 0x112c3ff84b319a9 0x29647ee815b06e6) (w 0x178c13285110a5a 0x37cc0c783950732 0x63429f80691592 0x218442288830b0a))) (q (q (w 0xdbc143897d1112 0x1aa44ff87cd0c2e 0xd5c18185cf0b9a 0x14fc20d40698136) (w 0x63e11a885c8137 0x31a132c2351155 0x6344e6827700d6 0x8d435789151006)) (q (w 0x26fc0b6818f04ca 0xc1c73940c79526 0xf8c52a42878a52 0x24d43dc81e11592) (w 0x1ebc3d38a430e2a 0x63430282791e96 0x245442e88ab124a 0x31c33f82870d56)))) (q (q (q (w 0x8d447040c780d2 0x21e2063c069018e 0x1a603480c7046a 0x26f2063ca1f10b9) (w 0xcdc53d4287907a 0x2082181ca5d152e 0x1b9434787ff0c26 0xc0c32a8f2f0a22)) (q (w 0xae4638831502b6 0xbbc74f8cf30426 0xae400380051c52 0x14fc18488930e92) (w 0x24542e782871156 0x31c1e3890b107a 0x31e0348a1f00d2 0xcb432e852d1905))) (q (q (w 0xa1c2ba88aa850f 0x1a2143c90b124a 0x31c1438373943e 0x195418140c780d2) (w 0xc54346815b09b6 0x1d2474f82db0072 0x224c15c891501ca 0x242c42e853f0612)) (q (w 0x258c1e380690d52 0x32144b14287818e 0x135a181c287018e 0x19d432a89d30d1a) (w 0x173418183e381ca 0x31e03480c7050e 0xa1e35485cd07c5 0xa1c063837311c1))))))) (q (q (q (q (q (q (w 0x31e03480c711c2 0x1a40638e6908ca 0x30aa034c0c7046a 0x22e41af86a1062a) (w 0x11cc2f185e70e32 0x29543108ec708f2 0x1eac3a287b90fbe 0x18147a587af1486)) (q (w 0x2174455892504f2 0x232c48e88e1122a 0x1a435586b30d5e 0x2baa034c0c70a52) (w 0x1dba063c2af067e 0x56c47642878cfa 0xdce19f8f408607 0x2112063c18d018d))) (q (q (w 0x1dc67843e3867e 0x36b45118123023a 0xe64214446582be 0x24cc352895b174e) (w 0x1d5420d83c719d2 0x3cf2259cf850f36 0x183c2148399073e 0x12cc3ee87a91bb2)) (q (w 0x1c8c3aa879b200a 0x20a412c841b1f0a 0xf1c157853f067e 0x11fc5be42598b0a) (w 0x193451343999232 0x10a60c6839b1a46 0x922259cf4505e5 0x12e427744db80fa)))) (q (q (q (w 0x10642348de089d3 0x236c2e388568aeb 0x246464b839904f2 0x250481d8c188733) (w 0x14dc35245918bb2 0x173e1798f03066e 0x1ee452189510b21 0x27ac45289190732)) (q (w 0x35d46cc8e57120a 0x247449081050cd6 0x13221ccc8f9111a 0x1efc59f4591952a) (w 0x125430a8efe8beb 0x159a309c201081e 0x249a32ec71f1916 0x135233fc90d0d6a))) (q (q (w 0xc0a366c4dd1742 0x160c2cf46ed84f2 0x1eac0ed85ad030a 0x1d4417c470f8e22) (w 0x7146ee83510572 0x3ba44794749941e 0x23bc5f986248ea3 0x12141b187410f7e)) (q (w 0x56c3a888ef04fa 0x15a23a8c31f11ce 0x15541ed47cd82ba 0x290c4ee481189ea) (w 0x57c608889d0fee 0x23bc5f988e912de 0x170c2de81e917c2 0x11644f5876b11a6))))) (q (q (q (q (w 0xbdc50781af0582 0x207607e86691c1a 0x25ac40e83370ea1 0x57c3fb896f113a) (w 0x47c3a4883f10d6 0x1d2641180fd0456 0xb0417c81e913d5 0x1d2403d80730ed6)) (q (w 0xa523a4c66901fa 0x2adc5ea8c39064a 0x1d460008928864b 0x384240ec6531551) (w 0x60c33248218a46 0x152441046658302 0x21ac000886c9043 0x5bc359803e91db))) (q (q (w 0x23c4549809492c7 0x441140958d66 0xd2c1be49bd904e 0xd2e671832d0346) (w 0x33824e6c93519c1 0x15346b44a138736 0x1acc19581949447 0x1f3c413419582de)) (q (w 0x23c20cac001032a 0x6560ca85291aea 0x4745f0801501d1 0x296e0b781051446) (w 0x23c452ec00111fd 0x2f2452d8d7514f7 0x6547e9852912c6 0x3a20cac16f0d66)))) (q (q (q (w 0x31ac2ca8f370012 0x14a40ca808716be 0x3ab20cac16f0d66 0x252c0008d0f0cd6) (w 0xe341c783911d36 0x18fc21080150016 0x1acc7478bc9032a 0x202a0cac16f12c6)) (q (w 0x18fc2c084a70656 0x2bcc0ca816f0d66 0x44a5432b82e2 0x1f3c4de49639a1e) (w 0x252195c32b14b7 0x6546ba832b0986 0xcae6ba8a5c812b 0x296c635834b0ac1))) (q (q (w 0x5bc35980950a52 0x1fdc03587588697 0x234c477884f1866 0xcac4724a5d8002) (w 0x1acc635817114ba 0x2542948a5b15e6 0x35f2195c16f032a 0x5c41a5832b020a)) (q (w 0x2542948a5b18d6 0x256359816f032a 0x5c607480890245 0x21e444987071229) (w 0x197c2d0819590ba 0x13bc5f781948657 0x13ba0cac5d10656 0xcae2d08bef0cbe)))))) (q (q (q (q (q (w 0x30cc4358f551109 0x6541a5c8e9109e 0x174406580350656 0x65406b887894b7) (w 0x48c015832b0696 0x15fc22e85d114b6 0x5c40058bdd0a9a 0x3ca46be810301f2)) (q (w 0x5bc04a86b31d7a 0xf6a0b8c5230a56 0x2f0a0cac45d0022 0x33ec4748bab030a) (w 0x1ac15783151866 0x202c24c8439086a 0x213c3fb886b110a 0x3c7c04a88d31296))) (q (q (w 0x5bc2bd85490c7e 0x35c6fc432b8d66 0x296e2a7857a8697 0x2976359816f02e2) (w 0x296e359816f14b5 0x15b400880ff1e45 0x15b6291852b0922 0x2a1e359816f17b1)) (q (w 0x296c261856d02e1 0x260452e4171950e 0x1acc29486d90a9a 0x3dba2b6c17102de) (w 0x4400a8421071a 0x252e24d8edd1296 0xcac4df88c9094d 0x15ec31f85491296)))) (q (q (q (w 0x1acc0b8856d1e3e 0x15344c0417182de 0x1b6c12782a5176a 0x2cac5c087d306fa) (w 0xb147d18561065a 0x1acc4fd816f02e2 0x1acc104898882e3 0x20f4620432b82e2)) (q (w 0x5bc35989fb1016 0x158421089888ac3 0x5c435988210656 0x15fc22e86de82e3) (w 0x1acc0b781710a9a 0xcae07f812082e3 0x288c4108bc91095 0x1acc4fd816f02e2))) (q (q (w 0x10863288c8e82e3 0x15862a0860b0d49 0x137426c85050a65 0x1fac04188688a0b) (w 0x1f407a80168adb 0x3d45b040178106 0x4746dd80170fea 0xcbc4b640178246)) (q (w 0x252e1a689b08db7 0x1a0e3418327117d 0x816102820b0549 0x82e134826b090d) (w 0x9a632b866309dd 0xa9644380011109 0x121e38f87b70bd9 0x27fa2f6c47d1919))))) (q (q (q (q (w 0x35d447947b78d6a 0x3a5c0a48bb8917f 0x41417c8c55107e 0x41454486690572) (w 0x2606334882311ca 0x26c63348823207d 0xa8447485bb11a5 0x554773853f1e02)) (q (w 0xbe419b81af1772 0x26c441f81011876 0xae433489ff0cea 0x22fe4c088bf11ce) (w 0x3e124c0cf2b11e5 0x23924d8c6f91836 0x29cc3fb4a239ea2 0x272c24288d302aa))) (q (q (w 0x121a52dc9e51e12 0x2954310818708fa 0x78c38587b903b6 0xd0417981af0d96) (w 0x23ac52d83370676 0x14fc5114a5b84f2 0x22745f98a5b0a6e 0x23cc6ba8d9911ce)) (q (w 0x22fc43586691046 0x1d24427898111de 0x120c3fd474981fa 0x10d477c48bf8c4a) (w 0x16d47154981881e 0x8d475e89bc9447 0x296e3028838937b 0x5f40c082030669)))) (q (q (q (w 0x17fc52d420f841e 0x2caa19ac6671082 0x1ebc0f18745083e 0xcfc64881b704f2) (w 0x17fc3e087671072 0x11643b287cf1e86 0x24009876d1082 0xcd619a8667001e)) (q (w 0x7d477d8081054d 0x5fc0be800f0406 0x9f45bd417f8412 0x2f6c3e0420384c2) (w 0x82600780090026 0x20bc3c78b2517a5 0x11fc255820d0ad6 0x20e4332851b02b6))) (q (q (w 0x1a34065883f1056 0x3af46cd86870d16 0x6044fd82d905ba 0x836333817d001e) (w 0x9e4302869f0e65 0x4c2de87651e72 0xa9e19f800f0012 0x1ee42788a431e7d)) (q (w 0x3c24785853714be 0x137c30285cd0406 0x4c3b388390ed2 0x20e4153800f0012) (w 0x3af46cd86751056 0x8343e5833f0cce 0x4c004800f0ed2 0x1db419a88410412))))))))) (q (q (q (q (q (q (q (q (w 0x80e00780090026 0x82679c8d351471 0x202459b82591055 0x20cc40c833f0412) (w 0x19a420a85f0841b 0x3c00480130f82 0x27443548840854f 0x20fa106c20d103e)) (q (w 0x60416e820f0002 0x80c413817d001e 0x1db410682a68303 0x6043e58203104e) (w 0x20f40098009001e 0x167c2f78840841b 0x5f4106882f0b6a 0x1d9a0c1c83d0306))) (q (q (w 0x16f4415876904b2 0x20cc0bf89bd0b8e 0x21041718203104e 0x1f2c40c876d054e) (w 0x24007883d0302 0x13820bfc1830026 0x1ccc39b87ab0fc6 0x5fc3b281b71e72)) (q (w 0x1db430282a7067e 0x2400781810f96 0x20f40c188390026 0x60624d857882ff) (w 0x19ac08288111d49 0xf141f241838972 0x5141dd420388a2 0x83e0688d44841b)))) (q (q (q (w 0x58416280e90239 0x2452f801302fe 0xfd41ed40e98986 0x20ec09084f50aaa) (w 0x12e40b086670cea 0x4c004817f119a 0x297c074876b001e 0x3c00480130f2e)) (q (w 0x6dc3b081dc81d3 0x1d9a12cc8331032 0x3b341f885bd1746 0x256467482591012) (w 0x290c4a887111752 0x1c8c393893d1272 0x96600780090026 0x20e40f8862f0ec9))) (q (q (w 0xdf43158381066e 0x194412c82cf062a 0x21043568d990cee 0x4c00782af0a7e) (w 0x17c08e80cb0012 0x21020f8c17f0242 0x7c412cc82b137a 0x7c60bf8161107a)) (q (w 0x322212cc09b04b1 0x1d9c3b281b71c2a 0x96440f85bb0b8e 0xabc00780090026) (w 0x1d94721876884b3 0x16d42e185c10ece 0x2400982590f16 0x4c46682af001e))))) (q (q (q (q (w 0x7c4075800f0012 0x1ab442040e981d2 0x5fc074883d0cee 0x7c622e83da81d3) (w 0x233212cc527178d 0x2400980e9054e 0xcb45954009801e 0x24420800f901a)) (q (w 0x2eb4785400982fe 0x3a66a685628027 0x27ea153c3431a09 0x342c1e843358d5a) (w 0x16b46ad85aa883f 0x18ae162800e88a3 0xabc39186c70e4d 0x1a1e21b857a8ccb))) (q (q (w 0x2902345c5210af5 0x3fc27a469f81fe 0x1b1e0048391071e 0x1b1e36386671199) (w 0x2ce23e7ccfd05d1 0x204639987370f56 0x258a3e7c6470f9d 0xe441c687871d36)) (q (w 0x107420884170d8e 0x258c3c348198012 0x107420884170d8e 0x30dc3e0481f8012) (w 0x3c6c7c482af198a 0x20ce53a89fe905f 0xab415787c10cd2 0x32243e048398726)))) (q (q (q (w 0x1bb46628d990cd2 0x104441787231486 0x1bb6004841d082e 0x1bb467c85bb15d1) (w 0x135406587871072 0xe341c9881f09b2 0x3c440e882c50722 0x107420884171032)) (q (w 0x107430d88cd0012 0x1bb60048411082e 0x212c2e380870809 0xe3c1c686ed0eca) (w 0x104420b841d0c36 0xae4419461b8012 0x2fe44b146ed8cd2 0x1b1c1c8838d0f0e))) (q (q (w 0x242088417083a 0x343c04d861b0f96 0x107420884170d8e 0x43c3461b8012) (w 0x104420b86c71a1e 0x3c4240cc009083a 0x10743c3861b1d36 0xe442088417071a)) (q (w 0x186e40c876b0012 0x323b5c6051b51 0x395240cc55102c6 0x1914273481f8a92) (w 0x20be07184d889cf 0x20ce06d80e10f2d 0x20e607b81010f2d 0x256603b80710f2d)))))) (q (q (q (q (q (w 0x26f62c282431aad 0x29060a28d2f09b1 0x19ba52dc15d16c9 0x195432d843f1afe) (w 0x253626b84dd129a 0x266c49a89990989 0x8361068bf89333 0x804112823102ed)) (q (w 0x29760db8b3c82ef 0x371229cc0390a71 0x9e40094a758d6e 0x6dc1e38a8a950f) (w 0xac61085389513 0x11c44c14a8b81c6 0xafc1094a938a7a 0x11ac2784a979f36))) (q (q (w 0x16146914aa988ce 0xea621283a8956f 0x2ada561c6b51ccd 0x15247434ab7831a) (w 0x2b562a988168a93 0x19ba417c3b1105d 0x6dc522462d8c5a 0x1992522c5851592)) (q (w 0xabc0e48a45073e 0x38d432f85a08393 0x2aaa1cfc3af0b76 0xecc0d084090926) (w 0x12f406f84d68343 0x1e64655878e81bf 0x2aae2e08ee4948b 0x3972571c54f1e45)))) (q (q (q (w 0x2ba66ff84d90ae6 0x15c641d8d9d0ae1 0x55c1b28bb70e75 0xcdc42f8805183e) (w 0xbcc471807300e2 0x1ad45dc8e8f0242 0x24042ac89650cfe 0x1e1c4ff90470ae2)) (q (w 0x58c11a80e301ba 0x1cec49e8f388ae3 0x9dc0ab835d15e7 0x3f021aec33f063e) (w 0x18143d2c1df0f4a 0x245c56189271862 0x238c1e381b71502 0x37d403a807110be))) (q (q (w 0x17c06e89f50f0e 0x58c090811d17c2 0x3ec540c4c3046a 0x15644b289fb1202) (w 0x8d407180dd0f0e 0x2cae6d68804964b 0x2cdc493845504fa 0x38c06e87870196)) (q (w 0x130c4fa8b25063e 0xd745954b39846a 0x1e1c5928b3910be 0x8d406e80e313ea) (w 0x824480435d8986 0x27ec471891710be 0x19fc4e88ac3166e 0x2c9611a8559124e))))) (q (q (q (q (w 0x2bce13c8af306bd 0x205c6dd80f5082d 0x2ba454085210ae6 0x195448084d709b2) (w 0x16f433b867518b2 0x2cae11a835d1082 0x2ce60b18df50245 0x8d41ae8a8101ea)) (q (w 0x2ba422c83ba9677 0x12e45b68667028a 0x2cac59d890113f6 0x2bca595c35d046a) (w 0x2cac592885f063e 0x3f1a579c235067e 0x8d457988950ae2 0x116475a8b388ae3))) (q (q (w 0x8d42b889f510f6 0x15cc4ba4af38986 0x2fe460e83bb16be 0x195432b814509ae) (w 0x27d443d82d715e6 0xb5e26182350ae2 0xcfc1af870f0e81 0x38846de81b70c0a)) (q (w 0x5145748895062a 0x195c33489d30cda 0x1ad426189f50caa 0x21ec50f867f04f2) (w 0xb5c42f85590ae2 0x290474f466d846a 0x48c1c683fb018a 0x2fe42b9811d1b76)))) (q (q (q (w 0x15cc26e40c589ae 0x2c7474f8dbb1b72 0x31433184bd0722 0x2a2c2cd8ae8818b) (w 0x19b433a80c5818a 0x21ec4fa82d7143e 0x8d442084c30ae2 0x13646dd8b0a85af)) (q (w 0x311c32a835d1502 0x5bc3398901112a 0x22b44b289fb13fe 0xb5e11a884105ae) (w 0x35c1d0435d8ab2 0x32c7c443a1863e 0x98c69c871c8ae3 0x27d622f84a88cdb))) (q (q (w 0x2a065d783d30015 0x21ec4fd835d11d9 0x2ba66f68c909517 0x2a2e43d86ab1515) (w 0x1f2a579c16d173d 0x1022585c10301f2 0xf7478e4b25886e 0x2ce60b586c09657)) (q (w 0x195426c83b10171 0x57c09140b988b2 0x3f44304b3b8106 0x1fac24289e5067e) (w 0x9e4302853f1676 0x19a416086849677 0x353c3e58861097a 0x55402f807d00ea))))))) (q (q (q (q (q (q (w 0x9e459d811d023e 0x2a2c43786ad10c6 0x218a342c5890b0e 0xfec19f813502c2) (w 0x136468d83ef07ee 0x253433b865510c2 0x185c342867313fe 0x2a2c437853f0b12)) (q (w 0x2e471743ef8c0a 0x2e643d83ef1086 0x14fc05c841b10d1 0x3c0205cca8b10de) (w 0x9e46d943ef867e 0x1a1622c884287ef 0x14ba3e5c33510f5 0x1cec52189511766))) (q (q (w 0x21dc13c833f06ca 0x14be43d88ed1556 0x13c44a083c11789 0x1cec29b8a4312a2) (w 0x2e124a6c3651396 0x1c5c69d8b3b8cf6 0x1e5238bc74f0e8e 0x161443884870b76)) (q (w 0x178c38b84510b06 0x2954310847d08ea 0x1d0452189510f7e 0x443988650e76) (w 0x2aac43b827903a2 0x21ec43484c311da 0x3a1c4838a808e8f 0x21c429b85bb09e2)))) (q (q (q (w 0x190c2c18585170a 0x2aac43b8667101a 0x28dc17e474f90f6 0x16b42d581af0782) (w 0x27e43368b3a8f2b 0x188423e84750446 0x1e5452187b914aa 0x199c43988650e9e)) (q (w 0x25341a0833b066e 0x2aac43b827906ce 0x121a336c87b11da 0x18842c2847d0446) (w 0x1ea43df879514aa 0xd9c33687dd0fbe 0xcdc19d83410e8e 0x199c4398bb3129a))) (q (q (w 0x2184088887704f2 0x23b44348aab0a5e 0x21a4342887b0986 0x21ec26188ed0cce) (w 0x331c574452f82b6 0x32443d78737036e 0x1a160c4876e8cdb 0x14bc3a3c33510c5)) (q (w 0x14be43d84c311da 0x14bc3a7ca8b10dd 0x154c54084f48a5f 0x44425c8b9716b6) (w 0x3b1c34284fc8edf 0xd0c22585ed0fbe 0x1e6c3dc87ab068a 0x16146448f01128e))))) (q (q (q (q (w 0x14fc43888bd0ebe 0x21dc5d98cbb036e 0x1954430886d0b76 0x1f2c33b89d10ca2) (w 0x21943568d9913fe 0x8d4437884310e6 0x21a4297886b10f6 0x111619f84448d0b)) (q (w 0x1f7c45c8475164d 0x1eac2f285e70c4a 0x3c046088bb10f72 0x1614302853f0d96) (w 0x15b46348b528f97 0x1ea466183c100f2 0x12143f58a170fba 0x6bc7bd89e508de))) (q (q (w 0x21c443288730f96 0x218433486750b76 0x21a4302853f088a 0x21ac43d823510de) (w 0x1a1443182790a5e 0x20343b740799086 0x218419f866c8adb 0x199c7a188710ada)) (q (w 0x21dc5d9807910da 0x210c34288631c46 0x14bc435886910f6 0x15b64348d6300f3) (w 0x378c4a48e071179 0x19bc32886551976 0x21ac43d86ab0a52 0x21a403c85c70a5e)))) (q (q (q (w 0x1e4766887a8d0b 0x6bc07188c48edf 0x2e0c43883ef0172 0x25d43568863010e) (w 0x21bc29f876f10ee 0x21842b6886d0d0a 0x21ac03c89ed0b8e 0x1e643d88690a5e)) (q (w 0x1e404d8ecd10ed 0x26c43b40b990f6 0x21ec03c8dc90a5f 0x15b4353852e8adb) (w 0x1e41ef80b900d2 0x2e643d84df11da 0x20ea297c5c31dc9 0x2c2a2b6c53701fe))) (q (q (w 0xf0428884f51bfe 0x1ea44d28cc30ace 0x15b450b87dd0fc2 0x19d42de887102b6) (w 0x14bc43b847f0972 0x199c6cc886300f2 0x14be43d80b910da 0x21840888a0f1b4d)) (q (w 0x218c2978337067e 0xf7c43d84b91b32 0x2e4436866700f2 0xbdc3318da68a5f) (w 0xcfc4308111141e 0x2e44368667066e 0x13122b6c07907be 0x341432289f9072e)))))) (q (q (q (q (q (w 0x1e344cd89511282 0x15ac13a826b0f1e 0x2efc2a08c9f1b66 0x146c342c47f0c0a) (w 0x21ac43988650edf 0x14be2b680790a5e 0x56c2978e5710ed 0x1d1c05c886d10f6)) (q (w 0x14be05c886d10f6 0x15b605c80ff10d9 0x1d1e6cd85cd0ce9 0x251c26a8553102e) (w 0x12e42b6883b0a16 0x21ec297807907be 0x15b605c886d0cce 0x21b43338d9b10f5))) (q (q (w 0x11fc1fb47cb8172 0x210c3e588771766 0x3664431815b0a5e 0x2e4436866710f6) (w 0x15b4435851b00f2 0x2e63818d3a80f3 0xfde39b87a91589 0x29c203cc0790e9d)) (q (w 0xf047e0452f890a 0x1f8c1fb87dc8adb 0x1c5c22843f78d42 0x1c0e24a8d8688a3) (w 0xa261448c410fa5 0x1c5e088866b09f1 0x3a1a3a7c66b1b29 0x13a23e5c66701fe)))) (q (q (q (w 0x254446e44e98cce 0x1b7a3e9c6051486 0x1ac414447eb8a6e 0x203607f896e8513) (w 0x210e06580ff14dd 0x192427783c10b55 0x25147bb48618956 0x219603e8da090c7)) (q (w 0x3abc50990271ba9 0xe5c5964869926a 0x1504238856290d7 0x23e119808e90db) (w 0x1312437c6cb0f19 0x38c62248718b2e 0x21de4e687ba90e7 0xe3a462c6c113f5))) (q (q (w 0x13a46c7883b017a 0x4960928c9a91bb 0x143a122c2450e39 0xf6a287c4d51ec6) (w 0x252c15f82c10aea 0x282a2bac34d1422 0x237625c8dff11ba 0x2b6a476c33f18f5)) (q (w 0x1e6439580d7152a 0x2ec24a2c78f1336 0xcfc30283f70c86 0x181443b8620928f) (w 0xcc22083b890ef 0x18f629f863c8067 0x142c27a83f51b09 0xc6018844887eb))))) (q (q (q (q (w 0x198c1e0891119fd 0x112608884f309e2 0x17a637987b10bd1 0x132c264842b074d) (w 0x10ae30d878a874f 0x132e0d1833105bd 0x23f2379c52d0d2d 0x168a3c5c8511eba)) (q (w 0x442847b18066 0x307c6254911909e 0x37407184169293 0x14842938fe89297) (w 0x125624a8408929b 0x1acc51943ab8756 0x1f624e6c169065a 0x16dc2cf47d981f6))) (q (q (w 0x14a436c4a0f8bde 0x20e608288388db3 0x4923e5c5530f95 0x2409d41258586) (w 0xb0e31588308277 0x328a286c6ab0a19 0xd24341462b8cd2 0x12fe25f881e8693)) (q (w 0x110a341c5b70e05 0x14944f344438d62 0x121e2e984868e07 0x17a240fc1011d75) (w 0xabc10c45e98ba6 0xc9635d83248433 0x83221fc43f1301 0xf0c549420d81ca)))) (q (q (q (w 0x1aee1cd89988787 0x82a086c10d07c1 0x1fc0d041fd83fa 0x68650e83a480ff) (w 0x1e520fec1fd04e5 0x56c163420b8cd6 0xb1e06b887a84e7 0x240a1d2c00b0855)) (q (w 0x1adc33843e19592 0x11dc45347958b86 0x229e66c81da9063 0x260607c81030f91) (w 0x348a4ccc0e105c1 0x774332801f0036 0xabc0db8241156a 0x238a4f3c18d0b0a))) (q (q (w 0x3912508c8d30002 0x1a1c5ec4a3382ae 0x13c57146878a9e 0x3fc34f81630242) (w 0x29c6243861e946f 0x2a2e248854d0af1 0xea61f583a907d1 0x1a2a1f4c31111e5)) (q (w 0x6dc58c468b8a96 0x171c48b885f0482 0x35c73c4a938b76 0xabc0aa816f115a) (w 0x37940828efa952b 0x1643c38037006a 0x2f608a80bd185e 0x22b208ac4ad0aad)))))))) (q (q (q (q (q (q (w 0x2484726835d07d2 0x4521f4c90110be 0x39040658f4b0ee6 0x217c4908311115a) (w 0x23ca08ac91711c6 0x249c08a831186ba 0xfa42e385bd0b86 0x245a08ac90110be)) (q (w 0x1e0480987ab1bb2 0x12b44908df7051e 0x1cdc3ef8862851f 0xfa619f87af0f56) (w 0xa3e4798605051d 0x240459b835d124e 0x25d4471811501d6 0xd74147455790be))) (q (q (w 0x3ac480885f11c6 0x155c2ac867f022a 0x2a5479b8b94851f 0x171c367807f10f6) (w 0xd744798087067e 0x2d7c54a80a080ff 0xd74479807f017a 0x225419f85c71242)) (q (w 0x1ad414785c713d6 0x240408a855712ca 0x3fe203fc85f0ab2 0xf0434f40a182da) (w 0x3a043dc8a431986 0x20419540bd8c0a 0x245c05e880502da 0x249c4b288e30b7a)))) (q (q (q (w 0x2cdc4fd84590cea 0x217c2ac807f0cce 0x2f618f8d0680ff 0x24aa08ac31f1a8d) (w 0x12b40db83c70b4e 0x9dc0358d4e851f 0x58c2bc432b80fe 0xcae0ab832a8aaf)) (q (w 0x365c6d68f5b0f0d 0xcae195880502da 0x256c05785430ff9 0x12b40db83c7051e) (w 0x6d449080ed058e 0x1fc256887b055e 0x21ec157833f1d46 0x347a057c3110656))) (q (q (w 0x1f2c3438bd908ba 0x22b20dac1630d3e 0x2252163c895015e 0x2e440ef432b93fe) (w 0x2254367c1b71256 0x15ec035853713fe 0x126c21b8c31100a 0x12b40b1807f0932)) (q (w 0x2404471835d11e6 0xf1c3d24773836a 0x27fc44a81b70c0a 0x249c618880500d6) (w 0x1dcc68f848f0922 0x240403f8fe311c6 0x193c48b448f836a 0x2014253806b1586))))) (q (q (q (q (w 0x193e471846f00fe 0x21ec18a82af1ee9 0x22b43278ad317c6 0x240442088e3015e) (w 0x23cc2098419036a 0x152c2bd85110d16 0x1e2247c163091e 0x25ac7aa80fb1fae)) (q (w 0x30c41fe89171e6e 0x127424f86771e8e 0xcac0b1807f091e 0x3d1c38389168657) (w 0x2f846bd43fd80fe 0x2e4c075811d12d6 0x74443d80d707fa 0x14dc0da890100fe))) (q (q (w 0x347c29388f30a22 0x16042bf854b0aa2 0x27fc44a81630656 0x3d1c06d881a87fb) (w 0x30c2247c0890f0e 0x2bc36788ad064a 0x17c247807511c6 0x14dc03f81d11082)) (q (w 0x347c29388f3095a 0x16042bf854b0aa2 0x22540da89010656 0x58c32b8bbb13fe) (w 0x1e1a192c3fd0ce6 0xc9479b896b01f6 0xff433986571776 0x403c4a7432582c6)))) (q (q (q (w 0x12b4288853701ae 0x6d4471890111e6 0x152c2a88d1f0a4e 0x58c19585810afe) (w 0x27fc56982c687fb 0x210447183fd00f2 0xb1e19281b51202 0x3d1c0418d6f0269)) (q (w 0x16041928dad058e 0x58c0da832b0afe 0x6d67608f22826b 0x2252163cbe10f0d) (w 0x3a3c1634115822a 0x2bc07f8900858f 0x15644b28fdb11c6 0xae45dd4325826a))) (q (q (w 0x2252195c079208e 0x58c03c832b064a 0xc9407e8114864b 0x259433f827901d6) (w 0x45603f8559026a 0x130427985370741 0xcfc03f82790f0e 0x156409a867f12ca)) (q (w 0xc965f08667022a 0x9e44a385e30e1d 0x482195c605036e 0x259419f8a95022a) (w 0xc921d0c559026a 0x4541d0869f009e 0x4d44b2833f152a 0xcac48b43258ab2)))))) (q (q (q (q (w 0x2a4c79c8add0e66 0xc9448080af11c6 0x19fc4b2807f067e 0x2822192c1350ab2) (w 0xbcc17c8337055a 0x4d44b2867f04f2 0x245c334807f0ab2 0x9e47b6432b8716)) (q (w 0x6bc58c87110e82 0xe2c48b807f0656 0x156409a867f12ca 0xb040b182c68657) (w 0x19a4195833705ee 0x2f845dc8786858f 0xbdc17982c102c6 0x1d64480432b866e))) (q (q (w 0x238c0388d9d100a 0xd7a1d0c12100be 0xbe418f81af1a22 0x17c1d087870582) (w 0x19a413c812117c2 0x19a4163832b02c6 0x259433f8325112a 0x45403f8559026a)) (q (w 0x1e1c026896a80ff 0x21fc17c80db01c2 0x1e408a86690572 0x1a7c48042c780fe) (w 0x13c03a88e3015e 0x4745f080db0f0e 0xb1c44a81630242 0x259408a807f00f2)))) (q (q (q (w 0x1fe18881350ab2 0x26da057c6050cd9 0x14846f1411588f6 0x84430f41358976) (w 0xc460db81e2858f 0x1e1a192c07f1251 0x1dea195c0e101b6 0x19921d0c92101b2)) (q (w 0xe844db82d10746 0x217c0db8b331cf6 0xe8625682af042e 0x39ec0ee801f074d) (w 0x1ca449e87110eee 0x26dc16887230e4e 0x12b41578217036e 0x76c13d806e87fb))) (q (q (w 0x35c1fe406f83ba 0x26c43d885f0742 0x24321d0c325121a 0xb2a23dc3250136) (w 0x1cbc49e80270e76 0x22b413c84b705ce 0x61c0c682af1242 0xb2e467818b0da2)) (q (w 0x14fc3658771074d 0xb2c0b0811d0196 0x85c0db80eb01da 0x12b4192890d055e) (w 0x217c0c5847b031a 0x243415781b71d7e 0xe8442f84ad064a 0x2cb90f6))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,3173137230899041058820),(4,163),(5,119860593524869),(6,122059683528839),(7,139101174259764),(8,119860593524871),(9,279807697917532493240246599712),(10,119860593524883),(11,87970862923792),(16,15089945617330784911409),(19,567607605098280528745254893184366885879814),(24,4787215711312213236697871265726632),(25,116561655931021),(31,1153060607929049248),(33,1643850149081956356),(35,423374102792126511),(42,113263121064079),(52,9335079439123485098071),(55,6003873038891950498664461168066564),(60,16711581748),(63,16913473761),(71,112162870763652),(72,1216014784571498502),(74,139103321989303),(76,62568921720526574835605640),(77,62128917241929),(79,124807321936022),(80,123706400735377),(82,196820836687942),(87,508962287391268905),(92,10810269462086988431426),(93,1396198901975277621),(94,19647332212729983992594454),(95,486444288784637993),(96,1116972981668618372),(97,1491011),(98,636371608423672212854582558868),(99,3726679187791003689001),(100,118209647952019),(111,120960574726291),(116,29319919527918515213860884),(131,188573828235302),(133,122060220588179),(134,68009087940328049544929415),(137,999917328266616967),(138,30528513261094473681895444),(146,118210050556051),(147,8302021209458690121872),(151,262470492037476332793661743148),(152,1441187619047604245),(153,136349240819719),(154,1031448024424554697),(157,1139536613296480425),(162,117112082899092),(166,67103426629303556386209934),(178,7121298999747663904913),(184,139103322169537),(185,421967749017621098016838501415330152333316),(186,92919471177861),(187,1153054011328667813),(188,8892267488468502978696),(189,77380587552798586611278025),(191,1573027),(192,8302034753246612160657),(193,968391031296286854),(199,1139534415078424616),(202,981899631423717575),(203,10773348923201055662084),(208,8458014894000928654900112006651910),(212,810742502202318980),(213,1026915284316102788),(214,1026919682631049348),(218,8191322755910046236809),(223,262460819745340580137078677510),(228,30528070485189111212056617),(229,95668787273862),(230,100066833784966),(231,100067236438150),(233,77380587521267340630360104),(234,633901773896658352168423358624),(241,4058738588918745473062),(242,1008923427472842921),(243,29319919473864323226796049),(245,1080973868241920017),(248,114912388505734),(254,152464114477142015958780081212701322723377),(255,1769972931565568044),(257,13209345991335188439108),(258,1080966726785761424),(259,117110606307506),(260,30528587007535073473241129),(261,108206793811245550824964194),(262,8412674679794329624708),(263,14647097636781151133702),(264,279807395833728110513388732462),(265,102266259734690),(267,391858251249369095),(268,108209781782894749682049028),(270,1603336999258267693),(275,4169459615997775708196),(276,28412155116929533650141204),(277,12282232968),(278,39216871107069651019518920144669016232),(279,1121496924207546530),(282,139104932864213),(286,1135000021944164437),(288,1337624618357661737),(289,196819158556719),(290,14905469169393964777511),(292,117108055801989),(293,1085493418036633764),(294,100067437764742),(300,9445746392767196111008),(305,1441187618040913952),(306,1139534415078621248),(308,122060220711091),(311,9335137994714801275044),(313,58492522465415955934110635123087515689),(319,277330607695589446404865884176),(323,59153140828614983371089976507165425700),(324,9335137994714264248482),(325,8892168410377017901201),(327,28412966877258715729682473),(330,1085473625552068770),(336,508960090045882400),(337,761198506106298407),(338,1139528367697477686),(339,210014103363639),(340,1080969475564830864),(341,1008928926910283980),(353,1139547610023469237),(355,61146779990768680132836224800051904558),(356,99136086609449551411879943),(357,76168968220255039089451063),(362,1607818055877165076),(363,136904298897504),(375,1139536062601142440),(377,104465886920854),(381,1589797059492626440),(385,30528955906382802507399209),(386,5192923324204937773005101417627688),(387,633901773527669425848631042248),(388,3579060201954503745577),(389,135803981824147),(390,9335174030110769184968),(391,9298167939327208341652),(392,4058738590018592702505),(402,2064609),(405,138550613024902),(409,51177428023221085793878941840464576518),(410,139104932782273),(412,3456759799952514318992593649296348929809596420),(414,122113314174702019078856736),(419,304565289076457720656460890156),(420,1139516821147631763),(421,1387155418501275701),(424,105015642783906),(426,3726679199887645024297),(428,124828601462199673407856713),(430,16711950549),(436,1860038327311720486),(437,125906363785349),(439,67),(440,1477228511902638148),(441,2398346975800010768416),(442,77380587588826833874542796),(443,4058738611461351424073),(449,96716463925156081215733777),(451,123625283051928447866822660),(453,136904567234743),(454,887298196832829572),(455,896305396087570564),(456,950348591616016516),(457,124804368744580),(460,7181353014),(463,9187509990133503131796),(466,8855419053362740609158),(468,812186592452325402544458235908),(469,8892375595753301155976),(476,954875284611965060),(477,1026932878649892996),(478,1026937826452086931),(479,70126110207823037634510980),(481,3579060206902842753046),(488,12027664488512367419398),(492,122060220784775),(493,113263121064070),(494,117661570228358),(496,107602810669858705757347881),(497,819747495520755752),(500,1616852743728062486),(503,4169419075902132117542),(504,110512261300374),(506,9076847541189870796937),(507,549499631839928358),(510,2028456387624332944247161029427220),(518,15053020595190753755202),(520,923326993851793540),(522,10134519862),(523,932334193106534532),(525,62128715915337),(526,986377388634980484),(527,2150158273188931589491075288940550),(528,138003139313814),(531,1585320401457225760),(532,30528992889953937791459348),(533,131951194325124),(535,30528587007536722740682793),(537,126034501605920164077404172),(543,8892375591354717569198),(545,76473450452703651844030626),(546,508958439301898281),(547,130303671771268),(548,108207937653510903764017262),(550,77682819007702244307476644),(551,1477232909882040388),(552,4259929636046356571904250721163467710878253122),(554,2398346975800010866708),(555,508954591950872624),(556,136905708085417),(557,129661352860747545828704270),(561,9445746389467654258838),(562,131955690709104),(566,72542928297885186056970281),(579,4021840609816753848364),(586,8892375591354986168456),(587,8043721778971679006760),(593,4169459609949992132625),(601,7600959387707968512150),(603,14905446628856175190060),(607,1108009218089869447),(611,9335047913926496157736),(613,9335083925129450070164),(621,117111478468741),(624,14094924823110485524518),(626,9335137994716411928752),(627,1540298698364862486),(628,1121518367436087494),(629,7933050320630171631750),(632,122060220711062),(635,1013428127551529110),(638,262470492037476332793527459884),(639,34155622684767196247490577),(640,1891562427138105370),(642,9298167936577825177748),(645,1108003719927685270),(646,9335174023513430990996),(647,41542878107970445532528149560772698246),(652,34156213124710336557350944),(663,12987016787982040137745),(664,138553499295956),(666,136905372541121),(668,120960574595205),(676,1108009218089869462),(683,123709958095056),(686,9335169514964389724224),(688,1720437186572705854),(694,1612398075388026921),(695,9335178524913900683425),(696,11363865441279261712425),(698,549710364585107080298173374614),(702,1860048772672184361),(707,1868003),(710,9335173998220837388328),(712,102770058275970783923052564),(714,9335065917328211648672),(715,262470492295739760873408970758),(717,116010624778388),(723,1544773159256252454),(724,10920972430230577029128),(728,34156213174251582665654304),(729,1441205211435089980),(743,14094280846850437333102),(749,1724939136999809097),(750,87970997739655),(751,117108726890629),(752,1013402285940146216),(756,4132561619849797025836),(757,1639371844329504817),(758,13577312605488041173069),(760,135252212474006),(761,1085493417432424617),(762,8620303889249988219704705376944194),(763,9335137974922249576610),(767,1139547611433148617),(768,1135039063399170220),(777,8892375591354985980069),(778,16040706222),(780,32039670540121858879045636),(781,80273342496881),(785,10067443745),(789,1121502422369714326),(790,9187586566722747695313),(791,4169387533111883374633),(793,1860087259002028119),(798,15238595925285077114912),(799,1153045214430617760),(814,3925084980185476507737997389529068100477354016),(818,11400542731354994188292),(822,495451488509157417),(833,9445818459157327061168),(834,18777495616068099833321414528212647968),(835,1153045214095057056),(836,4132561606655657517102),(837,1153045214363558048),(845,11806425167262682431505),(846,1387155418836820021),(847,15101255878),(849,8191286718314249896081),(851,76473745681695617137934504),(861,15385039471619370197028),(867,118207298977924),(868,1661864000788856880),(869,227056735207462),(870,70126147137343280272277672),(872,1823994134176776196),(873,3318039),(874,1842008532686258180),(875,48664761806122536823029828),(876,1139534415615606868),(877,1139516821416157346),(878,3468379739160842674198),(879,14899929286),(880,227055459876915),(881,13577312605488510509093),(882,1139547059999383758),(883,3318025),(884,3350793),(885,3318031),(886,76473745587109028571832501),(887,3514641),(888,3547409),(889,9335178530960543686844),(890,16912670852),(891,3186967),(892,1860038328989589542),(893,1153060608666992819),(894,3514653),(895,3547421),(897,9445872504553489522901),(899,3726625139097782788116),(900,74659729681894429093699748),(904,3481897),(906,3547433),(907,999917328870719671),(908,14942340130748496445506),(909,1783483730447679532),(910,1819512527466643500),(911,1842030525603495980),(912,136353737269397),(914,48362567078052397775659044),(917,3547445),(918,1400645875143065608),(920,3137847),(923,3547447),(924,212949263467218831024366600196),(930,3547457),(931,9335174032859481047208),(932,136903426236500),(933,9335183041157240832201),(935,122060220809399),(936,16643711061),(941,3481929),(942,881501563282706316697627066372),(943,1860048774819668009),(944,51509734935509093791522631834990166022),(945,1008885487811174433),(946,756685010740740136),(947,1026900988382969956),(948,900800198816596040),(949,1612350795582988361),(950,864771401797632064),(951,2292174757820554659470667164401696),(955,3514709),(959,555404300915976843947222932127814867558466),(961,1031441426817859781),(963,138548264091780),(965,732933046702085116059212627976),(970,1121531563320287401),(971,963850593599782998),(974,15385071001765033975876),(975,3481957),(976,9445872513347166314664),(980,3449191),(981,3481959),(984,71335072983978957723697293),(985,16644235396),(986,32946918338680239438708780),(987,136905372737719),(991,3481969),(992,819735405523927094),(995,1819512527936528430),(996,1008886589873487968),(997,16711901399),(998,12986944728737795022865),(999,93699942342885267871350839),(1000,968389380887953576),(1001,227056735010878),(1002,1819512527668027438),(1003,1724940787072729168),(1004,87970863521927),(1010,1720437186371412047),(1011,76472860084835697019748486),(1013,14430027871),(1016,8412620620654405927060),(1017,68010121088617062100770900),(1023,29319919527907518755242016),(1027,34897455082217745690162754203988483545722649952300),(1029,9445872500153832145056),(1030,14429986952),(1031,1153054010859307153),(1032,170981642190886),(1033,1139534415213011092),(1034,140752589545673),(1035,1031444175731146949),(1036,15101190279),(1038,76171440408285519812329668),(1039,118209782218887),(1040,1153060607929049303),(1042,1153027619291398205),(1044,3579060199205053571094),(1046,197370525392990),(1047,117112082866309),(1048,12986944723789791436832),(1049,963869836059918422),(1050,13134536697925339521029),(1051,125359158239381),(1052,100615448461398),(1053,1121518367436087446),(1055,99515802632276),(1057,118210990055445),(1061,136354073264332),(1068,210014103412795),(1072,13208976764344592089171),(1074,950370033166598281),(1075,1085493419378811013),(1076,69288281160257858801222583374918000706),(1077,12544222866021097775177),(1078,1585320401323024457),(1079,194071386374182),(1080,56494339984085082871243868794341441542),(1081,117112082342021),(1082,1657386791655301168),(1083,508966138299318320),(1087,1107986125795016852),(1088,887309742778802308),(1095,11806425149670295044137),(1100,136351724003460),(1107,767612286896954306927079505956),(1111,626472923960237088608437010486),(1112,12101501001654058950673),(1114,76171218997795045942567060),(1116,1819512527936544812),(1118,77380587633869427754893516),(1119,911191574073109562025365282864),(1120,4442283510990026350577335271522436),(1121,1932095923027591238),(1122,9298280541413258748096),(1124,1153060607123661005),(1126,136349240836228),(1128,959359089606967336),(1134,9187478468785342161058),(1142,11806353092075787198481),(1149,1720571877820776510),(1155,9335097462319832735945),(1160,1139528367697362984),(1165,13208692997978602389567),(1167,58488303714312155546491362517404975136),(1169,196820836663334),(1173,1540282755446358089),(1174,1540284404713799759),(1175,1107989974220185750),(1176,1540282755446382614),(1177,210013029818430),(1178,3416421),(1179,3023205),(1180,3383639),(1181,15237433991081509568534),(1182,3383607),(1183,3456759802112509794809503356636015011421011972),(1184,210014909112382),(1185,8892344063958369771656),(1186,1589824000480477237),(1188,1080969473349263401),(1189,959380530956247174),(1190,8302030245798761267240),(1192,3383679),(1193,116558367064148),(1194,959382182840926341),(1195,9113718510239037694120),(1196,963850594338021462),(1198,176478999003198),(1199,1153058410315161801),(1200,1067469667436363860),(1201,9335034403677772824780),(1203,9335174030108284944436),(1204,1153060609405583580),(1206,106115691282594),(1207,12953239688),(1208,1612350795784314959),(1209,120960574963893),(1210,140754200109225),(1211,5192923331761425220952177470046368),(1212,136354543165644),(1213,34155622684767196247621664),(1214,9187527987483609169974),(1215,762648444787428042337946083369),(1216,1008924524165496928),(1217,29319919505397767626555414),(1218,4501501003276764282912),(1219,4501514514075646296096),(1220,1153060605781156002),(1221,4501428928088392564768),(1222,136352931922057),(1223,1855536379099480096),(1224,2150175606465544500002193808932908),(1225,756683909819277361),(1226,633901773896032260549343879209),(1227,3579060203603771187241),(1228,103366241058949),(1229,3416405),(1230,50476822428522916119846953),(1231,1008923424519667808),(1232,8707894651363880632489),(1233,170981440921638),(1234,3514721),(1235,1720571877820973094),(1236,1445708813008764960),(1237,1139547611097506012),(1238,250083535267882063511752671273),(1239,15827743316089871400992),(1240,15237834846085579464777),(1241,2941237),(1242,11437373169107428777991),(1243,25692699239112873404039188),(1244,135255031472338),(1245,14094852763866106617878),(1246,13209309964186497179680),(1247,1139543211977121952),(1248,1013427028241260745),(1249,139104395993301),(1250,122060220735623),(1251,1720442134173589559),(1252,3137857),(1253,4058707070319363227680),(1254,1139534413736353954),(1255,19647332212727234408218646),(1256,140754200436937),(1257,135802303979668),(1258,869296994543542434),(1259,990909029768831124),(1260,8458527442285725207711897794977828),(1261,32038969464754120205443078),(1262,15200626083972602404881),(1263,9445818456959310438560),(1264,210014103650355),(1265,900801844728102964),(1266,4169459608299785142320),(1267,454896551404675113),(1268,3615953696699328020502),(1269,16712007863),(1270,136902688039081),(1271,136349441753140),(1272,55314259498235987858104356),(1273,140750441906352),(1274,8855446084306689687696),(1275,1080945831702069300),(1276,262470492037476332793191841836),(1277,17181909207),(1278,9076622340864785694855),(1279,17181909175),(1280,117110606307475),(1281,7933005284632488460420),(1282,1107986125593690175),(1283,851279296895164548),(1285,120960709206164),(1286,5111761501465225093724939937620132),(1287,9335137994716479037604),(1288,116561655029832),(1289,1603340847750488137),(1290,11363649245956488470569),(1291,210014304976958),(1292,70126110207819738898301060),(1293,51177428023221085646273462404129300486),(1294,3416373),(1295,1153058408100176040),(1296,139102919499972),(1297,616566985794377865346520776836),(1298,1400675013140848681),(1299,30528992889958886600376340),(1300,1108003719927636103),(1301,1117016417277452433),(1302,619044981234851520566003335322),(1303,19647258416744840498020384),(1304,29319845709414273399390228),(1305,1441187619047546897),(1306,963858837386477632),(1307,123709488218312),(1308,13208323668172058583081),(1309,4543789646985258791548578461524104),(1310,1153060607592603709),(1311,1031448024156020871),(1312,8597142120531425009812),(1313,3383655),(1314,1589824000480518197),(1315,210013231210558),(1316,77380587593335931865440464),(1317,116010759012502),(1318,210013029646387),(1319,7010483406423381401742),(1320,9445872500154973159629),(1321,15384967400829514850324),(1322,13577312605486631624745),(1323,8560158544446727987336),(1324,864791188107345973),(1325,11806353092076122742801),(1326,1396146124611723286),(1327,10134519894),(1328,968374537145335958),(1329,436896998315532308),(1330,2398346975799809458208),(1331,279804976653788186213557207060),(1332,1441205211435073591),(1333,2398346975800010735636),(1334,9482747967847440818229),(1335,110510986133649),(1336,7464206541841842960501515414257708),(1337,110511657238673),(1338,1121531563320582337),(1339,1396151622304153638),(1340,3579060210200840953878),(1341,139104865665236),(1342,2398346975800010784800),(1343,292764215905927200),(1344,8043748802220925706402),(1345,959377233696587923),(1346,9126993941),(1347,279807697917532493240246542368),(1348,3210062261838185570326),(1349,8302025743298712567953),(1350,8449626716386238996644),(1351,3578961114515559039014),(1352,1540284404713799750),(1355,74356059173766546995822742),(1356,1010265461698437987236542169120),(1357,3449161),(1358,29319845686892427106353184),(1359,29319845686892427106058248),(1360,29319919473868721944264712),(1361,4501428926438655279142),(1362,65894242622850078675615876),(1363,9445872500154369171649),(1364,131406069620886),(1365,1139547611097391305),(1366,1139514621721690274),(1367,3449129),(1368,1661854653530554376),(1369,70126110207819734737518663),(1370,1387141674270367780),(1371,3726548576804404535316),(1372,100617461989524),(1373,15237433991082717667369),(1374,1855529780083335218),(1375,1589804757013643302),(1376,3468280652822214918176),(1377,136905372770529),(1379,1396149973036736550),(1380,1603336997244936233),(1381,4501442454832206561312),(1382,1157563658807279681),(1383,14647106643980540108804),(1384,3514711),(1385,1153027619626958993),(1386,8449613206687674122437),(1387,1396151622304178214),(1388,29319919527918515347685393),(1390,3726625144595475243049),(1391,9150404762425725722646),(1392,13134568224770857803817),(1394,1531274456545656883),(1395,8412616123095850721344),(1397,3578961118363849736228),(1398,19647332235247982129446932),(1399,28412966863738020437475350),(1400,3514697),(1401,1153054010859290769),(1402,12544240884268099321929),(1403,1540278906215882774),(1404,9335137974922786513058),(1405,1531305793096949828),(1406,103366375415972),(1407,12986944727637813633041),(1408,8117526769664624165012),(1409,12101573072442572193800),(1410,1585320400316342304),(1411,29319845686892426971840520),(1412,1121514518138241171),(1414,89466414285207456702578724),(1415,15100878983),(1416,279804977834523939713378205728),(1417,8560320698774204096645),(1418,3579051200253008281620),(1419,279803768724205352552310767636),(1420,89464680070542517336350758),(1421,3726548577903312142344),(1422,99517749108884),(1423,732915817959602118987337768996),(1424,900799097895395409),(1425,1878051627853185044),(1426,8560284658432313163912),(1428,34155880939179279103819796),(1429,547234182496469370972278947974),(1431,227060359241822),(1432,1531305793432494162),(1433,11474329724142641127465),(1434,1108002618603905186),(1435,136905372737705),(1436,9482761492949235933329),(1439,7464206541841843005539712053641282),(1440,1585329197751713869),(1441,1031445275242299525),(1442,963862685744357416),(1443,29319845686888028522807328),(1444,1441187617906696224),(1445,4868332964281059952614886513688712),(1446,9187528003976283455560),(1448,3579060210201847570449),(1449,10067517576),(1450,13490110609),(1451,1396198901304148006),(1452,18777495598732707710884519303411277865),(1454,927845989125062799),(1457,96718234826099057001496593),(1459,1013430876867526816),(1460,210014304952407),(1461,8302025743298712887456),(1462,118211795779732),(1463,12953510024),(1464,1441240395807178812),(1465,136901949841586),(1467,196819964026950),(1468,1031441426616492201),(1471,9445872513349582291125),(1472,1153060604975915181),(1473,76473118411317473239965865),(1474,210014909112414),(1475,197369921257534),(1476,65894242622850079749456006),(1477,1108009218089869510),(1478,71335183677961894102401192),(1479,9150584977888808198276),(1483,1139528917520589001),(1486,122603130511433),(1490,990909028157915284),(1498,1139547060267884750),(1499,1860048774350053438),(1500,11208491143),(1501,99517749002373),(1502,8707894651364685815941),(1503,4058720597062372016160),(1504,202317723697200),(1509,6247244631740855145399419461246982),(1511,1153060609605869629),(1514,9445818439364976591008),(1515,141304224686144),(1516,1153045214095081632),(1518,9445818456958974943392),(1519,5192923330849602026309139600678953),(1520,10738647173),(1521,1153027620096721041),(1522,8855337980865685413952),(1523,633901773896608793328585293984),(1525,9335137974922383736992),(1527,1112516666678870180),(1529,131955623321684),(1530,1080981571735781447),(1531,8117526758669507674244),(1532,117112082825397),(1533,124807187701924),(1534,124806717800596),(1535,118211795779765),(1537,1013430327111630998),(1540,9335178533710396661980),(1541,1031423832416747653),(1542,1107986125795221654),(1544,196819964174374),(1545,34155622684767196247564320),(1546,138553499295951),(1551,1080943079768596521),(1553,999899734335553686),(1559,70126110207819738898407560),(1560,1135039057156775977),(1562,6494006103054195196039),(1563,139104932602039),(1564,9445746381770133438626),(1566,495449841389256742),(1567,1139534415078768788),(1568,1139516821281816738),(1571,135803981529221),(1574,12282232980),(1577,1135032463845400645),(1578,1121500773102297238),(1580,16712007895),(1581,136905372737737),(1582,824258248953725061),(1583,9445818456959444811983),(1584,123314344747336099095494722),(1585,5192923331761425261497770068058322),(1586,824251100920053800),(1591,126037453485803870320500809),(1592,103366241173637),(1593,1026924081684324520),(1595,13577312605487772336145),(1596,12101573072442572177416),(1597,11806353092076256960529),(1599,77380587620358628872519861),(1600,262463237744544753136515039236),(1603,869296994543485073),(1604,1612350795784052777),(1605,123314603042287727034376258),(1608,1612349146516611113),(1610,11806425149670160670752),(1615,436899197338763296),(1618,1117010918041362486),(1620,193520556793888),(1623,29319919527918514005606420),(1624,106115624304816),(1627,1612342547366469673),(1628,7674777890300112208007),(1629,1139527817807634633),(1630,990909030104211589),(1631,136354408882380),(1632,9335169512216416821431),(1633,196820165500998),(1637,118211393142934),(1638,136353871487108),(1639,210014908588079),(1648,195720318328900),(1651,25636462686),(1652,210013029621815),(1653,107606942186589563183054925),(1657,108312969494662),(1658,77380587620352029118341288),(1659,1333088032240345093),(1664,118207567093831),(1666,210014103388219),(1667,19647332235249081641074710),(1670,14905446628855839596585),(1671,981902380337037398),(1673,19647332181198188725927944),(1674,136353669718109),(1675,136905372475561),(1676,1139540462862303419),(1678,1117010918779699332),(1679,138553096519884),(1681,30528992813381748808515604),(1682,13134536697922923634724),(1683,13208868674100882423846),(1684,1117025213370474697),(1685,8412674679794329354372),(1686,1657386792527601711),(1688,9445872508951535780027),(1689,7010555477762455486575),(1691,1616826354777866278),(1692,14942340134597927993410),(1694,423372453793161254),(1700,13614134027244725207072),(1701,1108003719927685321),(1703,2398324453952777879560),(1704,29319919527918515347783700),(1710,1396151622304153647),(1713,136903627710633),(1717,1153045213558153376),(1718,139104933036257),(1720,905315894816047144),(1721,110513066606725),(1722,139104932864183),(1723,1139534415078654100),(1724,9445872513900143747292),(1729,1616828004045307942),(1732,29319919505397767827881992),(1733,29319919527919614859411478),(1734,1107986125593673863),(1736,15089819494550180372486),(1739,99516540919941),(1740,139104933036225),(1741,139104933036273),(1742,118209782030471),(1743,13577312604388260708369),(1745,136905708314825),(1746,74356870952117275618099334),(1747,9076766473647127969926),(1748,1612349146315546697),(1749,10738532487),(1750,1187975),(1753,34156213124709237045723168),(1754,118208238592135),(1755,66796730625444760787353622),(1757,10738630791),(1758,8412530547011919970436),(1759,9335178527112722612397),(1761,136901480038575),(1762,1153058410315260133),(1763,1108003720128938134),(1764,1139547611433148645),(1766,1540282755446284310),(1769,93702007797182400056147986),(1771,4058725100662469214230),(1772,1612349146516873289),(1773,120960709206212),(1774,116560313360519),(1777,1031445275242807497),(1778,8560253131035562279046),(1779,1855527031841275912),(1784,12544240884268099248148),(1785,195720318328868),(1786,138549807693961),(1789,1396151622304178198),(1790,869298093988085922),(1791,120960574963845),(1793,11363937476332505939988),(1794,135254830145746),(1796,1013429776953188487),(1797,887312492832915590),(1800,140752589668572),(1803,1441205211435032629),(1804,1013431976714698897),(1805,2150175607069896720337864199553028),(1809,139104932995273),(1810,1387155418836803634),(1811,12953239700),(1814,12953223304),(1815,110512261218452),(1816,123709488177287),(1817,7933032307332180639879),(1820,135803981824148),(1821,122060220711095),(1824,123708011364500),(1829,92918800089233),(1831,125908377215123),(1832,1153027619291398207),(1835,139104932995287),(1836,1080994217999245484),(1839,3726665689087957319702),(1840,9335137996365948010660),(1841,9076766473645383286951),(1842,34156213174253781957345348),(1843,140754200436965),(1845,1031445275242733716),(1846,1031445275242733749),(1848,17614319690372888063741565640026431525),(1850,9076798003793328914582),(1851,936859236700815493),(1853,1396163716931960851),(1854,29318849481640505531318292),(1855,120960709206197),(1856,13577312605486161862673),(1857,135254628819094),(1858,29319661241959791200616470),(1860,1107986124788383891),(1861,70126147096801536703266948),(1862,110511657238663),(1863,110513200824455),(1864,9335137994716412084412),(1865,118209648001171),(1866,7932955736241568268438),(1867,122060220457095),(1868,136349106315297),(1870,1139547611433148648),(1871,117110136520868),(1872,13221675141),(1874,122060220833975),(1875,15100706952),(1879,13134536697925339783204),(1880,123155436830816),(1881,1108003718115508390),(1886,139104932864215),(1888,122060220211335),(1889,1139534415213011125),(1891,210014103625815),(1892,210021687181425),(1893,1121523864859746468),(1894,139104932995241),(1895,1031430430090764457),(1897,761196308023378055),(1898,135802303979684),(1899,1333140808999944228),(1901,74356280534697629862477956),(1903,17181909203),(1906,1139547611097530583),(1907,1157562007659872340),(1908,1139547611097129129),(1911,8412679160296561352741),(1915,1135017066924613713),(1918,89467521238471766490513416),(1920,508962289538809894),(1921,999917327058518166),(1925,13577312605487772540976),(1926,136904567087273),(1927,1720435537305329726),(1929,262470492037476332790507159556),(1931,1657439573716639854),(1933,11363649242107862130708),(1936,118211661512887),(1938,119687567288493311217205314),(1941,139104932995255),(1942,120960574890117),(1946,117110606307488),(1947,10738622600),(1948,1396149973036736553),(1949,1657386791789469744),(1953,136904567349449),(1955,140754200338633),(1957,1612350795784314953),(1959,118210252169382),(1961,3726656681889508171817),(1962,454893802491346985),(1967,117108727005331),(1968,118209782218888),(1970,13490380945),(1971,1396161518579933222),(1976,1139534415213011077),(1979,1720442135247331383),(1983,10773132750418941878293),(1984,136905708314793),(1985,15089914069593136472110),(1986,1860038328989589566),(1987,1445707163271503934),(1988,11363649248705133223956),(1990,4169356013962476527624),(1991,1135017616814973060),(1992,9298064336190518141060),(1996,14094924861596077269086),(2001,1139534413736353968),(2003,11363487112520941248532),(2004,243207025469734916),(2006,1720437186371239983),(2009,49183585957740771079483117211096236036),(2011,1387137825308483604),(2015,122113314174702019414458412),(2016,1612349144436236329),(2017,1134990129024237622),(2019,15100993684),(2031,1657386790648553513),(2032,14905446628856040955950),(2036,981897982156013608),(2039,8191336241416805433486),(2043,195719848296484),(2056,1720442135448633391),(2057,140754200338601),(2059,1139534413736255650),(2061,596741507091464576815783280772),(2067,1878056575655624781),(2069,1139543209829392546),(2075,1085498915863208110),(2076,14610298722576773791788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695528 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6dc1928e851219 0x3ce46ae83388743 0x9c29a872f115a 0x62c256821711c6) (w 0x233c1d080ed030e 0xabc494818d1242 0x3ce41a1893e804f 0x6340c382af1242)) (q (w 0x24aa19cc8cf0316 0x266c568886b1e4a 0x9c19c872f0e6a 0x24841d080ed159e) (w 0x24341578217119e 0x9e0c584ad064a 0xf1c471862d07fd 0x2fbc2c185af0782))) (q (q (w 0x13141ca85a10b4a 0x1eac568892d18c2 0x1cbc39987351336 0x9c0688d910672) (w 0x6140c689170b6a 0x249c49488cf1242 0x85c42f81b70596 0xc94486887b055e)) (q (w 0x386c37c4027895a 0x862165c39d072e 0xb2c0ee83fd003e 0x1c8c3938a430e22) (w 0x248406b89b705a2 0x85c42f81b7119e 0xc94486887b055e 0xff210bc027095a)))) (q (q (q (w 0x39ec0688a891666 0x6dc013821701da 0x9e43d82af10be 0x163c0ed806f0bd5) (w 0xbb4121871d0312 0xad439b87ab0da2 0x2bbc3c28781056e 0x233c49086dd1262)) (q (w 0x1dc4675870b036e 0x217c3cd8835095a 0x62469240d18b0a 0x85e490823f2072) (w 0x62425b896f1159 0x85c0ef81db00be 0x161442f81b71242 0x6263cd870b122e))) (q (q (w 0xaf410bc07d1f1d 0x238c15ac7f1023e 0x2b3c3688189051e 0x20d446780eb01da) (w 0x2cc42c2885f0f36 0x243401389170ee2 0x10a0c4c4ad064a 0x62457780d1056e)) (q (w 0x20d40db84ad119e 0x245c2c2885f0f36 0xf3c07789e88087 0x36b456c880481a3) (w 0x32c07080db0f0e 0x3ac47182b50a36 0x9c021893b0df2 0x6dc48b858501a2))))) (q (q (q (q (w 0x12b4192890d10be 0x25bc7c8811c8087 0x32c53140d182c2 0x344a0c4c325121a) (w 0x17c0aa828f84ee 0x29bc08f811d100a 0x344456833f0312 0x16ec33a86531626)) (q (w 0x9c494885f036e 0x2432021c0eb0086 0x3461e383250612 0x249c77b86b715a5) (w 0x46402f8b0307d6 0x2cc406888ad02c2 0xf1c37c87550ee2 0x2104075804311c6))) (q (q (w 0x6dc192890d095a 0x9e013892910be 0x9c42f86dd11c5 0x14d44d389268087) (w 0x217c0db8043115a 0x1f843c087ab1252 0x29e4013893115a2 0x14fc192890d004e)) (q (w 0x1e1a013c325121a 0x10e0e38a3b00ee 0x8bc1198c350395 0xd3417981650086) (w 0xb04494832509be 0x9c44a82bf190e 0x2254494862b1082 0x12145a84043804e)))) (q (q (q (w 0x24344938043100a 0x9c44a80fd064a 0xae41a68b728087 0x10a068c92900f2) (w 0x9c44a80d102c2 0xd544714043915a 0x217c192890d0a6a 0x19a40218a75122e)) (q (w 0x22b44948027112a 0x183c28988688087 0x24ac1bb8f530efa 0x233c2da89170b0a) (w 0x185c42f8929095a 0x19d4192890d0a7e 0x9c44a866911c6 0x170433a40d19252))) (q (q (w 0x9c44a866901a2 0x27fc49440d19252 0xd5c3608027112a 0x9e19280d10086) (w 0x9a021c09b11c5 0x1fc2013c921047a 0x195c0ce820d0dea 0x22d433a8ecb0caa)) (q (w 0x34603f81e50b86 0x238a0c4c6c112e9 0x34449381890542 0x24340f288ad02b6) (w 0x24a401388f300fe 0x21cc3318bba81a3 0x47409181898dea 0x40c07c8786841b)))))) (q (q (q (q (q (w 0x3a9c0c4811c845f 0x62648680e502c6 0x85a106c0e50419 0x39408f8e2f1506) (w 0x29c3758090842f 0x1d143788c7b067a 0x260c2b483c90f32 0x14fc03583c304ee)) (q (w 0x22b449088e31dee 0x2cac2824091900a 0x24479683b1182a 0x57c0aa81890ab2) (w 0x1bd408b80fb01d6 0x34442f80fd112a 0x58407280ff1202 0x265c4714091841a))) (q (q (w 0x22b40488189042e 0x394068885f02c2 0x19a449440d1841a 0x21040688895166a) (w 0x47c10b81b481a3 0xc3c2818c150122 0x3940c485590972 0x24606889011cfe)) (q (w 0xae407080db1db5 0x45e0af87d881a3 0x9c48080ff1c5d 0x20120c4c09111e6) (w 0x181448688ad0946 0x249c0b181611b5a 0xf5c278853707e2 0x38411780db0f0e)))) (q (q (q (w 0x24447980271202 0x11bc1ca80e8836b 0x243420384050a36 0x21c0da89430b8a) (w 0xf5c27885370196 0x38411780db0f0e 0x24447980271202 0x5d411740e98312)) (q (w 0x170c3608161023a 0x24a403f8c5913f6 0x24447980271202 0x249c6298b1682eb) (w 0x24342e185bd0a36 0x9c480807f18b2 0x3a4471809111e6 0x55449481750196))) (q (q (w 0x12bc258859681d3 0x37d407481208313 0x5d407080db045e 0x24447980271202) (w 0x133c0c484c881d3 0x6260818e8c82eb 0x23ca0dac2b914c1 0x12ac6a8420d8a36)) (q (w 0x146c27a853702b2 0x1c40278ec1100a 0x47409080cb0656 0x24a403f890d0cce) (w 0x24447980271202 0x23cc013890101fe 0x16a428c42178122 0x16d429b89271862))))) (q (q (q (q (w 0xf04629871509e2 0x15ac54f8b070f32 0x57c4028ef700d6 0x554074885f0a36) (w 0x316403f890d042e 0x24447980271202 0x240449480ff11c6 0x8be04888f3004e)) (q (w 0x17044fd807f1599 0x9c4808c59045e 0x8ce494809111e6 0x146c3028c311b65) (w 0x217c11988ad02d6 0x243410b815501d2 0x8bc2e0892700fe 0x23cc013890118b2))) (q (q (w 0x2012074c9290122 0x249c07484851672 0x243410b822f0b82 0x24a44fd8c5900fe) (w 0x24447980271202 0x3a60b58a728123 0x85e30481b30b59 0x18f2117c2970515)) (q (w 0x8ce39d8743134a 0x2a7211ec99b10e1 0x15a2145c471078a 0x15d40e5429788e2) (w 0xbcc61184f900a6 0xd340a8866b1e42 0x8dc22342b58222 0x27e427e90108597)))) (q (q (q (w 0x1e603c88788613 0x1e5a02ac46900a9 0x36b452f811d01b6 0x32187c1611b2e) (w 0x2b421d84a508be 0x3604980710166 0xc9619686ad06f9 0xa561448c730529)) (q (w 0x5bc1968fa30b2a 0xa6c19682948657 0xcb435889f3052b 0x20e4497429b904e) (w 0x1abc524433986d6 0x1cdc38a88a686ab 0x3b3c03c41b18362 0x148c2958d0e86ef))) (q (q (w 0xe9e19680788743 0x1a6c1f8815f0ff1 0x1aac17488f501d6 0x1f7c4a089010c8e) (w 0xba619f87410e66 0xf040fc8f17080d 0x1efc2d68cc3035e 0x25d42e382e90f56)) (q (w 0xcfc3368851010e 0x2942174c5850c0a 0x195443f43c38d5e 0x24cc3f284fc8793) (w 0x2960528b8487fb 0x30fc7b880dd0855 0xae474f443b8972 0x11ee61b88e2888f))))))) (q (q (q (q (q (q (w 0x3d54130882513cd 0xcdc5128ac6891f 0x9844f3831506f6 0x21341bdc1b71eaa) (w 0x1e43d088e2894b 0x16d446c85c3094a 0x11ec44186b70cee 0xdec42d447b91be)) (q (w 0x14d47a389751226 0x129603a8daa86f7 0x22441bd86ad124d 0x10aa1bdc47b0a6a) (w 0x12de25284ad81ea 0xcb43568b7f18fd 0xdec03c89271b32 0xf721bdc47b0a6a))) (q (q (w 0x249a27cc401182a 0x11ec29a837b186e 0x240401388f286f7 0xcb414a838088f7) (w 0x141612a81ce852b 0x144e32090370c71 0x14fc6c586451595 0x15d61bd89248a97)) (q (w 0x10aa2cac52713ad 0x165e6b98e930312 0x382c5b645a982c2 0xb0426087d08b5b) (w 0x6241f88be10856 0x12c17943f1820a 0x24403c404b809a 0x17ae01484168b5f)))) (q (q (q (w 0x2082304c05902a1 0x1fc486462b8d56 0x193e00088f48c5b 0x3fa2013c001004d) (w 0x28744ec467f8936 0x35d403f46cf831a 0x24619680908dbb 0xac418b833b1359)) (q (w 0x10a43248114862f 0x22b208ac39b031a 0x348a196c6b70d52 0x472214c2af031a) (w 0x9f40f344ad895a 0x8c066800283cf 0x39f2011caeb15da 0x37ea375c0d714da))) (q (q (w 0x14dc07586a50e62 0x1bd619f84ef09ea 0x1c3e0ad8a450ad5 0x1e2327c64f11cd) (w 0x3894474473198e2 0x14a418385808e6b 0x1b1e3638962860f 0x14a40058011002a)) (q (w 0x36d421547438a56 0x6c44da8bca8eb3 0xb8c06187370e56 0x1e20d8c18d055e) (w 0x1aec3ab45ad8b5a 0x3fc66547739162 0x36b46cb84ac8ef7 0x1a447444ad82be))))) (q (q (q (q (w 0x3fc08f477d8002 0x163c23e8e708f03 0x33a410886430c4e 0x24d43df8a47138e) (w 0x1754306860b12a2 0x272c39d873d0e82 0x9e417180c306ca 0x2c52305c15b067e)) (q (w 0x38245c4478582b6 0x2a923d2c4930912 0x198c6de47d18016 0x14e42cd47d99a56) (w 0xe923f2ccbd01ce 0x227a1d2c0150022 0x20023fec89d0002 0x443e841eb83d6))) (q (q (w 0x206e4cd81748fa3 0x2096292852d0749 0x189a41ac4930749 0x2352212cae1084a) (w 0x8d475e88d30002 0x1aac4ba884180fe 0x1aac337486380fe 0x22b462c87fc90d3)) (q (w 0x21c40648718b8e 0x25d4356847b10e7 0x644113487190e2 0x1142113c2750bce) (w 0x25443df85610bda 0x181439187271486 0x268c56b44518b0a 0xa9400082e88ac3)))) (q (q (q (w 0x25d43608d6313da 0x21c41ab861710c6 0x136432a867490f3 0x2e2a43dc3af0b76) (w 0x431648a78cce 0xd4c0e548b18ab2 0x1d9416082f705f2 0xec46f248b598ca)) (q (w 0x24b65ce885a919f 0x1a04292850f09ad 0x1f8c3d788fa8a1f 0x2e340bb859e91f7) (w 0x24c66e285b50ca6 0x1a4499c9fb10a1 0x162442f83df0d6e 0x244249dc61706f6))) (q (q (w 0x217c35b893b13f6 0x1184263830c9277 0x17bc14486410c72 0x24ec42a85b51356) (w 0xf7c35b880910be 0x1d92230c61706f6 0x22479b493b9bfe 0x253424888190c36)) (q (w 0x135249fc57b0afe 0x251e4a68943902e 0x311c4a38551127d 0x1a2c32a86770b9a) (w 0x216c458884f0ce6 0xf7c0b486b908c2 0x199c35c8672927f 0x217a49fc93f10a2)))))) (q (q (q (q (q (w 0x5a46b5857b060a 0xc1635c893f109a 0xc142a7891110bd 0x1a2c12c8fe8860b) (w 0x24fc4268d6b060a 0xdd20b4c6b902d2 0x287c03c43058826 0x104e79a807886eb)) (q (w 0xe8e1d181931a45 0x213249fc33510bd 0x288418283af0136 0x3b7c65d430590b6) (w 0xc147f4809b109a 0x214c230885b104a 0x244442886ad02d2 0x22f2182c85f127e))) (q (q (w 0x19cc32886551bc6 0x216c04d884d10be 0x251e3228984917b 0x134c1fdc3fb1c59) (w 0x22f433b809b109a 0x216c4888305081e 0x214c49f885108c2 0x253642f86ad02d2)) (q (w 0x3c3c76385ed09f9 0x25443df82cf043a 0x1e343c9872b126a 0x1fa429787990f1e) (w 0x1d41ea8401092e 0x215c42480cb11a2 0x14fc2258419055e 0x87471c8d98843b)))) (q (q (q (w 0x25347a388550b0a 0x26c42688bd0a22 0x214c230885b0c0a 0x1ab43d0807902d2) (w 0x21444888c37108a 0xc14207885f127e 0x87607f8e2682d3 0xdf2182c3d30ef5)) (q (w 0x2172230c37f15f2 0xf4c719449782d2 0x179c371858e8f43 0x1b361d786cc8b1f) (w 0xf0a371c97300f1 0x56c42343c38932 0x16c275449982d2 0x4143a78f0309e2))) (q (q (w 0x22f629e829689d7 0x24fe3e583051fd1 0x3fa24a6cc5500f1 0xaf403c494f8aaa) (w 0x19d42cc8dbc857b 0x25cc26e86550cc6 0x166603c8ba50fca 0x256e3068ccf0c49)) (q (w 0x1b624b1c16117a9 0x126c3f94965902a 0x6660cc80788fe7 0x1e216cc2d900f1) (w 0x24bc03c42dd85ba 0xb6e16d8078925f 0x1e2072c0e500f1 0xb8403c42df85be))))) (q (q (q (q (w 0x36e06d807885c3 0x1e2070c0e100f1 0x67403c40e781ce 0xae615c8078833b) (w 0x1e215dc2bb00f1 0x67c03c43298652 0x68e0d18078833f 0x6a20d3c1a700f1)) (q (w 0xb140d641a9858a 0xcc61988078835b 0x1e24b5ca5700f1 0x2ae403c497395fa) (w 0x26165fc80789307 0x1e24d1cbff00f1 0x2c7403c49a79702 0x26de5568078935b))) (q (q (w 0x1e243fc87f00f1 0x2eec03c49c7981a 0x2766605807893af 0x1e24f4cbfb00f1) (w 0x329403c49f397fa 0x287e5fb80789413 0x1e21dec3bd00f1 0x33d403c4a3b95a6)) (q (w 0x29466b980789493 0x1e252bce6d00f1 0x3b0c03c40c98192 0x20fe41f807894c3) (w 0x3a2a3f8c7f100f1 0x39fc03c4a63858a 0x29d6765807894e7 0x1e20f2c1e500f1)))) (q (q (q (w 0x365c03c4a799d26 0x2a4e1628ddc9507 0x1e254aced500f1 0xb1480d436b86d6) (w 0x274e4e98078953b 0x1e209dc13b00f1 0xb0c03c47098e12 0xbbe17780788587)) (q (w 0x1e2353c2c50d4d 0x255c03c4207840e 0x17de2fb807892af 0x1e2116c2c50459) (w 0xb145114a9f977a 0x37e06f80789447 0x1e2503c2c5140d 0x280403c4aa59b7a))) (q (q (w 0x1bb637680789403 0x1e2062c0c500f1 0x2cd403c49cd939a 0xc61628030955b) (w 0x1e2265c4cb00f1 0x166c03c41b5836a 0x26664cc80788b37 0x1e255ccc5d00f1)) (q (w 0xce403c40d181a2 0x111e22380788673 0x1e22cbc59700f1 0x16a403c4295852a) (w 0xcae19580788b53 0x1e214dc29b00f1 0xc3c03c48339066 0xf261e48078861f)))))))) (q (q (q (q (q (q (q (w 0x1e2192c32500f1 0x31bc03c40918122 0x12b62568078958b 0x1e23ecc7d900f1) (w 0xb1449840798fca 0xb1616286cc8fcb 0x47409080751065 0x24c65498dba8d9b)) (q (w 0x1d82231cb5708c5 0x1f5c50b47618686 0x15ec2c0853708de 0x32c7254ac78c0a) (w 0x7cc0c282af05a2 0x2b5c6fd81af01d6 0x2402566c081127a 0xe92567c8f5012a))) (q (q (w 0x202e359880b0c7e 0x2b4e0db8d371921 0xbaa41ac4891069 0x290c65b472d8e5a) (w 0x2b6e29f86ca95b3 0x24ba570c75f0f19 0x32541b2831f066e 0x281c2d14ae384f2)) (q (w 0x135426e865f01c6 0x2ba60718b42940f 0x2bbe52189510149 0x424e0c4b91381) (w 0x40c1eb84f71806 0x37400484d5071a 0x135c4e084b91e5a 0x3e427b49c18972)))) (q (q (q (w 0x27042938521002a 0x100476085ea95f3 0x15d445444d389a6 0xec4718842a8bd7) (w 0x2a042a684d309b2 0x12e400483a5106a 0x2be44e085270a42 0x134c4aa841695fb)) (q (w 0xf6400483d30972 0x127457c89c10a9a 0x14842938d1f15fa 0x2a021e9c9c10a52) (w 0x353a269c5230a56 0x28e43be452184ee 0x239462d8ac311a6 0x2cdc42786af13f6))) (q (q (w 0x234c5ef877c92ab 0x1abc62d8d6d1586 0x289456b49c1909e 0x2cdc4e04af9836e) (w 0x16d443449c191e2 0x2be444e4afd8d4e 0x23a44e088e502e2 0x23c459b884f15fa)) (q (w 0x293429b880e9383 0xcfc5198a770fee 0x1eac3a287370fbe 0xcac4aa889d0f5e) (w 0x2cdc42781b71382 0xcae357882311e2 0x290c173864b196d 0x1ac40b08294901f))))) (q (q (q (q (w 0x4724e0c82312ab 0x294425284b7107e 0xbda581c16115fb 0x2a0a585c213057e) (w 0x195c16e4a8382da 0xbc40e38da69627 0x16420e3c6630cd6 0x2f2178ca1d1336)) (q (w 0x1ab448040bd855e 0x341c0de80228b23 0x8c40d4402394ca 0x2fbc2ce84d9006a) (w 0x2ba58ac6530caa 0x1aac48040af867e 0x2c7613c8f3a962f 0x1ac423086db17a9))) (q (q (w 0x19d435b85cc8db7 0x2c9e26c86550ce6 0x2b5c595cb130ce5 0x6dc0ef870b127a) (w 0x2cb63558d75110e 0x2b5c53b82ad05b9 0x9dc59689009663 0x1cb2596c85100be)) (q (w 0x6dc47e82af04f6 0x221c5618b2b01d6 0x227c56786b91c82 0x256442887f9165a) (w 0x17c014802b00f6 0x2402396c00711ea 0x2874167831517ce 0x19440db82eb0e5e)))) (q (q (q (w 0x209c809867310a2 0x405c4804b2d855e 0x23dc38388511667 0x221c35c8827165a) (w 0x20cc4728559159e 0x48c07580cb01c6 0x156444f8a3517c2 0x2fbc33a4b2d800a)) (q (w 0xa8c2b04b358b7a 0x35d4443860508aa 0xc7c59a88f71202 0x32c01a80371066) (w 0x2cdc47e8b2d000a 0xa8e6ba8900806b 0x221a01ac0351d4d 0x9e422a8b358546))) (q (q (w 0x32c18f8ac311fa 0x23dc3838b349673 0x38c41988e51672 0xd44288ea70196) (w 0x2cc201ac005165a 0x9dc0ef870b127a 0x1fe4015802900be 0x221c0db800712b2)) (q (w 0xd403d88510546 0x3bbc1cd8b1a800f 0x1ae45938b2b11ca 0xa8c4438007113e) (w 0xb4015802900be 0x1f446a807b10a2 0x156401a872d11ee 0x77400f8ac8800f)))))) (q (q (q (q (q (w 0x1c9c33287110f3e 0x2cd40db831f142a 0x7e47b88511dde 0xe8c3bb86190999) (w 0x112c34e80d70e52 0x179434885110742 0xa615788f90bc6 0x9f43958acd0ff1)) (q (w 0x21dc3d1879b04c2 0x15840de80291426 0x2394328839b0c0a 0x24041ae86ab1ada) (w 0x2cdc47e82a3110e 0x23dc2c2801f10c6 0x34141a3401f91fe 0x11cc23c89511282))) (q (q (w 0x39943cd826b04ea 0x16141cd8a1310ee 0x24dc75740298c0a 0x2cac3fc81851d02) (w 0x181443185850142 0x20ca016cb3711fa 0x2404355802d161e 0xd74472402d91ee)) (q (w 0x255c33a402d805a 0xdd407280c50fb2 0x28630288fc806b 0xab43398ad30d6a) (w 0x28433640c58cae 0x20641d040a18d6a 0x1d141c142a38d22 0x2bcc3d181550ff2)))) (q (q (q (w 0x18a43478a130b02 0x292415183150bc6 0x194405788fd067e 0x235448088f710a2) (w 0x19cc05788fd18b6 0x2a9441980a10cee 0x214401a88e5018a 0x1c413833f005a)) (q (w 0x23fc00f8b3511ee 0xb61618900803f 0xb4599848f10a1 0x1ae451a88f7104e) (w 0x7c44f8acf110e 0x30e200fc8ff0ab2 0x2f8c1a4832f190e 0x24c43cb8f370112))) (q (q (w 0x195c480835d0586 0x5bc35c8f470ce6 0x23fc00f8007104e 0x191c6c18922800f) (w 0xd619f83f7005b 0x6dc56188fd0c0a 0x248a050c9ff110e 0x31639983f70f56)) (q (w 0xa8e19f8ad70c0a 0x28644f80a110a1 0xcbe0db833f07ed 0x7c0038b170141) (w 0x2c5c33b400791fe 0x23fc00f80070b7a 0x2cac32a8a40800f 0x7e07286730cee))))) (q (q (q (q (w 0x1a12050cecd11fd 0x23e40ad8347867e 0x1c47a8349916e 0x23da1c1c0a111fa) (w 0xe0c46a88790276 0x28447e84c311fe 0x4ee00388f50a36 0xe0e003851b11e9)) (q (w 0x23544ba833f0dd5 0xabc00388f511fe 0x23f41c1813b0692 0x227c00388f50142) (w 0x38c3cb40a19202 0x57c6d68f370246 0x574009413b8102 0x4ec3fc434984fa))) (q (q (w 0x1c47a83490277 0x3b3447e8605067e 0x239444f88ff1202 0xba447b43498142) (w 0xd2446a85c71706 0x2844728ecd11fa 0x28644f88ff1202 0x221c334845911a9)) (q (w 0xd8a174c8ff0142 0xf2c0df824314da 0x25446618c1110b2 0x1f143dc87451486) (w 0x23e413e815d1d02 0xba42c281d111ea 0x23f4302822713fe 0x24047748f0d11ee)))) (q (q (q (w 0x1c050888711fe 0x1e1209dc13b113e 0x4ec472839b01ae 0x240477488fd08fe) (w 0x1c47a8f0d11ee 0x284443889f11fe 0x20e44fe413b85d2 0x90e15c80e11066)) (q (w 0x90c55c883910fd 0x28444386690276 0x1e7c7fb413b91fe 0x4ec35689888487) (w 0x4ee48088ff104e 0x289447b85ef0fc9 0x4ec428829b1e72 0x2792174c8ff0d5a))) (q (q (w 0xd26302848504f6 0x1cea1c1c6a91ccd 0xba444f88ed06d2 0x1c47a834911fa) (w 0xda609d8851036e 0x221a1d0c1b714fd 0x5543a38d4f0cd2 0x24040b0889f04ee)) (q (w 0x1fe403588ff07be 0xfde09d885102be 0x11ce3a087bf1fbd 0x58444f831f14b6) (w 0x1fe4240813b10a2 0x23f400388f502be 0x23fc48083f70706 0x23f42398850891f))))))) (q (q (q (q (q (q (w 0x6dc4b9888688e7 0x21440f0878b030a 0x10c41238486899b 0x1f1405480a70c4e) (w 0x133438987150dde 0xd9c5a482ff062a 0x214413b847318f6 0xcdc3b740a791fa)) (q (w 0x123c053424791ca 0x12041fb85890706 0x1c47a88ff00d6 0x227c0aa813b10a2) (w 0x24040af87f902c2 0x1214302899c814f 0xe2c47e82f911ee 0x19a479580fd0572))) (q (q (w 0x4ec428800711ea 0x57c3fc8161113e 0x23fc48080a711aa 0xadc39c8cb685ff) (w 0x29dc03080670c96 0x150449e8a431a26 0xcfc47683690e76 0x22dc17f8887036e)) (q (w 0x9dc0aa800711ea 0x4ec428815f0ff2 0x24040538161113e 0x23f42428fde814f) (w 0x221c3a08f2b0f7e 0x29c18f83a106ce 0x227c3fc82771202 0x23fc0aa816102be)))) (q (q (q (w 0x4ec428800711ea 0xe2c77789f0814f 0x4ec053885111aa 0x3cac47f42ff91fe) (w 0x1f143a28ae286d3 0x11fc3028a5501fa 0x23d417f836911fa 0x19a409d8851000e)) (q (w 0x366c47e42ff91fe 0x4ec42882ff04f2 0x23d40ad88ff0cd2 0x9410c42ff800e) (w 0x961578f1b1592 0x23dc2da86a70ce9 0x24d438887ab004a 0x1cbc39988fd143a))) (q (q (w 0x221c0db8ad70546 0x4ec42888ff05fe 0x266c6f842199202 0x146c2d980cb0e7a) (w 0xcfc4eb8315154a 0x19cc44386571492 0xdd447280a71e56 0xe0c47b88d50276)) (q (w 0x86448086a913a2 0x23f400388f511fe 0x1b345288a5e85ff 0xda610c80a711aa) (w 0x56c556824716e5 0x209c47c86690572 0x86400388f5116e 0x91e1b482ff11fe))))) (q (q (q (q (w 0xbfc45b88f9068d 0x1c47a8247110e 0x23d40ad851b06d2 0x1a342cc4247800e) (w 0x23941ba80e50826 0x23fc10c8901048e 0x84a10cc0a70276 0xe044d3824f040a)) (q (w 0xc9414d83a7061e 0x29c09d88270d5a 0x240447f8219113e 0xba419b8460840b) (w 0x221c35680a7104e 0x86444f8901186e 0x31479c424791fe 0x1c0c09540c5836e))) (q (q (w 0x94406e8eef0296 0x3104193811d0e4a 0xdf452f8261062a 0x1814062833706fe) (w 0x311c443824711fa 0x1ab46cc8c370cee 0x214441388e51202 0x86444f80a70276)) (q (w 0x1eea095c20511fe 0x98418a8f0b05e2 0x2404356837f06fa 0x16447a3414b8c0a) (w 0x227c053814b11aa 0x1c47a851b0432 0x81406b870711ee 0x23fc095813b10a2)))) (q (q (q (w 0x98479d88d48297 0xc5453683811e8e 0x1ccc50e87bf059e 0x52c19b8f390e5e) (w 0x23d4157870711ee 0x86444f80a7000e 0x2144102812b01ae 0x227a095c8ff0276)) (q (w 0x240447f8219186e 0xba2095c12b110e 0x2fac2308887066e 0x4ac47e86b71202) (w 0x86444f80a7104e 0x1a3c30040a791fe 0x168c11b803a8257 0x5cc037413b834a))) (q (q (w 0xd0c3858e7b136a 0x31456d8811068a 0x18140db82af0a7e 0x247447f88931216) (w 0x125c2ba89290fce 0xe3c25c801907be 0x16dc20083d51296 0x21945bc84090b76)) (q (w 0x1be00483af1c9e 0x22ac0a5c1b714f9 0xc4c18a889310ba 0x504154825f0426) (w 0x48c0aa814702be 0x198c0e6806f09b6 0x197c09d84690b6e 0x119c1ea894b071e)))))) (q (q (q (q (q (w 0xebc20084090b76 0x196c727886516f2 0x6bc56d406f8012 0xcdc07e873b05fa) (w 0x56c18f89cb192a 0x24a43f3890b0a7e 0x2494455860504f2 0x16dc33188ff10ba)) (q (w 0x10242dd83d51296 0x21945bc83af0802 0x2432a84b91c9e 0x21940378b6f00de) (w 0xb7a037ce4f0012 0x1bc0d38a9f0256 0x252c1c78e6b0276 0x197c331840f07aa))) (q (q (w 0x219420485b70802 0x1be1d78e4f0012 0xf7402c80e5023d 0xebc20084b900de) (w 0x4ae727800910ca 0xf7402c84d1023d 0x21941d784010972 0x4ee727806f0012)) (q (w 0x4ec01885fb1251 0x16ec03787d10256 0x197c1d78b790812 0x393c00488650976) (w 0x1be21b85328063 0x1bc16285bb1251 0x393c25d80310f4a 0x10e4300412b8012)))) (q (q (q (w 0x11644d0819b1a52 0x197c32a83af151a 0x4ae09580310976 0x264209dc45d0015) (w 0x11743e841418a2a 0x16fc4d084050872 0x219425d865f075e 0x6960188e4f0012)) (q (w 0x101453189070275 0x281c379413b8cbe 0x196c3e888250872 0x281c34b41cd8976) (w 0x14fc6a48624840b 0x56413d82198c0a 0x217448589251006 0x91e2888237814e))) (q (q (w 0x81625c865b040a 0x6dc19b82f51125 0x181456d8f0f035e 0x1ee44a886630caa) (w 0x2494401827b0c4e 0x178c053885d1216 0x16dc0e6848d040a 0xebc095813b0b76)) (q (w 0x1e9423788650972 0x393c25d80090062 0x11bc123412b834a 0x21ec3e8848b091a) (w 0x4ac52b80e5086e 0x12e401887a5034a 0xc672780090976 0x149c7048cb90749))))) (q (q (q (q (w 0x1d46f183af026a 0xc44178e4f0856 0x2094281806e8257 0xf5c3d084f10802) (w 0x7e209ac0750206 0x16c25481210156 0x101460a843700b2 0x1d42df8b8316f2)) (q (w 0x393c215812b026a 0xebc0188de3105e 0x1b144af89288277 0x12a440e8da301d2) (w 0xfcc22e8059104a 0x20bc727842b0256 0xc46f18437075e 0x696412892880b3))) (q (q (w 0x16ec0d2848d046d 0x14442378059080a 0x10ac095813500ea 0xc46f1882f1c9e) (w 0x15aa02cc13b075e 0x69209ac48502b2 0x102420085bb07aa 0x393c215807500b2)) (q (w 0xc46f1882f075e 0xffc03a838e80b3 0x21c511413b8812 0xe3c4668393080a) (w 0xebc4c28e4f0012 0x1642db8031105e 0x25d431a8a9c834b 0x2c5433a41cd8be6)))) (q (q (q (w 0x20bc09d8985039a 0x16c01880091c9e 0x1642db8075080a 0x442928929075e) (w 0x122c6f18437034a 0xc441785b70276 0x16400483af1c9e 0x12f425d87d08063)) (q (w 0x4ee0fe836680b3 0x138a0d2c7b50c4d 0xf3449c8a4316ee 0x2a620e6c53d0c0e) (w 0x18144dd41fd8e3e 0x81649c89510a7e 0xc7c426815f15f9 0x1a6c1b082a10fd2))) (q (q (w 0x211c0ad84c307c6 0x8de30b885d02d2 0x1c72123c4810f99 0x253a127c6d119d2) (w 0x143c27742518aa6 0x352c5148251074a 0x12e440485ff1976 0x24ea12fc85d0cce)) (q (w 0x15540878109098e 0x199c25c84e909ea 0x984058410990ba 0x1ee47408f0b0fd2) (w 0x211c3028cc31486 0x395c42d40b182d2 0x205c21a88550162 0xf6c26a804f0882))))))))) (q (q (q (q (q (q (q (q (w 0x15541288853098e 0x213425c854f0aa6 0x217408480550782 0x199c25c8e0504be) (w 0x3842058c85f10ba 0x217403f86ab0a52 0x43e355885e8213 0x17fc33785b500d1)) (q (w 0x3d943f442518d52 0x2d140b488470946 0x216c04d884d0c0a 0x217442f866904a2) (w 0x42442980b110a2 0x1f8c3a2823684bf 0x2c45a28851142e 0x97c1f1810910a6))) (q (q (w 0x8de42e8169108e 0x25440698191049d 0x11c39d8a6b15d6 0x21542d980ed01de) (w 0x1a9c18f80bd055e 0x216c354825106ea 0x97c42283e3046e 0x212442b815b168a)) (q (w 0x2c44288169108e 0x2174084885310be 0x1fa407284ac808f 0x1d142d9869b063e) (w 0x211c19f8a170fc6 0x185c023853702d2 0x63c429884510ba 0xd9c56d873a8213)))) (q (q (q (w 0x57c1798993035e 0x23446328e8f0292 0x211c0ad831f01c6 0x11c058885102d2) (w 0x22d20c7c10910ba 0x3f408f84db00ea 0x21740848669031e 0x4243348809155a)) (q (w 0x2174084858d10ba 0x21345ce80468213 0x42605888510212 0x131c22f846b0c6d) (w 0x11c2da85ef1356 0x2174084885b0d52 0x11c4e88068808f 0x2144084885b0d52))) (q (q (w 0x11e42f885d0162 0x2e143218a430415 0x1a941f18111066e 0x1882058c8510c0a) (w 0xc7413a82cd0442 0x25340588abc8213 0x191c19b83e30222 0x21743028b850d4a)) (q (w 0x11c427802710a2 0x198c0e38e62831f 0x199c1c582f305ee 0x11c427802710a2) (w 0x41442841c790ba 0x82e023884f004e 0x16ac024c049037d 0x21ac53841bf987a))))) (q (q (q (q (w 0xe2c429884d08fe 0x215c0df86491aea 0x213c42e885f0c0a 0x1ea43ed899b008e) (w 0x63c3ef87bf0fba 0x261a0dfc2e30b12 0x214c426847f02b6 0x8de42e8d750716)) (q (w 0x19e411b424f8cfa 0x178c1af83150d2e 0x93c0df8d2d04d6 0x1d1410581c7066e) (w 0x63c3ef87bf0fc6 0x6fe42f8497108e 0x253408482ad16e5 0x88c1af83370222))) (q (q (w 0x18140df82750c42 0x1cac3a2885110ba 0x63c3ef87bf0fc6 0x213c0138497108e) (w 0x88c1af4111808e 0x24fa0dfc2750c42 0x3c2c42685bb120e 0x187428d8566838f)) (q (w 0x196442981c706b6 0x178c34c86970d56 0x11c427802710a2 0x21320e3c31510be) (w 0x8de23f820b9e86 0x214c355816d0b01 0x18842378993046e 0x214442f81c70c3e)))) (q (q (q (w 0x71e023884f004e 0x71c75e85b310a5 0x213c013885110be 0x4441f18745008e) (w 0x1f7c3f087bf134a 0x2174302818f0fc6 0x217a088c497108e 0x44442d818f9356)) (q (w 0xd047d6411190ba 0xce01980b4838f 0x1c7c6308499068d 0x11c427884910ae) (w 0x3c2a11bc169108e 0x8dc13a82230d92 0x8de0b488470c0a 0x1f4c7bb83c10f9d))) (q (q (w 0x1f143dc873712a2 0x211c1f182370c3e 0x1814422885d02d2 0x1264418423788fe) (w 0x15042758236849f 0x38643f442378a6e 0x94629b846f0906 0x199c45384bf07b5)) (q (w 0xcdc22483e284bf 0x181452187d30537 0x1fa40b381808543 0x3fa415087b91d02) (w 0x14dc225845304be 0x211c333860507be 0x2a2c33f418182d2 0x151c0b384fb0af2)))))) (q (q (q (q (q (w 0x1e2442984df0a6e 0x187c3f4821b03fe 0x211c42b8e810c4a 0xc545b841ff82d2) (w 0x19e435586950af6 0x211c30286a110be 0x25443e2874502d2 0x1ee4521829b0f72)) (q (w 0x5a442386670c0a 0x1fa42378e188437 0x60410d8e8103fe 0x214c42e8169108e) (w 0x18140888537046e 0x43e08785768303 0x126c248825f1fd1 0x211c74087e9021e))) (q (q (w 0x1f7c3df885d02d2 0x43e30283df1a0a 0x211442385e10569 0xf7c08783430676) (w 0x26941278b3e821f 0x21643ef87e10f7e 0x150442e8169108e 0x43c429847f0a76)) (q (w 0x14dc023884f1092 0xf0436f410f8c0a 0x3c2c3dc87d303ff 0x5a4423834104d6) (w 0x8de29b885d0c0a 0x60411b825110a5 0x93e2c48111021e 0x211c10d826b0c49)))) (q (q (q (w 0x214c127885d02d2 0x18140878181046e 0x43e08885370b12 0x4461cb847707c9) (w 0x43c42d818f10b9 0x6063338e04821f 0x43e42e810f0415 0x213c087802710a1)) (q (w 0x9c427410f808e 0x1547f7418f808e 0x26e407f869f0982 0x63c42886670f96) (w 0x86e20c825e8417 0x217a11bc92d10a1 0x2b0c11b854d0e86 0x29aa11bc10f0a06))) (q (q (w 0x15cc4fd424f863e 0x944458885084a3 0x8dc1058047109e 0x82e42e884d021e) (w 0x1594422853709d5 0x56c18f8a4514d6 0x213c06b8169108e 0x43c288885d008e)) (q (w 0x9c428820b10a6 0x17211bc047109e 0xcdc19c405d813a 0x56c1a38685108a) (w 0x212442b8dc910b6 0x82c429810f0a22 0x199c11b885f109a 0x11c427802710a2))))) (q (q (q (q (w 0x27642e8169108e 0x14c4488885d1e86 0x82e2ac810f008e 0x18143228ec910c1) (w 0x16ec3338868846f 0x1d941d98e7684a3 0x3fa424484f701f2 0x2024295852309a6)) (q (w 0x82c4298a3f021e 0x217c04e818f10a2 0x17b42c789f8813b 0x26f442c853b0a82) (w 0x290c4a880b10f7e 0x1e643c687930e8a 0x21542c2884910ae 0x1e3c49a8605013a))) (q (q (w 0x1aac31581d28163 0x43e42f818f10a2 0x272c4c9815f1ae1 0xf8c228869d0c0a) (w 0x213c422815b1092 0x211c1ef8853008e 0x27442a818f02d2 0x3843f841d390ae)) (q (w 0x60433184c10722 0x74c29b89c501fe 0x21141f184510d3a 0x2154424880910ae) (w 0x21441ef885b013a 0x211c023884f031e 0x606087885302d2 0x3d9429b852f0fd1)))) (q (q (q (w 0x11c427851b09d6 0x211c0ad88510162 0x214c42d818f02d2 0x2142023c181021e) (w 0x11c2e6818f18b2 0x63c4994047813a 0x2174023885f0d52 0x2760008006808f)) (q (w 0x277c2c0803f1069 0x1acc4b2816f0d66 0x23fa058c171013a 0x2a9a087c8e11b9a) (w 0xa9c40341698d66 0x1ee43ef823b0b1e 0x290c3d58c41126a 0x37642c289770f4e))) (q (q (w 0x103c17180c30b12 0x118a0c0c6050896 0x3143d783370e6e 0x404c02381b71f82) (w 0x23bc302818111d2 0x36641e3832b0ca2 0x29ec469882311d6 0x5c40b7809d014e)) (q (w 0x5a415780b10d66 0x606000832a82d3 0x196c34088170459 0x17bc7488c090cb2) (w 0x436c818100d2 0x63e0b480b1000e 0x5bc59b89bf14f5 0x202a0c7c171031e))))))) (q (q (q (q (q (q (w 0x5bc35986950d02 0x5c404e86d9031e 0x321c72841d382d2 0x7542fd84a7158e) (w 0x160432888ef0012 0x36644b485e302de 0x1acc0b8809d0db2 0x63c0b480b114f6)) (q (w 0x7560e9832702e2 0x321c61f80dd1181 0x129c04783a500b2 0xc1c2c08ae91192) (w 0x74c1938c4103aa 0x5c40b7809d0db2 0x1acc0b4818f0012 0x3c4e640598162))) (q (q (w 0xe9c16d405980b2 0xb82058c2bd013b 0x8dc2644169833a 0x74e02c80a0831f) (w 0x1e406f8b0f0721 0x4720eac5290dc6 0x20fc0b189d712a6 0x29ec6b68b0f0cae)) (q (w 0x402c817f03aa 0x9943fe41d583a6 0xd847c1877e8417 0x1eac39d87b90fbe) (w 0x18145db85450376 0xcfc20d82a31e96 0x249448e82e30186 0x2164163422d922a)))) (q (q (q (w 0x1ee42bc87df08de 0x15142a181bb0f56 0x3d2c3028bb70a6e 0x55419f841b0546) (w 0x30c4e18925045a 0x8d448a852905c6 0x16410581d50142 0x3a043f987f68143)) (q (w 0x1ee40b1803f0afe 0x2fcc20d8bb70a6e 0x74c00088ef067e 0x29ec59b8a7b0d56) (w 0xfe02c820b0142 0x1df43fe80af11dd 0x1c00080690302 0xfc02383df00b2))) (q (q (w 0x137444083c8800f 0x111c07286e30a72 0xb2c3408696807f 0x2b424d8a2b011e) (w 0x57c006408f8166 0x39415c87f08143 0x6064168cc2815b 0x74e040808300d1)) (q (w 0x37c41cd82430ee9 0x290c4a884e083ab 0x6bc780420b8c0a 0x8de035828e845b) (w 0x23fa121c51b1109 0x82c385425f8836 0x167c32c869284cb 0xa3e2f785b50d52))))) (q (q (q (q (w 0xa6e02c8095110d 0x602150c9471aa1 0x1f5c35042a787a2 0xad60af86a28553) (w 0x14ca162c0e50439 0x371c28189d3074e 0x47c0b7804f1d82 0x10f407281031b76)) (q (w 0x8720b7ca731346 0x7ec02342c781c2 0xb1e16380a683f7 0x16ba165c1710b5d) (w 0xcd4316409d813a 0x11a17ac90b05d3 0xbd4053419f833e 0xb6a165c0a70596))) (q (q (w 0xaf416e42f58cc6 0xdb40a842ff81b6 0x7aa183c093001a 0x1ac414a41eb9642) (w 0xc1e0b58306852b 0x2662058c0db0161 0xe9c3ac830f834e 0x3c0b582950162)) (q (w 0xc4e0b5800c801f 0x5be072816f0b59 0x5a421581031da5 0x25aa0b4c0b1074e) (w 0x1cc0048dfd0b92 0x3614c800c863b 0x17f44f487b10471 0x246fe831d0332)))) (q (q (q (w 0x1cc2154239874e 0x8e4215431d97c2 0x241bb830f13aa 0x15640f280b1074e) (w 0x10ac0068e988473 0x15ac0aa816901c2 0x8e448a8ac50f1e 0x23c449288e108fe)) (q (w 0x16bc1d383350162 0xb2c439855903ca 0xcd468a400d814e 0x34106855903ca) (w 0xb2c2ac81e5014e 0x5a63338794801b 0x5a441e85f70b5d 0x2552006c0a7001a))) (q (q (w 0x22c2434169907a 0x367c28c80a90c1a 0x11fc13d815900d6 0x22c00788028117) (w 0x1bc44a887bf19d2 0x108c3cc878d0f26 0x245429b8cbf0ac6 0x3e470847f1412)) (q (w 0x36ca045c3071475 0x200c13d81590c0a 0x156428d800f0116 0x249423f8103107a) (w 0xb2c05385a911c2 0x11c05888cd02d2 0x23c448a830f001a 0x2332007c0a702de)))))) (q (q (q (q (q (w 0x16ba045c18914f2 0x271a007c091001e 0x280c27a40a9820a 0x2334081883d11c2) (w 0xe6c2408a3082d3 0x5a433182d882df 0x36c28d815902de 0xb2c54a82e10196)) (q (w 0x5a605382c511e2 0x22a0c4c39b0ee5 0x6140c488e102c2 0x23c428d804702d2) (w 0x3c05382c7058a 0x24440182cb001a 0xa7c17786bc82d3 0x28ec4b68dfd02ca))) (q (q (w 0xa5418988cc82cb 0x59414985af0162 0x22c048883d0ab2 0xb1c2c4816902d6) (w 0x29c165800d001e 0x3419a85ae801b 0x5ac2ee400d814e 0x13c17a84f4801f)) (q (w 0x11a058c103023e 0xac21541659f02 0xaf40b4cdbb0246 0x2761708161013a) (w 0x2740be82950b5d 0x246048816105c2 0x1fa04ec74911e1 0x1d444f7417d8586)))) (q (q (q (w 0x5f6048800d02fa 0x2c0a0c4c1610949 0x79600680270c2e 0x16ba106c0270019) (w 0x7942f5820d1382 0xf7c04880e506ae 0x27dc4aa85ae83cb 0x7944f180090136)) (q (w 0x5f404880e511ce 0x360068027001a 0x186a039c073008d 0x41440f8b0917c2) (w 0x2f84007842a8123 0xc72007c16b1612 0x58407f880d1612 0x5f607c8b0882d7))) (q (q (w 0x20345f08ec10111 0x1ee2044c3df02c2 0x30c429b86250ebe 0x3c44a80470112) (w 0xf7c23f809102d6 0x3fc302862d0c2e 0x3e01380a7066a 0x245c44a8707008d)) (q (w 0x238c7a183f110e2 0x3c01380a70986 0x341ab821d0196 0x185c01380a7066a) (w 0x1adc4fd400f82c2 0x29c19a800f124e 0xfd4406400f804e 0x12e462c866701fe))))) (q (q (q (q (w 0x226007833511e6 0xcdc13083151961 0x11c3178f5513ce 0x12dc4b74091801a) (w 0x21c32a882f02c2 0x245c29f809108b2 0x249c04d88e30062 0x11ec31680a70d6e)) (q (w 0x2cbc179416b8112 0xd2431283370f72 0x3a44028c31090a 0x13e20f2c9270c0a) (w 0xec403e84bb00de 0x4047e18f2d105e 0x27b402381e501ee 0x26c471816b112a))) (q (q (w 0x14fc03f86b7124e 0x18b404480a708f6 0xdec048891680df 0x14fc1ef803112ea) (w 0x27fc44a862d014e 0x246044847b00de 0x245c0e4831512c5 0x249c68b85b5008e)) (q (w 0x24447183c70136 0x1bc4ff8677112a 0x29c004800d0c5a 0x7ac1f5406f8112) (w 0x25bc232875500be 0x6dc29f80eb0df2 0xdec5fa89091512 0x24600682af014e)))) (q (q (q (w 0x1d840758ed70241 0x26d473d82eb02c2 0x26c385881111b6 0xabc1b78adb0a7e) (w 0x3430280c5036e 0x321c3dc88be82d7 0x3f0413083271486 0x5841e3837f06fa)) (q (w 0x31419b816b11ae 0x16d404880090c0a 0x11c00680a700d2 0xd7403786ad0cee) (w 0x318c34840918112 0x1ab4004898882d7 0x26c44441e580de 0x2442da88831122))) (q (q (w 0x22405381e500d2 0x1ab433b89ff06ba 0x624215406980de 0x195429a882f0616) (w 0x24603780691b32 0x19dc048883707f5 0x195429a803102d6 0x1ab40348d990ca2)) (q (w 0x6c43d7406980de 0x25fc3af87228123 0x366447480470ca2 0x26c4698f4710e2) (w 0x29c00683570a7e 0x16447386ad0112 0x1a40378749110a 0x24451c416b801e)))))))) (q (q (q (q (q (q (w 0xc344748989008e 0x5ac1bd88ef07be 0x1a44758749110a 0x224053806f0d5a) (w 0x3e0078009001a 0x1a644580311105 0x42037c1f7008d 0x2a02044c52d0a4a)) (q (w 0xf5c25c8b970a1e 0xcec136871e8123 0x98c7c1836106ce 0x6c60ad87c882d7) (w 0xbe433481571005 0x3f415c8071009a 0x79607e81550242 0x105c20e87b71095))) (q (q (w 0x38406d84110856 0xd4477e417f82fe 0xae44c189ad030a 0x7940bf8fc683ef) (w 0x56c3b1417f86ae 0x554070811900ee 0x21fa0f2c0fd02fe 0x5fc07e890b0cd2)) (q (w 0x8e632785ae841b 0x83406d8dad0361 0x7940bf81570ff6 0x3af403f417f82b6) (w 0x12742db83548363 0x836004838c83cb 0x1d9a149c00f1199 0x11c51187c115f2)))) (q (q (q (w 0x212c3548ecd13fe 0x105c10683930856 0x1e1c0048411083a 0x8344c282930eda) (w 0x11a106c0090722 0x83436342938b8a 0x105c2088787083a 0x127441a420d8012)) (q (w 0xa7e2aa83d8852b 0x2a5a161c0090885 0x19a46c642c58be2 0x4360b3810c858f) (w 0x2b206cc0d90745 0x12140f340ad8062 0x5ce0c5817282cf 0xff20f3c5e50849))) (q (q (w 0x170c02342cb8712 0xa36146804685df 0x11a148c291008d 0xa0402341998332) (w 0xa6614c80468503 0x11a17ac5bd008d 0x16e402343078b8e 0xc3e2df80468617)) (q (w 0x11a14ec29d008d 0xa0c0234285850a 0x7b60f680468507 0x11a040c081008d) (w 0x21c0234085810a 0x1ee03d8046810f 0x11a0cec19d008d 0x70402341e983d2))))) (q (q (q (q (w 0x70e0e180468383 0x11a0cdc19b008d 0x71402341ef83de 0x7d60fa8046838b) (w 0x11a0f9c1f3008d 0x7440e5404783f2 0x6ae0e881aa8397 0x17420d4c1d10351)) (q (w 0x7442e641f983a2 0x7460e885ca8627 0x16842ce82310351 0x226c018889c8463) (w 0xae4103431d9146 0xc9e3358eb2864b 0x22b444f8aab1135 0x84a19ac5eb06f6))) (q (q (w 0x29219cc291050a 0x1ee21a3c7e10f5a 0xf9c0518f0b15de 0x12041a38af108b6) (w 0x233a051c607078a 0x3a241064349800a 0x7a603d807303d2 0x54008800b0419)) (q (w 0x221c6e688828017 0x484080820c802b 0x12c10643559e6e 0x1cc106435b86aa) (w 0x14dc1e080a486d3 0xdd6039880c86db 0x12e46e3850b0965 0x20409043778cd6)))) (q (q (q (w 0xdfe06e820c86fb 0xe0607d80f50419 0x31621c1ce970395 0x44c0e5438b85ea) (w 0xdde08283768227 0x198c25e82c70419 0xe360ce8446858f 0x371a124c07b0491)) (q (w 0xc1c33a438f9b4a 0xe861db8b6c8727 0x173c29b81af1a4d 0x181452189511f32) (w 0xe966ce880c8747 0x13c41d3c05502a1 0xf4630981a88793 0xce21ecc99f0245))) (q (q (w 0xafe1938047057e 0xc9e1d685b70929 0x254450b8d010fa5 0xf8e1db89a28673) (w 0xd521f2c0e113b1 0x57c1ec43558bbe 0xbbc33b43d99b5a 0x29d21f5c6a907cf)) (q (w 0xb1c52043f3833e 0xfde4f580e5088e 0xf0429b8b871985 0xfee3338dc71076) (w 0xe3a1fec3390e75 0x13c6e3438f8972 0x13e33384b91b4e 0xef415e819f05b9)))))) (q (q (q (q (w 0xbdc12a81ca877b 0x9e413281de84ab 0x9961b583f683bf 0x3dc160825505f1) (w 0x19a403a807d0f92 0x3dc0f489ea80eb 0x19a4039807b0f92 0xf645b187fa84ab)) (q (w 0xc7c19b88fb0e8a 0x3940aa81c505e6 0x228408f8121133e 0x242412a83c7001e) (w 0x9c47389eb05de 0x139c7bb425581fa 0x1eb43d58ad10fbe 0x22841e3876b0c0a))) (q (q (w 0x235c12a8889001e 0x2432160c0eb0b0a 0xb06160890907d6 0x34ac03984bd0419) (w 0x2282124c249023e 0x22241ecc00f049e 0xb04124425584aa 0xfac48442499206)) (q (w 0x17c3fd890d1f1a 0x3ac408e811f02be 0x19d432a84d9076e 0x954065824905ea) (w 0x95600788a111ae 0x4740908073133d 0x19d46238eb087ff 0xffc160890305ea)))) (q (q (q (w 0xb040aa82548583 0xb0617a83f284ab 0x92612a80e50492 0x92412ac02711cd) (w 0x7ec126806e8493 0xfce14881fa849b 0x21c26f834904a9 0x27aa200c249060e)) (q (w 0xf6453a4409860e 0x32c18380871432 0xebc32786c0881f 0x101c2028635081e) (w 0x2ee402d811f02aa 0x1024444824d00ae 0x21c007806f03f6 0x95202bc3070cee))) (q (q (w 0x8e21d7c2490062 0x16c0238225035a 0x21c50c83bf07ba 0x24321dfc057060e) (w 0x81c37183dd8d1a 0x55406583d8880b 0x73c07d84a5023e 0x6b41008225008e)) (q (w 0x19d432a8657080a 0x21c44483af077e 0x100402b83070cee 0x92420484df0492) (w 0xaf 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(1,3173137230899041058820),(3,9335079445721493610551),(4,163),(5,14631420108),(6,1581108),(7,2040001),(8,119860593524871),(9,279807697917532493240246599712),(10,103371053684334329466372118),(11,87970862923792),(15,1153058408100331572),(16,15089945617330784911409),(17,16118633899545751520520565438036721696),(18,886472673890805449248135880745),(19,712789),(20,2292179712301385244982084995915838),(22,554003231668625446),(24,15369674953),(25,524949448179206132652487876744),(26,60477502054438),(31,990909028292116532),(33,1135017064844238935),(35,1044931881714384936),(36,262464748901864310168371920935),(37,104465886683271),(39,9187446939738652721289),(42,13423403151),(43,1121519458960728104),(44,139103321989175),(46,7637843850511506276487),(52,959366782899519542),(55,1044926384022028328),(57,9195020328),(58,75263897317679827614695465),(60,120960574332980),(61,9195003944),(63,16913473761),(64,9731907624),(66,110510650499112),(67,13490004008),(68,1139532216055480455),(69,9150553444991479349300),(71,42041865961419185187322535119164604548),(72,76472749413385053704609954),(74,139103321989303),(76,62568921720526574835605640),(77,62128917241929),(78,14228578388),(79,124807321936022),(80,8855446071660090892423),(81,34155733495845374420090897),(82,1720571877820973126),(83,1753174),(84,1108003718115483700),(86,959377233830658100),(87,508962287592595497),(88,9076766461549010280500),(92,10810269462086988431426),(93,1396198901975277621),(94,2398355982999265476630),(95,486444288784637993),(96,1116972981668618372),(97,1491011),(98,495430047562637353),(99,3726679187791003689001),(100,118207835955252),(104,9076694401207132921908),(108,3726683702385613094917),(109,10000425012),(111,120960574447668),(112,10000310324),(114,14295408692),(115,117107988668468),(116,110513871831185),(131,188573828235302),(132,911216960371609801127262306349),(133,122060220588179),(134,8301890617715826237575),(135,12618689956786087903254),(136,12101501008251732959302),(137,67103315993887756397109289),(138,3726625148993387438100),(139,9933299847),(146,118210050556051),(147,8302021209458690121872),(149,1080989819751538889),(151,262470492037476332793661743148),(152,1441187619047604245),(153,136349240819719),(154,1585329197751697425),(157,29231281732643855111468430980750954842354535055392),(160,262472608211071987804788867116),(162,117112082899092),(165,2398346975800010809376),(166,67103426629303556386209934),(178,136905708314664),(179,4169401061503622676497),(180,1080954631016841362),(181,123624471449220305413021728),(183,250093207781356225952315768849),(184,139103322169537),(185,51509734987502575441508606129801043986),(186,841831266642862133021270769670),(187,1153054011328667813),(188,8892267488468502978696),(189,77380587552798586611278025),(190,136903627702419),(191,100609676443681),(192,549501283724935238),(193,968391031296286854),(196,13490462855),(199,7748766936430837867888471179960340),(202,981899631423717575),(203,10773348923201055662084),(204,95118829191208),(205,125905692565544),(206,90718635196456),(207,125905154768936),(208,8458014894000928654900112006651910),(209,125905692565556),(210,61146779966006554432180789298881495084),(211,125905155432500),(212,774709854475821097),(213,1026915284114505769),(216,16711950551),(218,968374536339898420),(223,111232981829720293580980269),(224,100617059360808),(225,96218475716648),(226,100616522227752),(227,1720437186371264559),(228,30528070485189111212056617),(229,95668719894569),(230,1860048775021256783),(232,1117024664621449257),(233,9335079439119793856599),(234,3726656680789190934548),(239,4169256928721749983240),(241,4058738588918745473062),(242,9335137999664482885833),(243,911231467481404650877782196265),(244,9076847523593658114088),(245,1080973871396167761),(246,128104984256552),(247,128104178720808),(248,114912388505734),(249,792724804889280552),(250,1044931881714614312),(251,732915817590613193218375098376),(252,1117024664621219881),(253,1044931881580167208),(254,58488323989294119294436845049558171680),(255,14899929159),(257,13209345991335188439108),(258,1860048775021256726),(259,117110606282804),(260,30528587007535073473241129),(261,227056734945318),(262,9798992004),(263,14647097636781151133702),(264,279807395833728110513388732462),(265,102266259734690),(267,1612350795582660649),(268,34155733486842573681459232),(269,1121520016971981000),(270,14429986964),(275,4169459612147069132845),(276,28412155116929533650141204),(277,12282232968),(278,752163266956607550),(279,1085469776657268881),(280,70126147164355527891656745),(281,1445708812538994720),(282,139104932864213),(283,22065294563942284115836945),(284,1008923978503028788),(286,69288159443514898147943011749539758086),(288,1337624618357661737),(289,954863183070994486),(290,14905469169393964777511),(291,12986944728737325260817),(293,1085493418036633764),(294,8560108995502494761000),(295,292764215905878036),(296,9335174023513431007433),(298,123159530176599),(300,9445746392767196111008),(303,1117010362916126793),(305,1441187618040913952),(306,9187509990133436178484),(308,122060220711091),(311,9335137994714801275044),(313,58492522465415955934110635123087515689),(319,277330607695589446404865884176),(320,106114751782952),(321,97318524297256),(322,132503030849576),(323,59153140828614983371089976507165425700),(324,9335137994714264248482),(325,3579082724900979900448),(326,106114751766568),(327,9335174030110768988324),(328,132503030833192),(329,132506789158952),(330,123709689569481),(331,12986944728737727979552),(332,106114751537192),(333,1139534415145738326),(334,132503030603816),(335,14430101639),(336,33249039131141550169653268),(337,508942495712190502),(338,1139528367697477686),(339,6612367622315911260795692028329990),(340,4501514521223411400766),(341,1008928926910283980),(346,999912929481638033),(348,12282388532),(349,12550823988),(350,12013690932),(351,596757224566015142690764685352),(352,1121522215591247912),(353,9335137994714801250492),(354,9076667379610174193814),(355,9187437931438745485444),(356,99136086609449551411879943),(357,7748160275083819210933109015371820),(362,1607818055877165076),(363,136904298897504),(364,103366039732276),(365,103366039601204),(366,97867541938228),(367,846774597487591476),(368,103365100077108),(372,136903627645024),(375,136905372803112),(376,15384998935372755279892),(377,104465886920854),(378,136904835899432),(381,1589797059492626440),(383,11007057972),(385,30528955906382802507399209),(386,14430101705),(387,136904835670056),(388,519971729674304447843774417452243689594924),(389,132506789388328),(390,9335174030110769184968),(391,128108474212392),(392,4058738590018592702505),(393,1080992018976014377),(395,3726535069304258691113),(398,864746109674258496),(402,117110606323764),(403,1085493418036633736),(404,139100906020916),(405,9335137992516515299383),(406,141303956250688),(407,549499632041254953),(408,139100905906228),(409,51177428023221085793878941840464576518),(410,1121457885638361152),(412,1860104853671256126),(414,122113314174702019078856736),(419,235303072415814),(420,8560253137632967590021),(421,1387155418501275701),(424,105015642783906),(426,117110270591112),(428,124828601462199673407856713),(429,855784545252950148),(430,16711950549),(436,80273543823400),(437,125906363392052),(438,1720571885203808369),(439,67),(440,1477228511902638148),(441,2398346975800010768416),(442,118210453102632),(443,968391031296344247),(445,136902150586440),(446,87970997739560),(447,117107988676740),(448,1237124),(449,999917326454546473),(451,123625283051928447866822660),(453,136904567349288),(454,959367334869762088),(455,9076766475296395411590),(456,950348591616016516),(457,136905708085288),(460,7181353014),(463,9187509990133503131796),(464,1031442526463230085),(465,1860104855886151793),(466,118210453495943),(467,8191255198066673975446),(468,812186592452325402544458235908),(469,8892375595753301155976),(476,954875284611965060),(477,1026932878649892996),(478,7859213776699468972072),(481,1139543211977195725),(484,8191322752610840346774),(488,596757224197161325458096562217),(489,123709488275657),(493,113263121064070),(494,1157548264369135712),(496,107602810669858705757347881),(497,1031442526463107124),(498,125906027847732),(499,140754200436776),(500,1616852743728062486),(501,139104932995112),(503,4169419075902132117542),(504,1080982121559285920),(505,8892375573760316604456),(506,9076847541189870796937),(507,9187437925391431401524),(509,75263565330311552818782270),(510,1445773687953170494),(511,8265100699713506377768),(516,136902688038952),(518,15053020595190753755202),(522,10134519862),(523,932334193106534532),(525,62128715915337),(527,2150158273188931589491075288940550),(528,138003139313814),(531,1585320401457225760),(532,30528992813382848521510932),(535,30528587007536722740682793),(537,126034501605920164077404172),(541,9335133488917090312326),(543,8892375591354717569198),(546,508958439301898281),(547,117110270623796),(550,77682819007702244307476644),(551,1477232909882040388),(554,2398346975800010866708),(555,508954591950872624),(562,131955690709104),(566,72542928297885186056970281),(573,16913187028),(579,4021840609816753848364),(593,4169459609949992132625),(594,13490192519),(598,131951328632884),(613,9335083923479846879284),(621,117111478468741),(626,9335137994716411928752),(632,122060220711062),(635,1013428127551529110),(638,262470492037476332793527459884),(639,34155622684767196247490577),(640,1891562427138105370),(642,105015575634054),(645,1108003719927685270),(646,9335174023513430990996),(649,77380144848956864083656878),(652,34156213124710336557350944),(656,2398324450103883079688),(663,12987016787982040137745),(676,1108009218089869462),(677,3579082729298287919126),(683,123709958095056),(686,9335169514964389724224),(694,1612398075388026921),(695,9335178524913900683425),(696,11363865441279261712425),(702,1860048772672184361),(707,1868003),(714,1013427027905683604),(715,1080982121559097396),(717,116009483796532),(723,1544773159256252454),(726,7933059321779763331124),(727,2064436),(728,34156213174251582665654304),(729,1441205211435089980),(749,1724939136999809097),(756,4132561619849797025836),(757,131948912115776),(762,8620303889249988219704705376944194),(767,1139547611433148617),(772,8191250689517230866567),(773,34155881083317008778846249),(778,16040706222),(780,32039670540121858879045636),(785,10067443745),(790,16913473632),(791,4169387533111883374633),(793,1860087259002028119),(798,15238595925285077114912),(799,1153045214430617760),(807,1139533865390080096),(814,3925084980185476507737997389529068100477354016),(822,495451488509157417),(833,9445818459157327061168),(835,1153045214095057056),(836,4132561606655657517102),(837,1153045214363558048),(846,1387155418836820021),(847,15101255878),(861,15385039471619370197028),(869,227056735207462),(871,126038634221539773659914281),(872,1823994134176776196),(873,3318039),(874,1842008532686258180),(875,48664761806122536823029828),(877,1139543209829220512),(878,16711950519),(880,227055459876915),(881,120960574963764),(882,1139547059999383758),(883,3318025),(884,3350793),(886,76473745587109028571832372),(890,609131486839735665730242666549),(891,3186967),(892,1860038328989589542),(893,1153060608666992819),(894,3514653),(895,3547421),(899,3726625139097782788116),(900,74659729681894429093560372),(903,3579082728199984521269),(904,3481897),(906,3547433),(907,999917328870719671),(908,14942340130748496445506),(909,1783483730447679532),(910,1819512527466643500),(911,1842030525603495980),(912,136353737269397),(917,3547445),(920,103366039478324),(922,93095700780442158954356786),(923,3547447),(932,136903426236500),(933,9335183041157240832201),(935,122060220809399),(941,3481929),(942,881501563282706316697627066372),(943,1860048774819668009),(948,900800198816596040),(955,3514709),(957,14430101702),(960,14429618312),(961,1031441426817859781),(974,15385071001765033975876),(975,3481957),(980,3449191),(981,3481959),(985,16644235396),(986,32946918338680239438708780),(987,136905372737719),(991,3481969),(995,1819512527936528430),(997,16711901399),(1001,227056735010878),(1002,1819512527668027438),(1013,14430027871),(1016,8412620619003259420724),(1022,1139528367697559616),(1023,29319919527907518755242016),(1030,14429986952),(1031,124833028171822224678133798),(1032,170981642190886),(1033,1139534415213011092),(1034,140752589545673),(1035,1031444175731146949),(1036,15101190279),(1037,1032474032692810695355735900166),(1040,1153060607929049303),(1042,1139542661952872654),(1044,3579060199205053571094),(1047,117112082866309),(1052,100615448461398),(1053,1121518367436087446),(1056,136904298790984),(1057,118210990055445),(1061,136354073264332),(1068,210014103412795),(1075,1085493419378811013),(1078,1585320401323024457),(1079,194071386374182),(1082,1657386791655301168),(1087,1107986123714625588),(1095,11806425149670295044137),(1100,136351724003460),(1111,626472923960237088608437010486),(1116,1819512527936544812),(1118,12986944724889437282336),(1121,1932095923027591238),(1122,9298280541413258748096),(1124,1153060607123661005),(1126,136349240836228),(1134,9187478468785342161058),(1142,11806353092075787198481),(1165,13208692997978602389567),(1167,58488303714312155546491362517404975136),(1173,1540282755446358089),(1175,1107989974219931700),(1178,3416421),(1180,3383639),(1182,3383607),(1185,8449599697538059485390),(1186,1589824000480477237),(1188,1080969473349263401),(1189,959380530956247174),(1192,3383679),(1197,14094969864054763028527),(1198,176478999003198),(1200,1067469667436363860),(1203,9335174030108284944436),(1204,1153060609405583580),(1207,12953239688),(1208,1612350795784314959),(1209,103366375276596),(1212,136354543165644),(1213,34155622684767196247621664),(1214,9187527987483609169974),(1216,1008924524165496928),(1217,100616321007668),(1218,117112082825268),(1219,4501514514075646296096),(1221,4501428928088392564768),(1222,136352931922057),(1223,1855536379099480096),(1226,633901773896032260549343879209),(1227,3579060203603771187241),(1229,3416405),(1231,1008923424519667808),(1233,118211795779636),(1234,3514721),(1235,1153060604707446836),(1236,1445708813008764960),(1238,97868145918004),(1239,15827743316089871400992),(1240,15237834846085579464777),(1241,2941237),(1242,11437373169107428777991),(1243,1139514621251829812),(1246,13209309964186497179680),(1247,1139543211977121952),(1249,139104395993301),(1252,3137857),(1255,19647332212727234408218646),(1256,140754200436937),(1257,135802303709236),(1261,32038969464754120205443078),(1262,15200626083972602404881),(1264,210014103650355),(1267,454896551404675113),(1268,124807187562548),(1269,16712007863),(1271,136349441753140),(1273,124805576818740),(1274,8855446084306689687696),(1275,1080945831702069300),(1276,262470492037476332793191841836),(1277,17181909207),(1279,17181909175),(1280,117110606028852),(1281,7933005284632488460420),(1282,1107986125593690175),(1285,120960709206164),(1286,5111761501465225093724939937620132),(1287,9335137994716479037604),(1288,116561655029832),(1291,210014304976958),(1293,51177428023221085646273462404129300486),(1294,3416373),(1295,8117526748222268145716),(1296,139102919499972),(1299,30528992889958886600376340),(1301,1117016417277452433),(1302,619044981234851520566003335322),(1303,19647258416744840498020384),(1304,29319845709414273399390228),(1305,1441187619047546897),(1307,123709488218312),(1310,1153060607592603709),(1311,1031448024156020871),(1312,8597142120531425009812),(1313,3383655),(1315,210013231210558),(1317,116010759012502),(1318,210013029646387),(1319,7010483406423381401742),(1320,110511657099316),(1321,15384967400829514850324),(1322,13577312605486631624745),(1324,864791188107345973),(1325,11806353092076122742801),(1326,1396146124611723286),(1328,1139534415213010996),(1330,2398346975799809458208),(1331,279804976653788186213557207060),(1332,1441205211435073591),(1333,2398346975800010735636),(1335,110510986133649),(1337,120960709206068),(1339,1396151622304153638),(1340,118208238608436),(1341,139104865665236),(1345,123704789999668),(1346,9126993941),(1347,279807697917532493240246542368),(1348,3210062261838185570326),(1351,3578961114515559039014),(1352,1540284404713799750),(1353,116558232870965),(1354,135802303840308),(1356,1010265461698437987236542169120),(1357,3449161),(1360,29319919473868721944264712),(1361,4501428926438655279142),(1364,131406069620886),(1365,1139547611097391305),(1367,3449129),(1368,1661854653530554376),(1369,70126110207819734737518663),(1370,1387141674270367780),(1371,3726548576804404535316),(1373,15237433991082717667369),(1375,1589804757013643302),(1376,3468280652822214918176),(1377,136905372770529),(1380,1603336997244936233),(1381,4501442454832206561312),(1386,8449613206687674122437),(1387,1396151622304178214),(1388,1860040526871846953),(1389,1860048775021256742),(1390,3726625144595475243049),(1391,9150404762425725722646),(1392,1589832797177438249),(1394,1531274456545656883),(1395,8412616123095850721344),(1396,125908847075461),(1397,3578961118363849736228),(1398,19647332235247982129446932),(1402,12544240884268099321929),(1403,1540278906215882774),(1405,1531305793096949828),(1407,12986944727637813633041),(1408,8117526769664624165012),(1410,1585320400316342304),(1411,29319845686892426971840520),(1413,74355948493302104738513046),(1414,89466414285207456702578724),(1416,279804977834523939713378205728),(1417,135800693096500),(1420,89464680070542517336350758),(1422,13577312598339336282153),(1423,732915817959602118987337768996),(1424,900799097895395409),(1425,1878051627853185044),(1426,8560284658432313163912),(1428,34155880939179279103819796),(1439,7464206541841843005539712053641282),(1440,1585329197751713869),(1443,29319845686888028522807328),(1444,1441187617906696224),(1445,4868332964281059952614886513688712),(1446,9187528003976283455560),(1449,10067517576),(1450,13490110609),(1452,18777495598732707710884519303411277865),(1454,927845989125062799),(1459,1013430876867526816),(1460,210014304952407),(1461,8302025743298712887456),(1463,12953510024),(1474,210014909112414),(1479,9150584977888808198276),(1483,1139528917520589001),(1498,1139547060267884750),(1499,1860048774350053438),(1500,11208491143),(1503,4058720597062372016160),(1504,202317723697200),(1511,1153060609605869629),(1515,141304224686144),(1516,1153045214095081632),(1518,9445818456958974943392),(1520,10738647173),(1522,8855337980865685413952),(1527,1112516666678870180),(1529,131955623321684),(1530,1080981571735781447),(1544,196819964174374),(1545,34155622684767196247564320),(1551,1080943079768596521),(1559,70126110207819738898407560),(1563,139104932602039),(1567,1139534415078768788),(1568,1139516821281816738),(1574,12282232980),(1580,16712007895),(1581,136905372737737),(1583,9445818456959444811983),(1595,13577312605487772336145),(1596,12101573072442572177416),(1600,262463237744544753136515039236),(1604,1612350795784052777),(1605,123314603042287727034376258),(1608,1612349146516611113),(1610,11806425149670160670752),(1615,436899197338763296),(1620,193520556793888),(1623,29319919527918514005606420),(1629,1139527817807634633),(1631,136354408882380),(1632,9335169512216416821431),(1633,196820165500998),(1638,136353871487108),(1648,195720318328900),(1651,25636462686),(1657,108312969494662),(1659,1333088032240345093),(1667,19647332235249081641074710),(1670,14905446628855839596585),(1673,19647332181198188725927944),(1676,1139540462862303419),(1678,1117010918779699332),(1684,1117025213370474697),(1685,8412674679794329354372),(1688,9445872508951535780027),(1689,7010555477762455486575),(1692,14942340134597927993410),(1694,423372453793161254),(1703,2398324453952777879560),(1718,139104933036257),(1722,139104932864183),(1723,1139534415078654100),(1724,9445872513900143747292),(1732,29319919505397767827881992),(1741,139104933036273),(1745,136905708314825),(1748,1612349146315546697),(1750,1187975),(1753,34156213124709237045723168),(1755,66796730625444760787353622),(1759,9335178527112722612397),(1761,136901480038575),(1763,1108003720128938134),(1769,93702007797182400056147986),(1771,4058725100662469214230),(1773,120960709206212),(1778,8560253131035562279046),(1779,1855527031841275912),(1784,12544240884268099248148),(1785,195720318328868),(1790,869298093988085922),(1791,120960574963845),(1793,11363937476332505939988),(1803,1441205211435032629),(1804,1013431976714698897),(1809,139104932995273),(1821,122060220711095),(1835,139104932995287),(1836,1080994217999245484),(1839,3726665689087957319702),(1840,9335137996365948010660),(1842,34156213174253781957345348),(1850,9076798003793328914582),(1853,1396163716931960851),(1856,13577312605486161862673),(1857,135254628819094),(1866,7932955736241568268438),(1870,1139547611433148648),(1872,13221675141),(1874,122060220833975),(1879,13134536697925339783204),(1880,123155436830816),(1886,139104932864215),(1888,122060220211335),(1906,1139547611097530583),(1907,1157562007659872340),(1920,508962289538809894),(1925,13577312605487772540976),(1929,262470492037476332790507159556),(1933,11363649242107862130708),(1942,120960574890117),(1948,1396149973036736553),(1953,136904567349449),(1955,140754200338633),(1959,118210252169382),(1962,454893802491346985),(1967,117108727005331),(1968,118209782218888),(1970,13490380945),(1971,1396161518579933222),(1976,1139534415213011077),(1983,10773132750418941878293),(1986,1860038328989589566),(1987,1445707163271503934),(1988,11363649248705133223956),(2003,11363487112520941248532),(2004,243207025469734916),(2009,49183585957740771079483117211096236036),(2011,1387137825308483604),(2015,122113314174702019414458412),(2016,1612349144436236329),(2019,15100993684),(2032,14905446628856040955950),(2067,1878056575655624781),(2069,1139543209829392546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695528 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24f479c80e50471 0x57c3fd8a330e76 0x6b619f811f0242 0xdc49a83e11625) (w 0x33cc39783950766 0x3ec07a82ed1bca 0xcfc0d680eb1d62 0x19d43348889036e)) (q (w 0x15c00788a109be 0x1704057890881eb 0x240c02b800f1142 0x3f444440fb8b76) (w 0x2b207dc0f501f6 0x2224486864f1652 0x242400788a1015e 0x47c09081550196))) (q (q (w 0x17042dd890301f6 0x2b602b84df01ea 0x24244e886a91219 0x22240db833f03be) (w 0x2284056805f00ea 0x83203ac057001e 0x1e2056c10101ee 0x27fc1fb832507ba)) (q (w 0x1fea07ac25500ea 0x5540af805f0a42 0x2a2207dc11d023e 0x39407d80eb15ee) (w 0xcfc2d3802711ce 0x228407a8889036e 0x235c1e38057001e 0x61414740f580ea)))) (q (q (q (w 0xb3c168890d062a 0x75c1d440fb855e 0x3f843a68131156a 0x3ec67b86d10daa) (w 0x1eac39d8fc10c22 0x3b450e87110eb6 0x1cbc399893d01de 0x240c01389091512)) (q (w 0xcfc15182af15ae 0x241445d81b7085e 0x9b458f40fb878e 0x1ed2080c215030e) (w 0x2f04312813188f2 0x246c3e941878c0a 0x61a0d6c6051486 0x6b438587b90202))) (q (q (w 0x106c22b854301fa 0xc4c484858904f2 0x24344ff89eb0d52 0xf1c07a80fb1112) (w 0x228402b807511ae 0x15e41588bb001e 0xbfc10640759216 0x3d6039807b03de)) (q (w 0xa8a07dc2ef1d39 0xf5c4cf4101836e 0x12e44c08a0b09ea 0x61e02b88f50cce) (w 0x134109819903f5 0x153462f404d8386 0x16404a8884835b 0x67c2d241cf913a))))) (q (q (q (q (w 0x28fc10641d78616 0x1340fa41df90ce 0x7be5ee800a809b 0x7d62fe819b0b3d) (w 0x806039807b0419 0x25ca0f4c1e90241 0x36c43f42158332 0xcc410a40f781ee)) (q (w 0x89603a88f4842b 0x31da010c0210819 0xa545b3423984fa 0x6660cc83f28493) (w 0x16e037805b0499 0xb2212ac2bb05b1 0x95c0e5426d8796 0x95e5f0835a8397))) (q (q (w 0x21f2029c0530395 0x41449741cb801a 0x1a3405885ac851f 0x2a058ca7301ca) (w 0x18241ed42c98a4a 0x38c10642cf80aa 0x12e4072814485b3 0xa4c04383aa85db)) (q (w 0x240b086da8663 0xde40e08c4086b7 0xea6004834d1e9e 0x11dc2af816b0819) (w 0x6e40ee43ab8a76 0xe4c44141dd80ca 0x11c43078bbe875f 0x5247b043bf8a82)))) (q (q (q (w 0x224c1edc37707b3 0x29ac44943dd94d6 0x37410083dd171e 0x32c25c815b063e) (w 0x12e46ff84d707bb 0x32fc0488d1c87c3 0x12e41f08b971bfe 0x144428d88f10012)) (q (w 0xf8633380fa8123 0x90c19f83fd14d1 0xc7c477809d01fe 0xfce048851b07c2) (w 0x4ba200ca6b1121 0x18141fd80a3044e 0xe641d7888b0fda 0x145418f8401049e))) (q (q (w 0x36b40aa814906ee 0xeec08184230242 0xdbc1c98201041a 0x32c1f0838b01ba) (w 0x282c6ff8537072a 0xfcc25c88dd1bb6 0x144426f80910cce 0x4be49480918012)) (q (w 0x4bc1ab85591189 0xd4458540918122 0xbbc62c43af8012 0xfce33383928777) (w 0x24609783bb0121 0x4be0c682d51591 0x224a16ac55515a9 0x12e416a874f0296)))))) (q (q (q (q (q (w 0xe54097891502b6 0x135c26a80cb063e 0x24428888f10972 0x1efc7d381a48297) (w 0x9e439e8741143a 0x52e28d814a834b 0x6943df860714a9 0x27444241a58e82)) (q (w 0x32c50588ef0202 0x60204ec0910a22 0x222a200cab70c8e 0x100416a831313d6) (w 0xe5446e85370202 0x371c1eb83c11bb6 0x37410686670206 0x144425c8dff1416))) (q (q (w 0xb5448944018012 0xe54200831f025e 0x2428888dd1bb6 0x21647db89f88803) (w 0x287423a855b038e 0x1cec39e81a512a2 0xc7c0ad836714ce 0x2fcc13c851d0a2a)) (q (w 0x100447588b311de 0x2760a58091013a 0x1cac4a889e11e35 0x322c52a87c50f72) (w 0xe1451341a59a72 0x1c7438f81a50712 0xc5c11381e30366 0x9e4302818d0b0a)))) (q (q (q (w 0x27628d809c834b 0xe1615781b7151d 0x1aa477289ff12fa 0x16d462c43898c2e) (w 0x4ba1c4c389122e 0x376c50583950196 0xe2472b88f3063e 0x2740a580910a22)) (q (w 0x2ec19c40918a36 0x1fea04ec33f127a 0x7041d740bb93ba 0x27e04f82f303ea) (w 0x240a0a5cebd0c59 0xe5418f812f05aa 0x222419b837683eb 0x55418f8a6b07f6))) (q (q (w 0x24241c5890307fe 0x7d4333867505de 0x37fc06581871302 0x12e446e8ddb1416) (w 0x61e0a5800911ce 0x235c2da81151205 0x121a0facaab1dca 0x3e245e0833b0682)) (q (w 0x1c8c3dc888f1f6e 0x222408283a30e76 0x7d448482790202 0x7d6316831f01ae) (w 0x216438c80211f7d 0x1d5c3d387db0406 0xe6c3028a530e7a 0x161430288d7044e))))) (q (q (q (q (w 0x19d44818909060e 0x18b40fa838b07c2 0x35c28b851f063e 0x52c1b78667120a) (w 0x860488511030e 0xf0c41081ad0015 0x41456f414b8d5e 0x153c0a5418781d6)) (q (w 0x6b60b6837c8297 0x32c06b881311e1 0x984047880283eb 0xd841af8e8102aa) (w 0x154302873b0f72 0x224c278833f013a 0x3dc447081031d82 0x23c41e9843b1d4a))) (q (q (w 0x52c2a78925063e 0x9245b58a368407 0x224c335854902c6 0x926278831f14d6) (w 0x127c08e8a9303e1 0x5540ab85791006 0x130c0c384f10492 0x14440fa854f0406)) (q (w 0x24a404880211216 0x28f44f340218042 0xcdc0624091817e 0x181415441f58c0a) (w 0x1b2c02483468493 0xd8618386768553 0x19f42f3823f0551 0x14645df878d134a)))) (q (q (q (w 0x18142b489870b62 0x16404a8892847f 0x37fc1ba837e812b 0xaa647884b909ae) (w 0x22ac1bec5110a36 0xb3a1bfc90b0042 0xa7c16a8d1d03ea 0xe94449892502c2)) (q (w 0x2adc48a83b50062 0x8341d28893055e 0x135406580dd072a 0x23c425c84d71bfe) (w 0x146c01088ab0a22 0x142a0fac90b06fe 0x37fc26a8817199a 0x196c340851b11e2))) (q (q (w 0x14442f78d7912d2 0x10a444942cf97ae 0x8341ca83a50b0a 0x37fc26a80cb01ba) (w 0x144447884b909ae 0x212a1bfc0211156 0xe2628584f30a12 0xb3c48a851b06fd)) (q (w 0x22ac49481f506fa 0x24a20fac90b0042 0x22ac0fa817182e2 0x13f443e41f58042) (w 0x179c0a480a306ee 0x399409083fb0fde 0x11fc30280ff1b5a 0x226c4548201041a))))))) (q (q (q (q (q (q (w 0xfac29b839501ba 0x376c5058dff0726 0x227445684b911ba 0x144428d851d0a2a) (w 0x2284452866706de 0x3c1c588a30b0a 0x28e004802103ea 0x316472b82d50625)) (q (w 0x371c1eb8ddb11ba 0x37fc10686670206 0x2450580dd0972 0x146c44e88ad059f) (w 0x3c01088a10a22 0x7d40d880a303ea 0x28e66089288043 0x24a20face830015))) (q (q (w 0x14c74a437d812a 0x14e02a87170cc6 0xdfe27b85490015 0x3102109c0090425) (w 0x244db43b58012 0xe46004839087af 0x37f21f0c009082d 0x241a843ff8012)) (q (w 0x1006004902a86a3 0xa22202c0091601 0x244a542898012 0x8be004822e881f) (w 0x287a068c00901a1 0x2450144118012 0xfe004803e8827 0xafa0fbc00903ed)))) (q (q (q (w 0x2402642bf8012 0x2094207821c8013 0x22ac47882a906ea 0xb2c05c8196809b) (w 0xabc169813f043e 0xb2c2a083088173 0x12bc05c83230636 0x266c4a884c90c8a)) (q (w 0x1e3c3c6872b0dfe 0x15ac1ce83970f32 0x2e606b847f1462 0xffc0cd850503e5) (w 0x2645a5413f86f2 0x4fc1da834f012e 0x20414c80ff0142 0x2e40aa81591006))) (q (q (w 0x232c48e80211126 0x1624470890b124a 0xa3414082c48133 0x19ac08281610752) (w 0x22ac02680990143 0x6142e481fa8133 0x256c10840b980be 0xb4c2c986430636)) (q (w 0x200c14c80b91d5e 0x158c09a886d0a76 0x1de439582af1196 0x1efc3cf877112a2) (w 0x31e423f899b0f1e 0x846f887750eb6 0x249448a839b01ae 0x284449809911c2))))) (q (q (q (q (w 0x13648588ab009a 0x18140db8ab11e15 0x3a0c41289428133 0x1352050c4b90a16) (w 0x1dec278882505aa 0xe9a05cc0ff0972 0x31419b80b909da 0x3fc0b080a10c0a)) (q (w 0x28205cc8f1124a 0x2e4449866b020a 0x1cac50d40b991e2 0x9040ee87af04ce) (w 0x6344f38c891eaa 0x2384465891d055e 0x60a09ac915124a 0x2e409a8893074a))) (q (q (w 0xe5c5ac40b991e2 0x28c46d9853b0a82 0x5d209ac47f0542 0x21b43ab877704da) (w 0xd2c4a282f10e52 0x39d4005413f81ae 0x54415a842300aa 0x65e07f85371a72)) (q (w 0x84a0eecae10ac5 0x2c28381291b7e 0xad42118651012e 0x34e40cb814f02a2) (w 0xc543ea81dd0a6e 0x4d40ac8803027e 0x18140628337068a 0x11fc465891d0042)))) (q (q (q (w 0x58407f88e101ae 0x14e0298150812f 0x14c29b886f0ac5 0x5841a68f4f035e) (w 0x8404b8893020a 0x245204bc8e108fe 0x2e406b8097022a 0x13447089251216)) (q (w 0x374100404d9156 0x1360268928812f 0x5ea05cc0e30741 0x203208ac3ad164a) (w 0x1344558129810e 0x4fe4d98f1a826b 0x7fa0a7c3a30f71 0x159c7e081518a6e))) (q (q (w 0x290c1d189a51126 0x9ec31287b90f86 0x84074880302b2 0x200a0bdc0ff0c0a) (w 0x3fc0bd848501d2 0x22ac0268135124a 0x1cec534404d9216 0x15aa074c31f013a)) (q (w 0x3a444983a30f1a 0x11fc0ad802101fe 0x5ee4a2856a826b 0x249447081350099) (w 0x3a449241359216 0x4561878114832f 0x18141d187b90471 0x4140af880303ff)))))) (q (q (q (q (q (w 0x65c449892507e2 0x136485804d026a 0x80a09ac1711155 0x1c8c34e88f10a52) (w 0x134492809d1252 0x18920cbc04d026a 0x9f40a7c605029e 0x6b44018483026a)) (q (w 0x224c49288e1020a 0x224a09ac04d032e 0x5340294203832e 0x19ac082854902c6) (w 0x153c71d80550216 0x14e101804d026a 0x24a42a78bb50aad 0x4141bf849309ee))) (q (q (w 0x14c0cb88930cd6 0x22ac1ad804d809a 0x281452640539252 0x56c127410b855a) (w 0x137c19f8022826b 0x56c157831f1196 0x2f720cbc0530047 0x1abc0a58bb502c6)) (q (w 0x242c4948203809a 0x4bc48a4197832e 0x32c1ca83dd05aa 0xc7c04484d709aa) (w 0x24a400284b900a6 0x19ac08284b90a16 0x65c44981831d4a 0x247c67040059216)))) (q (q (q (w 0xa2c3cf878f08ee 0x6443ba899b1462 0x2260ea8df10736 0x169403d843f0771) (w 0xd44148819b03f6 0x17bc185809f06a6 0x21b439e83aa813f 0x2514178817b0aca)) (q (w 0x4be06b815b063e 0x232c04f80891229 0x24a447888e10c2e 0x56c465891d025e) (w 0x1447088f101ae 0x224c33581051216 0x840268053032e 0x2ed40a540058406))) (q (q (w 0x16002892880a7 0x1b9204fc8ab0252 0xc448a8091060a 0x54a048c893000a) (w 0x141c1558a5d01d6 0x1a043918d79127a 0x34a412e825b0696 0x18e42898683062a)) (q (w 0xa242f782c30c82 0x35c38389150b6e 0x134358809111e2 0x27c44988ab000a) (w 0x100402640919252 0x24649488ab0122 0x18542fc82910c75 0x21c15f81c1075e))))) (q (q (q (q (w 0x19ac18280ff0526 0x28e0518004813f 0xc9c125807d07a1 0xc0434441298b6e) (w 0x37cc09e85b306ce 0x1e7c37e873d137a 0x1c9c3948a1d1486 0x24540c68f890e46)) (q (w 0x28c47880d70252 0x34a44258423013e 0x8c449866b1d06 0x185c01080ff060a) (w 0x56c18f8005009a 0x5c4011c90b0122 0x13dc029804c8123 0x8c1e988f1030e))) (q (q (w 0x2444558929000a 0x1ac13d8098800b 0x150429d85f48047 0xa841cd83970f26) (w 0x13623f856b1462 0x25446e3836d1075 0xcfc12440539486 0x174c2ec8399114a)) (q (w 0x12642c80488123 0x254404e8c111986 0x36cc3c6826b1486 0x26630282270ad6) (w 0xf0407583e91985 0x199c19f86f507f6 0xd1a04fc6050972 0x4841e08155135e)))) (q (q (q (w 0x199c41d85371b8e 0xf6475240a381fe 0x11fc05140d786ee 0x2bb45428d068147) (w 0xabc19f815b063e 0x35c05188911152 0x3c0be82010042 0x1b5c08f40a3800a)) (q (w 0x227457380ff0242 0x4f607f86228253 0x4a4074888b0132 0xe2c00784df0122) (w 0x26623f817d0402 0x266c5218951031d 0x32c2b5878f0f1a 0x1d247b0811f02aa))) (q (q (w 0x8043338099020a 0x14010847f02fa 0x55406580888133 0x244c07f8121023e) (w 0x84051809911de 0x5f4100838b06de 0x27c4444089800a 0x24240be820101ae)) (q (w 0x3c450838b1206 0x113c1e281808133 0x179457a86190c8a 0xa43aa8771037a) (w 0xcfc04e82a301b2 0x2761cd8585055e 0xe8c08f877115f5 0xe6c04e8889020a)))))))) (q (q (q (q (q (q (q (w 0x2284481809911ce 0x8404489051212 0x8041c5836f001e 0x2212044c00502fa) (w 0x35b403f40998e92 0x140d88088813b 0x7fc0af87f48113 0x3a444181051ec2)) (q (w 0x199c4718d6d11ae 0x3c44d817d0402 0x226002808911be 0x57c1e4853703b9) (w 0x8c19b87ef01fe 0x40c2854023818a 0x2e4412809f87c2 0x19d43608313059e))) (q (q (w 0x3c33384b913f6 0x11fc01140a382fa 0x32c62640238c0a 0x21b42b5817502aa) (w 0x1d543b8878d04da 0x8c43e81050746 0x3c45280a3113a 0x3fc029402388fe)) (q (w 0x14e3338b1d0f72 0x27fc18980a10d81 0x14c01140a193d6 0x28e080802280a7) (w 0x14c051870f0131 0x95a011c47f0046 0x32544478155066e 0xc7c08283a30e76)))) (q (q (q (w 0x8c45081011112 0x652011c17d001e 0x58c34f8bd90d0e 0x28e0d8800480a7) (w 0x8a05cc3fd06c9 0x8400280890362 0x3c1c288a88047 0x24641b7812e818b)) (q (w 0x1d2206bc00f1152 0x224408280d70142 0x3c3338909018a 0x31636e88908143) (w 0x8401180a30141 0x1da2011c089000a 0x2c840af8dad17c2 0x235c6ba88e28143))) (q (q (w 0x220c082814f0142 0x226c13c817d0202 0x22401188df001e 0x1b041b04023800a) (w 0xabc09f8c908113 0x222c61b88a28143 0x19ec15340a3922e 0x83c69c81a50816)) (q (w 0x284421894881af 0xf7c2f586050622 0x1fbc4a48c768143 0xe8c3dc8f6501b3) (w 0x17ac3028d751142 0x28443e810507be 0x3c1f98f431146 0x8a050c00f115a))))) (q (q (q (q (w 0x35a074c0051e86 0x1c7438d80990ea6 0x6cc0dc8b970e3e 0x89c18b81e3112a) (w 0xdbc1ef888b0c0a 0x40426f839904f2 0xe8c39d40d78846 0x4fe13c812986ce)) (q (w 0xfc40aa831f0251 0xc143e5800b01ae 0x2841f9827901fe 0x55418f813e8017) (w 0x222206bc10507e2 0x2840808667013a 0x8c074800b07e6 0x2841f980d7000a))) (q (q (w 0xe0a005c0050046 0xbdc17c8dc30292 0x3d9460f8303055a 0x22441f881050cce) (w 0x2761f980a1018e 0xf4c4778add0189 0x2c489809d1212 0x1401183f30142)) (q (w 0x366c456400b81d2 0x2252011c00f0cce 0x32c6cd83db026a 0x13c2858011028a) (w 0x199c25c883b071e 0x463e580ff0046 0x1c443d580250e69 0x1cbc3998a1d126a)))) (q (q (q (w 0x96157833f1e72 0xe64441812f1109 0x16d41b784df004a 0x9600883bb0046) (w 0x23cc4718921025d 0xeec0128ee506de 0x238a012c0110046 0x137c1cc836f025e)) (q (w 0x946cd874905c6 0x8c1dd86670022 0x199c6cd862c8023 0x137c19a40118022) (w 0x8e00883df0c2e 0x27aa012c3f30021 0xe14011404f8b82 0x2aac0278895004a))) (q (q (w 0x44555862d0022 0x1601080050016 0x6041a386451185 0x461e685450017) (w 0x263a010c9791c31 0x4ea011c1cd08ea 0x15a4213863d1952 0x1ca450e89a50e7a)) (q (w 0xd0419d83330e46 0x172012c31f0452 0x26c47f405d87aa 0x27649288e1000a) (w 0x5844b787210245 0x1ecc7af88cc8143 0x584050818900fa 0x238404d892480fb)))))) (q (q (q (q (q (w 0x24a41ad809c8143 0x1dc1c8409d9156 0x2aec6f3407180e2 0x316240806b078e) (w 0x14494807d14f5 0x385a03ec09d1156 0x3c4a04ec15b1352 0x8cc23b80d30cf6)) (q (w 0x385c04e824f1316 0xcfc29f815b063e 0x27641480ef01da 0x23fc48e88cb11c2) (w 0x1a92063c00500fa 0x19f44a886d1048a 0x64c0c880cd008a 0x2b0405e898b0e76))) (q (q (w 0xc7c70b8aeb049e 0x11619f82af02b6 0x29ec0638031122a 0x1f448e88cb1252) (w 0x2f600288ff0a7e 0x31e29f8f870b65 0x24c06bc0dd05b1 0x57c04080b30232)) (q (w 0x15a4130880308de 0x1cec3c68363048e 0x3a6470853f1f0a 0x462076c0fd06b1) (w 0x200c0af808101ae 0x714076878d048e 0x3f4074833705e6 0x56c18f802711e2)))) (q (q (q (w 0x23fc470853f00fa 0x3a605e8893000a 0x3b603584811b11 0x1b4c0c58d0d145d) (w 0x193425a80f11f52 0x43c49580ef8372 0x14fc48e89390df2 0x31c19d815b017a)) (q (w 0x23fc47080e9063e 0x1032078c07d000a 0x5ac5828ca9117a 0x43e0ad873b0f1a) (w 0x238448e88cb01e2 0x1f4074800511fe 0x1de03b80c081d3 0x28b2060c15d01d9))) (q (q (w 0x1d2c0a481431976 0x17437282f31496 0x3744668929038a 0x23c426d8355023e) (w 0x21c00288ff004e 0x2f444980fd01d2 0x1cf428886ce80bb 0x14fc13b8a5b0ffe)) (q (w 0x92076c31f02b6 0x3740718a670266 0x3b44018a6f0196 0x9c4788031122a) (w 0x2474465815b063e 0xf7c00288ff0a7e 0x3f403e805d01d2 0x68202ec0bd1126))))) (q (q (q (q (w 0x37cc0ed842d0372 0x1f649a818d1592 0x2f66d680d70245 0x2c640f080410341) (w 0x24d455787bf03ce 0x325439e873f0e82 0x63413c815b063e 0x3761be88aa8083)) (q (w 0x129a071c05d1216 0x160431f88c91456 0x58c34589290a52 0x2cfa074c05d1216) (w 0x11bc1b8861f085a 0x15143aa87b90af2 0x18145db85370a86 0x14a4003858904be))) (q (q (w 0x9c47880e90d7e 0x58c49288cb11c2 0x242c002835711fe 0x212a074c33f00ba) (w 0x58c345881504b2 0x200c049808e81e3 0x35c22a826104fa 0x14a42028f2d0196)) (q (w 0xc7c49280f10d7e 0x174485835702c6 0x3c601388f0811f 0x23fc0748087011e) (w 0x38e44980e3000a 0x242c07189c31251 0x1447f80f100ba 0x3f1c04b835481c7)))) (q (q (q (w 0x242c07188f102c6 0x1447f802700ba 0x1741be890a812f 0x3a64df892881c7) (w 0x48e02e81631215 0x2ba42c183950461 0x2a6c48a8da906e2 0x1ee43de86cf1486)) (q (w 0x15e42378a550f76 0x7e412f86050a6e 0x174485809711fe 0x22ac002831f0246) (w 0x238449288f101c6 0x38c294892881c7 0x9c478805d1216 0x23c2071c00511fe))) (q (q (w 0x242c074c02701d2 0x1447f80e300ba 0x3a447f40e38246 0x48e2948a7a81d3) (w 0x25c080855d1251 0x4a6492805d01c6 0x157451083f9011d 0x15e414a892914f6)) (q (w 0x242c071800502c6 0x4ac48a412f80ba 0xc7c0ab8a7b14ce 0x46c45586bf0196) (w 0xa54093898d16de 0x58c07e857b0af2 0x242c0718097000a 0x224c492880300ba))))))) (q (q (q (q (q (q (w 0x293c12b4127825e 0x3f41a6811d16ba 0x28742b88914825f 0x29ec39e812b0b2a) (w 0x1afc18f815706ce 0x124c2c0812f1156 0x140b189790aa2 0x9ec02e890b01c6)) (q (w 0x224c04b8803124a 0x24a2093c1270252 0x242c00281270246 0x58c074412780ba) (w 0x49c02e890b000a 0x8432a8cba824f 0x6bc06b810d05fa 0xd7c58c811b066e))) (q (q (w 0x224c39e870d1132 0x9e418f808f0d9e 0x4ac79688ab122a 0x1453d80950246) (w 0x38c041849f012e 0x174485812702da 0x5b40748929124a 0x1402e890b024e)) (q (w 0xb344ed82d08043 0x1fec04d87f480bb 0x249a041c7f91002 0x10e00289010086) (w 0x14fc0af81670105 0x1d40078be5063e 0x23e0108005014e 0x3f412389b10f19)))) (q (q (q (w 0x2740af88910106 0x14fc1b7808f1232 0x29c03a800f17ca 0x20a047c021000a) (w 0x237c302815f0946 0x3c29f8be5011e 0x14053802100ea 0x23e04d80a68107)) (q (w 0x7ac5504095800a 0x2244115846500be 0x24645fa88ef013a 0x3c29f8be5012a) (w 0x29c000836f0042 0x13fc00b4095800a 0xc7c127833f0196 0x14053853f02b6))) (q (q (w 0x12c19b8c12802f 0x3f411580d703d2 0x220c33489eb189a 0x237c469853f002e) (w 0x56c18f8001012a 0x14053800f17ca 0x29c03a80430042 0x2f200bc0050106)) (q (w 0x12e0af80438102 0x285a03ac005014d 0x25441028adb05ca 0x32c701805a8107) (w 0x144423784d7080e 0x1c8c3c685650ad2 0x1ab43fe80870106 0x1433a86770caa))))) (q (q (q (q (w 0x2560108307055e 0x181419f895d1c2d 0x3c4524095812a 0xd0c7db81fc812f) (w 0x18bc391878d068a 0xe1c54c40bd8ebe 0x2f43c682eb01a6 0x25c3af8811020e)) (q (w 0x4040db82af0186 0x13f40dd8f00817b 0x2d042b28ca90282 0xc7400880830f1a) (w 0xc8c04b86770d5a 0xc1c04a831f0636 0xf7c01080c3017a 0x3c0444011804e))) (q (q (w 0x8429f8011017a 0x128c02587ec8023 0x3c034887d0082 0xf7c00888850c0a) (w 0x1d4010853f004e 0xe7c4894011802e 0x93c02281850196 0x2244477831f06e6)) (q (w 0x14fc00889190bd6 0x30c013801707be 0x1fba008c02100ea 0x55435687fd0086) (w 0x10e00788ac8083 0x10618380410ced 0x26d473d817300b9 0x204439183450686)))) (q (q (q (w 0xabc0db875f0c5e 0x12c007887c8097 0x25c29f80430082 0x440ad81590bd6) (w 0x30c00b83df000a 0x228a008c02100ea 0xc448b4041801e 0x2da41438b848097)) (q (w 0x25443cf8971042e 0x161439187271486 0x6bc05682f880bb 0x1ea47d98c110032) (w 0x1f8c3ee83cf0e2a 0xac41598b850302 0x3c6c7db82ad0c8e 0x17430280210cd2))) (q (q (w 0x3eca00cc36f031a 0xf3c38a807d04e2 0x2e140c087e30fb6 0x17416686470562) (w 0x197202ec36f031a 0x1ea4133878d0a02 0x320460881e315b6 0xc6c1918139025a)) (q (w 0x6406680d300ba 0x28c302853f06de 0xb8c2f580971b46 0x9c20483df0cd2) (w 0x4244fc40198042 0xcec32383cd08fa 0x2da45c280a50c4a 0x339c0e3897b0c0a)))))) (q (q (q (q (q (w 0x254450e87bf0a7e 0x1cec39e87411486 0xc7c1b78279192a 0x2724085405d8812) (w 0x20044a48a2f14b6 0x244c23280fd031a 0xc7c02e853f0062 0x1d24204801906ae)) (q (w 0x660108669004e 0x10c61b8f650fdd 0x4400c815b02b2 0x4603a80170042) (w 0x89200bc00f1139 0x73a008c0050022 0x18b40538001046a 0x440108559000a))) (q (q (w 0x17600788a88033 0x19da03ac2350e91 0x8d4152800705ea 0x404152407d8d56) (w 0x18b403e8083846a 0x4400285590042 0x8d4469407d8032 0x842ac862d004e)) (q (w 0x14053801100fa 0x18b4013807480fb 0x1405380758ab2 0x1f6008807d0042) (w 0x9c044c23511dd 0x1f401085590c5a 0x1f60088005014e 0x20c01086ab06c1)))) (q (q (q (w 0x442ac862d000a 0x6603e80190042 0x640088d750041 0x4401085590c5a) (w 0x18b405380010112 0x440108559000a 0x665f288a08023 0xd8417a800711a5)) (q (w 0x1f604c86ab0cee 0x339a041c00f1135 0x2262ea85d70bb6 0x19dc008832d0041) (w 0x256010801105de 0x28e01083e70021 0x27ac490809d1129 0xbbc00280a706de))) (q (q (w 0x28c00880210d52 0xd1413f4095812a 0x8247aa82230686 0x185c0e480c5017e) (w 0x841e380970022 0x25e00280a70a7e 0x27643e832d13fd 0x840078011012e)) (q (w 0x5dc1db81a8801f 0x17bc329859f0b3a 0x16d419680430cde 0x3c02080110042) (w 0x25401080170042 0x375c0d78d32801f 0x1062c283c71cbe 0x1be400a80ef1521))))) (q (q (q (q (w 0x31c087833b1272 0xf7c1b78a5902b6 0x2244cb83c706ae 0x5600280a70a7e) (w 0x57c6d680d71899 0x544ff86a9100a 0x14fc06080210022 0x3c04a8005014e)) (q (w 0x2264cb8098802b 0x3c04a8021002a 0xd82007c005014e 0x840088083065a) (w 0x1429f80a6802b 0xfac02588e2812b 0x841f580108097 0x25c4908044812f))) (q (q (w 0x44025801506de 0xfac44a40158042 0x44177801513d6 0x5600780950042) (w 0x544698ee706c1 0x3c01080110c2e 0x19445e789e6802b 0xc742e0866f017e)) (q (w 0xdec041832d0086 0x10e01080110c2e 0x5402183850029 0xf40124043801e) (w 0x1fb453780cb01ae 0x20bc0ad80ed082a 0x223403485ff0caa 0xdbc35489ff1106)))) (q (q (q (w 0xdec00a809d012a 0x4400780430c2e 0x9600280a70042 0x94471804f1129) (w 0x3c00880210086 0x180c2508636804b 0x23b435289610fee 0x19e439d87e3132a)) (q (w 0x3b9c479893d0e6e 0x14fc19f8a771546 0x1405380110c2e 0x8404c81b7055e) (w 0x9444e8b4d11a6 0x84007837b002a 0x18b2007c0110c2e 0x89401080111386))) (q (q (w 0x18b200ac00f000a 0x89400a80990656 0x140088021001e 0x1600280a7004e) (w 0x23ca007c29b113d 0x3c4804011839e 0x34e414b8718801f 0x560ad8b051952)) (q (w 0x239a010c52d0591 0x284446a40258022 0x3fc18281f48087 0x12e4108052808b) (w 0x13e6bb8783187d 0x67c18589f31cc1 0x2c4c04f4053800a 0xc4072819f077a))))))))) (q (q (q (q (q (q (q (q (w 0x25600283e30972 0x273c6a7806501e5 0x1b4c520863b04c2 0x6dc18a87c705be) (w 0x1cea032c005067e 0x2994534864b15b2 0x494109823b00ca 0xf040f888cd016e)) (q (w 0x137c0ad8d1d053e 0x23840db891d0972 0x2aa432b84cb1156 0x395c66688930a16) (w 0xc400680e50bde 0x29cc010809505da 0x19600284b907c6 0x144fd86670161))) (q (q (w 0x9e419f80b8812f 0x56c4498065124a 0x2984485800d1156 0x841f18ccd012a) (w 0x19ac002809714e6 0x8404b8ccd0a16 0x16bc25c8a7307c6 0x5944704021800a)) (q (w 0x25600282c080cb 0x26c48585290dc5 0x2c4c0328095124a 0x3940cf80530b36) (w 0x7a029c0050062 0x1447080658d52 0x14c0188997012b 0x1960028064813b)))) (q (q (q (w 0x464385805f03ed 0xbcc0d7815f0df2 0xdac44c80c7066e 0x1429f80c11006) (w 0x2744498325062a 0xc4072809500ca 0x28202fc00500a6 0x11b204ac05f0062)) (q (w 0x99204ec53f132e 0x224204fc0050062 0x27404f80690136 0xc42c4805f012a) (w 0x1042029c0a700a6 0x14a40278ae91032 0x140728053044a 0x17404d8056809f))) (q (q (w 0x22ac44d89670a1a 0xc401080a7009e 0x14072800d0b5e 0xcfc3028a868043) (w 0x141948d308063 0x1cec3c68272809f 0xcba011c0230c66 0x24f440740538c0a)) (q (w 0x6dc2d9873b00af 0x2406d820c80bf 0xf5c1948037050a 0x39840eb89e913e6) (w 0x14185819f0bde 0x83403d824c8013 0x1400485ae806f 0x13c405589f48013))))) (q (q (q (q (w 0x16c0fd8103080e 0x21c2cb8115006e 0x140cf82ff061e 0xf5c12a821280b7) (w 0x7ec03789a70386 0xbfc01b800500e6 0x6bc1054069800a 0x15ac130878d03e6)) (q (w 0x11fc28d815b1b66 0x24944708605067e 0x1a407a88f11126 0x67c01085af00b6) (w 0xd5c00486c3014e 0x16ba004c0050ab2 0x5419e405b800a 0x3464109406982b6))) (q (q (w 0x13d4064841280f7 0x197c1d98ccd0712 0x283c125826f0ca6 0x18c40194095800a) (w 0x39842d18077045e 0x198415e82bb0df6 0xce00285ef0042 0x1c643c783971645)) (q (w 0x327c28d833d00d2 0x1cf203bc33f02b6 0x83401e80771036 0x146c06580e101b6) (w 0xcc16f403d800a 0xf2c11e4033800a 0x17c39e864d056e 0xcc18a8a6914ca)))) (q (q (q (w 0x8dc401815f007a 0x146c0ad8c9f077e 0x84478833f123a 0x8da019c8e1036e) (w 0x11dc219405f82ba 0x17a43c78137072e 0x98c03b83190e32 0x29a419e8b4900d2)) (q (w 0xcfc0ad8c9f0a36 0x9dc17d8afe80d3 0x19c001406b80d6 0xb9c0ec82b700c2) (w 0x1cfc4e7893d155e 0x200c47682770e76 0x22c0db815502be 0x2540c281a7067e))) (q (q (w 0x2c32001c0050b5e 0x333439f815f155e 0x69c034803d1006 0xcc1df806b030a) (w 0x247430b8589036e 0x23c428d833f11c2 0x16c002815b0042 0x2406188930006)) (q (w 0x6dc016400391fe 0x2494016c60500a6 0xc44980090067 0xc00688aa8007) (w 0x840784003800a 0x3b9a001c0030013 0x3d0c05386770002 0x1417a85af0042)))))) (q (q (q (q (q (w 0x19e01380a68003 0xc34477806998b2 0x16bc01082f50002 0x3b9c33b4001800a) (w 0x842dd806900d7 0x8418688ee80d3 0x1de00280690b5e 0x1cf4532899b15c9)) (q (w 0x256010830c8117 0x56c1df803d0959 0x6dc19f805f1002 0x25402e891911be) (w 0x1a400085af0186 0x22bc002800300ee 0xc01085af00d2 0x113454a4001800a))) (q (q (w 0x194c29f8445033e 0x19dc7a18675014e 0xe2a01ec0050b76 0x8404d88e50062) (w 0x56c010803d11a6 0x1401080170b5e 0x29a00bc0030002 0x15f2018c0270716)) (q (w 0xd9439d803d867e 0x419f803104f2 0x3d1a018c003002e 0x56c018405d8d82) (w 0x3d0c3fe805c8063 0x17e002800d0042 0x1c2433887fd0d81 0x840cf82f50716)))) (q (q (q (w 0x156430b805f001a 0x1400080310006 0x290c2b684f080d3 0x15ac0ee878d0a6e) (w 0x1de30280ff0a36 0x1da038c07107e9 0x185c02f808308fe 0x5c03480670ab2)) (q (w 0x1a600080310006 0x3fc3f780710241 0x140aa800d02b2 0x1c63338c5902fa) (w 0x156402f806900ce 0xc400b80010c2e 0xa9402e40178006 0x185c2ac80211e86))) (q (q (w 0x72c1ab80030002 0x36ca018c005002e 0x11fc01086050486 0xe2c13c80311106) (w 0x5c0e580010006 0x5c0e5815b000a 0xc4441808f000a 0x23c2000c001002e)) (q (w 0x8447788e71586 0x1416e40038002 0xc600282da802f 0x36a02ec00505c1) (w 0x14070405f800a 0x1de00280e680d3 0xae2041c0050579 0x140d1408f800a))))) (q (q (q (q (w 0x27e00286e2812b 0x27da050c00513dd 0x144b940a3800a 0x2ae0028982814b) (w 0x268a058c0051309 0x144d640b7800a 0x2fe00283d6817b 0x1cc2060c00514a1)) (q (w 0x143f840c5800a 0x3260028a78818f 0x2a52066c00512cd 0x141b540d3800a) (w 0x36e002887e81af 0x1c22070c00513a5 0x1410340e3800a 0x37e00280de81cf))) (q (q (w 0x1bb2074c0051401 0x143ae40ed800a 0x3c600284ca81df 0x6d2072c00501c9) (w 0x142cd40f3800a 0x34600280d081fb 0x165a080c005088d 0x142564107800a)) (q (w 0x1e600280788213 0x67a085c0051505 0x14006410d800a 0x43e002819c801b) (w 0xfa08ac00502fd 0x141fb403f800a 0x7e002801e8237 0xbfa054c0050151)))) (q (q (q (w 0x1407a4123800a 0x3de00280f681eb 0x662092c0050429 0x147bf4127800a) (w 0x4ae002838c8253 0xbb2096c00507c9 0x14147412f800a 0xc3c51f8036800b)) (q (w 0x84a099c10d0246 0x94c041805f01e2 0x13940f281df009e 0x13e72b890b0d5e) (w 0x13c48586af0095 0xc01380a71cae 0x2492025c05b0002 0x12c48488fd1d7a))) (q (q (w 0xc013805b0002 0x12e7a1890a8007 0x472027c1b700ad 0x3041c0820d00be) (w 0xe2c4854057894a 0x12c46b40838002 0x21d4098404b8002 0x2954310867b037e)) (q (w 0x1114029873b0f72 0x9e419f803d0c0a 0x1624041804b007b 0x3445080030186) (w 0x12e00082250002 0x9a4081812d0419 0x190c2d583c109e2 0x181450b86a10a6e))))))) (q (q (q (q (q (q (w 0x6b2029ca4312a2 0x3a04401810b199a 0x48c47080530f72 0xc302810d0716) (w 0x3af4455833f0266 0x14e025805b00b2 0x2382019c2510065 0xf401980839082)) (q (w 0xc30b80c30b12 0xce02d80530096 0x1640198ebd1155 0x24a2019c04b00b6) (w 0x1aac50640538c5a 0x19dc3298bef01a6 0x234c478830f02ca 0x19a02cc10d0042))) (q (q (w 0x185c02580590066 0xd400840598006 0x19c01081b70c0a 0xcc001804b00b2) (w 0x8453d847a80b3 0x38c33a40c18066 0x8408680c105ea 0x42060c05907be)) (q (w 0x30c2c48027007a 0xcc02c80c1014e 0xe01080030096 0x832008c0550299) (w 0x58c02b403380be 0xc7a18892807b 0x15600188928097 0x86c0be80110791)))) (q (q (q (w 0x1a7c07f816300aa 0x12c00088890a9e 0x12410540018006 0x464a886050fa6) (w 0x8400080671109 0x2541d740018006 0x20e405480bf014a 0x433584df01ae)) (q (w 0x24001c0a700b6 0x2401087488013 0x600180270002 0x34ac0228657018d) (w 0x2dc09780ff1d42 0x23c400084b901ca 0x43c1d8803a8007 0x49c0af8381011a))) (q (q (w 0xa4c1988057023e 0x29a004c0e5010e 0x31410640038006 0x43c00b402181d2) (w 0x2fc010401780ee 0xd4417981c1038a 0x30ba010c08f024a 0x47c02f80690826)) (q (w 0xee0008293010e 0x4a46e986f70e01 0x1aec32684b10442 0x266c26284cf0f3a) (w 0x1c1407740498736 0x333408780368097 0xec149810301f2 0x23b45aa8802806f))))) (q (q (q (q (w 0x1b8201dc0ff1126 0x13c53b83c10fd6 0x6dc01d873b127a 0xdc4858893067e) (w 0x9f405c40378986 0x3fc02b815f1006 0x2494485815b067e 0x12201bc893006e)) (q (w 0xee3cc878f0e6e 0x464049802f0065 0x57c04080b3016a 0x2bfc2378803053a) (w 0x245428d803b0ad6 0xcfc0ad800101fe 0x409c38c402f9126 0x15943e386450f1e))) (q (q (w 0xcfc64f8ac11596 0x1cdc7b340338a36 0x34e43cc878f204e 0x1f1c0454015802a) (w 0x18440198015067a 0xcfc33681b7077e 0x2474061851b0736 0x249401789151126)) (q (w 0xea00ac15b0002 0x56c2b58b4704f2 0x238400a847f0a36 0xcfc48a8003006e) (w 0x56000890b1126 0x1e74368858b0095 0x33c03189350d76 0x5bc583878f01aa)))) (q (q (q (w 0x56c28d848115fe 0x54455402f8736 0x2a408980f2802b 0x34427840338cd6) (w 0x32ba01bc66b01b6 0xdc06d85370196 0x19ac0028337020a 0x242c45581150a36)) (q (w 0xe47f8003002a 0x394106810f00b9 0x34001401581d2 0xee05383bb0007) (w 0xec36089fb014d 0x25c053403b8006 0x1b2024c0030076 0x133c1e5801b8036))) (q (q (w 0xe5c08886e707da 0x216430f84870e3a 0x266c4a88a9b0f7e 0x1e3c3c687910f26) (w 0x15ac13e826b04ea 0x11fc0ad851b1b66 0x23a448988d90c0a 0x3ec1f9890f1146)) (q (w 0x2d4a025c0010cce 0x3d4400805581fe 0x237c4778c59005e 0x1fd2017c36f07e6) (w 0xce43dc823900aa 0x1e0202cc6050206 0xcfc02c820d00d2 0x316407a83f302fa)))))) (q (q (q (q (q (w 0x1202cc003014e 0x220c02ec12506a2 0x12c01783f300b2 0x29c33380fb0092) (w 0x1fda02cc0030076 0x3fc02a833913ba 0x6a02fc33f0c0a 0x2c1c02683cb04fa)) (q (w 0x1ba428d8b111b66 0x17941df8c9f081a 0xcfc02f839b0052 0x6e23f860506de) (w 0xfb4757801d01dd 0x9ac00887550f36 0x34e438288b90026 0x399411f85e50bce))) (q (q (w 0x4f400d80990736 0x16141b78c5901ea 0x3ec017847f0c0a 0x16423f80910cce) (w 0x12c33380fb005e 0xc01d80a70092 0x13406587808023 0x146c62c807101ea)) (q (w 0x227444d88a90c0a 0x3ec0248011112e 0xec05383f30cce 0xce405d40118006) (w 0xcfc30280ff00aa 0x4c02e88888027 0xfcc46b8c5901ea 0x228433380fb1212)))) (q (q (q (w 0xc01d80a70022 0x291c20f4011801a 0x1cec0308951009e 0x252440083651a26) (w 0x183c022815f0846 0x231c19f81b70cda 0x41c0ad89131232 0x4433a85c11152)) (q (w 0x4e00080030cce 0x41400281490065 0x41c00988910037 0x199c00886750b82) (w 0x41406d40138006 0x237c72b88e2803b 0x16a009c0030026 0x31644fd83130d52))) (q (q (w 0x44009800107be 0x16a009c00d0006 0x4c00189091cae 0xa60db80348027) (w 0x290c3dc815f01b1 0x181401488a31912 0x41c017c0010c2e 0x430b8c590626)) (q (w 0x199c00d888a806b 0xd462c8313020e 0xc00986170022 0x14dc116401b8002) (w 0x1401980f3066e 0x5442974005820a 0x1f0c52189a51986 0x57c3f682390f72))))) (q (q (q (q (w 0x1443e82430c0a 0x1b0408380970036 0x199c62c89fb0626 0x4400980350c2e) (w 0x6e00680010006 0x199c62c80050625 0x2bc44480010c2e 0x6c48180130022)) (q (w 0x2282002c0010006 0xc00d800505d2 0x2fc00a4003814e 0x74c0af811702f2) (w 0x15a4123846f1006 0x244708f850f1a 0x394455815b067e 0x23c400080030a7e))) (q (q (w 0x2494001805b004e 0x260568020800b 0x9c47888930256 0x16002800300b6) (w 0x1954070868d013d 0x461c983070cee 0x3ac02881470081 0x237c0f680bf023e)) (q (w 0x19d4073816900e6 0x198c07e820d0726 0x27c06f80790caa 0x237a009c0011226) (w 0x3ac7c2811f010e 0x14442b2854b0f1a 0x28c19f815b0026 0x14fc02d83eb1152)))) (q (q (q (w 0xc26f800500ce 0x11ec1f588ee8027 0x137c00280670026 0xfac02d40138006) (w 0x4ac204811a802b 0x4c04c80151122 0xc00284df00ce 0x15943238abe800b)) (q (w 0x183c19081411596 0xa469e8ac10c22 0x4e0ad833f036e 0x56001853f123a) (w 0x6e25580eb1b6d 0x8641784db1e5a 0x1374058801b023d 0x2f40d580390056))) (q (q (w 0x224c04781150202 0xdbc45580a1002a 0xc01380050a7e 0xc01388f10002) (w 0x3f405e81aa802b 0x479684d70cc6 0x224416380ec8037 0x8471189190026)) (q (w 0x56c2c3853f0036 0x4e1b780e50002 0xc4c04e89eb1121 0x16c009800100ca) (w 0x4e00a80050006 0xc40d5868d00f1 0x27fc04780ab017a 0x33445640218002)))))))) (q (q (q (q (q (w 0x5400980299152 0x23bc2e0806a8027 0x10a018c4df00ce 0x137c03380310112) (w 0xc00280150026 0x1600680150052 0x1efc11c81091005 0x14fc3028a170fbe)) (q (w 0x394455833f0c2e 0x9c4788003000a 0x2402d40138006 0x4c449808f002e) (w 0x7441a488e08013 0x430b84df0136 0x40405e81ab0056 0x24000808f01ca))) (q (q (w 0xc0098893000a 0x26001802711e2 0x236407284450021 0x42009c0011146) (w 0xbc02b401181ca 0x4a00ac60b0032 0x1fd2009c53f0136 0x185c07280110212)) (q (w 0x14fc04d86050946 0x6200bc0050006 0xc02d80170022 0x5e00480050c2e) (w 0x14fc02d80150025 0x2400286170006 0x4ac08d4013802e 0x4604d80111106)))) (q (q (q (w 0x86424281090fd9 0x56c441801b0a22 0x8443e82790136 0x16c008861701ca) (w 0x2400280030026 0x43c5598cc28023 0x6bc3ee806f0f52 0xcfc1f78a17010e)) (q (w 0xc1c474889d0a7e 0x24033809b0086 0x4400184df000a 0x2fc03d40138002) (w 0x7041418046802b 0x100c2888e59002a 0x1fdc3c680850aca 0x128c319846f0782))) (q (q (w 0x49408a823f0016 0x14fc1838013110a 0x2fcc475889d08f6 0x26c02188e90c2e) (w 0x137c002800900ce 0x2600080110006 0x111444281150045 0x227447588b30012)) (q (w 0xc29f84df00ce 0x8940068011000a 0xda2001c00309be 0x3fc064812117c2) (w 0x20840f7400582c6 0x153c0b183c30d5e 0x15bc5dc820c8013 0x3cc21080bf00d2))))) (q (q (q (q (w 0x7407b80d1006e 0x2e33581050152 0x16c75e80091249 0x29ea004c0a70006) (w 0x16c26f80031386 0xc62d800d8012 0x3435a801f0023 0x1c15240138006)) (q (w 0x44041807f0002 0x2426f80030026 0x1edc0014011801a 0x2494006c011001a) (w 0x23ba008c00306ba 0x240068011004e 0x1c46a4009805a 0x394202400d8002))) (q (q (w 0xa008c1630a52 0x240024013807a 0x16c0098003001a 0x2c00140059126) (w 0x1602d8005014e 0xc00281b1014d 0x260048884800b 0x15640298ebd01b9)) (q (w 0x160018005001e 0x224c00380110105 0x4001800509be 0xb5c001855900a6) (w 0x23c2000c0030ab2 0x1564013805300fa 0x400284df0006 0x1c0138008800f)))) (q (w 0x92000c0050002 0x9c02980dd046a 0x400280030ab2 0x23c4294803f0003) (w 0xc2ac802700a6 0x7800a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,182),(1,224),(2,86),(3,248),(58,136904298651735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2695528 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (w 0x1c00280750005 0x2 0x0 0x0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h28 h44 h51 h52 h58 h59 h62 h63 h64 h76 h79 h92 h108 h115 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695528 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3914,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1060 85),(R Z1866 u108 108),Z2803⟩,⟨⟨(R u76 Z184 76),Z4052,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1213,Z2029,(R u121 Z3137 121)⟩,⟨⟨(R u76 Z546 76),(R Z4131 u62 62),(R u76 Z546 76),(R u76 Z546 76)⟩,(R u21 Z1461 21),Z2299,Z3488⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1658 u92 92),(R Z2487 u108 108),Z3721⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3995,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1083 21),(R u101 (R Z1904 u69 69) 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z353,Z4070,Z353,Z353⟩,Z1229,Z2056,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R Z4158 u62 62),(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,(R u14 Z1514 14),Z2356,Z3545⟩,⟨Z925,Z1729,(R Z2591 u122 122),Z3782⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4014 u62 62),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1133 21),(R u101 Z1938 101),Z2911⟩,⟨⟨(R u65 Z441 65),Z4088,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1277 121),(R u121 Z2106 121),(R Z3314 u127 127)⟩,⟨(R u79 Z751 79),(R u63 Z1562 63),(R u63 Z2390 63),Z3617⟩,⟨Z967,Z1765,Z2690,Z3830⟩⟩,⟨⟨⟨Z147,Z4034,Z147,Z147⟩,Z1182,(R u101 Z1987 101),(R u121 Z2943 121)⟩,⟨⟨(R u76 Z499 76),(R Z4111 u60 60),(R u76 Z499 76),(R u76 Z499 76)⟩,(R (R Z1340 u92 92) u122 122),Z2188,Z3339⟩,⟨(R u79 (R u76 Z809 76) 79),(R (R Z1629 u28 28) u64 64),Z2450,Z3663⟩,⟨(R (R Z1015 u28 28) u52 52),Z1822,(R u101 (R u85 Z2746 85) 101),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3982,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1065 85),(R Z1870 u108 108),(R u51 Z2813 51)⟩,⟨⟨Z190,Z4056,Z190,Z190⟩,Z1217,Z2042,Z3194⟩,⟨⟨(R u79 Z551 79),Z4137,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u85 Z1481 85),(R u101 Z2317 101),Z3505⟩,⟨Z896,(R u37 (R u1 Z1677 1) 37),Z2541,Z3752⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3999,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1105 85),(R u37 Z1908 37),Z2897⟩,⟨⟨Z379,Z4075,Z379,Z379⟩,Z1233,Z2061,Z3301⟩,⟨⟨(R u79 Z660 79),(R (R Z4165 u60 60) u62 62),(R u79 Z660 79),(R u79 Z660 79)⟩,Z1533,Z2367,Z3569⟩,⟨Z930,Z1737,(R u51 Z2613 51),Z3787⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4020,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1144 21),Z1957,(R u57 Z2926 57)⟩,⟨⟨Z455,Z4096,Z455,Z455⟩,Z1296,(R (R Z2140 u44 44) u58 58),Z3318⟩,⟨(R u79 Z760 79),(R u79 Z1582 79),Z2409,Z3632⟩,⟨(R Z984 u115 115),Z1774,(R Z2694 u115 115),Z3835⟩⟩,⟨⟨⟨Z157,Z4038,Z157,Z157⟩,Z1190,(R u101 Z1997 101),(R u121 Z3029 121)⟩,⟨⟨(R Z510 u78 78),Z4116,(R Z510 u78 78),(R Z510 u78 78)⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z3359⟩,⟨(R u79 Z813 79),Z1634,(R (R Z2460 u44 44) u64 64),Z3672⟩,⟨Z1025,(R (R Z1842 u44 44) u52 52),(R Z2775 u62 62),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3986,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1073 85),(R u101 Z1890 101),(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4061,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1221,Z2046,(R Z3205 u122 122)⟩,⟨⟨(R u79 Z557 79),Z4143,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u85 Z1493 85),Z2329,Z3512⟩,⟨Z901,(R u101 (R u65 Z1703 65) 101),(R (R Z2565 u52 52) u58 58),Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4006,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),(R u37 Z1915 37),Z2902⟩,⟨⟨Z402,Z4080,Z402,Z402⟩,(R u57 Z1242 57),(R u57 Z2074 57),Z3305⟩,⟨(R u14 Z683 14),Z1544,(R Z2378 u78 78),Z3575⟩,⟨Z941,Z1753,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3810⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4024,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1158 85),(R u37 Z1961 37),(R u121 Z2935 121)⟩,⟨⟨Z469,(R Z4100 u62 62),Z469,Z469⟩,(R (R Z1312 u28 28) u58 58),Z2150,Z3325⟩,⟨(R u79 Z775 79),(R u79 Z1591 79),(R u79 Z2417 79),Z3645⟩,⟨Z989,Z1787,(R Z2698 u115 115),Z3866⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4042,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1195,Z2016,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R Z4121 u60 60),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,Z1381,(R Z2218 u108 108),Z3399⟩,⟨Z823,Z1646,Z2471,Z3707⟩,⟨Z1034,Z1848,Z2791,Z3904⟩⟩⟩,⟨⟨⟨⟨Z35,Z3991,Z35,Z35⟩,(R u21 Z1078 21),(R u101 Z1895 101),Z2862⟩,⟨⟨(R u79 Z335 79),Z4066,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1225,Z2051,(R Z3210 u122 122)⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4154,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,(R u14 Z1503 14),Z2340,Z3519⟩,⟨Z920,Z1724,Z2583,Z3764⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4010,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,(R u101 Z1934 101),Z2907⟩,⟨⟨(R u1 Z408 1),Z4084,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1265 121),(R u121 Z2093 121),Z3309⟩,⟨(R u14 Z690 14),Z1554,Z2383,Z3613⟩,⟨(R u51 Z946 51),Z1760,Z2686,Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4029,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1169 85),(R u37 Z1974 37),(R u121 Z2939 121)⟩,⟨⟨Z479,Z4106,Z479,Z479⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2167 u108 108) u122 122),Z3331⟩,⟨(R u14 Z792 14),Z1608,Z2435,Z3654⟩,⟨(R Z1010 u28 28),Z1809,(R u37 (R u21 Z2720 21) 37),Z3881⟩⟩,⟨⟨⟨Z180,(R Z4047 u60 60),Z180,Z180⟩,Z1200,Z2023,Z3105⟩,⟨⟨(R u76 Z542 76),Z4127,(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z1391 u92 92),Z2222,Z3424⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1653 u92 92),(R Z2483 u108 108),Z3715⟩,⟨(R Z1040 u92 92),Z1857,Z2795,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3915 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1061 85),Z1867,Z2806⟩,⟨⟨(R u76 Z185 76),Z4053,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1214,Z2030,(R u121 Z3138 121)⟩,⟨⟨(R u76 Z547 76),Z4133,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u21 Z1462 21),(R u101 Z2304 101),Z3491⟩,⟨(R u85 (R u65 Z875 65) 85),Z1659,Z2488,Z3722⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3996,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1085 21),Z1905,(R Z2882 u52 52)⟩,⟨⟨Z359,Z4071,Z359,Z359⟩,Z1230,Z2057,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R Z4159 u62 62),(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,(R u14 Z1517 14),Z2358,Z3563⟩,⟨Z927,Z1732,(R Z2592 u122 122),Z3783⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4017,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1140 21),(R u101 Z1939 101),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z443 65),Z4092,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1280 121),Z2117,(R Z3315 u127 127)⟩,⟨(R u79 Z753 79),(R u63 Z1566 63),(R u63 Z2394 63),Z3618⟩,⟨Z968,Z1770,Z2691,Z3831⟩⟩,⟨⟨⟨Z148,Z4035,Z148,Z148⟩,Z1187,(R u101 Z1988 101),(R u121 Z2944 121)⟩,⟨⟨(R u76 Z500 76),(R Z4112 u62 62),(R u76 Z500 76),(R u76 Z500 76)⟩,Z1341,(R (R Z2191 u44 44) u59 59),Z3341⟩,⟨(R u79 (R u76 Z810 76) 79),(R Z1630 u64 64),(R (R Z2456 u44 44) u64 64),Z3665⟩,⟨Z1016,Z1831,Z2753,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3983,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1066 85),(R u37 Z1879 37),(R u63 Z2814 63)⟩,⟨⟨(R u14 Z261 14),Z4057,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1218,Z2043,Z3199⟩,⟨⟨Z554,(R Z4138 u60 60),Z554,Z554⟩,(R u85 Z1487 85),(R u101 Z2320 101),Z3508⟩,⟨Z897,(R u37 (R u1 Z1678 1) 37),Z2548,Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4000,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1106 85),(R u37 Z1910 37),Z2898⟩,⟨⟨Z399,(R Z4076 u60 60),Z399,Z399⟩,Z1234,Z2064,Z3302⟩,⟨(R (R Z669 u69 69) u78 78),Z1537,Z2369,Z3570⟩,⟨Z932,Z1749,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3789⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4021,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1145 21),Z1958,(R u57 Z2927 57)⟩,⟨⟨Z459,(R Z4097 u60 60),Z459,Z459⟩,Z1305,(R (R Z2141 u44 44) u58 58),Z3319⟩,⟨(R u79 Z771 79),Z1584,(R u79 Z2412 79),Z3635⟩,⟨(R Z985 u115 115),(R u51 Z1775 51),(R Z2695 u115 115),Z3841⟩⟩,⟨⟨⟨Z160,Z4039,Z160,Z160⟩,Z1191,(R u101 Z1998 101),(R u121 Z3041 121)⟩,⟨⟨Z512,Z4118,Z512,Z512⟩,(R (R Z1365 u28 28) u59 59),Z2211,Z3388⟩,⟨(R u76 Z820 76),Z1636,(R (R Z2461 u44 44) u64 64),Z3680⟩,⟨Z1027,(R (R Z1843 u44 44) u52 52),(R Z2777 u62 62),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3987,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1891 101),Z2842⟩,⟨⟨(R u79 Z331 79),(R Z4062 u60 60),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1222,Z2048,(R Z3206 u122 122)⟩,⟨⟨Z558,Z4144,Z558,Z558⟩,Z1496,Z2330,Z3514⟩,⟨Z903,(R u101 (R u65 Z1704 65) 101),(R (R Z2567 u52 52) u58 58),Z3761⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4007,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1110 85),Z1931,Z2903⟩,⟨⟨Z404,Z4081,Z404,Z404⟩,(R u57 Z1245 57),(R u57 Z2076 57),Z3306⟩,⟨(R u14 Z684 14),(R Z1547 u78 78),(R Z2379 u78 78),Z3577⟩,⟨(R u51 Z943 51),Z1754,(R (R u51 Z2620 51) u59 59),Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4025,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1159 85),(R u37 Z1969 37),(R u121 Z2936 121)⟩,⟨⟨(R u14 Z476 14),Z4103,(R u14 Z476 14),(R u14 Z476 14)⟩,(R Z1313 u58 58),Z2161,Z3326⟩,⟨(R u79 Z776 79),(R u79 Z1596 79),(R u79 Z2421 79),Z3651⟩,⟨Z992,Z1796,(R u37 (R u21 Z2710 21) 37),Z3868⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4044,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1196,Z2017,(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z4122 u62 62),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R Z1388 u92 92),(R Z2219 u108 108),Z3403⟩,⟨Z830,Z1647,Z2477,Z3708⟩,⟨(R Z1036 u92 92),Z1850,Z2792,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3992,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1080 21),(R u101 Z1896 101),Z2863⟩,⟨⟨(R u79 Z343 79),Z4067,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1226,Z2052,(R u63 Z3227 63)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4155,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,(R u14 Z1506 14),(R u14 Z2342 14),Z3521⟩,⟨Z922,Z1726,Z2586,Z3775⟩⟩,⟨⟨⟨Z87,(R Z4011 u60 60),Z87,Z87⟩,Z1129,(R u101 Z1935 101),Z2908⟩,⟨⟨Z429,Z4085,Z429,Z429⟩,(R u121 Z1268 121),(R u121 Z2096 121),Z3310⟩,⟨(R u14 Z691 14),(R u63 Z1557 63),(R u63 Z2385 63),Z3614⟩,⟨(R u51 Z954 51),Z1761,Z2687,Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4030,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),Z1983,(R u121 Z2940 121)⟩,⟨⟨(R u76 Z488 76),Z4108,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R Z1337 u92 92) u122 122),(R Z2168 u122 122),Z3333⟩,⟨(R u14 Z793 14),Z1620,Z2437,Z3656⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z1814 u115 115),(R u101 (R u85 Z2736 85) 101),Z3882⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4048 u62 62),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1201,Z2024,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4128,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R Z1392 u92 92),Z2276,Z3428⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1654 u92 92),(R Z2484 u108 108),Z3716⟩,⟨(R Z1041 u92 92),Z1860,Z2796,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3916 u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),(R Z1868 u108 108),(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨Z186,Z4054,Z186,Z186⟩,Z1215,Z2031,Z3187⟩,⟨⟨(R u76 Z548 76),Z4135,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u85 Z1475 85),(R u101 Z2307 101),Z3495⟩,⟨Z883,(R u37 (R u1 Z1666 1) 37),(R u57 (R u51 Z2490 51) 57),Z3724⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3997,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1103 85),(R u37 Z1906 37),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z377,Z4073,Z377,Z377⟩,Z1231,Z2058,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u79 Z656 79),(R Z4162 u60 60),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1527,Z2361,Z3564⟩,⟨Z928,Z1734,(R Z2593 u122 122),Z3784⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4018,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1142 21),(R u101 Z1940 101),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z446 65),Z4094,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,(R (R Z2138 u44 44) u58 58),Z3316⟩,⟨(R u79 Z754 79),(R u63 Z1571 63),(R u63 Z2399 63),Z3619⟩,⟨Z970,(R u51 Z1771 51),Z2692,Z3832⟩⟩,⟨⟨⟨Z151,Z4036,Z151,Z151⟩,Z1188,(R u101 Z1995 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u76 Z501 76),Z4114,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1358,(R (R Z2193 u44 44) u59 59),Z3351⟩,⟨(R u79 Z811 79),(R (R Z1631 u28 28) u64 64),(R (R Z2458 u44 44) u64 64),Z3668⟩,⟨Z1018,(R (R Z1839 u44 44) u52 52),Z2765,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3984,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1068 85),(R u37 (R Z1888 u5 5) 37),(R u63 Z2815 63)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4059,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1219,Z2044,Z3200⟩,⟨⟨(R u79 Z555 79),(R Z4139 u62 62),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u85 Z1488 85),(R u101 Z2322 101),Z3509⟩,⟨Z898,(R u101 (R u65 Z1692 65) 101),(R (R Z2562 u52 52) u58 58),Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4001,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1107 85),(R u37 Z1911 37),Z2899⟩,⟨⟨Z400,(R Z4077 u62 62),Z400,Z400⟩,Z1235,(R u57 Z2067 57),Z3303⟩,⟨(R u14 Z677 14),Z1539,Z2372,Z3572⟩,⟨Z934,Z1750,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3791⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4022,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1156 85),(R u37 Z1959 37),(R u57 Z2928 57)⟩,⟨⟨(R u14 Z465 14),(R Z4098 u60 60),(R u14 Z465 14),(R u14 Z465 14)⟩,(R (R Z1310 u28 28) u58 58),(R Z2142 u58 58),Z3321⟩,⟨(R u79 Z772 79),(R u79 Z1585 79),Z2413,Z3641⟩,⟨(R Z986 u115 115),(R u51 Z1782 51),(R Z2696 u115 115),Z3854⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4040,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1193,(R u101 Z2000 101),Z3083⟩,⟨⟨Z528,Z4119,Z528,Z528⟩,(R (R Z1366 u28 28) u59 59),Z2213,Z3395⟩,⟨(R u76 Z821 76),Z1641,Z2463,Z3686⟩,⟨Z1028,(R (R Z1844 u44 44) u52 52),(R Z2778 u62 62),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3988,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,(R u101 Z1892 101),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨Z332,(R Z4063 u62 62),Z332,Z332⟩,Z1223,Z2049,(R Z3207 u122 122)⟩,⟨⟨(R u76 Z593 76),(R Z4145 u60 60),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1500,(R u14 Z2333 14),Z3515⟩,⟨Z904,Z1712,Z2579,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4008,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1111 85),(R u101 Z1932 101),Z2905⟩,⟨⟨Z405,Z4082,Z405,Z405⟩,(R u57 Z1248 57),(R u57 Z2080 57),Z3307⟩,⟨(R u14 Z687 14),(R Z1550 u78 78),(R Z2381 u78 78),Z3578⟩,⟨Z944,Z1755,Z2684,Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4026,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1166 85),(R u37 Z1970 37),(R u121 Z2937 121)⟩,⟨⟨(R u14 Z477 14),Z4104,(R u14 Z477 14),(R u14 Z477 14)⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2164 u108 108) u122 122),Z3327⟩,⟨Z777,(R Z1601 u127 127),(R u79 Z2426 79),Z3652⟩,⟨Z995,Z1798,(R u37 (R u21 Z2716 21) 37),Z3875⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4045,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1197,Z2019,(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4124,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R Z1389 u92 92),(R Z2220 u108 108),Z3408⟩,⟨(R u21 (R u1 Z836 1) 21),Z1648,Z2481,Z3712⟩,⟨(R Z1037 u92 92),Z1854,Z2793,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3993,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1081 21),(R u101 Z1898 101),Z2875⟩,⟨⟨(R u79 Z344 79),Z4068,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1227,Z2054,(R u63 Z3231 63)⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R Z4156 u60 60),(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,Z1511,(R u14 Z2344 14),Z3524⟩,⟨Z923,Z1727,(R Z2588 u122 122),Z3776⟩⟩,⟨⟨⟨Z88,(R Z4012 u60 60),Z88,Z88⟩,(R u21 Z1130 21),(R u101 Z1936 101),Z2909⟩,⟨⟨(R u65 Z434 65),Z4086,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1271 121),(R u121 Z2100 121),(R Z3311 u127 127)⟩,⟨(R u14 Z694 14),Z1558,Z2387,Z3615⟩,⟨(R u51 Z956 51),Z1762,Z2688,Z3828⟩⟩,⟨⟨⟨Z139,(R Z4031 u60 60),Z139,Z139⟩,(R u85 Z1171 85),(R u101 Z1985 101),(R u121 Z2941 121)⟩,⟨⟨(R u76 Z489 76),Z4109,(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2169 u108 108) u122 122),Z3335⟩,⟨Z797,(R Z1627 u28 28),Z2439,Z3658⟩,⟨(R (R Z1013 u28 28) u52 52),(R Z1817 u115 115),(R u101 (R u85 Z2742 85) 101),Z3883⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4050,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1202,Z2025,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4129,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1393,(R u37 Z2278 37),Z3456⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1655 u92 92),Z2485,Z3718⟩,⟨(R u21 Z1052 21),Z1863,Z2797,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3981,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1064 85),(R Z1869 u108 108),(R u51 Z2812 51)⟩,⟨⟨(R u76 Z187 76),Z4055,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1216,Z2034,Z3188⟩,⟨⟨(R u79 Z550 79),Z4136,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u85 Z1478 85),(R u101 Z2311 101),Z3501⟩,⟨Z894,(R u37 (R u1 Z1672 1) 37),(R Z2537 u115 115),Z3737⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3998,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1104 85),(R u37 Z1907 37),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z378,Z4074,Z378,Z378⟩,Z1232,Z2060,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u79 Z657 79),(R Z4163 u62 62),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1530,Z2366,Z3568⟩,⟨Z929,Z1735,(R u51 Z2607 51),Z3786⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4019,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1143 21),(R u101 Z1941 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z450 65),Z4095,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1293,(R Z2139 u44 44),Z3317⟩,⟨(R u79 Z756 79),Z1580,(R Z2404 u15 15),Z3620⟩,⟨Z979,(R u51 Z1773 51),Z2693,Z3833⟩⟩,⟨⟨⟨Z153,Z4037,Z153,Z153⟩,Z1189,(R u101 Z1996 101),(R u121 Z3028 121)⟩,⟨⟨Z505,Z4115,Z505,Z505⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2194 u44 44) u59 59),Z3357⟩,⟨(R u79 Z812 79),(R (R Z1632 u28 28) u64 64),(R Z2459 u64 64),Z3670⟩,⟨Z1022,(R Z1841 u52 52),Z2766,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3985,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1069 85),(R u101 Z1889 101),(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4060,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1220,Z2045,Z3204⟩,⟨⟨(R u79 Z556 79),Z4142,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u85 Z1490 85),Z2325,Z3510⟩,⟨Z899,(R u101 (R u65 Z1698 65) 101),(R (R Z2563 u52 52) u58 58),Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4002,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1108 85),(R u37 Z1913 37),Z2900⟩,⟨⟨Z401,Z4079,Z401,Z401⟩,(R u57 Z1239 57),(R u57 Z2070 57),Z3304⟩,⟨(R u14 Z681 14),Z1541,(R Z2377 u78 78),Z3574⟩,⟨Z936,Z1752,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3792⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4023,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1157 85),(R u37 Z1960 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u14 Z466 14),(R Z4099 u62 62),(R u14 Z466 14),(R u14 Z466 14)⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2143 u44 44) u58 58),Z3322⟩,⟨(R u79 Z773 79),(R u79 Z1587 79),(R u79 Z2415 79),Z3644⟩,⟨(R Z988 u115 115),(R u51 Z1785 51),(R Z2697 u115 115),Z3861⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4041,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1194,Z2011,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z532,Z4120,Z532,Z532⟩,(R Z1367 u59 59),(R Z2217 u108 108),Z3397⟩,⟨(R u76 Z822 76),Z1642,Z2465,Z3689⟩,⟨Z1031,Z1847,Z2790,Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3990,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1077 21),(R u101 Z1894 101),Z2859⟩,⟨⟨(R u79 Z334 79),Z4065,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1224,Z2050,(R Z3209 u122 122)⟩,⟨⟨(R u76 Z596 76),(R Z4146 u62 62),(R u76 Z596 76),(R u76 Z596 76)⟩,Z1501,(R u14 Z2336 14),Z3517⟩,⟨Z906,Z1723,Z2580,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4009,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1112 85),(R u101 Z1933 101),Z2906⟩,⟨⟨Z406,Z4083,Z406,Z406⟩,(R u57 Z1251 57),(R u57 Z2083 57),Z3308⟩,⟨(R u14 Z688 14),Z1553,Z2382,Z3579⟩,⟨(R u51 Z945 51),Z1758,Z2685,Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4028,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1167 85),(R u37 Z1971 37),(R u121 Z2938 121)⟩,⟨⟨(R u14 Z478 14),Z4105,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1331,(R (R Z2166 u108 108) u122 122),Z3328⟩,⟨(R u14 Z791 14),Z1606,(R Z2429 u127 127),Z3653⟩,⟨Z1001,Z1800,(R u37 (R u21 Z2719 21) 37),Z3880⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4046,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1199,Z2022,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨(R u76 Z541 76),Z4125,(R u76 Z541 76),(R u76 Z541 76)⟩,(R Z1390 u92 92),(R Z2221 u108 108),Z3422⟩,⟨(R u21 (R u1 Z842 1) 21),Z1652,(R Z2482 u108 108),Z3713⟩,⟨(R Z1039 u92 92),Z1856,Z2794,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3994,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1082 21),(R u101 Z1901 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z349 u69 69),Z4069,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1228,Z2055,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4157 u60 60),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R u14 Z1512 14),(R u14 Z2347 14),Z3525⟩,⟨Z924,Z1728,(R Z2589 u122 122),Z3780⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4013 u62 62),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1131 21),(R u101 Z1937 101),Z2910⟩,⟨⟨(R u65 Z437 65),Z4087,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1274 121),(R u121 Z2102 121),(R Z3312 u127 127)⟩,⟨(R u14 Z697 14),(R u63 Z1560 63),(R u63 Z2388 63),Z3616⟩,⟨Z957,Z1763,Z2689,Z3829⟩⟩,⟨⟨⟨Z141,(R Z4032 u62 62),Z141,Z141⟩,Z1180,(R u101 Z1986 101),(R u121 Z2942 121)⟩,⟨⟨Z495,Z4110,Z495,Z495⟩,(R Z1339 u122 122),Z2170,Z3337⟩,⟨(R u79 (R u76 Z808 76) 79),(R (R Z1628 u28 28) u64 64),Z2444,Z3661⟩,⟨(R (R Z1014 u28 28) u52 52),Z1818,(R u101 (R u85 Z2745 85) 101),Z3884⟩⟩,⟨⟨⟨Z183,Z4051,Z183,Z183⟩,Z1206,Z2028,(R u57 Z3124 57)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4130 u60 60),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u21 Z1449 21),(R u37 Z2287 37),Z3458⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1657 u92 92),(R Z2486 u108 108),Z3719⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z1865 u108 108),Z2802,Z3913⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
