import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156577386536) (lf 57349) (lf 57349)) (lf 26940786647049) (lf 114912455614661) (lf 130307497500845)) (node (lf 110512261111943) (lf 97318524493969) (lf 101553310987325458780586000) (lf 1728691)) (node (lf 14295441557) (lf 8254906427) (lf 123709622509769) (lf 3277079)) (node (lf 1297089471455625232) (lf 1613893) (lf 1153045214564843680) (lf 3178845))) (node (node (node (lf 11074084997) (lf 125356540198966) (lf 11074084997) (lf 11074084997)) (lf 1532079) (lf 1794255) (lf 13503584176538181550126)) (node (lf 11611021453) (lf 8855234388183685070992) (lf 132505178546321) (lf 2089087)) (node (lf 10256632912558071889926) (lf 106115557187765) (lf 745499) (lf 3162407)) (node (lf 55528894308389) (lf 117111478853765) (lf 59380406452260) (lf 3342701))) (node (node (node (lf 10134560903) (lf 126457259802696) (lf 10134560903) (lf 10134560903)) (lf 4228243495) (lf 5436465223) (lf 62129856946225)) (node (lf 2951623176328392572936) (lf 837769598330101906) (lf 14295916691) (lf 1153061709118554302)) (node (lf 1677901832) (lf 96114251527134608856891438) (lf 53332690034775) (lf 3309875)) (node (lf 810742502202318980) (lf 56629748359175) (lf 131407277777095) (lf 125353990062096))) (node (node (node (lf 40133315338245) (lf 139653010145376) (lf 40133315338245) (lf 40133315338245)) (lf 8781505959783715618958) (lf 13893165199) (lf 8892402629997261095088)) (node (lf 10134659219) (lf 34088551858214) (lf 52232641470487) (lf 3252619)) (node (lf 14698373275) (lf 35738356260913) (lf 140202699579599) (lf 3342661)) (node (lf 96218610196615) (lf 127008023044231) (lf 132506789388457) (lf 1474612)))) (node (node (node (node (lf 1106053) (lf 139649252048936) (lf 1106053) (lf 1106053)) (lf 26391030824968) (lf 8560262142083443769540) (lf 69826572574823)) (node (lf 110511187370117) (lf 132503030849681) (lf 132505178595529) (lf 1007707)) (node (lf 12147925125) (lf 16845873339) (lf 123709622493337) (lf 3293467)) (node (lf 12953329817) (lf 55531042054213) (lf 6913040483) (lf 3277151))) (node (node (node (lf 11074183301) (lf 109964048269376) (lf 11074183301) (lf 11074183301)) (lf 11879686285) (lf 663629) (lf 140203907735759)) (node (lf 13758734477) (lf 3959857203) (lf 8855446076609906933904) (lf 69826438225983)) (node (lf 118207768879251) (lf 12953559221) (lf 14698569883) (lf 3326247)) (node (lf 1315106069458231300) (lf 125907840311429) (lf 1044961022799544484) (lf 3309935))) (node (node (node (lf 11208351879) (lf 123159530176596) (lf 11208351879) (lf 11208351879)) (lf 7449600047) (lf 7449731143) (lf 508967238280806448)) (node (lf 114910844559501) (lf 4026966066) (lf 981902380739747986) (lf 141304358904033)) (node (lf 119307280507017) (lf 11732696719070832541742) (lf 69825498701903) (lf 3309885)) (node (lf 30239724216359) (lf 12027664488512367419398) (lf 1071984270166999238) (lf 92369177608216))) (node (node (node (lf 22541666230281) (lf 131956831289446) (lf 22541666230281) (lf 22541666230281)) (lf 62125695688745) (lf 1712209) (lf 1007715)) (node (lf 14161207443) (lf 100617327796375) (lf 51682885648406) (lf 3350935)) (node (lf 12684796045) (lf 35738289143856) (lf 1843297) (lf 3342663)) (node (lf 127004935774343) (lf 1035945575865442438) (lf 1080992019110461608) (lf 1736788)))) (node (node (node (node (lf 1089541) (lf 117659824472116) (lf 1089541) (lf 1089541)) (lf 8560081976655523119240) (lf 8560262142083443769480) (lf 69826572574767)) (node (lf 110512261177481) (lf 106114751766673) (lf 123709085556937) (lf 17114816731)) (node (lf 1237015) (lf 16845856923) (lf 1008925627905638552) (lf 3244321)) (node (lf 15101075617) (lf 46734412128261) (lf 1876069) (lf 3162467))) (node (node (node (lf 1105927) (lf 125357211287616) (lf 1105927) (lf 1105927)) (lf 15906218149) (lf 14027432133) (lf 131407143362735)) (node (lf 113809185431687) (lf 3959840787) (lf 6107603027) (lf 69826371108926)) (node (lf 118209782145171) (lf 35738356244535) (lf 794715) (lf 3260715)) (node (lf 125905692598437) (lf 1026937276696404100) (lf 61029808365639) (lf 3219847))) (node (node (node (lf 13356032135) (lf 123159664394326) (lf 13356032135) (lf 13356032135)) (lf 11879702671) (lf 7449731087) (lf 132507192107217)) (node (lf 7674638256168252850316) (lf 103366241173652) (lf 117112149942421) (lf 141304291786976)) (node (lf 972865490711134356) (lf 140200686117047) (lf 12913288357932669026382) (lf 3277119)) (node (lf 56628540153895) (lf 127007486189767) (lf 1071983720075411622) (lf 116558433779736))) (node (node (lf 79790579942186610048679940) (lf 62126769446953) (lf 53331750412305) (lf 811059)) (node (lf 10268876947) (lf 100617260679318) (lf 999917878962176198) (lf 3293449)) (node (lf 103364831690892) (lf 141300197744829) (lf 6510223393) (lf 3260747)) (node (lf 127005875298439) (lf 44535120453641) (lf 1941613) (lf 1884262)))) (node (node (node (node (lf 4630618117) (lf 109963377180726) (lf 4630618117) (lf 4630618117)) (lf 483375) (lf 745551) (lf 61029808201775)) (node (lf 7379454317793767399558) (lf 132504104607913) (lf 123709085556881) (lf 1007725)) (node (lf 47830433718279) (lf 4362575931) (lf 1794139) (lf 3195173)) (node (lf 123708011454609) (lf 11953940565911115702276) (lf 59930162274341) (lf 3178861))) (node (node (node (lf 2617434119) (lf 116561655005256) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 13758931085) (lf 1144046262788145326)) (node (lf 1187857) (lf 12148170899) (lf 6107586579) (lf 140204578824383)) (node (lf 963870385950048390) (lf 69823350956079) (lf 794701) (lf 3211569)) (node (lf 99517413499013) (lf 56630151028807) (lf 60480052543558) (lf 105562780467216))) (node (node (node (lf 22541666164743) (lf 139652339056726) (lf 22541666164743) (lf 22541666164743)) (lf 16040452263) (lf 16040730831) (lf 141303419314385)) (node (lf 1812127763) (lf 1499191) (lf 117112082825364) (lf 3162371)) (node (lf 155037179535378) (lf 864796144299327662) (lf 123710025162959) (lf 3178821)) (node (lf 10846928735012546469894) (lf 127007083520135) (lf 132506789404873) (lf 126454038577176))) (node (node (lf 92918464454791) (lf 11216124835161333678120) (lf 62128917192777) (lf 2056403)) (node (lf 14295408787) (lf 4228358203) (lf 999917328870719638) (lf 3293455)) (node (lf 53328528744465) (lf 1153027620231151776) (lf 123709622460577) (lf 3211601)) (node (lf 1384489) (lf 360328107062231048) (lf 1639371844329701452) (lf 105564391079976))))) (node (node (node (node (node (lf 155653) (lf 125355600674856) (lf 155653) (lf 155653)) (lf 26391030841380) (lf 119310502125765) (lf 131957301805228)) (node (lf 84122371432581) (lf 132503030849705) (lf 101553901283135817486237712) (lf 137454121795762)) (node (lf 99516071190661) (lf 4501284810151336230938) (lf 123709622509721) (lf 3326231)) (node (lf 1297089473536073752) (lf 46734412161093) (lf 9445746397715736690848) (lf 3293533))) (node (node (node (lf 13221568645) (lf 126456051843126) (lf 13221568645) (lf 13221568645)) (lf 12483674284) (lf 14631420108) (lf 140203907735783)) (node (lf 13758505101) (lf 8855301943827497320592) (lf 132506252353681) (lf 69827243663455)) (node (lf 10256777027746147745798) (lf 12953559227) (lf 6376087635) (lf 3211559)) (node (lf 55528088969221) (lf 125907571875973) (lf 130307497435301) (lf 3162479))) (node (node (node (lf 11208302727) (lf 131954818023496) (lf 11208302727) (lf 11208302727)) (lf 3154436111) (lf 6376005711) (lf 62129722499121)) (node (lf 2951695233922430500872) (lf 1482805) (lf 14698602707) (lf 1153061709118423230)) (node (lf 17593863946248) (lf 11732696719620923932726) (lf 69825498701915) (lf 3326259)) (node (lf 1026915284316102788) (lf 56630687948871) (lf 131407277777063) (lf 126453501706256))) (node (node (node (lf 22541666164741) (lf 126459138850916) (lf 22541666164741) (lf 22541666164741)) (lf 1450033) (lf 16040845519) (lf 9445818464107209818288)) (node (lf 12013707411) (lf 34088551858198) (lf 47834326425623) (lf 3260675)) (node (lf 119859250946194) (lf 35738356260897) (lf 1008928926708973774) (lf 3211591)) (node (lf 127005338443943) (lf 963883583378350214) (lf 128108474212521) (lf 1490998)))) (node (node (node (node (lf 1204357) (lf 100067638165556) (lf 1204357) (lf 1204357)) (lf 97318121808009) (lf 7969930299079227113608) (lf 62129856897103)) (node (lf 110512261111941) (lf 106114751766697) (lf 132506252353743) (lf 1007675)) (node (lf 14295408773) (lf 12819325083) (lf 119311307448473) (lf 3326235)) (node (lf 15100813465) (lf 46734143692805) (lf 194620404039779) (lf 3293535))) (node (node (node (lf 13221666949) (lf 116561118134336) (lf 13221666949) (lf 13221666949)) (lf 15906250925) (lf 630853) (lf 140203907735727)) (node (lf 918828891648401540) (lf 3557187603) (lf 8855446076609772716176) (lf 69827176546398)) (node (lf 100615582834823) (lf 12953559213) (lf 16846119067) (lf 3162411)) (node (lf 1315106070263537668) (lf 125908377182341) (lf 1062975421309026468) (lf 3342703))) (node (node (node (lf 13355835527) (lf 126458065109076) (lf 13355835527) (lf 13355835527)) (lf 4058562945784431820814) (lf 5302181903) (lf 62129789599792)) (node (lf 6493974569610265067656) (lf 3557179428) (lf 1744981) (lf 141304358904001)) (node (lf 119307817394313) (lf 106115691405495) (lf 69825364451415) (lf 3326269)) (node (lf 25841275035655) (lf 12027736546106405347334) (lf 1071984270166999206) (lf 100065759117336))) (node (node (node (lf 40133852274697) (lf 139653412798566) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446959) (lf 53331750412361) (lf 1007699)) (node (lf 12013756563) (lf 105015642742935) (lf 47834259308566) (lf 3178761)) (node (lf 846764701211852940) (lf 35738289143840) (lf 6510338129) (lf 3162443)) (node (lf 100617059360903) (lf 1646665) (lf 1049465172316979368) (lf 1753174)))) (node (node (node (node (lf 2483101701) (lf 123157382692916) (lf 2483101701) (lf 2483101701)) (lf 1044928033423917192) (lf 8560262142083443753096) (lf 62129856700463)) (node (lf 110512261243017) (lf 132504104607917) (lf 132505178579145) (lf 17114816699)) (node (lf 30238247673875) (lf 9224227824150620029082) (lf 977398781112287384) (lf 3293473)) (node (lf 106113677861009) (lf 55531042021381) (lf 59930162520133) (lf 3228003))) (node (node (node (lf 1543577607) (lf 126456722931776) (lf 1543577607) (lf 1543577607)) (lf 15906349229) (lf 15906513101) (lf 140203773255855)) (node (lf 113811198713999) (lf 11289668611578937106450) (lf 5704933395) (lf 141304358985951)) (node (lf 118209782145159) (lf 69823350956091) (lf 745557) (lf 3309867)) (node (lf 99517145063557) (lf 1026937276964839556) (lf 61029808365607) (lf 83572547584016))) (node (node (node (lf 7305658333200028598407) (lf 125358687682646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040468655) (lf 4058707078566841466894) (lf 132507192074449)) (node (lf 7674638256168252850312) (lf 99517749035156) (lf 118761551708356) (lf 141304291786944)) (node (lf 972861642219094152) (lf 140200686117039) (lf 12913288357382577635406) (lf 3309887)) (node (lf 56627600613383) (lf 113812943986823) (lf 132506789404901) (lf 117657945423896))) (node (node (lf 79791760533807327459983364) (lf 62125695639569) (lf 62127843418185) (lf 679987)) (node (lf 99516071190675) (lf 104465886920854) (lf 999917878962176150) (lf 3326217)) (node (lf 103364831641740) (lf 141300197744801) (lf 53332622835744) (lf 3293515)) (node (lf 819750800968704134) (lf 44535120437257) (lf 7584194661) (lf 1966192)))) (node (node (node (node (lf 4630814725) (lf 116560447045686) (lf 4630814725) (lf 4630814725)) (lf 19998916654) (lf 181425459019852) (lf 69826438094895)) (node (lf 7379454317793767399556) (lf 132503030800529) (lf 132505178579089) (lf 1007677)) (node (lf 47832447000599) (lf 4094124085) (lf 778331) (lf 3227941)) (node (lf 1008911880453030032) (lf 117111747322053) (lf 59380406698052) (lf 3195245))) (node (node (node (lf 4764917767) (lf 117661166649416) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 15906480269) (lf 1144045712428351662)) (node (lf 26940249612297) (lf 12550856883) (lf 12470404365078758055954) (lf 140204578693311)) (node (lf 1253401) (lf 69823216705591) (lf 696397) (lf 3244337)) (node (lf 125906229502117) (lf 43435608825863) (lf 60480052543526) (lf 109960827043856))) (node (node (node (lf 40133852209159) (lf 125359358771296) (lf 40133852209159) (lf 40133852209159)) (lf 12819226767) (lf 14027448463) (lf 132506789224625)) (node (lf 3422740499) (lf 34638307680279) (lf 118761551593620) (lf 3187075)) (node (lf 155037179789339) (lf 1144019871287689390) (lf 140202833862871) (lf 3195205)) (node (lf 10847144907794660253702) (lf 127008023109831) (lf 132506789404841) (lf 131951596797976))) (node (node (lf 110510650499207) (lf 11216124826914795094032) (lf 53331750363153) (lf 2056371)) (node (lf 117110136283283) (lf 4094124083) (lf 123709622509781) (lf 3162391)) (node (lf 53330676293657) (lf 9445602264933595480224) (lf 1153045214564909264) (lf 3342673)) (node (lf 26940786663461) (lf 40136872591368) (lf 132507057823949) (lf 109962437656616))))) (node (node (node (node (node (lf 155655) (lf 126455112319016) (lf 155655) (lf 155655)) (lf 22542538801160) (lf 119311039013063) (lf 130307430383788)) (node (lf 92918464454789) (lf 106114751783057) (lf 101553901350691461298487312) (lf 2056315)) (node (lf 117108257235077) (lf 12819341499) (lf 119311441666201) (lf 3162395)) (node (lf 1297089473536073744) (lf 55530505183301) (lf 1153045214162190496) (lf 3342685))) (node (node (node (lf 11074117765) (lf 131953610063926) (lf 11074117765) (lf 11074117765)) (lf 11879686309) (lf 1679437) (lf 132507192058063)) (node (lf 112711552868493) (lf 1466419) (lf 8855446076609906966728) (lf 69827243663423)) (node (lf 10256777044238822162438) (lf 12685107381) (lf 14967070931) (lf 3227943)) (node (lf 55528894275589) (lf 125908377247941) (lf 1062977070778040516) (lf 3211631))) (node (node (node (lf 13355786375) (lf 139651399532616) (lf 13355786375) (lf 13355786375)) (lf 7449468967) (lf 7449747535) (lf 62129789829200)) (node (lf 2951695242168969052172) (lf 33538661834789) (lf 14430134419) (lf 1153061708313116862)) (node (lf 2147688456) (lf 11732696719620923932718) (lf 53332690001999) (lf 3178813)) (node (lf 1026919682631049348) (lf 56630151012359) (lf 128108608413863) (lf 131951059927056))) (node (node (node (lf 40133852209157) (lf 131956697071716) (lf 40133852209157) (lf 40133852209157)) (lf 35737416622121) (lf 16040714383) (lf 9445818464106941382832)) (node (lf 14161191059) (lf 30239925518358) (lf 52232641372183) (lf 3293443)) (node (lf 10403094669) (lf 35738356162593) (lf 1144037465621479630) (lf 3227975)) (node (lf 100616656707719) (lf 1035941177416278150) (lf 132506789159081) (lf 1572928)))) (node (node (node (node (lf 1204359) (lf 105565196386356) (lf 1204359) (lf 1204359)) (lf 792726454291169416) (lf 8560226109437932765320) (lf 62129856897071)) (node (lf 92919001391241) (lf 97318390276241) (lf 123709085573265) (lf 8523833435)) (node (lf 14295670933) (lf 16845889723) (lf 123709622395033) (lf 3178785)) (node (lf 12953329809) (lf 55530236715013) (lf 15504023779) (lf 3318163))) (node (node (node (lf 13221798021) (lf 117660629778496) (lf 13221798021) (lf 13221798021)) (lf 12684992677) (lf 7315497029) (lf 140203773452495)) (node (lf 1216014783430647814) (lf 3959873587) (lf 1728595) (lf 69827176546366)) (node (lf 118207768879239) (lf 12685058221) (lf 1126021967331868826) (lf 3195179)) (node (lf 99517413531813) (lf 954875284611965060) (lf 1062977070777794724) (lf 3252619))) (node (node (node (lf 11208417415) (lf 131955623329876) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 7449862223) (lf 62129655382064)) (node (lf 7674566190327676371080) (lf 4026966052) (lf 5704925252) (lf 141304358772929)) (node (lf 720660063086346376) (lf 140200686117051) (lf 69825364418639) (lf 3162431)) (node (lf 56628003282983) (lf 12027736550504854511622) (lf 1044962122311188646) (lf 105563317338136))) (node (node (node (lf 40134926016521) (lf 139654083887216) (lf 40134926016521) (lf 40134926016521)) (lf 62125695688721) (lf 62127843434569) (lf 1007667)) (node (lf 14161240211) (lf 104465887019174) (lf 51682885550102) (lf 3211529)) (node (lf 87971266199692) (lf 35738289045536) (lf 6510338081) (lf 3195211)) (node (lf 127005875364007) (lf 44535120453701) (lf 1080992019110232232) (lf 1835104)))) (node (node (node (node (lf 4630585349) (lf 139650057355316) (lf 4630585349) (lf 4630585349)) (lf 1044931881915957384) (lf 647245) (lf 69826438291535)) (node (lf 7379454313395251101828) (lf 132503030833297) (lf 114912724066449) (lf 16846119099)) (node (lf 47830433718291) (lf 1548349) (lf 1008925627905540248) (lf 3326241)) (node (lf 123705863905425) (lf 11953868503918762827780) (lf 59930162520101) (lf 3309923))) (node (node (node (lf 2617319431) (lf 131954281152576) (lf 2617319431) (lf 2617319431)) (lf 15906218125) (lf 14027432077) (lf 1144046262788341966)) (node (lf 113261375783055) (lf 12282405043) (lf 6107619411) (lf 141304358887615)) (node (lf 819738705199775878) (lf 35738356211759) (lf 6510256205) (lf 3326251)) (node (lf 125906229469349) (lf 1630279) (lf 56631493189671) (lf 1179664))) (node (node (node (lf 1122313) (lf 126458199326806) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 14027448519) (lf 141303419347153)) (node (lf 7674638256168252833928) (lf 846776247694688404) (lf 118761551708308) (lf 141304291655872)) (node (lf 972865490711134344) (lf 140200551866551) (lf 123710025195735) (lf 3326271)) (node (lf 56628540203047) (lf 127008023060679) (lf 128108608659657) (lf 123155503644696))) (node (node (lf 79791760605864921497911300) (lf 62126769446929) (lf 44535388905489) (lf 67076786634802)) (node (lf 117108257235091) (lf 855784546461073558) (lf 972895731106496662) (lf 3244301)) (node (lf 1318945) (lf 869299194305052832) (lf 141302345490649) (lf 3342667)) (node (lf 1035923583082487942) (lf 43985364631620) (lf 7584194637) (lf 2080894)))) (node (node (node (node (lf 9463472261) (lf 117659958689846) (lf 9463472261) (lf 9463472261)) (lf 1433773) (lf 1695949) (lf 13503521126143398363182)) (node (lf 147339658502148) (lf 132504104607889) (lf 132506252353737) (lf 892989)) (node (lf 47832446984211) (lf 4362575925) (lf 745555) (lf 3309861)) (node (lf 1351717) (lf 125907840344261) (lf 59380406698020) (lf 3244397))) (node (node (node (lf 4765048839) (lf 123158724870216) (lf 4765048839) (lf 4765048839)) (lf 4228259887) (lf 1062963875027648652) (lf 1974385)) (node (lf 44533509529617) (lf 12282388627) (lf 14430150867) (lf 140203773386943)) (node (lf 18143619768329) (lf 69823216672815) (lf 1567305452923551820) (lf 3326257)) (node (lf 125905692565637) (lf 56630687899719) (lf 56631426072614) (lf 117657408552976))) (node (node (node (lf 40134925950983) (lf 126458870415456) (lf 40134925950983) (lf 40134925950983)) (lf 16040583343) (lf 14966972615) (lf 9445818464107210014928)) (node (lf 5570224147) (lf 30239992635415) (lf 1761367) (lf 3195139)) (node (lf 12550627475) (lf 1144019321196298414) (lf 140202833862863) (lf 3227973)) (node (lf 10847144912193109417990) (lf 118211393151111) (lf 128108608430249) (lf 139648178307096))) (node (node (lf 92919001325703) (lf 11216124835161333678096) (lf 62127843385361) (lf 1859795)) (node (lf 10268876933) (lf 4228341811) (lf 119311441764553) (lf 3211543)) (node (lf 53330676293649) (lf 1153027620231053472) (lf 1013431976446263456) (lf 3227987)) (node (lf 22542605918217) (lf 43985364631560) (lf 132507057823917) (lf 116559507521576))))) (node (node (node (node (node (lf 141838207991812) (lf 131952670539816) (lf 141838207991812) (lf 141838207991812)) (lf 26391030841352) (lf 119311039013001) (lf 1957999)) (node (lf 92919001325701) (lf 132504104607919) (lf 123709085573321) (lf 1040507)) (node (lf 117110136316053) (lf 12685107355) (lf 123709622493385) (lf 3277083)) (node (lf 10805780625) (lf 42336097181701) (lf 1859683) (lf 3211615))) (node (node (node (lf 13221601413) (lf 139650191573046) (lf 13221601413) (lf 13221601413)) (lf 12685025453) (lf 5436448837) (lf 132507192058031)) (node (lf 13758472325) (lf 3691421747) (lf 8855378520966094717072) (lf 69827243532351)) (node (lf 100615582834835) (lf 106115557138605) (lf 14967070875) (lf 3309863)) (node (lf 1315079681179164676) (lf 117111747289221) (lf 1062977070778040484) (lf 3285391))) (node (node (node (lf 10134610055) (lf 117661971955796) (lf 10134610055) (lf 10134610055)) (lf 4228243471) (lf 6375989319) (lf 62129789829168)) (node (lf 114909770817679) (lf 32988906012708) (lf 14698569875) (lf 1148555359906676926)) (node (lf 88520954929289) (lf 11732696719620923899950) (lf 69825498701911) (lf 3244349)) (node (lf 1368103) (lf 56630687883271) (lf 131407143297191) (lf 1245208))) (node (node (node (lf 40134925950981) (lf 139653278580836) (lf 40134925950981) (lf 40134925950981)) (lf 26941189333009) (lf 8781650092566125265038) (lf 9445818463007429755056)) (node (lf 10403111059) (lf 34088551759894) (lf 51682885648454) (lf 3326211)) (node (lf 12684894349) (lf 35738221944865) (lf 1144036915530088654) (lf 3293511)) (node (lf 127005875314855) (lf 1035945575462789254) (lf 1080992019110461640) (lf 1638472)))) (node (node (node (node (lf 9798992004) (lf 116560312827956) (lf 9798992004) (lf 9798992004)) (lf 1044931881915957412) (lf 8560262138234951729288) (lf 69826572574799)) (node (lf 110511187435657) (lf 132503030833321) (lf 132505178595473) (lf 8523833403)) (node (lf 117110136283269) (lf 12550824091) (lf 1008925627905638600) (lf 3211553)) (node (lf 15100813457) (lf 55531042086981) (lf 15436906723) (lf 3342687))) (node (node (node (lf 7231862348606289805445) (lf 123158187999296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11611185293) (lf 893005) (lf 140203773452463)) (node (lf 96216999387271) (lf 3691405331) (lf 5839167571) (lf 69827176415294)) (node (lf 118209782161559) (lf 1564735) (lf 6510305365) (lf 3244331)) (node (lf 95119098552453) (lf 1026932878649892996) (lf 1892455) (lf 3187075))) (node (node (node (lf 13355901063) (lf 139652204838996) (lf 13355901063) (lf 13355901063)) (lf 12819243183) (lf 6375989263) (lf 141303419363565)) (node (lf 7674638247921714299016) (lf 103366241173668) (lf 119311307530389) (lf 141303419248833)) (node (lf 7969714099905612644488) (lf 106115691372719) (lf 12913153249393756520526) (lf 3211583)) (node (lf 30239321546759) (lf 118211393167559) (lf 1071984270166769830) (lf 109961363914776))) (node (node (lf 40134926082057) (lf 35737416572945) (lf 62128917192783) (lf 811091)) (node (lf 7748434236364146507923) (lf 104465887019158) (lf 119311441649815) (lf 3227913)) (node (lf 103364831690900) (lf 35738154827808) (lf 53332689952801) (lf 3244363)) (node (lf 127005338427527) (lf 40136939708425) (lf 1080992018976014504) (lf 1867876)))) (node (node (node (node (lf 2483134469) (lf 105565330604086) (lf 2483134469) (lf 2483134469)) (lf 1044931881915941000) (lf 745549) (lf 69826438291503)) (node (lf 7379454317793297612932) (lf 106114751733905) (lf 132506252353741) (lf 139654822838458)) (node (lf 30238247673863) (lf 35738222026805) (lf 1008925627771322520) (lf 3178789)) (node (lf 123708011454617) (lf 11953940561512800755716) (lf 55531981545509) (lf 3342691))) (node (node (node (lf 4764803079) (lf 139650862661696) (lf 4764803079) (lf 4764803079)) (lf 8707709976289488437388) (lf 15906480325) (lf 1080995317645164718)) (node (lf 113261375774854) (lf 12550840499) (lf 5839151123) (lf 141304358756543)) (node (lf 963853893275631750) (lf 69823350956087) (lf 794709) (lf 3178801)) (node (lf 125905424130181) (lf 47834058006599) (lf 61029808136231) (lf 100065222246416))) (node (node (node (lf 40133315338247) (lf 131955757547606) (lf 40133315338247) (lf 40133315338247)) (lf 11745419407) (lf 14966989007) (lf 132507057660081)) (node (lf 1204243) (lf 103366241058964) (lf 972894631594852500) (lf 141303352131776)) (node (lf 972865490711117960) (lf 140200551833775) (lf 140202833862875) (lf 3350935)) (node (lf 56628540137479) (lf 118210990497927) (lf 128108608659625) (lf 125354526933016))) (node (node (lf 84122371432583) (lf 11215908654132681310224) (lf 62128917192781) (lf 2056419)) (node (lf 12147925139) (lf 1531963) (lf 999917878962077846) (lf 3293453)) (node (lf 35736342700049) (lf 1153027620231151792) (lf 141302345441489) (lf 3178833)) (node (lf 1035927981531652230) (lf 360328107062231048) (lf 7315693645) (lf 100066832859176)))) (node (node (node (node (lf 10000343173) (lf 123157516910646) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 1794253) (lf 13503584177088541343790)) (node (lf 9731940485) (lf 8855301943827497320616) (lf 123709085524113) (lf 8188166204)) (node (lf 47832446984199) (lf 1423172670715281460) (lf 1007707) (lf 3326245)) (node (lf 29139809902597) (lf 125908377215173) (lf 55531914428452) (lf 3309933))) (node (node (node (lf 9597689991) (lf 125357748158536) (lf 9597689991) (lf 9597689991)) (lf 7449485359) (lf 1695823) (lf 62129856946257)) (node (lf 1771031555610981269512) (lf 12550824083) (lf 14698586323) (lf 1153061709118554334)) (node (lf 2147688470) (lf 11732417495893935570990) (lf 1826911) (lf 3227955)) (node (lf 125906229436549) (lf 47833655336967) (lf 60480052314150) (lf 123154966773776))) (node (node (node (lf 13745036271621) (lf 131956428636256) (lf 13745036271621) (lf 13745036271621)) (lf 16040452239) (lf 16040714439) (lf 9445818464107210014896)) (node (lf 369322658980085779) (lf 34638307581975) (lf 52232641470535) (lf 3227907)) (node (lf 14698111123) (lf 1581121) (lf 140202699612375) (lf 3293509)) (node (lf 100617059377319) (lf 127007486173319) (lf 132506789388489) (lf 1376296))) (node (node (lf 110511187370119) (lf 106114751783081) (lf 62128917192721) (lf 1859763)) (node (lf 12147957909) (lf 4228341787) (lf 119311441764505) (lf 3227927)) (node (lf 1297071879269580816) (lf 1153027620096835744) (lf 1153045214564909216) (lf 3277139)) (node (lf 26940786663433) (lf 43985364615176) (lf 132507057627309) (lf 117659019165736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x139a437c3bd09cd 0xb5a438c3c30a8a 0x21ce08481b9065a 0xb5a43ac2b505dd) (w 0x1aba43bc1090366 0x12bc27448798d0e 0x8b4117816a90f7 0xd341a9822290fb)) (q (w 0x21fe33586ae869b 0xb42440c2a70591 0x158427848838652 0x16f433882e4910b) (w 0x22261de84ec910f 0x222e02c8063000d 0x86c19e81c905c1 0x1b8438b872f0352))) (q (q (w 0x1c36c86df0db6 0x223e33f85ca911b 0x1ab2448c11b027d 0x19e435f48938c12) (w 0x5cc1838162912b 0x19b4171430782da 0x226633984e8912f 0x13da44dc2a705c5)) (q (w 0x135a44ec559079e 0x16e244fc10f0742 0x41c26a48a18b12 0x22963d8876c9147) (w 0x15fa453c1970fd9 0x142c42448a98d9a 0x142441c48ab907a 0x20aa455c8ab0a1a)))) (q (q (q (w 0x13d2456c8290a16 0x1a1c35548af87aa 0x22ce15382ca9163 0x139c45ac66b0d55) (w 0x22e61cd84d2916f 0x22ee414850d105d 0x22f6422850d10c1 0x22fe3f3850d0fd9)) (q (w 0x13da460c6870d59 0x142c40d48c387ae 0xcdc35748c59032 0x23262ad88c2918f) (w 0x48a465c1890fc9 0xa2c11148cd8dfa 0x234600988b2919f 0x90e123824305c1))) (q (q (w 0xdfa123c39b09b5 0xcbc1b648d38532 0x1ccc3c6877291ab 0x88a46bc21b0836) (w 0x79417848d98c56 0x237615c82d091b7 0x114445b48df81f6 0xa641bb444b8896)) (q (w 0x23861eb800e916f 0x1cd2471c1ad05ad 0x135239ac21b0dd2 0x12bc26648e5897a) (w 0x23a6338859e91cf 0x203a37fc7ad0dfd 0x1042475c0ff0202 0x1c0a476c40f0862))))) (q (q (q (q (w 0x23be09087038dd2 0x136a478c2250445 0xdb2479c39b01f2 0xaf400748f5866e) (w 0x23e60ef82f291ef 0x1f5a47dc3550445 0x1a0426c48fd8be6 0x23fe0da839f05aa)) (q (w 0x20ba480c5890b3d 0x1fb2481c18b0312 0x155446149058316 0x241e0c5814e9187) (w 0xbc2484c68d0d5d 0x19cc266490b8d02 0x1cce399821a921b 0x14b2487c6090d61))) (q (q (w 0x3a488c4c702be 0x245609689138252 0x245e0958127001d 0x24662f282990429) (w 0xb8248dc08f029d 0x9d41b7491d866e 0x248607e8156923f 0x1a0a491c39f0b51)) (q (w 0x19cc16449258d2a 0x106c45287a4924f 0x80a495c61d1253 0x1b43d9492d833a) (w 0x24c63d686de925f 0x180a499c0070e5e 0x24d62d285a90462 0x106c00389310edd)))) (q (q (q (w 0x24de15382c69263 0x167249cc7ad0edd 0x151c273493b8cd2 0x24fe15382e0927b) (w 0x167a4a0c0a30199 0x1ba437349438342 0x1ba615c80ee8dcf 0x1a0a4a2c66f0b35)) (q (w 0x3dc46e49478576 0x25260d0820291bb 0x139a4a5c2bb0445 0xcdc49f494d895e) (w 0x254633784cc929f 0xdea4a9c34b06f1 0x17cc4124955862a 0x17fc21149579042))) (q (q (w 0x2566332865f08aa 0x256e332822b0cb9 0x88a4aec65d0c0a 0xc741b7495f8d26) (w 0x258e08d84ec92c3 0x1a4b2c6410d3d 0xdea4b3c6e10dbe 0x210a4b4c255049a)) (q (w 0x50a4b5c83f0be6 0x130c492496d80d2 0x25c603783fa92df 0x4fa4b9c7350f55) (w 0xe2440c49758222 0x252c17749779042 0xb41d8497983da 0x25f615a82ce92f7)))))) (q (q (q (q (q (w 0xff24bfc1e30445 0x260e037898188f2 0x26161c9838b107d 0x25f2499c9330435) (w 0x19b416449878376 0x262e23c83f49313 0xb82397c72f0435 0x19a42cd498d8ce2)) (q (w 0x26460ba8144931f 0x88a3b7c76f0835 0xc9411149938642 0x18042d34995865a) (w 0x266648682ca932f 0xb024cdc22d05a1 0x1b7c44540eb81d6 0xe0426642c18dc2))) (q (q (w 0x1b8633686ae8dbf 0x1b6636d86d9000d 0x50a36dc11109d9 0x24b42d4488b822e) (w 0x18741998972925b 0x267635586af0492 0xb924cfc2a705c9 0x16a24d0c4eb0ce6)) (q (w 0x19cc27549a38756 0x269e0d08204934b 0x1c124d4c0a101a1 0xa9417747058f5e) (w 0x26b614a80d09357 0x269a4d7c3ab09b5 0xaf434149b180de 0x79c3fc49b38982)))) (q (q (q (w 0x28c25249b5902e 0x61c4dbc0cb01a6 0x26ee04180cc9373 0x1a0a4dec4bd09e5) (w 0x1e1a4dfc311061e 0x154c452c41b114a 0x26ee04f89ba8aa7 0x1a4c0f983550d8d)) (q (w 0x24c0ab49c18442 0x2716137836e9387 0x264a4e3c5f30fdd 0x5d42c04993864e) (w 0x272e25e84d69393 0xb2c4e6c6710b39 0x1994219865e939f 0x274e12b80b693a3))) (q (q (w 0x16e24eac06f040d 0x276627589d78cde 0xde41bf82910699 0x11f41fe49db8652) (w 0x277e30486aa93bb 0x278610e821f06b5 0x278e1a5834f0445 0x27960058009026d)) (q (w 0xa824f3c62f0445 0xdf41bc8253044e 0x27ae2ac84f093d3 0xde411383230445) (w 0x155427849ed86fa 0x131427a49ef8986 0xb5a4f9c13113e3 0x1b0a4fac37f044a))))) (q (q (q (q (w 0x1eea4fbc3510ab6 0x88a4fcc06f00d2 0x16ea4fdc3230656 0x1ec43ad49fd8b12) (w 0x27fe0c8837e8eb7 0x2806027805105e1 0x235a501c45f0c71 0x16f2502c6150c2e)) (q (w 0x16342e54a078cde 0x282e02181549413 0x40c0ab802105a5 0x283e143837c941b) (w 0xdf41bf834f13f5 0x88c4fd89529423 0x254e5088293050e 0x1612509c6690b71))) (q (q (w 0x122c2c14a158922 0x122c2ac8582942f 0x286e2aa857e9433 0xbbc126812b03e9) (w 0x2244904a1d85da 0x28862f9869e943f 0x288e30383b50ba1 0x21e2512c6070d7d)) (q (w 0x17cc2d04a27865e 0x55400f81509453 0x28b623e83fe9457 0x88a517c24d06f9) (w 0xdfc1a5834f0526 0x7b41764a3186f2 0x16241de85bc9467 0x28de50384ea946b)))) (q (q (q (w 0xbb21a5c34b0445 0x13ec4de4a3986a2 0x7c01082d69477 0x27de36689f6947b) (w 0x28fe1de8a0709cd 0x954175804d03e5 0x290e1de84ea9483 0x1732478c24f11e1)) (q (w 0x41c26b4a45808a 0x292629f8878948f 0x1b02525c6091161 0x293e2e88a4d8cee) (w 0xb4a528c67f059d 0x12f45234a538cfe 0xdf412986c094ab 0x1b9c0034a57869a))) (q (q (w 0x29662aa84f68dcf 0xffa52dc55b09ed 0xa1c4c94a5d80da 0x298623e864c94bf) (w 0x28be1a78a2f05d9 0x264a531c1f105e1 0xdfc1be8a65869e 0x29a624f80d294cf)) (q (w 0xd6a535c3bd0b7d 0xd5c47d4a6d860a 0x29be0df82d291f7 0xbc2538c25905d9) (w 0x29ce15a887504aa 0x1042536c87514da 0x266c1694a7587b2 0x29de2ad84f29337))))))) (q (q (q (q (q (q (w 0x29e600580090271 0x29ee0e3832f05e5 0x1f1253ec6070d8d 0x1a0a53fc27104de) (w 0x9341794a818612 0x2a1647d88749507 0x16f2543c02502e5 0x29b41684a898b12)) (q (w 0x9cc3ed4a6d856a 0xd4443a4a8b8f66 0x2a3e4af86c0951b 0x1042548c39f0385) (w 0x32a549c49d0bb2 0x1eea54ac0430092 0x1eca54bc84304e6 0x19ec3604a9988fa))) (q (q (w 0x2a762c685c89537 0x2a0e1a78a8306f9 0x20d254fc02309ad 0x2a4a550c7b904e6) (w 0x18ac4af4a9387b2 0x1d72551c6c50d86 0xe5c49cc41b1272 0x2a9e2f985f5154b)) (q (w 0x28c65338a5f1461 0x297e193829306fd 0x4e2533c6770b55 0x70a09cc2b50572) (w 0x274a554c025045e 0x140444e49d38092 0x3ae18780ea913b 0x220a187c4ff14a9)))) (q (q (q (w 0x1404464488381fe 0x26ee0c389ba9193 0x1a225c54d0895 0x1b7400346e58dca) (w 0x1e37180068dbb 0x86a371c72b0435 0x1cc410d472b8e5a 0x1cb639f82b28437)) (q (w 0xaca398c7410565 0x1dac20d42b38e86 0x1d063b6841a8e7f 0x106a3a1c7710835) (w 0x1dd420d476b8ee6 0x1db63be84ba8837 0x162a25dc77f0975 0x1e5c2c547718f26))) (q (q (w 0x1dd63ca858a8ee7 0x1d322c5c7910b15 0x1ebc37d474d8f5e 0x1c863d787208df7) (w 0x1b8a3bec7af0f45 0x1ebc39f46e38f5e 0x162e3d7858a8e7f 0x1e6a38cc7b10e31)) (q (w 0x1ec436e477f8f62 0x1cae3d8872a8dbb 0x1bba3a0c7b10e81 0x1eb438d46ef8f5a) (w 0x1c963d687248e37 0x1d923aec7ad0eb9 0x1eb439647658f5a 0x1db63d6876c8e5b))))) (q (q (q (q (w 0x1a3b8c7ad0ee1 0x1e9c10d40078f4e 0x1d0e3d387428437 0x1bda378c78d0de1) (w 0x1e3437c46f78f1a 0x1c263c687088df3 0x1d7a389c78d0e25 0x1e343b3475f8f1a)) (q (w 0x1e0e3c687828ecf 0x1b923c5c78d0f15 0x1e343b546e58f1a 0x1d563ab87548ed7) (w 0x1c2a38fc7570e3d 0x1d5c394470b8eae 0x1bce3ab86f28e53 0x1c523a5c7570e95))) (q (q (w 0x1d5c39e47158eae 0xace3ab82b28e7b 0xb2a3abc97905e5 0x6844e7478d8ce2) (w 0x1e4e0d085a08f23 0x2a4a3cac55d0845 0xaa4499479780fe 0xb240cf879b8556)) (q (w 0x840e147a3859a 0x104a3d3c2d31336 0x1eb62ef849d0746 0x19723d7c1e70b99) (w 0x1e523d8c5fb092e 0x93c15149798aae 0x273e47d82ee8547 0x295607a8105001d)))) (q (q (q (w 0x2aae13a85f314c1 0x167c556c42d11ad 0xefc4b34aaf8b3a 0x2ac627484ed096e) (w 0x2ace43383891089 0x3a55ac27506d9 0x6cc1694ab78256 0x122c2bd4ab9856a)) (q (w 0x13040074abb8aba 0x9cc0348208957b 0x2b060d082c6957f 0xd2a561c35306f9) (w 0xdfc1bc82850522 0x2b161c084d88697 0x2b1e510866d1581 0x2b26127825b0195))) (q (q (w 0xe52565c029059d 0x2aa40b94acd8eb2 0x12c44984acf85ae 0x11e41ff4ad18966) (w 0x2b5648682c895a7 0x2b5e0e681d31265 0x88a56cc1c70405 0x259a56dc291050a)) (q (w 0xcbc1ba4add8226 0x24262a1890895bf 0x11be23784770835 0x3a570c2df0281) (w 0x3640ac4ae381ee 0x2b9e0e889fc95cb 0x2ba600387010249 0x2bae395874f0691)))))) (q (q (q (q (q (w 0x108a576c27106dd 0xabc17140b18162 0x19d2578c11315df 0x7243974af38b26) (w 0xd0c10c834695eb 0x1f8c1a887f48687 0x2bde33982e2868f 0x1aba57cc17b0fc9)) (q (w 0x43c0074afb8a7e 0x2bfe0e885bc95fb 0x2212580c10d09a9 0x19b41704885879e) (w 0x2c160e786e69607 0xe241ff4b0785ce 0x73c1724b0980de 0x2c362f886449617))) (q (q (w 0x2b72587c18d0f69 0x1bc0a14add822e 0x2c4e03781449623 0x166a58ac6090c89) (w 0x1a1c5104b178be6 0x1b8c3a2831e9633 0xdd41a886d08e8b 0x14dc3f44b1b86fe)) (q (w 0x2c7e10d8750963b 0x2c8e17c8b21868a 0x2c960e482ad0e65 0xeba593c32f06f5) (w 0x1364594c439004e 0x1352595c10d02e6 0x21e2596c10d09fa 0xab433a4b2f85f2)))) (q (q (q (w 0x2cce372871c9663 0x16ea59ac34d0d8d 0x1ab259bc60d039a 0x51259cc23d047e) (w 0x1d043bc4b3b80d2 0x1f9a59fc483167b 0x6741024b418712 0x8ec5818b389687)) (q (w 0x1b8c39b4b03847a 0xb825a3c27d168b 0xf542784b498676 0x2d361e784229697) (w 0xb425a4c2ad1691 0x13f42794b4f856a 0x18c0a24b51897a 0xddc1938aa296a7))) (q (q (w 0x16f25aac6cb06a2 0x4c40074b578ce2 0x1cf420d4b598266 0xd1c19483748e7b) (w 0x8f411d82e696b7 0x2d7e11e82e096bb 0x19d25b0c31911ad 0x162433a4b638e5a)) (q (w 0x2d9e16e867496cb 0x16f22cac5950ce9 0x8ec4fe4b698076 0x16242ce4b6b847e) (w 0x2dbe22685b896db 0xe45b44b71888e 0x2dce4b3873a96d3 0x19925bac32f05c1))))) (q (q (q (q (w 0x16242cd4b778c46 0x10ac21785a096f3 0x2df615a82ec96f7 0x2dfe199868f0d5d) (w 0x1b125c0c42f0b35 0xf542e44b838c46 0x2e1e2c48b68970b 0x5125c4c4bd09b1)) (q (w 0x1bc1fe4b8b83fe 0x15cc22286aa971b 0xcec43c4b8f8a92 0x2e4e199836a9723) (w 0x1652596c4bd1659 0x263c34f45958d32 0x2e5623583fc931f 0x1fa25cbc02d001d))) (q (q (w 0x14dc5ccc7e7165a 0x1bc5cc4b9b9626 0x2e7e23d83fe973b 0x222a5d0c1ed05e9) (w 0x188c36b4ba380b2 0x22ba5d2c6c30d8e 0x173a5d3c4bd09fa 0xa1c1114ba98c46)) (q (w 0x12f408684d89757 0xffc1c087e9175b 0x2e6c2b88b9d1732 0x14fc27b4b998a6e) (w 0x2fa5cdc111076a 0x152435740ad815a 0x2e7634786ac817f 0x88a5d7c5870b3d)))) (q (q (q (w 0x1e7c2fc4bb18512 0x1eac30e4bb38ed6 0x176431185ca976b 0x2e4e18c8b92976f) (w 0xdb25dcc2650e65 0x7b42e54bbb8672 0x2e643f54bbd8c4e 0x2d541498aa29733)) (q (w 0x17225aac6cb06a2 0xf5431184f90cfa 0x19dc3634bbf8bb2 0x2efc2e48a411783) (w 0x2efe1ea86231752 0x2f0e1eb813309e9 0x235a5e2c4bd09f1 0xd345514bc796fe))) (q (q (w 0xd345474bc98d96 0x2a3e3658293050e 0x2d3a5e5c38d07f5 0x8125e6c329021a) (w 0x17645df4bcf83a2 0x2b9c22485bc977f 0x2d2a5e8c1d10b12 0x10425e9c4fd097a)) (q (w 0xe041fd4bd587aa 0x2f660e5820697af 0x2f6e2a485430ed5 0x2f762a485430edd) (w 0x19325efc6210c8d 0x117c3634be18be6 0x2eae1498baa97c7 0xb4a5f2c47b0ae5)))))))) (q (q (q (q (q (q (q (w 0xed427c4be78cf6 0x19f42e64be98222 0xa240684beb89f2 0x227e25e889e8513) (w 0x2fb647683b3081d 0x102257ec0fb15f9 0x10225f7c4110046 0x3ec26b4bf18766)) (q (w 0x2b2e56582d097e7 0x102a5fac25d0c6d 0x4441734bf78082 0x13140074bf989ee) (w 0x2576314895c97f7 0xb425fec0a302e5 0xb525ffc10d132a 0x108a600caa90d02))) (q (q (w 0x1cf413d4c03887e 0x2e7e0358b9e8e7b 0x11ac1fa84470ae5 0x301e5b5836c980b) (w 0x15ca604c3851701 0xf41e44b7196e2 0xe5c3af879e9817 0x7541704c0d8bf2)) (q (w 0x75c1724c0f866a 0x1cbc3728add1823 0x11042dc4c138e66 0x2dc65b88c15888a) (w 0x34260bc7a50c3d 0x198200ec0d3003a 0x157c2784c198c46 0x307618e869e9837)))) (q (q (q (w 0x58a60fc45f07c9 0x1e642fc4c2181ce 0x1c040904c238dc6 0x5e45f24701800e) (w 0x309e19b836a984b 0xfa2614c4870b05 0x1fc0074c2b88ba 0x2240818156985b)) (q (w 0xd3419389f4985f 0x14fc27349f58d9a 0xe242f9898e9863 0x30d609781509867) (w 0x18242df8a7b0d59 0x2a0c4f64c378d0e 0x2a3a541c6cd06a2 0xe241fd4a8f8c46))) (q (q (w 0x156402283e49873 0x291261dc4f309ea 0x4bc2794a458086 0x30fe23c8572987b) (w 0x13d2620c08302ad 0x1932621c12f1216 0x295c4fd4c4588fe 0xae40074a578656)) (q (w 0x312622e83e4988f 0x16e2625c083001d 0xde2626c60b0772 0x314652f8c4f869a) (w 0x55a629c3bd07e9 0x2a4262ac1510082 0x1d641cb4a918742 0x12fc26c4c578db2))))) (q (q (q (q (w 0x316e148837498b3 0xbcc0e38a0710dd 0x21e4444832f0222 0x6ec2d34a07877a) (w 0x289c1ba4c5d8bfa 0x3c407e800e944f 0x31862c685a698bf 0x29c2631c4ad09d1)) (q (w 0x12f427a4a7184ba 0x2a4654884da98cb 0x1aaa633c04d03e9 0x4643734c698c1e) (w 0x106c5588c6b822a 0x112c2294c6d8ede 0x114e30783b70897 0x31be0c68adb06fd))) (q (q (w 0x257a638c71b0edd 0x23ec36286c314e2 0x31d61c4859e98e7 0x31de283839f09a5) (w 0x2392548c5071521 0x1ac5164c7989f6 0x2a4654882d298f7 0x199a63ec24d03e9)) (q (w 0x1ac4ee4c7f893a 0x3206196898693bb 0x2b8a641c10914dd 0x12742c14c858212) (w 0x13aa644c501190f 0xcbc4604c8b8236 0xc2c4784c8d8c0e 0x1a0a647c37f06f2)))) (q (q (q (w 0xc745634c918b1a 0x325634386749927 0xb5c16882b9172d 0x32660bd813e992f) (w 0x4341948c9709b1 0x25964b286ac9937 0x15ea451c5091145 0x136a64ec49d0a02)) (q (w 0x160264fc10b0742 0xf442e44ca18946 0xb5a652c62d1947 0x188c35f4ca7836a) (w 0x29e05383069953 0x32ae2ac84870af9 0x1b12656c48b0845 0x32c63148caf8aba))) (q (q (w 0xb5a659c2310381 0xe7c26b4c8f991e 0x2fc65f78bf0996b 0x16b265bc58d1245) (w 0x12342c14cb9873e 0x13cc22e84f49977 0x32fe137836c997b 0xc46188830b0d85)) (q (w 0x1602660c687118d 0x13c2794cc38322 0xc744404cc589e2 0x33260358142998f) (w 0x2fd635f8bf50d85 0xb9a665c5471981 0x12242094ccd838e 0x33460518306999f)))))) (q (q (q (q (q (w 0x15f2669c6791989 0xe742054cd58922 0x18244604cd78922 0x336e1cf84da99b3) (w 0x230e44e88c30845 0x135266ec55b0af5 0x2243d64cdf8982 0xf5c66b88c28f5b)) (q (w 0x180a461c07f025a 0x16342d44cd7846a 0x338e02a814e99c3 0xcdc1b44ce58222) (w 0x155c348852c99cf 0x33ae044840a99d3 0xa9c676c33705c5 0x33c6119860299df))) (q (q (w 0x192a679c4c31989 0xc741634cf584e2 0x33e626288ae99ef 0x1e9a67dc0ff02a1) (w 0x28c06a47a78126 0x17aa67fc49b19fb 0xf442084d0183f2 0x1fc22b840a9a07)) (q (w 0x1992682c12d09ee 0xf942784d078c52 0x62407f816e9a13 0x34360f482129a17) (w 0x239608384ff11c9 0x2ad2687c4c309e5 0x32cc2d24d1182fa 0x104a659c67d0b52)))) (q (q (q (w 0x1fc0aa4d13893a 0x54268bc12b1a2b 0x91430f4d198316 0x34760e385bc9a37) (w 0xbc268fc35105e5 0x41c1694d2183ce 0x10c0228c429a47 0x349e20f85649a4b)) (q (w 0x552694c2b505a5 0x54a695c50d0126 0x1c940ee47a78f4e 0x34be11781c09a5b) (w 0xdaa698c1b51a51 0x122c4ae4d33863a 0xb924aec6c9083a 0xf845fd4d359132))) (q (q (w 0x5b25fdc4f709e6 0x94c31c4d378146 0x233e13f88ce9a73 0x106a69dc4af09d5) (w 0x235a69ec42f0a36 0x76269fc33b067a 0x35062dc85bd048a 0x15ca3d7c58d0f5d)) (q (w 0x1ed26a1c3fd027a 0x5ec3e34d4582fa 0x130407d86e89a8f 0x121c24884228dd3) (w 0x46c44c82e29a93 0x1e6e3cd82c89a97 0x1c0260dc4c31835 0xb3415382ab0036))))) (q (q (q (q (w 0x140c27b4d4d8592 0x18042d54d4f825e 0x1ebe2eb87ae9aa3 0x6a26a9c67d1171) (w 0x1b9438d811f1616 0x18da6aac7330e5e 0x28ba6abc25f08ca 0x27ec52b8d598cf6)) (q (w 0x295e1a886cd06f2 0x47c172803d09d5 0x357622083ca9ab7 0x2a126afc10709b1) (w 0x13f444f4d619336 0x358e2ad8d4e913f 0x35960d9801f0425 0x13a2504c1ed1411))) (q (q (w 0x34940aa48b5916a 0x12f427e8cb49acf 0x2e162c68b849ad3 0x1b126b5c3371125) (w 0xeb26b6c6070a7e 0x19e427c4d6f886e 0x35ce0cb837c9ae3 0x1aaa6bac3270699)) (q (w 0x1a7a6bbc6870a8e 0xd345074d798bf2 0x283e6288a5f1326 0x297e095807d0299) (w 0x1692628c39f09b1 0xaec17644338866 0x270e28689c29af7 0x5440a680930a1d)))) (q (q (q (w 0x35fe22b85849afb 0x24f26c0c68d0ce9 0x360e5c784410cd6 0x33e26c2c17b06dd) (w 0x14144574cf98252 0x65425185829b0f 0x335e21d8cd69b13 0x33e26a9c5071aa5)) (q (w 0x14343cb4cf98a0a 0x2aee3648aba8f2f 0x1eb2655c5011955 0xca468547ad8a1a) (w 0x34de0c78d369a17 0x283a461c5051185 0x62452b4a0f8d96 0x2a0e0c88a8294af))) (q (q (w 0x2a42229c54d08a5 0x2404d4a919336 0x107425440998132 0x11b4229409b8956) (w 0x12a607089f088a7 0x5c2255c1a11165 0x14d420d49f18872 0x16244a145358a5e)) (q (w 0x27e449787ce9b17 0x27e65b58202925f 0xb6c37387730ce9 0x21e41df83bd023a) (w 0xb2a6c6c4e709d2 0x1641024d8f834a 0x1b246504d9183a6 0x364e0e882e49943))))))) (q (q (q (q (q (q (w 0x13aa6cac49f0b09 0xef46cbc4b7022a 0x160424e85129b33 0x2dcc13d4d9b8afe) (w 0xbe417d82e09b3b 0x26364c685ba9b3f 0x16e26d0c23f047a 0x36962c48da3877a)) (q (w 0x139c1fa84ad1589 0x369e08d8140958b 0x36a624e85070af5 0x36262ad85031b11) (w 0x16126d5c11509d1 0x1b3c24e85070322 0x1f40f282129b5b 0x36c61e189309b5f))) (q (q (w 0x36ce43d84e7022a 0x36d63a087870aa1 0x1364201c40309a9 0x130c27c4db795fa) (w 0x47415782e49b73 0x36f612286209b77 0xedc4a6844307f9 0x31060818c409b7f)) (q (w 0x370609480f302a1 0x55a6e1c11b1a69 0x1fd26e2c509032e 0x1fca6e3c7eb0a8e) (w 0x17cc5b64dc9987e 0x24ee49d8a209b97 0x15fa4f3c9e70ba1 0x156c27c4d7f9afe)))) (q (q (q (w 0x373e24b85809b9b 0x374611d82450c95 0x1602634c66b18d1 0x12ea243c4870aba) (w 0xe409144bb8a46 0x13da6e9c2e305c2 0x13da6eac04d00a2 0x27ba6ebc041008a)) (q (w 0x152c3554dd987aa 0x225c3564ddb8d1a 0x37763b483ca912f 0x235a1c8c3910999) (w 0xb226efc54b0a9a 0x12342114de18552 0x19f426c4de38932 0x379e21485729bcb))) (q (q (w 0x3a6f4c46b11ad 0x18544344deb81f2 0x1c9c0ed4ded8c1e 0x32dc42a4def8dca) (w 0x2e1265bc83b10a6 0xf042de4b858baa 0x37ce44782f09be3 0x16340f385d70b95)) (q (w 0x8c411286609beb 0x37e636c86ea9bef 0x762599cb330351 0x192a6fdc72f0e4a) (w 0xedc1fa4dfd88f2 0x27ec4ff4dff88d6 0x38060c6837a93ff 0xb94701c6710b75))))) (q (q (q (q (w 0x24fa703c1d11c0b 0x13ca704c1d5067a 0xb2a705c4c50262 0x2a643e74e0d8342) (w 0x140c2c24a998fb6 0x375c0a74e0f832e 0x4bc4de4e11825a 0x1cfc3c0853c9c27)) (q (w 0x129a290c5211c2b 0x129e22a83e50c46 0x235c4608245127d 0xc6c29d85331a7e) (w 0x1aac22186449c2f 0xe242664e198c1e 0x15142a0876e9c37 0x387e11f861c9c3b))) (q (q (w 0xbcc4e781df1295 0x38860818a6e9297 0x24c2711c8fb0d8d 0x142c26d4e258706) (w 0x1362713c3a1020a 0x46c1714e29821e 0x151c43c4e2b854e 0x38be02283e29c5b)) (q (w 0x822718c5d30b95 0x1a045234e338342 0x41c62a82d1192e 0x172c02885c8948f) (w 0x38de0378da69c6b 0x38e63b787650795 0xbc271dc1d11469 0x16cc1704e3d825e)))) (q (q (q (w 0x39060e882e09c7f 0x3902721c1d1040d 0x3840ab4e41854e 0x2cf42404e4582aa) (w 0xbb463382ee9c8f 0x3926034820698cf 0x3712725c6a905cd 0xc6c4404dc5820a)) (q (w 0x393e08281569c9b 0x173a728c51b11ad 0x1b9c6ee4e53876a 0xbd41da86da9bbb) (w 0x322a72ac5d10db7 0x46c72bc2e50ce6 0x396e25b86749cb3 0x19d272ec7710ce9))) (q (q (w 0x4742744e5f8d4e 0x282e0268a0a9cc3 0x398e09480f502a5 0x3a732c12f02a9) (w 0x1c042754e6781e2 0x39ae37082e09cd3 0x39b608d8af71915 0x2b5a737c4e505cd)) (q (w 0x2472738c2a90556 0x23325abc1d116ae 0x67c10448cd8dba 0x37e66fc80729ce7) (w 0x28de1e3811f146d 0x1cba73ac17b06d9 0x4bc1794e778e36 0x39ee29f8e6a9cf3)))))) (q (q (q (q (q (w 0x82273ec1d105cd 0x39bc7354e7f80de 0x39be0e8833716ae 0x235a740c05107c9) (w 0x6845b64e838c1a 0x1a1c34f4e858be6 0xef46a184ec9d0f 0x151c61f4d4388f2)) (q (w 0x3a2e19b8cd89d13 0x3a366a086e50e4d 0x542747c5311409 0x11cc3264e918202) (w 0x3a5602583e49d27 0x1cba74bc06515b9 0xa40e04e9995ba 0x258e2a389629d37))) (q (q (w 0x19d2503c547140d 0xaa41634e9d81ba 0x2d265a48b46858f 0x3a7e2a486150d55) (w 0x24c2750c38915a9 0xaac5744ea38a96 0x3a9e2db82049d4b 0x50259ecb3d0909)) (q (w 0xe4c2cf4ea9822a 0xf1c5444eab8346 0x2b7409f4ead83a6 0x19402d8b729d5f) (w 0xccc5ce4b7384f6 0x3ace17c88c09d63 0x392275ac31b1bc1 0x1bc0a04eb78482)))) (q (q (q (w 0x3aee15786749d73 0x15f275ec06f07fd 0x9041034ebf893e 0x1cbc0e789669d83) (w 0x3b1613883689d87 0x11ba763c11b10f5 0x3b2e2b98ec98a62 0x3b36345831b0d3d)) (q (w 0x1cba767c32f0d89 0xe2458b4ed18c22 0x5ec6994ed38b12 0xdc01a8e569a67) (w 0xbfc0ad4ed58236 0x1cac39142ff81be 0x17d421486449daf 0x110c22383f49db3))) (q (q (w 0x191276ec3811db7 0x3b5c0ed4edf8be6 0xce419987329daf 0x182450988929dc3) (w 0x3b9623e8dd09dc7 0x26ba773c02309b5 0x3fc6be49af8216 0x3bae33485ba9dd3)) (q (w 0x34a776c60913be 0x9243254eef8cb2 0x3bce08f89669de3 0x16ea51bc1d7146d) (w 0x54a77ac2410492 0x74c6f84ef7820a 0xe243c6894283a7 0x624748478d8342))))) (q (q (q (q (w 0x32fe0be8cbe9287 0x192a748c19d1165 0x1d8c6ae83cb0892 0x139c08a81190dba) (w 0x5026aec4af10f6 0x81a77cc0590232 0x13ac1e58037007a 0x1d0420d876318d6)) (q (w 0x1134221864a9df7 0x3bee28d8efb1dfb 0x357277fc51b1b69 0x12bc266842b1df6) (w 0x3bee71c84ea9abb 0x13aa780c01b0411 0x3c0e63586e7078e 0xda2782c5f50c99))) (q (q (w 0x3c1e39882fd05f6 0x187a1c7c38f1701 0x2e064fe8a890892 0x2dba784c51f0ce9) (w 0x3c0c20d8db30786 0x73446b4b6f895e 0x36cc50289fc9b67 0x162434386750562)) (q (w 0x21ec27584471b6a 0x12bc2998b6f022a 0xe4c2158ead0b12 0x22c2785c4af099a) (w 0x15342738f0d8892 0x3c460bb80749e1f 0x1442785cf0b0fe1 0x1446207840d093a)))) (q (q (q (w 0x19d4120869b06d1 0x1b943918f0703ba 0x82408c85970dba 0x12bc7548141040e) (w 0x9041014f138726 0x1a6c33a85970e66 0xdb41b78f0705f2 0x13ac08a813d0dca)) (q (w 0x15402c8511076a 0x137426585d91e26 0x13341c983810276 0x1fca783c5af095e) (w 0xe241618f071aba 0x16bc25784cd0726 0x8142cc869e9abb 0x1c8c39981dd0d16))) (q (q (w 0x4641b386dd0dca 0xe4c7548141028a 0xbf433a4f0784ca 0xc6434f836b0b26) (w 0x4f437287330d16 0x14441da84eb022a 0x1764783805500b2 0xe0409d84dd0996)) (q (w 0x16bc25784cd0726 0x357413887f304ca 0x2d0426645119e16 0x1f7c29b8511095e) (w 0x1104297876e8a23 0x12bc2b984e71bce 0x7446dd89309683 0xe241c98ed51c72))))))))) (q (q (q (q (q (q (q (q (w 0x13346d3851b0856 0x21ec2578c8b088e 0x14443ef8d5d8236 0xe3c2998b6e8a23) (w 0x46408a85891d56 0xbf43984f0790f6 0x3c4e43a87e29e17 0x112445887e5068e)) (q (w 0x13341c483931bba 0x44425784e70a22 0x3c1c43d8119022a 0x82411d81dc9e0f) (w 0x1c540c24f15840a 0x111c2b68f178836 0x3aa4275813f00d2 0x144428d8b6f022a))) (q (q (w 0xe3c7558ead1e0e 0x5021c7c4af0b12 0x2dbe63586e700b2 0x1d8c27580050795) (w 0x106c3a08c6b16de 0xd1c0888f1296df 0x12bc223854d09d6 0xe4c3f28b6f1d53)) (q (w 0x133428d842b0712 0xf41024b6f895e 0x3c1c1c78b6e9e27 0xe3e3ef8d5d0a22) (w 0x1b9c57882af05fd 0xe4c76a841b0e16 0x13346d3851b0856 0x21ec2578c8b088e)))) (q (q (q (w 0x6ac78a42ff8236 0x2dbe391871d0a23 0x315c36e86e500de 0x10ac08c81150236) (w 0x3c1e3458d789abb 0x14cc39f88d70f32 0x73478dc2711e33 0x2d4c102820906ce)) (q (w 0xf0c62b80150036 0x1a7a78ec42b077a 0x17e43958f1f8d16 0x1c8c138877f1e43) (w 0x3c5410483670476 0x5400d8b53040a 0x10ac3f28f1d1aba 0x12bc27382c3099a))) (q (q (w 0x21ec08c81150236 0xef462b4f1d871e 0x139c08c81151aba 0x22c45ad4d5d8856) (w 0x3c963948f149e47 0x3c8c2db84490836 0x8240ba82630a66 0x5400d8b53040a)) (q (w 0xb0c266842b1aba 0x139c43d81190236 0x1b3440f4d5d895e 0xe3c6ae8f1c9e47) (w 0x2e34221841a9abb 0x139408a8c6b18ae 0x16ce2d986749e3b 0x1c143718ae50605))))) (q (q (q (q (w 0x19a434f85f90f32 0x3c6422685b90ce2 0x1f941b3827106ca 0x824102823b09ca) (w 0x3c745a980150036 0x133428d8ef90856 0x1c166ae84af071e 0x1f941b382711e41)) (q (w 0x1c1478a87230efe 0x81411d8b530236 0x3c7400a801b0412 0x357428d8ef90856) (w 0x1c1625784cd071e 0xbe417d85b31181 0x9cc34388d71e32 0x1e2478a81850aa2))) (q (q (w 0x106c3a187290e2a 0x81411d856d095e 0x5d45ad854d0412 0x1c141af820904c6) (w 0x3c7400a801b16a6 0x357428d838f0236 0x12bc266842b1df2 0x1bc0318aa48b67)) (q (w 0x16cc2758141088e 0x12bc266851b0856 0x3c1a1c7cd5d071e 0x6443f645b38632) (w 0x1b743728b6e8e0b 0x106c1c18ddc8e87 0xcdc73782e7039e 0x12bc27584470a96)))) (q (q (q (w 0x2b960d582048f13 0x2d6e00a83ef18ad 0x111c00a83ef1549 0x1f7a5b7c4eb0282) (w 0x146c5b7438f871e 0x12bc266842b10f6 0x3c1e2db82e69abb 0x684790c69d0599)) (q (w 0x31b2793c7e10f22 0x3c9c62b83b70a66 0x139c43d8119022a 0x3ca625784cd0856) (w 0x1f941b382cd0fc1 0x5400d8b530412 0xe3c25784cd1e52 0x22c422488d69e57))) (q (q (w 0x3cb41a383749e5b 0xb2c16682a9062a 0x98c11d85330fc2 0x10ac00d82050412) (w 0x18c5a984cd02ea 0x139c08d8f2b1e52 0x3ca61c784af10f6 0x10ac28d8ef91e39)) (q (w 0x3c766ae84af099a 0x3c72795c2691df9 0x3c76794838f1e4e 0x106a398c6e50e61) (w 0x3c9e2a5854d0a76 0x3c521c7c38f0fc1 0x1cac22687230b72 0x814104823b11ae)))))) (q (q (q (q (q (w 0xb2c33882a91e5b 0x10ac00d84e5071e 0x133428d8da70282 0x3ca478e800100c6) (w 0x3c763ef838f895e 0x50409f80371e21 0x3c463798c6b09d6 0xf2c15585891929)) (q (w 0x13ac0a080370dce 0x106c3b78c6b0eca 0xe4c28d842b0a9a 0x325625784cd0712) (w 0x92420d8755067d 0x2d941e54f298892 0x1dbc373876501b6 0x22c434384490836))) (q (q (w 0x139c21585330076 0x13341c4839310f6 0x23ec3604b65895e 0x3cc678e87c69e5f) (w 0x3cce2ec849d0811 0x127420485d90fe1 0x3cd63f387f30a1a 0xd240e6824913f9)) (q (w 0x1a2c34d8bb906d2 0x1b9c06d86750fca 0xf0c20d876b0eaa 0x33ea79bc03b0b12) (w 0x22ee45d8f398316 0x2acc4358f3310d9 0xe242c88381117a 0x3cee1968ace9567)))) (q (q (q (w 0x2064542818b01fe 0x3cf42868f389e7b 0x11042248cf51566 0x12bc79b88bb1c72) (w 0xec1da842b0222 0x22ee1c483930b22 0x11241e18edf1e69 0x474373841b0882)) (q (w 0xed421583811176 0x21ec25784e70076 0x14cc3f083890726 0x13345b28f310fda) (w 0x155c21148bb895e 0x3fc1948ace9567 0x1f845b2c35f1206 0x164478e88bb0f8e))) (q (q (w 0x3cde38f87729177 0x1dbc38b87250a21 0x36342884f398e7e 0x1a1c55283ef077a) (w 0x363620d87290e3e 0x5400d8ea71c71 0x22c42248d8d0716 0xb745724f3d8a66)) (q (w 0x1ca42884f3f8cea 0x3d062c587730e2e 0x139c01d842b1e79 0x3ce279ec87b095e) (w 0x36c7a086750a3e 0x147c79f47438e86 0x2ea228fc7730e3a 0x218442e885f0baa))))) (q (q (q (q (w 0x358279cc85b107a 0x20dc40b80ff056a 0x6ac101480d901a 0x2ee41b483490482) (w 0x1c7c33a868b0d36 0x1d843af874d0b16 0xe5c1e180db0eb2 0xec2158aa518ae)) (q (w 0x235c18c8f189ac3 0xc6478f4f198a66 0x1dfc2d9872a9e7f 0xf0c78a87230b67) (w 0x81411d82711e32 0x10ac00a801b0412 0xfbc1de87428eff 0x20343bf8d61076e))) (q (q (w 0xec2158111095e 0x6c10247438a66 0x2d6c1de81d118ae 0xe2c1db8930901b) (w 0x33d479a8f389ac3 0x112410281c70fca 0x315c71c801b0882 0x4745ad880d1ac2)) (q (w 0xe0479e85330e86 0xec1da84cd0856 0x1f1c43d84af09ce 0x147a3a1cf1d1176) (w 0xe2c6b086e70dca 0x4744068b5b095e 0xf2a28fc42b0076 0x1d941c5801b1d4e)))) (q (q (q (w 0x22c4224876f1b1a 0x21ec25784e70076 0x2d3c79188269b1b 0x3fc6858329191e) (w 0x202a647c35f1206 0x323c40988151506 0x205645e8cfa9017 0x22f61bf8d7506f9)) (q (w 0x20560cb88150d9a 0x1754541c58d0b99 0x2d9440a883d10ba 0x1f8425784e7076a) (w 0x8241028263038e 0x147c4068c570036 0x4446c6880b023a 0x12bc273803b0856))) (q (q (w 0x202a28fc53310f6 0x2a9408e84491162 0x147c00a83ef16b6 0x3c743e387430a66) (w 0xec266842b0222 0x22ec43d84af09ce 0x1d0e1e18db28a3f 0x482405cd2d0e5d)) (q (w 0x14d455287030006 0x3c02406c52f0856 0xd441774815802a 0x2d6e0c483749177) (w 0x147a5b2c2b51105 0x29ec487451f8a6e 0x7c42e6490f9dda 0x323e4f182ee94f7))))))) (q (q (q (q (q (q (w 0x2ea267dc2b505e1 0x6543da4d0b8bb2 0x35d63918f149a5b 0x363622084490c89) (w 0x106a6d9c2670e5d 0x1ac435784490d1a 0xfbc1de8f149d4f 0x3c8e0628df89e03)) (q (w 0xa9c4464f358412 0x11243b54f398342 0x19b437086ab1e16 0x3cf63928f149e17) (w 0x3d0e102872f0e86 0x9a410382450c91 0x174c3118a9c8c93 0x315c2998d609e8b))) (q (q (w 0x3d1e215819f0342 0x3c0462b869d0f21 0x133421586dd0e46 0x21ec25784e70076) (w 0x14cc7a14f01859a 0x5410282090476 0x3d1c16582a91e02 0x139c01d84cd0856)) (q (w 0x1dd2780c87b095e 0xedc1de8f478ed6 0x1d641e1858a9e93 0x19d47a48397154a) (w 0x14cc7a5c42b0d36 0xb2c16481a1095e 0x133478080030556 0x3c0628f84af09ce)))) (q (q (q (w 0x1dba7a6c2690e5d 0x8127a7c53b0a66 0x1cbc6d9823b1bf2 0xc6c1634db392ce) (w 0x306060827c858f 0x77213ecf23040d 0xedc1de841b0e52 0x35843ba8f089e47)) (q (w 0x22cc26681a10856 0x3d461de84af054e 0x315a57acaf50405 0x22ca7a9c4cd0856) (w 0x3d447a94f55833e 0x3d5437284af0956 0x3cd40ff80c09ea3 0x47c08e8f508183))) (q (q (w 0xb74125872e9e6b 0x19d27a8c2ad05b6 0x147a180c2e10602 0x3c0443d84e71e6a) (w 0x6244a9451f895e 0xe0c1df8d609e03 0x321e2868c868707 0x812789c0371e25)) (q (w 0x3c4c27580390066 0x34be0128d2e9e27 0xe4c69e82ab0dcd 0x68426687910596) (w 0xaac2238e689e6b 0x13341658f350726 0x68478981a1095e 0x3d5e08e84ea9e6b))))) (q (q (q (q (w 0x17e27acc6230d81 0x9943cc841b1dfa 0x67c3d186d90dce 0x3d6e16482ab059a) (w 0x235c02e8bb917b1 0x1b8a5eccaa50ed6 0x17e4103879904ca 0x13ac67a80330072)) (q (w 0x2f642238443089a 0x19b4154869f1eb6 0xc7416682c9033e 0x315c6b08e6897b3) (w 0x16fa62bc4af0556 0x1e1c0e68551140a 0x1dbc3a088d70ee2 0x16fc0fe83fc9cd3))) (q (q (w 0x3d6e3b08773072e 0x3d7610081fd0495 0x162c7afc1cd0b7d 0x3d741fe83970eb2) (w 0x3d6c3aa87350686 0x110c227844d0a9a 0x1a6c7a586751cd2 0x315c16582c90636)) (q (w 0x146c29d8bd90a6e 0x12123aac4af099a 0xff4103826904ce 0xefc02e87790396) (w 0x72e552874111ae 0x1d743cf8f4d1af1 0xff410383970ebe 0x110c27580330072)))) (q (q (q (w 0xaa416281cb088e 0x1dd2162cf130cda 0xff42df83970ebe 0x110c22680330072) (w 0x3d2c0e5867509d6 0xb14164831b0d36 0x146c29d85370eaa 0x3cb20e5c4af099a)) (q (w 0x19c4154823b1e86 0x5416582050412 0x14ec0e58001033e 0x72e25784cd0a36) (w 0xb162c686231c61 0x3c6a242c3510d85 0x15423aac53b04ca 0x1e1c3aa83691dc2))) (q (q (w 0x146c29b876b0e82 0xd241b547558a76 0x86c38987510302 0x1dc43ce47798e66) (w 0x2f6633a869f0bf2 0x3cd428f8f1d0395 0x72e28f8f1d095e 0x110c22686e71eb5)) (q (w 0x19d42758e69023a 0x14ec18d869b1e96 0x22cc28d82c90a6e 0xa9c6ad8f55099a) (w 0x7442df4c57895e 0x72c62b851e9af3 0x14420e5c1cb0956 0x36c2758a4307de)))))) (q (q (q (q (q (w 0x1f6a288c3970dce 0x1c7262bc7d51b36 0x2b941cb8e318ebe 0x13ac019803907fa) (w 0x3c6e00084470886 0x174572803909d5 0x1dac552871d077e 0x169278dc0011e36)) (q (w 0x4745774f1d8ba6 0x397e1578e5f15df 0x8141e582dd09d5 0x1b9c00d838b002a) (w 0x12bc3ba8e5f0cea 0x541024e5f8a9a 0x3cb66dd86e70036 0x27d60cb89f506f1))) (q (q (w 0x73c275803715c9 0x3cd638c86dd023e 0x19327a1c1cb0fc1 0x7441e54f4b84e2) (w 0x19c45ba86c49eb7 0x7446bc85bd0c0e 0x2bbc58387889ebb 0x163478e4789866e)) (q (w 0xc061568300960f 0x191431082690c99 0x2cc63458b309e3b 0x319a7b0c8a70f8d) (w 0x28be15a8351145e 0x28c2643c6c9190d 0x2d943f14a318d9e 0x1d940e88e5e96cb)))) (q (q (q (w 0x98c1ba4e5f9e5a 0x1541fe88be9e5b 0x3fc0c4814d02a2 0x111c22184eb0222) (w 0x14ec28f851b1b6a 0x1f940fc84af0a6e 0x1a44512864a9ec7 0x124424f84231516)) (q (w 0x15fc2348513090e 0x64462b8d9b0b02 0x3d8c3ea87dd0d9a 0x14fc1c784dd0996) (w 0x14dc3f281f90a3e 0x121c0fc8f42890f 0x1f845b287c6890f 0x1dac78d8e5e8923))) (q (q (w 0x72c2578f271e9e 0x7e428f854d0a96 0x1244512c53b0d0e 0x72c1c784af099a) (w 0x121e0fc84870fca 0x124627584471b69 0x16ce09085b30df9 0xc6434d8e5d0e5d)) (q (w 0x6043898bb88dfb 0x1bf45ec836b0d16 0xdb216ec2dd05be 0x1b41208a8b8302) (w 0x1d7c0d583970406 0x1dd4132871f0e2a 0x19d47a086fd0ee6 0x7fc54546fd8d36))))) (q (q (q (q (w 0xe5c1a483fd00da 0x86c3b087130ea2 0x16fc0e687350e66 0x13ac38080db0dfa) (w 0x36d42238443089a 0x1de21a4c3191e36 0xe5a37ec26504de 0x1c4c3af818100da)) (q (w 0x80c10381ab0e3a 0x1de4120880a8ef3 0x1a2c37e836906de 0x6041b7477997b2) (w 0xe5c1fe806d03fe 0x1e843cf87150ebe 0x16fc334869f0bf2 0x1c0406d87790b72))) (q (q (w 0x110c22684eb19ea 0xd2478d8db5088e 0x146c266838f0396 0x12bc29d85370a3e) (w 0x16ca1a4c1f9090e 0x824275826504e2 0xc00d80150efe 0x146c29d84cd1e36)) (q (w 0xe3c28f81cb090e 0x39a22d9c4af03f2 0x19d47a487550632 0x1c7c394875d0a22) (w 0x1a1c793876f154a 0x3c6c2d983490a9a 0x147c28d84cd0396 0x121c257853b0a6e)))) (q (q (q (w 0xcd4399434983f2 0x6045dc836d0a23 0x1c3c3ba806d1662 0x3d4c79a86e51b7e) (w 0x11346bc81cb1e36 0x36d422384eb023a 0x14dc28d84cd144a 0x121c28f838f0a76)) (q (w 0x16ce1a484af03f2 0x814132826f05b9 0x16cc00d80150412 0x11342758d7919ea) (w 0x28946da84470886 0x14ec29b851b099a 0x147c2438349095e 0x27e216ec1f9071e))) (q (q (w 0x90446043498e86 0x2ce41018487848a 0xd2439945b38d0e 0x167434c86750562) (w 0x1a6457943498b12 0x1d0e75487e48d33 0x1d560fc8db50a3d 0x146c3aa87430fc1)) (q (w 0x72c29b853b0a3e 0x16641a4474383f2 0x36c18f84eb0d3e 0x1d562c486750562) (w 0x9cc70f8eb30e65 0x3c540ee80730406 0x19d434f85970b66 0x38e427580db0d32)))))))) (q (q (q (q (q (q (q (w 0x1ea434380050eaa 0xbec15947558ed6 0x165c2cc86750d3e 0x1d2c3aa86e71e26) (w 0x1a1c79387290de6 0xe4c1c487430a9a 0x12bc28d853b099a 0x7e41c781cb0a3e)) (q (w 0x3fc56742b385ba 0x1d0e0ba87e10f8e 0x1ccc101824106da 0x3123a5c1f91772) (w 0x7e410480730e86 0x1cbc0398f3c818b 0x274062826504de 0xc643a586f10dee))) (q (q (w 0x1674334869f062a 0x3161c483930b22 0x209c40c8c871049 0x21d43f046f18f96) (w 0xcbc0ba86f10def 0x1a6c37e836906de 0x3142cb86750d16 0x44406d86991142)) (q (w 0x11342758edf0fda 0x3bfc2238443089e 0x72c1c784af000a 0x7e429d851f0a7e) (w 0xb741c482b30a6e 0x1bc678f86fc818b 0xc6434d8b630e5d 0x165c2cc82650de2)))) (q (q (q (w 0xe40198f13040e 0x36d422384eb0e02 0x72c2578393018a 0x14dc16e853b071e) (w 0x7e428f82b30a36 0x38e2062c4af099a 0xd26002876b0692 0x36c34c8b610d3d)) (q (w 0x1a1c2d9834909d6 0x36c5028efa8693 0x3b8433a86ad0562 0x12bc1c483490b2e) (w 0x14ec2a6876b0d0e 0x7e428f851b05ba 0x31425784cd000a 0xc6439642b18566))) (q (q (w 0x165c2cc86750d3e 0x13341c989671e26 0x1534343876f0562 0x147c257851b018a) (w 0xacc16e853b0396 0x34fc6da40c583f2 0x13ac159c4470563 0x14ec257811d15de)) (q (w 0x147c28d8537018a 0x36cc7a8434983f2 0x259c2c986991662 0x8640608d9e8b67) (w 0x191434f831f013a 0x259c3a3873b0dea 0x60c2d9859d0cd2 0x110c227844d09d6))))) (q (q (q (q (w 0x259c3888f4f088e 0x14ec28f84af1e26 0xe3c0e58537018a 0xe241c9834903f2) (w 0x19b434f40c185ba 0x60c13e823d05c2 0xc7c221844f0392 0x1d1c7a7872f013a)) (q (w 0x147c4b386f50e22 0xe3c0e585370a76 0xe241c9834903f2 0x3042cb8b310b32) (w 0x27625780c505ba 0x73c27582b305cd 0x14ec257809d023e 0x147c28d8537018a))) (q (q (w 0x27625784cd03f2 0x2cc4060cdb315e9 0x3020c1c9670b26 0x3c4c0c140c192ce) (w 0xc6406041838b32 0x3c4c2ce86690d3e 0x72419a824a8183 0x1cbc5dc844f089a)) (q (w 0x72e4b386e51e9e 0x72c08f87890921 0x60c06085971662 0xe3c25783930712) (w 0x27416e80c50a76 0x7e428f851b0a6e 0x27625784cd0692 0x30636686cb10bd)))) (q (q (q (w 0x316194819111a5 0x27ea0c1c5db1751 0x1b341be837904fe 0x2743ef41cb86a2) (w 0x9f61538d5a8433 0x9fc1458993189d 0x179468942b3917a 0xa2c1a642dd8126)) (q (w 0x169a1a4c37906fe 0xe3e2f081b10bfa 0x5fa02bc05707f9 0x17f42d6449184da) (w 0xff228fc5e10362 0x124439745938066 0x23ec55144918e22 0xd34467837c8b67))) (q (q (w 0xadc46c86c68de3 0x2da46a046f58cf6 0x1c062cc81a88dfb 0x76a39dc5d719c1) (w 0xc5c39947438b6a 0x1d2e12085be8e8f 0x1b1216ec50d05b9 0x61c3da47558c0e)) (q (w 0x1dfe2578c8a8ef3 0x36d422387c70fc6 0x191a3c4c53b0a36 0x10ac26648bd8d3a) (w 0x1e2629b8788919f 0x12bc469c8cf1b69 0x200246cc5370a36 0x36fc3f349f99afa)))))) (q (q (q (q (q (w 0x8644e1814d00aa 0x137426580ff13f2 0x34ec0888905013a 0x1e2429b88d9088e) (w 0xa6c2f282148f13 0x289618c836a93f3 0x1fb2545c1b50e75 0x245c0a84aa58a6e)) (q (w 0x3cea579c50d185e 0x7b44024af59902 0x200c56789951da6 0xbb43648c83100e) (w 0x2a1447d8c73122e 0x62c57987fb15ea 0xad404e8f3101fe 0x71c2df87f08ff7))) (q (q (w 0x34ec08882f11a42 0x146c6da8447089a 0xad429f87fb0a76 0x23ec4ca88e28ff7) (w 0x14dc3fd480386ae 0x3a3c4c789154a 0x49c0ef899510ee 0xad4401887505da)) (q (w 0x3fc0c58a5f01fe 0x24c28681528ff7 0x1dfc22388d8900b 0x1e263c487e08eff) (w 0xd24191832b0de1 0x46c6ae43498d9a 0x146c46942ff85fe 0x201e0c887e48de3)))) (q (q (q (w 0x201c0e5c1cb0fc9 0x234e3f18f31154a 0x1b642cc87170351 0xb34336801b0d3e) (w 0x46408a8ad50592 0x34ec3e388d9813a 0x36d422388d3063a 0x2a942b487890a36)) (q (w 0xd2440b48e38a76 0x295c3fc4a5f8fee 0x15a44828a5f0396 0x72e55288e3013a) (w 0x206441085d50b59 0xff42f885991046 0x674019869f0b72 0xe046a6866d0ce2))) (q (q (w 0x13ac26682c9059a 0x36d42238443089a 0x4ec2b4851b095e 0xc7429d8aa511c6) (w 0x1bc23fcc1cb0f12 0x16e43f846f19db6 0xb2415286711a42 0x113427581110fbe)) (q (w 0x2742578db5088e 0x1fe455285690a36 0x72c3c4831d0a76 0xe2c59988b28397) (w 0x34ac3f386f10712 0x111c2758111023a 0x15a428d809d1b6a 0x62c29d84af04fa))))) (q (q (q (q (w 0x1e240e5877f0f8e 0x19d20e5c219154a 0x6d44be46f18e86 0x1dfe2c48d408e87) (w 0x1f920e5c1cb0fe9 0x3b1c3e34789951a 0x238e47d894a8ff3 0x23ea4a5c32f127d)) (q (w 0x34c442d4a5792b6 0x4443c448139026 0x2b8c40147898fc2 0x21d417881e510e6) (w 0x3cc43f182b511c6 0x1f840e5887b0222 0x3ba252fc1cb0ff2 0x13742658801120a))) (q (q (w 0x3fc0c58af49003 0x17223fbc7f7150a 0x294c4ca862f0bae 0xef40da8ca71046) (w 0x20143fd881912ee 0x1fde04e87f7076a 0x1fda3fdc2b511b5 0x44425784cd01fe)) (q (w 0x13346b087e68fef 0xec08884af100a 0x1fdc08e85330a76 0x23523fbc21901fe) (w 0x1fdc40048d584c6 0x12bc2738111013a 0x14dc52f87e110f6 0x6c7a947f78396)))) (q (q (q (w 0x1a7c2cc8f529003 0x19b4155801b0706 0x12bc16482cd099a 0x236e01d831d0a66) (w 0x1fe60e587f911a5 0x12bc469c8db09cd 0x72c3fb87f910f6 0x62c1a487e48ff3)) (q (w 0x1fe4552809d0fbe 0x1fe4469887a8ff3 0x1fd40e584af0fee 0x1fde15a8d208397) (w 0x1fe619a826b06d9 0x2bbc469c24103b5 0xe2c1fd48db9b76 0x2a366358f2694bf))) (q (q (w 0xc43f98dcb1c71 0x1fbc0078a310712 0xad464780e70fda 0x5bc0ce81ad0fc6) (w 0xca465382d710ee 0x72c29d854d0a96 0x336417c831e90ef 0x1f8c15a8c8e863f)) (q (w 0xb5c27581ad0222 0x133410c832910ee 0x3bea43bc705095e 0x1fcc510831f151a) (w 0x28c41c483930062 0x1d0c3f687ef001e 0xca407b81090fc6 0x1dac3a48219095e))))))) (q (q (q (q (q (q (w 0x152c343853b0a9a 0x1f1c43b81cb0e0a 0xc7e29b84af099a 0xc7c3a4c2ff0f8d) (w 0x384007431f8fca 0xc7e18f87e090ef 0xb94353833d0de1 0x16c43ba46f185c6)) (q (w 0x3c7c17e86990cea 0xbf634386ab165e 0xe0c33a85b11c71 0x139c79486aa8d33) (w 0xb6c34c4a31895e 0x1dac17e8a31023a 0x139c355803b0892 0x21ec29d8533099a))) (q (q (w 0x72c257868710f2 0x1b3c06242db863e 0x1f9c1c48a290fe6 0x6743f689c30fde) (w 0xca445382d7194e 0x86407f81cb0a8e 0x3163f087e505b6 0xdd218fc18905b5)) (q (w 0x53419482d70416 0x21e443d832f0222 0xb6c062831f0396 0x1f9416d80ff0432) (w 0x143468b40c58fc2 0x76c3948f268417 0xb9c2db8245007a 0xb6e25784eb112e)))) (q (q (q (w 0x389218fc38b0999 0xe4436e46998716 0x9140ed87230e82 0x39ac34684490b6e) (w 0xcdc463811d0d62 0x12bc273803b013a 0x3c420edc1cb10f6 0x2dbc04e84af0726)) (q (w 0x14ec2578f270a96 0x133406283918396 0x34c43f78e1b095e 0x12bc10c87c70fc6) (w 0x16346a08822918f 0x6d42f185a90b0e 0x1a641c988191042 0x2a3439484cd0702))) (q (q (w 0x152c04e84af1e4e 0x45427281cb0a9a 0x8643e58a318232 0x2e1c3bf4af3918e) (w 0x1fba3bfc7d70fb2 0x2a341c98af59a62 0x133479387290efe 0x13940e5809d095e)) (q (w 0x231c08887f71a62 0xb6a3bfc21915e6 0xb6e0e58337013a 0x1f1a463c99505a9) (w 0x1dfc06282db0236 0xe441f781408eff 0xe4625784cd09d6 0x7944fc86d30b01))))) (q (q (q (q (w 0x1f046428091093e 0xfbe1c9885b130a 0x178c2c38d411081 0x1a7c2f885ad0b56) (w 0xfbc0da8743062a 0x34840a2817502ee 0x31ac34c82b5002a 0x139408a81191462)) (q (w 0x1a1c3e383910222 0x14fc1af86a1013a 0x1c9c20d83810a8e 0x15342a5842b0ed6) (w 0xe460e584af099a 0x16e42de86a316cd 0x16a42c3858d0fb2 0x1f3c3eb85e3036a))) (q (q (w 0x47c37386990726 0xb6c17f8aef09ca 0x10ac20d8391066e 0x12bc3bf84cd0702) (w 0x15342a58219018a 0x184435642ff8396 0xfbe4e187e68723 0x127e1c48af50fc5)) (q (w 0x1fb43f389171009 0x127c3f186a39572 0x72c2a384af099a 0xbfc07f821905fe) (w 0x12bc34c84cc8eff 0x3140e5833715de 0x201442d4985823e 0x2ad469649c3907e)))) (q (q (q (w 0x24c0aa87f302ea 0x1fb43f388bf05ba 0x4444c284cd0702 0xbfc3bf833705b6) (w 0x12bc2a3854b0a9a 0xb6e10c81cb018a 0x207a16ec42907fd 0x127c26642ff9026)) (q (w 0x127e07f8219095e 0xbfc69888051031 0x20144bb42ff9386 0xbfc2c886a3103e) (w 0x281435842ff8222 0x1a940ec89fc8d47 0x162433a86a30672 0x10ac090880d01b6))) (q (q (w 0x1bfc3928e390a5e 0x5d42b98b410882 0xbfc2b4852f1afa 0x137426584cd0856) (w 0xec0888b7f013a 0xb6c43d84af09ce 0x86409d81cb018a 0x1f62090c0ff093e)) (q (w 0x36020ecc7cb0fee 0xe0c63587310ee6 0x239c08a838b0712 0x2dfc10c83bd03b2) (w 0x12bc273803b0222 0x72c06282db10f6 0x36c78541218242 0x14cc71c85b10cea)))))) (q (q (q (q (q (w 0x1a1c458853b0892 0x21ec25784e70076 0x76c16d81210396 0x3163f080c505b6) (w 0x3b84356864106d1 0x486343831d0d3e 0xda20eccee11181 0x16020edc6ad1c3e)) (q (w 0x6a416642198916 0x1b3c4a942db863a 0xed43d787f085ff 0x34821c1c4eb1486) (w 0x1dd43f88675054a 0xbfc3f98c37093f 0x1f941c1811109ca 0xe2c1c487ef05b6))) (q (q (w 0x1a1c062809d095e 0x287c43b42db8396 0x22fc1f78d2b0416 0x151c48282db0fce) (w 0x10ac20d871f0ed6 0x82e0e5854d0a96 0x239a16dcb3906d1 0x72c2a387ed0416)) (q (w 0x6c380420b8fc6 0xe0e18e869f059a 0x377a1f7c6110c8d 0xc6c66c86090e96) (w 0x44427288d9093e 0x201c17f8d5d0fe6 0x82c3e387e5192a 0x153429d876b095e)))) (q (q (q (w 0x3c9c38f83830a96 0x31447381cb0d0e 0x72c2a387ed013a 0x82e04e87df0fc6) (w 0x1d3c17e8383067d 0x3d3c3a0876b0e36 0x924343853b0a66 0x139c4588449099a)) (q (w 0x72c04e8879095e 0xcfa105c20b018a 0xb2a17ec72b0e9e 0x386c3b943838352) (w 0xb8c39486a70cea 0x12bc27283bd0de2 0x10a41fa449f854e 0x1b9c34c841b0a5f))) (q (q (w 0x127c275831f023a 0x82c257827d013a 0x72c2a6854b018a 0x19d42da83ca863f) (w 0xb8c39386a70ece 0x153427286f105ca 0x10ac00d8930893f 0x13ac08e84cd0596)) (q (w 0x152c2a6831f093e 0x12bc13e82a7013a 0x27610580c50396 0x259c397833d1d4d) (w 0xb2c597801b0dce 0x474266842b1a9a 0x4ec04e894d10f6 0x72c257827d054e))))) (q (q (q (q (w 0x82c3a4820b018a 0x31650185ca813b 0xbb4106822711f5 0x266c6478a6c8397) (w 0x189c2e5420b856a 0xc7e2ee8d0c84fb 0xb5a24fc18d06e9 0xfba34cc0ff132a)) (q (w 0x56c06f46a39672 0x169c0158d6e8d4b 0x20418f46a78b52 0x1bc611c8222863f) (w 0x1c0630681d50b75 0x2c32393c5f511ad 0x37446f747318c0e 0x193422286468e93))) (q (q (w 0x1d3e0bb8cc88e97 0x1dd62fd839d0b59 0xfba16dc33905b5 0x16c0a043ef84d6) (w 0x201630385ce8eff 0x2b52406c62d07c5 0x280400748138036 0x21ee12681f690ef)) (q (w 0x235a46cccd702e5 0x1332473c53b0a66 0xc5456f45978b2e 0x26161208b22929b) (w 0x27e671589c385ca 0x247a518c7130e65 0x125c2c2491f82ee 0x1541da840c951b)))) (q (q (q (w 0x5547228ab6956b 0x2bbe09382f095bf 0xdfa1a4c1910691 0x36c2579c18913f6) (w 0x75c4994af5878e 0x20161da88049267 0x6a2586c47f0c95 0xcc42884b339cee)) (q (w 0x2d0618a81728a23 0x108a5b1c05f18d5 0x2d9e2458b65892e 0x200656a88010599) (w 0x3ce25b7c47b07f9 0x4444874bd9833e 0x11ec52e490f89d2 0x25b60bc896c986f))) (q (q (w 0xbca59dc1791675 0x18942e74c5784b2 0x321e11681c09903 0x32561d181bf0b51) (w 0x2822653c62f0b95 0x3142e64ce184a6 0x34361558f52818b 0x22ca68bc11b0fc5)) (q (w 0xf446404d218352 0x88c4bf8ca69903 0x14b60b0852c92ff 0x197a651c6251945) (w 0x1ca32fc259049a 0x71c402407382fa 0x329e17b8bb8900b 0x15ca630c5d318c1)))))))))) (q (q (q (q (q (w 0x1dac7704d2b88e2 0x34ee02c81429a63 0x34a6a6c2a911ad 0x378c00e4d5d831e) (w 0x35be11685aa9ac3 0x1d1a6bec05d1301 0x18bc5044d8184d6 0x36c63058e829b37)) (q (w 0x81a6d9c52702c5 0x14046ec4dbf80ba 0x36e62af8db89b97 0x38826ecc4ff1c25) (w 0x177c3ba4def856a 0x32062ec8c808eeb 0x398a6c4c6c91b11 0x17646514e1389fe))) (q (q (w 0x387e0c882fe9947 0x36824fac6cd13e9 0x1446d4da183aa 0x38861df8f2291b7) (w 0x24c623980671261 0x512712c3ad0b59 0x397e0bb8e4580d6 0x1042731c67b05e9)) (q (w 0x18246ee4e6980fe 0x73c71c4e6b8c1e 0xfd449883fa839f 0x3a0e4b986209263) (w 0x1032753c19f0595 0x53a754c14300aa 0x149c0b64ec78106 0x3b7e13587349db7)))) (q (q (q (w 0xeb2774c3631311 0xbba200c4010862 0xcbc3584efb8cfe 0x173c33f860705ea) (w 0x13a41da81110b9a 0xb22785c547127a 0xaac1654f11862e 0xb340d2879a9e27)) (q (w 0x2f5e1da8bd69e37 0x1fa278fc6270cc9 0xcbc4d54f23813a 0x360c2b949ab8592) (w 0x3c9e0f682229b07 0xdb2794c2651775 0x3b846c0c36b1b02 0x1e8c19783909e63))) (q (q (w 0x3c560cf8f149e6b 0x5ca6cac5071b29 0x248a79cc09f0216 0x1ed279dc58d0baa) (w 0x3cf60a287df00d2 0x1b6a127c24f0445 0xcbc30385cf111e 0x3c2c335887f0d56)) (q (w 0x5ec74446db8a8e 0x363c1c688e89d13 0x1ac3da48e9834a 0xbd2785c1450fce) (w 0xbb27a0c8fb0576 0x181c19785d10cfe 0x13b445a887f076a 0x394c7364f4389d2))))) (q (q (q (q (w 0x333408d88970c0e 0xbe476b4ccd8236 0x369c44082411daa 0x46c1538e2b05ca) (w 0x3b5640288b49ca7 0x47c172803d09d9 0x336e2838cda9e93 0x108a7a8c26f0411)) (q (w 0x5ec1b54f63874a 0x377601b8ddc9ecb 0x50a6bac6dd1ae9 0x1d641cc4f6782ea) (w 0x34ee08c8d3a9ed3 0x2ee26aac1a11aa9 0x2ee61b7836b0666 0x108a6aac2a71aa9))) (q (q (w 0x15146ee4f6b9222 0x158a6eec4e909d6 0x15a2b1c41d083e 0x12d4274405788fa) (w 0x192a7b7c54b1edb 0x1dbc7a684731da2 0x398625b8e609da3 0x3dc619e81c9127d)) (q (w 0xc1a511ca2309cd 0x11940294f73804e 0x1ac21efc3df0ba2 0xa8a511c87f1446) (w 0x116421142a393c2 0x47c58549e18862 0x2c2e0d082cc823f 0x1d5a5dac7351769)))) (q (q (q (w 0xa9c5604f7593c6 0x364e1538d929eef 0xbb27bcc4ab0fdd 0x11ec3f34f7b8d02) (w 0x74451f4f7d8f6a 0x25b608d896c9eff 0x21ba7c0c4bf0d05 0x87c1ac4f838ce6)) (q (w 0x19cc49e4f85843a 0x3e2611d8b469f0f 0x13627c5c06b16dd 0x32a27c6c5ab1d36) (w 0x41c1684f8f8aae 0x3e4e25a886e9f23 0x368a7cac353195d 0x39627cbc86f0cde))) (w 0x3e5272cc1d1077a 0xcbc3aa4f958c66 0x1d5608d8e6d13b2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(14,7674638256168252850309),(43,508946894765039623),(57,5354796317494725334120294602817540),(76,900812294652559497),(77,1080987069898621072),(78,712789),(83,8043703742031838986373),(86,5476443726140886613743508215889926),(88,981896878684758151),(95,572024229395554366),(96,1157565304919687264),(98,76775645027646455489609894),(117,100067639189659),(143,391843407506776071),(144,1819524076029878325),(156,963869838073323654),(193,9408924972108949561510),(229,631406548532830796058300022920),(231,2069028632356399463574783756935207),(233,463924642588205063),(236,222109872537665),(237,7423676388582859890083266424193084),(261,1144014922813980820),(268,9445818456959444705440),(269,26911129646),(289,30239925592079),(291,972894631259349140),(295,105015844151468),(318,8892375605650314879142),(324,72845455265533976401526924),(337,9372026958920956649616),(344,29017724957491957525372983),(345,9445881489759290073248),(352,1787951593732325385),(354,1148550411634647206),(355,3959857188),(365,572024227247915055),(366,42336097173512),(382,288265014660743214),(383,1085491218207924384),(384,441397847418920998),(387,981872689630298252),(391,968391031027835033),(392,1153061707239088283),(399,1040442026183917703),(417,1432213955031851062),(419,106115690905654),(420,140202833617065),(421,9445602263833748177041),(422,140200686117036),(449,10773348928149529100292),(455,1085493419445690537),(456,572024230469156911),(495,69823804943402543954854023),(503,572019282331312175),(512,954878033323925636),(513,7859258841836291661972),(525,224306412503116),(537,8560320698774741164228),(549,38387453479846891496267846),(553,572019280922140745),(567,1837530776884428881),(578,9445881521098123124919),(579,8523210791),(584,119687825394271211932098584),(591,869299194305052817),(595,631421661064923781390836826246),(596,972895730300788883),(597,55529028624425),(605,14757823148216879308818),(648,222105711403063),(655,1085493417432424617),(656,432391748951048219),(662,1126021967331868859),(663,42336097189956),(666,224306882322510),(681,4649007398023202455628),(689,123160269340877),(709,213861857525859),(713,360328107061862407),(714,490947890223923237),(715,454917993894920229),(729,9445881516150320717996),(804,4169450593401734242312),(815,9445818463007429484711),(844,99517480599705),(849,572024230469533743),(850,85232591066091683173285907),(851,70126147164364328548991125),(876,213856219611140),(877,70126220757660545743331415),(878,216055242866692),(879,13221142610),(880,69825297104947),(881,26105823278),(882,222652312633348),(883,224851335888900),(884,959366236768223379),(887,3252489),(888,12483657775),(889,3350793),(890,77077913330979720920457388),(891,104465886789684),(892,3318031),(893,3186967),(894,88859848212345678522023959),(895,3252503),(896,508963389318815791),(897,3350807),(898,12953329760),(900,3318043),(901,3350811),(905,3318049),(906,3350817),(908,3219749),(909,3252517),(911,3350821),(912,3186983),(914,3252519),(915,4169455102501000265774),(916,3350823),(917,26374258734),(918,14646976032994075500562),(919,26575585326),(920,131407545245776),(921,27112456238),(922,27448000558),(925,1040457421158686884),(926,277325772508900886745327140880),(927,213861052039244),(928,216060075294796),(929,1031427681043259561),(930,288263915149099054),(931,1819489987679658030),(932,279805279438555332391464910852),(933,62129655373872),(934,3187007),(935,328798508603850769),(938,633902377325933420680353079321),(939,1040435979809554582),(941,3219781),(942,3252549),(943,3318085),(946,3252551),(947,3318087),(949,222657145061452),(950,14647120165776485146642),(951,217709342736460),(952,218259904036963),(953,224307217989731),(954,1085493418036633764),(956,10805780496),(958,3187055),(959,40133852315655),(961,3318109),(964,1148518514588811287),(965,3318111),(966,454910296507981865),(968,59380406329385),(969,486444289657053225),(970,1148541615004664012),(971,8892371098750474723463),(973,270245117787422724),(977,270245117787709446),(979,564565947324798962360032346260),(982,8892362091551219982469),(983,1040457421293019305),(984,77380144857964065217847501),(1019,1040432131384615062),(1020,508942495712141344),(1021,824258248953741447),(1024,247613700556333186100230242310),(1025,9408699765738161119380),(1026,1044962114592628775),(1027,15100813376),(1029,3763397029505037295622),(1030,77077839584549018143350918),(1033,382838957232398341),(1034,37936372719621),(1079,463922444504809545),(1080,463924093772251215),(1081,12148121733),(1082,104465887043734),(1083,896316943107244164),(1084,8523595838),(1085,1035927981732978822),(1086,779213455983067284),(1087,69825297276990),(1088,4026982453),(1089,106115020243097),(1090,9408812373322977894601),(1091,463909248217432086),(1092,463922444504735766),(1093,247715573369208839),(1094,2576113625203072971356835363733508),(1095,1071984270166614182),(1096,47832447057945),(1097,572024230469492798),(1098,1153061708313116883),(1099,572017629976780822),(1100,51682885394454),(1101,34088551882774),(1102,1013428127551529110),(1103,968391031363379333),(1104,60480052568134),(1105,1013427028241064089),(1106,192970331111500),(1107,106113677860960),(1108,9408852909568317464736),(1109,977365238222061640),(1110,8006751703236677795904),(1111,8523368657784919367830),(1112,8523726942),(1113,3691421732),(1114,572017632124526614),(1115,9445818439365111021737),(1116,972894631594926281),(1117,1148524020133937302),(1118,62129789444144),(1119,119307280056392),(1120,8523726910),(1121,8449622213886123122823),(1122,8006706667240404090934),(1123,815249400767217812),(1124,9408852905719019782279),(1125,10805780544),(1126,3172948079714691497988),(1127,5704925261),(1128,30240126607365),(1129,10847144917140509089798),(1130,105015239254048),(1131,405366852517576750),(1132,1080994215314587796),(1133,10847144930335655264275),(1134,12617949331),(1135,117110606307475),(1136,968384434159108228),(1137,1148518521837527190),(1138,118211795656857),(1139,46734479147054),(1140,55530236583941),(1141,84122639433780),(1142,8560262140434176327816),(1143,15089679859869974413318),(1144,105015844151461),(1145,972894631259349139),(1146,571992890495336480),(1147,100617327526020),(1148,855784546259771542),(1149,140200551833772),(1150,1026904285508378648),(1151,69218862391239811863486612),(1152,56631627382820),(1153,88520954478656),(1154,10805780576),(1155,8302007694811517321352),(1156,69825498669118),(1157,116010759012502),(1158,5704810547),(1159,55313042229327396019560530),(1160,137453853434003),(1161,968358042658717828),(1162,118207768879236),(1163,100615582834820),(1164,8892235973167320187016),(1165,65289410570967669760229521),(1166,571992890495352870),(1167,508942496047505425),(1168,972865490711019653),(1169,8560320698775009566884),(1170,1017933926403367090),(1171,5570527285),(1172,201766424133708),(1173,33854018585810625662386222),(1174,70126147164355522254413862),(1175,900803498021822473),(1176,2292135137996457148764911801876486),(1177,31131979925112522446880772),(1178,8855482116403384385732),(1179,32989040255012),(1180,178676679950412),(1181,508966138299252772),(1182,572010484829143110),(1183,34088551882790),(1184,7674768860557446594696),(1185,972894630453649558),(1186,59380406575172),(1187,1126024165750956215),(1188,454892702644117542),(1189,105007051874342),(1190,869291495843684413),(1191,571992890495377446),(1192,6644473924),(1193,1153054008711504032),(1194,9445602264932790042685),(1195,1080989267109191734),(1196,633898146676441616215547707565),(1197,9445818464106941382829),(1198,9408924972660719100111),(1199,140204578291884),(1200,35737685065760),(1201,4685909891719534927897),(1202,4686022496003333521457),(1203,218254266122244),(1204,9445602263833211363488),(1205,1080989268317151304),(1206,3579060193706555678737),(1207,1017933926738911410),(1208,328801260268757017),(1209,24629428270),(1210,10133700633),(1211,8412616117598292582454),(1212,140202833862860),(1213,1026937276696404133),(1214,103366375415972),(1215,77077581330138582339649705),(1216,508960089106333704),(1217,4169401049959085973529),(1218,567488741649129511),(1219,1031427681043259565),(1220,8254881845),(1221,508960089106333764),(1222,495452588020785190),(1223,59380406452284),(1224,10804731912),(1225,106115557138606),(1226,12685058222),(1227,8560320698774472466596),(1228,46733808017444),(1229,99517749108884),(1230,38387896282777701094899777),(1231,30240126844950),(1232,391851654179504150),(1233,8560320698775009263749),(1234,47833453846550),(1235,454892702174330888),(1236,7674638263316085088398),(1237,824241199409233973),(1238,72845455256526777146785932),(1239,125908578640005),(1240,3726571094801937383449),(1241,1126024165952250003),(1242,8523260544995784310824),(1243,4868332964281059952614886513688712),(1244,4868332964281059952611038222991496),(1245,936832844864536709),(1246,999917878962200726),(1247,124258908332187),(1248,77077802650513628523192454),(1249,38083524784862569146236950),(1250,292766963879641105),(1251,15301746797),(1252,1153045214564843553),(1253,972895731307806868),(1254,59380406312996),(1255,1148518522240204950),(1256,9445818464106941358256),(1257,13825794191),(1258,328789163828887577),(1259,60480052420678),(1260,495452589698629654),(1261,9445881489759289999505),(1262,508946894765105169),(1263,572024230469492830),(1264,131406270963909),(1265,106115691372716),(1266,117657945956485),(1267,77077544414117043620905126),(1268,633897844481704544924962390160),(1269,8302007728900404797638),(1270,1153027620231037088),(1271,1013430327178879174),(1272,923346238124064922),(1273,972895730301067411),(1274,77077322904563873509220500),(1275,9408965501208202059959),(1276,2555799030972009993923365389410326),(1277,12953559214),(1278,60480052568102),(1279,1153045212618424494),(1280,109413689344135),(1281,1144046262788087982),(1282,4685972950911753486394),(1283,6752080344761731047497),(1284,8781695141208258961583),(1285,972869339471618183),(1286,7969808689242353901701),(1287,1148550409084117152),(1288,1153027619761291424),(1289,67627347927110),(1290,9445746394416463552672),(1291,77380144799411771631329440),(1292,77380144799408473029337248),(1293,9445746396066469306528),(1294,69520245214845787398537369),(1295,972888031169290373),(1296,67077793423420),(1297,69823804758733514997424190),(1298,35738289135648),(1299,7121289985949594280030),(1300,62129185521700),(1301,972865490711134341),(1302,508946894630821896),(1303,633902377621486702610177392800),(1304,19394936878),(1305,1040435979809603759),(1306,463926292795432998),(1307,56630687752199),(1308,1148524020133937318),(1309,1013431976379195542),(1310,103366240837765),(1311,463922444504735782),(1312,105014636109975),(1313,463918595878494230),(1314,1044962122310688903),(1315,7969952809929397239961),(1316,14966317118),(1317,69826572509278),(1318,1153061708313157822),(1319,77380661366797577248817318),(1320,124807187701924),(1321,124806717800596),(1322,117108257235078),(1323,633902378027517761154866208951),(1324,8302021240249378193558),(1325,9408852906269715513494),(1326,360328106927792145),(1327,382846105198592005),(1328,508966136420106257),(1329,1040432131183132807),(1330,869299744128032949),(1331,1130533264211607716),(1332,68009493737162027396350088),(1333,495452589698654246),(1334,9371810781190369230996),(1335,1031423832416747653),(1336,131403921899695),(1337,100617462079638),(1338,70126220906302428157116551),(1339,9408852906269715611798),(1340,117659959222405),(1341,8560329705973257527431),(1342,1148555358832672879),(1343,1080943079768596521),(1344,1017928977191755954),(1345,1044962122512515238),(1346,1148518522441531542),(1347,846767450393575557),(1348,56631627399206),(1349,1040457421158785193),(1350,9445818456959042035872),(1351,1148550411634352305),(1352,68009936571621334196748436),(1353,72846304040972138493051015),(1354,6494006103054195196039),(1355,8855337954475728314409),(1356,8855337958878606925848),(1357,1153061708312854707),(1358,1071984270167023814),(1359,7969952822021810364549),(1360,8855301925678172479529),(1361,9445881516150320775340),(1362,1835093),(1363,34156176199688195116933124),(1364,125355601207437),(1365,508962288129548305),(1366,4021795574920730066990),(1367,30528992912474685042966564),(1368,14647138180724011745284),(1369,1148541615004565708),(1370,8560226109437797523465),(1371,824242854582960260),(1372,824258248953725061),(1373,1148550411231887567),(1374,117112149426308),(1375,508929300297359377),(1376,454896551270432809),(1377,9445881489758954578080),(1378,64380760554111020678324294),(1379,508962287257034793),(1380,7047444454062500708488),(1381,103366241173637),(1382,14315051745353585434628),(1383,8412562073858579103892),(1384,3136320334185749331972),(1385,508960089106317320),(1386,46733808074805),(1387,3800290510505160884228),(1388,91812442480676),(1389,106115355779217),(1390,1787959290313760772),(1391,7969817686545534091396),(1392,283757015711555592),(1393,99515802632324),(1394,88255274414892394825711620),(1395,495452590638030889),(1396,3173083187703512612868),(1397,567488191557713966),(1398,508942496047636512),(1399,824256599484997779),(1400,34088551653395),(1401,1153027619291512985),(1402,31133160660864922755940356),(1403,45633893752854),(1404,105559626096665),(1405,122604070322238),(1406,117110136283270),(1407,463924642386993193),(1408,118761551708341),(1409,69822679752751),(1410,15089684372816524361732),(1411,1085497268072390852),(1412,3726625152843020312601),(1413,55529364168745),(1414,508967237542346769),(1415,12953329680),(1416,328785314934104086),(1417,40134926139417),(1418,572019282331623504),(1419,62129185767492),(1420,69826572492860),(1421,72543814187520866819375264),(1422,1736801),(1423,21408202798),(1424,567488741649104942),(1425,567488741649129518),(1426,1819484489450332199),(1427,9445602263833278414911),(1428,125357748953229),(1429,68916630976875148755771552),(1430,118211795820725),(1431,69825297096763),(1432,53881573171255),(1433,3689610048811749908484),(1434,9408965508355497402540),(1435,508963389318750249),(1436,69827176046639),(1437,53329065615377),(1438,33853465129440271045066768),(1439,33853243727977340482420752),(1440,87970863480893),(1441,90712461066248),(1442,20468678702),(1443,4132358934776217190416),(1444,314470622262866765796719509520),(1445,8523395679932775022793),(1446,981902929958609095),(1447,103366375415956),(1448,999917329072070806),(1449,22542136057861),(1450,9408924967160811806901),(1451,4685936903971114770473),(1452,118209782145156),(1453,869299194305052825),(1454,30239858483222),(1455,247725470584791078),(1456,3320765255824458620974),(1457,15089828479207433445385),(1458,1085491219885859022),(1459,132506252427473),(1460,56631425687559),(1461,56631627227183),(1462,59380540940324),(1463,436889300727111688),(1464,463924644199129120),(1465,2271810629665761323893946283327497),(1466,105007051849766),(1467,77380661380308928101482672),(1468,59380540940356),(1469,6778626084),(1470,104465887043750),(1471,69825297129531),(1472,110621361578704934185320486),(1473,9445881516150925017278),(1474,1071983720276877513),(1475,56631627014151),(1476,118211795779732),(1477,220698924347031577),(1478,360328107062009881),(1479,572024229395554336),(1480,69825297080375),(1481,69823350923296),(1482,436892599463755784),(1483,108312969494662),(1484,815204864639705113),(1485,972895723387936791),(1486,69826370846779),(1487,436889300592959505),(1488,8523251546600273993878),(1489,247720521641435143),(1490,77078245412924138787963070),(1491,1040449725718405270),(1492,9408924972660920205478),(1493,132504104681649),(1494,118211795779765),(1495,124801348304932),(1496,1085469776657350801),(1497,4132561619851944771660),(1498,4132570628149905670190),(1499,9408924972110828871846),(1500,14905541204448148529184),(1501,571992890025566240),(1502,8892375605650314944687),(1503,77077913371529712034717864),(1504,1148548762098712766),(1505,7969961829224622252167),(1506,999917329072046230),(1507,38386863166017186210258990),(1508,1148550411030372524),(1509,454903699236519941),(1510,117110941868213),(1511,463901000940683272),(1512,463926292258414633),(1513,1040453574143418569),(1514,70126220906306276918108296),(1515,109414628007944),(1516,314454301432251563378183651334),(1517,1824027674583752780),(1518,1783495277937418316),(1519,906210194089666827543604756526),(1520,62129185620016),(1521,9408965499558397796542),(1522,436900845800652817),(1523,138000857333908),(1524,999917328869679127),(1525,70126220933327874010955926),(1526,574473094970082794893887996036),(1527,8560262142083443769477),(1528,574473094970082798742581878982),(1529,7969952822025031950483),(1530,77380661420845722727334094),(1531,65289669010057028514799751),(1532,67103352950434537419497510),(1533,8523395679932774531204),(1534,923341288442593425),(1535,117110136520878),(1536,68916557090809215412502669),(1537,14631403599),(1538,436892599463739424),(1539,3800484178484821090336),(1540,55531914502217),(1541,12027664488512367419431),(1542,33853944789819434585333764),(1543,463906499438460975),(1544,463901001544548359),(1545,255033179546539802132117340164),(1546,56631426162767),(1547,14462814868921438027822),(1548,77077913394053208803508400),(1549,1148538315999994054),(1550,67077457584181),(1551,1076486768202145926),(1552,119859250946199),(1553,4132561619851005083694),(1554,436900845800595473),(1555,571992890830938144),(1556,77379554490087314904653984),(1557,1035950524204638342),(1558,905307647540011140),(1559,7969898762884168753285),(1560,122601385640006),(1561,508962288934920252),(1562,7969961814378463568020),(1563,436889300593090577),(1564,454910296508121096),(1565,569520428118590078569229238409),(1566,8191327264458147291289),(1567,508960090515644448),(1568,7969808679346279424133),(1569,7969961822626344386713),(1570,508966138030718993),(1571,99517815898244),(1572,1035950523265114246),(1573,689131017068421254),(1574,508963389319012425),(1575,9445881489759759859872),(1576,1031441426750709908),(1577,463918595744276548),(1578,972865490711117959),(1579,1076464776828543126),(1580,120410819035284),(1581,7121298999746791473297),(1582,8892375604550803300525),(1583,10268876934),(1584,1085497268072390820),(1585,116004785676310),(1586,972895731307823254),(1587,8486358058452854882472),(1588,572019281391935567),(1589,1842020078028251140),(1590,232759931426677612220204130308),(1591,1153027620096917649),(1592,161084493905996),(1593,9445881505702342967468),(1594,454917444139032612),(1595,1031448024021876937),(1596,123709488275604),(1597,508946894630887441),(1598,1035925232349929606),(1599,77380144848956865694474416),(1600,1085494517682479270),(1601,125906229543045),(1602,12147925126),(1603,851279296895164548),(1604,77380144799411771564171424),(1605,391858252256043033),(1606,16040583295),(1607,869295345343234198),(1608,1126026915805282482),(1609,508962287592579113),(1610,8560320698774204096645),(1611,887312492832915590),(1612,53330676228118),(1613,959382182304325766),(1614,9445818456959444771017),(1615,118761551634565),(1616,9408924968812025217169),(1617,1085494518957596873),(1618,9408884439714182586569),(1619,1819557058157355049),(1620,9445881521099398504670),(1621,1013428127551529120),(1622,1085491219885859020),(1623,9445881514501254799550),(1624,9445881516150522241214),(1625,70126147096801536703266948),(1626,8449581680390569533588),(1627,574468863618817452035002777672),(1628,8707908163812835532964),(1629,77379554490087314904318097),(1630,972895731106570390),(1631,436884902143926289),(1632,69825297129527),(1633,1153045214564843713),(1634,999917878962176135),(1635,4362526773),(1636,328780366661992465),(1637,572010484829003831),(1638,70126220505415531538866201),(1639,72846340893922941463986312),(1640,8043703742031838986385),(1641,1130525566757953671),(1642,8302034751047589240992),(1643,16108069005),(1644,69826572509246),(1645,1031448024021803156),(1646,9445881507353825304784),(1647,118761551200403),(1648,8560329707621518287023),(1649,7969714099905612644361),(1650,7969714099905477402633),(1651,571992890830938160),(1652,1148541614736162970),(1653,65289669010057028514816133),(1654,571992890495352854),(1655,571992890495377430),(1656,131957301805245),(1657,999919528296767623),(1658,508967236401635369),(1659,35737685082148),(1660,1040449724912705683),(1661,100617462005910),(1662,7674768869354546274440),(1663,8892253978219376681096),(1664,1049465172316979241),(1665,70126220906302428560302216),(1666,534855084371945943980223701127),(1667,77380661380308926557970608),(1668,569519521424225367597751271558),(1669,9408924972109151125670),(1670,247613700556333182251805229060),(1671,999919528296767638),(1672,508960088569397265),(1673,72846340934460285912645768),(1674,7969898751338826875015),(1675,100061396803607),(1676,1013428673683046548),(1677,13503584177088541343783),(1678,91816133935174),(1679,1148524020133838998),(1680,10773348929249242054660),(1681,959366238378950809),(1682,7969961814377993674887),(1683,1144037465621381325),(1684,100617461989524),(1685,436900846203306001),(1686,123705863905296),(1687,98967322140813),(1688,4685878361574743744575),(1689,436884902144024601),(1690,423386197419933718),(1691,1013422626436186257),(1692,1144046262788145329),(1693,391835709717291015),(1694,224307687710798),(1695,4685878361574743728183),(1696,88859848212345678522023942),(1697,34155954870293305093595161),(1698,79171347292193),(1699,83569393803297),(1700,123709689569481),(1701,423386197889835033),(1702,3320765255823653232686),(1703,8302034750497363517593),(1704,8449626711987856973988),(1705,1022440824767094985),(1706,1764713253186938012756388855562244),(1707,131957436235919),(1708,9445863475360914858144),(1709,391858251249369095),(1710,8301971678658546483336),(1711,959382182505652377),(1712,68010120926460533521105029),(1713,9408852905718818726041),(1714,8560104494653659848837),(1715,65289927183388373549236359),(1716,1031442526463664276),(1717,4686022496006085025847),(1718,1153061705090981983),(1719,8707894651363545030829),(1720,1130525566690705558),(1721,9445746381771072995481),(1722,252556090025577527100190015492),(1723,69826371133527),(1724,495452588557656105),(1725,104466155495590),(1726,4169401049959085973511),(1727,1153045214162182304),(1728,14905478154053499658272),(1729,4685909895568966672416),(1730,436884902009765913),(1731,8523364151435908554902),(1732,9408924968811555397777),(1733,463926291520200745),(1734,62129655373895),(1735,55528894382085),(1736,463893304023654407),(1737,463901001746030614),(1738,9445746392766927339665),(1739,47833453633555),(1740,463918595274121235),(1741,9408884439714383716527),(1742,277313379838496069447845986308),(1743,33539064520742),(1744,56628540219439),(1745,495452590436966473),(1746,495452590638293065),(1747,47832447000584),(1748,9445818456959444754633),(1749,423386199231766547),(1750,1085491219550249153),(1751,8560113501852780404871),(1752,4169464116847886041146),(1753,122608030015634),(1754,4649011904371877331020),(1755,7859258841836291530886),(1756,1148538315932745878),(1757,47832447107091),(1758,13503584176538181550119),(1759,328789163828887559),(1760,7969961813278951940243),(1761,423386197419933721),(1762,8301994206003068993669),(1763,139652338819167),(1764,1080917243191697440),(1765,1040455223679312073),(1766,9408852905719624155286),(1767,9445818456959444689056),(1768,62127776063527),(1769,84023517582450822507331602),(1770,999917878961823879),(1771,999917878961578119),(1772,999917329071923353),(1773,69826371084375),(1774,2069045966237253913933491984211972),(1775,4685900884520682864686),(1776,4027015221),(1777,123709689569425),(1778,124808865546388),(1779,53332622811168),(1780,29319771904421381364203566),(1781,117107988676740),(1782,1080990362929848399),(1783,1031424932129742981),(1784,463924642588180487),(1785,8781695141205171814550),(1786,1071983720276615337),(1787,8892402627796626940069),(1788,21761550277852453192908804),(1789,2140065532221638107142),(1790,508967237542551600),(1791,436896997912944708),(1792,9445602264933595480209),(1793,60480052158502),(1794,495452587550883862),(1795,495452587550908438),(1796,572013781216305199),(1797,999917878961954963),(1798,55528894382121),(1799,9445746393866908999833),(1800,67103352950413652806238343),(1801,968391028141875336),(1802,432395047888601164),(1803,4685855843575600177205),(1804,572024230469533775),(1805,55531042127945),(1806,1783478785128718412),(1807,132506252222647),(1808,222855504012178968679329153063),(1809,9408965508355497320620),(1810,584377824689800799288105926788),(1811,117111478493317),(1812,959382182505652357),(1813,391847256133115929),(1814,69825498636350),(1815,963883583378350217),(1816,2662693),(1817,454892702644117512),(1818,1071984270166999175),(1819,391853303446970393),(1820,30830929165428868883472390),(1821,3800484190580187258921),(1822,968374537145335961),(1823,4095641109555126394930),(1824,463904850171043881),(1825,463901001410486280),(1826,40134322102289),(1827,29017540449518823783596048),(1828,216195324652494865),(1829,4685972946511357853718),(1830,3959873589),(1831,7969952794534355206277),(1832,427884850654429230),(1833,3763527634444456624153),(1834,4827785482278566801817606686490711),(1835,3210048751038498021398),(1836,3800421132487614603289),(1837,549493036447842323),(1838,14647264289761727758386),(1839,40136536694801),(1840,51682885427219),(1841,1130507972356915350),(1842,7969961814378463568008),(1843,84122639843460),(1844,70125667467947571359719559),(1845,314470926228392185669124931588),(1846,391851654649405465),(1847,4685936913316963606569),(1848,3800267998004716560388),(1849,238717171281231877),(1850,436884902143983641),(1851,19663372334),(1852,968378385771577497),(1853,1004372540053184550),(1854,463904850170945558),(1855,328789163828871193),(1856,1035941177416278183),(1857,4649079462213773115438),(1858,508963389520125993),(1859,8523710524),(1860,38387564173822132165812249),(1861,572019281995767863),(1862,255045269358156281734655688708),(1863,4685972950912223248442),(1864,11073413173),(1865,508966136688746544),(1866,1035941177416278159),(1867,14647043587536429703177),(1868,2140070035820258713604),(1869,810742502202318997),(1870,549493033964593171),(1871,572024229798355023),(1872,454910296508039221),(1873,314465485176787228646323568644),(1874,25993897608793307228454916),(1875,29140413915141),(1876,574467049787519346382024679446),(1877,454917444138770437),(1878,463926292795170823),(1879,1787959290783539204),(1880,69826370871355),(1881,69826370838587),(1882,483381),(1883,2324505951910792208401),(1884,40134926082070),(1885,549493036112338963),(1886,360328106927792153),(1887,8302034751047320469649),(1888,283753167957860360),(1889,17531453733448356548722692),(1890,508942496182009897),(1891,65287897906426778783719557),(1892,224307956162641),(1893,1837530776884461600),(1894,7248240693),(1895,1153061708313116735),(1896,980486898678163469707078221865),(1897,508963389520388169),(1898,574473998380395573308752715798),(1899,3763397025106588131334),(1900,7584202829),(1901,1004423124165492876),(1902,108308271325257),(1903,1842034374364053553),(1904,222109872169023),(1905,572019281995808830),(1906,508946893221715985),(1907,972894627433619589),(1908,553978492522766369),(1909,67627347927078),(1910,572019281996005414),(1911,636374026570292702559656329352),(1912,508950742586228783),(1913,14647106637931078631428),(1914,56631426015279),(1915,7969952790685863182469),(1916,47831507476487),(1917,124807321936022),(1918,62128782958640),(1919,567506335982796876),(1920,1153054008711504025),(1921,123616465476733266517180420),(1922,62127776309296),(1923,4095641094161963606038),(1924,53882177339442),(1925,109960826716185),(1926,69825297244231),(1927,69824827506767),(1928,35738087759922),(1929,3557064723),(1930,727939572700690847966047551493),(1931,29017540436006924584230928),(1932,33853612680873213182877742),(1933,454896551270400006),(1934,906210194089666827543739220009),(1935,77380144830941916288123055),(1936,7315300388),(1937,1736791),(1938,123616428434603792144596998),(1939,1040433780786299047),(1940,571992889958408224),(1941,508958989997170729),(1942,869299194304921649),(1943,9445881521099196784812),(1944,14905541230836763238432),(1945,72846304040972138493558980),(1946,472931482903302523219691773958),(1947,161085299392611),(1948,959370085461532805),(1949,1040457422299799716),(1950,92368640671769),(1951,7248289851),(1952,9408681751339047633046),(1953,69822218338743175975985174),(1954,1148550411634647238),(1955,3763586205431351590988),(1956,423386197420032007),(1957,508966136890007593),(1958,1783487578738401321),(1959,26575806542),(1960,292756518183510024),(1961,30226281806193013062418436),(1962,30240126869509),(1963,391858252256043027),(1964,9445881521099398504638),(1965,807160482324201356930176049158),(1966,77380661294669605875671081),(1967,495452588557590569),(1968,106113677393944),(1969,1031444175731146949),(1970,436884902144081945),(1971,88512363937800),(1972,14315123807345938309124),(1973,1126021966459404435),(1974,51683154124822),(1975,69825095983126),(1976,571987392802971689),(1977,8043667713234820022405),(1978,1040437629076996246),(1979,454896551404675113),(1980,125348016988201),(1981,116011228913830),(1982,109960827248721),(1983,3800452665382795665449),(1984,1126024166355148978),(1985,463922444504735795),(1986,105565935550637),(1987,572010484829044787),(1988,4132358934776217133072),(1989,436889300727177233),(1990,4787215711311954991283089710612648),(1991,77380661420846272550281435),(1992,959370086871089305),(1993,463922444773285961),(1994,9445881507353221144751),(1995,495452590168531017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46c3aa853f09d9 0x3e6619d87328eab 0x15ca6b6c32f1ad9 0x1b47a84f7d9efa) (w 0x39a62858e689ea3 0x243e4ef866b121d 0x277e4ef866b10dd 0x2c9a7cdc1f105d9)) (q (w 0x7447764b2784c6 0x3e761248aea9ddb 0xdaa725ce4b1b85 0x30040b94f9f8a22) (w 0x41c3f04c019656 0x3e8e0318c6a9f43 0x3e9630583c31141 0x2c4a6c1c5471b05))) (q (q (w 0x92430e4fa782f6 0x19ac43f861d8d56 0x142c08084da90ff 0x16b42c685ec9f53) (w 0xe042f8819d0b56 0x1b452e864d0412 0x5fa2f6c3eb04e6 0x16aa52ec73f0e1a)) (q (w 0x1bf42764fab8cfa 0x3eb643783bd0cde 0x3a7d7cc2d0815 0x30fc3f34fb180ee) (w 0xed42728ea89f67 0x3ed625f84229d53 0x376a7dbc4690c89 0x245c0a94fb98c12)))) (q (q (q (w 0x35341644fbb8202 0x3bce08e8ef29a9b 0x28d43a08245182d 0x541cc4c179b4a) (w 0x38727dec3fd07ea 0x3d5a7dfcfbd0eba 0x1c437686dd096e 0x28dc1fa83fd002a)) (q (w 0x19dc2e84071877a 0x3d5e1de87548ddb 0x10327e0c11b1931 0x16827e1c5e3073e) (w 0x1fc22d0c013002a 0xef44b84fc59cb2 0x35be6b78f8c9f8f 0xbd27c6c6711de9))) (q (q (w 0x2bdc5214fc98086 0x2f2e0328bca95ef 0xf1e08c83c709d9 0x3a326d5c4b71b55) (w 0x3afa746c3bd1b32 0xb7c2df4ebf831e 0x1aa42764fcb93b2 0x3f3608d8e6d13b2)) (q (w 0xfea788c2a91e21 0x1e1c36e838700ca 0x12d422685511b6a 0x28dc64589d909da) (w 0xe1e6cc83bd0236 0x333236ec1b50fc1 0xce41b44787866e 0x3f4603787e69f9f))))) (q (q (q (q (w 0x9ea5bec1e716f9 0x5f45f24fd3968a 0x3f5622f863697cb 0x398c27c82590b8e) (w 0x3f5e36186c50cf2 0x13c26c3c12f1b0d 0x88a7ecc55b0a02 0x1a4c5de85c912b2)) (q (w 0x2a3c36086770d22 0x3f6e1a886cb0c46 0x16027eec6791fb1 0x1af42e74fdf831e) (w 0x3a041794fe197d6 0x12f427d84f09fc7 0x27160be89c49fcb 0x50261dc4c51875))) (q (q (w 0x3fa627c8fe78222 0x330a54ec6251539 0x2fbc0074feb8d9e 0x124c31d8df69fdb) (w 0x80a31dc21d083a 0x7247614fef8026 0x3fc62f88c1c9d87 0x3054221866f09cd)) (q (w 0x3fce2f98646982b 0x172c2e4805103e5 0x3fde04e87ea9feb 0x3fe60a18be907f9) (w 0xcc03282a71d49 0x3a9609f81450592 0x20027fdc0330289 0x1ed2400c6730556)))) (q (q (q (w 0x3ffe3f28ffd82ee 0x13c2800c05105e9 0xe245bc5003879e 0x15642809002a00b) (w 0x163479385d0a007 0x3f467e881409e4f 0x156461450078222 0x19f42e84c298a02)) (q (w 0x156465d500989e2 0x29642114cbb8846 0x13d4292856494b3 0x13bc1f3500b89ee) (w 0x18b41ed85c889df 0x403e18c8ddea01b 0xb12808c08f0f69 0x268a809cf4500a2))) (q (q (w 0x106a80ac1bf14a6 0x43463c50178a62 0xaf409880eea033 0x27440d501b898a) (w 0x274416501d903a 0x17b623e85eca03f 0xb0c18a88eb05a1 0x408e2a389dea043)) (q (w 0x409634586890e4d 0x27b2813cdb10c89 0x38409b49ed8322 0x12d42a5886ea053) (w 0x19b47f885aca057 0xc7416682c9033a 0xf243b2872e9fe3 0x1d8c180872aa05b)))))) (q (q (q (q (q (w 0x40be18e83688603 0x40c625a851b09cd 0x3ef2297c42b0a5d 0x3852819c5f30c86) (w 0x22942a75035885e 0x225e19b8896914b 0x13d281bc2711fe5 0x12f40978dd91892)) (q (w 0xe0426d4c4989fe 0x40ee22388d6a073 0x75e0eb83c10b7d 0xf9281ec3e509f1) (w 0x2f6c770503f88aa 0x4fc74b8144a083 0x2d165a282769d2f 0x13e25cec33b1739))) (q (q (w 0x302c2dc5043826a 0x1a6c1644c0b8b76 0x27346c7469b8cda 0x156c51d49cd834a) (w 0x411e09a84f2a08b 0x1a1c19b896519cd 0x117c1a886c492cb 0x1b342ad83e5208e)) (q (w 0x412601a8140a08f 0x17c466b8b410d3d 0x412e27d84d69683 0x17342e482590c71) (w 0xde4478837ea09b 0x41462f98790a09f 0x1a0a829cafd09b1 0x18246d15055856a)))) (q (q (q (w 0x17240f385eea0af 0x142426d50598ba2 0x41762ac8cc4a0b7 0x22a282fc5551989) (w 0x19ac27548a9832e 0x1a0c2958422a0c3 0x29ba831c58d07b6 0x1a447c05065856a)) (q (w 0x10ce2198934a0cf 0x41a677e860f1161 0x301a3fdc12b0ff5 0x3a32603c5891dea) (w 0x2a72746c06500b6 0x116c065506b87b6 0x41b60c6845b81aa 0x27ea837c5fb0b49))) (q (q (w 0x9c41015071850a 0x41d6138902ea0e7 0x288283bc54509d9 0xa9c67b50798cda) (w 0x2f3e0378bce99ef 0x41ee02d80390285 0x41f629f806f1ff1 0x108a4f5c3db13d5)) (q (w 0x41fe50c8a8d1436 0x226a445c05b1115 0x39c0b55081865e 0x13045f9508381c2) (w 0x421618d8ec297e7 0x2baa71cc4471c71 0x141c2be50878482 0x422e4e182e2a113))))) (q (q (q (q (w 0x343a846c4270731 0xf54799508f8aaa 0x424608084d49e67 0x3a82dc10120b5) (w 0x2af2071c02901c6 0x31540ab84d50046 0x2dda55ec18b20b6 0x23ac26a50938d92)) (q (w 0xe9426d48eb8996 0x29e20f80a6a12b 0x2da84bc0fd029d 0xc141ae425f84be) (w 0x27a64f486c086bb 0x81a84cc60f11cd 0x13ec83f509b84de 0x42764948f1ca0ff))) (q (q (w 0x3b0a84fc9fb06f5 0x2b0c57950a1855a 0x9cc72450a38312 0xcec19e87449c93) (w 0x2844838834aa14b 0x3be15f80ee8697 0xf92508c5fb160d 0x97a679cc1b19e6)) (q (w 0x16c4b3425f88ca 0x274407446580ca 0x140c284880f9022 0x12f427f84f0a0e3) (w 0x3d1480983e2a14f 0x42ae3658ca8a153 0x1ab2852c3372149 0x17f458350ad866e)))) (q (q (q (w 0x42c63ae8fbca15f 0x2c5a0ecc60903b1 0x2da460850b38b12 0x1a0417484f89823) (w 0x175412c85cc85d3 0x18d431c83d50b1a 0x42d615683028c6b 0x1d5a693c41d1a4d)) (q (w 0xa747004c5b98b6 0x41ae2e9906a9c03 0xfd230ec61d0d5d 0x152423586ab0892) (w 0xffc01b83cca16f 0xf8427a50b987ea 0x309e0bd8c26a177 0x42f615e813105e1))) (q (q (w 0x3f0e04083d31f85 0xe7c26080f909b1 0x2a7e0828a9ea17f 0x241a773c1051dcd) (w 0x42c6f549078202 0x430e77a86aca183 0x22c41248b2f11ad 0x3322862c6870d5e)) (q (w 0x1a445fa4cc982f2 0x431e1d58b8897eb 0x10f25c1c6cb1705 0x2c18350c98136) (w 0x43360c7857ca197 0x5fa867c4650edd 0x97431c50d180da 0xe845ac8ba6a1a7))))))) (q (q (q (q (q (q (w 0x2c07e80a68743 0x6ec69450d58316 0xeb286bca8501e6 0x386a86cc0270872) (w 0x25161c485f3128a 0x38400f8041001d 0x1b1c33d82eca1b7 0x30562208c14a1bb)) (q (w 0x93e1828227049d 0x24c286fc4c50269 0x512870c4b5096e 0x9244b950e391a2) (w 0x376c43c861d165e 0xe5230ec6870a96 0x19bc37e4973802a 0x2f8a37ec4ed09ce))) (q (q (w 0x3652597c3e308ba 0xf6453d4be3831e 0x131e26389249b2b 0x2824492c25d05e9) (w 0xc145a750e583da 0x439c0748874a1cf 0x38443a50e781ca 0x1a0c184830d169e)) (q (w 0x439e15a858d21ce 0x169c11980f705a9 0x16340f682230376 0xbc207bd0e7056a) (w 0x43a607b82b501c2 0x6ec2d3823305a9 0x22c42768858a1d7 0x88a876c7ed1b8e)))) (q (q (q (w 0x172c87490eb14e2 0xad42c690e701ee 0x88c2648a8081ef 0x1a9c2fe842105aa) (w 0x6fc64a85a707c6 0x23044274a818012 0xbd419787eb013a 0x439e08882b503e2)) (q (w 0x6fc64a86a7118d 0x439487390e9801e 0xad42c690ed0222 0x7c487450e781ee) (w 0x439c1da85cd03da 0x439e07b82b50b1a 0x1a9c1d490eb0c05 0x325454085a90b4e))) (q (q (w 0x28240f8800f037e 0xad42c685cb0b92 0x36541d64a0981ee 0x24d42d381bf172e) (w 0x1a0c264841f0c06 0x3dc15a858d12be 0x3a49aca090c46 0x16a401586a71b2a)) (q (w 0xad42c681bb21d6 0x28042e64a8181ee 0x3c15a858d03e2 0x14942bd50e981ee) (w 0x193c32886830846 0x144c30183090c4a 0x1a9c1d482d521ce 0x6fc64a85a90b4e))))) (q (q (q (q (w 0x88c49a90e91bde 0x282430382b50b1a 0x32541f145259502 0x43942e6804f001e) (w 0x163429281ed0c62 0x149650480f7056a 0x12fc7b1906f0845 0x13c17a830d0d06)) (q (w 0x88c15a85c707c6 0x14942c68bbd18ba 0x6fc007430d8c4a 0x3a49ac1f10c9f) (w 0x7c449a8a099346 0x3dc18685cd126b 0x2822186c5250b1a 0x172a504c00f037e))) (q (q (w 0x149407b858d126a 0x43ac26885a8926b 0x1ae447d86830376 0x13c87282f51406) (w 0x163450481f10b9a 0x24d429280f7056a 0x365464a800e8a4b 0x163449a8525061a)) (q (w 0x3dc504430d81ee 0xf8453d45258b1a 0x108c3128602926b 0x3c5cb83a90b4e) (w 0x193c2d446258b1a 0x2a04111896f0c4a 0xad42e685c903da 0xc3449a852501ee)))) (q (q (q (w 0x9f430146258b1a 0x108c4b7822303da 0x6fc2d485a70752 0x3dc15a8a81001e) (w 0xf6c2c689350a4a 0x1fca07bc30d0c4a 0x3572186c0f70ba6 0x320c43b43a98932)) (q (w 0x3dc2e282b5217a 0x189685e800e8a4b 0xad4500813705e1 0x31ac25a84ea8c9f) (w 0x11b43ac87610e7e 0x2e3400d908d08e6 0x280e13889711cfe 0xbc44f180e11335))) (q (q (w 0x280c415864f05da 0x211c1da82b50fa2 0x37bc48b82f094f7 0x16443fe883914f6) (w 0x17142eb85d5056a 0x21da53dc52501ee 0x2a0615a8def15de 0x1ffc3e98e7f1075)) (q (w 0x3fdc53d4aef813a 0x25c441d4a7b8a4a 0x215a4b8c7ff0fa6 0x29ec4268bbd813a) (w 0x149607b85d30a4a 0x193c46f8a6505d9 0x280c3f3464f856a 0x17542c887c70fbe)))))) (q (q (q (q (q (w 0x149426583b50bae 0x3dc2e2830d1502 0x77401c81409407 0x17c43908647048a) (w 0x6c84685ab0eb2 0x275473f8b8d033a 0x25c4138806f0702 0x280c3ff87d31076)) (q (w 0x16342d7859105b2 0x132c1da85d70baa 0x3dc2e28a810a4a 0x2a0432787e5061a) (w 0x77629280f70b8a 0x1ba483183a509b1 0x2bf4863800f0262 0x14940ee83e1097a))) (q (q (w 0x7b449241dd856a 0x77415a82231e4e 0x17165388f268a4b 0x2d3c4cd83211326) (w 0x88a327c1dd056a 0x266c18486e98b8a 0x3ec0ee82b511be 0x279a492c58d1366)) (q (w 0xad437449718d26 0x67446346e983ba 0x1f9c03782710412 0x1f7c3f287f30f8e) (w 0x175c2e985d5056a 0x231e374822101ee 0x231a4d9c1bb1aa1 0x18e447d82f50256)))) (q (q (q (w 0x174c15a81f10ba2 0x88420e81dd01ee 0x16341d289b30dd2 0x37bc46346e98c9e) (w 0x249432786e9001e 0x1ba62c683a51366 0x1ba2463cfff027d 0x23ec86946e9821a)) (q (w 0x278c4c989869407 0x1ae47c08422930f 0x181c46088370c5a 0x419c8694a65865e) (w 0x16044304a7b8846 0x2c4c369847902ea 0x2024436884519ea 0x118c31684591182))) (q (q (w 0x9744c38a6514f6 0x174c2eb82b5065e 0x7c42e886070dd2 0x3dc2ea81dd0b1a) (w 0x175c7e887de8dd3 0xbd408880f70baa 0x1f1c15a81f10dd2 0x29960958a628dd3)) (q (w 0x4192374c2b50dd2 0x2494374800f021e 0x3e6c53889868dd3 0x16340f885d1056a) (w 0x29cc4c3492583ba 0xc9c2e2487590ea 0x3c56583211326 0x193c492887501c2))))) (q (q (q (q (w 0x298a190c1dd056a 0x373434b45c58266 0x1a0c28b89bf0a56 0x193e26289f32036) (w 0x174417a825d1329 0x27540ce81c705aa 0xad432787d315de 0x1faa12ec271013a)) (q (w 0x97604e825d0262 0x97409390d714d9 0x3dc2eb85d50b1a 0xc3419086e903ba) (w 0x37bc532800e84bb 0x4cc577464f856a 0xb4c537819d001e 0xc3413885d5056a))) (q (q (w 0x97432780f70bae 0x174450182f490eb 0x3c02a81c707be 0x6fc0dd82090406) (w 0x174c15a858d033a 0x14921efc1dd01ee 0xf7c16a8325065a 0x9c415a825d10ea)) (q (w 0x17543f3425d861a 0x29b212ec25d01ee 0xf7e15a899b139e 0x2704360855b0dad) (w 0x1a4c17a85c303e2 0x175c15a852511f6 0x149619080f70ba6 0x3dc2eb825d0fbd)))) (q (q (q (w 0x97437487e884bb 0x191c34e836884bb 0x174417a8607065e 0x9c415a8c8503e2) (w 0x193e079864e8b87 0x1a0c4d984ad0dbd 0x149431686b90846 0xcbc46088091b72)) (q (w 0x7c42e882f50c0e 0x1ff404e87ff190a 0x77415a858d0b86 0x3dc2eb830d0dd2) (w 0x4cc64241dd84ba 0xc3604e90070fa6 0xc3441c8eb90fa1 0x193c0ee81110fbe))) (q (q (w 0x3dc2eb85d504ba 0xc843f240f78dd2 0x3fdc3f440f781ee 0x97653f8aa083bb) (w 0x87c2bc8c2102e1 0x321c69781c1087a 0x144c28a8f630b56 0x108c07b812b0266)) (q (w 0x16342e685d50f5e 0x2d4029430d83e2 0x26621e84990132 0x12f427c86bd05e5) (w 0x17342ea80990a2a 0x34bc0f885d10c5e 0x1ebc07b858d0b56 0x2d61a883748133)))))))) (q (q (q (q (q (q (q (w 0xc8634186b905e9 0x14c0b180c702e1 0x142421e809b00ee 0x34bc0e0821f0132) (w 0x3dc7b185ab190e 0x17342ea87af0846 0x3c18681f10b1a 0x1ffc83a882c8133)) (q (w 0x13e440880c790ae 0xbcc485832f0d7a 0x174404e81f11a3e 0x3c0f887af0b1a) (w 0xc3404c87e901ee 0x23ec6bd4099801e 0x2643008223061b 0x7c42c685d10c5e))) (q (q (w 0x88a04cc00f0846 0x1cec6cd81b11e82 0x15e421e45258bae 0x18046b780a902e2) (w 0x242c15d88fb02c6 0x3d8c2928a0105e6 0x13c07b858d0a26 0x7c421183e107b2)) (q (w 0xf8428a800f0132 0x15e6007809907b2 0x89430089b92191 0x108c07b8d2f0382) (w 0x264025804507b2 0x15e42848f63001e 0x180447d87568b87 0x16347b185c30b56)))) (q (q (q (w 0x3c04c804f0846 0x10040c585808b87 0x1af435a86010b4a 0x143c02782f311f6) (w 0x7c42e583e107b2 0x3c8c06346018b1a 0x108a327d071018f 0x2642bc85c30c02)) (q (w 0x15d43604601801e 0x143a35cce630d8e 0xcbc1a880f70c9e 0x143c30085c10d72) (w 0xf641f081f10b86 0x3c04c8579009e 0x238c0d88dae8b87 0x13c2bc85c30bae))) (q (q (w 0x203a04cc00f0132 0x3dc179832f018e 0x31e02783e103e2 0x3a0cdc19b060d) (w 0x13c0f88d1f018e 0x1a0426940c7801e 0x2640638f6310ee 0x31e7b185248133)) (q (w 0xaec2d381b112fd 0x16342928321086e 0x31c2648df50bae 0x7c41f0804f0132) (w 0x24aa04cc00f0846 0x8fc320844d0a36 0x10bc1b486af0d5a 0x31e18e8687183a))))) (q (q (q (q (w 0x42ba190c2bb11e1 0x124c20944c9873e 0x2682292c39b0927 0x24722bcc037006a) (w 0x10bc49445c38cda 0x146c343869f03b6 0x76e4608879089a 0xb5c0df8c4705a1)) (q (w 0x2a2468d88a08c03 0x1abe2518fde8c9f 0x1f8235cc18f1941 0x40643f646dfa032) (w 0x14c46f446e98fc2 0xb9239dcde70ae6 0x28123fec2e311a6 0x38fc59848098a5e))) (q (q (w 0x152c40484e1055a 0x13861de887915ee 0x1aa443784b51011 0x13861de84e10676) (w 0x11142fc838d07e9 0x259a404c76b08a6 0x235c40484450b26 0x13b427384b5096e)) (q (w 0x1cbc6ef87a11162 0x22c22c9c7330e6a 0x3e52404c8790492 0x13c277480f8d9a) (w 0x2046087901489df 0x2a7243ac5071171 0x130c82f48b98ba6 0x238e2808f3291a7)))) (q (q (q (w 0x241a492c4bd2095 0xd3c4c349078a12 0x29e00580a6869f 0x25c2494c12b1acd) (w 0xedc83b49718cee 0xae0158f7292ff 0x3a324c3c10d1801 0x411c1f349a180de)) (q (w 0x17b60fc85ec87cf 0x3540668251016d 0x26ce24e909284a3 0x3fd24dcc39d1421) (w 0x270633085cb049a 0x280636486911f1d 0x19dc4af824d0b95 0x28463668cc29407))) (q (q (w 0x108a531cf470ce9 0x238c8358dcb073a 0x29c62ff843c91c7 0x4c481e4a7b8152) (w 0x278c1764a81801a 0x2a8680f882a953b 0x16a2577cb5f0405 0xb8a598c5d50746)) (q (w 0x331217dc2fb05f2 0x3e466f4b4f8ab6 0x6d420089c096bf 0x31842c685c9037e) (w 0x13a20dac5d3160e 0x100608d8c8b1c72 0x2292144c4a30511 0x111c78649c18a36)))))) (q (q (q (q (q (w 0x111422188b09803 0x23e41c782228887 0xe3e17782bb1df6 0x16fa039c17b00e5) (w 0xfea222c2410492 0x257a47cc3fd211a 0x22484b4c478c5e 0x24961d58924990f)) (q (w 0x31da650c1d1110d 0x2cbc4f34cc3897e 0x27a46ac82a099bf 0xd441be8379044e) (w 0x173c02582608543 0x28324f4c5d303de 0x15e2506ca9f0d02 0x1b2c5bb45798066))) (q (q (w 0x31446db8e9a96ef 0x34be6a48bee9a37 0x12fc4514d519b96 0x2d5c1da8bf89147) (w 0x40c079887697f3 0x141468a4d59856a 0x37040074d15825a 0x30be2828c2f1a2a)) (q (w 0x140c09484c514ed 0x2fc29c88d69a2b 0x242458186870632 0x309c0bd88f5066e) (w 0x309e1e98410817f 0x3576299853b1679 0x359e09f8fa30289 0x15142a085390835)))) (q (q (q (w 0x4040ab4d6f9d96 0x8d421d86049af7 0x36be2a388088877 0x36a24f7c3e513dd) (w 0x1cfc5664da98d92 0x379e48a8bfa959b 0x139a6f4cd8d09cd 0xe045144df587da)) (q (w 0x38fe1c282dc9c73 0xb8a5cac3b71729 0xe9c26d49a5934a 0x2ec614a8bb0874f) (w 0x15ca731c5390ed5 0x257c3634e8d88d6 0x14cc20d4e9b8c6e 0x26b605089ac9d97))) (q (q (w 0x3c361ed85591a9d 0x3f82773cee71b89 0x30c43634f2787aa 0x108a618c679095a) (w 0x188c50086c90f62 0x88c4af89468f63 0x13e42e386c6928f 0x3b1e07e8ec68b8f)) (q (w 0x16fa799cc150835 0x3427a0c23b047e 0xd2c1504f478146 0x16f2150c6cd0692) (w 0x12b433782e517d2 0xcd437143498ce6 0x1a3c19d90b497d3 0x3e0605d82769ee7))))) (q (q (q (q (w 0x2fe27c7c5430e4d 0x7da5fcc33703a2 0x1941ff4f958086 0x1dfe08b877e9f37) (w 0x192a5fac42117e9 0x46c7254b45968a 0x3a562308e949c97 0x2bba7d1cdc710f1)) (q (w 0x157450b4aef8392 0x283e50787e0942f 0x22a210cc55d0431 0x264c3f04fdf8aae) (w 0x7442e186ac9327 0x44c60945c3866e 0x234c82e84229fc3 0x401e4b38ed09feb))) (q (q (w 0x31762c685d318b9 0x4056193829106f5 0x88a80cc6910d85 0x10ac46b43098612) (w 0xe861d0840ea037 0x1e4a80fd0bb001d 0x4b485d503d8be6 0x5240a38a0ca08f)) (q (w 0x283615790a0828f 0x2fd2825c2b51a45 0x9540fb505d8abe 0x45c5ec88b2a0bf) (w 0x24fc6c9833b0226 0x14e469f506383a2 0x3684125506590f2 0xcf4121861703aa)))) (q (q (q (w 0x41be8718adca0cf 0x2382838cb030495 0x2446348855f1222 0x1dac3a98e4d0689) (w 0x13b425a83c30a72 0xb940ea8e2b09d2 0x15fa1a2c2a70236 0x10b460647538322)) (q (w 0x1bb637686c6981b 0x141467c83d51f5d 0xb9412089329f5f 0x235a499c2a71136) (w 0x53a83bd0671d3e 0x343a616cc87185a 0x41c1234d0f8abe 0xf4c20441078a1a))) (q (q (w 0x396e1558e5aa12f 0x102a850cddf10f1 0x16ca857c0510086 0xf545f745b38ab6) (w 0x5043ee4bef8bb2 0x431e2838c9ea16b 0x2164864c09d109d 0x31fe2ef8c7ea1af)) (q (w 0x4396021804105e5 0x108a873c21d0c09 0x423c5a650e9a11e 0x43ae280813113e6) (w 0x91a341c58f0d05 0x27442550ed8a0e 0x2d565aa87e0a1df 0x5ca878ce1f0fe5))))))) (q (q (q (q (q (q (w 0x3b3446b50f38656 0x43de5e687e0a1eb 0x186e2a4861b1161 0x1f8429b8bcd0fd1) (w 0x3a3a5e6d0f10fda 0x1d1c5dc4e8f8a72 0x131c21147479e52 0x2ee622c84a4898f)) (q (w 0x307287ccd9b128d 0x155c80c50fb8cda 0x43fe5ed8f30a1fb 0x3a21ac4351771) (w 0x16125dccc9f16be 0xc7449351018932 0x43ee87d82c8924f 0x20a2150c1910541))) (q (q (w 0x1e36418882b0f1a 0x407a881c3571465 0x359c6b7501f96b2 0x3c0f8890aa20b) (w 0x2e643f05107a03e 0x31540938c4a9733 0x24ea625c15102ae 0x188c526493b8be6)) (q (w 0x44264ca8172949b 0x35d2873d0e70cc1 0xedc2c9507ba0f6 0x22ba886c99d2217) (w 0x14ec46b48af96b2 0x249e4938e1aa21f 0x386e15c80fb05a9 0x3b1e0a78ec71f61)))) (q (q (q (w 0x108a7b6c5411ed9 0x278420843a7874e 0x3a0a4f0c40f0b9e 0xb9a7d8c337066a) (w 0x32ba506c2e3141a 0xf341fc4caf8c5a 0xfe60c5857e879b 0x263a888c4bf09a9)) (q (w 0x29d281cc5f32072 0x46c3f54a75948a 0x10402689e0a227 0x44060c7910093c3) (w 0x63c8808a1b1975 0x445630787269977 0x312757cb531d5d 0x16bc0e38ed70472))) (q (q (w 0xafe15f84c6a22f 0x131e69f8add1135 0x5d40a2806b161d 0x2ea60e38ba8a233) (w 0x16027b4c73f1ed1 0x35fc559511b8932 0x36c26bfd1010afe 0x4406323864d0852)) (q (w 0xb2288ec3811fe1 0x35246135079a0f2 0x7448394c278846 0x2fa61988be8a0e7) (w 0x134a88fc3290fc1 0x17d47de51219ec6 0x291c3f051238be6 0x4496129801c948f))))) (q (q (q (q (w 0x256433185fd0bd5 0x91a2f5c45507b6 0xa7467e49598202 0x13f44794cfd831a) (w 0xca444087e0a24f 0x414c3f04329862a 0x2d765ae8ef0a0a7 0x135a565cacb0fc1)) (q (w 0x1940a044d78cf2 0x44a62a68e149de3 0x376e6ed88b11db2 0xb2a1e7c3cf1a09) (w 0x165e338866f0b2e 0x76069801d012d 0x26a40658045207d 0x15424d4ce950142))) (q (q (w 0x1a2c72d45518a36 0x26ce2ec89b29a0b 0x433a895c10d0fc1 0x151474650cf9b32) (w 0x3fe07f87e09d1b 0x33ce210855f19e5 0x353215cc2b90fc1 0x35361b5836f047a)) (q (w 0x3a8a086c10d2211 0x3a8e29784ed1b2e 0x44263088b390c95 0x152c26f82ab0d49) (w 0x1ccc55889670e12 0xfc48848eb50e5e 0x114c02d86871d46 0x1a961de8fcc89bf)))) (q (q (q (w 0x1c26215847307fd 0x438453180db09d5 0xfc41f98967088a 0x44247688ed91fe6) (w 0x1a1c3088b390722 0x2ac6033805d08a6 0x1cd43c987731cb5 0x11cc3048f4b0e8a)) (q (w 0x235c4b3842b1db2 0x2ac43938e871da2 0x19c02e84530d0e 0x3d2c2f987708f27) (w 0x1d4406d833f0cea 0x1cbc10d86e51de6 0x202427483f10e66 0x152c273887913be))) (q (q (w 0x1743438793096a 0x4b45d340db80ce 0x3940708a76867f 0xcb619687e081cb) (w 0x1f820dcc1b90fc1 0xb3c3f041ad835a 0xb4e16987e0859f 0x1f823a8c8730fc1)) (q (w 0xc9c3f042d185a2 0xb5616a87e0864f 0x1f8216bc2d70fc1 0x3cc3f041098212) (w 0x3ee07d87e081e7 0x1f82081c1030fc1 0x6cc3f0410f821e 0xad615a87e08367)))))) (q (q (q (q (q (w 0x1f8215bc2b70fc1 0x6ec3f04325864a 0x6fe0df87e08377 0x7120e0c2c30381) (w 0x23fc3f041c58586 0x21ce4be87e08f27 0x3aa47fc9950fc1 0x28f43f040eb8586)) (q (w 0xc3e18787e092fb 0x1f824cac99b0fc1 0x2a143f0499b94da 0x28f653987e093bf) (w 0x1f82536ca6f0fc1 0x294c3f04a5194a2 0x29be55c87e094a7 0x1f8209cc1390fc1))) (q (q (w 0x2cac3f04a73975a 0x2a1657e87e094ef 0x1f82558cbff0fc1 0x2cb43f04ab9959e) (w 0x2bf664287e0959f 0x1f82548ca910fc1 0x320c3f04b2b992e 0x2eb664d87e0965b)) (q (w 0x1f825ffcd650fc1 0x348c3f04c839abe 0x1e9e3d387e0990b 0x1f82161c2c31965) (w 0x34a43f0489f913e 0x239647287e0992f 0x1f8264dcdb70fc1 0x31043f04cb39b82)))) (q (q (q (w 0x348e71487e09883 0x1f82694cdef0fc1 0x33ec3f049f593ea 0x82e10587e099f7) (w 0x1f8237ac6f50fc1 0x220c3f04a2f945e 0x1fde3fb87e09107 0x1f82545ca8b0fc1)) (q (w 0xacc3f047438e86 0x200e40187e08567 0x1f8234cc6990fc1 0x23743f04ae395c6) (w 0x325664a87e091bb 0x1f826afcf910fc1 0x261c3f04b7d96fa 0x359681087e0930f))) (q (q (w 0x1f82408c8110fc1 0x1fec3f04db7a0aa 0x2fce5f987e08ff7 0x1f8246fc8df0fc1) (w 0xf7c3f0434f869e 0x282650487e087bf 0x1f82300c6010fc1 0x228c3f040f781ee)) (q (w 0x6d60da87e09147 0x1f825f3cbe70fc1 0x412c3f04d599ab2 0x30be61787e09b83) (w 0x1f826f7d0150fc1 0x51c3f04e1b9c36 0x41e08387e0828f 0x1f8262ecc5d0fc1))))) (q (q (q (q (w 0x2c043f049db93b6 0x43608687e09603 0x1f8600a80131331 0x2cc24ccc50319e5) (w 0x1a8c87a4b318b1a 0x1a1c2f98e190a66 0x11344524e298a76 0x3a8e34386ad10f2)) (q (w 0x3b462218c0107f9 0xb327c8cadd0281 0x18f42f648139026 0x58c6d98bf48bdb) (w 0xb947b88e989f9b 0xcec5ec4e99854e 0x199c21885ac97b3 0xcec74c50158bf6))) (q (q (w 0x385274cc19f127e 0x1a1c2f98e190a36 0xbe459c88d6a043 0x3a1c70c86470a36) (w 0x1a1c76c88b11182 0x41564e88422a097 0x2f52870c80316f9 0xc9416a4bd58a02)) (q (w 0x372c5fa512d856e 0x156c2c18c891a92 0x13ec25e91208b07 0x282433e8cb49913) (w 0x10242098045150a 0x142455e440997e6 0x2af618c87348827 0x33ae1ea8ceb1f5d)))) (q (q (q (w 0x17748048a410d8d 0x19e427b8ca50c5a 0x29061ea84f10cfa 0x36fe7618dbf0dc9) (w 0x39de2f98e770355 0x22127d7c5570d71 0x37aa442c4bd09fa 0x17cc8255009993e)) (q (w 0x2f0c64f800ea243 0x43aa897c501097a 0x3192875d12f224e 0x12f443a4bf797ee) (w 0x449e304889690eb 0x4d48478b4d09e9 0x29627fac5011fea 0x4b41eb8501113a))) (q (q (w 0x21d471380f5001e 0x296407c8ff494b3 0x135443a90eb097a 0x13b243ac4bd0a02) (w 0x381252ccd351daa 0x2962702c1d11c96 0x3b5608d8ccd0d52 0x2bfa6edcd771bb5)) (q (w 0x43ae1708ff58ce2 0x1b1a897c10305ad 0x23021b9c6bf06e6 0x157c35f51319a7e) (w 0xf247fa51338d22 0x3fd60e88ba305c2 0x3a89ac6351709 0x4bc1ef5137926a))))))))) (q (q (q (q (q (q (q (q (w 0xb9460888cca273 0x43aa466c6730966 0x15d427c50eb83a2 0x128c00e457589ea) (w 0x22a62ad88a8803b 0xe742fd85df0b49 0x1414096814ea277 0x287c48b513d80fe)) (q (w 0x450601280aaa27f 0x30748a1c42f0bf1 0x451e5c788d6a28b 0xdd28a4c0590411) (w 0x942142c2850326 0xc1c210841f094a 0x2c00480fd013e 0x67463a44a5830e))) (q (q (w 0x914124893e98eb 0x4536134864b2297 0x55a8a7c2b713cd 0xabc091515181fe) (w 0x43ac48e82e70076 0x1cbc5da86ff03a2 0x6848a14123866e 0x108a8a1c2c71d9a)) (q (w 0x8d401751538d22 0x3ea20dec1bd0b56 0x2cdc3cd4235873e 0xb34164819f0ce2) (w 0x20466784229f53 0x12fc161800f2276 0x134c4d78b5f0cfa 0x3f0a667c5df073e)))) (q (q (q (w 0x108c161800f0912 0xb0e2ef839f0982 0x3f0e2118489212d 0x19f47e18c95001d) (w 0x44ac1238cb52222 0xe7c6678bf30bbe 0x345c889881c97e7 0x1f1c0bc87b4996b)) (q (w 0x1f1a667c4a1046a 0x8d42508ccf1e7a 0xa40e0912a999f 0x22cc4da4f3d98a2) (w 0x3a1c60e831506fe 0x26d679d819d0d0e 0x15cc2a388b31039 0x19542e789b502ea))) (q (q (w 0x1fd42f886570ca2 0x3d1458387af033a 0x177c1cf8a8b1e76 0x2fcc202846909fa) (w 0x1f0a202cccf03f2 0x35dc2b981791d1e 0x194616387eb0a8e 0x1f4c3ec8e8f1aed)) (q (w 0x13f411a82c70ca2 0x2fcc20284a108d2 0x101666786dd033a 0x22da328c39f1fe1) (w 0xc543f286cb069a 0x147c2ef8651059a 0x333c36e819d073e 0x85a202c4050fea))))) (q (q (q (q (w 0x177c20285ad0cae 0x2fcc1cf8ccf080e 0x10165f985070fda 0x101e5f985070fd9) (w 0xbd232ac53f1791 0x195e20680430082 0x16b23d7c04f2001 0x9f245bc5fd0376)) (q (w 0x7be111800f03de 0x22d460085b71255 0x14e42988dc312c6 0x46c2a38e2d067a) (w 0x2d1a545c63d136b 0xb7c10282030176 0x3cec52c8d83033a 0x18f450287d91256))) (q (q (w 0x151c5c882350bbe 0x14c46d788791aee 0x2a2c3e48ccb0a72 0x296611a84070a8e) (w 0x3ed462888b32255 0x32dc495819d087e 0x177c31e83eb0b22 0x2814545cbf309fa)) (q (w 0x2e444588879067a 0x35e43548ff4960f 0x3ed2667cba30792 0x32dc2c68f3d1946) (w 0x177c1f5859110aa 0x2fcc27e85fd0bf6 0x2f742b68765199e 0x14e42988b070a92)))) (q (q (q (w 0xfac52c87d30ffe 0x101c5f984fd046a 0x3b3483b4a598bf6 0x14c429c8687054e) (w 0x1e4e8958792960f 0x2f742b690e3098d 0x186c54544c78a92 0x2c1c26390c51162)) (q (w 0x14c474383150f26 0x13f411a87d30a72 0x17ec2f8840717e6 0x26d43e344c794b2) (w 0x101c263863d046a 0x131c74885ac898f 0x16f230dc5df073e 0x1e4e0e88205156a))) (q (q (w 0x379252cc11b1c09 0x131c2d2861b2256 0x1fc2263c5df073e 0x10142ef839f0f26) (w 0x14e4200461b8fbe 0x322c1728f6d0b6a 0x100633786710236 0x14e42988d9f11ad)) (q (w 0x7444388aef0d3e 0x17c420087c90fb2 0x19bc2c38d5b0b4a 0xfac30d86710cd2) (w 0x8d420385df073e 0x1f3479f872a8803 0x199430f86cb0f4a 0x15410382631b42)))))) (q (q (q (q (q (w 0xed41e18607081a 0x1f640e88aff0b76 0x186e31e87c90fba 0x19cc645856d1d51) (w 0x1e4e08d8dc305ca 0x1e4c3ef81d10fe1 0x16b42c385f10c36 0xe7c200819d1246)) (q (w 0x101c20285df046a 0x3ed468d4401898e 0x1fd465290131e8a 0x163479d89b90992) (w 0x1fac26385df0802 0x1b72200cbf309fa 0x1faa30dc19d19ee 0x1f1a3e4cbf309fa))) (q (q (w 0xa641084a8ba226 0x50464c87e500aa 0x2a2c3e38793038e 0x10043e484050bbe) (w 0x8d45f984fd080e 0x19541a24793873e 0x16343f8861b0fca 0x8d43c987c70dba)) (q (w 0xe7c28f84c7080e 0x1fd230dc7c90802 0xb0a263c61b098e 0x3a4436e42c3897e) (w 0x131c20085df1246 0x131e35a8c668803 0x1f8a30dc5392189 0x18a45e044018802)))) (q (q (q (w 0x131c33346559856 0x16b433f82251bee 0x147c26485fd0b4a 0x10142ef839f043a) (w 0x1ebc32b44c78802 0x984025840c8993 0x18ac14181df0102 0xaec49182230382)) (q (w 0x177c1cf84c90cfe 0x100426388fb080a 0x23ec1c781c08a3f 0x147c8148401098e) (w 0xe3e11a8bf309fa 0x248a1f4c65507d1 0x147c814838f1df6 0x2fcc27e85df046a))) (q (q (w 0xe3e20084c711f6 0x7c49183e90819 0xe7c1c780090052 0x10145f984fd0bbe) (w 0xe3e20084c711f6 0x131c1c7858d21f1 0x2fcc26784010bbe 0xfa67c382ca871f)) (q (w 0x177c49180291bd5 0x194448c882c898f 0x20420683b507d2 0x17f40e084c703ca) (w 0x16940ce80290fea 0x10142ef839f1246 0x13f41c78401080e 0xcbc7d143e997e6))))) (q (q (q (q (w 0x177c07c800f0992 0xa433f8401080a 0x13f41c784070fea 0xa61f4839f17e6) (w 0xcbc4f18fa3106d 0x131c2648dea898f 0x16b42fe810b1fe2 0xe3c1f4867f0052)) (q (w 0x2fcc27e85df073e 0xa62008407080a 0x106c7478f5f0e69 0x1ffc76685310a72) (w 0x388c3fa893d10aa 0x10341da8c2b08be 0x10fc65180090042 0xb0c0db85f10bfa))) (q (q (w 0x44ec33c84ad1f6a 0x379462889230b4a 0x13f42ef839f0052 0x1004203840517e6) (w 0x1ec055819a8053 0x3ed400783d3081a 0x316489d8c950982 0x141c11a8de518a2)) (q (w 0xe7c2ef88b7080a 0x1004014863d179a 0xa6014912b17e6 0x259c2b985391c39) (w 0x2ae2a38a4a80f7 0x1bda0cdc34f05e5 0x3ec00742c396b2 0x139a1c7cd69113e)))) (q (q (q (w 0x151430583c313ae 0x10062a388b487d3 0x4222202cc710351 0x3b841b54407893a) (w 0x13063648cb0881b 0x6e619681b905a9 0x14e42988b93228d 0x1a1c18e817b05b6)) (q (w 0x13268a586ac898f 0x2b52267c03d1bf5 0x51228fc31d223a 0x4240b9465188ca) (w 0x174c3d84655813e 0x1e4e23c86448caf 0x30f23d8c46d0c89 0x12cc75d47c98a06))) (q (q (w 0x44246e88eea8fff 0x1134758489f8c12 0x3baa45acbb31846 0x3f5a45bcb390476) (w 0x6ec2d988fb16b2 0x185c4604923837e 0x131409884f893af 0x24fc01c889a9517)) (q (w 0x1e9430f8c0a956b 0x38644734b078ec6 0x17cc3438f3f07de 0x302e85b876e97e7) (w 0x11061ff84411871 0x88a615c60708cd 0x36fc3994c398166 0x31461de8f5c987b))))))) (q (q (q (q (q (q (w 0x1e9e7d082b50f4d 0x1d1a264c33d0991 0x5c23a3cb530dca 0x5ec4b04c5982c6) (w 0x319e41a87db10be 0x31c615a880305d9 0x152c2a6876b03b1 0x766304890f1db2)) (q (w 0x3b6475883391bbd 0x243e3048cd91496 0x2cf63b78b3d2161 0x110c30a854d0895) (w 0x325618e90788897 0x1f7a658c5011d7d 0x2b5c6f847438e86 0xaa4155819f1f52))) (q (q (w 0x333e16482cd0ce2 0x1b6268dc337018d 0x1ff208bc113022e 0x45c4cf8141006a) (w 0x45e69087170e42 0x1cca390c33d1f31 0x20342e647fd9d9a 0x140c1fc480d8b96)) (q (w 0x34861ea8fd887f3 0xd626adc2a7022d 0x2ce45dd4d838c5e 0x1dac20d840d157a) (w 0x1a1c0be85390a62 0xc3c88f8b2a881b 0x4b44a14b2b9f42 0x85e10b87de9777)))) (q (q (q (w 0x140c0ab911f12f9 0x1fac08187ed032e 0x65c659800e9b7f 0x447c16b4deb8a06) (w 0x36fc6f587ec9be3 0xd3c1614dbf8fd6 0x37ae33f82d0869f 0xdfa36ec6dd0fbd)) (q (w 0x1fc2143c6cf050e 0x3fc62a4e059c86 0x1fb40cb85031d53 0x2c726dfc7eb1b7e) (w 0x2c72595cea91656 0x6245958ea989fe 0x1fa2595cdbf0fd6 0x3fc6f84dbf91ce))) (q (q (w 0x3cf667c800e9d77 0x3cc7afc2b905a5 0xde415b88f09f0f 0x3aec441c88306fe) (w 0x1a041674ebb8312 0xc4e15b83129f33 0x13627d4c67b05a1 0x8d43f344d99c72)) (q (w 0x21f456d91409c73 0x158c6d9837502d6 0x43ca2b1d04f0d6e 0x158c363834d045e) (w 0x3ea459584dd0312 0xae415b82d713ea 0x94c5ad456385a2 0x158c16882b70446))))) (q (q (q (q (w 0x1adc1128b5a8d6f 0x1ad4579422585ae 0x158c112835311e2 0x89616b82d1056e) (w 0x2caa2b1cebb0da2 0xb4235bc5091e46 0x137462a81510272 0x1adc2b181971656)) (q (w 0x13747d141398ac6 0x2eac1ba832f0fda 0x143c6af87f5056e 0x2cac09c822509ba) (w 0x8945238f22844b 0x23aa112c1891656 0x1fa46af850b0d02 0x89611287ed0a6e))) (q (q (w 0x8940cb86cf1105 0x4e688f82d70272 0x8962a684431589 0xace36682b3145d) (w 0x1f7a09cc0ff0271 0xad4532407d80fa 0x158e24b8e0e8a1f 0x1ade41082351031)) (q (w 0x3a209c1010825 0x1f7a43ece131776 0x24643ef42138426 0x423427189309107) (w 0x45343ac899f08da 0x6846aa86d9210a 0x12dc153811f033e 0x2204459831b096a)))) (q (q (q (w 0x1a1c8128bde89c7 0x1dc43d581fb0cea 0x355439787351b76 0x7ee0d0819f054e) (w 0x1992475c3f1040d 0x188c8548a8f08aa 0x23c62e986cb1e8a 0x158480686772155)) (q (w 0xed40e38e569233 0x24c608d85c90b96 0xb9c4fac3b51751 0x24c45e0832f1cda) (w 0x2742517c6230236 0xb52360c6c111aa 0x23b421148d5950a 0x291e149823691db))) (q (q (w 0x42b4532c44d1769 0x2cae33686e115e7 0x23fa58ac5f51629 0x2d6e15a82ed03be) (w 0x2ea6299853b1d45 0x32a5d5c7f5013a 0x95c007809f0106 0x2874176812b024e)) (q (w 0x23fc47d89df16b6 0xad416882b5065a 0x5f46a380ff0f6a 0x12647a34a1d82ea) (w 0x5c429586c69777 0x126431b842312f2 0x2a540668295091a 0x2f7e02480430142)))))) (q (q (q (q (q (w 0x130425189410845 0x44442bb8bf49283 0x25e424684a30846 0x388a1d4c3a901a6) (w 0x25e410e82530a56 0x1264086816d060e 0x326895800d0192 0x94c23391531c45)) (q (w 0x28c4bc86b9053e 0xea406480cd0142 0x2840b940c9a256 0x2d7a1d4c32d04a7) (w 0xbac5ad452b8a0e 0x21c897814d0396 0x5d415a81030366 0x1bdc07988028207))) (q (q (w 0x1fec081800f024e 0x14240ee41038f8e 0x7d40288a0b1ac6 0x1fa2028ca3d19f6) (w 0x142445f8a43095e 0x15484d41cb8fda 0x72c62081570f6a 0x1d4447d82ed038e)) (q (w 0x4ac09387eb001e 0x14407f8111025e 0x1f7c15a87ed0fe2 0x5d450e87c70206) (w 0x1f9c02a8a6880a3 0x1fcc13889d5040e 0x108a081c6c50d92 0x40c2ab855d1776)))) (q (q (q (w 0x31f41ab825704b2 0x40e3ef81c703ea 0x1fac04e810d0fd1 0x2841ab81750ab6) (w 0x5ca0e5cffd11f6 0x23ec19680a115fa 0x3ff40ba810305ea 0x332081c051056a)) (q (w 0x36e42bb80450096 0x14a404e87eb198a 0x36cc0b186b917ea 0x28408681710fd2) (w 0x23ec1aa8357065a 0xa7c069404b801a 0x36e436185771282 0x257c3f5855b1baa))) (q (q (w 0x23fc3f48bdf013a 0x10c02481eb0192 0x40c02582f50f5e 0x5d41af82b51ffa) (w 0x1d44571404980a2 0xbc44ef880303ca 0x1fb415a80490dee 0x3c8a024c05102f6)) (q (w 0x15f423384ef2112 0x157424680b30c66 0x5bc674842311fe 0x40a407380e91a6e) (w 0x12e3f589e5001e 0x13c02080c91e45 0x12e3f5804b008e 0x44ac55881df18e1))))) (q (q (q (q (w 0x1fac025809d0fd2 0x4492025c35f056a 0x33cc363857704be 0x23fc1928fcd0d22) (w 0x32c435c816d060e 0x27c084855b0caa 0x3c08483a911f6 0x3ff402581310266)) (q (w 0x4ec0bd80490fda 0x40da024c17500a2 0x14679f804b9f3a 0x17444bc8d530bdd) (w 0x25c43038e230b9e 0x1fa489583a9206e 0x1fbc3f587f3013a 0x12407b81751ffa))) (q (q (w 0x1f1c027804d0fbe 0x23fc55c40b3826e 0x3fc074d1030193 0x3dc0ba82b50166) (w 0x87c79740b38092 0x2aa40b58fa91842 0x3fc881869911fe 0x29c2081c0f7056a)) (q (w 0x25e44f880a9092e 0xd5435f832d1842 0x1744527867711f6 0x40c09b804d009e) (w 0x2cc3118a010d92 0x29ba059c04902ea 0x60c2ed887717fe 0x15fa081c1e7056a)))) (q (q (q (w 0x416428986bd0d6a 0x6b443b831f14a2 0x2ac40848afd01fe 0x40c40188fb11fe) (w 0xad40598b7d2206 0x2ce02480f702ea 0x23fc8418aa905ad 0x438407b82b52206)) (q (w 0x335421140e181c2 0x5d407080b28207 0xad407440b38092 0x3c08490e101ee) (w 0x5d405981310266 0x351c3f640b38092 0x322059c0b301c3 0x2cc07f910321c2))) (q (q (w 0x12407b8175056a 0x19540ae800e8167 0x5bc0b980a10446 0x7c40f68afd11fe) (w 0x251446487e68193 0x44ac3f4809d0fd6 0x23fc050817315fa 0x32417a835711f6)) (q (w 0x1fbc7fe82b50fe6 0x12407b81750166 0x37342f584228193 0x2efc44a8dcf052a) (w 0x2804311855b0b66 0x2e8447f40e98d92 0x2f8c2c089870396 0x3a43f5809d0fd2)))))))) (q (q (q (q (q (q (q (w 0x3ff406486c90946 0x2cc3fb80f7056a 0x3843e381750092 0x3a607f83de8193) (w 0x2ce1af80b30192 0x544284850303b9 0x772064c0ff02ea 0x3240978917028e)) (q (w 0x53409781dc8193 0x5d406481570a12 0x2e5c64140c981fe 0x13a43f484ad1b82) (w 0x1fb43f58dc7013a 0x444097812b024e 0x3a2064c0c90166 0x239a064c0c906be))) (q (q (w 0x230417b844d0c2e 0x28f4197835b10f2 0x171409987f10dee 0x3a63fa835f056a) (w 0x2cc19785691755 0xa245f987f2821b 0x19520b5c7ef04ae 0x29b404f816b11fe)) (q (w 0xbb4098800f0212 0x1fac074810d0dee 0x3ff40ba82b5013a 0x2cc3fa80c90f8e) (w 0x76400e87f281d3 0x95c12687f11522 0xbb45198b5b009a 0x2ac43fa8ffd02ea)))) (q (q (q (w 0x44ac4cd82b505a2 0x1b7c3f580b306be 0x3243e380e90fd2 0x4362a59128803b) (w 0x10bc00e832f10f2 0xb443f583151d0e 0x3a43f4912b0dbe 0x2cc3fa8569056a)) (q (w 0x112c8188e14803b 0x2ce74383bd085e 0x3a63d9817b0f7d 0x5ae0bb817d0fa9) (w 0x76064801d01c1 0x3262fb842b16f1 0x60e0ba84690b01 0x1fa20e5c51b0a9d))) (q (q (w 0xa43f341d990ea 0x7c615f800e83d7 0x137a12fc46507f9 0xa56272828980ca) (w 0xa7e810852f1c7e 0x337215fce5f1ab9 0x14c45e342f78d92 0x17943ef431f971e)) (q (w 0xd6e09c87c6864b 0x862074c16b01d1 0x42c1d3416b8d92 0xe9e2838a148433) (w 0x33f21e7c505079d 0x158452044678936 0x12be2808582891b 0xd2a26fc5031151))))) (q (q (q (q (w 0xad454e434b831a 0x14a62628a808a27 0x16ca2c1c62713d1 0x141467545b38d92) (w 0x17ae09c91388bcb 0x35fa319c31d1ac9 0x8fc45b46bd831e 0x1fee30891148fef)) (q (w 0x1e9a401c31d21f5 0x2c01547a7846a 0x22a65ac91068057 0x3b1a16dc68705b5) (w 0xf0c22548b7830e 0x22fe0cf8d548897 0x1872464c5f52065 0xc247d4461d8832))) (q (q (w 0x1f7a184c67b132a 0xa343ef428b8516 0xa3e14787de851b 0x1f7a0d7c1af0fbd) (w 0x9fc3ef41ad835a 0xa5e14b87de84ff 0x1f7a14cc2990fbd 0x175c3ef45e18bc2)) (q (w 0x178e2f187de8baf 0x1f7a2edc5db0fbd 0xa6c3ef45dd8bba 0xa0e14187de8537) (w 0x1f7a140c2810fbd 0x2443ef408d811a 0x24e04987de8123 0x1f7a043c0870fbd)))) (q (q (q (w 0x1e43ef4085810a 0x20604087de80f3 0x1f7a0d9c1b30fbd 0x7843ef41df83be) (w 0x78e0f187de83c3 0x1f7a0f4c1e90fbd 0x6c43ef41e783ce 0x6de0db87de8363)) (q (w 0x1f7a045c08b0fbd 0x83c3ef41e583ca 0x83610687de841f 0x1f7a10ac2150fbd) (w 0x7e40f942118422 0x7d60fc81f483e7 0x7020e1c1f90385 0x7e42f741c183f2))) (q (q (w 0x17a60fc85e88bdf 0x25a04ac1f90129 0x3462c409783f2 0x1f7e04e8dda83f3) (w 0x16a2091c2ad0245 0xa6410a49418dba 0x261e0f385cc92e3 0x430a4cdce910b51)) (q (w 0x8d441549df8c2e 0x1fd24f2c8311052 0x2a6c17649e98d96 0x1b2c14c90a293e3) (w 0x28564c4869e9417 0xb340ce85ab0be2 0x287612a81f28b57 0x2502520c2b51abd)))))) (q (q (q (q (q (w 0x1a747504a4f8bc2 0x1a7456a4a69a00a 0xbca536cf210b32 0x1a742ce4a6f83ce) (w 0x29c616582cd0ce2 0x2a061048f890409 0x12f42ad83e71fc9 0xdf21f3c4fb10ea)) (q (w 0x34ec3a34a918532 0xc7469d87a28e8f 0x2a7659c8fd29537 0xb9c15682451655) (w 0x3c0c3d54aa985c6 0xef460b864f096a 0x2aa4856464f9b32 0x352a554c687066e))) (q (q (w 0x2ae608d8f6f1a7e 0x2b8e0a080130595 0xa3c595c1b10421 0x86010862496b7) (w 0x3432312c0870c49 0x10ac1cb4b798ce6 0x22c5ac4b7d899a 0x3a60748144972f)) (q (w 0x84c17681af13c5 0x2e1e5c390489743 0x176a5d5c7e114bd 0x19dc2e485d103e6) (w 0x6e22e4cca90c46 0x235a0dcc67b0212 0x14e42a4856b2212 0xa0c1114bbb8d0e)))) (q (q (q (w 0x7946214bbf851e 0x24c1928410978f 0x28e60f38a3897bf 0xe962fd83a50b59) (w 0x278c1f1804f0ead 0x182c3d84be3930e 0x35401f80d08f63 0x1b1462386c2807f)) (q (w 0x2fce743885881ab 0x267a5fad12b1be1 0x19bc08d8c8b0b6a 0x2ffe00f80968b6b) (w 0x14f413b85f51d25 0x1cd437187850e6e 0x310636687f49843 0x3a1c17d82890e89))) (q (q (w 0x183c70a85f50e12 0x1f9c7b787df0c22 0xd7c62087e30fe6 0x1fac26586cf0ad2) (w 0x1dc2144c1dd196a 0x12b41d786750b22 0x13543978439004e 0x10e618a831b02e6)) (q (w 0x169c7b980db0bad 0x67429083ff0b1a 0x24dc2fa863f0fde 0x1fc421c8e871632) (w 0x114c26486091682 0x416c08087df0702 0x1fa43f386870a12 0xa9c2b4809d0fe6))))) (q (q (q (q (w 0x4e462087eb0873 0xa2436787c7032e 0x3d40a842898fc6 0x2d060438dc48a43) (w 0xc403e8f3521c9 0x14860938520988f 0x3b9c56f8c47001d 0x311e0cb85090a42)) (q (w 0x250c0ab8023122d 0x14240cb905b0202 0x19c418d82c898ab 0x415c8258ed90b26) (w 0x1fcc3f38609077a 0x1f9c14f87ee98b3 0x3142eb87c70fe6 0xbb4088867f1e86))) (q (q (w 0xef4222429f85e6 0x1b3c62c88c10fce 0x310430487eb18e3 0x185c6384c7d8fe2) (w 0x31f442b886918b2 0xbf2620cc410d9e 0x31c643c8c599d6a 0xa543844c7d9012)) (q (w 0x3ad46ef42958a5e 0x33763f387c7052a 0xdf462081e7053d 0x27543da8199052e) (w 0x1f8c197824108fa 0x132459c83912212 0x4843f28cdd0472 0x371c14a87ed0ed6)))) (q (q (q (w 0x1a8404e84dd0a96 0x114c34387c70c7a 0x3ad446b42958fce 0x1bc0358c20853f) (w 0x14e43848ecd183a 0x1a1c229829f0bea 0x6c1ff4c219012 0xc7460e82cd0c7e)) (q (w 0x1cbc17e846512ce 0x18fc5bf8c7c8c7f 0x105c7b78ab90232 0x202443c8dab1842) (w 0x1a1c22982951162 0xa5604e87c70fce 0xbc4197867f1445 0x79c7a1811105e6))) (q (q (w 0x2b7c03e800e882f 0x229c290cb410a42 0x40d460e463f8a12 0x1fb4343863f0fca) (w 0x105c2a58dc70fd2 0x18fe22984dd0d42 0x36c10383bf1015 0xccc13885f50b26)) (q (w 0xc740638c1d05b6 0x42822c9c7e50d0e 0x36e06d82fd0e12 0x17b4368834b0f69) (w 0x1a8458c87ef188e 0x1fb2405c6870c7a 0xc6c06d8c551b5e 0x164c1af87e91016))))))) (q (q (q (q (q (q (w 0x419206dc2d90c7e 0x10e43f685470a62 0x18f43f18d1b1196 0xa5406d8453052a) (w 0x36e3f887e7013a 0x36e06d86090fbd 0x83a14aceb50e55 0x24a47334439836e)) (q (w 0x4bc0c48c351456 0x18fe0d7820c8b27 0xbca405c07d10f9 0x3f8a453c1e50266) (w 0x288e25e8c65197a 0x3fb255cc08d02a9 0x163431a845914ea 0x18d61ea8b850baa))) (q (q (w 0xaac73880391ae9 0x68470688e90282 0x502474c9b100de 0xdf253ac0370076) (w 0x244460d4b4186a2 0x240c0b74911993e 0x2c2a481c315063a 0x306c4764c21863a)) (q (w 0x57407748ed891a 0x576671820681df 0x239a60dc31505ad 0x7442c485bb0c16) (w 0x288a61ac331066a 0x2dd43634a23825e 0x35e457f86070ce2 0x26247d04aff83a2)))) (q (q (q (w 0x173a5bad0391442 0x832620c3d903d2 0x3702623c19d04c6 0x21c77b4c7d8366) (w 0x4ac0f28d1e99bb 0x16340db89a299d7 0xf541d041b78bae 0xd4416143a18bba)) (q (w 0x272e1d589ca8587 0x21f60048d2510f9 0x702405c0091015 0xaec5d041c18c76) (w 0xa2c13f81c50446 0x17740f382150426 0x361c0f3890a838b 0xaec5df463b825e))) (q (q (w 0x2f1a5d0ce3d042a 0x177c2494bc791c2 0x33e431a439d873a 0xc3e1d5830e8927) (w 0x2fe2679c2451dad 0x2b7a5fcc1d11cf6 0x11747404cfd9c9e 0x1040228c649a1b)) (q (w 0x347e0f3862498cb 0x42f4177825503e9 0x317a692c2bd0262 0x351e0a8815500fa) (w 0x21ee10b887b0425 0xbcc17883210429 0xbcc0ef82228643 0x354e4e788fb0576))))) (q (q (q (q (w 0x325a6aac28f042d 0x25940ed4c978dba 0x9fc1114d5d866e 0x79c2ed82149abf) (w 0x3fcc12289489acb 0xaf445d4d7584d2 0xa2c043863e9aff 0x1a0415e8947001e)) (q (w 0x28e467581e70cfe 0x361e00d88b28c7f 0x37162f98ecd1641 0x22cc440831b117d) (w 0x13ac22384e8917f 0x371e741864489d7 0x279c2e585dd165d 0x884317867b0cfe))) (q (q (w 0x28e467581e7043a 0xac2110c3510c7e 0x49c6bf463f8a5e 0x37564af8e229aff) (w 0x174c0e38b430b51 0x308a5a1c2c50b1a 0x175c5414ddb885e 0x18cc5764df183ce)) (q (w 0x602706c01d056a 0x84a0c0c3191462 0x93c10743218642 0xce44eb4a3185da) (w 0x16002879a93af 0x40ea707c0631ce5 0x1ab445088b11dea 0x1ab63438589140a)))) (q (q (q (w 0xc9c4c981df0a25 0x2f1428b84f68a27 0xd44453451787ca 0xc943118c40914f) (w 0x88c0d68216978b 0x83a709c1e10086 0x77c4f84e4f835a 0x245427949f18c56)) (q (w 0x34347054e5789fe 0x52c312800f13e6 0x9f20a5c07d010e 0x263213ec5db03c6) (w 0x9bc721462583a2 0x35642f5498d80da 0xbdc55d8b648bd7 0x16b217bc5031332))) (q (q (w 0x34224ccc5e10dba 0x3272684c55b169e 0x30543274d0d8ab6 0x26846048bcb07fa) (w 0x2662327c589077a 0x280a4cccf630bf6 0x256e311909312b6 0x265a4d0c19913b5)) (q (w 0x108c31782230362 0x1b0c80c86c50d26 0xa2c1bb49978b1a 0x1a4c31782231326) (w 0x37ba4c9c6c30d8a 0xc241b949db8332 0x117c542857f101e 0x13ec7f28d09169e)))))) (q (q (q (q (q (w 0xdfa1b9c55b097a 0x2a1426a480f832e 0x32bc87e84229797 0x208c53488209ab3) (w 0x6446e74def9036 0x22845ad87d69c17 0x194c30383b5008a 0x3fac8998db9094e)) (q (w 0x291a253c55b1f5e 0xe0486c8ad5062a 0x17840d885fd0b5a 0x1b0a2d6c81b1bde) (w 0x3732329c4c122a6 0x181c08888a1912a 0x3d7431282e7076a 0x427a5adc55b03a2))) (q (q (w 0x384c1074def8322 0x2a347ef84229c27 0x1602733c509032e 0x274465645578aae) (w 0x28042ed829916ee 0x1346e64b778c46 0x188c44a85c90ba2 0x17262ad8ca90cee)) (q (w 0x225624b85ff0cc5 0x17262e483db0846 0x1482469c8d313dd 0x31b2290c509032e) (w 0x21bc33984b51d4e 0x286c2b1842290df 0x31822b1c1971432 0x15fa0d8c1b10bfa)))) (q (q (q (w 0xe9e1d389790a0e 0x98c06984350195 0x10d63038d570c96 0x1f44bcc087001d) (w 0x8ac118821693df 0x286615e89ee8463 0x3ce09380f307bd 0x360250dc1b305a5)) (q (w 0x4cc67d4c618dca 0x2c743f6413383ca 0x360676f841a995b 0x83410a86dd0bcd) (w 0x31865788c609ce7 0x19e46698c1f09e1 0x1e7260fc6c30d8a 0x2502669c1a90e36))) (q (q (w 0x30145b883810b0e 0x3a4e28e8f089cf7 0xa0c7098979042d 0x178407f8699225a) (w 0x3e7a34cc6dd1f0e 0x3aee20d876b157a 0x8f413d82950e71 0x9ee0bd8d3312c2)) (q (w 0x1cfc3d08c4d2289 0x19c40d487170e3e 0x1a6c16482cd0a76 0x29a418e85331026) (w 0x9ac309864a8e3f 0x1c5c39f86e308da 0x14ec78882cd0352 0xc7429988691866))))) (q (q (q (q (w 0x184e18e88130e3e 0xb343388c4d0809 0x14ec40985330592 0xd0658f8340880b) (w 0x16ea38fc69d0f61 0x8ec7a083ed12a2 0x239c6d891010c8a 0x101438f85330d3a)) (q (w 0x20d4769853b1d6a 0x16e21f6c6131066 0x19c44008db1078a 0x200c164853b154e) (w 0x32544098f1115aa 0x210418e85331086 0x55a1e2c3ed1052 0x3fc0c58e1112f2))) (q (q (w 0xf142ad8d150a06 0x1e40654157995a 0x23fc57e8169015e 0x34c05180b082d3) (w 0x88a058cde3007e 0xfc06980a1015e 0x108482e88d30aee 0x410a1f6c0790162)) (q (w 0x1a4426183e51ed6 0x160220fc421083e 0x3c07380ed0aea 0xf940538d370932) (w 0x4cc3f140a78846 0x325c3f740e795fa 0x1fcc61980e70fc6 0x1a4c0b0831281cf)))) (q (q (q (w 0x63c0b483ed0162 0x332076cafd00f2 0x5946ab863708b2 0x88c4af83130d8e) (w 0x3b4146828111fe 0x2bf42ad818f00f2 0x130c67440cd8f6a 0x1e41f680b10616)) (q (w 0xffc1c580068163 0xb8c0ac813d0e0e 0x3cfc15683030c86 0x1e57885330d16) (w 0x368439783b904bd 0x360423687c301db 0x5d413180b1000e 0xcbc1b5836915e2))) (q (w 0x14cc57e877f019a 0x2c648f853b01ce 0xfb414682810445 0x1fbc3da86dd225a) (w 0x5660c787b4819b 0x36c4473846d0c95 0xcd4198853b0a66 0x2c3)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,270245117787529220),(3,1260107811852257298258641264240854365265666054),(14,100609676443681),(16,7932924201697455186054),(20,132506520821961),(21,119859989184645),(31,7674638256168252833927),(36,9408875406115842981921),(37,311995045780855014052382294057),(40,311995046039271561770748526633),(43,508946894765039623),(56,255041945181172799619350069264),(57,653661659850430338636724617220),(60,79723788034088),(61,29319661219429146532298756),(62,84121834545192),(64,110510113611816),(66,79723788017704),(67,84121834528808),(69,110510113595432),(70,84122371432488),(72,110510650499112),(73,110511187370024),(74,7379346223155702169641),(75,7379382251952721133609),(76,42374010715946587046437488984683856004),(77,1080987069898621072),(78,712789),(83,313097166607879576000393081979525756231814),(85,572019281996030039),(86,5476443726140886613743508215889926),(88,1563325062015997020018736255027484343420141464533097316377),(89,38387195234437059085672508),(90,9408708775686329204896),(95,572010483352526873),(96,1157565304919687264),(98,76775645027646455489609894),(99,572013232131653685),(100,6913040461),(102,23295358747482255399506337616155458970476739887120),(106,9445881510652762636460),(109,900789752046477365),(112,123155503390753),(113,98417364869254),(114,9408852906269715112083),(115,594276201756062106562115043368),(116,8264825971334438920200),(117,100067571884085),(118,2089286283461386137773256783110162),(119,945858736152543379),(121,864791744037937204),(123,127008962437172),(125,117107988783156),(127,10268876852),(129,68010268689595097966780576),(131,8301994212603360124980),(132,10000310324),(134,4685905392519095156812),(135,117107988668468),(139,252569993189088508187565563908),(143,391843407506776071),(144,1819524076029878325),(145,172882053839338143530159263280481006067736),(153,968374534258720808),(156,12953264180),(163,7859002109165579575348),(165,569517405213601089508321861672),(171,42374010713466475506110122900190830632),(172,15100813328),(174,534838459649448171789720297510),(176,279805581854626309870228791344),(181,1148550411231813792),(192,29016618022225550686486544),(193,1153045214563803169),(205,8449478081103512387636),(214,95118829191208),(215,95118829854760),(216,1085494519158644776),(217,90718635196456),(218,596759038729724023150413791284),(219,1040457422299242536),(220,138000320208948),(221,125905692565556),(222,69219341984059481622904965),(223,125905155432500),(224,42207877501359258044382718646785843241),(225,1026915284114505769),(226,571997214338024133840117080104),(229,1576312652513853518),(231,2069028632356399463574783756935207),(233,463924642588205063),(235,495452588758982663),(236,123709488177236),(237,4685977453959947206716),(238,1753300),(239,100617059360808),(240,96218475716648),(241,127005338427432),(242,100616522227752),(243,127005875298344),(244,127004801294376),(245,132506520821832),(247,596757225156504618829234716804),(248,8338856175002692141188),(249,819750800901324841),(250,1035923583015108649),(252,8043627195132630106247),(253,153824579269983124423156527872610989842469),(261,1144014920733589556),(262,792724804889280552),(263,1044931881714614312),(264,8560081975006121230376),(265,1044926384022028328),(266,1044931881714384936),(267,1044931881580167208),(268,981903480318443653),(269,26911129646),(272,77077544360071099111907368),(274,64380760702729808314441798),(280,1067480666646577192),(282,125908377215129),(289,30239925592079),(291,972894631259349140),(295,12819341489),(296,62871743399174749788635270),(297,846771848440086673),(302,1080969473349263401),(317,33853501910323032066564112),(318,1085494518957334568),(319,106114751782952),(321,132503030849576),(322,7121298999746925633681),(323,8892344059559652221088),(324,9482639881464035418294),(325,106114751766568),(326,97318390079528),(327,132503030833192),(330,26374217774),(331,106114751537192),(332,132504104607784),(333,132503030603816),(335,405366852517535790),(336,1148549861475885239),(337,9372026958920956649616),(344,29017724957491957525372983),(345,77077507516122547593936948),(346,12282388532),(347,12550823988),(348,12013690932),(351,277327586155907259663890522137),(352,1787951593732325385),(353,9408807857626910064692),(354,1148550411634647206),(355,3959857188),(359,103366039732276),(360,103366039601204),(361,97867541938228),(362,846774597487591476),(363,103365100077108),(365,69823350931503),(366,42336097173512),(372,8191322751510859112615),(379,77077913367027761674780825),(381,33539064520726),(382,288265014660743214),(383,1085491218207924384),(384,12064612022053197168678),(387,981872689630298252),(388,138000387440692),(390,1148520721599004838),(391,8449577176787116400692),(392,1153061707239088283),(399,314473645795076566464636239904),(400,8560113500202573299752),(402,132506789158952),(403,106115557072948),(404,12953559095),(406,12684992564),(415,8523364153085175996551),(416,4648867771589467750446),(417,1432213955031851062),(418,2555838655028122767142953408700441),(419,106115690905654),(420,8191322699277344890918),(421,140750441865361),(422,140200686117036),(423,8449577165794013380660),(429,12952436760),(430,1144019321397625006),(441,5192928277476399803536073022775348),(449,10773348928149529100292),(451,38084963779533401053650969),(455,8449577176790337634356),(456,572024230469156911),(462,8892362086603686486152),(464,571993588077164205907767263272),(466,8892375604549931081892),(467,9445881507353623863456),(468,779210706398617652),(482,72544035579977141171167272),(483,463922444504342535),(486,6612318096553315727870111797805062),(487,7933032307332046069895),(495,864791743836618804),(499,5172583969359257645680422563233926),(500,508963389251969103),(503,572019282331312175),(508,1153045214564901017),(512,572017632325853206),(513,7859258841836291661972),(514,279805582408082679674888953896),(515,8892344075504248758432),(516,574473397201542205999301558324),(518,572010484225024017),(521,15101239449),(523,8523219990610918957096),(525,224306412503116),(527,5172583968452710863933089917370502),(537,8855482116403384426692),(538,39881687938962874232937166036769054800),(540,8560320671284064198696),(541,15906668685),(544,3726625152293264719880),(545,8523489359),(546,56629546967087),(549,69825901289551),(553,572019280922140745),(557,7637744768020833730696),(562,1787969185918369801),(563,1085480223091335304),(567,1837530776884428881),(578,9445881521098123124919),(579,8523210791),(582,9408879927867479810249),(584,119687825394271211932098584),(585,628946084029577262529404018841),(591,869299194305052817),(594,72543814219026820207018117),(595,12857067679881770253505236931999405742004659163553010907676696),(596,972895730300788883),(597,55529028624425),(599,9445881507353758081184),(605,14757823148216879308818),(608,1148550411231813822),(611,572010483352510489),(612,572024226576769071),(615,2619698896935045103655),(619,1130522268021588116),(620,7859258812693461377060),(623,1148541614467588249),(624,4685972950911552135223),(625,279800746114499403599894192169),(629,47834259382294),(631,1035947224730230935),(647,1040432129505288244),(648,222105711403063),(649,869298644212678696),(651,4665508873080800064286121509699718),(655,1044961013336121397),(656,8301994206005082398760),(658,72846340893926240267346056),(660,69521425950597087592112275),(661,123709353959571),(662,1126021967331868859),(663,5167980614),(666,224306882322510),(680,1576329145255452750),(681,4649007398023202455628),(683,9445881507354026573984),(689,77380144799408473029222553),(700,47832446869511),(705,72846304058972241673969799),(709,213861857525859),(713,972895729965523097),(714,490947890223923237),(715,55531981676597),(720,59380405968901),(725,1031448572635611189),(726,328070421317029565437293578415543828258856),(729,9408924968811555643564),(730,3800475183379724541977),(737,4685968447310448222249),(738,1040449723704950919),(739,5172633488774476053746941877870742),(740,2854842513474000277851872620734457832185118893),(747,128108608659496),(749,132506789404712),(750,128108608430120),(752,132506789388328),(753,128108474212392),(754,8523364150336397279385),(756,1080992019110461481),(757,968383333573795892),(758,1031386441974095889),(759,1080992018976014377),(768,1031427678694064180),(781,4685909895569167990845),(782,4685977453961692241981),(786,495452588020785193),(793,801724851949150269),(794,628946084029577262529404018834),(797,8523364146486898270248),(799,237713202851774114399057862711),(804,4169450593401734242312),(807,311994743623349229471658328089),(808,1787969186388189202),(809,77380661380305079206772926),(810,846764700607750196),(811,9408924972111030395086),(815,9445818463007429484711),(833,1126026365982359730),(844,1085493414545752104),(845,1007669),(849,572024230469533743),(850,4685936913317500477465),(851,70126147164364328548991125),(854,4685936921015222894650),(855,1153054010859307153),(859,7859132714651801419830),(860,1148550411231936657),(862,1153061707440652433),(864,5192928283521619301012814726438944),(876,213856219611140),(877,70126220757660545743331415),(878,125905154768936),(879,123709488275508),(880,69825297104947),(881,26105823278),(882,222652312633348),(883,224851335888900),(884,118211794960436),(886,77077802691065268636467366),(887,3252489),(888,12483657775),(889,3350793),(890,77077913330979720786182196),(891,104465886789684),(892,3318031),(893,3186967),(894,88859848194340626935234600),(895,3252503),(896,508963389318815791),(897,3350807),(898,12953329760),(900,62127574949896),(901,3350811),(905,3318049),(906,3350817),(908,3219749),(909,3252517),(911,508963388043894845),(912,222109872152631),(914,3252519),(915,4169455102501000265774),(916,3350823),(917,26374258734),(918,14646976032994075500562),(919,26575585326),(920,131407545245776),(921,27112456238),(922,27448000558),(925,3579091728800692944928),(926,277325772508900886745327140880),(927,213861052039244),(928,216060075294796),(929,1031427681042202664),(930,288263915149099054),(931,314463066513378650913555816466),(932,279805279438555332391464910852),(933,62129655373872),(934,3187007),(935,328798508603850769),(936,11610923060),(937,1153045214564909249),(938,77380660758732454125559833),(939,1040435979809554582),(941,3219781),(942,3252549),(943,3318085),(946,3252551),(947,3318087),(949,222657145061452),(950,14647120165776485146642),(951,217709342736460),(952,218259904036963),(953,224307217989731),(954,1085493418036633764),(956,10805780496),(958,3187055),(959,40135865606151),(961,3318109),(963,70126220505415531740192793),(964,1148518514588811287),(965,3318111),(966,68916594038346598693904425),(968,59380406329385),(969,508967238280945737),(970,1148541615004664012),(971,8892371098750474723463),(973,270245117787422724),(977,270245117787709446),(979,65289853477489516387418164),(982,8892362091551219982469),(983,896320791733747847),(996,8302034750498168823961),(1007,69826572566615),(1008,46732801024005),(1019,69825900978223),(1020,508942495712141344),(1021,4685981962510329921594),(1022,222108597002286),(1023,549493036313665555),(1025,7248289845),(1026,1044962114592628775),(1027,15100813376),(1028,8523595823),(1029,65289927318514504312086568),(1030,631419546256495281921452195974),(1031,9445746381770938777753),(1032,1044961021926613044),(1033,46733271146501),(1034,37936372719621),(1079,2089320948200522316165638569402393),(1080,463924093772251215),(1081,103366375276596),(1082,123709488275657),(1083,896316943107244164),(1084,8523595838),(1085,70126183859667699789512744),(1086,65289927318514506325500039),(1087,110621398472192531379150926),(1088,4026982453),(1089,8892235973167118614568),(1090,1148536116775346377),(1091,463909248217432086),(1092,463922444504735766),(1093,328793011515498503),(1094,2576113625203072971356835363733508),(1095,1071984270166614182),(1096,47832447057945),(1097,572024230469492798),(1098,77380144857960215316136109),(1099,572017630178107414),(1100,51682885394454),(1101,34088551882774),(1102,1013428127551529110),(1103,572019281995890735),(1104,633902377916778744420364763286),(1105,1013430326977044532),(1106,3542202753600629358668),(1107,9408807857626910089256),(1108,8523368657783106977924),(1109,977365238222061640),(1110,8006751703236677795904),(1111,69823436044574059461533828),(1112,8523726942),(1113,3691421732),(1114,2576143351179480430227712962469934),(1115,7969682573058819375249),(1116,1085494519158923462),(1117,1148524020133937302),(1118,62129789444144),(1119,3209981195945112838162),(1120,8523726910),(1121,8449622213886123122823),(1122,8006706667240404090934),(1123,105562780147734),(1124,97927160843884165281136689),(1125,10805780544),(1126,2089330851418863430236513182613508),(1127,5704925261),(1128,30240126607365),(1130,7859159749997756465204),(1131,405366852517576750),(1132,1080994215314587796),(1133,10847144930335655264275),(1134,12617670708),(1135,117110606028852),(1136,968384434159108228),(1137,8892371100951109099721),(1138,118211795427380),(1139,46734479147054),(1140,3726571095352498528281),(1141,2988701341749629755430),(1142,631419546256450246475001675912),(1143,15089679859869974413318),(1144,77077913371533560258298049),(1145,972894631259349139),(1146,571992890495336480),(1147,100617327526020),(1148,97926681115942210632744964),(1149,140200551833772),(1150,1026904285508378648),(1151,12685000756),(1152,56631627382820),(1153,5682286306815832989749),(1154,10805780576),(1155,1013427024415604872),(1156,69825498669118),(1157,116010759012502),(1158,5704810547),(1159,572019281995948097),(1160,9408825884671951413449),(1161,968358042658717828),(1162,118207768879236),(1163,100615582834820),(1164,77077913376038259464462529),(1165,65289410570967669760229521),(1166,571992890495352870),(1167,508942496047505425),(1168,972865490711019653),(1169,5192928277174168380158711491239988),(1170,8449622213886928388229),(1171,454910296508080181),(1172,7969961814378463568007),(1173,33854018585810625662386222),(1174,70126147164355522254413862),(1175,900803498021822473),(1176,71939646596776401702412313),(1177,31131979925116369596727300),(1178,8560329705974398378119),(1179,32989040255012),(1180,178676679950412),(1181,62129185456164),(1182,572010484829143110),(1183,34088551882790),(1184,8560320698773867495464),(1185,972894630453649558),(1186,62129185661001),(1187,9408857406568660320428),(1188,454892702644117542),(1189,105007051874342),(1190,869291495843684413),(1191,571992890495377446),(1192,6644473924),(1193,1153054008711504032),(1194,9445602264932790042685),(1195,1080989267109191734),(1196,972894631259349145),(1197,633902378396466153429483135184),(1198,9408924972660719100111),(1199,140204578291884),(1200,35737685065760),(1201,4685909891719534927897),(1202,572019279445590071),(1203,218254266122244),(1204,9445602263833211363488),(1205,1080989268317151304),(1206,3579060193706555678737),(1207,1017933926738911410),(1208,8892375584755567099944),(1209,11953868503918762827785),(1210,10133700633),(1211,8412616117598292582454),(1212,689131016531525672),(1213,1026937276696404133),(1214,103363288014900),(1215,436896997912944662),(1216,508960089106333704),(1217,4169401049959085973529),(1218,567488741649129511),(1219,8560329705973257527336),(1220,8254881845),(1221,508960089106333764),(1222,3800358077694784905233),(1223,59380406452284),(1224,10804731912),(1225,633902377658510800644951408680),(1226,97868145918004),(1227,5192928278081084137327615112888360),(1228,596756317982466026143079628840),(1229,8560320698773867520053),(1230,38387896282777701094899777),(1231,30240126844950),(1232,9445881507352281227316),(1233,8560320698775009263749),(1234,391851654649405462),(1235,454892702174330888),(1236,69520614221783755847368849),(1237,824241199409233973),(1238,8892267487368991350926),(1239,125908578640005),(1240,3726571094801937383449),(1241,9408924972110761762992),(1242,4685977451212644474905),(1243,4868332964281059952614886513688712),(1244,1085494519158907081),(1245,936832844864536709),(1246,999917878962200726),(1247,124258908332187),(1248,432397796801888332),(1249,38083524784862569146236950),(1250,436884902009708561),(1251,15301746797),(1252,1153045214564843553),(1253,8449581681490282053765),(1254,59380406329349),(1255,1148518522240204950),(1256,9445818464106941358256),(1257,13825794191),(1258,328789163828887577),(1259,69825901109295),(1260,495452589698629654),(1261,77379554359468629777588276),(1262,508946894765105169),(1263,572024229798363183),(1264,574474001738252496559116836999),(1265,106115691372716),(1266,7084238830028674629696),(1267,77077544414117043620905126),(1268,141303418986622),(1269,8523409190731657134287),(1270,1153045212618539182),(1271,84122438541352),(1272,77380661380285835135803432),(1273,972895730301067411),(1274,9408924972660919164967),(1275,9408965501208202059959),(1276,2555799030972009993923365389410326),(1277,12953559214),(1278,60480052568102),(1279,1153045212618424494),(1280,1148550411634614491),(1281,77078282337941882249027756),(1282,4685972950911753486394),(1283,6752080344761731047497),(1284,70126147164364874680680500),(1285,1148550409083887656),(1286,279253416218378244),(1287,1148550409083945012),(1288,1148541614937473217),(1289,67627347927110),(1290,7248248885),(1291,77380661380305078804144288),(1292,824257148368265256),(1293,801722106458308648),(1294,860287595594170409),(1295,972888031169290373),(1296,67077793423420),(1297,569517707998593444808683348121),(1298,35738289135648),(1299,7121289985949594280030),(1300,62129185521700),(1301,972865490711134341),(1302,508946894630821896),(1303,631422266376505425373113540633),(1304,70124671231164953828556840),(1305,1040435979809603759),(1306,463926292795432998),(1307,56630687752199),(1308,9408879915220948369448),(1309,1013431976379195542),(1310,100617059221556),(1311,463922444504735782),(1312,959370087005102132),(1313,463918595878494230),(1314,1044962122310688903),(1315,72846488364282292471103628),(1316,14966317118),(1317,69826572509278),(1318,9445881516150925058238),(1319,8892362092100639424552),(1320,124807187562548),(1321,124805576818740),(1322,117108257235078),(1323,633902378027517761154866208951),(1324,4685936913316292403225),(1325,9408852906269715513494),(1326,27203708975713413387976720),(1327,382846105198592005),(1328,508966136420106257),(1329,302088200883787143912926838834),(1330,4132570628151046520878),(1331,1130533264211607716),(1332,463926292661215285),(1333,495452589698654246),(1334,59930162405429),(1335,1040435979809374248),(1336,6778429476),(1337,118211795779636),(1338,4764934151),(1339,68916630976875148755599412),(1340,117659959222405),(1341,1085481873164501165),(1342,1148555358832672879),(1343,1080943079768596521),(1344,33852284393682372506288136),(1345,1044962122512515238),(1346,117107988676660),(1347,846767450393575557),(1348,56631627399206),(1349,999917328065290387),(1350,9445818456959042035872),(1351,1148550411634352305),(1352,9445818439365110792232),(1353,72846304040972138493051015),(1354,6494006103054195196039),(1355,8855337954475728314409),(1356,8855337958878606925848),(1357,26296534892063838561370137),(1358,38387896282753508818878480),(1359,7969952822022145908869),(1360,117661972824128),(1361,9445881516150320775340),(1362,1835093),(1364,4685977453959947149334),(1365,508962288129548305),(1366,4021795574920730066990),(1367,30528992912474685042966564),(1368,117109935161396),(1369,1148541615004565708),(1370,34088551882759),(1371,824242854582960260),(1372,7969714099905612619816),(1373,1148550411231887567),(1374,224854490456110),(1375,508929300297359377),(1376,454896551270432809),(1377,9445881489758954578080),(1378,64380760554111020678324294),(1379,508962287257034793),(1380,7047444454062500708488),(1381,103366039478324),(1382,27203930345656096844718084),(1383,118211795820596),(1384,3136320334185749331972),(1385,508960089106317320),(1386,46733808074805),(1387,3800290510505160884228),(1388,91812442480676),(1389,106115355779217),(1390,1787959290313760772),(1391,7969817686545534091396),(1392,283757015711555592),(1393,238718269719232517),(1394,88255274414892394825711620),(1395,495452590638030889),(1396,3173083187703512612868),(1397,567488191557713966),(1398,508942496047636512),(1399,247725470450524196),(1400,34088551653395),(1401,2576168110887034289506732560801838),(1402,31133160660864922755940356),(1403,3800421132488084480022),(1404,105559626096665),(1405,122604070322238),(1406,10000318516),(1407,77078245372325211486478377),(1408,118761551708212),(1409,69822679752751),(1410,15089684372816524361732),(1411,7951016559375078141905445860212782),(1412,3726625152843020312601),(1413,55529364168745),(1414,508967237542346769),(1415,12953329680),(1416,328785314934104086),(1417,40134926139417),(1418,572019281995890765),(1419,62129185767492),(1420,69826572492860),(1421,72543814187520866819375264),(1422,1736801),(1424,567488741649104942),(1425,567488741649129518),(1426,1819484489450332199),(1427,9445602263832203878449),(1428,125357748953229),(1429,70126146939162904421793832),(1430,125906027847732),(1431,77078245336349749439611014),(1432,1040457421494190213),(1433,3689610048811749908484),(1434,9408965508355497402540),(1435,508963389318750249),(1436,69827176046639),(1437,53329065615377),(1438,18611220419660878860834362446597111824),(1439,33853243727977340482420752),(1440,9445881489759424348320),(1441,77077913371533559049035784),(1442,279807697290302658488111005712),(1443,4132358934776217190416),(1444,314470622262866765796719509520),(1445,8523395679932775022793),(1446,981902929958609095),(1447,9408852906269715611783),(1448,999917329072070806),(1449,22542136057861),(1450,9408924967160811806772),(1451,4685936903971114770473),(1452,118209782145156),(1453,633902377437118297076432035881),(1454,4169324483266855952406),(1455,14497259667),(1456,3320765255824458620974),(1457,15089828479207433445385),(1458,1085491219885859022),(1459,132506252427473),(1460,56631425687559),(1461,56631627227183),(1462,59380540940324),(1463,436889300727111688),(1464,463924644199129120),(1465,2271810629665761323893946283327497),(1466,7969952790683379867708),(1467,77380661380308377942892584),(1468,30226281761146573642842116),(1469,6778626084),(1470,11953940566461274193924),(1471,69825297129531),(1472,110621361578704934185320486),(1473,9408924972110560370878),(1474,1071983720276877513),(1475,463926289573814279),(1476,118211795779732),(1477,220698924347031577),(1478,360328107062009881),(1479,572024229395554336),(1480,69825297080375),(1481,69823350923296),(1482,436896997912944648),(1483,7933005275835657166888),(1484,436896446344929305),(1485,972895723387936791),(1486,69826370822199),(1487,436889300592959505),(1488,596757224566015142690160705576),(1489,247720521641435143),(1490,77078245412924138787963070),(1491,1040449725718405270),(1492,572009935006244926),(1493,382846105198960645),(1494,959382182303940660),(1495,124801348304932),(1496,132503634845841),(1497,4132561619851944771660),(1498,4132570628149905670190),(1499,9408924972110828871846),(1500,118761551634566),(1501,4685981954812809003066),(1502,131955757547605),(1503,132503634845736),(1504,1148548762098712766),(1505,7969961829224622252167),(1506,9408924972109150609448),(1507,4381532849360928158187923023364136),(1508,1148550411030372524),(1509,972894631594344500),(1510,106115153920052),(1511,3800358072196287201305),(1512,463926292258414633),(1513,1040453574143418569),(1514,70126220946838673564442760),(1515,109414628007944),(1516,314455812589526081664652034054),(1517,1824027674583752780),(1518,1783495277937418316),(1519,72845750562080487002808360),(1520,62129185620016),(1521,38552297673994586739378987887391768616),(1522,436900845800923153),(1523,137999716352052),(1524,213859374194743),(1525,70126220933327874010955926),(1526,574473094970082794893887996036),(1527,72846304000439192561197189),(1528,574473094970082798742581878982),(1529,1144031960344739900),(1530,117110941712436),(1531,534855084593338399711531925639),(1532,534855081420025466296696496169),(1533,8523395679932774531204),(1534,923341288442593425),(1535,7379382258549992243241),(1536,8523472967),(1537,14631403599),(1538,436892599463739424),(1539,463926291318824992),(1540,55531914502217),(1541,980486899010236394828512960580),(1542,4132561619850736738308),(1543,463906499438460975),(1544,463924641380319239),(1545,255033179546539802132117340164),(1546,56630687965263),(1547,2555860939762476901350322098241609),(1548,77077913394053208803508400),(1549,90169886089268),(1550,67077457584181),(1551,633902377621617325143594959038),(1552,55529699713065),(1553,4132561619851005083694),(1554,436900845800595473),(1555,574472188349523076264823423111),(1556,9445746393866841956512),(1557,8191291231262276173935),(1558,65289410570967669760229522),(1559,968384431541919796),(1560,9408911450314413629510),(1561,508962288934920252),(1562,279805582444976163424462889001),(1563,436889300593090577),(1564,932347388990988431),(1565,569520428118590073068315631753),(1566,180756777189407978439988887556),(1567,508960090515644448),(1568,8781695141206379520040),(1569,7969961822626344386713),(1570,508966138030718993),(1571,747672308222853157),(1572,69521167687169556727668870),(1573,7969817686545534189713),(1574,508963389319012425),(1575,9445881489759759859872),(1576,633902377325933420680554405929),(1577,463918595744276548),(1578,1013427027100229785),(1579,1076464776828543126),(1580,288265014392299566),(1581,571986635831251618216702820497),(1582,1085494519158644788),(1583,10268876934),(1584,2292073236158125441925010654543876),(1585,116004785676310),(1586,972895731307323527),(1587,72543814182997471216967728),(1588,572019281391935567),(1589,1842020078028251140),(1590,232759931426677612220204130308),(1591,1153027620096917649),(1592,4685896368275195338798),(1593,9445881505702342967468),(1594,743149470430699593),(1595,1031448024021876937),(1596,123709488275604),(1597,508946894630887441),(1598,7859137218253643218984),(1599,77380144848955216427032752),(1600,1085494517682479270),(1601,959382182505422900),(1602,959364588171894836),(1603,7969898751338826875013),(1604,8449622215536330580174),(1605,391858252256043033),(1606,16040583295),(1607,869295345343234198),(1608,1126026915805282482),(1609,508962287592579113),(1611,1031424929914322984),(1612,53330676228118),(1613,7859258841836291145780),(1614,9445818456959444771017),(1615,118761551634565),(1616,463909248217456662),(1617,1085494518957596873),(1618,9408884439714182586569),(1619,1819557058157355049),(1620,9445881521099398504670),(1621,1013428127551529120),(1622,1835220),(1623,9445881510652964102334),(1624,1013431976379097233),(1625,7969961801733610037300),(1626,117659958190103),(1627,574468863618817452035002777672),(1628,8707908163812835532964),(1629,1153045214162247825),(1630,972895731106570390),(1631,436884902143926289),(1632,69825297129527),(1633,1031448024424554697),(1634,999917878962176135),(1635,4362526773),(1636,436889297707253777),(1637,572010484829003831),(1638,70126220505415531538866201),(1639,4169428071556179206185),(1640,8043703742031838986385),(1641,1643868842256277508),(1642,8302034751047589240992),(1643,16108069005),(1644,69826572509246),(1645,1031448024021803156),(1646,7969952790685863157800),(1647,347129557320021743379874106165446780960902),(1648,8560329707621518287023),(1649,7969714099905612644361),(1650,7969714099905477402633),(1651,571992890830938160),(1652,1148541614736162970),(1653,9408708772935536533544),(1654,571992890495352854),(1655,571992890495377430),(1656,131957301805245),(1657,4095636583414034128902),(1658,508967236401635369),(1659,35737819324452),(1660,1040449724912705683),(1661,100616455241780),(1662,7969952807179208827016),(1663,8892253978219376681096),(1664,1049465172316979241),(1665,70126220906302428560302216),(1666,441400596197974035),(1667,77380661380308926557970608),(1668,631418941572179510276503748808),(1669,9408924972109151125670),(1670,9445881516150522306761),(1671,1148538315999994006),(1672,508960088569397265),(1673,72846340934460285912645768),(1674,1148541614467260563),(1675,100061396803607),(1676,1013428673683046548),(1677,572013232131596341),(1678,91816133935174),(1679,69823399006939383589814312),(1680,9408879932815282159817),(1681,959382182505259060),(1682,8486470648441458442281),(1683,139653010940109),(1684,1031424930250530868),(1685,436900846203306001),(1686,123705863905296),(1687,70125999554385140944257157),(1688,4685878361574743744575),(1689,436884902144024601),(1690,423386197419933718),(1692,1144046262788145329),(1693,391835709717291015),(1694,224307687710798),(1695,4685878361574743728183),(1696,88859848212345678522023942),(1697,34155954870293305093595161),(1698,79171347292193),(1699,972865490711134248),(1700,123709689569481),(1701,423386197889835033),(1702,27203708975713964955967520),(1703,8302034750497363517593),(1704,574474001996506921287833665669),(1705,1148518521837371432),(1706,8892375573760316604456),(1707,131957436235919),(1708,9445881510652964077758),(1709,30831297996714905113403396),(1710,572013232131637303),(1711,869296994543566888),(1712,68010120926460533521105029),(1713,9408852905718818726041),(1714,8892371075659052679208),(1715,1842020079102066713),(1716,1031442526463664276),(1717,4686022496006085025847),(1718,1153061699789250623),(1719,1837530776884404256),(1720,1130525566690705558),(1721,9445746381771072995481),(1722,508962286787223593),(1723,69826371133527),(1724,495452588557656105),(1725,972894628239057032),(1726,4169401049959085973511),(1727,1148524020133732499),(1728,34155475169369098644045873),(1729,77077839584536922911359158),(1730,436884902009765913),(1731,37936842579973),(1732,9408924968811555397777),(1733,463926291520200745),(1734,62129655373895),(1735,55528894382085),(1736,463893304023654407),(1737,463901001746030614),(1738,8560329705973458854023),(1739,47833453633555),(1740,463918595274121235),(1741,9408884439714383716527),(1742,277313379838496069447845986308),(1743,33539064520742),(1744,56628540219439),(1745,495452590436966473),(1746,495452590638293065),(1747,47832447000584),(1748,9408924968812025651401),(1749,51682885181459),(1750,1085491219550249153),(1751,69825498636335),(1752,4169464116847886041146),(1753,122608030015634),(1754,4649011904371877331020),(1755,1126024165750923316),(1756,1148538315932745878),(1757,47832447107091),(1758,13503584176538181550119),(1759,116553467510830),(1760,959367336950964276),(1761,423386197419933721),(1762,38085332736920228326711342),(1763,311995046039276073617719771182),(1764,1080917243191697440),(1765,1040455223679312073),(1766,9408852905719624155286),(1767,9445818456959444689056),(1768,62127776063527),(1769,84023517582450822507331602),(1770,9408911456361258533036),(1771,999917878961578119),(1772,999917329071923353),(1773,504463088360570926),(1774,2069045966237253913933491984211972),(1775,4685900884520682864686),(1776,4027015221),(1777,123709689569425),(1778,124808865546388),(1779,8523395679932774555780),(1780,4169450601101000327247),(1781,124807187431476),(1782,1080990362929848399),(1783,9445746381771072995502),(1784,1040457421293019176),(1785,8781695141205171814550),(1786,3468379744110390091845),(1787,8892402627796626940069),(1788,21761550277852453192908804),(1789,2140065532221638107142),(1790,508967237542551600),(1791,436896997912944708),(1792,9445818439365111021713),(1793,60480052158502),(1794,1035858154086539272),(1795,495452587550908438),(1796,572013781216305199),(1797,9445818456959444689089),(1798,55314001460008781609336873),(1799,238717171281371141),(1800,67103352950413652806238343),(1801,70124560519167615516966952),(1802,432395047888601164),(1803,4685855843575600177205),(1804,572024230469533775),(1805,959370085729984564),(1806,1783478785128718412),(1807,132506252222647),(1808,222855504012178968679329153063),(1809,9408965508355497320620),(1810,584377824689800799288105926788),(1811,117111478493317),(1812,572019281861713973),(1813,391847256133115929),(1814,69825498636350),(1815,963883583378350217),(1816,2662693),(1817,454892702644117512),(1818,1071984270166999175),(1819,391853303446970393),(1820,125908376821832),(1821,3800484190580187258921),(1822,968374537145335961),(1823,55530505183240),(1824,463904850171043881),(1825,463901001410486280),(1826,40134322102289),(1827,29017540449518823783596048),(1828,508929300431577105),(1829,4685972942113311342617),(1830,3959873589),(1831,8560081978854545457192),(1832,427884850654429230),(1833,3763527634444456624153),(1834,4827785482278566801817606686490711),(1835,8191322759759008047236),(1836,3800421132487614603289),(1837,549493036447866899),(1838,14647264289761727758386),(1839,40136536694801),(1840,51682885427219),(1841,222657614921806),(1842,7969961814378463568008),(1843,633902378027459203914215727257),(1844,70125556787483129102409863),(1845,314470926228392185669124931588),(1846,391851654649405465),(1847,4685936913316963606569),(1848,3800267998004716560388),(1849,594280739471100727415955423272),(1850,436884902143983641),(1851,34156176055558711644823556),(1852,968378385771577497),(1853,4706086035718599121773173225619488),(1854,463904850170945558),(1855,328789163828871193),(1856,1035941177416278183),(1857,4649079462213773115438),(1858,508963389520125993),(1859,8523710524),(1860,38387564173822132165812249),(1861,572019281995767863),(1862,436896997912944672),(1863,572018182484402234),(1864,11073413173),(1865,6577414194),(1866,126457260597391),(1867,1787969187931750425),(1868,38385424153325907137044505),(1869,631421964071223004235155488940),(1870,549493033964593171),(1871,572024229798355023),(1872,454910296508039221),(1873,4685905389770248912958),(1874,3173168776439746789401),(1875,29140413915141),(1876,119311441272929),(1877,454917444138770437),(1878,463926292795170823),(1879,1787959291387576345),(1880,69826370871355),(1881,69826370838587),(1882,483381),(1883,2324505951910792208401),(1884,40134926082070),(1885,27203708975713964620365856),(1886,360328106927792153),(1887,1013431976446206097),(1888,283753167957860360),(1889,2140070033072419127300),(1890,508942496182009897),(1892,224307956162641),(1893,224306076958796),(1894,7248240693),(1895,1153061708313116735),(1896,69824290562056),(1897,508963389520388169),(1898,70126220505428727356121113),(1899,3763397025106588131334),(1900,7584202829),(1901,1004423124165492876),(1902,108308271325257),(1904,222109872169023),(1905,572019281995808830),(1906,508946893221715985),(1908,553978492522766369),(1909,67627347927078),(1910,4685981958111276490793),(1911,636374026570292702559656329352),(1912,40133852315653),(1913,1787976884513071108),(1914,56631426015279),(1916,47831507476487),(1917,124807321936022),(1918,62128782958640),(1919,567506335982796876),(1920,1153054008711504025),(1922,62127776309296),(1923,4095641094161963606038),(1925,109960826716185),(1926,8523409190181364228249),(1927,69824827506767),(1928,4362559541),(1929,3557064723),(1930,727939572700690847966047551493),(1931,29017540436006924584230928),(1932,33853612680873213182877742),(1933,454896551270400006),(1934,906210194089666827543739220009),(1935,77380144830941916288123055),(1937,1736791),(1938,123616428434603792144596998),(1939,631419546256445735178121560214),(1940,571992889958408224),(1941,508958989997170729),(1942,869299194304921649),(1943,9445881521099196784812),(1944,14905541230836763238432),(1945,15053007084392475664460),(1947,161085299392611),(1948,959370085461532805),(1949,1040457422299799716),(1950,8523364146484884848772),(1951,7248289851),(1954,1148550411634647238),(1956,423386197420032007),(1957,508966136890007593),(1958,1783487578738401321),(1959,26575806542),(1960,328798509677707281),(1961,30226281806193013062418436),(1962,30240126869509),(1963,77380660758732454326886425),(1964,9445881521099398504638),(1965,807160482324201356930176049158),(1966,77380661294669605875671081),(1967,90169886793780),(1968,106113677393944),(1969,1031444175731146949),(1970,436884902144081945),(1971,88512363937800),(1972,30226466282644251840389124),(1973,1126021966459404435),(1974,53332421566486),(1975,69825095983126),(1976,571987392802971689),(1977,571990141984759834),(1978,1040437629076996246),(1979,454896551404675113),(1980,125348016988201),(1981,116011228913830),(1982,900799096821628960),(1983,3800452665382795665449),(1984,91880723694654925293494281),(1985,463922444504735795),(1986,105565935550637),(1987,90170222338100),(1989,436889300727177233),(1990,56629077106735),(1991,314470926154717812563137478702),(1992,1787959290313637892),(1993,463922444773285961),(1994,1035927981531652233),(1995,495452590168531017),(1996,116011094540340),(1997,360328106927661061),(1998,567514580172357686),(2000,117108257234996),(2002,508963389520404559),(2003,436889300391763993),(2005,1062975420302393508),(2006,88859848194340627136561192),(2008,33551454981413505637761079),(2009,900782054391398432),(2010,117112150016204),(2011,114906549305452),(2012,572019281995980887),(2013,7969952807178738925700),(2014,97926681115946059326627910),(2015,2028481149447986733830678185058374),(2016,436896996973273113),(2018,8485894127209840713753),(2019,3800421132488487018521),(2020,7010587004608040738951),(2021,4058747614811174461495),(2023,571992890830880815),(2024,109953914445846),(2026,1080995317645107374),(2027,633902377990552206066352316566),(2028,9408852905719624179910),(2029,9408924972660920164535),(2030,9408970004807829496006),(2032,255033179546539802132117381124),(2034,1013431976379195590),(2035,10133643272),(2036,8191322758108934250504),(2039,216195324652363781),(2041,62129789771824),(2043,1753173),(2044,549710364953505967435875033096),(2045,17593863954439),(2046,79169199546393),(2047,105562780213273),(2049,1013428127752904905),(2051,21103786568223535939442643953273323524),(2052,972894630990487686),(2053,76775054659769705311027350),(2054,9408884439714182652111),(2055,38386900045993434497392686),(2056,110511187370000),(2057,1148550411634647175),(2058,77380144830940816575168676),(2059,224306882265164),(2061,405366852047814702),(2062,117661972742198),(2063,69823436044574058253271172),(2065,4685981958111478079561),(2067,34156139364753440460341306),(2069,572013783632502857),(2070,25994783138088235672387590),(2071,35738289086512),(2072,6107619398),(2075,508967237810921513),(2076,7969952787934600798268),(2078,508962287793905705),(2079,1035942826683719814),(2080,4685909896117984174143),(2081,549710364954037452123342520454),(2082,1148541614467752086),(2083,8523368657784918974599),(2085,69826572566636),(2086,76775645027646455489872070),(2088,62129185398825),(2089,959382182505267252),(2090,77380144857964064479494320),(2092,594283158466672309414565298359),(2093,123709353918617),(2094,9445881515601102069975),(2095,1035932929870848134),(2096,67625804152854),(2097,4685936895723972141081),(2099,572013781216280623),(2100,69826572312624),(2101,1085494519158989007),(2102,7637821338010592051336),(2103,14646962521644095184919),(2104,38387453335714109019439118),(2105,4169428067157797052452),(2106,508942496181952553),(2109,138847336004556071919163742092154506379268),(2110,532377689003484988348226076697),(2111,9445818456958974992544),(2112,105007051874326),(2114,18438148129684525821345796),(2115,567488191557713959),(2116,8302034749398523125920),(2117,4648867770489754763286),(2119,1013430327178879126),(2120,118761551708313),(2122,1031443076219510932),(2124,4685981962508719046702),(2126,2555863417153749640113457493278761),(2129,1153061705292841113),(2130,571991791386419252),(2131,999917329072046233),(2132,77077913371533560258347208),(2134,572024230267854903),(2135,7969930299079092658311),(2137,62129320009796),(2138,1143997876691714056),(2139,4686022487208381456452),(2140,98531217821736868141146180),(2141,8523368657784918950023),(2142,118209782268051),(2143,125908377215123),(2144,14295408774),(2147,123709353959557),(2148,139652204838999),(2149,981872689630249093),(2150,1013431976446263441),(2151,255042852133814457168388366345),(2152,87045352525140980528250889),(2153,1144046262788145343),(2154,123708816695429),(2155,139652339761278),(2156,116561655931021),(2157,10134659209),(2158,9408911456361728368806),(2159,7933050311282242281606),(2161,247727118711201797),(2162,104465886683271),(2163,596759038582136548216446255279),(2164,8302007728900136337558),(2165,463909248687333417),(2166,1013427027905683604),(2167,126458065109079),(2168,123708011634800),(2170,3984902086773780684846),(2171,117110941868084),(2175,314470925711986937148620578848),(2176,4169450606049003782192),(2177,1148544910854865071),(2178,4169401057653721137177),(2180,572024230469304367),(2181,314469716417160383451753824302),(2182,1416263396513154963661489470905409151537987630),(2183,405370700942491694),(2184,120411020501140),(2187,5152326320672602221470503659692038),(2188,106113677205529),(2189,9445746397714998100113),(2191,12953559092),(2192,69826572566629),(2193,97927160843884165750923334),(2195,4685981958109330333718),(2197,14295408692),(2198,102815344263220),(2200,4685968440164495228983),(2201,1153061708313092311),(2202,76775645023141755612676297),(2203,70126220951342271513641092),(2205,1085493419445952713),(2206,7933005263191407755399),(2207,7969898763983680381079),(2209,1639371840973873193),(2210,13429779186394455351349),(2212,216195324518277127),(2213,61026586763311),(2214,4169324478868675223593),(2215,631419243840446817494164095028),(2216,972865490711019572)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed2076c46d01d9 0x107c0534165923e 0x1fc40b08d81087e 0x14ec16c85330ab6) (w 0x247c0ac81650662 0x5640588c33019a 0x29e3e380e7123e 0x3cfc003864103ad)) (q (w 0x1c07688e6800f 0xda41358af106d6 0x1f1c07380a70fe2 0x251443140078fe6) (w 0x22f2053c8230e86 0xc641b08aeb0c1a 0x1f8c3a187ee8163 0x29e18a80a71da6))) (q (q (w 0x219416b858918e9 0x2094099874315fa 0x29e18a80a710d2 0xcd41b18e970e5d) (w 0x39e328872e819b 0x14cc88040ed8ff2 0x3b41b381658d3a 0x1fc418c80cd15e2)) (q (w 0x368407340a7814e 0x1fca066caf106da 0x55c3e38007014e 0x1e7fb83c5195a) (w 0x1f92053c3f30999 0x1e3f487e7000e 0xb3434d8cd32289 0x18f418e88131d42)))) (q (q (q (w 0x29b460640e7800e 0x39c56a88131006 0x39e18e80070c7a 0x3b665682f7000d) (w 0x108c2ff80a9046d 0x2a8c36181ad0d22 0x55e2ad86c90982 0x33a4315831106b1)) (q (w 0x156c36484c32266 0x108c2458d0682d3 0x1b242f086dd202a 0xa06196815684bf) (w 0xbde147836b065e 0x7417b831510e5 0x32b43f185b3035a 0x198a17bc0e7000e))) (q (q (w 0x1f1a181c6050c52 0xc0c21140ed81da 0x98c6e784a304be 0xdac1b481751ffa) (w 0x1b24551832f02d2 0x3e14140425f8ab6 0x39c003825f051e 0x3b417b82d9195a)) (q (w 0xa0635c8ffc84bf 0xcbc14080cd0fe1 0xa3c0ab40cd8ab6 0x156c36480cd1546) (w 0x55e0b58422819b 0x97c18a83190199 0x39c656800701da 0x1fa47fb87e705ee))))) (q (q (q (q (w 0x3361228dfa800f 0x1abc3dc8fff1c89 0x1e00387e481cf 0x1efa076c28b189d) (w 0x27c44fd416b831a 0x28446d88fb684bf 0x14ec20285330d3a 0xa8475a8a69104a)) (q (w 0xa8441142818ab6 0xa2c1a642818502 0x447c076837e85ef 0xa04076c6cd0322) (w 0x1a4c1458d5e8503 0x28b2181c6c306f6 0x1c7c473431180c2 0x24fc3f987f103aa))) (q (q (w 0xc6c88c8303065e 0x1b343e38881062a 0x137c2ad828101da 0xa063f38007154a) (w 0x1b342d683511bdd 0x156c5e4821d0532 0xc4e0038aa50502 0x4440e384a702ad)) (q (w 0x37bc197889b127e 0x1b343ec81911c16 0x156c5e4821d0532 0x17f471243c589be) (w 0x304c3f780110bc2 0x1fc40ea8a691c16 0xc0c1978af1127e 0xc540ce8eb52232)))) (q (q (q (w 0xa9c1e288811166 0x156c5e486cd0626 0x460038aa50502 0x1f9a003c0ed000d) (w 0x1fa455280070022 0x361c4688ad2800f 0x14e434e90268023 0x19e427840ed8a62)) (q (w 0xc4e0c489208503 0x1e3f480071fed 0x314c1fe842b219d 0xf161de847907d2) (w 0x3c407e8bc7001d 0x444465815087db 0x101613a8b0c87e7 0x6a222cd06f027d))) (q (q (w 0x14ec2cc83971c62 0x200c40982cd15aa 0x34321cbc3eb063a 0xe5c00344998d92) (w 0x128e25980de872f 0x231a1cbc3970fc9 0x32ac211908f0222 0x156c2808cd51d7e)) (q (w 0xe5e1cb87e8894f 0x130e75a8c231005 0xdac11e84cd8a72 0x15d618e817b1b0a) (w 0x62c0498a1f15bd 0x3e3457545778a1a 0x3a2d6ceb50592 0x6b46aa46058366)))))) (q (q (q (q (q (w 0x17ae2f58d628c27 0x1f1c2b48905185d 0xe5e1cb8aa5000e 0x18ae299874b221d) (w 0x247c18c827502c9 0xe5c65887f10f6a 0x1f9455280070ab6 0x59424c87f282cb)) (q (w 0x45420b2caa5000e 0x5947fb43978316 0x24c1cb41658fd2 0x93c106450d8a1a) (w 0x24546a342eb85d6 0x141404981890626 0x190e0c884ae8c6f 0x2a94366809d0fd6))) (q (q (w 0x127a003c165000e 0x1c3f44165852e 0x4fc5b18144800f 0xdf413f89ec893f) (w 0x3ad4599437d8322 0x428c3e346519166 0xc82345c6cb0532 0x24d40f3812f1a3e)) (q (w 0x147a38fc5d70b1a 0x1f2a3d0c0070bae 0x249c3f747b1998e 0x1e863f287e70f42) (w 0x1774049850511d9 0x20063e387bf87aa 0x24602a809101d1 0xcd41b184590e5d)))) (q (q (q (w 0x24410981c7127e 0x1f8c44088b3033a 0x1efc40085dd1e22 0x25d479382f48123) (w 0x261c33f80e10f8e 0xf542ee809103ce 0x1c3d087e50f7e 0x278400740919fee)) (q (w 0x348452d8d2f098a 0x3a62808dcb07aa 0x1c3d085dd0fd6 0x3592048c091013a) (w 0x49c1aa89ef177e 0x79c4478df305da 0x2d923d0c6230bb6 0x32a433b895b201a))) (q (q (w 0x1efe50086c90ab6 0x1d2600884790e91 0x200651c867f130d 0xbcc400804f1019) (w 0x28e433f81e706a2 0x44cc48c84229003 0x27da431c6230d96 0x265a447ca390cf6)) (q (w 0x16342eb900d068e 0x12bc40c89451042 0x2ddc35088250322 0x3fdc447855b0d9a) (w 0x231e0038091154a 0x1f5a074c5dd01d1 0x23463ed87cf128a 0x1fcc469c9450fdd))))) (q (q (q (q (w 0x2ddc2eb88ed8fce 0x2a947fb80e90d9a 0x1f1a48cc0070122 0x2eac08b492189be) (w 0x1fcc5f58945076a 0x24fc44d81c70222 0xc5488c8303065e 0xa9c49088810fce)) (q (w 0x1b345bb855b118e 0x2a947fb80e90b5e 0x24648c80070122 0x1a9c21b8cf105ad) (w 0x175c36e85a70b52 0x1d4447d41178b1a 0x42f409982ed001e 0x88a181c2b503ce))) (q (q (w 0x1b7413e86a7225a 0x1d462ed858d18ba 0x22e040808b001d 0x176c14181e30429) (w 0x32940f882228507 0x1b744dc8b3104fa 0x2f142ed858d18ba 0x3dc498881e83e3)) (q (w 0x274443148c78b1a 0xa6436586230bb6 0x2a94074811690c7 0x208248cc0070122) (w 0xc0c4128819128a 0x2a94048891901d2 0x4442e34303800e 0x71c17082e5065e)))) (q (q (q (w 0x844152867b0d02 0x8cc1d6802305aa 0x1a9c21b86030456 0x175c36e85a70b52) (w 0x23b2119c0070b1a 0x3a4181823301d2 0x2a9404880070ab6 0x1d42119c09d0fd6)) (q (w 0x5d40b841f183e2 0xc143648aa10d82 0x2efc7ac843b0616 0x125c4e8895b0cba) (w 0x1efc0f8895d0846 0x188c2ed8a010d92 0x2a9404880070466 0x5d478588d083e3))) (q (q (w 0xd34145832706fe 0x156c0748993022e 0x1b347fb8b771342 0x24455281f10272) (w 0x3ec2003c7e9000e 0x10142b98efd0662 0x5f413a847f1a22 0x9ac75a87348123)) (q (w 0xc740bd8d851ade 0x79c73c822081d3 0xefc02b41f186a2 0x1c9446d896680af) (w 0x14e470e8c3e8467 0x6a42488be084eb 0x1b944598eb50e3a 0x371432843039cc2))))))) (q (q (q (q (q (q (w 0xc16779889b16ba 0x2034022804f0641 0x79c2c685d71506 0xeb621b8cf08617) (w 0xd5447d8bbf1c9d 0x176c15a81e705da 0xd5c62b8e2286ab 0x3f541744405843a)) (q (w 0x101417982ef0d8e 0xed46b886c285d3 0x364c7ae832f0222 0xf046be443b9c82) (w 0xba633d82e88923 0x13dc33c83b515fd 0x9640fa45c789e6 0x7d63d786c705ea))) (q (q (w 0x7d43f2832f20e9 0x1f2409786790d02 0x2a942ad87e31ac6 0x7d655284df000e) (w 0x1a8418e85ad20e9 0x1eca12cc0070fca 0x5043eb87cf0bda 0x2b6c6b0465d925e)) (q (w 0x190c32e46c18332 0x4445ac8d570d82 0xd443498fd70d8a 0x1b3482e855b13ee) (w 0x7d412c8e85154a 0x1f920fac7e3000e 0x10ec3668259998e 0x1c552855b03ea)))) (q (q (q (w 0x190e08885c683eb 0x3fdc3f881f50fe5 0x1741dd83fc83eb 0x7f4459405d88da) (w 0x36e41f0800e8777 0x108c34884231ed6 0x1b060708c3e8cbb 0x3ae44ea81132109)) (q (w 0x343c86a84228f5f 0x23462818f0d025e 0x234446dc2590fc5 0x7d42818de709be) (w 0x1f9a0facaa50ab6 0x2bac658824113aa 0x2bb43e38ffd1bc2 0x1a84138831d20ea))) (q (q (w 0x3f42468c0070ab6 0x1b342b48705095e 0xd447eb87c70222 0x23443f187e50d9a) (w 0x7d40038aa50ab6 0x3d32476ccc711a3 0x1ebe75c87af15ba 0x3ad43d784a71051)) (q (w 0x1f3440388811d4e 0x3ad43d744a7854e 0x1f9c4408ea71233 0x1b3438284af0f8e) (w 0x234415388ed094e 0x2a942b4800703ea 0x7d604e87eb0fe6 0x233401b83010791))))) (q (q (q (q (w 0x2f4454481a30e02 0x41cc72181d10b12 0xde13887f10fde 0xb9c703832f14f9) (w 0xabc7a9430183a2 0x18c02c813d05ca 0x129e0e88e4313aa 0x18340098e770c55)) (q (w 0x9c431290731c86 0x233609c87e4895f 0x12ba468c01d0fc5 0xb52257cec50632) (w 0x129a084c109150e 0x129e13884af186a 0xadc5d28d830d7d 0x1a7431546bf8cf6))) (q (q (w 0x9c43fc8aed0632 0x25e04b82508c57 0x19e434889eb0845 0x18bc56486c684a3) (w 0x20c04f865511fe 0x140c86a82510ab6 0x372c246842284a3 0x2a942f587e2891b)) (q (w 0xed47ee48ed83ea 0x4442ad8ca10602 0x12ba2e3c55b0b8e 0x1f9c3f2827102c2) (w 0x1c47681390fe2 0x17b43f7416183ea 0x1f9c12887b51556 0x1c09c81610fca)))) (q (q (q (w 0x7d407f8e11001e 0x2a9468a855b0a06 0x335c7d58fd882c3 0x6fc443802f076a) (w 0x1fc401b81d10746 0x1f9424683eb09ba 0x335461680890222 0x3fc708800f02c2)) (q (w 0x4e409d855b000e 0x2a9428188ed1a2a 0xbe552818b03ea 0x156c31683db1141) (w 0x3561a680d4806f 0x5862808cd50919 0x1fc41b680b115d9 0x1a8413887e3003a))) (q (q (w 0x1f92058c00703ea 0x7d405887e30566 0x234c3f340b1954a 0x7d405887e301ee) (w 0x372c6a4857c84a3 0x156c05882510a02 0x2b6c3d940b1954a 0x1b0c1bd85ed0d26)) (q (w 0x2d6c769832f0fae 0x1c2ad87d90f9e 0xbc3e342518d9a 0x9c40378e048567) (w 0x123615980070162 0x21040e88349094d 0x156c0fa862b091a 0xacc55280070162)))))) (q (q (q (q (q (w 0x2c9c4ea43498fca 0x1fc43f381d116b6 0xd2488f82510d9a 0x1c058802f03ea) (w 0x171c3f84251954a 0x2a9405882510a02 0x29c1044251800e 0xb3c303819d19ea)) (q (w 0x19e434084ad0d8e 0x2bf430040a784e2 0x67456c85d08693 0x1a0405382cf0d6a) (w 0x446c32e40a784e2 0x373201bc55b006e 0x5041f08111014e 0x156c52882d715fa))) (q (q (w 0x9c473f819d00de 0xc545708ec4814f 0x7d403789d5014e 0x9c41288aa50162) (w 0x3e646e640a7800e 0x2bf40a083e10222 0x18bc767448d85ae 0x123418a88ff1d8a)) (q (w 0x1bc73f80a7033a 0x156c0fa82710fce 0xacc0038251154a 0x123615b896e814f) (w 0x23f2053c0a70fc9 0x129e1398a610bda 0x2834171838b1219 0xcbc32a80370222)))) (q (q (q (w 0x1f3c25387b313b6 0x2012257d11f0d9a 0x27545c6864b0bde 0x9ce139847d0bda) (w 0x1ed432a8fe7006d 0x447c366806f04e6 0x1b3406a84af0fce 0x2c4017855b014e)) (q (w 0x7d45528251000e 0x944552855b02c2 0x63c4978144806f 0xbc01b87c702ea) (w 0x2baa017c007154a 0xdb418c81591d6e 0x201c0ba86a115da 0xacc01b818f04ba))) (q (q (w 0x20ca053c007154a 0x171c01b81750c56 0x1c552802f0a02 0x25d427b40a7814e) (w 0x156c15980a707aa 0xbc280803702ea 0x2a9401b8191154a 0x190c180402f8fe6)) (q (w 0xdc1da8280806f 0x110415f40379eba 0x29e03783891612 0x1124058c2ad11cd) (w 0xd9431290eb05c2 0x7444ea82651626 0x58688f834881ab 0x33d2017c02f1fed))))) (q (q (q (q (w 0x1bc23683fd0892 0xbe01787e883eb 0x101456d89fb0169 0x64c45d867b0576) (w 0x17cc6c690f484a3 0x14c4710425d9aea 0x1b62140c4791ba2 0x1d64371858b1a0a)) (q (w 0x814134819f0732 0x1bc14089b113aa 0x371a140c3bf077a 0xa042fa8ecd0c92) (w 0x260c75e8b95077a 0x3872140c47900de 0x3dfc6298f4b085a 0x4c6fc896708f2))) (q (q (w 0x28dc8398e431b76 0x1ea159c27103a2 0x36ec009817d08fe 0x28dc8398e430566) (w 0x441203dc27103a2 0xab459042b382f6 0x81a15fc2e705ca 0xc0616f8ef31fde)) (q (w 0x369a1a4cefd0aa1 0xd24730440580c6 0x1e2c19882711d86 0x15e437243498a22) (w 0x14441a48dbb040e 0x10145068271080a 0x741b643498236 0x3394103442da0ea)))) (q (q (q (w 0x1b2c780444185ce 0x1bda224c8330fb2 0x14ec61144af825e 0x27241b745518d3e) (w 0x80c0ce82ce8b17 0xc7418c8aeb0482 0x1c350858b062a 0x1a4421184970cf6)) (q (w 0x1304364855b0d86 0x3fdc0178aa5065e 0x180670587cc8b8f 0x17e43cc874d0685) (w 0xd0e212863d0d3e 0x44ec53390d9148d 0x17fc33b8821102e 0xbc36486008c4b))) (q (q (w 0x20c489d88288c57 0x1f24315806f21e2 0x80c103819d0c4a 0xc5417c83410482) (w 0x19e433b86a10686 0x1b0c34884230d0a 0x1b242ad8aa30982 0xbc31e87eb065e)) (q (w 0x1c55285c7013a 0x10f40dc83b08683 0x199c14982290f1a 0x17fc24b8c9d1a02) (w 0x108c00383410b22 0x188c26086c30d22 0x1b242ad8aa30d8a 0x27401787eb065e)))))))) (q (q (q (q (q (q (q (w 0x29ea0dccaa50b8e 0x327416781bb12f6 0x162c18a831d092e 0x19ec3488423092e) (w 0x1b242ad8aa30d86 0xcbc3f5802f0982 0x5d475786008453 0x15ec2c0879d0a06)) (q (w 0x109431e869f0bf2 0x6ec1674341892e 0xd0e41988310876 0xc541a1829306ed) (w 0x1a1433d80070682 0x1a4421186c50c46 0x156c55184c10d86 0xbc364809d0fd6))) (q (q (w 0x2b9c70588328683 0x1b143118607000e 0x156c36186910846 0x1304364809d0fd6) (w 0x8a41a0c341005e 0xcbc552809d0372 0xda418e88d08373 0xd1c3f2422986da)) (q (w 0x8a60dc82290d42 0xd0e16290131439 0xec62ad86c90ca5 0x373c1d8816902ad) (w 0x1b241b68175003a 0x40bc2ad835f005e 0x55e7fb81b9154a 0x20a20b4c55b07f1)))) (q (q (q (w 0x1b24073c49901ce 0x5a43158e0b0ab6 0xbc2ad86c90762 0x55c04e87eb02d3) (w 0x1b241fc43b1954a 0x39c3e643f98ab6 0x27fa073c55b0d92 0x39c1a683530526)) (q (w 0x39e01786c907f2 0xec2149c1570fc9 0xd4c2e442298452 0x2804149834d151e) (w 0x2d6c1a087f10c46 0x55c3f5822905b2 0x1c04e8aa50d92 0x74a0abc1b9005e))) (q (q (w 0x3c442a8879b0cd2 0x6e618e881304ca 0x17220e9cf910e5d 0x87436486231402) (w 0x1b2435787ba8453 0xa4e552855b005e 0xa4c0dc86af0f85 0x9bc01786c90c7a)) (q (w 0x1c552855b02ae 0x6e6552802f0932 0x156c36486af0f6d 0x28458987b28683) (w 0x1242f5832d046e 0x16cc2fe855b1246 0x1b2413781b90682 0x2a94017815704c6))))) (q (q (q (q (w 0x9bc1494049800e 0x1240dcc157000e 0x16cc36485fd18fe 0x2a94003826f0682) (w 0x1fbc017815704c6 0x29c35c87b28093 0x9bc2b4802f0c7a 0x29e0038aa502ae)) (q (w 0x17ac05384990371 0x9bc0178c210682 0x2a942ad8157000e 0x29c3f340498092) (w 0x1fbc61083410bd6 0x98c4d9800704de 0x1efc2e9855b02ae 0x126024802f154a))) (q (q (w 0x362428180370f85 0x156c003802f0d92 0xcc41dc88e6806f 0x9943ec8b5b1eba) (w 0x3543f840a78ab6 0xdc01786c9014e 0x55c003826f0092 0xbc24c87e7154a)) (q (w 0x2b2c0e14037954a 0x307434f8315059e 0x108c24b86630be2 0x257c12a85d107b6) (w 0x174c33b867b0d0a 0x280465482290d8a 0x98c01b86230f7e 0x55c003802f0d92)))) (q (q (q (w 0x12416c8aa50ab6 0x39c0b440079fee 0x2a94003809d0fd6 0x99454d40078fd2) (w 0x1260bd8d85006f 0x3db43b585451a55 0xcd4288872f0602 0x271465f85390632)) (q (w 0x4202053c17d04de 0x12f460f84f30222 0x42543f740d5800e 0x1c46d88e481cf) (w 0x303c7f08c9882af 0x5ec18b90e3054e 0x1ac5b941699102 0x30141c08a728373))) (q (q (w 0x1e4042800e8453 0x55e0ab87c6810b 0xd8428880050dc9 0xcbc36286071bfa) (w 0x30fc29f8c610ff2 0x8a42a9423782f6 0x8a628d84dd0a72 0x119413583190e5d)) (q (w 0x9565788f651cea 0x111c149c75f1f79 0x19142a985110be6 0xcbc36286070a72) (w 0x14fc7fc87e304aa 0x1a8423c8c3f0a36 0x1c25e84dd0996 0x1fcc0ab817b0dae)))))) (q (q (q (q (q (w 0x55e3f287ed0fce 0xe6c27e84bd09a5 0x221436b905d0846 0x1f1a0abc00702ae) (w 0xc0600382559bb2 0x1f3a1a0c4ff1445 0x55a1a9c7db0d82 0x4040a943b18602)) (q (w 0x312427f812f18ca 0x14fc1a983f9800e 0xfe43ea81570762 0xc74752435382ae) (w 0xec63f3817b09ba 0x4cc6398a851329 0x1b5c00383b1056a 0x3eca1d8c35302ae))) (q (q (w 0xfe63f9817b0a7e 0x1f943f683530762 0xec664f8b5886a7 0x13f45e1900909b5) (w 0x4174211839b097a 0x55c1a988850dae 0xcc43f14157800e 0x14c411e853911ae)) (q (w 0xd4e18e896106d6 0x10fc1a989bb1a89 0x40fc09483e5001e 0x429c2798cc51d2a) (w 0x1ec400384bd09fe 0x125e47287c6887b 0x1f943f68007087a 0x5400281b8887b)))) (q (q (q (w 0x162358c051ff2 0x3b342cc8b9f04f5 0x20645758575058e 0x5ec4b08d33047a) (w 0x1fb431e86a1198e 0x13e20dcc43d02ae 0x84224cce81009a 0x3df22bac6dd0bc2)) (q (w 0x15d428c80790aa6 0x44b41d28bbf0846 0x1a8436e85e11cf6 0x1606003912b0fce) (w 0x16245b885311d75 0x5ec2c5c539180e 0x107c24c85808b67 0xe9425e84dd0846))) (q (q (w 0xe9636e80070bc2 0x13e402680410ae9 0x59c46a441f87ba 0x87437a80cf01a6) (w 0x7dc82f8257091e 0x15403585750f6a 0x2efc1d2841f028a 0x16cc3f786dd225a)) (q (w 0x12f43f385392256 0x1fc40bd80070276 0x6e421e81570fc6 0x249441040cf8fda) (w 0x2dd468a8a55001e 0x12f45a788250f96 0x1c18e888109f6 0x20c20b3c00704aa))))) (q (q (q (q (w 0x135c1c083ab2166 0x205c44d832f0d8e 0x312468a8a55001e 0x59c41a88330f9a) (w 0x117c8228111169e 0x3f9427d84bd1a12 0xad450d4167800e 0x59c5e541b996b2)) (q (w 0x12f40ab84fb169e 0x21c1894167800e 0xe9627f8e5703ef 0x107e4408eb501d9) (w 0x10f64f78313001d 0x1f1c00384bd0749 0x77c86e416782ce 0x135a1d2c43513f6))) (q (q (w 0xbbc2778b590216 0x262c36383810cf6 0x3a6a21ac3b508be 0x13be145827f069a) (w 0xf9474080451ce5 0x12640208e7287cb 0x30aa24cc3e509f2 0x98c14b8dfd0136)) (q (w 0x13402380411ce6 0x1c25e83dd09f2 0x26e3668372809b 0xad42898acb0585) (w 0x220418e89848587 0x1a843f1889b133e 0x1c0ab90450222 0x26bc81c87c086e7)))) (q (q (q (w 0xc743a790cd0216 0x1f9c08884fb0fca 0x59c1b98b590fe6 0x34247f28455208a) (w 0x55c00384fb097a 0xdce00381570dbe 0x26da1eecb230591 0x107a023c0470082)) (q (w 0x1fb43f8841f88f2 0x144e3f387f30fc6 0x1b3460f80d5068d 0x1c350851309f6) (w 0x2141d2451386e6 0x332458787b51636 0x145c08887ed08f2 0x59c09d852909de))) (q (q (w 0xdcc28988a706a2 0x21404f906c874b 0x44466487b5052e 0x10d454584f9001e) (w 0xd440b38007097a 0xe942898373114e 0xba617482ee810b 0x1f9c3f980850fd9)) (q (w 0x229c174813107ce 0x4ec003851306a2 0x1fba042c37302ce 0xc540ce86dd1276) (w 0x3ec15c88df05a6 0xf9424c904285d3 0xbbe00384bd09de 0x2f9c22f83271669))))))) (q (q (q (q (q (q (w 0x43c0d984f905ae 0xbbc026800f026a 0x59c09d84bd05d2 0x1c1b980850136) (w 0xdcc042809b0fda 0x21416187f3000e 0x108a026c7e706e6 0x18dc488813511e6)) (q (w 0x2d44003888509fa 0x55c25e84fd198a 0xec4026800710ea 0x1c02684fd16a2) (w 0x2160bc8e44809b 0xcbc1c084d71749 0x1c3f1889b1316 0x207a04dc7e70fe6))) (q (q (w 0x44404d882f198e 0x379c27983b5020a 0x2f4c25e84ff214e 0x2baa04dc007009a) (w 0xc746c2826b1e22 0x1a8441288171a66 0x8da0b3c09b0f8e 0x8de008817b1116)) (q (w 0x2bc449f8ab50e91 0x1b5c11b87e48587 0xcc400288d685df 0xc7411e85310a72) (w 0x20d4633817b1a66 0xbbe00384bd05de 0xbbc193ccc71051 0x1c5e987c702ce)))) (q (q (q (w 0x26e3f6809b009a 0x1c27f81f71bcd 0x266a0b3c09b009a 0xff20fbc5d71ec6) (w 0x363439c8c3f1f02 0x452c741872b089a 0x17cc5f08ecd0c8a 0x71c37642ef88f2)) (q (w 0x44444d899f065e 0x12f431683db09f2 0x8f41ee4373800e 0x1a8436386070c96) (w 0xcbc23c82a706be 0x7dc3f743a58586 0x1a4433b804d000e 0xd7c35083a505de))) (q (q (w 0x1f9c02685af06e6 0x1fcc026800717a6 0x59c04d87e30f8e 0x331c3e6409b8fda) (w 0x134c218857a82cf 0xcbc46d86cd1ab2 0x12f427d87e31136 0x26c8228111009a)) (q (w 0x1c12a809b800e 0xbd41f088f683ef 0x9560f38b5909f2 0x1a140db8a210fdd) (w 0xc741978ba504aa 0x7dc02684bd1a66 0x1fcc3f2809b000e 0x8c5c441f78fda))))) (q (q (q (q (w 0xa2c0d7820d003e 0x437433f862f128e 0x7dc1a88a3904aa 0x26c02681e7097a) (w 0x42c81c401f800e 0x6dc3f9831d0fde 0x41145ac888f0fca 0x13404d801f09f6)) (q (w 0x6cc642401f800e 0x1afc3e384ff1bce 0x7c36b8007009a 0x30fa011c01f06b6) (w 0x1fcc00386a10452 0x4ec07087ed0fce 0x7c0268bd30137 0x8e3f280070046))) (q (q (w 0x37ac0f483e1229d 0x44ac5d681ad05a2 0x1c25e8bf5223e 0x8e011801f009a) (w 0x6e20f4cedd0aa5 0x42f467d800f021e 0x2f2a0dcc1e70266 0x8c25e84fb169e)) (q (w 0x1c026801f0372 0x8e06787e4803f 0x244447088f31699 0x13c4026c4fd193e) (w 0x12f401180cf89fa 0x2c3c4d44023800e 0x428c3e38f8b0f6a 0x6e61da86cb0532)))) (q (q (q (w 0x17fc0548e91148d 0x1b1434886290846 0x44444d832f0d86 0x1f8c3f381b909f2) (w 0x1b2c00384bd0656 0x1fb4067801f1792 0x6e600384bd0046 0xcbc0e38bc10b95)) (q (w 0x13cc08882e3133e 0xa9c00384bd09fe 0xd4c19a800483ef 0x5ec18e8d3306de) (w 0x7dc3e387e50fce 0x188c31e84bd0fc6 0x2f4c00f88630bb6 0x6e60dc87ed000e))) (q (q (w 0x2fd2114cadd133d 0x7c0118bc9035a 0x257a011c0070372 0x188c5d28bc104fa) (w 0xb5433d8ba484ab 0xcb60d68f85065a 0x18121a9c497000d 0xf84111912d01de)) (q (w 0x4446ce84f90472 0xcbc09f836d15e2 0x218c31e84bd04aa 0xcb4003912b003e) (w 0x514895806500d6 0x1f943f380e11116 0x239443187e306a6 0x7c0dc802317a6)))))) (q (q (q (q (q (w 0x59c3e54023800e 0x154c5f2827a82cf 0x12f435084dd000a 0x8f400f863d000e) (w 0xc74298836f06d6 0x1c6ec87c70a72 0x1c6ec80e10fce 0x2ecc76640058046)) (q (w 0xd4419583768373 0x1f9414c86cb1792 0x1fb4011801f000a 0x1600384bd019e) (w 0xf7c16981b316b1 0x2d5409982b5150a 0x7c0038023000a 0x8e2ed87be800b))) (q (q (w 0x13ec0118abb1a11 0x12f400f800510ea 0x1b5c06a4005800e 0x7e00384ff0fc6) (w 0x4a40078a9f0625 0x12f427f8cc509e6 0x429c0268007003e 0x5ec576401f800e)) (q (w 0x209440b8023863a 0x210411b883281ab 0x59c06a843b10d2 0x10ec42e40d5800a) (w 0x7c36b80d5103e 0xed47f440d5800a 0x1f2c0b3c98300de 0x8de25e88251032)))) (q (q (q (w 0x11e48a68b230f45 0x1f643e78e410922 0x107c3f342558fb6 0x9ec0b3884084f7) (w 0x9ee0028007097a 0x3684609879d2285 0x1bc103811315ba 0x21a442181d11b26)) (q (w 0xa9c12a8ea704f6 0x1400386a1046e 0x7c06a87ed06be 0x7e00384bd019e) (w 0x35641290511041 0x20fc6fe81ff1301 0x7dc30387f320a2 0x429c1da80d5133e))) (q (q (w 0x17bc25e84f30222 0x13fc6f381051396 0x1c00f8bd3000a 0x216c828885e81ab) (w 0x379c08289cb01aa 0x7c002800709fe 0x1c25e81670f8e 0x1c5e987e7000a)) (q (w 0x7e3f687f3003e 0xc043f384bd02cd 0x1fcc0028007003e 0x1fb400384bd019e) (w 0x3563ac88f8803f 0x4a4007810509a9 0x13fc25e8cc509e6 0x12ac3eb4167800e))))) (q (q (q (q (w 0x10ec3ec8b830686 0x1f2c66387cd0d96 0x59e00f800502ce 0x7de3f28fa70009) (w 0x8de0fb83271031 0x143f1843b0fe1 0x3de43f142558d96 0x1412a8b830686)) (q (w 0x33c00f8167046e 0x1f1a0b3c007097a 0x1c0b38dd903ee 0x26440b841f78fce) (w 0x87c0b1832b0152 0x14a43f387c700de 0x1b1434886290846 0x2f241a884851706))) (q (q (w 0x7c00281f70d96 0x33c0b380071bb2 0x7e3f68007097a 0x1a054c01d1625) (w 0x2e643e3801f11ca 0x1fb400f800509ba 0x1b243a98816803f 0x41445858825063a)) (q (w 0x3c08289cb1042 0x12f45a787cb1a2a 0x7f406a40cf89f6 0x308467b8be9033e) (w 0x3f941da87e50996 0x444067889b133e 0x1400f8007208a 0x13540728134819f)))) (q (q (q (w 0x12f45a780cf09be 0x1c00f904509f6 0x411408880051d72 0x1c36f8007003e) (w 0x7c43a87e7003e 0x15f2067c301000e 0x50c5c6817508d2 0x13ec00280cf00de)) (q (w 0x3f941da90450222 0x21d43f3801f000e 0xd02002c007003e 0x2e2200fc12f14de) (w 0x331c3f140cf9ec6 0x250c10c891281ab 0x1c27f880b09fe 0x1f1c00285610abe))) (q (q (w 0x32443f740e591b6 0x3ac34987f105de 0x3ad40b881f901da 0x14c05789fb1102) (w 0xd7c3508079152a 0x304a029c29708f2 0x17cc17782391d9a 0xc1c3f789fb01ae)) (q (w 0xd7c35080cf17fa 0x1fcc0088175054e 0x236c6e487b50146 0x14fc00387e3184a) (w 0x15842af842301ca 0xf843f840eb800a 0x3ad402380ed00a6 0x28c07590c11102))))))))) (q (q (q (q (q (q (q (q (w 0x1fcc3da8479052e 0x108c25e8dc902ea 0x236c1f585610abe 0x1c2ad87e3184a) (w 0x1fb407280050a7e 0x2da023c0050ab6 0x14e01f80d11586 0x2de002855b0fd9)) (q (w 0xa6458780a300a5 0x30943da849b0d96 0x236c02380b701ca 0x15842af84230a7e) (w 0x42f480f4047800a 0x13fc09781e719ba 0x1c25e87c702ae 0x42f2029c0050ab6))) (q (q (w 0x59418389fb03be 0x7c3e340b78146 0xfac003805306a2 0xfe43f2401f808e) (w 0x14e002801f07d6 0x34418389d32179 0x11a414b80a3031a 0x430461285730f8a)) (q (w 0x157c211853f187e 0x229c00380050ac2 0x1ed486080b681cb 0xd44072817502f2) (w 0x108c0038053114e 0x11c00285610abe 0x142ad87ed003e 0x1f1c27f9090803f)))) (q (q (q (w 0x2de0038053897a 0x14c411e846b0e79 0x3847b2836f0ae6 0x10942ad87e5063a) (w 0x18f42b0855f0846 0x14fc612813b003e 0x156c3f680b7000a 0x97c1bb40e5800a)) (q (w 0x3941a882990d96 0x1f9200fc047003e 0xfac2ad87c70136 0x1c002801f11ca) (w 0x26e2ed8c18808f 0x396003801f092d 0x26c3f88c071d75 0x11ac14d8a73086e))) (q (q (w 0x15cc7be853108d2 0x1f943f187ef01c2 0xfac212855b0a7e 0x7c023899911ca) (w 0x142b0855f0846 0x43c007409b800e 0x1bdc4f881310612 0x163c6db86bb0d66)) (q (w 0x266404d813306aa 0x157c21184bd008e 0x1c00f80050ac2 0x11e002855b0fda) (w 0xba43da912b19a1 0x1fcc61f817502f2 0x157c211853f01ca 0x7c00380050ac2))))) (q (q (q (q (w 0x283c88c868a8137 0x1fb400f80470136 0x39a00fc0050ab6 0x1f943f98c930202) (w 0x157c211800709fe 0x11e00f80050ac2 0x26e3e38af91b91 0x11e002853f008e)) (q (w 0x1c02388e50135 0x333a023c0050a7e 0x26e75a847901da 0xc540b889bf1b65) (w 0x26c3f8858d0b56 0x26e25e80cf01f2 0x14c404d825d0fdd 0x2b4c0518b0f0702))) (q (q (w 0x30943f987b51306 0x14fc00380b700de 0x15842af8423084a 0x11e023801f000a) (w 0x11c5cc8007092e 0x432a023c01f09ba 0x28c01f809717fe 0x1ed424d829d08ce)) (q (w 0x4ec211817515f2 0x11c05b8c251626 0x142af85610a7e 0x156c3f6801f07d6) (w 0x24c292401f800a 0x7c3f3403f864a 0x44402684f4808f 0x13f405b84bd027e)))) (q (q (q (w 0x2fda023c007008e 0x1341239009092a 0x1f9c3da84fd0736 0x15842af842302f2) (w 0x1400380b7008e 0x142ad87ed003e 0x174200fc7f5000b 0x242c33f84f908c6)) (q (w 0xf6c09781e71c7a 0x2e8485e89ee808f 0x192a026c5db03ce 0x25e19786a91e5a) (w 0x3dcc44980d90e91 0xe419b868f062e 0x26e1538ced129e 0x2e7419d86090585))) (q (q (w 0x1aac77486b08147 0x33d47ce9074816f 0x39638a841a81b3 0x3a7c30a83b91425) (w 0x3ae5608c2281cf 0x41630882691bf9 0x2ecc3af8399216d 0xb1c560879f033e)) (q (w 0xaa4766831b2286 0x4d629885390d0e 0x2ed20abc12f0f8d 0x175c2d34163847e) (w 0x5c60ca8ab882cf 0x219a0fbc26d0c95 0xe620fcc8270956 0x36cc0b642198036)))))) (q (q (q (q (q (w 0x63479c809f0646 0x3222005c10b0016 0x10e20b6c5550ab2 0x172c1ed800f1a72) (w 0x79c4c38935217a 0xe2c7cd418d8b1a 0x6362eb818c846f 0x426211fc3b90a9d)) (q (w 0x1b3c83f42558c22 0x140c367856284bb 0x90c6e8907084bf 0xc6c397427b867a) (w 0x140444e90e88537 0xbbe1ea8d5085d3 0x83207ac0f513dd 0xa8c1f0815301c6))) (q (q (w 0x2240e040e393de 0x7062ef839d0eea 0x2fc2151c31b0e4d 0x176420e88b90912) (w 0x7343fb82068603 0x44c4e18af0860f 0x2f6c2378b148613 0x3e5410b43138a86)) (q (w 0x18c45f14327841e 0x79c06285cb043a 0x1e8a10ec58d0bae 0x202417e432d9df2) (w 0x27e21a0c54b10f2 0x7121a9c11b054e 0xd5651c82bd0116 0x17c40b3c58d02cd)))) (q (q (q (w 0x79c2eb85ca86e7 0x396c609438b8b1a 0x1b3c78f8dee8737 0x17e02f86e4873b) (w 0x172c33e84031bc9 0xc9431181e71a16 0x448c3058938874b 0x35ea1d8c64d0c96)) (q (w 0x286419043dd8a16 0xf962ed81e705e2 0xe9a1f3cef31419 0x49c4f743a78d9a) (w 0x245c5af88b6824f 0x14240c584210056 0x180a015c10120b6 0xfe610b85a70516))) (q (q (w 0x20d441990231051 0x43d415188808807 0x11e458a85430a92 0x2bd2151ca4b1c12) (w 0x46c4b18ae31eda 0x10762a38dab054e 0x1ed220fc6b70f95 0xa443344218d7a)) (q (w 0xb6c3d14431908a 0x13043148a56886b 0x10ee2b58fbe8873 0x119e2a08545182d) (w 0x2cca242c6872289 0xdcc7434491867a 0x16643b68c0a86e7 0x1a1c29c85310b2a))))) (q (q (q (q (w 0x125649b82a71d0e 0xb0c00880a30921 0x28e15382cb0fe6 0x1194172803d11f1) (w 0x1cbc3ae896715ba 0x1fb405187f485cb 0x8a676b82288147 0x1a1c18d84c90536)) (q (w 0x1246153877f1b1e 0x8f46fe44978146 0x21b41618b232296 0x8a439742c3892e) (w 0xb0c24888608453 0x452c13d40a38146 0x38643b5427b854e 0x17cc39985390a62))) (q (q (w 0x1f1a161c6870636 0x8a2051c8810146 0x8f419884979116 0x1266871836f06d6) (w 0x2c0c24dcab51dad 0x5ec19b894f11ea 0x222c3fc822889a7 0x126418b84d310da)) (q (w 0x218218bc17b21c6 0x126a18bc3171a36 0xcdc04d894f04f6 0x1f6c3ea87dd08f2) (w 0x1fca04dc0a3062e 0x412a051c7f50546 0x9ee30488810d3a 0x26c051885f10c2)))) (q (q (q (w 0x28e1898a4a8137 0x5041fe8a750249 0xaac37084650a8e 0xbf437f84790592) (w 0x1aaa151cde10e5e 0x4422189c60f0a92 0xc5e23c82a31312 0x2424716901b2171)) (q (w 0xc6c14d82fd0eca 0x11e418b86110c1e 0x230488482fc8933 0xc5c24c8eb30d0e) (w 0xc5e04d87f308f2 0x42e210ec18d0439 0x43fc2a487670856 0x11e47448c3f1e62))) (q (q (w 0x14fc7fc449982f6 0x12643f9449b984a 0xa8a18bc7f5062e 0x3362151c479113e) (w 0x227c1518eb305fa 0xa8e3f984790c12 0x30fc3c9842f21fd 0xa8c3f9817b0c12)) (q (w 0x1fb404d83170fea 0x2464440409b8f8e 0x30fa151c09b0022 0x1f8a18bc47920fa) (w 0x41463842a38546 0x12642a1829e8933 0xa8c16c87091802 0x26c082806f1306))))))) (q (q (q (q (q (q (w 0x26c7d387f30fea 0xe43d1409b8fda 0x3b041c8410593aa 0x7d4473429f84d2) (w 0x3ad4395870f030a 0xa8e0378687053e 0x86204dc09b0f8d 0x43d485c82c70be6)) (q (w 0x14dc3ae87650e66 0x2f745ed85430a8e 0x86623c8539187e 0x126666484e51f15) (w 0x26c0028cb5027d 0x135e1a9888089a7 0x134c0bd87eb0fc6 0x134e04d80050d42))) (q (q (w 0x279a26fc0050fd5 0x43742e084ef8656 0x200433f82bb02ca 0x1ed40f383511472) (w 0x3a424c87f10fca 0x1461f853f09be 0x3a626983eb0136 0x59409b804f09dd)) (q (w 0x79c33f82bb057a 0x1ed41a88a3914de 0x5ec0bc87e50fe2 0x26c00284d301d2) (w 0xc24172404f8fe6 0x453400882a71102 0xa0440e40e988f2 0xa043f540e981d2)))) (q (q (q (w 0x5ec75a80e905b2 0x132c35090511626 0x13c04d8005005e 0xefc0cf8f24809f) (w 0x14c41fe8c6d0836 0x2e542b685710a72 0x1fca074cb1300de 0x15041e2404f809e)) (q (w 0x143f587f31a86 0x3bc2027c04f0136 0x1fb204dc003024a 0x11b45c6404f809e) (w 0x12d431f4137876e 0x16d46458889189a 0xa061de811b1c56 0xc0a027c04f0f8d))) (q (q (w 0x1c440bf80570ada 0x15e23c8011060a 0x1c3c78e85f50e81 0x3ef215dc70d0efa) (w 0xaec20a82e5876e 0x1ff215dc70f0eb6 0x3da43ae8b6b1192 0x543b7876b0762)) (q (w 0x1cc42d2430387fa 0xc262c685d70716 0x438c2648eb50451 0x1ed21d8c6871116) (w 0x42ec06b800f0016 0x1940888ae91476 0x39140a2813f00b6 0x15f2005c4fb097a))))) (q (q (q (q (w 0x442445884690a7e 0x1fc21e2c6870c22 0x2e3fa83b10016 0x247c27d8cbb0f69) (w 0x2c3f286d3063a 0x361c18881848017 0x1dfc39982290e26 0x1fd434384c91d6a)) (q (w 0xed47f244158ad2 0x21e40c2853f13ba 0x15a439982fd0e26 0x10540ba83c51d6a) (w 0xf163fa84fb0016 0x3ff220ac77f0451 0xf141af86d31976 0x2e3f5800b09f6))) (q (q (w 0x12cc0d48f370ce9 0x19457482ab1e26 0x251409f814500b6 0x2c1d887e90d0e) (w 0x87441343b1809e 0x175c6ad851f0fca 0x25140a2886700ca 0xfac1d8886b109e)) (q (w 0x239a1d8c04f0016 0x11f44ee91091802 0x22c21e2ceb50d0e 0x2ce430890691382) (w 0xf140c2870f052a 0x2c3f486870a76 0x11a602785690762 0xd9419990691b7d)))) (q (q (q (w 0x11a418e80c705b6 0x11a61d8804f0016 0x14cc0c2846d01c9 0x356c6c38311046e) (w 0x147c41b821d104e 0x14ec4a288670bae 0xec4234886b109e 0x13c005856907d6)) (q (w 0x39675a81d28017 0x1fba0e9c2a71d4e 0x3ae40888a3b02da 0x5b6005804f20a2) (w 0x15a43f483c50545 0x1ebc440421d809e 0x61211bceb51eaa 0x1ccc575871320ea))) (q (q (w 0x1a6c1558e5c8547 0x11b45748f4f15a2 0x27540cf8dd10072 0x9cc15182691cfe) (w 0x3ad44a2853b07d6 0x21ac42790b5046e 0x15a4589816d043a 0x2e005806f009e)) (q (w 0x614138831d0209 0x3ad40a087330e26 0x2c3f5410580de 0x378459982cc8017) (w 0x3b8c346823e82db 0x8763048337215a 0x8de2dc84cf0b75 0x19a416483631125)))))) (q (q (q (q (q (w 0x1e2c10e82370ce2 0x182475880b70e66 0x8760ef82ec816f 0xbf444f83f10889) (w 0x514752831d04f6 0x6a211fccd91d6a 0x1c3438c86fb0136 0xf040c282cb0e1e)) (q (w 0x3bd4222847d0ce2 0x336413d82fd113e 0x8fc304904b0be6 0x275c05b409b9d6a) (w 0x15a43fa809b047e 0xbf204dc00b009e 0x2c4c75a810502ee 0x33648318687053e))) (q (q (w 0x15a404d87f500de 0x8da005c00b009e 0x16b4817826b0c82 0x2a04dc2c90ce2) (w 0x3c544b3400b89be 0x36c3fa40b78e4a 0x3b944ea410587d6 0x1c443978f4d030a)) (q (w 0x2754120902e82ef 0x2dc3978f4d02ee 0x38dc77c8141022a 0x111417e41779626) (w 0x2a11fceb519b2 0xa843f14105820a 0x2c7298105009e 0x208c0b3882084d7)))) (q (q (q (w 0x1f0c72f883284e7 0x205c72f87b684f7 0x31ec1c083088547 0xc263dc883108fa) (w 0x17c43e0819d02cd 0xc744018e5f059a 0x9b474143098612 0x27745308645076e)) (q (w 0x17cc40187b908fa 0x3ad413d82a30612 0x674139426d9ca6 0x200c16685f10be6) (w 0x2caa139c817063a 0x26425f8947051a 0x366c3168e2f001a 0x175c1c58df1101a))) (q (q (w 0x360f3858d036e 0x1fbc2f988030fc9 0x9b43f88273001a 0x13741f58e5304d6) (w 0x41401786a10016 0x1bc75a8176801b 0x13c2b4800b001a 0xbe15087b6801b)) (q (w 0x2c00682810fc5 0xa5c5a0804f0ad2 0x414366802f0332 0x277402785690502) (w 0xbe005800d077a 0x40c43388c4d1c29 0x27440182c90bea 0x15a43f2831d077a))))) (q (q (q (q (w 0x34005804f005e 0x2668188db4805f 0x4dc5c6847310de 0x1a8400683bd005e) (w 0x13c2b4800b020a 0x3dc40e9400b8fe6 0x21e453288c0801b 0x2dc3ce402f85fa)) (q (w 0x23a421785f9022a 0x1bc77c88030282 0x1114460404f9c6e 0x40ac2978a0511ae) (w 0x41675a83bd0896 0x3b12005c00b0f8d 0x17469f41779356 0x19d44468dd30962))) (q (q (w 0xa6c37f87710ffe 0x1a1c44088b31d6a 0x251429d8f71054e 0x1743d141999eaa) (w 0x7ea02eceb511ce 0x114c4598eb509c6 0x11ec24d41fb9ee2 0x2c74424426b82f2)) (q (w 0x9ce00f87ea84db 0x9ee40e8005104d 0x8449a867f0b89 0x176c14c8971041e) (w 0xa063f2802183ce 0xa36435800510a9 0x41ea14bc1e70db5 0x3c4c4d8806f16a6)))) (q (q (q (w 0x71c72a42a38342 0x14fc33b867b1362 0x12ec20c887e8613 0xc20a43118eda) (w 0x86c3b886750622 0x1e94440831b0536 0x1a1c26482a7052a 0x44c2488494852b)) (q (w 0x226c19d84148763 0xa521d8c3b11de2 0x132426583b10996 0x14dc13642958d0e) (w 0x438c24b426d852a 0x18f413687ec852b 0x1faa136c7e30016 0x1fb426387f10502))) (q (q (w 0x32136c00b04da 0x3613687e300de 0x1a1c59c8487040d 0xbc29b81348503) (w 0xec60378281098e 0xa041e0ceb5005d 0x1fb21e2c63d00de 0x2c31e82d90762)) (q (w 0x252a006c26d001a 0x3ad43bf837b1dae 0x1c1483f426d8652 0xca62b487e50d9e) (w 0x1324367829904d9 0x346c40387e50d0e 0xe72136c00b001a 0xe763678665191a)))))))) (q (q (q (q (q (q (w 0x1f92136c26d0fc5 0x3400583b19c3e 0x11947f3400d84da 0x1cbc15282ab05ea) (w 0x31c19783330592 0xc7416d87f103ce 0x3c6c53a83fa87e3 0x308c155859908ca)) (q (w 0xb6c16482cd0e5e 0xc743438c1d085e 0x9b41f8800c882b 0x18f40e983c0801b) (w 0x34037800b0502 0xa8a06ac0d503a7 0xccc6118e3306ca 0x74c60e80c7085e))) (q (q (w 0x1bc14080d505b2 0x1a1c005863d001a 0x35672987e2801b 0x151c20b41d3801a) (w 0x74c00687ed0fe2 0x173c5eb8de484db 0xec413642a38b96 0xf120e9c00b03a6)) (q (w 0x2c00681d31c6e 0x74e75a8414801b 0x1052136c4c70fd9 0x3431e80c70666) (w 0x14416400d8016 0x8442c40c7906e 0x9aa1e0c5db1fb6 0x34139406b80d6)))) (q (q (q (w 0xcc419a829484d7 0x218214ac17b1a66 0x3521e2c851000a 0x1f943fa85db1002) (w 0x3400583eb0fe2 0x2baa06ac26b09ba 0x105611e83f19d6a 0xc7414a8d331b0a)) (q (w 0x35606a800d0fda 0x293214ac00d0fe9 0x188c7158931065e 0x41541478f2e88a7) (w 0xe2c2e5895d0cee 0x280422987e303ce 0x176c14a86230d92 0x9ac00580d50fe2))) (q (q (w 0x38dc07487ec81ab 0x3d62074c0d504d6 0xd1c5c187ef0612 0x1b243f187e511e2) (w 0x3a43f887f50c46 0x3400583eb1c6e 0x13c13580d509ba 0x2c31e826b01aa)) (q (w 0x19d425c86ac801b 0x24cc32885891812 0xa9c83386871de2 0x361c2b883fe809f) (w 0x11640278add027a 0x393415390670e5e 0x22c42d88e9281ab 0xee423a876b0a36))))) (q (q (q (q (w 0x6146c383fb07fe 0x1c4c22c8add027a 0x3ad4399872f009e 0x354027c2a720ce) (w 0xbf474788c081ab 0xc541ba40e99d6a 0x2304338832f0592 0x2c3c074861713be)) (q (w 0x2c06a82990d0e 0x3563f6800d010a 0x72a027c569009d 0x230443c878b0c2a) (w 0x15a4074c2fd0e66 0xb24382895484d7 0x23041978ef50ce2 0x1b3c2b4826b0c2e))) (q (q (w 0x35402782991d6a 0x9cc3f2800d0016 0x9cc005863d03a6 0x1d7c02d88f8809f) (w 0x16e38b871d0db2 0x16f452180390199 0xb2c33886731b46 0x24ca01cc3bd0352)) (q (w 0x3ad46cc811b1de2 0x368c06685bc81ab 0xfec00d82cb0ce2 0x3ad41de800100ca) (w 0x19402d803880cb 0xef475a80d50c9e 0x41431e8d99013a 0xe6006800b009e)))) (q (q (q (w 0xbf410385b71181 0xc1c8318eb5168e 0x2c4c0bd808500de 0x2e342b78c70809f) (w 0x418c589817b009e 0x2da2027c06f060e 0x16e3d182c90ce2 0x16c18e831b01d1)) (q (w 0x5048318307009e 0x2c31e827300de 0x262005c039001a 0x109c4378b130ade) (w 0xef45c68c151f8e 0x3401c800b020a 0x377c886400b8f8e 0xaf4647400d8d0e))) (q (q (w 0x138489840398262 0x40ac1de852f0896 0xb2421d8f82809f 0x2ca02dc09d077a) (w 0x2522032c31d013a 0x2663438b39090e 0x1cac5ca870f21a1 0x35dc09a873b176a)) (q (w 0x2ce04e8daf0a8e 0xb6c199842f0019 0xd0a066c1db1d0e 0x174c2458caf0872) (w 0x1cca06ac6c92152 0x41604e8daf026a 0x6e4036830711ad 0x1ab20dcc52f167a)))))) (w 0x4140dc81a1058e 0x40ac225852f0ed6 0x82c3bd013a 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2089175),(3,2089172),(5,10201145397),(6,21103766332862907852124274679737696302),(8,4169401049958079438853),(14,100609676443681),(15,1761406),(16,8892371093252379959336),(17,4169401045559898611737),(20,132506520821961),(21,8301994213701663793297),(23,38387527302839337493119022),(27,26296534892065487828811801),(28,968380035039068307),(31,72845750584600684364242984),(35,8523364149785433153576),(36,29319661151890547633627161),(37,311995045780855014052382294057),(38,8892371093251708624936),(39,572013783363952695),(40,311995046039271561770748526633),(41,14430150680),(43,171521090241202602708550894646589969932312),(45,255045874817338907612162785333),(46,34155290679401566513250345),(47,14941975299592166645766),(50,38387195234437058347409461),(53,7933045760948068098065),(56,255041945181172799619350069264),(57,653661659850430338636724617220),(60,79723788034088),(61,279805582297411218033504231448),(62,84121834545192),(64,110510113611816),(66,53331213099025),(67,84121834528808),(69,110510717607976),(70,84122371432488),(72,4169423581151026929681),(73,110511187370024),(74,7379346223155702169641),(75,477901680581208796550788677695),(76,572012681570410537),(77,20937633115799698439407821317413969960),(78,712789),(81,15054367191822651678817),(83,3579060199205053472785),(84,6751837129488111837209),(85,572019281996030039),(86,5476443726140886613743508215889926),(88,382848852971380782),(89,21103766315530236144840916797191692312),(90,9408708775686329204896),(91,982955220793479184595938246662),(95,572010483352526873),(96,1157565304919687264),(98,76775645027646455489609894),(99,105561572687936),(100,6913040461),(102,38387527302851982883561532),(103,8449590688689537269908),(106,631422266339602931684231151657),(108,311995045006091760207533613097),(109,900789752046477365),(112,123155503390753),(113,1557195079943776963564925630339763399852693563626738548776),(114,2029380564178746540036),(115,572013784035090505),(116,314467903360503873434078855214),(117,2271899769509355743586738420170793),(118,4169428084751660982330),(119,945858736152543379),(121,864791744037937204),(122,959350843269783592),(123,127008962437172),(125,117107988783156),(127,10268876852),(129,68010268689595097966780576),(130,38387527307355582510833705),(131,8301994212603360124980),(132,846774597219033140),(134,4685905392519095156812),(135,117107988668468),(139,72544072604080680617803816),(143,391843407506776071),(144,1819524076029878325),(145,172882053839338143530159263280481006067736),(147,824242854582886440),(153,968374534258720808),(154,314470623480482492245755732009),(155,4169356017261548478489),(156,12953264180),(163,7859002109165579575348),(165,569517405213601089508321861672),(171,118209782145048),(172,15100813328),(174,534838459649448171789720297510),(176,125907034488884),(177,4132570628149905670193),(178,869299194304798760),(179,1062976521021718568),(180,3800466164085841895449),(181,1008912430208385040),(182,3689619059859698024452),(184,8302007694811517296680),(187,55313890779533893656027177),(192,29016618022225550686486544),(193,1153045214563803169),(198,76775645023141755612487720),(204,21103786597936515176720419271572004888),(205,8449478081103512387636),(214,95118829191208),(215,95118829854760),(216,1085494519158644776),(217,90718635196456),(218,596759038729724023150413791284),(219,1040457422299242536),(221,125905692565556),(222,69219341984059481622904965),(223,125905155432500),(224,42207877496407196061632697702633873449),(225,1026915284114505769),(226,571997214338024133840117080104),(229,1576312652513853518),(231,2069028632356399463574783756935207),(235,495452588758982663),(236,123709488177236),(237,4685977453959947206716),(238,1753300),(239,100617059360808),(240,96218475716648),(241,127005338427432),(242,100616522227752),(243,127005875298344),(244,59544245623418510056718409),(245,132506520821832),(247,596757225156504618829234716804),(248,9408879915220948164648),(249,819750800901324841),(250,4169319985165457760281),(251,508967236401487889),(252,9371972910223506972713),(253,2576145824943459151767802097344553),(261,1144014920733589556),(262,792724804889280552),(263,1044931881714614312),(264,8560081975006121230376),(265,1044926384022028328),(266,1044931881714384936),(267,1044931881580167208),(268,2576145824943828059627678389878816),(269,26911129646),(270,855784546461147176),(272,77077544360071099111907368),(274,64380760702729808314441798),(276,2068949397241713069115047063633924),(280,1067480666646577192),(281,119989651124386389173518340),(282,125908377215129),(283,33249260510066139415822376),(287,38387564200834383477129269),(289,30239925592079),(291,972894631259349140),(295,12819341489),(296,77077212224096680593768593),(297,846771848440086673),(298,572019282532802618),(300,12885352501),(302,8892344071655957995680),(303,1085491219684401305),(310,1008876139881865241),(313,1032278),(314,14610330266468010762272),(317,100064014549046),(318,1085494518957334568),(319,106114751782952),(320,69822142816264),(321,1085494515534463016),(322,7121298999746925633681),(323,8892344059559652221088),(324,9482639881464035418294),(325,106114751766568),(326,126452293746774),(329,122407428963142300114427974),(331,70126220757639103253241896),(332,132504104607784),(333,217707396374574),(335,4686022496002326732808),(336,1148549861475885239),(337,589329584920733779387956666376),(344,29017724957491957525372983),(345,4169401057655331823641),(346,12282388532),(347,12550823988),(348,12013690932),(349,393387353793703331395778552792791810383913),(351,4648867767190615801878),(352,1787951593732325385),(353,38387564191842027428028462),(354,1148550411634647206),(355,3959857188),(359,103366039732276),(360,103366039601204),(361,97867541938228),(362,846774597487591476),(363,103365100077108),(365,69823350931503),(366,42336097173512),(370,802215371812528599043928588361),(372,1013428127350202518),(373,57733181580107307199561768),(375,70126220946839223790018693),(379,1148524020670799912),(381,33539064520726),(382,288265014660743214),(383,1085491218207924384),(384,72846304000437543226646726),(385,153824745484334778713953667798286746558517),(386,65965495154237256270164715441632903172),(387,572013780679335944),(389,77077544427636639535652904),(390,1148520721599004838),(391,8449577176787116400692),(392,66469452812068939642549872732802801682),(393,572024230469443663),(395,532377689667644336195435233305),(399,314473645795076566464636239904),(400,8560113500202573299752),(402,132506789158952),(403,70126183859674299409661992),(404,1085491219684565056),(406,3210003713943249690649),(415,8523364153085175996551),(416,4685882870121368076342),(417,77077913371533558714646569),(418,2555838655028122767142953408700441),(419,106115690905654),(420,311995045596486653606399123481),(421,140750441865361),(422,140200686117036),(423,8449577165794013380660),(425,38084373339593559413006361),(426,631419243914247312285203079208),(429,12952436760),(430,1144019321397625006),(441,8523427176536957485096),(446,1153045212618539048),(449,10773348928149529100292),(451,38084963779533401053650969),(453,1071983720276615208),(455,8449577176790337634356),(456,572024230469156911),(459,1013428673682931764),(461,166074910855755261218143567635769282732036),(462,596757225156500127325644783743),(464,571993588077164205907767263272),(466,631422266339530860893972889640),(467,9408852904619508506784),(468,779210706398617652),(470,131957301747901),(472,132506252140608),(477,247727119315296265),(480,72846303896838803441762344),(482,123153758814294),(483,463922444504342535),(486,6612318096553315727870111797805062),(487,7933032307332046069895),(494,959377232287178888),(495,864791743836618804),(498,8892371075657509290024),(499,14647106641781517000708),(500,508963389251969103),(502,65289927264465811225616424),(503,572019282331312175),(504,567488191289270318),(505,972861642084188183),(508,4868352778273971338294168334172200),(512,572017632325853206),(513,594280739471172763566899650624),(514,391843406902665221),(515,8892344075504248758432),(516,574473397201542205999301558324),(518,572010484225024017),(521,15101239449),(522,567488191289270321),(523,8523219990610918957096),(525,224306412503116),(526,314467903397401871777993760793),(527,7859132685512864088088),(528,1153061707440652304),(534,6752017273473877803049),(536,9372031474061093404744),(537,8855482116403384426692),(538,4685765761686911131654),(542,7969862718693047320616),(544,4381396661448205249019374645616678),(545,8523489359),(546,56629546967087),(548,77077913367004664346181656),(549,69825901289551),(556,1787959292192882713),(557,7637744768020833730696),(562,1787969185918369801),(563,2555860939762476932879918140325961),(567,1837530776884428881),(578,13429801704392592203829),(582,1017933926738911284),(585,628946084029577262529404018841),(591,1842020078498029585),(593,382833457862197267),(594,72543814219026820207018117),(595,5608319145300522631185),(596,972895730300788883),(597,55529028624425),(599,968378385771470900),(605,14757823148216879308818),(608,1148550411231813822),(609,4132521074259480977454),(611,572010483352510489),(612,572024226576769071),(614,4132521085804353069102),(619,4648971354930451750937),(620,7859258812693461377060),(623,2089046),(624,4685972950911552135223),(629,47834259382294),(646,1013420427345035304),(647,1040432129505288244),(648,222105711403063),(656,8301994206005082398760),(658,72846340893926240267346056),(661,123709353959571),(662,1126021967331868859),(663,5167980614),(666,224306882322510),(680,36876370019325396776337454),(681,4649007398023202455628),(683,9445881507354026573984),(699,1013420429359128616),(700,47832446869511),(705,72846304058972241673969799),(709,3800484196077208526880),(713,972895729965523097),(715,55531981676597),(720,59380405968901),(725,1031448572635611189),(730,3800475183379724541977),(737,4685968447310448222249),(747,128108608659496),(749,132506789404712),(750,128108608430120),(752,132506789388328),(753,128108474212392),(754,8523364150336397279385),(756,1080992019110461481),(758,1031386441974095889),(777,8892375573758436868136),(781,4685909895569167990845),(782,4685977453961692241981),(793,801724851949150269),(794,628946084029577262529404018834),(797,8523364146486898270248),(807,311994743623349229471658328089),(808,3689596541861561171972),(811,9408924972111030395086),(815,9445818463007429484711),(833,1126026365982359730),(844,1085493414545752104),(849,572024230469533743),(850,4685936913317500477465),(851,70126147164364328548991125),(854,4685936921015222894650),(876,213856219611140),(878,125905154768936),(879,123709488275508),(881,26105823278),(882,222652312633348),(883,224851335888900),(884,118211794960436),(887,3252489),(888,12483657775),(889,3350793),(890,77077913330979720786182196),(892,3318031),(894,88859848194340626935234600),(895,3252503),(896,508963389318815791),(897,3350807),(898,12953329760),(900,62127574949896),(901,3350811),(905,3318049),(906,3350817),(908,3219749),(909,3252517),(911,8523427204578262851624),(912,222109872152631),(915,4169455102501000265774),(916,3350823),(917,26374258734),(918,14646976032994075500562),(919,26575585326),(921,27112456238),(922,27448000558),(925,3579091728800692944928),(927,213861052039244),(928,216060075294796),(929,1031427681042202664),(930,288263915149099054),(931,314463066513378650913555816466),(933,62129655373872),(935,328798508603850769),(936,72846304058984337911480360),(938,77380660758732454125559833),(939,1040435979809554582),(942,3252549),(943,3318085),(946,3252551),(947,3318087),(949,222657145061452),(950,14647120165776485146642),(951,217709342736460),(952,218259904036963),(953,224307217989731),(956,10805780496),(961,3318109),(963,70126220505415531740192793),(964,1148518514588811287),(965,3318111),(968,59380406329385),(970,1148541615004664012),(971,8892371098750474723463),(973,270245117787422724),(976,9408924972107942797352),(977,270245117787709446),(979,65289853477489516387418164),(982,8892362091551219982469),(1007,69826572566615),(1008,46732801024005),(1020,508942495712141344),(1021,4685981962510329921594),(1025,7248289845),(1027,15100813376),(1028,8523595823),(1031,9445746381770938777753),(1032,1044961021926613044),(1033,46733271146501),(1034,37936372719621),(1080,463924093772251215),(1081,103366375276596),(1082,123709488275657),(1083,896316943107244164),(1084,8523595838),(1085,70126183859667699789512744),(1086,65289927318514506325500039),(1088,4026982453),(1089,8892235973167118614568),(1092,463922444504735766),(1096,47832447057945),(1098,77380144857960215316136109),(1099,572017630178107414),(1100,51682885394454),(1101,34088551882774),(1105,1013430326977044532),(1106,3542202753600629358668),(1108,8523368657783106977924),(1109,977365238222061640),(1110,8006751703236677795904),(1111,69823436044574059461533828),(1112,8523726942),(1113,3691421732),(1114,2576143351179480430227712962469934),(1116,1085494519158923462),(1118,62129789444144),(1119,3209981195945112838162),(1120,8523726910),(1121,8449622213886123122823),(1122,8006706667240404090934),(1123,4827787959671241677736691741655065),(1125,10805780544),(1126,10268180532),(1127,5704925261),(1131,405366852517576750),(1132,1080994215314587796),(1133,12886392885),(1134,12617670708),(1135,117110606028852),(1137,8892371100951109099721),(1138,118211795427380),(1139,46734479147054),(1141,2988701341749629755430),(1143,15089679859869974413318),(1144,77077913371533560258298049),(1146,571992890495336480),(1149,140200551833772),(1151,12685000756),(1152,56631627382820),(1153,5682286306815832989749),(1154,10805780576),(1155,1013427024415604872),(1156,69825498669118),(1159,572019281995948097),(1162,118207768879236),(1163,100615582834820),(1165,65289410570967669760229521),(1166,571992890495352870),(1172,7969961814378463568007),(1173,33854018585810625662386222),(1174,70126147164355522254413862),(1175,900803498021822473),(1181,62129185456164),(1182,572010484829143110),(1183,34088551882790),(1184,8560320698773867495464),(1186,62129185661001),(1187,9408857406568660320428),(1190,869291495843684413),(1191,571992890495377446),(1192,6644473924),(1193,1153054008711504032),(1194,9445602264932790042685),(1195,1080989267109191734),(1196,972894631259349145),(1197,633902378396466153429483135184),(1201,4685909891719534927897),(1202,572019279445590071),(1203,218254266122244),(1204,9445602263833211363488),(1205,1080989268317151304),(1206,3579060193706555678737),(1209,11953868503918762827785),(1211,8412616117598292582454),(1212,689131016531525672),(1214,103363288014900),(1215,436896997912944662),(1217,4169401049959085973529),(1221,508960089106333764),(1222,3800358077694784905233),(1223,59380406452284),(1226,97868145918004),(1230,38387896282777701094899777),(1231,30240126844950),(1233,8560320698775009263749),(1234,391851654649405462),(1235,454892702174330888),(1238,8892267487368991350926),(1242,4685977451212644474905),(1246,999917878962200726),(1248,432397796801888332),(1250,436884902009708561),(1251,15301746797),(1254,59380406329349),(1255,1148518522240204950),(1257,13825794191),(1258,328789163828887577),(1259,69825901109295),(1260,495452589698629654),(1263,572024229798363183),(1265,106115691372716),(1266,7084238830028674629696),(1268,141303418986622),(1271,84122438541352),(1273,972895730301067411),(1274,9408924972660919164967),(1277,12953559214),(1278,60480052568102),(1279,1153045212618424494),(1280,1148550411634614491),(1281,77078282337941882249027756),(1283,6752080344761731047497),(1284,70126147164364874680680500),(1285,1148550409083887656),(1290,7248248885),(1291,77380661380305078804144288),(1296,67077793423420),(1298,35738289135648),(1299,7121289985949594280030),(1300,62129185521700),(1301,972865490711134341),(1303,631422266376505425373113540633),(1304,70124671231164953828556840),(1305,1040435979809603759),(1306,463926292795432998),(1307,56630687752199),(1310,100617059221556),(1311,463922444504735782),(1312,959370087005102132),(1313,463918595878494230),(1314,1044962122310688903),(1316,14966317118),(1317,69826572509278),(1319,8892362092100639424552),(1320,124807187562548),(1321,124805576818740),(1322,117108257235078),(1324,4685936913316292403225),(1326,27203708975713413387976720),(1327,382846105198592005),(1328,508966136420106257),(1329,302088200883787143912926838834),(1330,4132570628151046520878),(1333,495452589698654246),(1336,6778429476),(1337,118211795779636),(1338,4764934151),(1339,68916630976875148755599412),(1340,117659959222405),(1343,1080943079768596521),(1344,33852284393682372506288136),(1346,117107988676660),(1348,56631627399206),(1350,9445818456959042035872),(1352,9445818439365110792232),(1353,72846304040972138493051015),(1355,8855337954475728314409),(1356,8855337958878606925848),(1358,38387896282753508818878480),(1360,117661972824128),(1364,4685977453959947149334),(1365,508962288129548305),(1366,4021795574920730066990),(1367,30528992912474685042966564),(1368,117109935161396),(1369,1148541615004565708),(1370,34088551882759),(1371,824242854582960260),(1373,1148550411231887567),(1374,224854490456110),(1375,508929300297359377),(1376,454896551270432809),(1378,64380760554111020678324294),(1379,508962287257034793),(1380,7047444454062500708488),(1381,103366039478324),(1382,27203930345656096844718084),(1383,118211795820596),(1385,508960089106317320),(1386,46733808074805),(1387,3800290510505160884228),(1389,106115355779217),(1390,1787959290313760772),(1392,283757015711555592),(1393,238718269719232517),(1394,88255274414892394825711620),(1396,3173083187703512612868),(1397,567488191557713966),(1398,508942496047636512),(1399,247725470450524196),(1400,34088551653395),(1401,2576168110887034289506732560801838),(1403,3800421132488084480022),(1405,122604070322238),(1406,10000318516),(1408,118761551708212),(1410,15089684372816524361732),(1411,7951016559375078141905445860212782),(1413,55529364168745),(1415,12953329680),(1416,328785314934104086),(1417,40134926139417),(1419,62129185767492),(1420,69826572492860),(1421,72543814187520866819375264),(1422,1736801),(1426,1819484489450332199),(1428,125357748953229),(1430,125906027847732),(1431,77078245336349749439611014),(1435,508963389318750249),(1437,53329065615377),(1439,33853243727977340482420752),(1441,77077913371533559049035784),(1442,279807697290302658488111005712),(1444,314470622262866765796719509520),(1445,8523395679932775022793),(1449,22542136057861),(1451,4685936903971114770473),(1455,14497259667),(1456,3320765255824458620974),(1459,132506252427473),(1460,56631425687559),(1462,59380540940324),(1463,436889300727111688),(1466,7969952790683379867708),(1468,30226281761146573642842116),(1469,6778626084),(1470,11953940566461274193924),(1471,69825297129531),(1472,110621361578704934185320486),(1474,1071983720276877513),(1475,463926289573814279),(1477,220698924347031577),(1479,572024229395554336),(1480,69825297080375),(1481,69823350923296),(1483,7933005275835657166888),(1484,436896446344929305),(1485,972895723387936791),(1486,69826370822199),(1489,247720521641435143),(1490,77078245412924138787963070),(1491,1040449725718405270),(1492,572009935006244926),(1495,124801348304932),(1496,132503634845841),(1497,4132561619851944771660),(1498,4132570628149905670190),(1499,9408924972110828871846),(1500,118761551634566),(1501,4685981954812809003066),(1502,131955757547605),(1503,132503634845736),(1510,106115153920052),(1511,3800358072196287201305),(1514,70126220946838673564442760),(1516,314455812589526081664652034054),(1518,1783495277937418316),(1519,72845750562080487002808360),(1520,62129185620016),(1526,574473094970082794893887996036),(1527,72846304000439192561197189),(1529,1144031960344739900),(1530,117110941712436),(1532,534855081420025466296696496169),(1533,8523395679932774531204),(1536,8523472967),(1537,14631403599),(1539,463926291318824992),(1540,55531914502217),(1544,463924641380319239),(1546,56630687965263),(1547,2555860939762476901350322098241609),(1549,90169886089268),(1550,67077457584181),(1552,55529699713065),(1553,4132561619851005083694),(1555,574472188349523076264823423111),(1556,9445746393866841956512),(1560,9408911450314413629510),(1563,436889300593090577),(1564,932347388990988431),(1565,569520428118590073068315631753),(1566,180756777189407978439988887556),(1567,508960090515644448),(1568,8781695141206379520040),(1569,7969961822626344386713),(1570,508966138030718993),(1571,747672308222853157),(1573,7969817686545534189713),(1576,633902377325933420680554405929),(1577,463918595744276548),(1578,1013427027100229785),(1580,288265014392299566),(1581,571986635831251618216702820497),(1582,1085494519158644788),(1583,10268876934),(1585,116004785676310),(1587,72543814182997471216967728),(1588,572019281391935567),(1589,1842020078028251140),(1591,1153027620096917649),(1592,4685896368275195338798),(1595,1031448024021876937),(1596,123709488275604),(1598,7859137218253643218984),(1600,1085494517682479270),(1601,959382182505422900),(1603,7969898751338826875013),(1611,1031424929914322984),(1613,7859258841836291145780),(1615,118761551634565),(1617,1085494518957596873),(1619,1819557058157355049),(1620,9445881521099398504670),(1622,1835220),(1625,7969961801733610037300),(1626,117659958190103),(1627,574468863618817452035002777672),(1628,8707908163812835532964),(1630,972895731106570390),(1631,436884902143926289),(1632,69825297129527),(1633,1031448024424554697),(1635,4362526773),(1637,572010484829003831),(1638,70126220505415531538866201),(1644,69826572509246),(1645,1031448024021803156),(1646,7969952790685863157800),(1647,347129557320021743379874106165446780960902),(1648,8560329707621518287023),(1649,7969714099905612644361),(1651,571992890830938160),(1653,9408708772935536533544),(1654,571992890495352854),(1655,571992890495377430),(1656,131957301805245),(1657,4095636583414034128902),(1658,508967236401635369),(1660,1040449724912705683),(1662,7969952807179208827016),(1663,8892253978219376681096),(1664,1049465172316979241),(1665,70126220906302428560302216),(1669,9408924972109151125670),(1673,72846340934460285912645768),(1675,100061396803607),(1676,1013428673683046548),(1677,572013232131596341),(1678,91816133935174),(1679,69823399006939383589814312),(1681,959382182505259060),(1682,8486470648441458442281),(1683,139653010940109),(1684,1031424930250530868),(1686,123705863905296),(1688,4685878361574743744575),(1689,436884902144024601),(1690,423386197419933718),(1693,391835709717291015),(1694,224307687710798),(1695,4685878361574743728183),(1696,88859848212345678522023942),(1699,972865490711134248),(1700,123709689569481),(1701,423386197889835033),(1702,27203708975713964955967520),(1703,8302034750497363517593),(1705,1148518521837371432),(1710,572013232131637303),(1711,869296994543566888),(1714,8892371075659052679208),(1715,1842020079102066713),(1716,1031442526463664276),(1717,4686022496006085025847),(1718,1153061699789250623),(1719,1837530776884404256),(1721,9445746381771072995481),(1722,508962286787223593),(1723,69826371133527),(1724,495452588557656105),(1727,1148524020133732499),(1728,34155475169369098644045873),(1730,436884902009765913),(1731,37936842579973),(1733,463926291520200745),(1735,55528894382085),(1736,463893304023654407),(1737,463901001746030614),(1738,8560329705973458854023),(1739,47833453633555),(1743,33539064520742),(1744,56628540219439),(1746,495452590638293065),(1747,47832447000584),(1748,9408924968812025651401),(1749,51682885181459),(1750,1085491219550249153),(1751,69825498636335),(1757,47832447107091),(1758,13503584176538181550119),(1759,116553467510830),(1760,959367336950964276),(1761,423386197419933721),(1763,311995046039276073617719771182),(1765,1040455223679312073),(1767,9445818456959444689056),(1768,62127776063527),(1770,9408911456361258533036),(1771,999917878961578119),(1772,999917329071923353),(1773,504463088360570926),(1774,2069045966237253913933491984211972),(1775,4685900884520682864686),(1777,123709689569425),(1780,4169450601101000327247),(1781,124807187431476),(1782,1080990362929848399),(1784,1040457421293019176),(1786,3468379744110390091845),(1787,8892402627796626940069),(1789,2140065532221638107142),(1791,436896997912944708),(1792,9445818439365111021713),(1793,60480052158502),(1795,495452587550908438),(1796,572013781216305199),(1798,55314001460008781609336873),(1799,238717171281371141),(1800,67103352950413652806238343),(1801,70124560519167615516966952),(1802,432395047888601164),(1803,4685855843575600177205),(1804,572024230469533775),(1805,959370085729984564),(1808,222855504012178968679329153063),(1811,117111478493317),(1812,572019281861713973),(1813,391847256133115929),(1814,69825498636350),(1815,963883583378350217),(1816,2662693),(1817,454892702644117512),(1818,1071984270166999175),(1819,391853303446970393),(1820,125908376821832),(1821,3800484190580187258921),(1822,968374537145335961),(1823,55530505183240),(1824,463904850171043881),(1825,463901001410486280),(1827,29017540449518823783596048),(1828,508929300431577105),(1829,4685972942113311342617),(1830,3959873589),(1832,427884850654429230),(1833,3763527634444456624153),(1834,4827785482278566801817606686490711),(1836,3800421132487614603289),(1837,549493036447866899),(1838,14647264289761727758386),(1840,51682885427219),(1841,222657614921806),(1842,7969961814378463568008),(1843,633902378027459203914215727257),(1844,70125556787483129102409863),(1845,314470926228392185669124931588),(1846,391851654649405465),(1847,4685936913316963606569),(1848,3800267998004716560388),(1850,436884902143983641),(1852,968378385771577497),(1854,463904850170945558),(1855,328789163828871193),(1857,4649079462213773115438),(1858,508963389520125993),(1859,8523710524),(1861,572019281995767863),(1862,436896997912944672),(1863,572018182484402234),(1868,38385424153325907137044505),(1870,549493033964593171),(1871,572024229798355023),(1873,4685905389770248912958),(1875,29140413915141),(1876,119311441272929),(1877,454917444138770437),(1878,463926292795170823),(1879,1787959291387576345),(1882,483381),(1886,360328106927792153),(1890,508942496182009897),(1892,224307956162641),(1893,224306076958796),(1894,7248240693),(1896,69824290562056),(1898,70126220505428727356121113),(1899,3763397025106588131334),(1900,7584202829),(1901,1004423124165492876),(1904,222109872169023),(1909,67627347927078),(1910,4685981958111276490793),(1911,636374026570292702559656329352),(1913,1787976884513071108),(1914,56631426015279),(1916,47831507476487),(1917,124807321936022),(1919,567506335982796876),(1922,62127776309296),(1923,4095641094161963606038),(1927,69824827506767),(1928,4362559541),(1929,3557064723),(1931,29017540436006924584230928),(1932,33853612680873213182877742),(1937,1736791),(1940,571992889958408224),(1941,508958989997170729),(1945,15053007084392475664460),(1949,1040457422299799716),(1950,8523364146484884848772),(1951,7248289851),(1954,1148550411634647238),(1956,423386197420032007),(1957,508966136890007593),(1958,1783487578738401321),(1960,328798509677707281),(1962,30240126869509),(1963,77380660758732454326886425),(1964,9445881521099398504638),(1965,807160482324201356930176049158),(1967,90169886793780),(1968,106113677393944),(1969,1031444175731146949),(1971,88512363937800),(1972,30226466282644251840389124),(1974,53332421566486),(1975,69825095983126),(1976,571987392802971689),(1978,1040437629076996246),(1979,454896551404675113),(1980,125348016988201),(1981,116011228913830),(1983,3800452665382795665449),(1987,90170222338100),(1991,314470926154717812563137478702),(1993,463922444773285961),(1995,495452590168531017),(2000,117108257234996),(2002,508963389520404559),(2006,88859848194340627136561192),(2008,33551454981413505637761079),(2010,117112150016204),(2012,572019281995980887),(2013,7969952807178738925700),(2014,97926681115946059326627910),(2015,2028481149447986733830678185058374),(2016,436896996973273113),(2018,8485894127209840713753),(2020,7010587004608040738951),(2021,4058747614811174461495),(2023,571992890830880815),(2041,62129789771824),(2043,1753173),(2045,17593863954439),(2049,1013428127752904905),(2051,21103786568223535939442643953273323524),(2053,76775054659769705311027350),(2055,38386900045993434497392686),(2056,110511187370000),(2057,1148550411634647175),(2059,224306882265164),(2062,117661972742198),(2069,572013783632502857),(2070,25994783138088235672387590),(2072,6107619398),(2075,508967237810921513),(2078,508962287793905705),(2080,4685909896117984174143),(2083,8523368657784918974599),(2085,69826572566636),(2086,76775645027646455489872070),(2088,62129185398825),(2089,959382182505267252),(2092,594283158466672309414565298359),(2093,123709353918617),(2096,67625804152854),(2099,572013781216280623),(2100,69826572312624),(2101,1085494519158989007),(2106,508942496181952553),(2115,567488191557713959),(2116,8302034749398523125920),(2117,4648867770489754763286),(2119,1013430327178879126),(2120,118761551708313),(2122,1031443076219510932),(2126,2555863417153749640113457493278761),(2130,571991791386419252),(2132,77077913371533560258347208),(2134,572024230267854903),(2135,7969930299079092658311),(2137,62129320009796),(2142,118209782268051),(2143,125908377215123),(2144,14295408774),(2147,123709353959557),(2148,139652204838999),(2150,1013431976446263441),(2153,1144046262788145343),(2155,139652339761278),(2156,116561655931021),(2157,10134659209),(2158,9408911456361728368806),(2159,7933050311282242281606),(2161,247727118711201797),(2162,104465886683271),(2163,596759038582136548216446255279),(2165,463909248687333417),(2166,1013427027905683604),(2167,126458065109079),(2168,123708011634800),(2171,117110941868084),(2177,1148544910854865071),(2178,4169401057653721137177),(2180,572024230469304367),(2181,314469716417160383451753824302),(2184,120411020501140),(2187,5152326320672602221470503659692038),(2191,12953559092),(2192,69826572566629),(2195,4685981958109330333718),(2197,14295408692),(2198,102815344263220),(2202,76775645023141755612676297),(2203,70126220951342271513641092),(2206,7933005263191407755399),(2207,7969898763983680381079),(2209,1639371840973873193),(2212,216195324518277127),(2213,61026586763311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2747de90311e65 0x6e639a8761077a 0x305414941d38a72 0x40c48a18bb30f3e) (w 0xef404e8ecd0a5e 0x994222836884d7 0x9ac29781b8851f 0xe3473841b9877a)) (q (w 0x6e46c58a351582 0x20745c288208373 0x1fba135c8191046 0x2b8a135c26b0716) (w 0x3fec09f4293824a 0x7de23f81f6852b 0x1d2092c0030249 0x15bc3778145052a))) (q (q (w 0x35245ea430997ba 0x214a1c6c5dd1b96 0xa4a1fdc867000a 0x42fc00742938006) (w 0x8440c43ff836e 0x8440f44399052 0x144364021905e 0x27cc31a443b90ae)) (q (w 0x16346ca83fe88a7 0x1f8a234c5dd07ff 0x13f40a080550742 0x369a236cba70222) (w 0xeee08d899f0776 0x151c0bd8dab0e8d 0x11f65bc838288eb 0x1b643af80dd16f9)))) (q (q (q (w 0x11f623e87170e3a 0x11fe53a8b871511 0x8dc6a086150791 0x1cac39187330ece) (w 0x45402f423788fe 0x17e09f8145052a 0x5143f0803308f9 0x3bac355447d827e)) (q (w 0x1db20e6c617039a 0x1dc400186750a62 0xa6c161871b0352 0x132444088b3054e) (w 0xd44cf447f8d0e 0x3ad411480e515ba 0x397201ac8810536 0xd40018d8f0622))) (q (q (w 0x1cac10d847f0f4a 0x22041538eb50536 0x8a629b86870992 0x1fc4236c46d0fd5) (w 0x8a600587e70452 0x11fe43c89091775 0xa5409f86ff0249 0x7dc2b78bdd0612)) (q (w 0x18448848ed91162 0x3ad4343847f05fa 0x7de1148b1c824b 0x13f45d38b970741) (w 0x1f9c3f887eb0fc6 0x36bc63842298016 0x131c0fb8e530a8e 0x20ec002884483ef))))) (q (q (q (q (w 0xc260fb8272852b 0x1f8c1aac46906a9 0x394c3f387f50fca 0x2c0fb83090fe2) (w 0x11a6003884e8743 0x7dc184809d0742 0xe961d287f28743 0x361411e8e5307e1)) (q (w 0xc241d0831d1a66 0x1d407241f783ee 0x419c2c48d8f1822 0xa43f44075854e) (w 0x1fcc29b80750fde 0x1bac22c80a302f2 0x1b8c39787350e66 0x1f9c72682a720ce))) (q (q (w 0x178c65c407584e6 0x49603a81248147 0x1fbc2c489df046d 0x3ad409287f30052) (w 0x7dc3f3868700ea 0x1d61398b1d0016 0x5a411e84c707e1 0x1d418e8d331b0a)) (q (w 0x107462c407583ee 0x151c26388790a72 0x15b444841259b5e 0x22f211bc125068a) (w 0x1cd430685bb0476 0x4c16682cb0ce2 0x35bc09f814518d6 0x14e480b423b9d6a)))) (q (q (q (w 0xb221a2c7350613 0x15c40768dd11c06 0xd14076c60d1d6a 0x1d411d83e91d6a) (w 0x30542b9423b83ee 0x19c46a043a18a8a 0x4c2b982cb09ca 0x127c63587770906)) (q (w 0x14c4184873f0e52 0x4fc08c81450a72 0xa43f743f18742 0xfc220ec7f30fce) (w 0x69453843f1846e 0x107618486e7083a 0x1c8c2dc86190e55 0xf0c43886fd0cde))) (q (q (w 0x15b41e38dab083a 0x8dc04e812508d2 0x2c11d83f11d6a 0x105211bc1f700ea) (w 0xc746998d8502d2 0x7dc03a8125046e 0xd6264803480eb 0x11b43f341258d0e)) (q (w 0xd20b4c00b0fe2 0x3a7201ac68721c6 0x1f842cb8ae90556 0xd40b487e908fa) (w 0x1a1c09f81450066 0x1db2019c00b04e6 0xc3b986750a3a 0x4946c787350e5e)))))) (q (q (q (q (q (w 0x3ad434382a70992 0x9cc2658229006b 0x1fbc89a87ea82d3 0x385c21f87e70fe2) (w 0x220409280351b1e 0x18f413986a1054e 0x8e431c826a806b 0x22c44528c59087e)) (q (w 0x14cc12a853b1182 0x9cc7148eb50d42 0xd43f4863d0fe2 0xd6005807502d2) (w 0x5a641d84391081 0x30c22784511161 0x9e41888e170886 0x1c4c39b8675030a))) (q (q (w 0x4c00b87ab0ee6 0x1cbc371821b0006 0x4946c787350e66 0xa9c44088b30992) (w 0xe1398eb50d0e 0x12743f282990739 0x176c00181690042 0xd43f987f10fd6)) (q (w 0x2c03a82730066 0x4e19488388007 0xf2200bc1d90fd5 0x1d9c16f85bf1802) (w 0x1944390800115c6 0x6a2010c2a720ce 0xb2c38c87030526 0xf2433887630ed2)))) (q (q (q (w 0x31646008a751dea 0x17cc66c8021047e 0x8613986092096 0x4e3f681d90025) (w 0x1f9414c86cf06f5 0x3a8c0ba832f0fda 0xc54299853b08b2 0xa9c83388810e5e)) (q (w 0x1fcc3f580131d6a 0x14042be40338042 0x5d43f687e7093a 0x90429f89fd08fa) (w 0x3a430b88c11162 0x1fac75a80130066 0xc13980210fe6 0x1fba001c0750016))) (q (q (w 0x1fc42ee87e307fe 0x4544b340139ca6 0x17c05d81410232 0x10a439b864d04ee) (w 0x3854399872f0dc6 0x17cc4e68e190d46 0x1fa2010c6871d6a 0x394c1a080210026)) (q (w 0x4e06d809d1d6a 0x218440f8355000d 0x8642e883d105e 0x20a442282a11031) (w 0x1c141d387f48067 0x11a4019c0330fca 0x18f40098021013a 0x43c440c40139ca6))))) (q (q (q (q (w 0x43c43f140219052 0x1fb402fc7e5006b 0x2c0098e530177 0xe6a009c00300ea) (w 0x16d4704833b15c6 0x1a1c1538e2b0236 0x19c457183828187 0x1cd411f8ef509ca)) (q (w 0x1dbc20d8eb50e36 0x292c8258ed90be6 0x112c66c8fb90c12 0x2ee06180bb0186) (w 0x27423480330fd9 0xce05d84d70c7a 0x2a42010c0211079 0x21841a387050182))) (q (q (w 0xcc3f9805f105e 0xc00980bb09ae 0xe9a001c0750016 0x43c441380138322) (w 0x139c08c83ca8067 0x10642a584b51ede 0x14f4409816c8177 0x17d43b387830176)) (q (w 0xb6c58c8e870242 0x28c3f740c1863a 0xb342f885f3033a 0x274234831d1006) (w 0x1fba060c0c10fce 0x3c4404d40c399b6 0x304487831d1006 0x2ec29e409b998e)))) (q (q (q (w 0x3c4439a87690f0a 0x3a1c21782db013a 0xe943fa40bb863a 0x1fc2060c7e30fe2) (w 0x22c00787f31526 0x141c060810b01f2 0x2742348e530fce 0xc04d80bb0fda)) (q (w 0x1e6a05dc00b00ea 0x69446b854b078e 0x275c78882cd1846 0xc74743842f0896) (w 0x2aec55940c18136 0x43b428387f51b52 0x1a54296410b8fe6 0x139c2118bbf0a7e))) (q (q (w 0x13441da83d30422 0x1494689841103ca 0xc9424e808b001e 0x141c86387f301f2) (w 0x6743f3810b0fc6 0x331c16482cd0ce6 0x1fb418e809d08d2 0x1d404d80bb0182)) (q (w 0x1f9a04dc00b0006 0x21d43f540bb802e 0x166416d816c8183 0x204c4018ad5059a) (w 0x2c04d80bb063a 0x9cc03a87ed0006 0x1c3fa40038136 0x2c06087e680eb))))))) (q (q (q (q (q (q (w 0x239c13890688137 0xb3416d81a10986 0x2ee18e853b1e22 0xf5422940c18fd2) (w 0x3b6479589c081f3 0x3ad43048a4b01d2 0x1fbc07c87f081d3 0x1f8c31e85010d42)) (q (w 0x15a402f8e2901d2 0x26c3f480c10fd6 0x7f474c405f8006 0x1324060c8b301ca) (w 0xc343805f1eaa 0x146c307854e80bf 0x1ccc43c88c10f16 0x3b644e040e585fa))) (q (q (w 0x9a430890691162 0x8675a802101ca 0x3067aa8f710181 0x17c41c80bb0042) (w 0xc00585690136 0x2a04160829a8043 0x68404c8b0b1e26 0xa43f68b3b0fde)) (q (w 0x17e75a826d0fe6 0xaac06e823f14c5 0x1d944b3813f0792 0x3b642a18bdd0ade) (w 0x442403180591162 0x11fc17e82810c22 0x1a1c18990511d6a 0x166136805f0fda)))) (q (q (q (w 0x17e5638d750585 0x2ab202cc0c100b1 0x3a7c6c58b6d1212 0x264163802f05fa) (w 0x32b204dc6870342 0x84005800300b2 0x1ab2010c00b0fce 0xb1c01783410bee)) (q (w 0x68461080990f22 0x16618e8434805f 0xa441090f11061 0x10bc26140998fe6) (w 0x26418e8c1d05b6 0x2da017c687005e 0x1dcc72d86e500c6 0x1ccc39a872f19b2))) (q (q (w 0x3be402c8eb518b2 0x3b6472340998d0e 0x1844884854d00d2 0xd0404c8809053e) (w 0x1a1c77c8eb500b2 0xeec2b4802f20a2 0x15346348f0e805f 0x1f9c0178f228133)) (q (w 0xbe00580030042 0x11d40608c591c59 0x8401787ed1b5e 0xbe13980218006) (w 0x11a41a980330fc9 0xce6108b0b013a 0xcc3f780290fe5 0xbc3f3809d08d2))))) (q (q (q (q (w 0xce00580030042 0x14fc274811105e1 0x16ac18e88072112 0x19f485783bb0fc6) (w 0x31dc5dc8681095a 0x1fbc1cf8cc31a92 0x11a4001850720a2 0xcc010802f013a)) (q (w 0x22642758d3c8067 0x19cc15581110dce 0x285416481771c1e 0x2ee138831d1df2) (w 0xce00580330fcd 0x12618e804910b5 0x217c633817b006d 0xd7c61080490052))) (q (q (w 0xde019802f0006 0x2cec3da40498fca 0x1b2c1a38e010fda 0x2c2c18a83530092) (w 0xbc01080030fea 0x1fbc01b87f30066 0x432201bc7f30052 0xdc3f34049800e)) (q (w 0x8401780490016 0x8c05d881e806f 0xdc0178033198e 0x3b419640238006) (w 0x67479d87f1220a 0x41443f687ef059a 0x840198049006e 0xd1205dc003005e)))) (q (q (q (w 0x3061f48671166e 0x259c56b8f4d040d 0x37677c8141022a 0x39620d846f1e09) (w 0x1b9c0ad84b701bd 0x4f47b680e50e16 0x3a9c16580dd0402 0x3d32060c3e90182)) (q (w 0x377205bc209016e 0x19cc05b8063027a 0x2de77c8f130596 0x2dc0ce8f3b0fe1) (w 0x1fbc8828ef90182 0x1fb405d83530636 0xdc00590510046 0xbc01080330092))) (q (q (w 0x1f1c00587e70006 0x18d426290028007 0x35e2005c501226a 0x867768d931736) (w 0x245c09587ad07c5 0x117c3f6885707ca 0xc1c58df10e3e 0xbe20980028047)) (q (w 0x203a019c95b1951 0xa643678d7306ba 0xdc68d87e4806f 0xde001800504fa) (w 0x445c2e586071739 0xcdc4a78ab5038e 0x2de0cb825c8093 0x351c094812d0879)))))) (q (q (q (q (q (w 0x13468d87e28177 0x30600f804d8006 0x1f9406ec25f0005 0x347c73240c18182) (w 0x3043f940df9252 0xfd2060c7f10fd6 0x1fb2072cc010886 0x2c643f740c18182)) (q (w 0x38c17940e9863a 0x42f40b88e3d1886 0x140c00281e7025e 0x3a406040e38006) (w 0x38c0cb80de8183 0x1f9206fc0030a06 0xc281818b0176 0x7c3f580c101c7))) (q (q (w 0xc7458c40c18fd6 0xf840d7800e81d3 0x27bc1459059041a 0x42f47ba867f21a6) (w 0x18ec0238e3d1cf2 0xc00281e7025e 0x30606087ec808f 0xce245855d0065)) (q (w 0x205a026c04d0fe5 0xde2c68835006e 0x13401b80dd0fe5 0x1fd43f580c10046) (w 0x8e3f580050fe2 0x1402480df0fc5 0xa01bc58d0bae 0xdc07140498176)))) (q (q (q (w 0x1fac011863d0182 0x1fb43f5801f0fe2 0xc29087e48047 0x24c1ee40378fc6) (w 0xc3d087f4809b 0x1fbc55587e68177 0x40400140c18f6a 0x37e594817281bb)) (q (w 0x117c7178ce10429 0x79c1c58df1018a 0x2092062c58d0bae 0xbc3f640db81b6) (w 0x1b240198656805f 0x31618580c48067 0xc0a880f502a9 0x27401787e881c7))) (q (q (w 0x347c0a940238046 0x411c52a87e3025e 0xc3f584ff097a 0x1f8c05d80c4805f) (w 0x1f8a062c02f09ba 0x8c2eb80c5052e 0x2f82062c02f0b5e 0x11e449d808d188e)) (q (w 0x1fbc3f980c1063a 0x2ec0f380030fce 0x3142d780230fc6 0xc7407480cc8177) (w 0x151c20b88211032 0x16bc01180c50176 0x389c48b402f805e 0x24c3f181e70642))))) (q (q (q (q (w 0x331c01785dd0006 0x2ee27f89bc805f 0x3163f584ff0091 0x11e402b830504e9) (w 0x4401180030276 0xbc3f240578046 0xa644f4837e819b 0x1fcc02b87e681d3)) (q (w 0x220418a818901d2 0x3342d7802f04e6 0xfcc84540e98006 0xc28582a701ba) (w 0x6241ee40ed9102 0xbc07680e881eb 0x1f8c11087f481d3 0x137400180e9019a))) (q (q (w 0x21640c6804681db 0x9ec06381f10782 0xbc00180e901da 0xfdc6008308808f) (w 0x1cec0bf847b00c2 0x1c4c39a80030276 0x151c5c88daf0e66 0x22b40a840e99b0e)) (q (w 0x8cc69a811101d2 0x220414d8ed71196 0x132c00180dd1b5e 0x151c5c882a71e92) (w 0xa6436840dd8046 0xcbc18a837506f2 0x15a443c88810312 0x3a600185470d42)))) (q (q (q (w 0x8c023802f01ba 0x105c40b40dd8b5e 0x16bc01180470a8e 0x289a017c02f01ba) (w 0x16bc01180470a8e 0xbc00181890532 0x9841b8866481db 0x173c717846108aa)) (q (w 0x27ec141862703c6 0xa642ed84dd01da 0x105c06d40ed805e 0x8c023854701da) (w 0x1f8a023c0dd0b5e 0x11c11a8093038a 0xbe017800301ba 0xa023c1890091))) (q (q (w 0x3340178189018a 0x16bc0118b1d0006 0x1266638832805f 0x36848a584450495) (w 0x31615381d50486 0x210402b8a0b10d1 0xd7c017800310d6 0x4450587f280af)) (q (w 0xa9c001908b1de6 0x22043fa829b06be 0x1f9c02b83bd018a 0xcbc1be401184b2) (w 0x142407181111136 0x1fb41448003032e 0x1fac16c82590022 0x12601780488023)))))))) (q (q (q (q (q (q (q (w 0x4404980f504b1 0x49c07140118006 0x1fc202bc00319fa 0x288423340c5805e) (w 0x3361de888920c2 0x2da416482a91bf5 0x28d46048245019a 0xc743f385891b4a)) (q (w 0x1f9c29c805a819b 0x1f94062831d019a 0x62c02b405b8022 0xc28487e3019b) (w 0x16e008805b0fda 0x3532008c0110fc5 0x1de206dc31d0a72 0x36c2a2857308e2))) (q (q (w 0x142c02b81750a62 0x15dc3f640db8006 0x16c3f280db01bb 0xa02dc0030022) (w 0x3b602d87f51416 0x19bc3038d1d21b9 0x222452189d90a7e 0xd4408887e7077a)) (q (w 0xeac0de40f9818a 0xa2c0d782170bce 0x3c07c8d531df6 0x35fc1a88a5513de) (w 0x3e6001802f19d6 0xfa44c585390605 0x21b41de853108f2 0x3b407c886b108a)))) (q (q (q (w 0x14843f684cb005e 0x46001805b0022 0x16c008809301e9 0x20a2008c7eb0006) (w 0x35dc419881709c2 0x112c81588d680b7 0x332c0628b7f1032 0x151c6d7853900b6)) (q (w 0x20a202dc011005e 0x432076c817009e 0xc747438879085e 0x3b426580f9866e) (w 0x19440c410d8046 0x16c01180ed021a 0x40ac3a0405b8022 0x185429786fd0e46))) (q (q (w 0x208c40c88b1077a 0x196017854701d2 0x1fb401b804f0fcd 0xd7c00880650046) (w 0x2e44747402380b6 0xde2a38d770092 0x208c40b8b7f1d1d 0xbc2a38d77006e)) (q (w 0x132c07c87e4806f 0x3d43f18011006e 0x8e00180230126 0x33201bca070fcd) (w 0xdc3f680030a12 0x460118011018a 0x142c02b80db1195 0x8c00880dd0006))))) (q (q (q (q (w 0x460ee87eb0006 0x8e00880470005 0xc0088b1d09fe 0x140c3f6403791b6) (w 0x440018023008f 0x54a011c8db006e 0x4bc282809307da 0xde00880030046)) (q (w 0x38c66e814b1f75 0x4bc0178b1d09fe 0x12600880030046 0x4bc0178c3b13dd) (w 0xbe00880030046 0x15e01b80490fd9 0x15c01789051cc9 0x12400880030046))) (q (q (w 0xdc0248047006e 0x1f8a008c0110006 0x404888402399de 0x32f400280030aca) (w 0xc6ec812f097a 0xde4e287b4805f 0x236a023ca5509a9 0xbe3f68b1d005e)) (q (w 0x12600882651f9d 0x1fb40178ea90005 0x4440118272805f 0x62c28184dd02a2) (w 0x1a0a011c003005e 0xc36986970382 0xaf426280ef0022 0x3524007858519f2)))) (q (q (q (w 0x14174807f190e 0x62c281814f211e 0xbc0118003025e 0x1fa402e84848047) (w 0x1e6416681a10fce 0x4478880490dc6 0xbc63c8023063a 0x1640084023803e)) (q (w 0x3c407e800f0062 0x137413980030046 0x22479e40238fca 0x104422b900a805f) (w 0x13dc002807f0bbe 0xc28283d7025a 0x14fc77687e28093 0x14141eb812d09ee))) (q (q (w 0x9cc3f980110006 0x12602487f109ba 0x21e419789550f45 0xecc20586590cb6) (w 0x62489e810117da 0x1fc01880090046 0x4b427b853f1a4e 0x44001850507ae)) (q (w 0x440e68049000a 0xf5c09684f70a7e 0x9ea018c0030a0a 0x137401883fb0956) (w 0xc63f880490022 0x446c58eed1041 0x103c1c081f90fe2 0x12401887f30bd2)))))) (q (q (q (q (q (w 0x1fc1eb84f70a7e 0x140018505025a 0x3a7c29a40318022 0x1cd43f48c110cd2) (w 0x3904102833b17b2 0x4418382a703a2 0x1240788ce28093 0x444643800f01ae)) (q (w 0x8c0c487e31b26 0xc11a80110a0a 0x1f8c7bc80108093 0x8400840498092) (w 0x12413940218c12 0x1fb401887f109ba 0xf3c5c283b28063 0x2fec8058d2708c6))) (q (q (w 0x1414004812d067e 0x6845d7400987aa 0x267c0e387ef0b9a 0x402c1c083a30222) (w 0x442ec8301081e 0x33e40078e2707aa 0x142828009005e 0x124c7bc40098006)) (q (w 0x4400180050a0a 0x2601887e30012 0xbe001802304be 0x1fcc28280210fe1) (w 0x9cc3f18003005e 0x2fbc007402f89ba 0xc67c85050f2e 0x1fba018cdcb1a92)))) (q (q (q (w 0x124c2f28381207a 0x1428280310fe6 0x372c6a480030022 0x164a004c009005e) (w 0x2400180230a0a 0x39c09a83448013 0x3dc400487e70fe2 0x1fb2017c4cb0022)) (q (w 0x8c001802f016e 0x97c3f6402f8c7a 0xbc0118003163a 0x1fca017c4dd04e6) (w 0x8601787f10042 0x8427f85031959 0x1f8c26e82730006 0x12f482380468043))) (q (q (w 0xbe010800309fe 0x97c3f94031963a 0xc01887ed0046 0xbe01787e88063) (w 0xc09d81990fcd 0x842d7800909ba 0x9cc008802f0062 0x11a010c7e309ba)) (q (w 0x2c7427f84bd10fa 0x1fb401080230006 0x108c05280d0805f 0x42f41ed829113a6) (w 0x378c4f98d250072 0x5544948095001e 0x65c281908f1456 0x8c0048011005e))))) (q (q (q (q (w 0x260018021025e 0xc22010cccb0fc9 0x24f4787803b11de 0x3ac33982ab1132) (w 0x14e419985310ff6 0x38b46bb85471d0e 0x44001813b1b5e 0x2c2c0084023863a)) (q (w 0xc600487ea805f 0x3dc42a38e61117d 0x38e400140398022 0x1fc2023c7ef0077) (w 0x1263fa87e7176e 0x15e00884ab008d 0xa9c845811d117d 0xe601c88810022))) (q (q (w 0x1b40bf8e8d0611 0x1b6411e870d040e 0x36ec49f819f0dce 0x4ec01c81c915de) (w 0x44153811f0006 0xe61af803100ae 0x15e3f382350fdd 0x1663f98dad0fcd)) (q (w 0x1cbc3b88e5b117d 0x13c3438f711d6a 0x442c46b405b8022 0x1e44163861d0bee) (w 0x13c02d81a11eee 0x3dc401c87ed00b2 0x7ea02cc0310022 0x41442658057009e)))) (q (q (q (w 0xc402c80030022 0x1fd450b8e66809f 0xc28481970d9e 0x13c01c87ed0fe6) (w 0x8d4433405991b6 0x17b4210405b908a 0xc28480110fde 0xc02b87f50d9a)) (q (w 0x4402c9051009e 0xe646d80390fda 0xc09d81050165 0xe43f1404f8022) (w 0x91475a81d28073 0x297410c4057947e 0x36bc05583130a72 0x14c4001813b0d0e))) (q (q (w 0xaec1f4874080b3 0x30fc29c817f0e1e 0x11e400880030276 0x3c8c018405d8a62) (w 0x64c62540398072 0x53c64f891680cb 0x44fc0a8407f811e 0x22608081890a16)) (q (w 0xda047d1111ec5 0xde00887ed063a 0xc741de828f0999 0x375204ac0110062) (w 0x7b422e8461135a 0x42a41628f45091e 0x1fd43f880a58c46 0xc11a81870012))))))) (q (q (q (q (q (q (w 0x164401d80950fe6 0xe416c87ed0046 0x1fba01bc0370062 0xde18e8037005e) (w 0x36204acc210021 0x8c02384791e22 0xdc04a803905b2 0x8e00880310fda)) (q (w 0x1eec0dc88b90f85 0xda4137826514fe 0x11402182f5065e 0x3c0158681120e) (w 0xeac7b184d5122e 0x40482d8b5f2222 0xc7401880110072 0xc11a80230a12))) (q (q (w 0x2a342ab8422806f 0x1fba021c6c9142e 0xde0088c21006e 0x3c3408fc9120d) (w 0xeac5af84d5122e 0xc82d81010a12 0x308401c87ef008b 0xdc83a832f0046)) (q (w 0x1b2c4a940238022 0x13e0278030806f 0xff45a183bd0891 0x30dc23d806d0702) (w 0x4401c80030276 0xdc3dc40958062 0x232c01c87f5012a 0xec02787f30006)))) (q (q (q (w 0x1fd204ac7ed0046 0x15c7cb40ab809e 0x29422440578062 0xe4004813b0156) (w 0x164402b8003030e 0x4446318946814b 0x2d462d82850522 0xe41a880030062)) (q (w 0x4ac33d8cde8157 0xc8c3ab910303da 0x1634055832b13f6 0x21b441a886906a2) (w 0x240278057014a 0xc0c385910072 0x1fd401b87e480af 0x151c3f98003030e))) (q (q (w 0xe404a803b00ae 0x8d43f680230062 0x17b43da40378006 0x11e0088591008e) (w 0x4ac0a484a5001d 0x1f940328d7f04a2 0x16402e853f0fea 0x18f402380b90076)) (q (w 0xe42c88235006e 0xc43f68023013a 0x211201bc0030202 0x224365883f0136) (w 0x1fcc46587e512a6 0x4401c82d90006 0x2dbc1338e208077 0xe142988e33134e))))) (q (q (q (q (w 0x1ee44188c3700da 0x44018803905b2 0xe44f48952808f 0x13c46580470fe6) (w 0xee01180030076 0x40441488ad00fd 0x25347164047830e 0x1b2c41f88451616)) (q (w 0x11c1a5829d0112 0x27401c80110fe6 0x15e00181870062 0x278a02cc0230fc9) (w 0xbc18a837504a6 0x40414e86cb10ce 0xe4001834b030e 0x80c0e3830c80bb))) (q (q (w 0x2c6c1318adb0522 0x21b40d0802f062a 0x164027805d10ca 0xe401d818700ae) (w 0xdc00187ed0046 0x25ac622403b8022 0x1f9404487bb152e 0xc01c863d0022)) (q (w 0x20fc4b58790809f 0xc02780470112 0x44018809d0072 0x15146f440478c7a) (w 0xb1c2ce8dc70cde 0x17c2f98d751d0a 0x11e401880110342 0xdc01d80470fde)))) (q (q (q (w 0x159a01bc7ed0046 0x101c65180430a4e 0x1fcc4198587093a 0x41446c5859f1206) (w 0x279441481a11616 0x15a4008809d0012 0xe04080818b0a12 0xe40018c5520b6)) (q (w 0x260188023006e 0x122c41b8a490af9 0x114047832f1576 0x416c080818b0a12) (w 0xdc01c800318aa 0xc5406f403b8046 0xbe1f58831005e 0xac41a85ed0f71))) (q (q (w 0x24017808f0076 0x44080905b18aa 0xdc0c585090072 0x2743f480230006) (w 0xcdc5fc40038062 0x46097820a8013 0x1232011c1231239 0x3d8c111802b8006)) (q (w 0x3174835827d149e 0x39aa017c0030b1a 0x183c17d803d200e 0x3dbc7368af105ce) (w 0x46c19b889719ce 0x1022018c271080a 0xe7c28385d50866 0x3a01bc0030b1a)))))) (q (q (q (q (q (w 0x3a01cca851ebe 0x33c41fc88df148a 0x59c0db8941086e 0xc36e858d0bae) (w 0xf5c040840e8077 0xe7c1c784fd0bc6 0x2a1464b403d8006 0x28c2022c0030266)) (q (w 0x1d0c15a86dd0bc6 0xc05440478006 0x15e00186e8809f 0x1faa02cc00311c9) (w 0xc34c405d80a6 0x332c1b9840280bf 0x8d416b831500be 0x19600186dd1f42))) (q (q (w 0x1740328ccb0f99 0x19620987c680bb 0x17602e806d8fda 0xd6a03fca510b4d) (w 0x352420440898006 0xe7c2f18cc30a0e 0x22402e40958006 0x14fc48a80ba80bb)) (q (w 0xcdc001830f10f2 0x217204dc7e50fd6 0x300411240a58dbe 0x14e429888d70153) (w 0x2794716833b067a 0x3e8426585911996 0x67416a40ab8006 0x72448e8203054a)))) (q (q (q (w 0xc5418c8163176a 0xcdc4608e6f03b6 0x10fc31e80b38006 0x3e8484a88a30846) (w 0x193205ac0030a12 0x339c0c183190e4e 0x152c308827106da 0x21e446080b30a7e)) (q (w 0x10fc35080b50da6 0x3e8484a88a30846 0xcdc05587ed0a12 0x17404d87e50006) (w 0x2a4495405d8f8e 0x176044805c8137 0x175c0b383ad0b51 0x1fca054c0030dba))) (q (q (w 0x1847b440ab80be 0x314c038853907fa 0x1fc423c83bd07d2 0x164471c80ab0a62) (w 0x104c3f687eb0996 0xb5c02f80a900b2 0xc7d086dd14a6 0x1e9429c874080c3)) (q (w 0x43ac19a80ab8c3e 0xef453585450a82 0xc22059c1d11efe 0x19842f8869f157a) (w 0x7cc3428a030472 0x188c21f8455165e 0x3d1416290130686 0xc2e98c5d2152))))) (q (q (q (q (w 0xb6405987f10fea 0x18f413984dd046a 0x43ac22280aa816b 0xef453585450a82) (w 0xb52055c1d11efe 0x1a7c18a90530b46 0x1a1450186610be2 0x11545978c310dea)) (q (w 0xd0c31183b508ba 0x174c8548f452026 0x20dc055883318ba 0x3e8416c863d016a) (w 0x9cc26e82350272 0x14441f340ab8006 0x2b4c3b7876b00ce 0xedc56240b59bfe))) (q (q (w 0x2d440a8f690a8a 0x11e42988f4b0bea 0x132c2c887f304e2 0x9cc71c80ab1f42) (w 0x2ae001805d00c2 0x2ac05ac0031199 0x34b402187f48157 0x2de2458509131a)) (q (w 0x2dc3fa80d50fe1 0x425421184dd046a 0xc4518fa10a12 0x1b246288832816f) (w 0x2dc41b855d01aa 0x108c26e82350272 0x228c7d08509212a 0x378c86640b78006)))) (q (q (q (w 0x7240ae40b98f6a 0xdb44d281810222 0x1fb469682711d8a 0x1fcc2f680b88177) (w 0x425421187f50aba 0x2dc4518fa10a12 0x9cc05587ed1c72 0x176001805d00c2)) (q (w 0x18600181bf1345 0x3efa02ec05d0f8d 0xef47bf8c530856 0x1d7c17240ab88f2) (w 0x3d2c2888fb10bea 0xb8a05bc33119ea 0x2a7205cc2e7164a 0x39d40bd840d144a))) (q (q (w 0x210a062c687066e 0x3360f58857007a 0x20f482583131f1d 0x17c482540d18d0e) (w 0xcec19e80d10146 0x1b7466c86091496 0xec41440a38006 0xf441e8841017e)) (q (w 0x20ec2f18cb6807b 0x1b742c880a3007a 0x9cc00180cd0c7a 0x17406287e4807b) (w 0xae407d82d28147 0xc9c0f08038818b 0x28c14c8811041e 0xc36e82d90bc2))))))))) (q (q (q (q (q (q (q (q (w 0x16bc3438e9f0fe6 0x2fd441940398fda 0x1b7401780bf0147 0x336001803900ba) (w 0x21a405f803b1069 0x33601c805d019a 0x33442e802f10bd 0x2fd4416402f8072)) (q (w 0x1b740178851017e 0xbe139800300ba 0xcdc19d80851689 0x11e48848cd90c12) (w 0xc05140398d0e 0x21401d87e4810b 0x18f436e8039017e 0xbc01e87ed0006))) (q (q (w 0x7a4539403980ba 0x5ec61f85390a62 0xc5fa403b8006 0x154c21f808e8147) (w 0x14e4298851509b6 0x31c0bd803b187e 0xe41e2912b0146 0x4ec01e83eb005e)) (q (w 0xbe001805d0dba 0x369a01cc1eb0fe5 0x178414c821700aa 0x1f9201dc0030dba) (w 0xbc36e8fc10146 0xbe3f6800300ba 0x1faa01ec6df1075 0xb52047c0030dbe)))) (q (q (q (w 0x34615280cda256 0x210206ac08f005d 0x1e1c4d282e70b6e 0x46c3438337215a) (w 0x7ac04a884281af 0xab41df8cf281b3 0x42b467689a505ce 0x46c34386a5066e)) (q (w 0x1fd401987f081b7 0x36c1c385e101bb 0x88a06fc56901b2 0x332071cbbf0b06) (w 0x386c00780e3056e 0x17c41978e87062a 0x59c0db81b1199a 0x178436e86a51066))) (q (q (w 0x3d5c41940cd8006 0x33441b80330d92 0x3642f0803b01be 0xbc02e80d50fe6) (w 0x12ec06886748077 0xc6455e821b0ee6 0x33645788391062a 0x1a1c19b89651982)) (q (w 0xc36e84cb0b22 0x28c41640cd84e6 0x1b7406680030dbe 0x175c42040cd8006) (w 0x46c06d912701ae 0x59c05488d881a3 0xc89586dd0b1a 0x46c3a781590fe2))))) (q (q (q (q (w 0x25406887e7070e 0x3462b480cd0c7a 0x20a206aced50fbd 0x182c15840d78146) (w 0x290c7e5852f096a 0x3661de888915ee 0x282410f822b1c25 0x250421b8e1b0c06)) (q (w 0x16342eb81670152 0x36e001863d0dba 0x35c06d80d90109 0x254066811b01a2) (w 0x17401785690076 0x312017c0030dba 0x3004816403b8006 0x21045ab8f291726))) (q (q (w 0x2165d18b13052a 0x3ca45c98af31981 0x2c4c14a40958d0e 0xa404285af012a) (w 0x35a42d78084818b 0x10ec42b912b012a 0x1a7a042c003018a 0xb8433682ad1bb6)) (q (w 0x390c132836506ce 0x215204ac06f03a2 0x5ec3f38095014a 0x7244ea40958006) (w 0x3b4418c8367176a 0x9cc3438d5d215a 0x2542d787e700de 0x217a04ac5910052)))) (q (q (q (w 0x5ec04a88570dbe 0x9ca042c003010a 0x256042827111ea 0x9cc3438d6b0fe1) (w 0x31601b80e0814b 0xf6001803d1079 0xf14673912b1835 0x39fc0ce808f0006)) (q (w 0x5ec05280c5007a 0x21431e8271012a 0x21602e813b005e 0x36ec6cb84eb1eb5) (w 0x46c3b28967096e 0xc60188348812b 0x22440bd81eb0fe6 0x218431188c6814b))) (q (q (w 0x1e1c06e80030ba6 0x22440bd8fc50ba6 0xc43f980a51cb2 0x174042889102f6) (w 0xc1c5a44085805e 0x29603781d11c86 0xe458981790fe2 0x2b947188398818b)) (q (w 0x2f475e801b0856 0x7445e78e43014a 0x2152052c00300de 0x3143f680a50dbe) (w 0x164426580391626 0xe205ec2730006 0x57c0f740c59626 0x447c067816f0056)))))) (q (q (q (q (q (w 0x174c0308c5d2256 0x1f94001906b0b1a 0x2f406287eb02ea 0x2960528b1280c3) (w 0x1f9a030c0610fe5 0x1fac001912b1ad2 0xc245c88734817b 0xa7c76883170ada)) (q (w 0x12f402b806f0d0e 0x21405e87eb00c2 0x15e139805d005e 0x18670a842b05b9) (w 0xe40378ed1136a 0xe608d8f6f0996 0x258c7258539039d 0x35205ec11b0802))) (q (q (w 0x1f9a062c83d0baa 0x1fc40628037806e 0xe404c80bd0c7a 0x2f652c811b1ede) (w 0x1c2478b8d3f1c59 0x2f403785ed0286 0xbc7b780390132 0x17402b811b010a)) (q (w 0x381c6b68dc28073 0x1b2c42081d11cfa 0xa4218882911e2 0x46c26e85910fe6) (w 0xbc04280391c6e 0xafa014c05d00ae 0x46c0e88e070c1a 0x175446c85a48133)))) (q (q (q (w 0xc895858d073e 0x2c3c88f87e7017b 0x25b404c87f10fca 0x18f402e8057005e) (w 0xc04280390052 0x61404a87108133 0x3924448814100c6 0x25608d81d1146e)) (q (w 0x21ac419801310b9 0x2afc0b540139082 0x3cec88f819d017a 0xc31e883d105e) (w 0x18f404a8013006e 0x17402b80850132 0x38dc01780290072 0x4e02e802f00ae))) (q (q (w 0xa602280590f95 0x1f3c54281e5008d 0x164420f8dc1192e 0x24aa017c0030dba) (w 0xc2429887291f5a 0x35dc29c8e8d1b5e 0x547b440378a8e 0xef41fe8c530a72)) (q (w 0x208c23c83e90a62 0x1fb402f80a9104a 0x104c6e082d714a6 0x1b7426585911f42) (w 0x1fac01787c70006 0x3e8400840158052 0x1f8c008c7c70006 0xa600987eb000a))))) (q (q (q (q (w 0x1f8a017c7271e95 0x44ac66d40398026 0x398c77040458006 0xe84298836b00b6) (w 0x6ec00e89cf062a 0x34a448b8a411082 0x4e411a8dc113ca 0xad407b84cb0b22)) (q (w 0x26a023c7c70006 0x14e441985311c1a 0x132c6bb8daf140e 0x15e00181391f42) (w 0x1fd44e780f3156d 0x370469481bb00ae 0xc15a80f70272 0x543f680470f8e))) (q (q (w 0x19401480130072 0x151c61f8036802b 0x84c12790e48053 0x325a023c1e5041e) (w 0x215a02bc0032256 0x410202cc8431ad2 0x16e66c8a4b0a72 0x35a44288855105a)) (q (w 0x44ac87b80f7008a 0x16c414405d8006 0x3dc02e8841007a 0x1faa02dc00321ee) (w 0x16402d82951ad2 0x166001912b03d6 0x15c87b804f0fc9 0x5401c800300b2)))) (q (q (q (w 0x7ac15987f280b3 0x5401c805700b2 0x1766ed8e8680b7 0x1963f8890f0fe5) (w 0x116421804510bd 0xb540ce90870405 0x2bb421683150632 0x7ac032804504e2)) (q (w 0xad407b801d00b6 0x164009803900ae 0x43dc3f280032256 0x1f92009c0030072) (w 0x13c022c00321ee 0x5401c80570026 0x560018b008027 0xe6007808710f5))) (q (q (w 0x1fa202bc0131639 0x8c403f40598026 0xc36e8217044e 0x196009807480b7) (w 0x447c46e897d001d 0x16c6af407f8006 0xb3c04082b7042e 0x178c36e911f02c2)) (q (w 0x204353405b8006 0xb5c528821700fe 0x1b74009911f0532 0x2203fc0030bc2) (w 0x1a6473788470a06 0x1f4409c882b08d2 0x15c42480030026 0x1a643e840858026))))))) (q (q (q (q (q (q (w 0x15f2043c0030026 0x20e4455849d15f6 0x1a1c09c882b066e 0x4c424818b08d2) (w 0x436449640958006 0x58c5da81730392 0x21e422683150632 0x2541f588c103b6)) (q (w 0x4e44158469066e 0x213442585d30b1a 0x4c02b88490316 0x214043800301fe) (w 0x21600987d1109a 0xb4a043c003059d 0xc16840958006 0x26e00182d48133))) (q (q (w 0x44aa054c00305ad 0xc07d40bd8006 0x336001810e818b 0x69a067c0030571) (w 0xc15a40d18006 0x35e00182b681ab 0x21ca06cc0030355 0xc47f40db8006)) (q (w 0x37e001899481bb 0x29da071c0030e59 0xc5cc40e78006 0x3ae0018ab081d3) (w 0x2b3a076c0031595 0xc59640ef8006 0x3d60018c9a81e3 0x348a07cc0031965)))) (q (q (q (w 0xc69440fb8006 0x406001878881fb 0x28f2082c00315f9 0xc3a2410d8006) (w 0x46600188dc821f 0x429208ec0030dbd 0xc641411f8006 0x48e00188de8243)) (q (w 0x3da092c00307bd 0xc0da40f78006 0x4a60018dc0824f 0x51a095c0031799) (w 0xc083412d8006 0x4d60018c5c820f 0x228a09ec00321ed 0xc07f41478006))) (q (q (w 0x5260018fa081ff 0x44b20a5c003223d 0xc0cd41518006 0x55600186dc82a7) (w 0xea209cc0030271 0xc6f541598006 0x57e001850e82bb 0x720b0c0030365)) (q (w 0xc3d3401d8006 0x59e00181ac82c7 0x1d0a0b4c0031f0d 0xc64b416b8006) (w 0x5be001834e82db 0x14320b8c0031481 0xc1cb41778006 0x5fe0018e0c82f3))))) (q (q (q (q (w 0x184a079c00301e5 0xc09941818006 0x6260018c7c8267 0x1d4208bc003022d) (w 0xc084418d8006 0xe00184ae8213 0x5a42f188c30071 0x14ec78c403982aa)) (q (w 0x164446086170c2a 0xcdc00980070fba 0x17c00980070fba 0x1fc3e64169810a) (w 0x1fb20b4c05f02d2 0x2400f419380ae 0x8a004c0b50a06 0x2a842e186170c2a))) (q (q (w 0x744003809d21ae 0x64c00480130272 0x81a004c08502d2 0x38041bd892f04c6) (w 0x8e36781910296 0x22d2004c0090f8d 0x3b2c55e8e870a66 0x230430b8ded0a76)) (q (w 0x137421d833710f2 0x4e441a85af0b22 0x1f6c042809d0fd6 0xac37840098012) (w 0x230418c8a6482d3 0x11020cbc1db10f2 0x9940e4818b01fe 0x17c2818337032e)))) (q (q (q (w 0x27413980090326 0x1fac09c87e5010a 0x235a02fc085013a 0x3cfc211853b02d2) (w 0x17c42fd844d0a66 0x230430381271982 0x4d42c68013066e 0x4c0c64169a0d6)) (q (w 0x38d44b481f2831b 0x373c21141998b96 0x22c4111853f0056 0x52c0cc86070c4e) (w 0x1f340c686cf0322 0x1f4c471906b02d2 0x174c019809d0fba 0x17c3ec858d026a))) (q (q (w 0x1fcc0c98009010a 0xcec08f805c8013 0x17605882e08067 0x3a1c11c8d9f021d) (w 0x172c2f881c703e6 0x163400981271c6a 0x2ea43f4405f8ba6 0x21619b80570026)) (q (w 0x119452f40b189ba 0x1ccc39783b90dca 0x2c400f412791ce 0x2c600981dc803f) (w 0x2c20b4c53b1381 0x1fc3f2401f803e 0x1c142c2407f803e 0x140424e818d8d9e)))))) (q (q (q (q (q (w 0x7c0c980570fca 0x164405288388333 0xcc02e40a58026 0x7440378ed1060e) (w 0x21e430a81688067 0xcbc011405d9182 0x294019882900ba 0x64c02b859103a2)) (q (w 0x4ec0cc84dd003e 0x2292019c00900fe 0xac21184250a66 0x181c31388b10446) (w 0x1bc768802b80be 0x20a42c6813520d6 0x17626e80571066 0x1bc768816910f1))) (q (q (w 0x4ec570802280bf 0x17c197884100de 0x6643f340239082 0x137402b802a80bf) (w 0x3b4483581350b1a 0x174011805f00de 0x1fc0cc803300b2 0x240c9801f09ba)) (q (w 0x2c426e827300ae 0x24ac45840098fe6 0x7e29d8533114a 0x262004c0090fc5) (w 0x233c45240238296 0x16ec28d84470cde 0x7443048eed1af2 0x64c01c87c68057)))) (q (q (q (w 0xc5407f80a88067 0x1f940aa800912ca 0x2a6404b40398272 0xcbc31e814b02ca) (w 0x22c43e68cd91ec2 0xe43ec86091d16 0xce019800900ae 0xcc01cc00b022d)) (q (w 0x1a84004863d0026 0x201c2bf40338326 0x14fc02d86a10da6 0x2431e86091162) (w 0x137404281930a02 0x17402d883280bb 0x14f202dc4dd010a 0x15c37187810a36))) (q (q (w 0x182476c88b1173a 0x1760048cd9067a 0x56c08982af0945 0x1c1c0eb851b024e) (w 0x22c45ce87e70436 0x17466c833d0c12 0x1fc4019805b0012 0x16e06b82228067)) (q (w 0x18f400980390065 0xce0c986a10012 0x2c4a005c00b0fcd 0x1cca01cc713030a) (w 0x724399405d84d2 0xe601c805d13aa 0x40a02ec1130281 0x2c42085011852))))) (q (q (q (q (w 0x2431e835f0da6 0x20541e6405f8a7e 0x17c61e800100ce 0x14642918675055e) (w 0x1da43b98f4b0ff6 0xc6455e81750306 0x184429f8ec506da 0x2304369887920d2)) (q (w 0x1374350863d0b22 0x9c419b835f0326 0x2434380331ad6 0x1fa401587f080bf) (w 0xcc26e80570026 0x64c350800b0012 0x3a8a005c0090c7a 0xae38488790a36))) (q (q (w 0xe2033c0b50f8d 0x19c037802b0676 0x137402b800b0bda 0x2602f80090066) (w 0x2c2005c0cf001d 0xdfa004c0650012 0x52c0c8837d05ee 0x243f1402b8d9a)) (q (w 0x317c2f080468013 0x554009884d0fa2 0xce004816d02d6 0x240b681330209) (w 0xcc02bcff70073 0x178402381048067 0x5b40aa8013109a 0x372023c00902d6)))) (q (q (q (w 0xdac19782f303be 0x5ac18a813f0222 0xce0198009003a 0xa644fd81df041d) (w 0x55400985e11542 0xe4019800902d6 0xce0238039177a 0xe4423890f08d1)) (q (w 0xcc00480f71096 0x54a019c0570026 0x9fc0ef820d21b6 0x554009882b13f6) (w 0xcc004816d02d6 0x3fc092401380ae 0xd7c0ab85370faa 0x2df2019c00900b2))) (q (q (w 0xe63728b130966 0x3dc2c8885d1b22 0x36429b80130012 0x1c6c3ae803316a6) (w 0x2e4c794872f0e66 0x2402c801d0b22 0x21dc6a740338026 0x292400480d501fa)) (q (w 0x2400180f3065e 0xe019835f0f8e 0xce00985910071 0x36448a48361032d) (w 0x3643ae87330066 0x15445a9872f0e36 0x3ca45c986870b22 0x2400e80590006)))))))) (q (q (q (q (q (q (w 0x452401940398026 0x1d7406c803904e2 0x2d4c39787330e36 0x16440018b931e52) (w 0x4c0048059003a 0x162001c7eb00ca 0x1f940018013813a 0xc078816e8007)) (q (w 0x4c00480d50fd6 0x2635080108007 0x4606681610129 0x3c06281310249) (w 0x4606a81330022 0x1fa402980bf0fc5 0x4e3f287ed0fd6 0x1fb400880e90011))) (q (q (w 0x14dc3f587e90026 0xc3f740138fda 0x3c0b080a88067 0x11e09190c10073) (w 0x14e04081e11105 0x2bc3688eef0429 0x1ed45878c6f00f2 0x78407787e700d6)) (q (w 0x35c111800f04fe 0x46404c816702c2 0x1a8405e80a30296 0x48c01c4057897a) (w 0x22402b87e88073 0x2f401140578026 0x15e02b87ec8047 0x15c00980e90111)))) (q (q (q (w 0x47c43c40138fda 0x4e29b801280af 0x1fb202cc12b0fc5 0x17458240138026) (w 0x3abc0c280691c92 0x17620d876f0e2a 0x17e1c989511d55 0x88a009c0130fd5)) (q (w 0xe40b380d700a6 0x2f4051814b0046 0x3ed41e9800e8073 0x389c5ef909116be) (w 0x3aa01fc50b007e 0x176c141818100b6 0x86010801280a7 0x21e445883331d1d))) (q (q (w 0x3cc007405b8a8e 0xda032c15f0312 0x24c3db881902fa 0xde4118053011a) (w 0x62407589170219 0x209201bc03701aa 0xde01b886900ca 0x1f8c2a3841721dd)) (q (w 0xde02d87c7006e 0x22b40c4891702c5 0x281c04e8aa11052 0x105c419406589ba) (w 0xdc3e6881700ca 0xde01080130a8e 0xa42068531167d 0x5ec29c8b8f0ae6))))) (q (q (q (q (w 0x1f9434380130a8e 0x2672014c0370042 0x16c88889591806 0x1a1c2a387cb118a) (w 0xfac05e8ccb0996 0x14e46d7831e806f 0x2062032c5470d0e 0x3a1c02d800d006e)) (q (w 0x14e4032801d06c6 0x332c6d7887916fe 0x3dea006c0130a8e 0x3ec68085f10cbe) (w 0x28cc743802d1c4e 0x37c07583150386 0x205c06a81710252 0x52443c832f0042))) (q (q (w 0x151c00688350f9a 0x1a8436a80130052 0x194009400d8006 0x343f2817b0043) (w 0x8400e901c801b 0x2a8400984dd1996 0x3600984dd001a 0x1352010c0df0385)) (q (w 0x145405e80230d02 0x26d4044800c8053 0x3600680590026 0x386458c85310c35) (w 0xcc2f986870a8e 0x2082006c00d0026 0xc41887d702fe 0x26947838aa88027)))) (q (q (q (w 0xb608d8337112e 0x2aba006c00d0fd9 0x38c0d18675096a 0x1bc1e540378dca) (w 0x12dc6cb814309d6 0x424202ccd3b022a 0x207202dc503097a 0x3e44bc4065823a)) (q (w 0x3fc0c581791c22 0x3fc68c40698a06 0x14ec08e87d080d7 0x15a40b44079801a) (w 0x230443c844d001a 0x4743f4407f866e 0x1fe006807f010b 0x34c2049c1d90019))) (q (q (w 0x25dc5d4853301ca 0x14ec00685691032 0x39446b40978006 0x2ea41c485330672) (w 0x14ec00685690fce 0x25e04b801d1726 0x29629d85330d59 0x22bc4f9867d226d)) (q (w 0x14042ec82ef07aa 0x2a405287f08153 0x24c3f1801d1726 0x23c3f440a5801a) (w 0x29404b808f801a 0x63203fc07f0066 0x14043f2800d0ad2 0x25e03f800d093a)))))) (q (q (w 0x15a4751833b0d59 0x39400f80c9001a 0x2ea41c48533067a 0xcc00685690fce) (w 0x1f9200fc097011e 0xa1c4ff407f80fe 0xa6436781910296 0xd4006408f801a)) (w 0x7e3f5801f00fe 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,229),(2,2089175),(3,2089172),(4,968391030154977304),(5,12013584516),(6,1835135),(8,968391030759415848),(9,58032608756069004594192408),(10,14497259730),(11,123708547711060),(14,12281454625),(15,132499674890326),(16,8412517029064869969961),(17,14295769266),(20,8265105232453548122264),(21,140202833616936),(22,4685977445713609941017),(23,279801652661267639586116714537),(24,34155696570824331819819033),(25,100),(27,36998687058934966994480688202123159357792341606406),(28,1085484621675110440),(29,14295531667),(30,959376678235848776),(31,8892290024611333218344),(33,9408924968811622957216),(34,14295687232),(35,117110605922344),(36,8892348548311711268936),(37,311995045780855014052382294057),(38,959377232287178792),(39,824198868345626649),(40,311995046039271561770748526633),(41,1085494518084599848),(43,69825297096759),(44,98531217826219024204374035),(45,123709488275609),(46,18777292774636671194171268232657444868),(47,55531041792005),(48,3542180232303420710920),(50,1013427026361237558),(51,524312),(52,1013431976378703912),(53,123709554892950),(54,14294974488),(56,255041945181172799619350069264),(57,653661659850430338636724617220),(58,1736830),(60,968357491291824152),(61,279805582297411218033504231448),(62,84121834545192),(64,110510113611816),(66,15101255764),(67,12617924772),(68,1581080),(69,110510717607976),(70,84122371432488),(71,132504104198184),(72,4169423581151026929681),(73,118210989908052),(74,11946721428),(76,12617924756),(77,103366039732372),(78,712789),(81,14295769252),(83,3579060199205053472785),(85,2292167331087456096818049604575273),(86,5476443726140886613743508215889926),(89,2555860939762329313879236085735465),(91,153824579533666830485221564419252733534249),(92,1819488338009464854),(93,19731978312440815498382849707136428345121126416400),(94,1745045),(96,1026930675867852865),(97,1013427027636813924),(99,105561572687936),(100,6913040461),(104,160531382312964),(106,1499315),(109,12617965732),(110,1548462),(111,11946795156),(112,123155503390753),(113,1787960941527588882),(115,8412674679794329682080),(116,53332085645337),(117,14295646382),(118,12617924741),(122,959382182841344134),(128,140200013987863),(131,1013427027905683609),(132,103366039699589),(133,8301994210400779878512),(135,35188466204718),(142,15101255893),(144,117112082825369),(146,105565398417556),(148,117110270623897),(149,12953510000),(150,959350843404001413),(155,4169356017261548478489),(156,1581209),(158,14295769271),(163,123709756711065),(164,14295441557),(165,1581245),(168,12550701204),(172,95118494433425),(174,15235252372),(179,11611185192),(184,117110606323865),(187,123708548259880),(192,1085495065156059176),(193,1153045214563803169),(225,1026915284114505769),(229,1576312652513853518),(241,127005338427432),(243,127005875298344),(249,819750800901324841),(250,4169319985165457760281),(270,855784546461147176),(291,972894631259349140),(313,1032278),(317,100064014549046),(326,126452293746774),(330,109959619199048),(332,132504104607784),(337,589329584920733779387956666376),(345,4169401057655331823641),(351,4648867767190615801878),(373,57733181580107307199561768),(375,70126220946839223790018693),(381,33539064520726),(383,1085491218207924384),(402,132506789158952),(422,140200686117036),(451,38084963779533401053650969),(454,8523409190180961189928),(472,132506252140608),(482,123153758814294),(503,572019282331312175),(509,125352782102614),(514,391843406902665221),(521,15101239449),(549,69825901289551),(557,7637744768020833730696),(563,2555860939762476932879918140325961),(564,14228111444),(595,5608319145300522631185),(596,972895730300788883),(608,1148550411231813822),(620,7859258812693461377060),(623,2089046),(629,47834259382294),(661,123709353959571),(700,47832446869511),(709,3800484196077208526880),(720,59380405968901),(749,132506789404712),(750,128108608430120),(793,801724851949150269),(807,311994743623349229471658328089),(849,572024230469533743),(881,26105823278),(882,222652312633348),(889,3350793),(892,3318031),(896,508963389318815791),(898,12953329760),(917,26374258734),(919,26575585326),(921,27112456238),(922,27448000558),(933,62129655373872),(938,77380660758732454125559833),(949,222657145061452),(956,10805780496),(970,1148541615004664012),(1020,508942495712141344),(1084,8523595838),(1096,47832447057945),(1098,77380144857960215316136109),(1099,572017630178107414),(1108,8523368657783106977924),(1109,977365238222061640),(1120,8523726910),(1131,405366852517576750),(1139,46734479147054),(1141,2988701341749629755430),(1149,140200551833772),(1152,56631627382820),(1165,65289410570967669760229521),(1166,571992890495352870),(1175,900803498021822473),(1186,62129185661001),(1195,1080989267109191734),(1196,972894631259349145),(1203,218254266122244),(1205,1080989268317151304),(1209,11953868503918762827785),(1215,436896997912944662),(1217,4169401049959085973529),(1223,59380406452284),(1251,15301746797),(1259,69825901109295),(1273,972895730301067411),(1274,9408924972660919164967),(1280,1148550411634614491),(1296,67077793423420),(1298,35738289135648),(1300,62129185521700),(1303,631422266376505425373113540633),(1328,508966136420106257),(1340,117659959222405),(1364,4685977453959947149334),(1373,1148550411231887567),(1374,224854490456110),(1380,7047444454062500708488),(1382,27203930345656096844718084),(1397,567488191557713966),(1398,508942496047636512),(1411,7951016559375078141905445860212782),(1416,328785314934104086),(1417,40134926139417),(1419,62129185767492),(1420,69826572492860),(1437,53329065615377),(1445,8523395679932775022793),(1449,22542136057861),(1456,3320765255824458620974),(1459,132506252427473),(1462,59380540940324),(1466,7969952790683379867708),(1469,6778626084),(1472,110621361578704934185320486),(1477,220698924347031577),(1481,69823350923296),(1490,77078245412924138787963070),(1496,132503634845841),(1520,62129185620016),(1529,1144031960344739900),(1533,8523395679932774531204),(1539,463926291318824992),(1540,55531914502217),(1547,2555860939762476901350322098241609),(1555,574472188349523076264823423111),(1564,932347388990988431),(1568,8781695141206379520040),(1600,1085494517682479270),(1619,1819557058157355049),(1626,117659958190103),(1631,436884902143926289),(1663,8892253978219376681096),(1665,70126220906302428560302216),(1669,9408924972109151125670),(1675,100061396803607),(1693,391835709717291015),(1700,123709689569481),(1701,423386197889835033),(1710,572013232131637303),(1714,8892371075659052679208),(1715,1842020079102066713),(1728,34155475169369098644045873),(1747,47832447000584),(1749,51682885181459),(1750,1085491219550249153),(1757,47832447107091),(1758,13503584176538181550119),(1759,116553467510830),(1761,423386197419933721),(1771,999917878961578119),(1775,4685900884520682864686),(1786,3468379744110390091845),(1787,8892402627796626940069),(1795,495452587550908438),(1802,432395047888601164),(1804,572024230469533775),(1811,117111478493317),(1819,391853303446970393),(1821,3800484190580187258921),(1823,55530505183240),(1829,4685972942113311342617),(1832,427884850654429230),(1834,4827785482278566801817606686490711),(1844,70125556787483129102409863),(1846,391851654649405465),(1850,436884902143983641),(1857,4649079462213773115438),(1859,8523710524),(1861,572019281995767863),(1878,463926292795170823),(1890,508942496182009897),(1892,224307956162641),(1899,3763397025106588131334),(1901,1004423124165492876),(1914,56631426015279),(1919,567506335982796876),(1940,571992889958408224),(1951,7248289851),(1957,508966136890007593),(1960,328798509677707281),(1964,9445881521099398504638),(1971,88512363937800),(1974,53332421566486),(1993,463922444773285961),(2002,508963389520404559),(2008,33551454981413505637761079),(2010,117112150016204),(2016,436896996973273113),(2041,62129789771824),(2055,38386900045993434497392686),(2056,110511187370000),(2062,117661972742198),(2075,508967237810921513),(2085,69826572566636),(2086,76775645027646455489872070),(2100,69826572312624),(2116,8302034749398523125920),(2117,4648867770489754763286),(2126,2555863417153749640113457493278761),(2137,62129320009796),(2144,14295408774),(2147,123709353959557),(2159,7933050311282242281606),(2163,596759038582136548216446255279),(2166,1013427027905683604),(2168,123708011634800),(2184,120411020501140),(2192,69826572566629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xdb402a82631ac9 0xbc4088801d0286 0x3540f382ed065e 0x7e00f87f2806b) (w 0x2d2c5fd8dd721bd 0x27420987e880ff 0x25e3e3801f001a 0x392c55485b71cd9)) (q (w 0x345c3f18897066e 0x7a052c7e5003e 0x38c33a402d805a 0x377c39784b51b56) (w 0x3244eb844b11ae 0xd45c987f10b12 0xb41af80a5003a 0xd6019801f0d0e))) (q (q (w 0x32047c08f0149 0x25c01a808f0762 0x377c6d58036806b 0xcc2c480c90896) (w 0x1ccc397801f0d0e 0x1645a98966806f 0x1cbc3b4803700b3 0xde00f8d3b0e6a)) (q (w 0x1cd4397876900b1 0x2e4c01b40599a76 0xb6016801d1e52 0x29201bc68101cd) (w 0xd404b835f005a 0x8144b98900805b 0x1ccc3b086e50346 0xb4033408f8e6a)))) (q (q (q (w 0x26c11781c2812f 0x39c34080a98212 0x2f40a58dad02e6 0x3400185690e0a) (w 0x1dac05c40a5814a 0x3487887e4815f 0x2a40b940a5814a 0x1fa2054c003017a)) (q (w 0x2740168097014a 0x2a200fc035003e 0x252016c0e70d02 0x1fca010c0030042) (w 0xdc011401f803e 0x3201ac0030296 0x271c7a5403780d2 0xdc138836d0306))) (q (q (w 0xcdc00f88790a7e 0x18f43698003001a 0xde350835f003e 0x62c42385090afd) (w 0x183c29f831911ce 0x230443c8bf30c22 0xcdc01b88530be6 0x7c31e86d3001a)) (q (w 0xde00186a106be 0xc64034c8e71035 0x3a1c03286110c1e 0x18f400689572096) (w 0x3942032c003003e 0x21e4308860f0632 0x17cc8258e8700f2 0xcdc01b87d30fae))))) (q (q (q (q (w 0xde001801f00ca 0x34281812f00d5 0x18443078b6080cb 0x412c74387d10a66) (w 0x1f5c2f980790012 0x7c01b87eb00ca 0x1e3c0e540098006 0x18443078d5d157a)) (q (w 0xcdc74588791182 0xde00f800d0ad2 0x184418c811d00d1 0x255c8258e871c32) (w 0x1a1c00f863d001a 0x5a01bc0370006 0x17cc70c83ef11ce 0x7c0068b930066))) (q (q (w 0x5e01b8687003a 0x17cc70c83ef1b7d 0xd7c0088b930066 0x1a1c01b801d003e) (w 0xf601e88388023 0x3ca400b88e7009e 0x9c4834836f0632 0x7c00685690022)) (q (w 0x1fac01b801d0012 0x342008c7e50013 0x22a200bc6e30e2e 0x14041ea89f301da) (w 0xca01bc0d5001a 0x13e00f86092242 0x12a42ac815d2099 0xe34177808b00fe)))) (q (q (q (w 0x18f435085dd07aa 0x1fc40068501003e 0x21400640658272 0x1a44a287e680d3) (w 0x17cc743831500ca 0x13c0088033003e 0x13e00480668023 0x14ec299805f00b9)) (q (w 0x3864004800d0ad2 0x2600f86870be6 0x1bc030851b00ad 0x15a40048093007a) (w 0x17cc70c8b19001a 0x44019804f0d0e 0x1fc2004c7e3003e 0x1a44a287e7006e))) (q (q (w 0x3a1c82583150c12 0x2400f80330be6 0xd42ee8c408013 0x39a008c191008e) (w 0x243f540358a0e 0x476b891c8013 0x2dec2cd80170ce2 0xc643088ddf0856)) (q (w 0x17cc74388c110f2 0xcdc00f8e8b0012 0x60c01740378066 0x152c762836d0632) (w 0x21e483486110a7e 0xcdc01b82711182 0xd7c3698009001a 0x1f8c350801f0c7a)))))) (q (q (q (q (q (w 0x400c80ac805f 0x37d4240839512e6 0x1be443c83610c9a 0x19bc80787610ef6) (w 0x16745bd8abd0e66 0x3404e85691452 0x17cc34386a30632 0x36a000c01f0012)) (q (w 0x386418a8001033a 0x7c01985f31d0e 0x6017801d0d0e 0x17cc34386a3021d) (w 0x408d82fb003e 0x2400f85f31d0e 0x407400888228033 0x181c3048019102e))) (q (q (w 0x3a1c18a80672096 0x7c00680330be6 0x46000800909ba 0x4019801900cd) (w 0x1a0401a84d48033 0xbe05e81910152 0xc5400c8817203a 0x3400880331632)) (q (w 0x400484dd003e 0x2f404c40018006 0x3a1c18a87e901aa 0x27400f80330be6) (w 0xba000c0010012 0x30a004c0030296 0x143ee400d817a 0x45c040118fa6)))) (q (q (q (w 0x7e00082728033 0x2b32008c0010021 0x4583402f884e 0x43fa40358e56) (w 0x108c244803e806f 0x2f428589592222 0xfe3f987c7007b 0x1c0479f801b002d)) (q (w 0x5e2f98b1716da 0x2742348589007e 0xfe000801f0066 0x1f9a027c17d0b15) (w 0x119c7c9403f807e 0x1c42358479182e 0x42c48c09009e 0x274234803f00da))) (q (q (w 0x1f8c0008033003e 0x2f408587ec807f 0x162400b80011f82 0x47e083870fce) (w 0x274234803f0fc6 0x5e000801f0066 0xfe06a83570439 0x5c06a803701d6)) (q (w 0x3aa00bc00100ea 0x3a01fc03f01aa 0x91c863808b184e 0x13e05e852b2222) (w 0x1fca02bc0f51a15 0x1fb40c387b50122 0x5c0bb804d007a 0xdc3f180070f8e))))) (q (q (q (q (w 0x78c15187e6807b 0x15403e804701ba 0x5242ed862300a6 0x4444bf404d800e) (w 0x2f8429c814d1b02 0x14c479f808d030e 0x1fcc2f980c108f2 0x13400187e70fde)) (q (w 0x52401e80170fe2 0xf601b8007003e 0x1c01e84130fd9 0x342a01ec7c7006e) (w 0x370c27681c7076a 0x13608d8a2f0a7e 0x3f043f68507009d 0x1f8c00387f10bba))) (q (q (w 0xf401b801f002e 0x370c4fa84ec809f 0x46c2ed8a2f0a7e 0x352c2398efe80a7) (w 0xd9c1b1864d0e96 0x13ac70a40558002 0x28841c2866b0d12 0x17cc4488055131e)) (q (w 0xc08d87ef0fe6 0x1fc40298fc10fce 0xdc00b80070996 0x1f8c01e801f009e) (w 0x21ac01f8006807b 0x104860403f8002 0x59c043809505d6 0xbb401b800711f6)))) (q (q (q (w 0x5c01f81e705e2 0x5e3f2803d01aa 0xddc04081810699 0xf6192814b008e) (w 0xe609c80390051 0x1f9c14c86cb0079 0x1fcc2348037002e 0x67426c403d8002)) (q (w 0x8c05180bd0d02 0x8e23480170066 0xa201ec001007a 0xdc00280170272) (w 0xf423483eb0ad2 0xe442f40298002 0x1400b80370056 0x40148469006e))) (q (q (w 0x422a00bc0010046 0x17cc4c78b170ce2 0x132c00340238002 0x11a200bc037002e) (w 0xcc401a40298002 0x61c48d402b866a 0xb9c65f81110f7a 0x20ec2c481d10056)) (q (w 0x934873402b802e 0x32041e88e6903e6 0x18a4015828d0bb2 0x2564211843f0912) (w 0x31c41d850b2222 0x5c0018005017a 0x3bd415f402b8002 0x5c00081d105ce))))))) (q (q (q (q (q (q (w 0x2f4808814e806b 0x23a01cc7790a16 0xb9c19a83310192 0x1f9405380390222) (w 0x5c75681d11b76 0xa4019802b0fce 0x1f940538016807b 0x40442ec8d02807f)) (q (w 0x444421184890fe2 0x1f9c2858959017a 0xcc015803d007e 0xdc3f987c70052) (w 0xae3f180890fda 0x389c3dd81870195 0x52401080eb04ae 0xdbc131826f002e))) (q (q (w 0x940b88315003a 0x4a406a81490042 0x389c414403d802e 0x494010812d007a) (w 0x37c47d82ed0272 0x35401b80290292 0xae3e380170056 0x41c6a487952111)) (q (w 0x10a01ec18b028e 0x62c01e884316ce 0xdc2b488ab028e 0x1a04010402b8056) (w 0xa401587c6807f 0x5c7e080e88057 0x381c2d880348083 0x176401ac7f10eaa)))) (q (q (q (w 0x11e00b80e90236 0x1b2c023804d0069 0x3a408d80410fca 0x2cec00b4035802e) (w 0xac01a87e28083 0xd63f987ed006e 0xbd41978b8b1ce9 0x4440bd80d5038e)) (q (w 0x359c3d54047802e 0x5ec60380470032 0xc00b80e90fde 0x19f41ec80568033) (w 0x43f880491a16 0x80c6538222808f 0x18c0ce8df70dca 0x7b406e81450136))) (q (q (w 0x188c2ec8047038e 0x1ed425080190fe2 0x5ec69d80d50082 0x3a408a8037017a) (w 0x5ec09f80170056 0x4ac3f280350056 0x1f9c3f687f3006a 0x43b455d8fb48033)) (q (w 0x6428380bd002a 0x11a43f387f3006e 0x3b6c5d240198002 0x48434883af004e) (w 0xc0a484231f6a 0x34c0508c38804f 0x33fc013848f08b6 0xec00740279762))))) (q (q (q (q (w 0x482007c08300ee 0x34c1d7848f1f6a 0xd64564825b013e 0x2ec40078cff004e) (w 0x3e001814902a2 0x20c03b800b0041 0x5240a6400b802e 0x29e40ac81c2804f)) (q (w 0x1ed4007800b004e 0x1fc40a480a70ef2 0x141af80b30f8e 0x5c3f684df07d6) (w 0x643f180010006 0xc016400b806e 0x1de4065400f802e 0xbb413182570f6a))) (q (q (w 0x23ec096802506de 0x8407586331ea2 0x5c40ce822d024a 0x7406a835f0252) (w 0x2c3e38017017a 0x2c42005c0370032 0x5c09d8cb501c2 0x2c01b8019000a)) (q (w 0x7458980188043 0x2e0058021002e 0x38dc3f1402180ce 0x143f58025802e) (w 0x11401b80190042 0x1fcc00084690016 0x2d9c0c58042800b 0xa43e381470a12)))) (q (q (q (w 0x81a005c005006e 0x22541318bb1125e 0x39540e381ed0446 0x108c33b86930a7e) (w 0x188c5008f590d8a 0x5c26086c901aa 0x64012801e8043 0x193c3f740258016)) (q (w 0xc00082d90fe2 0xdb41328058804f 0x16bc010832f144a 0x4ec1f5801f004e) (w 0xdc00e80190016 0x8600b8005004a 0x1f9417f81011ecd 0x9401b801700de))) (q (q (w 0x1400c800b0042 0x3ec405740058fe6 0x444298874b08ee 0x17cc5f090370632) (w 0x1fbc2858b750072 0xc00b82710f8e 0x5c3f6807b014e 0x15e42d080728017)) (q (w 0x18846de87f9040e 0x3b243b586f30f52 0x40dc298874b08ee 0x2c41f896b17c2) (w 0x7c138863d00f6 0xc00080170fda 0x3a2005c0050fc6 0xf1200cc0170566)))))) (q (q (q (q (q (w 0x400b80190062 0x207c159827a8033 0x6600080170032 0x2f84298801b005d) (w 0x3e942f990b316da 0xc540b887d70022 0x74002827106de 0x3a0a008c0170006)) (q (w 0xc64323874b0492 0x4c576836d0be6 0x9c41af87ed0022 0x2c00e82d9000a) (w 0x423480170002 0x2c01e87c68017 0x2e01487e7006e 0x400b80e90789))) (q (q (w 0xacc025885a8023 0x9c41b682f905b2 0x5c008801d15da 0x1400c80030002) (w 0x1f8a00dc00b0033 0x15a400f80218062 0x6c0058017000a 0x9247f9800c804b)) (q (w 0xdb41b782f915d6 0x6c000801704e2 0x9400e82d9000a 0x74028836c801b) (w 0x25ac14a80311032 0x6c2b4800d107e 0x2c00282710c7a 0x11a400180170002)))) (q (q (q (w 0xc1fd400b8002 0x9c45f0800d8002 0x6e00b87ed08f2 0x2ac05b869d1d89) (w 0x9c45f0864d1042 0x5c005800508f2 0x143f6801b0006 0x2f84009401b8016)) (q (w 0x1423c827106be 0x6c16c80170016 0x2162009c0190fda 0x423487dd00b6) (w 0x23aa00cc01309be 0x3ec474180bb0392 0x29842b481490a12 0x1d2c32690371e7e))) (q (q (w 0x5c71d82710be6 0x3a00dc7c70002 0x14240ca8b75062a 0x298400d87cb0f6e) (w 0x5c2f983eb04e2 0x2c00280190066 0x6600084690026 0x3cfc0fa8e83206d)) (q (w 0x9ec10381d10392 0x42f9806f04e2 0x82006c00d002e 0x6400680170ad2) (w 0x36009800b000a 0xc543d9818f001d 0x9c41b78413094e 0x1400b801d07d6))))) (q (q (q (w 0x3423480130016 0x2c4c00b400f8002 0x2c006800f003a 0x1f92006c0670017) (w 0x11dc566400f8016 0x17cc5f0874b080a 0x369a009c017000a 0x4c13482bf03fe)) (q (w 0x46c7b6800b0046 0x340008017000a 0xcc00680110fda 0x4f400740138fc6) (w 0x4c000800f88d2 0x3471b88208027 0x4272001c003002e 0xef400185f31c7e))) (q (q (w 0x1bc29884791306 0x5c002800d026e 0x369c40f40038002 0x4c008806f0006) (w 0x40078017001a 0x431c01f80148007 0x5c4148507017a 0xc234800b0012)) (q (w 0x205a002c0170002 0x34002801f1c6e 0x11a400480170016 0x3c00b80010006) (w 0xda000c4cb0002 0x1000e 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  intro h10 h14 h15 h22 h28 h44 h46 h52 h58 h59 h60 h62 h64 h79 h92 h122 h123 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4025,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1001,Z1845,Z2798⟩,⟨Z177,Z1214,Z2033,(R u121 Z2944 121)⟩,⟨(R u78 Z498 78),(R u21 Z1462 21),Z2254,Z3427⟩,⟨(R (R Z799 u14 14) u15 15),Z1712,(R Z2485 u110 110),Z3742⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4057,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1066 85),(R u101 Z1895 101),(R Z2832 u53 53)⟩,⟨(R u78 Z287 78),Z1231,Z2056,Z3211⟩,⟨(R Z533 u15 15),Z1527,(R u46 (R u37 Z2285 37) 46),Z3498⟩,⟨Z898,Z1753,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4107,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1140 21),(R u37 Z1959 37),Z2863⟩,⟨(R Z375 u136 136),(R Z1282 u81 81),(R u121 Z2100 121),(R Z3259 u123 123)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1575,Z2383,Z3560⟩,⟨(R Z930 u81 81),Z1775,Z2626,Z3910⟩⟩,⟨⟨⟨Z154,Z4140,Z154,Z154⟩,Z1180,(R u101 Z1997 101),Z2908⟩,⟨(R u65 Z434 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2183,Z3322⟩,⟨(R u78 Z654 78),Z1608,Z2425,Z3641⟩,⟨Z968,Z1811,Z2686,(R (R Z3964 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4033,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1865,Z2811⟩,⟨Z182,Z1218,Z2043,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u78 Z502 78),(R u85 Z1482 85),Z2262,Z3447⟩,⟨(R u78 Z815 78),Z1726,(R u57 Z2490 57),Z3754⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4067,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1105 85),(R u46 (R u37 Z1907 37) 46),Z2840⟩,⟨(R u78 Z293 78),(R u57 Z1242 57),Z2062,Z3231⟩,⟨Z542,(R u78 Z1538 78),(R u101 Z2320 101),Z3506⟩,⟨(R (R Z906 u17 17) u22 22),Z1757,(R Z2591 u122 122),Z3824⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4115,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1144 21),(R u37 Z1970 37),(R (R Z2882 u52 52) u184 184)⟩,⟨Z395,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R Z2112 u97 97),Z3298⟩,⟨Z600,(R Z1579 u15 15),Z2390,Z3603⟩,⟨Z941,(R Z1787 u33 33),(R Z2641 u123 123),Z3922⟩⟩,⟨⟨⟨Z158,Z4150,Z158,Z158⟩,Z1189,Z2011,(R u57 Z2923 57)⟩,⟨(R u65 Z447 65),Z1381,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3328⟩,⟨(R u78 Z714 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2435,Z3651⟩,⟨Z972,(R Z1817 u97 97),(R Z2695 u124 124),(R (R Z3970 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4040,Z35,Z35⟩,Z1038,Z1869,Z2815⟩,⟨Z186,Z1222,Z2048,(R u121 Z3143 121)⟩,⟨Z512,(R u85 Z1493 85),(R Z2272 u124 124),Z3471⟩,⟨(R u78 Z819 78),Z1730,Z2541,Z3765⟩⟩,⟨⟨⟨Z88,Z4071,Z88,Z88⟩,(R u85 Z1109 85),(R u101 Z1932 101),Z2851⟩,⟨Z333,(R u57 Z1254 57),(R u57 Z2070 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z554,Z1554,(R u62 (R u46 Z2332 46) 62),Z3522⟩,⟨Z922,(R Z1762 u97 97),Z2606,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4124,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1158 85),(R u37 Z1974 37),Z2888⟩,⟨Z403,(R (R Z1337 u92 92) u122 122),Z2152,(R (R Z3311 u124 124) u126 126)⟩,⟨(R Z614 u92 92),Z1586,(R Z2406 u15 15),Z3610⟩,⟨Z945,Z1797,(R Z2646 u123 123),Z3929⟩⟩,⟨⟨Z162,Z1200,Z2020,(R u57 Z2927 57)⟩,⟨(R u78 Z486 78),(R (R Z1391 u92 92) u123 123),(R Z2217 u123 123),Z3357⟩,⟨(R (R u78 Z721 78) u110 110),Z1636,(R u46 Z2450 46),Z3666⟩,⟨Z982,Z1825,Z2753,(R (R Z3974 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4053,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1050 21),(R u37 Z1879 37),Z2825⟩,⟨Z192,Z1226,Z2052,(R u62 (R u46 Z3166 46) 62)⟩,⟨Z521,(R u62 Z1504 62),Z2276,Z3489⟩,⟨Z823,(R Z1737 u33 33),Z2560,Z3810⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4103,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,(R u101 Z1938 101),(R Z2856 u117 117)⟩,⟨Z353,(R u121 Z1271 121),(R u57 Z2083 57),Z3252⟩,⟨(R Z564 u79 79),Z1562,(R u62 (R u46 Z2343 46) 62),Z3546⟩,⟨Z926,Z1771,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3903⟩⟩,⟨⟨⟨Z149,Z4132,Z149,Z149⟩,(R u85 Z1168 85),(R u101 Z1987 101),Z2902⟩,⟨(R u1 Z417 1),Z1341,(R (R Z2168 u110 110) u122 122),Z3317⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1600 u79 79),Z2413,Z3632⟩,⟨(R Z957 u17 17),Z1801,Z2679,Z3933⟩⟩,⟨⟨Z173,(R Z1204 u22 22),Z2028,(R u121 Z2940 121)⟩,⟨(R u78 Z492 78),(R u21 Z1449 21),(R Z2222 u123 123),Z3388⟩,⟨Z795,(R Z1655 u92 92),Z2479,Z3690⟩,⟨Z989,(R (R Z1841 u52 52) u164 164),(R (R Z2776 u22 22) u53 53),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4026,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1846,(R (R Z2803 u117 117) u126 126)⟩,⟨Z178,Z1215,Z2034,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z499,(R Z1470 u157 157),Z2256,Z3430⟩,⟨(R (R Z800 u14 14) u15 15),Z1723,Z2486,Z3747⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4058,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2837⟩,⟨(R u78 Z288 78),Z1232,Z2057,Z3225⟩,⟨(R Z534 u15 15),(R u78 Z1529 78),(R u37 Z2287 37),Z3500⟩,⟨Z899,Z1754,Z2586,Z3818⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4110,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1141 21),(R u37 Z1960 37),Z2875⟩,⟨(R Z376 u136 136),Z1288,(R u121 Z2102 121),(R Z3260 u123 123)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1576 u15 15),Z2385,Z3561⟩,⟨(R Z932 u81 81),Z1782,Z2627,Z3911⟩⟩,⟨⟨⟨Z155,Z4141,Z155,Z155⟩,Z1182,(R u101 Z1998 101),Z2909⟩,⟨(R u65 Z440 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2185,Z3323⟩,⟨(R (R Z670 u69 69) u79 79),Z1609,(R Z2430 u79 79),Z3644⟩,⟨Z969,(R Z1813 u97 97),Z2689,(R (R Z3965 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4034,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1027,Z1866,Z2812⟩,⟨Z183,Z1219,Z2045,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u78 Z503 78),(R u85 Z1487 85),Z2264,Z3449⟩,⟨(R u78 Z816 78),Z1727,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3755⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4068,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1106 85),(R u46 (R u37 Z1910 37) 46),Z2841⟩,⟨(R Z296 u69 69),(R u57 Z1245 57),Z2063,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z546,(R u78 Z1540 78),(R u101 Z2322 101),Z3517⟩,⟨(R (R Z908 u17 17) u22 22),Z1758,(R Z2592 u122 122),Z3825⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4117,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1154 u151 151),(R u37 Z1971 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z400,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2117,Z3299⟩,⟨Z609,Z1580,Z2394,Z3604⟩,⟨Z942,(R Z1788 u33 33),(R Z2642 u123 123),Z3924⟩⟩,⟨⟨⟨Z159,Z4153,Z159,Z159⟩,Z1191,Z2016,(R u57 Z2924 57)⟩,⟨(R u65 Z449 65),Z1384,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3351⟩,⟨(R u78 Z718 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u46 Z2437 46),Z3661⟩,⟨Z979,Z1818,(R Z2697 u124 124),(R (R Z3971 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4041,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1039 u92 92),Z1870,Z2816⟩,⟨Z187,Z1223,Z2049,(R u121 Z3144 121)⟩,⟨Z515,Z1496,(R Z2273 u124 124),Z3473⟩,⟨Z820,Z1732,Z2547,Z3769⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4072,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1111 85),(R u101 Z1934 101),Z2852⟩,⟨Z336,(R Z1256 u17 17),(R u57 Z2074 57),Z3240⟩,⟨Z558,Z1557,(R u62 (R u46 Z2335 46) 62),Z3524⟩,⟨Z923,(R Z1763 u97 97),Z2607,Z3895⟩⟩,⟨⟨⟨Z139,Z4125,Z139,Z139⟩,(R u85 Z1159 85),(R Z1983 u167 167),Z2891⟩,⟨Z404,(R (R Z1338 u92 92) u122 122),(R (R Z2164 u110 110) u122 122),(R (R Z3312 u124 124) u126 126)⟩,⟨(R Z615 u92 92),Z1588,(R Z2408 u15 15),Z3611⟩,⟨Z946,Z1798,Z2674,Z3930⟩⟩,⟨⟨Z163,Z1201,Z2023,(R u57 Z2928 57)⟩,⟨Z488,(R (R Z1392 u92 92) u123 123),(R Z2219 u123 123),Z3359⟩,⟨(R (R u78 Z723 78) u110 110),Z1642,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3668⟩,⟨(R Z983 u81 81),Z1831,(R u62 Z2764 62),(R (R Z3977 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4054,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u22 22) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2826⟩,⟨Z193,Z1227,Z2053,(R u62 (R u46 Z3168 46) 62)⟩,⟨Z522,(R u62 Z1507 62),(R u46 (R u37 Z2278 37) 46),Z3491⟩,⟨(R Z828 u79 79),Z1749,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3811⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4104,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1130 21),(R u101 Z1941 101),(R Z2858 u117 117)⟩,⟨Z370,(R u121 Z1274 121),(R Z2086 u33 33),Z3253⟩,⟨Z565,Z1566,(R u62 (R u46 Z2346 46) 62),Z3547⟩,⟨Z927,Z1772,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3906⟩⟩,⟨⟨⟨Z150,Z4133,Z150,Z150⟩,(R u85 Z1169 85),(R u101 Z1988 101),Z2904⟩,⟨(R u1 Z420 1),Z1353,(R (R Z2169 u110 110) u122 122),Z3318⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1603 u79 79),Z2414,Z3633⟩,⟨(R Z959 u17 17),Z1808,Z2680,Z3936⟩⟩,⟨⟨Z174,(R Z1205 u22 22),Z2029,(R u121 Z2941 121)⟩,⟨Z495,(R u21 Z1452 21),Z2250,Z3422⟩,⟨Z796,Z1656,(R Z2482 u110 110),Z3696⟩,⟨Z990,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2791,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4027,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1849,(R (R Z2804 u117 117) u126 126)⟩,⟨Z179,Z1216,Z2035,Z3105⟩,⟨Z500,(R u85 Z1475 85),Z2258,Z3441⟩,⟨(R (R Z801 u14 14) u15 15),Z1724,(R Z2487 u110 110),Z3749⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4061,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1103 85),Z1905,Z2838⟩,⟨Z289,Z1235,Z2058,Z3226⟩,⟨(R Z538 u15 15),(R u78 Z1532 78),(R u101 Z2313 101),Z3501⟩,⟨Z903,Z1755,(R Z2588 u122 122),Z3820⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4113,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1142 21),(R u37 Z1961 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R Z377 u136 136),Z1293,(R u121 Z2106 121),(R Z3262 u123 123)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R Z1577 u15 15),Z2387,Z3598⟩,⟨(R Z934 u81 81),Z1784,Z2630,Z3914⟩⟩,⟨⟨⟨Z156,Z4144,Z156,Z156⟩,Z1187,(R u101 Z2000 101),Z2910⟩,⟨(R u65 Z441 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2188,Z3325⟩,⟨(R u78 Z702 78),Z1614,(R Z2432 u79 79),Z3645⟩,⟨Z970,(R Z1814 u97 97),Z2692,(R (R Z3966 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4035,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1036 u92 92),Z1867,Z2813⟩,⟨Z184,Z1220,Z2046,(R u57 Z3117 57)⟩,⟨(R u78 Z504 78),(R u85 Z1488 85),Z2267,Z3469⟩,⟨(R u78 Z817 78),Z1728,(R u121 Z2516 121),Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4069,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1107 85),(R u37 Z1911 37),Z2849⟩,⟨(R (R Z326 u5 5) u15 15),(R u57 Z1248 57),Z2064,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z547,(R u78 Z1543 78),(R Z2325 u110 110),Z3519⟩,⟨Z920,(R Z1760 u97 97),(R Z2593 u122 122),Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4120,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),(R u37 Z1972 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z401,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3300⟩,⟨(R Z612 u92 92),Z1583,Z2399,Z3606⟩,⟨Z943,(R Z1791 u33 33),(R Z2644 u123 123),Z3925⟩⟩,⟨⟨⟨Z160,Z4164,Z160,Z160⟩,Z1192,Z2017,(R u57 Z2925 57)⟩,⟨(R u65 Z450 65),(R (R Z1389 u92 92) u123 123),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3352⟩,⟨(R (R u78 Z719 78) u110 110),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u46 Z2439 46),Z3663⟩,⟨Z980,Z1819,(R Z2698 u124 124),(R (R Z3972 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4049,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1040 u92 92),(R u37 Z1873 37),Z2823⟩,⟨Z190,Z1224,Z2050,(R u121 Z3150 121)⟩,⟨Z516,Z1500,(R Z2274 u124 124),Z3475⟩,⟨Z821,(R Z1734 u33 33),Z2548,Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4075,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1112 85),(R u101 Z1935 101),(R Z2853 u117 117)⟩,⟨(R (R Z350 u69 69) u79 79),(R u121 Z1265 121),(R u57 Z2076 57),Z3246⟩,⟨(R Z559 u79 79),Z1558,(R u46 Z2340 46),Z3525⟩,⟨Z924,Z1765,Z2610,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z141,Z4126,Z141,Z141⟩,(R u85 Z1166 85),(R u101 Z1985 101),Z2899⟩,⟨Z405,(R Z1339 u122 122),(R (R Z2166 u110 110) u122 122),(R (R Z3313 u124 124) u126 126)⟩,⟨(R Z616 u92 92),Z1592,Z2409,Z3612⟩,⟨Z954,Z1799,Z2676,Z3931⟩⟩,⟨⟨Z164,Z1202,Z2024,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z489,(R Z1393 u123 123),(R Z2220 u123 123),Z3375⟩,⟨Z777,(R Z1653 u92 92),Z2467,Z3670⟩,⟨(R Z985 u81 81),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u62 Z2767 62),(R (R Z3980 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4055,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1060 85),(R u101 Z1889 101),(R Z2829 u53 53)⟩,⟨(R (R (R Z272 u5 5) u14 14) u22 22),Z1228,Z2054,(R u62 (R u46 Z3178 46) 62)⟩,⟨Z528,(R u62 Z1513 62),(R u46 (R u37 Z2281 37) 46),Z3495⟩,⟨Z883,Z1750,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4105,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1131 21),(R Z1957 u110 110),Z2859⟩,⟨Z373,(R u121 Z1277 121),(R u121 Z2093 121),Z3257⟩,⟨Z570,Z1571,(R u46 (R Z2351 u14 14) 46),Z3551⟩,⟨Z928,Z1773,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3908⟩⟩,⟨⟨⟨Z151,Z4134,Z151,Z151⟩,(R u85 Z1170 85),(R u101 Z1995 101),Z2906⟩,⟨(R u1 Z421 1),Z1355,Z2170,Z3319⟩,⟨(R u78 Z650 78),(R Z1605 u79 79),Z2416,Z3635⟩,⟨(R Z962 u17 17),Z1809,Z2683,Z3939⟩⟩,⟨⟨Z175,(R Z1206 u22 22),Z2030,(R u121 Z2942 121)⟩,⟨(R u78 Z496 78),(R u21 Z1458 21),Z2251,Z3424⟩,⟨Z797,(R Z1657 u92 92),(R Z2483 u110 110),Z3701⟩,⟨Z992,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2792,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4030,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1862,Z2806⟩,⟨Z181,Z1217,Z2042,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z501,(R u85 Z1481 85),Z2260,Z3446⟩,⟨(R u78 Z814 78),Z1725,Z2488,Z3752⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1104 85),(R u37 Z1906 37),Z2839⟩,⟨(R u78 Z291 78),(R u57 Z1239 57),Z2060,Z3227⟩,⟨Z541,Z1537,(R u101 Z2317 101),Z3505⟩,⟨(R (R Z904 u17 17) u22 22),Z1756,(R Z2589 u122 122),Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4114,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1143 21),(R u37 Z1969 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z388,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2109 121),(R Z3263 u123 123)⟩,⟨Z596,(R Z1578 u15 15),Z2388,Z3601⟩,⟨Z936,Z1785,Z2639,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨Z157,Z4147,Z157,Z157⟩,Z1188,Z2009,Z2911⟩,⟨(R u65 Z443 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3327⟩,⟨(R u78 Z711 78),Z1620,(R Z2434 u79 79),Z3649⟩,⟨Z971,(R Z1815 u97 97),(R Z2694 u124 124),(R (R Z3969 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4039,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z1037 u92 92),Z1868,Z2814⟩,⟨Z185,Z1221,Z2047,(R u57 Z3118 57)⟩,⟨Z505,(R u85 Z1490 85),(R Z2270 u124 124),Z3470⟩,⟨(R u78 Z818 78),Z1729,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3757⟩⟩,⟨⟨⟨Z87,Z4070,Z87,Z87⟩,(R u85 Z1108 85),(R u46 (R u37 Z1913 37) 46),Z2850⟩,⟨Z332,(R u57 Z1251 57),(R u57 Z2067 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z548,Z1553,(R u46 Z2330 46),Z3521⟩,⟨Z921,(R Z1761 u97 97),Z2594,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4123,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1157 85),(R u37 Z1973 37),Z2887⟩,⟨Z402,(R (R Z1336 u92 92) u122 122),Z2147,Z3310⟩,⟨Z613,Z1584,(R Z2404 u15 15),Z3608⟩,⟨Z944,Z1796,(R Z2645 u123 123),Z3928⟩⟩,⟨⟨Z161,Z1199,Z2019,(R u57 Z2926 57)⟩,⟨Z455,(R (R Z1390 u92 92) u123 123),Z2205,Z3353⟩,⟨(R (R u78 Z720 78) u110 110),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2444,Z3665⟩,⟨Z981,Z1822,(R Z2699 u124 124),(R (R Z3973 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4050,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1041 u92 92),(R u37 Z1875 37),Z2824⟩,⟨Z191,Z1225,Z2051,(R (R Z3155 u117 117) u126 126)⟩,⟨Z520,Z1501,(R Z2275 u124 124),Z3488⟩,⟨Z822,(R Z1735 u33 33),Z2551,Z3774⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4078,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1128,(R u101 Z1937 101),(R Z2855 u117 117)⟩,⟨(R (R Z352 u69 69) u79 79),(R u121 Z1268 121),(R u57 Z2080 57),Z3247⟩,⟨(R Z560 u79 79),Z1560,(R u62 (R u46 Z2341 46) 62),Z3545⟩,⟨Z925,Z1770,Z2613,Z3902⟩⟩,⟨⟨⟨Z148,Z4129,Z148,Z148⟩,(R u85 Z1167 85),(R u101 Z1986 101),Z2901⟩,⟨Z406,(R (R Z1340 u92 92) u122 122),(R Z2167 u122 122),(R (R Z3316 u124 124) u126 126)⟩,⟨(R Z617 u92 92),Z1597,Z2411,Z3613⟩,⟨Z956,Z1800,Z2677,Z3932⟩⟩,⟨⟨Z172,(R Z1203 u22 22),Z2025,(R u121 Z2939 121)⟩,⟨(R u78 Z491 78),Z1447,(R Z2221 u123 123),Z3378⟩,⟨Z794,(R Z1654 u92 92),Z2478,Z3689⟩,⟨(R Z988 u81 81),(R (R Z1840 u44 44) u164 164),(R u62 Z2770 62),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4056,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),(R u101 Z1891 101),(R Z2830 u53 53)⟩,⟨(R u78 Z284 78),Z1230,Z2055,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z532,(R (R Z1521 u14 14) u22 22),(R u46 (R u37 Z2284 37) 46),Z3496⟩,⟨Z897,Z1752,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3816⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4106,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1133 21),Z1958,Z2862⟩,⟨(R Z374 u136 136),(R u121 Z1280 121),(R u121 Z2096 121),(R Z3258 u123 123)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R Z1574 u15 15),Z2382,Z3557⟩,⟨Z929,Z1774,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3909⟩⟩,⟨⟨⟨Z152,Z4137,Z152,Z152⟩,(R u85 Z1171 85),(R u101 Z1996 101),Z2907⟩,⟨(R (R Z429 u10 10) u137 137),Z1358,Z2181,Z3321⟩,⟨(R u78 Z651 78),Z1606,Z2420,Z3639⟩,⟨Z967,Z1810,Z2685,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨Z176,Z1213,Z2031,(R u121 Z2943 121)⟩,⟨(R u78 Z497 78),(R u21 Z1461 21),Z2253,Z3425⟩,⟨(R (R Z798 u14 14) u15 15),(R Z1658 u92 92),(R Z2484 u110 110),Z3703⟩,⟨Z995,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2795,Z4024⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
