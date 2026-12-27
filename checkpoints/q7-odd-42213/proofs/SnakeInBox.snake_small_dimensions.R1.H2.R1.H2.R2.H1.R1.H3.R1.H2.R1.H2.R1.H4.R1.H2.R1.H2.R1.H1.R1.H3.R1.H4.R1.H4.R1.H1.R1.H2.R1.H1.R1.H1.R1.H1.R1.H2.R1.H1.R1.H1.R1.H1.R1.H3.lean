import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125358553464916) (lf 57349) (lf 57349)) (lf 11611185293) (lf 15906513101) (lf 62129856946225)) (node (lf 110510650499205) (lf 11289668611578937106450) (lf 14430150867) (lf 69826371108926)) (node (lf 100615582834823) (lf 8389107765) (lf 69825364418639) (lf 3211591)) (node (lf 125905692565637) (lf 11953868503918762827780) (lf 128108608659625) (lf 138548666662936))) (node (node (node (lf 10000375941) (lf 126459138850916) (lf 10000375941) (lf 10000375941)) (lf 11879702695) (lf 6375989263) (lf 1007699)) (node (lf 113809185431687) (lf 103915996881045) (lf 990909030104334484) (lf 3318163)) (node (lf 10805780629) (lf 35738356211759) (lf 6510329936) (lf 3162463)) (node (lf 10847144907794660253702) (lf 56630687899719) (lf 68727060930637) (lf 100066832859176))) (node (node (lf 11208302727) (lf 35737416605737) (lf 53331750395977) (lf 8389615675)) (node (lf 1812127763) (lf 104465887019158) (lf 15101255881) (lf 3277083)) (node (lf 6509830169) (lf 140200551866551) (lf 59930162274341) (lf 3309935)) (node (lf 22542605918217) (lf 963883583378350214) (lf 139104127590573) (lf 126455917625396))) (node (node (lf 22541666164741) (lf 132503030833321) (lf 132505178579145) (lf 139105067180253)) (node (lf 954862087250813074) (lf 9224227824150620029082) (lf 14832853147) (lf 3309867)) (node (lf 29139809902597) (lf 106115557105825) (lf 56631493189671) (lf 126453501706256)) (node (lf 163831125229612) (lf 647245) (lf 13503584176538181550126) (lf 123158187999296)))) (node (node (node (node (lf 1106053) (lf 139652204838996) (lf 1106053) (lf 1106053)) (lf 15906218125) (lf 13758931085) (lf 62129789599792)) (node (lf 110512261177481) (lf 12550856883) (lf 14430134419) (lf 140204511707358)) (node (lf 118209782145159) (lf 139100906021045) (lf 123710025195735) (lf 3162443)) (node (lf 1026919682631049348) (lf 125908377215173) (lf 132506789388489) (lf 1490998))) (node (node (node (lf 13221666949) (lf 131956831289446) (lf 13221666949) (lf 13221666949)) (lf 11745419407) (lf 14966989007) (lf 679987)) (node (lf 113261375774854) (lf 846776247694688404) (lf 52232641372183) (lf 3211529)) (node (lf 1270064576834265106) (lf 69823216672815) (lf 15101321377) (lf 3318163)) (node (lf 127005338443943) (lf 56630687883271) (lf 68726792429613) (lf 117659019165736))) (node (node (lf 13355835527) (lf 62126769446953) (lf 62128917192777) (lf 16980599003)) (node (lf 12013707411) (lf 4228358203) (lf 15101239449) (lf 3309861)) (node (lf 35736342700049) (lf 1144019321196298414) (lf 59380406452260) (lf 3219847)) (node (lf 22542538801160) (lf 1646665) (lf 1135037413527748780) (lf 109963377180726))) (node (node (lf 40133852274697) (lf 106114751733905) (lf 132506252353737) (lf 139105000063164)) (node (lf 30238247673875) (lf 68723839311931) (lf 139103053766869) (lf 3244337)) (node (lf 55528894275589) (lf 869299194305052832) (lf 56631426072614) (lf 1245208)) (node (lf 12483674284) (lf 1794253) (lf 140203907735759) (lf 138551351017536)))) (node (node (node (node (lf 1089541) (lf 131955757547606) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 1695823) (lf 132507057856721)) (node (lf 7379454317793767399558) (lf 1482805) (lf 5704925252) (lf 1148555359906676926)) (node (lf 1253401) (lf 139100905971885) (lf 140202833862863) (lf 3342667)) (node (lf 56628003282983) (lf 125907840311429) (lf 1080992019110461640) (lf 1753174))) (node (node (node (lf 1543577607) (lf 139654083887216) (lf 1543577607) (lf 1543577607)) (lf 16040452239) (lf 16040845519) (lf 2056371)) (node (lf 26940249612297) (lf 34088551858214) (lf 51682885550102) (lf 3326221)) (node (lf 14631256219) (lf 11732696719620923932718) (lf 1859683) (lf 3342691)) (node (lf 127005875364007) (lf 127007486189767) (lf 13429788191944442740780) (lf 131952670539816))) (node (node (lf 7305658333200028598407) (lf 91882494582086001678942224) (lf 101553310987325458780586000) (lf 16846119099)) (node (lf 12013756563) (lf 12819341499) (lf 123159531028632) (lf 3227943)) (node (lf 106113677861009) (lf 35738221944865) (lf 130307497435301) (lf 98965710602256)) (node (lf 792726454291169416) (lf 360328107062231048) (lf 62129856897071) (lf 125356540198966))) (node (node (lf 79791760605864921497911300) (lf 8855301943827497320616) (lf 1728595) (lf 2089087)) (node (lf 47832447000599) (lf 35738221977645) (lf 1008927827197329612) (lf 3277119)) (node (lf 99517413531813) (lf 46734412161093) (lf 131407143297191) (lf 105563317338136)) (node (lf 7315267629) (lf 5436448837) (lf 140203773452463) (lf 123158724870216)))) (node (node (node (node (lf 9463472261) (lf 126458870415456) (lf 9463472261) (lf 9463472261)) (lf 7449468967) (lf 6375989319) (lf 1085498367919390896)) (node (lf 112161729937549) (lf 3557179428) (lf 117112149942421) (lf 3227907)) (node (lf 17593863946248) (lf 1135012671898681516) (lf 1144037465621479638) (lf 3293521)) (node (lf 30239724199943) (lf 1630279) (lf 1941613) (lf 1966192))) (node (node (lf 4764917767) (lf 62125695688745) (lf 53331750412361) (lf 137454121795762)) (node (lf 7674638247921714299016) (lf 105015642841239) (lf 999917328870719638) (lf 3277079)) (node (lf 4026744844) (lf 140200686117051) (lf 15436906723) (lf 3162479)) (node (lf 1035923583082487942) (lf 127008023109831) (lf 139104396091597) (lf 105565196386356))) (node (node (lf 40133852209159) (lf 106114751783057) (lf 114912858284177) (lf 8389607532)) (node (lf 99516071190661) (lf 12819325083) (lf 6376087579) (lf 3162411)) (node (lf 123156108083344) (lf 35738154827808) (lf 1062975421309026468) (lf 116557896908816)) (node (lf 1044931881915957384) (lf 114912455614661) (lf 69826438291503) (lf 139650191573046))) (node (node (lf 92919001325703) (lf 3959857203) (lf 6107619411) (lf 69826438225983)) (node (lf 10256777027746147745798) (lf 68723839311917) (lf 53332690001999) (lf 3195205)) (node (lf 125906229469349) (lf 46734143692805) (lf 1071984270166769830) (lf 123155503644696)) (node (lf 11879686309) (lf 5167947789) (lf 1144046262788145326) (lf 138551887888456))))) (node (node (node (node (node (lf 155653) (lf 126458065109076) (lf 155653) (lf 155653)) (lf 15906218149) (lf 14027432077) (lf 62129722499121)) (node (lf 92919001325701) (lf 12282405043) (lf 14698586323) (lf 140204578824415)) (node (lf 118207768879239) (lf 8389107757) (lf 12913153249393756520526) (lf 3227975)) (node (lf 125906229436549) (lf 11953940561512800755716) (lf 132506789404873) (lf 139648178307096))) (node (node (node (lf 11074117765) (lf 131956697071716) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 7449731087) (lf 1007667)) (node (lf 113811198713999) (lf 103366241173668) (lf 1761367) (lf 3326211)) (node (lf 10268876937) (lf 69823350956087) (lf 6510329888) (lf 3211615)) (node (lf 10847144912193109417990) (lf 47833655336967) (lf 68727060930605) (lf 105564391079976))) (node (node (lf 13355786375) (lf 62125695672361) (lf 62127843418185) (lf 8523833435)) (node (lf 3422740499) (lf 100617260679318) (lf 15101255833) (lf 3178789)) (node (lf 4362346513) (lf 140200551833775) (lf 59380406698052) (lf 3342703)) (node (lf 26940786663433) (lf 1035941177416278150) (lf 130307497500845) (lf 131953475846196))) (node (node (lf 40133852209157) (lf 106114751766673) (lf 132506252353741) (lf 139105067180221)) (node (lf 954862087049461892) (lf 1548349) (lf 16846119067) (lf 3326251)) (node (lf 55528894308389) (lf 869299194305052832) (lf 61029808136231) (lf 131951059927056)) (node (lf 1433773) (lf 745549) (lf 140203907735783) (lf 125357211287616)))) (node (node (node (node (lf 1204357) (lf 123159664394326) (lf 1204357) (lf 1204357)) (lf 8707709976289488437388) (lf 15906611405) (lf 62129655382064)) (node (lf 110512261243017) (lf 12282388627) (lf 1744981) (lf 140204511707326)) (node (lf 819738705199775878) (lf 106115557138605) (lf 140202833862875) (lf 3195211)) (node (lf 1368103) (lf 125907571875973) (lf 132506789388457) (lf 1572928))) (node (node (node (lf 13221798021) (lf 138553901154406) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 16040730831) (lf 67076786634802)) (node (lf 1187857) (lf 103366241058964) (lf 51682885648454) (lf 3326217)) (node (lf 120409073868947) (lf 11732417495893935570990) (lf 15101304993) (lf 3342687)) (node (lf 100616656707719) (lf 12027664488512367419398) (lf 68726792233005) (lf 123156577386536))) (node (node (lf 11208417415) (lf 62125695639569) (lf 53331750363153) (lf 16980598971)) (node (lf 14161191059) (lf 4094124083) (lf 14295834777) (lf 3326245)) (node (lf 53328528744465) (lf 1581121) (lf 130307497681061) (lf 83572547584016)) (node (lf 26391030841352) (lf 44535120453641) (lf 1957999) (lf 116560447045686))) (node (node (lf 40134926016521) (lf 132504104607913) (lf 132505178546321) (lf 139104999932092)) (node (lf 47830433718291) (lf 4094124085) (lf 139103322218709) (lf 3227955)) (node (lf 10773132750418941878276) (lf 106115624206496) (lf 60480052314150) (lf 92369177608216)) (node (lf 1417261) (lf 1794255) (lf 140203907735727) (lf 139650862661696)))) (node (node (node (node (lf 2483101701) (lf 138552827412566) (lf 2483101701) (lf 2483101701)) (lf 7449485359) (lf 5436465223) (lf 1085498367919587536)) (node (lf 7379454317793767399556) (lf 33538661834789) (lf 696388) (lf 3162371)) (node (lf 17593863946248) (lf 864795044787683500) (lf 140202699612375) (lf 3178833)) (node (lf 30239321546759) (lf 125908377182341) (lf 1049465172316979368) (lf 1835104))) (node (node (node (lf 2617319431) (lf 139654889193596) (lf 2617319431) (lf 2617319431)) (lf 8781505959783715618958) (lf 16040714383) (lf 1859795)) (node (lf 44533509398537) (lf 34088551858198) (lf 14430134471) (lf 3162383)) (node (lf 4093911067) (lf 11732696719620923899950) (lf 6913040483) (lf 3178861)) (node (lf 127005338427527) (lf 113812943986823) (lf 139104396091621) (lf 138549740404776))) (node (node (lf 1122313) (lf 91882494649641645491191824) (lf 101553901283135817486237712) (lf 1144052860663316666)) (node (lf 7748434236364146507923) (lf 12685107379) (lf 1794139) (lf 3260711)) (node (lf 123708011454617) (lf 35738289143856) (lf 1062977070778040516) (lf 100065222246416)) (node (lf 1044931881915957412) (lf 40136872591368) (lf 69826572574799) (lf 126456051843126))) (node (node (lf 84122371432583) (lf 8855234388183685070992) (lf 5839167571) (lf 69827243663455)) (node (lf 47832446984211) (lf 4362575925) (lf 1826911) (lf 3309887)) (node (lf 95119098552453) (lf 55530505183301) (lf 1071984270166999238) (lf 109961363914776)) (node (lf 4094009381) (lf 7315529805) (lf 131407143362735) (lf 125357748158536)))) (node (node (node (node (lf 10000343173) (lf 131956428636256) (lf 10000343173) (lf 10000343173)) (lf 4228243471) (lf 7449731143) (lf 1085498367650955440)) (node (lf 112161729912964) (lf 32988906012708) (lf 14832804037) (lf 3252619)) (node (lf 2147688456) (lf 1564735) (lf 1144037465621446862) (lf 3342673)) (node (lf 56628540203047) (lf 47834058006599) (lf 68727060930661) (lf 2064508))) (node (node (lf 4765048839) (lf 35737416622097) (lf 62127843434569) (lf 2056315)) (node (lf 7674638256168252850316) (lf 100617327796375) (lf 15101255893) (lf 3293463)) (node (lf 1318945) (lf 106115691372719) (lf 1876069) (lf 3211631)) (node (lf 1035927981531652230) (lf 127007486173319) (lf 139104396091565) (lf 109963242962996))) (node (node (lf 40134925950983) (lf 132504104607919) (lf 132506252353743) (lf 68727664902204)) (node (lf 117110136316053) (lf 16845889723) (lf 549490837693284378) (lf 3195179)) (node (lf 1351717) (lf 106115691421873) (lf 1062977070777794724) (lf 117657408552976)) (node (lf 1044931881915941000) (lf 13490495625) (lf 13503584177088541540430) (lf 109964048269376))) (node (node (lf 110512261111943) (lf 3557187603) (lf 5839151123) (lf 69827176546398)) (node (lf 10256777044238822162438) (lf 8389140541) (lf 69825498701911) (lf 3293509)) (node (lf 125905424130181) (lf 55530236715013) (lf 1071983720075411622) (lf 125354526933016)) (node (lf 12685025453) (lf 486432745389064204) (lf 1144045712428351662) (lf 139651399532616))))) (node (node (node (node (node (lf 155655) (lf 131955623329876) (lf 155655) (lf 155655)) (lf 12684992653) (lf 14832738501) (lf 62129789829200)) (node (lf 110512261111941) (lf 12550840499) (lf 14295916691) (lf 140204578824383)) (node (lf 118209782161559) (lf 106115557187765) (lf 12913288357932669026382) (lf 3293511)) (node (lf 810742502202318980) (lf 11953940565911115702276) (lf 132506789404841) (lf 1376296))) (node (node (node (lf 13221601413) (lf 138553766936676) (lf 13221601413) (lf 13221601413)) (lf 16040468655) (lf 4058707078566841466894) (lf 811091)) (node (lf 113811198697607) (lf 103366241173652) (lf 52232641470487) (lf 3350935)) (node (lf 10805780617) (lf 69823350956079) (lf 53332622835744) (lf 3277151)) (node (lf 100617059377319) (lf 56629748359175) (lf 62129722466349) (lf 109962437656616))) (node (node (lf 10134610055) (lf 62126769446957) (lf 62128917192781) (lf 8523833403)) (node (lf 5570224147) (lf 104465886920854) (lf 14430052505) (lf 3195173)) (node (lf 6509830161) (lf 864796144299327662) (lf 59380406698020) (lf 3252619)) (node (lf 26940786647049) (lf 1035945575462789254) (lf 1080994217999302828) (lf 139650057355316))) (node (node (lf 40134925950981) (lf 132504104607917) (lf 123709085556881) (lf 139104127525053)) (node (lf 954862087250813060) (lf 35738222026805) (lf 9224371956933029675162) (lf 3178801)) (node (lf 55528088969221) (lf 106115624304816) (lf 60480052543558) (lf 138548129792016)) (node (lf 1532077) (lf 181425459019852) (lf 132507192058063) (lf 126456722931776)))) (node (node (node (node (lf 1204359) (lf 125358687682646) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 14832738445) (lf 132507192107241)) (node (lf 7379382255801213173892) (lf 12550824083) (lf 5704925252) (lf 140204511576254)) (node (lf 963853893275631750) (lf 139101174472885) (lf 123710025162959) (lf 3244363)) (node (lf 30239724216359) (lf 125908377247941) (lf 128108474212521) (lf 1638472))) (node (node (node (lf 7231862348606289805445) (lf 139653412798566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226767) (lf 14966972615) (lf 2056419)) (node (lf 26939175837705) (lf 1499191) (lf 51682885648406) (lf 3195149)) (node (lf 12483518610) (lf 96114251527134608856891438) (lf 15101206689) (lf 3195235)) (node (lf 127005875314855) (lf 12027736546106405347334) (lf 13429734148748914294828) (lf 125355600674856))) (node (node (lf 13355901063) (lf 62126769446929) (lf 62127843385361) (lf 17114816731)) (node (lf 10403111059) (lf 8254906427) (lf 15101141145) (lf 3162407)) (node (lf 53330676293657) (lf 35738356260897) (lf 130307766132901) (lf 1179664)) (node (lf 26391030824968) (lf 44535120437257) (lf 69826572574823) (lf 117659958689846))) (node (node (lf 40134926082057) (lf 132503030800529) (lf 132506252353681) (lf 1139548160517701820)) (node (lf 30238247673863) (lf 68723570860085) (lf 139103322218701) (lf 3162431)) (node (lf 10773348923201055662084) (lf 106115489988768) (lf 131407277777095) (lf 98966247473176)) (node (lf 3288703013) (lf 14631420108) (lf 132507191861423) (lf 116561655005256)))) (node (node (node (node (lf 4630585349) (lf 139652339056726) (lf 4630585349) (lf 4630585349)) (lf 4228243495) (lf 6376005711) (lf 1085498367919587504)) (node (lf 5167521805) (lf 32988906012708) (lf 14832804051) (lf 3187075)) (node (lf 2147688470) (lf 1135012671898730676) (lf 140202699579599) (lf 3211601)) (node (lf 56628540153895) (lf 954875284611965060) (lf 1080992019110232232) (lf 1867876))) (node (node (lf 4764803079) (lf 1450033) (lf 8781650092566125265038) (lf 1859763)) (node (lf 44533509529617) (lf 30239925518358) (lf 14967038103) (lf 3211543)) (node (lf 4093911053) (lf 11732696719070832541742) (lf 194620404039779) (lf 3309933)) (node (lf 127005875298439) (lf 127008023060679) (lf 132507057823949) (lf 139649252048936))) (node (node (lf 13745036271623) (lf 106114751783081) (lf 101553901350691461298487312) (lf 2072701)) (node (lf 99516071190675) (lf 12685107355) (lf 6376087635) (lf 3309863)) (node (lf 123708011454609) (lf 35738289143840) (lf 1062977070778040484) (lf 105562780467216)) (node (lf 8560081976655523119240) (lf 43985364631560) (lf 69826572574767) (lf 131953610063926))) (node (node (lf 92918464454791) (lf 1466419) (lf 6107603027) (lf 69827243663423)) (node (lf 47832446984199) (lf 68723839311925) (lf 53332690034775) (lf 3350935)) (node (lf 125905692598437) (lf 42336097181701) (lf 1071984270166999206) (lf 116558433779736)) (node (lf 7315234853) (lf 5436448781) (lf 140203773255855) (lf 126457259802696)))) (node (node (node (node (lf 11074084997) (lf 138553498501216) (lf 11074084997) (lf 11074084997)) (lf 7449600047) (lf 5302181903) (lf 1085497268139327664)) (node (lf 1216014781417381894) (lf 4026966052) (lf 14832803989) (lf 3260675)) (node (lf 10805780631) (lf 35738356244535) (lf 1843297) (lf 3277139)) (node (lf 56628540137479) (lf 56630151028807) (lf 62129722662989) (lf 2080894))) (node (node (lf 9597689991) (lf 62126769446959) (lf 62128917192783) (lf 8523849851)) (node (lf 7674638256168252850312) (lf 105015642742935) (lf 14430150857) (lf 3326231)) (node (lf 2214797329) (lf 140200686117047) (lf 59930162520101) (lf 3244399)) (node (lf 1384489) (lf 127008023044231) (lf 132507057627309) (lf 123157382692916))) (node (node (lf 13745036271621) (lf 132503030849681) (lf 123709085573265) (lf 8389607484)) (node (lf 117110136283269) (lf 12550824091) (lf 14967087323) (lf 3244331)) (node (lf 29140078370853) (lf 106115691421857) (lf 1892455) (lf 123154966773776)) (node (lf 385069) (lf 15638077641) (lf 13503521126143398363182) (lf 116561118134336))) (node (node (lf 84122371432581) (lf 3959873587) (lf 6107586579) (lf 69827176546366)) (node (lf 100615582834835) (lf 4094074925) (lf 69825498701903) (lf 3342661)) (node (lf 99517413499013) (lf 55531042086981) (lf 132506789404901) (lf 126454038577176)) (node (lf 15906250925) (lf 14027432133) (lf 1974385) (lf 117661971955796))))) (node (node (node (node (node (lf 141838207991812) (lf 138552693194836) (lf 141838207991812) (lf 141838207991812)) (lf 15906349229) (lf 15906480325) (lf 62129789829168)) (node (lf 92919001391241) (lf 12148170899) (lf 14698602707) (lf 140203773386943)) (node (lf 118209782145171) (lf 139101174472891) (lf 12913288357382577635406) (lf 3342663)) (node (lf 1026915284316102788) (lf 125907840344261) (lf 128108608430249) (lf 1474612))) (node (node (node (lf 11074183301) (lf 139653278580836) (lf 11074183301) (lf 11074183301)) (lf 12819226791) (lf 14027448519) (lf 811059)) (node (lf 113259362508934) (lf 99517749035156) (lf 47834326425623) (lf 3178761)) (node (lf 720660063086346376) (lf 69823216705591) (lf 6510215200) (lf 3293535)) (node (lf 96218610196615) (lf 56630687948871) (lf 68726792429645) (lf 116559507521576))) (node (node (lf 11208351879) (lf 35737416572945) (lf 53331750395921) (lf 17114833147)) (node (lf 10134659219) (lf 855784546461073558) (lf 15101239497) (lf 3227941)) (node (lf 6510092321) (lf 1144019871287689390) (lf 55531914428452) (lf 3187075)) (node (lf 26391030841380) (lf 1035945575865442438) (lf 1135039063399170220) (lf 105565330604086))) (node (node (lf 22541666230281) (lf 132503030833297) (lf 132505178579089) (lf 139105000063196)) (node (lf 1237015) (lf 4362575931) (lf 139103322218715) (lf 3211569)) (node (lf 55528894341157) (lf 106115624304800) (lf 60480052543526) (lf 139647641436176)) (node (lf 1532079) (lf 1695949) (lf 132507192058031) (lf 131954281152576)))) (node (node (node (node (lf 9798992004) (lf 126458199326806) (lf 9798992004) (lf 9798992004)) (lf 3288719399) (lf 15906480269) (lf 132507192107185)) (node (lf 7379454313395251101828) (lf 837769598330101906) (lf 696402) (lf 140203706269886)) (node (lf 963870385950048390) (lf 139101174472877) (lf 140202833862871) (lf 3293515)) (node (lf 25841275035655) (lf 117111747289221) (lf 132506789159081) (lf 1736788))) (node (node (node (lf 1105927) (lf 138554572243056) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 16040714439) (lf 2056403)) (node (lf 44531361882121) (lf 34638307581975) (lf 47834259308566) (lf 3293453)) (node (lf 14631002258) (lf 11732696719620923932726) (lf 1013431976714698912) (lf 3309923)) (node (lf 127004935774343) (lf 12027736550504854511622) (lf 13429788193594314162220) (lf 126455112319016))) (node (node (lf 13356032135) (lf 91880723694654925561987088) (lf 62128917192721) (lf 17114816699)) (node (lf 14161207443) (lf 4501284810151336230938) (lf 123159665344712) (lf 3211559)) (node (lf 53330676293649) (lf 35738356162593) (lf 128108474179749) (lf 92368640737296)) (node (lf 97318121808009) (lf 43985364631620) (lf 62129856897103) (lf 123157516910646))) (node (node (lf 79790579942186610048679940) (lf 132504104607889) (lf 8265082710607389065360) (lf 139104060407996)) (node (lf 47830433718279) (lf 8389107771) (lf 139103053717709) (lf 3211583)) (node (lf 10773348927599370608644) (lf 1613893) (lf 128108608413863) (lf 100065759117336)) (node (lf 4094042157) (lf 1679437) (lf 140203773452495) (lf 117661166649416)))) (node (node (node (node (lf 4630814725) (lf 125359358771296) (lf 4630814725) (lf 4630814725)) (lf 3154436111) (lf 7449747535) (lf 8892402629997261095088)) (node (lf 9887797121270329483268) (lf 4026966066) (lf 14295916693) (lf 3195139)) (node (lf 1677901832) (lf 1135012671898730668) (lf 1008928926708973774) (lf 3244369)) (node (lf 56627600613383) (lf 1026932878649892996) (lf 1080992018976014504) (lf 1884262))) (node (node (lf 2617434119) (lf 35737416622121) (lf 1712209) (lf 1728691)) (node (lf 6493974569610265067656) (lf 34088551759894) (lf 118211661586583) (lf 3227927)) (node (lf 2147696652) (lf 106115691405495) (lf 15504023779) (lf 3342701)) (node (lf 819750800968704134) (lf 127007083520135) (lf 132507057823917) (lf 100067638165556))) (node (node (lf 22541666164743) (lf 132503030849705) (lf 132505178595529) (lf 68727732019261)) (node (lf 117110136283283) (lf 16845873339) (lf 8255168603) (lf 3326247)) (node (lf 105563922038928) (lf 35738289045536) (lf 1044961022799544484) (lf 109960827043856)) (node (lf 1044928033423917192) (lf 43985364615176) (lf 69826438291535) (lf 138550679928886))) (node (node (lf 110510650499207) (lf 3691421747) (lf 5704933395) (lf 69827243532351)) (node (lf 10256632912558071889926) (lf 4362575917) (lf 69825498701915) (lf 3178821)) (node (lf 99517145063557) (lf 55531042054213) (lf 1044962122311188646) (lf 117657945423896)) (node (lf 7315365933) (lf 7315497029) (lf 1080995317645164718) (lf 131954818023496)))) (node (node (node (node (lf 13221568645) (lf 139653010145376) (lf 13221568645) (lf 13221568645)) (lf 4058562945784431820814) (lf 7449862223) (lf 1007715)) (node (lf 96216999387271) (lf 103915996995733) (lf 121510330671253) (lf 3293443)) (node (lf 10268893321) (lf 69823350956091) (lf 53332689952801) (lf 3342675)) (node (lf 10846928735012546469894) (lf 43435608825863) (lf 62129722662957) (lf 98967321215016))) (node (node (lf 10134560903) (lf 62125695688721) (lf 62127843434513) (lf 8389615707)) (node (lf 7674638256168252833928) (lf 104465887019174) (lf 14430150809) (lf 3244315)) (node (lf 4362346521) (lf 140200686117039) (lf 55531981545509) (lf 3285391)) (node (lf 26940786663461) (lf 1035945575865450695) (lf 139104127590605) (lf 125356405981236))) (node (node (lf 40133315338245) (lf 106114751766697) (lf 132505178595473) (lf 8389492796)) (node (lf 954846693886673028) (lf 16845856923) (lf 16846135515) (lf 3260715)) (node (lf 55528357437477) (lf 106115691323553) (lf 61029808365639) (lf 125353990062096)) (node (lf 483375) (lf 8560226109437932765320) (lf 13503584177088541343790) (lf 117660629778496))) (node (node (lf 92918464454789) (lf 3691405331) (lf 12470404365078758055954) (lf 69827176415294)) (node (lf 118207768879251) (lf 68723570810925) (lf 69825364451415) (lf 3162439)) (node (lf 125906229502117) (lf 55531042021381) (lf 128108608659657) (lf 131951596797976)) (node (lf 12684992677) (lf 14832771277) (lf 62129856946257) (lf 123159530176596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfb241ac3a10955 0xa0c16048378a26 0x20ee31e867e9073 0x196441ec6210919) (w 0xce419f81e8907f 0x2106310867e8673 0x12c2421c277052d 0x63415848458742)) (q (w 0x1b740b681e10652 0x1a6434a869b0d86 0x15d2423c0070d26 0x3c408a48498c6a) (w 0x21362e6867c9097 0xaa40bc81710b89 0x213e31b8499080e 0xfb404d80a10171))) (q (q (w 0x214631786888143 0x12b2429c6230565 0x9dc15948558c52 0x2166323866690af) (w 0xa5a42dc63d0cb9 0x1cfc369485d85e6 0x217e29985648da7 0x2162430c6470cd5)) (q (w 0x1f9c3f188638b66 0x1eb2432c7e90fd6 0x1ec43da87b310c6 0x21a63a4870a90cf) (w 0x2182435c1530f25 0x1e043c1886d861a 0xc44335486f8ee2 0x132c3ff48718c8e)))) (q (q (q (w 0x13243f648738fe2 0x21ce4398875899a 0x21de3f884c51015 0x21dc26184cd0fdd) (w 0x21e62f1868a90ef 0x1e743cc8647067a 0x21ee3c487970f36 0x15da43ec6250a8d)) (q (w 0x18f433d487f876a 0x220e13b82989103 0x12ac442c6210cf5 0x222631e867c910f) (w 0x19fa445c6470cd1 0x1ad407c488d8646 0x224612f81e8911f 0xac2449c0131105))) (q (q (w 0xdb210bc21b042e 0xc6c1ab421b84d6 0x1fb406d87ba912b 0x22662d9866e912f) (w 0x2022350c6a10d75 0x19fa35dc7c501b6 0x1ca4387489b8c76 0x22760f083e50dc2)) (q (w 0xb0a44fc5eb03d1 0xa1c15248a18356 0x108c44348a381ae 0x9ac1b2441d883a) (w 0x221e18d82c08847 0x1b8a452c30d0cd5 0x151a371c1e10d4a 0x192c0f448a78c4e))))) (q (q (q (q (w 0x1ade3a286b69153 0x7a235ec6a50d79 0x16e433748ab83f2 0x22be1918356915b) (w 0x7a2458c1a50589 0x9ac0ed48b38682 0x22de2998546916b 0x19fa45cc5990cdd)) (q (w 0x16cc30948bb8c86 0x22fe31b82c2917b 0x1242460c64909c9 0x1b840f048c38c52) (w 0x23162e686808dc3 0x1592463c42f0bf5 0xdaa464c5330b9a 0x3f400748cb84d6))) (q (q (w 0x9ac0ec48cd8202 0xc0432e48cf8b1e 0x234e0b1829c91a3 0x235611a813b06b1) (w 0x155a46bc3230561 0x194431c48d98712 0x236e31482968ca3 0x23761f288690e75)) (q (w 0x235c46fc6231119 0x238e323868891c3 0x1a62472c06b0e95 0x1c36e88e78e8a) (w 0x155c10185c691d3 0xc440f448eb8aa6 0x239c38648ed8612 0x1972473c3e5000e)))) (q (q (q (w 0x9dc14a48ef85f6 0x23ce30f854491e3 0x76a47ac4fb0955 0x16fc2aa48f780fe) (w 0xa34325863891f3 0x23ee13b82b0851b 0x1a8a47ec1630a8d 0xa1c06946a38d4a)) (q (w 0x23fe31285428d4b 0xa2431c4901891a 0x226e18d889a9207 0x7a2482c163038d) (w 0x18f432c49078512 0x242e19188fa9213 0x1f6a486c6490c71 0x1f52487c7e306ee))) (q (q (w 0x149a488c7d10b36 0x16f41f649138892 0x245630d8615084e 0x245e30d81fd0c25) (w 0x7a248cc6130b92 0x3c4258491b8c9e 0x247e2d1865a923b 0x196a490c23506b1)) (q (w 0x113c29249238c02 0x249e1bb848c924b 0x1962494c4370a4d 0x1a64003492b8b32) (w 0x8841b246998d36 0x18a4247469b844e 0xda2497c299125b 0x1722498c2270442)))))) (q (q (q (q (q (w 0x24ce30a861b0802 0x197249ac4370c35 0x166c3fb493785c6 0x19c08c49398fe6) (w 0x194624386509277 0x1efa49ec06d07a5 0x197249fc7bb06ee 0x1b8c3a1494185ea)) (q (w 0x251607381149287 0x251e3e883770f91 0xb024a4c3f70cb1 0xa8a483c1b1120e) (w 0xb6c31c494b8506 0x6c40f489070512 0x253e0d481e8929b 0x18041b1831b0cf9))) (q (q (w 0x11241ea4951846a 0x1fca4aac06d12a7 0x7824abc37f06f2 0x188c14b48e991d2) (w 0x25064a082f512b3 0xac236ec6dd03c1 0x188432c495b8c4e 0x187c2a1495d891e)) (q (w 0x1c3638683e492bf 0x19724b0c30503d1 0x259624689638c42 0xa924b3c377079d) (w 0x344147496983fe 0x1124227875692d7 0x1b4034874e92db 0x25c62e0855492df)))) (q (q (q (w 0x1a4b9c6230cfd 0x148a349c6950d26 0x39c25846958282 0x25de279852292eb) (w 0xb824bcc0ed0231 0x191c345497b8512 0x25fe031811a92fb 0xad24c0c2770569)) (q (w 0x155a4c1c4af0c52 0x18a425749858726 0x26262cd8658930f 0x19724c5c1630391) (w 0x1e124c6c2970c46 0x262a4c7c78d00da 0x13ec3da498b80da 0xa2c31c49918f52))) (q (q (w 0xc0414b4993890a 0xb7c16e8638932b 0x168c17f865a85bf 0xf944348722932f) (w 0x1e524ccc50710d3 0x1e624cdc7990b36 0xc2c4b0499d8892 0xc540f2831892c3)) (q (w 0xbec09f8358862b 0x267e31385448633 0x100430a49a18532 0x1b40e549a38c36) (w 0x269e3128564934b 0x9644b049a9895e 0x37a4d5c36b06ce 0x98c19c49ad818e))))) (q (q (q (q (w 0xa8a4d7c36706da 0x7f4334863103f2 0x26ce22683d49363 0xd1a4dac5cd0cf5) (w 0x7a24dbc1e303ca 0x4324dcc3370676 0x9ca4ddc00b0012 0xdac1b3822503f6)) (q (w 0x26fe2e68608937b 0x21f61bb887d0921 0x27061b681f90555 0x270e19e850f0d19) (w 0x271603680670ead 0x1be24e3c5330acd 0xa8a37cc7150e92 0x27260f28285030e))) (q (q (w 0x272e026804f0585 0x17e24e6c15b0555 0x176444e49cf885e 0x18942b449d18bae) (w 0x275629b857493a7 0x15924ebc25b06d5 0x166c32d49d98c3e 0x27761cc857a93b7)) (q (w 0x39c16149df8b96 0x11341eb49e18316 0x2796110836a93c7 0xcdc19d826503d1) (w 0x15da4f3c36706da 0xafa4f4c18b0732 0xe842b449eb8362 0x274c25749ed8a66)))) (q (q (q (w 0x27c619b81e893df 0xaaa4f9c33d057d 0x12aa4fac01b003a 0x19a24fbc3a113a6) (w 0xe8425749f98b66 0x22ae11188aa93f7 0x22aa4fec0430aed 0xdb415282ab050a)) (q (w 0x28062e6888093ff 0xa9a501c6350545 0x8943454a058c6a 0x1624234861a940f) (w 0x1a8e35180069413 0x282e29b857d0aed 0x2582506c06b07ad 0x11343054a0f84b6))) (q (q (w 0xcec4f282be9423 0x284e0da82c293cb 0xdac50ac33b12c1 0xe842b54a1786da) (w 0xd1e16883469433 0xc5a459c3431165 0x60c1534a1b83ce 0x287e11582be943b)) (q (w 0x288632383430d16 0xa0c41c82270585 0x289632581e91447 0xd1a513c44d137d) (w 0xa9a514c8391446 0x24087496992d2 0xc6c162410f8016 0x17343034a2b8316))))))) (q (q (q (q (q (q (w 0x273617189cc945b 0x15a2517c8b31071 0x18ec3344a318a66 0x28d631d866c9467) (w 0x28a61418a290549 0x28de3a5824b0efd 0x23b251cc33d1071 0x1a2a51dc2831442)) (q (w 0x92c4024a3d9236 0x11c05b4a3f8eb2 0x92c3ab40478082 0x2406f4a418fee) (w 0x12c15f4a43801a 0x291e226874a948b 0x2926187830703d1 0x25f2525c5370ab1))) (q (q (w 0x1a2a526ca49044a 0x14dc2b94a4f8c62 0x294e17d87d694a3 0x1a3c34685eb1235) (w 0x295e17d882a94ab 0x1a3252cc2fb0ff1 0x283c4f34a5b8636 0x9941b64a0f942e)) (q (w 0x18b42ac4a178616 0xd9a52fc66714bb 0x20924ffc30d13fe 0x61a530c7f906ee) (w 0x25aa100c0230402 0xc444d842dd85ba 0x1076280841c92d7 0x1a34fc69f000d)))) (q (q (q (w 0x1a7400346978d2e 0x1a7636c81e0800f 0x78236cc6db03c1 0x1bac14041e18dbe) (w 0x1b6e38483e48503 0xf9236fc70b07c9 0x1c441f246eb8e1e 0x1c2638e847e87cb)) (q (w 0x14d223fc71f08fd 0x1cb429a470b8e62 0x14d639785348e1f 0x1aca376c7470dd9) (w 0x1d1c36646b38e8e 0x1bfe3a386fe8d9b 0x1ce2388c7470e41 0x1d1c34e471d8e8e))) (q (q (w 0x1b6e3a386da8d3b 0x1b12356c7490d59 0x1d2434b46c58e92 0x1b663a486d88d2f) (w 0x1c3a36fc7490dbd 0x1d14363470f8e92 0x1b463a286d08d8f 0xa02381c7450e05)) (q (w 0x1cfc00342818e8a 0x78639f81e0800f 0x1bea357c7290d5d 0x1ca438246fb8e52) (w 0x1c6639487188e0b 0x1a7a38fc7290e4d 0x1ca4375469f8e52 0x1b2e37a86ca8dd7))))) (q (q (q (q (w 0x1aaa36bc6f50dad 0x1bd435846ab8dea 0x1bd648382c48d63 0x2821adc35b1499) (w 0x189c14c40a18012 0x1c9e0b189a08e43 0x1ca632f85990ab1 0x23a2396c51107d9)) (q (w 0x584397c27b04f2 0xd62398c29d052e 0x118c309473985e6 0x142c396473f8b6a) (w 0x1d16103866a8e5b 0xc5c15247478b8a 0x1d26318864f12d2 0x2272483c8b30581))) (q (q (w 0x15142a381f107ee 0x1eec1d087c09343 0x1a3411783449363 0x1a62526c64711c6) (w 0x12b4258847b0746 0x1f0c2e687c094c7 0x299e126835694cb 0xa9a534c101001d)) (q (w 0x29b61418a6b82ee 0x7323a3c7470ccd 0xa52537c24b00ce 0xcfc1b54a7182c6) (w 0x27c21adca4906b6 0xdb41b3825904c6 0x29ce19d836a93e3 0x29d64f88a4904b2)))) (q (q (q (w 0xd9a53bc36f0941 0x188c538435b86b6 0xb0a53dc9db14f3 0x244a023c109008e) (w 0x8b405b4a7d829a 0x9c15140b78446 0x27264e4828514ff 0xd9c4b5822303d2)) (q (w 0x1962540c9ff06da 0x239a541c5450c3e 0xf5a542c47708ea 0x11142934a878892) (w 0x2a2e10185c49513 0x2a2a546c0571509 0x13cc25c4a8b8816 0x2a464618296951f))) (q (q (w 0x19bc33581fd1151 0x6440cb88e89153 0x2a56323868c9527 0x61a540c30d1501) (w 0xa8c15280270406 0x2a5e337866b0c62 0x272614289c90549 0x2a66131825903d1)) (q (w 0xd8a54dc0e90d31 0x57c3704a9d8636 0xca41578327038e 0x22ee27b88ba953f) (w 0x2a8621e844507c9 0x181226dc64309b5 0x6544e34aa38b3a 0x1c35c80fa954b)))))) (q (q (q (q (q (w 0x1b643778334954f 0x46415781ca866b 0x2aae12483589553 0x15c074869f153d) (w 0x2a7e554811500c2 0x2a32556c037154d 0x2a3608d848f00c2 0x16c2557c43d088a)) (q (w 0x124a558c6eb0e6a 0x11d42474ab387ee 0x2ade0748114956b 0x3a455cc27f0565) (w 0x2af60c686dc9577 0x148a55fc13b06cd 0x278408a4ac189ee 0x222c3ce49e1838e))) (q (q (w 0xcbc0ef83329587 0x1e2419e879c865f 0x2b1620585c48667 0x1e2a563c6290565) (w 0x192c3354ac9829a 0x252c0ad89e09597 0xbdc1ac49e18506 0x2b3e0158396959b)) (q (w 0x2b3a568c0dd001d 0x6542b44acf880e 0x2b56205866a95a7 0xad256bc6230561) (w 0x16643024ad98326 0x2abe557852695b7 0x1e3a56ec8610f39 0x2a6a557c141155e)))) (q (q (q (w 0x1b408c4a9b81da 0x2b86036811a95bf 0x1e32571c4bd0ff5 0x1e445708ae5897a) (w 0x150a557c141155e 0x166c5414ae78b36 0x7860f086f095d3 0x2bb61648aeb8662)) (q (w 0x216c32e863f1331 0x2bc6320865c95df 0x1a7c3644af385de 0x844109867c95eb) (w 0x844109868095ef 0x1ccc55a86da95f3 0x148c1f984150b5e 0x2bee0f881410a4e))) (q (q (w 0x222c2dd83391529 0x2bfe36f871495fb 0x114a580c5bb0671 0x19c08d4b0395fe) (w 0x148c20a8a8c960b 0x24041be81410a4e 0x16ba546caaf15f6 0x2bda2d7c6db0e66)) (q (w 0x2b5e108820f15ae 0x94c57dc69d0dc9 0x2c1e19382b084a7 0x2c1a584c4bd0f1d) (w 0x1a8c37e4b0784fa 0xa92586c3811617 0x18408d4b0f8506 0x1a5c39185069623))))) (q (q (q (q (w 0x2a365468b089627 0x1f524c7c98f0235 0x263a57ec7d915fa 0x1a8c383498f837a) (w 0x2c5622587da9613 0x2a360a08a8d131d 0x2c5e1b2830b14a9 0x189c2b44b19867a)) (q (w 0x2c76083800e9637 0x83c15b4b1f8212 0x8441584b218422 0x1054177889c9647) (w 0x7bc57b84f70a4e 0x18f432c85a710b6 0x2c9e0f7865e964b 0xdf44804b298b52))) (q (q (w 0xba45784b2b8b4e 0x2cbe5798252965b 0x2cc63e484bd0f95 0x1c543568097026d) (w 0x46c036806108a6 0x149c20a899909b2 0xfc44af86588d5b 0x2ca43564b338b4e)) (q (w 0x1ab60a085271666 0x18aa59ac6f908a5 0x2c14356453d8a7a 0x2a345578141164a) (w 0xe42b446ad8d2a 0x84c10789c6951b 0x2cde2f1882a964b 0x2a1259cc5330a89)))) (q (q (q (w 0xdf6247849306fa 0x159259dc9610555 0x2c3a59ec419083e 0xdc5464b3f861a) (w 0x1ba634c86e8951b 0xac25a0c3f10701 0x160c43f4b438636 0x2d1641887fb105a)) (q (w 0x150a5a3c5e30c35 0xc344a54b498a66 0x102c28a83ec9697 0x21844458afd09ba) (w 0x1f5c3e387d9061a 0x2d36195867c95fb 0x2d3e15486310cd5 0x191433f4b51861a))) (q (q (w 0x1a3a5aac31f16a7 0x12f44034b578bc6 0xed42b94b598ff2 0x2d762f1858316b7) (w 0x12825afc5331519 0x11ac1ef4b618902 0x2d96171835496c7 0xf525b3c2e706a9)) (q (w 0x105c33d4b6980da 0xd525b5c4fd0a4a 0x257c32d4b6d863e 0x2dc6015800e96df) (w 0x25e25b9c1b1058d 0x1ab43ca4b7580ae 0x2dde030869e8d5b 0x2c9a062c0c5091d)))))))) (q (q (q (q (q (q (q (w 0x1840e64b2783e2 0x70415a4b7982ca 0x2df62f1857896f7 0x19fa5bfc25b03d1) (w 0x13c25c4b818636 0x1a5c0748b309707 0x2e160ad85489663 0x2bbc0e583031579)) (q (w 0x1a6438b845300ce 0x148c20a8b75156e 0x240255ecaf30a4e 0x114a577c3f107e6) (w 0x15c03386990e2e 0x2bbc247811b08ee 0x2c442938523082a 0xf242684717955e))) (q (q (w 0x122c28e81110e2e 0x2d041f88b348e2f 0x114c358871a966b 0x1b021fac3f5012e) (w 0x30426c8129000e 0xbdc08a83f5026e 0xb2408d805700ce 0x10545bc835906ae)) (q (w 0x2abc3c585270a46 0x141a1facae10d5a 0x141e42d865d0c7e 0x2d142c183b516f9) (w 0x1e343ea87d30cfa 0x8640c686570a62 0x151c0c582150322 0x1b7a32bc1c71506)))) (q (q (q (w 0x105455e832f1582 0x1b6a358c5230a4e 0x1ac410f85db1582 0x1b6432b81c11462) (w 0xb8c4f08af30606 0x1c7404e83ab0a0e 0x1bb435986ff0e22 0x2cd422987150e26)) (q (w 0x10545bc805700ce 0x149c599834b0a46 0x2cc408a409d8236 0x141e20a84530e2a) (w 0xac40748a9f1625 0x152431381c1056a 0x141c1f183f30a86 0x10540338b3500ae))) (q (q (w 0x141e4f0878916f2 0x141e283830d16b1 0x46a2edc6450cf9 0x149c291809d0a0e) (w 0x1ab455783f515c2 0xfd62f488e2813b 0x141e18885bb1115 0xfb204ec7170139)) (q (w 0x9740f446578816 0x2760a0809c8d5b 0x1ac6073818b058d 0x20fa04ec09d0f29) (w 0x16b2359c3f107e6 0x7dc360c6eb0e6a 0x1c4e3a185dc8e23 0x2db238bc63f0cb9))))) (q (q (q (q (w 0x90437049e185d2 0xc941ab4a9f846e 0x179c0d88574955f 0x27604e8790957b) (w 0xcf458c826514a9 0x2c6619d83649627 0x178c25c86330ae5 0x1a42598c583076a)) (q (w 0x22cc3464b358c5a 0x2d663238507168b 0x19b25b6c4750919 0x237c1594b758c96) (w 0x2e1e19c8a5491bf 0x99412d83391479 0x2e261bd83d2947b 0xaca5c5c1950391))) (q (q (w 0x169c32c4b8d84fa 0x2a9420d8568971f 0x268a5c8c1950a66 0x178c51e85830bc6) (w 0x2e5632586689727 0x19a25cbc4150a45 0x2e660f488ed0b76 0x1baa5cdc36f07a5)) (q (w 0x1c325cec4fd09ee 0x1a425cfc4fd09ee 0x111c2934ba1885e 0x2dfe1328b7e888f) (w 0x1d625d1c44b0a49 0x141c19c4ba58896 0x2ea631882a6974f 0x39c5d5c3990971)))) (q (q (q (w 0x12e43198576975b 0x24062cd8900975f 0x19625d8c3f10a85 0xbe41ac4bb38c7e) (w 0x2b4606b8ad0976b 0xa9246fc32311bd 0x6540e34a7f94fe 0x2ee611785f6976f)) (q (w 0x1e5a5ddca9511c6 0x17a448c4bbd8b9a 0x16e427788589233 0x2f0620883ec977f) (w 0x10e41e784190a49 0x24de31d89369787 0x2f161b985a70a85 0x14925e3c407072d))) (q (q (w 0xec1d54b3d967a 0xe0c37d87349793 0x2e5c2934bcb8b5a 0x2f3602981d4972f) (w 0x2f3e190819b0561 0x2a6c5e8c19d0569 0x2f4e37086dd0d3e 0x2f5620b84130ac9)) (q (w 0x1cec2ef4b3d967a 0x2f400c80ba97af 0x2f6e0d282be97b3 0x124a5eec1f502d5) (w 0x172c2b34bdf86fe 0x197431d861f0d22 0x2f8e17a865a97c3 0x2f962b6842f0785)))))) (q (q (q (q (q (w 0x2f9e34e87330b59 0x3de00386b901ed 0x6825d1c14b1745 0x6404d4be981ea) (w 0x148a5f5c0bb017a 0xc8c1aa4bed828e 0x2fc607382c497df 0x27025f9c42d078d)) (q (w 0x199a4e0c3390616 0x7f41394bf58b66 0xd6e19e835a97ef 0x2fde1b68bf70cdd) (w 0xc1c5248b7f14e5 0xddc24949e793ce 0x2fee2f18a3c97f3 0xf4a5fec3770a91))) (q (q (w 0x1044fe4bff86ee 0x30062da861c93fb 0x29241b2860f1115 0x1492307c97d0bd6) (w 0x113c2934c038892 0x301e143800e980b 0x30262e7839d0ac9 0x285c605c33906cd)) (q (w 0x303e0cd89c6981b 0x61a608c13b12ed 0xf3a2a7c02b0a9e 0x1bdc1c14c138742) (w 0x25a40c343838d26 0x4ec2914c15854e 0x1754322889c982f 0x12ac340867f0836)))) (q (q (q (w 0x306e171885a9833 0x30762db817f0aa9 0x155260fc4490a41 0x8bc50f4c218a6e) (w 0x183e5d3860e943f 0x6c42f88a4f13e5 0x2e9e02581b8949f 0x16ba611c5d30cf5)) (q (w 0x3bc35145af83ea 0xf945318c2581d6 0x7f41b24c278e1a 0x107620e84249853) (w 0x1c32212c5d30736 0xddc2a34c2b8d8e 0x6e611081b8985b 0x26ca617c4eb0cdd))) (q (q (w 0x55453a49b380d2 0xbe4593835894eb 0x30ce26a848e9863 0x18e261ac0f1095d) (w 0x5042934c378a6e 0x30ee0a081149873 0x19f261ec14d0229 0x17ac34749239246)) (q (w 0x3106236852e987f 0x1a221d8c3b10ae5 0x116c1f64c438bc6 0x311e288868e988b) (w 0x9dc42e4c498bd2 0x313610181849897 0x1282627c1790555 0xc3c3344c518aa2))))) (q (q (q (q (w 0x2362629c5c10c8e 0xe242ad4c558a6e 0x31660a6852298af 0x155262dc63d1119) (w 0x1a408c4c5d8b66 0x1a245dc868c98bf 0x318603c81d89773 0xd52631c18b056d)) (q (w 0x319e17d8c65827e 0x1872634c5cd1111 0x12240694c6b84d6 0x31b607f80d5050e) (w 0x18625cac5b31729 0x14dc2ab4c6f8446 0x230628488c098e3 0x1392639c32306a5))) (q (q (w 0x1a3a272c50b0c9a 0x139263ac4290856 0xbe448f4c778906 0x31ee19182b298f3) (w 0x11343044c7d84ee 0x81c2e3424d849a 0x3206124860898ff 0x186a641c2f50529)) (q (w 0x56c2ad4c8588ae 0x32262f68614990f 0xd52645c1bd0b25 0x191c4e14c8d828e) (w 0x155c6268552991f 0xbcc1aa4c4d8c66 0x324e10c85de9923 0xb0a64ac4eb10b1)))) (q (q (q (w 0x36c1534c97835a 0x326e13a82969933 0xa9a614cc291115 0x3541534c9d8506) (w 0x14441fa4c9f82f2 0x32860bc8c9c87eb 0x2462651c2f506a9 0xad248cc3e708b6)) (q (w 0x3640074ca590aa 0x8942fc4ca781aa 0x5e414282a29953 0x224612a88909957) (w 0x32b60d4825703b1 0x32be19383291139 0x67a658c02b0309 0x32ce2b285690432))) (q (q (w 0x1da265ac14f0e99 0x35c3524cb7829a 0xbd42d846a5890a 0x121c4604cb982c6) (w 0x22cc4be48c189ce 0x81c16881e89977 0x74265ec66b0cce 0xa5a00cc0230032)) (q (w 0x18f4468472f8e5e 0x32fe17f865c91a3 0x197a660c5c30ab1 0x10cc2fb4cc383ea) (w 0x330c14a4cc58462 0xff430b4cc385fe 0x332619d8bda998f 0x2282535c0dd14d5))))))) (q (q (q (q (q (q (w 0x4fc08a48a18212 0x333602981da9997 0x12b24eac1b113a9 0x18dc1534885910a) (w 0x13b42e28668999f 0x334e2f1897c99a3 0xf3a5adc53716b5 0x5c40e94cd587ee)) (q (w 0x3366191884c99af 0x336e2e584f30d1d 0x12e266ec4070729 0x33863488cdf8c5e) (w 0x19ea671c30b0671 0x12e2672c63d09f6 0xc146554ce781ce 0x33ae09e811a99d3))) (q (q (w 0x285c4b0833913ad 0x23742ef49d7981a 0x232e19e88ca981b 0x1812676c079024d) (w 0xe242504cef8b96 0x32162f48c8499e3 0x22e2679c4010aa5 0xb8c1b248b985c6)) (q (w 0x33de2f58a4899eb 0x149262cc4fb18b1 0xcf44be4cf9886e 0x33f60fe85c499f7) (w 0xe5267fc14d06b1 0x118c30e4d018056 0x18ec3464d038b72 0x32b62c28cac9a0b)))) (q (q (q (w 0x32e23a4c6470e91 0x14042124cb983e6 0x2440048092884b 0x38400580e48123) (w 0x14641f5851a8127 0x3961438c9e81c3 0x10921a1c343149d 0x58c44144258876)) (q (w 0x146e0b88b4a8a33 0x3142527c53311f9 0x19ac3378b4f0c5e 0x2714472877298a3) (w 0x271620785c491cb 0xa6264fc70b0c55 0x15c0e44d0782d2 0x65415a4d09832e))) (q (q (w 0x1cd638c87349a17 0x24d2686c4070cdd 0x101468049358b96 0x11ec07584ae9a1f) (w 0x942689c3a11a23 0xb2c15846e98dd2 0x256c2b34d158592 0x345e109821112b7)) (q (w 0x159268cc079001d 0x34762998d1b8742 0x19ba68fc0f1022d 0xfb2690c5bb0622) (w 0x34962738d2389da 0x67a693c625091d 0x3ac2564d298066 0x1b7c39185049a57))))) (q (q (q (q (w 0xdcc2ce85429a5b 0x9fc15a4d2f8c4a 0x25242464d3181e6 0x34d60f6816e9a67) (w 0x26269bc0f11949 0x103624d802d081a 0x1e443c68c130f2d 0x8ac2c88619086e)) (q (w 0xe3c2e489610352 0x1034250836f0726 0x5441b081d103b6 0xaac186830b0106) (w 0x18dc26580db02ee 0x149a1c7c4bf14d6 0x126e225840d828a 0x2584448822b03a1))) (q (q (w 0x29ac141810e9a73 0x20c25f838f024e 0x9ac2c8410f81b6 0x1342bd81d103ae) (w 0xa1c69c800f0096 0xe3e18282a7140a 0x1e7269cc3970941 0x34f63c88d3b89f6)) (q (w 0x34fe3ca8ae90f31 0x216c3ce4d418f36 0x1e6c17189d71a87 0x36c1c7815b1a82) (w 0x47418684cb021e 0x22440e8438f823e 0x3940bc800f0096 0xc14087811f071e)))) (q (q (q (w 0x7440d38960871f 0x3c03c812706c2 0x36c07281791a8b 0x35126a3c38f021e) (w 0x43c06d82a7050e 0x352669e85229a8b 0x10bc1df4d4b8d16 0x352c11880510ada)) (q (w 0x18bc00781a718c2 0x17b41df80508adb 0x137469c43bf8462 0x35226a5c51707d2) (w 0x8cc0528d4b0d1e 0x2960d38591077e 0x35021dfcc030f31 0x69c63080a5195a))) (q (q (w 0x12fc265856d001e 0x22444b0815b061a 0x351c6a28305021e 0xe3c093835d0276) (w 0x138469c40a581b6 0x1214352813107d2 0x43c06d80a50adb 0x351c1c783050996)) (q (w 0x1e42b6800e814b 0xc141c78d47014a 0x296265810f01b6 0x3522087c89106d9) (w 0x4ec44883650672 0x5c41528285021e 0x12fc06d80a50556 0x43e47989da814b)))))) (q (q (q (q (q (w 0x1d32052c0a50f25 0x112c3fb438f828a 0xde4542456d889e 0x23ce2d0848f0926) (w 0x1822630c50f0971 0x308a6a0c20f0432 0x7c45584c238c42 0x1c226a2c6050c12)) (q (w 0xdc07c470989aa 0x22726a3c2b30562 0x151c2a283f70b3e 0x190c27f867a9a97) (w 0x214e429867c9a9b 0x22726a7c7070759 0xa5a6a8c4ff0a02 0x11741f64d5384f2))) (q (q (w 0x18cc250446588ca 0x355e26e85169aab 0x35662e985d71051 0x356e34f86d50341) (w 0x1fbc4068c55101d 0x2d6e2bf8b5a98ab 0x357634f86d5033d 0x357e40681630f51)) (q (w 0x1a9e03886930d4d 0x67a57acaf502d9 0x18226b0c6dd0da2 0xc7454f4d638892) (w 0xf3a6b2c35506b2 0xfb26b3c4390736 0x189c2b34d6989ba 0x35b60ca8d6b856a)))) (q (q (q (w 0x13c2202c4051a19 0x3436334866f0c92 0x25f26b7c1630531 0x740e94cf799ee) (w 0x18c43334d7183b2 0x1dfc52387729ae7 0x35d64a78578948f 0x174c33d84150c09)) (q (w 0x14041cd84aa9aef 0x35ee0b382949af3 0x1c326bec3bd0aed 0x28726bfc4f909ea) (w 0x22cc3484d8181b2 0x36161b888e69b07 0xaca4eec18b13b9 0x15ea6c3c27701e2))) (q (q (w 0x10c1e04d898316 0x36362be85749b17 0x363e2ba804f0ae5 0x15ea6c8c06d1a3d) (w 0x1c0c1d64d939396 0x6544f64d958e1a 0x366608282c29b2f 0x72a6cdc1950561)) (q (w 0x9dc6cd4d9d832a 0x367e4e8867c9b37 0x2272602c14b1809 0x2e9c1604da18b46) (w 0x19e415b4ba7857e 0x369617688429b47 0x353a6d3c3990af1 0xe644ba4d4f8d46))))) (q (q (q (q (w 0x36a62bd8975858e 0x36ae15a86291869 0x32c42a94dad81e2 0x3cc2564daf8aaa) (w 0x36ce20a88e69b63 0x259a6dac31b0d15 0x25cc1584db78732 0x3c45638c349b73)) (q (w 0x35ee1788d7a9b77 0xa0c15f4dbd9ac2 0x28c425482b69b7f 0x7cc0fb85449b83) (w 0x9e413d8a929b87 0x65458d88d69b8b 0x2c2658483aa9637 0xb1a447c697111d))) (q (q (w 0x27ba6e3c31b01ce 0xd5a4f7c3a901ea 0x1b1c36e4dc9829a 0x373617d83529b97) (w 0xada6e7c1050589 0x1b40e64dd1832a 0x2fc618d8bf09ba7 0x2ce26eac04f0785)) (q (w 0x37662cd8dd782c6 0x31a26edc63d0cb5 0x1a7c36a4ddd8646 0xa726f0ccb31bbf) (w 0x13ec2904de382b6 0x167444e4de58892 0x2a6c36e4de78b3e 0x37ae01381849bd3)))) (q (q (q (w 0x150a48ec4fb1239 0x211a5eec54717ba 0x9f41584ded81d2 0x2c1e58382529bdf) (w 0x37c627e85d70cf5 0x2a9a6f9c3771521 0x9040e64df584f6 0x2bfc22a4df782be)) (q (w 0x5941bf854688ab 0x65c1d48a3095ff 0x37ee22085269bf3 0x22226fec31f0bb5) (w 0x1b408b4dff8bfe 0x2dde5bb811a9c03 0x72a701c06d07ad 0x64c34c4e05842a))) (q (q (w 0x9241a94e078dba 0x382e18d868e9c13 0x19ba706c5d50db9 0x7bc44e4e0f85c6) (w 0x14cc1bb8ae69c23 0x385612283529c27 0x7c43024e1785f2 0x5346514e198c12)) (q (w 0x386e11e86e09947 0x3c401a80331b55 0x387e36c86ce9c3b 0xf3a710c5a10cb1) (w 0x682711c4150832 0xc7c3704e1f9c3e 0x27644264e25864a 0x11b430c4e278b9a))))))))) (q (q (q (q (q (q (q (q (w 0x38ae30f85669c53 0x149a716c5cd136a 0x13d444e4e2f828e 0x38ce07a86989c63) (w 0x159a4f7c19d13dd 0xa5271ac215043a 0x9dc1a988fb037e 0xddc39088fc9c6f)) (q (w 0xde424948fd82c6 0x38ee0fb860a9c73 0x45a42ec92d10b9 0x182271ec05701de) (w 0x299a71fc41f082a 0x2ecc6964a678292 0x390e00b81cc9c83 0x309435183a9095d))) (q (q (w 0xf9427f8b549c8b 0x392620d88809c8f 0x1e62725c5010956 0x16a432d4e4d8492) (w 0x73410781a29c9f 0x9c06f4e518392 0x45a729cb3f1696 0xc3454b4e5580ae)) (q (w 0x3966320865a9caf 0x1e2a72dc30d06d9 0x8d41b44e5d827e 0x398612481ca9cbf) (w 0x34d60e48d350395 0xada677ccef0d1d 0x39964298e638ac6 0x58c733c2f30539)))) (q (q (q (w 0xe0e1f883829cd3 0x39ae17881670539 0xda44548931058d 0x393e17c8e4e9263) (w 0x1a2a736c8610ff5 0x6fc4e34e6f9166 0x39ce06a800e9ce3 0x39d62d985890c39)) (q (w 0xdaa73bc2830585 0x390a73cc36d19c6 0x106c6ca4e43802a 0x39f619e82c09cf7) (w 0x28ae7168a2b1189 0xd9a73fc1b50aed 0xb0244dc66b1136 0xb025c0c63b1702))) (q (q (w 0x16645c24e819372 0x39425c2c66f169e 0x106c3024e838d9e 0xbc414e4e858826) (w 0x7c40e64e8782ba 0x3a2e1938b529d13 0x58c13b815d108d 0x1914164867e9d1b)) (q (w 0x15f42f18a509d1f 0x14d629a862a9d23 0x3a4e12182390db9 0x3a562d985890ab5) (w 0x220a566c2411599 0xfdc32f4e9782c2 0xac4166862a9d33 0x3a6e3118658859b))))) (q (q (q (q (w 0x20cc3e28b3f0fb1 0x17044598a949d3b 0x191c5fa86670faa 0xb8c6f18a5e9d3f) (w 0x227a6f1c5b31132 0x7fc52a88e305a2 0x3a8632389f91d2a 0x2a52751c64907d9)) (q (w 0x1f443f18ea5867a 0x3aa654985669d4f 0x3aae0ae82fd0539 0x15aa756c0f3095d) (w 0x3abe0ca8d9b0cf2 0xacc0ca8677193d 0x178c6c64677856a 0xcf43464c9f8a6e))) (q (q (w 0x3ac60ca856a9b1b 0x14d633985cd0a69 0x1ee2339c6fb0d91 0x3ace3e287b71d4a) (w 0x154a75ac62d0aa5 0x3cc55c4eb78afa 0x54c4e083669573 0x3ae62e081849383)) (q (w 0x1a3a75dc2490c15 0x15a42e586271686 0xfb25a1c1951d62 0x14dc75b4eb189ce) (w 0x3af643687869d6f 0x182a166c27d0599 0x3afe30285e10472 0x1da2760c9090f35)))) (q (q (q (w 0x27945d3486b90d6 0x1b82761c283067a 0x273432f4ec58642 0x72a4e6c59b1506) (w 0x8544444ec78062 0x2c4c3b74ec98432 0x3b366578d2c9d97 0x3702767c6230cb5)) (q (w 0x2a940ca85cb1c16 0x382e49387fa9b83 0x95412f89611815 0x6944b04c0b9cf2) (w 0xdb412f83389cf3 0x16dc2aa4ed186ce 0x1ca2769c58b02ea 0x16dc2ad472986de))) (q (q (w 0x295276ac58b02ea 0x22441b54ed79166 0x3b4418783070672 0x33a43258cd09da3) (w 0x9544b588911152 0x86e1868e5b0436 0xdb41b383371121 0x29244488a7299a3)) (q (w 0x2932539ccd1060e 0x2c3c3c44cd1850a 0x32ce5468cb29cb7 0xa5276cc2f50cbd) (w 0x16046384edb8c46 0xb9417886e098e3 0x150476d865c9dbb 0x3b862df83ec9dbf)))))) (q (q (q (q (q (w 0x1d2a771c5cb0d1d 0x762772c527089e 0xd52773c26d0b1e 0x5e46384ee985d2) (w 0x2f6e4598bda9dd7 0x3bb612b826103d1 0x252a777cea50f15 0x28e43c54ef182f2)) (q (w 0x25f421885169de7 0x7fc3374ef5952a 0x3be648b88b29def 0x3bce3c380e71de5) (w 0x186a44ac2351129 0xb0277dc4690b1e 0x3bf6073878b0666 0xd5a77fc283192d))) (q (q (w 0x682780c321047a 0x212c3c44f03842a 0x1f3c59f881c9e0b 0x3c2602981d09e0f) (w 0x7440ec858b0311 0x3c3600886a29e17 0x3612787c8ed1295 0x7b41ac4d8586f2)) (q (w 0x3c4e2ea867c9e23 0x3c5618d88b111d9 0x181a78bc45b0a5d 0x16cc75a4f198baa) (w 0xcaa75acbf50b16 0x74a78dc6d90dde 0x2fda78ecd710312 0x7cc0b64bf79492)))) (q (q (q (w 0x11ce239848e9e3f 0x15d2790cb7f06d1 0x3bc34f4f23939e 0x25a47408a289e4b) (w 0x33244b04f278506 0x5d44b84cc98506 0x3b9e0448ee69e53 0x2c5a795c5e70ae9)) (q (w 0x17b430c4b1784d6 0x280c4b881e89e5b 0x76c11088ed1956 0x257c4c44cab83ae) (w 0x3cbe0418d1892bf 0x3cc62ab8cdd0aa9 0xaac184830d1499 0x32ae0bc8caa9e67))) (q (q (w 0x155c2aa802919b9 0x3cd60cd856699bb 0x356a6d0c5a11b41 0x105c3034f379a82) (w 0x3cbc6554f398c16 0x238a797c0e50b16 0xe1c2ad4f3b8bde 0x13742784f3d8b6a)) (q (w 0x3c627a0c40b1e7f 0x16408b4f43847a 0x15e27a3c0ef1e8b 0xe844644f498b96) (w 0x3d362f783c09e97 0x3a7a7c0171521 0x8840dd4f519396 0x3d560ed81d71ea7))))) (q (q (q (q (w 0x2a727abc53f0921 0x8545764f5985c6 0x18727aec2b51eb7 0xe641ef4f5f88c2) (w 0x3f41614f6180a6 0x2afe18d8abe9ec7 0x3d227b2c19d11d1 0x187c33f4f498732)) (q (w 0x372e6e5816c9ecf 0x38927b4c6c50d51 0x10dc1e74f6b8d3e 0x3b1618e8ec49edb) (w 0xfb27b7c8b31de9 0x4c14e4f7188c6 0x16ec4dc83649ee7 0x31c43bd4f7584d6))) (q (q (w 0xea44d44c7186ee 0x9146b04f7781de 0x3dee32588909ef3 0x12aa746c1611d19) (w 0x88c4544eaf9d5e 0x12b40738a2a9efb 0x3dfe2258a0c9457 0x1a34629cc530671)) (q (w 0x1a2c2188a949f03 0x14ac54b4f838c8e 0x24ea7c2c30d1502 0x52c582493b8296) (w 0x3e26171829c9f0f 0x3e2e15f869b174d 0x1c9a7c6ceab0e61 0x22ca45cc29d1172)))) (q (q (q (w 0x186a7c7ccd30b76 0xc3c2024f918bca 0x15540158cb1072a 0x14dc2d9857d0aa6) (w 0x154c75c85568057 0x334c58086149963 0x155a75ccbfb0bc6 0xfb21c5c38b0306)) (q (w 0x115c30e4f938bca 0x19245bf838707da 0x27e45ca862d0aa6 0x17c44be4f958b66) (w 0x2a5426e8ef49f2f 0x15d27cccc5310c2 0x3d044454f9b8be2 0x3e7611285f69e83))) (q (q (w 0x15da7cfc64b12f5 0x26e415f4f239e46 0xa0c0d6851b1f43 0xc3c19c8f969f47) (w 0x16247ca4fa59492 0x3e9e28d89b89f2b 0x39d27d4c61f1369 0x3bc7c64e7588d2)) (q (w 0x3eb601f808c9f57 0x4527d7c0f10f11 0x4ec54e4fb18276 0x220c78f8842953b) (w 0x3e0c2058d689e3f 0x3c760d28f1c9ad3 0x2dfa7d9c20d1f19 0x253c7cd4fb5972a))))))) (q (q (q (q (q (q (w 0x115c7c84f9b83d2 0x3ede2dd81e89f23 0x18b43258abd0cde 0x17941d84fb98cd6) (w 0x3eee11086148763 0x32ea7dec5b907d9 0x17b43094fbf8bd6 0x3eee1158fba9f83)) (q (w 0x7a27a4c18b1e91 0x3f0e316864b157a 0x32ea610c57d1841 0x51c1ac4fc58be2) (w 0x3f262fb897c9f8f 0x3f2e03381490235 0x36ba7e6c69f1db9 0x2ac27e7c6670c5a))) (q (q (w 0x3a3414a4fd1887a 0x3f561f98ab09fa7 0x1a7a7ebc0570231 0x10043a34fd981d6) (w 0x3f267c18fc88803 0x199a7edc2d10625 0x3bdc4b844018802 0x11945ec49718b82)) (q (w 0x2f660ff855888cb 0x275277bc443079d 0x57414a4fdd8be2 0x3f8602d81ca9fbf) (w 0x3602535c28314d5 0x162479e4d818506 0xec62c183b09e7b 0x345a668c28319a1)))) (q (q (q (w 0x18c45c04d178336 0x3bf61568efc9703 0x3bf27f1c3011319 0x3f543044efd8ce2) (w 0x19bc3258fb69fab 0xc8c6c34fb78cd6 0x3f9e1d983de9fcb 0xdb27f4c0690235)) (q (w 0xb1a67ec66919fa 0x18b43364feb8c62 0x174c2e68d4e9fdb 0x3fc60fb86069fdf) (w 0x23b26cac1931b29 0x118c20286130bce 0x30842a98183072a 0x3fce2d9857d0a6e))) (q (q (w 0x23b256acad51115 0x3f1643088711f8a 0x3fd647681711295 0xa624a1c9430bc1) (w 0x14c1ef4ff782c2 0xc244e44ff98232 0x1a646bf85229ff7 0x3ffe0a98a809ffb)) (q (w 0x334a800c0e71dfd 0x2562801c5071166 0xff41ca5005869a 0x18d416043d987b2) (w 0x30840ff8dae87fb 0xc6c34041ff8a6e 0x15e431a85cb058e 0x12b41cc80e70aee))))) (q (q (q (q (w 0x1872803c4fb11ea 0x40261ac82351252 0x139c27683f507d9 0x23b456581e8a017) (w 0x403609f884a9597 0x179c6568d8b1ae9 0x18b43354cad83ce 0x362e17282969aeb)) (q (w 0xa6245cc1631171 0x3ac08a500f84f6 0xa740b4872ea023 0xcc0d150139cd6) (w 0x73436c86cf202b 0x16cc0ff8898a02f 0x13bc1f650198afa 0xcf47c1501b89d2))) (q (q (w 0x407e7d28860a03b 0x22a2810c5e70c35 0x1e72811c36904b2 0x13bc3cc8f9311c6) (w 0x148c279878f09d2 0x1e3a7c9c47318b2 0x71414e502588e6 0x160c7dc41c586b2)) (q (w 0x2e0627d8b80a04f 0x2e043fd90271061 0x714171866b0c8e 0x45403680e71f26) (w 0x38c25c0c7870236 0x16643038523043a 0x149c3348445087a 0x1bd416081eb0c62)))) (q (q (q (w 0x45418d82c901ce 0x9241ac82e31b92 0xbcc0e24b819702 0x2e043db811b1c63) (w 0x191c3a288589703 0x2e065c087848e8b 0x195429184fb10f5 0x11147fe487b8aba)) (q (w 0x454293806101d6 0x1e2c43d8e3d0236 0x292243dc7851702 0x21ea5c0c2e31f66) (w 0x1c9c411487b8282 0x9d41634f938f86 0x409e20d8d4e9f67 0xa5c4dc81b11f65))) (q (q (w 0x3ece171830f1492 0x1da2814c1b103d1 0x8dc557487b90f6 0x13ac71887e0a057) (w 0x17041248f929c63 0xc6c4a683570b76 0x18c42cc82c10586 0x35d4335866f0c5e)) (q (w 0x38c43c581c505c6 0x46c07384730f1e 0x1e243c3887b0f0a 0x166439341c5822a) (w 0x71672e81c49c63 0x215425784191a9d 0x23626a7c62904f6 0x3faa72ec5370afe)))))) (q (q (q (q (q (w 0xda433588a90362 0x3e4e43d87929153 0x1e52454cfb31151 0x30bc2cc85c10e4e) (w 0xcec19b8a4903d2 0x22a627580e71152 0x2392816c4eb2045 0x17044dc502f898e)) (q (w 0x40bc263902d0fe6 0xa5c0b182e3185e 0x1b40308d4f0532 0x38f42ae88a9022e) (w 0x7b430548a98f0e 0x22a43c24d4f83ea 0x1e14033874c9153 0x22a409d81550236))) (q (q (w 0x19e0e290251f26 0x22a61b38f7d06d9 0x22a47bec13b1e09 0x1f3c71e84eb1702) (w 0x19c3d087b70f96 0x1da443d8473038a 0x35c4101818880cf 0x88c0f441c583a6)) (q (w 0x2e06221860490f7 0x26e4334820303a5 0x325c162863106be 0xd527c9ca73035a) (w 0x371e09f8ccb1b8e 0x40be179829704ea 0xd6408d82351799 0x40c61228e24979b)))) (q (q (q (w 0x2612819c1ad205d 0x1e1a81ac53702f6 0x21244ba5033a066 0x19ec18d85cb0af2) (w 0x13ec80386211082 0x19c819878a92eb 0x40ce1dd83eca00f 0x404a81bcedd2025)) (q (w 0x40e61929013869a 0xd3408a80eb1e49 0xd5a792c2971a0e 0xc6c17382f71c36) (w 0x39c09f82c71b8e 0xbdc3704e1b9996 0x40c41ac503b85ce 0x110c1fd503186aa))) (q (q (w 0x136a1fdc59d06e6 0x2e0226dc4ff08f2 0x2e066a683e50b3a 0x40f617582fd0dc1) (w 0x40fe14e81670e5d 0x1a7c5c085d5207a 0x2e0607780eb184a 0x5a4683837b114d)) (q (w 0x1e34034874c914f 0x29cc09d90418236 0x4ec539504394ea 0x10945c05045822a) (w 0x1e343ca8333114e 0x411407382c50f32 0x161c2c28787035a 0x3ecc7c94b818b02))))) (q (q (q (q (w 0x29cc09d811501ce 0x19c8038b810f0e 0x2e0600a854680cf 0x1e2211dc23b1b91) (w 0x50c3a5406780ce 0x19c3b44c419882 0x15ec31a82be80cf 0x21041cc85cb0636)) (q (w 0x3e4e25684b1110a 0x214c2e58da71b75 0x318e0788c6301e2 0x38740f982c91c3d) (w 0xad468f8843042a 0x3c413b88831b0e 0x38767a488849b4f 0x369a7a4c91d194a))) (q (q (w 0x3c413b888316f6 0x19c2ae8d1f0f0e 0xbc4788829c80cf 0x13ec0788f4896f7) (w 0x19e03387689e23 0x3f3a7a4cd41043d 0x10bc1f6497192e2 0x253c1c685770aea)) (q (w 0x18bc32586490942 0xfb27d9c5810a6e 0x6b44ba5007871a 0x411e0a68354a08b) (w 0x3a0a824c3f30c0d 0x4ec08c4e838d2e 0x413637b8384a097 0x22140368057204d)))) (q (q (q (w 0x3f5a813c1190962 0x161c8224fd781de 0x34bc1cd870ca08b 0x12b42588a6308f2) (w 0xf9c1f48516a09f 0x414623c84ac8a2f 0x4ec620505389fe 0x18242d28e0c9883)) (q (w 0x1c3474984430c16 0x36c623d8db09c1b 0x23ea749c6290529 0x38ba82ac329031a) (w 0x277c2554e2f8892 0x1e641248784a0af 0x416e2648792a0b3 0x10cc028505d80ce))) (q (q (w 0x1a02028c3bb0af6 0x1f5282bc84120ae 0x854371505f9896 0x34c455c8db10cee) (w 0x1464746847b01e6 0x220c42181f304ee 0x2b6607a8ad88cef 0x14d233bc2770cee)) (q (w 0x2ae40c984a50d3e 0x34542ed8e8f0566 0x14640b08677064e 0x279a252c2771106) (w 0x267c538453582a6 0x1c4a4cfc1630cef 0x41743c747138dc6 0x1ac4394ab988e6)))))))) (q (q (q (q (q (q (q (w 0x3bd4274874690e7 0x191c752833d0a2e 0x418e17e8aeca0c3 0x30ea832cee31351) (w 0x41a615690679f5e 0x9dc685506b8ed2 0x41b627488609a17 0x2c064458b0106c9)) (q (w 0x2c04837c2e31085 0x14643ca4b0184d6 0x210c17189f920e3 0x1e2c3238b010f0a) (w 0x41ce17182969603 0xccc77a8cf720d9 0x2c04338851d0946 0x22c4674b018f16))) (q (q (w 0x16cc2be81fe919f 0x41b631b82be83ff 0x41d63b3845f0c31 0xfb283bcfab0229) (w 0x112c3fa5079990a 0x6544fb507b8ec2 0x41fe0788d0aa0fb 0x3bd2840c30d0f0d)) (q (w 0xce467b50838672 0x13a48414cf7861e 0x33dc44585bb10c2 0x24ea841c4a30a3a) (w 0x5c4151493b81e2 0x28602180a0a10b 0x18e2843c0db13fd 0xb4c31c50898906)))) (q (q (q (w 0x218c3a285390626 0x334c77a84e90906 0x7ec30c42d38c8e 0xb4c335508b8b76) (w 0xb4e3238ef509d2 0xd12846c44f0ebd 0xa3a1a2c1e303ca 0x32631c84a10192)) (q (w 0x27e2147c62911e9 0x1924803508f8c5a 0x2b8275acbf51d6a 0x13a41f650918282) (w 0x425671e8f8ca127 0x22e27a3cf470e5d 0x83484a509789d6 0x42661718a49212b))) (q (q (w 0x26c468e893516d1 0x1efc3cf85930f82 0x425c3ca49358f76 0x186284ec7852137) (w 0x427e22d8f170862 0x37ae2ac8deb0941 0x116c30c85ed1491 0x3cb2850c30716fe)) (q (w 0x3cb61838a4916fe 0x42866f590a1200d 0x310a169c8b305a5 0x13243c150a38a16) (w 0x378c1b783d300da 0x1ed441687fb0742 0x131c80c88630f8a 0x29fc0c350a589d6))))) (q (q (q (q (w 0x429e18682831696 0x1da2854c0db0549 0x153c25050ab9ffe 0x153e452862f16a2) (w 0x2e125a8cd910f19 0x2294317830d14ee 0x2d462638b5094ef 0x429c3c290ab0f12)) (q (w 0x2b2a5c2c4eb1a42 0x1e0c3b78fbf9f7e 0x42ae2758d210992 0x142c2508acf1e65) (w 0xfd426383ed0906 0x2b3e64a8bbf09d6 0xfd40968c7707d9 0x2b3c06b8bbf09d6))) (q (q (w 0x332c3f54c779ff6 0x42b615680f118ee 0x31dc2758d211f7d 0x6fc4d04c778f3a) (w 0x5941bd85469f7f 0x42c609f8ae0a15f 0x219443387830ff6 0x218c29d85fd0caa)) (q (w 0x131c2648899061a 0x29247db486589d6 0x361c54e81149f6f 0x32240f44a9d81e2) (w 0x18b43258f291dda 0x19aa644c58b0b66 0xcfc6234eeda0e6 0x13ac3248eeca167)))) (q (q (q (w 0x16e42318618a16b 0x42d613590b507da 0x1924333860d0389 0x34743b941c589d6) (w 0x41cc617460d8efa 0x8ac0e283ed0b72 0x3edc1358277216a 0x4f462f41c589d6)) (q (w 0x7160e2878698bf 0xa740b388a71e8d 0x26ec7d68f0a9e8f 0x3c740d288b10b1e) (w 0x78c1358a751372 0x3c2c0e287889e17 0x128c26484eb1f6e 0x3c762648768838b))) (q (q (w 0xc4c24182d509c9 0x2efc430874507da 0x34744164fad89d6 0x340c30c85850b96) (w 0x3eb67d6879ca16b 0x4b400580d71a71 0x2efc1f6848309ca 0x13ac6908acb03ce)) (q (w 0x34e66ad82b489cb 0x12841508f090235 0x1f6453581a5072e 0x1924241866b1096) (w 0xe5e12b84eb07d2 0xfb42dc84632169 0x13243c1813f072e 0x139441387eb0ff6)))))) (q (q (q (q (q (w 0x13ac6908acb04ae 0x3bec2f5879c872f 0x34845658257072e 0x3f6c347439789d6) (w 0x21842f487450a22 0xf12272c79d09d6 0x55c11684350142 0xf9c288868f1e2e)) (q (w 0x2b2c2f6845b07d6 0x135453140a19a42 0x1cf436f8c251c8a 0xdcc2ef873b0e86) (w 0x150c689885f06f6 0x1e0c41685330742 0x161405088270ff6 0x17b430c861b0b32))) (q (q (w 0x128c565820d04ae 0x348422d84110bfa 0x131c27584e50992 0x55e6448eb48143) (w 0x1e52116c0db1675 0xb8c14e878502c6 0x21b43c384eb10c2 0x267c41143c589d6)) (q (w 0x210c3c444e58f62 0x13ac430873d85c6 0x6546d64a639d4a 0x3acc80f87c11362) (w 0x19c453187690f3e 0x3b84263850b0696 0x13ac4368c950992 0x6541d08dac94c7)))) (q (q (q (w 0x322645c88229677 0xb8c52490950f89 0x356e275866b114a 0x218452485f52165) (w 0x39c4984eb589d6 0x24c608d81170276 0x17cc0d983bb0af5 0x8347d581168777)) (q (w 0xb8c1868a490f8a 0x361c55f81189df7 0x26e44984f0981e2 0x18c43e28f090fb2) (w 0x1b477d8c2f0b82 0x13ac6ad84c70ff6 0x1f0a498c7b50f06 0x11e44734d5b9086))) (q (q (w 0x3bee4fd8d131812 0x5c77d84c70f75 0x14cc59c89ef0a86 0x210c3df901f0f82) (w 0xb8c2cc80f11ab6 0x1d1c1f7886d10c2 0x356e64a864709d6 0x391437e8f470701)) (q (w 0x18a413d81690a86 0xa5c14e87950c4e 0x14a47524efb88e6 0x3bec3e9452994e6) (w 0x407c524820d0a52 0x21841718c950b32 0x191c275874707de 0x14a43db87691ab6))))) (q (q (q (q (w 0x1da4275886d1ab6 0x1f044d890648a53 0x3c4421901f0672 0x346a6adc86d0e8a) (w 0x1a3c14b85cb0c4e 0x1f2480f83390fa6 0x19c41a58d5b1d66 0x1da4752886d0e8a)) (q (w 0x14a4770850b098e 0x325443082e30992 0x3ec410d4d5b89d6 0x3a77dc7c51d67) (w 0x29ac51280d7148a 0x22941418fa70a36 0x1f143ec8e9d144b 0x18c41514a458caa))) (q (q (w 0x29ae18688a502f2 0x36ec4d4831b1dc5 0x13243be4e9d81e2 0x17ee2fd86189dc7) (w 0x2b2a784c5111e75 0x274c7574acb9a42 0xaa4e9c1950742 0x13cc258402b9fe6)) (q (w 0x292274ec0f11d3a 0xc9c3704eaf84b6 0x3d1e18d8cda9e77 0x1e147d5c2f314e1) (w 0x3fce0a887669f63 0x3eae13b8fab0f69 0x1e12832c6291b79 0x305c5404e699cd2)))) (q (q (q (w 0x42560a0877c9503 0xd5a6b2d03b1ac9 0x35966b28321046e 0x51c859c4fb0a45) (w 0x1b640328df6a16b 0x8642ee873b0d2e 0x21043408db91af2 0x237c1918db101ea)) (q (w 0x2d9a07acb551b2e 0x40ec1ac4b67863e 0xb8c2cc86769af3 0x191c0b1866b10b2) (w 0x1e74841878a8cef 0x4ec4f387889b73 0x42de0a08768a107 0x1e2c27d90830a45))) (q (q (w 0x2a043c350838a32 0x1e2c3c2908309f6 0x420e3c987951b72 0x37043cb4e699cd2) (w 0x51c29184f31886 0x37063c2879d0c8e 0x1eda77ad0891de9 0xa0c77a42d385a6)) (q (w 0x400c45985390c8e 0x128c3a282d30f12 0x141c7b742d38696 0xb4c27487890f0e) (w 0x39a46e0879d0946 0x1e5484190b52106 0x40445bb42d38f26 0x35e654f8d7896ef))))))) (q (q (q (q (q (q (w 0x46fc80ef204d 0x2d546bc8b77000a 0x19e473889a0800b 0x14cc1ac8355063e) (w 0x12a40e08a3096ef 0x166408a811b1672 0x14045bb82e30cde 0x3e426bcc00509fe)) (q (w 0xe847b64dc18b06 0xe2480387a51e5a 0x7fc6f587af06de 0x18bc324830f061a) (w 0x16cc5fa88990c5a 0x36c41938fd29cd3 0x1492738c27715b2 0x10dc22f8ef5871e))) (q (q (w 0x1ac44224f6f9e5a 0x1f1c3f287db13ee 0xe248038e711ede 0x35cc1488de303fe) (w 0x226417186490b66 0x2fd431d867f0636 0x3db2358cdb909f6 0xdbc30c87bb1362)) (q (w 0x3f3c6f58b7f0b12 0x16cc186830f03fe 0x192c317862d1132 0x117c80349b197ea) (w 0x36c12e84a10c32 0x5040a287710eaa 0x162458a87549edb 0x10dc30c861304ba)))) (q (q (q (w 0x1ee45658f6d0a4a 0x19ec2e586b11362 0x2fd4317863b0c92 0x9766dc84fb0b66) (w 0xa5456c8b531d19 0xa5613b8db11ce2 0x1862358cf2d2035 0x18ec33d85cb1f6a)) (q (w 0x1e2c2d986b113f2 0x13ec12e8521086e 0x97616987851b72 0x1e84073818b1fd5) (w 0x223442289f70636 0x26443d787a50cfe 0x1ac631d84a310ce 0x27dc41a81c11d25))) (q (q (w 0x1fec1d083d31a7a 0x18624c8c4a3105a 0x14941ac8437046a 0x117e22f874c9363) (w 0x53c22f908b0625 0x13ec33d85cb1362 0xe2480386b11322 0xa440ff8de306de)) (q (w 0xd2c29d85fd0caa 0x192c31d85b310c6 0x22641718bf50c92 0x297c15084a08627) (w 0x8d4123907488bf 0x117c80385ed06b2 0x219c3e28acb028e 0x16cc29d85fd0caa))))) (q (q (q (q (w 0x2fd4324862f10c6 0x26c2358c89905c6 0x13ec33d85cb028e 0x18ec17183130d62) (w 0xc4e2d98bf51132 0x18641f685e90f39 0xd642938235086e 0x13a42d9814705c6)) (q (w 0x16cc561831309de 0x1e4c169825d216a 0x4264265877a84bb 0x267c60187e30fe6) (w 0xb4e27d82e309ca 0xc4e0e69015038d 0x1e1c171899f0f29 0x1f12272c5990f0a))) (q (q (w 0x1ac641387b51172 0x15d42b981b30781 0x6ce03384cb0b2e 0x1e8c4da8a490f5e) (w 0x208a433c4a30f62 0x149416988b90bfe 0x132c3dd42d389f6 0x1f0c5328c0300ce)) (q (w 0x19ec2e5886705a6 0x18b431d86b109f6 0x264627288590cce 0x1f443f189e51491) (w 0x267e17182951172 0x1ee453281b31491 0x219c4c8813b133e 0x1ac427d867b0b96)))) (q (q (q (w 0x199c6b9862d0c76 0x6ce25184e510b2 0x6cc272c30d0f15 0x5445f541b384ba) (w 0x10dc433ca990146 0xf9c49285250e9e 0x11642cb85729323 0x2a640518beb084e)) (q (w 0x4ec0a2874f08b3 0x29243d780671322 0x1ec43d189b5061e 0x1d423a7c4fb07ce) (w 0xc3c524806710ce 0x1ee45328437089e 0x1d3c16985250f86 0x1ac427d867b0b96))) (q (q (w 0x18b431d864b0c8e 0x1d42169c3e70e8e 0xc3c524814508b2 0x4ec4cf87b914ca) (w 0x19ec2e5874f05a6 0x18c431686b109f6 0x1d1c323864b0c76 0x9740d984e507ce)) (q (w 0x2a640518bea8367 0xce42fa868e85a7 0x352a22cc30f1492 0x29243138279041a) (w 0x1f14418816314e2 0xb8c1f68459104e 0x13ec27c84f50f16 0x234c3dc45f589e6)))))) (q (q (q (q (q (w 0xb4c52446b18fc6 0x1d44169c30f060e 0x1d3e21b87c3089e 0x234c41182d32119) (w 0x10dc35883ed0e9e 0x17d429185210276 0x13bc3c284e505c6 0x6ce12e81b309d2)) (q (w 0x1f122fac1512045 0x218441388b9152e 0x4ec3238cfc8d63 0x1e1a3a7c5230f3a) (w 0x222c2cc87950e4e 0x13bc3a784a31a7a 0xcca3a7c7850d62 0x1da42798a9520d2))) (q (q (w 0x171410181e3045a 0x1d3c54084ef1116 0x128c69e87850d62 0x8b63c5874f1502) (w 0x20843af85f500cd 0x13ec41189b5124a 0x1d42358c66b0c76 0x299449280670bea)) (q (w 0x19ec35888b90f86 0x18ec27d867f0636 0x4ec44d45f58cd6 0x1e1454b84fb0bea) (w 0x17d612e81b3045a 0x58c1f88c190f85 0x1ac642085450a86 0x1ac441184451831)))) (q (q (q (w 0x19a42cc85c503d6 0x22ec420863b0c3e 0x1dfa2e2c4fb0cfe 0x19c84a85cd0282) (w 0x148455f85c48d63 0x1d2a2e2c4fb0a46 0x2a042e2474f828a 0x13ec3c285f509de)) (q (w 0x1e2c12e81b3045a 0xb8c82c83588367 0x20c2116c25d0366 0x171641187c30cee) (w 0x8b60d981470459 0x181c2cc888b1a79 0x924251889d043a 0xbdc27c84f5088a))) (q (q (w 0xd5c29185270592 0x1e143cc824906b2 0x9740d9822d028e 0x8b612e87988367) (w 0x1cf22fac4cb0f91 0x1e1c2798647168a 0x128c69e874509ca 0x11641f6473d8a46)) (q (w 0x148c27988678f16 0x13bc25185231a7a 0x1dba39ec73d09d2 0x1484224835b0bea) (w 0x33ba2fac13b0282 0x17d4279851f0666 0x41bc3c588590b32 0x17d4840878a8beb))))) (q (q (q (q (w 0xb4c3a645f58f3a 0x13bc21b84591aae 0x219c27985212036 0x13a409d84a3028a) (w 0x17d43ce878b09de 0x3e62169c22d0e7a 0x1e2c0d982d30946 0x132c3b441b38f3a)) (q (w 0x13ec60190770f1a 0x1e6452482e3041a 0x11660a8836a85a7 0xc343c282d30f0d) (w 0x26e412c845885a7 0x2924187838f0f12 0x1ac44ac867a88b3 0xc3417184fb08b2))) (q (q (w 0x1e1c17184fb052a 0x6cc169830d0f0a 0x20d2169c78b04ba 0x6ca22cc9b50c42) (w 0x129414a45f5a166 0x6d415f429589f6 0x4ec4f8838e894b 0xa563c282950f12)) (q (w 0xa5409d90870f0d 0x3c1dd83ec852b 0x1ac60ca8e2c8777 0x9743cc8295216d) (w 0x1e2c2fa82d30366 0x6cc55587848367 0x6cc0a3822d05c6 0x181c66d8522852b)))) (q (q (q (w 0xc6c3ce888b0b32 0x1e140a3824906ae 0x42d411682950366 0x34da0d9c7930366) (w 0x129c442422d9b46 0xa562e688c91456 0xd641aa82451d89 0x9d407382c085a7)) (q (w 0x36e06d8786894f 0xf945888c250229 0x173c1d3885e8beb 0x219e28e81b28e7b) (w 0x15642ad85370b29 0xdbc2cc815b1137 0x1ac506860b039a 0x3fe2492c3c90496))) (q (q (w 0x20d24c8c3990952 0x120c1f6499f9082 0x4ec837836c9363 0x148c3c3886704d6) (w 0x26d6433851d014a 0x27de3ce834b1601 0x1e72506c15b1105 0x1e32515c13b1da2)) (q (w 0x1e6460f8a658996 0x25cc14b4a71936a 0xdb41b582e30636 0x9ac4fb85230276) (w 0x1474052878710ce 0x41844184a8190ce 0x5447684abf8faa 0x3fca561c7d90ea6)))))))))) (q (q (q (q (q (q (w 0x113c5618a7320c2 0x128c292851d157e 0x28ae4338a2b10ce 0x2afe09d8a730f11) (w 0x1e5482282950f2d 0x1e646f287890f1a 0x29c45408a2b10ce 0x28ae0a3878a852b)) (q (w 0x40ea14ac2950a46 0x29c637582d31e02 0x9b429084370c39 0x162c2d989b50eaa) (w 0x5140a3829510ce 0x307c3cc42958a46 0x2afc3c54295852a 0xa544338523028e))) (q (q (w 0x2960528786852b 0xa5626582950f19 0x16cc2c5892918d5 0x3ce0798e328eab) (w 0x34740cd8dfb1819 0x27dc3cc492993da 0xa5427d85270892 0x2943c549b58f16)) (q (w 0x26d6433851d136a 0x191c62189290f2d 0x13cc2518d3d0f2a 0x17f427a84f909f6) (w 0x38bc3cc4929852a 0x24a649489b513ef 0x27b436f821917ad 0x2a066fd89b59a3a)))) (q (q (q (w 0x191c4fc82e32011 0x1e2c69e8abf8b66 0x219c251858b0eaa 0x1e623aac929052a) (w 0x1d563aa89139226 0x1e5a494ceef0f11 0x310c2fe87951502 0x13ec27989130c8e)) (q (w 0x34f414a84f509f2 0x2afa540c2950946 0x219c49489130b16 0x2a043aa829509e6) (w 0x1e2a3aac2951a76 0x4ec43381471da2 0x11ec75647558eaa 0x5403786a90d2e))) (q (q (w 0xe844f783cf07aa 0xa543aa8d3a8d53 0x2a24538429594ca 0x244e1d08e9c8eab) (w 0x1da2540c29520d5 0xe241ef4ac3852a 0x2f6c4764ad98b1a 0xafa580c2830622)) (q (w 0x5a45c04b159166 0x1c846594b458236 0x46c2548c250026 0x35fc1f286d1022a) (w 0x1c8654484f509f2 0x34f42798a811251 0x1ba2494c5230946 0x9ec07780b30026))))) (q (q (q (q (w 0x45408d8b7b0422 0xbcc823829d052e 0x219c0de85270e72 0x148c3908ac31252) (w 0x219c0de8a811586 0xa5403387970f0e 0xa567828ac28167 0xa545118ff5145d)) (q (w 0x219c059811501ce 0x3e9c21140b39586 0x2cc69e4295861a 0x2b0c0a084a30a46) (w 0x39468c8caa8167 0x213c31c40e58efe 0x191c7cd8309050a 0x2b2c12b90208dd3))) (q (q (w 0x18b47c4866c8e43 0x9ec0778af48e73 0xa5c08a8b7b053a 0x3dcc08d484f85e6) (w 0x213e179884f10cf 0x3974265817900cd 0x1dec84b876c9253 0x1dc2540c4c90ed6)) (q (w 0x2a042648ac3970a 0x427449a4af584ba 0x9742758fb704b6 0x425c3dc493595ea) (w 0x97449a87a30fc6 0x186c2f68ea2926b 0x2d4e12d8d030a5a 0xda41178c450c35)))) (q (q (q (w 0x96c3248d0316a6 0x2e06275830d114a 0x1f1c3f28b3b0fb5 0x24d45658b810f46) (w 0x2bd612e84eb15ea 0x1f3c40b85190f79 0x3eac41347bd8f56 0x1efc6cb87ba9703)) (q (w 0x1efe3cf87b70f82 0x2f5e3b590970ef5 0x2f6e3d290970fe5 0x3c474e8c7d1701) (w 0x2e063d787a10742 0x425c410907f0fa1 0x2f6c2648bd71702 0x1ef605987bd0f7e))) (q (q (w 0x1dbc3be8d970ef5 0x36ea3dfc7730ed6 0x1e843d283a10646 0xc8c6324b818f5e) (w 0x4fc6bc87d097af 0x31dc5c08bd70fa6 0x132454b87bf05c6 0x8343de81b309d6)) (q (w 0x1ef40d984eb1596 0x131c12e47bd95ea 0x1e1a3dec7bd04bb 0x6ca57ac7852136) (w 0x13240d94b81898e 0x2f6e5c287c697af 0x9763de825d0b25 0x1dcc77189d30ed5)))))) (q (q (q (q (q (w 0x131c5eb90a50eda 0x1e8a3dec1b304ba 0x2cec3cb49d39cd2 0x1ef44e9878d17af) (w 0x6cc12e84eb098e 0x1f1c18790a08f7b 0x19243168c2f0f7a 0x9742d986670c5e)) (q (w 0x1dc23dec1b309d6 0x1f1c3f287db1676 0x1ef418684c90f46 0x9742d984c7185e) (w 0x3dc429747bd8366 0x223411a84f3213e 0xc8c1aa813b18e6 0x192431d8c2f05c6))) (q (q (w 0x223627585b30cce 0x1e225f5c36f1279 0x6cc12e90a5111a 0x4ec84f488d8f7a) (w 0xc8c6398355046a 0x30661d0893c981b 0x1e843e987c90ede 0x117c1b79007181a)) (q (w 0x1ef444688650992 0xb8c3178649098e 0x6cc2758c2f0cce 0x3da0d9c25d0b66) (w 0x3de41a884508f6 0x428212ec0b30f25 0xc3c316862f0c92 0x1ef62d9889917ea)))) (q (q (q (w 0x21962758a810ee2 0x378a3dec4eb0f79 0x1ee41d0806d1736 0x1e1449a87bd0fb6) (w 0x97427584c910ca 0x2236853878a90cb 0x6cc43284eb1a42 0xe845f54a8184ba)) (q (w 0x18bc3ed877108be 0x22645fa89d3061a 0x21942648a810b66 0x24d2432c25d09d6) (w 0x97443287e50f7a 0x1ef41868b188f7b 0x21943f28fb704b6 0x1ef612e84eb0366))) (q (q (w 0x1e32432caf504b9 0x37aa49ac36f1832 0x24d43cb49d397b2 0x18bc3c2876913a6) (w 0x16cc44c8bf50c5a 0x97427584c910ca 0x13fc6208b7690cb 0xb9c7df49d389e6)) (q (w 0x19e44e98c4106ae 0x42bc07b84f309fe 0x18344f6820d0bae 0x42ac56585331bf2) (w 0xab43b9877d0ef6 0x219426487bd09d6 0x3de3c2825d0366 0x2f5454986a31c8d))))) (q (q (q (w 0x37e44f68df706f6 0x2c2a0d9c3f10a66 0x2c4408c838501de 0x2da41f881b3027e) (w 0xe840368d131832 0x4fc1068d7893a7 0x11cc4e987f31596 0x2bd685887f49503)) (q (w 0x1e1407b8c771502 0x97443287bd09d6 0x1da449a8af481ef 0x2fd4317845f0f0a) (w 0x132407b85b31132 0x97427587bd10ca 0x25c207bc25d098e 0x14bc298843715b6))) (w 0x3d2c33b87ea88bf 0x1ee63f387e30f72 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2576116111964664577828708902240281),(3,220453289377796),(12,792726454290980997),(21,5132046386646723875508227581419688),(35,532369531816794499237045960839),(40,69823804943402543954854023),(51,1139537711398584407),(72,900812294652559497),(73,116560313385109),(78,8412530502476195242009),(80,42041723991981112383887123901597073495),(82,8265100717856723771444),(89,139102515896407),(91,7047444454062500708488),(98,5704441875),(100,5071162016309453935514758474547380),(109,117108257234996),(112,139653010940118),(114,5132043911068876561469307408482328),(121,1787976884513071108),(122,2576143348761407394031426492358697),(123,9335137995265362165847),(135,4612194984565687156772),(171,76473819441643716538441897),(217,172880558255021266250353688692857738772488),(220,1035925232349929606),(226,42041723991981112383882620852464066647),(240,175375997321260),(255,76473450461726243993059496),(256,125355601207437),(267,30239925592079),(269,9335065917328211648672),(278,38387490341792246518718486),(285,3578961118363446878225),(294,508967235931873297),(297,33852284393686771224117264),(302,139103255044183),(320,14646976032994075500562),(326,1139534964633067667),(327,572010484829044787),(330,9335137974922383892649),(358,441397847418920998),(361,14905478154053365456928),(366,100067639189659),(367,124258908332187),(393,88859811120687052333850660),(394,138551351550132),(396,68723839205401),(407,1432213955031851062),(409,106115690905654),(410,4648863265240792809516),(412,140200686117036),(417,1148544911525994671),(418,105565935550637),(419,1144019871287713966),(429,1148557006153900192),(446,454910296843141124),(449,30226134187202777844858884),(453,8560320698774204096645),(455,9664471073),(459,344405802942309272648766425520335762735191),(472,1085494518957596873),(477,69823804992963032254660740),(479,1080917243191697440),(482,77078356079878331315003560),(492,954878033323925636),(498,224306412503116),(506,1148557009375469775),(509,508962288398049292),(510,124807321936022),(512,9335178533160573698257),(514,139101979844796),(518,6510215185),(526,38387453479846891496267846),(529,1085473625820594345),(530,572019280922140745),(547,53331481591825),(554,33853465129440271045066768),(556,4685981958111276752969),(559,2821360087704341929514275865214785544642216035),(562,68010120926460533521105029),(569,712789),(575,15052948535398095282194),(589,6510157841),(594,1040435979809603719),(595,104465885978647),(621,69825095983130),(626,139100905971776),(643,1148557009375109293),(651,123160269340877),(652,55529028624425),(653,9334921796642577686697),(660,42374274409554053252120880519692091479),(666,9335137992515241042073),(670,4501496501875354517541),(679,5132026576280958865541007873998996),(694,1080973868241920017),(727,37480832969667857997201445),(738,626470203840285485343519408169),(749,69826370846779),(762,27204041026120537021349913),(765,628946386445504106124769886382),(774,69520614010078284644802584),(775,1148557009375207605),(808,1017933926738911410),(811,130306960736462),(825,2662693),(827,9408979009250653544489),(841,213856219611140),(842,6510329881),(843,216055242866692),(844,218254266122244),(845,106115489980583),(846,213858904293420),(847,222652312633348),(848,3318039),(849,224851335888900),(850,959366236768223379),(851,21762140573662811898560516),(852,255041945181172799619350069264),(853,3350793),(854,1085469776657350801),(855,3318029),(856,4685981958111276490793),(857,68725181653069),(859,3252503),(861,9371635122109512581172),(862,3350807),(864,33853944789827131569438764),(866,3219749),(867,3252517),(869,3350821),(870,3186983),(872,3252519),(873,3285287),(875,3350823),(876,216057927548972),(877,213861052039244),(878,217707194990636),(879,216060075294796),(880,222105241501740),(881,224854020571180),(884,2843689418449625819368372681256963087831236777),(885,222657145061452),(886,3187007),(890,1040435979809554582),(892,2761029),(893,3318085),(895,3187015),(897,3252551),(898,3318087),(900,14757823148216879308818),(901,224307217989731),(902,217709342736460),(903,216060880781411),(904,33853944789827131569438781),(905,33854018585804027250196524),(907,8389353532),(908,3318097),(910,3187055),(911,3318111),(912,626470506219363903182126620841),(915,59380406329385),(916,8449626689443103023164),(918,140202833862860),(919,2213848004917117108228),(920,2213848004917117394950),(922,2990417),(924,9335115475618426691620),(926,508963389520404559),(927,8892402627798036652237),(930,140204712886445),(931,9335178533160573698252),(932,1148555906575147156),(935,684626314707345432),(938,34155733477830425617817632),(988,344405636788797413786069274201017847119913),(991,569521334222510337301735464984),(1050,463922444504809545),(1051,1148540514956067020),(1052,104465887043734),(1053,69827377741886),(1054,8255086660),(1055,68726725189700),(1056,69825297276990),(1057,4026982453),(1058,463922444504735766),(1059,21103522817663573781386730943262277636),(1060,1071984270166614182),(1061,47832447057945),(1062,572024230469492798),(1063,30226355516597670351470617),(1064,140203706269907),(1065,572017629976780822),(1066,51682885394454),(1067,34088551882774),(1068,140204713017564),(1069,8523849788),(1070,5704785973),(1071,60480052568134),(1072,140204712886460),(1073,1148557009375502556),(1075,270245116848054277),(1076,192970331111500),(1077,106113677393944),(1078,1148557007965921461),(1079,66497598484775708381413400),(1080,1148557007965823149),(1081,5645136078301590331401),(1082,123705326469192),(1083,84119082680392),(1084,1148555360108077246),(1085,105015844151468),(1086,55531042054180),(1087,8560329705974398525606),(1088,69827377872990),(1089,3691421732),(1090,572017632124526614),(1091,100617260548159),(1092,69827377872958),(1093,140204713017532),(1094,76472970630181156010917952),(1095,3172948079714691497988),(1096,106115355779241),(1097,30240126607365),(1098,105015239254048),(1099,7379386762146062336052),(1100,1139543212245614780),(1101,72544257071514820376068260),(1102,3320765255823988736044),(1103,1148550412171165868),(1104,968374537145360519),(1105,117110606307475),(1106,1139548159443738805),(1107,55530236583941),(1108,1139531664957341856),(1109,105015844151461),(1110,1139543211641512124),(1111,571992890495336480),(1112,855784546259771542),(1113,140200551833772),(1114,8892375584755768656008),(1115,56631627382820),(1116,1139531658782220329),(1117,69825498669118),(1118,9335137999664684245200),(1119,116010759012502),(1120,1139534415481462938),(1121,5704810547),(1122,572019281996005438),(1123,1144045712428294318),(1124,572019281996062790),(1125,9408924951217222000800),(1126,100615582834820),(1127,8892235973167320187033),(1128,8523849781),(1129,55529364168745),(1130,97317584117820),(1131,571992890495352870),(1132,8560320698775009566884),(1133,5570527285),(1134,201766424133708),(1135,572008834085085206),(1136,572008834085085222),(1137,140204713033950),(1138,900803498021822473),(1139,3320765255821304053764),(1140,2140029502323630850052),(1141,76171182117838041390874820),(1142,139100905971886),(1143,8389607489),(1144,32989040255012),(1145,37783101318056913930887174),(1146,572010484829143110),(1147,8560081976655388745861),(1148,9335097462319832735908),(1149,34088551882790),(1150,454910296507981865),(1151,59380406575172),(1152,563012082606972996),(1153,1126024165750956215),(1154,454892702644117542),(1155,1148518522240204950),(1156,8523849836),(1157,571992890495377446),(1158,1139534965237235890),(1159,8412616123095850721344),(1160,8855464076159572877366),(1161,9408303396187145691161),(1162,72846562326915467196104877),(1163,1085498367650955437),(1164,77078319244940828349309135),(1165,140204578291884),(1166,4685909891719534927897),(1167,563017031214399533),(1168,97311141625888),(1169,38388007008284184792236081),(1170,594280436058770428981498159121),(1171,55531042127945),(1172,76473081517828775259480151),(1173,15905824890),(1174,696371),(1175,5704687652),(1176,345768926272269113479601280688340564164695),(1177,76171219038349435975631020),(1179,16845873277),(1180,8855464086055177527368),(1181,3579060193706555678737),(1182,328801260268757017),(1183,8412616116498780954676),(1184,8389140533),(1185,38085258954455229361668140),(1186,10133700633),(1187,8412616117598292582454),(1188,68727664648261),(1189,103366375415972),(1190,69823804956922690162450582),(1191,1040433780048076967),(1192,477901680581208801499799199793),(1193,508960089106333704),(1194,4169401049959085973529),(1195,1026930671908069381),(1196,8254881845),(1197,495452588020785190),(1198,8389492821),(1199,563012083076866116),(1200,106115557138606),(1201,8389287996),(1202,68725181546556),(1203,454910296977907782),(1204,99517749108884),(1205,139100369068205),(1206,900799097895395409),(1207,756683907134595081),(1209,69825297104947),(1210,70126220757660545743331415),(1211,14966071328),(1212,247715573369208839),(1213,9224227824150620070042),(1214,140204713033918),(1215,40134322102277),(1216,30240126844950),(1217,391851654179504150),(1218,8560320698775009263749),(1219,47833453846550),(1220,68727664943205),(1221,3726571094801937383449),(1222,8389099573),(1223,109953914503193),(1224,4706034071859284243751928628248601),(1225,1126024165952250003),(1226,8389042226),(1227,563017031214342189),(1228,4649007398023202455628),(1229,131956697178221),(1230,131947905556553),(1231,4685936917166730846270),(1232,250093509938992619872183500836),(1233,1085498367650930864),(1234,328789163828887577),(1235,60480052420678),(1236,495452589698629654),(1237,869299193835159697),(1238,954846694020915332),(1239,1148524020469334161),(1240,117112150016204),(1241,508946894765105169),(1242,2555860939762476901350322098241609),(1243,139650863194285),(1244,106115691372716),(1245,117657945956485),(1246,72544367589844176610787472),(1247,572019281995890736),(1248,77077322904563873509220500),(1249,9408965501208202059959),(1250,1080994217999040653),(1251,60480052568102),(1252,1026924081684324520),(1253,109413689344135),(1254,815232904804048997),(1255,1144046262788087982),(1256,38387490413869084560539692),(1257,314467903028453477856324165657),(1258,8781695141208258961583),(1259,1148550409084117152),(1260,67627347927110),(1261,563017031214735420),(1262,1071983720074371111),(1263,1040455769877504071),(1264,572025876515348512),(1265,508946894630821896),(1266,869295345343258784),(1267,1139543209829392544),(1268,1044962122310148135),(1269,1040435979809603759),(1270,463926292795432998),(1271,56630687752199),(1272,869298094457749649),(1273,1148524020133937318),(1274,103366240837765),(1275,131947905491009),(1276,1139548160853319868),(1277,463918595878494230),(1278,1044962122310688903),(1279,1139516820744831124),(1280,572025879736934494),(1281,124807187701924),(1282,124806717800596),(1283,1148555356685082799),(1284,8892402626148500578480),(1285,1085494519158849702),(1286,11073413173),(1287,1085473625350774944),(1288,508966136420106257),(1289,1040432131183132807),(1290,869299744128032949),(1291,1085473625216491680),(1292,495452589698654246),(1293,1135012671898640556),(1294,1031423832416747653),(1295,131403921899695),(1296,1148557005482770607),(1297,100617462079638),(1298,626464158657663494449379221653),(1299,4685981958109867147281),(1300,9371810781190369230996),(1301,12885696545),(1302,572019282331623472),(1303,1148518522441531542),(1304,56631627399206),(1305,139104060145787),(1306,1139540462862303355),(1307,8855121781692070961176),(1308,1148524020133961878),(1309,1148557005885464757),(1310,1148550412104114353),(1311,8855391997672062066729),(1312,8855337954475728314409),(1313,116558434312327),(1314,5152358503486181951169350932545588),(1315,8855337958878606925848),(1316,139101174472878),(1317,1062976521021980836),(1318,9408979010356273168566),(1319,463926291520200745),(1320,1071984270167023814),(1321,1135007166018068534),(1322,1148550411030347948),(1323,1135033556780195901),(1324,1135017062092513341),(1325,140204511576127),(1326,1130533264211607716),(1327,9335115476717939490980),(1328,9298185943824139460677),(1329,5172640915810359527676320865910871),(1330,14295441480),(1331,508942496181723153),(1332,824242854582960260),(1333,9335083946570933510313),(1334,824258248953725061),(1335,508929300297359377),(1336,34155475169369098644021280),(1337,1139516820879122592),(1338,1139534413736370321),(1339,76472675617390563152789605),(1340,553998283530739753),(1341,4612194980714644938793),(1342,508960089106292761),(1343,103366241173637),(1345,68726725320740),(1346,3136320334185749331972),(1347,508960089106317320),(1348,62128917159968),(1349,1080994217999442085),(1350,56631425687559),(1351,968389381894357087),(1352,46733808074805),(1353,31131979875570177766735876),(1354,140204712902846),(1355,9335079442970970595496),(1356,106115355779217),(1357,1787959290313760772),(1358,58337607564858939335417881),(1359,1819489987478298665),(1360,1837530776884428881),(1361,508967237811044429),(1362,495452590638030889),(1363,3173083187703512612868),(1364,19042611016973841802141704),(1365,508942496047636512),(1366,3173083196499941277700),(1367,571992890025566240),(1368,37480722248671019093557292),(1369,7315562573),(1370,745557),(1371,30238717452307),(1372,1139537711398125655),(1373,34088551653395),(1374,8892375605650314944687),(1375,631425893486010170035998826528),(1376,69825498669088),(1377,344405802942309272647843980214310806224920),(1378,1080994217999442092),(1379,45633893752854),(1380,105559626096665),(1381,1139543211641315502),(1382,35737148137504),(1383,5172640919437247721031693728391316),(1384,117110136283270),(1385,463924642386993193),(1386,1148557009979285692),(1387,69822679752751),(1388,69218862422772157221511304),(1390,139102986403966),(1391,328785314934104086),(1392,40134926139417),(1393,1144032517147312200),(1394,14430150728),(1395,563012082607079492),(1396,68727060865060),(1397,4648867771589467684908),(1398,4648867771589669011500),(1399,55531042119757),(1400,8389099579),(1401,1024059),(1403,69827176046639),(1404,69825296998447),(1405,167679415926828),(1406,532369229695794860247216554038),(1407,454917444138770437),(1408,9408978992213727289513),(1409,33853243727977340482420752),(1410,22542136057873),(1411,2576143337577404545406726624821264),(1412,25994783138088232987705348),(1414,25390246441303524050518020),(1415,103366375415956),(1416,22542136057861),(1417,9408924967160811806901),(1418,1148518522240204966),(1419,77077913330981370791895209),(1421,4685936903971114770473),(1422,968374535333134468),(1423,118209782145156),(1424,30239858483222),(1425,247725470584791078),(1426,56631627227183),(1427,8389009453),(1428,68726255132717),(1429,68726255427661),(1430,8389140539),(1431,37783064221886989923090448),(1432,77077913371529712034717846),(1433,68726255394893),(1434,1148548762098712766),(1435,9408974517205159870566),(1436,59380540940324),(1437,3800421132487614603289),(1438,463924644199129120),(1439,1139516820879220884),(1440,11953868506667541897220),(1441,9408839333338694475817),(1442,3726683684792017559557),(1443,9408924972660920287408),(1444,59380540940356),(1445,1139516820879220900),(1446,787368252881775604444546121774),(1447,9335043396581295685780),(1448,8301994147722375274521),(1449,626473528865958839429235073185),(1450,69825297129531),(1451,1148550411634589886),(1452,9408979020803646873781),(1453,1071983720276877513),(1454,9408924972110828986569),(1455,56631627014151),(1456,990910129817288852),(1457,72846340826363998915141768),(1458,103908211408928),(1459,69823350923296),(1460,360328107062009881),(1461,572024229395554336),(1462,6107603012),(1463,563009333827764284),(1464,108312969494662),(1465,8523251546600273993878),(1466,1139540462862303419),(1468,454889953395154949),(1469,35737685041184),(1470,9408924972660920205478),(1471,132504104681649),(1472,1139527817203351639),(1473,8191322758106854899847),(1474,5132046385739881882791023859794007),(1475,1148550411030372524),(1476,454903699236519941),(1477,463901000940683272),(1478,34088820334614),(1479,68727664844877),(1480,463926292258414633),(1481,9408924972109419585729),(1482,1139543212245352635),(1483,6510207008),(1484,9335178533707510620334),(1486,1824027674583752780),(1487,1783495277937418316),(1488,9408965499558397796542),(1489,436900845800595473),(1490,7822068058931142991945),(1491,8486358058452854882472),(1492,138000857333908),(1493,999917328870326343),(1494,999917328869679127),(1495,70126220933327874010955926),(1496,486444291670548557),(1497,8389492827),(1498,562985690770808864),(1499,463901001410486308),(1500,9408965509455546138830),(1501,9408979020254428250318),(1502,126452360945775),(1503,1148557009375371469),(1504,14631403599),(1505,436892599463739424),(1506,563005485335814217),(1507,1067478469435760772),(1508,12027664488512367419431),(1509,277331515718200808123054522372),(1510,574455261469352824184439570457),(1511,463906499438460975),(1512,463901001544548359),(1513,2089231806845254059076751080964100),(1514,56631426162767),(1515,8485894127209840713753),(1517,344405802942309272647880932258049474166838),(1518,88255311515560969450618884),(1519,6778691589),(1520,77077212210553992518271014),(1521,563017030878896181),(1522,1076488417469587590),(1523,33853944789819433645621292),(1524,727939573918184966781059522583),(1526,6510329921),(1527,571992890830938144),(1528,100616454529047),(1529,1035950524204638342),(1530,1139548160853319900),(1531,626470203545015979678511661200),(1532,6778691657),(1533,1148550411634352305),(1534,486444290798067748),(1535,454910296508121096),(1536,8892375604549595537584),(1537,508960090515644448),(1538,62128916733969),(1539,99517815898244),(1540,508963389319012425),(1541,1148524019999645856),(1543,495452590638030895),(1544,14966595681),(1545,463918595744276548),(1546,8412530547011919970436),(1547,10805321822),(1548,3800421132488487018521),(1549,12684615805),(1550,8892375604550803300525),(1551,62128917299273),(1552,1085497268072390820),(1553,572019281391935567),(1554,1842020078028251140),(1555,232759931426677612220204130308),(1556,9408978994413220364461),(1557,161084493905996),(1558,454917444139032612),(1559,1139540463198052540),(1560,68723839180832),(1561,6376087637),(1562,391858252256043033),(1563,1126026915805282482),(1564,6510215193),(1565,6509764630),(1566,53330676228118),(1567,1148550411030347951),(1568,596755109204251859604763582488),(1569,1148555360108077278),(1570,1085491219885859020),(1571,1148548761964372158),(1572,1148550411231813822),(1573,4362526773),(1574,70126147096801536703266948),(1575,1031427680908943508),(1576,76473007690320082902622356),(1577,1148557008569901247),(1578,574468863618817452035002777672),(1579,8707908163812835532964),(1580,572010484829003801),(1581,572025878461554743),(1582,9335137996365948010660),(1583,40133852315665),(1584,9408852905719624155286),(1585,70126220505415531538866201),(1586,35738289143833),(1587,68723839320089),(1588,572025879736934462),(1589,8892393620597372362921),(1590,968373436022988947),(1591,8892402629995650343087),(1592,4685721942022102832367712372039704),(1593,571992890830938160),(1594,140201759989950),(1595,626470506071762925144583241854),(1596,563017031214440493),(1597,571992890495352854),(1598,571992890495377430),(1599,1135039063399170237),(1600,508967236401635369),(1601,562985691106394148),(1602,9408924972659309617328),(1603,1062977070777794597),(1604,76473413554722344721096745),(1605,1049465172316979241),(1606,53330676531260),(1607,9408979012007084171447),(1608,35738289086496),(1609,13503584177088541343783),(1610,1148557009039925461),(1611,1040432131183288470),(1612,959366238378950809),(1613,12012978229),(1614,100617461989524),(1615,1148550411634647206),(1616,1031424932129874068),(1617,4612122903329531928601),(1618,423386197419933718),(1619,99516071190662),(1620,1144046262788145329),(1622,4888635188481643205678709427503273),(1623,38386715538020300621275180),(1624,626467786025566774630070681732),(1625,88859848212345678522023959),(1626,79171347292193),(1627,83569393803297),(1628,901253294632539205489865859109),(1629,1148557009173799084),(1630,1139548159443722414),(1631,68727664451629),(1632,8449626711987856973988),(1633,68723033915437),(1634,131957436235919),(1635,72846562344937562689806512),(1636,869298644213735593),(1637,4362280982),(1638,1044931881915940873),(1639,116010624778388),(1640,9408979010356273127603),(1641,1148557009375518910),(1642,490936345016475718),(1643,8560104498502420471974),(1644,4686022496006085025847),(1646,70126147164364328548991125),(1647,1130525566690705558),(1648,77077802650529023699435670),(1649,1148524020670898357),(1650,572025879535558743),(1651,999917328870719511),(1652,1031430430090764457),(1653,1677860872),(1654,6235720156976914792583),(1656,8449599694789079015572),(1657,8560320698774741164228),(1658,106115624206397),(1659,1148557009375207613),(1660,114905475432480),(1661,1148557009173881015),(1662,626473226597592421681140826272),(1663,436884902009765913),(1664,954875284611965093),(1665,9335137996365679403184),(1666,140202632265851),(1667,55528894382085),(1668,463893304023654407),(1669,463901001746030614),(1670,9335115473968623616188),(1671,995412079304810661),(1672,47833453633555),(1673,463918595274121235),(1674,33539064520742),(1675,56628540219439),(1677,495452590436966473),(1678,495452590638293065),(1679,47832447000584),(1680,1139543211641315501),(1681,1139534415615705294),(1682,139103322218702),(1683,811093),(1684,10846928735012546469897),(1685,423386199231766547),(1686,4649011904371877331020),(1687,508962288800735305),(1688,47832447107091),(1689,563017029335531597),(1690,88255274414892394825711620),(1691,423386197419933721),(1692,2068941968090061800866585428148228),(1694,139652338819167),(1695,131956697178148),(1696,62127776063527),(1697,17046675516),(1698,307043285955912527111399260236),(1699,84023517582450822507331602),(1700,139652338819104),(1702,69826371084375),(1703,62127776047141),(1704,38386900045993434027507756),(1705,4027015221),(1706,1022438075987951764),(1708,1080990362929848399),(1709,5172640919134905531616551096361047),(1710,16322195845417701916852228),(1711,8412679160296561352741),(1712,17531416839961858464342022),(1713,508967237542551600),(1714,1819489987276906528),(1715,436896997912944708),(1716,9408979018604691038398),(1717,495452587550883862),(1718,495452587550908438),(1719,55528894382121),(1720,1044931881915957381),(1721,139104060407987),(1722,139103456428220),(1723,572024230469533775),(1724,344402311669994876051881861090516693942297),(1725,454899300049502253),(1726,8560329705974398238855),(1728,1031424932129742981),(1729,9408965508355497320620),(1730,27203967239142594794635270),(1731,391847256133115929),(1732,1071983720075411495),(1733,35738087759922),(1734,1148555358832697527),(1735,1071984270166999175),(1736,391853303446970393),(1737,71939609680746622754275463),(1738,2069028632356399463574783756935207),(1740,968374537145335961),(1741,463904850171043881),(1742,463901001410486280),(1743,314473646016419480950440149036),(1744,37783101318059662709833774),(1746,68723436609589),(1747,3763527634444456624153),(1748,4827785482278566801817606686490711),(1749,3210048751038498021398),(1750,391851654179504153),(1751,71335183677961894102401192),(1752,51682885427219),(1753,28715308994614063085436932),(1754,140204511707199),(1755,896271856888840265),(1757,391851654649405465),(1758,16782821947026167265237107175562993670),(1759,104465887043750),(1760,1085494517682479280),(1761,55531914371117),(1762,31131795439656287464644612),(1763,6752310062975195512857),(1764,436884902143983641),(1765,30225285519868054475153412),(1766,68723839320112),(1767,968378385771577497),(1768,463904850170945558),(1769,328789163828871193),(1770,1035941177416278183),(1771,486445391383273513),(1772,4612194981816908029993),(1773,69827377856572),(1774,4686036006804967137335),(1775,162179173105668),(1776,255045269358156281734655688708),(1777,9335137994716076343349),(1779,34156176249234388490338350),(1780,17531453733450004876681220),(1782,172880058922299996417120099891054009958404),(1783,34088820334630),(1784,572024229798355023),(1785,454910296508039221),(1786,25993897608793307228454916),(1787,454899299512557576),(1788,463926292795170823),(1789,53331481927712),(1790,69826370871355),(1791,4686036006805369921598),(1792,40134926082070),(1793,360328106927792153),(1794,283753167957860360),(1795,143617668984422448746939432964),(1796,508942496182009897),(1797,9371846778645937561682),(1798,980486898678163469707078221865),(1799,139104060407869),(1800,27203708975711765798461486),(1801,4612194981816908292169),(1802,508942496182009901),(1803,563012080190865453),(1804,62129789599789),(1805,122108260091140525062103065),(1806,574473998380395573308752715798),(1807,30829748429675369062522886),(1808,68727664943181),(1809,52232104517700),(1810,1819524072808636460),(1811,572019281995808830),(1812,8892402629996791070865),(1813,67627347927078),(1814,572019281996005414),(1815,62128917127233),(1816,130298906320937),(1818,56631426015279),(1819,2398355985748178935849),(1820,5704851461),(1821,508950742452011053),(1822,47831507476487),(1823,62128782958640),(1824,38085775490320789081276492),(1825,37936372719621),(1826,123616465476733266517180420),(1828,572025878461669447),(1829,572025877991931983),(1830,131945757810729),(1831,563017030409134125),(1832,88859811120683203371794438),(1833,76472380379407893694447762),(1834,22541666271239),(1835,9335079442971306139816),(1836,68726724984891),(1837,103366240927798),(1838,1040457422299799716),(1839,869299194304921649),(1840,508942494772543496),(1841,4095641094161963606038),(1842,4685936904520669257750),(1843,4362510372),(1845,55529699713069),(1846,9335043403178834903112),(1847,1148555359906357420),(1849,815235655193903236),(1850,9335137994716411928752),(1851,100617462005910),(1852,7121294493398921978023),(1853,33551455035462749084246022),(1854,1148524020133937302),(1855,8560329705973257527431),(1856,869295345343234198),(1857,252556090025577527100190015492),(1858,62129655373895),(1859,35737685041193),(1860,490917101146767368),(1861,69825297080375),(1862,314454301432251563378183651334),(1863,69825297096763),(1864,1148550411634647238),(1866,9335137994714801275044),(1867,30240126869509),(1868,68724644683836),(1869,8389492787),(1870,9408303396186944364569),(1871,77078356084380282144030774),(1872,77078356138427326098120900),(1874,1148557008100139191),(1875,77078356079876674463203382),(1876,272377942098461808596523040772),(1877,3557138473),(1879,1139543209829441713),(1880,1139534415615606988),(1881,76472859994752709824815126),(1882,9408979012006950068417),(1883,1085497268072390852),(1884,9408979020804318355649),(1885,508966136890007593),(1886,1148557007965921332),(1887,906210194089666827543739220009),(1888,16912474220),(1889,77077507372001861825790112),(1890,1819489987813892140),(1891,216195324652478471),(1892,69827377356839),(1893,631422266007399384577456128024),(1894,237713202851774116047855476780),(1895,68726724984883),(1897,1085493419445690537),(1898,1085493417432424617),(1899,1148550411030290604),(1900,68726725025845),(1901,67623992074276),(1902,1819489987679658030),(1903,4612176966316739493941),(1904,1139541013222342862),(1906,5608458778882961834008),(1907,1085478022457639057),(1908,562985691710447648),(1909,1040457421158785193),(1910,1139548159442591794),(1912,1031427681043259561),(1913,1148518514588811287),(1914,79171347529808),(1915,508949093990056004),(1916,77077913403060406514606263),(1917,5152358504996601247814653495681046),(1918,1148518522239320087),(1919,1040432131384615062),(1920,508942495712141344),(1921,10847144917140509089798),(1923,67706967156864590407270454),(1924,1148557008704381135),(1925,344405802942309272950518224545130608926872),(1926,224859053506566),(1927,1139511323186806948),(1928,70126220505421030774726681),(1929,572024230469156911),(1930,76471531784143406464417855),(1931,8892344075504718569632),(1932,572019282331172911),(1933,2361467000100808409132),(1934,15101239320),(1935,10773348929249242054660),(1936,8892199942722309013664),(1937,76775645027646455489609894),(1938,1002761960408129529494366470169),(1939,1144014922813980820),(1940,9335097462319832473769),(1941,8892375605650314879142),(1942,76473450484232698465886397),(1943,9335137994713458876569),(1944,70126147164364328548991108),(1945,77078356052833091903062164),(1946,495452590436704303),(1947,279805279438555332391464910852),(1948,62129655373872),(1949,14905541203348301398060),(1950,1085493418036633764),(1951,1008928926910283980),(1952,77078356061862833830920380),(1953,572019282331312175),(1954,40133852315655),(1955,140195182403647),(1956,34156213048131548558516238),(1957,4685981958111746515017),(1958,77077839584549018143350918),(1959,382838957232398341),(1960,896316943107244164),(1961,1035927981732978822),(1962,70126183859670450447646854),(1963,454917993894920229),(1964,869291495843684413),(1965,4648867771589668995111),(1966,311980235037594166445973274646),(1967,8892393620597171101872),(1968,8560226109437797523465),(1969,824256599484997779),(1970,255033179546521786635035754500),(1971,69825632911422),(1972,2400521),(1973,38385793133245025526792196),(1976,1085491219885859022),(1978,76473450488728050480898217),(1979,495452589698260999),(1980,2292073234949162710815533139550214),(1981,1139548707387482281),(1982,100066363367449),(1983,436889300593090577),(1984,9408979025751919280321),(1985,140204712779966),(1986,9335079445720085209256),(1987,53329065615377),(1989,69520355926840925008314536),(1990,270245117787709446),(1991,9408979020804653899959),(1993,69822218338743175975985174),(1994,9335137994714801250492),(1995,1148557008704094383),(1998,1080995317645164721),(1999,9334908288592877379738),(2000,869295345343234214),(2001,9335092938926110187689),(2002,1148557008704118973),(2004,572019281996046430),(2006,626470505961028413659245084798),(2007,100061396803607),(2008,756660267097956402),(2009,5132071145447509560596275303620756),(2010,9335137994714264338609),(2011,1139543211641413806),(2012,76473450466230945212498103),(2013,1085497268139057319),(2014,1139543212782469326),(2016,8892393620597372477615),(2017,76473819441645366543835308),(2018,9408979015305954517173),(2019,53330676514864),(2020,9408979020254427988142),(2021,35736879570961),(2022,19647295310230786880356356),(2023,626468995062080377694524375208),(2024,2515298598248603998723620597235756),(2026,2515298598551167508531403343396908),(2027,391835709717291015),(2028,14942254526617756942340),(2029,864796144500637868),(2030,9408884439714383716527),(2031,270245118056177705),(2032,328789163828887559),(2033,1024053),(2034,4685864843627626668057),(2035,70125372315538792245166215),(2036,40134322102289),(2037,1130507972356915350),(2038,1139540463332327612),(2039,314470926228392185669124931588),(2040,508967235126427693),(2043,29140413915141),(2045,1139536062601142440),(2046,29319661201414748022816772),(2047,76472970819338938034225305),(2048,1040432131384614935),(2050,553978492522766369),(2051,1031444175731146949),(2053,1148557009375469789),(2054,47833118335001),(2055,3557064723),(2057,30527775305754885572796422),(2059,2068949396939297146772852771708964),(2060,76473450461726246073434280),(2061,139103053717710),(2062,1148557007093506231),(2063,1148557008704340161),(2066,1736791),(2068,1040433780786299047),(2069,571992889958408224),(2070,626465669814938016584607989905),(2071,824249995636416537),(2072,14905541230836763295776),(2073,1040451374381850759),(2074,8560329707623531487365),(2075,14905424110857367175174),(2076,38387121307835979578744838),(2077,222105711386670),(2078,222105442885678),(2079,3726512548007116849156),(2080,109960826716185),(2081,76472860026284505226879001),(2084,508967236468842544),(2085,88512363937800),(2086,14315123807345938309124),(2087,34155881069802362142638084),(2088,51683154124822),(2089,69825095983126),(2090,571987392802971689),(2091,69823804758733514997424190),(2093,14295441504),(2094,9335092949921024442455),(2095,1080963973643771957),(2097,4648867771589669068846),(2098,16783187047731402508026675650149801990),(2099,100062068400153),(2100,53332152868889),(2102,116011228913830),(2103,12684025909),(2104,125348016988201),(2105,12684009522),(2108,77077913376031111900635312),(2109,8486403073003550941265),(2110,3800452665382795665449),(2112,139101174472756),(2114,846776247694762153),(2116,1126024166355148978),(2119,1139543212245672124),(2120,53331213230105),(2121,1139532216055480524),(2122,1035911484024823841),(2123,9335065928317958266921),(2129,9408965510005369086171),(2132,959370086871089305),(2134,2821372337703397561534462911606999307331756057),(2136,40136536825881),(2138,69825498636353),(2139,10201341985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209a3decc890f85 0x1e523e2c7c5212e 0xf143de87c51e96 0x1fca1e2c4eb0f72) (w 0xf143dcc7bb1172 0x22e441043c589d6 0x13ac07b83c50f82 0x298a1e2c78504ba)) (q (w 0x21ac22f47bd9d6a 0x11642e684f31a36 0x2cc264877f1262 0x1dca22cc7bd09d6) (w 0x32c222cc4590992 0x14c40cb83e51e1a 0xfc42128d1b0ad6 0x30646898b6906de))) (q (q (w 0x1e342e68d4d0742 0x116408889310f32 0xf143cb878b0f7a 0x1e1412e80f70b2a) (w 0x9742758e56878b 0xc6c0aa836888b3 0x28b433e8235146e 0x22a222fc86f0b9a)) (q (w 0x1ef61868ae10276 0x290418d81552059 0x1fec2e68a2d0cfa 0x1e643c2845f0f7a) (w 0x166431d886d0caa 0x2294264830d185e 0x3dc12e83c509d6 0x39c4dc883888bf)))) (q (q (q (w 0x17046c881170fa6 0x1fd43be806d08b2 0x30bc264845f0f5e 0xf161e2825d061a) (w 0x1e2a22cc8711975 0x9dc7d843c5878a 0x172c3a28cbb0f42 0x1eb47a58d1d0f6a)) (q (w 0x13ac3d2879f0f62 0x117e12e80f7078a 0x1db47a586770f05 0x13ac264877b0efe) (w 0x171233bc4eb0f72 0x1e1a0d9c8230366 0x1a8c37e838502c6 0x72c0e68197002e))) (q (q (w 0x2da41f881b30492 0xe840368d131832 0x117c33b87b908e6 0xf1412e84eb01ee) (w 0x1dac74e87a08367 0x172c43884c91976 0xe847a58d1d0f6a 0x13ac3d287b10f5a)) (q (w 0x172c22c878288bf 0x1dcc3df860d1e96 0x177a22cc77b0efe 0xb9c3a083590492) (w 0x2f540c88a930d3e 0x34744f68df706f6 0x1e5409f85331bf2 0x1b46898c1916d2))))) (q (q (q (q (w 0x171623983a113a6 0x38d41718d791cd9 0x14cc09f835706b2 0x17143fb87f30492) (w 0x6cc22f84c908b2 0xf1412e84eb01ee 0xe1461286fc81ef 0xfc409f8b110232)) (q (w 0x1e140368c1916d2 0x14ec23983a11e3a 0xf1412e80f70f1a 0xdbc52f40f78f2e) (w 0x1c5453384508367 0x167437586df1c4a 0xf1630386090b3e 0x97222cc6271c69))) (q (q (w 0x131c07b445f9e3a 0x4fc00240f784ba 0x171635d8782800b 0x2a72306c4c904b9) (w 0x1d3233bc27720e6 0x8cc051878d18be 0x3edc0e2818b0bda 0x3c46c382b50636)) (q (w 0xa4413584eb04ee 0x3edc78587888147 0xa4427581110946 0x4ec42540a38146) (w 0x3dc05187870436 0x17b678587b6838b 0x7142f682950f11 0x28c7db81110946)))) (q (q (q (w 0x97427580f708be 0x28e3c5825d098e 0x13ac33b8f7b1dd9 0x19e442241c584ee) (w 0x3d2c3ea45ed9a3a 0x1e7482186778f92 0x3d2c3e141c5838a 0x3bec75986a38f76)) (q (w 0x1aee088852901e2 0x2cfa38ac4eb1489 0x1c5433b86a3144a 0x14a427581c50d76) (w 0x131c3ca811104ba 0x28c22f80f704ba 0x2b1c4fd40a38f16 0xe5e0508396838b))) (q (q (w 0x14cc1d08cb30bd9 0x379c1228a2c8a53 0x271c6a683a91ac2 0xc7c2e688c90e7a) (w 0x39946dd4677864a 0x36f2351c0f10646 0x217c33d83a90c46 0x1aee192831f138e)) (q (w 0x12c42558b5f20c9 0x39ac6b047158ac6 0x19e44e3885f0752 0xfb23cfc325063e) (w 0x32423dbc45708c2 0xe5c7d647b9827e 0x28c12e834b0142 0x35ec7b540a181ee)))))) (q (q (q (q (q (w 0xe5e256885508f6 0xe5c075869f206d 0x1aec38a85690752 0xc9418f85330d46) (w 0x481c8b44872f 0x14cc351879f072e 0x2d7c6ef43978f72 0x14a668985ed0a52)) (q (w 0x14a42f6c0631711 0x131c3c645298742 0x14a60de85290d77 0xb9c4a5815b1341) (w 0x4fc1ab835505c6 0x17642eb84ff0f12 0x1e1c3c68d1d133e 0x6f41cb85290a66))) (q (q (w 0x28c12e80a10d46 0x97426380f708be 0xea46ae40a18f2a 0x34aa1cbc9c710be) (w 0x404c5a2452988f6 0x1e7e13d8f248e2b 0x1b543cf8715072d 0x271c42f83a9033e)) (q (w 0x37821cbc5331c6a 0x117a38ac3a11a26 0x1ef6051879fa01a 0xe5c2e58cbb0f11) (w 0x13ac07b81bd0e8a 0x1ef43ce80a308be 0x2c043c4439784ba 0x1e7427588610f0e)))) (q (q (q (w 0x3dc12e87bd072e 0x32ec66280ba872f 0x4ec0a487890e9a 0x27141a98355046a) (w 0x21843a2840105c6 0x1e742758647192a 0x117c12e8397201a 0xe5e3ca80a10146)) (q (w 0x1a8c0de86770f31 0xf145928f788803 0x35344e385db0752 0x173439e88c91e96) (w 0x6f405984010f32 0x4fc42743c58d46 0xe5c1e287948803 0x3dc051845f0142))) (q (q (w 0x13ac0ab8bf48143 0x55e75a8d5a8147 0xe5e4d482af0ad5 0x91436f85a51459) (w 0xf160cf8d610d9e 0x1e7405181570f15 0x19e44d4415784ba 0xe840788d87108a)) (q (w 0x110c03183d48b4b 0x67c36786df0d2e 0x15ac30f867d042a 0x10947bb8d4d1a36) (w 0x55c2d287990b9a 0x28c0de83a11a26 0x55e12e86bb04ba 0x36ec4d486790961))))) (q (q (q (q (w 0x29ac3c3419f81e2 0x974275878b084b 0x131c3ed415782ae 0x2840ab845e8b4b) (w 0x16fc396415781ee 0x13ac4188c951d3e 0x1cb613c8d8a8cef 0x1c941ea86d31a51)) (q (w 0x15a469685050886 0x21144fd862508f2 0x18c1e947258742 0x3d0a1bac3750e8b) (w 0x1ef60ee823d1faa 0x10060de853b0801 0x2823dfc3250789 0x117c0ab80f70802))) (q (q (w 0x1c8c1ba86968803 0x11e420f85051a5a 0x27bc61a89a90962 0xdd668983a101e2) (w 0x26a42e885cf0e49 0x3c541aa47258742 0x4fc7d78ef105c6 0x19dc3c3872501ce)) (q (w 0x28c0de80b306ea 0x5e43c3467784ba 0x97433b86ba8e4b 0x38b45aa83c48cef) (w 0x35341d384a90f7a 0xc7c3df43c58b9a 0x187c7d4884d0a02 0x332c1e2856b0aca)))) (q (q (q (w 0x1e642e68f771a9a 0x195420086770d46 0x974051853b037a 0x117c0ab80f70142) (w 0xcdc4bd40a18f2e 0x235c5f482b281ef 0xc7e1918c6282af 0xf1605080b320b9)) (q (w 0x42b475c8a77104d 0x9741e284eb0142 0x96c5a983688803 0x19de275830d114a) (w 0x1a8e3d18d910fb5 0x1004631831b0cee 0x2b0c2758acb0142 0x10061e2825d0c1a))) (q (q (w 0x3484200854f0d45 0x9743068ac309d6 0x22345ed4401878a 0x13ac69084010a9f) (w 0x1e0a200c3c504ba 0x310233bc25d215a 0x1dec3b980f509e6 0xd5409f85fd0ed6)) (q (w 0xb8c33b80f58646 0x13ac1568acf152e 0xd2c1e2825d0c1a 0x31dc12e46778802) (w 0x1e8485887c88f47 0x235429747bf8ede 0xf0422d842d0c36 0x35541718bc70012))))))) (q (q (q (q (q (q (w 0x2af47dc85790cce 0x179c27584a31f86 0x13cc00247c18362 0x1b43c64005841a) (w 0xb1c07381190f87 0x1f1609d83550636 0x14bc00290b10fe5 0x184417187850f8a)) (q (w 0x160d886670cd6 0xdbc3c2893d0f19 0x18bc2bd84a10732 0x117c3e080050c5a) (w 0x348456585e70362 0x1e8c3df82830142 0x13ac30684010cee 0x972002c3c504ba))) (q (q (w 0x2b0c2a786a3170a 0x13ac1e28d210c1a 0x3d43d1440184ba 0x18342758a9705c6) (w 0x3d620083c504ba 0x6c414182e31b8d 0x15ec819800e8943 0x19bc6ba86490b72)) (q (w 0x179c0d884a10cd6 0x3d43df87691596 0x1406b80dd0802 0x18341e284eb0142) (w 0x395c3c5400584ba 0x3d612e83c509d6 0x10060ad82491ba5 0x1ed2250c79f01e9)))) (q (q (q (w 0xd622a7c7a11f8a 0x1846171813f1c9a 0x2d3c41884010ff5 0x3d4002861110c2) (w 0xf14250854f08be 0x1006050825d09d6 0x2aaa2a7c97f0d3d 0x1a8e3fb8677827e)) (q (w 0x71a3cfc2e32162 0xbdc173902b202e 0x1fdc351813f0492 0x1e7c155815b2162) (w 0x128422f84010f0a 0x141e280a10aba 0x6d470d440181ea 0x3ac3d0854f0506))) (q (q (w 0xbc09f8ccb1096 0x128656887a50f62 0x332c70d8b111fb1 0x3c14181b5027e) (w 0x403485887c90fee 0x3743b484a11c7a 0x1407a840101ae 0x131c30683c50142)) (q (w 0x21ac10d400584ba 0x974059860d0ee2 0x86a059c005078a 0x2843c58fa31efa) (w 0x2cc00283c504ba 0x1c8422d8cac8167 0x13ac69085851596 0xf1412e80a10946))))) (q (q (q (q (w 0xc8c0ab40f5800a 0x17c46da835482af 0x1e7432388ed027e 0x13ac0508add05c6) (w 0x117c05983c504ba 0x1d0c12285dc8803 0x1b3c36b8c730db2 0x86415281a105c6)) (q (w 0x140401d827504fa 0x36ec15b82b310a6 0x3c4200832311be 0x6f41e280a10aba) (w 0x100622f80b3000a 0x23b46df8f970fb1 0x17761888309129e 0x1774306c31b18c9))) (q (q (w 0x2c3c3ec45dd85c6 0x153a351c5dd10c2 0x40c407786d781d6 0x1f243ea813f1996) (w 0x1c843068dbe8e43 0xb8c1888309129e 0x28420086a31cb6 0x141e2825d09d6)) (q (w 0x100622f80b301ea 0x218466590010fb1 0x6b46df45dd8bba 0x332c36b903a8d47) (w 0x1c84017813f0daf 0xc9435187c9001e 0x153c37047218636 0xbdc11e8eff0f92)))) (q (q (q (w 0xd5c07380ef01d6 0x4fc6658b6706aa 0x177439087990f3f 0x100406b80dd201a) (w 0x13ac05080f508be 0x2cc00283c504ba 0xaa2002c25d098e 0x3142059c66d0aa2)) (q (w 0x9741e284eb09ca 0xe4c2ac40f5800a 0x17041dd81e88803 0x19bc32586490b7e) (w 0x1e2c29b830d114a 0x13ac07a80d701ba 0x284002825d078a 0x16cc7dd8f2a81eb))) (q (q (w 0x1da21ddc5370afa 0x3d426484e5a01a 0x6c46e3455184ba 0x17763b587a10506) (w 0xeec2ee861108bd 0x154405080050992 0x3d41e288ed05c6 0x60c20043bb84ba)) (q (w 0x1b472681cc8803 0xaac0ad87850ed2 0x132427583bb1132 0x1412e80f5078a) (w 0x6c450f8d928777 0x1e14858876f001e 0x1429b829f11da 0xf1406e80d70142)))))) (q (q (q (q (q (w 0x117c85884a0853f 0xeec2a8829f1132 0x3d41e284c909d6 0x1e34050800504ba) (w 0x212411281d481eb 0x3c4a781e913fa 0x1e2a14fc287050a 0x3d41e284eb14d6)) (q (w 0x2f321ddc00504ba 0x253c272876f027e 0x160479482e30612 0x3ecc05981790a6e) (w 0xeec26484eb1942 0x5e4775829f04ba 0x160481a8f29078a 0x284002853701ea))) (q (q (w 0x155433186388167 0x16047948179053e 0x1d40ea429f8a6e 0xd4c0a182350e96) (w 0x3bdc6a8414386aa 0x6844b982b70952 0xb9c36c86cf02ae 0xc8c7a1814305ee)) (q (w 0x6f423980e50b8a 0x403401781790522 0x3bac1b785810aba 0x1b5c5e640e5835e) (w 0x1f6409f879f064a 0x3bc4072876f0faa 0x3c01781af053e 0x1ba405980d70932)))) (q (q (q (w 0x3bac79490350146 0x14dc0bc85550b32 0x3d41e284c90b02 0xeec050800504ba) (w 0xb8c49081d281cb 0xc7c3e44143827e 0x3c0d781431de2 0x1ba43fd80b301ae)) (q (w 0x132407287730b4a 0x5e47758a6b0aaa 0x28c81a8f29078a 0x97427580f50b02) (w 0x28e05080050a6e 0x1405089291701 0x2bec12840058146 0x28e0e183d68143))) (q (q (w 0x8ac2b8842f0bed 0x1a3c3178feb0972 0xddc48040b38d1a 0x15cc48a81e881cb) (w 0x18b4326864f157a 0xcf42f18bfb0d16 0x2ebc343857881eb 0x55e06e8a1c8287)) (q (w 0x29420e1c0e7022d 0x11c425c425d8bca 0xeee46d848e853f 0x381a1e2c013038d) (w 0x16645f1445f831a 0x12a61fb85ac8943 0x2f5420a86250955 0x15cc02781b689cb))))) (q (q (q (q (w 0x11cc3c845518aea 0x17761798a908b8b 0x18463ee80050fbd 0x1b5e08c8bad07a9) (w 0x14374c4bb0f21 0x18c13b8df48e43 0x45408d82970062 0x1e86002878e8f3f)) (q (w 0x18123d1c0310235 0x1e0c3be877f0b9a 0x1e2c0a4874c8f63 0x1f0602782c68f7f) (w 0x192409682d50cd5 0x26e45b981e8825b 0x1f164b7811a85ab 0x1f143ab8b050f49))) (q (q (w 0xb54187866a8f8b 0x4ac06884b90786 0xfac096800d019a 0x121c32488c109ce) (w 0x1e82066c5090982 0x142c6c640d188e6 0x34406687908257 0x5fc4dc8366819b)) (q (w 0xd92096cb4b061a 0x1a6c15f42d59122 0x26e41b28fb504e6 0x2d2c141830d02fe) (w 0x143478b427394ea 0x344374878e8a13 0x394c0838e808a17 0x4c228dc2830a36)))) (q (q (q (w 0x41c16080d3066e 0x333234dc28b0912 0x3dd42c8811b0406 0x1304295866f0b82) (w 0xd741af8a730276 0x29cc64b82c11d02 0xd744588a48909f 0x2194295866a90cb)) (q (w 0x29cc42788658c62 0xa2415c82d4909f 0xd9417088908573 0x744029811285ab) (w 0xd7c15e886f8406 0x4ec33482d51372 0x39c066812f14e6 0x6410542b98572))) (q (q (w 0xb56330800f02e6 0x19ba438c37713c5 0x26e415e82d510de 0xae4325889106ca) (w 0x4240738a730276 0xae642780cd0d36 0x1eea16ac2970ea1 0x44c16a8069052e)) (q (w 0x1d461bb8b4885ab 0xafc13a84c105a9 0xb8c1ae8a49034a 0x24c42780e70572) (w 0x29cc53a813b0a36 0x3e7a15cc50b0916 0xb561af889106c2 0x17043b988710ef5)))))))) (q (q (q (q (q (q (q (w 0x7441058053010a 0x19f200cc1730032 0x1df41afc5cd1c56 0x26e400c818b035a) (w 0x663bf83650636 0x29cc08488651141 0x6600c87828f77 0x29cc7ba852b0cdd)) (q (w 0x29d43a58c8f0032 0x3c539812f05aa 0x146c049869b0f76 0x33415c850b0916) (w 0x278c63887b08033 0x21400f8773148e 0xa6c0ad81d100a6 0x1df200fc74b0efe))) (q (q (w 0x16143b9877b0ea2 0x166400f858f0b16 0xafc6b88d7304ea 0xd7452481a50a56) (w 0x29d4647801905c6 0x29cc09782d50eda 0x24c34d87bb001e 0xae4285848b0a36)) (q (w 0x17142854019819a 0x3e1400cc019003f 0xae60b1892e8537 0xb563ca8493127e) (w 0xb543d28bf90f59 0xa6e00c850b0536 0x19bc248859911fd 0xb561bb8a9105c6)))) (q (q (q (w 0x1ec408a813d0e99 0x14dc814857a8a37 0x12e4073851a8d37 0xdbc0ad802d189a) (w 0x3f3c2cc8a91053a 0xc3c04c869b0b2a 0x24445482e3060e 0x10dc22e842b084e)) (q (w 0x24c64785090a5e 0x6414d82730916 0x7c28683e70a16 0x28dc52389be805b) (w 0x2262048c7830efe 0x1df404885b31e5a 0x23943d240918ed6 0x26608d809392de))) (q (q (w 0x55409d852d0122 0x1dfc52389248123 0x14263b587730e96 0x55404890190132) (w 0x7c647802d0276 0xb600c829b04e6 0xa74548815b0365 0xfb42df866f05c6)) (q (w 0x142c14d80cd005a 0x6414d82730f0e 0xa6c1398786805b 0x2ab40e540918032) (w 0x1f0c11a82ad022e 0x11dc14b82e306d2 0x24bc0b0848f0c52 0x9ce17e816c8367))))) (q (q (q (q (w 0x11d438682970d8e 0x123c1bc83710c52 0x1e94208892f0926 0x1f0c08b451b87da) (w 0x1e5a2cac0e70a5b 0x26e454685c11496 0xdbc31282ad154e 0x584249848f018a)) (q (w 0x6cc296892f02b6 0x13b429d80cd0a36 0x11cc00c829b005a 0x1df2062c0910a16) (w 0x84c3bf85670056 0x40f40c781cb0472 0x2a1414b86eb00b6 0xdc4314862508ea))) (q (q (w 0x24bc0b08493091e 0x1dac3b983ed0822 0x55404c402b8916 0x24401580c50276) (w 0x33414d802d09da 0x7c260850b0032 0x21da00fc4cd0033 0x11cc408875b1422)) (q (w 0x16646b989e48057 0xdac11a878f0056 0x29d42618bf70676 0x54c28e853514e6) (w 0xae00c84c90032 0x278c1bb89251019 0x1d6c3f7844d00d6 0x7c23987a91022)))) (q (q (q (w 0x54c5398a750a6a 0x4b47ff402d8032 0x24600c815314e6 0x1d6455c8a271005) (w 0x1fb440287a7147e 0x1ff2062c4731012 0x29d404880c5005a 0xac275853514e6)) (q (w 0x640a9835b003e 0x6600c84c30a3a 0x2bb200fc2eb108d 0x1a02015c2fb0606) (w 0x15ca016c4fd0ba6 0x210a048c5ef0772 0xea46d640c58602 0x143c54a40cd833a))) (q (q (w 0x46c018837c825b 0x327a0d9cbdf022a 0x3f7a14dce91009e 0x28144c2437d85fe) (w 0x166432f43a98306 0xc400a8a84899b 0x45408d8493091e 0xcc01a856889d7)) (q (w 0x34a28dcb5f0232 0x34e244828b020e 0x14b63e684730f95 0x184429ac4730fbd) (w 0x1e9622689248edb 0x16c637187370b61 0x2dfa3d8c4451545 0x18fc6d047bb8512)))))) (q (q (q (q (q (w 0x4323e1caf30cba 0x13fc41a484f818e 0x12842ad486588f2 0xa7414b815b0c46) (w 0x143ff44a185ea 0x42144dc486f88e6 0x21c641c82831992 0x2a1438082cd0db1)) (q (w 0x7c40e342cd8756 0x1b620afc15f1672 0x2a3439d82b504fa 0xb3623982cd0bbe) (w 0xac401a80c31611 0x345c71a8d9d056e 0xbd41a9488d832a 0x22e62d98c209153))) (q (q (w 0x238a434c8690a05 0xc8c42948c98a1e 0x2f541ce83ce91ab 0x237e0a38bee91b7) (w 0x27e248ac5bf0ab1 0x11dc6a349218c8e 0x6741d2856a924b 0x24a623b848e833b)) (q (w 0x26a21e1c3c30971 0x24c62e68c6917e2 0x29ea49ac963091d 0x2bec127493f8602) (w 0x25be19385da929f 0x25c61b885a1107d 0x25fe2b38bc90ac9 0x24224cfc2e31269)))) (q (q (q (w 0x248c63949a98b32 0x45a491c63d0646 0x18f44c449bf8066 0x1c0e381897e938b) (w 0x274e1b388ab06d9 0x18e24c4c6211311 0x6b42cb49e38506 0x14822cbc57b0ae6)) (q (w 0x12ba4f2c44909ea 0xa0c50e49ed8c42 0x1a9424282de93df 0x289e3269088944b) (w 0x220251bccf311d5 0x196a51fce3f0ba6 0x29163718da10606 0xa0c51c804b13e5))) (q (q (w 0x18c02c87149497 0x9761dc825c8e2b 0x22a2528c5b50aa5 0x188c4ed48a98492) (w 0x297e13b8c8293b7 0x1b5a531c06d1715 0xd62533c4f300da 0x25e2535c1f703e2)) (q (w 0x14dc2bb497980b2 0xc06180829c94eb 0x29de1db807707bd 0xc0c53dc5a30cbd) (w 0x148c20a84529503 0x3d741594a938a4e 0x2a8e1f88384953b 0xa72556c30d18fd))))) (q (q (q (q (w 0x149a55cc1ef03da 0x2e7437046b38d66 0x2b1e2de8f5e9587 0x3c469b89e90961) (w 0x2a611880a893d3 0x7a2118c9bd0d15 0x187430d8207045e 0x62c49849bd85a2)) (q (w 0x9a447b49318ad6 0x1a2c7ce836491ef 0x237646e8ebe9597 0xd92567c27d08bd) (w 0x90c30547bb8f76 0x223644682cc95b7 0x2b7630e85e30b25 0x300257ac38f0a45))) (q (q (w 0x29247da4afb88c2 0x16d475b4b0984b6 0x2c660a38b649617 0x1a62054c4330151) (w 0xf02592c06300b2 0xad25a7ce910536 0x2d4e314847708be 0x2f425aac3230cf9)) (q (w 0x314c7c14b5f951a 0x2d9e2878bba96cb 0x238a167c27d059d 0x2dde2f48b738a2a) (w 0xeba12ec57d04b9 0x2e061e783d7006a 0x13f45c2c4390a41 0x2e2e0a68bee9713)))) (q (q (q (w 0x2e6e14581070585 0x2eee03d83b315b1 0x15225e3c26f1c51 0x2e7c291454983e6) (w 0x2ee63268bb89793 0x238a1c9c39316c1 0x191c3468cbd045e 0x227e44f8d8296c3)) (q (w 0x32725e6c22f0bf1 0x2f4651780d502fe 0x9601284090729 0x31c00d803f001d) (w 0x139620984e48813 0x7ee16881fb10f5 0x188c1be487b83a2 0x224c08d4bd598f2))) (q (q (w 0x72c2e58d8897b3 0x45a5edc2491902 0x10b45d040938126 0xedc73f4ba18782) (w 0x1554103894a876f 0x3cc42bf853702fe 0xb1a5efc53702fe 0x6c44ea8be9845e)) (q (w 0xb461688b0e93ab 0x32c16880cf1071 0x2c3c06388388197 0x32c31c82d705b6) (w 0x2f7a065c2830a6e 0x155410382a901ae 0x14dc0d881e902fe 0x2e065800b0506))))))) (q (q (q (q (q (q (w 0x2c14180c70585 0x155410382a8819f 0x287c0f442d182fe 0x15d406782d117bf) (w 0xa0c29b80cb0016 0x32e81287908017 0x3a067c6b31139 0x155c0148cdd076e)) (q (w 0xa0c29b817f05a2 0x29441f64beb8016 0xb6c31c8483200e 0x15c41e0804d058e) (w 0x2af460e81e90506 0x15c62f280cb0a6e 0x6d4528c183001d 0x2fde4c2800e97df))) (q (q (w 0x15dc5f7c1b517de 0x32c29b800b0ae2 0x3c0c18bf68ae3 0x14dc5f7857497ef) (w 0x155a5f7c0cb0016 0x18e40bf82d10932 0xb1c4e786851166 0x6d42bb804d13aa)) (q (w 0x2c141853717ee 0x3a168cbef0196 0xb442b883b70716 0xb46005853717de) (w 0xede29b800b17ed 0x171a24cc3bd1cfd 0x15541f683090bca 0xa45b883910552)))) (q (q (q (w 0x155a2b8c537001e 0x7a4328857114a2 0x15dc2b981b117d6 0x12641db800b0506) (w 0x171a2b8c53705a2 0x18e40d88f2b0cc6 0xfb4328848703d2 0x155466e83910552)) (q (w 0x2fac00781830aae 0x12641db800b0506 0x15c41dc83b50a6e 0x22cc329400b85a2) (w 0xfa416d85c30b7e 0x2c2be879885a3 0xede243890c85b7 0x60c1f683911229))) (q (q (w 0x15c65cd800e87d3 0xa0c29b83b707d2 0xee41de800b0ade 0x2c2b78dbe8cc7) (w 0x14243df8098921b 0xb4425986388133 0xb4648682830a6e 0x15c40c183910ab1)) (q (w 0x2c2b7853705a2 0x31fc2ac42d1877a 0x60c50e8a7f0052 0xa0c29b8b9b1ea2) (w 0xb44005856f0afa 0x43416142d18cc6 0x12ba259c2831396 0x1bf436d8c2508f2))))) (q (q (q (q (w 0x2a8c221843b0dee 0x24f46e98b69002e 0x31c4b445098492 0x12cc15f82c31372) (w 0xa0c3ba85090fba 0xb0a331c7fd0732 0x1fb43318d81119a 0x15fc141853b0f4e)) (q (w 0xb44005856f0b02 0x36047b18f508cc7 0x374c3f7490d8506 0x245623987a90eee) (w 0x198e16885c50cc5 0x1ea43bb893d0fdd 0x201423988109397 0x2c2be82d10cc6))) (q (q (w 0x228c50a82be85a3 0x1e32259c2830966 0x14ec3b487850a12 0x122c1cc85810afe) (w 0x15bc16d890d05a2 0x4fc81845098016 0x5bc10c85e103e6 0x166438e86cb0c0e)) (q (w 0x156437b86fd0df6 0x56c00b843b1546 0xdbc4d28dd316d2 0x1ddc3f789cb0492) (w 0x157429d85090f52 0x16042bf82910a6e 0x2434168848b0732 0x1e2c16d800b0ade)))) (q (q (q (w 0x2c2b7890d0966 0x137c32b44b385a2 0x4c2284c3930802 0x41c3528a2509c6) (w 0x18e4284800f0263 0xef41dc848115a2 0xa0c29b82d10966 0x1204098863885a3)) (q (w 0x31fa098c5370506 0x100415486610816 0x2f321c9c3930306 0x15ec16384310d06) (w 0x100608481b50972 0x3a1c9c0dd0725 0x18e420083930262 0x15f414185370902))) (q (q (w 0xaa2098c2d10016 0x2fa21c9c17f0622 0xa0c0f4869b0362 0x287c34d440185a2) (w 0x25a418289610967 0x14261688283161e 0xb5c2b7c4b303d1 0xb4414188a312d2)) (q (w 0x178629b899301ae 0x15be16882830add 0x1412483190f35 0x1e143c587990ed2) (w 0x2c2c0857d0f22 0x42c43fc46578262 0x398440846618f66 0x5fc66046638f52)))))) (q (q (q (q (q (w 0xb1c08086568d07 0x6d42bd85f91166 0xb44005857d0506 0x1a0c2b781e707ce) (w 0x15be2848537071a 0x15bc0078d810cad 0x17e22b7c5e10a12 0x6d414181e7162a)) (q (w 0x3c0da857b17be 0x15f4141856f01ba 0xf9c2f082d10016 0x79e29b838d0d06) (w 0x252a1c6c8b31799 0x15be4dc896102fe 0x17bc342908907d9 0x1db43f488890fd6))) (q (q (w 0x2f3232bc31b0b96 0x20ca342c3ed144e 0x20c400282490632 0x198234dc8150f6a) (w 0x198a330c69b1112 0x1b43de86d10346 0x1ea43f788111c1a 0x19f43218661000a)) (q (w 0x17bc34d88891bfa 0x15bc32b86850822 0x14ec156831b045e 0x15f42c082830aba) (w 0x15ec2e5802f03ce 0x4c41688537036a 0x6d415f800b0afe 0x284a098c7690506)))) (q (q (q (w 0xa0c09881018202 0x3c06e89ee8263 0x15ba098c5e10262 0x15ec14184a5143e) (w 0x79e1688537036a 0x129641c8a230add 0xc144b0830b0965 0x1294063800f14fe)) (q (w 0xb44141850903ce 0x79e0848a12818f 0xb7c2718c610ca5 0x1224069863909a2) (w 0x204c18c877681a7 0x924239828301a6 0x34c083879081a7 0x2f4451440d388e6))) (q (q (w 0x15fc29b80d301fa 0x31c09882d10016 0x40400740d385b6 0x2452080c2831b02) (w 0x28740ad800f0212 0x9242bf8283054e 0x404005858105b6 0x1ca44b242df81a6)) (q (w 0xb1c0c589a50f02 0xaa417183530636 0x129612482830a6e 0x1442bd838d058d) (w 0x71c00780530316 0x56c0c1817f039a 0x2c2be82830a6e 0x40416f84a505a2))))) (q (q (q (q (w 0x14616d824901a6 0x144005857f0f19 0x25a44838a2880a3 0x1443c240d38506) (w 0x1e3a028c00b0b02 0x1e6a028c0510262 0x15ec2e5860711e6 0x2f6c01b818b0876)) (q (w 0x9240368117134a 0xe3617d893485bf 0x1e3c3c682df0f02 0x129606a810085bf) (w 0xb7c3d3838d0f65 0x4c4168857f0a6e 0x1294005858105b6 0x31c3c5405180a2))) (q (q (w 0x1294514405180a2 0x3c3a16dc10117a2 0x23b415142df8362 0xfa416f857b0be6) (w 0xedc084800f0306 0x14416882830a6e 0x1dd4239877685bf 0x1ea2259c595094b)) (q (w 0x12cc271c7a708e6 0x15fc08082df0967 0x406098800b0b02 0x40408380fd0965) (w 0x4c400585810afe 0x40406382da8203 0xc44202868285b7 0x192c286840107da)))) (q (q (q (w 0x122431c84b909a2 0x40416d80cb076e 0x2c2bf82d10262 0xb7e29b828300a2) (w 0x6d42bd8bcd058d 0x32c1db83e9001e 0x15f416881310202 0x14dc14180510016)) (q (w 0x8405c440185be 0x9c406f801b0132 0x19a42a685c10552 0x17cc219842b11da) (w 0x12e431782df0506 0xb6c06584010a1a 0x4c406380510202 0x1604168857f0afa))) (q (q (w 0x29fc00740998016 0x15ec0d881b511da 0xa0c02882d10132 0xb6c26882df0a6e) (w 0x266005857f0262 0x22cc1f480df0725 0x264268812d1e12 0xb6c06583b705be)) (q (w 0x2c2bf813100a2 0x2aaa005c5370506 0xe3c3c9405185f6 0x31e7f188128133) (w 0x1fe206fc7370951 0x51c3c94101932a 0x6d617a885a8263 0x2272138c2891155))))))))) (q (q (q (q (q (q (q (q (w 0xd5432f821107e6 0xb466188b2d06b2 0xb6e01a80331305 0xb7e5888fd70d31) (w 0x16cc75b8d0f1171 0xfa631188d68727 0xaac0c18c070549 0x28c4649885e8803)) (q (w 0xacc78182b48857 0x1a4c23b89268867 0x12ce02c80630d86 0x14263808b6d0dbd) (w 0x165671f844310d1 0xbe41a981f10cb5 0x24241f98cd48bc3 0x20ec10e88808c97))) (q (q (w 0x195e1918dcc8ca7 0x4aa1d4c0dd0751 0x162457d412b8c9a 0x15be19d856e8cc3) (w 0x418a331c1fb1379 0x444049468585e6 0x1a6e03687148127 0x1e92352c1470ea9)) (q (w 0x224466b46d1837a 0x6b435183371372 0x1c567f187d68d47 0x154238ec3871615) (w 0x1ca630b85750442 0x1e0a3aac64d2145 0x8842ba476da0f2 0x23c23d2c62d1236)))) (q (q (q (w 0x1e9e17f8ddb03ea 0x1ed61f2863d1489 0x20023dec1e31435 0x41c1e1485f88e6) (w 0x14d43ee400d801a 0x14d659181c68787 0x8742ff84170e25 0x20ec440852113a2)) (q (w 0xb2c16482b29157 0x14dc2bf887e8597 0x243606c82aa90ff 0x24562d98a5d13f1) (w 0x60c0bc83d90e51 0x3adc61085370ae6 0x1440143d98afa 0x30cc434472988e6))) (q (q (w 0x1ca6394880e9307 0x22024cac4191c91 0x7a24dec417082a 0xa241fe88b11da6) (w 0x8742b548b18582 0x2a8c1e949cb842a 0x17c448d49d587aa 0x142628483ae93df)) (q (w 0x5e4674889103a5 0xb6e01882da82f3 0xa0c06c80d51ea1 0x11d423b8d8493f3) (w 0x1a7a509c493091e 0x4fc5888d65156e 0x94401686a4942b 0x1a7c372811b00ba))))) (q (q (q (q (w 0x22ec56b903b0d3a 0xbdc07680e9115e 0x5345c58c3d05ce 0x30f40768a150646) (w 0x9461878c2880bb 0x1a965e28625124d 0xf9465786bd1a8d 0x2856314847508ee)) (q (w 0x149a50dc2411769 0x289629184f51542 0x826104840f0b91 0x103e2d48dc31bb5) (w 0x136c291813310b5 0xf4054413389f6 0x1b0226dc0bb017e 0x16a637587410856))) (q (q (w 0x239a3a0c14d0a4d 0x2ccc1eb48e79766 0x261c1594a2786e6 0x287e50f8ba6930f) (w 0x37a133c2670d59 0x10e429240df8dc6 0xf942d68bb28a4b 0x29ac6ed46ad8e6e)) (q (w 0x165c34384b89453 0x50e1da81428b2f 0x18c259862517b9 0x30e2259c11b124e) (w 0x1cfc1f64a458892 0x240a39fc5e30eaa 0x149a481c1e91236 0x2ddc80d42d185a2)))) (q (q (q (w 0x10546964a5196c2 0x14841f986589547 0x11ac0448ad895f7 0x2c5637186ac95b3) (w 0x193c32e889119e9 0x2c8e19e8d8d0c76 0x189415a8bad0ad1 0x24925b8c62908e2)) (q (w 0xc9c16749258c52 0x168c56d42cf8c8a 0x2e9e2da86169717 0x14825d6c4f71b41) (w 0xa7a5dac43d09f2 0xa7e4b389270732 0x6ea259c13f0965 0x18c1eb4bcd8082))) (q (q (w 0x2f6e0768f4497a3 0x18c69c4bdf9426 0xf54590862905b6 0x38fc2578d1116d2) (w 0x2ee2590c0f10736 0x7c44a743eb87d6 0x8b20f8c6050c12 0x105c657422d81e2)) (q (w 0x210c420867b05fa 0x124c310847507e2 0x26a4a7c521091e 0x96405b80bd0806) (w 0x27245bf409b83c6 0x2f6135830d1612 0x20ea12cc899152d 0x63429a44039a7a)))))) (q (q (q (q (q (w 0x27264eb87868a6b 0x178c29b857d0aa1 0x2a5e4b087868aa3 0x1e1a2b2c4190ac9) (w 0xfa433e4b0999d2 0x1e6a1f4c323032a 0x3a45e94bb9800a 0x2fae34c8e0c97d3)) (q (w 0x2fbe29b857d1839 0x98e185826306d1 0x1b0242fc00510bd 0x19f420f889d1e26) (w 0x277c3044c019076 0x1d243c349df879e 0x2b3e13f8ace8e93 0x3052603c2831931))) (q (q (w 0x2f41b64c0d9ce6 0x144c1f54c15861a 0x30a6254849287d7 0x220a617c2270375) (w 0xc9c07480ed1d1a 0x31060ca88fb1a16 0x17640cd8d17043d 0x2a6a628c329042e)) (q (w 0x2b5c10f4c7197b2 0x1bcc6d28330843f 0x11e41d38afb0dd6 0x361c25684b10c42) (w 0x9dc07882b50336 0x1bce1768af08663 0x31de25c8471091d 0x320e2a083f71795)))) (q (q (q (w 0x124c00b85411795 0x3d925e5c88312ba 0x9dc42b82b5042a 0xfc40768db29913) (w 0x46c23b8475002a 0x124c29181150a4e 0x149a647c141091e 0x2e5c0d94c93882a)) (q (w 0xce448d82e08367 0x2a2c15542e183d2 0x21b6186888b10da 0x5620bcce7902f1) (w 0x3b5a47bc17711ee 0x1eec7c54a8b8a1e 0x2e5e7f187808f77 0xc0264ac265158d))) (q (q (w 0x27d43c34c9782b6 0x32ae239880893eb 0x131c0654cad902a 0xdbc6434cb18982) (w 0x283e5078786990f 0x32ce020803f0589 0xcec5bf85bd0bf5 0x17ee1f383371372)) (q (w 0x164a65dcb130f0d 0x164e30d86190b6a 0x1e1a658ccb10f19 0xc3412c4b999732) (w 0x7d414e4cbd852a 0x332617f8ddb1983 0x232e4658c111645 0x2e7a0bcc1791de1))))) (q (q (q (q (w 0xc0c17789d10e06 0x2034299885b171e 0x13dc27d863d101e 0x23dc1b1470389fa) (w 0x228441c8107001e 0xc6c6cf48f78506 0x23dc5c7830305de 0x306c3cb879510b6)) (q (w 0x163c35181790e06 0x13dc31e811104d6 0x114c39a85ac82f3 0x24242938f8707e6) (w 0x27432e853b0606 0x13ec27e81790f0a 0x32c43cc81410d2a 0x1e6c31e87870f1a))) (q (q (w 0x242457d88aa82f3 0x216c18182ef0266 0x5f448641338c7a 0x20ec7ac885a82fb) (w 0x4ec1c7826f08a7 0x13143388d3d0a46 0x1e6c3cc878d0ed2 0x5e6658879302f2)) (q (w 0xd942118bfb0371 0x145c0408b1c8373 0x162410485c90172 0x206235861b0c32) (w 0x8a4040811d02b1 0xc2c4b083610bd6 0x28e452589f30372 0x207c19e89d71626)))) (q (q (q (w 0x304458940818506 0x16ac36c40b993ae 0x106c2ef873b0dbe 0x187c31f85670ad2) (w 0x20b432f865d15e6 0x8344f580b91066 0xa0c0c589611372 0x20618582e30102)) (q (w 0xa0c04089f30f39 0x2e60dc89f28103 0x2043ce833d1496 0x1e34658879902f2) (w 0x17ea040c7870506 0xcf42308ac70b06 0x5e424e8d0c82f3 0x3e541b281870b76))) (q (q (w 0x2cfc05e8cbd14fe 0x20414a830d1696 0x32c43cc87870506 0x19f419940818f1a) (w 0x19243db86190b96 0xc6c15686690c76 0x26e42dd833716fe 0xcec52487990f1a)) (q (w 0x6e621187ba82f3 0x1e42104c79902f2 0x21bc4054229800a 0xa5607d811684df) (w 0xd94132811d0de9 0x1384278411d93ce 0xc3625e86690b72 0x1ea44068e310cd1))))))) (q (q (q (q (q (q (w 0x3e5407b8fb7061a 0xa4408e80670846 0xc36235815881ef 0x3c840f485bb0c3a) (w 0x160c08e80f716fe 0xec464a83ec81ef 0x3dc31686491f86 0x20465882090b06)) (q (w 0x3de3cc878d02f2 0xb1c022846b014d 0x370431a82330c36 0x160c55e85e70362) (w 0x1ea4393880c808b 0x1dec6eb877c814f 0x96c1b2411d8ed6 0x5e43cc80f70413))) (q (q (w 0x46c0188f8c81ef 0x205c3d68141022a 0x146c5a2903e8677 0x234c3d785330282) (w 0x108c46987aa8847 0x292410682e30676 0x16641da80a68677 0x6c403386150af2)) (q (w 0x44419d85830bce 0x29e524825b0522 0x2ce2022c25b0089 0x138a19dc80d1abe) (w 0x1442f8b3902c6 0x47426287290676 0x1dea022ca49008a 0x186208ec76b11a6)))) (q (q (q (w 0x203219dc26f19f2 0x29e433d442390be 0x2022230c8150f52 0x11840028473110a) (w 0x8ac162842301ce 0x9bc69e833b0b96 0x4744f384c50276 0x32c405380450b32)) (q (w 0x96c17181790f1a 0x2043cc80f71492 0x185431a8a1e808b 0x16242d981ff1b5e) (w 0x204148878d008a 0x292412d830f02f2 0x562022c79901ee 0x29cc0d288cf1dce))) (q (q (w 0x32c407b8a49008a 0x240a022c7990f1a 0x251c24840a79fba 0x3de3e8894711fe) (w 0x1f6a08ec2f90dc5 0x5e63f187dd11fa 0x1e1a0ffc33d04a1 0x166c087409d813a)) (q (w 0x178c316868a821f 0x17941dc857884a3 0xc3e073843284b7 0xcee14380d70551) (w 0x257a211c4f520a1 0x62c5d744618b36 0xacc56782b689c7 0x15e62f78c468a37))))) (q (q (q (q (w 0x26aa1e8c3af07a1 0xd5a2d5c9af19c6 0xb9c44e45e5828e 0x18fe07887908bf7) (w 0x2dca351c64310d1 0x2aec34c45ef8bde 0x15b62b687628e07 0x6ca39ac5d31b41)) (q (w 0x406c80f41b38282 0x1eb61b88cae8f57 0x41323d7c18b16f9 0xdbc25047b78db6) (w 0x217e4ed82968f77 0x11f6315847d0d31 0x22ae0bf830b0545 0x1a2430c863b1255))) (q (q (w 0x23de53f8786919f 0xd9a47fc063022d 0x124a1b3c36b1d5e 0xca43da495f8a82) (w 0x22244b78e210a02 0x258631e8d4d1102 0x189c3128f570531 0x175457c8608935f)) (q (w 0x1974388890893af 0x13f427b863d0c96 0x276e5148e248e23 0x1a2a282c7170a09) (w 0x1e1a4f5c5eb18de 0x2bdc3044287850e 0x4ec72f4a1f8baa 0x67e1d0819e9453)))) (q (q (q (w 0x2dea539c1f51459 0x7b476d4a79827e 0xbc4535835917c6 0x252422183d694d7) (w 0x5c60b8878694ff 0x1e1a151c2a30f0d 0x20e43c342a7854e 0xa9615287869073)) (q (w 0x1e1a182c3050f0d 0xaa43c3430b8616 0xaae15587868553 0x1e1a071c29101c5) (w 0x35c3c340d581aa 0x36606c878681af 0x1e1a06ec0dd0f0d 0xa0c3c3417782ee))) (q (q (w 0xa1614287868507 0x1e1a184c3090f0d 0x60c3c3417f82fe 0x61614881848307) (w 0xc520c4c2910311 0xa843c343158522 0xc4618887868543 0xb724a5c94b0f0d)) (q (w 0x285c3c342dd8522 0x28e651c8786942f 0x1e1a4b5c96b0f0d 0x23b43c3496992d2) (w 0x28ee51d878691db 0x1e1a517ca2f0f0d 0x28743c34a239446 0x26ae4d58786943b)))))) (q (q (q (q (q (w 0x1e1a501ca030f0d 0x29b43c34a05940a 0x2af657e878694db 0x1e1a563cb3f0f0d) (w 0x2d643c34acf9696 0x141e283878695f3 0x1e1a57ecb0f0f0d 0x183c3c34ad195a2)) (q (w 0x2c3e62787868c1f 0x1e1a452c8a50f0d 0x329c3c34b1398da 0x2c8e64c8786963b) (w 0x1e1a59fc2911899 0x32743c34b459942 0x2d666c087869697 0x1e1a4e0c9c10f0d))) (q (q (w 0x27343c34b739cee 0x2df67938786939b 0x1e1a5c7cf070f0d 0x33443c34b17962e) (w 0x2f8e7658786975f 0x1e1a623cec30f0d 0x3bc43c34c4d9dfe 0x302e6058786989f)) (q (w 0x1e1a10dc21b0f0d 0x3ccc3c349ff93fe 0x31be797878698db 0x1e1a64acffb0f0d) (w 0x42a43c3438b8716 0x32614880c89933 0x1e1a64ec2911fb5 0xea43c34b019602)))) (q (q (q (w 0x21c643887868753 0x1e1a033c29100cd 0x2ab43c3429193c6 0x228e451878693c7) (w 0x1e1a525ca4b0f0d 0x34c3c3456f8ade 0x2ab65fb878681a7 0x1e1a341c6830f0d)) (q (w 0x10043c34bf7983a 0x55e0ab87868803 0x1e1a005c00b0f0d 0x2ea43c343d987b2) (w 0x307666787869753 0x1e1a486c90d0f0d 0x301c3c349f993f2 0x305660a8786980f))) (q (q (w 0x1e1a131c2630f0d 0x5f43c3433b8676 0x3036606878682fb 0x1e1a05ec0bd0f0d) (w 0x2fbc3c3425984b2 0x21b6436878697df 0x1e1a2d5c5ab0f0d 0x40ec63247879156)) (q (w 0x4fc19188af15ae 0xdfc4618d069157 0x1244314829886ff 0x328600a80131187) (w 0x3952653c24b0399 0x107c4344cbd81da 0x332e31e867d1076 0x33364de899507a9))))) (q (q (q (q (w 0xa72667ca9b022d 0x17f43684cd19e9e 0x72c4ee83d499ab 0x335e0348cea93bb) (w 0x9dc15a90551bd1 0x5840ae88fb064e 0xb2457b8e1099b7 0x376c6bb86071766)) (q (w 0x338e31e8e211112 0x43a674c9a307d9 0xba408e410f85c6 0x117c7f0869e823b) (w 0x32345668e2499df 0x1e6a679c1470dd6 0xbec42d4cf5818a 0x329470e84b099f3))) (q (q (w 0x6541168d6a9a1f 0x318c33c8d0e9a33 0x189c5694d0f81e2 0x5444e44d1d8562) (w 0x193428986889a43 0x1e2400c878a9a53 0x34e63cd87931a57 0x34e269dc0190f11)) (q (w 0x27269cc3250652 0x36143a24d4b8016 0x11dc21d8443150a 0x2acc5e5474588ea) (w 0x2d7c4474ab392ba 0x2f2e3148477056a 0x3a2268ec1951a39 0x16242a94d4d82ba)))) (q (q (q (w 0x28521c3c3870b6a 0x2856247849307ee 0x7326abc6d11021 0x1c942ad4d5b80ae) (w 0x7ec30a4d5d8b1a 0x87447d4d5f92fa 0x8e43048d6b8432 0x8c65d482309ae3)) (q (w 0x3e22acc17f0ab1 0x235c15b803904fe 0x1c4c35b81951a3a 0x37a26b9c3230dba) (w 0x1f7a6bac2eb05fa 0x113c2064d7785e6 0x35ee1c785269af3 0xf9e1f3871d078d))) (q (q (w 0x2cfc00784571775 0x16241c4848507da 0x3ebc31f87cc88af 0x504265874e8e3b) (w 0x1e4c23584370a4e 0x131c3c9446b898e 0x2eee03d8fe6967f 0xf7c2168d831ea9)) (q (w 0x19825ddc5e91776 0xbd414e4d7f84d6 0x36262798b869b03 0xf7c020803f058d) (w 0x1f0602687c09b17 0x36362db817f0ab5 0x12f46c9c9091025 0x20aa6cbc5b30b32)))))))) (q (q (q (q (q (q (q (w 0x34dc48e88850ac6 0x26a43c080f11e22 0x132c2d98d9709f6 0x35da6cbcb3f0b12) (w 0x220c6ae4d7798d6 0xe246cb855b02b6 0x4cc3c04d5d8b12 0x7247b085689b3f)) (q (w 0x1ea44078da1832a 0x34660788d188f53 0x108c44281931cf5 0x18f46528afb123a) (w 0x3c427d8d191056 0x367c00283c90f0a 0x35743d4800509f6 0x3adc2ad853102b6))) (q (q (w 0x132c1c48d970aa6 0x2cfc23584bd0b12 0xe246d087968f53 0x32963c2846b0b12) (w 0xad42b086591055 0x187c31380f1186a 0x19643c045618c4a 0x14c42a985990ac2)) (q (w 0x16241c48ca50c3e 0x186a2b0c0050996 0xf7c02981cb046a 0x2b4c2b383990b96) (w 0x1dae3b5877d032a 0x30d60788e9b0569 0x30d43c281950f2d 0x14c43b5879b0b32)))) (q (q (q (w 0x15840ad88d90ab6 0x11ac2c484cb0712 0x8845a34561800a 0x15843ce8551193e) (w 0xab43d4846b0b12 0x184c21890928443 0x16cc5df8ea110c6 0x1e42218c5890712)) (q (w 0x1c92110c4bd0442 0x1e422a8c15b14be 0x18fc3b44561897a 0x14c13581d48c7f) (w 0x62c08b8c3d0f16 0x18fc3b4879b186a 0x142c4855b0b32 0x12f459f82210ac2))) (q (q (w 0xcc231fc3890996 0x1e5c2a8878b1b12 0x1da439285370f36 0x1ea459f84cb0c7e) (w 0x1411083891daa 0x1ea43ce43318ac2 0x120c22b43318662 0x2364506872488af)) (q (w 0x88619882210b12 0x2e1c44f831512f5 0x22cc32684dd09c2 0xcc6266855a862b) (w 0x1e042c483890941 0x132c25e8777000a 0xc546bf876c8907 0x3b542c484cb0ce2))))) (q (q (q (q (w 0x114a250c26b0712 0x1e0c27d85230276 0x120c3b8826b0942 0x1ddc3b780050f02) (w 0x88459f84bd0996 0x172c67287908907 0x9ac48485990c2e 0x12f42c4879d0f36)) (q (w 0x1e22250cb3f08d6 0xc541f644cd9196 0x35fc64284cd0fae 0x88459f85890942) (w 0x128613583891daa 0x162425085b318d5 0x35dc14e44a188d6 0x16cc74a800502b6))) (q (q (w 0x11ac25e85890712 0x95c46383de899b 0x73e30e8613039e 0x13763eb8d810f8d) (w 0x22cc1fe80e71875 0x156c0ad81cf09ba 0x11ac2c485531d6e 0x120c1c48ed50442)) (q (w 0x73e2508b3f099a 0x137631d86590f35 0x152c31c82750531 0x166424a815b09ba) (w 0x1fa2270c4cd039e 0x148a2a8c81318b2 0x2246c184f30f7e 0xc541f68bbb0bd2)))) (q (q (q (w 0x2b2429145618c5a 0x158625e85611a7a 0x15843eb8ed90f8d 0x16d42708e5d11b2) (w 0x128426681cf0b32 0x16241c48ed50906 0x73e1108b3f08d6 0xc541f685e90d15)) (q (w 0x24243ce862d1166 0x16642db87890f36 0x3cf474a88d90ab6 0x120e11085890712) (w 0x10bc30985991d81 0xe240c2801d07be 0x1e740e7846b0b12 0xaec4a644a18906))) (q (q (w 0x31c29b8975186e 0x12841f683c709be 0xf9c24a8b3f0f3a 0x16241c4801d07be) (w 0x61400484bd08d6 0xb0215dc1cf0906 0x10b434886311376 0x22cc18a83ed085e)) (q (w 0x741ef83e70576 0x16241c481850012 0x120c265846b097a 0x7e430e41cf839e) (w 0x16240e785b703f3 0x18420e7c48308d6 0x73c21880451cce 0x12f42fe848b0792)))))) (q (q (q (q (q (w 0x1e24241815b08d6 0x13ec34a41cf8442 0x132c3e6876f0fb2 0xaee1108b3f097a) (w 0x184c2e58d3d1101 0x1e02160c9090b32 0x8a43ce82c10aa2 0x132c1e482bb0102)) (q (w 0x2cfc23584bd0bfa 0xa4215dc589039e 0x10c40e7849509ba 0xa462cc846b0576) (w 0xaac171865f0f35 0x10c424e82910a96 0x16640e782bb08d6 0x197c17d878a8523))) (q (q (w 0x13d44c885a88583 0x148c6188b3d07e6 0x1da43cb8cb70a4e 0xb043c585310ce2) (w 0xa442a9879b0bfa 0x2c1c485890f22 0x17f404084cb097a 0x10c459f81cf0792)) (q (w 0x8843c4846b0576 0x8861108788839f 0xa465f985e91669 0xe242db81f90ab5) (w 0x362a0fcc46b0b12 0x1241ef42bb8f82 0x95c0d2807b0466 0x23640f481850bd6)))) (q (q (q (w 0xe2415d86350512 0x7e4459846b0b12 0x22c40c240498442 0x213c11081f91166) (w 0x8ce26584bd0092 0x2362148c291078d 0x124427823307fa 0x22cc25e85890996)) (q (w 0xf7a024c22103f2 0x9c00d88d90522 0x16241c480490012 0x7e4459846b097a) (w 0x14dc05340498442 0x8842c481f90092 0xa3c14c4049892e 0x2bd2053c0c70732))) (q (q (w 0x31c27d80a715b2 0x1e742d9815b097a 0x16dc0c28b3f0092 0x236401383890aa6) (w 0x1ce406340278b12 0x152c0e7815b097a 0x39c1fe40a7804e 0x13ec33f88550636)) (q (w 0x88414c8623014e 0x1243ce815b004e 0x3f8c3cd4027967e 0xe240138e950093) (w 0x1e7447a8d92804f 0xe645f9842f1b06 0xec4004801d07be 0x115c2cc85b30b6e))))) (q (q (q (q (w 0xe1c31784711362 0x355467888d90aa6 0x12f42c48389004e 0x8840e78b3f08d6) (w 0x1fa47e58764804f 0x172c44487810f66 0x38403b803d086a 0xc6c45983df0f3a)) (q (w 0x16cc00782bb0766 0xe1c1c584851362 0x35546788b450aa6 0x73c23584c70996) (w 0x2041c485891b1a 0x9c14183c90bfa 0x3fb203bc4bd0442 0x16cc74a85530542))) (q (q (w 0x9c0e785890712 0x100c3ce40a780ee 0x38618d88b3018f 0x11ac07082bb15a1) (w 0xa0c1c485891b1a 0x9c59f8077097a 0x9e053879b0442 0xb1203bcfc111d9)) (q (w 0x2c7c41c40a78ade 0xe9c4d384aa81c3 0x22120c2c4f90b9e 0x30ac0b641cf89f6) (w 0x4ce27d813283f3 0x19f2110c9db06a9 0x7dc1a942339ad6 0x2272122c2450c0e)))) (q (q (q (w 0x1eec548428f8e2e 0x15f439f429185ea 0xaee22486048543 0x15541b7815b1185) (w 0x153c45542c18aa6 0x1c045c04315827e 0x287c6a08e2a8717 0xe9450943b18b9a)) (q (w 0x37f21d9c4fd0e22 0xf1e3608be7083e 0x1b6430f870112fd 0x38aa1efc5db0cfa) (w 0x22221f3caf7041e 0xdc461543fd8bb2 0x124c00b816d08ea 0x23ea216c92f091e))) (q (q (w 0x215a0ccc3290332 0x2492217c8fb006e 0x1b7c35a8c8f195e 0x2b5c81d443188ea) (w 0xfc4275443586ae 0x3b7c4b244578926 0xe2a235c2f51db2 0x388c5c2438b8dbe)) (q (w 0x12560fb85488907 0x400983af17fd 0x1b7c365870117ba 0x1894616847507ca) (w 0xf5c2098bfe875f 0x14e43288d228827 0x2ebc2f18a4d16c2 0x143c1fa88c915f2))))))) (q (q (q (q (w 0x139c5e08a1287eb 0x24b4158449789da 0x22b2250c0190ede 0x3443c844ab89da) (w 0x137626080ca899b 0x137626e84c10451 0x1c8426fc4c30195 0x140a298c76909c3)) (q (w 0x152633e868109ae 0x142c298841117bd 0xeda298c4dd0f1a 0x19ba16ec8c105ba) (w 0x152e27685b920de 0xddc2a8c9af0a85 0x16642b0c78d0f2a 0xb8c26e866f1132))) (q (q (w 0x1e3c2988eb11086 0x19aa2a5c7210a96 0x16a61f684e70c92 0x16a22dac5bf0f29) (w 0x14c642182e30a62 0x14c427685b50cdd 0x1582298c84305c6 0x220c298895f0a76)) (q (w 0x14c6390878f09ba 0x27fc2b0c0db0f1d 0x14c426181530b8a 0x16d684082a48b53) (w 0x5dc1554611850e 0x1b441bb877a8c7f 0x1dfc3a58a4707ae 0x46c1ebc8e50ee6)))) (q (q (q (w 0x2ff43bd46d191ca 0xa8c0ad90410ee6 0x19bc21286310b32 0x4ec0aa852b114a) (w 0x142c29890810436 0x245210dc4dd0b52 0x33bc370442582b6 0x8be11783488e23)) (q (w 0x104450981931fc1 0x1c8610d87850a16 0x2f7c50981930941 0x86c3c2850b0b52) (w 0x1c8411a83690636 0x14c420890810a56 0x139c1f684dd0f1a 0x19247de44a189da))) (q (q (w 0x139e840866f114a 0x1d1428489830d61 0x208c65e8e030876 0x18942a1877b104e) (w 0xddc3ca44ed8922 0x3af4239851d09da 0xfb42df83ef0b32 0x229432485a909ce)) (w 0x14c484084a10cde 0x139e285821b0f0a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16980287575),(3,220453289377796),(5,127008962437172),(6,569519521387309359252769267859),(12,139103321989303),(15,172880058983147226134990868334546285281284),(18,116561655931021),(19,132506520821961),(21,567522276753776686),(22,572019281593229374),(34,9372085506265330876488),(35,532369531816794499237045960839),(36,2064437),(40,563012080190693408),(46,572010483352526873),(51,1139537709519003701),(59,626470506366942352774293594164),(64,869295340913229876),(72,9408884439714182652111),(73,900812294114713622),(76,15033565217),(77,477902587829124466117000102020),(78,8412152194057900466201),(80,33852062992223840661471248),(81,2951807851953010319399),(82,8265100717856723771444),(83,8449478081103512387636),(84,16040190086),(89,77077876437505318000713878),(91,7047444454062500708488),(92,631422264937474721353792110726),(94,1139543209829343284),(98,8389058613),(99,1144031961485680702),(100,5071162016309453935514758474547253),(101,1753300),(102,463918594066161671),(103,2535541388028047405901083754987552),(104,2072663),(105,864791743836618804),(106,84122639949876),(107,117107988783156),(108,84122639835188),(109,117108257234996),(110,117107988668468),(111,33853944789815585354924076),(112,968378385771298868),(113,954845044417790005),(114,563012082606973001),(121,1787976884513071108),(122,9408924972660920164535),(123,8412616117599836217398),(128,1135017062092415026),(135,851249056633888804),(142,1842040971433844782),(149,1148541614736023735),(150,1148557008301646014),(152,15032918049),(153,69827377766487),(161,631419546256445735178121560214),(171,1031441424602669108),(175,463926289976598566),(184,95119098552372),(187,92919806599220),(188,68916594038346598693904425),(190,846771847970201652),(191,125905692565556),(193,125905155432500),(194,508963389251969103),(196,1026915284114505781),(204,571987392802971655),(206,495452588758982663),(207,4685936913317500477465),(217,55531847458841),(218,69827377504309),(220,8892366577557923397815),(225,10133643272),(226,3800421132488084480022),(231,572017632325853206),(240,175375997321260),(243,1040449723704950919),(248,279807697290302658488111005712),(252,247615211566051757398566412292),(253,12819341489),(255,1148557006153900205),(256,125355601207437),(260,1085473625820594351),(267,30239925592079),(269,1139534413736255543),(271,38387453335714109019439118),(272,14905541237433833062432),(276,16980295893),(278,4685972942113311342617),(279,1144045709810942134),(280,42374010621851355189143765459766738996),(281,4686022467965317193775),(285,3578961118363446878225),(290,508967235394977837),(294,508967235931873297),(296,1148550411634630846),(297,33852284393686771224117264),(300,9335137989766126305332),(301,8892375605649576943782),(302,1085494519158989007),(305,7121298991499581726772),(307,132503634845841),(311,139103255052384),(312,860288146155643045),(313,88255274455431388676268036),(320,14646976032994075500562),(321,12282388532),(322,12550823988),(323,12013690932),(326,1139534964633067667),(327,37781809897339221321302060),(328,8560320643241081315381),(330,84023517546405530666336262),(333,1148550411634647175),(335,67103315764159089451073609),(336,9408924972111030395086),(337,103366039732276),(338,103366039601204),(339,97867541938228),(340,846774597487591476),(341,103365100077108),(348,55531041890345),(349,508967238280945737),(352,8707908163813706997813),(357,33539064520726),(358,772461571086615318675224158595885870416136884858881622020),(359,571990141984759834),(360,37782510936674313141977120),(361,14905478154053365456928),(362,9335043348746096681013),(365,47832446869511),(366,76472897032376939128995893),(367,14647106630235101274130),(368,77076142290419659933319322),(384,8389042212),(386,106115557187636),(388,139100906020916),(389,106115557072948),(390,8892339564756990173336),(391,88861619117782906542817286),(392,139100905906228),(393,88859811120687052333850660),(394,38386088290163451918172166),(396,68723839205401),(399,70126220505415531740192793),(407,1432213955031851062),(408,8560320682279046193212),(409,106115690905654),(410,4648863265240792809516),(412,140200686117036),(413,959370085729984564),(417,1148544911525994671),(418,105565935550637),(419,1144019871287713966),(429,1148557006153900192),(431,572019281995743270),(435,1139543209829449888),(442,38084963779533401053650969),(446,562979093835259945),(447,55531041890309),(449,30226134187202777844858884),(451,1085493419445952713),(453,252566972018359216770139103300),(454,8389304385),(455,9664471073),(457,76473450461726246140805320),(459,4058747614811174461495),(468,1044961021926613044),(471,138851988951687378464763212895256414945320),(472,572019281995890735),(473,2576175538527306917812122180821065),(475,1139534965237276850),(477,5704745013),(479,1080917243191697440),(481,117661972824128),(482,216195324652363781),(483,21103766332862303684425424588553699372),(488,6612318096553315727870111797805062),(491,72542928559133548205121560),(492,596759038729724023150413791284),(495,2576138397605417973879515526840364),(498,224306412503116),(499,572017632728195119),(500,4685968447310448222249),(501,1148549861811642583),(506,631425893485992153446385975348),(509,508962288398049292),(510,572025879065509935),(512,1031427678694064180),(513,9371909829592087273534),(514,139101979844796),(516,10134659209),(518,6510215185),(519,572025878931587117),(521,3726625152293264719880),(526,38387453479846891496267846),(529,53332421566486),(530,9335137994714465665061),(533,110621361578704934185582662),(534,30226281788179166657871912),(535,34088551882759),(536,2576106206026424949663344349339692),(537,88859811125191751070040070),(538,122106193546840333605068832),(547,53331481591825),(553,7121235933955758202974),(554,33853465129440271045066768),(555,382850503782170649),(556,56629077106735),(559,17531453724441157293981700),(560,68727060865092),(562,68010120926460533521105029),(565,563005484463300661),(569,712789),(574,119990389043708725337047044),(575,15052948535398095282194),(577,53331616145476),(586,55529901105197),(587,9335065932714931200006),(588,8560329705974398378119),(589,6510157841),(592,1139534415615500343),(594,117661972496408),(595,104465885978647),(596,13429734148748914237484),(597,1139543211977056444),(601,250089580302844541673459220505),(614,2072790),(621,8818480512723420586124),(622,16980385993),(623,15101231257),(624,16980385945),(625,70126220933327874010824743),(626,56630687965263),(627,9335065924475841749047),(629,382848854380511257),(642,105785658358789363949223996),(643,1148557009375043636),(645,16980385876),(651,123160269340877),(652,55529028624425),(653,2287643987311497232388),(658,436900846203641888),(660,51682885181459),(662,117661972742198),(664,139103320858677),(666,247725470450524196),(670,4501496501875354517541),(676,105785695184723516353790014),(677,1139543211975827509),(679,14942191480071398768646),(680,486444290798026805),(684,8707894651363544899636),(688,84122639433780),(690,495452590437032015),(694,8855337954478413062225),(695,1031430430359216180),(696,968374536339767428),(700,1148544913673674942),(713,596759038508259498279524761768),(714,279803466603453438483109584944),(715,2843671722270981878763692598669399748884488342),(722,1013427027032211520),(724,1139534413736124471),(725,1148524018590162996),(727,37480832969667857997201445),(728,37480722248663321169739820),(730,1139516820543406132),(738,1753173),(749,69826370846779),(750,46733808115765),(752,563017027993190445),(754,53330676531248),(758,454903699236659205),(759,1148557008704299215),(762,27204041026120537021349913),(765,27203708975713965023019052),(774,105007723020313),(775,1148557009375207476),(776,1139516818530132020),(799,846769648611401780),(805,572025877320769606),(808,1017933926738911410),(809,69827377741871),(811,572025876515315760),(816,1085493418036633776),(817,1085495067505320125),(825,2662693),(827,508942496047636505),(833,8449626711987856973876),(834,567488191759032366),(841,213856219611140),(842,6510329881),(843,216055242866692),(844,218254266122244),(845,31133455808768451700531209),(846,213858904293420),(847,222652312633348),(848,3318039),(849,38387933104204405648506956),(850,563005484463398985),(851,21762140573662811898560516),(852,255041945181172799619350069264),(853,3350793),(854,123315045791168742289932332),(855,3318029),(857,563003285440143392),(859,3252503),(861,15101239368),(862,3350807),(864,33853944789827131569438764),(866,3219749),(867,3252517),(869,3350821),(870,3186983),(872,72542928559133548205121568),(873,3285287),(875,549710364953505967435875033096),(876,216057927548972),(877,213861052039244),(878,217707194990636),(879,216060075294796),(880,222105241501740),(881,224854020571180),(884,15101239382),(885,222657145061452),(886,3187007),(889,8389091381),(890,1040435979809554582),(892,2761029),(893,3318085),(895,3187015),(897,14646994047940528488452),(898,3318087),(900,14757823148216879308818),(901,224307217989731),(902,217709342736460),(903,216060880781411),(904,1480759518735630159382039777918980),(905,33854018585804027250196524),(906,138550679355445),(907,8389353532),(908,3318097),(910,117659958190103),(911,3318111),(914,125905424130100),(915,59380406329385),(916,139103657705574),(918,4362559541),(919,2213848004917117108228),(920,2213848004917117394950),(922,314474553079813667132507897902),(926,508963389520404559),(928,53331683188761),(931,9335178533160573698252),(932,1148555906574876724),(935,684626314707345432),(936,486445391383535689),(938,1148550411634614491),(963,1031430429486719028),(975,3173168776439746789401),(976,16979255380),(977,17593863954439),(978,77078282337941882249027756),(979,572025875844210733),(981,9408979015305484943553),(982,2576088874563385199977861585756204),(983,9408924972660920205351),(984,508967237811183693),(986,314474553079719074496963362862),(987,30226466282644251840389124),(988,35738289086489),(990,138551351550127),(992,896320791733747847),(993,4612194985113899466798),(994,900812294114770969),(1050,463922444504809545),(1051,1148540514956067020),(1052,104465886789684),(1053,69827377741886),(1054,8255086660),(1055,68726725189700),(1056,69825297276990),(1057,4026982453),(1058,463922444504735766),(1059,21103522817663573781386730943262277636),(1060,1071984270166614182),(1061,47832447057945),(1062,572024230469492798),(1064,140203706269907),(1065,572017629976780822),(1068,140204713017564),(1069,8523849788),(1070,5704785973),(1071,563012082606768181),(1072,140204712886460),(1073,1148557009375502556),(1074,572013783632502857),(1075,270245116848054277),(1076,3542202753600629358668),(1077,106113677393944),(1078,77078356133923174768345140),(1079,139103254085719),(1080,869295344739074100),(1081,5645136078301590331401),(1082,123705326469192),(1083,84119082680392),(1084,1148555360108077246),(1085,7047507509406495703176),(1086,55531042054180),(1087,1040457422434017446),(1088,69827377872990),(1089,3691421732),(1091,100617260548159),(1092,69827377872958),(1093,140204713017532),(1094,6328005190341552690588798599800251839134675065161369608568836),(1095,3172948079714691497988),(1096,106115355779241),(1097,30240126607365),(1098,105015239254048),(1099,7379386762146062336052),(1100,1139543212245614780),(1101,72544257071514820376068260),(1102,3320765255823988736044),(1104,968374537145360519),(1105,117110606028852),(1106,1139548159443738676),(1107,55530236583941),(1108,4612194960923569856553),(1111,571992890495336480),(1113,140200551833772),(1114,8892375584755768656008),(1115,56631627382820),(1116,1139543212379906212),(1117,69825498669118),(1118,9335137999664684245200),(1119,116010759012502),(1120,1139534415481462938),(1122,572019281996005438),(1124,1148557009174143191),(1126,100615582834820),(1127,77077913403054908956344445),(1128,8523849781),(1129,55529364168745),(1130,572017630178107414),(1131,571992890495352870),(1133,463924642991120452),(1134,2555863417153749640113457493278761),(1135,572010483352567863),(1136,572008834085085222),(1137,140204713033950),(1138,900803498021822473),(1139,37782916710999636557479940),(1140,2140029502323630850052),(1141,76171182117838041390874820),(1142,139100905914420),(1143,8389607489),(1144,32989040255012),(1145,37783101318056913930887174),(1147,103366039478324),(1148,9335097462319832735908),(1149,34088551882790),(1150,454910296507981865),(1151,40133852315653),(1152,563012082606972996),(1153,9408857406568660320428),(1154,454892702644117542),(1155,1148518522240204950),(1156,8523849836),(1157,571992890495377446),(1158,846766900167876660),(1159,8412616123095850721344),(1160,8855464076159572877366),(1161,9408303396187145691161),(1162,9335137994714465665188),(1163,1085498367650955437),(1164,77078319244940828349309135),(1165,140204578291884),(1166,4685909891719534927897),(1167,563017031214399533),(1168,1148557009375502524),(1169,4686036006802416959543),(1171,55531042127945),(1172,696339),(1173,15905824890),(1175,5704687652),(1176,453124442385416930754709610566),(1177,76171219038349435975631020),(1178,8389304380),(1179,16845873277),(1180,8855464086055177527368),(1181,3579060193706555678737),(1182,328801260268757017),(1183,563012082606710825),(1184,8389140533),(1185,38085258954455229361668140),(1186,10133700633),(1187,8412616117598292582454),(1188,68727664648261),(1189,103366375276596),(1191,4685909895568832258101),(1192,477901680581208801499799199793),(1193,508960089106333704),(1194,4169401049959085973529),(1195,1026930671908069381),(1196,8254881845),(1197,495452588020785190),(1198,8389492821),(1199,59930162405413),(1200,4686036006805437079607),(1201,8389287996),(1202,68725181546556),(1203,454910296977907782),(1204,97868145918004),(1205,139100100599860),(1206,900799097895395409),(1207,69826370822199),(1208,563012081533165641),(1209,69825297104947),(1211,14966071328),(1212,328793011515498503),(1214,140204713033918),(1216,30240126844950),(1217,3542202751401538994252),(1218,8560320698775009263749),(1219,391851654649405462),(1220,68727060865107),(1221,3726571094801937383449),(1222,8389099573),(1223,109953914503193),(1225,1126024165952250003),(1226,69827377619015),(1227,563017031214342189),(1228,4649007398023202455628),(1229,131956697178221),(1230,131947905556553),(1231,12684599381),(1232,250093509938992619872183500836),(1233,1085498367650930864),(1234,328789163828887577),(1236,15905841277),(1237,869299192425750580),(1238,954846694020915332),(1241,508946894765105169),(1242,2555860939762476901350322098241609),(1243,139650863194285),(1244,106115691372716),(1246,69827377635407),(1247,21442154643463),(1248,77077322904563871630131252),(1249,9408965501208202059959),(1250,69827377897573),(1251,60480052568102),(1252,1148550409083945012),(1253,56629546967087),(1254,666601471911698484),(1255,1144046262788087982),(1256,38387490413869084560539692),(1257,869298094659117216),(1258,97926681115942210632744964),(1259,572019281391910959),(1260,67627347927110),(1262,589329282504212405109125357576),(1263,571996608583481896766594908208),(1264,572025876515348512),(1265,8855504620655411175476),(1266,508960090314432585),(1267,1139543209829392544),(1268,70126220951275744616964121),(1269,9408965510005704491183),(1270,67625804152854),(1271,1148555909729673388),(1272,869298094457749649),(1273,1148524020133937318),(1274,103363288014900),(1275,131947905491009),(1276,896316941429547060),(1277,463918595878494230),(1278,1044962122310688903),(1280,572025879736934494),(1281,124807187562548),(1282,124805576818740),(1283,1148555356685082799),(1284,8892402626148500578480),(1285,1085494519158849702),(1286,11073413173),(1287,1085473625350602804),(1288,508966136420106257),(1289,46734479269894),(1290,314469716380293918000402497560),(1291,1085473624679514164),(1292,495452589698654246),(1293,562985690569449504),(1294,1031422181135917108),(1295,572024230469304367),(1296,1148557005482770607),(1297,100617059221556),(1298,1837530776884404256),(1299,563005483926495240),(1300,869299194304012321),(1301,12885696545),(1302,572019282331623472),(1303,1148518521837371444),(1304,56631627399206),(1305,139104060145787),(1306,1139540462862303355),(1307,76171182117838041390915780),(1308,1148524020133707828),(1309,1148557005885464628),(1310,1148550412104114353),(1311,572025879736737840),(1312,8855337954475728314409),(1313,116558434312327),(1314,62128917127193),(1315,8855337958878606925848),(1316,139101174472878),(1317,1148524020133584948),(1318,9408979010356273168566),(1319,463926291520200745),(1320,9408979020803647135957),(1321,1135007166018068534),(1322,1148550411030347948),(1323,1135033556780195901),(1324,1135017062092513341),(1325,140204511576127),(1326,1130533264211607716),(1327,562985691240636452),(1328,9298185943824139460677),(1329,3800358072196287201305),(1330,14295441480),(1331,532377689003484988348226076697),(1332,824242854582960260),(1333,562985691106353184),(1334,824251650474549300),(1335,508929300297359377),(1336,34155475169369098644021280),(1337,4685981958108189401125),(1338,1044962122512515238),(1339,70126220870269782511984775),(1340,35737685041177),(1341,68727060529197),(1342,508960089106292761),(1343,4612235519709502054408),(1344,8389533741),(1345,68726725320740),(1346,3136320334185749331972),(1347,508960089106317320),(1348,62128917159968),(1349,9408924968811555643564),(1350,56631425687559),(1351,968389381894357087),(1352,46733808074805),(1353,101553901355192311743774736),(1354,140204712902846),(1355,106115557081140),(1356,106115355779217),(1357,1787959290313760772),(1358,38083524775852071021019158),(1359,1819489987478298665),(1360,1837530776884428881),(1361,4649011904371877355596),(1362,495452590638030889),(1363,3173083187703512612868),(1364,19042611016973841802141704),(1365,508942496047636512),(1366,70126147164364874680680500),(1367,571992890025566240),(1368,37480722248671019093557292),(1369,37783064316475227085643820),(1370,745557),(1371,30238717452307),(1372,3557171245),(1373,34088551653395),(1374,532369227666643998339620061236),(1375,631425893486010170035998826528),(1376,69825498669088),(1377,38386973868998525884678188),(1378,1080994217999442092),(1379,1139516820878950452),(1381,631424986754742951079503708348),(1382,35737148137504),(1383,1139516820879081524),(1384,117107988676660),(1385,463924642386993193),(1386,1148557009979285692),(1387,69822679752751),(1389,508966136889843753),(1390,5172611208272137123511012225843368),(1391,328785314934104086),(1392,40134926139417),(1393,1144032517147312200),(1394,14430150728),(1395,563012082607079492),(1396,68727060865060),(1397,4648867771589467684908),(1398,4648867771589669011500),(1399,55531042119757),(1400,8389099579),(1401,1024059),(1402,9664471134),(1403,69827176046639),(1404,9408979020803646873652),(1405,563017030140936269),(1406,103366375145524),(1407,454917444138770437),(1408,9408978992213727191092),(1409,33853243727977340482420752),(1410,22542136057873),(1411,2576143337577404545406726624821264),(1412,1031430430090666036),(1413,1085494519158907076),(1414,25390246441303524050518020),(1415,1031427680103465012),(1416,22542136057861),(1417,968358592548855860),(1418,309518863433994415639852597292),(1419,77077913330981370791796788),(1420,103910358917182),(1421,4685936903971114770473),(1422,84122639843380),(1423,118209782145156),(1424,2292164853695851285129792976248857),(1425,959364588171894836),(1426,1787969185918369801),(1427,8389009453),(1428,68726255132717),(1429,68726255427661),(1430,8389140539),(1431,37783064221886989923090448),(1432,77077913371529712034717846),(1433,68726255394893),(1434,1148548762098712766),(1435,9408974517205159870566),(1436,59380540940324),(1437,3800421132487614603289),(1440,11953868506667541897220),(1441,9408839333338694475817),(1443,9408924972660920287408),(1444,59380540940356),(1445,100616321007668),(1446,787368252881775604444546121774),(1447,77077913371533560258347208),(1448,8301994147722375274521),(1449,210474894029341685010047090692),(1450,572024230267854903),(1451,1148550411634589886),(1452,1031424930250530868),(1453,1071983720276877513),(1454,9408924972110828986569),(1455,463924641380319239),(1456,140204712902876),(1457,72846340826363998915141768),(1458,1148557008570015937),(1459,77078356133924276428005582),(1460,360328107062009881),(1461,572024229395554336),(1462,6107603012),(1463,563009333827764284),(1464,8191322699277344890918),(1465,100616455241780),(1466,1139540462862303419),(1467,1148557009375387855),(1468,454889953395154949),(1469,35737685041184),(1470,1144014920733589556),(1471,132504104681649),(1472,98531217821736868141146180),(1473,8191322758106854899847),(1475,1148550411030372524),(1476,69825498570825),(1477,563012081197359145),(1478,34088820334614),(1479,67706967008232606685118516),(1480,463926292258414633),(1481,9408924972109419585729),(1482,1139543212245352635),(1483,138548666081304),(1484,9335178533707510562868),(1485,118209782268051),(1486,1824027674583752780),(1487,1783495277937418316),(1488,77078245336349749439611014),(1489,436900845800595473),(1490,7822068058931142991945),(1491,72846562326921515114274992),(1492,137999716352052),(1493,999917328870326343),(1494,2576175538829759720132764454305838),(1495,9408979010356273111092),(1496,486444291670548557),(1497,8389492827),(1498,62128917241935),(1499,463901001410486308),(1500,14295203927),(1502,126452360945775),(1503,1148557009375371469),(1505,436892599463739424),(1506,563005485335814217),(1507,8892402629996791210129),(1508,1783495277937262624),(1509,2089330851418863430236513182613508),(1510,1035927981531652233),(1511,463906499438460975),(1512,360328106927661061),(1513,2089231806845254059076751080964100),(1514,4612194960922965811241),(1515,8485894127209840713753),(1516,247727118711201797),(1517,40135865606151),(1520,77077212210553992518271014),(1521,631422266007399368627960840216),(1522,1076488417469587590),(1523,33853944789819433645621292),(1524,2089231806845254059076751081005060),(1525,21103786568223535939442643953273323524),(1526,6510329921),(1527,1085494519158644788),(1528,100616454529047),(1530,1139548160853319900),(1531,8892375604550803234868),(1532,6778691657),(1533,1148550411634352305),(1536,21104030036376312445122396702735024172),(1537,508960090515644448),(1538,62128916733969),(1539,959367336950964276),(1540,508963389319012425),(1541,1148524019194265652),(1542,68915339515612962590064692),(1543,495452590638030895),(1544,14966595681),(1545,463918595744276548),(1546,1139543209829204020),(1547,10805321822),(1548,3800421132488487018521),(1549,12684615805),(1550,116009483796532),(1551,62128917299273),(1552,1085497268072390820),(1553,572019281391935567),(1554,1842020078028251140),(1555,232759931426677612220204130308),(1556,13429734148748914368556),(1559,1035932929870848134),(1560,68723839180832),(1561,6376087637),(1564,6510215193),(1565,6509764630),(1566,53330676228118),(1567,1148550411030347951),(1568,4685936895723972141081),(1569,1148555360108077278),(1570,1085491219885859020),(1571,77077507372001860953309236),(1572,1148550411231813822),(1573,4362526773),(1574,1040432130579152948),(1575,1031427681043161140),(1576,572013781216280623),(1577,1148557008569901247),(1578,574468863618817452035002777672),(1579,8707908163812835532964),(1581,572025878461554743),(1582,9335137996365948010660),(1583,40133852315665),(1584,9408852905719624155286),(1585,70126220505415531538866201),(1586,35738289143833),(1587,68723839320089),(1588,572025879736934462),(1590,77078356052833090762080308),(1591,9335137994712653439028),(1592,14646962521644095184919),(1593,571992890830938160),(1594,140201759989950),(1595,999917328065019989),(1596,563017031214440493),(1597,571992890495352854),(1598,571992890495377430),(1599,1135039063399170237),(1600,508967236401635369),(1601,33853944663714794848952324),(1602,9408924972659309617328),(1603,1062977070776754213),(1604,255033179546553311831286497284),(1605,1049465172316979241),(1606,53330676531260),(1607,53332018651161),(1608,35738289086496),(1609,53332689936416),(1610,1139536062601035828),(1611,11073986613),(1612,959370086669557812),(1613,12012978229),(1614,864796144500572213),(1615,1148550411634647206),(1616,46732801024005),(1617,4612122903329531928601),(1619,508929300297293832),(1620,1144046262788145329),(1621,139652204838999),(1622,139652339761278),(1623,38386715538020300621275180),(1624,1843272),(1625,104465886683271),(1626,79171347292193),(1627,83569393803297),(1628,901253294632539205489865859109),(1629,9408924967160811806772),(1630,30239321432071),(1631,68727664451629),(1632,59927410679853),(1633,68723033915437),(1634,131957436235919),(1635,72846562344937562689806512),(1636,69827377405997),(1637,38388006891177951707627582),(1638,572025877454987272),(1639,1787959290313637892),(1640,46733271146501),(1641,1148557009375518910),(1642,1031386441974095889),(1643,4899151889),(1644,4686022496006085025847),(1645,38385424153325907137044505),(1646,70126147164364328548991125),(1647,1130525566690705558),(1648,77077802650529023699435670),(1649,572025879736991852),(1651,999917328870719511),(1652,8892402627797298299056),(1653,1677860872),(1654,6235720156976914792583),(1656,8449599694789079015572),(1657,314466089750377500406322790441),(1658,16911884341),(1659,1148557009375207613),(1660,8523849793),(1661,1148557009173881015),(1662,626473226597592421681140826272),(1663,436884902009765913),(1664,954875284611965093),(1665,9335137996365679403184),(1666,140202632265851),(1667,55528894382085),(1668,463893304023654407),(1669,463901001746030614),(1670,9335115473968623616188),(1671,70126220505428727356121113),(1672,47833453633555),(1673,463918595274121235),(1674,33539064520742),(1675,56628540219439),(1676,4685936913316292403225),(1677,495452590436966473),(1678,463909248687333417),(1679,47832447000584),(1680,9408924951215208538164),(1682,139103322218702),(1683,811093),(1684,140203706245335),(1685,139103320932406),(1686,4649011904371877331020),(1687,508962288800735305),(1688,47832447107091),(1689,563017029335531597),(1690,88255274414892394825711620),(1691,423386197419933721),(1692,572025328839942191),(1693,139103321989174),(1695,131956697178148),(1696,62127776063527),(1697,17046675516),(1698,307043285955912527111399260236),(1699,84023517582450822507331602),(1700,139652338819104),(1701,69822218027972258880102425),(1702,490921499461754888),(1703,62127776047141),(1704,38386900045993434027507756),(1705,4027015221),(1707,72543998749481113613574161),(1708,1080990362929848399),(1709,216195324518277127),(1711,77078356138432274840223933),(1712,17531416839961858464342022),(1713,508967237542551600),(1714,1819489987276906528),(1715,436896997912944708),(1716,9408979018604691038398),(1717,61026586763311),(1718,495452587550908438),(1719,55528894382121),(1720,4169324478868675223593),(1721,1416249785051858071799064795492179242675150872),(1722,18438148129687273660932100),(1724,7584096273),(1725,9664471120),(1726,8560329705974398238855),(1730,27203967239142594794635270),(1731,391847256133115929),(1735,1071984270166999175),(1736,391853303446970393),(1738,2069028632356399463574783756935207),(1740,968374537145335961),(1741,463904850171043881),(1742,463901001410486280),(1747,3763527634444456624153),(1748,4827785482278566801817606686490711),(1749,3210048751038498021398),(1752,51682885427219),(1755,896271856888840265),(1757,391851654649405465),(1761,55531914371117),(1762,31131795439656287464644612),(1764,436884902143983641),(1765,30225285519868054475153412),(1767,968378385771577497),(1768,463904850170945558),(1769,328789163828871193),(1770,1035941177416278183),(1772,4612194981816908029993),(1773,69827377856572),(1774,4686036006804967137335),(1775,162179173105668),(1777,9335137994716076343349),(1779,34156176249234388490338350),(1780,17531453733450004876681220),(1782,172880058922299996417120099891054009958404),(1783,34088820334630),(1784,572024229798355023),(1785,454910296508039221),(1789,53331481927712),(1790,69826370871355),(1791,4686036006805369921598),(1792,40134926082070),(1793,360328106927792153),(1794,283753167957860360),(1796,508942496182009897),(1797,9371846778645937561682),(1799,139104060407869),(1801,4612194981816908292169),(1802,508942496182009901),(1803,563012080190865453),(1804,62129789599789),(1807,30829748429675369062522886),(1808,68727664943181),(1809,52232104517700),(1811,572019281995808830),(1815,62128917127233),(1819,2398355985748178935849),(1820,5704851461),(1821,508950742452011053),(1822,47831507476487),(1823,62128782958640),(1824,38085775490320789081276492),(1825,37936372719621),(1826,123616465476733266517180420),(1829,572025877991931983),(1831,563017030409134125),(1832,88859811120683203371794438),(1836,68726724984891),(1838,1040457422299799716),(1839,869299194304921649),(1841,4095641094161963606038),(1847,1148555359906357420),(1850,9335137994716411928752),(1854,1148524020133937302),(1856,869295345343234198),(1857,252556090025577527100190015492),(1858,62129655373895),(1859,35737685041193),(1861,69825297080375),(1863,69825297096763),(1864,1148550411634647238),(1867,30240126869509),(1868,68724644683836),(1869,8389492787),(1874,1148557008100139191),(1875,77078356079876674463203382),(1876,272377942098461808596523040772),(1877,3557138473),(1883,1085497268072390852),(1884,9408979020804318355649),(1885,508966136890007593),(1886,1148557007965921332),(1890,1819489987813892140),(1891,216195324652478471),(1892,69827377356839),(1894,237713202851774116047855476780),(1895,68726724984883),(1900,68726725025845),(1902,1819489987679658030),(1904,1139541013222342862),(1906,5608458778882961834008),(1908,562985691710447648),(1913,1148518514588811287),(1914,79171347529808),(1916,77077913403060406514606263),(1918,1148518522239320087),(1920,508942495712141344),(1924,1148557008704381135),(1929,572024230469156911),(1931,8892344075504718569632),(1932,572019282331172911),(1933,2361467000100808409132),(1934,15101239320),(1935,10773348929249242054660),(1937,76775645027646455489609894),(1941,8892375605650314879142),(1946,495452590436704303),(1947,279805279438555332391464910852),(1948,62129655373872),(1949,14905541203348301398060),(1951,1008928926910283980),(1952,77078356061862833830920380),(1953,572019282331312175),(1955,140195182403647),(1956,34156213048131548558516238),(1958,77077839584549018143350918),(1961,1035927981732978822),(1965,4648867771589668995111),(1971,69825632911422),(1972,2400521),(1976,1085491219885859022),(1983,436889300593090577),(1984,9408979025751919280321),(1987,53329065615377),(1991,9408979020804653899959),(1993,69822218338743175975985174),(2000,869295345343234214),(2002,1148557008704118973),(2007,100061396803607),(2014,1139543212782469326),(2019,53330676514864),(2020,9408979020254427988142),(2022,19647295310230786880356356),(2024,2515298598248603998723620597235756),(2027,391835709717291015),(2030,9408884439714383716527),(2032,328789163828887559),(2033,1024053),(2034,4685864843627626668057),(2036,40134322102289),(2039,314470926228392185669124931588),(2040,508967235126427693),(2043,29140413915141),(2046,29319661201414748022816772),(2050,553978492522766369),(2051,1031444175731146949),(2053,1148557009375469789),(2054,47833118335001),(2055,3557064723),(2061,139103053717710),(2062,1148557007093506231),(2063,1148557008704340161),(2066,1736791),(2069,571992889958408224),(2071,824249995636416537),(2077,222105711386670),(2078,222105442885678),(2080,109960826716185),(2084,508967236468842544),(2085,88512363937800),(2087,34155881069802362142638084),(2089,69825095983126),(2090,571987392802971689),(2091,69823804758733514997424190),(2093,14295441504),(2095,1080963973643771957),(2099,100062068400153),(2100,53332152868889),(2102,116011228913830),(2103,12684025909),(2104,125348016988201),(2109,8486403073003550941265),(2110,3800452665382795665449),(2112,139101174472756),(2119,1139543212245672124),(2120,53331213230105),(2122,1035911484024823841),(2136,40136536825881),(2138,69825498636353),(2139,10201341985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137409d81550da1 0x86c3c2850b0b52 0xf5c673809289db 0x13b4297845d084e) (w 0x229431784dd0b52 0x1e1428585310942 0x24e273850d0436 0x4ec0aa87c50ed1)) (q (w 0x139c28680931e2e 0x128410d84dd0b52 0x142c2e284dd0f1a 0x25e455d83148127) (w 0x542ce8b0c8437 0x19aa00ac5470a8a 0x8ca18ac669158a 0x2c7c48342338652))) (q (q (w 0x2c044a588f702e2 0x21ec15f43d78506 0x37f41928d5088bb 0x17346348a011c42) (w 0x1072250c63d18f2 0x10764de85d70a02 0x1e1226ec2f510bd 0x12dc16344e7989e)) (q (w 0x13b641e8b54896f 0x142607480ed0d25 0x260408b80330865 0x3c7c36186cd0a12) (w 0xca43d38f3a8067 0x15d47a685768867 0xce13b80328a13 0x37ec0318a9b1791)))) (q (q (q (w 0x1f32285c11b022a 0x1c2286c0930032 0x2aba295c0fb0006 0xf94110811d15ee) (w 0x53c2238ac10dd6 0x183c43642218c7a 0x76e0ed8784888f 0x14be3c884c30f25)) (q (w 0x2c52298c56f01c1 0x102c44545459a66 0x1a2a2d4d0811d7a 0x4bc17046499752) (w 0xb863928784825f 0x1ac63fd849b0ecd 0x27d403e82e310b6 0xa1c4cf82a48d9b))) (q (q (w 0xdb2368c00f1012 0x1b4411a885b05c6 0x1b3625f86cd0246 0x13cc25c86370549) (w 0x1ac442d845305c6 0x47c36680730086 0x1e3208fc2350246 0x544366c74d0936)) (q (w 0x100208fc11f0da3 0x1fb44e687f3133e 0x1f400784bf01aa 0x2724520879900e6) (w 0x3fc2448a8e8803 0x254c00785210732 0xb8c15147218892 0x56c13a86230cba))))) (q (q (q (q (w 0x83c10881c90562 0x1c84597420f80a6 0xd2c055807300fa 0x94a055cb2700a6) (w 0x2c9c1a58af30936 0x1ce44b68d7a8e73 0x494200820f0156 0x1e442628785023e)) (q (w 0xa1c15340ab8a5e 0x56c092c0d5023f 0x10541f9828e841f 0x148c293864103ea) (w 0xb8c1c7865d0cbe 0x3a0fac9f500fa 0x72c0c681f5041e 0x6363c28053039a))) (q (q (w 0x13cc25c81231839 0xe3c02181030a46 0x7340ad818d00e6 0x1e4405580530f0a) (w 0xb8c15240ab8a5e 0x35414387d910b6 0x48e047800f1a42 0x1f40c6c49b0ea5)) (q (w 0x48c39087d480fb 0x1f602987c900fa 0x27d4047815113e1 0x41441c89b90616) (w 0x6343e4407d80fa 0x40c039804116e6 0x1e4405584c500fa 0xc2c0be407d8a5e)))) (q (q (q (w 0x2ae2628790811f 0x307c5fc84390d81 0x7dc24784750f1a 0x13cc290895d07e6) (w 0x14bc0558561126a 0x40c4fc8c768247 0xcbc11c8f4882fb 0x1b84210841f0952)) (q (w 0x196429087330de2 0x10e434980070d3e 0xde431084771712 0x124c2478bf91426) (w 0xbc49a830305de 0x5f43e4852f0696 0x1fd20bec791163a 0x12e41cc83bd15a6))) (q (q (w 0x3e41658b52831b 0x6341bc80070d72 0x124c088802f0206 0x123c23b862508e2) (w 0x19743c8800f03ee 0x5f44ae848f0c42 0x48c3c780d501b2 0x1e055878501b6)) (q (w 0x4ec0a88ba50a4d 0x5f625f878e8247 0x197c1b785991135 0x60c15582e312ca) (w 0x6365fc89c90f2a 0x216c18d89ab0d61 0xaac13a82e30566 0x2fe43ca8183143a)))))) (q (q (q (q (q (w 0x40c3c6800f031a 0x5f409380e701fe 0x6364b6856c81ff 0x233c0bf820315b9) (w 0x7d618582650556 0x1e5207fc6d101fd 0xa3e3c6820f97f2 0x1e2408288390ade)) (q (w 0x2ac003817d01fe 0x1e297879100fa 0x1f6840812115f9 0x1d5a055cbf90f19) (w 0x13cc29040ff881a 0x40c09380430972 0x18dc1438183001e 0x63484085b50556))) (q (q (w 0x5145c487668087 0x63407f85271426 0x36406a800f005e 0x4ec29340ff8a5e) (w 0xa3c0c680ff0086 0x1e4429780070f36 0xffc11785928087 0x34341b2807d0726)) (q (w 0x16cc60a8b9504b2 0x14741478043017a 0x1c3cd90810a5e 0x26743c640438916) (w 0xac41b880a280fb 0x182c56d86790862 0x28e31484fd0576 0x64c29b8d8513bd)))) (q (q (q (w 0x173415887970316 0x28c4a88d630cf2 0x13dc314862108ee 0x1e643c4848f09fa) (w 0x1f4290879d0f1a 0x54460a90810f0a 0x14bc003879b0086 0x28e06a861080fb)) (q (w 0x20e205ec1831219 0x40c03e80ff8ade 0x42043c880bd001e 0x1f6003879b0146) (w 0x23dc10080471819 0x26a023c2831296 0x240398349013e 0x2dc0f4400982a2))) (q (q (w 0x27d4047890d0046 0xd8c0238009001e 0x1e4403e8c951532 0x10c0a880a32102) (w 0x1e42011c0070f36 0x1314011404382fa 0x33f2011c7910086 0x3cfc7c084470242)) (q (w 0x183c75e86470b52 0x1e6c84084bf0046 0x14bc28e8791000e 0x8e2798af4800f) (w 0x4ec021c18d0a4d 0x302c023c151098a 0x34840118b8680e7 0xaaa011c07302e2))))) (q (q (q (q (w 0x13cc58b835d0242 0x8c4e4813b0a46 0x14bc003879100e6 0x209c70588088047) (w 0x162c039c85b12c6 0x5dc31f88b505c6 0x1f628e80a501b2 0x159c579830313a1)) (q (w 0x209c410847506e2 0x2fe424784931a4e 0x17645618452811f 0x2bcc18189c70b4e) (w 0x200440181231212 0x2a12047c08f1012 0x2cac6f8802f12ae 0x3c24784930c7a))) (q (q (w 0x225c3fd87f30fea 0xb8c15580d5011e 0x16142c5818b00e6 0x1f413588b503a2) (w 0x2940118791098a 0xbe297851d000e 0x1c943c6820f0f1d 0x147405284c5005e)) (q (w 0xbe29780070f22 0x149c225887d0eb1 0x31bc26287950f1a 0x54409d851d014a) (w 0x1f60ad879b182a 0x89c31882851731 0xd9403e81d10546 0x1e44017879b2102)))) (q (q (q (w 0xbe003826b0a5e 0x1f604384c50d99 0x1e343c7887d0f29 0x14bc03e8790811f) (w 0x33b2017c02f000e 0x420431f800f0206 0x544021407d8146 0xe3c021409b8276)) (q (w 0xa8c0ad808e8087 0xd8c0048b09050a 0x294840804304d2 0x28c06c800f0a3a) (w 0x364007810310e2 0x28c262804700fa 0x6341348d7a8013 0x26c1b6404384d2))) (q (q (w 0x11c1718d42808f 0x1314004879b0086 0x1e440038023005e 0x41451140078a5e) (w 0x8e31882a48013 0x3264017d025000d 0x7a450383648087 0x10a423740478672)) (q (w 0x1f634486190a2e 0x23e3e78aa51031 0x149c21b84cb03e9 0xd94343802f0276) (w 0xa14023817116fe 0x1e6c02189c90046 0x178c04782ab0c1e 0x5c43c287950b96))))))) (q (q (q (q (q (q (w 0x8c142804702fe 0xaac4e080430506 0x23c265807c811f 0x2dfc0238203005e) (w 0x8c00384a31a42 0x10c14282ab1382 0x56c0bf8d3e80fb 0x1ac26587f0811f)) (q (w 0x56c2398ca70ffe 0x2bd43ff406b800e 0xe3c6018a648137 0x1d7204fc4730136) (w 0x8c023406b80d6 0x1e6a011c043050a 0x8c0bf8447011e 0x1a011c07d0556))) (q (q (w 0x1e5203ec79b01a2 0x1f603e8799139a 0x1e7403584fb013d 0x1e1414289d302a2) (w 0x1e6403e8b0f054a 0x1ae01182ab000e 0x1ac017c4c9005d 0x1e4c251840280d7)) (q (w 0xa145bf83630636 0x128c2678c990f3a 0x1ac60a879b0046 0x35243c9406b800e) (w 0x8c035813b0946 0x132c3c74023800e 0x8e003802308e6 0x54c4e982850085)))) (q (q (q (w 0x4092011c2ab0046 0x11cc00340438992 0x11bc013809a80d7 0x268c30d84f318ea) (w 0x34842f58c3f1266 0x42041858a970672 0x2dfc035802f0046 0x11ba03ec023060a)) (q (w 0x23e28b8c7507ba 0x18642e4854d0c91 0x17ac61f8517011e 0x128c54b83391a42) (w 0x8c840830b000e 0xc145bf807d005e 0x35e43a6407d8046 0xdac0a887990f26))) (q (q (w 0x8c03e830b0672 0x21cc653408f805e 0x2ed43e1409b8eba 0x1c3cc809b0cbe) (w 0xbc840879b05c6 0x1e140118a97041a 0x1f41b0823102b6 0x23c18288911532)) (q (w 0x8c185806b0672 0x1e4c18d80c680fb 0x1e6c00384a31356 0x1f401780232102) (w 0x128c6a4402382a2 0x26403e8793000e 0x311a003c02f0046 0xe8449840239816))))) (q (q (q (q (w 0x1e43c2402f8b9a 0x1c035856080f3 0x1ae0eb8784800f 0x2d3c5fd84270c35) (w 0x1f62be8e910bc6 0x1454048862d1885 0x2661ff8612811f 0x15d41cc818b1b55)) (q (w 0x1eba04dc0f10ae6 0x36ec15b809f8732 0x3c404d8b350636 0x22544d140a38bc6) (w 0xb242ed40a58d16 0x2f60828a2e816f 0x1c4a063c2650415 0x25cc5aa8121883e))) (q (q (w 0x34e478941238c46 0x29e4108872e82a7 0x4541ac803106aa 0x11720bec2f30236) (w 0x23dc00d88ed034a 0x6360bb828314da 0x1e4a0ebc13f0ed1 0x32d43c941f5996e)) (q (w 0x4c426484de8403 0x1d2c0a6875c8263 0x5240a787788417 0x4c609881d68293) (w 0x53e2d389491691 0x216c1a68dff1211 0x222c101894a845f 0x80e09688b31476)))) (q (q (q (w 0x1e5c1248c4d0f09 0x62c18d835f06ae 0x4c44a28b731072 0x80e3cd82030f3a) (w 0x1e140c68b1f1899 0xd7a118c4a31a96 0x2dcc41c818b0636 0xf5c0c6879d163e)) (q (w 0x23dc18d80e084b3 0x2aac12482e31b92 0x8c43cb82590f0a 0x80c3c981310506) (w 0x80e3cd84cd0f36 0x2b84118c4c10f19 0x1e1406887910262 0x24a43c742598f36))) (q (q (w 0x15c0308027154e 0x2b8408d81150f1a 0x1e1404e8131055a 0x1e6412c879301a2) (w 0x1e3202bc79b0406 0x2c143a64203804e 0x14e414681e884b3 0x23b44a58c4f02e2)) (q (w 0x41c2448a23189a 0x15c450818d001e 0xa0c3cd80d10f22 0x2be46b4888a80af) (w 0x22f20c6c8b310c2 0x3ef2146c4690b12 0x22cc54a888b0a26 0x2b52152c50716ee)))))) (q (q (q (q (q (w 0x1429643058c8e 0x2a3408b43498f9a 0xdc43868a13164a 0x124c6198c0908ee) (w 0x284a1aecd27091e 0x163c3c24361885e 0xf5e0038768877b 0x8220a4c1490415)) (q (w 0x1c5f14209867e 0xf763238f808417 0x32200c2831f41 0x1764607400d8912) (w 0x84e10983e68807 0x1da1f3c5d50e69 0xe9c20e40778cca 0x97e12f8784874f))) (q (q (w 0x1e12130c2610f09 0x5c43c2417382e6 0x95612a878482e3 0x1e12134c2690f09) (w 0x162c3c2426b84d6 0x10762c08784881b 0x1e12210c58d0f09 0x161c3c244298b0a)) (q (w 0x9b61368784888f 0x1e1212bc2570f09 0x2243c24087810e 0x22e04587848113) (w 0x1e12041c0830f09 0x1d43c2407f80fe 0x1ee03d878480eb 0x1e120bbc1770f09)))) (q (q (q (w 0x69c3c241a5834a 0x6a60d48784834f 0x1e120d7c1af0f09 0x5d43c241ad835a) (w 0x5ee0bd878482eb 0x1e12042c0850f09 0x74c3c241ab8356 0x7460e8878483a7)) (q (w 0x1e120ecc1d90f09 0x6f40db41d583aa 0x61e0de8186836f 0x376a0dec27d1ae5) (w 0x155a229c2ff1a9a 0x9ac0ec445d85c2 0x12260d6857688df 0x126e1de808916c5))) (q (q (w 0x6e2267c1ab001d 0x35ac79a41b9867a 0x89e11381b689bf 0x117228bc2831931) (w 0xbec4b2452f881a 0x2bdc050454d86ee 0x9f410c81228143 0xb42091c2b3056e)) (q (w 0xace29384150e2e 0xb465d989091331 0x10ac23c8e450e85 0x10ae68983a1136a) (w 0xc8c5aa8e4f0245 0x3443cd41238c7a 0x45c00982988ac3 0x6b421481d48adb))))) (q (q (q (q (w 0x742b841d584da 0x15c60418570803b 0x1aa0a4c1490235 0x15de04288b302e6) (w 0x1ac15f81731371 0x2f6c49486928b03 0xbcc433817c8b0b 0x10a22c3c13f02fb)) (q (w 0x18b42b9857b036e 0x1a7a2c4cc430bc6 0x287c44e458b9252 0x98412b81e88b1b) (w 0x69411182c48b1f 0x164e0d689f28447 0x26e41e0804d0de9 0xf405d43c18912))) (q (q (w 0x27bc346403d817e 0x19c39445a78d1e 0x18d482b45b58946 0x39c16282c30636) (w 0x1e6a2e4c1ad1f26 0x183e06885db91a2 0xb12308c17b03a5 0x385231fc1ab0212)) (q (w 0x643b7464985e2 0x371401b8e828ccb 0x35bc453811704f6 0x1ac64c5806d02c6) (w 0x1ae66e98b791619 0xd601a8039022d 0x43a01cc1ad1b31 0x5ec4c2410f82b6)))) (q (q (q (w 0x3820bdc41d0a6e 0xbec33b40e1867a 0x7a414485808cef 0x1ac12f82550312) (w 0x62622381ad03b2 0x387a100c26d0401 0x5dc155426d8432 0x6b42b8458181b2)) (q (w 0x1b36437881c8ae3 0x1b460ed8f5300d5 0xb14161827103b1 0xb140d281e884e3) (w 0x1bc648388b30512 0x2d2a37ac26103b5 0x10a40ec471385c2 0xa2c73e4721835a))) (q (q (w 0x1cbe00b88828e4b 0x106625784190959 0x37ba256c0fd0e49 0x12be1208a9f1d8a) (w 0x1c960d6841d14e9 0x74a39ac27100d5 0xff239cc2bf03f6 0x10142124325864a)) (q (w 0x16cc3ff8d0d125e 0xa0c52580b887fb 0x69420040b9867a 0x27aa200c30b152e) (w 0xc1433388ed07fe 0x14e21ffc6470b72 0x17ac69444259242 0x2ddc1ff88ed07da)))))))) (q (q (q (q (q (q (q (w 0x1cfe1dd87dc8ccf 0x33dc43182e309d2 0x1cfa274c9210cce 0xb8c27483ed177e) (w 0x24843338cf716ee 0x1cfe15c879489d3 0x1d4445b88db0b5d 0x163c67445af8a66)) (q (w 0x178c1a082b90852 0x2efc3ee83ff19a6 0x19bc21480988683 0xd142dc8c9d0572) (w 0x2ddc3f187dd0682 0x2efc2f18d2919a6 0x137c36e409987fe 0xeec49482eb0d32))) (q (q (w 0x9dc4418d0702ce 0x5c419c41678a66 0xd1619e863e8683 0x1040f4817103b5) (w 0x34a41f64041834e 0xd941a082aa89bf 0x343420289148b73 0xeec49782e302b6)) (q (w 0x122c15c88270b66 0x18c424e866a880b 0x127684082ab0546 0x18fe21481a91e55) (w 0x406c2898ee110b1 0x1bc23a2cb6507ba 0x12d675281ff096a 0x19ac20383070191)))) (q (q (q (w 0x191c75e874710b2 0xc1e2f787aa8193 0x256a335c19d1425 0x340c6804747832a) (w 0x18b42c7855318ba 0x16cc44c8bf505ae 0x643e942d7881a 0x1d663128a8c8ea3)) (q (w 0x10b42478a131c02 0x24c00c87c88ed7 0x24c00c87ca8edb 0x34945b047858fba) (w 0x2a422f7c50f0bde 0x22646f182e306de 0x1864645858e8f4f 0x383c6f946138c26))) (q (q (w 0x1e9c07b87d10b32 0x2fe43b540f78f92 0x31723b5c3bb05fa 0xb8403b87a7a11e) (w 0x1d6450947a9881a 0xbf42164759891e 0xf623d5c3bb17f2 0x156a3d7c5b30016)) (q (w 0x10aa3d9c40d05c2 0x2f142f683d509ca 0x10ae29983a10d36 0x178c5a389170f49) (w 0x23600d808c8bdb 0xd922d5c1550b55 0x17c40f48a9704be 0x1a6e346868f0c9e))))) (q (q (q (q (w 0x2972131c15504c5 0x6062e181810722 0x31821c8c0c51055 0xe642e580e710a2) (w 0x6545a18747056e 0x1040e945c38a1e 0x2d1c4d18c448083 0x178c3aa842904d6)) (q (w 0x15ec0258c608f77 0x18b42f188510b12 0x18622bdc50f1886 0x1efe23185898b7a) (w 0x15ee2bd83b907da 0x3c08487c118c1 0x16f430e8c8b0302 0x3431786311516))) (q (q (w 0xfb4231850f1386 0x36095833d1892 0x81c10284db0c25 0x198c19b89b9081a) (w 0x55423689f106d6 0x4ae1358cd70eca 0x18a423c8ff7184d 0x5c44dc4181906a)) (q (w 0x9ac20083651296 0x1dbc5828752866f 0x17040ba855488c7 0x9c40b984ce89b7) (w 0x133e1bb85dc84e3 0x23b42e0c1711295 0x17760828a23145e 0x3f607e80d501a5)))) (q (q (q (w 0x2dca309c88706a9 0x1702084c1ab0212 0x139c18a43118622 0xc563238a3b0622) (w 0x1e322e0c1ef1c75 0x18763c9878b13ee 0x161678f85850d85 0x1092317cc8f0ee1)) (q (w 0x2ebc52686390612 0xffc1f68513090e 0x10963238b770bba 0x632243cb6d0b5d) (w 0x141c21283491476 0x148c17d82b2831b 0x6342d7c79b0567 0x6360a3861d10ba))) (q (q (w 0x121a2eec40d157d 0x1fbc4068dfb06ee 0x17746258425101e 0x16bc23985fd0caa) (w 0x13440a3818d0c3a 0x10965bd8be8831b 0x1e4c3c5818d0f1d 0x11cc2618790831b)) (q (w 0x13343cd4487831a 0x4b418d87b8899b 0x1e022d7c7d70ede 0x75c64845dd8b0e) (w 0x121c2ee812d0636 0x161c3bb45dd831a 0x250424384730bba 0x2d9c208876a8bbb)))))) (q (q (q (q (q (w 0x30240fc461d8fca 0xa743118627132e 0x25c46688717052e 0x7860f0832c83f3) (w 0x10b4196cd271811 0x1fa470981f905fe 0x1f943f387710c3a 0x63424385dd0786)) (q (w 0x11cc26187ee83f3 0x121c3dc8772890f 0x1fe4096831b0fb6 0x7e47f184730fde) (w 0x19ac3b741f9831a 0x232418a84110b96 0x4b2243c78116ce 0x1836243879b0c1a))) (q (q (w 0x166409f84570c09 0x232420885cb0cd2 0x12ca30ec64716ce 0x1f5c273882514c2) (w 0x67424b44b38c3a 0x125e46488610b96 0xb8c24384b30f36 0x1f52243c4c30c1a)) (q (w 0x121c4178315092e 0x1e5c261860d05c6 0xe340fc818d099a 0x1e24273879483f3) (w 0x2f6c1968a12862b 0x1e340fc878a890f 0x402c5b041f98f1e 0x16ec692866e892f)))) (q (q (q (w 0xb6446044b396ee 0x12cc2f583ed03d2 0x4b44648b770956 0x12ce171879b0957) (w 0xfd45bb8d2505ad 0x17740fc818d0f36 0x63417d8935031b 0x125a0c6c78f0b8a)) (q (w 0x8646b041f98a1e 0x6360c6878a8433 0xcf42fb822b1b9d 0x1e6c3c4901d19f6) (w 0x30246c243f5831a 0x11dc23a849316be 0x9dc3cc848f0c4a 0x6341fa878d000e))) (q (q (w 0x3f8c00343f58f2e 0xfd60c683f5092f 0x1e6c752814112ed 0x323c3c945dd8ed2) (w 0x76c12f812e8bef 0x5dc4fa81a50b22 0x3844f984e7020e 0x38614184011472)) (q (w 0x1e343cc835d183d 0xfd43cb87690f26 0xd7667b81b8825f 0x314c1facbf90fa1) (w 0x16460dc83650fae 0x9ac2c88cf70f35 0x1f222c8c18d025e 0x6342c887f906ba))))) (q (q (q (q (w 0x59c3ca4591825e 0x10bc1a5879b09d2 0x183683783650636 0x4ec306907b0a4d) (w 0x205a306d06f06da 0x206440e83fd02ce 0xc6c0a8842f0c1a 0x1644837836506da)) (q (w 0x634097826b000e 0x1bc413881da825f 0x4bc24b818c82a3 0x1e041ae876e825f) (w 0x1e6c274879484e3 0x4be09784d086bb 0x1e6a1fec6650f01 0x19c41998497825a))) (q (q (w 0x1d62306cfe30b23 0x1a409e8113065a 0x382089c7d50ea6 0x44c3b740e187d6) (w 0x18342d580e10fa6 0x24c3cd40e18986 0x42c5f28c608227 0xa1c5218cdd0d12)) (q (w 0x280c15586310c6e 0x3412085c50f0546 0xb8c185865d0672 0x1dec170810b065b) (w 0xab43bf877d1c26 0x130c0708113018a 0x42e0c6812f0a1e 0x121c5b8819b17cd)))) (q (q (q (w 0x24d41818af3091e 0x121e249895d07ee 0x4104243813d0ec1 0x3142d5810b17f2) (w 0x4bc28780e10226 0x9c2070c78d031a 0x4ac3eb410b9fc6 0x4ae67b84aa8227)) (q (w 0x4ac0858fe30225 0x63409784c301c2 0x4bc070812b19ea 0x2340e84113831a) (w 0xd942dc8a43185e 0x32ec18581710b56 0x2360c6826b000e 0x2e1c04681130f19))) (q (q (w 0x634097850f01c2 0x172c348408d8f1e 0x97c12a8d631236 0x2a1a070c363046a) (w 0x1712089c72f1126 0x2aca046c78f011a 0x1e2a097c2771986 0x21743c5418d9896)) (q (w 0x121e638811484e3 0x1e3a306cb771a49 0x2334378427184e2 0xa5c22c83348c3b) (w 0x69447644598de6 0x22cc58f82bf11ee 0x18e61418311120e 0x9c63cd82710f12))))))) (q (q (q (q (q (q (w 0x1e4c331c1310565 0xeda138c2710ccb 0x5c437a43b7975e 0x9c6138878a8cd3) (w 0x232335cc331331 0x323c3b44691898a 0x1e4c13886910de3 0x1bd6262876884e3)) (q (w 0x124a138c2710b89 0x1d662cc855b06de 0x171413884c10119 0x207464787d684e3) (w 0x25941b783308ed7 0x1ee612b81da8663 0x742138c2710f1d 0x1b4215ec2bd03f6))) (q (q (w 0x762027c06b009e 0x3f2434582550456 0x1e42345c64718a6 0xfb23e0c4730d22) (w 0x1f0e5b283eb060a 0x1dec2998b5f02cd 0x1f04378416784ee 0x1e423e0c7890f26)) (q (w 0x1f0423987c58982 0x2240ac47c1811a 0x1084262835b0d16 0x16644ae879a86b7) (w 0x56c249836f0ab6 0x1f04210835b125e 0x326a1adc08d04e2 0x3f245658a2105c6)))) (q (q (q (w 0x1a2e19e8647203a 0x1a2c7f181b31049 0xd6c34887930ed2 0x23426087c104e2) (w 0x42043e1435b8b8a 0x9a404481da8d17 0x1d3e3a78ee48d23 0x1d3c6028c8f0ea5)) (q (w 0x20743ac895c8e9f 0xb8434586910e9e 0x1c04687990842 0x13c2345c27106b6) (w 0x16a62d48ebd07d6 0x1dac647891112b9 0x1e4c138835b07ae 0x9c41ad868b0b52))) (q (q (w 0xc544c4848e8b53 0xab420086390f36 0x9c41ad87990b52 0x139a18ac08d0982) (w 0xc542e2435b8802 0x129c08a43158f1e 0x50454444a7852e 0x76c1ed855a8b53)) (q (w 0x144c5c381750b6e 0x9ac642866107da 0x28340ed4175877a 0x59c3be43db8116) (w 0x9ac1de817507b6 0x9c418a808d0f12 0x1ec0dd41678b8a 0xef410481db03a6))))) (q (q (q (q (w 0x17dc3c4417584d6 0x5420b3c1670377 0x42c04584ad020a 0x1714156826b077a) (w 0x9c40b38315011a 0xdac171813b094e 0x9ac0b3833d0372 0xf246588271062a)) (q (w 0x5d2045c78f011a 0x20413583650682 0xc32085c3c90bfa 0x17ac499861b1412) (w 0x420400389c9152e 0x9ac08581518616 0x9c418a808b077a 0x2db44cc408b811a))) (q (q (w 0x1e5460183771c46 0x1e22046ca890f1a 0x15c439a410b831a 0x14dc24c81ad020a) (w 0x36dc2cb4167883a 0xb1445f86350fc6 0x11240828d9902ce 0x1f6c3f387e10ee2)) (q (w 0x22c08581ad10ba 0x6360d6902e82eb 0x18dc25b41b98116 0x14dc26d88b31206) (w 0x6b420e8a751fba 0x9c649387948413 0x42c0ba81b90f15 0x312c3b7410b8b8a)))) (q (q (q (w 0x16ba0bac10b0986 0x107462581110522 0x1f4426e85ae8373 0x417c0dc81111896) (w 0x1e2c085808b02ea 0x14b462583c282eb 0xa443cd417582ea 0x5d40458209083a)) (q (w 0x130c267877a8373 0x6e481784c30ee6 0x42c0ba808b035a 0x13439a410b8f16) (w 0x107453a850913fa 0x6e604581ad0a6e 0x1fbc0dc84cf1019 0x11cc0ba810b0786))) (q (q (w 0x14c04481488217 0x52624386dc8113 0x62c47d8321069a 0x7cc0ad808900d6) (w 0x1cb43c488431106 0x22626286f5088e 0x1da44a28143058d 0x6b4244863503ea)) (q (w 0x13141da84470112 0x1714045810b0f16 0x11cc3e2810a8113 0x80405240898112) (w 0x2ddc69483ed1346 0x10a42f1879b0c8e 0x3e3c6af888a814b 0x2504052410b8bc6)))))) (q (q (q (q (q (w 0x137a052c08b0112 0x178c3f48b770132 0x296052878a8133 0x1f32085c4290215) (w 0x11cc3cd810b1896 0x29404489410116 0x3dc2052c0a50786 0x310c31685ed0122)) (q (w 0x1714085c7550a1e 0x22c0448429014a 0x3e940ff80468113 0x164c31882890f36) (w 0x11e044808b0f12 0x29620e899b12b9 0x240c12f817303a5 0x3c05288490be2))) (q (q (w 0xd145cd906d0c6a 0x1e2419e81ad0b26 0x11e02380890116 0x3cda052c47704e1) (w 0x2940a1c1130892 0x29618d88fb085e 0x407c182851309e1 0x300a0b9cfa507ba)) (q (w 0x172c2798d631452 0x5cc052897d152a 0x224045855d1f4a 0x1e343cc80470f36) (w 0x13cc4cf80e0814b 0x1124293813b183e 0x10bc494814281c3 0xc6c070417591f6)))) (q (q (q (w 0x224045855d02ea 0x1e3405280470f32 0x18d424440a58f26 0x1bc402340e18b26) (w 0x11e3c980a5098a 0x41b431a81ff1205 0xcf40d685930686 0x11e02385c4814b)) (q (w 0xb14070804d0a11 0x164c31a81ad067a 0x34a404783ec809b 0x13cc621408f8bc6) (w 0x1e6c32c85210c76 0x185475c84370b32 0x178c2148793168e 0x224045804704d6))) (q (q (w 0x164c31889c2808f 0x251c2cc855081c3 0xf7475384c10cde 0xd2c7848fa51a4a) (w 0x171407087150a1e 0x3860458089008e 0x10ec367830f053d 0x11dc6978a850d2e)) (q (w 0x298441284911a0e 0x124a0bac7f904ee 0x5d429d8585002e 0x220c41787f917b6) (w 0x3840498fe30f02 0x13042ae87bb0a1e 0x22402385c50986 0x18e43cd40478116))))) (q (q (q (q (w 0xe2044c0470f12 0x31fc15540398506 0x15542ab8cdd080e 0x38629b841d05c2) (w 0x198c3ed80e50fc5 0x6e61c687e082eb 0x6e40ba838d0fcd 0x11c04587890016)) (q (w 0xdbc41f41758112 0x6e62aa85570b32 0x148a0ffc53705c2 0x149c21e844505a2) (w 0x1dbc0a681ff1222 0x8063ea87c70f9e 0x42415f8577001d 0x80414181ad1736))) (q (q (w 0x2240ba8447098a 0x22625180470116 0x5d65bb83ff09bd 0x33740f48285054d) (w 0x14dc5f782e10c7e 0x1f241fa82018852 0x11c04484c50072 0x7fc1fa40398116)) (q (w 0x1ce44a542098f92 0x2e6c084800f02ee 0x319a138c283035a 0x13cc34682898636) (w 0x5345ae862d0a46 0x1f1c3e7876f0412 0x5d43cd803904e2 0x22c04485e30852)))) (q (q (q (w 0x20dc6364039808e 0xb840488cdd11f2 0x208a044c537083a 0xa8a048c7f31c5e) (w 0x82647681e9050a 0x37ec2468bc3075d 0x9c63fb8377028e 0x9340b58f6900dd)) (q (w 0x3a141cf841b0b3e 0x104c21d801312ce 0x34bc1d7406f86ee 0xddc43e806f124e) (w 0x1f8440d87f1102e 0x9c40a3808c80df 0x128c2ae86710122 0x11c15684c50112))) (q (q (w 0x388c1d7408d8116 0x112449385211a5e 0x1f9c3ed87e3121e 0x224251855d011a) (w 0x22c02382ad098a 0x13143cd808900de 0x11c045855d0222 0x1be01c82ad0946)) (q (w 0x3a044ce2f0f19 0x29c2042c07b010a 0x2365448bed1926 0x1e4c03786f10071) (w 0x7fe20e81fe80df 0x2fe42cd8a590cbd 0xeba048c6550122 0x1a9449383770906))))))))) (q (q (q (q (q (q (q (q (w 0x128c04887f71046 0x1a7411e8f388123 0x370c0b586c30db6 0x14fc00b8bb30cbe) (w 0x2cac57489010b36 0x115a11ecb2d0ef6 0x8f40a68741087a 0x7fc04884c50f32)) (q (w 0x246023808b0aba 0x8f607281ff0fc5 0x8f43ed84c50c5d 0x11c04580910fce) (w 0xe63c9806f0072 0x178c037c1750f35 0x7fe0ff828e8123 0x95c6e4891b14b5))) (q (q (w 0x166430b823504c2 0x13cc20a89991766 0x1d0429186b3086e 0x10a42f18671029a) (w 0x8f437a81fe847b 0x11c3c580910946 0x76201cc08b0072 0x76621482570352)) (q (w 0xe62e280390f25 0x14dc005809b0f9d 0x8f6141859283ff 0x8f43c48c8f07ad) (w 0xe604580470072 0x337420389e30555 0x107417085550aae 0x268c047423d8a6e)))) (q (q (q (w 0x93613585e30852 0x1e6a01cc0390f25 0x9c604580390bde 0x9c4147c38d0f15) (w 0xa46072879484e3 0x9c623982710f21 0x1dfc3bd80e50ee5 0xdb409d879b2082)) (q (w 0x8f419c825f0616 0x143c26085ef0d36 0x1c2e287bb0b56 0x22c023803904e2) (w 0x101c63f40398f1e 0x22e0cb8fe0808f 0x39c1cc8cdf0d19 0x366c6858b430636))) (q (q (w 0xa64643849281cb 0x8ac6e785dc847b 0x1e241998cfb1f92 0x195442e86710f16) (w 0x9c669385668457 0x366c18d897d0b96 0x1e441158797032a 0x1e4c024803908e6)) (q (w 0xd5a14fc4c30457 0x1e6c096831b03ae 0x8ac3c580390492 0x116445442c7853e) (w 0x1e2c33882f517aa 0x8aa163c039058e 0x33543a542d18b22 0x239408b877b0ee6))))) (q (q (q (q (w 0x55454c8464861b 0xc3c260830c861f 0x1a3c0738b1f198a 0x270c19e864f0166) (w 0x376411583eb0a1e 0xe414f82c705a2 0x8ac28780e50f12 0x17143cb87990072)) (q (w 0x172c6b187928167 0x924704831b0d1e 0x1e2c3c6803905e6 0x8ae26287891d4a) (w 0x21743c58fa50609 0x8ac28a851307da 0x8ae7f1879b0166 0x1a1447d429f9896))) (q (q (w 0xbac224845f1ae2 0x1e2c0b98794858f 0xe405981738572 0x170457642d1853e) (w 0xb46168879a85e7 0x2bac44782391d8d 0x1bcc22f88fb1302 0x19c4168837d1252)) (q (w 0xa7c13b81110946 0x8ae01c822b1d2e 0x2cc42e81730f35 0x15fc26841738072) (w 0x16643ca8293047a 0x26344ae893f125e 0x8ac01c80b302e6 0x24f421d8d8482e7)))) (q (q (q (w 0x5cc3cc422b96d2 0x5cc2f780b282e7 0x11cc3c88fe30f36 0x1e4c26280888167) (w 0x22605980070f16 0x148a0b9cf3908a1 0x2a24293843d0cd6 0x2240fa84a30ce2)) (q (w 0x8f6003878a8113 0x1da2044c0890166 0x149c222843d09d6 0x2263c98089216e) (w 0xce42d3429f8986 0xc165018cdc85a3 0x1e2c3b4838d00ad 0x1e2414f80b30046))) (q (q (w 0x1e34148879a861b 0xc342f787890016 0x22426080b30112 0x6545b8848e8523) (w 0xa443cb850f061b 0x1942187c0390112 0x42c43f44315850a 0xc3c3b485ef051e)) (q (w 0xa3e01c829f0112 0xa3c3fc838d0fb5 0xa3e044830f0bde 0x11d40738bab0455) (w 0x32f408b892908e2 0x8ae287806d091e 0x24e41b785370ab1 0x1fe44ae84930b32)))))) (q (q (q (q (q (w 0x1da414782d10456 0xe4148829f0a1e 0x2cc044830f0bde 0x263a059c0890982) (w 0xa7c05987690276 0x1e6404484c10072 0x2baa044c78f0b8a 0x2ce15b82b504fa)) (q (w 0x72a115c2f914f5 0x38fc282428f878a 0xa7e0308d1e8523 0xeb41a6806d1551) (w 0x36c46888e3f0522 0x9240ca819308be 0x3b1438f8705063a 0xb6c34f41938456))) (q (q (w 0x3b140c98d310396 0x146c124829f0456 0x64e078822b053e 0x2182115cb3308a1) (w 0x2a541ac82e31e82 0xc6c3c9879b028e 0x1da428380bc8523 0x13a43cd40bd8f36)) (q (w 0x1e4405e82d1813a 0x2f601c808908e6 0x2f440e86670549 0x19c42398791157a) (w 0x1cfa05ec0890bfa 0x1e6c044803909d2 0xa443c882a5817a 0xf34641429188e6)))) (q (q (q (w 0x72c5b68bb30026 0x105410a8999038e 0x30c43598523066a 0x19c459681310a4e) (w 0x128c01c80890bfa 0x4e3c985c50522 0x2fec43c893706d1 0x1f1c003876e85b7)) (q (w 0x32ec6088a0e861f 0x41441c43418112 0xa467f182908687 0x1e241a2c3410f15) (w 0x1e4c009829106db 0xc4494888e8027 0xa4674b8d9d1a16 0x1e5c1cfccd30f35))) (q (q (w 0x22401c8291075f 0xa4625180130636 0xa440a68e870291 0x4c190831d0072) (w 0x2ddc1ff88368523 0xf363cd83c5952a 0xa4618d80890522 0x3b644b2837d01bd)) (q (w 0xf6e17a827708d6 0xf764b284a90cbd 0x28c40af8aff0599 0x6545528b910a66) (w 0xa4417d8fc682bf 0xd743c842918b8a 0xb3628c808908e6 0xf3401c80130522))))) (q (q (q (q (w 0xc6c04484730f22 0x223c036812e86bb 0x72c4948e970062 0x24a41be845f1302) (w 0x4be74b82770de6 0x1b2c39b8c2912b9 0x24d47ad81c702de 0xdf6721849282df)) (q (w 0x19042a0853515d5 0x19744b2865f0c46 0x71c4af895c87d7 0x4bc0b783eb1eb6) (w 0xc0c49a412f86fa 0x17f433884a3025e 0xa4400980390112 0x4e3c985c506ba))) (q (q (w 0x1e44009831b092d 0x1a3431d88ef08e6 0x1714009831b0a1e 0x9941e4800c825f) (w 0xe43eb87e91962 0x1bb4197400d8112 0x17f432d85ad0e66 0x94063416f87de)) (q (w 0x1dc45cb820a804b 0x1b465840c78112 0x8540e584c3018e 0x19c40b782c903c2) (w 0x1a3432683ed0c76 0x1a3c2f1800d1892 0xc6c096850f14aa 0x4bc23980890f22)))) (q (q (q (w 0x1f92063c0390026 0x24144e387d30172 0xb8c16481e1042a 0xe433880c70cba) (w 0x34346863b0b96 0x143c52a868f0bc6 0x2243c8831b025a 0x2e6009812f08e6)) (q (w 0x1a3431d88ef0f35 0xc6c3c8812d0a1e 0x3940bf82a2818f 0x92072c7e50fc6) (w 0x16f4645868302fe 0x3941328364804b 0x18c401c865d05c6 0x1a3434785e30c76))) (q (q (w 0x11cc3c8850f14aa 0x4ec12c40e58112 0x1df41c8836904c6 0x1974261826505c6) (w 0x4b401c8aa50fca 0x178c2e5863b14aa 0x1e44287868d0d1e 0x396072808908e6)) (q (w 0x31c3c8812d0f36 0xc6c00984730172 0x31e2878a548173 0x11cc05c81eb0f22) (w 0x4e044831b0026 0x2e600985e50f25 0x1e2c67b89210e7d 0x22401c80bd0f36))))))) (q (q (q (q (q (q (w 0x4b605c878a817b 0x1e4c7f183410f11 0x4b605c80bd025a 0xf14097cd9b0f2d) (w 0x4c044879b19a6 0x39c670416f8072 0x347415b85cb0732 0x5ba0f0c1950e8e)) (q (w 0x4b4009835305f6 0x78459b868e82df 0x366c1d7420b952a 0x2241e680890072) (w 0x1bcc494845e84b3 0x945fb429191f6 0x193404e83ed070e 0x1a343be85e90c5a))) (q (q (w 0x2e1c19680070d1e 0x2d5c04480390fca 0x7843c9837d0522 0x96401c84730112) (w 0x96009812d02de 0x22320f0ce970521 0x347420b855f0796 0x11cc6ce81950e8e)) (q (w 0x1e5c16d878a8593 0x148c290813b0592 0x2242fe867106fa 0xfbc27980390026) (w 0x1e4c289851507da 0x4b40b78259004a 0xcf43f440258026 0xccc3c5416f8fae)))) (q (q (q (w 0xb2601280b90ce2 0x89e64f829b044d 0x1e6a097c12f0071 0x22409785e311c6) (w 0x238c2e58746825f 0xb441eb879b0fca 0x4bc04880890072 0x3bd2048c4730112)) (q (w 0x16f430c843708ce 0x89c04c8339147a 0xe41568d9b0f2e 0x1a1c1f6806f0112) (w 0x24427985150a26 0x1c26840918112 0x4be48784928133 0x1e5c1138b310132))) (q (q (w 0xe41568089061a 0x10dc2c4409981ce 0x14841f68339147a 0x145428986870f16) (w 0xdf428d809909e6 0x4c044809103c2 0x2e41648039004a 0x9623987910f26)) (q (w 0x96204cc3390f15 0x24623987910122 0x78632e81f70cb1 0x26404488790f2d) (w 0x188c31d82b1032a 0x7ac009809103c2 0x4b401c80b9004a 0x12cc1a940258f26))))) (q (q (q (q (w 0xbec01280130112 0x2662e2801306a6 0x31c34785e30019 0x362878089152a) (w 0x218c26081790ccd 0x2e6095860d0956 0x22405c816f0019 0x2e67f1800d8072)) (q (w 0xdf449486251d51 0x343f2848f15e6 0x178c2e580c703d6 0x11cc3c8850f0d1e) (w 0x9404c80390112 0xda409d8462801b 0x32ec132830b04c6 0xe405c84c3001a))) (q (q (w 0x2643c8850f018e 0x36044802508e6 0xccc063c0990f15 0x82a006c00d0ce2) (w 0x11cc3c8850f01ca 0x1f6a095c0890072 0x15ea096c4c117f2 0x31c19c8bfb067e)) (q (w 0x4ac3cb85e30eaa 0x1e4400682ad0b86 0xe423980250132 0x1e2a006c0130112) (w 0x34cc5f3401381ea 0x1c3bd40259d36 0x31e4bb8a948133 0x3d6044885d0799)))) (q (q (q (w 0x4ae3eb8b191241 0x4ac45985070f35 0x2243c980f50636 0x10e435640f590ba) (w 0xd4435985271526 0x1b8c38c873307ba 0x4ae59686e10d3a 0x14ec11b82410f26)) (q (w 0xe412380890bfa 0xdb207ac0f5001a 0x1e4c07a82a51fc6 0xfb434383b681eb) (w 0x2ddc1e283ff02ea 0x22442e816f8f36 0x5d61a580f50a72 0x2a7c38c81311525))) (q (q (w 0x4ac5968b2b0a9a 0x5e61208237048e 0x17f401c81750f26 0xc3a0bac00d0112) (w 0x3f8c105c09d068a 0xa943c984730072 0x2be207ac0f502ea 0x22442e8bed09e6)) (q (w 0x11cc07a879082eb 0xd3c063879a81eb 0xe40068d9b0636 0x199c49040c78f2e) (w 0x31e04480c70f36 0x14e40b790710071 0x17141a58089018e 0x3d2063c0f50f26)))))) (q (q (q (q (q (w 0xc6c1e68039059a 0x31c3c880f50122 0x31e3c984730112 0xa4410883db15d5) (w 0x5be5938e970de6 0x2cac2a6815f0f2d 0x2c9c12382370256 0xe404485fd001a)) (q (w 0x9f4012412b8ce2 0x2bc2012c6230c52 0x941588aeb15da 0x9659381951a2e) (w 0x57c57f8bcb124d 0x14ec5958533013a 0x1e5c0ca8d17004a 0x17f4338816f0256))) (q (q (w 0x11cc01c800d0112 0x9607a80c70f26 0x942f1885d00dd 0x5d43cd406f8112) (w 0x2f43c9806f0a5a 0x11cc0378790817b 0x24418d839e80df 0x2f4044802500de)) (q (w 0x2c2c1f6406f8f26 0x10dc5d340918c9a 0x13cc289852107da 0xfb42db8cc6817b) (w 0x1a34326891b0122 0x97405e87891fba 0x8d401285e30afa 0x89a048c089001a)))) (q (q (q (w 0x5e43c880910026 0x17f401c800d00de 0x224012857d08e6 0x82c7f1806e8027) (w 0x17f401c81790026 0x1bc239800d0112 0x1a3431d86588027 0x89c1ec80bd0b32)) (q (w 0x178c11a857d04ba 0x5bc3c882ad004a 0x3403780130ce2 0x11cc04485fd0072) (w 0x26604c87e28123 0x3454158821104a5 0x25947bf81bf0c52 0x2f61bb887d124e))) (q (q (w 0x31e3b884c50fb5 0x1dcc5c98583011d 0x26405e80c7000e 0x5e43c88091013a) (w 0x19c4009816f164e 0x3404485fd0072 0x1e4c0378473004a 0x9666786dc8027)) (q (w 0x1e6c00981f90111 0x1d542bd406f899a 0x1ba047c1e30bc6 0x32ec3c54091871a) (w 0x1e4405c850f0f12 0x224009809108e6 0x170c18d80e48173 0x11cc048879100de))))) (q (q (q (q (w 0x2e43cb80390026 0xcf40478b868073 0x1be28785e30d1e 0x15f4037812d0fc5) (w 0x1e4400682350216 0x4c23980890122 0x12fc006c78f0072 0x2f3c2128c3c8027)) (q (w 0xb945ec814d04ee 0x3a01cc843029a 0x1da2037c07500fe 0x1fe53e80138026) (w 0x1e62047cd172075 0x1e2c3c9878d00fe 0x1da203fc00d097a 0x29440064091897e))) (q (q (w 0x12e205cc07f0f36 0xaca025cdd50096 0x1e4c00980b9029a 0x2f625d800c8173) (w 0x50a063c14b1fd1 0x39655d88fb085e 0x8d407ac05303a1 0x4ae53e87988217)) (q (w 0x3425e8a450f19 0x4b63cc80130f26 0x4b20afc1af1af9 0x1e2a096c00d0976) (w 0x294402440b98172 0x2602024c12d001a 0x12c0e8416f9536 0x3c34480750bd2)))) (q (q (q (w 0xa8c0ac80dd0c62 0x5c450b88a30b72 0x2e41358b870616 0x4b425e84bf0902) (w 0x1e2a024c00d0092 0x9343cd804b8cc6 0x34096804914a2 0x2adc2a740498f26)) (q (w 0x12205cc97900eb 0x504570800d0976 0x2c7a024c78d0026 0x12f4024412d82ae) (w 0x12605e8793001a 0x4443c981f5077d 0x12428784f30f16 0x2f45df879a817b))) (q (q (w 0x4c28a851307da 0x32205ec00d0092 0x13bc18387450a72 0x2f43cd8481177e) (w 0x145428983ed001a 0x12d403f40bd8092 0xfb4287800d177e 0x1e6c02485150a26)) (q (w 0x143c332407f817a 0x2f603f878b0092 0x300a03fcfe300fd 0x13cc00987990282) (w 0x305c4e440c98092 0x2f402484f30192 0x124287879300fe 0x1fc848801280ff)))))))) (q (q (q (q (q (q (w 0x1e34024850f0f26 0x300a009c00d097a 0x32fc3604049973a 0x4c3ce407f9212) (w 0x1fac42e8808817b 0x49e08281268193 0xeea0accf670a85 0x5d65fc892f04e6)) (q (w 0x13f431e8bf900fd 0x40ba407f89ee 0x37ec37586c91426 0x148c05e84f709fa) (w 0x18220bac78d0f1e 0x35ac34041799cbe 0xdc454341af8652 0x18240f88caf0162))) (q (q (w 0x2c619383291c32 0xecc1b887051701 0x2e2403f8bf90866 0xc6c33c817880ff) (w 0x124c397869682f3 0x9dc2178d470d6a 0x3a3c6a941bf9252 0x82e3248e1e83f3)) (q (w 0xb3c42680c10285 0xdc191864505ca 0x50e13b8c7b1216 0x25bc19385cd01c9) (w 0x91e0d28a48846f 0xccc1348dcf06c6 0x20cc3c187eb0ece 0x3f8c0a08147028a)))) (q (q (q (w 0x93609d80130fb2 0x96633d90050d01 0x1e546a281671779 0x124c5fc879906e2) (w 0x176c3c58fe313ce 0x13dc27e813b0ed2 0x9340a3851f0f12 0x221a0b3c78d02ea)) (q (w 0x123c07188410516 0x21c09380bf0042 0x279c3bf4021820a 0x28ac1348021172e) (w 0x148421b813b071e 0x59c3c485210892 0x82043c175049a 0x1f6c0a2875704d2))) (q (q (w 0x148421b80870ee6 0x93409d81670f12 0x5d40a08175028e 0x21e0a381748043) (w 0xb8c18d826906c5 0x51442181bf0ece 0x4ec00984a30192 0x11d417e87ac817f)) (q (w 0x123c42183610926 0x1e62064c7db1712 0x10c2071c79b06ce 0x1fc071412786e2) (w 0x147c09d84a30162 0x19e418d84f709fa 0x2fc06481bf0f1a 0x128c0ba8021010e))))) (q (q (q (q (w 0x5d401080bf129e 0x863c781750282 0x11d417583710b19 0xeec2498b890c42) (w 0x1e742248eab091e 0x1e343cc80130042 0x175c1ce89d880ff 0x65c0e440879be2)) (q (w 0x2bdc0e540b180b6 0x3f8c2028832817f 0xb8c48a40c98a3a 0x2fa071c36f02b6) (w 0xbac02d889d031e 0xeec509862106e2 0x13dc755848f0926 0x19ec10e8f1a80b7))) (q (q (w 0xeec310884105d6 0x2e2402d8eab091e 0x8403f80c910ba 0x38c3fc405b8026) (w 0x124c49783bb0fe6 0x1fc02d82b91fc6 0x10bc7e6405b8042 0x1fe82a83231c6e)) (q (w 0x3aac42182c71061 0x124a05fce970192 0x2e24755848f024e 0x4c2518929017e) (w 0x1fda05fc02100b6 0x28541f889150c0a 0x19e45ce815b06de 0x1fcc0df82e309fa)))) (q (q (q (w 0x253c81e88830926 0xae47558c8f1086 0x2fc3fd810120aa 0x4c251805b04ee) (w 0x4143b440218042 0x2fe20e855480b7 0x14dc2be85b30581 0x38e11f86088193)) (q (w 0x1842080c0170709 0x15d41dc800f1952 0x6b424484991736 0xde45e841278a6e) (w 0x49e20e812682cf 0xca410b8d41043d 0xb14123836482eb 0xbb417f86dc831f))) (q (q (w 0x2ec0548bc6837f 0x26e41028207007a 0x11b40aa89f106d6 0x64410981ca807b) (w 0x2ee07683aa8153 0x5560e98bcd03b5 0x6463e588fd0fa1 0x15d40f185f30781)) (q (w 0x14dc20e81ad1e46 0x30940b0830083c7 0x194c78d42059c02 0x622103c4ff1076) (w 0x14dc05f4085810a 0x6b420e8574817f 0x3cc28d41898a6e 0x155412f85c681e7)))))) (q (q (q (q (q (w 0x8e478c421783b6 0x3ac7fe421d9562 0x3172077ca8901de 0x209a10fcbf50c5a) (w 0x3be2123c7fb004e 0x372a126cc490bd2 0x39408982370652 0x50428542638f32)) (q (w 0xa640f9826284cb 0x98e3c9879d04ee 0x6fc0b7ce1f02dd 0x6fe31e82ed0466) (w 0xbcc6b582111ac5 0x994418844901ca 0x5be0b786dc81cb 0x38fc78c859d10d1))) (q (q (w 0x54c0d78ad709ae 0x9ce0f982eb02de 0xa6468381f3037e 0x6fe13b8da717b6) (w 0x98c072881b103e 0x1266fd804881cb 0x4d460f83fb1739 0x35ac0ba41358092)) (q (w 0x4d481e417584ee 0x210c0728768826b 0x98e4bc816e81cb 0xd540f68211063a) (w 0xa2e5ec835911e2 0x2b5c148c42f1c3d 0x534191890b115e 0x25e4780816e854b)))) (q (q (q (w 0xbc417282a51062 0x5be0a68bd90516 0x6bc6a084d70b29 0xb9470f815315ae) (w 0x6d42178649052e 0x207c1918fe51216 0x5be13b816f1036 0x242c0ba842f0415)) (q (w 0x1e0c22483230286 0x3940b7877f0ef2 0x173466b81f081cb 0x9dc6288449046e) (w 0x345c6b141438f32 0x50c3ce416f9ad6 0x190c23e40398072 0x16c444e8d070a66))) (q (q (w 0x93c21d84430c0e 0x1b740ce8cd703e2 0x9dc628869d0dca 0x50e06285cd12de) (w 0x50a0f7c1ef1fe1 0x173442181ef1896 0x39401c881b103e 0xa6409a816c8073)) (q (w 0x1b74363811304ee 0x25bc2248e191086 0x1de43c185cd02de 0xe607280390efe) (w 0x45c1ea803501f5 0x9ec4b98b2509f6 0x3c6c35b8449052e 0x172441540e58dba))))) (q (q (q (q (w 0x44e2da84fb0fae 0x19ea072cd5301c9 0x287a09ac5d309fa 0x50e22480e512b2) (w 0x11240a18d4f0539 0x1b840a080488287 0x18c00b8a868093 0x16401a83d482df)) (q (w 0x17041758048806b 0x82e2ea84490286 0xfdc36186ff1701 0xe2a11bcab102da) (w 0x5bc11b87b10a82 0x13dc27e86230532 0x44c02489d7143e 0x2dc15d84490b82))) (q (q (w 0x222450f8f1a8227 0x82c05b81130c7a 0x44e22481430b82 0xa640ad80f50235) (w 0xe4089879881eb 0x49e09381e28227 0x50e5d184f30dad 0x44e3ce812b0225)) (q (w 0x173470c83b101c9 0x2dc02440e58892 0x17341d88e1901ca 0x1e7409587990892) (w 0x1da43c980390226 0x11245338c028073 0x86010878e8093 0x7a01cd0910071)))) (q (q (w 0x220c07480ed1fee 0x3aac13b85191086 0x3964948aa6803f 0x45c00f803502ce) (w 0xe43c9403580da 0x8e47028f128073 0xe601c87688227 0x224095c0130451)) (w 0x1e4201cc0390f36 0x3f8c01c41678026 0x73 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,16980287575),(3,12953264180),(4,968374536943902772),(5,127008962437172),(6,2089172),(9,2089175),(10,2292162378722356362563332591394822),(12,139103321989303),(14,7932924201697455186054),(15,4685720721841541292055),(16,968390481539768373),(17,9408875411621320851508),(18,17531453733450004876558340),(19,132506520821961),(21,567522276753776686),(22,572019281593229374),(23,55313042283376089710125129),(25,30831297996714905113403396),(26,314462765019915124988178669593),(28,1080987066072375349),(30,8892344059559316684945),(32,70124560519167615516966952),(33,15100747863),(34,9372085506265330876488),(35,1135039063399112893),(36,532377689667644336195435233305),(37,12885925985),(38,631419546256441231028872732712),(39,70126183936238790938525736),(40,563012080190693408),(43,824226905892225049),(45,118209782145048),(46,572010483352526873),(51,1139537709519003701),(53,1044926384022028328),(55,80274080735272),(57,9371972926721148035132),(58,14942191492716252307462),(59,626470506219318860588716105780),(60,84121834545192),(61,110510113611816),(62,77077913371533560258298049),(63,38385793097221177853755396),(64,869295340913229876),(65,84121834528808),(66,571997214338024133840788168744),(67,572013784035090505),(68,17114726612),(69,463910897015136263),(70,4169401059304599380000),(71,14905433118057158860849),(72,14430150680),(73,139103321989175),(76,1026875694917255192),(77,71939646596776401702412313),(78,8412152194057900466201),(79,9408924972660919164967),(80,314473646348316744244521140240),(81,631422266376505425373113540633),(82,9408979015304142577704),(83,8449478081103512387636),(84,572013780679335944),(85,13422600277),(88,463910896545333255),(89,38083524748825525051768854),(91,69826370838587),(92,1823997984950714393),(93,807162900397206027469699883031),(94,1761406),(95,1062976521021718568),(98,8389058613),(99,53331213099025),(100,9335137995816191041589),(101,1753300),(102,463918594066161671),(103,2535541388028047405901083754987552),(104,2072663),(105,864791743836618804),(106,84122639949876),(107,117107988783156),(108,84122639835188),(109,117108257234996),(110,117107988668468),(111,33853944789815585354924076),(112,623994323872435739229776412712),(113,508967236401487889),(114,3173222816334726873092),(119,34155733464294335283650564),(121,119989097609474187471429636),(122,53198860620794425984155673),(123,626470505776502412925672538165),(126,864791744037937204),(127,1031430429822074932),(128,11953940565911115702309),(132,968374534258720808),(133,747687701385641993),(135,851271047671849061),(137,4686022496002326732808),(142,1842040971433844782),(143,90169886793780),(144,33854018585813373099032620),(145,314474553042879642188718202902),(146,90170222338100),(147,628946084029577253731834454056),(149,17114833109),(150,69218936232256553249595444),(151,1026930679088848960),(152,532513),(153,69827377766487),(154,572024230469443663),(161,4361238028921011934351034335502344),(164,17531453764976303055044633),(167,563017030543646797),(168,631422266376370301448219918388),(169,4686031508153813434415),(170,70126183859674299409661992),(171,1031441424602669108),(172,4685959439013628117054),(175,8560329705974397984808),(179,2089046),(184,95118829191208),(185,6815169433920379027678899676250128),(186,4685981945464275509295),(187,90718635196456),(188,477901680581208796550788677695),(189,1040457422299242536),(190,35737684934681),(191,125905692565556),(192,2089320948200522316165638569402393),(193,125905155432500),(194,508963389251969103),(195,1026915284114505769),(196,1071983720276615208),(198,8523219956523306647577),(199,76471679389622293513814056),(200,68916593957216383788294185),(201,2555893129225628389310410262913049),(204,571987392802971655),(206,495452588758982663),(207,4685936913317500477465),(210,100617059360808),(211,96218475716648),(212,127005338427432),(213,100616522227752),(214,127005875298344),(215,572008833413980207),(217,55531847458841),(218,69827377504309),(219,819750800901324841),(220,8560320698771720609877),(221,123157516820505),(222,1416249785051858071799064684793700401908359192),(223,172882219810333073853418267043893149499417),(225,10133643272),(226,3800421132488084480022),(231,572017632325853206),(232,792724804889280552),(233,1044931881714614312),(234,72846303851792363083071528),(235,10201079841),(236,1085494515534463016),(237,1044931881580167208),(240,8389607469),(243,1040449723704950919),(247,62129789444141),(248,279807697290302658488111005712),(250,123155503390753),(252,69825297080373),(253,12819341489),(255,4827787959671241677736691741655065),(256,72846304058984337911480360),(257,132506520821832),(258,123617277133467563814363161),(259,314474552268048816757071593516),(260,1139506374780420148),(263,15301517385),(265,69825900978223),(267,41875550220003123967808216567165026344),(268,33549831559837081724575750),(269,38386088290167302222250009),(270,21104009731681067634232070220930187305),(271,9335137996365947961508),(272,4686035998007196393489),(273,824256050333138984),(275,77077913371533558714646569),(276,16980295893),(277,831933489058313194882934046736),(278,4685972942113311342617),(279,4686036006803490742305),(280,15101255752),(281,572024226576769071),(285,3578961118363446878225),(286,10268180532),(290,508967235394977837),(291,9372031474061093404744),(294,77077913376034960459817143),(296,1148550411634630846),(297,33852284393686771224117264),(298,106114751782952),(299,132503030849576),(300,4685968442362645880865),(301,8892375605649576943782),(302,1085494519158989007),(303,106114751766568),(304,132503030833192),(305,138847336085720376886479772019759794823172),(306,572010483889397785),(307,132503634845841),(308,106114751537192),(309,132504104607784),(310,33551454891329966674599942),(311,139103255052384),(312,60480052437030),(313,778600532898815193555166843375588462545539960122514653188),(320,14646976032994075500562),(321,12282388532),(322,12550823988),(323,12013690932),(324,105011749593113),(326,9335137999664482885833),(327,26391030841349),(328,2068959301668795535373010177687591),(330,84023517546405530666336262),(333,1148550411634647175),(335,391843406902665221),(336,9408924972111030395086),(337,103366039732276),(339,97867541938228),(340,846774597487591476),(341,103365100077108),(350,57733181580107307199561768),(352,8707908163813706997813),(357,33539064520726),(361,14905478154053365456928),(362,9335043348746096681013),(363,626470506108656417142373679144),(366,76472897032376939128995893),(367,14647106630235101274130),(368,125905154768936),(386,574473397053909695616869638196),(388,139100906020916),(392,1139511322648936488),(393,88859811120687052333850660),(394,1017933926738911284),(396,68723839205401),(399,70126220505415531740192793),(402,572025879065534511),(408,8560320664684242575420),(409,106115690905654),(410,4648863265240792809516),(411,1085473625349718056),(412,140200686117036),(413,959370085729984564),(417,968378385771470900),(419,1144019871287713966),(420,139102583701558),(429,1031430429821272104),(431,572019281995743270),(442,38084963779533401053650969),(447,55531041890309),(449,30226134187202777844858884),(454,8389304385),(457,76473450461726246140805320),(459,4058747614811174461495),(467,572025879065714767),(468,1044961021926613044),(472,572019281995890735),(478,132506789158952),(481,117661972824128),(483,21103766332862303684425424588553699372),(488,6612318096553315727870111797805062),(491,12952436760),(492,596759038729724023150413791284),(495,2576138397605417973879515526840364),(498,224306412503116),(499,38388006967750691788636218),(500,4685968447310448222249),(510,8301904111468586385432),(512,869298644212678696),(513,572013784303329327),(516,10134659209),(518,132506789388328),(519,572025878931587117),(524,47834259382294),(526,128108608659496),(528,128108474212392),(529,53332421566486),(532,132506789404712),(533,2555893128923655251886275522117657),(534,30226281788179166657871912),(535,34088551882759),(538,122106193546840333605068832),(547,128108608430120),(553,4686035973815725793288),(554,33853465129440271045066768),(558,8560320698773867495464),(560,68727060865092),(567,8892375584755567099944),(569,712789),(575,15052948535398095282194),(579,1787959292192882713),(580,8560329705973257527336),(586,55529901105197),(588,8560329705974398378119),(589,8892235975917911023656),(590,1139527816666447924),(592,4686036006804967317569),(594,117661972496408),(596,13429734148748914237484),(599,14905261975772955222054),(624,16980385945),(625,70126220933327874010824743),(626,56630687965263),(627,1031427681042202664),(630,4685968437415044980791),(646,1139534415145738326),(651,959370087005102132),(652,55529028624425),(658,436900846203641888),(660,51682885181459),(661,46196027622608640038666204618059489286),(663,8892362092100639424552),(664,8449577165794013380660),(670,4501496501875354517541),(674,20771662165439751099645084773223088172),(676,105785695184723516353790014),(677,1139543211975827509),(688,1015895),(690,495452590437032015),(694,238718269719232517),(695,1031430430359216180),(700,1148544913673674942),(704,846760851511083048),(707,4362510361),(709,222656808927236),(711,132503634845736),(722,1013427027032211520),(724,62128917159961),(725,1148541612990799924),(728,37480722248663321169739820),(730,1139494275454263349),(738,1753173),(740,8523219990610918957096),(752,563017027993190445),(758,9408970013605063614672),(762,27204041026120537021349913),(765,27203708975713965023019052),(775,8523538485),(777,6752310054179102490656),(782,9408663730891948851240),(799,1085494518957334568),(805,572025877320769606),(811,572025876515315760),(817,8389402689),(820,8892375573758436868136),(825,2662693),(827,563012080190693401),(841,213856219611140),(842,6510329881),(843,216055242866692),(844,218254266122244),(847,222652312633348),(848,3318039),(849,38387933104204405648506956),(851,21762140573662811898560516),(852,255041945181172799619350069264),(853,3350793),(854,123315045791168742289932332),(855,3318029),(856,30528070413127668145135641),(857,563003285440143392),(860,16783207357379011348564428296804253702),(861,15101239368),(862,3350807),(864,33853944789827131569438764),(866,3219749),(867,3252517),(869,3350821),(870,123153624596567),(872,70126183859667699789512744),(873,3285287),(876,216057927548972),(877,213861052039244),(878,217707194990636),(879,216060075294796),(880,222105241501740),(881,224854020571180),(884,15101239382),(885,222657145061452),(888,83569393967159),(889,8389091381),(890,14430052376),(892,2761029),(893,3318085),(897,14646994047940528488452),(898,3318087),(900,14757823148216879308818),(901,224307217989731),(902,217709342736460),(903,216060880781411),(904,1480759518735630159382039777918980),(905,1031424929914322984),(907,8389353532),(908,3318097),(910,117659958190103),(911,3318111),(912,8892371075659052679208),(914,1040457421293019176),(915,59380406329385),(916,139103657705574),(918,4362559541),(919,37936842579973),(920,2213848004917117394950),(924,70124671231164953828556840),(926,508963389520404559),(928,53331683188761),(932,1148555906574876724),(936,9335088452919339302966),(938,1148550411634614491),(940,1044961018638082133),(950,1139534414206214216),(962,1139534415010627648),(963,1031430429486719028),(975,3173168776439746789401),(976,16979255380),(977,17593863954439),(978,77078282337941882249027756),(979,9335137996365947699364),(980,626470506108638396146457673768),(981,382848854179356712),(983,76473450493252543580897332),(984,508967237811183693),(985,8892393618947298459688),(986,314474553079719074496963362862),(987,30226466282644251840389124),(988,8892375574859828232232),(989,9408924972110761697320),(990,138551351550127),(991,8892402623948134940845),(1053,69827377741886),(1057,4026982453),(1058,463922444504735766),(1059,21103522817663573781386730943262277636),(1061,47832447057945),(1062,572024230469492798),(1065,572017629976780822),(1069,8523849788),(1074,572013783632502857),(1076,3542202753600629358668),(1077,106113677393944),(1082,123705326469192),(1083,84119082680392),(1084,1148555360108077246),(1087,1040457422434017446),(1088,69827377872990),(1089,3691421732),(1092,69827377872958),(1102,3320765255823988736044),(1105,117110606028852),(1113,140200551833772),(1116,1139543212379906212),(1117,69825498669118),(1122,572019281996005438),(1126,100615582834820),(1128,8523849781),(1129,55529364168745),(1130,572017630178107414),(1131,571992890495352870),(1134,2555863417153749640113457493278761),(1135,572010483352567863),(1136,572008834085085222),(1138,900803498021822473),(1139,37782916710999636557479940),(1140,2140029502323630850052),(1141,76171182117838041390874820),(1142,139100905914420),(1145,37783101318056913930887174),(1147,103366039478324),(1149,34088551882790),(1151,40133852315653),(1155,1148518522240204950),(1156,8523849836),(1161,9408303396187145691161),(1164,77078319244940828349309135),(1166,4685909891719534927897),(1167,563017031214399533),(1169,4686036006802416959543),(1172,696339),(1173,15905824890),(1175,5704687652),(1178,8389304380),(1181,3579060193706555678737),(1182,328801260268757017),(1185,38085258954455229361668140),(1186,10133700633),(1187,8412616117598292582454),(1188,68727664648261),(1189,103366375276596),(1194,4169401049959085973529),(1198,8389492821),(1200,4686036006805437079607),(1204,97868145918004),(1205,139100100599860),(1207,69826370822199),(1211,14966071328),(1216,30240126844950),(1217,3542202751401538994252),(1219,391851654649405462),(1221,3726571094801937383449),(1225,1126024165952250003),(1226,69827377619015),(1231,12684599381),(1232,250093509938992619872183500836),(1234,328789163828887577),(1236,15905841277),(1238,954846694020915332),(1241,508946894765105169),(1243,139650863194285),(1244,106115691372716),(1247,21442154643463),(1250,69827377897573),(1253,56629546967087),(1255,1144046262788087982),(1256,38387490413869084560539692),(1258,97926681115942210632744964),(1262,589329282504212405109125357576),(1264,572025876515348512),(1266,508960090314432585),(1268,70126220951275744616964121),(1270,67625804152854),(1273,1148524020133937318),(1277,463918595878494230),(1278,1044962122310688903),(1280,572025879736934494),(1281,124807187562548),(1282,124805576818740),(1285,1085494519158849702),(1287,1085473625350602804),(1288,508966136420106257),(1289,46734479269894),(1292,495452589698654246),(1293,562985690569449504),(1297,100617059221556),(1298,1837530776884404256),(1299,563005483926495240),(1302,572019282331623472),(1305,139104060145787),(1306,1139540462862303355),(1307,76171182117838041390915780),(1308,1148524020133707828),(1311,572025879736737840),(1314,62128917127193),(1315,8855337958878606925848),(1317,1148524020133584948),(1319,463926291520200745),(1321,1135007166018068534),(1323,1135033556780195901),(1324,1135017062092513341),(1327,562985691240636452),(1328,9298185943824139460677),(1329,3800358072196287201305),(1330,14295441480),(1332,824242854582960260),(1333,562985691106353184),(1335,508929300297359377),(1336,34155475169369098644021280),(1337,4685981958108189401125),(1339,70126220870269782511984775),(1343,4612235519709502054408),(1344,8389533741),(1345,68726725320740),(1347,508960089106317320),(1348,62128917159968),(1350,56631425687559),(1355,106115557081140),(1358,38083524775852071021019158),(1360,1837530776884428881),(1361,4649011904371877355596),(1363,3173083187703512612868),(1366,70126147164364874680680500),(1368,37480722248671019093557292),(1370,745557),(1371,30238717452307),(1372,3557171245),(1373,34088551653395),(1376,69825498669088),(1379,1139516820878950452),(1382,35737148137504),(1383,1139516820879081524),(1384,117107988676660),(1387,69822679752751),(1391,328785314934104086),(1392,40134926139417),(1393,1144032517147312200),(1394,14430150728),(1395,563012082607079492),(1397,4648867771589467684908),(1399,55531042119757),(1401,1024059),(1403,69827176046639),(1405,563017030140936269),(1409,33853243727977340482420752),(1411,2576143337577404545406726624821264),(1413,1085494519158907076),(1416,22542136057861),(1417,968358592548855860),(1421,4685936903971114770473),(1422,84122639843380),(1423,118209782145156),(1424,2292164853695851285129792976248857),(1425,959364588171894836),(1428,68726255132717),(1433,68726255394893),(1436,59380540940324),(1437,3800421132487614603289),(1440,11953868506667541897220),(1444,59380540940356),(1446,787368252881775604444546121774),(1447,77077913371533560258347208),(1448,8301994147722375274521),(1450,572024230267854903),(1451,1148550411634589886),(1452,1031424930250530868),(1453,1071983720276877513),(1460,360328107062009881),(1461,572024229395554336),(1462,6107603012),(1463,563009333827764284),(1464,8191322699277344890918),(1466,1139540462862303419),(1468,454889953395154949),(1470,1144014920733589556),(1472,98531217821736868141146180),(1473,8191322758106854899847),(1476,69825498570825),(1477,563012081197359145),(1478,34088820334614),(1479,67706967008232606685118516),(1482,1139543212245352635),(1485,118209782268051),(1486,1824027674583752780),(1487,1783495277937418316),(1488,77078245336349749439611014),(1494,2576175538829759720132764454305838),(1496,486444291670548557),(1497,8389492827),(1498,62128917241935),(1499,463901001410486308),(1500,14295203927),(1506,563005485335814217),(1513,2089231806845254059076751080964100),(1515,8485894127209840713753),(1516,247727118711201797),(1520,77077212210553992518271014),(1523,33853944789819433645621292),(1525,21103786568223535939442643953273323524),(1526,6510329921),(1527,1085494519158644788),(1528,100616454529047),(1531,8892375604550803234868),(1532,6778691657),(1536,21104030036376312445122396702735024172),(1537,508960090515644448),(1539,959367336950964276),(1545,463918595744276548),(1548,3800421132488487018521),(1549,12684615805),(1552,1085497268072390820),(1553,572019281391935567),(1561,6376087637),(1564,6510215193),(1565,6509764630),(1566,53330676228118),(1568,4685936895723972141081),(1569,1148555360108077278),(1572,1148550411231813822),(1576,572013781216280623),(1578,574468863618817452035002777672),(1579,8707908163812835532964),(1581,572025878461554743),(1582,9335137996365948010660),(1583,40133852315665),(1585,70126220505415531538866201),(1586,35738289143833),(1588,572025879736934462),(1593,571992890830938160),(1597,571992890495352854),(1598,571992890495377430),(1599,1135039063399170237),(1600,508967236401635369),(1604,255033179546553311831286497284),(1606,53330676531260),(1607,53332018651161),(1611,11073986613),(1616,46732801024005),(1617,4612122903329531928601),(1621,139652204838999),(1622,139652339761278),(1623,38386715538020300621275180),(1624,1843272),(1625,104465886683271),(1628,901253294632539205489865859109),(1630,30239321432071),(1632,59927410679853),(1636,69827377405997),(1637,38388006891177951707627582),(1638,572025877454987272),(1643,4899151889),(1644,4686022496006085025847),(1645,38385424153325907137044505),(1646,70126147164364328548991125),(1649,572025879736991852),(1652,8892402627797298299056),(1653,1677860872),(1656,8449599694789079015572),(1657,314466089750377500406322790441),(1660,8523849793),(1663,436884902009765913),(1667,55528894382085),(1668,463893304023654407),(1671,70126220505428727356121113),(1672,47833453633555),(1673,463918595274121235),(1676,4685936913316292403225),(1677,495452590436966473),(1678,463909248687333417),(1679,47832447000584),(1682,139103322218702),(1685,139103320932406),(1686,4649011904371877331020),(1689,563017029335531597),(1690,88255274414892394825711620),(1691,423386197419933721),(1692,572025328839942191),(1693,139103321989174),(1698,307043285955912527111399260236),(1704,38386900045993434027507756),(1705,4027015221),(1707,72543998749481113613574161),(1708,1080990362929848399),(1709,216195324518277127),(1712,17531416839961858464342022),(1714,1819489987276906528),(1715,436896997912944708),(1717,61026586763311),(1718,495452587550908438),(1719,55528894382121),(1721,1416249785051858071799064795492179242675150872),(1722,18438148129687273660932100),(1731,391847256133115929),(1735,1071984270166999175),(1736,391853303446970393),(1738,2069028632356399463574783756935207),(1740,968374537145335961),(1742,463901001410486280),(1747,3763527634444456624153),(1748,4827785482278566801817606686490711),(1757,391851654649405465),(1761,55531914371117),(1764,436884902143983641),(1765,30225285519868054475153412),(1768,463904850170945558),(1769,328789163828871193),(1773,69827377856572),(1774,4686036006804967137335),(1775,162179173105668),(1779,34156176249234388490338350),(1780,17531453733450004876681220),(1782,172880058922299996417120099891054009958404),(1784,572024229798355023),(1789,53331481927712),(1792,40134926082070),(1793,360328106927792153),(1796,508942496182009897),(1803,563012080190865453),(1804,62129789599789),(1807,30829748429675369062522886),(1808,68727664943181),(1811,572019281995808830),(1815,62128917127233),(1820,5704851461),(1822,47831507476487),(1823,62128782958640),(1824,38085775490320789081276492),(1825,37936372719621),(1829,572025877991931983),(1831,563017030409134125),(1832,88859811120683203371794438),(1836,68726724984891),(1838,1040457422299799716),(1841,4095641094161963606038),(1847,1148555359906357420),(1850,9335137994716411928752),(1856,869295345343234198),(1858,62129655373895),(1861,69825297080375),(1864,1148550411634647238),(1868,68724644683836),(1869,8389492787),(1877,3557138473),(1883,1085497268072390852),(1885,508966136890007593),(1890,1819489987813892140),(1892,69827377356839),(1894,237713202851774116047855476780),(1895,68726724984883),(1902,1819489987679658030),(1908,562985691710447648),(1913,1148518514588811287),(1918,1148518522239320087),(1929,572024230469156911),(1932,572019282331172911),(1933,2361467000100808409132),(1934,15101239320),(1948,62129655373872),(1953,572019282331312175),(1955,140195182403647),(1987,53329065615377),(2000,869295345343234214),(2007,100061396803607),(2024,2515298598248603998723620597235756),(2027,391835709717291015),(2033,1024053),(2036,40134322102289),(2039,314470926228392185669124931588),(2043,29140413915141),(2051,1031444175731146949),(2054,47833118335001),(2055,3557064723),(2069,571992889958408224),(2077,222105711386670),(2078,222105442885678),(2084,508967236468842544),(2085,88512363937800),(2087,34155881069802362142638084),(2089,69825095983126),(2090,571987392802971689),(2093,14295441504),(2099,100062068400153),(2100,53332152868889),(2110,3800452665382795665449),(2112,139101174472756),(2120,53331213230105),(2122,1035911484024823841),(2136,40136536825881),(2138,69825498636353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2da20b7c7291055 0xe20f1c39b0876 0x6fc421420b8976 0x24c3f580338066) (w 0xcc41941bf8a3a 0xce28e8bd9037e 0x3d211bcd3b0071 0x12443b2862904d2)) (q (w 0x6b40938a611fd2 0x8dc41587d7100e 0xe41e480330f16 0x124a019c17d0416) (w 0x1e6c3c281bf0e5e 0x251c24940f58072 0x1eaa0dfc019024f 0x16fc1f682378822))) (q (q (w 0x14dc20e82c105ba 0x1e1400c87d3037e 0x3d43c5879b0792 0x82c019813f0072) (w 0x7c3f540338f22 0xe46958e010126 0x3d628687de803f 0x1fa00fc01f0065)) (q (w 0x7a03fcc7d01d2 0x227200fc0332162 0x260c0fc8ab5043a 0x124c1b880350876) (w 0x7c3cd40339d56 0x1bcc012401f9fc6 0x2312012c2771fee 0x54c21d84430d46)))) (q (q (q (w 0x15aa01ac3b11a72 0x1d40f88d610796 0x1734175903d02fa 0x46c02c879f1fd2) (w 0x147401a879f03de 0x29cc14e417d8b9a 0x6fe2e681ef1572 0x5f600f817d0071)) (q (w 0xa720f7c785100d 0x7c20fccd531b96 0x7e405b842d0876 0x7bc249837906ee) (w 0x173466b813f0976 0x1e440df851d006a 0x5f60be801f0072 0x1f6207ac0f51025))) (q (q (w 0x1e720fcc0930032 0x15aa0becfe302fa 0x7ba0cbc3a5032e 0x3aac25d86b10066) (w 0xce62080f50a3a 0x320451684431971 0x3ec80780330492 0x1b8437186a10e6e)) (q (w 0x45c0df8731016e 0x17340cb8c4100da 0xe43ce851d006a 0x59c7f1817d003e) (w 0xce2da879a803f 0xd600f860f0f39 0x7c01a8bb90111 0xd666b8760803f))))) (q (q (q (q (w 0x7a01ccecf052d 0x9200fc7991fc6 0x4844444025a0aa 0x22220becf1b1076) (w 0x33244e8889d1396 0xe841d388650c96 0x24c3c041978de6 0x7c3b4420b87fa)) (q (w 0x8761328792803f 0x50e0a5844b0285 0x1e6a0a5c21d0f11 0x4bc0f7428b8a96) (w 0x52c145801e825f 0x3dc1c98126854b 0x1f5c3e984bb0f96 0xf240a582a50f9a))) (q (q (w 0x2f43c84127803e 0x1f3400987d8854b 0x49e09382a48567 0x7424c863503cd) (w 0x10a4135846f03a6 0x79e3c5801d835a 0x403c0ad81d50e99 0x14c02c8063154e)) (q (w 0xab4063811b022a 0x1e5c0f38793029a 0x31e3c88127003e 0xb5c3c782d50f29) (w 0x6b412d8d250792 0x12ec3cd801f0852 0x1e4409380c70f2e 0x20b4009880e818f)))) (q (q (q (w 0x20cc0098812824f 0xf466b876483ab 0xcc063425b84d6 0x62c1cc8a0a818f) (w 0x56c1b781c9127a 0x1b42d988b91d6e 0x205c28c87ce8573 0x1ac215dc0c72122)) (q (w 0xab484888171d56 0x31c00f82b90576 0x161c09742bb8f2e 0xae42a581910032) (w 0xaec3c883c90976 0x1e6c063801f0f2e 0x62c6d440c78066 0x13cc31686311316))) (q (q (w 0x6465ec8262825f 0x6d43cb81e70f21 0x52e063801f0296 0x1e2403684530049) (w 0x72a012c14b018e 0x79e31e8af71d92 0x6d40bec6f302f9 0xab403681e708a6)) (q (w 0x9400f85fd018e 0x31406340258296 0xf401a40c58f12 0x1e443c5826b003a) (w 0x6d40628025003e 0x114c0be4025818e 0x17f40a5c06d03ce 0xab401280c7003e)))))) (q (q (q (q (q (w 0x9606381b5018a 0x1e4c3cb84fb0b91 0x74a0bec0c5004a 0xd421481ad192e) (w 0x5f43c5826b007a 0xd600f80c7018a 0x31c01a8d910295 0x161c00f85fd004a)) (q (w 0x1fac00987de804b 0xf60348142806b 0x642034c0250549 0x7b4651831d0642) (w 0x53417a8a5f19fe 0x202c009881e818b 0x1346d387888287 0x1e5c3c5879d0852))) (q (q (w 0x128c012801f0792 0x1bcc19a404d80d2 0x328c67f8a6b0422 0x1e4c17a814d018a) (w 0x1360268025018e 0x942062c0250f39 0x178c6c3809b0636 0x33a41308e6e8297)) (q (w 0x6242ba89190c5a 0x1d540a58789035a 0x1e5c21480c50bc6 0x1a432a801f009a) (w 0x4bc43c404d818e 0x1f41998b570f2a 0x1e742f187890f16 0x7c1e48d910f2e)))) (q (q (q (w 0x1a402684a3004a 0x16ec51940258b0e 0x274418d89b90cfa 0xb8c17e82eb031e) (w 0x37ec560879f01ce 0x1e6c3c481411876 0x136012801f04d6 0x1e2a034c40d0f4d)) (q (w 0x1363c9821d009a 0x7bc07b82371a49 0x7c1e480190976 0x31412d87d6818b) (w 0x1343c8801f0516 0xa9446882a50f16 0xd243eb404d8b0e 0x31e3d0879a818b))) (q (q (w 0x275207bc473032e 0x1b2434986fb00b2 0xdc10c40598d86 0x18a468d856913f6) (w 0xe840b682990c4e 0x23fc0f98c88806f 0x344c07888831086 0x8642b4412f8de6)) (q (w 0xa6417f86271a36 0x18c1e98017053a 0x18e37983a10002 0xdc17f8cc10071) (w 0x4bc215806300b2 0x344c23983a10de6 0x3dc23985fd018e 0xde012801f009a))))) (q (q (q (q (w 0xe60ae8ab91ba5 0x1522026c6430a05 0x3c6c38f81cb0ac6 0x335c175903d04a6) (w 0xe94398839d2122 0x310403680a90072 0x964026867c80b3 0xd4438f89a50ac6)) (q (w 0x1cc402c8edd069a 0xe457083a5073a 0x136848806d0152 0x1cc414b86271519) (w 0x390c2c5810080b3 0x94c37d8dd30116 0x16466b82eb207a 0xfc403681170072))) (q (q (w 0x2a4358893d16d2 0x13403680391882 0x7c2fe82a50b0e 0x1152026c037004a) (w 0x17f443284fb19d6 0x30641f8818100da 0x1661d08b6909ca 0x18e3668bb903dd)) (q (w 0x2ecc25482050e6d 0xe423985fd00c6 0x147c3588d2d0b0e 0x60459d8ae10072) (w 0x2da42728c1907e2 0xdc02680590742 0x1baa00fc01f004a 0x37ec5608b9d0a4a)))) (q (q (q (w 0x7e00f8768804b 0xde42181f31105 0xf3a01cc1470049 0x89a026c4411d32) (w 0x15f422d8579049a 0x2d6c3e84059969e 0x18e3e487d30f9a 0x22e3708b9d0d29)) (q (w 0x31e03181890f29 0x354a045c5a90115 0x22e04580f785d6 0x4be2d881730c15) (w 0x18ac33a904903e1 0x23ec09783e308fe 0x1cbc12784931c3e 0x5b409e80030002))) (q (q (w 0x1c6c13b8883090e 0x1b6437386e30e16 0x2092097c6dd0d8e 0x2d320a5c8170032) (w 0x93c21f889d0c86 0x1b9c2d886050c0e 0x1a020b9c6d90dde 0x20620bec32b0a06)) (q (w 0x52c0c4882b0032 0xf8c0be406380c6 0x18c2e5817307c2 0x1b6439586ef025e) (w 0x1c22097c08b0dc6 0x1c7c315850308ea 0x1b3c36a86d30e1e 0x2aec47d842f0342))))))) (q (q (q (q (q (q (w 0x3a2c193896f083e 0xa5a0a5c64504f2 0x52c03185cb016e 0x2de045812f04f2) (w 0x13f430384451561 0x6bc56b81750c86 0x1e52097c5d50466 0x31c4e787890e4a)) (q (w 0x19c42fe812f0f2e 0x21a2063c0b7041a 0x5d43038e3f07e6 0x15b2097c5d515ae) (w 0x5b4001800101f6 0x1c8c39586c50d7a 0x17e420882990a06 0x190c340812f00c6))) (q (q (w 0x31c0a98d390c46 0x17f405b820d0baa 0x35d442140638ce2 0x2de13b8c3b1a0e) (w 0x9cc07689bf1301 0x9dc68388831086 0x189c00a8294818f 0x4683816906fe)) (q (w 0x30434c40038006 0x15400ac115026e 0x182c1278ceb027a 0x140c0ac83f907e2) (w 0x1b8c395889d1bce 0x3dc36e86d90dce 0x3ee3d181148183 0x151a097c53d0531)))) (q (q (q (w 0x4e409786270526 0x114412780970c16 0x9ec097860a812f 0x4dc34c80ad015e) (w 0x25c675813d00aa 0x30cc26a84d90702 0x3041f186430cfe 0x1c6c37e86dd0006)) (q (w 0x1b8435086af0dc6 0x3c6c07b86d90dce 0x643c9400381ee 0x25e2e980028033) (w 0x25a057c0f51015 0x22c00f8063018e 0x1540568014812f 0x341c1278ceb027a))) (q (q (w 0x19f434086231c7e 0x1b6436e86e71e36 0x1ffa001c00301ee 0x25c001401583de) (w 0x7c031808b018e 0x341c3818b9e8007 0x9dc0d783290332 0x25e22780e280ab)) (q (w 0x188c3558d0700e1 0x1c60168f1307ca 0x2a8435586bd0a55 0x3ec03882110c12) (w 0x50461d8ac10236 0x17543d88055012e 0x1244572801480ab 0x2bc20a86050a82))))) (q (q (q (q (w 0x16745d8860480e3 0xa640388868815b 0x190c34080ad00c6 0x34e4311861f0c42) (w 0xc2ea805502a6 0x148a001c01f00c6 0x50407b8943083e 0x1b9c227824e80c7)) (q (w 0x16c436c86050c0e 0x209a038c5a901ee 0x6b440a87fb10fe 0x18c03840ad814a) (w 0x1fec5cd808480c7 0x1c605281ad102a 0x14ec03880b70565 0x18e0ea812700c6))) (q (q (w 0x2bc00981f9103d 0x2f64353408583aa 0x3a40a080a58236 0x210c04b8a9d01da) (w 0x25e15982771ad6 0x18c0ea8127015a 0x1c404b40ad810a 0x75409380ad0a76)) (q (w 0x7c001808500c6 0x1cb40a440038f16 0xd3414888fa80c7 0x18e396884300c6) (w 0x211a001c5870005 0x3dc07d8bd9156e 0x220c13b8141016e 0x4a404a813680e3)))) (q (q (q (w 0x121c05286bf173e 0x6643218abb0282 0x77c11981af0652 0x1f22038c01f00e2) (w 0x12f404ac7db003a 0x1f7c02287cc812f 0x7c3cc8071012e 0x1e3c00187970ce2)) (q (w 0x138c47d40718f36 0x5c1c1409789e6 0x3ec49785271252 0x2960a081b30926) (w 0x2b63c480450f15 0x1f5a05bcc8f0ce2 0x2dc40987e9003a 0x1e643cb8071191e))) (q (q (w 0x1e4a038c003003e 0x152c3f840b78976 0x130424d875c8183 0xed409e849306de) (w 0x34e404b81ae818f 0x121c08a86dd01ce 0x3dc05b8015018e 0x1e5c06083b50852)) (q (w 0x1143e940158f36 0x1f3a04bc82b0fca 0x25426087e1003a 0x1c40578015012e) (w 0xc00f87990ce2 0x32840724003854a 0x46c08a80fb002b 0x1e443c684bd0f1e)))))) (q (q (q (q (q (w 0x1e4a00ec14d00ba 0x2563c680718982 0xc00f801d0f22 0x20440098830803b) (w 0xc8411d86a6812f 0x46c03180fb156e 0xaca031c14d17b2 0x18e0938063031a)) (q (w 0x1e4c00984c10ff5 0x2054263800c8183 0x18c3c980c10fde 0xe00f8003003a) (w 0x1f2a00ec0930ea1 0x52031c7dd008a 0x50461d811b0062 0xe0198002802b))) (q (q (w 0xa018c01f0f19 0x3e843c54033806e 0x1e240d684890c6a 0x1e5c1da844703d6) (w 0xcc00180310b0e 0x5bc03387908007 0xe3cd80030067 0x7408d81411031)) (q (w 0x1fc66d87e50382 0x128c093888302c2 0x9dc7fb807e803b 0x3dc6f68c3a80cf) (w 0x32f428c82771fee 0x62c66d407f9106 0x24c40b40c190fe 0x220c28c80c10fc6)))) (q (q (q (w 0xc4001801d00fe 0x128c152800300ce 0x35bc558401d806e 0x1824553843d04f6) (w 0x2c4411c85d51e32 0x22c54480fb1582 0x18c033cc3b0282 0x7c00984a3002a)) (q (w 0x1fe26087ce802b 0x5403f80190f15 0xc40018587097a 0x377a00ac0bd003a) (w 0x7341898d5b00c2 0x660ae81dd0486 0x1863e880450fc5 0x32414e81f70e4e))) (q (q (w 0x12f400c879900c6 0x161c0ae900f0026 0xc00f87970062 0xcc3cd8015003a) (w 0x2c4407740038f36 0x23a200acc3b0282 0xdc07680e917b2 0x314461d814101ee)) (q (w 0x3c6200cc2a504ee 0xec410980551fa2 0x2a2456081bf0116 0x2b400f80030282) (w 0x7c00180190026 0x660688791054a 0x760028c410549 0x74018ceab00cd))))) (q (q (q (q (w 0xce00280030032 0xde3ed80450f91 0x35bc109827904a5 0x234c35c8dc31f0e) (w 0x34248078b3907ee 0x1840b18a4f0a66 0xcc3cc8037004e 0x64095801d0916)) (q (w 0x4ac571801f0006 0x760028791003e 0x3462080a51011 0xcc25180308067) (w 0x7c0018019003a 0xdc0528062806f 0x6400e8033001a 0xc201bc01f0006))) (q (q (w 0xa92018c0150066 0x11201bc4a3006e 0xf0c0628cad0062 0x740068033006e) (w 0x161c001801f0032 0x1f6c3b687f08007 0x140f7401980e2 0x7613780af08e6)) (q (w 0x21401a40198032 0x1a0430f85648063 0xce1918b5507be 0x7c00185870031) (w 0x6623982a48007 0x1fea001c0030f35 0xa00fc7ef0026 0x3440440039fc6)))) (q (q (q (w 0x1162108c56806f 0x392a02ac00d0f39 0x1da2030c5011846 0x17b462140038006) (w 0x19e310815280c7 0xa8422d851100c5 0x960a2802480c7 0xc25f84c50041)) (q (w 0xe00184c30f26 0xc010cbb90f21 0xe001879080e3 0x11cc3c78fe300e1) (w 0x40ec67940038006 0x1fe0828b7c80e3 0x1ad4120828f0d2d 0x9f406180f91ae6))) (q (q (w 0x176446b82b7074a 0xfa42eb81951636 0x12fc01040858646 0x29600183148117) (w 0x18fc297900703d2 0xc29b8bef04ba 0xc8c09f821a815b 0xec5f58fee815f)) (q (w 0x2aec15b85d30596 0x235463990531b76 0x92414f80f10646 0x2b4408f800e8077) (w 0x228c4fe800e8183 0x11742038c7f042e 0x14dc20e80bf02f6 0x3fa061c00305c2)))))))) (q (q (q (q (q (q (q (w 0x23c1ab40c7825a 0x7d4047c03911be 0x12743b840c98646 0x2b43bc877d0192) (w 0x4c3c182e10976 0x143bb84bd0ee6 0x37ec53840c98006 0x1de401688bb03ea)) (q (w 0x1e0c3b883230efe 0x12ec00287770026 0x7c2016c0050eee 0x25bc70c86e1004a) (w 0x9622485cd0762 0x943be841d02bd 0x1de41558a0315a2 0xb41a5820b2102))) (q (q (w 0x1e0c17080c90efe 0x1ddc25e87730026 0xc045879b000a 0x4245688712804b) (w 0x1ddc012876f005b 0xc3cd80050116 0x19b424f82a8804b 0x7d41aa40c98006)) (q (w 0xb8c25d878b0646 0x18b431a80c92102 0x16cc3d9840d18ba 0x14152800305c2) (w 0x1405782a48193 0x3460128ae50f36 0x1e4c071c0930f15 0x2b943cd826501cb)))) (q (q (q (w 0x742074c0d1004a 0x1bc27980e71706 0x3c601811504d2 0xf406e81410ece) (w 0xc4840833b0556 0x3440748035012e 0x140458ae50192 0x120401282e10f36)) (q (w 0xb2012c0030026 0x134c434402d8006 0xb43c440318886 0x963cd8229004a) (w 0xb61aa8bf10229 0x1fc201ec08b0ed1 0x374298406f8976 0x94848803c8117))) (q (q (w 0x50402440c995ca 0x1e6c05780e48093 0x3460648ae5007a 0x39685884bb0fc1) (w 0xc3e7808b171d 0x32406880e50976 0x960128ae5007a 0x32401284bb0285)) (q (w 0x86010879b000a 0xc56781830a61 0xb84206821e804b 0xc245ca403d8006) (w 0x2443c8408b8006 0x10345fb83168123 0x3c743c940c98006 0x1664501855481a3))))) (q (q (q (q (w 0xc1eb40e585c6 0x1e2c67c802081d3 0x11c2ab40ed81d2 0x8432a841d017e) (w 0x1e62023c00305c2 0x195459182850192 0x36c1708a050556 0x3be0018021000e)) (q (w 0x1341ea805f0f6d 0xe840c28c130d52 0x3bc4f287970892 0x1e44245853b14ca) (w 0x12fc264879305c6 0x2c8c14280c9008e 0xaac0108655000e 0xc06d82e1140a))) (q (q (w 0x1b7c08e804c80bf 0xc842ef873b0e86 0x286427c84f51a3a 0x3260ca907d0742) (w 0x18ec3d2892b0c2d 0x89c2f184271742 0x2fbc5a78e910536 0x1e7400180ef8afa)) (q (w 0x132c15680c90f2e 0x17f401082a50946 0x1b7c015804c8193 0x34744e585df0e76) (w 0xe8450c84f909ea 0x1f92026c19520fa 0x3243f5804d01de 0x132c00382ad0bfa)))) (q (q (q (w 0xc01082a50946 0x19476280f2809b 0x359c543870d0dd6 0x390c5da87b68193) (w 0x2e2c75d85a10192 0x1e64124844913ca 0x2994026848b0a76 0x84076805f054a)) (q (w 0x17e001823c809b 0x1363b4905b009a 0x17841108ee90141 0x18f41918dc9029a) (w 0x204425e87f68143 0x2eb2076c2030193 0x18f43f88ce3026a 0x1142cc8ce281df))) (q (q (w 0x2804193832901de 0xb840108c690b9a 0x30c3ed40458006 0x12f43f887f500ba) (w 0x3152077c0210caa 0x11407787ef0842 0x3b42fe82e10a76 0x1e2a022c2a50006)) (q (w 0x28602680210142 0x3b614380d7054d 0x74c0aa81a70181 0x1034050826b0752) (w 0x28600182e1055a 0x8431e8df10f32 0x2daa060c7930aba 0x44405680a1212a)))))) (q (q (q (q (q (w 0x304010863d009a 0x17406187e68143 0x8432a80a11052 0x206a050c0c1009a) (w 0x3040508819015a 0x2b64d480be8143 0xb8406080a1101e 0x28615280030042)) (q (w 0x2840228a450f25 0x80c3cc4045809a 0x76c0298d1e8143 0xc170840d04d6) (w 0x13483480448183 0xc8c15240458f26 0x30e01082fb18ca 0x1fda077c6e90089))) (q (q (w 0x9b2079c203098e 0x178415b827d0746 0xc8c5aa8c7b130e 0x3d6078863d033e) (w 0x3de3ce80630f2d 0x3cc07a8375081a 0x1f9207ac51d0042 0xb84010819f015a)) (q (w 0x244c3f240fb8006 0x3d407d87eb00c6 0x1e64079840d0182 0x306022804d01de) (w 0x2ecc2cc80bf14ad 0x4742e9872b0a06 0x316c5aa8c691e26 0x195431e83231246)))) (q (q (q (w 0x3be001802105c2 0xa9205cc0b905a5 0x7a2077c51d01de 0xa8c12a825f050a) (w 0x3b3438b82e306c6 0x4ec09e824f147e 0x1b8436c80750dce 0xc9c18d8ce30b46)) (q (w 0xc31e8e210652 0x28040ce878b00eb 0x841708c690b9a 0xc07786bb0a3a) (w 0x3bc056879681df 0xa9400182e10042 0xbec09f80b8815b 0x2e601084c70f1a))) (q (q (w 0x1074077cd0f12c1 0x2b435d819f0f2e 0x4f442540f38042 0x1fec3ed85ab0eae) (w 0x7f402040f58006 0xcec2e38aad03ca 0x2fc023845d080e 0x8432a8537083a)) (q (w 0x11e00185fd05c2 0x388423c85cf1a59 0x7144fd839713da 0x2fe07883a1108a) (w 0x20b43f285ab0ec1 0x3d40238c5f017e 0x2b407880b901e6 0x11428e80c1098e))))) (q (q (q (q (w 0x116001804d0042 0x132023c00301d9 0xec0c940ad8186 0x8410187990077) (w 0x7fa05cc84b029a 0xc2be881f0bc6 0x15f418f80f7017f 0x2cec425814d17ae)) (q (w 0x53401d87990172 0x13401080ad1096 0x7b4583403b808a 0x6545318d9d0152) (w 0x19cc1c240ad80da 0x380c00b89491a6a 0x298c6ce80ad016a 0xc31e806d032a))) (q (q (w 0x2d657080a0815b 0x2d40a080b70f21 0x2b60568ae0816b 0x7845798caf1801) (w 0x2dac5448ac11212 0x2d4010863d0a76 0x1c0405d40b9812a 0x265431386d9056a)) (q (w 0x338c2b585670b46 0x31a42e683270652 0x25205dc80f032a 0x2ec04ac0b90282) (w 0x2e61528021016a 0x13402280950f21 0x121406b8cf0812b 0x102c3ad8a77155a)))) (q (q (q (w 0x154c51b8a6f0026 0x15fc0ad879d11d6 0x25400f83891cba 0x17f432a80b90a6e) (w 0x114010804d016a 0x12405b40958006 0x2543c880b50902 0x380a024c04d008a)) (q (w 0x78436083f31292 0x28204ac63d1212 0x2bec6ca40b59b22 0x73c48e84fb045a) (w 0x3ba05bc63d01e2 0x1e5c35d87f10afe 0x414c05a8061016e 0x1860108d1901e2))) (q (q (w 0x18205ac5a11211 0x13402480451b22 0x35b47a38d3680c3 0x1f43fa81951ba2) (w 0x1e6401382470fb6 0x1f607884a30a76 0x2de02690690091 0x128c05f80590f39)) (q (w 0x2cec3cb83c90f32 0xec02280b700fa 0x166030804d0092 0x188c015891f0165) (w 0x35b415b82b50ba2 0x1812015c0f1032a 0x16642e58bb31546 0x23ac2a9809b07de))))))) (q (q (q (q (q (q (w 0x1fc41c4857f13d2 0x14dc2fe80210caa 0x2dc01587970d76 0x8402680490076) (w 0x3644022805900c2 0xee022804d0092 0x16aa022c6031c05 0x36c03f40498006)) (q (w 0x1e22026c7690006 0x306c28b40598076 0x3f453440618006 0x5fc030879d120e) (w 0x840038c0716b2 0x1643b480030506 0x1a5427b809480c3 0x3c6a03ec06d199a))) (q (q (w 0x173467185a315e6 0x404022407f98d2 0x38f40d18e51134a 0x1b5437b82ef1cb2) (w 0x78c37586db0f6a 0x1b431e8113016a 0x1ac0fd8cb2808b 0x46a04ac1ab03a6)) (q (w 0x26e09883190216 0x6ac04d835b0f15 0x55c023800f0042 0x26e00182e10506) (w 0x2ce01086770191 0x8540e3815b1295 0x17fc30188891e36 0x2bcc42d890905c6)))) (q (q (q (w 0x2d600180211502 0x62c45182e317c1 0x241c52589f3021a 0x12f42b78787102a) (w 0x44405a8127006a 0x30e404d82830016 0xc010869509e6 0x26c05987990f1a)) (q (w 0x131c40540b38406 0x1bc3f740b5897a 0xd2037c0b3016a 0x2b7c03e80e701fe) (w 0xd6001853b0282 0xa0c25d80c70fc1 0xd43c8807d8006 0xd2059c0210bfa))) (q (q (w 0x2a403f4035948a 0x1f7c3ad8049102a 0x203c4088d571016 0x42c4059803500fa) (w 0x2c010806f00da 0xec03080590136 0x19dc05040358006 0x1f6a037c0210136)) (q (w 0xc2fe80270102 0x1e6400a809a804f 0xd43c9806f004e 0x1e34263806100b2) (w 0x1be09d8ae0804f 0x1e643c58003141e 0x2bcc540820680fb 0x42c403e802f008a))))) (q (q (q (q (w 0xd4013853b0916 0x18402c803b0136 0x8c3ce40218042 0xc0058ae10276) (w 0x9c85880210f16 0x8603080590136 0x1dd2011c7591211 0x10400780d50926)) (q (w 0x23b4184802904ae 0x1ecc5018a0506de 0xb8401085b318ba 0x12e2013c003081a) (w 0xa9c66e863312ee 0x13c2c78147050a 0x80403c810303b6 0x84262840d05c2))) (q (q (w 0x20c36840298006 0x804014802f801e 0xb840108125098a 0xcc2014c003081a) (w 0x1dd43c1890901ca 0x103417080210052 0xc3c880270f36 0x822013c021001a)) (q (w 0x76c035896b034e 0x23b2014c00300f2 0x20c2c0806b0352 0x494014800f005e) (w 0x51c04640298006 0x23a01dc7f7006b 0x1061918829028e 0xc8c45d803b006a)))) (q (q (q (w 0x37ec2248d44806b 0x2e242e681471582 0xd43e987c90faa 0x38bc41840358a76) (w 0xa420e8035003e 0x1e44170879b098a 0x10201ac003004e 0x294c52b8a5919b2)) (q (w 0x10632a863d10b6 0x84020838d1011 0x8401a865501c2 0xc3c88027098a) (w 0x1da401380210112 0x1fb40428802804f 0x198c3cd40359012 0x3e435e87068083))) (q (q (w 0x157c13f8a8d0756 0x2c6c46b82b70bae 0xc8c0ca83e9010a 0x51c01c8d64808b) (w 0x1665ba81e8809f 0x37ec560902b00e1 0xa92030c1470072 0x1fd2035c5fd008a)) (q (w 0x30840358127009e 0x1942c5406b8b66 0x12bc022801f0162 0xd40ca8bb70392) (w 0x16201ac797001a 0xe4c3d785e711da 0x1ac0ad817f006a 0x842fe80410b66)))))) (q (q (q (q (q (w 0x18201ac003098a 0xd43c44045810e 0xd63b48791004e 0x1e3a02cc6f50f21) (w 0x13c01d406b8042 0x9c02c83231176 0x17c3c482a5006a 0x1ee447640278ed2)) (q (w 0x31740178a0300f2 0xb84092840d1172 0x42d465540358006 0xee0138021001a) (w 0x8425180070785 0xec01387690006 0xee0108054804f 0x1e240138c8f00d5))) (q (q (w 0x13e18282aa804f 0x13a02cccbd1425 0x2db2027c0030042 0x13843cd407186de) (w 0x9c3ff803719f2 0x843ba80070fba 0x179c3d7407d8006 0x843cd808b03d2)) (q (w 0x1ea203fc00317de 0x1de401e8d2508b6 0xd60018027006a 0xa9a041c0030545) (w 0xc15440878006 0x23600182aa8113 0x35a047c00301a9 0xc06c409b8006)))) (q (q (q (w 0x2a600180dc8143 0xa0a058c00302d5 0xc14240b38006 0x2de0018182816b) (w 0x252a05cc0032101 0xc54b40bb8006 0x3060018a38817f 0x25aa061c003141d)) (q (w 0xc4b440c78006 0x35600188ec8193 0x1d2206bc0031445 0xc14040d98006) (w 0x3960018ac681bb 0x23da04ec0030139 0xc58940ed8006 0x3ce0018b5881df))) (q (q (w 0x228a07bc0031de5 0xc52540f98006 0x34e00180d281f7 0x2a07ec00315a1) (w 0xc1ec400b8006 0x40e0018b1c81ff 0x2fba040c0030101 0xc06d41058006)) (q (w 0x29e00180a681b7 0x117203bc00300ed 0xc170410b8006 0x1e0018006821b) (w 0x5da02bc00300ad 0xc0b8411b8006 0x260018008823f 0x1eba092c0030249))))) (q (q (q (q (w 0xc27341278006 0x4ae00187128253 0x1602096c0030a61 0xc0a8412f8006) (w 0x4de0018310826b 0x1ea209cc0030cd1 0xc19b413b8006 0x4260018108827f)) (q (w 0x3820a2c0030801 0xc04c40e18006 0x52600182008133 0x1dfa001c0030685) (w 0x1e4401a881b0986 0x1f4239879b004e 0x130c04287f0806b 0x1f42398791098a))) (q (q (w 0x1c3c58035004e 0x130404287728297 0x1de4252820b0ee2 0x11cc01380210296) (w 0x1f201ac03500fa 0xcc200cc0350032 0x2d404182e3021a 0xbc03c81db0b1e)) (q (w 0x1034086855d024a 0x340118782805f 0xbc206810d0042 0x1e4a017c07d0032) (w 0x17840de4035804e 0xfa42ec85d711ae 0x32b41e1863d0646 0x1c0ca800d08e6)))) (q (q (q (w 0xbc01a84c30042 0x1512017c07d0032 0x26542f0862904fa 0x2c6c19188d7064a) (w 0x1da2042c63d032a 0x1c5c1e3402f805e 0x2d6356811d1bb6 0x192c699856316e1)) (q (w 0x17646ac85e1016a 0xc8c41d888909e6 0x13143fb80970c7a 0x1f9c2ae853b0946) (w 0x1f42398791000e 0x66017877f0032 0x179c33e80d51469 0x16cc09383930b96))) (q (q (w 0x1fc3cb402f8042 0x55411a865680ff 0x13c0a487bd105a 0x84086840d098a) (w 0x48204bc0070caa 0x20ec44482e905f2 0x295c42d40b590b6 0x8340db41218caa)) (q (w 0x172c2ba8d8f016a 0x48429b857d1112 0x8400680970646 0x11cc152801900fe) (w 0x1e44003878b00fa 0x3fa04bc07d08e6 0x22242e580b59352 0x2f9a090c0210646))))))))) (q (q (q (q (q (q (q (w 0x172c1f788890652 0x2dc75b80ff072a 0x24240dc81e10b32 0x1ddc31e84c115e6) (w 0x15f403184730f06 0x1fc04b877d0a6e 0x6403e80210a76 0x10740144019806a)) (q (w 0x643cc4029821a 0x349422d813a8033 0x1dc6924063807a 0x11a43cd803d00d2) (w 0x319201ec40d021a 0x4343fc806905c6 0x754191803d015e 0xd403180190946))) (q (q (w 0x84011878e807b 0x2f401e840d021a 0x18a4247878e8047 0xf60ca802111ae) (w 0x39d4063822503d1 0x1fe2034c08b051a 0xc8c3cb802f015e 0x7a017c03d0982)) (q (w 0xbc0ea80692162 0x2143cb401f8946 0x8429d878f0242 0x6401a8023003e) (w 0x84065401f817a 0xbe69989828047 0x13a00fc01f0045 0x1304035879b133e)))) (q (q (q (w 0xd4031840d021a 0x13e071879a807b 0x18e24981e101bd 0xd2034c4c10069) (w 0x1f600f8077809e 0x8429d80ad0fd9 0x175c314802e80ff 0x18f4444883b0562)) (q (w 0x18c484402f832a 0x1fc01783270652 0x128c00f80270a76 0x18f400c803d00d2) (w 0x8405a401f80fa 0x2c2c0388868805f 0x7a405283ed07de 0xbc2e585e71102))) (q (q (w 0x1b46668058805f 0x1a43c640598fea 0x128c013802e80c7 0x333412e81050a6e) (w 0x1ac02c806300da 0xf4034807d003e 0x8c25182a50032 0x9c200cc7890f32)) (q (w 0x23ca00fc1950b9a 0x2f4a017c95d197a 0x2a04314847706f2 0xd201ec48f0926) (w 0x843ba80598986 0x128c43b877280e3 0x22741b8848c80fb 0x1884321839d0336))))) (q (q (q (q (w 0x9144268e2706be 0x1fe2e6896f0646 0x1a401a807d009e 0x1e5c01380710032) (w 0x35413a808880fb 0x15d40c581a911ae 0xdbc3b884ed0b96 0x10740858cdd0052)) (q (w 0x8403e85370982 0xd43cd8093021a 0x9a4523402980e2 0x216c171836302f2) (w 0x1dc4634831b10d6 0x1df42e68ddd1102 0xa42fe802700b2 0x38202cc6f50032))) (q (q (w 0xa432a80590982 0xd400c85fd0042 0x66c03f80328053 0xc8c1af82450f1e) (w 0xce00c85cd0042 0x1d202cc4a300ee 0x9c3ee87ed033a 0x31a42e68881021a)) (q (w 0x1e32038c0190042 0xca42e6896f007a 0xcc02c807118d2 0xa403480190946) (w 0xc447040338f2e 0xee40c583cf07da 0x174c2b985750732 0x37a2018c4a30b96)))) (q (q (q (w 0xc412288d512de 0x1e3402783231e86 0xdbc2cc8029004e 0x155420383950022) (w 0xd42608021021a 0x14dc20e810b0032 0x15542cc89090066 0x4340198537083a)) (q (w 0x123c03387108023 0xb9c17b8e391252 0x9c010878f1c12 0x4400c82490646) (w 0x1b82014c07700c6 0xf42018c2430472 0x1c4400080651c86 0x1354315827f0462))) (q (q (w 0x1c1c3858ebb07ce 0xd5c174811d045e 0x28fc2ea8e091c2e 0x128c29d88891076) (w 0x33641248323006a 0x64014863d0022 0x1e3c00f87968003 0x7e00c80110042)) (q (w 0x2ecc2ff860113b9 0x29fc4448ccb0b96 0x4045c040338c7a 0x72437d87050c06) (w 0x2a0415786e1134a 0xcc19381170cb2 0x1b40898a7f199a 0x14ec3ee80070eea)))))) (q (q (q (q (q (w 0x18f425180270042 0x157400880290002 0x18c00c801f0a6e 0x9e02f8768803f) (w 0x9c0368ccd005d 0xa40088063003e 0xec01180010032 0x4600688148003)) (q (w 0x1e2200cc00d0f05 0x103404a40018002 0x8440287750206 0x40958129021a) (w 0x1ce4206877e803f 0x7c23987911b32 0x2cc3cd80d5034a 0x8e0008129021a))) (q (q (w 0x103406a81a50e71 0x45407386128053 0x4c409482e30166 0x8e011802f8002) (w 0x4340798125001d 0x216c00c40338002 0xcc09482e30042 0x8c00cc0010212)) (q (w 0x7e017801f0b8a 0x9ac05f81a503a5 0x8440287dd081a 0x7c0008129021a) (w 0x1f9c01487e88047 0x4a408680b3028a 0x4a200fc01f0002 0x7c0118001133e)))) (q (q (q (w 0x16c06b80d4803f 0x4094802f0f36 0x6e00d82bc8047 0x66011802f0031) (w 0x233403c822303a1 0x69408680f30066 0xb43ba40238002 0xb8c06a81a50046)) (q (w 0x8400081310252 0x1ff425080368047 0x400588030032 0x8400f8023100e) (w 0x7c00c85c4803f 0xafc00d8b1e8033 0x6e05981a501ae 0x6c06a89350fd1))) (q (q (w 0x43401081450fba 0x409482e30256 0x1024053401b8032 0x2fc12a81a503a2) (w 0x4a408680210fba 0x6600c80010256 0x6600c801b0b89 0x643c980450f19)) (q (w 0x400587970dea 0x2e01d800100ae 0x402b84c30ed1 0x33e401d400b8016) (w 0x11cc01b400b8016 0x2e00587908033 0x2c00dc47300d5 0x306c3cd400b8f16))))) (q (q (q (q (w 0x2c012812d01da 0x6c00080b30f22 0x2443c740018076 0x1e2c02e87888017) (w 0x3232005c7930016 0xc8c0a38039086a 0x7e338804c8037 0x8607c80ed001d)) (q (w 0x8e054811b010d 0x3c04d810701a5 0x9605981090046 0x4012809d003d) (w 0x1e443c7800b0f26 0x131400d878c8017 0x33ca00dc7890ed2 0x1e4a00fcaef0bf6))) (q (q (w 0x1e2c00581bb0036 0xb6408f81e88037 0x3c04780ef011a 0x1cc3cd4029825e) (w 0x131401482e301aa 0x4243b480030012 0xb6000848b0ce2 0x149a017c0010f29)) (q (w 0x13143bd8acd003e 0x2b048158bed09fa 0x33a00fc0010262 0x122c50d807305d2) (w 0x26dc0c340338002 0x34c06a80a10176 0xd600080030012 0x1e6c01a80610ee5)))) (q (q (q (w 0x7c5f684fd0066 0xb402d902b1582 0x2c0a00fc1310ce2 0x1acc11089c517f2) (w 0x13f402b87950e82 0x40988ac117da 0x1e4c00d800b003e 0x232005c7910f16)) (q (w 0x3e407e800f0236 0x4240a280208037 0x9943c6401f8166 0x3a400f84bd0f12) (w 0x26b4740401f8016 0x2cc072813701da 0x1e3a016c0b9000e 0x3a200fc793003e))) (q (q (w 0x7c0058033813a 0x1bc200fc7930002 0xd600f800b000e 0x1e6a01cc0810f11) (w 0xe40008795138a 0xe4000820e8073 0xe401687888073 0x2c00f80350916)) (q (w 0x4019401f8f26 0x1e4400f800b0f26 0x2a00fc1330017 0x143f4402d9772) (w 0x11cc016878e8067 0x48a005c01f0016 0xc8c46a89871cc6 0x2c3c9401f81e2))))))) (q (q (q (q (q (q (w 0x18ac23c89a08017 0x1a7c06e816516f2 0x106403683ac805b 0x3ac23d8d110232) (w 0x130400540359fae 0x2c25d878e8073 0xec055802e8077 0x1c8201cc7910072)) (q (w 0x4641ab8053046a 0xc6c16180e70262 0xee05981ad057e 0xc00483470051) (w 0x2a001c0070212 0x263b480390086 0x8b409185631b75 0xbc3c488d50646))) (q (q (w 0x1e2c2b080391f5e 0x10a418f40298072 0xadc6dd856302de 0x314078832310a6) (w 0x7c01c403d8946 0x15c01e401f805e 0x374315403d8072 0x354436e84790a52)) (q (w 0x53c19283a7113a 0xec4f087970a66 0x7c1a580290262 0xbc01c863d1c9e) (w 0x743cd403b807a 0xf6251851d003b 0x100c44e8caf1719 0xe9c2078789005e)))) (q (q (q (w 0x414c31e8533029e 0xd92021c039005e 0x14c18d81d9017e 0x1e5c68f842918c6) (w 0x3ebc021878904d6 0x1e2a014c0290072 0xf401d8029027e 0x2401c800b0076)) (q (w 0xee2b080388053 0xe9c6a885290059 0x18f40178533029e 0xb637086dd0072) (w 0x1c1c016803505bd 0xe47eb86e30dba 0x393c098902b13c2 0x2400f802f0c7a))) (q (q (w 0x9c004c0290076 0x1e245a8800a803f 0x1bc658402d8072 0xb4005878b0186) (w 0x11cc004801f0f1e 0x263cc80290072 0xec00489c5005d 0x2e0a2801a8013)) (q (w 0x7e3bb80130f05 0x14014c0090549 0x2400f402d8f36 0x240168054803f) (w 0xe6004879c806b 0xdc01a866301a1 0xee004802908e6 0xa401d900d0f11))))) (q (q (q (q (w 0x32430e88148077 0x2cc01280db0046 0xc00840258012 0xd2c00f8025001a) (w 0x3644c940038012 0x34a008c0fd001e 0x8c3b480db119a 0xd2c00180190166)) (q (w 0xb0a001c0090076 0xe400881ab128a 0x157429c834b0046 0xc01d81310166) (w 0xe00480550002 0x22cc08f82bd0175 0x6ac16182bf007e 0x4605980230022))) (q (q (w 0x13cc69b809f0961 0x6607884290146 0x14e441680110019 0x3f2012c0010012) (w 0x20c04382bd007e 0xe400688b3023e 0x940d682c3057e 0xec05980030696)) (q (w 0x3c01f82bc8007 0x3e05980470106 0xce2012c0030f15 0x6c1b2807b0272) (w 0x1e3413583bd026a 0xdc01c80250037 0x2c201dc0090f32 0x2a0454186cb002e)))) (q (q (q (w 0x166c0a08a2508c2 0x143cd80e9005e 0xec01b80250052 0xc01340178012) (w 0xf648987968077 0x9c3c487990032 0xe400180130f22 0x1c61c801e8033)) (q (w 0x7c83380e8803f 0x5c00c8449004a 0xc2d287e0802f 0xe400b87990036) (w 0x208200cc009006e 0x6e00087d11226 0x6c01e842b0fa5 0x1e443c987bb004e))) (q (q (w 0x2401c80030026 0x12462f87628037 0x1f5440d877f01e2 0x94003879b0036) (w 0x4c3c880050032 0x2400b80370072 0x6e00b87928033 0x7e00984c70fdd)) (q (w 0x1e00384c70ee5 0x3d201ec13d0229 0xc00f8007098e 0x9400d87890012) (w 0x1e0048039006e 0x3345e2837b11cd 0x14cc39e8d131692 0x189c54e401b8b36)))))) (q (q (q (q (q (w 0x166c5b78ae7092a 0x10ec590401f8012 0x941b98e40804b 0x6c00f837b209e) (w 0x166c264877101e2 0x1f7c3e387e30066 0x5c01b80030fc2 0x6400380390026)) (q (w 0x1d7a00dc0010012 0x205c078804918be 0x9600080990fa2 0x1d32019c2ef1cb1) (w 0x3c462f87930092 0xe841cd8942807f 0x26cc3028b29047e 0x1243a9844d1422))) (q (q (w 0xec01f87cf0066 0x740b380250b36 0xc00980070036 0x2400c80170072) (w 0x22cc08f800e8007 0x8c0d682bf0586 0x3ec00540078166 0xc00385390022)) (q (w 0x240008039006e 0xc245800c8007 0x2401b40038072 0xb40258792800f) (w 0x1da443a80e9000e 0x2740788c3c8017 0x2a72007c0010006 0xfcc32f8e9b0606)))) (q (q (q (w 0x30e434a84151606 0x24ec211800f0f36 0x2c04e800501e2 0x3e00080030012) (w 0x2ccc20a84f50be9 0x3140a08c390d2a 0x2c04e800f0fa2 0x400180390026)) (q (w 0x15c005400f8f26 0x2043c58663001e 0x1e342638793001e 0x102005c009006e) (w 0xe43c98167000a 0x42440014005804e 0x2c0028793001f 0x1a002c009006e))) (q (q (w 0x72a003c0051e3a 0x1efc11a826711ca 0x36a40c581b103d2 0xfb4316864f09e6) (w 0x178c3aa88790d1e 0x460018c490166 0x3c408c811103ad 0xa43c4800300da)) (q (w 0x1e52009c0070016 0xab402b87970856 0x15a00bc0010012 0xa400b80110512) (w 0x2c00381110792 0x4600280130072 0x12ec036871d022d 0x1400580370006))))) (q (q (q (q (w 0x412a002c009000e 0x1b43c580c301ee 0x4400280390006 0x163cc800b000e) (w 0x4003c09d0285 0xa005c0090006 0x4c4002803500a2 0x1812009c0270023)) (q (w 0xc44a187190456 0x242cd82390496 0x2ee401b40178006 0x6600480130016) (w 0x400480070025 0x3a146dd40078006 0x90c11c801715d6 0x24002859b0022))) (q (q (w 0x1be45a040178006 0x182c14f8b3308a2 0xf400f80171e72 0x166c834802b0066) (w 0x640028011005e 0xc009800b01e2 0x21a00bc7890012 0x6e07e8021021e)) (q (w 0xc00280150025 0x1f8407d801a802b 0x1400a881f102e 0x2cc00c80370022) (w 0x240008007002e 0x4c83487d0800f 0x289c46e40018002 0x25541d080010b36)))) (q (q (q (w 0x78c03689e50892 0x2400180050026 0x468f87ce8003 0x1c005806d0032) (w 0x1a000c0030026 0x302002c013001e 0x1440f87e10386 0x4c003806d0022)) (q (w 0x600180090002 0x2400086bb006d 0x1e246c880028003 0x1600980290002) (w 0x1b401c8efd022d 0x4400280b30002 0x624580030026 0x800d0071))) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h44 h46 h52 h58 h59 h60 h64 h79 h92 h108 h122 h123 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4116,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1108 85),(R u101 Z1934 101),Z2863⟩,⟨Z180,(R Z1256 u17 17),(R u121 Z2093 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z546,(R u14 Z1519 14),Z2399,Z3644⟩,⟨Z928,(R Z1734 u33 33),Z2677,Z3938⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4141,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1156 85),(R u37 Z1973 37),(R u57 Z2924 57)⟩,⟨Z333,Z1331,(R Z2168 u122 122),Z3326⟩,⟨(R u108 Z604 108),Z1558,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3750⟩,⟨(R Z959 u17 17),Z1773,Z2767,Z4018⟩⟩,⟨⟨(R u65 Z117 65),Z1193,Z2022,(R u57 Z3112 57)⟩,⟨(R u1 Z417 1),(R (R Z1390 u92 92) u123 123),(R u108 Z2254 108),Z3446⟩,⟨(R u14 Z790 14),Z1592,Z2560,Z3824⟩,⟨Z992,(R Z1813 u97 97),Z2797,Z4043⟩⟩,⟨⟨Z155,Z1221,Z2049,Z3192⟩,⟨(R Z508 u78 78),Z1496,(R u101 Z2311 101),Z3524⟩,⟨Z897,Z1646,Z2610,Z3911⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1873 37),(R Z2832 u53 53),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4123,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1112 85),(R u101 Z1938 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z186,(R u121 Z1274 121),(R u121 Z2106 121),(R (R Z3258 u123 123) u128 128)⟩,⟨Z558,Z1533,Z2409,Z3661⟩,⟨(R Z934 u81 81),Z1752,Z2685,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4150,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1167 85),(R u101 Z1986 101),(R u57 Z2928 57)⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1339 u122 122),Z2188,Z3352⟩,⟨(R (R Z644 u5 5) u15 15),Z1571,(R u108 Z2468 108),Z3756⟩,⟨Z969,Z1785,Z2771,Z4024⟩⟩,⟨⟨(R u65 Z127 65),Z1200,Z2028,(R u121 Z3137 121)⟩,⟨(R u65 Z440 65),(R u21 Z1449 21),(R u108 Z2262 108),Z3495⟩,⟨Z794,(R Z1605 u79 79),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3868⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1818,(R Z2804 u117 117),Z4053⟩⟩,⟨⟨Z159,Z1225,Z2054,(R (R Z3206 u122 122) u128 128)⟩,⟨Z515,Z1504,Z2361,Z3547⟩,⟨Z903,(R Z1656 u128 128),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z3919 u15 15) u79 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1891 101),Z2840,Z4077⟩⟩⟩,⟨⟨⟨⟨Z35,Z4129,Z35,Z35⟩,(R u21 Z1131 21),Z1958,Z2897⟩,⟨Z192,Z1288,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R Z3263 u123 123)⟩,⟨Z565,Z1544,Z2416,Z3670⟩,⟨Z943,Z1757,(R Z2694 u124 124),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4164,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1171 85),(R u101 Z1998 101),(R u121 Z2941 121)⟩,⟨Z370,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3380⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R Z1577 u15 15),Z2488,Z3774⟩,⟨Z980,Z1797,(R Z2778 u53 53),Z4030⟩⟩,⟨⟨Z139,Z1205,Z2033,(R u121 Z3150 121)⟩,⟨(R u65 Z449 65),(R u85 Z1475 85),(R (R u108 Z2275 108) u124 124),Z3501⟩,⟨Z820,Z1620,Z2586,Z3901⟩,⟨(R Z1036 u92 92),(R (R Z1841 u52 52) u164 164),Z2813,Z4057⟩⟩,⟨⟨Z164,Z1230,Z2064,Z3211⟩,⟨Z522,Z1511,(R Z2377 u78 78),Z3610⟩,⟨Z920,Z1723,Z2639,Z3925⟩,⟨(R u21 Z1080 21),(R u37 Z1906 37),Z2850,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4134,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1142 21),(R u37 Z1969 37),(R Z2909 u128 128)⟩,⟨(R (R Z297 u69 69) u78 78),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2152,Z3321⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1552 u78 78),(R Z2431 u79 79),Z3694⟩,⟨Z953,Z1765,Z2753,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z103 1),Z1189,Z2016,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z402,Z1379,(R Z2222 u123 123),Z3427⟩,⟨(R (R (R u14 (R Z696 u10 10) 14) u46 46) u142 142),Z1583,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3818⟩,⟨(R Z985 u81 81),Z1808,Z2793,Z4035⟩⟩,⟨⟨Z150,Z1216,Z2044,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z499,(R u85 Z1487 85),(R u37 Z2291 37),Z3517⟩,⟨(R (R Z825 u78 78) u79 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2592 u122 122),Z3907⟩,⟨(R Z1040 u92 92),Z1845,Z2824,Z4064⟩⟩,⟨⟨Z175,(R u57 Z1242 57),(R u57 Z2076 57),Z3231⟩,⟨(R Z534 u15 15),Z1515,Z2387,Z3633⟩,⟨Z924,Z1727,(R Z2645 u123 123),Z3931⟩,⟨(R u85 Z1103 85),(R u37 Z1912 37),(R Z2856 u117 117),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4117,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1109 85),(R u101 Z1935 101),Z2875⟩,⟨Z181,(R u121 Z1265 121),(R u121 Z2096 121),Z3251⟩,⟨Z547,(R u14 Z1520 14),(R Z2404 u15 15),Z3645⟩,⟨Z929,(R Z1735 u33 33),Z2679,Z3939⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4144,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1157 85),(R u37 Z1974 37),(R u57 Z2925 57)⟩,⟨Z336,(R (R Z1336 u92 92) u122 122),Z2170,Z3327⟩,⟨(R u108 Z606 108),Z1560,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3752⟩,⟨(R Z962 u17 17),Z1774,Z2768,Z4019⟩⟩,⟨⟨(R u65 Z118 65),Z1195,Z2023,(R u57 Z3117 57)⟩,⟨(R u1 Z420 1),(R (R Z1391 u92 92) u123 123),(R u108 Z2256 108),Z3488⟩,⟨(R u14 Z791 14),Z1597,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3825⟩,⟨Z995,(R Z1814 u97 97),Z2798,Z4046⟩⟩,⟨⟨Z156,Z1222,Z2051,Z3193⟩,⟨(R Z510 u78 78),Z1500,(R u101 Z2322 101),Z3525⟩,⟨Z898,(R Z1653 u92 92),Z2613,Z3914⟩,⟨(R u85 Z1060 85),(R u37 Z1875 37),Z2837,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4124,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1128,(R u101 Z1939 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z187,(R u121 Z1277 121),Z2117,(R (R Z3259 u123 123) u128 128)⟩,⟨(R Z559 u79 79),Z1537,Z2411,Z3663⟩,⟨Z936,Z1754,Z2686,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4152,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),(R u101 Z1987 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z353,(R (R Z1340 u92 92) u122 122),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3359⟩,⟨Z663,(R Z1574 u15 15),(R u108 Z2474 108),Z3757⟩,⟨Z970,(R Z1787 u33 33),Z2773,Z4025⟩⟩,⟨⟨(R u65 Z128 65),Z1201,Z2029,(R u121 Z3138 121)⟩,⟨(R u65 Z441 65),(R u21 Z1452 21),(R u108 Z2264 108),Z3496⟩,⟨Z795,Z1606,Z2574,Z3895⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1825,Z2806,Z4054⟩⟩,⟨⟨Z160,Z1226,Z2056,(R (R Z3207 u122 122) u128 128)⟩,⟨Z516,(R u14 Z1506 14),Z2367,Z3557⟩,⟨(R Z904 u17 17),(R (R Z1657 u92 92) u128 128),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3922⟩,⟨Z1076,(R u101 Z1895 101),Z2841,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4131,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1133 21),(R u37 Z1959 37),(R Z2906 u128 128)⟩,⟨Z193,Z1293,(R (R (R (R (R Z2143 u10 10) u44 44) u46 46) u58 58) u170 170),Z3317⟩,⟨(R (R (R Z587 u10 10) u44 44) u140 140),(R Z1547 u78 78),Z2420,Z3689⟩,⟨Z944,Z1758,(R Z2697 u124 124),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4167,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1180,(R u101 Z2000 101),(R u121 Z2942 121)⟩,⟨Z372,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u108 Z2198 108),Z3382⟩,⟨(R u14 Z674 14),(R Z1578 u15 15),(R u57 Z2490 57),Z3810⟩,⟨Z981,Z1798,Z2790,Z4032⟩⟩,⟨⟨Z141,Z1206,Z2034,(R Z3155 u117 117)⟩,⟨Z455,(R u85 Z1478 85),Z2276,Z3503⟩,⟨Z822,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2588 u122 122),Z3902⟩,⟨(R Z1037 u92 92),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2814,Z4058⟩⟩,⟨⟨Z172,Z1231,(R u57 Z2067 57),Z3225⟩,⟨Z528,(R u14 Z1512 14),Z2382,Z3611⟩,⟨Z921,Z1724,(R Z2641 u123 123),Z3928⟩,⟨(R u21 Z1081 21),(R u37 Z1908 37),Z2851,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4137,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1143 21),(R u37 Z1970 37),(R Z2910 u128 128)⟩,⟨(R (R Z298 u69 69) u78 78),(R (R (R Z1313 u10 10) u58 58) u154 154),(R u108 Z2154 108),Z3322⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1553,(R Z2433 u79 79),Z3696⟩,⟨Z954,Z1770,Z2764,(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z104 1),Z1190,Z2017,Z3105⟩,⟨Z403,Z1381,(R u108 Z2250 108),Z3428⟩,⟨Z777,Z1584,Z2541,Z3820⟩,⟨(R Z988 u81 81),Z1810,Z2794,Z4038⟩⟩,⟨⟨Z151,Z1217,Z2045,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z501,(R u85 Z1488 85),(R (R Z2299 u46 46) u173 173),Z3519⟩,⟨Z883,Z1634,(R Z2593 u122 122),Z3908⟩,⟨(R Z1041 u92 92),(R u108 Z1859 108),(R Z2827 u53 53),Z4067⟩⟩,⟨⟨Z177,(R u57 Z1245 57),(R u57 Z2080 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z538 u15 15),(R u14 Z1516 14),Z2388,Z3639⟩,⟨Z925,Z1728,(R Z2646 u123 123),Z3932⟩,⟨(R u85 Z1104 85),(R (R Z1931 u46 46) u166 166),(R Z2858 u117 117),Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4120,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1110 85),(R u101 Z1936 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z183,(R u121 Z1268 121),(R u121 Z2100 121),Z3252⟩,⟨Z548,Z1527,(R Z2406 u15 15),Z3649⟩,⟨(R Z930 u81 81),(R Z1737 u33 33),Z2680,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4146,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1159 85),(R Z1983 u167 167),(R u57 Z2926 57)⟩,⟨Z345,(R (R Z1337 u92 92) u122 122),Z2183,Z3328⟩,⟨(R u108 Z609 108),Z1562,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3754⟩,⟨Z967,Z1775,Z2769,Z4022⟩⟩,⟨⟨(R u65 Z125 65),Z1197,Z2025,(R u57 Z3118 57)⟩,⟨(R u1 Z421 1),(R (R Z1392 u92 92) u123 123),(R u108 Z2258 108),Z3489⟩,⟨(R u14 Z792 14),(R Z1600 u79 79),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3854⟩,⟨Z1001,(R Z1815 u97 97),(R Z2802 u117 117),Z4049⟩⟩,⟨⟨Z157,Z1223,Z2052,Z3204⟩,⟨(R Z511 u78 78),Z1501,Z2325,Z3545⟩,⟨Z899,(R (R Z1654 u92 92) u128 128),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3916⟩,⟨(R u85 Z1062 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2838,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4125,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,(R u101 Z1940 101),Z2886⟩,⟨Z189,(R u121 Z1280 121),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R (R Z3260 u123 123) u128 128)⟩,⟨(R Z560 u79 79),Z1539,Z2413,Z3665⟩,⟨Z941,Z1755,Z2689,(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨⟨Z87,Z4153,Z87,Z87⟩,(R u85 Z1169 85),(R u101 Z1995 101),(R u121 Z2939 121)⟩,⟨Z365,Z1341,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3373⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1575,(R u108 Z2479 108),Z3767⟩,⟨Z971,(R Z1788 u33 33),(R Z2776 u53 53),Z4026⟩⟩,⟨⟨(R u65 Z129 65),Z1202,Z2030,(R u121 Z3143 121)⟩,⟨(R u65 Z443 65),(R u21 Z1462 21),(R u108 Z2267 108),Z3498⟩,⟨Z796,Z1609,Z2580,(R (R Z3897 u15 15) u79 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1831,Z2811,Z4055⟩⟩,⟨⟨Z161,Z1227,Z2057,(R Z3209 u122 122)⟩,⟨Z520,Z1507,Z2369,Z3606⟩,⟨(R Z906 u17 17),(R (R Z1658 u92 92) u128 128),Z2626,Z3923⟩,⟨(R u21 Z1077 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2842,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4132,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1140 21),(R u37 Z1960 37),(R Z2907 u128 128)⟩,⟨(R u14 Z262 14),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u108 Z2144 108),Z3318⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R Z1549 u78 78),Z2425,Z3690⟩,⟨Z945,(R Z1760 u97 97),(R Z2698 u124 124),(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z92 1),Z1182,Z2009,(R u121 Z2943 121)⟩,⟨Z373,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u108 Z2203 108),Z3424⟩,⟨(R u14 Z685 14),(R Z1579 u15 15),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3816⟩,⟨Z982,Z1799,Z2791,Z4033⟩⟩,⟨⟨Z146,Z1213,Z2035,Z3158⟩,⟨Z488,(R u85 Z1481 85),(R u37 Z2287 37),Z3505⟩,⟨Z823,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z3903⟩,⟨Z1038,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2815,Z4061⟩⟩,⟨⟨Z173,Z1235,(R u57 Z2070 57),Z3226⟩,⟨Z532,Z1513,Z2383,Z3613⟩,⟨Z922,Z1725,(R Z2642 u123 123),Z3929⟩,⟨(R u21 Z1083 21),(R u37 Z1909 37),Z2852,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4139,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1144 21),(R u37 Z1971 37),(R Z2911 u128 128)⟩,⟨(R (R Z322 u5 5) u15 15),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u108 Z2156 108),Z3323⟩,⟨(R u108 Z598 108),Z1554,Z2435,Z3703⟩,⟨Z956,Z1771,Z2765,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z115 65),Z1191,Z2019,(R u57 Z3106 57)⟩,⟨Z404,Z1384,(R u108 Z2251 108),Z3430⟩,⟨(R u14 Z788 14),Z1586,Z2548,Z3821⟩,⟨Z989,Z1811,Z2795,Z4041⟩⟩,⟨⟨Z152,Z1218,Z2046,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z505,(R u85 Z1490 85),(R u101 Z2304 101),Z3521⟩,⟨Z894,Z1635,Z2594,Z3909⟩,⟨(R u21 Z1044 21),(R u108 Z1861 108),(R Z2829 u53 53),Z4068⟩⟩,⟨⟨Z178,(R u57 Z1248 57),(R u57 Z2083 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z541,(R u14 Z1517 14),Z2390,Z3641⟩,⟨Z926,Z1729,Z2674,Z3933⟩,⟨(R u85 Z1106 85),(R u101 Z1932 101),Z2859,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4122,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1111 85),(R u101 Z1937 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z184,(R u121 Z1271 121),(R u121 Z2102 121),Z3257⟩,⟨Z554,Z1530,(R Z2408 u15 15),Z3651⟩,⟨(R Z932 u81 81),Z1750,Z2683,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4147,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1166 85),(R u101 Z1985 101),(R u57 Z2927 57)⟩,⟨(R (R Z348 u69 69) u79 79),(R (R Z1338 u92 92) u122 122),Z2185,Z3351⟩,⟨(R Z612 u92 92),Z1566,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3755⟩,⟨Z968,Z1782,Z2770,Z4023⟩⟩,⟨⟨(R u65 Z126 65),Z1199,Z2026,(R u121 Z3132 121)⟩,⟨(R u65 Z434 65),(R Z1393 u123 123),(R u108 Z2260 108),Z3491⟩,⟨(R u14 Z793 14),(R Z1603 u79 79),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3866⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z1817 u97 97),(R Z2803 u117 117),Z4050⟩⟩,⟨⟨Z158,Z1224,Z2053,(R (R Z3205 u122 122) u128 128)⟩,⟨Z512,(R u14 Z1503 14),Z2358,Z3546⟩,⟨Z901,(R (R Z1655 u92 92) u128 128),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3917⟩,⟨(R u85 Z1066 85),(R u101 Z1889 101),Z2839,Z4075⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4126,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1130 21),(R u101 Z1941 101),Z2889⟩,⟨Z190,(R Z1282 u81 81),(R (R (R (R (R Z2140 u10 10) u44 44) u46 46) u58 58) u170 170),(R (R Z3262 u123 123) u128 128)⟩,⟨(R Z564 u79 79),Z1541,Z2414,Z3668⟩,⟨Z942,Z1756,Z2692,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨⟨Z88,Z4163,Z88,Z88⟩,(R u85 Z1170 85),(R u101 Z1996 101),(R u121 Z2940 121)⟩,⟨Z366,Z1358,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3378⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R Z1576 u15 15),(R Z2485 u128 128),Z3773⟩,⟨Z972,(R Z1791 u33 33),(R Z2777 u53 53),Z4027⟩⟩,⟨⟨(R u65 Z130 65),Z1203,Z2031,(R u121 Z3144 121)⟩,⟨(R u65 Z447 65),(R Z1470 u157 157),(R (R u108 Z2270 108) u124 124),Z3500⟩,⟨Z797,Z1614,Z2583,Z3900⟩,⟨Z1027,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2812,Z4056⟩⟩,⟨⟨Z162,Z1228,Z2059,(R (R Z3210 u122 122) u128 128)⟩,⟨Z521,(R u14 Z1510 14),Z2372,Z3608⟩,⟨(R Z908 u17 17),Z1712,Z2630,Z3924⟩,⟨(R u21 Z1078 21),Z1905,Z2849,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4133,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1141 21),(R u37 Z1961 37),Z2908⟩,⟨(R Z270 u5 5),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u108 Z2147 108),Z3319⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R Z1550 u78 78),(R Z2430 u79 79),Z3691⟩,⟨Z946,(R Z1761 u97 97),(R Z2699 u124 124),(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z102 1),Z1187,Z2011,(R u121 Z2944 121)⟩,⟨Z400,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2211,Z3425⟩,⟨(R (R (R u14 (R Z693 u10 10) 14) u46 46) u142 142),Z1580,(R u121 Z2516 121),Z3817⟩,⟨(R Z983 u81 81),Z1801,Z2792,Z4034⟩⟩,⟨⟨Z149,Z1215,Z2043,Z3167⟩,⟨Z495,(R u85 Z1482 85),(R u37 Z2290 37),Z3506⟩,⟨(R (R Z824 u78 78) u79 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2591 u122 122),Z3906⟩,⟨(R Z1039 u92 92),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2823,Z4063⟩⟩,⟨⟨Z174,(R u57 Z1239 57),(R u57 Z2074 57),Z3227⟩,⟨(R Z533 u15 15),(R u14 Z1514 14),Z2385,Z3632⟩,⟨Z923,Z1726,(R Z2644 u123 123),Z3930⟩,⟨(R u21 Z1085 21),(R u37 Z1911 37),(R Z2855 u117 117),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4140,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1154 u151 151),(R u37 Z1972 37),(R u57 Z2923 57)⟩,⟨Z332,Z1320,Z2161,Z3325⟩,⟨(R u108 Z600 108),Z1557,Z2444,Z3706⟩,⟨(R Z957 u17 17),Z1772,Z2766,Z4017⟩⟩,⟨⟨(R u65 Z116 65),Z1192,Z2021,(R u57 Z3111 57)⟩,⟨Z405,(R (R Z1389 u92 92) u123 123),(R u108 Z2253 108),Z3445⟩,⟨(R u14 Z789 14),Z1588,Z2551,Z3823⟩,⟨Z990,(R Z1812 u97 97),Z2796,Z4042⟩⟩,⟨⟨Z154,Z1219,Z2047,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R Z507 u78 78),(R u85 Z1493 85),(R u101 Z2310 101),Z3522⟩,⟨Z896,Z1640,Z2606,Z3910⟩,⟨(R u21 Z1050 21),Z1867,(R Z2830 u53 53),Z4069⟩⟩,⟨⟨Z179,(R u57 Z1251 57),(R Z2086 u33 33),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z542,Z1518,Z2394,Z3642⟩,⟨Z927,Z1732,Z2676,Z3936⟩,⟨(R u85 Z1107 85),(R u101 Z1933 101),Z2862,Z4115⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
