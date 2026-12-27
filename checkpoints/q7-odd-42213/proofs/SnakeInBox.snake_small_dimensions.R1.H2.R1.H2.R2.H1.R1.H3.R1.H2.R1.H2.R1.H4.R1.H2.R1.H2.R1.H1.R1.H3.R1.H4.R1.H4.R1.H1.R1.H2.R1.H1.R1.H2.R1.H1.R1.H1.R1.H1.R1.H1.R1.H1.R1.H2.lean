import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125357211287616) (lf 57349) (lf 57349)) (lf 128105521160357) (lf 118211393167559) (lf 132506789159081)) (node (lf 24740957921293) (lf 62126769446957) (lf 7449731143) (lf 132507192074449)) (node (lf 1237015) (lf 101717107859607) (lf 50583239802948) (lf 3350935)) (node (lf 105563922071696) (lf 8523341879) (lf 745559) (lf 3252619))) (node (node (node (lf 9463472261) (lf 125359358771296) (lf 9463472261) (lf 9463472261)) (lf 3288703013) (lf 44535120437257) (lf 13429788191944442740780)) (node (lf 2951695242168969052172) (lf 132504104607917) (lf 44535388905489) (lf 2056371)) (node (lf 6107144219) (lf 8254906427) (lf 118761685926086) (lf 3211559)) (node (lf 95119098552453) (lf 4362469408) (lf 123709555343520) (lf 1638472))) (node (node (lf 2617434119) (lf 4228259887) (lf 8560262138234951729288) (lf 62129856897103)) (node (lf 5570224147) (lf 12282405043) (lf 123709085573265) (lf 17114816731)) (node (lf 103914654638229) (lf 139100906021021) (lf 1007707) (lf 3227973)) (node (lf 56628540153895) (lf 55531042054213) (lf 128108474179749) (lf 126454307012636))) (node (node (lf 40134925950983) (lf 16040452263) (lf 7315497029) (lf 140203773452463)) (node (lf 46731190509573) (lf 103916265447573) (lf 6107603027) (lf 16980476092)) (node (lf 279240770828025870) (lf 9298023808193998979228) (lf 51132995575837) (lf 3178845)) (node (lf 127005875298439) (lf 954875284611965060) (lf 128108608413863) (lf 131953475846196)))) (node (node (node (node (lf 1106053) (lf 139650862661696) (lf 1106053) (lf 1106053)) (lf 8560118005452542083208) (lf 118210990497927) (lf 1080992018976014504)) (node (lf 95117487743109) (lf 62126769446929) (lf 14027448463) (lf 1085498367919390896)) (node (lf 3691175943) (lf 828762948696850582) (lf 117112149942421) (lf 3326221)) (node (lf 29140078370853) (lf 106115691372719) (lf 1040471) (lf 3342715))) (node (node (node (lf 10000375941) (lf 126459138850916) (lf 10000375941) (lf 10000375941)) (lf 11879686309) (lf 43985364631560) (lf 139104396091597)) (node (lf 6493974569610265067656) (lf 132503030800529) (lf 62128917192777) (lf 137454121795762)) (node (lf 120409073885339) (lf 12685107355) (lf 118211594469526) (lf 3162411)) (node (lf 125905424130181) (lf 106115691323553) (lf 15504023779) (lf 1867876))) (node (node (lf 10134560903) (lf 3154436111) (lf 745549) (lf 69826438291535)) (node (lf 12013707411) (lf 12282388627) (lf 132506252353741) (lf 2072701)) (node (lf 846764701413228684) (lf 106115557073053) (lf 53332555817045) (lf 3227975)) (node (lf 10846928735012546469894) (lf 55531042021381) (lf 1044961022799544484) (lf 100066832859176))) (node (node (lf 9740205138888510980100) (lf 8781505959783715618958) (lf 14027432133) (lf 1080995317645164718)) (node (lf 10182981046450943836164) (lf 828761849185206420) (lf 12470404365078758055954) (lf 17114808558)) (node (lf 6509830173) (lf 69823350956091) (lf 105181121531399715726917660) (lf 3162467)) (node (lf 1384489) (lf 47834058006599) (lf 1044962122311188646) (lf 109963377180726)))) (node (node (node (node (lf 1089541) (lf 117661971955796) (lf 1089541) (lf 1089541)) (lf 483373) (lf 127007486173319) (lf 62129722662957)) (node (lf 112711552835717) (lf 132503030849705) (lf 1071971074416623758) (lf 1007699)) (node (lf 118209782145171) (lf 101717107974313) (lf 117112082825364) (lf 3326229)) (node (lf 55528088969221) (lf 140200551833775) (lf 6510321697) (lf 109960827043856))) (node (node (node (lf 13221666949) (lf 131956831289446) (lf 13221666949) (lf 13221666949)) (lf 11611185293) (lf 119311039013063) (lf 139104127590573)) (node (lf 7674638256168252850312) (lf 1466419) (lf 101553901350691461298487368) (lf 8389615675)) (node (lf 119859250954395) (lf 12550824091) (lf 123709622493385) (lf 3326251)) (node (lf 810742502202318980) (lf 869299194305118384) (lf 59930162520101) (lf 2080894))) (node (node (lf 11208351879) (lf 7449468943) (lf 1794253) (lf 13503584176538181550126)) (node (lf 12013756563) (lf 29140480991253) (lf 132505178546321) (lf 8389607516)) (node (lf 4228128795) (lf 139100905971885) (lf 68725718605853) (lf 3244363)) (node (lf 96218610196615) (lf 117111747322053) (lf 56631493189671) (lf 117659019165736))) (node (node (lf 92918464454789) (lf 62125695688745) (lf 13758931085) (lf 62129856946257)) (node (lf 99516339626117) (lf 34638307680295) (lf 14698602707) (lf 140204511707326)) (node (lf 35736342732817) (lf 4362592303) (lf 794715) (lf 3178861)) (node (lf 26940786647049) (lf 47833655336967) (lf 128108608659657) (lf 125356540198966)))) (node (node (node (node (lf 4630618117) (lf 139652204838996) (lf 4630618117) (lf 4630618117)) (lf 1532077) (lf 1035945575462789254) (lf 68726792429613)) (node (lf 113811198713999) (lf 106114751766697) (lf 62128917192783) (lf 679987)) (node (lf 117659959222418) (lf 105565532897448) (lf 47834259308566) (lf 3227941)) (node (lf 10773132750418941878276) (lf 1581121) (lf 123709555343520) (lf 1376296))) (node (node (node (lf 1543577607) (lf 139654083887216) (lf 1543577607) (lf 1543577607)) (lf 15906218125) (lf 128107668906121) (lf 1135039063399170220)) (node (lf 1812111379) (lf 3959873587) (lf 123709085573321) (lf 13946306041455445753914)) (node (lf 144131132739452940) (lf 106115557187741) (lf 1794139) (lf 3326257)) (node (lf 30239724216359) (lf 869298094524989600) (lf 55531914428452) (lf 116558702215196))) (node (node (lf 13356032135) (lf 11879702671) (lf 5436448837) (lf 140203907735759)) (node (lf 29139004465171) (lf 29140413874196) (lf 8855446076609906933904) (lf 16980590828)) (node (lf 516129) (lf 9298023808194401697964) (lf 68725987057741) (lf 3178833)) (node (lf 127004935774343) (lf 125907571875973) (lf 56631426072614) (lf 105565196386356))) (node (node (lf 900799099506311300) (lf 35737416605737) (lf 5436465223) (lf 62129789829200)) (node (lf 810733704834072708) (lf 30239925518358) (lf 1744981) (lf 3227907)) (node (lf 106113677893777) (lf 69823216705591) (lf 8523620431) (lf 3211631)) (node (lf 26391030824968) (lf 56630687883271) (lf 128108608430249) (lf 109964048269376))))) (node (node (node (node (node (lf 155653) (lf 126456722931776) (lf 155653) (lf 155653)) (lf 6789194545579406164104) (lf 127007486189767) (lf 1080992019110461640)) (node (lf 42333143965709) (lf 35737416572945) (lf 909391) (lf 1085498367919587536)) (node (lf 3691175955) (lf 105015642742935) (lf 50583239802900) (lf 3178761)) (node (lf 123156108116112) (lf 8523341871) (lf 1040475) (lf 3187075))) (node (node (node (lf 10000343173) (lf 131956428636256) (lf 10000343173) (lf 10000343173)) (lf 7315267629) (lf 43985364631620) (lf 139104396091621)) (node (lf 88520417992841) (lf 132503030833297) (lf 62128917192781) (lf 1859795)) (node (lf 10404369013426366930962) (lf 3959840795) (lf 118761685926038) (lf 3227943)) (node (lf 125905692598437) (lf 106115691421881) (lf 1859683) (lf 1736788))) (node (node (lf 4764917767) (lf 3288719375) (lf 8560262142083443769480) (lf 62129856897071)) (node (lf 3025491222364862709779) (lf 12550840499) (lf 123709085556937) (lf 17114816699)) (node (lf 6936696433977169445004) (lf 106115557138605) (lf 14698569883) (lf 3293509)) (node (lf 56627600613383) (lf 46734143692805) (lf 130307497435301) (lf 131951865233436))) (node (node (lf 40134925950981) (lf 12819226767) (lf 5167947789) (lf 131407143362735)) (node (lf 46732801187861) (lf 101716973625493) (lf 5704933395) (lf 2089087)) (node (lf 1318945) (lf 1564735) (lf 68725718556701) (lf 3277149)) (node (lf 819750800968704134) (lf 1026932878649892996) (lf 131407143297191) (lf 138550545711156)))) (node (node (node (node (lf 1204357) (lf 123158724870216) (lf 1204357) (lf 1204357)) (lf 8560118009301034123400) (lf 127007083520135) (lf 1941613)) (node (lf 95118293082253) (lf 91882494582086001678942224) (lf 16040714439) (lf 1085498367650955440)) (node (lf 5838659591) (lf 855785096552431766) (lf 118761551708356) (lf 3178773)) (node (lf 55528357437477) (lf 140200686117047) (lf 1040463) (lf 1179664))) (node (node (node (lf 11074117765) (lf 131956697071716) (lf 11074117765) (lf 11074117765)) (lf 12685025453) (lf 43985364615176) (lf 139104396091565)) (node (lf 7674566190327676371080) (lf 132504104607889) (lf 53331750363153) (lf 2056315)) (node (lf 120409073868947) (lf 16845873339) (lf 123709622509781) (lf 3195179)) (node (lf 125906229502117) (lf 106115557171361) (lf 15436906723) (lf 1884262))) (node (node (lf 11208302727) (lf 7449468967) (lf 745551) (lf 69826438291503)) (node (lf 14161191059) (lf 12550824083) (lf 123709085556881) (lf 68727732019293)) (node (lf 846763051944411276) (lf 139101174472877) (lf 68725987057755) (lf 3342663)) (node (lf 10847144907794660253702) (lf 11953868503918762827780) (lf 1062975421309026468) (lf 105564391079976))) (node (node (lf 92918464454791) (lf 1450033) (lf 15906513101) (lf 1144046262788145326)) (node (lf 99516339626131) (lf 846776247694688404) (lf 14430150867) (lf 140204511707326)) (node (lf 4362346513) (lf 35738356211759) (lf 105181121517887267174711324) (lf 3228003)) (node (lf 26940786663461) (lf 56630151028807) (lf 1071984270166769830) (lf 116560447045686)))) (node (node (node (node (lf 1409359877) (lf 123159530176596) (lf 1409359877) (lf 1409359877)) (lf 483375) (lf 127008023044231) (lf 68727060930637)) (node (lf 112711552966797) (lf 106114751783057) (lf 1712209) (lf 1007667)) (node (lf 118209782145159) (lf 106115288719529) (lf 118761551593620) (lf 3326235)) (node (lf 29140078338053) (lf 864796144299327662) (lf 53332488618016) (lf 123154966773776))) (node (node (node (lf 13221798021) (lf 138553901154406) (lf 13221798021) (lf 13221798021)) (lf 15906218149) (lf 119310502125705) (lf 130307497500845)) (node (lf 7674638256168252833928) (lf 3691421747) (lf 101553310987325458780586000) (lf 8523833435)) (node (lf 119859250946194) (lf 16845856923) (lf 119311374647496) (lf 3178801)) (node (lf 1026915284316102788) (lf 869299194305118368) (lf 59930162274341) (lf 92369446043676))) (node (node (lf 13355835527) (lf 4058562945784431820814) (lf 1794255) (lf 140203907735783)) (node (lf 14161240211) (lf 3557179428) (lf 132506252353681) (lf 68727664902236)) (node (lf 270363) (lf 139100905971869) (lf 53332555767885) (lf 3260747)) (node (lf 127005338443943) (lf 125907840344261) (lf 61029808136231) (lf 138549740404776))) (node (node (lf 110510650499205) (lf 35737416622097) (lf 15906480269) (lf 62129856946225)) (node (lf 117108525670533) (lf 34638307581975) (lf 14430134419) (lf 3162371)) (node (lf 53330676293661) (lf 69823350956079) (lf 6510272591) (lf 3244397)) (node (lf 26391030841380) (lf 56629748359175) (lf 128108608659625) (lf 126456051843126)))) (node (node (node (node (lf 2483200005) (lf 123159664394326) (lf 2483200005) (lf 2483200005)) (lf 1532079) (lf 1646665) (lf 68726792233005)) (node (lf 113261375783055) (lf 97318390276241) (lf 53331750412305) (lf 67076786634802)) (node (lf 117659959222406) (lf 105565532881064) (lf 119311441748167) (lf 3260709)) (node (lf 10773348923201055662084) (lf 4362584112) (lf 15101264032) (lf 1474612))) (node (node (node (lf 2617319431) (lf 139654889193596) (lf 2617319431) (lf 2617319431)) (lf 8707709976289488437388) (lf 8560262142083443769540) (lf 1135037413527748780)) (node (lf 3422724115) (lf 3691405331) (lf 132505178595529) (lf 17114833147)) (node (lf 414348759850500108) (lf 139101174472891) (lf 761947) (lf 3309875)) (node (lf 25841275035655) (lf 1613893) (lf 59380406452260) (lf 117658213859356))) (node (node (lf 7305658333200028598407) (lf 16040468655) (lf 6241787981) (lf 140203907735727)) (node (lf 46731190509587) (lf 3557064724) (lf 8855446076609772716176) (lf 139105000063164)) (node (lf 221207) (lf 9298023808194401697948) (lf 53332555702301) (lf 3211601)) (node (lf 100617059360903) (lf 125908377247941) (lf 60480052314150) (lf 117659824472116))) (node (node (lf 900812293645844612) (lf 26941055115281) (lf 663631) (lf 62129789829168)) (node (lf 954848892909928580) (lf 34088551759894) (lf 51132995625029) (lf 3252619)) (node (lf 123705863938193) (lf 8523341883) (lf 794703) (lf 3285391)) (node (lf 101716705222823) (lf 12027664488512367419398) (lf 132506789388489) (lf 116561118134336))))) (node (node (node (node (node (lf 155655) (lf 131954281152576) (lf 155655) (lf 155655)) (lf 8560118009301034123428) (lf 113812943986823) (lf 1049465172316979368)) (node (lf 9887797121271134789636) (lf 62126769446953) (lf 14027448519) (lf 1085498367919587504)) (node (lf 5838659603) (lf 855785096552530086) (lf 46734747664404) (lf 3227913)) (node (lf 123158188531868) (lf 106115691405495) (lf 8523538511) (lf 3219847))) (node (node (node (lf 11074084997) (lf 138553498501216) (lf 11074084997) (lf 11074084997)) (lf 7315234853) (lf 360328107062231048) (lf 132507057823949)) (node (lf 114910844559501) (lf 106114751733905) (lf 53331750395921) (lf 1859763)) (node (lf 102814874558611) (lf 549473243359494170) (lf 972895731106496662) (lf 3309863)) (node (lf 99517145063557) (lf 106115691421873) (lf 6913040483) (lf 1753174))) (node (node (lf 4765048839) (lf 7449485359) (lf 8560262142083443753096) (lf 69826572574799)) (node (lf 10134659219) (lf 12148170899) (lf 132505178579145) (lf 16846119099)) (node (lf 720662262378037388) (lf 106115557138589) (lf 16846119067) (lf 3342661)) (node (lf 56628540203047) (lf 55530236715013) (lf 1062977070778040516) (lf 138548935098396))) (node (node (lf 40134926016521) (lf 16040583343) (lf 7315628109) (lf 140203773255855)) (node (lf 46732801122309) (lf 846777897163571364) (lf 6107619411) (lf 69827176546366)) (node (lf 2214830097) (lf 35738356244535) (lf 68725718491165) (lf 3342685)) (node (lf 1035923583082487942) (lf 1026937276964839556) (lf 1071984270166999238) (lf 139650057355316)))) (node (node (node (node (lf 1204359) (lf 131954818023496) (lf 1204359) (lf 1204359)) (lf 8560118009301034107016) (lf 127008023109831) (lf 68727060930661)) (node (lf 112710479126669) (lf 91882494649641645491191824) (lf 13893165199) (lf 1085497268139327664)) (node (lf 5838921751) (lf 855784546461073558) (lf 118761551708308) (lf 3227925)) (node (lf 29139809902597) (lf 140200686117039) (lf 1843297) (lf 85771570872336))) (node (node (node (lf 13221601413) (lf 138553766936676) (lf 13221601413) (lf 13221601413)) (lf 15906250925) (lf 114912455614661) (lf 132507057627309)) (node (lf 7674638247921714299016) (lf 8855301943827497320616) (lf 62127843385361) (lf 8523849851)) (node (lf 102265051635858) (lf 12819325083) (lf 119311441764553) (lf 3244331)) (node (lf 125905692565637) (lf 106115557105825) (lf 1876069) (lf 1966192))) (node (node (lf 13355786375) (lf 4228243471) (lf 181425459019852) (lf 13503521126143398363182)) (node (lf 10403111059) (lf 837769598330101906) (lf 132506252353737) (lf 68727664902236)) (node (lf 846764701413179532) (lf 139101174472861) (lf 68725718605909) (lf 3162443)) (node (lf 10847144912193109417990) (lf 11953940561512800755716) (lf 1062977070777794724) (lf 109962437656616))) (node (node (lf 110510650499207) (lf 35737416622121) (lf 14027432077) (lf 1144045712428351662)) (node (lf 117108525670547) (lf 846777897163456660) (lf 14698586323) (lf 17114808510)) (node (lf 6509830161) (lf 4362592311) (lf 6510305367) (lf 3309923)) (node (lf 22542605918217) (lf 43435608825863) (lf 1071983720075411622) (lf 117659958689846)))) (node (node (node (node (lf 2483101701) (lf 131955623329876) (lf 2483101701) (lf 2483101701)) (lf 163831125229612) (lf 963883583378350214) (lf 68727060930605)) (node (lf 918828891648401540) (lf 132504104607919) (lf 53331750412361) (lf 811091)) (node (lf 100065692762246) (lf 106115288703145) (lf 1761367) (lf 3326241)) (node (lf 55528894341157) (lf 1144019871287689390) (lf 123709622460577) (lf 126453501706256))) (node (node (node (lf 7231862348606289805445) (lf 139653412798566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12684992653) (lf 119311039013061) (lf 139104127393965)) (node (lf 1204243) (lf 3959857203) (lf 101553901283135817486237712) (lf 8523833403)) (node (lf 1286173) (lf 9224227824150620029082) (lf 123159866687688) (lf 3211569)) (node (lf 1026919682631049348) (lf 869299194305052832) (lf 59380406698052) (lf 100066027552796))) (node (node (lf 11208417415) (lf 11879702695) (lf 14631420108) (lf 132507192058063)) (node (lf 7748434236364146507923) (lf 3557179412) (lf 8855446076609906966728) (lf 8389492828)) (node (lf 4228128791) (lf 139100905906333) (lf 68725987057749) (lf 3293515)) (node (lf 100616656707719) (lf 125908377215173) (lf 60480052543558) (lf 139649252048936))) (node (node (lf 110512261111941) (lf 62126769446959) (lf 1062963875027648652) (lf 62129856716849)) (node (lf 117110136348821) (lf 34088551858214) (lf 14698569875) (lf 3187075)) (node (lf 53330676293649) (lf 8523358271) (lf 8523620439) (lf 3309933)) (node (lf 22542538801160) (lf 56630687948871) (lf 132506789404873) (lf 131953610063926)))) (node (node (node (node (lf 4630683653) (lf 138552827412566) (lf 4630683653) (lf 4630683653)) (lf 12483674284) (lf 40136939708425) (lf 13429734148748914294828)) (node (lf 113261375774854) (lf 132503030833321) (lf 53331750395977) (lf 2056419)) (node (lf 1946378259) (lf 1531963) (lf 119311441649815) (lf 3309861)) (node (lf 10773348927599370608644) (lf 4362584096) (lf 15101198496) (lf 1490998))) (node (node (lf 4764803079) (lf 1433647) (lf 7969930299079227113608) (lf 1957999)) (node (lf 5570207763) (lf 3959840787) (lf 114912858284177) (lf 16980599003)) (node (lf 88521223397525) (lf 103916399665309) (lf 8255152219) (lf 3350935)) (node (lf 56628003282983) (lf 46734412161093) (lf 130307766132933) (lf 123155772080156))) (node (node (lf 1122313) (lf 12819226791) (lf 7315529805) (lf 132507191861423)) (node (lf 46732801122323) (lf 101716973740181) (lf 1728595) (lf 16980590780)) (node (lf 516119) (lf 9298023808194401632412) (lf 68725987057693) (lf 3293521)) (node (lf 127005875364007) (lf 125907840311429) (lf 131407277777095) (lf 125356405981236))) (node (node (lf 900812294115631238) (lf 62125695672361) (lf 7449747535) (lf 62129789599792)) (node (lf 954862087519248530) (lf 105015777091751) (lf 51132995624981) (lf 3293443)) (node (lf 123708011454621) (lf 4228309039) (lf 1040481) (lf 3309935)) (node (lf 101716705222821) (lf 12027736546106405347334) (lf 132506789388457) (lf 117660629778496))))) (node (node (node (node (node (lf 141838207991812) (lf 138551351017536) (lf 141838207991812) (lf 141838207991812)) (lf 8560081976655523119240) (lf 127008023060679) (lf 1080992019110232232)) (node (lf 86321394720901) (lf 62125695639569) (lf 16040730831) (lf 8892402629997261095088)) (node (lf 47832446984211) (lf 855785096552530070) (lf 50583239688212) (lf 3326217)) (node (lf 1351717) (lf 140200686117051) (lf 712783) (lf 3309947))) (node (node (node (lf 13221568645) (lf 139653010145376) (lf 13221568645) (lf 13221568645)) (lf 486415151055273996) (lf 40136872591368) (lf 132507057823917)) (node (lf 97317584773257) (lf 132504104607913) (lf 62127843418129) (lf 1728691)) (node (lf 120407060603027) (lf 12819341499) (lf 118761685827734) (lf 3326247)) (node (lf 125906229469349) (lf 106115691421857) (lf 194620404039779) (lf 1835104))) (node (node (lf 9597689991) (lf 4228243495) (lf 647245) (lf 69826572574767)) (node (lf 10403094675) (lf 12550856883) (lf 114912724066449) (lf 1144052860663316666)) (node (lf 846764701413228692) (lf 139101174472885) (lf 137453652033690) (lf 3211591)) (node (lf 56628540137479) (lf 55531042086981) (lf 1062977070778040484) (lf 139648446742556))) (node (node (lf 9740061023700435124228) (lf 16040452239) (lf 3984911095072614285324) (lf 1144046262788341966)) (node (lf 10182836931262867980292) (lf 846777897163571348) (lf 5839151123) (lf 140204578824383)) (node (lf 4362346525) (lf 4362592315) (lf 105180088500219139439820828) (lf 3318163)) (node (lf 1035927981531652230) (lf 1630279) (lf 1071984270166999206) (lf 105565330604086)))) (node (node (node (node (lf 9798992004) (lf 138551887888456) (lf 9798992004) (lf 9798992004)) (lf 385069) (lf 118211393151111) (lf 62129722662989)) (node (lf 112710479093893) (lf 106114751783081) (lf 16040714383) (lf 1007715)) (node (lf 47832446984199) (lf 106115288719541) (lf 972894631594852500) (lf 3277077)) (node (lf 55528894308389) (lf 140200551866551) (lf 6510321745) (lf 92368640737296))) (node (node (node (lf 11074183301) (lf 139653278580836) (lf 11074183301) (lf 11074183301)) (lf 12684992677) (lf 119310502125765) (lf 139104127590605)) (node (lf 7674638256168252850316) (lf 8855234388183685070992) (lf 62128917192721) (lf 8389615707)) (node (lf 119857237680274) (lf 16845889723) (lf 123709622509769) (lf 3309867)) (node (lf 125906229436549) (lf 7121298999747529801888) (lf 59930162520133) (lf 2064508))) (node (node (lf 10134610055) (lf 7449600047) (lf 1695949) (lf 13503584177088541343790)) (node (lf 14161207443) (lf 1482805) (lf 123709085524113) (lf 8389607532)) (node (lf 2214813719) (lf 103915996946589) (lf 51133398294557) (lf 3195211)) (node (lf 100617059377319) (lf 11953940565911115702276) (lf 1892455) (lf 116559507521576))) (node (node (lf 110512261111943) (lf 26941189333009) (lf 15906480325) (lf 1974385)) (node (lf 117110136283283) (lf 1499191) (lf 14295916691) (lf 17114710206)) (node (lf 6510092321) (lf 69823350956087) (lf 8523620443) (lf 3342691)) (node (lf 26940786663433) (lf 56630687899719) (lf 132506789404901) (lf 123157516910646)))) (node (node (node (node (lf 4630585349) (lf 138552693194836) (lf 4630585349) (lf 4630585349)) (lf 1433773) (lf 1035941177416278150) (lf 68726792429645)) (node (lf 113809185431687) (lf 132503030849681) (lf 62127843434569) (lf 811059)) (node (lf 117657878806662) (lf 101717040857256) (lf 5839052823) (lf 3178789)) (node (lf 55528894275589) (lf 1144019321196298414) (lf 15101264080) (lf 1277980))) (node (node (node (lf 1105927) (lf 138554572243056) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 119310502109321) (lf 1080994217999302828)) (node (lf 1543675923) (lf 3557187603) (lf 101553901350691461298487312) (lf 8255135803)) (node (lf 51129505521685) (lf 106115557187765) (lf 123159866671304) (lf 3244337)) (node (lf 1368103) (lf 869299194036617376) (lf 59380406698020) (lf 109961632350236))) (node (node (lf 13355901063) (lf 12819243183) (lf 1679437) (lf 132507192058031)) (node (lf 1220629) (lf 29140413874196) (lf 8855378520966094717072) (lf 139105067180221)) (node (lf 270359) (lf 7084401006900703232156) (lf 53332555767837) (lf 3342667)) (node (lf 127005875314855) (lf 117111478853765) (lf 60480052543526) (lf 100067638165556))) (node (node (lf 110512261177481) (lf 62125695688721) (lf 1695823) (lf 62129722499121)) (node (lf 117110136283269) (lf 34088551858198) (lf 981902380739747986) (lf 3195139)) (node (lf 10625756967207516209168) (lf 4228341815) (lf 794711) (lf 3342701)) (node (lf 26391030841352) (lf 56630151012359) (lf 132506789404841) (lf 138550679928886)))) (node (node (node (node (lf 4630814725) (lf 139652339056726) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 44535120453641) (lf 13429788193594314162220)) (node (lf 26940249612297) (lf 106114751766673) (lf 62127843418185) (lf 2056403)) (node (lf 3959660571) (lf 4228341787) (lf 118211661586583) (lf 3326245)) (node (lf 99517413531813) (lf 35738289045536) (lf 123709555343520) (lf 1572928))) (node (node (lf 4764852231) (lf 3288719399) (lf 8560226109437932765320) (lf 69826572574823)) (node (lf 3422740499) (lf 11289668611578937106450) (lf 132506252353743) (lf 16980598971)) (node (lf 103914654638235) (lf 139100906021045) (lf 745555) (lf 3178821)) (node (lf 30239321546759) (lf 55530505183301) (lf 130307766132901) (lf 125354795368476))) (node (node (lf 40133315338247) (lf 11745419407) (lf 6241755205) (lf 140203773452495)) (node (lf 29139004465157) (lf 103916265447589) (lf 5839167571) (lf 139105000063164)) (node (lf 516111) (lf 9298010295745849426076) (lf 68725718556749) (lf 3227987)) (node (lf 127005338427527) (lf 125908377182341) (lf 131407277777063) (lf 126455917625396))) (node (node (lf 900812294115631236) (lf 35737416605713) (lf 647239) (lf 62129655382064)) (node (lf 954862087519248516) (lf 105015777091735) (lf 51132995510293) (lf 3326211)) (node (lf 123708011454609) (lf 69823216672815) (lf 8523571287) (lf 3342703)) (node (lf 101716168319113) (lf 12027736550504854511622) (lf 128108474212521) (lf 123158187999296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x59c41ec36d0739 0x21061608306907f 0x210e07881a505d9 0x211611782310285) (w 0x211e36686910a01 0xe1e1c3838d0439 0x21262ec869705f1 0x1b92425c6a50bcd)) (q (w 0x1a7c374484d8c7e 0x188c01883e2909f 0x1af436c850b0a1a 0x31c096485189da) (w 0xca4099413d827a 0xbda429c145029a 0xacc17b48558d26 0x1b6242cc10d10af))) (q (q (w 0x137c281485b8d76 0x217e35686d090bb 0x149a430c10d0a31 0xf5c28748638802) (w 0x216c3d7486581ee 0x188c3d448678f62 0x21ae2d285d490d3 0x216a436c6bb0db9)) (q (w 0x21a4433486f8c46 0x1d3a433c7af0f5a 0xd1c43648698f0a 0x21ce3d787b110e3) (w 0xd4436e48758f3e 0xc4c3cf48778d76 0x17a243cc79d0f32 0x21f6203887b83ae)))) (q (q (q (w 0x1e6243fc4070bd1 0x1eac3d287a110fa 0x1e843cc85f90f3a 0x101c292487d8f56) (w 0x220e15982d69103 0x22163cc83150f3d 0x1b92443c3d10a15 0x1aec36d48898d5a)) (q (w 0x223635f83349117 0x220a447c2990439 0xbd2448c0150026 0x144a126c24d0492) (w 0xd8c1cf489387a2 0x225e31186e0912b 0x113439787670ea9 0x196c10e4899842a))) (q (q (w 0x22760ea83089137 0x3bc44fc2c505cd 0x228e204800e9143 0x1b72452c19f05d9) (w 0x1c0439848a7868e 0x13ac2864731842a 0x22ae26f85049153 0x1b72456c6970b71)) (q (w 0x1afc10e48af86a6 0x110423484429163 0x8a6114821c9167 0x144a45ac6290dc1) (w 0x3a1e8c3d101da 0x75c2f548b78592 0x22ee1a982e69173 0x87245ec1cf0615))))) (q (q (q (q (w 0x18343d448bf871e 0x230e2d285b89183 0x151a462c6a70611 0x1a6428248c78d7a) (w 0x1cbe39782149193 0x49e27a81270a8d 0x232e2d2863f0ba9 0x82a45dc2c11175)) (q (w 0x1b42466c601054e 0x183436a48cf8aba 0x234e04380a891a3 0x1bc246ac1630741) (w 0xdbc17a48d78d3e 0x236e1ea85c891b3 0x1de246ec6c50d51 0x1934434c44d10d2))) (q (q (w 0x23861dd842291bf 0x1ba2471c375073d 0x1943c548e58d76 0x23a63c086f891cf) (w 0x18e2475c0070e5a 0x23b62e285c90466 0x23be19f83510439 0x113400388e90ea1)) (q (w 0x23c615982d291d3 0x16da479c7810ea1 0x18bc2e248f58d1e 0x23e631785c691ef) (w 0x2aa47dc2b305e9 0xd5410e48fd811a 0x1c0437f48ff8682 0x1c0616280d48dff)))) (q (q (q (w 0x1404480c6950b69 0x241616386a89207 0x7ca44fc0eb113d 0xb1c10e4907831e) (w 0x242e35686cc9213 0x140a486c6bd0d51 0x16e2487c55701c6 0xe141d94911831e)) (q (w 0x1a2c11686829227 0x245e341863b122b 0x1b3a48cc6c30439 0xf04280491b8c2a) (w 0x247e30586cc923b 0x1be637d86f9000d 0x1bee12e82550761 0x248612e82550769))) (q (q (w 0x1a14345846b0c75 0x249627888dc9247 0x1fa2493c7310efd 0x1b32494c7f10782) (w 0x9ac1cf492b88c2 0x7744848306925b 0x24c616082e4925f 0x10a2499c1d30439)) (q (w 0x23ac10a49358952 0x24de0d5893091d7 0x24e6368869305a9 0x85249dc4a90845) (w 0x1a5c17a472d8e5a 0x24fe1b186f0927b 0x250628186910d99 0x11324a1c68f0b69)))))) (q (q (q (q (q (w 0xcdc10e47518ea2 0xd3c19e821c928b 0x252634886d0928f 0x18cc2e3494b8a02) (w 0x253e46482d6929b 0xb324a8c22f05cd 0x18c42e3495381a2 0x255e1dd850492ab)) (q (w 0x1a4acc5530a01 0xcd2379c6f50de6 0xdb417d46f5858e 0x257635d86ea92b7) (w 0xd5a4afc36305f5 0xacc17c4961846e 0x25961ef85c892c7 0xd724b3c6990a31))) (q (q (w 0x1b324b4c2370656 0x22c057496b8c1a 0x25be34986d092db 0x14424b8c3df0a25) (w 0x1aa24b9c2d501ae 0x1f2a4bac4ef0592 0x13523e5c7e703ae 0x25de05880a908da)) (q (w 0x23ea4bcc0e305a9 0x13ac291497b86da 0xccc19886a892fb 0xd66194835892ff) (w 0xd824a2c3431289 0x16721adc35b0432 0xeec289436182c6 0x260e01284449303)))) (q (q (q (w 0x1b424c2c4eb0a1d 0x1a5c2db49878ac6 0x1a124c5c2d71313 0x2724c6c68b08d6) (w 0x1a542ea498f84be 0xa4c4a249918a32 0xe1a4c9c3b70766 0x26561d983b9053e)) (q (w 0x22624cbc5630a05 0xe52090c11f0242 0x8724ccc2170432 0x45a4cdc3850712) (w 0x5324cec00b0012 0x198410e499f8116 0x96c11582ae9343 0xd724d1c3b70766))) (q (q (w 0x18fc33e49a5864e 0x26a62788520934f 0x26ae08884f30a49 0x8724d6c38b0dd9) (w 0x172a4d7c3390692 0x16942eb49b18776 0x26d635689869367 0xc224dbc17d0771)) (q (w 0x19aa4dcc05700b2 0x192c44c49bb8916 0x1a542ec49bd8c92 0x27062d485e6937f) (w 0x26ba4e1c295076d 0x27161db83b90712 0xa5410e89af1225 0x1752489c9c50542))))) (q (q (q (q (w 0x130c2d049c78d1e 0x272e30686ce9393 0x1ba24e6c3e70bd9 0x18342dd49cf8c7a) (w 0x274e256842a93a3 0x9541db49d580ca 0x27660ee830493af 0x276e2d283ef0bb1)) (q (w 0x14624eec63d0ba9 0xe1410e49bf937e 0x27861c5830493bf 0xbb24f1c52b12f9) (w 0x21724f2c023004a 0x1540f149e78ac6 0x1b6a4f4c25d0606 0xfbc28c49eb8c46))) (q (q (w 0x8a612b822893db 0x1baa4f7c04d0bd1 0x27ce2f689f18d3a 0xba24fac6a505c9) (w 0x96c37549f78d4a 0x17ec266868a93f3 0x1bfe37f800693f7 0x19fa4fec0650855)) (q (w 0x275c18249ff895a 0x78418449d78712 0x280e1c489449403 0xe52502c3ef0bb5) (w 0xe4445f4a07864e 0x28260d782e8917f 0x1bac505c2610609 0xc22506c6bb0722)))) (q (q (q (w 0x283e160884104ba 0x281a508c6bf043a 0x110a503c841141e 0x25441744a138816) (w 0x285631f867a92a3 0x53250bc63d0de1 0x16942ec4a198056 0xb0450382e69437)) (q (w 0x287611986e0940f 0x287e3c582870f59 0x23ba510c38b1081 0x1baa506c2c1141a) (w 0x17d42214a239232 0x1440544a25899a 0x3408c4a278096 0x2407d41198236))) (q (q (w 0x12b43c5411b801a 0x18941e985c49453 0xd2c19d821c9457 0x28be0718996945b) (w 0xd7e10b821b06bd 0x171a518c5a90bc9 0x102c5124a33845a 0x1bb432d8918944b)) (q (w 0xd8c3764a358dde 0x28de34986ab05ee 0xf3422688f30e81 0x28e6306861311e7) (w 0x28ee1a182a10771 0x1b6451ec69d0b95 0xac11881b2947f 0x263e028898e9483))))))) (q (q (q (q (q (q (w 0x254a431c52f10c5 0x1b5c4b443318662 0x25a61878a2092a7 0x1a4adc10d12b5) (w 0x1bdc00346fd8dfa 0x1bde3948214800f 0xafa10ac72b0429 0x1d3422642bf8e76)) (q (w 0x1cae3a7844c8e53 0x113239dc7530899 0x1d5c226474d8eaa 0x13a63af84e8889b) (w 0x169a3a7c76b0b4d 0x1db42d347538ede 0x169e3b485a68eab 0x1ae23abc7890d71))) (q (q (w 0x1e0c37b46b98f0e 0x1ca63c187288def 0x1a2d3c7830b4d 0x1e1410a40078f0a) (w 0x1cae3c2872a842b 0x1c32382c7810e09 0x1e0438c470d8f02 0x1c8e3c087228e33)) (q (w 0x1d223a0c7810e81 0x1e0427447498f02 0x1d3e3c0874e89d3 0x1cea38dc77b0e35) (w 0x1d9c3a1473b8ef6 0x1d763b3875c8e87 0x1d3237ec7670df9 0x1cf438f474d8ece)))) (q (q (q (w 0x1c4e39e87128e3f 0x1c1a393c73d0e4d 0x1cf438847078e7a 0x1c2639e87088e23) (w 0x1ce238ac73d0e29 0x24bc18547398e7a 0x1d7e22888508e7b 0x21623b3c18f1315)) (q (w 0x22b4169476986da 0xf5c007476b831e 0xadc15a88ea8edb 0x1dee08682f68edf) (w 0x1324341478186da 0x8dc36e47838c4a 0xb9a3c3c6370f0b 0x1a84361895106ba))) (q (q (w 0x214615982d48f13 0xe72456c8bf060d 0x9941c9492f86ea 0x262e35d88e50dda) (w 0xefc04184a108cd 0x1d32041c6170aca 0xe7a233c5870b02 0x1e1c36c44a18512)) (q (w 0x288625f85968f0f 0x277a521c18f05a5 0xee41d98293053e 0x29161c483b693bf) (w 0x291e4ef8a2d0526 0x290a524c3bb0a21 0xb92525c9cb0d26 0x1cfc1e54a4d805e))))) (q (q (q (q (w 0x16dc34786cc949f 0x138c27088e894a3 0x2956254842a94a7 0xb5252bc4a30b25) (w 0x8b44584a599192 0x23aa458c6e10dba 0x1bb252dc1bd0386 0x18f433d4a5d8d76)) (q (w 0xbc11981b294bf 0x1b7435082e505ce 0xa4c10e4a618dc2 0x128c2264a63853e) (w 0x3ac0074a658932 0x29a6307867894cf 0x26ca535c69f0a49 0xa141d04a6d8382))) (q (q (w 0x1d343ba862094df 0x29ce15d82f694e3 0x299253ac5af0d35 0x15242804a778ae2) (w 0x29ee0e681f294f3 0x1b7253ec30f1261 0x154c52b4a7f8d7e 0x2a0e1b6839e9503)) (q (w 0x1432542c1c10bb1 0x10042904a8781ea 0x2a2e07b850c9513 0x2ca546c1bf05f1) (w 0xc1a547c08700e6 0x18fc33c4a91861e 0x2a5630685b49527 0x164a54bc6ad1395)))) (q (q (q (w 0xb41f14a7794ee 0x3d40a6851108e2 0x2a6e15c869a9533 0x1b4254ec371073d) (w 0x6f42eb4a9f8d62 0x9143724aa18c86 0xb0418c4aa38482 0x187a552c2ed05d6)) (q (w 0x1cca553c7290ee2 0x1d62399c28d0dee 0x2aae25a8aa98e52 0x187a556c4070a41) (w 0x1bfc3a2461f8446 0xb9a1e5c01d0796 0x148a557c2c1061e 0x28d2558c4eb0a5a))) (q (q (w 0xc3c1c583b10686 0x44c088800e9567 0x90411f82fa956b 0x2ae612082f4956f) (w 0x2aee30b83c71205 0x185c22c89430d99 0x2afe02185d8957b 0x2b06122823f1365)) (q (w 0x16da561c6531065 0x120c2ea4ac58b4a 0x2b261a38aae958f 0xbd255fc041157d) (w 0x194c3454acb86c6 0x2b3e2d285b4959b 0x2b4618783471261 0x2b4e22f84650b75)))))) (q (q (q (q (q (w 0xbac56ac6a10db9 0x1dda56cc34715af 0x187e30f8adb8e62 0x1bba56ec4650b69) (w 0x101c2f24adf8ca6 0x2b8e2d28abe95c3 0x1b62572c4eb0a21 0x18642dd4ae78c16)) (q (w 0x2bae30c86ce95d3 0x1a6a576c3690739 0x1b3a2d8c6cb0b62 0xb045484aef9286) (w 0x2bc6019800e9523 0x582579c3670739 0x2baa121c2410486 0xc3257ac61911ea))) (q (q (w 0x6c0fa4af783ba 0x2bee11186d495f3 0x144257ec0f7001d 0x240a57fc4eb01ea) (w 0x149a580c45908ba 0x2c160808b0387ce 0x2392583c6b50dc9 0x18ac4454b098cb2)) (q (w 0x11744234b0b86a2 0x1dd430e4b0d88b2 0x1dfc3264b0f8e9a 0x1bc44f485289623) (w 0x2c5635786d09627 0x2c5e13682790e5d 0x2c6632b81dd0bcd 0xe2c55982a11469)))) (q (q (q (w 0x2c6e04e80ac9567 0x194c29486a30bc9 0x148a58ec5f5080e 0x44c2924b1f8a6e) (w 0x22fc3764b218812 0x2c2e35d8b0b1647 0x28d2592c6bf0dbd 0xe1c5114b27870e)) (q (w 0x2aba594c2a1052a 0x1762595c34501ea 0x7042d28a6d0902 0x17d4329898c965b) (w 0x2ab2597c6531652 0x110a556c52d09d6 0x138453c4b31880e 0x2cce328867a94f3))) (q (q (w 0x1bc259ac60d0cfd 0xa5410e4b378916 0x1a841744b398542 0x2cf61f385289677) (w 0x15543fb4b3f8202 0x155430689029683 0x2d1620084549687 0x50e1758a410285)) (q (w 0x219214bc297015d 0x1abc3664b4789d6 0x22cc1f284409693 0x2bf60778afc9167) (w 0x2d2e22180270875 0x143a5a6c3e50875 0x29341734b4f81de 0x2d461328668949b))))) (q (q (q (q (w 0xbea5a9ca5d11ca 0x149a5aac5270202 0x3a5abc4090226 0x196448b4b5989e6) (w 0x2d6e046814c922f 0xb9a5aec62910b5 0xbaa5afc0f5128e 0x19aa520ca410d4e)) (q (w 0x11fc2114b61890e 0x1b4224ac49516c7 0x9cc54e4b658d56 0xdb455b839e953b) (w 0x2b1e1f58ac696cf 0x2da61df86170b69 0xfea5b5c46f07c5 0x1d0c3ba4b6d808a))) (q (q (w 0xbd25b7c61d079a 0xbe25b8c36b038a 0x11e42ea4b73838e 0x1de4327447988fa) (w 0x2c401080ae96eb 0x2de60e7830496ef 0x1a3c378863d0bad 0x105a5bdc6d10d56)) (q (w 0x2dfe2ee8b7d8916 0xe725c0c0cd0265 0x4041854b8386de 0x2e1e31186d8970b) (w 0x2bba5c4c3c11295 0x2e361e08b8b8c1a 0x16ea594c6531651 0xf042134b8f8782)))) (q (q (q (w 0x27be02589ee9723 0x17525c9c60b0b69 0xeca5cac64107d6 0x2e6651d8b97870e) (w 0x2e6e379873f0799 0x2e7631381ab0b8d 0x171a5cfc55510bd 0x9945054ba18b52)) (q (w 0x2e8e27585249417 0x21b25d2c05503c9 0x8b41d84ba7869a 0x2eae275850a9753) (w 0x1bbc3768a0b1231 0xf042dc4bad917e 0x2ec61ea850a975f 0x14ac4544bb38a62))) (q (q (w 0x8a61c282289153 0x24c25dac25503c9 0x133434642298452 0x291e0bf8a46976f) (w 0x282249bc34f126d 0x44c5d14bb981e2 0x299e0788a669747 0x167a5ddcafb0741)) (q (w 0x140a5dec52f099a 0x222229fc53b0a7e 0x1aa25dfc63d06c6 0xc42864bc18b52) (w 0x33408a4bc38a16 0x13342978596978b 0x3cc1eb8512978f 0x2f2e269859c9793)))))))) (q (q (q (q (q (q (q (w 0x197c5e6c4030bc9 0x2f4632986e8979f 0x1bba047c08f10a5 0xacc4bc4bd38cb2) (w 0x2f5e11981b097ab 0x1b725ecc34d0dc1 0xc541764bdb869a 0x170c2884bdd834e)) (q (w 0x143e1ea850e8b87 0x14bc3148b4b1699 0x1b6a5a6cbb7099a 0x2f7e31886bb0696) (w 0xe7a5f0c6bb115d 0xcb43764be38506 0x5f42ce43338666 0x148402b852297cb))) (q (q (w 0x2fa60b7839e97cf 0x188c2e34beb86da 0x2fbe249859697db 0x2fc6311862907c5) (w 0x2d463748b510dd9 0xb545f9c0d70a25 0x13ac296888697eb 0x2fe625d844497ef)) (q (w 0x2a0a5fdc69f17cd 0x22225fec16b0512 0x13bc2864bff8c7e 0x300e0b883a09803) (w 0x18e2592c6231649 0x13bc2874c058472 0x30262d485c8980f 0x151a605c36f0735)))) (q (q (q (w 0x2f9c0074c0d8d82 0x304608082f6981f 0x304e285869f0db1 0xbda60ac4070bd5) (w 0x30661598c1786de 0x306e14484ad0cf9 0x2f9a60ec2370c71 0xa1433e4c1f89e2)) (q (w 0x308e1a988969843 0x309634684870d09 0x1a12613c1870b99 0x7a43024c298cba) (w 0x30b60b9839c9857 0x1482617c6590d15 0x7641044c31882e 0x30ce0b7839c8413))) (q (q (w 0x148a5d5c3d51755 0x1aec4d64c3589e2 0x17245eb85c4986f 0x13342224bd78d46) (w 0xa140b383a09873 0x30f6125864e9877 0x24ba61fc1d70611 0x2ea44454c4182ce)) (q (w 0x310e16082e89753 0xb9a622c2310361 0x69c6214c478622 0x12fc48b4c498622) (w 0x104c5ac4917889e 0x5125acc5270a46 0x2dc4754c4b811a 0xbd45b882f906ca))))) (q (q (q (q (w 0x313e12d866a989b 0x1462447c28f111d 0x14ec2264c5189be 0x194c2f54c5388ca) (w 0x315e01981b098ab 0x17542ec824b0391 0x21ee2d4887a98b3 0x316e06e80e50dfd)) (q (w 0x1c0262ec5551295 0x231a62fc4ef01de 0x130c22a48c789e2 0x22fc4ae4c618972) (w 0x8dc193821c98c7 0xb32632c6dd0db2 0x314a064c0c905ba 0xb54367801b0dfe))) (q (q (w 0x80a166c2d30da2 0x80a010c02b0042 0xb5216ec02f0046 0x18cc2e5476f8ede) (w 0x21ee2f9887a98cf 0x1c640878a8d0335 0x31a6397872d0dfa 0x19a2635c2250da9)) (q (w 0xb4a636c267091e 0x1a844eb4c6b98d6 0xbe4022851898df 0x44c44e4c71821e) (w 0x31ce0b3839c913b 0x27025a3c52d168d 0x1a9c17449c183ba 0x31de0d5895498eb)))) (q (q (q (w 0x31e6275852d0a1d 0x1a263dc65312b9 0x5d41d04c7d8e0e 0x16a457041758512) (w 0x3206230842298ff 0xf82641c63d0ddd 0x1a7c2944c8588de 0x1b3a644c6f1190f)) (q (w 0xe1c4e14c8b8c3a 0x270e5cc8a3b128a 0xc125ccc46b0b89 0x8e431b4c8d858e) (w 0x1a7c2884c8f88e6 0x324e06b89809923 0xf8264ac65b1459 0x13243464c978066))) (q (q (w 0x134c2cf4c998c52 0x32761a688b49937 0x220a64fc6ab0dd9 0x11cc6024ca181ae) (w 0x2eae2968baa980b 0x1e22625c17b1895 0x157c55d47898d76 0x2a760b58a9c9577)) (q (w 0x1fa57ac22115e9 0x136203ec07d0012 0x3fa03fc4db089e 0x2c0207ec0fd0016) (w 0x116c55e40ff88b6 0x136e2af8b0c89b3 0x2b4255ec18f1105 0x154c2264b01833e)))))) (q (q (q (q (q (w 0x16944884b0d8a92 0x2b5c34f85c29223 0x3d41a986dd0dc2 0x1a2c32e84548b87) (w 0xf8c10081fd086a 0xcc23781b30c6e 0x143428882e7043a 0x1a8435f86bd0466)) (q (w 0x22bc56b86e10d3e 0x1e820fec0f506a6 0x323c0a6420191ce 0x7ca473c6e1086b) (w 0x63c4784ad79582 0x328e0cb82d6991f 0x22ba652c1c105f1 0x133c2d04ca78d7a))) (q (q (w 0x167426685329953 0x24f42eb4cab8b36 0x32b61228241127b 0x1694657c3ef0ba9) (w 0x32ce35d86a89963 0x32d631583510dc1 0x32de26685310b2d 0x16d265cc17d0b41)) (q (w 0x1a541df8cbb8c1e 0x1444217850c997b 0x13c42944cbf95fa 0x11342a685009983) (w 0xbe2661c6ff1736 0x1402662c1070576 0x1942663c55f1256 0x1c2c0734cc98496)))) (q (q (q (w 0x8840ce4ccb8de6 0x9f413d84b6999b 0x33461f18510999f 0x207e2be8577103d) (w 0x272a669c6610bd5 0x5b43c648f591ea 0x26842f6478d82d2 0x41c0878cca9343)) (q (w 0x335e264859c99ab 0x336611f824b0cf9 0x167266dc52b0a15 0x75c4f04cdd8972) (w 0x88c5384cdf8626 0x311a538c6790cfa 0x1642934c478582 0x1342934ce180aa))) (q (q (w 0x101c4d44ce38092 0x339e42a86e499cb 0x2262674c74b07f9 0x1152675c57f0b0a) (w 0x33be2658ced8982 0x33c63c386310db1 0x33ce37e87250395 0x30ca67ac73b0ec5)) (q (w 0x17c463f4cf786ea 0x33e61f985d898ff 0x2aac13fc27f1131 0x75c2f985e699f7) (w 0x316c2264cfd8b52 0x3406379870299ff 0x66c681c6fd0e39 0x1cb439181c89a0b))))) (q (q (q (q (w 0x341e254867c8393 0x3a684c5a5175d 0x342e17289e5058a 0xed24dbc9af136d) (w 0x1a5c2eb4d0d82f2 0x1e72687c1c105f2 0x34461b1838b10b2 0x344e0e2837f11f5)) (q (w 0x345627981110a45 0x257268bc6230d19 0x172c3d44c95992a 0x3466352860b0c1a) (w 0x346e10580250409 0x1e8268ec6a10db1 0x532514c7ad1452 0x159a68fc239046e))) (q (q (w 0x3412690c7290ec2 0x341616982d50036 0x121420b865309ad 0x191423d86789a47) (w 0xfc462d87529a4b 0x86c1ab4d2787de 0x6541694d29842e 0x34b618889309a57)) (q (w 0x34be0ec84130bd1 0x1d42698c0b71995 0x1932699c5730ada 0x38c49c464d848a) (w 0x22fc3784d358ac6 0x34e61de88e89a6f 0x140a69dc1b71399 0x13420a4d3d8aaa)))) (q (q (q (w 0x35062f785e69a7f 0x350e2f380590bc9 0x35163a8874907f9 0xbd26a3c1c113b5) (w 0x7040fb4d498382 0x35261598d489a97 0x26f26a6c16d0b25 0x22626a7c6e50b06)) (q (w 0x2e941834d518c2a 0x1bfc6744ba5860a 0x171c62b85c499d3 0x354e06b885098af) (w 0xe6a6aac16711c5 0x31c0074d5786ea 0x55c17d4d598062 0x336e2758cda9ab7))) (q (q (w 0xc126aec4eb1785 0xadc52d4d5f8582 0xf044884d61856a 0x340668080689ac7) (w 0x26fe1fc810f137d 0x6646b2c7190e59 0x1abc2a686cc9acf 0x2e161b18b849ad3)) (q (w 0x193a6b5c16b0741 0x16420b4d6d924e 0x35c632188989adf 0x18346b9c18f1589) (w 0x35de35686ce9aeb 0x22626bcc18705b5 0x105a308c6110c1e 0xbc0d8405380a6))))))) (q (q (q (q (q (q (w 0x35f62aa8b889af7 0x1bf26bfc2b505a5 0x2aa425b4d8195c6 0x6441e485b89553) (w 0x70c1fc8a1a9b07 0xefc56e85929b0b 0xda45834d87893a 0x362e15d869a9b13)) (q (w 0x1cb46c6c1bf0df1 0x3646142839a9b1f 0x364e357853b0d99 0xb4a6cac6b10d9d) (w 0xc444204d978b66 0x16941e08a949b33 0x3676140839a9b37 0x367e33e82230cf1))) (q (q (w 0x164a6d0c2b50649 0x11437f4da38aa6 0x369e10a87209b4b 0x19e26d4c45b0cfd) (w 0x36ae30986cd08b6 0x72a5b1c47b16c5 0xda43974da79b4e 0x271c4264dad86e6)) (q (w 0x137c66349c78c7e 0x25c607989709b5f 0x36c60ae81570739 0xe726d9c4d30d11) (w 0xf043b54db582d6 0x36e634785d69b6f 0x332a6ddc1c11989 0x43c37c4dbd837e)))) (q (q (q (w 0x37060e389be9b7f 0x370e123824f0bad 0xb4a67cc1c319f1 0xacc1cd88fb03d6) (w 0x25e434c890e83d7 0x371607286f8921f 0xff401e804503ed 0x120c23d867c9b8f)) (q (w 0x372e0c881f89b93 0x19fa6e6c01f03f1 0x31426e7c4db0c26 0x70c1fc81f70072) (w 0xf1c56e850098a3 0x1cec3b1856895bb 0x374e22585689ba3 0x14026eac54d1629))) (q (q (w 0x33144744dd7878e 0x8fc0e64dd98382 0x3ea6edc1f503f2 0x37765648ad1005e) (w 0x7d26efc47f0e51 0xd1c5304de1808a 0x5f465588e69bc7 0x1d863b085689bcb)) (q (w 0x379e0ce8211057d 0x20e268bc5fb1a2d 0x322a417c82f1846 0x1ca444c87710d62) (w 0x7326f5c54d1bd3 0x33340ce81f7041e 0x37ac3b04ded9bb6 0x11642c947618e52))))) (q (q (q (q (w 0x37c65798b169bdf 0x7d235cc6b90d35 0x1c740e08d4b199a 0x1f1a6f9c6fd19d2) (w 0x7da417c83b105e 0x2e6a6fac1f5199a 0x19fa6fbc017083a 0x63c16d4df98512)) (q (w 0x37f637e82be9bf7 0x11326f2c34d1bc9 0x15fc2c286ad1b5e 0x14cc25c84549bff) (w 0x16742cd862f0d7a 0x5f45ec834d0dba 0x22c4490830c9c03 0x2f843d74e03876a))) (q (q (w 0x2f863cd87b10f2e 0x38162fa84cd0875 0x1f82703c2b90e5d 0x1f8c3f287dd10de) (w 0x1d862a687609c13 0x7045cd801f03e9 0x23a2705cdf707de 0x12ca706c3c307d2)) (q (w 0x16a42f44e0f850e 0x2262709c5f11c23 0x373270ac3f5037a 0x22bc3df4dcd802e) (w 0x20c270bc6bb10de 0x2036415880d1c26 0x1e7c415c8730f35 0x21ce0f085e89063)))) (q (q (q (w 0x23a2709c99b060d 0x153e070854f0ac2 0x7e257cc01315f1 0x113270cc0130036) (w 0x2b243ce4e1b877a 0x3876137872c9593 0x380a70fc22303f1 0x63416d4e0395aa)) (q (w 0x388e0508d009c43 0x21b2712c2b705a9 0x194c5184e2791fe 0x1d343aa4e298bde) (w 0x38b61f483ef1c57 0xfa4716874d0d71 0x38b643787b08d73 0x38be3da834d0fcd))) (q (q (w 0x38c613e82710e59 0x1d42719c4650c41 0x387271ac55f0a9a 0x17ec2e6427b84f6) (w 0xe2c18d4e1d8c46 0x8fc68081f49c6f 0x38e637c872d04f6 0x38ee1b383710e59)) (q (w 0x1b4a71ec9690f35 0x111c6e94e3f8d62 0x39066ca8b169ba7 0xc92711ce2303ed) (w 0xe82721c155029e 0x1c9c0e64e4584f2 0x7361f483ef089a 0x391e47d81ed0855)))))) (q (q (q (q (q (w 0x39260f981b90e59 0x220a126c24d04a5 0x391a129c0e5031a 0x15a43ab845b0642) (w 0x38c3b284ff0a7a 0x23ec12081f69c8f 0x113435b8c690372 0x391c280841d077a)) (q (w 0xfa415984df0312 0x140235bc2b305a6 0x1adc71a86af1c36 0x137c1598d270d36) (w 0x118436a46b787d2 0xbd4190869a9a4f 0xbd418f813a8643 0x340404f827b0572))) (q (q (w 0x118c6748df30382 0x1be427f8b9b088e 0x4ee34986cc813f 0x203213dce251c19) (w 0x22fc52e431f9c2e 0x1b643fa8631101b 0x9ea6f9c6bb170e 0x35e451f427b87e2)) (q (w 0x37cc3d44d798c46 0xef41f88e0c9be7 0x2394193889a9c2f 0x27ac70e822f146a) (w 0x42c62d489b8d76 0xef470b844d0a32 0x161c2c080dd09be 0x146401e8de09c37)))) (q (q (q (w 0x113462d8de18216 0x387626f85870b02 0x63c3b58e25878e 0x1ec46f987ae9c8f) (w 0x1e5c70087a89c97 0x392e2c48e4a9c03 0x37ea3b9c6f90ee5 0xe6a723ce4b1c8e)) (q (w 0xa14725c3a102b2 0x1164230867e9c9b 0x372470d88f31c9f 0x36a2728c58101ca) (w 0x31126d4cdd108ca 0x14ec6d44c458056 0x39347234da99b92 0x1fc461b88009ca7))) (q (q (w 0x395e08585189cab 0xadc47986ff04f6 0x137c16d82d5031a 0x14fc22f8587089a) (w 0x9ee26f85030a0a 0x1aec52e8cf1117d 0x3964717886c9cb3 0x23cc717c4570f62)) (q (w 0x38c2c385811c36 0x38bc6e84e5981ca 0x39642c385810a02 0x137c13d80e30f5e) (w 0x394c72385770cde 0x38be030842884f7 0x9ea700ce010f4d 0xadc37f427b8b12))))) (q (q (q (q (w 0x1d9c16b83c918a6 0x161c0c785030a0a 0x378471282d789be 0x15a23b3c4df031e) (w 0x1404569853b1a66 0x316c37c87650ece 0xb5c07180e501ba 0x137c13d818f1bc2)) (q (w 0x1d9e0e08ce884f7 0x161c70d851905f2 0x37415984df021a 0xbe435b87669c4b) (w 0xacc26f810d0a32 0x162406e86f918b6 0x38c71285011ba6 0x94c4288c5b0eca))) (q (q (w 0x9ec26f82b318e2 0x1d9e32986ea8d6f 0x15a235bc5770d6d 0x1402569cad30a76) (w 0x63c26f8ad31c4a 0x2b4e62d876501c6 0x15cc6998b0d1bad 0x37462d86f915a6)) (q (w 0x31c435b818f1106 0x137c13d82b304a6 0x1ade2c3844c84f7 0x157c16a82b70dfe) (w 0x2b4e26f853f0a06 0x7dc138826f096d 0x1843ad81bb0852 0x23cc395889907e2)))) (q (q (q (w 0x1dd47188c8a8377 0x7dc1e687430e82 0x146401c80410852 0xad40dd847f08f6) (w 0xb546f081890d26 0x140c2af855515a6 0x388426f85050a7e 0x1b4c2308e1c8377)) (q (w 0x12de168869309fe 0x1404369c55f1c39 0x6ec26f82d1096e 0x16a43298d40896f) (w 0x386c69383cc95a7 0x13fc0728c5b0e8a 0x386c4794c8b8376 0x187436a4d3381ca))) (q (q (w 0x1dd434d86b11c62 0x1cfc3a187410b4e 0x10a40fb85db079a 0x120c28c80390082) (w 0x394699847f08f6 0x137c6f0818909fe 0x13fc6458dd51a4e 0x169e13d81bb096e)) (q (w 0x109a35bcc5b0d6d 0x37aa645c3f100c2 0x392c2af826d050a 0x5826e9c5871a83) (w 0x48c137824102ee 0x1d3c34d86b11132 0x1141fc803f03ee 0x1c4c0858519007a))))))))) (q (q (q (q (q (q (q (q (w 0x137c71a844d0e2a 0x161c2af853b0aaa 0x1b4c0c486b71ba6 0x169c280853b0abe) (w 0x28bc0dd80dd096e 0xb5a01fc4df04f6 0x63c55d8de11c3a 0xfe13d84df007e)) (q (w 0x38d2091c1c10bb5 0x9ee37c81bb8b0e 0x14644f6841d1bd9 0xf3437f80bf05af) (w 0x1e9c65587ac883b 0x169e2c48830896f 0x1d8c2b4813902ce 0xafc19185770e76))) (q (q (w 0x1cfc20e80030032 0x1ca4226871d0e4a 0x141422f853f0e9a 0xafe2c384df0a06) (w 0x38ba191c71d1bcd 0x1d341e6847f08f6 0x46f083230e86 0x14fc22f82bf000a)) (q (w 0xfc26f85030a0a 0x47408280c2857f 0x9e40908138823b 0x376c0fa81f9037a) (w 0x1bfc00f80170032 0x37443928167023a 0x161c22f874d089a 0x140c282853f057e)))) (q (q (q (w 0xfc472b401989be 0x1c72090c00111e6 0x10a46fa83cd0e86 0x11ec28c80390082) (w 0x146209cc00108fe 0xfc40308df50082 0x4e43a688f30e3a 0x642d341398002)) (q (w 0x14fc281845f0272 0x15dc26f803f0a0a 0xafe1b1839a8033 0x3824191c28514ba) (w 0xfe46e3441d8fca 0x322c0858ccd0a32 0x36c070854f1bc2 0x1cac6e8871d0e8e))) (q (q (w 0x15a627f84df0e9a 0x15a2369cdf3105d 0x161c29d86d30ac2 0x15a42b08da88da7) (w 0x14ec2c386d3050a 0x4e447446d3883a 0xb5a389c5810b0e 0x23cc05b871d0e4a)) (q (w 0x7438984670272 0x1eb216bc5810b0e 0x226c3fa471d9616 0x1ec438e87f10fd2) (w 0x1ebc26f82d7077a 0x393c16b471d8776 0x140420e871d050a 0x107626f87af0da6))))) (q (q (q (q (w 0x1f943eb8c370fb1 0x1b4c564879e8da7 0x107606b87af083a 0x153a369c69d0b89) (w 0x162420e471d81b6 0x662bb8019007e 0x70415d8e0d1a89 0x161c4ad87810a32)) (q (w 0x47220ec4df021a 0xff208ec7130576 0x1d1c00183c31c16 0x4e46e8872b023a) (w 0x14fc08685870a32 0x137c281850508be 0x47633088e48007 0x29ca1fec5ef0b89))) (q (q (w 0x5c0fa453f820e 0x1cee66286ff003e 0x1f943ef8ad30fc1 0x385c674473f8fba) (w 0x4c2154763803a 0x116c4178ccb063e 0x1d8c28085690e3a 0x6fc0e08d910e7e)) (q (w 0xdb44ad853f036e 0x137c086851907ce 0x16242c385811062 0x2b4c41b431f8006) (w 0xc7e18f87ae8ad3 0xe7238ec2850cfd 0xc7c00c473f826e 0xff23eec03f0ec7)))) (q (q (q (w 0x1b243ee43fd8b52 0xc8615c83208fbf 0x1f866628af901cd 0x11323efc5770fbd) (w 0x332c37f81731bde 0x8940ce47e5803a 0x10401c8df48feb 0xc3c3ce482f8a32)) (q (w 0x28be69382d69137 0xfc00c84df09fe 0x1c6c23f882e94e7 0x39c385870f0e52) (w 0x1e72417c0050002 0x19fa564c7b1135a 0x36a633c865104e2 0x1a6c3558ac90f3d))) (q (q (w 0x376a564cccb0176 0x1d3c56480130036 0x16242c38e350e46 0x158c29d855f105e) (w 0x137c00c8a730a02 0x28dc3d84a73807e 0x1d5451bc0bb0d36 0x162400e84670e26)) (q (w 0x137c539810d007e 0x13fc2bb831f1a4e 0x1eaa564c03f14e6 0x1ac454d4dd395a6) (w 0x3864667842a9537 0x28dc0734ccf8026 0x351454d872f199e 0x1d643f081bf0372)))))) (q (q (q (q (q (w 0x119c394870d0e9e 0x14642b1855f1c6a 0x4342c48587063e 0x140429d8577007e) (w 0xc7e26f8a731592 0x3784628871b1999 0x137c0738ccb0e1e 0x2acc3d6470f807e)) (q (w 0x2e9238dc7b10f3a 0x275e160838b13ae 0x1c6437c819d1bc1 0x137c6e78afb1c62) (w 0x1c6c3cf4a37807e 0x38fc51b871b8f36 0x36c01f82d708c2 0x137c2b1850101c2))) (q (q (w 0xd1455742d78b12 0x1e6c3cf879d0f2e 0xb5e06b803f05ae 0x5640af809f1c45) (w 0x27b428c845908c6 0x137c086871305f6 0x26fc01f8af91996 0x158c28081c1198a)) (q (w 0x33144df8af91996 0xfc26f82d70382 0xfc2bb8763063e 0x57e2aa885c813f) (w 0x4e470b8e0b1a89 0x19f216bc03f09be 0x115450f86c1139e 0x14cc66e84c3099e)))) (q (q (q (w 0x32ac2ce859b0926 0x1ec43cb817d096e 0x1e7c28a84f90f4e 0x57e04f89e702be) (w 0x57c00c85770005 0xe2c4809f007e 0x1f9204fcdbb0e1d 0x57e29f82fb037e)) (q (w 0x137c2b18a2f0a01 0x42c698431f807e 0x140401f8a2e88c7 0x9e4725470f89be) (w 0x146423f87139a82 0xc01f84df1a62 0xa142c387608ec7 0x1d8670c826d04f2))) (q (q (w 0x14ec2af882f0ec6 0xc01f84df0e1e 0xa18fc31f0aee 0x36f2387c31f107e) (w 0x741b6895b0a7e 0xc01f84df0a02 0x256a417c70f063e 0xc3b189bf837e)) (q (w 0x1d84417870f063e 0xc387882f0abe 0x161c389431f8aee 0xc26f831f0a06) (w 0x1c3e1b5872e863f 0x116406d81390fc9 0x155c2c985030a02 0x15cc01f84df02e6))))) (q (q (q (q (w 0xc18f87dd0ada 0xb5c05d86b88e27 0xd9428c857511e6 0x1c4c00e8cd502be) (w 0x15cc26f85030a02 0x6401f87dd0ada 0x17920afc003063e 0x203c41b85f10ca6)) (q (w 0x11641de84610e3a 0x20cc1f385a902be 0x7466a809f0a32 0xfc26f85030a02) (w 0x15d441d882d0032 0xc7c3ef80030fba 0x29c42b440038e26 0x6dc0e08cc91066))) (q (q (w 0x1d343be883b105a 0x141409c873a813f 0x2c34388809f0fc2 0x1c4c001858f0aa6) (w 0x1f742b985750ada 0x137c3ef831f0032 0x37f434d4003807e 0x364c2d985af1bc2)) (q (w 0x16cc36a40198a82 0x161c3a886f91bc2 0x38406d803f0032 0x137c28080031576) (w 0x2b5c44c4019953e 0x385456b409f9c2a 0x11fc04f8d448273 0x18646f08d310a32)))) (q (q (q (w 0x1b4436a86b10b66 0x247455d803f1baa 0xc26f85010792 0x6642e8019013f) (w 0x7cc124824702c1 0xa3453d415f8486 0x3514032817702be 0x1a6c2d885a51bb6)) (q (w 0x39c00280bb0172 0x1c8c38a87390a32 0x1d4422684630e1a 0x183430c86cb0a76) (w 0x119c392415f8b0e 0x6c6c185a51bb6 0x2bbc0af80010026 0x15542b1855f09be))) (q (q (w 0x6427f803f0006 0x360c2d28dda82bf 0x39c00080130036 0xaf409c872e82c3) (w 0x16dc36586190d36 0x54c05041398b4a 0x94434984b10186 0x26cc36780690c86)) (q (w 0x1456081bd03ee 0x30e6ca88988143 0x62c2d980850142 0x1d6428c8d450272) (w 0x1ca408287050e12 0x14ec3a8844d0e9a 0x1b2c53a4085800a 0x157c2c380848143))))))) (q (q (q (q (q (q (w 0x57c28283c10792 0x642aa856309be 0x2acc3ce40858006 0x90e3cf81778f36) (w 0x371c38d8e0f1b51 0x378408585b30a32 0x1be43be87591b0a 0x1d443a687290e92)) (q (w 0xf041e4803f09be 0x14ec04285870006 0x137c0af85050abe 0x4e2042c0190aaa) (w 0x2fc28c86cf0b66 0x1b3a124c5a50d36 0x351428c80bf0142 0x1d3435680050492))) (q (q (w 0x37842d986ce8143 0x1ab46ff80a10dfe 0xf241e080850b0a 0x14ec2af815f0a0a) (w 0x6600184df0032 0x2c5c54e806903ed 0x1d443a688990e0a 0x2172042cd451c2a)) (q (w 0x3654042409f813e 0x351409c818b0b66 0x14ec3a681050a32 0x2aec26f8587000a) (w 0xf041e48019013e 0x39046e340858006 0x36146f085190b66 0x1d343a486f90216)))) (q (q (q (w 0xf0404285870ea2 0xc55d84df0792 0x21600c809f0a76 0x169409c85b10b69) (w 0xe6c12381cc8143 0x56419240bf83e6 0x1b2c05f8df1162e 0x11fc6a2874d0b76)) (q (w 0x16c457740bf8a76 0x11fc3a680a1017e 0x2dc05d80b90a32 0x582050c53b000a) (w 0x2840dd870d0e46 0xfc26f80850a0a 0x6404f80031576 0x7cc123872c810b))) (q (q (w 0x378471c86f90736 0x36c07085b30c32 0x279c48e85010daa 0x137c0428563153e) (w 0x226200cc0190006 0x62c574408586ee 0x11fc6a283c1010a 0x14fc28c81b90382)) (q (w 0x137c0028107198a 0x14ec00180191576 0x137c6f0827a8143 0xc1e4809f0142) (w 0x27c050827a8173 0x21205dc0030792 0x146417d847f06fa 0x62c05d810f037e))))) (q (q (q (q (w 0x6455d84df0172 0x2e604f853b0006 0x6455d80850ef5 0x2be40dc85870006) (w 0x378430c86971996 0x14ec01f85bb0b72 0x2e4282809f0142 0x2ee001801909be)) (q (w 0x39c28c8ddf0e15 0x141405d801b19aa 0x27c29d80a10172 0x6455d803f09be) (w 0x38e4724409f8006 0x1be42d786191536 0x1b52050cde114a2 0x2842d980b98ac6))) (q (q (w 0x24744cb80db01c2 0x27c2b184df0a02 0x1e0200cc0030032 0xfc2d3409f8d2e) (w 0x160404240a18032 0x2b746c18dd8810b 0x137c2d28b2d1b0a 0x643d740bb8006)) (q (w 0x2c2c19187ac817f 0x23ba09cc7b10f3a 0x2820afcd371416 0xfc3cd80bf0272) (w 0x21dc591403f8b12 0x1ec43d7879d0d76 0x26fc6a240bf8f36 0xf1c48e803f0176)))) (q (q (q (w 0xc26f80a10a02 0x27c56e40bb88fe 0x6400184df1ba2 0x14ec01f85770142) (w 0x160405d85188007 0x6601f84df021a 0x15842a7841d0a09 0x256c001853f037e)) (q (w 0x28426f858706da 0xe00c853b007e 0xd0c53e40198f32 0xfe1608bad033e) (w 0x38406d83f90df1 0x2aec28187510a32 0x115204fc10d09be 0x1ba44c680a18d82))) (q (q (w 0x1eac2fb8653122e 0x270c0be8797013e 0x1e743d785ad054e 0x1eb204fc019007e) (w 0x1ebc3d3809f11a2 0x27e00188850f3e 0xfa05dc17f1935 0x15dc04f403f862a)) (q (w 0x27e3d885810b0e 0x27843d581b71365 0x1bbc350863d19be 0x21e43ce838b135a) (w 0x2aec67f85028273 0x1e6c09c82b318e2 0x1e7c00c80030f5e 0x1ec42c3858109be)))))) (q (q (q (q (q (w 0xacc638409f813e 0xe1a0b0cc5b0273 0xedc1dc81bb8686 0xa644a28b96839b) (w 0x1b520e6c1cd051e 0x1ea40d382e91a32 0x137c28083bb062a 0x2c9a124c0d70032)) (q (w 0x1eb43d48bdd0686 0x1ebc00c80d70492 0x92642e809f0f62 0x8f435884611aa1) (w 0x9464d786d10daa 0x9ee3d3817d096d 0x9441358d110769 0x14042c385811ca2))) (q (q (w 0x38c3cb817d04f6 0x13e43d787a70f36 0x137c3d885770a2a 0xe1a04fc09f0492) (w 0x9261d983b90532 0x27e3cf809f10b9 0x20aa128c8bf1469 0x37943cb427b8d92)) (q (w 0x35c13d80e30f4e 0x140c2d6851509f2 0x9ee04f84df0aee 0x13e470080e31055) (w 0x14542bb85030d92 0x27e13d809f09be 0x9ee1c3888f076d 0xee41d98385111d)))) (q (q (q (w 0x28b44478a44851b 0x1e7a15ec28d0676 0xb0c4c5409f813e 0x58626f816085af) (w 0xb4a18fc6d50fed 0xc4400c43238d26 0x118e36887ae883b 0xdb429f883f01cd)) (q (w 0x161c22687110f3a 0x27c1678501003a 0x39e2c0885d09be 0x256c29f8da50a31) (w 0x12c6226836d021a 0x1e022a0c5870b02 0x39a2a7cdaf0d26 0x39e26f85011a4e))) (q (q (w 0x1eba2b4c5f31811 0x17cc3f940e781ce 0x11fc24185cd0baa 0x61c2d98d330fe2) (w 0x3754349868f05a6 0x1f5c18f860b0da2 0xeec28180030f92 0x15b626f80e70a02)) (q (w 0x31ac16985b31a09 0x37409c82b30daa 0x1e6c26f85010a06 0x15b607380030ada) (w 0x15b4230854f063d 0xc7e26f809f0a02 0xb4c68282210735 0x72e2e881ca8a9f))))) (q (q (q (q (w 0xc7c3fb87690fc5 0x2eda073c09f01ce 0x67c14e82ed046e 0x1e843d68601175a) (w 0x1ec43d4891d11a2 0x6462482c10f4e 0x137c42e80d70aee 0x1b52073c0e7083a)) (q (w 0x118c3cd86931b2e 0xc7e26f80e70a02 0x17542e685f30f55 0xb4c23f8483030e) (w 0x1a3c36a8d330c16 0x118c3cd87a90d26 0x137c28083bb10ba 0x349c18f801901ce))) (q (q (w 0x39e2c084df0a02 0x1eba18fc3230da1 0x198463240e781ce 0x1502231c8e514ba) (w 0x140c28083c7003a 0x29722a0c4df013e 0x15b6674804512be 0x1e72231c6bb08c5)) (q (w 0x188c2e645418a82 0x174c4ad45738bfa 0x1164230856d0cf2 0x140c00e84b11c2e) (w 0x39c04f84df0a02 0x2e6a22cc5170f62 0x118c3d583f913da 0x39c28b84590892)))) (q (q (q (w 0x1404281801d0f62 0x18bc22a444989be 0x36c224886088b3 0xeec2b987ad17c2) (w 0x15043d481a70a02 0xb3c07386c90032 0x112626f879d0a06 0xa0408787730c41)) (q (w 0x120c6e485190cf2 0x1124223847f08f6 0x15cc3d68be101b6 0x140c280801d0776) (w 0x137c3ce87a9034e 0xb3c07386c9013e 0x57a224c5410032 0x217406b8c4712a2))) (q (q (w 0xb0400c87b10d76 0x57e0738449083a 0x1e6a1f8c3f10a31 0x1e6a224c79701c6) (w 0x57c3ce836d10b2 0x43c1f8409f813e 0x164c257878a87e3 0x29741c88e268963)) (q (w 0x39c42e84490a83 0x27e3d8809f02be 0x58c0be883d0f3d 0x22141a2824881cf) (w 0x2adc1cd415f8f3e 0x1e046ce82b91132 0x39c25b815f06da 0x13e43ce810d0f4e)))))))) (q (q (q (q (q (q (q (w 0x161c00c80030a2a 0x1e5c04f853b0abe 0x158c3d740e78f5e 0x2f82073c09f01ce) (w 0x20fc3cf415f8d92 0x39c438879d02be 0x15dc3d340e78aee 0x15b645f8b7882bf)) (q (w 0xb04623834f128e 0x57c0be879e8ae7 0x67c49682028b1f 0x1241828363117e) (w 0x169e160811703aa 0x163c00781d50612 0x642b980eb01e2 0x145407382c1083a))) (q (q (w 0xfc3cf457382c6 0x229201fc0e70032 0x163e1c888bf128e 0x45c4a380cd028d) (w 0x366418281d5039e 0x1e2a2d7c2c10b1e 0xa6c2d385b982d6 0x12445f819f0406)) (q (w 0x3c0ea8309060a 0xfc2d780eb01e2 0xb0428a87970ae6 0x39c2b18019083a) (w 0xbbc05f403f813e 0xfe3cd80e7007e 0x92419c834904f5 0x2142073c313017f)))) (q (q (q (w 0x872124c44d02c2 0x226213dc291053a 0xe7415a822106e2 0x38c4bc82db0742) (w 0x2b0444c433982ce 0x15ce38b819a883b 0x1e743cf817d01cd 0xdc413f40e78f2e)) (q (w 0x2bcc1ce83a10f16 0x1eaa13fc16302f6 0x14641f383f910f6 0x1adc5c5810b0f52) (w 0x6429d84df09fe 0x1be2085c55f0f3a 0xadc00f89cb0242 0x141416a82db0d26))) (q (q (w 0x38d413f84b70216 0x137c28a84f90abe 0x161c2c6809f0a76 0x57c00c80e70f2e) (w 0x15043d74019807e 0x663cb879d0032 0x1e743d78c370f3d 0x15842c3833901cf)) (q (w 0x27c29d80190ac6 0x303422a4019807e 0x14ec2c382488217 0xfc00c809f0abe) (w 0x1c840e5869a8243 0x3740b080070eae 0xddc22f850501ca 0x374417c851906fa))))) (q (q (q (q (w 0x4842c3810d10b2 0x163404f853b0006 0xacc26f813902be 0xacc4bc803f0032) (w 0x34b2001c03f0032 0xc3d84007834e 0x5f41a6828c8007 0x8bc37040198626)) (q (w 0x27e48a88be807f 0x1e5a090c8ef0db9 0x9ac44a416194ce 0x1334300868a8397) (w 0x9fe13a839a8493 0x30fa146c6430cf9 0x9d41cf43398582 0xf0c21343f986d6))) (q (q (w 0xe2c48002896f 0x6d226fc60b0b6d 0x6d6101820b0bfa 0x34e22a0c8ef1261) (w 0x8841d045618786 0x1eb454987aa8b4f 0x16ee32386e48b5f 0x2b722e8c68f1099)) (q (w 0x89416946b78b4a 0x1b94326839a8d73 0x1b2e25f859c8c9b 0x19ea382caa30735) (w 0x188c36947098c8e 0x1e5a369cb870bfa 0x108a00cc7af0032 0x26ec2f3445b88b6)))) (q (q (q (w 0x173460280348e1b 0x1c4e22f8dd08e23 0x179a38ac1a312a9 0x11ac2ce471b8cae) (w 0x1c8e32e86888e43 0x822392c6310439 0x250c4b542098bf2 0x172464285c68e73)) (q (w 0x1d5e55187088e77 0x17242e380311909 0x82603782088eb3 0x175a3b0c23d0439) (w 0x35423b1c643038a 0x18f453847738c26 0x1f2666c8cf28ef7 0x11f633f847d0cf5))) (q (q (w 0x23fa3ebc34f05d5 0x197c47247dd84ca 0x1c161b987048fbf 0x232a384c2750e11) (w 0x197c20a47e187de 0x68c51982068fc7 0x1fc600f8a588fcb 0x22623f9c9b9001d)) (q (w 0x1872407c55f0a9a 0x1314346482f95b6 0x2fe0be80be90bb 0x23aa430c5630f2d) (w 0x127c2264877838e 0x14143898502912b 0x1c3e1b2870e8e27 0x30a2452c65f19f9)))))) (q (q (q (q (q (w 0xd061a088ff04f6 0xd04592827b1849 0x11521a0c5fd0c46 0x24b625f88eb8992) (w 0xa9c315899b0761 0x15a43d449438626 0x127c6e8495f8782 0x22c612b88b09317)) (q (w 0x1752255c4ab13f9 0x2f7c1c349bf8d2e 0x1a143158386939f 0x279e594865318f6) (w 0x28be1ec81af0b91 0x179a519c66112b9 0xd1c3cd4a378cc2 0xacc4bc8796948b))) (q (q (w 0x29ce35f86f494e3 0x17aa386c70d0bd1 0x266c18244038806 0xd2c1c38a3294eb) (w 0x17421e4a33945a 0x2ade580899a94f7 0x28b2560c4cd1a2d 0x2c9459c4ac98cae)) (q (w 0x8744998a3695af 0x23de1e988f69267 0x2f3251bc62b0439 0x196c6314adb8caa) (w 0xd5647f835515bb 0x2e82574c6bd08a9 0x9641564b798bde 0x1c925d0c0b30156)))) (q (q (q (w 0x1a7462b47258d7e 0xad444c4ba58db2 0x2f362358786976f 0x1b825eec17b0161) (w 0x1c9647f86dd0e4a 0x1b621abc32706ad 0x18d43704bcd979a 0x255231ac8ff043a)) (q (w 0x2dda01fc631007e 0x8bc2e5495599de 0x2f7e030893496ef 0x35c2604c6611381) (w 0x6241694c258c82 0x34c2a184f6987f 0x34e1638905066a 0x33922a1c06103ed))) (q (q (w 0x14ac6ae4c478a5e 0xce6188833898a3 0x187a56dc5f515b5 0xe94114461f8446) (w 0x73618a81cc8453 0xaf21d2c17d1225 0xb0416b42bd8626 0x244e18789d685af)) (q (w 0x2d322c7c3110b1d 0x71465649d79582 0x2d365298cc29583 0x7f2631c353113d) (w 0xc3c11441fd8b86 0x170e01e8df68453 0x23a2638c3c10a09 0x662474c49f00c6))))) (q (q (q (q (w 0x1afc51b41999a06 0x28de47f86dd0dc2 0x109a63dc6a10619 0x1942474c42311d2) (w 0x13042ce4651924e 0x29741938392924f 0x18442da4c859a52 0xa0413a87308c23)) (q (w 0x2b6e56d84549937 0x10b6216846907c1 0x16a45bc822f18ad 0x23bc53f821c845f) (w 0x315e34e86dc94ff 0x144a60cc1011831 0x8bc44b402f805e 0x3002117c5ef0c46))) (q (q (w 0x28cc4364c0181da 0x32b632b868a9957 0x330e1ef802f12c9 0x1e1635d878510b5) (w 0x1eb2664c92f0f61 0x77410e4ccd94de 0x33560b48796999f 0x337604380f30299)) (q (w 0x337e2d485f111b5 0x339631783db0b95 0x22c61d988b10771 0x1ec2674ce4d0f59) (w 0x95c10e4cff8b12 0x187e30f85b684af 0x340e2d481a912c9 0x1e5a68bc46907c5)))) (q (q (q (w 0x118c3d84d1982ce 0xd8c1ce4d278b12 0x22fc163830c9a53 0x34ce15a82d49a5b) (w 0x3a69cc4cf0889 0x169c16d40ed81da 0x35063b4879e8b4f 0x11526a2c17b1795)) (q (w 0x5f44584d5187b6 0x49c22a4d5d869a 0x36160db83049ae3 0x2aa6cbc65f1aa1) (w 0x3a26ccc02d004e 0x1e626d2c6f30e16 0x6c1694daf90f6 0x6e447d4dbb9b4a))) (q (q (w 0x32ac3cf4dbd86fe 0x182c249871c9b8f 0x1e3a6e7c6d90b42 0x25823c7c2850512) (w 0xc3436e86d9058e 0x123c02d496198f6 0x1152208c4110bda 0x2a326ebc469090e)) (q (w 0x26245214a8d821e 0x1dac06b8a489313 0x324c16d4dd99bf6 0x2c42649c18f0ed6) (w 0xf8c2854b118e62 0x376e1428d5687c7 0x89a4d8c60b1361 0x13b428540818102))))))) (q (q (q (q (q (q (w 0xd2c1c38c94844f 0x32961598ca4992b 0x1e7c6efcc9510d9 0x379635383049bc3) (w 0xcd26f3c0d71bf5 0xc541d84ded825e 0x8641cb4def854e 0x13b43544397842e)) (q (w 0x85c10c83929be3 0x1b4c35e8d509be7 0x137c36c46d3970e 0x3764521869f0d2e) (w 0x35ec28844df831e 0x2ce43914d7b8b96 0x29fa391c33b145a 0x32d43d8879d15ba))) (q (q (w 0x9ec614821c95bb 0x188c34e86bf0e2a 0xe34377427b8bfa 0x30a626486888e2b) (w 0x1ec43ce87851019 0x2c0778cd0901b 0x11542768c0d025a 0x29fc10d81fd16ba)) (q (w 0x1ec2668c7b1196a 0xa4466882490cb6 0x1ec2124ccb514fe 0x2f0c1f14cd19612) (w 0x9ee13d86d287c7 0x35c3208a4911d1 0x2a344288123198a 0x1b4e1f782b30382)))) (q (q (q (w 0x1ea2524cc831321 0x1eaa6b9c7991ae6 0x182c6b98dd99956 0x1b8c364882b10b6) (w 0x1b8c36488669ae7 0x1b4c6ec48678b5a 0x1b243cc80e70f42 0x1b2443388310732)) (q (w 0x2ecc29c83990dc6 0x1b4e42d845909da 0x28b438ac6650e29 0x18f44ae486790da) (w 0x370406c83cb1962 0x39a1e5c00310a2 0x21b61cc80e78d92 0x21b42d283cb0b69))) (q (q (w 0x1e5c65583870f56 0x1b8c36487a91056 0x115c3058ba70f0a 0xf2e42d86bb0f0e) (w 0x229c0d386a105c9 0x320a3c2c347062a 0x165a436c99106c6 0x3766298895d8972)) (q (w 0x378a6fbc0c501f1 0x11646094dfd861e 0x1a644f644599aa2 0x29fa609c10d0f02) (w 0xde43974cb5996a 0x380669387aa9bff 0x164a704c74d162d 0x382e24e855b8ab6))))) (q (q (q (q (w 0x63c42d860b1311 0x38360b387bc9313 0x383e28880d705b5 0x297270ac22b0559) (w 0x78418249cf939e 0xe74140870e9c2f 0x128c2ad4e1b8742 0x2a64520814c8ab7)) (q (w 0x15ae67a856a9483 0x7ca67ac1dd19a5 0xfd443541918322 0x16a430343f58c82) (w 0x61c70ec5cb0b9a 0x19fc0fc83bb0c16 0x106c143806513fa 0x36ee6dd885093fb))) (q (q (w 0x36fa70dc74d1c35 0xd946d34dbf820e 0x388642b82f906d6 0x276c395824b16e9) (w 0x5c1e74b759962 0x214200bc4290846 0xd9c3974e2381b2 0x1d341408275073a)) (q (w 0x15b44774e258742 0x15b6160831106a2 0x2ade1a38ab71bdd 0x3e246dc5ff11b5) (w 0x137c3cd40c7818e 0x1ea226fc7990f52 0x1e643ce87ab1a8e 0x32dc0af4e2f8f42)))) (q (q (q (w 0x16247164e2f9c5e 0x1672717ce2f1c5b 0x2ddc6bd4e3191d6 0x137e71684de96ef) (w 0x137c177858915b9 0x1f843d444df9c5e 0x2b766b987b10f5a 0x1f643f089891011)) (q (w 0x1e8456e88051002 0x1f663cc84df1c02 0x1e7c67f88670da5 0xed2369c15f0fb2) (w 0x9ac50f836302fe 0x21d431f8a150dca 0x1aac36487ad0f32 0x229c1a386e10c16))) (q (q (w 0x1eac26f815f0da6 0x23546e746d38f3e 0x1e623ecc2850d76 0x1b4e36984df19d2) (w 0x28fa015c02b0361 0x35cc67f47e18776 0x2fbc61048058f3e 0x1eb43ec87b10c7e)) (q (w 0x1e640af88050a62 0x10ea26fc4df0da6 0x11523ecc445009a 0x14c41ea82271bb2) (w 0x2ecc34f86d90c5e 0x1eac26f815f0da6 0x137e68886ee844f 0x1b4e2c4879b0f62)))))) (q (q (q (q (q (w 0x18f4369858910e9 0x1e7c36487a11962 0x1b4e0af8cb70f52 0x1b4c3cf83cb19fd) (w 0x145e28b8ce68797 0x1cb437e8dbf16e5 0x232a369c3650e1e 0x92228bc63f0a2e)) (q (w 0x1da43cd858919a2 0x88400f81988493 0x182c5628acf0736 0x145c3d8419990b6) (w 0x1da41b6853f0332 0x37043d482490f5a 0xf2c0af822703d2 0x32a20ccc589101a))) (q (q (w 0x9ec5c3424982f6 0xd8c52e87b084f7 0x297445f879c8797 0x1ec442d863110b2) (w 0x176a1e5c1990796 0x32ba28bc99105e6 0x16241e546d98d1e 0xdbc2e88cae8797)) (q (w 0x1a8c46d45d18c7e 0x20fc5f048059766 0x17463d685d10d92 0x1e74003856d19fd) (w 0x1e7c40287a10ba2 0x9ec3cd81a70f0a 0x66411383cb02be 0xe1437a41998f56)))) (q (q (q (w 0x6666938198844f 0x1e5a13dc2851815 0x287453f43cb9882 0xc446af456d91de) (w 0x2dc6d245d183ae 0x20360b38a828deb 0x216e0d783df0b95 0x43c679819705a5)) (q (w 0xacc47d853f05ee 0x178c2458668832f 0x1a7c63d852904c2 0x2d0a433c6ed0dde) (w 0x14bc29048758782 0x26b446ac69f1197 0x287607b8a089313 0x148253fc5550da1))) (q (q (w 0x28c2541c4eb0a56 0x6e46c74a318caa 0x2d0e30586ce95bb 0x1d4471a85511b49) (w 0x47c1924bef8df2 0x302e2d185c6823f 0x19ea654c4610c39 0x1640f14cd18c1a)) (q (w 0x4b2674c5e70bca 0x1b740668329027e 0x114c3af84d6827f 0x2ecc5e6475f88a2) (w 0x13b435e875f099a 0x2f3600187a48ebf 0x231c2cd813f0a45 0x349e35e8bcd09e2))))) (q (q (q (q (w 0x30d26afc0e314b1 0x231c2cd86bd027e 0x1d7e3af87a2827f 0x1f6c2a3833f0279) (w 0x1af40cc84ed0a1a 0x166c35e86dd0f46 0x151a09ecd27027e 0x13b42868bc3018e)) (q (w 0x5ec09e82cf0f46 0x166c2cb86bd0ebe 0x6643d140c79a4e 0x1ec209fc7a5027b) (w 0x16418645af8b5e 0x4b419486dc8ebf 0x872693c6bd0fb7 0x1b7257bc99b15ee))) (q (q (w 0x14a420b8af70696 0x34066812b01a2 0x231c229817d1a4e 0x31c29784f10d7a) (w 0x18ac1a586e09ae7 0x14a420b8af71af7 0x34066812b01a2 0x114422984d71a4e)) (q (w 0x2bdc20b44d789e2 0x114c006812b01a2 0x4b41948e0281a3 0x1474678899b01a2) (w 0x135c5e586bd08a2 0x231c063852f0b3a 0x14a408887da81a3 0x13c446386bd01a2)))) (q (q (q (w 0x1e946b986bd17b6 0x4ae001813c81a3 0x4ac3d240d181a2 0xabc37d83048257) (w 0x6ac4cd83b115ae 0x291c56882c1068e 0xc3c6f1812d861e 0x28fc1a5802a8653)) (q (w 0xf4c31784750dc2 0x3454607402b8986 0x130e275852b18a2 0x135e09e87a30f4a) (w 0x2c046ee81111c25 0x4c237dc3130582 0x44418380d5070a 0x28b23edc2c909e6))) (q (q (w 0x22f618983a7117a 0x2b3a51fc3c113a5 0xeb45394af78782 0x1ea21d4c3a9111e) (w 0x1d431887a1147e 0x84101823b00ba 0x36e437240218342 0x1eac539c63f147f)) (q (w 0x266c01081b703ae 0x1eb418983b106c6 0x227445e8ad48043 0x227615e83130226) (w 0x1b82010c0210f61 0x1e2c61b80211286 0xaf409783a9148e 0x3f43ed889d001e)))))))))) (q (q (q (q (q (q (w 0x4d426b84f90df6 0x34418986c90032 0x274c4af85ae8043 0x1d401387a11452) (w 0xb640c3820300ba 0x1eaa16cc78b0f5a 0x17dc3d087a915ee 0x182c16c86010bfa)) (q (w 0xc1468d8d1d0562 0x841d38a2d039e 0x1e6c5238449186e 0x3c15e812f0752) (w 0x1bec07e87db113a 0x6409a84d709f2 0x1e9406883130d92 0x135a00cc4d70006))) (q (q (w 0x14bc5444021979a 0xaf65a5800e81fb 0xb663d48dfb0f35 0x135c22483a78f32) (w 0xe9a1d4c0191bfa 0x11521d3c0191bfa 0x239c23986fb8d96 0x5f41d380d7029a)) (q (w 0x3441d4834d17b2 0x18bc0688454874f 0xa404a43a997b2 0x14a45c08149028e) (w 0xea42ce84c1090a 0x18bc318869f0d7e 0xd345ec817d0dba 0x22c204ac02101a2)))) (q (q (q (w 0x14a42d785ed0602 0x315c36e860b0d3e 0x333c2f643a98dc2 0x182c2d747db8b52) (w 0xd2c3ed8607174a 0x121c24283a90676 0x30dc365859d0926 0x8400c83a7025a)) (q (w 0x1a7c57385ae8753 0x165425f84850a42 0x28a44d345af8926 0x22763d887ad143e) (w 0x22743118723112d 0x5fc2d787990f56 0x1eb451489fc8b5f 0x1c8e3cc87a10f16))) (q (q (w 0xea40bf85af045e 0xe9c0968021186e 0x61c3f0422f8032 0x115431782db14b2) (w 0x254068822f0892 0x135c00c83a7025a 0x641d3812d0f36 0x4b61c185ba812b)) (q (w 0x1e64224802b05b1 0x644e4817d0652 0x8404a852f09ae 0x644ae84548033) (w 0x34401080950a5e 0x148435185ec8033 0xae35185208043 0x106204ac38110ad))))) (q (q (q (q (w 0x10342f240d18a3a 0x1834682422f8cbe 0x16456942d98c2a 0x1a9c28643299c52) (w 0x6bc4fb8964874f 0x106630586d48753 0x9ce13982751555 0x35226bc0f51151)) (q (w 0x35627982c90222 0x1ff22d7c36d1865 0x12b44fe47e18006 0x1cc43bb8620913b) (w 0x22c62518a688c43 0x22f635886af0ee5 0xeca473c1a10405 0x17324a1c17d135e))) (q (q (w 0xb540c386931686 0x664409495f85b6 0x1a5463848138006 0x1d1c1908214934f) (w 0x7ca190c3fb14a6 0xfee0c58ac50446 0x1de417c82b90429 0xc190864f157e)) (q (w 0x274e3118b788643 0x348222dc45f08b5 0xdbc67349f788ca 0x291e1428cd093fb) (w 0x11e623c83eb0845 0x27aa534c62f0b95 0x11fc44c49eb8d76 0x1cde39b828a9557)))) (q (q (q (w 0x176a56ac0dd1b89 0x140a573c1c707e6 0x105c5414b0189c6 0x333e0ac8592974b) (w 0x105a668c4170a51 0x2e144c84ce7890a 0x140a5c2c63f17fe 0x4542944cf19292)) (q (w 0x2c1e1bc8b069a37 0x34761de8613108d 0x2db62eb8b6d0ba9 0x25025a4c54b1691) (w 0xe046a44d278aaa 0x2e962298ba49ae7 0x363e2b18949132d 0xc8a68ec55f1a39))) (q (q (w 0x14626dfc91b032a 0x151422a4dc58d22 0x373e2d4840d0d52 0x2a942e485ef1839) (w 0xf7c0d7885b061e 0x16a462482c11412 0xb7c4a985ca954b 0x317c277897e92a7)) (q (w 0x37663608df09893 0x377618881d50405 0x23b26f1c4c7087d 0x355c3cf4b999732) (w 0x37c63b986ce9aaf 0x27826fec6911239 0xb04187896900aa 0x380e2b18b8892d3)))))) (q (q (q (q (w 0x35aa4b7c96f1485 0x15642c94d6b8506 0x10345184e2d893a 0xbe019802e9463) (w 0x122605984890151 0x26ba717c6250b89 0x1a4c4e54e398526 0x24264848e129c7f)) (q (w 0x164a720c48b0a4d 0x92c6b64e4782d2 0x35b62d285d910d6 0x1c9e62c872718a5) (w 0x2d3a62cc2230741 0x1b421f4b4f89de 0x185436a443f8816 0x164c23d84b49c93))) (q (q (w 0x5141ac814c896b 0x262e24b898a86b3 0x35e628283bb1af1 0x1432702c4071c09) (w 0x3072726c4ef01de 0x88416d4e4f868e 0x394e0b58be29ca3 0x23a42ec62d10b9)) (q (w 0x117c690408f88a2 0x99e133809c9caf 0x3e24d1c9a30dd5 0x37dc2864e598012) (w 0x176c0db8b849cb7 0x3976295859a970b 0xed272fcb930d09 0xae456e4e61935e)))) (q (w 0x37f66fe86cc9cc7 0x277a732c27d0cfd 0x2b5a4e2c9c51c72 0x148a4efc295145a) (w 0x18941fe4a2d818a 0x26a460f841695af 0x99e24782669c73 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,712789),(3,1031427681043259561),(11,97926681115946059326627910),(12,139103321989303),(16,8781690629361354981542),(21,124809067028678),(23,118761551339653),(31,1139538264443338925),(41,1035941177416278159),(62,109962438246537),(63,1080987069898621072),(64,3984712917444804714513),(65,4612140924325849178129),(66,26297014611001893227708460),(71,7563885732482891530373),(74,69822679785494),(79,77077913403060406514606263),(80,140204578554060),(92,68726725189661),(93,1085491219751510161),(95,9408852893623251181725),(97,37782916765043935490195500),(99,139103322202328),(100,837771247731761301),(104,8486479664990051819654),(105,619038331847659695132846284983),(106,968374535534575763),(115,140204711608374),(118,959353042293014660),(126,1013428127752904905),(127,55531042119757),(133,1148533367526490266),(140,14362787991),(141,116558702747783),(142,140204712976559),(143,549473243359494173),(144,139104999612590),(145,495452588557656105),(147,137453651599507),(149,2072790),(150,69827176570927),(156,391858251249393671),(157,68726725247027),(158,16979255380),(159,16980295764),(161,4624854909797813294788254985568404),(175,1835095),(176,99515802632220),(186,62128917061649),(187,1148550409083076660),(200,454889953395261445),(203,252570296601175567708568535080),(204,16980287575),(218,4888516330822665503396764843049092),(221,1148524020670898357),(228,17531416839961858464342022),(229,105015239254048),(230,1148524019999645856),(245,292768064330965033),(254,139102516584605),(256,109960826789897),(260,8523301086745326813319),(266,216057927548972),(275,9224241334949502181530),(276,869299743725363377),(279,9408884439714182652111),(289,1148550400426033204),(292,1013428676904329361),(294,33247747683392912806502438),(296,140203907276972),(297,382836208453361669),(299,105015844151468),(307,16040190086),(313,222853690697250034379781447727),(317,572019279445549097),(319,62126769553455),(326,508963388110798895),(331,72845455265533976401526924),(350,70125667467947571359662214),(351,12818325552),(358,37783433219821058188787718),(363,1148557006086774963),(364,309519165997378108338374590470),(366,6789194545579406041221),(399,68725651185700),(400,772461571086615318675224158595885870416136884858881622020),(401,8254824484),(404,1148550411634647175),(408,100067639189659),(409,17114292379),(412,1040432131384615062),(416,9335137994715203707037),(426,9408979020801432281245),(427,7084410015749225414812),(428,623979814880775734392358338700),(429,1135012671898681500),(431,1135011022027219100),(432,15101198369),(451,140200686117036),(459,139650796011693),(466,8892344059559383851165),(467,118761551454356),(468,70126147105802138955186309),(485,10470023233),(488,7969952819276588228755),(497,8412688192243150454984),(504,391858252457369607),(506,508963389520404559),(508,508942495712141344),(509,463926289976598566),(510,1085497268072390852),(513,8781695141206782714022),(520,69823804943402543954854023),(524,15905824860),(526,255046176790498861839869681708),(534,954878033323925636),(538,72544293960492768682025108),(543,70126220870269782511984775),(548,98966516178965),(550,224306412503116),(556,9335083945472965648590),(557,51132458672198),(561,17114833127),(563,27179802700),(572,463924642991120452),(574,62129655373872),(580,7637744768020833730696),(586,53331616145476),(592,508942496181780497),(597,436889300593090577),(600,648580475258634272),(602,831929559901807477600748306448),(603,382846105198592005),(609,123709488275639),(619,1013428127954018461),(620,68726255394893),(621,68725181653069),(623,1148548759815905333),(628,14647120165776485146642),(647,8449581680390569533588),(651,4058747614811174461495),(671,47832917008403),(672,9334881264245931360420),(673,328789163828887559),(679,247607655189279776114624053254),(685,508960089374457885),(688,27203967239142594794635270),(692,1040457421158686884),(693,37480131907821365579317276),(694,139100369043621),(697,14315123785353289572356),(711,77076068480927015890034836),(723,292763115857379348),(727,6510092343),(728,37782953708079925550268453),(732,9664208929),(733,572024230469156911),(737,3689691127350883926025),(744,1040435979809628329),(776,279804977871408416812916228142),(783,2515296119950599907164331102814244),(784,37480722248663321169739820),(794,1139523418150256797),(806,906210496653181138926179983422),(808,38085258954455229361668140),(859,463926292661289037),(860,59926940893229),(869,132506252337312),(873,17115575176317557277088818839498670084),(876,554003234219024457),(889,213856219611140),(890,3099179117818564100100),(891,213858904293420),(892,218254266122244),(893,1085491219885818016),(894,222652312633348),(895,224851335888900),(896,7748447747163028619411),(898,69827176177711),(899,3350793),(900,572019282331312175),(902,76775645027646455489609894),(903,1819489987813892140),(904,5111761501465224958596606862622853),(905,307038147283241843596432998420),(906,140201625657519),(908,3252517),(909,8892375605650314879142),(910,508966136890007593),(911,3350821),(912,130307229065376),(913,1080989818073448592),(914,139103590269085),(915,2211037692068238890822261832744966),(916,213861052039244),(917,216060075294796),(918,217707194990636),(919,222105241501740),(920,224854020571180),(921,33852284393686771224117264),(923,119687788433222472697184272),(924,4612194984565687418948),(925,70126147164364328548991108),(926,8523251547150365327510),(927,418870503634346005),(928,3252549),(929,3318085),(932,3252551),(934,222657145061452),(935,218259904036963),(936,217709342736460),(937,224307217989731),(938,222108194734179),(939,572024230469533743),(940,70126147164364328548991125),(942,3318097),(943,7342659925882862485639),(944,12483657775),(945,508963389318815791),(947,1148555360108077246),(948,47833118335029),(949,55529901039657),(950,959377234770149510),(951,1955562061586669551620),(953,37783101318059662709833774),(957,591772819648234395010685583436),(960,47833118335026),(961,8892402627798036652237),(962,1139536612759609513),(963,1139548160786202828),(964,77078282130749907755303060),(966,85771571437601),(967,756683909819277361),(996,279805279438555332391464910852),(997,8523260544995784310824),(1003,6678523090535292575892),(1004,8560262142083443753095),(1005,71939609694265668510605484),(1006,1139542110183596189),(1007,140204712976591),(1008,117660629770304),(1009,77077839584549018143350918),(1010,70126147164342885991891080),(1016,382835107867820037),(1017,7342632904285098229892),(1018,10773389486384832880644),(1026,8449622212786611626148),(1030,35737819283485),(1031,37782363340203724858834988),(1033,139103254085719),(1039,17047404641),(1045,106111328813108),(1047,33853944789819433645621292),(1048,69277554573364),(1054,4362526752),(1055,4362526749),(1056,855785096552554646),(1057,6936804533563372576901),(1058,6383316631413488566420),(1059,563009333223923780),(1060,463909248217432086),(1061,1071984270166614182),(1062,572024230469492798),(1063,17114710227),(1064,3691421716),(1065,8043501078399339872396),(1066,67624126308374),(1067,34088551882774),(1068,47832917008437),(1069,8707894651364685815941),(1070,8892375591354986004653),(1071,8523849820),(1072,85770296336469),(1073,1013428127551529110),(1074,7969952822025367494789),(1075,9408920459712692412566),(1076,201766424133708),(1077,60480052568134),(1078,9408303396186944430102),(1079,140204713058533),(1080,140204712665269),(1081,8560329705973257527431),(1082,4612194980717128228937),(1083,255033179546521786635035754500),(1084,101709120978984),(1085,1040457421293019305),(1086,8338387735762541396008),(1087,8560329705974398525606),(1088,8523368657784919367830),(1089,30240126828564),(1090,101716972797992),(1091,972894631594926281),(1092,69827377872958),(1093,140204713017532),(1094,9334908288592877338778),(1095,106115355779241),(1096,30240126607365),(1097,972894631259349140),(1098,15053052120388346691657),(1099,139104396026044),(1100,3320765255823988736044),(1101,106115288703030),(1102,72543998542330374161506321),(1103,846777897163399315),(1104,959370087072440467),(1105,968384434159108228),(1106,9408879935013768323241),(1107,139104999710901),(1108,123709488275604),(1109,47834460618772),(1110,9408668240540568223894),(1111,139104999612573),(1112,508967237811183693),(1113,574473094970082794893887996036),(1114,139104395829436),(1115,100617327526020),(1116,8781695141206178586793),(1117,9334881264245931221140),(1118,4612240023311276949550),(1119,140200551833772),(1120,125352715100269),(1121,56631627382820),(1122,950360688727212182),(1123,139102919516314),(1124,46733808001044),(1125,1013428127752855750),(1126,72845197092194933510815880),(1127,68727664812061),(1128,68727060865116),(1129,53198639728292136364343429),(1130,1130527215958171846),(1131,140203706179774),(1132,571992890495352870),(1133,8449626716386238996644),(1134,1017933926403367090),(1135,33854018585810625662386222),(1136,108307264643142),(1137,69823350833184),(1138,17114833134),(1139,55617081735402543207481477),(1140,2292135137996457148764911801876486),(1141,1085491219885859022),(1142,76171182117838041390874820),(1143,139100905971886),(1144,3691421732),(1145,30226466255621554296102916),(1146,563012083076866084),(1147,9335097462319832735945),(1148,9335097462319832735908),(1149,34088551882790),(1150,62871706505693199774892168),(1151,139100905914525),(1152,59380406575172),(1153,486444291267928132),(1154,1126024165750956215),(1155,454892702644117542),(1156,7121271975400315388054),(1157,69827377856604),(1158,1139534965237235890),(1159,53332018634781),(1160,463926291520200745),(1161,77077507372001861825790112),(1162,1085498367650955437),(1163,77078319244940828349309135),(1164,140204578291884),(1165,68727664943149),(1166,454914145604223049),(1167,130300517498972),(1168,869298093920936096),(1169,76171219038349435975631020),(1170,1017933926738911410),(1171,123708950970513),(1172,8412616117598292582454),(1173,563017029805252677),(1174,132506252427473),(1175,8523358240),(1176,846777897297813668),(1177,77077581330138582339649705),(1178,508960089106333704),(1179,8449437548707872874653),(1180,68725651185684),(1181,508960089106333764),(1182,495452588020785190),(1183,140204511707199),(1184,563009333223923732),(1185,8301904132363334828189),(1186,106115557138606),(1187,103915996954781),(1188,8389361747),(1189,68725651447876),(1190,8560320698774472466596),(1191,382843355278901268),(1192,828761849185280148),(1193,5091451855366102777275151107399836),(1194,68010120926460533521105029),(1195,108307600261140),(1196,436895898602676292),(1197,47833118335014),(1198,123709555335369),(1199,8560320682276428357652),(1200,626455695328330927007969018006),(1201,30240126844950),(1202,8560320698775009263749),(1203,47833453846550),(1204,1148524020133961863),(1205,563017031214735452),(1206,62870636653085369849487502),(1207,563005484932964393),(1208,1031443076219117701),(1209,959382182504603698),(1210,1126024165952250003),(1211,4868332964281059952614886513688712),(1212,46732801359901),(1213,35737819324454),(1214,118761685950614),(1215,124258908332187),(1216,118761551200325),(1217,70125667467947571225600133),(1218,972895731307806868),(1219,68727664713757),(1220,77077323003650213278130359),(1221,307043285439372167850207289372),(1222,1085498367650930864),(1223,13825794191),(1224,495452589698629654),(1225,7121298997548305088657),(1226,9408708775686396182673),(1227,562996688168656916),(1228,139650863194285),(1229,106115691372716),(1230,14362534021),(1231,6936754982421794029713),(1232,77077544414117043620905126),(1233,5172633491493489124119296555090064),(1234,9298023809294114586780),(1235,454917993894846484),(1236,120411020517574),(1237,972895730301067411),(1238,140204511338679),(1239,106115557081245),(1240,1031448570488528965),(1241,60480052568102),(1242,69827377668125),(1243,8301904129064263073949),(1244,896317493198864519),(1245,1144046262788087982),(1246,38387490413869084560539692),(1247,60480052314163),(1248,8781695141208258961583),(1249,9408924951217289207968),(1250,7121271975399375741073),(1251,572019281995808830),(1252,1013428677173125280),(1253,68727664943205),(1254,1071983720075149383),(1255,140204712960193),(1256,563012082606833700),(1257,1139543212379906212),(1258,508946894631018513),(1259,5132046386948807711423298992128176),(1260,8523251547150365376687),(1261,463926292795432998),(1262,131398552535110),(1263,1139543212245393585),(1264,9408708773487305965734),(1265,123709488275606),(1266,846777897163235461),(1267,9408979020804318355649),(1268,105014636109975),(1269,1148557009375502524),(1270,463918595878494230),(1271,1044962122310688903),(1272,140203706310846),(1273,9408911461310067622054),(1274,1022420481855627428),(1275,32946770778245046251143196),(1276,1148555356685082799),(1277,8892402626148500578480),(1278,572017630178107414),(1279,508966136420106257),(1280,8523224525002509566087),(1281,869299744128032949),(1282,495452589698654246),(1283,76773873924016205959708820),(1284,8449437547608159715461),(1285,1076461478293684399),(1286,9408978992213794414773),(1287,828762948898250902),(1288,76473819184913246393303190),(1289,70126220906302428157116551),(1290,572019282331623472),(1291,140204511314031),(1292,6936718953624775065733),(1293,56631627399206),(1294,8449568153646822473861),(1295,131951059410985),(1296,132506252411087),(1297,1148548759615291564),(1298,72846304040972138493051015),(1299,6494006103054195196039),(1300,131954818285649),(1301,8892375604550803497161),(1302,972895731106095251),(1303,8560320698774204096645),(1304,8892375605650516533455),(1305,1148557008704118973),(1306,140203907334316),(1307,139104395575453),(1308,309519165997544756919897989124),(1309,8892199939423304261792),(1310,1130533264211607716),(1311,572017632728301606),(1312,4624916812542544200404156116344980),(1313,55528894382121),(1314,139101174472756),(1315,4612194985665198825513),(1316,9408695218151759593494),(1317,563012082606710825),(1318,846777897163571333),(1319,14315051745353585434628),(1320,563009333827960868),(1321,3136320334185749331972),(1322,508960089106317320),(1323,508960090381459488),(1324,46733808017428),(1325,31131979875570177766735876),(1326,17114833086),(1327,131399223705648),(1328,9335079425378516115624),(1329,106115355779217),(1330,1837530776884428881),(1331,99516339626118),(1332,9335083949870273822884),(1333,1130522268155822230),(1334,495452590638030889),(1335,62126769381408),(1336,85767611670581),(1337,572019281995743270),(1338,7121271975400583823526),(1339,1837530776884445216),(1340,53332421550148),(1341,7969930299079227113481),(1342,869298094457921700),(1343,68727664812117),(1344,508960089911697440),(1345,123709488275654),(1346,463924642386993193),(1347,972894631594729629),(1348,972895731106570441),(1349,972894631594729605),(1350,391843407506776071),(1351,62871559003799854209179781),(1352,869299193969549462),(1353,572019282331623504),(1354,563012082607079492),(1355,69827377897573),(1356,564565040962561218607280554141),(1357,563003834994483255),(1358,4362461201),(1359,8389361723),(1360,508963389318750249),(1361,69827176046639),(1362,5111739217637233197269572685824133),(1363,37480832969667857997201452),(1364,33853465129440271045066768),(1365,3320756245875954925612),(1366,127008023158985),(1367,869298094457921684),(1368,118211795820694),(1369,1148550409084133557),(1370,118209782145156),(1371,9335137974922383892649),(1372,247725470584791078),(1373,68726255427661),(1374,454893802491289620),(1375,56631425687559),(1376,56628540219439),(1377,9408974517205159870566),(1378,59380540940324),(1379,56631426146377),(1380,9335138000214372655293),(1381,105007051849766),(1382,9408924972660920287408),(1383,59380540940356),(1384,1139516820879220900),(1385,1148550411634647206),(1386,1787975784867209222),(1387,1085494519158907076),(1388,1139516820744863892),(1389,8892371099301371805897),(1390,17531453724441157293981700),(1391,140203907670206),(1392,8781695141208057897161),(1393,56631627014151),(1394,118211795779732),(1395,495452588758982663),(1396,139105066926284),(1397,68727664844845),(1398,69823350923296),(1399,68726725320772),(1400,108312969494662),(1401,4362559520),(1402,68726255132717),(1403,486445391383535689),(1404,22542538678277),(1405,68725651152941),(1406,117110136283270),(1407,968391031027835037),(1408,50583239294995),(1409,118761685434439),(1410,118761684787223),(1411,69826370822199),(1412,140204713058511),(1413,1148557009375125685),(1414,1837521980522930254),(1415,33853944789827131569438764),(1416,33854018585804027250196524),(1417,631424986680888422989613564071),(1418,8389361755),(1419,1819489987478298665),(1420,8892375605650314944687),(1421,515045322516465967765447049350),(1422,9408924972110090674326),(1423,8265109735504090824854),(1424,7969961829224622252167),(1425,140204511256748),(1426,1139543212245352635),(1427,140203907358892),(1428,1148550411634352305),(1429,959372835784401053),(1430,463926292258414633),(1431,9408924972109419585729),(1432,70126220906306276918108296),(1433,906210194089666827543604756526),(1434,563012082606932016),(1435,1148555357826113726),(1436,132504104681649),(1437,1130504673687797908),(1438,118211594076231),(1439,118211593429015),(1440,9297978721614351212598),(1441,15905824890),(1442,981902929958609095),(1443,968391031363379333),(1444,68726725288027),(1445,8560262142083443769477),(1446,2535548814156867580247910194921476),(1447,972894630655205523),(1448,1148555360040960206),(1449,1148557009308401870),(1450,7969961822618223304742),(1451,972895730502393991),(1452,1040450275608019076),(1453,7564011834922329342097),(1454,140204713058509),(1455,7859141737249454276765),(1456,1144046262788169902),(1457,5302198340),(1458,16845348956),(1459,292764215503224854),(1460,563005485335814217),(1461,1067478469435760772),(1462,98531513046213137300832328),(1463,277331515718200808123054522372),(1464,463906499438460975),(1465,463901001544548359),(1466,2555860939762476901350322098241609),(1467,4787215711311954991283090314657960),(1468,1085497268072390820),(1469,9408695230247461421094),(1470,1076486768202145926),(1471,1076488417469587590),(1472,119859250946199),(1473,69823350890528),(1474,3732416491514292774937048946237510),(1475,139105000104165),(1476,563005484933226569),(1477,68727060865092),(1478,563012082606973001),(1479,486444290798067748),(1480,454910296508121096),(1481,130298906689604),(1482,508963389319012425),(1483,9408708775686396280992),(1484,76171182117838041390915780),(1485,30225949719762040749342724),(1486,8892375604550803300525),(1487,69827377766485),(1488,4868293345967529398097962876371080),(1489,7969961830873688367239),(1490,69521536649080877033783430),(1491,140204712665245),(1492,77078355922233101225754797),(1493,125908511531209),(1494,1148519072331612332),(1495,454917444139032612),(1496,1031443076219551945),(1497,1031448024021876937),(1498,1035925232349929606),(1499,27203708975707367282163756),(1500,8449437547608159789189),(1501,563000535318634528),(1502,1085491219684466848),(1503,131404458352765),(1504,1126026915805282482),(1505,118761551708293),(1506,100065961238662),(1507,132506252402889),(1508,972894630990553221),(1509,132506251952273),(1510,1753173),(1511,9408884439714182586569),(1512,140204511731943),(1513,140203907473598),(1514,46732935602205),(1515,70126147096801536703266948),(1516,139104060186781),(1517,139104999710877),(1518,68009751991577410062631048),(1519,4169401049959085973511),(1520,69277554475036),(1521,292768063391268881),(1522,123709018349725),(1523,118761685926023),(1524,53330676531248),(1525,53330676473904),(1526,9335137996365948010660),(1527,309513120224685469469543284740),(1528,9335137999112780685444),(1529,118761551593493),(1530,972894630654156850),(1531,118211795853513),(1532,72846340893922941463986312),(1533,138003206561927),(1534,62126769496081),(1535,572025879736934462),(1536,118761551274131),(1537,35737349365777),(1538,138554573168781),(1539,8449581680389965119635),(1540,9408884439714383716527),(1541,1062977070777532515),(1542,140202431103130),(1543,972895731106070660),(1544,83017289097266),(1545,463918595274448951),(1546,8781695141207319584934),(1547,571992890495352854),(1548,680113367083835445),(1549,508967235931873297),(1550,1135039063399170237),(1551,120411020517511),(1552,508967236401635369),(1553,1139543212245295261),(1554,34156250045217882449068076),(1555,1062977070777794597),(1556,8892402629996791308464),(1557,1049465172316979241),(1558,53330676531229),(1559,9408924972659376775344),(1560,69521204589670402503540870),(1561,6510092350),(1562,120411020517526),(1563,140204712665271),(1564,72846340934460285912645768),(1565,62126769381405),(1566,13503584177088541343783),(1567,29140413947945),(1568,8523358237),(1569,828762948898160788),(1570,98967322140813),(1571,1040455223679312073),(1572,8338887690853832376467),(1573,8301958157414907936913),(1574,2089249138005804045390101610545156),(1575,1144046262788145329),(1576,123709488275589),(1577,224307687694414),(1578,9408924972660920205478),(1579,16980402364),(1580,59927746158624),(1581,1842018980395655174),(1582,68725986992196),(1583,959366236768223379),(1584,123709689569481),(1585,1139511872942481555),(1586,139104999694510),(1587,8449626711987856973988),(1588,16617114660564635238629881849370001412),(1589,563000534513369133),(1590,131957436235919),(1591,9261134820897629528224),(1592,454910297112125460),(1593,4362584093),(1594,950360688592978068),(1595,9335097462319832539309),(1596,1031442526463664276),(1597,1130507972356915350),(1598,15089760920264280948740),(1599,1071983720276877513),(1600,490936345016475718),(1601,17114316911),(1602,77078355917728951439884444),(1603,138003139313814),(1604,9408911452513974599830),(1605,391853304319385607),(1606,855786745887121574),(1607,55529028624425),(1608,138003005079700),(1609,972894624278814761),(1610,1148557009375207613),(1611,954875284611965093),(1612,9335137996365679403184),(1613,1842034374364053553),(1614,1139543210634780829),(1615,17114316923),(1616,81917307691044),(1617,454892702778163205),(1618,463901001746030614),(1619,139102919237789),(1620,13429734148748914237484),(1621,140204712976577),(1622,8892375605649106927791),(1623,495452590436966473),(1624,495452590638293065),(1625,1148557008368713906),(1626,139104395632814),(1627,132506252386505),(1628,1013428677374386333),(1629,508962289807368260),(1630,508962288800735305),(1631,7859258841836291530886),(1632,120410953269398),(1633,8560320698775210991749),(1634,47832447107091),(1635,563017029335531597),(1636,17046183968),(1637,1918587496001439842308),(1638,131945757745184),(1639,53332488618047),(1640,69521167673662057521266822),(1641,9408884439712303276198),(1642,10469777441),(1643,132506252320928),(1644,62127776063527),(1645,123709488275652),(1646,7859159740101682143365),(1647,1040457422299799716),(1648,118761685573767),(1649,118761685328007),(1650,9335083949870810767524),(1651,1035942826683719814),(1652,71939646596776408078729384),(1653,4685864849675141890092),(1654,1013429776953213073),(1655,123709689569425),(1656,68725651447828),(1657,30829305680793252013326340),(1658,9408884439712303341743),(1659,8523620417),(1660,463924642588205063),(1661,18611017558423014092934938014148599854),(1662,1071983720276615337),(1663,2080855),(1664,2656412220204165152772),(1665,8560329707623531487365),(1666,30225101070441715888963590),(1667,508967237542551600),(1668,463926292661215268),(1669,6936804533563036868742),(1670,7121298999746992775313),(1671,495452587550908438),(1672,1148524020670062645),(1673,572013781216305199),(1674,118761685704851),(1675,1026935627428962436),(1676,10469515297),(1677,7933045816480721158278),(1678,563012081533165641),(1679,1067448230181314708),(1680,29017651170518961356374044),(1681,631421661064923781390836826246),(1682,69826572550223),(1683,563009333559468052),(1684,12818325536),(1685,55528894382125),(1686,9408681751339047633046),(1687,8560329705974398263431),(1688,1918587497101152796676),(1689,3959857172),(1690,68725181423645),(1691,1148555359906357420),(1692,70125999545369695016329352),(1693,1071983720074371111),(1694,563003285440184340),(1695,963883583378350217),(1696,105558955188277),(1697,1071984270166999175),(1698,132506251927697),(1699,3800484190580187258921),(1700,463904850171043881),(1701,463901001410486280),(1702,53332488618001),(1703,38387896242231008649756716),(1704,1031444175731146949),(1705,9999671349),(1706,69823350833181),(1707,12885942320),(1708,108312298430598),(1709,34088551759905),(1710,1139534413736378525),(1711,46733808017437),(1712,31131795439656287464644612),(1713,3800484189480675614761),(1714,161082346160172),(1715,17531343052985563626119172),(1716,68726725238869),(1717,4362412049),(1718,311994743623349224523654709292),(1719,1035941177416278183),(1720,1126013170231779475),(1721,572013781216305193),(1722,4612194981816908029993),(1723,8523849836),(1724,76473450452639872719429652),(1725,139104395731117),(1726,563005485268770889),(1727,3959857188),(1728,14942326625993236824068),(1729,454917444138770437),(1730,855785096552529959),(1731,3726683708984293662752),(1732,69826370871355),(1733,549493036112338963),(1734,14646962515047495122948),(1735,68725181227028),(1736,62126769553449),(1737,8389492827),(1738,8389492795),(1739,77077839584557265688633541),(1740,7674732831760427630725),(1741,4612194981816908292169),(1742,62126769553453),(1743,62129789599789),(1744,549473243359518746),(1745,436895898468458528),(1746,3099179116718851145732),(1747,30829748429675369062522886),(1748,906210194089666827543739220009),(1749,563017031214809165),(1750,1819524072808636460),(1751,1040457421293019176),(1752,532503),(1753,8892402629996791070865),(1754,4362584081),(1755,454910296507981865),(1756,67627347927078),(1757,25389471592473590640033798),(1758,571987392802971689),(1759,563012082606710829),(1760,56630687752199),(1761,56631426015279),(1762,67625804152854),(1763,140204712976448),(1764,7583948848),(1765,454889953395015685),(1766,37936372719621),(1767,571997517086064444304044474523),(1768,37480242601799905253621788),(1769,1148550411499913318),(1770,8389353557),(1771,131406270963909),(1772,1148542164492001458),(1773,69826572197929),(1774,55315034761450421757214855),(1775,140204713058497),(1776,140204713058368),(1777,70125261608051102956265608),(1778,950363987329343654),(1779,81920394698793),(1780,309518863434048459936100630572),(1781,2535578529251835695787277539459116),(1782,619035913110468662295442718866),(1783,8892199942722308972713),(1784,37783433377467387991244846),(1785,105565935550637),(1786,88255274414892394825711620),(1787,810733704968315012),(1788,508966136890007569),(1789,55528894308372),(1790,4612172462718655832137),(1791,14905541203348301398060),(1792,16979378263),(1793,563005484463366173),(1794,72846304040972139433107652),(1795,1819484489450373164),(1796,27203708975713964821717033),(1797,436891499951816733),(1798,1008892084880941089),(1799,959382182504603684),(1800,1044962122512515238),(1801,7121271975400583823510),(1802,8855301950424768430248),(1803,8523251547150365376647),(1804,26391030702085),(1805,34155475169369098644021280),(1806,72544257071514820376068260),(1807,490917101146767368),(1808,2068966728402263082455494190874630),(1809,30240126771219),(1810,4169369527510876299296),(1811,140204712509597),(1812,1148550411634647238),(1813,3763586205431351590988),(1814,563003284903239712),(1815,8892375604550803497156),(1816,1085491219885834400),(1817,13429788191944442880044),(1818,1783494178157273166),(1819,9408699766837807055016),(1820,8486488680986473775304),(1821,217707664891948),(1822,1148524020133707828),(1823,68727060865075),(1824,1076479072627450006),(1825,549471593487933463),(1826,35737148137504),(1827,53332488618013),(1828,68727060791341),(1829,532528),(1830,118761551470739),(1831,8855504620655411175605),(1832,29140346839060),(1833,35738288988177),(1834,9408979013648633036854),(1835,29017651170518961356316700),(1836,810733704834072711),(1837,65289853518020263967645828),(1838,123709488275616),(1839,72846562326892370874613828),(1840,7121298993149788815517),(1841,16624611785777595736539140),(1842,508966136889843753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x399e71483290829 0x1482734c3811111 0x298c0544e6b909e 0x121c2428e6a9cdb) (w 0x39be1b786e49cd7 0x2a52738c741002d 0x2afc5b94e738b4a 0x2db631e8b6c957f)) (q (w 0x17a25b9c3e70ba9 0x101c2d485f104c2 0xc92333c6670cd6 0xaac6864e758572) (w 0xf0c00d85049a1b 0xef44ac419d833a 0x28c62f78a3092b3 0xffa73bc3ff084d))) (q (q (w 0x39e6211842b007a 0x34be2d485f31a5d 0xc2273dc4130a49 0x36ca73ec2c90222) (w 0x15c444c42ab8556 0x2dce5b985269cff 0x3962076c0f301d9 0x35642a34e59801a)) (q (w 0x1b045a84d598a16 0x3a0e1ef8ae49d03 0x1bb4632826511c9 0xdbc5394c658d76) (w 0x3a1e132866a9d0b 0xb6016847107c1 0x1834238c90118e1 0x1a8418249018782)))) (q (q (q (w 0x2afc16c4e898de2 0x36436886d50d1e 0x95a745c2b310a2 0x45212bc3270456) (w 0x3a36290852709e6 0x3a3e48d8693187d 0x3a463cc889d0f59 0x12140fb826b0d15)) (q (w 0x2b4c3298415036e 0x38a62f78e290652 0xff4749c60b1aed 0x384274ac4270776) (w 0x3a5e1f387a9036e 0x7d40c38e9316f1 0x3a543d485ef1d2e 0x3a441008e290f62))) (q (q (w 0x1ebc3cc878b0f52 0x1e8429587a50332 0x2cdc20a41f58a62 0x38a62058872966f) (w 0xf5427780ef0a21 0x16a47148a2f001e 0x207452f8ae09d23 0x35c3e982851156)) (q (w 0xbac0038837100e 0x182c11b862714fa 0x6ac2e485c70776 0x3a4440b82c10b52) (w 0x13d446e48378be2 0x22fc74385e69157 0xb0406982e705fa 0xb9c180870091bb))))) (q (q (q (q (w 0x20dc39d4a5f8582 0xc3239dc5a90356 0x7744e0883784ca 0x105451588dc9383) (w 0xc34245832708aa 0x3416085a90bd2 0x13cc277869f0432 0x237627a80cf0196)) (q (w 0xb0419382fd05cd 0x2b6e56d86389d23 0x17242e3846f07c2 0x34c420833f05be) (w 0x1a7c10c800b0b52 0x13d406784f309de 0x3a4446e85e681a7 0x34e2d480cb01a6))) (q (q (w 0x44422a8a2b0829 0x179c186848b1376 0xcbc362800d0bd2 0xb0406986a91232) (w 0x13d610c821b0b52 0x17242e3846f15b5 0x31442082e30eb2 0xcbc27a8a5f01de)) (q (w 0x25fc35f832b0d8a 0x16a410c80d30d52 0x1aac36740d38582 0x3bc065873b0d52) (w 0x171c305823705d6 0x77410e81ab18ee 0x34c00582c10b52 0x171c3138e8689eb)))) (q (q (q (w 0x1aa410e82e30dce 0x32c4e0830d0612 0x122c06982c1018a 0x16a427a85e70bd2) (w 0x171c11b82ea8e77 0x23dc57448dd8356 0x209c2c4881a91ef 0x10b42178597103e)) (q (w 0x1b1c2288cbf11da 0x33c20a86a911ee 0x302438d89c10222 0x122c39d88dd043a) (w 0x34c27a85e90bce 0xb042d4800b001a 0x10be00187a281a7 0x38a400744f58f4a))) (q (q (w 0x23742e480310eb2 0x34c16085a90356 0x354471784548e77 0xc3419786a909da) (w 0xb042f1841500ae 0x16a458c8b9d043a 0x3a40fc65509ea 0x23de0f088ed835e)) (q (w 0x23dc4bfc965001d 0x207c2f488f783c2 0x207e27a85a901a6 0x25fe00781af12fd) (w 0x34c2d488f70bcd 0x14242e448f789ea 0x22fc35481ab11ba 0x270418689bb0dce)))))) (q (q (q (q (q (w 0x25fc0f085e900ae 0x13d406982c10b52 0x28bc007450991ee 0x23dc284881f1c52) (w 0x25fa284c0d30b52 0x21ca40fc5a901a6 0x195431c48738826 0xbac2e38455067e)) (q (w 0x3c0188af107ba 0x23b42e446558b52 0x1cec10e89250caa 0xb042f485e503ba) (w 0x1424439881f01a6 0x1b5c31c46558b52 0x87435481dd0e36 0xbac22a892509e2))) (q (q (w 0x17242e3875907ba 0xb0439d800f035e 0x16a4439881f01a6 0x142432a840d080e) (w 0x18bc45f86c681a7 0x1426228832f0c66 0x1eb232ac2e301a9 0x243236bc0d30bde)) (q (w 0xf74534473b89e2 0x355a40fc1af08aa 0x23763cf87b1050a 0x132c5ee48f78f32) (w 0xc3c65988f6921b 0x207c0078e7d09e6 0x17cc16085a90e76 0x103420980d30bc2)))) (q (q (q (w 0x80421448f78dae 0x26ee3d08799095a 0xb0473e8bb90fe5 0xd607880349383) (w 0x17c44ddc9bb0f15 0x28ae06983e70be6 0x1b1c45f81ab0fad 0x1c0418686a9024a)) (q (w 0x16a408884f301d6 0x2e7c40440eb8582 0x58c1ce88070ffe 0x22fc09988531896) (w 0x496046845106c6 0x214c05180a704d1 0xd3c4a3833d024a 0xf74078803505d6))) (q (q (w 0x234075800f035e 0xb044e0830f1456 0x104c06985e10bba 0x1b3c3d7403588a2) (w 0xf7435585cb0c16 0x147c00786a9035e 0xb042d4830d0222 0x23dc20980d30bc2)) (q (w 0x8c5d087228147 0x29c4d282ea814f 0x146c0078597030a 0x11ac28486a909e6) (w 0x16a42df8c050c66 0x17bc2f985f10582 0x23dc01a841301a6 0x172a053c0a30dae))))) (q (q (q (q (w 0x1e7a075c1af07ba 0x16741358163073e 0x35429b82e10476 0xd8c17f813116b2) (w 0xb42168e7d117e 0x1b1c45f81ab0b96 0x3c27986a9065e 0xb042d480a701d6)) (q (w 0x104c06985e10be2 0x1b5c47b803508a2 0x24411d40358146 0x1fcc4a281ab0c66) (w 0xe244cd82291cfa 0x28c01a82c1061e 0x172a01ac0d30bc2 0x28245268031183a))) (q (q (w 0x16a473e87f3035e 0x34c2f085ef0582 0x28e21187a08123 0xd740a2817b1375) (w 0xbfc29185371332 0x29bc3fc40a7861e 0x165c3d340d58f9a 0x35421184930952)) (q (w 0x1c8a06ac14502c6 0x2740518493015a 0x3541ae82170456 0x1514053830d0a3a) (w 0xc435482eb0d82 0x13c41dd802d004e 0x6bc22a85cb124a 0x17bc2f882c10b52)))) (q (q (q (w 0x34c2f083e70be6 0xc3c36b840d0826 0x28e47b80350122 0x13cc6e786550b95) (w 0x16a4051800f07c2 0x104c06985f10582 0x24647b80350122 0x1ebc0b085630d99)) (q (w 0x115427886a90d56 0x182c2df8c1d05d6 0xb042d480350122 0x103420980d30bde) (w 0xc2201ac7a311ee 0xb0418789b9022e 0x1e8c01a8bcc8123 0x22845018304806b))) (q (q (w 0x246160830f0122 0xe6c14285890fa9 0x28e10b8363117e 0x1234134826b1c95) (w 0x28c1868057082a 0x17742f985f10582 0x28e36b80d30bc2 0x8743c782350159)) (q (w 0x1ec4ba832b1c96 0x12342428aa5001e 0xb8402b8415089e 0xb042d48305061a) (w 0x24470a86d70be2 0x23bc2f985e1006a 0x28e06985ef0146 0xe6c053c2850f31))))))) (q (q (q (q (q (q (w 0x17cc051836301ab 0x29a051c6d701a6 0x29e36b80d30be6 0x3ae17585c10a21) (w 0x15c28c8afd09ba 0x28c1f382c10202 0xc32051c0d3006a 0xb040518125857e)) (q (w 0x1e9406985e1014e 0x34c2f080910f3e 0xf6c2884091806a 0x3c0888c5f1b9e) (w 0x104c2758afd1d06 0xd616080350122 0xd4048c1110a51 0x44c29440a389d6))) (q (q (w 0x8a607b8e82814f 0x29c11480a3001d 0xbaa051c03509d6 0x20da053c1ab06a2) (w 0xb0410e87db03ba 0xd3c0984229806a 0x151411481ab05d6 0x3bc1608c5f1892)) (q (w 0x1e2a098c5a912ea 0x9a63cc879f1ad6 0x251415fca0b0fb5 0xc3c5578951066e) (w 0x872197c0350582 0x2544235c32b057e 0x3bc01a82c11142 0x1eb2284c5a912ea)))) (q (q (q (w 0x268428dc79911ba 0x3bc19780350602 0x34c2f785f30262 0x14242d489750656) (w 0x2d84243810a8b83 0x8d44a980ad07b6 0x170410b834f0456 0x1ec066897509de)) (q (w 0xc042f682670016 0x3401a85a90a12 0x4c4077832f04d2 0x34c2f885ef0be6) (w 0x34c27782c101d6 0x1b0c4d040eb81de 0x1b1c229866a8217 0x4c43608d968263))) (q (q (w 0x216c00781e10bda 0xbac1a7823712a6 0x16a410b82190356 0xd406985ef0582) (w 0x17cc28d413181d6 0xd408580d30bde 0x8d62d482c10d52 0x1f6c19588ed05d5)) (q (w 0x4c411a85df03c2 0x1aa4075803501a6 0x1442098c5a90582 0x1f6c10e86631aa2) (w 0x4c435e86bf014e 0x16a416086a9006a 0x254423582e68263 0xb042d486a90262))))) (q (q (q (q (w 0x312c1344131806a 0x307428985351702 0x339422a423586ba 0x354416f85cb046a) (w 0x22243d7423589da 0x1b7c134c79f06ea 0x8d417585bf0f62 0x18f43308a0b0cc6)) (q (w 0x16a43ed8229043a 0x17bc2f985f10582 0x1a7c051803501a6 0x30ec3cb42358262) (w 0xbac19e87990f5a 0x107c28c42df830e 0x18f41868c210202 0x6dc3d885ed117e))) (q (q (w 0xa140fc81f30b12 0x1e943cc87a10f5a 0x17c416085a905be 0xd406985ef0be6) (w 0x8d409884dd0146 0x6ac63341318f3e 0x16a41ed813105bf 0xa1433d4131865e)) (q (w 0xc141708dec867b 0x86c33586c3117e 0x1ec2170c1e10582 0xc3c1718ce504d2) (w 0xb844d0821d1416 0x3c0f085ed0c7a 0xb0409880f701ea 0x3ac01a80d30bde)))) (q (q (q (w 0xf6c16f8451089e 0x22fc74341318b52 0x25140d58a7c84d3 0x376422a42e19336) (w 0x33fc3d242e38cbe 0x7842f682e30146 0x16a41608131006a 0x18c419f82348147)) (q (w 0x216c552832f05d6 0x28c00780f7035e 0x3ac16085a90262 0x385c50582e08147) (w 0x7842f682c1061e 0xb82075c0350b52 0x4c61878841141e 0xcdc4a28343057d))) (q (q (w 0x4c4062800f149a 0xb04187832f01d6 0x44c50040eb806a 0x8d627985288263) (w 0x1e9215fc0030f4a 0xd400182bf0222 0x3c0898bcc857f 0x1e92171c2c11412)) (q (w 0x3664391432f8226 0x172c537816304ce 0x182c197800f035e 0x18f4610867b0926) (w 0x16a417183010bda 0xa1400180350be2 0x34c2f986d70bde 0x26c436a42e3857e)))))) (q (q (q (q (q (w 0x1ebc3cb85631296 0xd8c18681dd128e 0xb042d482eb0736 0x9a4186432f850a) (w 0x1740db84110bda 0x6ac0fc81f3001e 0xb042d48187035e 0xcbc01a80d30bde)) (q (w 0x1b5c14282bf05c6 0x25444568a0684d3 0x177c37542bf8582 0x8a445f86c3061a) (w 0x1e62171c0d30582 0x1e8c06985f304d2 0x78409242698146 0xb043d78d8f02c2))) (q (q (w 0x4963d1828501ae 0x1aa416f84dd12ad 0xb8c32f86e708aa 0xd8c44487d51982) (w 0x7842f6830d0c7a 0x1f446c787b314ce 0x4943e787d30006 0x28c01a82c10b52)) (q (w 0x35c06985f30dae 0x363c0b0412584d2 0xc3d287af0226 0x9a409287a301ae) (w 0x496075879f0146 0x9a60ee83010a81 0x172c318888d0439 0x299c01882ff025e)))) (q (q (q (w 0x198c47782eb05ca 0x6bc40f82690bda 0x16a439d8113001e 0x13d409280350582) (w 0x44427a40318146 0x13d2018c0a30062 0xd40518031046a 0x17b4743830c846b)) (q (w 0x1cec40f800f03c2 0xd4051803109ea 0xb0409280d30bde 0x20e2134c2350b52) (w 0x1fea16fc809067a 0x1acc3898815067a 0x2b216fc2df0dca 0x3ec01187230052))) (q (q (w 0x35c3cc82df026a 0x16fc31882eb055a 0x23bc1b186db0c16 0x198c2478487061a) (w 0x1b24160863d0bbe 0x1a7c2c68477046a 0x13d4134852909ba 0x28c07581250062)) (q (w 0x17cc01a85f10bde 0x299c6f6402981a6 0x18c417582fd0452 0x3c36d81af149a) (w 0x17b40ee81e111de 0x1cec294869f0052 0xd4051803109ea 0x8d42d482c1024a))))) (q (q (q (q (w 0x17b40ee81208053 0xa429b8a6b1c82 0x28c01884f504d2 0x49406985f1006a) (w 0x3ec05340298b52 0x1f7c45788bf103e 0x8d401486bb14ba 0x28c09284f50e76)) (q (w 0x7d2014c5a90582 0x172c62284750996 0x44c29985351aa2 0x21ec22a80290b5a) (w 0x7842d485e90be2 0x1f404d805a8063 0x14a201ac4750996 0x17c401a853509d6))) (q (q (w 0x7842f686610bd2 0xa42d485cb188a 0x1b9c186403590f6 0x5ac3c9407d8d52) (w 0x11546a880348147 0x14ca01ac00f0062 0xe2c18686a70a52 0xc6c4628528814f)) (q (w 0xc401a80a70a66 0x17a42f8887b0052 0xc600781e10b52 0xc4319810b1645) (w 0x3c22a81e10b52 0xd66a885c48063 0x198410e85330c66 0xc3437582c70bba)))) (q (q (q (w 0x29e2d4838b18f6 0x30240d18d2d0439 0x11d2056c5f30ad2 0x2ddc04981490b2a) (w 0x144409986331cb2 0xc2c46282c7117e 0x3544056831b1372 0x29c01485a90a66)) (q (w 0x1154209840b00ae 0x14d4007803103c2 0x3c018840b0826 0x3c20984f48063) (w 0x34e353850a814f 0x34c1868e370fe5 0x78401480a71aa2 0xc600780570062))) (q (q (w 0x24ca053cd510159 0x11bc16385c70346 0x17cc2d480ad00fa 0xc405384f719fa) (w 0x11540f0841300ae 0xf044814031801e 0x120c29d88de80fb 0xe6c37282450ce6)) (q (w 0x217c35686cf08ca 0x90422e8898814f 0x2a7c1d0839d0daa 0x1a4c46c40ad9776) (w 0x1934232886881a7 0x14ec356885f0d9e 0x222424186ad0da2 0x3ee34c83f081d7)))))))) (q (q (q (q (q (q (q (w 0x48650d8c3d10d5 0x1aac34789dd0de1 0x4ce2d189cc824b 0x7d61cd82230d9d) (w 0x116c485845d1901 0x8d62f98d028453 0xea2068c05701a1 0x14c4443426981ee)) (q (w 0xb8e36089ac85bf 0x381217ec52f12b9 0xe24170432f8a5e 0x23e005808e85c3) (w 0x2902085c69d0215 0x32141ad433781ea 0x9ce1398cfa867b 0x2721adc1e91139))) (q (q (w 0x96605980ab04b2 0x309a1aec4cd1599 0x13fc36a831f0c16 0x347c1ac43898776) (w 0x1da43ce43a9980a 0x26bc094822687b7 0xf4c56b42278d8a 0x179c12a8ce887e3)) (q (w 0x1b045e844118d0e 0x11ae45f8c8c883f 0x179a247cb291599 0x13de34e891904aa) (w 0x23c2284ce2b0d35 0x37c228ccd77044a 0xf4c22a451b8d5a 0xcbe1978a31188e)))) (q (q (q (w 0x1506357853b0da1 0x368a2b4c4bf08a9 0x19a469b449d893a 0x334210dc2190436) (w 0x29d22cac00d0222 0x1f843fd45bf861e 0x177655c81f28b83 0x17862f883d90b91)) (q (w 0x19362d485f110fd 0x6bc0d3842d0821 0xff45bc85a90bca 0x5c45f144118bde) (w 0xa5e2698296885b 0x176a09bc13710bd 0x246232ac247049e 0x704742466b8cc2))) (q (q (w 0x1b1e0e088488d8b 0x1b4a36bc4ed1765 0xf4c6f146d396e2 0x268c63782ae8db7) (w 0xe2c1db83b30456 0xabe0c686fe8457 0x15821d9cc611695 0x141c28184e109c6)) (q (w 0x1b9e16083088a07 0x2ea2380c4050885 0x1194529434b8696 0x1c8e1e0850718e2) (w 0x1da62a6855f1551 0xe144cd888f11cd 0x8e4239863a8f1f 0x11ce30c8d768473))))) (q (q (q (q (w 0x19f23d9c4af1a99 0xa2460147cd942e 0x1f463948a4e8f9f 0x29923e9c3bb13a1) (w 0xbda3eac60d1692 0x203c36647d792ce 0x1f863348a228fb7 0x1ddc226861d1ad1)) (q (w 0x20266c488988fe7 0x205610e89191209 0x178e29485e30de1 0x164a40fc47b0899) (w 0x20de2ae80ad815a 0xe7c11f82450bb5 0x271411545db8caa 0x2cfc2ec40bf817e))) (q (q (w 0x1a6426e869505f2 0x20e61b586f68457 0x1ad635a83791ce9 0x20da42dc6151cc9) (w 0xac570483782e6 0x21a62298e808057 0x2982029c48d00a5 0x6e42ee448d912e)) (q (w 0x21fe4a2879a8bbb 0x123e26685f5091d 0x1b92446c45f1255 0x34e1b781c101a6) (w 0x22762d485ef1739 0x23161a1829f0769 0x2a3246ec6c10dd9 0x155c40b40fb81f6)))) (q (q (q (w 0x101c297802a8aaf 0x239e195821c8057 0x120c44c85bb161d 0x9d458748ed8dca) (w 0x39ec00748f79132 0x1e263c4879a9207 0x79a482c2bb1cc5 0x61c650492b84ba)) (q (w 0x254e6298ace9267 0x49e36081271145 0x2dba4abc17d0b35 0x1b542d9895d88c2) (w 0x3942808c6b063e 0x155453f89390d22 0x91c43b49678566 0x21de159885705f2))) (q (q (w 0x10ea04ac1010129 0x246419a4405880a 0x1e6a4d1c21d070e 0x12c21e49a5861e) (w 0x15c21e405980b2 0x1e5c69a87a29363 0x32dc27a49b98f5e 0x27063d68bc71377)) (q (w 0x1eee3dd80030f71 0x271602580490615 0x4444d58c351689 0x14c444949cd8a5e) (w 0x2806559879a93bb 0x1e6a4e0c9c10f41 0xd1c2464a039656 0xb6a1a3c30f156e)))))) (q (q (q (q (q (w 0x2262246cd77044a 0x1e8a503c37b0706 0x15743dc4a0f973e 0x15f43d347b98aaa) (w 0x2ed2515c9c11447 0x29061d88def1652 0x852413cab3104d 0x193c3bc872b0c36)) (q (w 0x1abc2eb85d90902 0x1b543688a9f0d1e 0x20ec3e388350aba 0x266c11e89d91566) (w 0xb0418781b7128a 0x16fc1a18345104e 0x278210ac2c10686 0x1ec41c589691482))) (q (q (w 0x27043d68a2b042a 0xd1c3cd82c1061e 0x60a10ac7ad0f36 0x204c40d430f89a2) (w 0x120631586e0868f 0x13523e3c8ab08a9 0x1a4c36744d5890e 0x209e3068dfc9027)) (q (w 0x135241dc9b70f69 0x204c16a446d88da 0x2fe0be80be89ab 0x240a409c39113b1) (w 0xe2c1a548ab956a 0x23d630688f48697 0x2262481c9470299 0x3bc17544db89b6)))) (q (q (q (w 0x183439c4945858a 0x17ac6eb84428e73 0x8fc0cb44418882 0x43c00d86fc832f) (w 0xb4c16a8d2b0e1e 0xacc47d82f9198a 0x30e48d80c2821f 0x110e17b890505f5)) (q (w 0x264a482c65f0ddd 0x14320ddc9950376 0x2604577499389da 0xdbc0f549818c1a) (w 0x26de4f78a12932b 0x110602480550881 0x2a2c07b802f18e9 0x27664d48454805f))) (q (q (w 0x1672165c2cb0f8d 0x1ae436747c78996 0xb5427f86d48d73 0x284e3068e3f15de) (w 0x1c0622a8c610e01 0x143241cc3651071 0x1e6a515c6bd1ab2 0x1aac48f4345868a)) (q (w 0x215a48fc6e90d12 0x164c6678a4182ae 0x2936526879a949f 0x1e6a52fc5f51829) (w 0x1346734885910a 0x14c045896d0152 0xd762fa835c80a7 0x14b4544888708a9))))) (q (q (q (q (w 0x298629689a909d6 0x165a26bc4d70f35 0x29ae60f8a6998c2 0x165a53ac0f50f35) (w 0x114c71c4a7d8992 0xb16162879a9517 0x9042d38bb705a9 0x240a2d3c39d0742)) (q (w 0x2a8c33e40f581ea 0x89450a46478c8e 0x1b3c11083229207 0x28b2191cc590742) (w 0xd3c3cd40cb8196 0x67e0cf879a869f 0x1e6a172c2e50f35 0x21043cd42e985d2))) (q (q (w 0xb9e173879a9083 0x1e6a1a1c3430f35 0xbb43cd42eb85d6 0x210e421879a85db) (w 0x1e6a07cc2cf01f1 0x3bc3cd40f181e2 0x3de07b879a81df 0x1e6a18ac3150f35)) (q (w 0xc443cd41a5834a 0xb06160879a8623 0x1e6a161c2c30f35 0x69c3cd433f867e) (w 0x6ae0d5879a834f 0xc6a0d7c1af0f35 0xb3c18b431b859e 0x6c616781b0862f)))) (q (q (q (w 0x1e6a1a9c3530f35 0x22ec3cd435186a2 0x22be457879a9177 0x1e6a498c9310f35) (w 0xb3c1984947928e 0x28b651d879a8663 0x1e6a4f2c9e50f35 0x23bc3cd495192a2)) (q (w 0x2836506879a91df 0x1e6a504ca090f35 0xb3c1af49f593ea 0x28ee548879a86bf) (w 0x1e6a546cad10f35 0x2bfc3cd4a919616 0x2a6654c879a954b 0x1e6a432c8650f35))) (q (q (w 0x2b643cd487190e2 0x2ace5af879a955f 0x1e6a55bcafd0f35 0x270c3cd41438286) (w 0x24de49b879a9387 0x1e6a453c8a70f35 0xb3c5eb4ab99772 0x2b5e5a3879a95a3)) (q (w 0x1e6a56ccc430f35 0x308c3cd4adb997e 0x2bc6653879a95d3 0x1e6a0fec1fd0f35) (w 0x28443cd4afd9a16 0x226e44d879a9423 0x1e6a16bc2d70f35 0xb3c22449139226))))))) (q (q (q (q (q (q (w 0x5860b0879a8893 0x6d219cc3390f35 0x1c3cd41b5859e 0x7360e6879a800f) (w 0x1e6a2c7c58f0f35 0x318c3cd489f913e 0x28be517879a95ff 0x1e6a19ec2cf0679)) (q (w 0xb3c4b047858f0a 0xd5e167835692c3 0x1e6a2e8c5d10f35 0xcdc3cd456d8ada) (w 0x2c2e65a879a866f 0x37da134c2690f35 0x39343cd4b23859e 0xd6616783589657))) (q (q (w 0x1e6a59fce4f0f35 0x2d3c3cd4b479bba 0x2286450879a9693 0x1e6a5a7c2cf1cb5) (w 0xb843cd496992d2 0xafe15f879a85c3 0x1e6a4bfc97f0f35 0xb3c72c4a6794ce)) (q (w 0x287650e879a96b3 0xea2014c0290f35 0x16fc3cd42cf859e 0x1046208879a8753) (w 0x1e6a2dfc6e70f35 0x23143cd46e79676 0x25164a2879a918b 0x1e6a44ec89d0f35)))) (q (q (q (w 0xbc3cd41bb8376 0x2a1e543879a805f 0x328a07ac0f50f35 0x17821e4c3c91192) (w 0x1d5c06145e18b52 0x1ab43068d251ad2 0x162c2c18a068eaf 0x281e6e68a388f37)) (q (w 0x1bf41bb837d0e5d 0x3943f882da9677 0x2d7e337835a8fe3 0x2d860fb8d3b0851) (w 0x189434684690b99 0xdec1c1851a96df 0x17aa28dc5830b16 0x22e434e86a31626))) (q (q (w 0x22e6206822f0cbe 0x2c4e3d48b8b0f59 0x23ba5bbca970f51 0x16f44e7888b067a) (w 0x338c380843d07ca 0x113c0638e8d0012 0x389c5a9848b0972 0x297447282650a5e)) (q (w 0x1b0c16186a8867b 0x22641e3873887cb 0x10f63068d69101e 0x19a225cc58f0ba1) (w 0x14bc59845bd9416 0x95412f80b09117 0x21a20bdc94702f6 0x167c5de8c61188e))))) (q (q (q (q (w 0x25fc351850e84ab 0x10ec222804d156e 0x27a4378443b9692 0x2f3c32f85f90042) (w 0x1484351869f0a4e 0x177c5a54021880e 0x33844f4800f0de2 0x1484279869f0a4e)) (q (w 0x150c37e450f880e 0x35943fa459f95ba 0x2a222efc60d0c2a 0xb7a3fac4eb0a5a) (w 0x2f0c00742df89d6 0x27a629784eb1642 0x27364f482df1399 0x45461a8b450a49))) (q (q (w 0x2734275852f17ce 0x30d422a452585be 0xb7c29780c510c6 0x13ac297850d0a4a) (w 0x14963568d4e85bf 0x2a12408c5891021 0x359a431c2f50d2e 0x294439c8a9f003e)) (q (w 0x1b0437447398c1a 0x7cc1118d7693d3 0x291444b42238312 0x31445f88cda9417) (w 0x31fa590c2df0dc2 0x174c5aa4b318cce 0x2afc59d4b4b87ce 0x2d5634c84e305ea)))) (q (q (q (w 0x48a431c1c110c5 0x2de643183631906 0x2e2e249809d12d9 0x53e0a7815105ed) (w 0x5460df810905f1 0x372a5cec1891c3d 0x17ec2e24ba180c6 0x18725d4c3d30c4a)) (q (w 0xa541d84bb388ca 0x15ce41c8572852b 0x2ed60728c3311e2 0x155449c838918b9) (w 0x92c12788fa8713 0x2ede1e78a54849f 0x35fc6ca818f1765 0x1aac4674bb38422))) (q (q (w 0xa36138828c9773 0x3e25ddc0d712bd 0x144c35184ef1986 0x3e62fd83d50a16) (w 0x2ea40378bf908a9 0x1a8c2768ad1001e 0xf5428589711802 0x101207cc0f90bf6)) (q (w 0x3a202c4550976 0x12ee1ea80f91692 0x101620284c50fb1 0x131651786a310c9) (w 0x13141ea84050975 0x2ec207cc5fb01f2 0x1e9207cc0f909da 0x3e429684058aee)))))) (q (q (q (q (q (w 0x3e607c85310f4e 0x1aa225dc0570ebd 0x10642e644c5858a 0xb844d2830a8833) (w 0x17ee55a8a3a89df 0x31e456b80ef001d 0x1d7e01e86fe8d47 0x20da3ecc24f0dc9)) (q (w 0x1b44357859308f6 0x28ac5a248378aba 0x21964438a610812 0xa0416982250cf5) (w 0x72602281c88503 0x221e44c880f1629 0x25c604380f10299 0x143a515c36310ad))) (q (q (w 0x143e623852f18c2 0x362a530c4970cf1 0x1d1c73c44e389c6 0x191c66c8db88e8f) (w 0x1a646bc46478c7e 0x3622071c0e312f2 0x25e6587882f0906 0x1132568c37503e9)) (q (w 0x36e258ac5830b16 0x219a5d4caa3047e 0x6ac12888bf156a 0xdc2814bb1835e) (w 0x2462798090977b 0x2f5e47d804110ad 0x24e41598c6b1769 0x187413a8dc8976b)))) (q (q (q (w 0x1c7c37b87290eee 0x256436a819b0e2e 0x1a4435786b1063e 0x24e407285ad14fe) (w 0x18743498c6a8c3b 0x2b54281461d94fe 0x31742d9831e8e2f 0x10f2394c5550daa)) (q (w 0x246c6ca87091a4a 0x1d1a21ec60d0d5a 0x12a44c547098e56 0x2b545b187508e8f) (w 0x183e3078a7914b2 0x239452e87dd0dc1 0x108c01e860e8fbb 0x3941e4403d8952))) (q (q (w 0x1a3c5c986de8793 0x2524553460f8d56 0x2a9a36fc4e109fa 0x14042d8869b0a7a) (w 0x89452c82d10dbe 0xffe1ff8b908a7b 0x29a236fc3530dc1 0x282a4acc52f018e)) (q (w 0x188c1fe87ab1a92 0x1e841c083c10f52 0x1e644c5c3bb0f3a 0x18bc49384549417) (w 0x5fc45386e10d7a 0xd6c3c58bd5148a 0x1eb43d083c10f52 0x1e644ac8a0b0f3a))))) (q (q (q (q (w 0x25640954a0b8032 0x121459185268257 0x14ac4ab85970a1a 0x6643d28c5109d6) (w 0x11245058504890b 0x255e26e8d5d0f2e 0x1eac505c40d0a51 0x215c08089571a92)) (q (w 0x121427a87a30702 0x255e17783170f32 0x273c53ccc8f0f51 0x255e3cc89570f62) (w 0x182c3918bd90891 0x2b3c1e48bd70e47 0x1eac3d483630782 0x11dc3ef89cf14ba))) (q (q (w 0x12143d1812b0f42 0x2bdc55f8722954f 0x1c8e15985a50792 0x182c3d684931525) (w 0x5f45ec83410b3a 0x11dc39187a914e2 0x1e8c55387b112ae 0xd0609587a1090a)) (q (w 0x1794331872514e1 0x1c8e3d485a90be6 0x10d42da80d7134d 0x2f641a686cb0c16) (w 0x16b41e08a7102fa 0xd043d5840d0e46 0x1e8c09587a112ae 0x18121a0c48509ea)))) (q (q (q (w 0xeb464c86891592 0x18a437084c90b42 0x168622487a2890b 0x29c2391cc9d10a2) (w 0xd0422a86bd17b6 0x6d2391c7230f46 0x87403c868904c2 0xf8c2428d1716d6)) (q (w 0xd341d583ad16b2 0x31c22c80bb0676 0x14ac5908e5d0a1a 0x1e9466d8c5109d6) (w 0x4ac39181991af6 0x354c28641b58682 0xeae275852b0677 0x29c21d6c1990f4a))) (q (q (w 0x35c638434d869a 0x16d434a817d086a 0x18bc3d483c114e2 0x1e840da86e10c16) (w 0x4ac1d687a3069a 0x115435e86dc836b 0xd043d1834d036a 0x1c8437041b5875a)) (q (w 0x14ac5958c0e8683 0x1a7c09f834d98a2 0x4fe0da87a3114e 0x1ea21d6c62908a9) (w 0x10ac1ad83e38782 0x1e843d6878b1452 0x2e3c3d4435b8402 0x182c17281870f42))))))))) (q (q (q (q (q (q (q (q (w 0x229c37087850d42 0x4fc0da8a45062a 0x18f424844358256 0x12162cf872e88b3) (w 0x1b8445386bd0759 0x5fc1ad43ad948a 0xeb422a83410b3f 0x229c35e8a450256)) (q (w 0x10d43cc813f036a 0x45450586048683 0x197400580090d16 0x18dc0d984bf1672) (w 0x167a005c233089e 0x10d43cc813f0256 0x1674260835a875b 0x2c311835b875a))) (q (q (w 0xbbc06b8aaf0ada 0x1a7c52286e10256 0x4fc0da88a70d7e 0x2e1a084350f32) (w 0x1e6409f812b06b5 0x11c21a0c341086a 0x225c41587a91316 0x1b24177800b0682)) (q (w 0x4fc21a87990256 0x6d452286e10c16 0x4fc5e6812b0f42 0xec0228b908017) (w 0x1405b8e208077 0x139c4f640058566 0x48a095c6d305e6 0xacc2a7413f87de)))) (q (q (q (w 0xbce1bb8858836b 0x1e7a1a0c37f0fb1 0x163c182435b999a 0xdcc67543ad8582) (w 0x18fc5ff8dab1b12 0x39c221ac6ad1236 0x1e7a238c7511552 0x64511456d9bb6)) (q (w 0x1e9a2cfc38b0f62 0x16242be87a513c6 0x16d61c587b105fe 0x1e3c16e80270a25) (w 0x14ac2da8385111e 0x10941dd850a85bb 0x2ec10085970926 0xb743cc8a970f5a))) (q (q (w 0xc0c0078a8307ce 0x1e844f181110226 0x1ea427582df0a56 0x167c3d7838b0f62) (w 0x2ec2c487a48177 0x1ec4511838b0f62 0x15f43d840bb8716 0x142c1ef8ab485bb)) (q (w 0x1e94275852b13c6 0xb743d387b10b12 0x283c05dc38b0176 0xe2c3d8859f0f5e) (w 0x18fc63f87aa884b 0x1ab43d686e50c7a 0x19bc4e045b58f5e 0x16d620d84f50b6a))))) (q (q (q (q (w 0xe9421482ff1679 0x1154032879709e2 0x12fc3c587991a6a 0xaac2fe84930992) (w 0x222431e86850d12 0x1ebc3d08b390c4e 0x1ec42cf82e10b6a 0xd8c1c2899b0716)) (q (w 0x2ec3d180030f4a 0x1b42155c4250f4e 0xad473c869b09f6 0x226433887550e92) (w 0x1b94061874d0ea2 0x160c68e8bff0b76 0xc15587ad0b16 0x1ebc3d186ad043e))) (q (q (w 0x1e9c2da87a10b5a 0x167c05d82e1084a 0xd8c4cd838b0f62 0xe9470187968187) (w 0x21e2155c66f1382 0xf0415589a50ed6 0xe64177866f1382 0x157c3ab42ab8f46)) (q (w 0x1eb21c2c60d1216 0xaae3d482ab152e 0x30c1558b9f0f4d 0x167c3d780bb0f46) (w 0xaa05dc38b0f62 0x10e4302402b8bea 0x7a434385990162 0x98c3c5828b09a6)))) (q (q (q (w 0x58c0b5860b04d6 0x2bb46ca839b072a 0x1cac4078735063a 0x18f4324864b08e6) (w 0x1e7c1b187ab1112 0x157c2d687ad0dc6 0x30e2aa87a70a9a 0x2a741e087691cf1)) (q (w 0x38d446f87a10e92 0x222431e84830056 0xc3d280c30b9e 0x15542af854d0f4e) (w 0x2ec3cf836310be 0x173c05340c38f5a 0xa2e6ca87da84c7 0x217c2a0855f161d))) (q (q (w 0x1b94324864b0516 0x98c3d586ad03ea 0x2ec3cf83630186 0x16440b38d208187) (w 0x14ec1ce8d7708ca 0xd8c444864910be 0x30e06180bb0f3e 0xd8c06180eb0f3d)) (q (w 0x18fc05340c38176 0x1e7c1b180c31112 0x1d942b340c38176 0x1abc22f82638e62) (w 0x1b3c36a8d9504ea 0x2c4c1ce816f0736 0x31cc33788bf043e 0x30c3d887a90c1a)))))) (q (q (q (q (q (w 0xa2e1b180bb0f3e 0x163c19c811314cd 0x1d6c5c684b28557 0x11f426c816f0e56) (w 0xa14729871d073e 0x35a450982ab0f32 0x1ea43068c730f2e 0x2ec3cf80c30f62)) (q (w 0xa2c00187a506c6 0x34d44b687968517 0xf9c02e84290926 0x68c697820704ce) (w 0x75c2f98cfd10f6 0x3644135879910fa 0x58c0b5878b0736 0xbbc00187a5073a))) (q (q (w 0xaae01485a90b9e 0x1e9c18ecab513c5 0xe743cc816f046a 0x2ec3cf83631b22) (w 0x1ec445f82ab0f46 0xd8c05d879f0186 0x34fc3f242358516 0x21ec0d188db114a)) (q (w 0x36443cc81d70be6 0x16a415587a3046a 0x2ec3cf83630516 0x8d606187b1117e) (w 0x1740358b8b0851 0xa2e434845480bb 0x19bc02e80b30996 0x249c3d583ef0116)))) (q (q (q (w 0x68c3d388050f42 0x1e642bb81630f16 0xe743cb826b0512 0xd8c639839b1b22) (w 0x30c3d888bf0722 0x1e8c05d879f046a 0x1abc72b405d8006 0x31cc36786d50aee)) (q (w 0x1ea43068e7307ea 0x1eac1b1800300ba 0x17605d879f046a 0x1abc22f816f04c5) (w 0x1b3c36a839d04ea 0x365409a84f90736 0x98e3cf87a90c1a 0x175c2ea82750391))) (q (q (w 0xf1c6128a470cf6 0x365413187a31ad2 0x1ea42d2860d1ce6 0x922131c79f05de) (w 0xaae3d082498a5e 0x226453284970f4e 0xa2413a878b0e62 0xe56612867b0cf2)) (q (w 0x1b52003c0070f31 0x36546b483950abe 0x1a5c0cd82d2884b 0xd3c3d08b950786) (w 0x1c642e6823b0bfe 0x1e2c39681a30116 0xa2413a88f70f32 0x16b433e8c2104d6))))) (q (q (q (q (w 0x87c612860b0776 0x2ec1cd879e8873 0x13fc699445f86c6 0x112c44344b3953e) (w 0x8ec1a784b30872 0x1e643c581a30116 0xa1414482750cee 0x182c309845f04d6)) (q (w 0x1743d2879f084a 0x87c11a87ab04c6 0x2ec06187b1117e 0x1142ea443986c6) (w 0x1cb43478db915aa 0x112e54f86d11272 0x66c1fb89bf05a5 0x66e38c80e515aa))) (q (q (w 0x108c1f983eb17dd 0x296406e82490f42 0x1e2c3d3844b0fe2 0xa2413a867302de) (w 0x184c3d1839b073a 0x24dc18880d485a7 0xe6a06ac21f05a6 0x1e943cf80d50cee)) (q (w 0x8d43d5826300ba 0x30c3d888bf043e 0x1e8c21c83630176 0x1e943cf87a3084a) (w 0x87c11a87ab00ba 0x2ec06187b1117e 0x2f0c5d1800e81ab 0x273429580531802)))) (q (q (q (w 0x58c0b7878b0f4e 0xe6c1ce826b0512 0x22fc1b180d509d6 0x1e7c11a80c30f62) (w 0x17602e87a50176 0xd8c02e8c730f2d 0x27202ec0bb0f3e 0x25b405980470d96)) (q (w 0x1e9c3c584d30116 0x58c0b7816b04d6 0x31cc3cb839d0736 0x3562bd8e7e813b) (w 0x2ec3cf83630139 0x30c3d888bf0722 0x1d7a061c05d0f5a 0x4e21584230026))) (q (q (w 0xa4c14f89190f99 0x1eb41c583af04d6 0x15cc3cf423582f2 0x87c1a487f111e2) (w 0xa2628f830c84c7 0x1404020873f1a61 0x1a4c34888d90a0a 0x1061b789fd1cde)) (q (w 0xa4e1bf85191bfd 0x1f121bfcb410fd5 0x17a2212c7b90aae 0x232a21cc5e70fc6) (w 0x643f6444b880e 0x12b46fc445f8016 0x8361068798895b 0x17ea26cc34505d9))))))) (q (q (q (q (q (q (w 0x4bc4d142e185c2 0x2a7c724872e825f 0x1e6227dc0db0dfa 0xb1417441a7834e) (w 0xcd616183348a3f 0xec22abc6a105cd 0x159e1c3821d13f2 0x1e4a2cfc7d30a21)) (q (w 0x5963c687bd02ca 0x2e120e6c1cd1225 0x1e622dac63f07de 0x1a745e84605919a) (w 0x16c2314c455045e 0x65c47d462f89fa 0x1bac0e5898c832f 0x18de150823a8397))) (q (q (w 0x1a4c73784831621 0x1a1e00d86f48cbb 0x58235ec85717ae 0x1afe06b87af1b1e) (w 0xb0418281cf128d 0x14c45e446cb8622 0x79413086ee8da7 0x98606182c1061a)) (q (w 0x11540a485450de1 0xa8c26084cb0cd2 0x12c0458a270156 0x23f422a42a380a2) (w 0x2c2334cbd309a6 0x19a4156890d19da 0x246410e83350252 0x1440ed89470546)))) (q (q (q (w 0x984061830d0096 0x1463cb83990582 0x2c426084d30515 0x151469b4129921a) (w 0x514429821704b6 0x29d400680a501ea 0x2860508d36814b 0x3514156825b0922)) (q (w 0x294055808b011a 0x1243d2842f0252 0xe64089804f00ae 0x5ac3c580510f2e) (w 0x1e9c0b386e317c2 0x267a052c16302de 0x132c0504129869e 0x2a4055825b0982))) (q (q (w 0x28426982ac8143 0x1242050c0a90156 0x115406884c10cca 0x51c6068531128e) (w 0x33c00187a31802 0x3c08887a5019a 0x286050808d010e 0x13d4067c5311801)) (q (w 0x1e9c007807b0222 0x366c70e87a880f7 0x251c14b87ad0c72 0x1e8c3d086c905d6) (w 0x1cc012802709ae 0x1ec4ce8087011e 0x1e9c3d582c10142 0x26422a407b8252))))) (q (q (q (q (w 0x34dc04cc6c11232 0x2820a2c08f0143 0x51400780cd1896 0x584094807b04ce) (w 0xe640b18051014a 0x5bc3718be10f4e 0x5ac3c581670f2e 0x3c066833480a3)) (q (w 0x4a44218557043a 0xeb442086cb039e 0xc443cb81610b1e 0xa6c0cf8b4680f7) (w 0x7540358305117e 0x1e2c028831100f6 0x58c160816702d6 0x4a40858d3680a3))) (q (q (w 0x18f42dc805700aa 0xc3d18a75148e 0x1ea43d287ad17c2 0xa43718163022e) (w 0x1ee3cc813500a2 0x15c2f6869d0dd1 0x1ec329811700aa 0x14cc2cd407b80a2)) (q (w 0x2acc533819f0412 0x1744409858f117e 0x58c160807b0622 0x2114176407b80a2) (w 0xbfc1c888bf128e 0x251c33086ee814b 0x33425c80a50286 0x58c160807b018a)))) (q (q (q (w 0x1ee68c80510052 0x1152052c2c11759 0x1bc4360810b081a 0xc044b889470cc2) (w 0x23c0618129014a 0x3c5f081610f16 0x144371816302d6 0x34640b381130222)) (q (w 0x5bc3d3407b80f6 0x383203dc07b011f 0x25c400740a582de 0x3374067800e818b) (w 0x150c66540cd866e 0xa1448080b51742 0x6dc3d487ad018a 0xc3d2850f0f42))) (q (q (w 0x7744a380cd0f46 0xb04061830d03c2 0x1b8c5f087990052 0x1e2c56f8339026a) (w 0x58c5f0816b0186 0x4d4028807b0dc6 0x28a028c08f1a32 0xa5c3d6407b82de)) (q (w 0x251c3d08b8d04be 0x28e04389e500e6 0x1eb44b884d302f5 0x1ea43d180a3087a) (w 0x444089800f1412 0x1ebc0618841060a 0x1ec40b182c11176 0x1e9426b816b0f16)))))) (q (q (q (q (q (w 0x28e047805119fe 0x26643d78a11115d 0x58408988410186 0xe6467f87a50146) (w 0x28e68c813500a2 0x2d630b888d159d 0xe64188856d0f31 0x14605180510f62)) (q (w 0x144051cd450f59 0x3464047816b0f16 0x316165800e80a3 0x952066c6010f31) (w 0xe3414a410b8a5e 0x50e16f8ba4822f 0x16520a2c2c10751 0xb7c4eb417b89e6))) (q (q (w 0x7761228ba883b7 0x29aa104c6ad0e09 0x239c2ab42558a5e 0x1e6212dc6a112a2) (w 0xa6c3cc425f8532 0xa2e14e879884c3 0x1e620d0c1a10f31 0xa3c3cc419f833e)) (q (w 0xa561528798851f 0x1e6214bc2a70f31 0x17cc3cc42998bfa 0xa762ff87988537) (w 0x1e62151c5f70f31 0xc4c3cc42a58bf2 0xab618a8798854f 0x1e62154c2a90f31)))) (q (q (q (w 0x7ec3cc42918522 0x1de03b879883f7 0x1e62038c0710f31 0x1bc3cc406b80d6) (w 0x6960d2879880df 0x1e62165c3110f31 0x7443cc41cf839e 0x74e0e9879883a3)) (q (w 0x1e620ecc1d90f31 0x68c3cc41d783ae 0x6a60d487988347 0x1e6203ac0750f31) (w 0x7543cc41ff83fe 0x816102879883ab 0x1e62101c2030f31 0x81c3cc420b8416))) (q (q (w 0x78e0f481e2840f 0x6ca0f2c1e903c9 0x7a40d841b383d2 0xc060f483188363) (w 0x181a188c1e90c11 0x7a418d431383d2 0x7a60f48316862b 0x172218bcb9d1aed)) (q (w 0x8cc0d84319834e 0x82a18dc5c90b8a 0x75c2f44335852e 0xce649985c8866f) (w 0x2f44a4855d1b49 0x1b3c34989728753 0x383c0c385cb0c16 0x10f612e81e2875b))))) (q (q (q (q (w 0xc2a248ce930b99 0x197225cc1d7054e 0xbdc17d82b90496 0x11ec2a080ac8497) (w 0x2bac12540ad8b26 0x92e356836f1cde 0xa2c260c1a3040d 0x7fc73e800e8997)) (q (w 0xa9c19a4025804a 0x17b40f182a283ff 0x2f44329869d0bca 0x143e15683b0866b) (w 0x14ce14582910439 0x1c422a1c5550da9 0x27822a2c1a907b2 0x1cf22abc1d7054e))) (q (q (w 0x266c153841500ae 0x19045304057866e 0x2cc02380ae882b 0x1bbc33586ec808f) (w 0x136653a84d8815f 0x81209ec13d0f5d 0x684101458f8352 0x16e664987a88b2b)) (q (w 0x2ffa2e5c375014d 0x1a3c5b9451b8a36 0xe0442b86e50202 0x44c18545d18c7e) (w 0x643ce45e583aa 0x121c4db82bc8be7 0x31fc2f885a90cce 0x49c4d442bd880e)))) (q (q (q (w 0x58c41e41279792 0x1a5c56586f08bef 0x7040918a850c7a 0x102c0ec85ea8bf3) (w 0x214406b89808bd7 0x16a40d489648bfb 0xe2c2fd45ff8536 0x1806092896a8bf7)) (q (w 0x2c8a303cbab1041 0xf7c4c246099786 0x1ee154807a8cbb 0x832332cb03138d) (w 0x10543a846678516 0x19ae0d38ad88cd3 0x14fc5b881970a9d 0xacc0f58bd70736))) (q (q (w 0x74441419786d6 0xabc226401d803e 0xabe3b986131afe 0x153e42d86510cf1) (w 0x46458741079d 0x183430982af0ea2 0x184c22d86cc855f 0x4ae178812a879f)) (q (w 0x812178cdb113d9 0x2222365c30504ae 0x2aaa1b9c3730c96 0x26f4372886b1b86) (w 0x16da37ac6ad0b4a 0x7922dbc619032a 0xa84235890900aa 0xec408b82971672)))))))) (q (q (q (q (q (q (q (w 0x73c0a241e58716 0x27a20a2c34310fe 0x2d7447784550cb6 0xa9c0f2446b9612) (w 0x30d42188cc083cb 0x20a46a48e548863 0x1c460cf83868e0b 0x1c661c582a70bc9)) (q (w 0x17ae06686530bd5 0x1a2a38ec9e908a9 0xb92390c6591cd6 0x2c9c3508343033e) (w 0x1c8e15686590dd2 0x196c392c1cf1d11 0x143c38882ec8e6b 0x74c38d473d855a))) (q (q (w 0x70449e471b8546 0x115449684748eab 0x326464b44758776 0x1a7429985c517da) (w 0x188c44b8b870656 0x168c72f432b8532 0xa8c32b871b0522 0x2c00c87ea8523)) (q (w 0x2d2c3aa40198ff6 0x6c22d1c38110c6 0x1a32019c03f0066 0xfe14c86270516) (w 0x1e0a0d8cbe71861 0x245427b428b8bde 0x1e227bc653159a 0x5fc0dd40798046)))) (q (q (q (w 0x8740d1894c8377 0x1bbc36184550cc2 0x17162d486ed11ba 0x28f23abc17f1189) (w 0x6b631981ad07ba 0x2adc38a825b0dd1 0x2a0c0d88be70916 0x6c212dc4eb0a56)) (q (w 0x14ac54186ef0916 0x2adc28643dd89d6 0x1c5646e84548c67 0x1a84376475b920a) (w 0x1d961c585570ebf 0x1ea23b4c17d19ad 0xf9c026886b0996 0x330469186810c7a))) (q (q (w 0x132e6a28be513d2 0x14a2340cbd30e29 0x18f40808715909e 0x2de43aa82fb07ce) (w 0x5f473047838382 0x1eac09f87a08f0b 0x2b344c68568827f 0x194c20f82a3052e)) (q (w 0x1e3e02a85288ad3 0x194c42783350bda 0x1a2219acbd10d3a 0x103422a84c90c5a) (w 0x11246c74335866a 0x12ec29447938f2e 0x30ac0d6800f0226 0x1a84128862d0d1a))))) (q (q (q (q (w 0x13244d6817b0d3e 0xb8c1c58bd308aa 0x1e665b784548d1b 0xa5c3c285a90e35) (w 0x166e298859a8f73 0x1bbc20386a10b79 0xe2c4c482a7135a 0x2c423680a88b7b)) (q (w 0x18f4636867d04d6 0x5bc49f839c8153 0x18c40d185c688db 0x8b4119820c8c63) (w 0x19f60cf89308467 0x1dea3dec1a505d1 0x1274236857b0ae2 0x5bc3d087ad0952))) (q (q (w 0x2bdc01e8a5488db 0x1e843d687ab0782 0x1aec364846c807b 0xf43d4446d8b5a) (w 0x1e7c3d1846d007b 0x75408985be88db 0xd4433e449d8596 0x155430e43518596)) (q (w 0x66c34b82d48c3b 0x309444c872d172a 0x19f650686dc8337 0x1ebc3d0861d0079) (w 0x1e9c236879f0f46 0xb2c35d867c807b 0x2b62aa80ac88db 0x19f6028861d8f5e)))) (q (q (q (w 0x1e8a3bdcc9b0899 0x1e9c3cf846d0cfa 0x4a01ec79d007a 0x2144236c0dd09fe) (w 0x12a42c9857b161a 0x367c320844c8cfb 0x21dc2a4855308da 0x12a40aa8377199e)) (q (w 0x290442880dd0fe2 0x15545da41558cfa 0x12a4527446d8e52 0x69c30145498aaa) (w 0xf22a9c2030416 0x148201ec79f0b5e 0x1bbc34f8bfb16fa 0xf43d3467d8dda))) (q (q (w 0x1ca65ae8454807b 0x1e943e2cb091516 0xf60018537007a 0x1eba30ec08f0c39) (w 0xf430e47cd88da 0x1876028879c807b 0xf63cf803d0f45 0x1c3c2b98d8110ed)) (q (w 0x23c4191839d06ca 0xdb40e381b48ae7 0xf43d341b592f6 0x214406e81b4807b) (w 0x1f6663287ae8e1f 0x2d4c47284870b39 0x1a5c6e1819a890f 0x34cc26a82d50c2a)))))) (q (q (q (q (q (w 0xfcc5f747db9baa 0x185409286d5082a 0xd9c0cd44159236 0x1a5c1f982d88fc7) (w 0x84c6e18655072a 0x1f6c06e84150fc6 0xb4a109cd1d1baa 0x66c6ca84b30cee)) (q (w 0x84c1cd8d9d04ea 0x1eb43ce8d1d00ba 0x2c4a02ecdd50fe2 0x17602e85ad0782) (w 0x3743d68d9b0369 0x66a02ec05d10a2 0x347411287db04fe 0x34cc26a890105b6))) (q (q (w 0x375469a84490f86 0x1f643d587a500ba 0x175202ec79f0006 0x1743d0419b87ee) (w 0x99447786dc80bb 0x1ebc35d8a5d11ca 0x1afc33541b580ba 0x1152109c49d0596)) (q (w 0x11c058808d012e 0x11e035886919de 0x13c420b8d711a35 0x25e22984510d82) (w 0xbda132c7c708a9 0x203c35882b91c86 0x11c04b826508ee 0x1e2c0b1826b1582)))) (q (q (q (w 0x2ff46ce839d0736 0x1e743d587ad06da 0x1dec3478b94808f 0x11c1cd86d1153e) (w 0x1eb468e87ab06da 0x1ea41098dd50f3a 0x1eb43d586c91b36 0x2dc455f84fa808f)) (q (w 0x261c07086930d1e 0x1e5c04bc5631b1e 0x1ea4109879d008e 0x1b243d687ab1b36) (w 0x1e940da805d007a 0x1e8c3d0879f0006 0x1b3c5ca8772808f 0xd9c348869509ca))) (q (q (w 0x1761f7865505e2 0xe6c3678673195d 0xbc402e86910d2a 0x87419688c680bb) (w 0x22d4240865b08aa 0x6d652e88e51612 0x296427e82d10b61 0x1b4436787a91186)) (q (w 0x24c355803f08ea 0x1bb422884c90c5a 0x30c3cb8bd30d02 0x11c3d582511a6a) (w 0x1cda132c03d0fb2 0x2f5c1108ad51b6a 0x335c34083630736 0x1eac5b8857302c6))))) (q (q (q (q (w 0xacc42888f101ba 0x19bc3f882650f3a 0x8863ec803d008e 0x303432d83330725) (w 0x30ba132c4f113d2 0x69c5b78455097e 0x584373427f8532 0x30c3d486ed1c06)) (q (w 0xb2c24e86c90426 0x11c3ce8251033e 0x5863d087d90442 0x134c31d86590d11) (w 0x335c3c5827f08aa 0x58c0b5826b04ca 0x28d41b1839d0736 0xdb404e416b85de))) (q (q (w 0x11c364816b042e 0x1f640b08221007a 0x1e7c3d180030f4a 0x11e12f8b96807b) (w 0x212204ec5550f65 0x5861f98109038e 0x37456a82d90cd1 0x5ae1598dd510a2)) (q (w 0x31ac28180dd1a09 0x208c2aa8d7d0af6 0x30dc3d741c78566 0x99601e879d0443) (w 0x20ac3d381550f59 0x9943d587a10dc6 0x73c1014155807a 0x3c4d781a900e2)))) (q (q (q (w 0x1e2c68a8295046a 0x1e5c3d484a90f66 0xa9c2aa8d7d0f5a 0x14dc3d38d350e32) (w 0x4ba11ac7a10f3a 0xbb41068a6704be 0x6944f281cf0c06 0x17ec4f080070222)) (q (w 0xa9c16081451c7a 0x1e7411a812f8e32 0x55429b8a8b007a 0x5842a481c6846b) (w 0x299a0e3c7a10f4e 0xd1417680d7177a 0x69c2c981690f2e 0xab43d687a90952))) (q (q (w 0x1e9c2aa8d7d0af6 0x8d43d581c70f42 0x7920aac03d02aa 0x71e3d7879d192a) (w 0x26ba11ac7c50f5d 0x1e5c1c581e50e6a 0x7961cc88790f3a 0x84c3d442659a6a)) (q (w 0x1b246be82138f3a 0x115c3f942d184ca 0x140c3908c5b08aa 0x1ea42bd81610532) (w 0x15541598c6b0cde 0x2a2c14b87ab1afa 0x55429b823505a2 0x69c3cc42d1807a))))))) (q (q (q (q (w 0xa5c3d487230532 0x8d41688d7d1516 0x1e8401e81550a6e 0x17cc3d741558f4e) (w 0x1e7405f8796846b 0x8d469a839910f2 0xb4e12f838685a3 0x5f41a280470771)) (q (w 0x21a40974047855a 0x1eba097c2d10f3a 0x5840b542d18016 0x5ae3d68d1d0f56) (w 0x1ba408a8b7f0a51 0x1a9c162811b0eb2 0xb944fa82ed0d42 0x1b441c38c9e85b3))) (q (q (w 0x69c16c83338686 0x1e5c6cd85630f52 0xab417787ad0f56 0x4bc168816b008e) (w 0x4be3d0803d02aa 0x6d20b5c265038d 0x5ac09741b5992a 0x132c37d41c7807a)) (q (w 0x215c47d8101036e 0x5f43b4878506c6 0xa5c3d58bd50f2e 0x4bc0e38b27042e) (w 0x80a0e3c03d02aa 0x1cf408d892b00f2 0xd0c0cf81bb0762 0xa5c1568a01008e)))) (q (q (q (w 0x4bc59381c7007a 0x285a01ec03d02aa 0x97c1478d071232 0x2952023c3af04d6) (w 0x1e8a00ec01d1122 0xf63d18bcd007a 0x15c4540857b1c49 0x23c08dc7ad00f3)) (q (w 0x942097c7a70f3e 0x5561aa86e10c56 0x1e5c056879d0f5e 0x1e9c3cf890f011e) (w 0x5bc08d41c7825e 0x1e7c63287cc8237 0x2eea0e3c1c70f4e 0xa7403a854507b2))) (w 0x2d5c68a87a9001e 0x1eb43ce87af1426 0x132c9590a5e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,252559415088166876883751968787),(3,1031427681042202664),(5,139103321989175),(9,15089796980401340850194),(11,97926681115946059326627910),(12,1139534415010627648),(14,4169401049958079438853),(16,9408879927867479810249),(18,64986515060305552884154408),(20,127008962437172),(21,8892402627248012320969),(22,116561655931021),(23,972894629849505844),(24,5172586446448372684998147017162884),(25,626467786025566775178818920489),(26,71335183677961896652873934),(29,454910296507867143),(30,1148544363045388328),(31,1085493418237730856),(32,314470018574778765169786257412),(35,42373057341171739452289521093223981096),(40,100609676443681),(41,569512871704852527901645709457),(43,38552297673994586739378987887391768616),(44,7969930299079092658311),(46,4612194981815968669761),(53,79723788034088),(55,110510113611816),(56,79723788017704),(58,110510113595432),(59,110510650499112),(60,508960089911599136),(61,8892339547155676332065),(62,486444291267928137),(63,1080987069898621072),(64,3984712917444804714513),(65,4612140924325849178129),(66,26297014611001893227708460),(71,15032918049),(72,118210789040275),(74,83021651173429),(75,37783101291035315294101533),(76,9408969993260071264399),(78,563012082338537489),(79,77077913403060406514606263),(80,77077802569446636475523215),(81,123705595404400),(82,123155771826209),(83,572025878998425662),(84,39881687938962874232937166036769054800),(86,563003285440045088),(87,140203236245676),(90,563017030543646797),(92,68726725189661),(93,12953575607),(95,77077876451004021852266653),(97,12819292285),(98,8338856175002692141188),(99,139103322202328),(100,837771247731761301),(101,118761685426323),(102,132506789158952),(103,1013427027636887699),(104,1035947224730230935),(105,4685968447310448222249),(106,436890949189484588),(113,9335137994707015475229),(115,140204711608374),(117,4686036006255144214590),(118,117108525670534),(119,117107988783156),(120,86321663090740),(122,7859096689706898915380),(123,117107988668468),(124,132506520821961),(125,391853303446970375),(126,1013428127752904905),(127,55531042119757),(133,1148541614467653792),(135,3726634151794729984038),(139,9408924951217557668015),(140,14362787991),(141,131947905589313),(142,140204712976559),(143,549473243359494173),(144,110621361578704934185582662),(145,495452588557656105),(146,1148522366839349318),(147,77077101647232625978974365),(148,6383294111765480218676),(149,2089303612808252278287980057387012),(150,69827176570927),(151,131956429291605),(152,8523364137141049639047),(153,1071983716048068679),(155,572025874367619093),(156,391858251249393671),(157,68726725247027),(158,8322211924),(159,8486403054310846292009),(161,8486515704233505497222),(162,869298644212678696),(167,30239925477403),(168,30239925542919),(170,1148557009375125661),(175,1835095),(176,56629748228103),(178,123155772473377),(181,631422266302547236973674143784),(186,62128917061649),(187,1148550409083076660),(189,8486470661089399333011),(200,454889953395261445),(203,391848905400557615),(204,16980287575),(205,495452590436900871),(206,722987209224468274106188791845),(207,95118829191208),(208,95118829854760),(209,125905692565544),(210,90718635196456),(211,125905154768936),(212,125905155432488),(213,125905692565556),(214,1130529414310109317),(215,125905155432500),(216,8486475169637500305608),(217,1026915284114505769),(218,1148557009375387841),(221,9408852893623250985012),(227,9408848389467223269416),(228,21460573363691889757585447),(229,631424986791672482318397218848),(230,9408875411621320851508),(231,100617059360808),(232,96218475716648),(233,127005338427432),(234,100616522227752),(235,127005875298344),(236,127004801294376),(237,626470506219336878835113705648),(238,69825900978223),(241,819750800901324841),(242,77077913367010158682898460),(244,101717039816745),(245,292768064330965033),(250,563017027993190445),(253,101716705206312),(254,139102516387892),(255,72846340790326953545629736),(256,109960826789897),(257,6789194543930004275240),(258,8560118009300832780328),(259,8560081975006121230376),(260,69827377504303),(261,8560118009300832550952),(262,8560118009300698333224),(265,76170259186080028719218728),(266,869295340913229876),(269,77078245453459832895398071),(272,140200686051452),(273,4686035973815725793318),(275,8080543201829485658269),(276,572025877320769606),(277,968330550303973414),(279,9408884439714182652111),(281,8744801627218558124072),(282,123708011151414),(284,138554371768461),(289,1148550400426033204),(292,1013428127148515473),(293,314474553042879642188718202902),(294,33247747683392912806502438),(295,61026586763311),(296,140203907276972),(297,382836208453361669),(298,123709488177287),(299,12819341489),(300,62871743399174749788635270),(301,5172583969359257645684273605705780),(303,106114751766568),(304,97318390079528),(305,3833803789797786603230689241767976),(306,594279228867341076795734007848),(307,16040190086),(308,8560320691626237272116),(313,2271852729299684337516471925555249),(317,572019279445549097),(319,631422266265797937140041416744),(320,4169459592355054501933),(324,64987548226606215304986790),(325,8892402627248280838349),(326,508963388110790697),(327,106114751782952),(328,8892371071255972446248),(329,14905541237433698803765),(330,106114751537192),(331,132504104607784),(332,132506789388328),(333,128108608659496),(334,128108474212392),(337,132506789404712),(338,128108608430120),(339,106115288719400),(340,132503030603816),(341,1013428124195627080),(342,106115287646248),(343,1393950400650569285392232411904550659040813074),(350,628946084029577262529404018834),(351,7084378487251285475380),(352,12282388532),(353,12550823988),(354,12013690932),(357,101717106917416),(358,37783433219821058188787718),(359,623994324093630006337891106869),(360,123708011151415),(361,1148524020670799912),(363,1148557006086758452),(366,2080865),(367,123709488275657),(368,8449577165794013380660),(369,140202430963895),(370,846777896962129972),(371,846777896961998900),(372,828760198978109492),(373,846774597487591476),(374,846777896022474804),(376,463918595878494273),(377,47832715681845),(382,123709488226505),(384,105565532897321),(391,8892339564756990173340),(392,1080992018976014377),(393,1080992019110232105),(394,105565531840553),(395,4686035973815725793288),(396,8560320698773867495464),(397,70126147164355527891656745),(398,1013428127954034820),(399,68725651185700),(400,772461571086615318675224158595885870416136884858881622020),(401,562985691106353184),(404,1148550411634647175),(405,76473450452716847258730536),(407,8892371100951109099721),(408,100067571884085),(409,9408708776232192016436),(410,347128062080515735300681835467559419625645),(411,8560329705973257527336),(412,70126147164355529032523829),(413,972894631593697333),(414,5172640919135090053105432797978806),(415,139100906020916),(416,572024226576769071),(417,106115557072948),(418,106115556941876),(419,139103255052384),(421,9408978994412817670317),(422,1013428127954255924),(423,103915459944500),(424,1139511322648936488),(425,139100905775156),(427,7084410015748688412725),(428,623979814585573784367605579829),(429,131954280570912),(430,9408924972110761762992),(431,1135011021691519029),(432,15101198369),(441,572025879065534511),(447,9298113876332685008950),(450,572025879736918101),(451,140200686117036),(452,8560320643241886785589),(459,139650796011693),(466,8892344059559383851165),(467,118761551454356),(468,37782510909655461203591172),(469,1013428127952986165),(470,69219342060641019474452533),(473,70125999554385140944257157),(484,55531041890309),(485,10470023233),(487,4612235519709502054470),(488,7969952819276588228755),(493,100061397131317),(494,77077507516134644235436222),(497,125350030417989),(498,1148542163887808564),(504,1085494519158907081),(506,508963389520404559),(508,508942495712141344),(509,463926289976598566),(510,1085497268072390852),(511,6612318101087008943881802223779846),(513,8781695141206782714022),(514,1753185),(520,596759038729724023150413791284),(524,8560320682279046193244),(526,255046176790498861839869681708),(527,140203907670235),(530,1135023664799686749),(534,292768063391244305),(535,1736791),(536,986406529921523862),(538,4686036006804967317569),(540,631419546256495281921452195974),(541,574473397201542205999301558324),(542,860287595594170409),(543,70126220870269782511984775),(544,574474001738252496559116836999),(545,2287643987311497232388),(548,85767611654165),(549,1040455223410835657),(550,224306412503116),(556,936862535235256431),(557,51132458672198),(559,1139534415145738326),(561,17114833127),(563,27179802700),(565,1148557009375174708),(566,37782510914149167508398120),(568,18611220419660878860834362446597111824),(569,69827377799213),(572,463924642991120452),(574,62129655373872),(578,1480759518735630159382039777918980),(579,9408979020254428274848),(580,7637744768020833730696),(582,572025875709927444),(583,9408924972110761763009),(584,8560320682279046209661),(586,53331616145476),(590,968374534258720808),(592,508942496181780497),(597,436889300593090577),(598,508966136420245521),(600,648580475258634272),(601,562996687296487477),(602,831929559901807477600748306448),(603,382846105198592005),(604,8523265061247782141992),(605,896320791733747847),(608,70126146939162904421793832),(609,123709488275639),(610,1126024165750628404),(618,68726724927508),(619,1013428127953821748),(620,7859182271294428389428),(621,309512213788597724866498904108),(623,1148548759815905333),(625,549493036313665555),(628,14647120165776485146642),(631,8449478081103512387636),(634,1753300),(635,9408970013605063614672),(644,302088200883787143912926838834),(647,7121298999746991915048),(651,4058747614811174461495),(652,572025875844210733),(653,69827377897575),(655,828752501322965044),(658,38388006922695450907066412),(665,132503634845736),(670,18611402973729130007254698126282760229),(671,47832917008403),(672,1024091),(673,68726725288021),(676,37783101264013718066749493),(679,20937876514619975096159613612529664041),(681,4868347817747552351949180765634600),(683,9408879915220948369448),(685,508960089374457885),(688,27203967239142594794635270),(691,77078245241767559322599596),(692,9408924972110761697320),(693,37480131907821365579317276),(694,105561640017961),(711,70126146975193350708174888),(714,55617081735400891926749224),(717,123709353959584),(719,64383048193591433476481060),(720,116558701961237),(721,7969961783588311982121),(723,27203708975713964486033428),(727,6510092343),(730,455617247499303317252587839561),(731,563005485335617581),(732,1026939476590895145),(733,572024230469156911),(734,5172608728160043321765123952402472),(735,828762947891413044),(736,117661972824128),(737,3689691127350883926025),(738,77077581330140232949415976),(741,69827377807425),(744,65289926931160952537014325),(749,463909248888594464),(750,247725470450524196),(751,309519165997400627436425879556),(752,1040457421494190213),(753,631424986422634005957142962326),(754,7932955736791659372584),(757,9408924972109150609448),(763,10805059639),(764,9408965434128260849705),(765,9408807857626910064692),(766,65289853135177458309849141),(767,1040457422299242536),(768,631406848624170616901260247110),(770,72845197092194933309243432),(771,8265109736053241839712),(772,65289853518007069492551733),(775,1139514068072964164),(776,279804977871408416812916228142),(782,35737752207393),(783,2515296119950599907164331102814244),(784,37480722248663321169739820),(788,77077913376038259665854668),(791,309517956776590751757066608661),(792,9335097462319832473640),(793,972894631594344500),(794,1139523418150256797),(795,72846488364282292471103628),(803,572019281995890735),(806,1040457422434017446),(808,38085258954455229361668140),(810,56629546967087),(814,8449581681490282053765),(818,65289927034751441219412030),(819,72846340749789059206938664),(821,8449437548705657290792),(830,9408875424267852382398),(835,3099219652964123844614),(838,42374030995879101583010048414406017065),(849,8449577176790337634356),(858,69822948237338),(859,463926292661289037),(860,563017027187785773),(862,25389729855899471700000789),(866,4685981958109330333737),(867,463909248217456662),(869,574461306762619314506298589224),(873,1013427027636887685),(875,1031448024424554697),(876,554003234219024457),(877,70126147069782688925884552),(879,139104059891764),(889,213856219611140),(890,314474552710833739215743172652),(891,213858904293420),(892,218254266122244),(894,222652312633348),(895,224851335888900),(896,574472188349523076264823423111),(898,5172640916112701154059588406255657),(899,3350793),(900,252566972018359216770139103300),(902,76775645027646455489609894),(903,31133529586733149304823848),(904,9408708777334387671080),(905,307038147283241843596432998420),(906,1148548761293209750),(907,119989282180510362326441990),(908,9408807857626910089256),(909,1085494518957334568),(910,140203706138828),(911,3350821),(914,77077802506396792186593320),(915,2211037692068238890822261832744966),(916,1148557009375412430),(917,216060075294796),(918,217707194990636),(919,222105241501740),(920,224854020571180),(921,33852284393686771224117264),(923,119687788433222472697184272),(924,309519165702405844644403707944),(925,1139534965237276850),(926,77076142290418558675877928),(927,418870503634346005),(928,3252549),(929,3318085),(931,37480869791098411579678748),(932,3252551),(934,222657145061452),(935,218259904036963),(936,217709342736460),(937,224307217989731),(938,495452588020785193),(939,8301904132362596393012),(940,70126147164364328548991125),(941,140203236360382),(942,3318097),(943,17114316979),(944,12483657775),(945,508963389318815791),(946,1148544911525994536),(947,1148555360108077246),(948,1085491219013312669),(949,55529901039657),(950,959377234770149510),(951,1955562061586669551620),(953,37783101318059662709833774),(957,34155475169369098644045873),(960,47833118335026),(961,9408807808140766011433),(962,8301904132362797957277),(963,1139548160786202828),(964,77078282130749906077515828),(966,85771571437601),(967,968389381894496391),(969,85770296270901),(973,69824089153580),(985,62128917282833),(988,596756922851258239126974210088),(989,117661972529180),(990,6789203541231573303336),(995,123708816752785),(996,279805279438555332391464910852),(997,8523260544995784310824),(999,62126769283089),(1000,27203930345656096844718084),(1001,887277853652852772),(1002,15053106176229601189969),(1003,391851654649405462),(1004,2089084),(1006,140204713017501),(1007,140204712976591),(1008,77077876473529167217279148),(1016,5704687621),(1017,1010196855121254340687550840876),(1018,118211795869897),(1028,314470018759291247951140470828),(1030,35737819283485),(1031,37782363340203724858834988),(1032,117661972291668),(1034,9408857406568660320428),(1039,224306412527692),(1043,4612194980716792684617),(1045,106111328813108),(1047,33853944789819433645621292),(1048,69277554573364),(1051,563003284097597469),(1052,1751935993403334700),(1053,557131355138439100588282527772),(1055,4362526749),(1056,855785096552300596),(1059,563009333223923780),(1060,463909248217432086),(1061,1071984270166614182),(1062,572024230469492798),(1063,17114710227),(1064,3691421716),(1066,67624126308374),(1067,34088551882774),(1068,47832917008437),(1069,563012081197359145),(1070,8892375591354986004653),(1071,8523849820),(1072,85770296336469),(1073,463909248687333417),(1074,9335025397028341039305),(1075,9408920459712692412566),(1076,140203840553179),(1078,9408303396186944430102),(1079,140204713058533),(1080,140204712665140),(1081,8560329705974398378119),(1082,4612194980717128228937),(1083,255033179546553311831286497284),(1084,101709120978984),(1087,106115557081140),(1088,8523368657784919367830),(1090,101709120962600),(1091,37782068160772248602787884),(1092,69827377872958),(1093,70126220946838673564442760),(1094,68727664648261),(1097,972894631259349140),(1098,15053052120388346691657),(1100,3320765255823988736044),(1101,106115287662644),(1102,1085494519158644788),(1103,846777895552704564),(1104,959370087072161844),(1105,968384434159108228),(1108,123709488275604),(1109,69823436044574058253271172),(1110,9408668240540568223894),(1112,508967237811183693),(1113,574473094970082794893887996036),(1114,139104395829436),(1115,100617327526020),(1116,9408884439713444389047),(1118,4612240023311276949550),(1119,140200551833772),(1120,125352715100269),(1124,46733808001044),(1125,1013428127752855750),(1127,68727664812061),(1128,68727060865116),(1129,53198639728292136364343429),(1130,1130527215958171846),(1131,140203706179774),(1132,571992890495352870),(1135,33854018585810625662386222),(1136,108307264643142),(1137,69823350833184),(1138,17114833134),(1140,2292135137996457148764911801876486),(1141,1085491219885859022),(1142,2576168109980266115307515287126060),(1143,139100905914420),(1144,3691421732),(1145,30226466255621554296102916),(1146,68727060865060),(1148,9335097462319832735908),(1149,34088551882790),(1151,139100905914525),(1153,4685981958108189401125),(1154,140203236384958),(1155,454892702644117542),(1157,69827377856604),(1159,53332018634781),(1160,463926291520200745),(1163,77078319244940828349309135),(1164,140204578291884),(1165,68727664943149),(1166,454914145604223049),(1167,77077913403047210227048540),(1168,869298093920936096),(1169,76171219038349435975631020),(1170,1017933926738911410),(1172,8412616117598292582454),(1175,8523358240),(1176,846777897297674292),(1177,90719708962869),(1178,508960089106333704),(1180,68725651185684),(1181,508960089106333764),(1184,563009333223923732),(1185,8301904132363334828189),(1186,959370085729984564),(1188,8389361747),(1189,68725651447876),(1191,382843355278901268),(1192,828760199582089268),(1193,15053007090440192245828),(1194,68010120926460533521105029),(1196,139103322169545),(1197,47833118335014),(1198,33853944789817235360546820),(1199,8560320682276428357652),(1200,626455695328330919310716485685),(1201,30240126844950),(1203,37783064370525570580537397),(1204,1148524020133584948),(1205,563017031214735452),(1207,563005484932964393),(1208,6936696433976565342260),(1210,1126024165952250003),(1211,4868332964281059952614886513688712),(1212,2576143351179480407702017505869868),(1213,35737819324454),(1214,118761685950614),(1215,70126147164364874680680500),(1216,7969952787935406202981),(1217,70125667467947571225600133),(1220,77077323003650213278130359),(1222,1085498367650930864),(1223,13825794191),(1224,495452589698629654),(1225,120411020501140),(1226,571992890495377449),(1227,562996688168656916),(1228,139650863194285),(1230,14362534021),(1231,6936754982421794029713),(1232,77077544414117043620905126),(1234,106115288719412),(1237,972895730301067411),(1238,140204511338679),(1239,106115557081245),(1240,65289669010055925983150215),(1241,60480052568102),(1242,69827377668125),(1244,138552693456949),(1245,132506252394697),(1246,38387490413869084560539692),(1248,15100411976),(1249,9408924951217289035828),(1250,855785096552194183),(1251,572019281995808830),(1252,1013428677173125280),(1253,68727664943205),(1255,140204712960193),(1256,563012082606833700),(1257,1139543212379906212),(1258,508946894631018513),(1260,972895730838110406),(1261,463926292795432998),(1262,1013427027905683604),(1263,1139543212245393585),(1264,9408708773487305965734),(1265,123709488275606),(1266,846777894210412596),(1267,9408979020804318355649),(1268,17114710235),(1269,1148557009375502524),(1270,463918595878494230),(1271,1044962122310688903),(1272,140203706310846),(1273,9408911461310067622054),(1274,1022420481855488052),(1275,32946770778245046251143196),(1277,8892402626148500578480),(1278,572017630178107414),(1279,508966136420106257),(1280,1148550409084133428),(1281,959372835784204340),(1282,495452589698654246),(1283,2535581007851886648687804327264297),(1289,563012082606972981),(1290,572019282331623472),(1291,140204511314031),(1292,6936718953624775065733),(1293,56631627399206),(1294,8449568153646620778548),(1295,131951059410985),(1296,132506252411087),(1297,1835135),(1298,72846304040972138493051015),(1300,131954818285649),(1301,105007051874326),(1302,8892199939422767284276),(1303,8560320698774203703348),(1304,1085494519158989007),(1305,1148557008704118973),(1306,140203907334316),(1307,139104395575453),(1308,309519165997544756919897989124),(1309,869299193969295412),(1310,1130533264211607716),(1311,572017632728301606),(1313,55528894382121),(1314,139101174472756),(1316,9408695218151759593494),(1317,563012082606710825),(1318,846777896961876020),(1319,436899746758975541),(1320,563009333827960868),(1321,3136320334185749331972),(1322,508960089106317320),(1323,508960090381459488),(1324,46733808017428),(1325,31131979875570177766735876),(1326,17114833086),(1327,8892402627247341117606),(1329,106115355779217),(1331,86321663098932),(1332,123709689626825),(1334,495452590638030889),(1335,62126769381408),(1336,85767611670581),(1337,572019281995743270),(1338,117108525670452),(1339,1837530776884445216),(1340,125348016988201),(1341,7969930299079227113481),(1342,132506252411085),(1343,68727664812117),(1346,463924642386993193),(1347,972894631594532916),(1348,972895731106570441),(1350,1139516820879081524),(1351,62871559003799854209179781),(1352,1148557009375125556),(1354,563012082607079492),(1355,69827377897573),(1356,564565040962561218605871243316),(1357,563003834994483255),(1358,4362461201),(1359,8389361723),(1360,508963389318750249),(1361,69827176046639),(1362,968391031027638324),(1366,127008023158985),(1368,118211795820694),(1369,7859141735599918260276),(1370,118209782145156),(1371,117107988676660),(1372,8449437545957482864692),(1373,68726255427661),(1374,454893802491289620),(1376,56628540219439),(1377,9408974517205159870566),(1378,59380540940324),(1379,56631426146377),(1384,572025880340602925),(1385,1148550411634647206),(1386,1787975784867209222),(1387,968391031362986036),(1389,7859258841836291145780),(1390,17531453724441157293981700),(1391,140203907670206),(1392,8781695141208057897161),(1393,56631627014151),(1394,118211795779732),(1395,495452588758982663),(1396,1139543212245098548),(1397,68727664844845),(1398,69823350923296),(1399,68726725320772),(1400,139102919041076),(1401,4362559520),(1402,68726255132717),(1403,486445391383535689),(1404,22542538678277),(1405,68725651152941),(1406,6936804524215376068660),(1407,1139511871331786804),(1408,50583239294995),(1410,118761684787223),(1411,69826370822199),(1412,140204713058511),(1413,139104395575348),(1415,33853944789827131569438764),(1417,131956697178180),(1418,27381456972),(1419,1819489987478298665),(1420,8892375605650314944687),(1421,515045322516465967765447049350),(1422,9408924972110090674326),(1423,8265109735504090824854),(1424,9335137992516717682876),(1425,702644564997996597),(1426,1139543212245352635),(1427,140203907358892),(1428,1148550411634352305),(1429,118761551192116),(1430,463926292258414633),(1431,9408924972109419585729),(1432,76775645023141755612676297),(1433,906210194089666827543604756526),(1434,563012082606932016),(1435,77078245336349749439611014),(1436,132504104681649),(1437,2324537475457372700676),(1438,118211594076231),(1439,8855504620655411175476),(1441,15905824890),(1442,981902929958609095),(1444,972894630654926900),(1446,2535548814156867580247910194921476),(1447,65289853518007069492412469),(1448,1148555360040960206),(1449,1148557009308401870),(1450,255045269911689216583218282500),(1451,972895730502393991),(1453,7564011834922329342097),(1454,140204713058509),(1455,1031386441974095889),(1456,589329282504212405109125357576),(1457,5302198340),(1458,16845348956),(1459,292764215503224854),(1460,563005485335814217),(1462,98536272306184154365149256),(1464,463906499438460975),(1466,2555860939762476901350322098241609),(1467,125352849416305),(1468,1148474534526378025),(1469,9408695230247461421094),(1472,119859250946199),(1473,69823350890528),(1475,139105000104165),(1476,563005484933226569),(1478,563012082606973001),(1480,454910296508121096),(1482,508963389319012425),(1484,76171182117838041390915780),(1485,30225949719762040749342724),(1487,69827377766485),(1491,140204712665245),(1494,1148519072331612332),(1495,454917444139032612),(1496,9408870920116321427508),(1497,110016861775403971802210345),(1499,6571780516258744250361220679401476),(1500,137997098688541),(1503,131404458352765),(1504,1126026915805282482),(1505,118761551708293),(1506,100065961238662),(1507,132506252402889),(1508,972894630990553221),(1509,132506251952273),(1510,1753173),(1511,9408884439714182586569),(1512,140204511731943),(1513,140203907473598),(1514,46732935602205),(1515,34088551882759),(1516,139104060186781),(1519,4169401049959085973511),(1520,69277554475036),(1523,118761685926023),(1524,53330676531248),(1525,53330676473904),(1526,9335137996365948010660),(1527,309513120224685469469543284740),(1529,118761551593493),(1530,972894630654156850),(1531,118211795853513),(1534,62126769496081),(1535,572025879736934462),(1536,118761551274131),(1539,8449581680389965119635),(1540,9408884439714383716527),(1541,1062977070777532515),(1544,83017289097266),(1545,463918595274448951),(1547,571992890495352854),(1548,680113367083835445),(1549,508967235931873297),(1550,1135039063399170237),(1552,508967236401635369),(1554,34156250045217882449068076),(1556,8892402629996791308464),(1558,53330676531229),(1561,6510092350),(1562,120411020517526),(1563,140204712665271),(1564,72846340934460285912645768),(1567,29140413947945),(1568,8523358237),(1571,1040455223679312073),(1574,2089249138005804045390101610545156),(1575,1144046262788145329),(1576,123709488275589),(1578,9408924972660920205478),(1579,16980402364),(1581,1842018980395655174),(1582,68725986992196),(1584,123709689569481),(1586,2089213),(1588,16617114660564635238629881849370001412),(1589,563000534513369133),(1590,131957436235919),(1592,454910297112125460),(1597,1130507972356915350),(1598,15089760920264280948740),(1599,1071983720276877513),(1601,17114316911),(1603,138003139313814),(1604,9408911452513974599830),(1607,55529028624425),(1608,138003005079700),(1609,972894624278814761),(1612,9335137996365679403184),(1615,17114316923),(1618,463901001746030614),(1620,13429734148748914237484),(1621,140204712976577),(1622,8892375605649106927791),(1623,495452590436966473),(1624,495452590638293065),(1627,132506252386505),(1628,1013428677374386333),(1629,508962289807368260),(1630,508962288800735305),(1632,120410953269398),(1634,47832447107091),(1635,563017029335531597),(1636,17046183968),(1639,53332488618047),(1641,9408884439712303276198),(1642,10469777441),(1644,62127776063527),(1646,7859159740101682143365),(1647,1040457422299799716),(1653,4685864849675141890092),(1655,123709689569425),(1656,68725651447828),(1657,30829305680793252013326340),(1658,9408884439712303341743),(1659,8523620417),(1660,463924642588205063),(1663,2080855),(1664,2656412220204165152772),(1666,30225101070441715888963590),(1667,508967237542551600),(1668,463926292661215268),(1670,8892199942722308776081),(1671,495452587550908438),(1672,1148524020670062645),(1673,572013781216305199),(1674,118761685704851),(1676,10469515297),(1678,563012081533165641),(1680,29017651170518961356374044),(1683,563009333559468052),(1684,12818325536),(1688,1918587497101152796676),(1689,3959857172),(1690,68725181423645),(1691,1148555359906357420),(1692,70125999545369695016329352),(1693,1071983720074371111),(1694,563003285440184340),(1695,963883583378350217),(1696,105558955188277),(1697,1071984270166999175),(1698,132506251927697),(1699,3800484190580187258921),(1700,463904850171043881),(1701,463901001410486280),(1704,1031444175731146949),(1706,69823350833181),(1707,12885942320),(1709,34088551759905),(1711,46733808017437),(1712,31131795439656287464644612),(1713,3800484189480675614761),(1716,68726725238869),(1717,4362412049),(1718,311994743623349224523654709292),(1719,1035941177416278183),(1720,1126013170231779475),(1721,572013781216305193),(1722,4612194981816908029993),(1723,8523849836),(1726,563005485268770889),(1727,3959857188),(1729,454917444138770437),(1730,855785096552529959),(1731,3726683708984293662752),(1732,69826370871355),(1734,14646962515047495122948),(1735,68725181227028),(1736,62126769553449),(1737,8389492827),(1738,8389492795),(1741,4612194981816908292169),(1742,62126769553453),(1743,62129789599789),(1744,549473243359518746),(1746,3099179116718851145732),(1747,30829748429675369062522886),(1748,906210194089666827543739220009),(1749,563017031214809165),(1750,1819524072808636460),(1751,1040457421293019176),(1753,8892402629996791070865),(1754,4362584081),(1755,454910296507981865),(1756,67627347927078),(1757,25389471592473590640033798),(1758,571987392802971689),(1759,563012082606710829),(1760,56630687752199),(1762,67625804152854),(1763,140204712976448),(1766,37936372719621),(1768,37480242601799905253621788),(1769,1148550411499913318),(1770,8389353557),(1775,140204713058497),(1776,140204713058368),(1778,950363987329343654),(1779,81920394698793),(1780,309518863434048459936100630572),(1781,2535578529251835695787277539459116),(1785,105565935550637),(1786,88255274414892394825711620),(1789,55528894308372),(1792,16979378263),(1793,563005484463366173),(1795,1819484489450373164),(1796,27203708975713964821717033),(1797,436891499951816733),(1800,1044962122512515238),(1801,7121271975400583823510),(1804,26391030702085),(1805,34155475169369098644021280),(1809,30240126771219),(1814,563003284903239712),(1816,1085491219885834400),(1817,13429788191944442880044),(1821,217707664891948),(1822,1148524020133707828),(1826,35737148137504),(1827,53332488618013),(1828,68727060791341),(1832,29140346839060),(1833,35738288988177),(1838,123709488275616),(1843,77077913371533560258347208),(1844,69827377872951),(1846,58337533705856942135672968),(1847,572024230267854903),(1849,563012082741321796),(1851,807167736395659413863899660294),(1852,98531217821736868141146180),(1854,968375087236694163),(1857,1031442526463230085),(1860,9408911438769139671206),(1861,309519165776192822588979085341),(1862,972895730301059206),(1863,563012079385419817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb43d78a130e1d 0x2f1c13289590f56 0x1e8c3cf803d038e 0x1e60b78078838f) (w 0x71e3d181c71799 0xc1452681cf11dd 0xd4445688bf156a 0x1e74132c2c10596)) (q (w 0x2b216cc7af038e 0xb643ce87a700a2 0xb5c39d40ad838e 0xb660cf866685af) (w 0x1e9c2d780ad0f3d 0xd463718830815b 0x1e7a1aac3c71975 0xcf2056cbcd015a))) (q (q (w 0x232a1c9c03d04ca 0x26cc1f3863d11ae 0x30c18281b71436 0x1e743d582c10596) (w 0x1e2a109c7af0426 0x25c3cb824917fa 0xf43d782130f56 0x71c056866f0726)) (q (w 0x11f426d867e838f 0x71c3cf42139ad2 0xf45e387ac838f 0x1eea056c0ad038e) (w 0x8cc31c40b98172 0xc642e383d3086e 0x1e920e3c1a7053a 0x34f2056c003015a)))) (q (q (q (w 0x1062119c5551292 0x1e8a1c9c94b0776 0x95c10140ad815a 0x273c3fb42578606) (w 0x1e2a181c7b51a6a 0x1dc04ec7af013a 0xe1c04c86f0872b 0x2cc636808b011a)) (q (w 0x164c04cc4930162 0x2742aa829502f2 0x293a059c7ad0f5e 0x26604e82950132) (w 0x2cc0b187af0aaa 0x2b43ce87ad139e 0x2b43d689cf072a 0xc0a059c7a7007a))) (q (q (w 0x2cc22480ad10a2 0x23943a48b6c8167 0xd542bd85710ea2 0x106c3d687a90b4a) (w 0x5e404c43038a2a 0x1ebc04e855500ee 0x284c3d440998f5a 0x2621cac7af06ab)) (q (w 0x2663d387ab0606 0x2643d3890f0f2d 0xf405680b30f3a 0x1e4c3d74099979a) (w 0xc0e085817d0167 0x26400187a5067a 0x66a04cc0ad007a 0x28e43478b9b0c82))))) (q (q (q (q (w 0x375436a86d10c26 0x374072855518ba 0x1eb43d587af0466 0x106c3d389cf0b5a) (w 0xe520cdc03d015a 0x2b43d6819b186e 0x10042de419b8132 0x2b401e819b1312)) (q (w 0x276204ccbcd0132 0x1a9c1e988a31512 0xb9418c8a2f038e 0xab41a289f5113e) (w 0x8320cdc1a7053a 0x12c20e3c29500ee 0x71c3d384250f1a 0xa740d388710336))) (q (q (w 0x264156803d0f5a 0x1554468419b815a 0x20ac119c7a9038f 0x2b404c87ad0dc6) (w 0x29a204cc19b0f4e 0xf404c852f10d2 0x250a04cc7a3179a 0x66e0be83b7051e)) (q (w 0x15c43a88e230df1 0xcf60b4857b0ab6 0x1eba1d7c55914ad 0x1e743d38ddf12ce) (w 0x26401e866f0836 0x57c3d243b7815a 0x81403781e687a7 0xa5c0668117041a)))) (q (q (q (w 0x264177816a822f 0x106c4e080ad076e 0x1e8c04c866f007a 0x143c388811682d7) (w 0x19bc10a82ad052e 0x27ec18741178836 0x21fc32d89230d16 0xd0c1a28a451386)) (q (w 0xa5c156811703cf 0x2b404c816b019a 0x125c1ff403d807a 0x1d2c3818cd900ce) (w 0x40c37f86f319e6 0xdb45fe803b10ae 0x1e9a01dc3c912f6 0x1a9c14440998236))) (q (q (w 0x16a431888bf102a 0x75c14d8e111812 0x98c5eb8d04815b 0xb41ac814d043e) (w 0x3740c382cf0b9a 0x17dc42888f101ae 0xacc5ea879718ca 0xf414d85ad0f3a)) (q (w 0x1e7401d87a8805b 0xee00185cf0f42 0x45e577862f1295 0xf4016803b0f59) (w 0x30c2e2402d8f3e 0xa6c45c80ad0f5e 0x19e201dc02d007a 0x182c29c807d0e8e)))))) (q (q (q (q (q (w 0x1e5c31a87dd08aa 0x4746af838f0c7a 0xf0452e88e50fbe 0x1eb41aa87a90f5e) (w 0xb401e803b0f42 0x3a016c0030f4a 0x149c1d984f30882 0x14bc62384070896)) (q (w 0xb415287a50077 0xb60978003007a 0x1fba03ec97b0fed 0xa8c03e897b0712) (w 0x21bc56981d7036e 0x72a03ec03d005a 0x27a422a898d00f6 0x1ebc03dc6bb1612))) (q (q (w 0x46e01e82a30ca6 0x1fbc494837f1295 0xf0408b411d8d92 0x2144236880b1042) (w 0x179a08bc2b311e2 0x4740eb80c313e2 0x194c03e811b022e 0x1f601e802d0546)) (q (w 0x258c08bc15d05e9 0x2b4c0db87cb0566 0x1c7208dc03d005a 0x201c08ecb0916ba) (w 0x46c4008d7d0ca6 0xb403e87f90ffe 0x1ec3fb407d807a 0x75c0db82a312f6)))) (q (q (q (w 0xb4329807d14be 0x259c3d3407b807a 0x106c337807b0f3a 0x1f43298a5f03ae) (w 0x2f343cf803d005a 0x13dc11788ea80f7 0x1f620f8bd10d3a 0xb4151807b179a)) (q (w 0xd2c2b3402d807a 0x1a8416387af1466 0xf43ce82a70aae 0x21d43d4407b805a) (w 0x46e14d87a10f5a 0x205412f81a10409 0x3c08d884b0cc2 0x1c6473e8de50d4a))) (q (q (w 0xe2c15381d70aae 0x1ec016803d0f3a 0x12a43e4407b8f4e 0x2f5c42b8103003a) (w 0x173c52e836311f6 0x1eb403d87af007a 0x15243d6411b8f42 0x1e9c3d0811b00f6)) (q (w 0x155c352833680f7 0x46e15284070f3a 0x5ae01e802d00f6 0xd8c1da81790f15) (w 0x19ec17a84af04d6 0x17a431e81b70cf2 0x2f6462b860b15c2 0x29c415987ad080e))))) (q (q (q (q (w 0xa940b587af1466 0x5ae01e807b005a 0x46e01e811b0059 0x19340db811705f1) (w 0x1b2408d83950566 0xf403d87ad02d6 0x18a203dcbcd0f4e 0x2f4208bc65313d2)) (q (w 0x1ebc2aa86cd0d56 0x1e9c34289e70c16 0x1ec14b86530546 0x26b203dc02d007a) (w 0x1d943ce411b8d42 0xea0b5c03d005a 0x2e343d4403b854a 0xa6c10ac7ad0f42))) (q (q (w 0x15a40b5800b0f5e 0xb403d8bcd0076 0x40c6824263807a 0xe1c5eb8857043e) (w 0x16a411785c506c6 0x1eb43d08215171a 0x15a400587af0566 0x1ec5e6803b02d6)) (q (w 0xb6131803d005a 0xb43ce82650f5d 0x75c061830480f7 0x1e7416082cb02d7) (w 0x1ee03d802d007a 0x172430583bb108d 0x8be2d481a70b8e 0x1d6410e82c305d1)))) (q (q (q (w 0x16a444e81a70e36 0x16bc41842638546 0xb403d87a70dc6 0x1bc03a800e8513) (w 0x8be14d822e858f 0x1eb2167c8d10f51 0xb401e822f0466 0xa263d382890aaa)) (q (w 0x476329811d0f5d 0x2fac2bd82730b25 0x35f43d442738ae2 0xc3e2aa822f0f42) (w 0x2aec2aa808f04e5 0x2a7c187841b0f52 0x4742aa866f045e 0xa2403d802d0f3e))) (q (q (w 0x8be5e687a7007a 0x1c6c5e780c50439 0x22740d383f10bc2 0x3162f582a30b52) (w 0x1d642378b3f05d9 0xa6c0d385c70b92 0x45a139c2ad0b52 0xa5c32982a3131a)) (q (w 0xf41178289061f 0x118c3d7422f979a 0x4042f14289807a 0x6dc17a82f906c6) (w 0x81c15886a10d4e 0x8dc1f0802705d6 0x1d642378639045a 0xa6c0d385c70b92))))))) (q (q (q (q (q (q (w 0x85211bc03d0b52 0xa2403d82370076 0xb401e803b08c6 0x1ca203dcbcd045e) (w 0x7ec13142379612 0x107c569827f018a 0x58c0a480b8818b 0x1a0c30585c10396)) (q (w 0x8e419683270992 0x13dc34185330ece 0x245c22a84c9131a 0x1f411b87af018a) (w 0x1ec32982a3083e 0x1ee117802d007a 0xec13982151055 0x8bc03d8bcd0ad2))) (q (q (w 0xb601e86e3005a 0x116c6c3863d0265 0xb43d1403b9162 0x15ec2ac877a805b) (w 0x164c1d083670a76 0xf60b784a91866 0x3a435e88390e15 0x4e46d3407b8036)) (q (w 0x272c0878d950d22 0x171205cc60d1b7e 0x11bc60e40c58536 0xf9c64386ec81d3) (w 0x32945bc83630202 0xfcc5ef410f9a92 0x26604c80e68267 0x1eac001810f0f49)))) (q (q (q (w 0x1d4204cc02d0132 0x4cc2bd85710e2e 0xb43d785551a3a 0x2c2073c0990f42) (w 0x30d42188cc10866 0x2ad403988d28163 0x1bc45318c6d0162 0x5e41c586c10436)) (q (w 0x2442198d148163 0x1b6039806d001e 0x131c12c811310cd 0xe2c0588455011a) (w 0xe2c433408d82f2 0xa7c63680a08163 0x2ad40438a8f0156 0x23422784bd0162))) (q (q (w 0x26e43c5817900da 0x1e743d785550f66 0x2f34097809901ce 0x574652408d8f56) (w 0xb404cc7ab1a92 0xf9c2fc408d811a 0x28629185270d3e 0x1eb2055c0dd1601)) (q (w 0x3462046c7a7011a 0x19ec1cf860b0fba 0x239452e863d06c6 0xb4058c2850f5e) (w 0x125c15540e78f3e 0x184c3b98c251842 0xdc468c82130f16 0x29bc1428d6b06ce))))) (q (q (q (q (w 0x1e7c7478d911baa 0x39e046802d01ce 0x1e2a097c2350119 0x4e63d487a116be) (w 0x5260bf8a6312a9 0x31b40a483030271 0x1b0c43386ef156a 0x23443489ad0716)) (q (w 0x39c0978d750d92 0xb4087879d005a 0x2365e687ab0f5a 0x9c43b988bd1b41) (w 0x18449a804503ee 0x1d443be87171b52 0x333c2b881530e9a 0x12a42c98d1d0af6))) (q (q (w 0x2b543b740e78aaa 0x1841f68428825f 0x104c0074139892e 0x1b0422a8d711982) (w 0x1f545a6414988aa 0x293c37f84990946 0x94c15981510a92 0x29fa0e5c5550156)) (q (w 0x1d4c54d41fb8d62 0x4bc62d84fd0e5a 0xdf4126421b90a2 0xacc0dc824f04e2) (w 0x1be454f872c845f 0x13fc4e842378156 0x8dc10d8abd031e 0x30fc1298151045e)))) (q (q (q (w 0x371c3d7421b8566 0x936046823980f2 0x115404382271cd9 0x1b404886db001e) (w 0x19840f0898f02f2 0x31fc32685f10cbe 0x1e5c3d08395080e 0x1e74073809d0f3e)) (q (w 0x2342e786e300f2 0x9340168d350d92 0x72c11c406d8f4e 0x1e9c016806d011a) (w 0x1e61b681ea80db 0x1e72036c06d0f59 0x36443cf89ad0016 0x1b435d8a5d06c6))) (q (q (w 0x1e82073c7af005a 0x4bc3b982490272 0x38ec68c878b0426 0x35ac6ea837106ce) (w 0x3a3c3f8839b14de 0x39c016806d050a 0x24640d682148273 0x1d6c2258ab50cc2)) (q (w 0xe2c34f88670dde 0x2343ce879f135a 0x86c09c80e700da 0xb404685cf01ce) (w 0x285a036cbcd0f5a 0x70417d8d0f06c6 0xb40478a6e811b 0x39c036835081cf)))))) (q (q (q (q (q (w 0x15c41b8877281cf 0x11ec37686ab0d9a 0xa141cf859306c6 0x34f209cc555153e) (w 0x5bc09c41ad9a62 0x317209cc0e7005a 0x71c008857111e6 0x1264254879d0bf6)) (q (w 0x72e2aa85930946 0x26cc1fd86b11849 0x34020f0c8f312d6 0x48c6a580b70086) (w 0x35a433886771a1e 0x34f42808af903c2 0x12a42aa81c10456 0x1eac021c4af0946))) (q (q (w 0x1e7c0e5859308f6 0x2ae43cb41cb8aaa 0x17ec0e387a902d2 0x72c3ce889b0582) (w 0x1b407381390f3e 0x333c6ad41c7805a 0x78424c804283c3 0x71c2aa87ab0382)) (q (w 0x39c036802d0396 0xa411940438272 0x1b407380430f3a 0x141c33b8a068273) (w 0x71e25485551a4e 0x2be401b80691be9 0x193433081b703c6 0x71c16785ad18fe)))) (q (q (q (w 0x15c453b871f0e0e 0x1e84257847b05de 0x4e42aa85930952 0xb403680e70086) (w 0x34f427081c68397 0x1dcc09d41c78932 0x55c66c82f70572 0x78466785710af6)) (q (w 0x294c1dd850083c3 0x2be40f18037087e 0x31fc2f881b70cc2 0x1e8416782ef0c9a) (w 0x12a424c84a3038e 0x1b2404e81e10926 0x4e401680e70aaa 0xbaa021c0430396))) (q (q (w 0x1e9a04ec0f11432 0xdf439640438086 0x2352073c44306ee 0x1b1c04680f187ce) (w 0xe82046c0a10202 0x286142879d00a2 0x1b401681398f3e 0x71c0e6879c838f)) (q (w 0x226c05f41c780da 0x103438a40bf8f3a 0xe1c05741cb8cbe 0x28405f879e815f) (w 0x2860368043005a 0x2724623802108a9 0x2c441840218a5e 0x1ea2058c02d0dc6))))) (q (q (q (q (w 0x1e5c0148563104e 0x2843ce87af0f42 0x42c03681c708c6 0xdb46c840a18086) (w 0x1b0c531878a817f 0x1ea437683b516be 0x1e843c18d9b06c6 0x71e01687ab0f5e)) (q (w 0x1b405f879f068a 0x10c243802d0142 0x1e7a0e6c0430216 0x1eac3cb80b1012e) (w 0x71c2b18332812f 0x25c00587970162 0x73402180a100da 0x52204bc0430216))) (q (q (w 0x282058c1cb0f8e 0x5263cf802d017e 0x23020e3c2c31249 0x72e14389ff16be) (w 0xbdc06b83c31191 0x2c408081290886 0x1d5c1b1821f12e2 0x1e845f081cb0f16)) (q (w 0x2bc1a281350dc6 0x25c01680a10292 0x10c010806d0086 0x3842424021812e) (w 0x36446c7836b01b6 0x158c7248a9f050a 0xeec51e86a88163 0x250428384dd0c16)))) (q (q (q (w 0x158c06b80c9132e 0xf9c03184b68193 0xbd4294810315ba 0x38615886a705ee) (w 0x16a40d580c905d5 0x304407040c98432 0x209c3d480c90562 0xccc0dd875706c6)) (q (w 0x1e2c058879f015e 0x158c0e58a9f1c92 0xbbc3d087970f5e 0x25c0508463005a) (w 0x42c010806d0086 0x29bc3cf40218086 0x25e016802102c6 0x19fc66c801f0bbd))) (q (q (w 0x2a7c0fb81f913aa 0x287c3c58a290ac6 0x8043d0882b0f2e 0x1b8c04b817d02fe) (w 0x84016804300da 0x2eb41a18a4c8043 0x1e7444d82c10bf6 0x2d440788b788143)) (q (w 0x95474640af8f56 0x28417780af080e 0x14bc016806d05fa 0x1eb402180970042) (w 0x10e297808c8043 0x8600180210f49 0x258a036ce2d01a9 0x2144478868703da)))))))) (q (q (q (q (q (q (q (w 0x12a4683863d16c2 0x7bc3a08bb6811b 0x3694081896301ce 0x16b42d4808d10a2) (w 0x30fc0a8801d067a 0x12a452785590566 0x8601087a2803b 0x160432887730cf5)) (q (w 0xae40dc81c108fe 0x1e044ad8d9d0fae 0x236142836d021a 0x6340728dcd129d) (w 0x28652e87ae812f 0x5bc1d040af86c6 0x2d943b340b18f4e 0x6242bd8b0e8193))) (q (q (w 0x375436a831f08c2 0x25bc070c55518ba 0x84337802d0aaa 0x1e7c500802081cf) (w 0x2c407380f18f3a 0x20ba058c7a7015e 0x32a436a40e788c2 0xc82085c55518ba)) (q (w 0x169450d83fb1b06 0x5260e08a6d165a 0x2cea0d5c18911e1 0x30fc05582530072) (w 0x2b744b181f70566 0xacc0fd80ab187e 0x17720e6c55504a6 0x257437b871f033a)))) (q (q (q (w 0x1a4c35887710eee 0x42c36a89491c32 0x155467886d118ba 0x373470c8506833b) (w 0x1c0c24d806883d7 0x1bdc44381bf199e 0x16cc2ee81f303f2 0x1b5434986b10782)) (q (w 0x15540f586d118ba 0x2dc17c40699576 0x1a40ce41ed8576 0x126c63e4069839a) (w 0x10841e688f30e8a 0x7e40df8555199e 0x1b54230822503e6 0x15540f58c5d1baa))) (q (q (w 0x62c30c8a50833b 0x19bc2aa8069033a 0x2bc058802d0042 0x1b3c2af882e80d3) (w 0x1a43d340b18da2 0x6761b083a080d3 0x6fe3d58af70f41 0x1b0422a84c90339)) (q (w 0x840348bd30dda 0x106c346419d86c6 0x1fdc40389c10542 0x736010866f005a) (w 0x158c3cf87690f2d 0x1da44dc41ef8da2 0x1154010879f02ee 0x29745e986ed0d82))))) (q (q (q (q (w 0x67401083630427 0x1aac0f7419d80d2 0x2f4c37686c108aa 0x29743d781ef8042) (w 0xd8c034819d06da 0x6765f487a680d3 0x241c070422580d2 0x2ac04b81fb14b6)) (q (w 0x8433787ab0aaa 0x155401080c9005a 0x89405087a701e2 0xe411581ac812f) (w 0x15540f58d4b0382 0xf9c0808c888073 0x1d5443182fb0c7a 0x2b0c37740c98382))) (q (q (w 0x2b720d6ca5d0192 0x155447d81fb0156 0x32456f87aa8467 0x1a404b802d0042) (w 0x94c11987a6812f 0x9366f080208473 0x9563fb838b100d 0x25c112824d849a)) (q (w 0x9ce06187e684b3 0xe6c139838b0f39 0x25e04b806904b2 0x96656983290879) (w 0x20cc4378c8f0e09 0x4740168d490042 0x18f43aa42738042 0x20ac3d7880311ca)))) (q (q (q (w 0x9cc08e802d0dc6 0x16cc2e142738042 0x1a4c09d8cc70a02 0x7cc115899701b6) (w 0x704431803905ea 0x2c7a01cc5551a96 0x1eac3298b1d109e 0x1a413980210072)) (q (w 0x110c01cc101005a 0x9cc2aa823903d6 0x89404b802d00d2 0x25e00187a50f4e) (w 0xc7a050c24d0141 0xb40c480a10aaa 0x25c11287a701e2 0x1b4401c885481b7))) (q (q (w 0x1a413985550356 0xc11287a5012e 0xe63d380db005a 0x73204bc0690735) (w 0x297451a86ef0ca6 0x6d43cf40db8042 0x62412a80da8313 0x84c01040db8042)) (q (w 0x6d601c80970313 0xe3415081e91075 0x843cf838b070e 0x36e06d8d35005a) (w 0x5dc0e6c0970f3d 0x843d281b501b6 0x6d601c80970006 0xc3d281ef0359)))))) (q (q (q (q (q (w 0xcd20d6c021005a 0x7341c38b29071a 0x6b43d58653083e 0x1e940da82ef0f06) (w 0xb40018039012e 0x20ba01cc0690042 0x1eba034c13b198e 0x39a04bc02110de)) (q (w 0x15542a18c5d153e 0x7c41f5842681cf 0x12cc6bf8465161e 0x375413c8d95153e) (w 0x4bc3478cf88277 0x9b409d872d0162 0x1e9a097c7f104f2 0x9b42d6866f01ce))) (q (q (w 0xe4010809704f2 0x1dc40854097805a 0x2bec010866f0dee 0x42e2aa8a9f0072) (w 0x15543688db90f55 0xe4085823f048a 0x38633780e08217 0x25c05085ad0215)) (q (w 0x31943fb40978f4e 0x20b40aa87be8277 0xad41e3861e82ab 0x63c521876b0d2e) (w 0xb413680210cde 0x243c09d81550072 0xb5c22a413b8042 0x5563d78b0916ba)))) (q (q (q (w 0x16ac01087a70276 0x12d204bc399012e 0x35f458b875d02de 0x15540738a9f1576) (w 0x39e13c826d0506 0x19bc01680970f4e 0x42a04bc0390042 0x3c42aa802d12de)) (q (w 0x1e9404b80a10f4e 0x1e401640978006 0x1ebc23589ea8143 0x552085c0210142) (w 0x8408585ab0142 0x28604b8bcd0732 0x28404b80af04e5 0x2b740ae89628143))) (q (q (w 0x94c0fd80ab0466 0xe2055c55515f6 0xb4010866f01ce 0x129424d87f2815f) (w 0xddc66787330e62 0x1a2085c55515f6 0x1a634986990572 0x2b04034810b05e9)) (q (w 0x1a62aa8afb0382 0x5246c18b551239 0x2b040348abb0b4a 0x2bec05787ab0382) (w 0x8433786e30aaa 0x2843d3802d0072 0x8408e8069812e 0x1a142fa87a0812f))))) (q (q (q (q (w 0x35f40c78a510c16 0x1a4329826b01c2 0xb401c80970aaa 0xb407380f10042) (w 0x25c01c80210cde 0x1bb435586cc8143 0x194c12c84110c16 0x2ac177855500d2)) (q (w 0xb401c80970142 0x17d408b40a18042 0x35f43cf87a1165e 0x39c3d280a10f52) (w 0xe4010866f005a 0x1e9c04b800300d2 0x194c20f833480d3 0x35143db4097842e))) (q (q (w 0x28603480210f22 0x4bc3ca8d450f81 0xa0c010866f0142 0x34d401680690072) (w 0x1a40108bc70fb2 0x8ec045878a8143 0x1aac05840ab869e 0x1e5c3768563153e)) (q (w 0x9b433780ab0186 0x9443138bb104f2 0x1f6414180a10f3a 0xb4010803904d6) (w 0x35143cb40a18f52 0x845c485630f16 0x1a43ec80390506 0x1cc58d40ab805a)))) (q (q (q (w 0x1e2c68a800f0112 0x13342978b5705fa 0x94410b80ab0f42 0xa0c010826b0f3a) (w 0x2840348039005a 0x1f64061879c80e7 0x1cc01086530dde 0xfac4078b7a80e7)) (q (w 0x1e0c5bc836306ca 0x9e413687ab0382 0xe401680730fb2 0x1eac02187a08113) (w 0xb403480730112 0x13245a186888087 0x9742f6840d08aa 0x1bbc34e86ab1232))) (q (q (w 0x194c20f8bd1012e 0x1f64010826b0086 0x1cc17780690072 0x36c0c44043979a) (w 0x8402187a50486 0x7ba039c0690006 0x1f643d5878306c6 0x10c3d2802d00e6)) (q (w 0x2c9a016c0690006 0x194c377838b012e 0x1e9401c826b0f3e 0x1a400180210086) (w 0x9040364021805a 0x30cc1b383a10646 0x1e8a01cc16f005b 0x9b403640218042))))))) (q (q (q (q (q (q (w 0x5bc5f58af31c8a 0x107c14584548087 0x40451540698ca6 0x84275867d0a46) (w 0x1e7c2d787a680e7 0x1c400740898f3a 0x1d0c00b409780d6 0x14b427588648143)) (q (w 0x2be5fb84548157 0x15ac55a8b3d08b5 0x13ac27c813501e6 0x1e5c2ad85a681b7) (w 0x36e3d680d701b6 0x19c3d4870712a5 0x14a455a80111d06 0x295421183e707e6))) (q (q (w 0x13ac06d8ae50776 0x1eb425485930a76 0x1e843d586c90af6 0x99401087ad02ea) (w 0xf43d74067811e 0x22403387ad0f42 0x2ba033c79f0f4e 0x8403387f510d2)) (q (w 0x36e6b7878e80cf 0x14ac275833b0f39 0x2f0c55a40e18042 0x14ac4f184eb01c2) (w 0x2f9c31940e18042 0x84073c52b09d6 0xb0416587bc81e3 0x384078410b956a)))) (q (q (q (w 0x2d4c3d740e180ce 0x1aec4e7878681e3 0x38407887af089e 0x214406b8ae481e3) (w 0x45e010893b0776 0x174c1bb8d9f0e61 0x4044b18857038a 0xf9c1f58529089a)) (q (w 0x293c2ac854b022e 0x1eac254802109d6 0x1e743d087ad0f4e 0x1cc3ce411781e2) (w 0x1ce01081170a56 0x16dc5ca8d950839 0x1ea42d2860d166a 0x15743cb80f31d06))) (q (q (w 0x45e25485590a96 0x1c40548725135d 0x5a43c580470f2e 0x45c2c987b302c6) (w 0xa9c1c5817b001e 0x38461b87af0e32 0x1eb43d384a90f56 0x11e01080730f42)) (q (w 0x1a8418380d10a15 0x122c49d86f10776 0x1222054c4eb07ce 0x1e5c14a8071010e) (w 0x1ecc0b181690f16 0x24400781170b26 0x1e9c25480470152 0x1e8438c82a70716))))) (q (q (q (q (w 0x38461b87af0f5a 0xf7401080730f56 0x38401080730716 0xa3c1c387e0808f) (w 0x1342a9407384be 0x154a026c4171ade 0x13429480db0092 0x69c47a87a8810f)) (q (w 0x2a616282e9030e 0x14a40438ab7022a 0x842758073009a 0x1eb415686e31056) (w 0x341c03f8458809b 0x1242a9826b052a 0x103c2948055009e 0x13e156802109d6))) (q (q (w 0x1e5c741855d059d 0x2a400781a509b2 0x1e9c026804f156e 0x1eb43d082ad0042) (w 0x1b8c07080471056 0x51452685fa809b 0xab412d804d0582 0x11e01080e1008e)) (q (w 0x1152026c0ab0f5d 0x14b4093811507a2 0x3a2a027c0210fea 0x1e743d587970aba) (w 0x2f9c078804f0f5a 0x8455884eb0a5a 0x17f4303404f808e 0x2ac02787ef104a)))) (q (q (q (w 0x8416f87ad0a5a 0xa74105404f808e 0x2dec30081b70f52 0x1ebc3d587970aba) (w 0x14841f380730156 0x1e9c153838b09d6 0xb7c03387ad00ea 0x2ac40278ab51792)) (q (w 0x84023852d0fea 0x1b042d584c4809f 0x2b5c05786a31146 0x1fd45f38521009e) (w 0x8427580470a5a 0x13e0b98836808f 0x151a033c5af0f3d 0x16a45e080350662))) (q (q (w 0x182c30687a90536 0x2f5c10f8da6806b 0x1bc41b1838711f6 0x365433c863d049e) (w 0x12a42e784eb006a 0xd60108aad0f42 0xa6c6a8833915c9 0x93c241865080e7)) (q (w 0x12a43068d950cf2 0x1fc03987a880ff 0x1a7435586c11236 0x1ebc2e786e3006a) (w 0x11c55687a11956 0x27ca01ac7ad0042 0x215c4b18363036e 0x197c20685290202)))))) (q (q (q (q (q (w 0xd4039c02109d6 0x1e9c02380890f3a 0x142c2348596806b 0x1e7442b83630eb6) (w 0x40402384eb0a56 0xd6010803513c6 0x164c29d803b0ad5 0x13e409a816f0af6)) (q (w 0x2b43d484a903ae 0x2ab43d087ad0f5e 0xee0108035008e 0x14a41868413116d) (w 0x25da03fc1d7156a 0x24038818504ce 0xd8c13586ef00fe 0x2943cb8c2d0742))) (q (q (w 0x13ac0ba878b0076 0x1e9c0238aad0f5a 0xee01080350f3e 0x1e9c3cf803d0f59) (w 0x25c2ca8ab4807b 0x14a43c582ff04c2 0x5d43778d370122 0xec35d865f081a)) (q (w 0x1eb43cf803d0f5e 0x2ab427587a70f42 0x8401a804703ae 0x8c0138ae48077) (w 0x205412f81a10406 0x1fc74486a50cc2 0xec1c582a70aae 0xd402381d709d6)))) (q (q (q (w 0x35c26a40238042 0x2c4c1dd85130077 0x1eb43d787a90c1a 0x2ad463280210bfe) (w 0xd4011852b13c6 0x1ea2011c021008e 0x61c0d38ae50fa6 0x1eb415684d914ea)) (q (w 0x1e5c2ae8e46806b 0x20ac038c7ad0952 0x2ab401187a10dc6 0x1e9c01a8021008e) (w 0x8437180891056 0x3dc08540358046 0x127473e85bf001e 0xd203fc1d70596))) (q (q (w 0x11c011807f01ce 0xf445a240238042 0x14b45e481271146 0x5c249803e806b) (w 0x1df43a081210f52 0x15ec2a0874d0ea2 0x8427c86e31c5a 0x14c3c540478cde)) (q (w 0x1eac023816302da 0x52a029c29707ce 0x18b404986371266 0x1b0432c84551702) (w 0x215c1b186ed0dde 0x1e8402985290202 0x13ac1a487af0f3a 0x2c9c10c802118ca))))) (q (q (q (q (w 0x5a402340538046 0xddc06a40478f2e 0x1b0432c845508ae 0xd8c12386ed0dde) (w 0x14a4080885712c6 0x1e843d5804707ce 0x13ac02987af0f3a 0x2c9c10f802118ca)) (q (w 0x215c3ce40478046 0x2d1436086ed06c6 0x2ac442e85210202 0x1e9c02380cd0a5a) (w 0x13ac0448297164e 0x201a023c0210046 0x1f9a029c7f70b5e 0x14c03387e90072))) (q (q (w 0x2ab4011830f18ca 0xe602387a70042 0x14b45f38adb0a41 0x36c101404789d6) (w 0x3c374806b0cb2 0xb940c180f70d42 0x28b4450873d09b2 0x2c9c1568343033e)) (q (w 0x11c2758089052e 0x14e01080390046 0x1bb44f8871b1231 0xbaa03fcd290ca6) (w 0x67c6f9834f0ebe 0x13c3da8a7500fe 0xc3c3d787e70c3a 0x14c011803918ca)))) (q (q (q (w 0xc3c03340398042 0x1e9c02980390046 0x14e0798e828073 0x1f64047802d0f41) (w 0x7945dc89ac805b 0x3652033c2ef0f3e 0x19a03fc211161e 0xe401187d9005a)) (q (w 0x15743cb402d8f4e 0x1ebc3d384930b26 0x1d422284d102ca 0x3454007803507ae) (w 0x3342968be70a42 0x8c63284eb005a 0x1eba016c0390042 0x75c2f389f10186))) (q (q (w 0x319401686530546 0x2ad2016c0390046 0x2adc15f82e9034a 0x280424e82cb0582) (w 0x8c0108039005a 0xe6151807c805b 0x14ac01c8a210361 0x13ac011802d05be)) (q (w 0x2643ce40238042 0x1e43cf402d8046 0x1eba01cc79d0046 0xe601680391956) (w 0x13e400e8a4b0f51 0xe43d080230042 0xb40108aad0f3a 0x67200ec7a70f5a))))))))) (q (q (q (q (q (q (q (q (w 0x308431e86f106c6 0x1e7c35d84a9050a 0x88401187af0f42 0x82016c7ad003a) (w 0xb43d34039809a 0xf43d0402d8072 0x302c34d4039805a 0x61c0c683a90c16)) (q (w 0x34cc35882b51b2a 0x4941e7403d9afe 0x13601084f9002e 0x1b40b480530f2d) (w 0x1341f38529156a 0x1ea401e87310e8a 0x1eac6ba8133051a 0x216c27584f90626))) (q (q (w 0x8c01087a10952 0x1ea42d483ac807b 0x39e46d483bb0c1a 0x1d4439587490ef2) (w 0x12a41d785410af6 0x3b4572404d8b9e 0xf9c209893b0776 0x16e2029c4eb0a52)) (q (w 0xf7c1d640678cba 0x3372036c4eb0b52 0x1b41888cf5135e 0x2ad407680670a3a) (w 0x1e5c3c580530226 0x1340b1816902da 0x8c28a84eb0dc6 0xe2c01e80210f42)))) (q (q (q (w 0x1eb400e802d0072 0x24e406b80668073 0x2ad401a87970aba 0xe42968ab10a42) (w 0x74010802309d6 0x374a00ec7a7005a 0x1ea40f681b70382 0x21440278c8f00f6)) (q (w 0x6ac01084f911e2 0x35c2348ae4805b 0x1ea43168abd0d12 0x1cc4f4825908aa) (w 0xa843d5865315be 0xb43cf8b27021e 0x7401180210f3a 0x38b4704402d8fb2))) (q (q (w 0x15ec2a08af30742 0x1f643cf8035811e 0xf63d080398046 0x7e46bf826f1131) (w 0x1e2c0c3857b0a82 0x24c68686370402 0x87c46787970692 0x196422a862d08ae)) (q (w 0x26b437786ab0d82 0x1f6401e8b270716 0xb6016801d0046 0xb429680f90b71) (w 0x1e9c010801d0046 0x22641bb80c8803b 0x22c24a8387005b 0x5e4552814d0776))))) (q (q (q (q (w 0x15743cb834514ea 0x841d785930a76 0xa3442d81cb0f16 0xb201ec0230952) (w 0x22c49d838707d6 0x1564552814d0776 0xa3442d81e10a96 0xd140b180230952)) (q (w 0x72c3c5802114ea 0xf466a803d0046 0xeec24a8708805b 0x14ec2ae8797154a) (w 0x12a428a83af0b26 0x26840ef8bc4807b 0xf941f3821d0a52 0xeec2d4808b1276))) (q (q (w 0x51c5528a99029a 0x8453a816309d6 0x1eac0e5878b068a 0x8c3ce802d007a) (w 0xb401e8cd50042 0x1f64010879d0f5a 0xb63d0801d0112 0x1f643ce80430f3d)) (q (w 0x5e4094403d8046 0x2a941dd84ab0f16 0x2c9c0108a750046 0x194c3aa87aa8087) (w 0x124c1be891f0c7a 0x157454f859301aa 0x87c71680430f2e 0x8c0bb8b270542)))) (q (q (q (w 0x1e5c04580f48047 0x58c0b681690f16 0x2c9c10b80210046 0xb43ec801d007a) (w 0x280c03840238f42 0x8c177803902ee 0x8400e87d9008e 0x7401080470f42)) (q (w 0x32c08a401d8f4e 0x14ac2758be70a1a 0x8e010801d13c6 0x8401184c30039) (w 0x8e428879c803b 0xb72016c1d718a9 0x743d84039803a 0x1be405b82d4807b))) (q (q (w 0x11e67b803c8087 0x25f2026cb9f0f5d 0xa6c2e340539646 0xdbc60c866480cf) (w 0x2c840a08e5c80db 0x26641ab40719152 0x31c510845480e7 0x1824286407594fa)) (q (w 0x3c627858e80f3 0x21cc73e85e7081a 0xa6c2d481d7066e 0x1f615383a480f7) (w 0x1d2043c8610f45 0x1c419540758a56 0x32645a281da8113 0x1be2045c52f018e)))))) (q (q (q (q (q (w 0x7da047c1090206 0x34e2048c1bd03ba 0x16846fd409380ee 0x85c3318056812f) (w 0xa6c0eb870d0bce 0x7c3e840578b52 0x19e2d48066803f 0xa6c2f340998c16)) (q (w 0x1e12054c5a903ae 0x1a7459b40ab995a 0x2b62f3884b0976 0x1ab442f89f70d9d) (w 0xe1c1d1899e815f 0x32632f8402818f 0x8342e3825f0c71 0x18fc28b8bfe8197))) (q (q (w 0x2e1c34e8bec81a3 0x2f4c32c809e81ab 0x36e1598dba813f 0x189c24988e10b99) (w 0xfe1f7803f0346 0x1ea2070c86d0fad 0x1e9a073c7a101f2 0x2646bb40ed85ba)) (q (w 0x3c601c87a48133 0x1ea079c7a30006 0x1d2a02bc057054e 0x34ca009ce790026) (w 0xfbc524407b97e6 0x42600e840481eb 0xf4a076c7a701da 0x117c3fe410b803a)))) (q (q (q (w 0x394448182da821f 0x6600c88168227 0x4562ea81c90bad 0x207208bc1cf0609) (w 0x984260410f821e 0x3401884ed102a 0x10e4604865f1a7e 0x17fc14d80a91b5e)) (q (w 0x22aa006c1d70b52 0x14ac2758c511802 0x226432a88888063 0x15fc114848d137a) (w 0x47669983ef0b0a 0x2f0a090c2d10469 0x85455a87a30a56 0x75c02b84b91bca))) (q (q (w 0xe643ce88790186 0x168202bc6e30242 0x40c16641278756 0xe0417b8bd70b16) (w 0x1ec435680570566 0x1eac20d87a5003a 0x162402bc0ed0242 0x31648280c48207)) (q (w 0x1ea43068c9f0d9d 0x40c3d88d11018a 0x1eb4076812100ae 0x55c1fc40578f56) (w 0x1ad40a7839c818b 0x36745eb80c51b4e 0xacc46c836f182e 0x1c343318454818b))))) (q (q (q (q (w 0xa6c054873b11f2 0xf2a081c1d70b52 0xc600e87b10062 0xb6c15881870205) (w 0x1eac3d7801d05aa 0x141c5b18dd08207 0xf0465e84e11abe 0x163408187a918e2)) (q (w 0x1e7c01887a30f5a 0x40e07687ab00ae 0x226424f83bd0845 0x367437286b30b16) (w 0xf9c11e8d8906ea 0x2a46d7870d0c7a 0x1ec43d685a90536 0xc43d181d7003a))) (q (q (w 0x3b43d580570f3e 0x127c33a88088253 0x9d42c1858b0026 0xf041ba8d9d0736) (w 0x40c06e81290f52 0x3143ce80310f46 0x15c3cf87ab01da 0x1e9400e87b10f5a)) (q (w 0x1e9400e87b10b96 0x33aa009c0570f3e 0x8241b4891b0c26 0x1eb405386ad1aee) (w 0x1e7c0098e010f5e 0x14634403180ae 0x11bc6ca8639043e 0xa6c03385c90c16)))) (q (q (q (w 0x6c05c87a90b52 0x21444788197030e 0x1ebc3d587ad0566 0x306c3c540059c02) (w 0x106c054800d0c7a 0x125c3bd400d8f5a 0x1abc50b86790cf6 0x272c1df8d950d56)) (q (w 0x343d48b130c1a 0x1ec4002879d0186 0xc3d787a30062 0x1e7c00985151c02) (w 0x163d687ab00ae 0x10c62080e50e25 0x1a44359858b0f46 0x39bc140872d0a56))) (q (q (w 0x2dc460b806d15ce 0x1e7c6c4858d0566 0x1ec431f80ed0242 0x143d687a5003a) (w 0x1a5c0968114801b 0x44c16a863f0d26 0x18fc090879f1b12 0x4e3d6801d0f62)) (q (w 0x72437f88950c8d 0x271c2c1858b008a 0x3941ba8d9d14e6 0x130c3d1801301ba) (w 0x1e7c6c4800d0f3a 0x1ec431f80ed0242 0x1eb400287a5003a 0x36ac48d879a801b))))))) (q (q (q (q (q (q (w 0x18fc00686ad17fe 0x1eb43d2801d0f62 0x21e42da400d800a 0xfbc06884350f3a) (w 0x143d68003027a 0x43407a4013801a 0x146a080319a22 0x10e00987b1001a)) (q (w 0x3d4080811b060d 0x4f4061879f10f2 0x1e7400680050006 0x10c02e80130f62) (w 0x143d68003027a 0x4842b64005801a 0x1ec400287ad01da 0x86c3d1400d803a))) (q (q (w 0x1e9400680ed0756 0x2c52009c7ad000a 0x1422021cd330e62 0x1ab4476858b056a) (w 0x35dc6ea84fd0f36 0x10c356891b10be 0x3474356891b025a 0x1e7426187a3171a)) (q (w 0x743d8800d0026 0x363d680ed0f4a 0xd8c3ad845708cd 0xbcc11788590e5e) (w 0x16243d8879d0356 0x343d680050f56 0xb8c677859c8027 0x72c3c580ed02fe)))) (q (q (q (w 0x1eb400285890f62 0x3470087af0026 0xd6c0ac8d90801b 0x143d6800d0f3e) (w 0x29cc0de8730801b 0x127c1ba8b151b3a 0x1ec431f8c211b12 0x143d687a5003a)) (q (w 0x3b4090879f001a 0x10e001813c8027 0x146c3d840138026 0x343d687a5003a) (w 0x1a3c16640458026 0x4fc5428cc50c82 0x106c15980fb0382 0x1eb400985cf000a))) (q (q (w 0x15e006804507de 0x264432a80b7055d 0x47431f8bff1aee 0xfbc00185850afe) (w 0x49415786ce80bb 0xfbc00185810b0e 0x190c0de8a0480db 0x1ec407a810500da)) (q (w 0x15c3ce80c300ba 0x1eb40068013008a 0x1a940984005800a 0x7fc102802510e6) (w 0x75c1518297054e 0x2d3c0398960801b 0x140388b2118a2 0x2aa009c4eb0a56))))) (q (q (q (q (w 0x2a7a012c68b177e 0xb2022cd9513ee 0xe0c444402d815a 0x162c02240578c96) (w 0x5f472e40458a82 0x1e7c006802280bb 0x8e00287ab0f4a 0xcac3d483c114b1)) (q (w 0x7420d80130f46 0x1e9a009c00503ae 0xe64009806d808e 0x742e587b08027) (w 0x1cc00987ae80e7 0x8c3d588510f3a 0x48451140138f4a 0x1ce00e87b10047))) (q (q (w 0x3c43d3805d024d 0x1e7c006879d0026 0x29e00287ab0f4a 0xd8c21587b907c5) (w 0x17e0028bd700be 0x33cc37e829311f5 0x124c269878b00be 0x1e9c06e80e5004a)) (q (w 0x29c3d180390b42 0xa8c03986ad0682 0x1ec43ce82970026 0x1e943cf800d003a) (w 0x1e9a006c0050f56 0x1ec4454802599ee 0x4c06b87a5003a 0xa4451b405f801a)))) (q (q (q (w 0x1e9c19587a90782 0x17c3d180390b42 0x4c3d580050836 0x172c3d740138f4a) (w 0x1e9400e87b10026 0x4e2c4800d801a 0x1eac3cf856902bd 0x1ec202fc00d000a)) (q (w 0xb202fc05f0026 0x194c15181d70186 0x17c00987b107b6 0x3428a8e010f5e) (w 0x36002841b0f56 0x1ec4009c0230f3d 0xb63d28023803a 0x1bf202fc0730f49))) (q (q (w 0x1e5c06f80d902c2 0x19243f9407380ba 0xfcc5738ae30452 0x3740728ad510ee) (w 0x1cb439880730f46 0x344c002866f0e5e 0xbda039c01d0f62 0x1cc1bc86b502b6)) (q (w 0x1ec407887a710a2 0xb43cf87a5003a 0x30a2039c00d0566 0x182c51084550cda) (w 0xd7c6bb852b0286 0x1f405983b10f46 0x342e780390f4e 0x1414b801d0f62)))))) (q (q (q (q (q (w 0x2ec43c85e50d92 0xb4039879f0f3a 0x14ac02940738f4a 0x14e454807118a2) (w 0x1c63d7800500da 0x146af80e307c5 0xc940a9839c80fb 0x1c5c37e872d1b5a)) (q (w 0x1a4405e842307e6 0x119452c823d0d32 0x14f447f86b701fe 0x2ebc30584790dc2) (w 0x169457b83c90782 0x1f43cb80890f52 0x1c43d180390f4e 0x14337841b0f5e))) (q (q (w 0x1cc3d2801d0f62 0x16445764071801a 0x29e2bc854b1132 0xdd462080450a49) (w 0x1b3c42f846509f2 0x11600e87b10d5a 0xf045d78ac70a79 0x1e8c6ea89790b4a)) (q (w 0x1b3c23280a7008a 0x1c41b986ad10be 0x34002866f00e6 0x1c63d2801d0f62) (w 0x1e9a039c29901a9 0xb2470940a98072 0x16942db40ab8222 0x8340138490815b)))) (q (q (q (w 0x2b43d482990352 0x2ec2f280ab001e 0xb428c879d10f2 0x34002879f052e) (w 0x87c3d2801d0f62 0x14c012402780e2 0x743d88027000a 0x65468440258f4a)) (q (w 0x1f43cb80890f52 0x943d180390f4e 0x1c43d280050836 0x1ab45684025801a) (w 0x1c401380250f5e 0x963d2801d0f62 0xc401240278b12 0x18f4502402d801a))) (q (q (w 0xc2c35081b70dd6 0x2ec07a8101060e 0x1ec4016879d10f2 0x1e7c0068025004e) (w 0x2fbc2418cae804f 0x1ae40c9845b0d1e 0x2144478810718d6 0xb61f782b31b82)) (q (w 0x36c37c81710e6d 0x4ac29f839d0736 0x2144478801b189a 0xc1598dc116e2) (w 0x36b439f80ae8037 0xdcc08e874d014e 0x1614114857f10be 0x942018c00307de))))) (q (q (q (q (w 0x1baa01fc299007e 0x276c31e81b718f6 0x40401f87a91962 0x30c01887b101ea) (w 0x14337801b0f3a 0x340128003027a 0x5bc191401b804e 0x94001813d0036)) (q (w 0x4dc0574031804e 0xc2c2857f023a 0xb46e286b8807f 0x1e72016c3ef0566) (w 0xfc3d8802d04a2 0x6c10f83230062 0x94001813d004e 0xff2006c005001a))) (q (q (w 0x17bc4e986230066 0x379c454401b8b52 0x9e6db87a3004b 0x34002801b0f52) (w 0x6e3d7802300da 0x14ac02e807913c5 0x157c6f4402389d6 0x54411b853b0b16)) (q (w 0x19bc1598dbd04a6 0x1152016c00d000a 0x1e1459c82270ed2 0xb43ce80bb1632) (w 0x17bc01187a30166 0x1ec43d48a310b52 0x1eac00d86c9003a 0x8e01c87a7000a)))) (q (q (q (w 0x8a012c0250019 0xe43d3800d004e 0x1e7c1ba80ea8047 0x6c002866f0046) (w 0x6e00e87b10f56 0x1e5c6b58d450f15 0x1e9c02987a300fa 0x1e7c0068005008e)) (q (w 0x8e3d287af00be 0x20bc15a837b023d 0x35dc02b885f08ca 0x1e9c02e80250f2e) (w 0x6c002866f01e2 0x743d880230d5a 0x2c2012c79f0f4a 0x358c35680050cde))) (q (q (w 0x743d8800d0036 0x15342c58b0e804f 0x9c54f8d950abe 0x943d18d6300ae) (w 0x743d880050cde 0x8c3d2801b001a 0x358c6ea8978804b 0x119405380450f46)) (q (w 0x941b986cf10be 0x6c00680050cde 0x743d880230d5a 0x186c58a401b8f4a) (w 0x18c15b86cf0dfe 0xc5c61f86ad00c2 0x743d8801b0046 0x162400dc00d0f4a)))))))) (q (q (q (q (q (w 0x1432984de8047 0x8c3d840258036 0x8e3d5879f004a 0x8241b4846519d5) (w 0x960758d7710be 0x4f4011858d0069 0x9e00d800d0006 0x12fc482809f04b1)) (q (w 0x1d9a016ce670bde 0xeec06b80c31922 0x323c3b582db0f3a 0x1e9c01687a9031e) (w 0x1454002841b004e 0xc09e87ab0f46 0x3612013c01b001a 0xd8c3ce82230562))) (q (q (w 0x3ac4ca80250d72 0xc5401387b10d5a 0x1433780230732 0x3400d8003027a) (w 0x19404888988047 0x96114847100fe 0x940c78d7f0de9 0x15fc2c282290aea)) (q (w 0x207a012c3ef0006 0xc41780171b26 0x5e398874507de 0x2c3c3ba847b0141) (w 0x365422d853b1766 0x9e1f78003153e 0x26b2018cc831409 0x6dc0e0879d18f6)))) (q (q (q (w 0x344407a81010062 0xce011800d0036 0xc5c2ba806508e1 0x16141148025015a) (w 0x961f780030afe 0xd613686550735 0x1dfc368864f0db1 0x5c398844708b6)) (q (w 0x5e01283ef004e 0x276c52183c51ac1 0xbc200bc0171222 0xd400b8c3f0d32) (w 0x943d880330f3e 0xc09e802307de 0x14337800d0036 0x36087881a800b))) (q (q (w 0xa9403b84cf1115 0x6e4d582bc802f 0x3400181990031 0xe0c51f4019868e) (w 0x2062011c64b037a 0xa5c34540258042 0x6e203801a804f 0x16a42f889830635)) (q (w 0x21c42f403399be 0x9246da878a806b 0x1e8416f803506ea 0xfe00e87b1000a) (w 0xd401f8cb90f3d 0x14bc16f801d0f62 0x143d087ad099a 0x1ec201fc7a50152))))) (q (q (w 0x22c135801d1aae 0x143d080cd0242 0x1eb401f80a90f5e 0x26d43d8403f8f4a) (w 0xb7c3d18797003a 0x11600287a10f4a 0x1140908c410f3d 0x1e943cb801d0f62)) (w 0x8b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,712789),(2,598069),(3,1031427681042202664),(5,139103321989175),(6,963838496421363776),(9,8523841600),(11,8523409190180961263656),(12,1139528361791193152),(13,628946084029577262529404018871),(14,2089175),(15,27203930345656096844718117),(16,2089172),(17,69825900961833),(18,14228111444),(19,8892402627796627103784),(20,127008962437172),(21,8892402627248012320969),(22,631422266339602931684231151657),(23,972894629849505844),(24,9408695218151759618086),(25,4685803660271382081122331114512425),(26,116558702567549),(28,1761377),(29,81922005762101),(30,1761406),(31,61578422951976),(32,314470018574778765169786257412),(33,1015895),(34,123705527812149),(38,138546988720213),(39,68725986828317),(40,100609676443681),(44,7969930299079092658311),(51,1062976521021718568),(52,9408924972111030395086),(53,79723788034088),(55,110510113611816),(57,1139543212245155880),(58,1139543211977138389),(61,972894630654206005),(64,3984712917444804714513),(65,4612140924325849178129),(66,26297014611001893227708460),(67,116558702551133),(70,38085775512833837402349609),(71,218256749289476),(73,70125999545369695016329256),(74,83021651173429),(75,954848889687941161),(76,8523427176536958017576),(78,6936777500419930759220),(81,123705595404400),(82,123155771826209),(90,563017030543646797),(93,12953575607),(95,62126769496105),(97,12819292285),(99,631407757753829836115812712593),(100,9408884439712907468966),(101,343044507402265591544284910129212891922472),(102,132506789158952),(103,1013427027636887699),(105,4685968447310448222249),(112,9408303396186944364566),(115,132505446154312),(116,1135039063399112893),(117,4686036006255144214590),(118,224),(119,117107988783156),(121,1736801),(123,117107988668468),(124,132506520821961),(126,1013428127752904905),(132,2089057),(133,2089184),(139,7010591510958326538280),(140,14362787991),(144,15101075580),(145,495452588557656105),(156,864753254486409257),(158,8322211924),(162,869298644212678696),(175,1835095),(181,8523224525002509361192),(200,454889953395261445),(204,16980287575),(205,8301904132363334688808),(207,95118829191208),(210,90718635196456),(211,125905154768936),(215,125905155432500),(217,1026915284114505769),(221,9408852893623250985012),(223,1035937872706576469),(227,1017933926738911284),(228,21460573363691889757585447),(231,100617059360808),(232,96218475716648),(233,127005338427432),(234,100616522227752),(235,127005875298344),(236,127004801294376),(241,819750800901324841),(243,5172611206155225509463818109321268),(250,563017027993190445),(254,139102516387892),(256,109960826789897),(258,8560118009300832780328),(259,8560081975006121230376),(262,8560118009300698333224),(276,572025877320769606),(292,1013428127148515473),(293,314474553042879642188718202902),(299,472950223541218124266982146088),(305,596756922851199696179705577512),(308,8560320691626237272116),(317,572019279445549097),(331,132504104607784),(332,132506789388328),(333,128108608659496),(334,128108474212392),(337,132506789404712),(338,128108608430120),(340,132503030603816),(342,106115287646248),(350,628946084029577262529404018834),(352,12282388532),(353,12550823988),(354,12013690932),(355,110510717607976),(357,101717106917416),(361,1148524020670799912),(364,72846340749789057327202344),(367,123709488275657),(368,8449577165794013380660),(370,846777896962129972),(371,846777896961998900),(372,828760198978109492),(373,846774597487591476),(374,846777896022474804),(382,123709488226505),(384,105565532897321),(396,8560320698773867495464),(398,1013428127954034820),(407,8892371100951109099721),(415,139100906020916),(417,106115557072948),(418,106115556941876),(422,1013428127954255924),(425,139100905775156),(430,9408924972110761762992),(450,572025879736918101),(451,140200686117036),(457,8560320664684242632789),(459,139650796011693),(466,8892344059559383851165),(467,118761551454356),(485,10470023233),(488,7969952819276588228755),(506,508963389520404559),(520,596759038729724023150413791284),(527,140203907670235),(534,292768063391244305),(535,1736791),(541,574473397201542205999301558324),(545,2287643987311497232388),(550,224306412503116),(563,27179802700),(568,18611220419660878860834362446597111824),(569,69827377799213),(574,62129655373872),(583,9408924972110761763009),(590,968374534258720808),(592,508942496181780497),(598,508966136420245521),(609,123709488275639),(619,1013428127953821748),(620,7859182271294428389428),(625,549493036313665555),(628,14647120165776485146642),(631,8449478081103512387636),(634,1753300),(635,9408970013605063614672),(647,7121298999746991915048),(653,69827377897575),(655,828752501322965044),(658,38388006922695450907066412),(679,20937876514619975096159613612529664041),(688,27203967239142594794635270),(692,9408924972110761697320),(717,123709353959584),(719,64383048193591433476481060),(721,7969961783588311982121),(733,572024230469156911),(744,65289926931160952537014325),(749,463909248888594464),(770,72845197092194933309243432),(775,1139514068072964164),(776,279804977871408416812916228142),(784,37480722248663321169739820),(814,8449581681490282053765),(818,65289927034751441219412030),(821,8449437548705657290792),(866,4685981958109330333737),(867,463909248217456662),(869,574461306762619314506298589224),(873,1013427027636887685),(875,1031448024424554697),(879,139104059891764),(890,314474552710833739215743172652),(891,213858904293420),(895,224851335888900),(896,574472188349523076264823423111),(909,1085494518957334568),(915,2211037692068238890822261832744966),(917,216060075294796),(919,222105241501740),(920,224854020571180),(924,309519165702405844644403707944),(932,3252551),(934,222657145061452),(935,218259904036963),(936,217709342736460),(940,70126147164364328548991125),(941,140203236360382),(944,12483657775),(945,508963389318815791),(950,959377234770149510),(960,47833118335026),(964,77078282130749906077515828),(999,62126769283089),(1003,391851654649405462),(1030,35737819283485),(1032,117661972291668),(1055,4362526749),(1056,855785096552300596),(1060,463909248217432086),(1062,572024230469492798),(1066,67624126308374),(1069,563012081197359145),(1073,463909248687333417),(1088,8523368657784919367830),(1090,101709120962600),(1092,69827377872958),(1093,70126220946838673564442760),(1094,68727664648261),(1097,972894631259349140),(1100,3320765255823988736044),(1101,106115287662644),(1102,1085494519158644788),(1103,846777895552704564),(1104,959370087072161844),(1113,574473094970082794893887996036),(1114,139104395829436),(1119,140200551833772),(1132,571992890495352870),(1135,33854018585810625662386222),(1137,69823350833184),(1140,2292135137996457148764911801876486),(1143,139100905914420),(1148,9335097462319832735908),(1157,69827377856604),(1163,77078319244940828349309135),(1168,869298093920936096),(1169,76171219038349435975631020),(1175,8523358240),(1176,846777897297674292),(1186,959370085729984564),(1188,8389361747),(1192,828760199582089268),(1199,8560320682276428357652),(1204,1148524020133584948),(1205,563017031214735452),(1210,1126024165952250003),(1215,70126147164364874680680500),(1216,7969952787935406202981),(1224,495452589698629654),(1225,120411020501140),(1226,571992890495377449),(1230,14362534021),(1234,106115288719412),(1237,972895730301067411),(1240,65289669010055925983150215),(1245,132506252394697),(1248,15100411976),(1250,855785096552194183),(1251,572019281995808830),(1262,1013427027905683604),(1263,1139543212245393585),(1264,9408708773487305965734),(1266,846777894210412596),(1270,463918595878494230),(1271,1044962122310688903),(1274,1022420481855488052),(1278,572017630178107414),(1279,508966136420106257),(1290,572019282331623472),(1294,8449568153646620778548),(1295,131951059410985),(1296,132506252411087),(1297,1835135),(1298,72846304040972138493051015),(1304,1085494519158989007),(1309,869299193969295412),(1314,139101174472756),(1331,86321663098932),(1337,572019281995743270),(1338,117108525670452),(1340,125348016988201),(1341,7969930299079227113481),(1347,972894631594532916),(1350,1139516820879081524),(1352,1148557009375125556),(1354,563012082607079492),(1355,69827377897573),(1356,564565040962561218605871243316),(1357,563003834994483255),(1358,4362461201),(1359,8389361723),(1360,508963389318750249),(1361,69827176046639),(1369,7859141735599918260276),(1370,118209782145156),(1371,117107988676660),(1378,59380540940324),(1391,140203907670206),(1396,1139543212245098548),(1397,68727664844845),(1398,69823350923296),(1400,139102919041076),(1401,4362559520),(1402,68726255132717),(1404,22542538678277),(1406,6936804524215376068660),(1407,1139511871331786804),(1410,118761684787223),(1411,69826370822199),(1413,139104395575348),(1417,131956697178180),(1418,27381456972),(1426,1139543212245352635),(1429,118761551192116),(1432,76775645023141755612676297),(1433,906210194089666827543604756526),(1439,8855504620655411175476),(1444,972894630654926900),(1453,7564011834922329342097),(1455,1031386441974095889),(1459,292764215503224854),(1460,563005485335814217),(1466,2555860939762476901350322098241609),(1467,125352849416305),(1473,69823350890528),(1480,454910296508121096),(1484,76171182117838041390915780),(1491,140204712665245),(1495,454917444139032612),(1509,132506251952273),(1510,1753173),(1512,140204511731943),(1530,972894630654156850),(1534,62126769496081),(1535,572025879736934462),(1539,8449581680389965119635),(1545,463918595274448951),(1547,571992890495352854),(1552,508967236401635369),(1564,72846340934460285912645768),(1568,8523358237),(1571,1040455223679312073),(1579,16980402364),(1584,123709689569481),(1586,2089213),(1609,972894624278814761),(1618,463901001746030614),(1627,132506252386505),(1635,563017029335531597),(1636,17046183968),(1641,9408884439712303276198),(1659,8523620417),(1663,2080855),(1678,563012081533165641),(1680,29017651170518961356374044),(1693,1071983720074371111),(1697,1071984270166999175),(1698,132506251927697),(1699,3800484190580187258921),(1701,463901001410486280),(1706,69823350833181),(1716,68726725238869),(1717,4362412049),(1718,311994743623349224523654709292),(1721,572013781216305193),(1732,69826370871355),(1734,14646962515047495122948),(1738,8389492795),(1742,62126769553453),(1753,8892402629996791070865),(1762,67625804152854),(1781,2535578529251835695787277539459116),(1793,563005484463366173),(1795,1819484489450373164),(1797,436891499951816733),(1805,34155475169369098644021280),(1816,1085491219885834400),(1817,13429788191944442880044),(1822,1148524020133707828),(1826,35737148137504),(1828,68727060791341),(1833,35738288988177),(1844,69827377872951),(1847,572024230267854903),(1849,563012082741321796),(1851,807167736395659413863899660294),(1863,563012079385419817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x288a023c0950f39 0x1e9400e87b1008a 0x26ac0238880808b 0x318444582c709e6) (w 0x1ec41528c47080e 0x143d0852f003a 0x2a743c540478f4a 0x271c53981c90492)) (q (w 0x1e7c1ba8d891b3a 0x18fc28d85d10242 0x1e8429780470f56 0x1e9400e87b1000a) (w 0x1ec45118045007e 0x1db201fc7a5003a 0x3341638c39144a 0x27043d340458a62))) (q (q (w 0x602023c66f000a 0x11542cd82a907a2 0xd742988045122e 0x3e4066841f091e) (w 0x14544dd87a6808b 0x15dc00287a1007e 0xec4c04053807e 0x301c163403b8c1a)) (q (w 0x257c63080d7088a 0xec3d483d50dae 0x13d429880530f5a 0x4f400287a10a2a) (w 0x1ea202bc03f0006 0x1eb402b829d0076 0x145427a853100a6 0xc09e80050f42)))) (q (q (q (w 0xfc2bb87a7007e 0xfe00289c08077 0x1ea400d851b0f55 0x19bc00287a1070a) (w 0x1e2a029c01d0f62 0x25c1ba8e530492 0x1e7c00e87b10076 0x1e8c01f80530242)) (q (w 0x143d0852f05be 0xdd46ce862080af 0x28546108d8908ba 0x6c3d5863f0046) (w 0x1e7c14280570f52 0xfc33780530242 0xb7c3d1852f0076 0x1ec400287a10f4e))) (q (q (w 0x29e401d401b803a 0xcbc6b987aa8047 0xec00287a10046 0x1e7a011c01d0f62) (w 0xec1c28121132a 0xaf427980fc807f 0x48a029c52f1662 0x1eac31f8ca5160a)) (q (w 0x1eb401f87a900a6 0x1e8c00d879d0046 0x7416f852f0f62 0x1e9c01d80050f42) (w 0x31841ea80328037 0x14c464987a90dae 0x1e8400d84f50076 0x119a011c7a7000a))))) (q (q (q (q (w 0x1cbc36886cf08ca 0x324c3d483d500f6 0x143d084f50a62 0x11c3d68e8f0f4e) (w 0xec00d87a50086 0x2fd434986971542 0x1eb464987a907aa 0x13d401d8531008e)) (q (w 0x143d087a70036 0x1e7a002c0230f56 0x15f4002401b99ee 0x8e3d2801d0f62) (w 0x1601185770009 0x1a425f84f717a1 0xce00281c68047 0x14c42f88b990875))) (q (q (w 0xee00285a907aa 0x1d6a01fc51f001d 0x1992023cb5b018e 0x18fc1b789fd0202) (w 0x2947058e1a80af 0x15e42b781fd0f2e 0x1ec43cf87ad0f4e 0x140cc87a5003a)) (q (w 0x6643d284eb069a 0x2adc335405d800a 0x17e00282cb093a 0xb040d3829d0d95) (w 0x1e00280070596 0x1ec43d082df1445 0x226c1d84061803a 0x1e7405d89df148a)))) (q (q (q (w 0x1743ce4065800a 0x1e9c09084c300ea 0x1e9403087af0072 0x197201cc7af0332) (w 0x6bc170405d81ee 0x1ca030c005151a 0x2c92034c005034e 0x10ea036c005067e)) (q (w 0xa7436b853118c2 0x2bf2038c00507aa 0x11bc59f80cb13de 0x16a414d80670632) (w 0x1d61b1886280e7 0x1e94275834d1445 0x172203bc589000a 0x1b2414d806701d2))) (q (q (w 0x1e600281a70072 0x8340258ab7007d 0xa6414b8269040a 0x1ca01fc005034e) (w 0xfc0d380390d92 0x9c42a7403f800a 0xfbc363404b8cfe 0x1f5c69d82fa80e7)) (q (w 0x1dc08587b080f7 0x1c603887a080fb 0xa640118c130f55 0x1fe00e87a500e2) (w 0x1ec400e8c130f49 0x76403582068113 0x12b4116897f0f16 0x182c2378639128a)))))) (q (q (q (q (q (w 0xa6c03380790632 0x1eb404487ab0b52 0x1c40d386c900fe 0x19e00280390f62) (w 0x1eac08683ef01c1 0x19c3cf8885007e 0x743d2807d00e2 0xfe00280770f62)) (q (w 0x287c1f38a7b1a95 0x166c086817f1092 0x31840e080bf0f3e 0x1b5c29887ad0f56) (w 0x1e8407383d50076 0x1e9401c86c90b5a 0xc201dc7b1003a 0x1eac0e083ef00ea))) (q (q (w 0xb620d87a5005a 0x743d2810d00e5 0x7404687a480cf 0xd14023406b8f62) (w 0x140dd817f14ea 0x22342c38084808f 0x1f5c2118dc506fa 0x2a7c0254071821a)) (q (w 0x381a025c6130aca 0x1ce17d82f70372 0x1cc1bb837d0e61 0x12c039c44d0e9a) (w 0x43442d807107d2 0x9f430a8b328097 0x1cac0398779041e 0x1604025849f092e)))) (q (q (q (w 0x11c3cb804b821a 0x19c3d5806b0f3e 0xb43d68b5f0f16 0x1e9401f807d0076) (w 0x1dc01c87b1003a 0xb1407782e8805b 0x1415684d88077 0x11e002805c807f)) (q (w 0x6ea01dc0050075 0x17c3ce405d800a 0x2adc0ea800680bf 0x1e74165866b0f42) (w 0x75455b4007800a 0xb2c33580c30616 0x19e00280390f3a 0x252424187270d9d))) (q (q (w 0xdc4c88dc50d2a 0x1eac55b83ef13da 0xa4165866b0202 0x1c01c879d00ce) (w 0x1e002805f0f4a 0x226c3d8801b0f4d 0x6e00287a5003a 0x28740618ab51081)) (q (w 0xe43ce82c10036 0x1e7200dc0050f4a 0x6c2958047063a 0x1e7200dc02d0f4a) (w 0x26c42774037805a 0x28740078059138a 0x6a023c1391136 0x3184023405982be))))) (q (q (q (q (w 0x1b5c29887ad1692 0x1e8407380c307aa 0xb0400380390b5a 0x2bb444c4047800a) (w 0x176c2c2857f0452 0x6dc018405f87de 0x391402f87b1061a 0x1406182c100a2)) (q (w 0x1e7c71e8cfe8063 0x1401487ab0062 0x23a405182008063 0x29d428883bb084e) (w 0x17e00283ef0836 0x35ac368856508e1 0x143cb879f0272 0x226c4f08cfe80cf))) (q (q (w 0x6dc0e1805f00ce 0x1a5427284e70bb2 0x26446e2848309ba 0xfbc018810113da) (w 0x1642c680470f56 0x16b401b80290582 0xb4003803909f2 0x2a1a003c0050036)) (q (w 0x1c079401b800a 0xc6003842e805b 0xd1444f89e5001d 0x1bc3ac4037800a) (w 0xbb44fa820d006e 0x1c1a28297055a 0xde0028299034e 0xb9201cc0070f45)))) (q (q (q (w 0x141744047800a 0x17e00282e680b3 0xd0a033c0051349 0x14175406b800a) (w 0x1d600282ec80e3 0x3da03bc00514e9 0x141604079800a 0x1fe00282c280fb)) (q (w 0x2212042c00506a5 0x144984089800a 0x2360028e3c8117 0x23ba048c00512a1) (w 0x143c44095800a 0x27e0028a3a812f 0x2aca050c0051531 0x1457440a3800a))) (q (q (w 0x29e0028af0814b 0x2bfa054c0051135 0x1454840ab800a 0x2be0028b0a815b) (w 0x2caa058c00509ad 0x1445040b3800a 0x2e60028968816f 0xa205dc005156d)) (q (w 0x142084029800a 0x316002889c817b 0xd12017c005005d 0x1453340c7800a) (w 0x34600287388197 0x69a06ac0050631 0x1415640d7800a 0x36e00286de81b3))))))) (q (q (q (q (q (q (w 0x692020c0050081 0x1402840dd800a 0x37e00282ca80a3 0x143a070c005033d) (w 0x140f340e3800a 0x39e00282d881cb 0x4e2074c0050289 0x1413140ef800a)) (q (w 0x16002809c81e3 0x1a63d780690f59 0x36ca04ec0a50f5d 0x10b46aa878b04d6) (w 0x1e7c1b780d30c7a 0x2743d387970242 0x1a43d7802d0c46 0x31943d840698f5a))) (q (q (w 0x1a6034809d8f5e 0x7d41c9855f1bd5 0x16b4444864b0c92 0x1c01087b10d5a) (w 0x843d880d706de 0xe403480070532 0x1e7c01b8034814b 0x1c01087b1014a)) (q (w 0x168c3d8403780d2 0x1412052c0070042 0x2c542b086ff15f2 0x1a6415d8cc70b06) (w 0x218c17a847f07e6 0x1e841c086ad0382 0x843d880a50a5e 0x1e9c01c8069000e)))) (q (q (q (w 0xe45e68037005a 0xcc3b040378f5a 0xb601687a680d3 0x31405e86570439) (w 0x188c03687ab000e 0x1a444c406d8f5e 0x35a46ca84550abe 0x182c31284831216)) (q (w 0x222431e80bd03ea 0x3142d4800706de 0x3c2034ca310d5a 0x78a044c0070112) (w 0x2962f38d431242 0x195c10e80331c61 0xce0be80c7014a 0x22401980870da1))) (q (q (w 0xcbc51880690f3e 0xc3d887a50d5a 0x16a406285ef0046 0xe4003806d0f56) (w 0x110a011c02d006e 0x8c3d64033811e 0x31c02f40238f3a 0x14bc02b87aa806f)) (q (w 0xb400580230f3e 0x19e4719850080bf 0x1bdc24f83bd0ee2 0x1acc1f581c51132) (w 0x21344e38a730d22 0x18fc583836f1b3a 0x2c2d687a10f3e 0x8c3d7805f005a))))) (q (q (q (q (w 0x1c202fc7ab0072 0x74c46c80950562 0x10431e85e7036e 0xeec1f0879f0022) (w 0xa6c06a875911f2 0x1c02f85a900a6 0x35c37180230cde 0xe401687af0016)) (q (w 0x1eac31f8e690023 0x35c00880990046 0x10602987a08023 0x14e008827b0045) (w 0x215417d84e31b19 0x1e7a02fc74f011e 0x14c01687af0016 0xe045ff87aa8017))) (q (q (w 0x104029c00b0046 0x8c337802d0dc6 0x18c1e18e76805b 0x1d443a4805f0002) (w 0x34741c0858b0b06 0x14c2e7802d0072 0x2c00885150b5a 0x1c40840018046)) (q (w 0x1ec2000c001179a 0x4005c0070042 0x66c16983b88003 0x1e72008c0c702fa) (w 0x8466440018002 0x8e0008051000e 0x132016c051125d 0x1e7c3d687a700ca)))) (q (q (q (w 0xe4011800105de 0x4841d280348083 0x1043cf87ad00ce 0x1e0008023000e) (w 0x1e7c3d380610099 0xd600080390046 0x1e7c3d5851b0241 0xa43d28007006a)) (q (w 0xc400580230002 0x1e406e80588003 0x2e06c8604800f 0x8e00780dd00e9) (w 0x2a014c0b70176 0x8a005c06f03a2 0x2dc01140318196 0xd603b80368047))) (q (q (w 0x38403f800b0439 0xfc06380350046 0x6ca005c0d900ee 0xe9c01a40238122) (w 0x1ea201bc0d900ee 0x10654b80398002 0x1e9451180b10795 0x1c6c17e81be809b)) (q (w 0x2bc62b860b08aa 0x21406d80a7116a 0x17e41f879680a7 0xe43d787ad00a6) (w 0x13602687a31446 0x394c3c58d4500bd 0x1343d68a2306de 0xb43ce404d8f4a)))))) (q (q (q (q (q (w 0x2d444c404d809a 0x2a8c241858301d6 0x2bb41ba88e31112 0x14e01c86ad15d6) (w 0xae4292406180a2 0x55c12582f7016a 0xdbc3568aeb00a6 0x1e72029c04d0072)) (q (w 0x136026805300c2 0x9e26680cd004d 0x13a45c88015175d 0xbdc06085d3011e) (w 0x1d4415c8a9b05ea 0x169405a84730dea 0x160c2c588890d5a 0xe5c07140158702))) (q (q (w 0x543d5405380d6 0x9c49187a10546 0x48436488890c7a 0xbbc14b80530702) (w 0x9e00086e31446 0x14bc01585a30f55 0x644019402b9446 0x1d4410781b91546)) (q (w 0xce1c0803911be 0x15943d180b10f2d 0x288c30b890b0abe 0xac00a87a080a7) (w 0x162c2c1863d0066 0x14c35683811112 0x1e7c09087ad004e 0xe402687a51446)))) (q (q (q (w 0x14ac05d850c802b 0x15470187a309d6 0x30c1828797013e 0x2a403e89c1074a) (w 0x1e7c09080150f3a 0x1e9401c8a230f5a 0x1eba00ac589009a 0x14542c680198032)) (q (w 0x1c411881b2804f 0x403b814d000a 0x40118058800b 0x288c16f87a48047) (w 0x1e2c00b87aa8057 0x14bc5fe801780ae 0x5451187a50f3a 0x1eaa019c3990602))) (q (q (w 0x14bc4598057054a 0x1e943ce80090812 0x545118031058e 0x43d780ab010a) (w 0xc636280148013 0x238c63081630b31 0x1eac3d2852f188e 0x24142879d0062)) (q (w 0xac00a8a230066 0x128400b40098f2e 0x288c3d2879d0a5e 0x20343ce4017802a) (w 0xdd400a8017050a 0x1842004c00902ce 0x55c60b86970572 0x39bc32285831706))))) (q (q (q (q (w 0x1e8c1e0860f0b76 0x1e5c3d080b1010a 0x288c3d287a90f3a 0x241ba87af002a) (w 0x545bb8c410002 0x26009802d0002 0x24009c0410029 0x6c29880a08013)) (q (w 0x22002c0050d4e 0x12004c0130086 0x1600080c702fa 0x1e92009c0e90051) (w 0x1ec200ac009007a 0x2404e40178012 0x288454a87ac8037 0x264c28984550776))) (q (q (w 0x15dc3d3853113ba 0x9403b801b0b4a 0x2400a80390006 0x17c00a8c130f42) (w 0x25c4ba402b8f3a 0x28c016c0bb001e 0x1ec418281cf03aa 0x1f406f80070186)) (q (w 0xc01240318012 0xe6400d80150062 0x401585cf0b56 0xe4408b40038012) (w 0x22a015c0df00fa 0x12445f80e104ae 0xb40ea8309060a 0x37c03e80070146)))) (q (q (q (w 0x1c04007402b8056 0x264c44986d3058e 0x1e5c1528077019e 0x15dc3d385310f56) (w 0x1e2a016c0210006 0x2c4c1dd80930f9e 0x1e9c29880450f5a 0xc3d582a5009e)) (q (w 0x840cc87af005a 0xb600b80150002 0x58c3c58bcb0f59 0x34845b38a9d12d6) (w 0x16045758b691132 0x215434b82b90b0e 0x13e4086836d0f02 0x843d481990f5e))) (q (q (w 0x15dc3d380338002 0xb400b80150f42 0xb63ce883f0f3a 0x16ac41a80310041) (w 0x6c0b580010012 0xe6400180df00fa 0x12412b4003805a 0x1f401d8047001e)) (q (w 0x7c562401b81be 0x7e3068e7307ea 0xe1a016c0030f3d 0xa4071806f01ce) (w 0x3643d080cd01ca 0x14d401b4029852e 0xa4016400b8016 0x243d68025002e)))))))) (q (q (q (q (q (w 0x1a9c0c3859e8053 0x36401a803f00ee 0xd608480168063 0x208a01bc58716e9) (w 0x36400b80110016 0x160404180368017 0x1ea43cb878b0f56 0x1742b480010012)) (q (w 0x36400e87a50f4e 0x1ebc00587ad002e 0x1e940cc8029005a 0xd40128017003a) (w 0x3924068400b8012 0x1ebc01888208053 0x36400b8ba70022 0x9c00640118002))) (q (q (w 0x1d8c2b28028801b 0x7e2c085a5003e 0x32402d8cd30135 0xb1c00781d90816) (w 0x1eac152802f0166 0x3e3d08531003e 0x3a00fc6af12d5 0xe400e87970232)) (q (w 0x1e7406c805d002a 0xb400880ed001a 0x2c01a80250006 0x360048017003a) (w 0x15446ca85871131 0x20c57a82770052 0x1e5c02e878b13fe 0x5401c860d0f4e)))) (q (q (q (w 0xb4008801901b2 0x5c001801d001a 0x240058035004a 0x2e2a8801e8007) (w 0xc2445f80e10035 0x1f400381d7060a 0x2e4009400781be 0x37c00385ab0056)) (q (w 0x400b80250006 0x13e401040038012 0x92001c0170006 0x32dc3d640078012) (w 0x1e00380ed0f42 0x2e44ce80bb0045 0x20fc019400d811a 0x5c00a879d0b1a))) (q (q (w 0x35b2007c0ed000e 0x14472283ef0b0e 0x2400180150f52 0x2b7c3d58af30002) (w 0x5c05687af0186 0x3e003800f00a2 0x1bbc34e836300f5 0x1eac086865317a2)) (q (w 0x1e7400a80031a8e 0x4600080170f52 0x1e7c00e80670019 0x1e8c00b801100fa) (w 0x1eb40018007001e 0xc05f879c800f 0x3c17780ee801f 0x3e0018399000e))))) (q (q (q (w 0xc002c0050f3d 0x1cc0c580808023 0x1e2c23e867f094e 0x5fc086800b143e) (w 0x443cb879f0b36 0x1ebc306866f0f42 0x1e9407680250332 0x1ea40038017003a)) (q (w 0x240008003001e 0x3c00287968017 0x2c6a3804b0006 0x3b401281990f5e) (w 0x1c00b801d0f4a 0x400480030f52 0x1e7c054800c8003 0x3c3ce807d002e))) (q (w 0x5c00e80010006 0x627c8009004a 0x8021002d 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  intro h12 h15 h28 h30 h44 h47 h52 h58 h59 h60 h64 h76 h110 h122 h123 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4071,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1030,Z1796,Z2692⟩,⟨Z261,Z1197,(R u37 Z1970 37),Z2891⟩,⟨Z512,Z1375,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3328⟩,⟨(R (R Z824 u76 76) u79 79),(R u15 Z1572 15),(R u47 (R u15 Z2395 15) 47),Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4133,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1077 21),Z1831,(R Z2778 u53 53)⟩,⟨(R Z377 u136 136),Z1223,Z2024,(R u121 Z2941 121)⟩,⟨(R u15 Z622 15),(R u21 Z1462 21),(R (R Z2217 u111 111) u123 123),Z3500⟩,⟨Z921,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2487 u110 110) u128 128),(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1131 21),Z1868,Z2812⟩,⟨(R u1 Z421 1),(R u121 Z1265 121),Z2046,(R u121 Z3143 121)⟩,⟨Z709,Z1536,(R u47 (R u37 Z2290 37) 47),Z3635⟩,⟨Z945,Z1726,Z2583,Z3954⟩⟩,⟨⟨Z151,(R u85 Z1168 85),(R u37 Z1911 37),Z2850⟩,⟨Z477,Z1326,(R u57 Z2070 57),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨(R (R u15 Z745 15) u143 143),Z1552,Z2347,Z3742⟩,⟨Z982,(R Z1760 u97 97),Z2630,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4078,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1039,Z1800,(R Z2699 u124 124)⟩,⟨Z285,Z1202,(R u101 Z1988 101),(R Z2909 u128 128)⟩,⟨(R u15 Z529 15),(R Z1391 u123 123),Z2152,Z3380⟩,⟨Z894,Z1584,(R u47 (R u15 Z2401 15) 47),Z3872⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4141,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1103 85),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2793⟩,⟨Z400,Z1227,Z2028,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z654,(R u85 Z1481 85),(R (R Z2222 u111 111) u123 123),Z3517⟩,⟨Z925,Z1640,(R u121 Z2516 121),(R (R Z3932 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1141 21),(R u37 Z1875 37),Z2823⟩,⟨(R u65 Z440 65),(R u121 Z1277 121),Z2051,Z3158⟩,⟨(R Z721 u110 110),Z1540,Z2330,Z3645⟩,⟨(R Z957 u17 17),Z1732,(R Z2591 u122 122),Z4018⟩⟩,⟨⟨(R Z163 u12 12),Z1180,(R u101 Z1932 101),(R Z2855 u117 117)⟩,⟨(R Z481 u12 12),(R Z1338 u122 122),(R Z2086 u33 33),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨(R u15 Z781 15),Z1557,Z2353,Z3765⟩,⟨Z989,Z1770,(R Z2644 u123 123),Z4053⟩⟩⟩,⟨⟨⟨⟨Z35,Z4114,Z35,Z35⟩,(R u21 Z1046 21),Z1810,Z2766⟩,⟨Z292,Z1215,(R Z2009 u111 111),(R u57 Z2924 57)⟩,⟨Z554,Z1422,(R (R Z2168 u110 110) u122 122),Z3420⟩,⟨Z899,Z1597,(R u47 Z2439 47),Z3906⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4150,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1108 85),Z1849,Z2797⟩,⟨Z404,Z1235,Z2032,(R u57 Z3112 57)⟩,⟨(R (R Z668 u69 69) u79 79),(R u85 Z1490 85),Z2260,Z3525⟩,⟨(R Z930 u81 81),(R Z1654 u128 128),Z2548,(R (R Z3939 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1145 21),(R u101 Z1891 101),(R Z2832 u53 53)⟩,⟨(R u65 Z449 65),Z1296,Z2056,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u15 Z727 15),Z1544,Z2339,Z3665⟩,⟨Z968,Z1749,Z2610,Z4024⟩⟩,⟨⟨Z179,Z1189,(R u101 Z1938 101),Z2862⟩,⟨Z502,Z1352,(R u121 Z2102 121),(R (R Z3263 u111 111) u123 123)⟩,⟨Z791,(R u15 Z1561 15),(R u47 (R u15 Z2386 15) 47),Z3810⟩,⟨Z1001,Z1774,Z2676,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4123,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1062 85),(R Z1815 u97 97),Z2771⟩,⟨Z336,Z1219,Z2019,(R u57 Z2928 57)⟩,⟨(R (R Z561 u76 76) u79 79),(R (R Z1445 u76 76) u124 124),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3491⟩,⟨(R Z904 u17 17),Z1606,(R (R Z2483 u110 110) u111 111),(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4164,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1112 85),Z1864,(R Z2803 u117 117)⟩,⟨(R u1 Z411 1),(R u57 Z1248 57),Z2042,(R Z3129 u53 53)⟩,⟨(R (R Z692 u30 30) u142 142),Z1529,Z2276,Z3551⟩,⟨Z941,(R Z1658 u128 128),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3950⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1158 85),(R u37 Z1906 37),Z2840⟩,⟨Z465,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2062,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨(R u47 (R u15 Z734 15) 47),Z1548,Z2343,Z3689⟩,⟨Z972,Z1754,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4035⟩⟩,⟨⟨(R Z189 u76 76),Z1193,(R u37 Z1959 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R Z506 u76 76),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2117,Z3321⟩,⟨Z817,Z1566,(R u47 Z2390 47),Z3820⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1785,Z2683,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4072,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1036,Z1797,(R Z2694 u124 124)⟩,⟨Z262,Z1199,(R u47 (R u37 Z1972 37) 47),(R Z2906 u128 128)⟩,⟨(R u15 Z524 15),Z1384,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3351⟩,⟨(R (R Z825 u76 76) u79 79),(R u15 Z1573 15),(R u47 (R u15 Z2398 15) 47),Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4137,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1080 21),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2790⟩,⟨Z384,Z1224,Z2025,(R u121 Z2942 121)⟩,⟨(R Z643 u5 5),(R u21 Z1464 21),(R (R Z2219 u111 111) u123 123),Z3501⟩,⟨Z922,Z1633,Z2488,(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1132 21),Z1869,Z2813⟩,⟨(R Z429 u137 137),(R u121 Z1268 121),Z2048,(R u121 Z3144 121)⟩,⟨Z718,Z1537,(R u101 Z2320 101),Z3639⟩,⟨Z946,Z1727,Z2586,Z3957⟩⟩,⟨⟨Z157,(R u85 Z1169 85),(R u37 Z1912 37),Z2851⟩,⟨Z478,Z1328,(R u57 Z2074 57),Z3211⟩,⟨Z777,Z1553,Z2348,Z3746⟩,⟨(R Z983 u81 81),(R Z1761 u97 97),Z2639,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4105,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1040,Z1801,Z2753⟩,⟨Z287,Z1205,(R u101 Z1996 101),(R Z2910 u128 128)⟩,⟨(R u15 Z530 15),(R Z1392 u123 123),(R (R Z2164 u110 110) u122 122),Z3412⟩,⟨Z896,Z1586,(R u47 (R u15 Z2402 15) 47),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4144,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1104 85),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2794⟩,⟨Z401,Z1228,Z2029,Z3105⟩,⟨Z663,(R u85 Z1482 85),Z2250,Z3519⟩,⟨Z927,Z1644,(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z3933 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1142 21),(R u37 Z1879 37),Z2824⟩,⟨(R u65 Z441 65),(R u121 Z1280 121),Z2052,Z3166⟩,⟨(R Z722 u110 110),Z1541,Z2332,Z3651⟩,⟨(R Z959 u17 17),(R Z1734 u33 33),(R Z2592 u122 122),Z4019⟩⟩,⟨⟨Z173,Z1182,(R u101 Z1934 101),(R Z2856 u117 117)⟩,⟨Z491,(R Z1339 u122 122),(R u121 Z2093 121),(R (R Z3259 u123 123) u128 128)⟩,⟨(R u15 Z785 15),Z1558,Z2354,Z3769⟩,⟨Z990,Z1771,(R Z2645 u123 123),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4115,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1050 21),Z1811,Z2767⟩,⟨Z293,Z1216,Z2011,(R u57 Z2925 57)⟩,⟨Z558,Z1425,(R (R Z2169 u110 110) u122 122),Z3449⟩,⟨Z900,(R Z1600 u79 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3909⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4152,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1109 85),Z1853,Z2798⟩,⟨Z405,(R u57 Z1239 57),Z2033,(R u57 Z3117 57)⟩,⟨(R (R Z670 u69 69) u79 79),(R u85 Z1493 85),(R (R Z2273 u76 76) u124 124),Z3545⟩,⟨(R Z932 u81 81),(R Z1655 u128 128),Z2560,Z3943⟩⟩,⟨⟨(R u65 Z127 65),(R Z1154 u151 151),(R u101 Z1895 101),Z2837⟩,⟨(R u65 Z450 65),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2057,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u47 (R u15 Z728 15) 47),Z1545,Z2340,Z3666⟩,⟨Z969,Z1750,Z2613,Z4032⟩⟩,⟨⟨Z180,Z1190,(R u101 Z1941 101),Z2863⟩,⟨Z503,Z1358,(R u121 Z2106 121),Z3317⟩,⟨Z793,Z1562,(R u47 Z2387 47),Z3813⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1775,Z2677,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4124,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1066 85),Z1818,Z2773⟩,⟨(R (R Z350 u69 69) u79 79),Z1220,Z2020,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z563 u76 76) u79 79),(R (R Z1446 u76 76) u124 124),Z2198,Z3493⟩,⟨(R Z906 u17 17),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2484 u110 110) u111 111) u128 128),(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4167,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1128,Z1865,(R Z2804 u117 117)⟩,⟨(R u1 Z414 1),(R u57 Z1251 57),Z2043,(R u121 Z3132 121)⟩,⟨(R (R Z695 u30 30) u142 142),Z1530,(R u47 (R u37 Z2278 37) 47),Z3560⟩,⟨Z942,Z1712,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3951⟩⟩,⟨⟨Z139,(R u85 Z1159 85),(R u37 Z1907 37),Z2841⟩,⟨Z466,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2063,(R (R Z3206 u122 122) u128 128)⟩,⟨(R u47 (R u15 Z737 15) 47),Z1549,Z2344,Z3690⟩,⟨Z979,Z1755,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4040⟩⟩,⟨⟨(R Z191 u76 76),Z1194,(R u47 (R u37 Z1960 37) 47),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R Z507 u76 76),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2122,Z3322⟩,⟨Z818,(R u15 Z1569 15),(R u47 (R u15 Z2391 15) 47),Z3823⟩,⟨Z1020,(R Z1787 u33 33),Z2685,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4075,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1037,Z1798,(R Z2697 u124 124)⟩,⟨(R Z272 u5 5),Z1200,(R u101 Z1985 101),(R Z2907 u128 128)⟩,⟨(R u15 Z525 15),(R Z1389 u123 123),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3353⟩,⟨(R (R Z826 u76 76) u79 79),Z1580,(R u47 Z2399 47),Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4139,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1083 21),(R (R Z1841 u52 52) u164 164),Z2791⟩,⟨Z395,Z1225,Z2026,(R u121 Z2943 121)⟩,⟨Z650,(R (R Z1470 u30 30) u157 157),(R Z2220 u123 123),Z3505⟩,⟨Z923,Z1634,(R u57 Z2490 57),(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1133 21),Z1870,Z2814⟩,⟨(R u65 Z434 65),(R u121 Z1271 121),Z2049,(R u121 Z3150 121)⟩,⟨(R Z719 u110 110),Z1538,(R u101 Z2322 101),Z3641⟩,⟨Z954,Z1728,(R Z2588 u122 122),Z3959⟩⟩,⟨⟨Z160,(R u85 Z1170 85),(R u37 Z1913 37),Z2852⟩,⟨Z479,(R Z1336 u122 122),(R u57 Z2076 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z779 15),Z1554,Z2349,Z3749⟩,⟨(R Z985 u81 81),(R Z1763 u97 97),(R Z2641 u123 123),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4110,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1041,Z1808,Z2764⟩,⟨Z288,Z1206,(R u101 Z1997 101),(R Z2911 u128 128)⟩,⟨(R u15 Z531 15),(R Z1393 u123 123),(R (R Z2166 u110 110) u122 122),Z3415⟩,⟨Z897,Z1588,Z2435,Z3896⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4146,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1106 85),Z1845,Z2795⟩,⟨Z402,Z1230,Z2030,(R u57 Z3106 57)⟩,⟨(R (R Z665 u69 69) u79 79),(R u85 Z1487 85),Z2251,Z3521⟩,⟨Z928,Z1646,Z2541,(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1143 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2829 u53 53)⟩,⟨(R u65 Z443 65),(R Z1282 u81 81),Z2054,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z723 u110 110),Z1542,Z2335,Z3661⟩,⟨(R Z962 u17 17),(R Z1735 u33 33),(R Z2593 u122 122),Z4022⟩⟩,⟨⟨Z174,Z1187,(R u101 Z1935 101),(R Z2858 u117 117)⟩,⟨Z492,(R Z1340 u122 122),(R u121 Z2096 121),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨(R u15 Z786 15),(R u15 Z1559 15),(R u47 Z2383 47),Z3773⟩,⟨Z992,Z1772,(R Z2646 u123 123),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4120,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1813 u97 97),Z2768⟩,⟨(R Z296 u69 69),Z1217,Z2016,(R u57 Z2926 57)⟩,⟨(R (R Z559 u76 76) u79 79),Z1431,Z2170,Z3475⟩,⟨Z901,(R Z1603 u79 79),Z2479,Z3911⟩⟩,⟨⟨⟨Z87,Z4153,Z87,Z87⟩,(R u85 Z1110 85),Z1855,Z2799⟩,⟨Z406,(R u57 Z1242 57),Z2034,(R u57 Z3118 57)⟩,⟨Z671,Z1496,(R (R Z2274 u76 76) u124 124),Z3546⟩,⟨(R Z934 u81 81),(R Z1656 u128 128),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3945⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1156 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2838⟩,⟨Z455,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2058,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u15 Z730 15),Z1546,Z2341,Z3668⟩,⟨Z970,Z1752,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4033⟩⟩,⟨⟨Z183,Z1191,(R Z1957 u110 110),Z2869⟩,⟨Z504,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2109 121),Z3318⟩,⟨Z797,(R u15 Z1563 15),(R u47 Z2388 47),Z3816⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1782,Z2679,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4131,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1822,(R Z2776 u53 53)⟩,⟨(R (R Z352 u69 69) u79 79),Z1221,Z2022,(R u121 Z2939 121)⟩,⟨(R u15 Z619 15),Z1447,Z2205,Z3495⟩,⟨(R Z908 u17 17),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z92 1),Z1129,Z1866,Z2806⟩,⟨(R u1 Z415 1),(R u57 Z1254 57),Z2044,(R u121 Z3137 121)⟩,⟨Z698,Z1532,(R u37 Z2284 37),Z3613⟩,⟨Z943,Z1723,Z2579,Z3952⟩⟩,⟨⟨Z141,(R u85 Z1166 85),(R u37 Z1908 37),Z2842⟩,⟨Z469,Z1317,Z2064,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨(R u47 (R u15 Z743 15) 47),Z1550,Z2345,Z3694⟩,⟨Z980,Z1757,Z2626,Z4042⟩⟩,⟨⟨(R Z192 u76 76),Z1195,(R u37 Z1961 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R Z508 u76 76),Z1372,Z2124,Z3325⟩,⟨Z819,(R u15 Z1570 15),(R u47 (R u15 Z2392 15) 47),Z3824⟩,⟨Z1026,(R Z1788 u33 33),Z2686,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4077,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1038,Z1799,(R Z2698 u124 124)⟩,⟨Z284,Z1201,(R u101 Z1987 101),Z2908⟩,⟨Z528,(R Z1390 u123 123),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3359⟩,⟨Z883,Z1583,(R u47 (R u15 Z2400 15) 47),Z3871⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4140,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1102 u30 30) u150 150),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2792⟩,⟨Z396,Z1226,Z2027,(R u121 Z2944 121)⟩,⟨Z651,(R u85 Z1475 85),(R (R Z2221 u111 111) u123 123),Z3506⟩,⟨Z924,Z1635,(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1140 21),(R u37 Z1873 37),Z2815⟩,⟨(R u65 Z437 65),(R u121 Z1274 121),Z2050,(R Z3155 u117 117)⟩,⟨(R Z720 u110 110),Z1539,(R (R Z2325 u110 110) u111 111),Z3644⟩,⟨Z956,Z1729,(R Z2589 u122 122),Z3960⟩⟩,⟨⟨(R Z162 u12 12),(R u85 Z1171 85),(R Z1931 u166 166),(R Z2853 u117 117)⟩,⟨(R Z480 u12 12),(R Z1337 u122 122),(R u57 Z2080 57),Z3252⟩,⟨(R u15 Z780 15),(R u15 Z1556 15),Z2351,Z3756⟩,⟨(R Z988 u81 81),Z1765,(R Z2642 u123 123),Z4050⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4112,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1044 21),Z1809,Z2765⟩,⟨Z291,Z1213,(R u101 Z2000 101),(R u57 Z2923 57)⟩,⟨Z532,Z1421,(R Z2167 u122 122),Z3417⟩,⟨Z898,Z1592,(R u47 Z2437 47),Z3900⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4147,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1107 85),Z1846,Z2796⟩,⟨Z403,Z1231,Z2031,(R u57 Z3111 57)⟩,⟨(R (R Z666 u69 69) u79 79),(R u85 Z1488 85),Z2254,Z3524⟩,⟨Z929,Z1653,Z2547,(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1144 21),(R u101 Z1889 101),(R Z2830 u53 53)⟩,⟨(R u65 Z447 65),Z1288,Z2055,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u15 Z725 15),Z1543,Z2336,Z3663⟩,⟨Z967,(R Z1737 u33 33),Z2594,Z4023⟩⟩,⟨⟨Z177,Z1188,(R u101 Z1937 101),Z2859⟩,⟨Z495,Z1341,(R u121 Z2100 121),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨(R u15 Z787 15),Z1560,(R u47 Z2385 47),Z3774⟩,⟨Z995,Z1773,Z2674,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4122,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1060 85),(R Z1814 u97 97),Z2770⟩,⟨Z333,Z1218,Z2017,(R u57 Z2927 57)⟩,⟨(R (R Z560 u76 76) u79 79),(R (R Z1444 u76 76) u124 124),(R u47 Z2188 47),Z3488⟩,⟨Z903,(R Z1605 u79 79),(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,Z4163,Z88,Z88⟩,(R u85 Z1111 85),Z1859,(R Z2802 u117 117)⟩,⟨(R u1 Z408 1),(R u57 Z1245 57),Z2035,(R u57 Z3124 57)⟩,⟨Z684,Z1527,(R (R Z2275 u76 76) u124 124),Z3547⟩,⟨Z936,(R Z1657 u128 128),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3949⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1157 85),Z1905,Z2839⟩,⟨Z459,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2060,Z3193⟩,⟨(R u47 (R u15 Z731 15) 47),Z1547,Z2342,Z3670⟩,⟨Z971,Z1753,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4034⟩⟩,⟨⟨Z186,Z1192,Z1958,Z2875⟩,⟨Z505,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2112 u97 97),Z3319⟩,⟨(R Z803 u12 12),(R u15 Z1565 15),(R u47 (R u15 Z2389 15) 47),Z3817⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1784,Z2680,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4132,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,Z1825,(R Z2777 u53 53)⟩,⟨Z370,Z1222,Z2023,(R u121 Z2940 121)⟩,⟨(R u15 Z621 15),(R u21 Z1461 21),Z2211,Z3496⟩,⟨Z920,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2486 u111 111) u128 128),(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z101 1),(R u21 Z1130 21),Z1867,Z2811⟩,⟨(R u1 Z420 1),(R Z1256 u17 17),Z2045,(R u121 Z3138 121)⟩,⟨Z700,Z1533,(R u47 (R u37 Z2287 37) 47),Z3632⟩,⟨Z944,Z1724,Z2580,Z3953⟩⟩,⟨⟨Z148,(R u85 Z1167 85),(R u37 Z1910 37),Z2849⟩,⟨Z476,Z1325,(R u57 Z2067 57),(R (R Z3209 u110 110) u122 122)⟩,⟨(R u47 (R u15 Z744 15) 47),Z1551,Z2346,Z3701⟩,⟨Z981,Z1758,Z2627,Z4043⟩⟩,⟨⟨(R Z193 u76 76),Z1196,(R u47 (R u37 Z1969 37) 47),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z511 u76 76),Z1373,Z2135,Z3327⟩,⟨Z823,Z1571,(R u47 Z2394 47),Z3825⟩,⟨Z1029,(R Z1791 u33 33),Z2689,Z4070⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
