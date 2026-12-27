import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (lf 57349) (lf 35737416572945) (lf 6376087635) (lf 3326271)) (node (lf 2951623176328392572936) (lf 12819325083) (lf 1859683) (lf 126456051843126)) (node (lf 33537051025429) (lf 117111747289221) (lf 16040911055) (lf 33537051025429)) (node (lf 1384489) (lf 1712209) (lf 17249018049) (lf 1384489))) (node (node (lf 10000343173) (lf 3959857203) (lf 6510321749) (lf 3293535)) (node (lf 945853788618653843) (lf 4094009373) (lf 8707908163813707907236) (lf 136353804124246)) (node (lf 1297071879269613584) (lf 126457663250566) (lf 679987) (lf 1297071879269613584)) (node (lf 1044931881915957384) (lf 6107603027) (lf 3260685) (lf 1044931881915957384))) (node (node (lf 11208302727) (lf 32988906012692) (lf 1008927827197329612) (lf 3187075)) (node (lf 117110136283283) (lf 1432179870104240174) (lf 9076843046387410583718) (lf 117110136283283)) (node (lf 99517145063557) (lf 14631420108) (lf 16712114389) (lf 99517145063557)) (node (lf 11879686309) (lf 9003002018649834406084) (lf 3244321) (lf 11879686309))) (node (node (lf 756683911430455428) (lf 30239925518358) (lf 1008928926708973774) (lf 123155772080156)) (node (lf 1212552) (lf 35738289045536) (lf 128108608659625) (lf 1212552)) (node (lf 56628540203047) (lf 14832738445) (lf 1121531563521933528) (lf 56628540203047)) (node (lf 4228243471) (lf 1108007568621101254) (lf 3244331) (lf 4228243471)))) (node (node (node (lf 1106053) (lf 11879702697) (lf 14832853147) (lf 3342661)) (node (lf 936845489248256136) (lf 4362575931) (lf 1876069) (lf 123158187999296)) (node (lf 846763051944411276) (lf 125358017388676) (lf 16040960177) (lf 846763051944411276)) (node (lf 26940786647049) (lf 53331750395921) (lf 3187075) (lf 26940786647049))) (node (node (lf 13221601413) (lf 11289668611578937106450) (lf 6510321693) (lf 3228003)) (node (lf 46732801122323) (lf 103916399665309) (lf 1892455) (lf 136354475212896)) (node (lf 29140078370853) (lf 57179973926980) (lf 2007251) (lf 29140078370853)) (node (lf 483375) (lf 14430150867) (lf 3277077) (lf 483375))) (node (node (lf 13356032135) (lf 846776247694688404) (lf 1826911) (lf 105562780467216)) (node (lf 12147925125) (lf 12953575611) (lf 66527500755045) (lf 12147925125)) (node (lf 125905692565637) (lf 7315529805) (lf 16443416757) (lf 125905692565637)) (node (lf 11611185293) (lf 9003002017000365523092) (lf 3195173) (lf 11611185293))) (node (node (lf 95118293082253) (lf 1107989974220161190) (lf 53332689952801) (lf 1277980)) (node (lf 1769608) (lf 140750441922736) (lf 16712016101) (lf 1769608)) (node (lf 10847144912193109417990) (lf 6376005711) (lf 1007675) (lf 10847144912193109417990)) (node (lf 12819243183) (lf 14564384981) (lf 3178801) (lf 12819243183)))) (node (node (node (lf 1409359877) (lf 11879686313) (lf 1810525) (lf 3293515)) (node (lf 3422724115) (lf 35738221977629) (lf 59930162274341) (lf 117661971955796)) (node (lf 12751945870) (lf 5839052807) (lf 1071986469257216176) (lf 12751945870)) (node (lf 468400752277356552) (lf 123709085573265) (lf 3252619) (lf 468400752277356552))) (node (node (lf 7231862348606289805445) (lf 12550856883) (lf 6241755165) (lf 3195245)) (node (lf 46732801122309) (lf 103915996946589) (lf 468430992672604198) (lf 1884262)) (node (lf 55528088969221) (lf 57179973910536) (lf 2023635) (lf 55528088969221)) (node (lf 12483674284) (lf 14430134419) (lf 3277079) (lf 12483674284))) (node (node (lf 1140924421) (lf 9002857884217955877012) (lf 1576312102422495310) (lf 126453501706256)) (node (lf 117108525670533) (lf 12819325111) (lf 66527500754985) (lf 117108525670533)) (node (lf 1026919682362613892) (lf 7315496973) (lf 16577781975) (lf 1026919682362613892)) (node (lf 15906218125) (lf 51682885648454) (lf 3326245) (lf 15906218125))) (node (node (lf 1171471) (lf 1107989974220161190) (lf 53332488618016) (lf 1376296)) (node (lf 10537361555) (lf 6778626117) (lf 7315693645) (lf 10537361555)) (node (lf 127005875314855) (lf 6375989263) (lf 8255152189) (lf 127005875314855)) (node (lf 12819226767) (lf 136904298930389) (lf 3227955) (lf 12819226767)))) (node (node (node (lf 2483200005) (lf 12953460905) (lf 6241869909) (lf 3293521)) (node (lf 12013707411) (lf 4362575901) (lf 486445941139210276) (lf 136353669906516)) (node (lf 35736342732817) (lf 118211393151111) (lf 1007699) (lf 35736342732817)) (node (lf 792726454291169416) (lf 14027432081) (lf 3326211) (lf 792726454291169416))) (node (node (lf 4764803079) (lf 1482805) (lf 123709890928845) (lf 3211631)) (node (lf 12147925139) (lf 1564735) (lf 131407143297191) (lf 12147925139)) (node (lf 10773348923201055662084) (lf 181425459019852) (lf 1859763) (lf 10773348923201055662084)) (node (lf 7315267629) (lf 50583239802948) (lf 3277083) (lf 7315267629))) (node (node (lf 11342520455) (lf 30239992635415) (lf 15101321431) (lf 100066027552796)) (node (lf 47832446984199) (lf 35738356260897) (lf 7047258153) (lf 47832446984199)) (node (lf 56628003282983) (lf 14832738501) (lf 141303956283609) (lf 56628003282983)) (node (lf 7449485359) (lf 9076798002144061571270) (lf 3309863) (lf 7449485359))) (node (node (lf 13892706439) (lf 8254906427) (lf 1153045214564942040) (lf 136351522422836)) (node (lf 14698111123) (lf 55531042086981) (lf 15906676909) (lf 14698111123)) (node (lf 127005875298439) (lf 14966972615) (lf 8188035132) (lf 127005875298439)) (node (lf 26941189333009) (lf 1117015867454570708) (lf 3211583) (lf 26941189333009))))) (node (node (node (node (lf 155653) (lf 11215841098488869093392) (lf 8255168603) (lf 3350935)) (node (lf 792713258540826760) (lf 16845889723) (lf 6913040483) (lf 1490998)) (node (lf 33537319477269) (lf 125907840311429) (lf 16040911023) (lf 33537319477269)) (node (lf 26940786663461) (lf 6510223439) (lf 17248821441) (lf 26940786663461))) (node (node (lf 11074084997) (lf 3557187603) (lf 53332555767837) (lf 3318163)) (node (lf 1220629) (lf 95507501207548606221221916) (lf 9003056068993060733092) (lf 1753174)) (node (lf 1297089471455658000) (lf 5436399685) (lf 67076786634802) (lf 1297089471455658000)) (node (lf 1044931881915941000) (lf 5704933395) (lf 3326221) (lf 1044931881915941000))) (node (node (lf 13355786375) (lf 29140413874196) (lf 1008927827197329564) (lf 3219847)) (node (lf 10537312389) (lf 1432179870104207406) (lf 9076870068535266164902) (lf 10537312389)) (node (lf 125906229469349) (lf 1679437) (lf 16712114357) (lf 125906229469349)) (node (lf 12685025453) (lf 8117540287063797563540) (lf 3293473) (lf 12685025453))) (node (node (lf 9887797121270329483268) (lf 34088551759894) (lf 1843297) (lf 125354795368476)) (node (lf 14496727176) (lf 35738154827808) (lf 16712016103) (lf 14496727176)) (node (lf 56628540137479) (lf 15906480269) (lf 1153058410315186392) (lf 56628540137479)) (node (lf 7449600047) (lf 1108007568553951430) (lf 3260715) (lf 7449600047)))) (node (node (node (lf 1204357) (lf 12953460911) (lf 16846151899) (lf 3162443)) (node (lf 936845489248239752) (lf 4094124085) (lf 59930162520133) (lf 125357211287616)) (node (lf 990878240020267148) (lf 1630279) (lf 17248936169) (lf 990878240020267148)) (node (lf 468400752277372964) (lf 6510223377) (lf 3195139) (lf 468400752277372964))) (node (node (lf 11074183301) (lf 12282405043) (lf 6241820749) (lf 3309923)) (node (lf 29139004465157) (lf 106115557138605) (lf 56631493189671) (lf 1835104)) (node (lf 55528357437477) (lf 43985163288584) (lf 2007219) (lf 55528357437477)) (node (lf 163831125229612) (lf 14698586323) (lf 3293461) (lf 163831125229612))) (node (node (lf 891803995215036551) (lf 1098981675319574692) (lf 53332690034775) (lf 116557896908816)) (node (lf 14295408773) (lf 106115691372719) (lf 7047274597) (lf 14295408773)) (node (lf 125906229436549) (lf 6241755205) (lf 16712130791) (lf 125906229436549)) (node (lf 15906218149) (lf 9003002018649834291348) (lf 3227941) (lf 15906218149))) (node (node (lf 112710479126669) (lf 135252682399922) (lf 53332622934096) (lf 100066832859176)) (node (lf 14496727176) (lf 140750441906352) (lf 15638241449) (lf 14496727176)) (node (lf 96218610196615) (lf 7449747535) (lf 16846119099) (lf 96218610196615)) (node (lf 12819226791) (lf 136904298930391) (lf 3244337) (lf 12819226791)))) (node (node (node (lf 2483101701) (lf 12953460909) (lf 53332555817045) (lf 3342667)) (node (lf 1812127763) (lf 4362575925) (lf 486445941139456068) (lf 123159530176596)) (node (lf 14899429518) (lf 56630687948871) (lf 1153052362061512880) (lf 14899429518)) (node (lf 92919941079177) (lf 14027448465) (lf 3260675) (lf 92919941079177))) (node (node (lf 1105927) (lf 12282388627) (lf 123709890978005) (lf 3244397)) (node (lf 10182836931262867980292) (lf 864795044787683500) (lf 495453140528185382) (lf 2031736)) (node (lf 29140078338053) (lf 647245) (lf 2023603) (lf 29140078338053)) (node (lf 1417261) (lf 981902380739747986) (lf 3293463) (lf 1417261))) (node (node (lf 2751602697) (lf 1098981675319459988) (lf 123710025195735) (lf 136349106503696)) (node (lf 117110136348821) (lf 12819292335) (lf 7047274537) (lf 117110136348821)) (node (lf 1368103) (lf 14027432133) (lf 16577781943) (lf 1368103)) (node (lf 1433647) (lf 51682885648406) (lf 3211559) (lf 1433647))) (node (node (lf 9731956871) (lf 4228358203) (lf 141302345490649) (lf 100067638165556)) (node (lf 12550643867) (lf 6778691653) (lf 7315693613) (lf 12550643867)) (node (lf 127004935774343) (lf 14027448519) (lf 7315628093) (lf 127004935774343)) (node (lf 16040452239) (lf 15101272277) (lf 3277107) (lf 16040452239)))) (node (node (node (lf 4630683653) (lf 11879653521) (lf 51133398294557) (lf 3211615)) (node (lf 14161191059) (lf 33538661785629) (lf 128108474179749) (lf 1736788)) (node (lf 53328528777233) (lf 127008023044231) (lf 1007667) (lf 53328528777233)) (node (lf 1044931881915957412) (lf 15101206673) (lf 3350935) (lf 1044931881915957412))) (node (node (lf 2617434119) (lf 29140480991253) (lf 123709890928797) (lf 3285391)) (node (lf 14295408787) (lf 35738356244535) (lf 9076870068535266394310) (lf 14295408787)) (node (lf 10773348927599370608644) (lf 1695949) (lf 1728691) (lf 10773348927599370608644)) (node (lf 4094009381) (lf 50583239802900) (lf 3326235) (lf 4094009381))) (node (node (lf 9731907717) (lf 34638307581975) (lf 15101321423) (lf 105563585773596)) (node (lf 1252030384766599174) (lf 35738221944865) (lf 8121032745) (lf 1252030384766599174)) (node (lf 30239321546759) (lf 15906480325) (lf 9445854497302812360920) (lf 30239321546759)) (node (lf 4228243495) (lf 999917878962176198) (lf 3326247) (lf 4228243495))) (node (node (lf 927837190414786694) (lf 4501284810151336230938) (lf 1153045214564942032) (lf 1474612)) (node (lf 14698373275) (lf 55531042021381) (lf 130307430383788) (lf 14698373275)) (node (lf 819750800968704134) (lf 16040714439) (lf 67077457805372) (lf 819750800968704134)) (node (lf 35737416605737) (lf 1794139) (lf 3244351) (lf 35737416605737))))) (node (node (node (node (lf 155655) (lf 11215908654132681342992) (lf 4501428942933745877018) (lf 3227973)) (node (lf 936828446616682632) (lf 1548349) (lf 194620404039779) (lf 116561118134336)) (node (lf 3394471143134332141580) (lf 125908377182341) (lf 131407076245678) (lf 3394471143134332141580)) (node (lf 22542605918217) (lf 53331750412305) (lf 141303889002688) (lf 22542605918217))) (node (node (lf 13221568645) (lf 3959873587) (lf 6510321741) (lf 3342687)) (node (lf 29139004465171) (lf 106115557187765) (lf 9003074083391570215076) (lf 125359358771296)) (node (lf 1297089473536073756) (lf 4765294601) (lf 2023669) (lf 1297089473536073756)) (node (lf 385069) (lf 6107619411) (lf 3178773) (lf 385069))) (node (node (lf 11208351879) (lf 32988905898004) (lf 1008927827197264028) (lf 85771570872336)) (node (lf 12147990677) (lf 1432179320012849198) (lf 9076870067985174806694) (lf 12147990677)) (node (lf 99517413499013) (lf 5436448837) (lf 16443547861) (lf 99517413499013)) (node (lf 15906250925) (lf 9003002018649834406036) (lf 3326241) (lf 15906250925))) (node (node (lf 9887797121271134789636) (lf 105015642841255) (lf 53332690051153) (lf 126454307012636)) (node (lf 1769620) (lf 106115624304816) (lf 15638257833) (lf 1769620)) (node (lf 10846928735012546469894) (lf 8707854109071898083468) (lf 1153058410180968664) (lf 10846928735012546469894)) (node (lf 4058562945784431820814) (lf 123709622509781) (lf 3309867) (lf 4058562945784431820814)))) (node (node (node (lf 1204359) (lf 11879702673) (lf 14967070875) (lf 3195211)) (node (lf 1204243) (lf 4094124061) (lf 59930162520101) (lf 126456722931776)) (node (lf 990895282651873428) (lf 5839118407) (lf 17248919729) (lf 990895282651873428)) (node (lf 468396903785332744) (lf 12396644407632502292496) (lf 3219847) (lf 468396903785332744))) (node (node (lf 13221666949) (lf 12550840499) (lf 51132995575837) (lf 3342691)) (node (lf 46731190509573) (lf 106115557138589) (lf 495453140528414790) (lf 126459138850916)) (node (lf 29139809902597) (lf 57179302821896) (lf 2056439) (lf 29139809902597)) (node (lf 1433773) (lf 14295916691) (lf 3326229) (lf 1433773))) (node (node (lf 1122313) (lf 1098981675319574676) (lf 53332690001999) (lf 117657408552976)) (node (lf 14295670933) (lf 12953575607) (lf 57731273498665) (lf 14295670933)) (node (lf 810742502202318980) (lf 7315497029) (lf 16712130775) (lf 810742502202318980)) (node (lf 12684992653) (lf 1761367) (lf 3260709) (lf 12684992653))) (node (node (lf 918828891648401540) (lf 135252212596902) (lf 53332622934048) (lf 116559507521576)) (node (lf 1270064574820999186) (lf 1613893) (lf 16712016041) (lf 1270064574820999186)) (node (lf 127005338443943) (lf 6375989319) (lf 16846110906) (lf 127005338443943)) (node (lf 11745419407) (lf 15101272279) (lf 3260721) (lf 11745419407)))) (node (node (node (lf 4630585349) (lf 11879686289) (lf 6510321755) (lf 3178833)) (node (lf 3422740499) (lf 35738221912093) (lf 486445941139456036) (lf 125358553464916)) (node (lf 14899724442) (lf 56630687883271) (lf 1153051262549885104) (lf 14899724442)) (node (lf 97318121808009) (lf 15101206733) (lf 3293443) (lf 97318121808009))) (node (node (lf 1543577607) (lf 12550824083) (lf 123709890977949) (lf 3309933)) (node (lf 10182981046450943836164) (lf 864795044787617948) (lf 128108608413863) (lf 10182981046450943836164)) (node (lf 55528894341157) (lf 745549) (lf 2056403) (lf 55528894341157)) (node (lf 3288703013) (lf 1744981) (lf 3162395) (lf 3288703013))) (node (node (lf 9740061023700435124228) (lf 1499191) (lf 15101321435) (lf 1179664)) (node (lf 117110136283269) (lf 864796144299327662) (lf 8121032805) (lf 117110136283269)) (node (lf 30239724216359) (lf 14832771277) (lf 16577650871) (lf 30239724216359)) (node (lf 3288719399) (lf 47834259308566) (lf 3227943) (lf 3288719399))) (node (node (lf 11745239183) (lf 4094124083) (lf 9445746397716005191888) (lf 105565196386356)) (node (lf 14698127515) (lf 5704818693) (lf 1639370194458083372) (lf 14698127515)) (node (lf 127005875364007) (lf 14966989007) (lf 8188166236) (lf 127005875364007)) (node (lf 1450033) (lf 16711885013) (lf 3244349) (lf 1450033)))) (node (node (node (lf 4630814725) (lf 12953460881) (lf 6241869853) (lf 3244383)) (node (lf 12013756563) (lf 4094074925) (lf 9003074085041039229124) (lf 125358687682646)) (node (lf 53330676293661) (lf 126458200178887) (lf 811091) (lf 53330676293661)) (node (lf 8560081976655523119240) (lf 1728595) (lf 3178761) (lf 8560081976655523119240))) (node (node (lf 4764917767) (lf 33538661720085) (lf 123709890863261) (lf 3342703)) (node (lf 99516339626131) (lf 35738356211759) (lf 9076870068535266394278) (lf 99516339626131)) (node (lf 99517413531813) (lf 1794253) (lf 9224480056518695862450) (lf 99517413531813)) (node (lf 7315234853) (lf 46734747664404) (lf 3178785) (lf 7315234853))) (node (node (lf 11342520453) (lf 34088551858214) (lf 14967070935) (lf 116558702215196)) (node (lf 1252047976952643590) (lf 35738289143856) (lf 15638257893) (lf 1252047976952643590)) (node (lf 56628540153895) (lf 13758931085) (lf 1153058410315284712) (lf 56628540153895)) (node (lf 3154436111) (lf 1108007568621101266) (lf 3162411) (lf 3154436111))) (node (node (lf 1187857) (lf 12819341499) (lf 1153045214564909264) (lf 105565330604086)) (node (lf 981886983818403986) (lf 11953940565911115702276) (lf 201218077802574) (lf 981886983818403986)) (node (lf 1035923583082487942) (lf 13893165199) (lf 7248511036) (lf 1035923583082487942)) (node (lf 26941055115281) (lf 6376104027) (lf 3277119) (lf 26941055115281))))) (node (node (node (node (lf 141838207991812) (lf 106114751783081) (lf 14967087323) (lf 3293509)) (node (lf 936845489248256140) (lf 35738222026805) (lf 15504023779) (lf 117660629778496)) (node (lf 103914386186381) (lf 116561924366468) (lf 17248936173) (lf 103914386186381)) (node (lf 26940786663433) (lf 6510223437) (lf 3162371) (lf 26940786663433))) (node (node (lf 11074117765) (lf 3691405331) (lf 53332555702301) (lf 3162467)) (node (lf 46731190509587) (lf 106115557187741) (lf 9003074085041038983332) (lf 126458870415456)) (node (lf 1351717) (lf 5436383241) (lf 2007267) (lf 1351717)) (node (lf 483373) (lf 5839151123) (lf 3227925) (lf 483373))) (node (node (lf 13355835527) (lf 103915996995749) (lf 1008927826794610844) (lf 100065222246416)) (node (lf 14295474325) (lf 106115691405495) (lf 1908841) (lf 14295474325)) (node (lf 125906229502117) (lf 6241787981) (lf 16443547829) (lf 125906229502117)) (node (lf 12684992677) (lf 9002984002601856041108) (lf 3178789) (lf 12684992677))) (node (node (lf 86321394720901) (lf 104465887019174) (lf 53332690051105) (lf 136349911810076)) (node (lf 14496727176) (lf 140750441922748) (lf 136904835915945) (lf 14496727176)) (node (lf 10847144907794660253702) (lf 5436465223) (lf 1007707) (lf 10847144907794660253702)) (node (lf 11879702695) (lf 136903762043093) (lf 3326251) (lf 11879702695)))) (node (node (node (lf 9798992004) (lf 106114751766697) (lf 9224371956933029675162) (lf 3244363)) (node (lf 1543675923) (lf 35738221977645) (lf 59930430971941) (lf 1572928)) (node (lf 990895282651824268) (lf 6912925767) (lf 1153052362330144976) (lf 990895282651824268)) (node (lf 468400752277372936) (lf 15101206735) (lf 3227907) (lf 468400752277372936))) (node (node (lf 13221798021) (lf 12148170899) (lf 6241820701) (lf 3178861)) (node (lf 46732801187861) (lf 106115557073053) (lf 495453140528414758) (lf 1867876)) (node (lf 55528894308389) (lf 57179973926920) (lf 2023651) (lf 55528894308389)) (node (lf 1532077) (lf 14698602707) (lf 3211543) (lf 1532077))) (node (node (lf 2751537159) (lf 1098977826827436180) (lf 1576312652513886286) (lf 123154966773776)) (node (lf 99516339626117) (lf 12953575599) (lf 8121032807) (lf 99516339626117)) (node (lf 1026915284316102788) (lf 7315628109) (lf 16712130743) (lf 1026915284316102788)) (node (lf 15906349229) (lf 52232641372183) (lf 3309861) (lf 15906349229))) (node (node (lf 918828892453707908) (lf 135252682399910) (lf 53332622835744) (lf 126455112319016)) (node (lf 1270064576834265106) (lf 5704884293) (lf 1941613) (lf 1270064576834265106)) (node (lf 100616656707719) (lf 7449862223) (lf 8255283293) (lf 100616656707719)) (node (lf 16040452263) (lf 16711885015) (lf 3162419) (lf 16040452263)))) (node (node (node (lf 1409392645) (lf 106114751733905) (lf 53332555816989) (lf 3211601)) (node (lf 10403094675) (lf 4362575917) (lf 468429893160960036) (lf 126458065109076)) (node (lf 14899724430) (lf 127008023109831) (lf 1007715) (lf 14899724430)) (node (lf 128104447385737) (lf 123709085556881) (lf 3318163) (lf 128104447385737))) (node (node (lf 2617319431) (lf 837769598330101906) (lf 121510733455517) (lf 3342701)) (node (lf 10537312403) (lf 851282596235411612) (lf 127008828350631) (lf 10537312403)) (node (lf 55528894275589) (lf 745551) (lf 1859795) (lf 55528894275589)) (node (lf 4094042157) (lf 51132995510293) (lf 3195163) (lf 4094042157))) (node (node (lf 9731907719) (lf 34638307680295) (lf 123710025162959) (lf 98966515908636)) (node (lf 47832446984211) (lf 1581121) (lf 66527500738601) (lf 47832446984211)) (node (lf 25841275035655) (lf 14027432077) (lf 2039929) (lf 25841275035655)) (node (lf 4228259887) (lf 51682885550102) (lf 3260711) (lf 4228259887))) (node (node (lf 13892722831) (lf 4228341811) (lf 1013431976714764496) (lf 116560312827956)) (node (lf 12550627475) (lf 6778560517) (lf 15906676941) (lf 12550627475)) (node (lf 127005338427527) (lf 14027448463) (lf 8188166204) (lf 127005338427527)) (node (lf 35737416622121) (lf 16711950553) (lf 3309885) (lf 35737416622121)))) (node (node (node (lf 9463472261) (lf 3691421747) (lf 53332555767885) (lf 3277151)) (node (lf 14161240211) (lf 4094074909) (lf 9003074085041039229092) (lf 126458199326806)) (node (lf 53330676293649) (lf 117661570228358) (lf 811059) (lf 53330676293649)) (node (lf 1044928033423917192) (lf 5839167571) (lf 3211529) (lf 1044928033423917192))) (node (node (lf 4765048839) (lf 32988906012708) (lf 121510330736797) (lf 3252619)) (node (lf 117108525670547) (lf 1432179870104240182) (lf 8781695141208057757862) (lf 117108525670547)) (node (lf 125905692598437) (lf 1794255) (lf 16712114405) (lf 125905692598437)) (node (lf 7315365933) (lf 50583239688212) (lf 3211553) (lf 7315365933))) (node (node (lf 11342585993) (lf 34088551858198) (lf 14967038159) (lf 117658213859356)) (node (lf 14563844233) (lf 35738289143840) (lf 136904835916005) (lf 14563844233)) (node (lf 56627600613383) (lf 15906611405) (lf 1153058410315284696) (lf 56627600613383)) (node (lf 7449468967) (lf 1108004270019068102) (lf 3195179) (lf 7449468967))) (node (node (lf 44533509529617) (lf 12685107355) (lf 1153045214430691536) (lf 125356540198966)) (node (lf 1286173) (lf 125908377247941) (lf 201218077605934) (lf 1286173)) (node (lf 1035927981531652230) (lf 14966972559) (lf 17249018081) (lf 1035927981531652230)) (node (lf 35737416605713) (lf 8255152219) (lf 3309887) (lf 35737416605713))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf4235ac30f07a1 0x9ba35bc313089a 0x94a133c2670a66 0xac4124c2490a56) (w 0x9aa137c0cf028a 0x50412446b98456 0xe7c1e946bb819e 0x71c0e481088d7b)) (q (w 0x15d428c83b88d7f 0x1b0e1ae806c8d83 0xf5a362c2ad0499 0x149c25346c7861e) (w 0x14e425e44a18942 0x146c12f44a78a66 0xf2c29483c28d93 0xf2e10f825e8787))) (q (q (w 0x8d611a823305a9 0x3a365c39f0775 0xc82366c0b90192 0x1b3e1ed83dd0aa2) (w 0xf6e1ed853107c1 0x175a1f0c5250499 0xb3c0d845d78c76 0x120c25642c98592)) (q (w 0x1b4606683c4859f 0x158a369c39f07a1 0x18322b2c5650a4a 0x147424b46d58c86) (w 0x1b662aa826a8daf 0x1b4236dc45907b9 0x190c2db46d18a92 0x1b762d780da8b6f)))) (q (q (q (w 0x1b7e32b80cd0cb9 0x382370c5af01b9 0x83c0d846e3818a 0x7840ee825c841f) (w 0x78610f824283bb 0x1a62372c54f0ac1 0x16ca33cc679019a 0x33434d45978b2e)) (q (w 0x188c30845b38cf6 0x1b9e0d583390bca 0x157a374c54d0abd 0x8bc12646eb8a9e) (w 0x1bbe09e82488ddb 0x179e0d5859b0bcd 0xf12378c52907bd 0x5bc13346f38752))) (q (q (w 0x1bde0b7804a8deb 0x19da37cc51f092d 0x1b7e36f80c5018e 0x93237dc52b04d9) (w 0x7040d846fd8456 0x1c0610c81a28dff 0x9b2381c39f0779 0x6aa382c5310a76)) (q (w 0xd641a045e58bca 0x15541364707880e 0x10a414f85788e13 0x1c3610f82408e17) (w 0x1442387c4290af1 0x2ec007471189f6 0xf1238ac0cb0e27 0xf7438a83c70e0e))))) (q (q (q (q (w 0x160434247078752 0x3a38bc5790842 0x1c6e0618719816e 0x4441bc840d08c1) (w 0xa7c11f440d822e 0x1c7e28d85788e3b 0xb8a390c5210481 0x47c23747238522)) (q (w 0x1c9e31f858e8e4b 0xca2394c0070bc2 0x1c9c307472b8616 0x15da393c339000e) (w 0x163436e472d89de 0x8fa2c6c0070b16 0x145c24a46dd843e 0x1cc6115824e8e5f))) (q (q (w 0x972399c2f30771 0x4bc24b4735843e 0x44c14082d48e6f 0x166c2cc42d5822e) (w 0x166e11780a08b33 0x50c24f850d0345 0xee428e84928a1b 0xb440e381b08e73)) (q (w 0x8ac35c824f049a 0x1bb605e86ec8e77 0x6c239ec12f0315 0x2bc1dd473f8462) (w 0xa4c2bc47418846 0x4bc26c84968e87 0x144c0e2850e8e8b 0xf720e2c50f09f6)))) (q (q (q (w 0xabc16444fb88ba 0x1d1e17582e90a1f 0x15723a4c4d90319 0x10843a1474b8a86) (w 0x16442c780068e87 0x164629083ba8b1f 0xefa3a6c53f0939 0x1644121474f85e6)) (q (w 0x1d46166826a8b23 0xcb23a9c0f30229 0xd342ba475585e6 0x1cfe39f826a8eaf) (w 0x8ac125475982ea 0x8c4141853c8eb7 0x1d760ba81b10eb2 0x6c23afc22f001d))) (q (q (w 0x160433a476182da 0x1ca639481aa8ceb 0xc1a3b1c1470eb5 0x128c012876586b6) (w 0x150c0a1850d093e 0x1d9e1c584708a1b 0x6aa3b4c5810d1d 0x147c12e45e18bc2)) (q (w 0xeec28c85748ed7 0x1dbe28b84928edb 0x6c2307c60f0671 0xaa40d84771854a) (w 0x5043af47738562 0x15e2129c253049a 0x1dd61dc875f8a32 0x8da3bbc1c70499)))))) (q (q (q (q (q (w 0x107c1dc409d813a 0x16242c38006846f 0x108e211846c8b0f 0x9822c4c39f07a9) (w 0x4bc3a44779843e 0x28c20883c48e93 0x1df618284a28ef7 0x8bc007814b0e21)) (q (w 0x1c462a1824d0492 0x1cb23bfc52b04d5 0x3c4086472d8526 0x1e0e38f82408f03) (w 0x21a2dac6410b69 0xe2c3924785842a 0x1e1e18283c28e4b 0x14d43ae81af0ad9))) (q (q (w 0x14d607880a0835f 0x27c1d9475d817e 0x1e2602d8084813f 0x15821d9c3b30a79) (w 0x3923c5c3f50a82 0x2bc120478d8e36 0x1e34334478f853e 0x87c02487918f1e)) (q (w 0x150434d47938ab2 0x13419747938f26 0x196c14f87168f2b 0x1e4c34147178a82) (w 0x1e5e21085788f27 0x1d0c149870f0cb9 0x1e342a087170f1a 0x1e4434d470f8ab2)))) (q (q (q (w 0x1dfc166870f0a36 0x1e4c2ac85410a96 0x9941d945598092 0x996089840d01e2) (w 0x2742b6809f0a79 0x27620681130502 0x1c1a04fc3a907b9 0x80417143b3862e)) (q (w 0x118c11c809c881b 0x9943a08668813b 0xe7c23184b7035e 0x3820d7c69b0d46) (w 0x6bc04e4265809a 0xc7c19f837906fa 0x15643c5856107de 0x12dc25a80490a96))) (q (q (w 0xce436a861a813b 0x19c3c441af88a2 0xace13f82b288a3 0x196a03dc1ed00f5) (w 0x14641e841ed853e 0x15b62a185608ab3 0x112432b811d08d9 0x158429486cf0f1a)) (q (w 0xfbc2b684210092 0x195e1f7856d0cea 0x195c33b85410765 0x152c1f783170ada) (w 0xece04e84b50092 0x1dc204ec09d0cf5 0x71c15a46578556 0x12d43c5869a8ceb))))) (q (q (q (q (w 0x79c38846778a96 0x8ac007817b028a 0x94c124824d045e 0x13bc2be41458a86) (w 0x79c142851104a7 0xdcc0a286770842 0x1b341d9831f0676 0x12425a84b9013a)) (q (w 0x6c413e87588d9f 0x150c2a58731038e 0x1c1e39986ae8dab 0x1084351870f873e) (w 0x1b3c36a817b0a1a 0xcec1b981450cee 0x1e2c04e86cd063e 0x12d4024854b0766))) (q (q (w 0x71204ec4b9096e 0xfbc18f833b06e6 0x152c2ae85630a7e 0x51625c84b50092) (w 0xfdc2b2409d813a 0xece24f86ae838b 0x11da25ac2ed0785 0x15fc35544b786e6)) (q (w 0x5160a2809d0973 0x1252286c3a9078d 0x1b2a2b1c2430a3e 0x1b3e0578677885e) (w 0x1b562a083e70ac1 0x1c461ea851d0959 0x1ba238bc4e90ab9 0x1d404446e987d6)))) (q (q (q (w 0x1d0621783ba8e63 0x152c271857f0ab9 0xa9c15781b08e87 0xabe10982ea854f) (w 0x43a3b8c04904d9 0x147425847898392 0x1e4627185648f1b 0x9ac3c9c1eb02f9)) (q (w 0x3a23ccc53b0e0a 0x1dc43c9479b8082 0x1e4e1ef826d04d6 0x3240758023049d) (w 0x1e7e2bf85648f3b 0xaba3d0c20b0cad 0x13a433f42af8556 0xbac10982c88f47))) (q (q (w 0x116423e47a585ce 0xe3c22b847c8f4f 0xe5421e847e8f53 0x3a401080e48f57) (w 0x1ebe20883c28f5b 0x137c3d8c53f0ac1 0x15fc3c847b38a96 0x93413e86748f6b)) (q (w 0xfdc3da4675849e 0xbcc21783b88f6b 0x1ee63c683d48f6f 0x922163c2c70361) (w 0xf52010c0210046 0x7a437f47bb861e 0x1ef602184c08dff 0x93a3dfc0cd078d))))))) (q (q (q (q (q (q (w 0x1efa3e0c5270a72 0x1ba3e1c5490752 0x1664003436386c6 0x1f1602983308b33) (w 0x12ca3e3c17904d9 0x1d408b47c9861e 0x151c0a5824e8f97 0x1ae40f5826c8f9b)) (q (w 0x120c25747cf8456 0x1f4e2a986b88fa3 0x43a3bbc777049d 0x120c25847d5804e) (w 0x1cea3ecc30f0faf 0xb24174473b8f9e 0x1f7605787408fb7 0xf1a3efc4870975))) (q (q (w 0xb3413347e1804a 0x9c0e4814e8fc7 0x1b0e01486c28fcb 0x1d6a03dc04500f5) (w 0x153436a47e78a86 0x1f0e1f487c28dab 0xf82362c0c50d89 0x153c13543e18a66)) (q (w 0x1df62a2877c8fd3 0x1f623dfc5490f7d 0x154c3ac47d98996 0x1e6629887988eb3) (w 0x1a2cac595000d 0x164c003458b8b16 0x164e2ee81aa800f 0x6aa2eec5df0355)))) (q (q (q (w 0x17c411441ab8bc6 0x178e2f982288bbf 0xce2114c5ef0451 0x183419c45ef8c16) (w 0x17ce30883388be3 0x121219cc6130671 0x18b4242460b8c52 0x184631584848c1b)) (q (w 0x164a242c6270909 0x190411445938c82 0x17be32085ee8453 0x1722242c6410909) (w 0x190c31845c98c86 0x162e321858a8c27 0x17c22eec6430bb9 0x18fc2d345f18c86))) (q (q (w 0x172e31f85ca8b4f 0x18122eac63f0ba9 0x18fc2ef46058c7e 0x182e31f860a8bbf) (w 0x16822e6c63b0b99 0x18ec2f645a18c76 0x1e31d80068bdb 0x16aa0d5c63b0355)) (q (w 0x188c2e145ab8c46 0x181e31186068b87 0x188230cc6230c31 0x188c2ca46218c46) (w 0x17ce31185f28b2b 0x1742300c6030c01 0x180c2dd45d18c06 0x176e30185da8b77))))) (q (q (q (q (w 0x168a2d6c6030b59 0x180c2e245a38c06 0x180e3ac82668b8b 0x158a311c5550f25) (w 0x13bc2524563825e 0x104429b86278afa 0x18a62a283c3078e 0x18ae09786f9047d)) (q (w 0x4b411182210e51 0x53a316c2450482 0x18c612787770046 0x5c431dc5530981) (w 0x8b427c82b48c7f 0x1f04124824f093e 0x190627581430a8e 0x190e0a1822f049d))) (q (q (w 0x1aba37cc2f30d5d 0xeb4007475989aa 0xe8439347938da2 0x49c24b47eb8746) (w 0xee4051851d0492 0xf9c2af47ed877e 0x1ca23f7c54d0a82 0x22a3f8c15902be)) (q (w 0x24c07647f3809a 0x1fd61d880a08127 0x2f407887f7845e 0x1fe6113825e817b) (w 0x1d462aa822b0ea1 0xb0a209c4130771 0x1a0a15fc2bf0352 0xd7403742c3859a)))) (q (q (q (w 0x1ff606983c48ff7 0x17f23ffc15b04c1 0x9cc400c2c10356 0xd7401483089007) (w 0x1524069810f0792 0x201e1128522900b 0x15e2404c45f07b5 0x2036146880b8ad2)) (q (w 0x17a610285930bd1 0x1852407c01b0931 0x177c2f046158bde 0x147c258427784ee) (w 0x75c0ea82628bbf 0x204e0eb825c9023 0x1ce240ac1b70af9 0x202a17cc4f105f2))) (q (q (w 0x123429147398512 0x205e01e84b0891b 0x1f460ec81d50fa1 0x20661b6836f0959) (w 0xb0240bc03b102d 0x4c4407427984f2 0xd2c1a78498901f 0x13cc0db85769037)) (q (w 0x12362b7848c903b 0x20723b7c76f0aed 0x632397c4f30e5e 0x6e440a481d8032) (w 0x207e0a9818e902b 0x21a410c21d0ca9 0x9ea411c0770726 0x18d427a40ed81da)))))) (q (q (q (q (q (w 0x159c2bc48258be6 0x7dc0fd85e4904f 0x140c0ba84bc9053 0x20b616282de9057) (w 0xb12417c4f10af9 0xe1c23848318bfa 0xa2415d82de9067 0x20de0a9818c906b)) (q (w 0xee2080c1010809 0x5740c644058742 0xf1c1ac83089073 0x2c060883b878a) (w 0x1dc1c98084907b 0x2106176832c907f 0x11b2421c157031d 0xe0c23748458852))) (q (q (w 0x104e1d08412908f 0xf1220fc41f1065 0x11c2424c3a907ce 0x82c0d843898712) (w 0xa143ba484b8426 0xa6416f484d8fda 0x21462b38574909f 0x130425d81ef02f5)) (q (w 0x7be1d8800e82f7 0x6ba429c1c10105 0xa5c1714855882a 0x21663e882e090af) (w 0x124e17884f10925 0x97242dc81908dd 0x98242ec2bd02c2 0xd9c256485f82c6)))) (q (q (q (w 0x216e42d836b86d6 0xb8a430c63909fd 0x51425e486383fe 0x21961498576828b) (w 0x219e2a683ef0abd 0xcf6223833d0885 0x1ba221c62f09e9 0x7e0438089003e)) (q (w 0xf1a043c06f0115 0x18c407544478a82 0x1f1e2a987c68c63 0x1b6a434c0430641) (w 0x1043de46db87da 0x21ae27b84a08f7b 0x21b6136804101cd 0x442437c05b01d5))) (q (q (w 0x13a42b0487180ea 0x21d6186860e90e7 0xf7a43bc4e30ac1 0xde419047058e0a) (w 0x15341d883df07ba 0x21ee02b80e890f3 0x19ba43ec4e90ac9 0x126c0a7466f899e)) (q (w 0x1f04251487f805e 0x220e2a4824c9103 0x127a3c6c78d0d69 0x12f2442c4f9028e) (w 0x1fa2443c4bb013a 0x121c24f488985a6 0x22361cf86b49117 0x223e061805b01c1))))) (q (q (q (q (w 0x1572448c3a907bd 0x1c5a2aec54b09be 0xac43b147178a7e 0x1054225846c8563) (w 0xa5c40a82e28ec7 0xff420083ba9127 0xb9c14086fe8803 0x574130489585d6)) (q (w 0x22662bf8474912f 0x1b420f9c1f3022d 0x50c12446d187e6 0x227610680829137) (w 0x39225bc457096d 0x151c321489f87e6 0x22862a883de8c87 0x382451c1cb0299))) (q (q (w 0x13407548a58146 0x225412448a7865a 0xf741bc83de912b 0x22ae1f383dc9153) (w 0xf1a456c05f01c1 0xb82457c3c506b2 0x10e41e148b18402 0x22d6274855a9167)) (q (w 0x22aa18cc31907b5 0x11fa455c54d0752 0x28c31448b7872a 0x18a611f8241024e) (w 0x39245cc0590341 0xb2417248bb819a 0x87c14f8240917b 0x23060518264917f)))) (q (q (q (w 0xf123fbc0b90fed 0x7ac17448c3875a 0xb8a462c2090336 0x116c23e48c78232) (w 0xc6622b83189193 0x1592465c4870945 0xebc1ee48cd89da 0x2346149823e919f)) (q (w 0x392469c2b90229 0x1ac04548d5818a 0x169c2fa406b8732 0x235e051870c8733) (w 0x43246cc11d05bd 0x10841dc48db818a 0x3341f486f291bb 0x13ee1d784fa8de7))) (q (q (w 0x1ec246fc23304d9 0x13e425048e18a9e 0x15041fa855e91c7 0x23961f480e48abf) (w 0x9b2473c04301d1 0x152412748e982e2 0x10c38248eb819a 0x1e2a382c5550082)) (q (w 0x155404f48ed8a9e 0x8ac2a3824e813f 0x50c05c824e91df 0x17540b448f18a8e) (w 0x23d60e4814c91e7 0xb7a477c14311dd 0xc6c0f748f78526 0x7be2a883db07ba)))))))) (q (q (q (q (q (q (q (w 0x98415d808f0e51 0x1ec247cc25d10ba 0x1ec62aa84e907de 0x23ee0a1822d0495) (w 0x9a2103c207041d 0xff419c420f8aa6 0x77c0b248fd869e 0x166247fc4ad0962)) (q (w 0x1dd2480c0a90162 0x3042cd49038842 0xa0407e459b875a 0x241613e81b081fb) (w 0x15e207ec0fd0225 0xfe40724907853a 0xf44191846a9213 0x88c00e858c8647))) (q (q (w 0xedc1208245043e 0x24361f683da9217 0x172c06c87ff0271 0x243e2f285e10b2a) (w 0xa7411f81bd0af9 0x98401f83d49223 0x3243e6491381b2 0x245618784b08f9b)) (q (w 0x21123dfc3f50f7d 0xa643ba4917823a 0x1c140744919885e 0x246e2a188668e0b) (w 0x24763c5853311d5 0x247e1c5842908e1 0x15da490c4210d95 0x1340c6492389ea)))) (q (q (q (w 0x249e3d681ee924b 0x24a61d4843b0da1 0x2132495c3ed01c9 0x23ea496c2f309aa) (w 0xc7a47dc547054a 0x24c625e892f86f6 0x18fa499c05901c1 0x138c3c549319262)) (q (w 0x10841dd49358a96 0x24e61fa8564926f 0x11fa25ac0a30969 0x14ac311437586ea) (w 0xd3419846238a52 0x21262a088489277 0x1f5a379c5490de5 0x152c44347d78992))) (q (q (w 0xac62a382b0910f 0x236a49ec5551121 0x152441e48db855a 0x21e60068878907b) (w 0x130a397c1b50e5d 0x23c225fc4bf0a5e 0xeb441e44c3845e 0xbe621582f8907b)) (q (w 0x19ba39bc4830e6d 0x205c394466f89b6 0x8fc0eb8273011e 0x1cd4130818b0486) (w 0x8fa394c15d043e 0x87c394818b036e 0x4412141b782ba 0x13340c6821f036e))))) (q (q (q (q (w 0x6de097848302ba 0x1f62394c39f0e65 0x1dac25748f182ba 0xc220ecc1d903ae) (w 0x22bc24dc02f0936 0x24fe02c800e8ed7 0x120c4a0c30f0959 0x251628e83ba9287)) (q (w 0x251e02c816f033d 0x113a4a4c4d70ce1 0x9824a5c5f10c36 0xee24a6c0d7044e) (w 0x2ca3abc42b0eae 0xcba4a7c5870b4a 0x254618686d306d2 0xe324a9c1b50275))) (q (q (w 0x171c09d495583fa 0x256605c80e492af 0x11c24adc3f301d5 0x2576214838b0236) (w 0x3824afc6690caa 0xf224b0c0cd00ba 0x24cc0074445888a 0x258406684c31267)) (q (w 0x93c117893292c7 0x24ce4b080cd0a92 0x11124b2c0cd01c1 0x11840f944458612) (w 0xd7c1aa81f38a22 0xd4c0f9435f8676 0xcec1af83c906b6 0x166c07c82c9088a)))) (q (q (q (w 0x65c02c800f075a 0x24cc32b820712ca 0xaac15282ad12c6 0xfa44b080cd0a92) (w 0x4f410c88bc81f3 0x3e606680f90492 0x3a0ccc16b0331 0x3aa0f9c9611172)) (q (w 0x20f40f94195832a 0x33407c81950286 0x81c0cc81b0832b 0xa94117800f00b2) (w 0x1524124824f0556 0x3aa0ccc961019a 0x66407c80cd0326 0x6540cb80ea83e7))) (q (q (w 0x3e4066819903e6 0x6561ba847881f3 0x65e06b80d9129d 0x6661ca843d08f5) (w 0x24120f9c2970af1 0x42c08681f1039a 0x3720e6c1150226 0x7c612f825d0076)) (q (w 0xd7e06086431079 0xf221bac04307b5 0x1a821e4c5270a6e 0x59a222c3f507d2) (w 0x144223dc5950bb2 0x16542e745058a0a 0x17540b245118272 0x152c35841658bc2)))))) (q (q (q (q (q (w 0xb8c15d88288a4f 0xc3419448b985be 0x73c08749058706 0x14c413541cf83a2) (w 0xc841ed49338a76 0x64288496183de 0x1282288c23f0482 0x90433d41498292)) (q (w 0x18324b1c5790a36 0x259618783111202 0x8fa418c1ab1061 0x23c4a74967826a) (w 0x1134225860e92d3 0x25b6057878292d7 0xbbc393496f885e 0xee405680a712e3))) (q (q (w 0xc44186839f0cee 0x23a62a988e892e7 0x1d16121851f0e89 0x127a18fc043063d) (w 0x12425d497589c2 0xbcc1de4049897a 0x25e60ae825c92ef 0x25e24bdc15d031d)) (q (w 0x32c4ad4979843e 0x25f6016830692b7 0x3824bfc60b0a45 0x35c1e949818186) (w 0x261605d80e49307 0xf52486c4591219 0xa4c16e49878b1a 0x262e15e86e69313)))) (q (q (q (w 0x9a24c6c22b04d9 0x88c3f8498f8a56 0x155436d49918442 0xbcc39b49938752) (w 0x1b862c586e0932b 0x1ee23c6c30f0f19 0x1e323dcc31501b2 0x10642ba478d82ba)) (q (w 0x177c12e49978ace 0x21a407145df82ba 0x2a42c6486987be 0x266e093823e9333) (w 0x8fa4cec4210e51 0x148435a499f825e 0x11e02383209343 0x24b2190c41508d5))) (q (q (w 0x88411f49a38842 0xbcc20c8404934b 0x269e2c9862e880b 0x1d7230ac6150719) (w 0x125a3aec3ad0466 0x163a4d4c13105f6 0x15d24d5c5e102b6 0x15da4d6c56707fa)) (q (w 0x1c0a4d7c5690516 0x4c2c7470385da 0x25340c5818f01b2 0x1d5e1cf87568027) (w 0x38a3c3c0d10f0d 0xbcc31549b180ae 0x26d610087229367 0xcba4dbc15d1299))))) (q (q (q (q (w 0x1744c049b980a6 0x20ce21288329303 0xe224ddc44b0dcd 0x112c19c4389884a) (w 0x26fe06c858e937b 0x1ee24e0c2bb0bc1 0x78c257416382c6 0x60c11f44af83b6)) (q (w 0x60e10f82dd0e6a 0x1ee60f880070b61 0x1d12420c04d1081 0x14d23a2c12f05e6) (w 0xbd41df49c38466 0x1ccc17986d6938b 0x236614c88d88daf 0x22c24e3c53b07c5))) (q (q (w 0xa4c12048b1823e 0x2c42c749c9843e 0xf4401e89689397 0x6424e6c39f0d7a) (w 0x6424e7c0110262 0x40c16e49d1803a 0xdb41ea49d385c2 0x63c01a858893ab)) (q (w 0x148a2c4c15f062a 0x106441349d787fe 0x27662028338904f 0x7540b449db8b32) (w 0xd024eec18d0322 0xf824efc435087a 0x9a61348669055a 0x6324f0c36d0bdd)))) (q (q (q (w 0x15a449149e3807e 0x17bc373862f1247 0x6940b449e58832 0x27744a9813b031e) (w 0x27a6049827a93cf 0x11c2491c2891245 0x173c4f349eb868a 0x27b62c585950ba6)) (q (w 0x63a4f7c2ef0671 0x9124f8c18d12a6 0x12b44ee49f38522 0x1b9c2ee836f0ba6) (w 0x27d60c6819103aa 0x279a4fbc39f12ed 0x17bc30785c70baa 0x148c12c89f093f3))) (q (q (w 0x171c2ed89e693f7 0x27e24fec4850c1a 0x2544fe852307fe 0xffc4fd49f993da) (w 0x165419c860d0b9e 0xc3c4fc80d70b32 0xd2c1cf830d064a 0xf4435e82f5007a)) (q (w 0xa244f243ff873e 0x17724f2c4190dce 0x174c309c6131246 0x7ec4f2831313ba) (w 0x740c8818d03aa 0x1c9a491c34b002a 0xef24fcc2f5061a 0x27dc1cf83bb07fe))))))) (q (q (q (q (q (q (w 0xc4c0ac86e687ff 0x23ce47985e093ef 0x13024e8c01513a1 0x10b439344c182f2) (w 0x207220dc0ad0836 0x640c8442d8022 0x7e42f0481d8022 0x4a4147824493f7)) (q (w 0x2666058899893ff 0x27b600d82f313d9 0x2806192830f13b9 0x2772025c0730095) (w 0x6342f089f70baa 0xd2c20c89f893ef 0xf4401e83bb077a 0x1842501c6bd073e))) (q (q (w 0x148c186830f0be6 0x1064502c34b0ae2 0x90c120812f073e 0xeec1de8a030446) (w 0x280e1ff839f07a2 0x281e21584190c1d 0x26920fec1fd13f5 0xc944f649a58516)) (q (w 0xa342bd49ed861e 0x204102428d8ad2 0x2826047858c93f7 0x1af41cf83d1007a) (w 0x28360c489fa9417 0xc3c19c85db02d1 0x10ac20c8169861a 0x20740c683b903aa)))) (q (q (q (w 0x282c008801b0032 0xe7c1e8803d1406 0x18444eb45db8d7a 0xef4097834b13f2) (w 0xe7c10f81e10776 0x5540c549d7861e 0x2c409681e09407 0x282c2ca89d69417)) (q (w 0x159c4f783b893af 0x87c4b28523140e 0x1cca4f7c30d073e 0xe7c18689ef140e) (w 0x275c505858f0b32 0x15f24ebc0d701b2 0x106c39949ef869a 0x209c2b381008837))) (q (q (w 0x10bc4b9842f073e 0xf444eb83ff139a 0x4062ed86bd073e 0x106e1cf830d0835) (w 0x185c2b489550bcd 0x182c19c85f10a46 0xcc41a38a070832 0x6c1dc881d061a)) (q (w 0x63412c815d02aa 0xffc08080190022 0x176c35e83d113ae 0x16ec4f44955873e) (w 0x10144ec85730dce 0x6e41cf83b9061a 0x26a4407881b0a2e 0x55412d825912aa))))) (q (q (q (q (w 0x2074056818d0772 0x404008801b0032 0x1af41e889d707fe 0x1084080c39f0bb6) (w 0xe7c19183b887ff 0xcba080c3ff0202 0xc444fc4323806a 0xe44f143ff85de)) (q (w 0xec01a818c880b 0x23d2202c40507aa 0xa6c12245db804e 0x88c2cc429b8252) (w 0x158c12182fb11fa 0x158e09783bb077a 0x88c40dc36d130d 0xef4121856305f6))) (q (q (w 0xf5217dc12f073e 0x78c27f456381ae 0x18440ae89790966 0xcdc201852312ca) (w 0xcde31e839f043e 0x110a47ac2ef0771 0x91409689ff0b0e 0x210a221c2410446)) (q (w 0x17cc373804f1052 0x18bc0fb85929087 0xd401d84f5031e 0x210e421836d07aa) (w 0x146c11085770886 0x110e14989ff0482 0xe7c11189f9130d 0x12cc0c2832e91fb)))) (q (q (q (w 0x6140f249558c1a 0x179c15f832f0312 0xdc41b789550c02 0x2814291894b06d2) (w 0x904094828b0ae2 0x110c21088fd0486 0xef420083bb0856 0x7e41c64189873e)) (q (w 0x185c0ab832f031e 0x17c43738311009e 0xda419183d48887 0x110c47ec36d0c2f) (w 0x25ce20281290442 0xa2c50286170885 0x101409489730482 0xeec21584210312))) (q (q (w 0x6261cf83bd0802 0xa740ea89f713e9 0x6340c8851f0442 0x4b400a8243048a) (w 0x100421581890002 0x6261cf83bb077a 0x174c2c68a0107a9 0xe7c11d84050b16)) (q (w 0x281a121c0a90162 0xe7c202858f1036 0xee4221c0a90162 0x6241cf823b0486) (w 0x90e1a684f48477 0xa4c48886178afa 0x100c291481b8c6e 0xf541ff896512e7)))))) (q (q (q (q (q (w 0xe7c05480b10b1a 0x210a11dc1890476 0x1ce4413857d069a 0x13d42be4843873e) (w 0x273647e894a930f 0x8f441389ef073e 0xe7c1db823b080a 0x20924ebc1010312)) (q (w 0x1134225857d069a 0x1014094823d13ae 0x4040c483b70476 0x36c1ea423b873e) (w 0xce42d889d786da 0x2c41cf8901000e 0x13c19649d98152 0x48c41649e38622))) (q (q (w 0x17940d585c30bfa 0x13d43058632905b 0x3b24f4c5230aee 0x278c4ec49f5857e) (w 0x8ec1dc83fd0856 0x6261cf81010312 0x101417d84430e65 0x4041cf8189025e)) (q (w 0xdbc2cc89548313 0xf544a580d706d2 0x10ac2b88a050a46 0x78420082410842) (w 0x244c50583bb077a 0x12ca11dc39f043e 0xda419442fb82ba 0xedc503844386da)))) (q (q (q (w 0x244c11d80a90b1e 0x2556505839f043e 0x282c0548595066d 0x87c489823b1202) (w 0x280c2f24337873e 0x48411e828b03fa 0xd3423889110afa 0x87c19c844f068a)) (q (w 0x4a44c341fd8c4a 0x261e199821f047e 0x55439a81d70315 0x261c11e829d0bca) (w 0xbec30685230ad2 0xcdc0fe836d06de 0x16f44aa83b91036 0x161c2ca858f0c6e))) (q (q (w 0x40411d80a91202 0x87c4898a0b0fba 0x1cd20fec189073e 0x17940aa873d03ae) (w 0x2a4145829d0b2a 0x7f409781e1047e 0x62410f8a0b1226 0xc944f34189873e)) (q (w 0x27720fec3d50f76 0xec1ea423b8bae 0xc4419bc04f13e2 0x447e85f30b9e) (w 0x173c2ec81fc8baf 0x27b41ea41fd811e 0x1cf600d839f0b1a 0xbbc2eb85f303fa))))) (q (q (q (q (w 0x12720fec39f0036 0x35c3fc481b89ba 0x7400a818c8ff3 0x27c24aac94d0b32) (w 0x3640ad83d50072 0x206a4c3c5c90b16 0xd1c194481b890e 0x9e613c8522868f)) (q (w 0x13fc28f81e304b9 0x279e0ae82fb0962 0x166408e89eb0671 0x1fe24f5c01b129e) (w 0x16640aa809104f2 0x175c300801b12aa 0x113419c896b0c16 0x4041cf82ef0896))) (q (q (w 0x173409d42798312 0x9e40fe49558b52 0x404225844d0312 0x27b60de813a84f3) (w 0x9e61cf827911b9 0x2cc27a828d0bc5 0x12142d586370a46 0x173c2e885cd036a)) (q (w 0xec4f8818f0b8e 0x14188804f07aa 0x7f2146c01b080a 0xe7c47e828d0806) (w 0xa361db81890202 0xf54291832513f9 0xe7c39e808f0122 0x7f4201801b0312)))) (q (q (q (w 0x121614681890202 0xa342428a0913a9 0xa361cf801b0202 0xa32242c03513e1) (w 0xdb419b428d85de 0x16942d485ef0b9a 0xcde00280010166 0x178e1ea836d1295)) (q (w 0x165c4eb49d59412 0x27742e985d90be2 0x275400180110032 0x10bc1fe842b066e) (w 0x6241cf828d0772 0xf522cbc2790202 0xe7c2ecc0d90622 0x209c0df84f493ab))) (q (q (w 0xce408084030aea 0x275e4ea85990c6e 0x29c4eb826512a1 0x6c1db85970146) (w 0x9cc27a857a84cb 0x180431982c1034e 0x100c291860d0c16 0x25343fc81551296)) (q (w 0xdb44ea894f0122 0xe7c132819707aa 0x165c13c81890202 0x996177801b076e) (w 0xff42bdc42b1295 0x9941dc82790202 0x9941944279873e 0x40413c836d06d2))))))))) (q (q (q (q (q (q (q (q (w 0x9e62b4880684cb 0x15d42bc82a109e9 0x1eec31788170a2e 0x165e19c85ef0b32) (w 0xd3423881030af9 0x11340538597068a 0x6c21081010896 0x2ca2cbc39f11ba)) (q (w 0xce42d687bb011e 0x17344a946018036 0x253c2d484050b12 0x16260c4839f0166) (w 0xb9409381f50315 0x8ac13445cd8492 0xb0c2e6868302a6 0x16244db867b0d1e))) (q (q (w 0x18041a6857d050a 0x108446e801b0b2e 0x9940518189073e 0x9a6080844b089a) (w 0xb0c2e68285104d 0x165c0af873c8b2f 0x28c0c481011296 0xe7c21783b9014e)) (q (w 0x57c24283d48b2f 0x57e2e4858b062a 0x40422783350b2d 0x29c056815f0c36) (w 0xf520afc39f0312 0x12161b688fd1412 0x9a4132815f0d1d 0xe7c08080ad090a)))) (q (q (q (w 0x1bf20afc1890cf6 0x9a63418669055a 0x19ec357868f0a8e 0x57e051818902be) (w 0xc3c17d836f13cd 0x10b408089870c72 0x9940ae894d0312 0x3820afc39f02be)) (q (w 0x31433442658f2a 0x252c1b6836904ca 0x248421581010802 0x57c33b839f0776) (w 0x1b120afc1890cf6 0x6240fe42658a8e 0x2374080844b089a 0x224c42141fd873e))) (q (q (w 0x29c08e829913d6 0x404225844d0312 0xe7c46e815f0842 0x165e4db8588890b) (w 0x1fe4131815b13d5 0x6444f6857c8b93 0x172c4148325052e 0x11344b585f30dce)) (q (w 0x15f2192c7390896 0xd141a6847105b2 0xf542e482bd064a 0x6c0fe8485032e) (w 0x1134225842111ba 0x57c0c48101073e 0xd342eb873c83fb 0xa641dc88270afa))))) (q (q (q (q (w 0x4041cf80a7085e 0x2ca192c15f0312 0x1216002840512aa 0xa342c4808f0f75) (w 0xe7c1dc801b064a 0xe7c4b485e2851b 0x4041fe81fd0312 0x184c2d745898856)) (q (w 0xdb41ea85c981b6 0x20740fb81fb13ca 0x10ac19b85890006 0x4041cf828d07fa) (w 0xa36192815f0312 0x27b44e9825b0315 0x16541ea85c71052 0x113c489836d0b0e))) (q (q (w 0x15e42be861b0a36 0x203414c8987104e 0xe7c05380ad085e 0x7f40af81890202) (w 0x25cc22740ad851a 0x6ac2f0861f0c16 0x253c048894d02aa 0x65c1ea836d090a)) (q (w 0x15f41a6894a864b 0x7f41928297104e 0xf541b685970e72 0x6241dc801b032e) (w 0xe7c0af828d015a 0x65c2f143258202 0xa340fe8189073e 0x10ac08083fd015a)))) (q (q (q (w 0x25fc2f04337864a 0x20a2242c2890ae2 0xb7c2b481230b86 0x96412d848513d2) (w 0x27941b683d504b3 0x7dc0fd820102ba 0x10ac19b881d085a 0x4041cf80ad064a)) (q (w 0x2b614681fd02be 0x76c0fec12305c1 0x171409d818b00a6 0x121430681f70ba2) (w 0x15c4291829713fa 0x14c0c381fc851b 0x170c2fe82c5065e 0x12cc0ac85e50356))) (q (q (w 0xf542c68095051a 0x252c1b6836906de 0x6ae14b82890bae 0x7f60fb82011059) (w 0x173c2e180530245 0xa360c5818f0276 0xb8c14681db11e5 0x27a42b481fd05ba)) (q (w 0x61c09182e283fb 0x18dc2e2832f00a6 0x12cc28b857709ea 0x48a0c3c1fd095a) (w 0xb142ff85c31372 0x6940fd82dd05c6 0x163404a8187034e 0xdb41b4836f07aa)))))) (q (q (q (q (q (w 0x6240d585d71296 0x19dc49081010802 0xe7c05683bb0856 0x7ec2e4409582be) (w 0x248c0c883d503ee 0x175c001801d002a 0x10041dd842b077a 0x4040c4815f015a)) (q (w 0x179204ac095073e 0xb8414b8187857a 0x9e409188291172 0x25442df861100a6) (w 0x175c33b89870b2a 0x35c1b782fb0312 0x10044a5836d07aa 0x2b41dd842b1242))) (q (q (w 0x2541cf815f0202 0x7ec10082588357 0x540c8818d03ee 0xf5417d81ab003a) (w 0xef44a5836d06de 0x10ac33b89210802 0x57c04a839f0776 0xf5204ac101015a)) (q (w 0x252056c18f006a 0x2520afc39f0e66 0xff44a541ab933a 0x4940d489fa83fb) (w 0x17b42e0822900ca 0x16a42d3848d0b42 0x2cc202818f0b4a 0x23c504803b006a)))) (q (q (q (w 0xdb41b4837107aa 0x27d20fec4f303fa 0x17542db85dd0bf6 0x120c0ea89dd0ba6) (w 0x273c4d4842d0a3e 0xc00080110032 0x1dbc2b784f303fa 0x10ac08083fd073e)) (q (w 0x62404a8421085e 0x178a001c15f076e 0xff41cf81fd811e 0x57c210842b0202) (w 0xec01a818e8453 0x4941ea81a9141a 0xda41b880650546 0x17b42fb85c106da))) (q (q (w 0x16ac2d385ef0b42 0x2cc4a785a50b52 0x203c24c812b0452 0xff41cf80030ae6) (w 0x1084217842b0202 0x57c1db8189012a 0x26a424189dc8007 0x2cc00080110032)) (q (w 0xe7c001897680cb 0x55c0564003812a 0x17bc2c9882906da 0x2cc4a785a50b56) (w 0x55e1798094815b 0x1920fec3fd03f9 0x16c2032c5a70baa 0x253c06d80110476))))) (q (q (q (q (w 0x9dc16f40db880a 0x1dbc100848d0246 0xd40d48289031e 0x4ac4a780ad0076) (w 0xf5416780db0032 0x1704503836d06de 0x55c1de81fd00ca 0x25417c8189073e)) (q (w 0xc0af83fd0356 0x2541cf87b70202 0xe7c06b85e28007 0x108404a800305f2) (w 0x402032c10107fa 0x36e04a82f91296 0x170c040c1250101 0x812092c5e50bd2))) (q (q (w 0x16d42f685bd0102 0x49413d80930b72 0xda41b883d504b6 0x10b40aa80db06da) (w 0x253c0088017139e 0x15bc27985730a3e 0x62424c8497080a 0x19408083fd0842)) (q (w 0xe7c0ab83bd02be 0x1692008c0950006 0x65c05983d513c2 0x55c1de80110032) (w 0xe7c0af83fd00ca 0xc17c81890202 0x2541cf87b7012a 0x16dc07685dc8023)))) (q (q (q (w 0x96c16f81230b7e 0x80406d836d07aa 0x253c4e7842d03ee 0x62424b84050a3e) (w 0x4041fe84210022 0x55c1de8065085e 0x13cc2b78003073e 0x5e0af8573012a)) (q (w 0x6424682250159 0xbe40c484f3002e 0x10bc08083fd0022 0x55c1de815f00ca) (w 0xe04a8003073e 0x203c14482970159 0x55c1de80030ede 0x57c1fe842f00ca))) (q (q (w 0xbe40c48101073e 0x244a001c011012a 0xabc3ed4011843e 0x1b2a00bc5830432) (w 0x151c44040658146 0x19c2040c14309d6 0x4fc47140938006 0x2444373409589d6)) (q (w 0x74c28d8569069a 0xa1415385790afa 0x2bc3348095117a 0x237417680810cf6) (w 0x28c1cf844d0896 0x195a040c6af0432 0x19a204ac143118a 0x25433d80af0e8e))))))) (q (q (q (q (q (q (w 0x204355858305d6 0x206357821909d6 0x2563e082850c4d 0xeec04987290101) (w 0x2541244081873e 0x1a3a04ac1430a8e 0x81c17240818102 0x3f408b40ad8592)) (q (w 0x364408407980f2 0xaf43fc82e10b1e 0x1ce444985e481b7 0x146c4cd84a081db) (w 0x3b207ec57909de 0x205c47f40db81b6 0xc603380308203 0x28c1e683b51211))) (q (q (w 0x48e23185570d96 0x3b417181d705bd 0x496149857c81db 0xb64364412b8ce6) (w 0x19fa0abc7570afa 0xd340ab4095812a 0x8fa0abc39f0772 0xbcc04a415f8a36)) (q (w 0x1b2c05180030cd6 0x2561cf83b905da 0x25420c4c04d12a1 0x1674076811900aa) (w 0x36414c85870b2a 0xdb41ea808f032e 0x6c11c800301db 0x6a6365839f0772)))) (q (q (q (w 0xfc2c982bd04c5 0x6ae059894f0b4a 0x122c25585e70c19 0x1fe44a68523057a) (w 0x65c1ea81ab0122 0x26b441381f30532 0x6a4048c94b0806 0x48c0408739012a)) (q (w 0xe7c1dc801b0472 0x188406d40958d96 0x65c22781570c3a 0xccc00d857d0532) (w 0xe7c1dc834d066a 0x2541cf88f481b7 0x55e27088ca812b 0x128425684e10d01))) (q (q (w 0x252c33f836d06de 0x145c11f81270922 0x13bc2bc88270a36 0x19ac339812b0526) (w 0xee417681230006 0x65e1cf8081012a 0x244411f84910a21 0x4410f81250526)) (q (w 0xe7c1dc83bb0152 0xc1cf80ec8353 0xc0cb81a90122 0xeec1dc801b0246) (w 0x2460408739073e 0xd34095812501b5 0xee41dd81230122 0x2461cf8081012a))))) (q (q (q (q (w 0x8fc28881b505b9 0x24c477870e812b 0x24e04886cb0146 0x276206dc15f0af1) (w 0xa4c1a68827139a 0x24c33d40ed824a 0xe7c36583b901da 0x24412a81230102)) (q (w 0x24606c87ba8103 0x24e2a3814302ad 0x3b61fe84210af5 0x4ae07081891295) (w 0x55e10482110361 0xef20c4c7d10dcd 0x113c1a586251202 0x4e20cbc3fd1296))) (q (q (w 0xedc22141ab8b8e 0xef4191890a83e7 0xdb41b483d503e6 0xe40cb41f39296) (w 0xe622183310652 0x7842c3829d0355 0xedc17982f51216 0xff44a583690072)) (q (w 0xdb41ea80d70856 0x50c3ad41979296 0xb440d841fd8a8e 0x99c158820585a6) (w 0x12cc16781530d5e 0xdb41b788e90d62 0xff433d894b0456 0x108421580030ce2)))) (q (q (q (w 0x1a0c040842f0cd2 0x5c425986b0840f 0xdbc161826702a6 0x1a0c04080ed06da) (w 0x7ca076c0030ce2 0x81c076868f0526 0x108421583fd073e 0x160c44a40ed8102)) (q (w 0x7ce06288db055a 0x7cc33d8011032d 0xff4208839f0d1e 0x1084355842b0006) (w 0x3b4040842f0cd2 0xff4062812a832f 0x108421786690856 0xedc01c412b8102))) (q (q (w 0xa4c4a5870d06d2 0x3b40cb812b0cf6 0xff41cf84210856 0x3c40e640398102) (w 0xef411183fe8103 0x3b6413839f0482 0x26640d4830d140d 0x3b404780b10b1e)) (q (w 0xa3c4b340ed8526 0x25942b385228257 0x281c1dc873307fe 0x6a611988e8832f) (w 0xf4401e800301d9 0x48e210812281db 0x19c433d80170d56 0x18fa00bc68f0006)))))) (q (q (q (q (q (w 0x7ce474853909ca 0x19c4185830f0d62 0xe7c34183d10006 0x2c42c78196840f) (w 0xc3406b8011043e 0x1af41cf820707a2 0xffa00bc039002e 0x5c1de83bb0832)) (q (w 0xe7c10380d707a2 0x145200bc0390d7a 0x43423982a902ae 0x3c427284ef039a) (w 0x6433483810932 0x276c20d83310822 0x1abc37c82f90e66 0x17402c800f0986))) (q (q (w 0x1ac407280e1009a 0xf4401e830f061a 0x48c35e86ab011e 0xc3388039073e) (w 0x24c358403d8146 0xf44176830f0df2 0x19c401c839f077a 0x3b2001c03d0006)) (q (w 0xe400b86bd073e 0x59a001c0030cf6 0x25343fc801783b6 0xf607980ac8073) (w 0x85c03640ad821a 0x2b408482e506c2 0xb1a01ec03d0592 0xbd44b8406d8596)))) (q (q (q (w 0x3b60da82e2815b 0x6c2086c1bd047d 0x1d1a091c2050ea6 0x199a0cbc5830432) (w 0xc7c0d041cd8cee 0x1aec377803c840f 0x140c25e4225855a 0x8ee08f87668453)) (q (w 0x68a12cc2990af9 0x7a408b426389d6 0xfdc276879e84ef 0x9ee210884c84f3) (w 0x1982146c765093d 0xb1649b839f0e82 0xb1e06287730491 0x128c24f802d0ec9))) (q (q (w 0x14bc299824f005b 0xb3e0e382ea8597 0x81a168c3810e55 0x8c4253837b02ae) (w 0x55e0b888e903e6 0x240a0f9c2f31205 0x7cc357420785da 0x1dc400742d38526)) (q (w 0xbee15d898a85b3 0x200a0bfc1e702fd 0xc7e13081e783b6 0x42a191c9a709e9) (w 0x2674355432581ea 0xcde14981f2866b 0x40608085d512d5 0xc4e18a83130e4d))))) (q (q (q (q (w 0xcba0c3c2bb030d 0x2bc33443158716 0xdbe13c86aa86c3 0x1ab21b8c38b0f89) (w 0x5ea1bdc4e309d2 0xa6c316417b925e 0xffe4a486ae8537 0xa200c4d31329)) (q (w 0x133c3464403899e 0x10b626d80028837 0x912227c20d0e61 0x1d444e40af815e) (w 0x121626e888a88e7 0x11ba245c2050c05 0x8843734385870a 0x11fe1fb847e891b))) (q (q (w 0x63a24bc129047d 0xa43fd404f809e 0x27e1f4809e8933 0x1cda253c22b0f99) (w 0x154c41544ab899a 0x130e268897a895b 0x1e228ac459124d 0x1494165400d801a)) (q (w 0x7660b081d880f3 0x55a01cc0050071 0xc440b4415789ca 0xb2e265894282d3) (w 0x145228fc29f12dd 0xcfc006451587da 0x20605b8080801b 0x48e10287cb0245)))) (q (q (q (w 0x19c213bc27705a9 0x1d64001433f89b6 0x3ee07d840e8adf 0x15c635784c90d61) (w 0x14d22b9c4cf0d01 0xac1e1457b875a 0x116c03b81168b13 0x7a60f481b08b1b)) (q (w 0x24c22cbc48712e9 0x9022cec1710aa6 0x2fc3c045a18442 0xa3c07682448b53) (w 0x98401f83d681db 0x8040c8403f81b2 0x16d617f834087af 0x87c0978129121d))) (q (q (w 0xa401280848b6f 0xe941e945b98612 0x161c2d280b48b7f 0x170400c823e8b83) (w 0x171e1d389828b8b 0x170450483a707a5 0x172606c87fe87a7 0x4bc31584b50489)) (q (w 0x17360368602896b 0x267a2ebc0ab0b29 0x14741e845e3843e 0x17be269878c8bdb) (w 0x17de09784d90321 0x1ad22fec1d50bd1 0xc3c3584601874a 0x182e1c788c88c07)))))))) (q (q (q (q (q (q (q (w 0x7a308c3870be1 0x11c200fc1ad041a 0xf5a213c387084e 0x8340d843d780a6) (w 0x171e2e385c0841b 0x7a309c05701c1 0x7ec171401f80ea 0x105c2364295852a)) (q (w 0x171438644178896 0x186e06b89be8b8b 0x1f642f881df10c1 0x5417e461d8596) (w 0x177230fc32f0652 0x18144b546218576 0xe9c2b146258c3e 0x5402a859f0b16))) (q (q (w 0xc3c0b18329065e 0x15610f85c4802b 0x8122b1c4cf0d61 0x217a2cfc117042a) (w 0x61c2f085950c36 0x2ec49f45c58576 0x1c4412d84b28c4f 0x18ce28b89408c5b)) (q (w 0x1aba31fc08f0b81 0x47c322466b91e2 0xa1c11f4645823a 0x11ec2e981370bba) (w 0x97c06c812b02ce 0x4de10f87350ff2 0x1b920b3c4090881 0xa1e2aa83ef0de2)))) (q (q (q (w 0x1f7a204c11f0819 0x150c375440d8a02 0x177639083ba8883 0x1702339c1551355) (w 0x163c3078a07083a 0x115421984768cef 0x18e1a880628cff 0xd461b583690bd9)) (q (w 0xabc3d287a10fb5 0x17b617a83bc86d7 0x263a35dc1191369 0x14dc26246bd8a4a) (w 0xdce1b983408d93 0x12ea365c1fb10ad 0x12ee2a5848709be 0x125a36cc2cd0db1))) (q (q (w 0x171c1e94497853a 0x3c407b82b487a7 0x105419c40f78b36 0x27604e86fa8b8f) (w 0x1282377c5810dd5 0x904093851b0e5a 0x1412378c293048a 0x3a282c33b06a6)) (q (w 0x5c40cf894700ba 0x228c3a641a98352 0x1bee274853f0946 0x1b72388c8190d69) (w 0x10ec23b47218526 0xe941fe83d08e4f 0xd1e1a5834687fb 0x12441e184110af9))))) (q (q (q (q (w 0x22bc184434b85da 0x2a405887b88613 0x2a44e5472b843e 0x2a41d183ba8e5b) (w 0x1cde2c088cc8e63 0x214239ec75f0775 0x10ec1e14741882a 0x1d5e1aa84788ea7)) (q (w 0xc1c1ae83530115 0x1d96219847886a7 0xf662a683eb07b1 0x1e223b3c0a30f5d) (w 0x73e0e784a5038e 0xf42375c3f70dd5 0x1d4a1d2c3a5135a 0x116c006475387e6))) (q (q (w 0xf5628c83d4801b 0x3a3b7c0cd1105 0x1e2602d878180ae 0x12be24184af10b1) (w 0x924457849b088d 0x1c7c4cf44478a86 0xe441cb83408937 0x1c7e26d832e872f)) (q (w 0x3bc082838b00c5 0xd2419c85bb0b46 0x15e42b3880d08e2 0x2ac2be80db037a) (w 0x8e414f8963014a 0x13f2031c44d0852 0x1c40be81e50952 0x99c08b88ad02a6)))) (q (q (q (w 0x4434182bf0586 0x18e40e9858f0066 0x17c4373896b0bf2 0x46347844d0892) (w 0x1c633787f11229 0x98a077c6b10ce2 0x151424280ef00be 0x4427886af1042)) (q (w 0x159c28c8517101a 0x36c0de81270af2 0x294055857d09de 0x10a411c829f12c6) (w 0x474347811b0caa 0x205c3dd401180c6 0x60424485110ac6 0x13c40c440638d62))) (q (q (w 0x1adc03186af0ae2 0x145c28d880d0d62 0x6f42bc85670a32 0x258c052857d01b6) (w 0x3be2148239053e 0x4162a284ef0909 0x1abc08280710d61 0x15e428b8671025e)) (q (w 0x1c62be81bd024e 0x13c4189801107a1 0x1ac403180ef0d5e 0x159c28c85170a36) (w 0x1c42be81bd0af2 0x258c05180ab014a 0x147c34d80db0472 0x46214829f101a)))))) (q (q (q (q (q (w 0x244c2c789050c1d 0x13c427281a90d06 0x18e093848f0922 0x18c35785450b2d) (w 0x2ac05280710022 0x14642b3812709de 0x36c2be89630a36 0xa7c40685790d36)) (q (w 0x4611c84290a3e 0xf8429d84470ac1 0x18e1fa85410ede 0x91c1fa85410c61) (w 0x14c4439407180c6 0x39a077c3f50a82 0x134c341815d124a 0x3bc3df887f11da))) (q (q (w 0x49c03887b30d62 0x18c0e3867107ea 0x14c418487be80c7 0x13b42a083f50ac2) (w 0x16cc03181430282 0x1032031c67b0d36 0x1dac1e34071862e 0x18e03186b281df)) (q (w 0x1622082c29301b5 0x20fc32a402f805e 0x22c1bb80828237 0x153c2c087168313) (w 0x5340e082ce8353 0x24e429880ef0196 0xfd411c85410abe 0x104408242478b02)))) (q (q (q (w 0x1a3c1fa8127005e 0x14ec4368798820b 0x1a0c2a788ed01de 0x49c073804d1072) (w 0x5443d986b10a82 0x8e43388247020a 0x27cc33440e787ea 0x3be34780a3018e)) (q (w 0x49c07784d301cd 0x4140a887b30d62 0xfd411c8671048e 0x32c01180ea81cf) (w 0x39e07386b281df 0x416074862701c9 0x8c08240ef81de 0x7fc0c3410587ea))) (q (q (w 0x4141fa80e883ff 0x1a6c03180e70d66 0x36c3bd824480c7 0x239c49e40e78526) (w 0x784341410587d2 0x2ec2d9800f020a 0x49c34d80a30056 0x16d2015c69b11ca)) (q (w 0x7bc1ef840706f2 0xd02082c5510752 0x36a123c43f086e 0x10e445b4263853e) (w 0x6fc0dc82e2857f 0xb3e4de846c8373 0x50437e80f7001d 0x1a6c33d85b3027a))))) (q (q (q (q (w 0x20c40dc857681ef 0x3dc46882210a36 0xb8c0eb82d7024e 0xb7c15c86830dea) (w 0xfcc07740f78532 0x247c184c6ab01df 0x1c842d988ad0caa 0x1dfa189c69b024e)) (q (w 0xc4c34180f70a4a 0x3de14c82df0572 0x49c05182450b65 0x1ce41b486e68627) (w 0x11c42138417122e 0xda41e843778852 0xd241c6837986ce 0xcbc3f287f2871b))) (q (q (w 0x1b9c27a830d0912 0x21a1e8c5e70c6e 0xcc40a58147009a 0xd0c249834d0d5e) (w 0x20a430c838d07a2 0x15f428b85670cf6 0x15e406d875f0e72 0x7dc0fa84db024e)) (q (w 0x19c4100865503f6 0xe360e48498810f 0x1e4c0b487210cf5 0x13402b818d065a) (w 0xf0c176838d0116 0x1044218841d005e 0x1aac1f9839b010e 0x7ec32a831306ee)))) (q (q (q (w 0xb8c0fa820103ee 0xa6407b867109b6 0xac351812701fe 0x542045c0630d36) (w 0x3de3c983c50a8a 0x10fc21b88230681 0x7ec078810a83f7 0x8c02b800f018e)) (q (w 0x49c26d819103ea 0x7ee02f8671009a 0x8bc37681070141 0x7ec3f285db0a8a) (w 0x17c02b800f075a 0x642050c023018e 0x134338820109b6 0x1a0c15c86bc83f7))) (q (q (w 0xa4c39080e705be 0x39e1d6835f0cf6 0x11bc20884490101 0xfcc355838b08e2) (w 0x64c02c800f01ce 0x8c050865503f6 0x31c0704081824e 0x22c33480810143)) (q (w 0x1952040c69b00c6 0x1aac20481b108e6 0xfcc13f8285038e 0x31c017810b021e) (w 0x46a045c0270046 0x10dc3558341023e 0x9c045843b087e 0x532045c6710046))))))) (q (q (q (q (q (q (w 0x3c07886bf0b36 0x2840fd865500ae 0x1a6c09380c70116 0x21a045c08100c6) (w 0x3dc2088433072e 0x136c1d680bb0322 0x1340118057001e 0x19a414c8671024e)) (q (w 0x1ba043c6ab07e6 0x22404281c1004e 0x10cc1a0839700ee 0x1cc42940858872) (w 0x33400785db029a 0x21401780e30176 0x195435583f3010e 0x22c3348119023a))) (q (q (w 0xac35180630d36 0x474184402f8102 0x43a042c0a10cd2 0xc22043c10b0566) (w 0x21402f8655023e 0xbe34d8081005e 0x97a040c0ef0d35 0xa1401e4085863e)) (q (w 0x3c434186bf0dba 0x16400781270fc6 0x31c4c080e10326 0x3e433d80110cd2) (w 0xac35180810d56 0xbc34780630d36 0x1c7c40d8602807b 0x19541b8838b05da)))) (q (q (q (w 0xcfc078800f00ae 0x19a42a281cb0d7e 0x8e40088151029a 0x1312040c04d0ce2) (w 0x3c3de80430a16 0x1bb41f085390d62 0xab4362874702ba 0x22e0a9866904d2)) (q (w 0x203440a895d0bd1 0x7d40ea808b0852 0x152426d8191031a 0x19c409380810cf6) (w 0x1a3c35580e1009a 0x18c34d803d005e 0x382017c02b0d46 0x19a2017c02f0046))) (q (q (w 0x1a8c2d980c70022 0xbc031869b0056 0x22ec33d40118d56 0x1a6c017c3f30057) (w 0xa7c189403d8022 0xf444f80c70cd2 0xbf2008c69b0022 0xa64463403d868a)) (q (w 0x2062bf887c80c7 0x2262045c453119d 0xfbc2b640a1871e 0x3be22e85b481cf) (w 0x19a207bc2190335 0x10dc1e2411b818e 0xc6182803082a3 0x12ea0c9c0c70ea5))))) (q (q (q (q (w 0x5162438527028a 0x22ca0e0c45912c1 0x134c25841c785fe 0xfcc07441cb8906) (w 0x14fc2c088b483f7 0x9fe2c0879084d3 0x1d1c3d2820b054d 0xace29f855c8417)) (q (w 0x2641ee840b0a79 0xf1408283c68133 0x15442a283a90132 0x15440384099890e) (w 0x16d427b881a80e3 0x2e0058098820b 0x14841d1867304c1 0x15341f788ce8133))) (q (q (w 0xbd400c83bc85ff 0xbbc11b43098276 0x1c626e8070846f 0x237a177c31b1141) (w 0x32c3f043138aaa 0xc7e06380e28197 0xc1a192c4370649 0xd42014c02906ba)) (q (w 0x70c0f4434586ce 0x9f412641c384fa 0x151c04d87d30456 0x14f414187d28137) (w 0x8ac24385530136 0x22140d8409b8a8e 0x26c2a3848702ea 0x18ea04dc553131a)))) (q (q (q (w 0x121c2a981790ee2 0x129c04d800f0456 0x5d62a388848137 0x13020bcc3b50021) (w 0x26a0f4c5530636 0x8c437f409b89ba 0x18e10080628507 0x15f40eb83490dcd)) (q (w 0x224c39c82e305be 0x12f40b687728637 0xb403c889b0c82 0x139424385470286) (w 0x1e626f8144805b 0x5e12f801704c1 0x39a0a2c3f701d1 0x12a403c40e78a9a))) (q (q (w 0xbfe22e82fe80f3 0xf7a1a8c4dd0819 0xfcc18f435d8762 0xd7e26a8754863f) (w 0xdaa018c0d10061 0xd6c282436b8b06 0xdde454886886b7 0x1bc21c6c0b10bd9)) (q (w 0xe5e00184c70e06 0xbb41db80fd0249 0x1b0c04340fd8526 0x23ec3b080f6810f) (w 0x3de24381750286 0xa321dec4cf0cc9 0x121c2a380930286 0xf340ab8682851b)))))) (q (q (q (q (q (w 0x86402c819c82af 0xe5c0f0868f024e 0x22920cec003098e 0x5cc0ab819d00b2) (w 0x131c1da828d0cf6 0xc19f80090006 0x167434141578ade 0xf3426d85d90ce2)) (q (w 0x55c00184c7073e 0x19a20abc56f090e 0x3dc33d851f032e 0x9428481a282e7) (w 0x50c146802d093e 0x9624385470126 0xc341bc88c10655 0x2a41dc858f140e))) (q (q (w 0x19ec1cb80fd0162 0x131c1cf83b5004a 0x1a3c00184db0ce2 0x55c263867102e6) (w 0xb600184db0ade 0xa012c0f70049 0xb601680938ac6 0x3de34b84d10cd9)) (q (w 0x97a0abc8130315 0x230a0b9c27504e6 0x1d5c3d34197817e 0x10c0e0419d88b2) (w 0x24341f687ad01d2 0x28622b80a08383 0x9d60ed81e30965 0xf6197803d0659)))) (q (q (q (w 0x11f2146c4550ec9 0x103a186c47906aa 0x1712195c0f5086a 0x16043d2433f90ba) (w 0x32c29d879c86ab 0xeac21986d08197 0x32e2a480ca86f3 0x8ac06480b905b1)) (q (w 0xe841d180ac85b3 0xdd2056c3bf0776 0x1c221cbc0e908b2 0x26a43f543c78456) (w 0x1064215861487a3 0x147424983d087bf 0x56425843d189b2 0xf86317824282b3))) (q (q (w 0x832180c3010785 0x116423a420d842a 0xf7629483dc8787 0x211a203c39d0e65) (w 0x13d44cb440b889a 0x1212206c6370672 0x1a43c2440f8a8a 0x1076061886e8833)) (q (w 0x11c2215c3450671 0xc6e21482990636 0xc6a218c2bd0b25 0x7441b1431b823a) (w 0x11e1be804683a3 0x160417387a105d1 0x55e0aa815685cf 0xd021b1c6570cf5))))) (q (q (q (q (w 0x11f4219837d871e 0x5d2219c2bf08f2 0x1cea21ac48709ba 0x227a21bc5290a62) (w 0x235c072443f818e 0x1fe415e89c0888f 0x173c2e585ab016a 0xf4a09cc0190272)) (q (w 0x21c4153403f807e 0x8ac4754107820e 0x11ce12183be87a7 0x202a195c4550655) (w 0xdfc08844798516 0xb434d447d822a 0xb432e44858d46 0x104133448f8cbe))) (q (q (w 0x1a7c01686968933 0x12ee3a8867a8967 0xb34245821305c9 0x1084214865c8427) (w 0x12f61fa869a8917 0xacc28382070e99 0xa4c24384df110e 0x238425e809b0cf6)) (q (w 0x1a3a103c68309be 0x81e34182070352 0xd0225ec3ef0dc9 0x146c43243038606) (w 0x13161fb86aa8983 0x238226ac53f0e85 0x81c34184c509be 0x131614b85e6840f)))) (q (q (q (w 0x126a260c4c10481 0x2ba25ac4b50822 0x1aaa057c12f053e 0xa4c25a44fd8f6a) (w 0x12f404e82868a0b 0x1a0c27e84e30a96 0x1a6c4ce86a2813b 0x1abc27e8935013a)) (q (w 0x94383409d840e 0x1a8c1cf83b50842 0x152c3a584b909ce 0xacc383402589ce) (w 0xfdc3558421073e 0x240c07e86f8840f 0x108414987830526 0x1aac10382878ed2))) (q (q (w 0x1a8c012867b07ee 0xa1c2b2402589ce 0x139c0e2420789ce 0x1aac2bf82070d56) (w 0x15b4012867b040e 0x962a584e7004a 0x7162a1854b10ed 0x1e415985070e99)) (q (w 0x1abc176848709be 0x1aac21087330772 0x714351839f07ee 0x4260b38108838b) (w 0x1abc26a89370d55 0x19c4351839f0e8a 0x59e0e2867b004a 0x21d2103c3070df5)))))))))) (q (q (w 0xe7c29186d30ace 0x12a4306834312d6 0x176439687331202 0x19ec2108167043e) (w 0x274351839f038a 0x5ec004820682cf 0x121c03c816709be 0xed42a587330d5e)) (w 0x71412a8025073e 0x1e63518421013a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(3,220453289377796),(5,69823915677937673894011027),(6,123708950937735),(8,1351764),(9,982955826473883111824445194263),(10,31435871731116694447652880),(11,88859811125191751070040070),(15,936860884424425617),(16,103366240837765),(18,1121523315170943061),(20,14228693133),(21,14497259572),(22,123703179010133),(23,15101239348),(24,69218862224589580804358277),(28,10847144930335655264275),(30,97926828761958441661038596),(31,232759024621528839717965176836),(35,15436669071),(36,9076870068535266394247),(37,891803995416363143),(39,468400752277372935),(42,25389656068923176257732614),(49,35736879603729),(50,81919790997589),(53,923334691171475592),(54,106115691372716),(56,127008962699471),(60,1121523315170353237),(61,113260906021007),(64,136904567431384),(66,2361457991252017774614),(67,544753163966543808248400740496),(69,1108009218089877719),(72,463918595878346759),(73,126451958079573),(74,2028401911310838193864330094723078),(76,210474894029341685010047090692),(77,127008962437301),(78,16711999542),(79,122060220833975),(80,9187491979584291397839),(86,414377900196921350),(87,454910295165706269),(94,118209647976595),(101,972894629648212101),(109,50581561843748),(115,136904768676021),(118,292763115857379348),(119,8449613206687674122437),(123,8486457129394494054484),(124,1008923427472842921),(125,9224371956933029675195),(126,70126146529278156947759125),(128,141574580437472461833310830156004314120215),(130,73752998423698609201070285),(131,7121299000295473422477),(132,554663938573722396358173950092),(134,490925348289396781),(141,14295408668),(145,999899734134202513),(146,59379802447925),(149,454899300049502253),(155,2069055869756940962659333069717544),(156,16617114724940539780477124055878828053),(162,16711950472),(164,8707908163811694452869),(168,73752555643291296035217556),(171,3837170492802037260324),(172,3837386691973973663785),(175,67623992074276),(177,468430991934283783),(178,17531416839961858464342022),(180,27204041017110589860069415),(185,33539064520726),(186,1044961022799421613),(188,1745061),(191,1035927981732978822),(193,2398355985748178935849),(195,1819489987813892140),(196,932341889620869256),(201,123709353918621),(202,1153045214430691535),(203,9003002018649833971859),(204,1153045214564819101),(206,1153045214162247885),(212,136904567169207),(213,14315123785353289572356),(215,427891448395448396),(219,463926290647785513),(220,59927746158624),(224,15101255886),(225,12819341489),(226,1121523315171041365),(227,8449622214436684669076),(229,463926291654320166),(230,9150287688078344232980),(231,604183958513357732669514031252),(232,130302598029444),(236,468430989786751023),(238,30239925592079),(240,30240126828564),(243,288265014861987879),(244,8560329705974398378119),(246,864776894657568821),(247,1040453574210543748),(248,10256777048639016419346),(249,55531847458876),(253,15101239432),(254,1031427681043259561),(255,14905261980171404451857),(258,12819292332),(261,17181450397),(262,12483698833),(263,1040435979809603750),(265,127006546559159),(274,869294245227503764),(276,9076843046387410395302),(282,864796143829500051),(283,53332018872397),(285,53332488495121),(289,1639370194458026028),(291,121510330744989),(292,103366241058964),(297,15905554492),(300,59379802447901),(305,50581091942429),(306,1031430429688086685),(307,12752183462),(308,1121531562515169473),(311,99517413433477),(314,468430990793498671),(315,999904682607779982),(316,16711950505),(317,6678189784575951675460),(319,136904701575361),(321,860288146155643045),(326,1153045214363582677),(330,292758717542432797),(333,18135842856279375626797062),(339,106115557081245),(343,140750441849005),(344,1031424932129906845),(351,1153045214162231501),(353,12953575478),(354,8264843954398209654804),(355,99517480599709),(356,12953575596),(357,60480052568151),(359,123314012683421475182051360),(360,114912320618564),(361,1026874047059206197),(362,999904682607755406),(364,1107994922022510741),(371,136902151225525),(375,1040450275608510599),(380,57181383336013),(381,27203708975713965157310508),(383,16711901399),(384,8117540287063461625989),(385,1031444175261311109),(388,88255274563533723457126437),(390,1153045214564909261),(393,118209782268051),(394,468427692258238472),(396,1013428677844263047),(397,436898647113211933),(399,123709353599112),(400,53332622925904),(401,4021840609816753848364),(402,986405426919800972),(405,1126023616599310493),(410,123152081018965),(411,454916894383153205),(412,224306412503116),(414,123160135106716),(415,2089303610390326816050881071562756),(418,468430991934496847),(419,57180846399558),(421,65289853238753650522161189),(424,1108012517295775942),(425,7822306793146197016708),(426,16711688380),(429,8560325190828690899118),(430,1108004270018969747),(431,544991085953859592),(432,85767611654165),(433,106115557081140),(437,15101075637),(439,16711491680),(440,468427692124217361),(441,119860794851527),(442,999917878961578119),(443,9076834030941080535188),(444,123709756711093),(445,136904834859108),(446,123709689569484),(450,436900846203306001),(452,53331481591825),(454,46734747541509),(459,123709555400839),(460,2597141),(466,59379735519302),(473,9003074085040837394532),(478,1035913684323213340),(481,9445746396616225120464),(483,118209782390950),(484,1022438075987951764),(485,34088551882774),(488,3726625154492623298566),(489,117110270763172),(490,67625804152854),(491,468410098126192657),(492,9187491980683735875782),(493,122060287959238),(494,1108020213407482071),(495,3542193743652260003856),(496,1747456585514917932),(510,51133398310982),(511,125355600846953),(512,463926292661051433),(513,66527366406229),(514,3837314625581896466439),(515,116005255479381),(516,436884902009708561),(517,53332153065504),(518,15052993570844210462764),(519,1062976521022120100),(521,53332421550148),(523,436899197472735261),(524,936843840786145422),(525,1035933475532513344),(526,118757793079429),(527,53332018831392),(529,436900846605959197),(531,53331481591837),(533,123314270987379752888311884),(534,66526292647977),(536,14351859657960319279148),(537,1153045214564909269),(538,127008962420909),(539,116010759135380),(543,15101239453),(544,1153058408301519029),(545,57180980633668),(546,119311306784854),(547,118751282782261),(551,114360954527880),(552,936835043887792261),(569,110016271425549869557055508),(572,6174498869),(573,30829305680793252013326340),(574,13893091482),(575,1153058408905801936),(578,123709421158521),(581,116558702321757),(582,27203708975707367282163756),(583,8301998720048258031644),(585,57181383442509),(587,29140413947945),(588,104465886683271),(589,454914143926263849),(592,1062977070777794724),(595,125906363785349),(597,463926291520200745),(598,1044962122311065775),(599,3837386693622905561120),(601,8486515701484524347494),(602,65289853040595266313822249),(603,8302025743849005637831),(605,118210453495860),(607,1071984270166769830),(608,486424497910882324),(609,4464575966839121977352),(610,1842007985816551470),(618,136904701681889),(637,135254628827351),(642,65289853040595266649366569),(646,9002984003701568995476),(647,106115691421853),(648,247606143699950350403966746630),(650,15503990999),(655,5704687645),(666,945853788819980435),(684,67626274054214),(689,15436030057),(690,140754200363224),(695,125352446451797),(696,126459139006569),(697,1035927977974374454),(701,959364587702091923),(707,213856219611140),(709,216055242866692),(710,123708951216273),(711,218254266122244),(712,414377898519330836),(713,213858904293420),(714,222652312633348),(716,224851335888900),(719,999899734469648526),(720,32989308690452),(723,3252501),(724,990909028627619987),(726,3350805),(729,9999908916),(730,1031444175731146949),(731,1764713253186938012756388855562244),(732,8412652158497456267406),(735,51683154124822),(736,3099179116718851145732),(737,3318049),(739,1837521980522872908),(740,391843407506776071),(741,3252517),(742,127006546518188),(744,3350821),(746,3252519),(747,14942101406429315481606),(748,47834259185671),(750,414377898989232148),(751,3837386676580274069545),(752,217707194990636),(753,454896551404675113),(754,222105241501740),(755,224854020571180),(756,2361444477154332344336),(759,463922444504588329),(760,216060075294796),(761,222657145061452),(763,454892702644117512),(766,2361444477154198085648),(768,56631157809239),(769,15435751495),(770,3252549),(771,3318085),(773,140752589619407),(775,217709342736460),(776,1769967985911013454),(777,9933299847),(779,13429680096205456506924),(781,1787976884513071108),(782,3800484192230394413132),(783,97926828761958442332684358),(784,14499433610549794291756),(785,9039940542793661210792),(786,2109618216107587199033608698953798),(788,69218973125751839574630450),(789,3837377668281373466665),(790,33249297426088228964261943),(793,554003234286264407),(799,3099179117818564100100),(801,1031423831812767891),(802,702640713217089569),(821,1026877345728225321),(823,126455112474729),(825,17531453724441157293981700),(826,73751559406503730701631636),(827,28110403340400744762228740),(828,1116974629257904180),(831,1013430327178862800),(858,56631157776466),(860,135252682399925),(861,292763115588919313),(864,59379802611780),(867,56631157776406),(868,9076870067984168173734),(869,35737148137504),(870,12147925126),(871,47834460495901),(872,1013430876733325493),(874,136904768676053),(875,468429892758446116),(876,118210453495986),(877,135255031472338),(878,32989040255012),(879,81919253839900),(880,387322213545590788),(881,12147990664),(883,3320765255823988736044),(884,1153058410180911319),(885,1153058410180911287),(886,1098981675319402643),(887,1121530462130938039),(889,120960709206197),(891,7305734904839054360711),(892,15301517381),(896,1044941227764777096),(898,118761685704839),(901,67076719288349),(902,32989040254996),(903,125350500294741),(904,3837386691975114801231),(905,117107988676740),(906,14295408774),(907,140754200477925),(908,86321663099012),(909,10537312390),(910,29140413874205),(912,35737819324452),(913,292763116058705949),(914,53332622712849),(915,8302034751048126169245),(916,55531511930965),(917,25995041347460474903633926),(919,57181383041069),(920,50583239565331),(921,55531511914578),(922,34088551882790),(923,136903694753961),(924,6174548027),(925,1108019661034135700),(926,50583239622676),(927,1107989974220128428),(928,7248552027),(932,454892702174330888),(935,55531511914516),(940,15301812329),(941,1098981675453816996),(942,117110270566547),(943,6174695484),(945,53332421566496),(947,972894630654484501),(950,59379802611732),(953,103915996954781),(954,50583239688252),(955,1098977826827509908),(956,30240126844950),(958,8560320698775009263749),(960,80274080735364),(961,50581561843732),(963,8449599696438547423365),(964,9799082121),(965,136905708339413),(967,46732801359901),(969,8117540287061850898564),(971,67076719550524),(973,14496882823),(977,1121524412534521910),(979,1153045214162247888),(980,1153045214162247887),(981,1153045214162165917),(982,1769605),(984,136904567349431),(985,136904701681880),(989,56630687973398),(992,124806717800596),(993,118211795779765),(995,127005875388551),(996,495453140528324646),(999,135252212621487),(1002,8117414159882394960005),(1003,544992186539229222),(1004,56631627538470),(1006,46734747541533),(1011,1121499673590669476),(1012,136901949841586),(1014,56826191711672146827321412),(1015,140754200223957),(1018,968371786755506323),(1019,118209647952019),(1020,47832917008403),(1022,73752592536779443454517405),(1024,288265014660677676),(1026,68916889244808477129744541),(1028,118761685901510),(1030,6174498845),(1034,6174416941),(1035,468430992672219143),(1036,468430992672809039),(1038,468400752277233669),(1039,752158315597078536),(1042,4021840617514677665836),(1043,6107603004),(1047,55531511849020),(1048,283758665985802284),(1049,6510190624),(1050,35738087776288),(1051,752158315127275528),(1053,73752887684684622807072900),(1054,1026939476591943827),(1056,108311090102342),(1058,53332622442525),(1060,1121517267924459668),(1061,12953534641),(1063,35738288914461),(1066,3579096243397315903564),(1069,3837386691975785865248),(1070,463906499438460975),(1073,292766964148076561),(1074,67077457584181),(1075,140754200461527),(1077,1044961021390258340),(1079,118757189099653),(1084,1121522765549723795),(1085,14496702599),(1092,136901480038575),(1094,56631157776469),(1095,10537279621),(1096,1108004270019092678),(1097,50581897322528),(1099,463901001544704022),(1103,15101239444),(1107,972858890352377924),(1108,1108004270019068111),(1109,136904097587413),(1111,9002984002601856114836),(1112,436884902143926289),(1118,106115489988780),(1119,30240126771220),(1128,35737685082148),(1129,14899429439),(1130,14496997533),(1132,53330676531229),(1141,117110136520868),(1142,136904768659639),(1144,463926292795285545),(1147,35738289086496),(1148,2089249138005804045390101610545156),(1152,1842018980395655174),(1153,53332018757692),(1155,67076383744045),(1156,1117015867253227668),(1158,15101255878),(1160,50581092057133),(1161,391858251249369095),(1163,53332622712861),(1164,46733808115741),(1165,140754200223925),(1166,1121523864859746468),(1168,53332153114644),(1172,1013428127954018461),(1173,15101255828),(1174,815218059786289237),(1177,14161526967),(1178,16711999701),(1179,53332018872340),(1180,140754200363221),(1181,490949539357368328),(1186,54432000286740),(1190,47832447107091),(1195,14315123789751604518916),(1196,14496997523),(1197,123709353427077),(1198,6509797393),(1199,10470162529),(1205,1783478785128718412),(1206,414377898989232157),(1212,463904850171043881),(1213,3837386668332997222408),(1214,116561924366485),(1218,14497259667),(1220,35738289086512),(1224,31131795439656287464644612),(1225,123709488275639),(1231,454896551270432809),(1232,56631157776435),(1233,815218059786330197),(1234,3959857188),(1239,7248240693),(1240,118757189099655),(1241,3837377677627222302761),(1245,240189082819664412155060797484),(1249,945856537599049875),(1250,50583239294981),(1251,1108007568553853107),(1252,35737819324436),(1256,468412297619251205),(1263,123709890871453),(1265,468422194566078471),(1271,50582702825532),(1285,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x267c149827f0d1d 0x1abc04e821f02cf 0x1e435583f709aa 0x9433881c50cf6) (w 0x941f78166804b 0x1eca03cc09d043e 0x1e4357802507de 0x941f7827e80f3)) (q (w 0xfbc3d982d2813b 0xdbc012809d0d1e 0x39a03cc0790ce2 0x1e433d802509c6) (w 0x38c20e8780804b 0x9449a869a80f3 0x27622585be804b 0x15041d483e70781))) (q (q (w 0xd04123830082cf 0xe601c80b482f7 0x165209bc1d5026d 0x4ac0c380d90032) (w 0x9844a6823f0482 0x1caa0e2c21f0e6a 0x87c12f825d0076 0x81e149818283ab)) (q (w 0x4bc26c84210dad 0xa1e02086c884ff 0x82a159c7ed0cf5 0xeac0a842d38b02) (w 0xa74086857682a3 0x65e21d8196821b 0x3ea180c2bb0861 0x19ea07dc3af08ba)))) (q (q (q (w 0x1ea41a042ad855a 0x1ba422c83dc8687 0x16d41e0436f8a9a 0x1444278860e8757) (w 0x29405589130b1e 0x1c342be85190ace 0x87c14f89110af2 0x15e41b3855887bb)) (q (w 0xefa1f3c29f07ba 0x24a433d441d8922 0x34e069867a8863 0x19ea25cc91b0cf5) (w 0xa4c3c140c5818a 0x13560518920897b 0xe761f1839d126d 0x902117c22f0cf5))) (q (q (w 0xb8c0eb80ed091a 0x151408240ed85be 0x21940da815e820b 0x57e14781b905c6) (w 0x19ea09ec13d0cf5 0x93c33d41b58496 0x92e137867a8373 0x19ea127c6b90cf5)) (q (w 0xa9433d424d849a 0xa3e155867a84df 0x19ea066c0cd0cf5 0x92433d425184a2) (w 0x33e067867a8493 0x19ea05cc0b90cf5 0x32433d40c18182 0x35606a867a8193))))) (q (q (q (q (w 0x19ea152c5490cf5 0x50433d42ab8a8e 0x8ae115867a8283 0x19ea15bc239056d) (w 0xaa433d422d845a 0x50e0a1867a8553 0x19ea0a3c1470cf5 0x8e40a6414b8296)) (q (w 0x12363ad867a829b 0x19ea26fc7e70cf5 0x1dcc33d44e38e76 0xabe157867a89cf) (w 0x19ea010c0210cf5 0x1ddc33d44fd8f86 0x142633a867a8a0f 0x19ea285c7cf0cf5))) (q (q (w 0x2f433d45238f82 0x149e3c9867a817b 0x19ea294c6430cf5 0x20f433d453d900a) (w 0xac6158867a8a87 0x19ea2a3c6d10cf5 0x1b3433d45498fee 0x1566475867a8a97)) (q (w 0x19ea2aec6f30cf5 0x3e433d455f923a 0x15864ac867a81f3 0x19ea2b6c92d0cf5) (w 0x268c33d44a7894e 0x996132867a8aef 0x19ea0fec1fd0cf5 0xb1c33d4225844a)))) (q (q (q (w 0x1626376867a858f 0x19ea1b5c36b0cf5 0x1b8c33d44418882 0x39e073867a8b2f) (w 0x21a04dc09b0cf5 0x5d433d40878472 0x8e61bc867a82eb 0x19ea1bcc3c70cf5)) (q (w 0x32c33d42d985b2 0xf1e1e9867a8197 0x19ea173c2e70cf5 0x10d433d43d3886e) (w 0x9ee13d867a886b 0x19ea21bc7fd0cf5 0x49c38e459b91aa 0x167624e84a10556))) (q (q (w 0xf722d1c42f0e79 0xf9c23543dd8852 0xf7621483dd089a 0xaa611682a904a1) (w 0xf941d485450755 0xf9614484c48757 0xf9e339804f0b29 0x131629285330371)) (q (w 0x13d2247c48f0ccd 0xeb441d434f869e 0x1b7418081aa8b57 0x240a0d5c0b103aa) (w 0x108425e829301fa 0x77c0f1873481fb 0x31c45f865e83c7 0x8bc2bd45bb8146)))))) (q (q (q (q (q (w 0x1bc0a384a48af7 0x2241a9835703a2 0xd3a037c2ab0106 0x69c4d289af025e) (w 0x13e40a384a08107 0xd3e12984a083a3 0x218a1a9c2930981 0xfa4015435787ca)) (q (w 0xc6c1b489168983 0x10a42bc856708e2 0x10361b4840c8637 0x159e2a683eb0115) (w 0x2b22dfc0a301c9 0xec41f145c58066 0xec1e545db8aaa 0x24440d5403b8e6a))) (q (q (w 0x6ae14984bd043e 0x4222f6c51b1221 0x42619e802906b2 0xd0a19ec30b06bd) (w 0xd7a0ccc4590332 0x15b21a1c33106ce 0x13a1acc42f0a3e 0xaf4310404f89b6)) (q (w 0x23c00b83cb0ba6 0x1eea002c21f000a 0xcfc12d8017874e 0x17ac08c8202867f) (w 0x7f60fe86708407 0xa2439c83b70b41 0xd9e210876c86bf 0x43a1d3c0f10fe9)))) (q (q (q (w 0xc0c43541098212 0x1ec08843038682 0x160425c407b88fa 0x68e0d18670876f) (w 0xf4225cc84b05d1 0x1be435783b90686 0x24ac355434389b6 0x3a1e8c6a30192)) (q (w 0x9222e9c3ed0ac2 0x174c35545eb855a 0x177a1e8c6a307a2 0x86433845d3899e) (w 0x18560a186708c1b 0xf4435583ed072d 0x1fc32a43978d46 0x314245846d08d6))) (q (q (w 0x1fe260805701ca 0xf4607280c9001d 0xf4203fc56100fe 0x158403f844906ea) (w 0x16c156895e80ff 0x74c2f440218042 0x9343348363101a 0x205435782ab04ca)) (q (w 0x1a6c11784210aee 0x18403e82d7001e 0x1fc1f4802101be 0x112429989c681bf) (w 0xd0c334846b04ca 0x1954210895d0716 0xcc02b80430d36 0x13403f83e901be))))) (q (q (q (q (w 0x1fe1cb86a30ce2 0x2074098873d0d29 0x15f42b481bd0ce6 0xab4155848b0af2) (w 0x130412481b9050a 0x49c04680b9045e 0x257c06285ea81bf 0x15c06f800e8263)) (q (w 0x63c09380210262 0xe5c351807f0322 0x6e2010c671009a 0x8203fc0b9045e) (w 0x1a0a010c67109b6 0x8635180210976 0xe843a783831049 0x1db41a481bf0776))) (q (q (w 0x28c39e844908d6 0x314066848b0b66 0xb641ce40df872e 0x15d2098c0a30aaa) (w 0x14641d1858707c2 0xefc1dd874f05ea 0x4c432c873d0542 0x122c05186a30066)) (q (w 0x152c1cb80c5019a 0x3740b980988263 0xcc17a80070b62 0x6fc1dd83a3077e) (w 0xeec28c8579001e 0x32405181310eda 0x314066848b0172 0x19c406f85b3072e)))) (q (q (q (w 0x1a6a003c02101c2 0x863af86af0e66 0x122c34d856d0d5d 0x1c07c870109d6) (w 0x22f204cc39708c6 0x862458021050a 0x86404c813d0286 0xe5c003846301f2)) (q (w 0x4f401040998b2e 0x118c07c82190492 0x89206ec0b90a52 0xa3c01040df818a) (w 0x3e410c852901ba 0x3c05c80df08c6 0x26402e8059072e 0x1a8c1db86b3000e))) (q (q (w 0x107c0d7846c800f 0x5e41e689088043 0xdac1aa8249000e 0xa3c16484b88133) (w 0x242206ec09904de 0x1c1e680f90b02 0x167206fc0dd06d6 0x121c28d82ed04a6)) (q (w 0xffc33787970772 0xab414286690d66 0x2642638007073e 0xc35940df81be) (w 0xab4245800701be 0x3a06fc69b0132 0x3844af861300b6 0x15641178099055a))))))) (q (q (q (q (q (q (w 0x160406f83b50022 0x2661b586ab01ba 0x26206ec4d10005 0xabc16440df8b66) (w 0x1aca07cc58105ce 0x135404c40938126 0x1aa2098c00701be 0x37c07c81310806)) (q (w 0xb1206fc00706d6 0xe7c04c80c50146 0x19c207cc007005a 0x3e40e6405980b2) (w 0x1c04c80c50146 0x257443d864a81f3 0xf341b583f90d26 0x3342a580070dbe))) (q (q (w 0x1ac2003c0f90132 0x37c0038099804a 0x37e2768670800f 0x3e61cf87dd000d) (w 0x19a2098c2790ce1 0x3e607c85810416 0x1a9c33285670331 0x1c01280af0802)) (q (w 0xfbc39b86710b02 0x1a92057c0f90d46 0x153413480af06de 0x3e435183ef0b02) (w 0x1e3c1698662815f 0x19c20a1c7a3043e 0x188c057814304fe 0x1cdc13488670aca)))) (q (q (q (w 0xfbc00380250b02 0x2be07c86a30a9a 0x3e61f7802510f1 0x1a6a0a1c5810fdd) (w 0x13a433540af815e 0x1cdc49c86830ce2 0x9435885810dde 0x5ce057854107ea)) (q (w 0x5e614f84290af9 0x2bc0b981430d45 0x50e0cf8670815f 0x18fa09bc1370e69) (w 0xf2c01d81738032 0x194c016864a8333 0x123c08c819f8c9a 0x14942a78509019a))) (q (q (w 0x15c24c804104da 0x3416b81c10456 0x73601686a280af 0x11242cf41d38d66) (w 0x147424086b500de 0xc3c3eb84b10d2a 0x1a4433c869701ee 0x12c37b815303a6)) (q (w 0x123c08c819f00e6 0x15c0708145019a 0x343e381c1063a 0x732004c22b0012) (w 0x1a6c1fb86b307da 0x242a580e507e6 0x9b429285068013 0x8ac24c8041040a))))) (q (q (q (q (w 0x814262824e801b 0x34007824b0046 0x3142cb83d31386 0x46433040098012) (w 0x142c16386450c9e 0x38402d8023098a 0x1aaa011c0090192 0x31433440098012)) (q (w 0x474334404b823a 0x270c00740578012 0x3841e98057001a 0x2601180090096) (w 0x2b2006c0730221 0x3ea011c1d50076 0x3440bd404b8ad6 0x16e19d810480af))) (q (q (w 0x41a037c2a5086d 0x10841ef40738a1e 0x34611a8534815b 0x19c207bc12d0b6d) (w 0x4f433840fb8422 0x41e10b8670820b 0x19c2088c4eb0ce1 0x1394338411989c2)) (q (w 0x51610d8670827b 0x19c20bdc2090ce1 0x174338405f80be 0x5060a0867080bb) (w 0x19c20b5c16b0ce1 0x5c4338416d82da 0x4fe09f867082e3 0x19c20b7c16f0ce1)))) (q (q (q (w 0x684338419b8336 0x5f60c0817c833f 0x5320a7c181029d 0x604030414d8302) (w 0xba413e82b680c3 0x17c070418185d6 0x70601a86e08343 0x1b5c481823d0e9d)) (q (w 0x17f20e6c2f30842 0x6360c8818d0e5e 0x3a104c741035d 0x942105c05d0626) (w 0x2bc3464211854a 0x5ec0d84217804a 0x1084092421981f6 0x2861f580a08437))) (q (q (w 0xd940e480270299 0x1744ad4027894a 0x3a424c800e829b 0x3a402c800e844b) (w 0x1eb43828718845f 0x8f602c80e8846b 0x1412125c16f04cd 0x11c08b424d89ae)) (q (w 0xc1427e404787b6 0x3240a08248822f 0x94e02188908193 0x5f2105c1710415) (w 0x8cc189826b03d6 0x3a402c871a82fb 0x5fc0a141eb81ca 0xa0c0cf417f8346)))))) (q (q (q (q (q (w 0x23e20cfc26704da 0x87c0ae89c9092e 0xae1fa802a84cb 0x1fe442e81370129) (w 0x87c0c1803b05ba 0x136c0c74095857a 0x7400d81e0826f 0x1c3414580f68037)) (q (w 0xa2c2d0401d83c2 0x60e12b833e81ef 0x12520cfc19f0285 0x68a12bc4f3026a) (w 0x5ac02081b1020a 0x4f40b6822882d7 0x14c10084c282db 0x5ae0b5819a8453))) (q (q (w 0x8ba134c3f30865 0x8be1f98985029a 0x9be146845b0681 0x8c4026881f041d) (w 0x8940fa884b12b6 0x9ba0fac98505d2 0xfcc107c269057e 0x4fc27c840e8463)) (q (w 0x9e602e800e84df 0x9fe119827d80b2 0x6aa141c16f06f1 0x68a0d5c3370842) (w 0x28c084428d80be 0xa448183bf050a 0x68a014c42105da 0xaa40bd816b04f2)))) (q (q (q (w 0x1fc08880c5058e 0x66a084c6150556 0x2064235415382a6 0x1ab20b5c9450706) (w 0x119c488417b81fa 0x13c4092415f82be 0x4e40af803e84f3 0x27243908019043e)) (q (w 0x1dd4176834e8273 0x105a147c42f02bf 0x82c0cf42ad823a 0x46424381e902e2) (w 0xabe1ca83408417 0x2d40cc83010b49 0xafe00282b78032 0x1c844e48139026a))) (q (q (w 0x15a43cb413587ba 0x1f5412842c58516 0x20744e240cf819e 0x8963d6822484a3) (w 0x161a009c25b0025 0x20c431781db009e 0xd7c10d81290486 0x1d7c1dc80db066e)) (q (w 0x10843c180b10152 0xd34191404f8526 0xcdc10d8903092e 0x255a054c293043e) (w 0x185c48140b18602 0x103423842438842 0x70212dc41f08da 0x1de409b87311416))))) (q (q (q (q (w 0xb1439884970ce6 0x4de2108a0b043e 0x164c2e8830902ad 0x146c2b4862f0c6e) (w 0x10842bc82430ebe 0x108423983668383 0xb2405383e68593 0x172c31b85f50546)) (q (w 0x62c09d85cf0ba2 0x4ee0e0827303ce 0x15a424881571001 0x15e4481857d0a36) (w 0x10741b341c18842 0x23c13042c98842 0xe640594227844e 0x124420940b38546))) (q (q (w 0x11c41b48209035e 0x89c05981030846 0x9cc0f3818b0592 0x4dc09d82f90382) (w 0x11c2059c42104a2 0x40e19380530242 0x17fc2c585c3014e 0x6440ad82c10bf2)) (q (w 0x240c2be81bd0316 0x69c21082510e7a 0x170c08140a7834a 0x64436082c10bfe) (w 0x29c0dd82a1037e 0x2cc0d281a70842 0x1cc433940a789b6 0x2ce2108735058a)))) (q (q (q (w 0x96a09bc21f092d 0x179c317824305b6 0x4ee21087390b26 0x2cc0eb80a91001) (w 0x108440a8a0b058a 0x20540fb813a82b7 0x11341c2413b8842 0x1784009809d0be6)) (q (w 0xe2414482bd030e 0x1b2c10084091162 0x6643904013823e 0x181c30f418b9392) (w 0x47414c831a8323 0x66415f89c88333 0x20944d741a58e42 0x16b430441a7834e))) (q (q (w 0xfa406688ae835f 0x1a2a0dec2a50752 0xa4c0f641bf896a 0xcbc18585da8383) (w 0x92a0f3c04d04fa 0x108423841ed859a 0x1dc1fd83408413 0x51403580890042)) (q (w 0xe0c232865500be 0xf3410483810716 0xe2c1c180ac8043 0x1a6c010846f08da) (w 0xde01b832c8043 0x84035c51f0cd1 0x7b438d40218d36 0x1c6a044c1e701c2)))))))) (q (q (q (q (q (q (q (w 0x384056c0a30b8a 0x454078827d028b 0x22434180230572 0x512011c449079a) (w 0x44407e408980be 0x195404484430df2 0x164207ec467023e 0x68c07081270146)) (q (w 0x1abc1978111009a 0x183401181cd06da 0x119c23480fd0d1e 0xe0c04486548047) (w 0x8c210846b0716 0x9f407040218042 0xefc00d858a8047 0xec0f881d50b5e))) (q (q (w 0x1a6a044c731043e 0x8634d806b0042 0x1a0c3ac85510415 0x6aa07ec0210ac6) (w 0x22208ac0fd079a 0x5b415382e50572 0x154430684870842 0xf342b1868f0eb2)) (q (w 0x1ee079807a828b 0x45407e81450041 0x2622010c69b00d6 0x13e0e6813b009e) (w 0x11241f182c31265 0xe2c18a846b0616 0x3f6341855500a6 0x4562aa817d001d)))) (q (q (q (w 0x184c051816b0159 0x3f432a888f022a 0x2b621086830d62 0x384189804d106d) (w 0x7a4093871b001e 0x137427c81490942 0x1abc05685cd090e 0x1a0c23181cd0052)) (q (w 0x1ac010804f0d1e 0xaf415d80a88053 0x2ca027c3cd0112 0xf3409b815b014e) (w 0x84210804f1416 0x3cc23e40298052 0x22613e80e8809f 0x14941bb40a781f2))) (q (q (w 0xf3422280c7078a 0xe9c00740a98752 0x22a427d80570a56 0x111406382ef078a) (w 0x2a42a883a9079a 0x10a433384110153 0x127a056c4210d32 0xfbc05340b38232)) (q (w 0x38606f86d4814f 0x2b2079c2050e7d 0x2a433340a7814e 0x31c33240a98d32) (w 0x3e60638662815b 0x3e4077c45f01dd 0x212417680ad0956 0x1a6c01288ab02ce))))) (q (q (q (q (w 0x104421084290152 0x223c00740a7814e 0x3bc35240a98c26 0x159c3d58340815b) (w 0x1aaa077c0a10afe 0x104407740f9814e 0x2b2077c0f907d6 0xbb401286a70956)) (q (w 0x1a4c455816701c2 0xd041ca83c2815b 0x286050857f0ace 0x1982056c0ad07de) (w 0x104405040e1885e 0x3bc05680e107de 0xcaa050c0a70822 0x29e1d7808b0a5a))) (q (q (w 0x1a22050c0a10d65 0x1a6a056c6850842 0x1cc08540e18842 0x1ce05f80f10b52) (w 0x2fe22984570755 0xfb411e814d0e25 0xa2c14e85e081df 0x39405d827c81f3)) (q (w 0xc5c40440bb81d2 0x1741ad830681fb 0x42e09f81a30942 0x4562a883a90db5) (w 0x4661bb83b100f1 0xc6209dc0a30979 0x12b4153413f87da 0x51624384dd0426)))) (q (q (q (w 0x115c05f84390681 0x52615c8046817f 0x24343d3819d06e5 0x2fe05f809e829b) (w 0x6b407d84f90215 0x42e057868e81f7 0x22a41a0813b115d 0xfbc2a683a90a82)) (q (w 0x195209dc2ff0216 0x8ec05183610232 0x9434d82930f06 0x4ec08583ef0a9a) (w 0xfbc2bf814c8233 0x16fc25e413b85fe 0x2bc1f7813b0d12 0x28605086b30232))) (q (q (w 0x2ce24385450165 0x212a08cc4f900d9 0x99c172821d00f6 0x9fc0cf407b859a) (w 0x154c09e817104da 0x31c3ae8022829b 0x23dc0ff82e28047 0xa4441785f30526)) (q (w 0x56e226844b0852 0x3aa0b3c71501c9 0x25ea0b5c87b0e2a 0x65c03c417189a6) (w 0xcec1bf85b90a8a 0x31c0c983f30e4e 0x17c1fa816a80f3 0x1a2a0b5c69b0caa)))))) (q (q (q (q (q (w 0x2444121417d815e 0x2444808637066e 0x246149839f043e 0x4a4412844d1119) (w 0x36c11b821b104e 0x4a63948293073e 0x83a0cec53f0dd5 0x264359419f87e2)) (q (w 0x6ae08586b28133 0x245c277815b0765 0x47c334852f02f2 0x5ac1fa81eb0f16) (w 0x150406f86830022 0x28435181ab0d66 0x1a6c35980df11da 0x5ae476868282b7))) (q (q (w 0x4dc14d85d7030d 0x5741498735057a 0x7362328624835b 0x35c06c81ad00a9) (w 0x94358821f112e 0xa4c05086a30d66 0x1aba0d6c1ab02b6 0x6b40b584e9096a)) (q (w 0x1a6c1fa84d30526 0x940ad81ab0d62 0x36402a415b8d66 0x27417d40d981ae) (w 0x16ac007416b84be 0x112c226861c835b 0x79e09886aa83ab 0x1aac359857f033d)))) (q (q (q (w 0x27220adc69b02b6 0x9408586b10122 0x28435184210d66 0x814135409182b6) (w 0xbb4277849d0a72 0xa4c2108775024a 0xed401280fb0a7e 0x6ac341854f01be)) (q (w 0x1abc359809102b6 0x56c0d5829303e6 0x941bd817a8123 0x10841cf87330d66) (w 0x56c0d580a10d46 0x3ec094809081f7 0x1a8c0ad84210356 0x1acc0f380918142))) (q (q (w 0x11fc0ca82ae81f7 0x277a094c3f70afe 0x14c419581290c16 0xfdc32d855b0a5a) (w 0x1a8c0ad86cf015e 0x28404886ab0afe 0x2be359853f09d2 0x85c057840102f9)) (q (w 0x2be07d815b0d66 0xe7c1c685d904ca 0x284351815b01f6 0x26cc1bd40998132) (w 0x3ec2bf8565098e 0xfdc0ad80af0526 0x28604886ab0d66 0x264341819d0d5d))))) (q (q (q (q (w 0x1acc04886ab0afe 0xa4c05084d31366 0x2460ad80fb015e 0x26604880290d35) (w 0x28607b876708f1 0x1a8a057c04d0679 0x24434d86ab0052 0x16e02d83408053)) (q (w 0x5b412381b10096 0x1544038848704de 0x3de1ca837c8097 0x3ee38681bb03c1) (w 0x145c28c87110ced 0x24440868133068e 0x58c07d86dd01ae 0x244267830f043e))) (q (q (w 0x163c10140fb853a 0x1fe447b82dd00aa 0x1c8400c88f90306 0x87c0b1885d1392) (w 0xa4c04884cf0006 0x1d7c1a381cc8253 0xc18786c70f76 0x2682099c091099e)) (q (w 0x1e0c120815b839a 0x2442678003061e 0x14440ad80da82f7 0x133c001830f02e6) (w 0x4cc0bd808f0122 0x10944f7832882fb 0xf540864183870e 0x3ee187821f01f6)))) (q (q (q (w 0xc8c30f83a50855 0x182418780910006 0xa7c081410d8bce 0x10940c18329065e) (w 0x17942e1810d070e 0x40e187809109b6 0x209431a83450321 0x26bc1a383fd0106)) (q (w 0x24426d800308f2 0x13fc3194083861e 0xccc1a3863d0af2 0x136c041810d0bce) (w 0x2642041c30f0122 0x12ac3ec899f05ee 0x10942e340838106 0x241a0c8c2cf021b))) (q (q (w 0x112c19041958bda 0x160c21f8180833b 0x160c11841818c1a 0x1ac428a86a2833f) (w 0x3bc07241ab8d56 0xfcc33f40ef87da 0x5360a686828377 0xda0e6c7590121)) (q (w 0x641a5847b0622 0x71436e80a3000a 0x4ac14989c9012a 0x73410f83f30d5e) (w 0x1aac016869b029a 0x1a3a002c0910356 0x244016869b033e 0x160d586ab000a))))))) (q (q (q (q (q (q (w 0xf1407183ad04f9 0xd4c2be80a30822 0x4414980b309de 0x2441f98545005a) (w 0xde0d586ab000a 0x25613781810d1d 0x28c06388bf0cb5 0x1aac01b80948167)) (q (w 0x1aac016869b000a 0x12ca002c0910356 0xf343558005045e 0x4d4002c0910356) (w 0x5341da84a9006f 0x19a402586a2812b 0x12a400280950332 0x4ac0d280048097))) (q (q (w 0xed4254804b0d5e 0x902025c14d043e 0x257a04ac23f02e6 0x49c09e860d051a) (w 0x3fc214829f01b6 0x12a4002804b0d1e 0x1a8c1f481ea81b7 0x4d406d8668826b)) (q (w 0x17c08381a281b7 0x169c2ea803880bf 0x8fc00c803e8073 0x11e201fc21f0482) (w 0xfc4b582c1084a 0x3641e5877903b6 0x90400c80390bf6 0x141ee821f047e)))) (q (q (q (w 0xe2c02883308033 0x146025868e8073 0xae4008815304b9 0x87c09e860d05ca) (w 0x12c06d8019050a 0x53402884a9076a 0x12e1f480ba8033 0x1a8c36781eb0cd1)) (q (w 0x2442ab83f90d36 0x64254800508c6 0x6425480050042 0xdc34640198122) (w 0x43413c40378032 0x113422585e70be6 0x62c01f82bb030e 0x217409c812b0526))) (q (q (w 0xdc34783dd043e 0x9d40f24037876a 0x5840ee81d903c6 0x6c4534051843e) (w 0x20042f287f90b2a 0x38c42080a08177 0x3ec18780510176 0xfcc20d80b302c6)) (q (w 0x3ec09440a18122 0x1aac00280190142 0x643584037806e 0x36400b80548143) (w 0x5e04884cf02c6 0x6c0d080390ca9 0x3e4042861b0236 0xc3c02880fb002e))))) (q (q (q (q (w 0x28416b821f099e 0xdc04883dd076a 0xde11786aa802f 0x40200bc6a3002e) (w 0x15e435a87bb0a2e 0x70421481830ebe 0xc3c33e80230cb6 0x106c01b80190d1a)) (q (w 0x14600b80910032 0x140cc80230cc9 0x1b1a002c0190d02 0x8840b2405583aa) (w 0x77c02a8817012a 0x95c16587d90926 0x66414983b50906 0xf40d780b480ab))) (q (q (w 0x60478001006a 0x5f404a815b0329 0x4cc0c1817b0002 0xa4c1da8055061e) (w 0x8c1de40018332 0x640cc80010ae6 0x5c02880050122 0x5c3414001806e)) (q (w 0x1ad40ea86ae800b 0x17c0c1875f0222 0x19a44af8429053e 0x8c00c86b1061e) (w 0x8bc35583b50022 0x2442b18001000a 0x1a6a000c6a30032 0x6400085570126)))) (q (q (q (w 0x111a000c6a30122 0x5e34780058526 0x244000804b0041 0x7ac035869a8033) (w 0x6435583ed01de 0x5c34140018002 0x5c1f48098802f 0x15c00740178d56)) (q (w 0xea412988a90eba 0x25b200cc55509f6 0x1772010c69b0916 0xa2011c69b0916) (w 0x5c1e680e30032 0x27c22488448033 0x19a408e82910042 0x5c34786ab0032))) (q (q (w 0xb8c0eb829a8033 0x438a803305be 0xa4401182910146 0x28c11a8669023a) (w 0x5c34786ab0032 0xfa41e68028802f 0x664958017802e 0xfb425b82af08ed)) (q (w 0xd0421e8459121a 0x30c007813f014e 0x5c1f68019016e 0x8635d80008033) (w 0x1a6a011c4470d05 0xa4401189930a3e 0x5c1f680190cd2 0x1a1405f81be8047)))))) (q (q (q (q (q (w 0x196c00081c10a3e 0x155404580230032 0x234a00cc01707da 0x10c0078979012e) (w 0x3a407287ad0d1a 0x8c1f6867d0a2a 0x5c22c890d0002 0x404884db0032)) (q (w 0x143414f811a802f 0xa42da85450c52 0x11c22c845f08ba 0xfa40144019879a) (w 0x1abc00c83ed0047 0x1ac44bc81b70572 0x1a0c10f8001079a 0x3c03980608033))) (q (q (w 0x178a014c057048e 0xa433486af053e 0x38c1a088af0a8a 0x400b84fb1152) (w 0xea417787150aa2 0xa604c83e90032 0x154427d80fd0681 0xa601486aa8067)) (q (w 0x116401985830619 0x5c00c802907da 0x8c11240198d06 0x1b6449982330db6) (w 0xf3400c8555059a 0x24400084db002e 0x660cf86aa802f 0x2343c48031001d)))) (q (q (q (w 0x184c0cc8669056e 0x1b74326869d024e 0xa4c4e484090bc6 0xed400b86870b76) (w 0x24ea011c001026e 0x5ac0c281250692 0x179c2268779021a 0xaf415d803f02e6)) (q (w 0xa4c4e488d10332 0x87c2e48137040e 0xed4011868f0002 0xbdc20285c08047) (w 0x18ac12285210446 0xa6000812f133e 0x12011c0230d05 0x227a002c6ab07e6))) (q (q (w 0x8c35580050166 0x191c43d8166800b 0x19f421f86590042 0x8c35583f3000a) (w 0xf2c01d8094800b 0x5c3514023843e 0x207401c85e88063 0x35c30d801d0036)) (q (w 0x87c14580f9010a 0x69a00dc001026e 0x20042268479084a 0x364011803f013a) (w 0x7600081370036 0x484419840b0321 0x75c2de818f00a6 0x1cd409685990b0e))))) (q (q (q (q (w 0x740aa8157129a 0x76000821f0b92 0x4bc2f181570035 0x11aa00dc21f0002) (w 0x13d41a48183079e 0x166433986370ef2 0x5e405280ab08f2 0x7445f8429053e)) (q (w 0x87c2e481370036 0xed416b80310002 0x3a002c0050032 0x1434140199362) (w 0xc4001869a800b 0x6c2002c091000a 0xe4c20c8205009e 0x34007401b80ee))) (q (q (w 0xc940348067040a 0x73a006c75d01ea 0x11842da81230792 0x8e1c88078803b) (w 0x1aac14984090ca9 0x91c00e40338002 0x1e02006c00d0a8a 0x6c03b844f08a2)) (q (w 0x5c3ae800d0726 0xcc002800d818e 0x5c01486ae802f 0x24401882930006) (w 0xd4432840178cd2 0xb7410081f70106 0x1040d982710572 0x14ec18f80870086)))) (q (q (q (w 0xf1400780230a62 0x65c0a883050b6a 0x1406381930876 0xa4c018800105ae) (w 0x19a42a2801707e6 0x2441f9824d0d5e 0xcba00bc0170002 0xe2c02981450c06)) (q (w 0x4002868f0caa 0x3435580170062 0x7e40b4400d800a 0x6742fb8749062a) (w 0xdc41c5805305e2 0x1412a86490d16 0xa200dc0010062 0xc357807b050a))) (q (q (w 0x6c00280910062 0x624123401b802e 0x760348215021e 0x1b2011c0170d1d) (w 0x634172804d003a 0x4bc01489a5050a 0x5c001821d0d5e 0x40488031018e)) (q (w 0x6c011800500fa 0x36334800d0d56 0x67c32d401b887e 0x3600d8017001a) (w 0x16644cf82fd13c5 0x181405580a50442 0xce430780ed0dce 0x109c14a840b03ee))))))))) (q (q (q (q (q (q (q (w 0xab4148811d0e46 0x1aac00680010006 0x40a00bc0910062 0x4018830f02b2) (w 0x1abc20786b08037 0x49c0bc84ef003b 0x1c2c28b801b04c6 0x10a424d819508f2)) (q (w 0x5c000800d053e 0x14dc01340178d56 0x16d421c84f70782 0x15141f980010682) (w 0x7dc041801c8037 0x81416e81b309f2 0xc00880050572 0x5c1f984b50d5e))) (q (q (w 0x2440008031053e 0x6ec00d858d001a 0x8432a86af0736 0xa7c00b83f3096a) (w 0x18a200dc00d0002 0x1ad4196852105da 0xc400b83f3061e 0x7d2010c00d053e)) (q (w 0x84358801d0232 0x3a4134804d0892 0x1434780110b06 0x5c1f984b50006) (w 0x4018800d053e 0x1a2a002c01b0122 0xfcc25a8005033e 0x4006829f002e)))) (q (q (q (w 0xc4001869b0036 0x404884db0122 0x1dc00f82d48003 0xc5c1ae800e800b) (w 0xad2006c55105de 0x4088810902ea 0x148c12481b9045a 0x430a82ab019a)) (q (w 0x16d200bc001000e 0xbbc007800b001a 0x45c27e83e90752 0x42bd400b8002) (w 0x6e16884be801b 0x151c29385310091 0x121c1f9843b0f0e 0x4017401f8002))) (q (q (w 0x116c22a805a8043 0x2f400c86548047 0x406683e9022e 0x274405840198d46) (w 0xdc410083d7052e 0x19a400c88b10812 0x1c34784890332 0x1a8a00cc00109b6)) (q (w 0x9e00086690862 0x3fc22d80050ca9 0xe3c0038255004e 0x1600082390682) (w 0x8a4358800b0d45 0x1aac1f981c7000a 0x1c34780cd0032 0xf940c1400b8002))))) (q (q (q (q (w 0x13fc31c863d0be2 0x113422585df057a 0x5742f7830f0f92 0x136c009401989b6) (w 0x144c0bb801a804f 0xbb40068503001e 0xaa4251820d0362 0x442c286550efa)) (q (w 0x1c06683b50556 0x426e8435090e 0x6435880270cd2 0x136c00584630332) (w 0x5c00080070d1e 0xae42c686548033 0x136c114830f0bbe 0x19a420882588037))) (q (q (w 0x1404277801f08ee 0x1ac400e84dd0046 0xe3c1da84890022 0x3341f981c70682) (w 0xd0400d80010472 0x8e406683f3038e 0x4003868f0002 0x5c00580190d56)) (q (w 0x14c10081708017 0x18e43088470802f 0x1d8c269862d09fe 0x2c3594019861e) (w 0x441e3400b8d06 0x2c00dc001076a 0x50c0e184988017 0x76088816f0336)))) (q (q (q (w 0x39a006c00d0151 0x10ec037401f8002 0xac00540238002 0x1740bf400b8002) (w 0xa640af4027801e 0x2a2014c69b0cd2 0x8ec0628655017a 0x2c0cc80e10cd2)) (q (w 0x1a3a015c6a30002 0xac017c001000e 0x42424580288057 0x400586150222) (w 0xa4216869a8053 0x62014c02b0016 0x66210888d089a 0xa601780290d65))) (q (q (w 0x9da015c00b0d35 0x11240d18143008a 0x19a4013891700b2 0xaac30a810900fe) (w 0xa401284e9000e 0x112408940318002 0x3c4273888d00ea 0x406280a90b12)) (q (w 0x236415e80188067 0x19540198669023a 0x42c3588031002e 0x1a8c012802b0556) (w 0x401484e901ce 0x42cd40178d06 0xa600081b48033 0x93a018c0010371)))))) (q (q (q (q (q (w 0x412440338002 0xde00080d2806b 0x30201cc0010171 0x406a403b8002) (w 0xfe00082a4807b 0x8aa020c0010555 0x411640458002 0x1260008146808f)) (q (w 0x1232025c0010295 0x426f404d8002 0x14600084e2809f 0x148a029c00109cd) (w 0x415940558002 0x176000853c80b7 0xac202fc0010a85 0x42a440618002))) (q (q (w 0x1a6000855c80cf 0x1582035c0010abd 0x4285406d8002 0x1ce00084a680df) (w 0xb1a03ac0010aed 0x42d940778002 0x1ee000844080f3 0x32a03ec0010135)) (q (w 0x41e340838002 0x21e00083d2810b 0x9ea045c0010471 0x425d408d8002) (w 0x24600080c4811f 0x742049c0010199 0x426240958002 0x2660008614812f)))) (q (q (q (w 0x502003c001000d 0x4004409b8002 0x27600081048013 0x42203fc00100fd) (w 0x40fe409f8002 0x29600080c88143 0xa0a053c0010421 0x406740a98002)) (q (w 0x600081bc8157 0x2c604c828f0cc1 0x1640a183ed0f35 0x264020807f004e) (w 0xa14058813103a6 0x68c10c80470052 0x27c03f802700b2 0x26425480170082))) (q (q (w 0x1aaa013c02b0222 0x5242e94017802e 0x12a448684590616 0xa609d86b307da) (w 0x1aca023c0810d65 0x1214023c04707ee 0x9c00b80290016 0x7bc0258302804f)) (q (w 0x13741f6845909f6 0x9c358855100e2 0xac01686a3002e 0x11c00b4027802e) (w 0x3a00bc683004e 0x264020807300fe 0x28404c801d002e 0xa64334401d802e))))) (q (q (q (q (w 0x14415c809105be 0x155400480410066 0x3743594027802e 0x7400b807d0d62) (w 0x1a8a00ec00b0d36 0xd6a013c01d004e 0x254027897d0386 0x222410280510092)) (q (w 0x11400580410fd2 0x13a400b854f00fa 0xa142d14027804e 0x184051804d0cb6) (w 0x1bc07980510092 0x743518555011e 0x9c00b80410056 0x1a1c00b87b1003b))) (q (q (w 0x1940284029804e 0x5c00e854f0082 0x2c3428029015a 0x153c38b857f004e) (w 0x740d48017003a 0x20c075400b802e 0x24c1d4803f1076 0xc200bc00b07d2)) (q (w 0x7601f803d0136 0x74007803b00a1 0x155401f80450152 0x9e142805a803b) (w 0xd4140809d0361 0x294007803900ce 0x14c1ac86608053 0xcc35280a90052)))) (q (q (q (w 0xa6005855500de 0x21c30980d1001d 0x1bc0198091111e 0x213c330400f8aaa) (w 0xb84100864f001e 0x155401982b90052 0xbcc04640098012 0x9e0138774801f)) (q (w 0xa61f6806d0111 0x2ac05381c9029d 0x2c01b803f021e 0x1aba015c05d0a76) (w 0x216c42a402d8016 0xc608f823b0e4a 0x5c01881a10c99 0x1d4249869b0126))) (q (q (w 0xc601684c90906 0xfb400cc0190cd1 0x1a6c35183590067 0xb401886ab045e) (w 0x5c007869a8063 0xc4350802d0996 0x3c01486aa801f 0x1b9a007c0310d42)) (q (w 0xc620a810d06ae 0xc423688931375 0x20d4257885b0712 0xc608f84c90906) (w 0xe0c30e81d50c01 0x120c2498031002a 0x8435540158992 0x3c001869b002a))))))) (q (q (q (q (q (w 0x1acc341802d0992 0x5600e86a2801f 0x1a8c01480750011 0xb5c35780150d36) (w 0x4404240098016 0x1a6c2b88002802b 0x3c25480090036 0x1aaa004c6b30016)) (q (w 0x1a6c03a83590066 0x2c35186af002e 0x19a40b68076801f 0x15401086ab0332) (w 0x1a6c0088079012e 0x15ba004c0090d62 0x1acc00780090016 0xed4008806a8013))) (q (q (w 0x384005870e801f 0x1aac06f800f0d36 0x7c35180090262 0x26017800901be) (w 0x104411d886f0ca9 0xea41f480691076 0x1952007c00b007e 0x6640098669001a)) (q (w 0x1364355800f0d46 0x2c00486830d5e 0x44042802f00f2 0x20ec0218286801b) (w 0x3e005803f035a 0x46004800b0055 0x12006c00d0d35 0x435986b10452)))) (q (q (q (w 0x1a0c351813b022a 0x3c18f40018012 0x116c02980570a06 0x8c23b80110a62) (w 0x22c07b83f30876 0x7ec4378780800b 0x19a4031865507e6 0x17c47886b1000a)) (q (w 0x2c00486af07e6 0x1a6c03c86830002 0x5434d4001801a 0xed4000c02f0002) (w 0x1aac37c808c800b 0x435986af09ae 0x38a006c00b0012 0xfb4048890d015e))) (q (q (w 0x3e00580010d5e 0xbcc00789190cd1 0x1a8c00580010d5e 0x1acc35784d70006) (w 0x1a3c00580010012 0x1be40134003801a 0x9435884cd01c2 0x2c00080090d5e)) (q (w 0x10442034005800a 0x15fc1f5847507b2 0x1164000856701ee 0x1a0c0ae81cb0616) (w 0x1aac1f5857f00f6 0x9435886af000a 0x16001800b0012 0x1435783350d45))))) (q (w 0x1a8a004c00b0002 0x10bc00c4005800a 0x2400183f70e52 0x1c002802d0002) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h62 h63 h64 h75 h76 h79 h80 h92 h100 h120 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1199,(R u37 Z2287 37),Z3612⟩,⟨(R Z375 u136 136),(R u85 Z1487 85),Z2488,Z4058⟩,⟨Z677,Z1756,(R u120 Z2838 120),Z677⟩,⟨Z989,Z2011,(R u120 Z3308 120),Z989⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1242 57),(R u62 Z2341 62),Z3755⟩,⟨(R Z455 u75 75),(R u62 Z1520 62),Z2590,Z4130⟩,⟨(R (R Z798 u12 12) u15 15),(R (R Z1814 u97 97) u100 100),(R u57 Z2928 57),(R (R Z798 u12 12) u15 15)⟩,⟨(R Z1040 u92 92),(R u57 Z2070 57),Z3376,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2376 u126 126),Z3866⟩,⟨Z495,(R (R Z1577 u15 15) u63 63),Z2644,Z495⟩,⟨Z923,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2975 121),Z923⟩,⟨(R u85 Z1103 85),Z2164,Z3471,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z190 u100 100),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2429 u127 127),Z3952⟩,⟨(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2677,(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92)⟩,⟨Z954,(R u101 Z1940 101),(R Z3102 u92 92),Z954⟩,⟨(R u21 Z1143 21),(R Z2221 u75 75),Z3521,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u120 Z1215 120),(R u101 Z2311 101),Z3641⟩,⟨(R Z404 u80 80),(R u62 Z1504 62),Z2541,Z4070⟩,⟨(R Z718 u80 80),(R (R Z1761 u97 97) u100 100),(R u120 Z2889 120),(R Z718 u80 80)⟩,⟨Z1001,Z2026,Z3318,Z1001⟩⟩,⟨⟨(R u65 Z68 65),(R Z1256 u17 17),(R u62 Z2345 62),Z3769⟩,⟨Z469,Z1532,Z2594,Z4138⟩,⟨Z894,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u121 Z2933 121),Z894⟩,⟨(R u21 Z1050 21),(R u121 Z2093 121),Z3417,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1335 u92 92),Z2382,Z3903⟩,⟨(R u76 Z499 76),(R u79 Z1582 79),Z2649,(R u76 Z499 76)⟩,⟨Z928,(R u37 Z1908 37),(R u121 Z2982 121),Z928⟩,⟨(R u85 Z1108 85),Z2168,Z3489,(R u85 Z1108 85)⟩⟩,⟨⟨Z287,(R Z1389 u92 92),Z2444,(R (R Z3960 u63 63) u127 127)⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92),(R (R Z1657 u80 80) u92 92),(R u120 Z2684 120),(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92)⟩,⟨(R Z962 u17 17),(R u37 Z1960 37),(R u62 (R u57 Z3112 57) 62),(R Z962 u17 17)⟩,⟨(R u85 Z1157 85),(R u76 Z2253 76),Z3545,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z1221 120),Z2329,Z3668⟩,⟨(R u1 Z414 1),Z1512,Z2560,Z4114⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R u36 Z1774 36),(R u120 Z2908 120),(R (R u79 (R Z771 u75 75) 79) u80 80)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2046,Z3322,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z87,(R u121 Z1274 121),(R u62 Z2349 62),Z3811⟩,⟨Z479,Z1543,(R (R Z2618 u59 59) u179 179),(R (R Z4153 u63 63) u127 127)⟩,⟨Z899,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u121 Z2937 121),Z899⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2106 121),Z3427,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u36 Z154 36),Z1339,(R (R Z2408 u15 15) u63 63),Z3911⟩,⟨Z503,(R u79 Z1591 79),Z2656,Z503⟩,⟨(R Z933 u81 81),(R u37 Z1915 37),(R u121 Z3039 121),(R Z933 u81 81)⟩,⟨(R u85 Z1112 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3496,(R u85 Z1112 85)⟩⟩,⟨⟨Z300,(R Z1393 u75 75),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z4033 u63 63) u127 127)⟩,⟨(R u79 Z645 79),(R u36 Z1724 36),(R u62 Z2770 62),(R u79 Z645 79)⟩,⟨Z971,(R u37 Z1973 37),(R u62 Z3168 62),Z971⟩,⟨(R u85 Z1169 85),Z2261,Z3557,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1226 120),(R u62 Z2335 62),Z3694⟩,⟨(R u65 Z440 65),(R u62 Z1516 62),(R (R Z2567 u58 58) u178 178),Z4121⟩,⟨Z791,Z1809,(R u57 Z2924 57),Z791⟩,⟨(R Z1036 u92 92),(R u120 Z2053 120),Z3327,(R Z1036 u92 92)⟩⟩,⟨⟨(R u1 Z92 1),Z1288,Z2366,Z3820⟩,⟨(R u76 Z488 76),Z1553,Z2639,(R u76 Z488 76)⟩,⟨(R Z906 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2943 121),(R Z906 u17 17)⟩,⟨(R u21 Z1080 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3446,(R u21 Z1080 21)⟩⟩,⟨⟨(R u76 Z175 76),Z1355,(R u79 Z2415 79),Z3945⟩,⟨Z532,Z1609,(R u36 Z2663 36),Z532⟩,⟨Z943,(R u101 Z1936 101),Z3090,Z943⟩,⟨(R u21 Z1133 21),Z2217,Z3505,(R u21 Z1133 21)⟩⟩,⟨⟨(R u79 Z344 79),(R u21 Z1462 21),(R Z2484 u80 80),Z4047⟩,⟨(R u79 Z657 79),Z1729,(R u120 Z2792 120),(R u79 Z657 79)⟩,⟨Z982,(R u101 Z1995 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z982⟩,⟨Z1188,(R Z2270 u100 100),Z3608,Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1205 u56 56),(R u37 Z2290 37),Z3613⟩,⟨(R Z400 u80 80),(R u85 Z1488 85),(R u57 Z2490 57),(R (R Z4064 u63 63) u127 127)⟩,⟨Z683,Z1757,(R u120 Z2839 120),Z683⟩,⟨Z990,(R u36 Z2016 36),(R u120 Z3310 120),Z990⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1245 57),Z2342,Z3756⟩,⟨Z459,Z1521,Z2591,(R (R Z4132 u63 63) u127 127)⟩,⟨(R (R Z799 u12 12) u15 15),(R u36 Z1819 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z799 u12 12) u15 15)⟩,⟨(R Z1041 u92 92),(R u57 Z2074 57),Z3380,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2378 u126 126),Z3868⟩,⟨(R u76 Z496 76),(R (R Z1578 u15 15) u63 63),Z2645,(R u76 Z496 76)⟩,⟨Z924,Z1905,(R u121 Z2976 121),Z924⟩,⟨(R u85 Z1104 85),Z2165,Z3473,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2435,Z3953⟩,⟨(R (R u76 (R Z613 u75 75) 76) u80 80),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2678 120),(R (R u76 (R Z613 u75 75) 76) u80 80)⟩,⟨Z956,(R u101 Z1941 101),(R Z3103 u92 92),Z956⟩,⟨(R u21 Z1144 21),(R Z2222 u75 75),Z3522,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u120 Z1217 120),(R u101 Z2316 101),Z3661⟩,⟨(R Z405 u80 80),(R u62 Z1507 62),Z2547,Z4071⟩,⟨(R Z719 u80 80),Z1765,(R u120 Z2890 120),(R Z719 u80 80)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u36 Z2029 36),Z3319,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1265 121),(R u62 Z2346 62),Z3773⟩,⟨Z476,Z1537,Z2610,(R (R Z4140 u63 63) u127 127)⟩,⟨Z896,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u121 Z2934 121),Z896⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2096 121),Z3418,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R Z139 u75 75),(R Z1336 u92 92),Z2383,Z3907⟩,⟨(R u76 Z500 76),Z1584,(R u36 Z2650 36),(R u76 Z500 76)⟩,⟨Z929,(R u37 Z1910 37),(R u121 Z3027 121),Z929⟩,⟨(R u85 Z1109 85),Z2169,Z3491,(R u85 Z1109 85)⟩⟩,⟨⟨Z288,(R (R Z1390 u75 75) u92 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4018⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R (R Z1658 u80 80) u92 92),(R u120 Z2686 120),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨Z968,(R u37 Z1961 37),(R u121 Z3150 121),Z968⟩,⟨(R u85 Z1166 85),Z2255,Z3547,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z1223 120),Z2330,Z3670⟩,⟨(R u1 Z417 1),(R u62 Z1513 62),(R (R Z2562 u58 58) u178 178),Z4115⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),Z1782,(R u120 Z2910 120),(R (R u79 (R Z772 u75 75) 79) u80 80)⟩,⟨Z1018,(R u120 Z2047 120),Z3323,Z1018⟩⟩,⟨⟨Z88,(R u121 Z1277 121),Z2356,Z3813⟩,⟨(R Z480 u12 12),(R Z1548 u126 126),(R (R Z2619 u59 59) u179 179),(R (R Z4166 u63 63) u127 127)⟩,⟨Z900,(R u37 Z1873 37),(R u121 Z2938 121),Z900⟩,⟨Z1076,(R Z2112 u97 97),Z3428,Z1076⟩⟩,⟨⟨(R u36 Z160 36),(R Z1340 u92 92),Z2409,Z3915⟩,⟨Z504,(R u79 Z1596 79),(R u36 Z2657 36),Z504⟩,⟨Z936,(R u101 Z1932 101),(R u121 Z3040 121),Z936⟩,⟨Z1129,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3500,Z1129⟩⟩,⟨⟨(R u79 Z331 79),(R u21 Z1449 21),Z2467,Z4034⟩,⟨(R u79 Z647 79),(R u36 Z1726 36),(R u62 Z2771 62),(R u79 Z647 79)⟩,⟨Z972,(R u101 Z1985 101),(R u62 Z3178 62),Z972⟩,⟨(R u85 Z1171 85),(R u76 Z2262 76),Z3559,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 Z1227 120),Z2336,Z3752⟩,⟨(R u65 Z441 65),Z1517,Z2583,(R (R Z4123 u63 63) u127 127)⟩,⟨Z792,Z1811,(R u57 Z2925 57),Z792⟩,⟨(R Z1037 u92 92),(R u120 Z2057 120),Z3328,(R Z1037 u92 92)⟩⟩,⟨⟨(R u1 Z102 1),Z1296,Z2368,Z3823⟩,⟨(R u76 Z489 76),Z1554,Z2641,(R u76 Z489 76)⟩,⟨(R Z908 u17 17),(R u101 Z1889 101),(R u121 Z2944 121),(R Z908 u17 17)⟩,⟨(R u21 Z1081 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3449,(R u21 Z1081 21)⟩⟩,⟨⟨(R u76 Z178 76),Z1358,(R u79 Z2417 79),Z3946⟩,⟨(R (R Z533 u12 12) u15 15),Z1620,(R u36 Z2667 36),(R (R Z533 u12 12) u15 15)⟩,⟨Z944,(R u101 Z1937 101),Z3099,Z944⟩,⟨(R u21 Z1140 21),(R Z2218 u75 75),Z3506,(R u21 Z1140 21)⟩⟩,⟨⟨(R Z349 u69 69),(R Z1470 u157 157),(R Z2485 u80 80),(R (R Z4049 u63 63) u127 127)⟩,⟨(R u79 Z660 79),Z1732,(R (R Z2804 u117 117) u126 126),(R u79 Z660 79)⟩,⟨(R Z983 u81 81),(R u101 Z1996 101),(R (R u62 (R Z3183 u58 58) 62) u190 190),(R Z983 u81 81)⟩,⟨Z1193,Z2276,Z3609,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1206 u56 56),(R Z2299 u173 173),Z3635⟩,⟨(R Z401 u80 80),Z1500,(R (R (R Z2511 u17 17) u33 33) u53 53),Z4068⟩,⟨(R Z695 u142 142),Z1758,(R (R Z2858 u117 117) u127 127),(R Z695 u142 142)⟩,⟨Z992,Z2020,(R (R Z3313 u126 126) u127 127),Z992⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1248 57),(R u62 Z2343 62),Z3757⟩,⟨Z465,Z1527,Z2592,Z4133⟩,⟨(R (R Z800 u12 12) u15 15),(R u36 Z1822 36),(R u121 Z2930 121),(R (R Z800 u12 12) u15 15)⟩,⟨(R u21 Z1044 21),(R u57 Z2076 57),Z3412,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2379 u126 126),Z3896⟩,⟨(R u76 Z497 76),(R (R Z1579 u15 15) u63 63),Z2646,(R u76 Z497 76)⟩,⟨Z926,(R u37 Z1906 37),(R u121 Z2980 121),Z926⟩,⟨(R u85 Z1106 85),Z2166,Z3475,(R u85 Z1106 85)⟩⟩,⟨⟨(R Z272 u5 5),Z1378,Z2437,Z3954⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92),(R (R Z1653 u80 80) u92 92),(R u120 Z2680 120),(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92)⟩,⟨(R Z957 u17 17),Z1957,(R Z3104 u92 92),(R Z957 u17 17)⟩,⟨(R Z1154 u151 151),Z2250,Z3524,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z1218 120),(R u101 Z2317 101),Z3663⟩,⟨Z406,(R u62 Z1510 62),Z2548,Z4072⟩,⟨(R Z720 u80 80),(R u36 Z1770 36),(R u120 Z2900 120),(R Z720 u80 80)⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z2035 u56 56),Z3320,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1268 121),Z2347,Z3774⟩,⟨Z477,Z1538,(R (R Z2615 u59 59) u179 179),Z4141⟩,⟨Z897,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 Z2935 121),Z897⟩,⟨(R u85 Z1060 85),(R u121 Z2100 121),Z3420,(R u85 Z1060 85)⟩⟩,⟨⟨Z141,(R Z1337 u92 92),Z2387,Z3908⟩,⟨(R u76 Z501 76),(R u79 Z1585 79),Z2651,(R u76 Z501 76)⟩,⟨(R Z930 u81 81),(R u37 Z1911 37),(R u121 Z3028 121),(R Z930 u81 81)⟩,⟨(R u85 Z1110 85),Z2170,Z3493,(R u85 Z1110 85)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1391 u75 75) u92 92),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4023⟩,⟨(R (R Z640 u5 5) u15 15),Z1712,(R u120 Z2691 120),(R (R Z640 u5 5) u15 15)⟩,⟨Z969,(R u37 Z1969 37),(R (R (R Z3155 u117 117) u126 126) u127 127),Z969⟩,⟨(R u85 Z1167 85),(R u76 Z2256 76),Z3548,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u120 Z1224 120),(R u62 Z2332 62),Z3689⟩,⟨(R u1 Z420 1),Z1514,(R (R Z2563 u58 58) u178 178),Z4116⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),Z1785,(R u120 Z2911 120),(R (R u79 (R Z773 u75 75) 79) u80 80)⟩,⟨Z1027,(R u120 Z2051 120),Z3325,Z1027⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1280 121),Z2359,Z3816⟩,⟨(R Z481 u12 12),(R Z1550 u126 126),Z2630,(R Z481 u12 12)⟩,⟨Z901,(R u37 Z1875 37),(R u121 Z2940 121),Z901⟩,⟨(R u21 Z1077 21),Z2117,Z3441,(R u21 Z1077 21)⟩⟩,⟨⟨(R Z162 u12 12),Z1341,(R u79 Z2412 79),(R (R Z3917 u63 63) u127 127)⟩,⟨Z505,(R Z1601 u127 127),(R u36 Z2661 36),Z505⟩,⟨Z941,(R u101 Z1933 101),(R u121 Z3041 121),Z941⟩,⟨(R u21 Z1130 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3501,(R u21 Z1130 21)⟩⟩,⟨⟨(R u79 Z334 79),(R u21 Z1452 21),Z2482,Z4035⟩,⟨(R u79 Z648 79),(R u36 Z1727 36),(R (R Z2776 u53 53) u56 56),(R u79 Z648 79)⟩,⟨Z980,(R u101 Z1986 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z980⟩,⟨Z1182,(R u76 Z2265 76),Z3601,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u120 Z1228 120),(R u62 Z2339 62),Z3753⟩,⟨(R u65 Z449 65),(R u62 Z1518 62),Z2588,Z4125⟩,⟨Z793,(R (R Z1812 u97 97) u100 100),(R u57 Z2926 57),Z793⟩,⟨Z1038,Z2064,Z3351,Z1038⟩⟩,⟨⟨(R u1 Z103 1),Z1305,Z2370,Z3825⟩,⟨Z491,Z1558,Z2642,Z491⟩,⟨Z920,(R u101 Z1891 101),(R u121 Z2945 121),Z920⟩,⟨(R u21 Z1083 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3469,(R u21 Z1083 21)⟩⟩,⟨⟨(R u76 Z181 76),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2421 79),Z3950⟩,⟨(R (R Z534 u12 12) u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2674 120),(R (R Z534 u12 12) u15 15)⟩,⟨Z945,(R u101 Z1938 101),(R Z3100 u92 92),Z945⟩,⟨(R u21 Z1141 21),(R Z2219 u75 75),Z3517,(R u21 Z1141 21)⟩⟩,⟨⟨Z353,(R u85 Z1475 85),(R Z2486 u80 80),Z4050⟩,⟨(R Z669 u69 69),(R Z1737 u33 33),(R (R (R Z2827 u53 53) u56 56) u63 63),(R Z669 u69 69)⟩,⟨(R Z985 u81 81),(R u101 Z1997 101),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R Z985 u81 81)⟩,⟨Z1194,(R u37 Z2278 37),Z3610,Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1213,(R u101 Z2304 101),Z3639⟩,⟨(R Z403 u80 80),Z1501,(R u121 Z2516 121),Z4069⟩,⟨Z705,(R (R Z1760 u97 97) u100 100),(R u120 Z2887 120),Z705⟩,⟨Z995,(R u36 Z2022 36),Z3317,Z995⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1251 57),Z2344,Z3765⟩,⟨Z466,Z1529,Z2593,Z4134⟩,⟨Z883,(R u36 Z1831 36),(R u121 Z2932 121),Z883⟩,⟨(R u21 Z1046 21),(R u57 Z2080 57),Z3415,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1319,(R Z2381 u126 126),Z3902⟩,⟨(R u76 Z498 76),Z1580,Z2647,(R u76 Z498 76)⟩,⟨Z927,(R u37 Z1907 37),(R u121 Z2981 121),Z927⟩,⟨(R u85 Z1107 85),Z2167,Z3488,(R u85 Z1107 85)⟩⟩,⟨⟨Z284,(R (R Z1388 u75 75) u92 92),Z2439,Z3958⟩,⟨(R (R u76 (R Z615 u75 75) 76) u92 92),(R (R Z1655 u80 80) u92 92),Z2682,(R (R u76 (R Z615 u75 75) 76) u92 92)⟩,⟨(R Z959 u17 17),(R u37 Z1959 37),(R u62 (R u57 Z3111 57) 62),(R Z959 u17 17)⟩,⟨(R u85 Z1156 85),Z2252,Z3525,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1219,Z2325,Z3665⟩,⟨(R u1 Z408 1),Z1511,Z2554,(R (R Z4078 u63 63) u127 127)⟩,⟨(R Z723 u80 80),(R u36 Z1773 36),(R u120 Z2906 120),(R Z723 u80 80)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u120 Z2045 120),Z3321,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1271 121),(R u62 Z2348 62),Z3810⟩,⟨Z478,Z1540,(R (R Z2616 u59 59) u179 179),(R (R Z4147 u63 63) u127 127)⟩,⟨Z898,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u121 Z2936 121),Z898⟩,⟨(R u85 Z1062 85),(R u121 Z2102 121),Z3424,(R u85 Z1062 85)⟩⟩,⟨⟨(R u36 Z151 36),(R Z1338 u92 92),(R (R Z2406 u15 15) u63 63),Z3909⟩,⟨Z502,(R u79 Z1587 79),(R u36 Z2655 36),Z502⟩,⟨(R Z932 u81 81),(R u37 Z1913 37),(R u121 Z3029 121),(R Z932 u81 81)⟩,⟨(R u85 Z1111 85),Z2188,Z3495,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1392 u75 75) u92 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4027⟩,⟨(R (R Z644 u5 5) u15 15),(R u36 Z1723 36),Z2753,(R (R Z644 u5 5) u15 15)⟩,⟨Z970,(R u37 Z1972 37),(R u62 Z3166 62),Z970⟩,⟨(R u85 Z1168 85),(R u76 Z2259 76),Z3553,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1225,Z2333,Z3690⟩,⟨(R u65 Z437 65),(R u62 Z1515 62),(R (R Z2565 u58 58) u178 178),Z4117⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),Z1808,(R u57 Z2923 57),(R (R u79 (R Z775 u75 75) 79) u80 80)⟩,⟨Z1031,Z2052,Z3326,Z1031⟩⟩,⟨⟨(R u1 Z91 1),(R Z1282 u81 81),Z2362,Z3817⟩,⟨(R u76 Z486 76),(R Z1551 u126 126),Z2636,(R u76 Z486 76)⟩,⟨Z903,(R u37 Z1879 37),(R u121 Z2942 121),Z903⟩,⟨(R u21 Z1078 21),Z2135,Z3443,(R u21 Z1078 21)⟩⟩,⟨⟨(R u76 Z172 76),Z1352,Z2413,Z3944⟩,⟨Z528,Z1606,Z2662,Z528⟩,⟨Z942,(R u101 Z1935 101),Z3052,Z942⟩,⟨(R u21 Z1131 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3503,(R u21 Z1131 21)⟩⟩,⟨⟨(R u79 Z335 79),(R u21 Z1458 21),(R Z2483 u80 80),Z4039⟩,⟨(R u79 Z656 79),(R u36 Z1728 36),(R u120 Z2791 120),(R u79 Z656 79)⟩,⟨Z981,(R u101 Z1988 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z981⟩,⟨Z1187,(R u76 Z2268 76),Z3603,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u57 Z1239 57),Z2340,Z3754⟩,⟨(R u65 Z450 65),(R u62 Z1519 62),Z2589,Z4126⟩,⟨Z797,(R (R Z1813 u97 97) u100 100),(R u57 Z2927 57),Z797⟩,⟨(R Z1039 u92 92),(R u57 Z2067 57),Z3352,(R Z1039 u92 92)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2373,Z3854⟩,⟨Z492,(R (R Z1576 u15 15) u63 63),Z2643,Z492⟩,⟨Z922,(R u101 Z1895 101),(R u121 Z2974 121),Z922⟩,⟨(R u21 Z1085 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3470,(R u21 Z1085 21)⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u79 Z2426 79),Z3951⟩,⟨(R u76 Z606 76),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2675,(R u76 Z606 76)⟩,⟨Z946,(R u101 Z1939 101),(R Z3101 u92 92),Z946⟩,⟨(R u21 Z1142 21),(R Z2220 u75 75),Z3519,(R u21 Z1142 21)⟩⟩,⟨⟨Z373,(R u85 Z1481 85),(R Z2487 u80 80),Z4057⟩,⟨Z671,Z1755,(R (R (R Z2830 u53 53) u56 56) u63 63),Z671⟩,⟨(R Z988 u81 81),(R u101 Z1999 101),(R u120 Z3307 120),(R Z988 u81 81)⟩,⟨Z1196,(R u37 Z2284 37),Z3611,Z1196⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
