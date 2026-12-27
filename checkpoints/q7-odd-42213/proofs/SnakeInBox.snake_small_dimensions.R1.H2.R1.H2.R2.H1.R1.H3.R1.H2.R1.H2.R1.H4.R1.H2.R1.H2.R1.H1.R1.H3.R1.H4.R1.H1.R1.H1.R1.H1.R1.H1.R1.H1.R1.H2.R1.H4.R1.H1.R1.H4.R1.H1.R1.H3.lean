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
private def s2676426 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105565330604086) (lf 57349) (lf 57349)) (lf 1044931881915941000) (lf 1695939) (lf 1076488969238724782)) (node (lf 112710479126669) (lf 11879702697) (lf 102157552558725185994768402) (lf 7248511036)) (node (lf 1769620) (lf 4228341811) (lf 123160135155868) (lf 3326257)) (node (lf 88253503491431971867082756) (lf 292768064666468384) (lf 61029942616135) (lf 98966515908636))) (node (node (node (lf 1089541) (lf 125357211287616) (lf 1089541) (lf 1089541)) (lf 1925307) (lf 14027432077) (lf 1153052362061512880)) (node (lf 44533509398537) (lf 3691421747) (lf 51682885648406) (lf 3227907)) (node (lf 51129237069845) (lf 4094124061) (lf 15101321431) (lf 3293511)) (node (lf 1368103) (lf 1630403) (lf 9076843046387410583718) (lf 12080930868))) (node (node (node (lf 13221798021) (lf 1597547) (lf 13221798021) (lf 13221798021)) (lf 12684992653) (lf 4058707078566841466894) (lf 2056371)) (node (lf 1812127763) (lf 33538661834773) (lf 1794139) (lf 3293463)) (node (lf 14966546575) (lf 106115557138589) (lf 123710025179345) (lf 3309923)) (node (lf 100616656707719) (lf 1630279) (lf 136904835916005) (lf 15435874339))) (node (node (node (lf 22541129293831) (lf 136353804124246) (lf 22541129293831) (lf 22541129293831)) (lf 12819226791) (lf 6510223377) (lf 141303956300009)) (node (lf 10182981046450943836164) (lf 34638307680295) (lf 51133398294557) (lf 3260709)) (node (lf 303139) (lf 11732417495893935570990) (lf 57731139264549) (lf 9663963152)) (node (lf 468396903785332744) (lf 7047012421) (lf 2056427) (lf 126455112319016)))) (node (node (node (node (lf 548871) (lf 117659958689846) (lf 548871) (lf 548871)) (lf 483375) (lf 1925339) (lf 17248936169)) (node (lf 918828891648401540) (lf 106114751766697) (lf 51132995624981) (lf 901182)) (node (lf 1270046982634954770) (lf 16845873339) (lf 1826911) (lf 3178813)) (node (lf 95119098552453) (lf 141300197744817) (lf 56631493189671) (lf 13087506460))) (node (node (node (lf 1409392645) (lf 136352327729216) (lf 1409392645) (lf 1409392645)) (lf 4094042157) (lf 14832738445) (lf 679987)) (node (lf 97316511015049) (lf 3691405331) (lf 122610110881991) (lf 3318163)) (node (lf 51131384569877) (lf 35738221912093) (lf 1008928926708973774) (lf 3293515)) (node (lf 30239321546759) (lf 5704884293) (lf 66527500755045) (lf 12886237248))) (node (node (node (lf 4764803079) (lf 14362001492) (lf 4764803079) (lf 4764803079)) (lf 1433647) (lf 14966972615) (lf 9224480056518695862450)) (node (lf 12013756563) (lf 32988906012692) (lf 14967087323) (lf 3277083)) (node (lf 14899429518) (lf 864795044787683484) (lf 141302345474257) (lf 3195245)) (node (lf 127005875364007) (lf 5839052807) (lf 136904835915945) (lf 1925283))) (node (node (node (lf 2751602697) (lf 15772418144) (lf 2751602697) (lf 2751602697)) (lf 16040583343) (lf 14027448465) (lf 9445854497302812360920)) (node (lf 10537312389) (lf 34088551858214) (lf 53332555767837) (lf 3227943)) (node (lf 1351843) (lf 12953575607) (lf 59930162274341) (lf 100065222246416)) (node (lf 92919941079177) (lf 43985163288584) (lf 13429720636300764741676) (lf 100067638165556)))) (node (node (node (node (lf 1335429) (lf 12214689846) (lf 1335429) (lf 1335429)) (lf 1433773) (lf 6241787981) (lf 17248919729)) (node (lf 13892722831) (lf 12953460909) (lf 50583239802900) (lf 17249018081)) (node (lf 14698127515) (lf 16845856923) (lf 6510338135) (lf 3277119)) (node (lf 125905424130181) (lf 140750441922736) (lf 468430992672604198) (lf 125354795368476))) (node (node (node (lf 10000343173) (lf 14362894422) (lf 10000343173) (lf 10000343173)) (lf 7315365933) (lf 5436465223) (lf 2007267)) (node (lf 936828446616682632) (lf 12550840499) (lf 1108004270019068102) (lf 3178773)) (node (lf 121506572230805) (lf 4094074925) (lf 53332689952801) (lf 3227987)) (node (lf 56628003266567) (lf 5704818693) (lf 66527500754985) (lf 688163))) (node (node (node (lf 9597689991) (lf 876628) (lf 9597689991) (lf 9597689991)) (lf 4228243495) (lf 16040714383) (lf 16712130791)) (node (lf 29139004465171) (lf 134702322458773) (lf 14698569883) (lf 3211553)) (node (lf 35736342732817) (lf 1564735) (lf 1153045214564942032) (lf 3211631)) (node (lf 8486322024707362447522) (lf 98531217821735768159698950) (lf 16712016041) (lf 100066832859176))) (node (node (node (lf 11342520455) (lf 15772450916) (lf 11342520455) (lf 11342520455)) (lf 35737416622121) (lf 15101206673) (lf 1153058410315186392)) (node (lf 810733704834072708) (lf 105015642841255) (lf 6241820749) (lf 3195179)) (node (lf 1351717) (lf 864796144299327662) (lf 486445941139210276) (lf 117657408552976)) (node (lf 97318121808009) (lf 647245) (lf 1067481769849749676) (lf 12080283700)))) (node (node (node (node (lf 1597575) (lf 13087801408) (lf 1597575) (lf 1597575)) (lf 1433763) (lf 7315628109) (lf 1153052362330144976)) (node (lf 927837190414786694) (lf 11879653521) (lf 1761367) (lf 141303889002688)) (node (lf 981886983818403986) (lf 35738222026781) (lf 12913153249393756520526) (lf 3293509)) (node (lf 125906229436549) (lf 581699) (lf 131407143297191) (lf 136349911810076))) (node (node (node (lf 11074117765) (lf 15302418532) (lf 11074117765) (lf 11074117765)) (lf 15906250925) (lf 7449731143) (lf 2023651)) (node (lf 1204243) (lf 12550824083) (lf 15101272279) (lf 3326229)) (node (lf 990878240020267148) (lf 106115557187765) (lf 53332622835744) (lf 3318163)) (node (lf 88859811120685952352403462) (lf 97926681115943859833552900) (lf 7047258153) (lf 15033172003))) (node (node (node (lf 13355835527) (lf 125358687682646) (lf 13355835527) (lf 13355835527)) (lf 7449600047) (lf 53331750412305) (lf 16577781943)) (node (lf 46731190509573) (lf 1098977826827436180) (lf 53332555817045) (lf 3326241)) (node (lf 1297071879269613584) (lf 4362592311) (lf 6913040483) (lf 3252619)) (node (lf 26940786663461) (lf 127008023044231) (lf 876643) (lf 11274977320))) (node (node (node (lf 756683911430455428) (lf 136354877866086) (lf 756683911430455428) (lf 756683911430455428)) (lf 35737416572945) (lf 6107603027) (lf 7315628093)) (node (lf 1252047976952643590) (lf 135252212596902) (lf 105180088500219139439820828) (lf 3326251)) (node (lf 55528894308389) (lf 35738356162593) (lf 9003056068993060733092) (lf 136349106503696)) (node (lf 792726454291169416) (lf 1695949) (lf 7449731119) (lf 126455917625396))))) (node (node (node (node (node (lf 155653) (lf 12214362166) (lf 155653) (lf 155653)) (lf 385069) (lf 1794255) (lf 17248936173)) (node (lf 95118293049477) (lf 106114751783057) (lf 14698602707) (lf 7248511036)) (node (lf 14496727176) (lf 279256166205636634) (lf 1008927827197264028) (lf 3227955)) (node (lf 88255274378863047984037892) (lf 35738289045536) (lf 61029942616103) (lf 100066027552796))) (node (node (node (lf 1409359877) (lf 126456722931776) (lf 1409359877) (lf 1409359877)) (lf 1053944579064430754) (lf 14832738501) (lf 1153051262549885104)) (node (lf 44533509529617) (lf 3959857203) (lf 47834259308566) (lf 3252619)) (node (lf 33537319477269) (lf 35738221977645) (lf 15101321423) (lf 3162443)) (node (lf 30239724216359) (lf 1728707) (lf 9076870068535266164902) (lf 12214255651))) (node (node (node (lf 1105927) (lf 1925315) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 14027448519) (lf 1859795)) (node (lf 3422740499) (lf 29140480991253) (lf 6376104027) (lf 3326231)) (node (lf 14966841499) (lf 106115557073053) (lf 141302345490649) (lf 3342691)) (node (lf 127005875314855) (lf 5839118407) (lf 128108608659625) (lf 15436374118))) (node (node (node (lf 1140924423) (lf 125359358771296) (lf 1140924423) (lf 1140924423)) (lf 11745419407) (lf 12396644407632502292496) (lf 141303956299993)) (node (lf 10537312403) (lf 34638307680279) (lf 6241869853) (lf 3309861)) (node (lf 319523) (lf 106115691405495) (lf 59930162520133) (lf 10939924496)) (node (lf 468400752277372936) (lf 4765294601) (lf 1941613) (lf 11275165736)))) (node (node (node (node (lf 286739) (lf 123157516910646) (lf 286739) (lf 286739)) (lf 876591) (lf 1053962173398220994) (lf 17248936145)) (node (lf 918828892453707908) (lf 97318390276241) (lf 46734814781461) (lf 770110)) (node (lf 1270064574820999186) (lf 12819325083) (lf 53332690034775) (lf 3326269)) (node (lf 125905692598437) (lf 106115624304816) (lf 61029808136231) (lf 10469670940))) (node (node (node (lf 2483200005) (lf 688195) (lf 2483200005) (lf 2483200005)) (lf 7315267629) (lf 15906480269) (lf 6577340466)) (node (lf 114908697059465) (lf 3959840787) (lf 9076798002144061571270) (lf 3326211)) (node (lf 3394471143134332092428) (lf 4362575917) (lf 1843297) (lf 3342667)) (node (lf 56628540153895) (lf 6778626117) (lf 7047274597) (lf 1597475))) (node (node (node (lf 2617434119) (lf 15033172052) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 16040714439) (lf 16712114405)) (node (lf 14161240211) (lf 29140413874196) (lf 14832853203) (lf 3293467)) (node (lf 14899724442) (lf 864795044787617948) (lf 9445746397716005191888) (lf 3309933)) (node (lf 127005338427527) (lf 6912794631) (lf 16712016101) (lf 16643981347))) (node (node (node (lf 9740061023700435124228) (lf 136354475212896) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040452239) (lf 15101206733) (lf 1153058410315284712)) (node (lf 12147990677) (lf 34088551858198) (lf 6510321741) (lf 3309863)) (node (lf 1368227) (lf 12953575599) (lf 486445941139456068) (lf 105562780467216)) (node (lf 97318121824393) (lf 57179302821896) (lf 15906676941) (lf 105565196386356)))) (node (node (node (node (lf 1597573) (lf 15772074038) (lf 1597573) (lf 1597573)) (lf 1417379) (lf 7315529805) (lf 17248886993)) (node (lf 11745222791) (lf 11879686289) (lf 46734747664404) (lf 17249018049)) (node (lf 102814874558611) (lf 9224227824150620029082) (lf 6510338127) (lf 3326271)) (node (lf 99517413499013) (lf 140750441906352) (lf 495453140528185382) (lf 126454307012636))) (node (node (node (lf 11074084997) (lf 15033172035) (lf 11074084997) (lf 11074084997)) (lf 11879686309) (lf 6376005711) (lf 2007251)) (node (lf 936845489248256140) (lf 12148170899) (lf 1108007568621101254) (lf 3227925)) (node (lf 103914386186381) (lf 4094074909) (lf 53332555735073) (lf 3277139)) (node (lf 56628540137479) (lf 6778560517) (lf 7047274537) (lf 1335380))) (node (node (node (lf 11208302727) (lf 1925204) (lf 11208302727) (lf 11208302727)) (lf 3154436111) (lf 8781650092566125265038) (lf 16712130775)) (node (lf 46731190509587) (lf 846776247694688404) (lf 16846119067) (lf 3244321)) (node (lf 53328528777233) (lf 35738356244535) (lf 1153045214564909264) (lf 3285391)) (node (lf 8486285992611741450374) (lf 127008023109831) (lf 1925227) (lf 105564391079976))) (node (node (node (lf 9731907717) (lf 136354743648356) (lf 9731907717) (lf 9731907717)) (lf 26941189333009) (lf 1008921229322190992) (lf 1153058410180968664)) (node (lf 47832446984211) (lf 104465887019174) (lf 51132995575837) (lf 3244331)) (node (lf 29140078370853) (lf 1581121) (lf 9003074085041039229124) (lf 123154966773776)) (node (lf 128104984289445) (lf 745549) (lf 1957999) (lf 117659824472116)))) (node (node (node (node (lf 1335443) (lf 12885590080) (lf 1335443) (lf 1335443)) (lf 1532079) (lf 14027432133) (lf 1153052362330144944)) (node (lf 1187857) (lf 12953460881) (lf 52232641470487) (lf 3162371)) (node (lf 1286173) (lf 4362575931) (lf 123710025195735) (lf 3211591)) (node (lf 6641602578041397330052) (lf 680003) (lf 9076870068535266394310) (lf 11274616867))) (node (node (node (lf 13221601413) (lf 15435874371) (lf 13221601413) (lf 13221601413)) (lf 12684992677) (lf 7449862223) (lf 2023635)) (node (lf 1543675923) (lf 6863008549520194945170) (lf 16711885015) (lf 3211543)) (node (lf 990895282651873428) (lf 106115557187741) (lf 53332488618016) (lf 3162467)) (node (lf 100617059377319) (lf 125907840311429) (lf 8121032745) (lf 15033720928))) (node (node (node (lf 13356032135) (lf 126458199326806) (lf 13356032135) (lf 13356032135)) (lf 4058562945784431820814) (lf 6510223437) (lf 16577650871)) (node (lf 46732801187861) (lf 9002857884217955877012) (lf 6510321755) (lf 3178789)) (node (lf 1297089471455658000) (lf 4362592303) (lf 106993846205060452603936802) (lf 3187075)) (node (lf 22542605918217) (lf 1035945575865442498) (lf 1941739) (lf 117659019165736))) (node (node (node (lf 1155085) (lf 16643981419) (lf 1155085) (lf 1155085)) (lf 11215841098488869093392) (lf 5704933395) (lf 884828)) (node (lf 14563844233) (lf 135252682399910) (lf 123709890977949) (lf 3178801)) (node (lf 55528088969221) (lf 35738221944865) (lf 9003074083391570215076) (lf 10469269532)) (node (lf 1044931881915957412) (lf 1679555) (lf 13503516619794991923246) (lf 12080472116))))) (node (node (node (node (node (lf 155655) (lf 13087719478) (lf 155655) (lf 155655)) (lf 368675) (lf 1925327) (lf 16040960209)) (node (lf 112710479093893) (lf 12953460911) (lf 14430134419) (lf 7449862207)) (node (lf 1769608) (lf 12819341499) (lf 121510666272924) (lf 3277107)) (node (lf 88255274414894044026257412) (lf 35738154827808) (lf 61029808365639) (lf 105563585773596))) (node (node (node (lf 2483101701) (lf 12885778496) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 15906480325) (lf 811091)) (node (lf 2951623176328392572936) (lf 3557187603) (lf 51682885550102) (lf 3260675)) (node (lf 51129505521685) (lf 35738221977629) (lf 14967070935) (lf 3195211)) (node (lf 25841275035655) (lf 1859779) (lf 9076870067985174806694) (lf 12215148598))) (node (node (node (lf 1543577607) (lf 16643981379) (lf 1543577607) (lf 1543577607)) (lf 15906218125) (lf 14966989007) (lf 1859763)) (node (lf 10403094675) (lf 33538661720085) (lf 6376087635) (lf 3162395)) (node (lf 14966841487) (lf 103915996946589) (lf 123709890961617) (lf 3211625)) (node (lf 127004935774343) (lf 6912860231) (lf 16712016103) (lf 1925155))) (node (node (node (lf 2751537159) (lf 126458870415456) (lf 2751537159) (lf 2751537159)) (lf 16040452263) (lf 15101206735) (lf 141303956283609)) (node (lf 12147925139) (lf 30239992635415) (lf 53332555767885) (lf 3326245)) (node (lf 417827) (lf 12953575611) (lf 59930162520101) (lf 92368640737296)) (node (lf 468400752277356552) (lf 5436383241) (lf 7315693645) (lf 15771959336)))) (node (node (node (node (lf 9518817198302440767492) (lf 125356540198966) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 876603) (lf 1679437) (lf 17248936113)) (node (lf 9731956871) (lf 11879686313) (lf 51132995510293) (lf 7382745150)) (node (lf 10537361555) (lf 16845889723) (lf 6510338139) (lf 3162431)) (node (lf 99517145063557) (lf 140750441922748) (lf 495453140528414790) (lf 117658213859356))) (node (node (node (lf 4630683653) (lf 1597524) (lf 4630683653) (lf 4630683653)) (lf 4094009381) (lf 8707854109071898083468) (lf 2023669)) (node (lf 114910844559503) (lf 92484965266054652776169490) (lf 999917878962176198) (lf 3350935)) (node (lf 86322065875085) (lf 4362575901) (lf 53332690051153) (lf 3178833)) (node (lf 56627600613383) (lf 5167947781) (lf 57731273498665) (lf 1335363))) (node (node (node (lf 4764917767) (lf 15301640276) (lf 4764917767) (lf 4764917767)) (lf 4228259887) (lf 13893165199) (lf 16712114357)) (node (lf 945853788618653843) (lf 32988905898004) (lf 14832853147) (lf 3326235)) (node (lf 122058542629006) (lf 851282596235411612) (lf 1013431976714764496) (lf 3342701)) (node (lf 127005875298439) (lf 56630687948871) (lf 15638241449) (lf 16644333688))) (node (node (node (lf 9731907719) (lf 126459138850916) (lf 9731907719) (lf 9731907719)) (lf 8781505959783715618958) (lf 123709085556881) (lf 1153058410315284696)) (node (lf 12147925125) (lf 30239925518358) (lf 53332555702301) (lf 3326247)) (node (lf 1466531) (lf 12819325111) (lf 486445941139456036) (lf 13087408144)) (node (lf 128104984289447) (lf 57179973926920) (lf 15906676909) (lf 12080144436)))) (node (node (node (node (lf 1204359) (lf 136351656640566) (lf 1204359) (lf 1204359)) (lf 1532077) (lf 6241755205) (lf 17248886961)) (node (lf 13892706439) (lf 106114751733905) (lf 414377900465750036) (lf 141303956119745)) (node (lf 12550627475) (lf 1548349) (lf 6376087639) (lf 3350935)) (node (lf 125906229502117) (lf 1597507) (lf 128108608413863) (lf 10469859356))) (node (node (node (lf 13221568645) (lf 15033983072) (lf 13221568645) (lf 13221568645)) (lf 12685025453) (lf 7449747535) (lf 2007219)) (node (lf 936845489248256136) (lf 12550856883) (lf 1108007568553951430) (lf 3277077)) (node (lf 103914386137229) (lf 4094009373) (lf 53332622934096) (lf 3178845)) (node (lf 88858040197222780681601030) (lf 55531042086981) (lf 8121032805) (lf 14362001443))) (node (node (node (lf 13355786375) (lf 16643981396) (lf 13355786375) (lf 13355786375)) (lf 7449468967) (lf 1712209) (lf 16712130743)) (node (lf 46732801122323) (lf 1098981675319574692) (lf 9224371956933029675162) (lf 3277089)) (node (lf 53330676293661) (lf 4362592315) (lf 1153045214430691536) (lf 3309935)) (node (lf 8486322024707295297670) (lf 118211393151111) (lf 893035) (lf 11274838056))) (node (node (node (lf 11342520453) (lf 15435915366) (lf 11342520453) (lf 11342520453)) (lf 35737416605737) (lf 1728595) (lf 16846119099)) (node (lf 47832446984199) (lf 1107989974220161190) (lf 6241820701) (lf 3260715)) (node (lf 55528357437477) (lf 35738356260913) (lf 9003074085041039229092) (lf 126453501706256)) (node (lf 128104447385737) (lf 745551) (lf 7449927759) (lf 123157382692916)))) (node (node (node (node (lf 1597587) (lf 117660629778496) (lf 1597587) (lf 1597587)) (lf 1925295) (lf 14832771277) (lf 1071986469257216176)) (node (lf 26940249612297) (lf 7084346957107568115856) (lf 52232641372183) (lf 3187075)) (node (lf 33537319477275) (lf 33539064504349) (lf 15101321435) (lf 3227975)) (node (lf 8412490009117514285188) (lf 811075) (lf 9076870068535266394278) (lf 11275624488))) (node (node (node (lf 11074183301) (lf 15436636262) (lf 11074183301) (lf 11074183301)) (lf 11611185293) (lf 6375989263) (lf 2023603)) (node (lf 3422724115) (lf 1482805) (lf 16711950553) (lf 3227927)) (node (lf 8117414155484147122316) (lf 103916399665309) (lf 123710025212121) (lf 3195235)) (node (lf 96218610196615) (lf 112163408068740) (lf 13282196222757368004648) (lf 15301640227))) (node (node (node (lf 891803995215036551) (lf 14362173526) (lf 891803995215036551) (lf 891803995215036551)) (lf 11879702695) (lf 5436448785) (lf 1117028512710705334)) (node (lf 46732801122309) (lf 1098981675319459988) (lf 53332555816989) (lf 3195173)) (node (lf 1297089473536073756) (lf 4228341815) (lf 15504023779) (lf 3219847)) (node (lf 26940786663433) (lf 963883583311200390) (lf 1958123) (lf 123156577386536))) (node (node (node (lf 86321394720901) (lf 16644923512) (lf 86321394720901) (lf 86321394720901)) (lf 11215908654132681342992) (lf 6107619411) (lf 884796)) (node (lf 1212552) (lf 1107989974220161190) (lf 123709890863261) (lf 3260721)) (node (lf 55528894341157) (lf 35738289143856) (lf 9003074085041038983332) (lf 10940022812)) (node (lf 1044928033423917192) (lf 1794253) (lf 16040911055) (lf 15772057652))))) (node (node (node (node (node (lf 286727) (lf 12214501430) (lf 286727) (lf 286727)) (lf 483373) (lf 1794243) (lf 16040960177)) (node (lf 112711552966797) (lf 11879702673) (lf 981902380672499858) (lf 901214)) (node (lf 14496727176) (lf 12685107355) (lf 123160135041180) (lf 3309875)) (node (lf 99517413531813) (lf 106115691421873) (lf 61029808365607) (lf 10469531676))) (node (node (node (lf 4630585349) (lf 15772155968) (lf 4630585349) (lf 4630585349)) (lf 3288703013) (lf 13758931085) (lf 811059)) (node (lf 114908697059469) (lf 3959873587) (lf 119311441748167) (lf 3293443)) (node (lf 51131384602653) (lf 4362575925) (lf 14967038159) (lf 3244363)) (node (lf 56628003282983) (lf 1613893) (lf 1908841) (lf 12885426211))) (node (node (node (lf 2617319431) (lf 16644595832) (lf 2617319431) (lf 2617319431)) (lf 8707709976289488437388) (lf 14027448463) (lf 1728691)) (node (lf 14161191059) (lf 32988906012708) (lf 423388948615282714) (lf 3195163)) (node (lf 12751945870) (lf 864795044787683500) (lf 141302345474265) (lf 3178861)) (node (lf 100617059360903) (lf 6912925767) (lf 15638257833) (lf 1335403))) (node (node (node (lf 2751537157) (lf 15033262176) (lf 2751537157) (lf 2751537157)) (lf 12819226767) (lf 123709085573265) (lf 141303956185305)) (node (lf 99516339626131) (lf 34638307581975) (lf 6510321749) (lf 3211559)) (node (lf 811043) (lf 106115691372719) (lf 55531981545509) (lf 98965710602256)) (node (lf 97318121824421) (lf 57179973926980) (lf 7315693613) (lf 136350717116456)))) (node (node (node (node (lf 1106053) (lf 126456051843126) (lf 1106053) (lf 1106053)) (lf 10994736881380318609442) (lf 5436448837) (lf 17248919761)) (node (lf 11745239183) (lf 106114751766673) (lf 50583239802948) (lf 7382745150)) (node (lf 12550643867) (lf 12550824091) (lf 53332690001999) (lf 3211583)) (node (lf 125906229469349) (lf 1153027620231151792) (lf 495453140528414758) (lf 123155772080156))) (node (node (node (lf 4630814725) (lf 14362001475) (lf 4630814725) (lf 4630814725)) (lf 7315234853) (lf 1695823) (lf 2056437)) (node (lf 792713258540826760) (lf 12282405043) (lf 1108007568621101266) (lf 3211529)) (node (lf 103914386186389) (lf 33538661785629) (lf 53332690051105) (lf 3211601)) (node (lf 56628540203047) (lf 6778691653) (lf 8121032807) (lf 1597603))) (node (node (node (lf 4765048839) (lf 15435874388) (lf 4765048839) (lf 4765048839)) (lf 7449485359) (lf 14966972559) (lf 16443547829)) (node (lf 1220629) (lf 99517816152213) (lf 14967070875) (lf 3178785)) (node (lf 14899724430) (lf 864795044384964764) (lf 1153045214564942040) (lf 3162479)) (node (lf 6715398561535624495238) (lf 56630687883271) (lf 136904835899561) (lf 98967321215016))) (node (node (node (lf 92918464454791) (lf 15301697636) (lf 92918464454791) (lf 92918464454791)) (lf 1450033) (lf 14027432081) (lf 1121531563521933528)) (node (lf 99516339626117) (lf 34088551759894) (lf 6510321693) (lf 3162411)) (node (lf 1859747) (lf 12819292335) (lf 468429893160960036) (lf 9664364560)) (node (lf 128104447402121) (lf 57179973910536) (lf 130307497500845) (lf 13087703092)))) (node (node (node (node (lf 1335431) (lf 12885450816) (lf 1335431) (lf 1335431)) (lf 1925293) (lf 7315497029) (lf 15638077617)) (node (lf 13892968591) (lf 12953460905) (lf 50583239688212) (lf 17248821441)) (node (lf 14698111123) (lf 35738222026805) (lf 6376054863) (lf 3227973)) (node (lf 125905692565637) (lf 565315) (lf 127008828350631) (lf 15771861020))) (node (node (node (lf 10000375941) (lf 15301640259) (lf 10000375941) (lf 10000375941)) (lf 11879686285) (lf 6375989319) (lf 2056439)) (node (lf 936845489248239752) (lf 12282388627) (lf 136904298930391) (lf 3293461)) (node (lf 846763051944411276) (lf 95507501207548606221221916) (lf 53332622934048) (lf 3211615)) (node (lf 88859811084653856798556166) (lf 55531042021381) (lf 66527500738601) (lf 14362632278))) (node (node (node (lf 11208351879) (lf 123159664394326) (lf 11208351879) (lf 11208351879)) (lf 4228243471) (lf 6510223439) (lf 16577781975)) (node (lf 29139004465157) (lf 1098981675319574676) (lf 1810525) (lf 3293473)) (node (lf 53330676293649) (lf 35738356211759) (lf 1859683) (lf 3342703)) (node (lf 1384489) (lf 127007486173319) (lf 909419) (lf 13087604776))) (node (node (node (lf 11342585993) (lf 15772467302) (lf 11342585993) (lf 11342585993)) (lf 35737416605713) (lf 5839167571) (lf 138004414546106)) (node (lf 1252030384766599174) (lf 135252682399922) (lf 6241755165) (lf 3309867)) (node (lf 29139809902597) (lf 35738356260897) (lf 8707908163813707907236) (lf 15771762704)) (node (lf 128104984289417) (lf 12175328519692063703106) (lf 7449927727) (lf 125356405981236)))) (node (node (node (node (lf 873787397950718084) (lf 123158187999296) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532067) (lf 15906513101) (lf 1153052362329948336)) (node (lf 44532435656713) (lf 1466419) (lf 51682885648454) (lf 3195139)) (node (lf 51129505521691) (lf 4094124085) (lf 123710025162959) (lf 3260743)) (node (lf 8412526040113556504708) (lf 1614019) (lf 8781695141208057757862) (lf 12080021539))) (node (node (node (lf 13221666949) (lf 1925187) (lf 13221666949) (lf 13221666949)) (lf 15906218149) (lf 7449731087) (lf 2056403)) (node (lf 5570207763) (lf 33538661834789) (lf 136354476007638) (lf 3277079)) (node (lf 990895282651824268) (lf 106115557138605) (lf 141302345490653) (lf 3228003)) (node (lf 127005338443943) (lf 125357547602052) (lf 15638257893) (lf 15302156388))) (node (node (node (lf 1122313) (lf 15772336214) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 53331750395921) (lf 2039929)) (node (lf 10182836931262867980292) (lf 1499191) (lf 6241869909) (lf 3227941)) (node (lf 1335331) (lf 4228309039) (lf 1876069) (lf 85771570872336)) (node (lf 468400752277372964) (lf 1035941177349128326) (lf 1925347) (lf 125355600674856))) (node (node (lf 95118293082253) (lf 106114751783081) (lf 5839151123) (lf 753724)) (node (lf 14496727176) (lf 4228358203) (lf 123160135155916) (lf 3309873)) (node (lf 55528894275589) (lf 35738289143840) (lf 1892455) (lf 92369446043676)) (node (lf 1044931881915957384) (lf 1925325) (lf 16040911023) (lf 136351522422836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbea43fc3c7093d 0xb72179c2f30c7a 0xd14169c2d30c6a 0xbda17dc0ef0326) (w 0x6341694881855e 0x11dc250488381de 0x8ec11e8136910b 0x22261a082d6910f)) (q (w 0x222e2c8862705d9 0x14da446c3c70949 0x108c09e488f89d6 0x18c42be413d884e) (w 0x68c17445778aee 0x1bcc0c1820f06be 0x1a8434e86a30db6 0xe2a2bec00d0d36))) (q (q (w 0x9ac04c489183d6 0x18f4322859c84d7 0x148c28e840a9127 0x225e31484a0912b) (w 0xdc244cc2a105d5 0x124244dc2b9056e 0x3b400f489d88ee 0x195c1ef489f81ca)) (q (w 0x12ca450c4ad095e 0xb5a256c4ad0c76 0xad408c44b38c5a 0xdac11148a3856e) (w 0x15642c6436586ca 0x229e23b849e914b 0x19ce339862d0ce1 0x15ba454c75d0e49)))) (q (q (q (w 0x196c17b48ab8c4a 0x22be29084ae915b 0x61c0c788710445 0xd6434548b182d2) (w 0x1b1e3ae86c69167 0x3e245ac6bb01ed 0x3ac07e48b78d76 0x22ee14482229173)) (q (w 0x94e12b825305d1 0xb2a12bc2970725 0x195433748bd8542 0x1aa635486c0917f) (w 0xfdc37b87390e51 0x194c33646c1841e 0x230e0e082f89183 0xb5a462c6550cd9))) (q (q (w 0x10fc34348c78566 0x23260c382d2887f 0x1be2465c35105ed 0x12c237cc20f0d5a) (w 0x70417948cd8c66 0xbda468c369119f 0x70402e48d3856e 0x235e313856e91ab)) (q (w 0x1af246cc3510705 0x3ac3f846bd8eb2 0x18d417c48db8f16 0x237e15782d691bb) (w 0x3dc361c6ad0d85 0x238e119822291c3 0x211e3e68847003d 0x802472c1bb05e5))))) (q (q (q (q (w 0x11dc24948e7852e 0x18ec32382f891d3 0x23b6314849291d7 0x52237bc6f7041d) (w 0x112c30048ef8222 0x1324211840a91e3 0x23ce2a985550892 0x23d614481870401)) (q (w 0xbe247bc2970721 0x5b43d288f98cb6 0xa5c0ff48fb82d6 0x23fe1ac82ee91fb) (w 0x19fa480c3250591 0x241627789038666 0xb22483c1790599 0x13bc33f49098542))) (q (q (w 0x24362f8861c9217 0x19fa487c6931039 0xd64174491189ae 0x2456349881a9227) (w 0xe2a48bc67f09ce 0x7a48cc26104ba 0x19fa48dc0e901c6 0xc5448c491d864e)) (q (w 0x24860748106923f 0x51c22484cf0a51 0x19d43244923829e 0x249e31482c8924b) (w 0x1d42494c511093d 0x17ec495c3f71152 0x24be0b881de925b 0x14e2498c5111165)))) (q (q (q (w 0x1d64350493382ae 0x24de00686f3126b 0xfdc00689350e4d 0x24e62f1867c926b) (w 0xb6249dc2a1058d 0xebc247493d855e 0x24a24a0c4e7127f 0x55c29d494388ee)) (q (w 0x251e18a82d6928b 0x15ba4a4c2a105d1 0xc2c1b8494b82f2 0x1aaa4a6c14f0292) (w 0xacc06646ab8d5a 0x15d430882008d5b 0x33c24b4611831e 0x25462f1867a929f))) (q (q (w 0x254e24786250ad5 0xb5c1b6823b0445 0x2556157888105b2 0x120c33a82b50c91) (w 0x255e0bc81de8ceb 0x25224acc2b50445 0x36c248495b86b2 0x139c33f495d89d2)) (q (w 0x25860d0891292bf 0x5c416549638542 0x259e137838492cb 0x25a60bc85b90add) (w 0x20824b5c3630719 0x8e430c496d875e 0x25be30c85f10c42 0x12ba4b8c3270709)))))) (q (q (q (q (q (w 0xd0c1b249738a4a 0x7824bac3930722 0x115429d49778b72 0x25ee326866a92f3) (w 0x324bec4e71239 0x1242350c6a30d42 0x192c2b946a38c52 0x26061d7849692ff)) (q (w 0xbda351c6a30595 0x107c2f8498386d2 0x52a20fc61b0c42 0xebc1f54621821e) (w 0x261e18a867e930b 0x1fda492c4831249 0x1be43ab4989875e 0x26361d7880c9317))) (q (q (w 0xe0a4c7c4170cf5 0x25e430e499184de 0x7244ac82f692f3 0xabc16a499382d6) (w 0xad41868648932b 0x7240b582231326 0x2666159801e932f 0x1faa4cdc1bf0445)) (q (w 0xd44344499d8d26 0x26863498800933f 0x265249bc937041d 0x118429d49a3832a) (w 0x1bce379820e934b 0xfda4d3c62705d1 0xce411147278e4e 0xd1419e82229353)))) (q (q (q (w 0xb5c0c689989357 0x26ac3c242dd85ba 0x13a424b4999904e 0x26be01e82d6935b) (w 0xaea4d8c23b05ad 0x1f409f40c98192 0x26d6272848e9367 0x1a6e34e869b0019)) (q (w 0xe3234ec4e90a6d 0x142429b49b78d26 0x26ee088840a9373 0x128a497c92f0af1) (w 0xd544c549bd88ee 0x1a1c34582590bf6 0x26fe15082ec9317 0x24324bbc17912ed))) (q (q (w 0xb4c159801f0332 0x14da486c64d05ae 0x18d417b49c18a22 0x271619389389387) (w 0xb224e3c07f0165 0x1d6c36249c9853e 0x272e1b489228d8b 0x24ca4e6c2930165)) (q (w 0x85433b493388c2 0x265e31f85e1132e 0x3324e7c5110fb5 0x32c24349d1821a) (w 0x27561d783e693a7 0x19ba4ebc4870c91 0x44409d49d98976 0x277622483dc93b7))))) (q (q (q (q (w 0x4024efc4bb0ce5 0x36c16449e19236 0xf0449449e38666 0x27843c649e588ee) (w 0xe840b589e513c6 0x279e150866500b6 0x73c48d81eb020d 0xccc48f838b0f16)) (q (w 0x206c1a88917062a 0xe840b589310d16 0x2124288866500b6 0x247e06281489237) (w 0x245a48dc9e71235 0x22cc48bc7850666 0x16c33289e10d26 0x12bc284816b0742))) (q (q (w 0x194448d86650c66 0x139c48e89a09237 0x1e2a48dc91b100e 0x27844be83271216) (w 0xe8433289e1122e 0x245e32889c306d2 0x246a4d0c96d091d 0x245e02d816b122e)) (q (w 0x248c08682f113ad 0x1e3248dc3a10292 0x11344cb891b1206 0x19bc25d83dd0806) (w 0x165402d83a10ca2 0x139c48b852b0b2e 0x19dc4e9864893af 0x248c0a4830b0192)))) (q (q (q (w 0xf74201844d0742 0x5ac25d885f0193 0xaf4295805b0742 0xe844ec89dd0cde) (w 0x12ec1ee492380b6 0x248c4eb866f0892 0xe841e086511286 0x245c2cb859500b6)) (q (w 0x5544e5881a9247 0x246c3c584ef0a6e 0x100c224844d132e 0x194433784bb07ba) (w 0x165c2ca805b0742 0x32248dc9170a56 0x5ac33788530976 0xaf4295805b0742))) (q (q (w 0xe844ec83dc8193 0x246c064844900b6 0x245c2cb85950ca2 0x276442440c99246) (w 0x194449180c90a22 0x1922064c9170b2a 0x3f2187c311061e 0x22a439b431180be)) (q (w 0xc1c1a3459787ee 0x22a613180988e6f 0x14da48bc64d0cdd 0x2784284878102aa) (w 0x5ac33786331142 0x245c273805b0742 0x12ec48b899d0976 0x12ec1e989170fe2))))))) (q (q (q (q (q (q (w 0x228606485950ca2 0x22843f989e50fe1 0xcfc4d440c98192 0x22844f2890e9237) (w 0x24c4403490f922a 0x5544e049158392 0x24544d5878b09de 0xe841ee840502d6)) (q (w 0x2284424890f00b6 0x974486490f8192 0xabc00f81cf0326 0xb7416982d70566) (w 0x1a0a0c9c64d02d6 0x257c48742dd8bc6 0xfe42218193062a 0x32444f83dd080a))) (q (q (w 0x16c1d0816b1142 0xd3a064c5990b2a 0x14da0c9c349042a 0x110c4b7434982a6) (w 0x12ec1ee840507f2 0x194433586710c96 0x16642ca805b0742 0x12f433940c98192)) (q (w 0x19c626b8550869f 0x53c0a5844d1375 0x15d244fc3a1112a 0x245a450c579084a) (w 0x110c2a6490d897a 0x245627a867e921f 0x189c2b649238666 0x13d444e49978596)))) (q (q (q (w 0x246a4d4c0db133b 0x26ee1c8838d0506 0x23024e5c5cb0cd5 0x23c05a48c1896e) (w 0x275e27a849093a7 0x19442e286910cd5 0xe4411a838c93bb 0x193417c87e893c3)) (q (w 0x26bc4ca49e58c6a 0x22ac24949af855e 0xd0c11149e7875e 0xa44111433b8676) (w 0x27ae148839293d3 0x19b24f6c96d0925 0x16c17c49ef8d22 0x27ce11e813e93e3))) (q (q (w 0x27d62fa85f70d81 0x19ca4fbc6250b21 0x15742ce49f98b8a 0x27f613081d293f7) (w 0x27f24ffc0530209 0x12c417c82f713e2 0x2806348867293fb 0xe441c983670675)) (q (w 0x88c19d896a9407 0x25ae5018291050a 0x27aa502c2851235 0x172c40649eb867e) (w 0x1fbc3fe8894940f 0xe4c1488364912b 0x26242494a09871a 0x14842a94a0b88ee))))) (q (q (q (q (w 0x27f647d89fc941b 0x283e232851f0aa5 0x284623584fd0aa9 0x146c509c4fb0a9d) (w 0x285e22a8554942b 0xbe250cc3510d15 0x40250dc4b10b2a 0x19ba50ec1050062)) (q (w 0x19442e08a1f8c96 0x288e34889f89443 0x288a512c0eb05a5 0x9741c84a27897a) (w 0x28a619f891b06ca 0xe341c9828f06c9 0xa0c047826c9457 0xcfc48d8a2906ca))) (q (q (w 0xd9c4f44a299456 0x27a61c6839306c6 0x28b61d784f5091d 0x186a517c9f70945) (w 0x43c1894a318d2e 0xc401982d28627 0x28d6087813a9467 0x128a51bc6970721)) (q (w 0x97c4714a39878e 0x3ac4eb879891c7 0x1542d04a3b819e 0x18c432282d4947b) (w 0x18c432282d8947f 0x10ae215808a9483 0x1682355c6ab0019 0x290e2ae85bf0cae)))) (q (q (q (w 0xbe2522c06907dd 0xd9c48d4a47839a 0x53a524c3930722 0x86c1a54a4b811e) (w 0x193c0cc82d8949b 0x220413082f8949f 0x15642c74a51855e 0x295632c888094a7)) (q (w 0xbca4d8c9b105b1 0x29660d08a5786a2 0x208a184c3090c91 0x98c0a74a5b878e) (w 0xdbc52fc2f314bb 0x298e23880b694c3 0xf1c532c5590b21 0x2556528895494cf))) (q (q (w 0x2312534c3c707d5 0x2ba535c64d0d2a 0xe42536c05300ae 0xb7c47d4a6f86ca) (w 0x29ce06d89d694e3 0xbca53ac55d0b35 0xcb43c14a7786d2 0x29ee196879294f3)) (q (w 0x27a65248a0513d1 0xe601c823d0339 0x22a2135c45104d5 0x5a401c445180ae) (w 0x7460b581d08073 0x19da15dc16d0575 0x177430046778bc2 0xf6e1d083da8c03)))))) (q (q (q (q (q (w 0xf721efc3a107bd 0xe8c24343dd8742 0xef61cf83bc890f 0x73a1dfc39f077d) (w 0x5ac0ea41cf82d6 0x74e0b581d283ab 0x6722f8c5db0be1 0x5a40cd419d82d2)) (q (w 0x67e0b4819e8337 0x2652454c5dd11e1 0x193449e48f18c9a 0x281632a897a927b) (w 0x2222471c16911c5 0x17542f4488981d6 0x12ce31e84b28bd3 0x6e20dac1630369))) (q (q (w 0x58c0db41b982c6 0xab60b282ac836f 0xee2240c39b0901 0xe641e843b9872e) (w 0x6060b0818087a3 0x156a2fdc5d70bf5 0x5840c1455b8bb2 0x6160b081848307)) (q (w 0xbda4ccc7a91331 0x19544e14a498caa 0x29f62d58a669387 0x23ca4f2c62d13c9) (w 0x19644c948f3873e 0x10fe28b843e9327 0x27d250dc6571435 0x193430849f58bae)))) (q (q (q (w 0x27f616f89fc8c23 0x322bec1610af9 0x1a7c00646a78d4e 0x36352800c8d3f) (w 0x83a352c6ef041d 0x1bd410746ef8de2 0x1bc638182ac841f 0xab237ac7050559)) (q (w 0x1c8c1fb42ad8e0e 0x1c1639283f68e07 0xfda383c72907ed 0x1cc424043f78e56) (w 0x120639984808e47 0x156a392c73f0ab5 0x1cf42ad47298e86 0x1cc63a0855a8e57))) (q (q (w 0x1c322adc73b0ab5 0x1d6c3a7470d8eb6 0x1a963ad86a48e67 0x156a381c75b0e05) (w 0x1d7436e455b8eb6 0x1cee3ae87488dbb 0x1bba34fc75d0d3d 0x1d7438246ef8eba)) (q (w 0x1cae3ae872a8e0b 0x1b7a359c7590d65 0x1d6437446df8eb2 0x1c5e3ac87168dd3) (w 0x1bc238ec7590e39 0x1d6439146f18eb2 0x1c963ac87248e47 0x1bf2370c7530dc1))))) (q (q (q (q (w 0x1d4c38f46fd8ea6 0x363a9800c8e3f 0x1ada107c753041d 0x1ce436546b78e72) (w 0x1b5e39c86d68d97 0x1c8238cc7390e31 0x1ce435347218e72 0x1c1e39c87068d4f)) (q (w 0x1b92389c7150e25 0x1c5436646e58e2a 0x1bb638a86ec8d9b 0x1c2a35cc7150d71) (w 0x1c5436c470b8e2a 0x1c0638a87008db3 0x7a38ac843003d 0xe8c00f44018802))) (q (q (w 0xe7e1cf801e8747 0x7a39cc7ab003d 0xe5400f473d9082 0xe861d0801e872b) (w 0x7a1d2c3a5003d 0x101c00f43fb87f6 0x1cfe3eb801e880f 0x7a3a0c839003d)) (q (w 0x206400f4743905a 0x1d3e418801e8e93 0x7a3a9c805003d 0x20d400f4759907a) (w 0x1d763f7801e8eb7 0x7a3b6c76d003d 0x74205401f8f12 0x1e263d7840a803b)))) (q (q (q (w 0x102a009c0130815 0x1f243c440198032 0x1c563e487148817 0x1cf239cc15f0e71) (w 0x1eb41ca473d8f8e 0xe960b783a4872b 0x1ca23c4c64d135d 0x59c398472982ce)) (q (w 0x156e0b3855a8e63 0x1c92395c1670e55 0x1e7439f472582ce 0x1d063df87408e7f) (w 0x1d223a1c7b30e85 0x1edc3a747498f52 0x1d4e3d287528e9f 0x1d6a3acc7c30eb1))) (q (q (w 0x1e843ae475b8f76 0x1d8e3b1876c8ebb 0xbca00fc77d003d 0x173c308476d9326) (w 0x1eae32d89fc8c23 0x15ea3d7c179132d 0x5e42b847d78bc6 0x201646b82c68fdf)) (q (w 0xa8c49b481982f2 0xcc0ce482d854a 0x211a418c2d91362 0x21f40098019003a) (w 0x20e632c85a0906b 0x17b41a5483d8386 0xb4c16c85750562 0x17340c7864f1482)))))))) (q (q (q (q (q (q (q (w 0x7f4119819e9083 0x63c15982d89087 0x264e1e387f891af 0x129423f83c90d41) (w 0x16d440649978942 0x27f62da884c935f 0x29fe193832d0f01 0x2a0647581c10745)) (q (w 0x1672541c5b50fed 0x29b417c4a858386 0x99c0574a878cb6 0xf416a4a8984be) (w 0xb4c01c813e807b 0x11ec23c89349517 0x2a360b8856e926b 0x123c067862505a6))) (q (q (w 0x142425a4a8f892e 0x2a4e47682c89523 0x2a560d381ad126d 0xa3e14782830445) (w 0x1a2a54bc3510715 0x3040854a998a1a 0x2a6e0d58a528183 0x2a760b1816103bd)) (q (w 0xacc54fc4850199 0x2a8e073810d1543 0x260a552c2a905d5 0x18aa553c65b055e) (w 0x33c2494aa98ac6 0x2ab626c848e9557 0x1364557c50d0a6d 0x2ace0dc81de9563)))) (q (q (q (w 0x53a55ac62905d5 0x13745574ab7811a 0x2abe119819c89bb 0x20d255cc1ab0b21) (w 0x1d2255dc5270a4a 0x2af60098019003a 0x124255fc1a905d9 0x175433e4ac189ae)) (q (w 0x1c2638483369587 0x12b2562c2a70c55 0xc8433f4ac78a4e 0x93412786889593) (w 0xe6c1cb848e9597 0x2b3e32d84b0959b 0x2b4613e86a50df5 0x1cb2569c02d0ae1))) (q (q (w 0x17642b6472d8e06 0x2b5e2fd868895ab 0xba256cc6270b21 0x175433d4adb849a) (w 0x58c0b081e095bb 0x2b86114868295bf 0x2b8e2f283b512a5 0x19ea572c31b0cfd)) (q (w 0x15943154ae78bca 0x2bae026859095d3 0x2bb6127824b14a5 0x15ba575c04b15d5) (w 0x15642b54aef805a 0x2b4e0bd8ad295e3 0x1a1a579c65b05f9 0xd543454af58bae))))) (q (q (q (q (w 0x2be620c856a95ef 0x15c257dc55915d5 0x10d43434afd8bce 0x2c062898aff8a72) (w 0xdfa56ac5d515a9 0x115c1f64b0386aa 0x2c1e020839e960b 0xfba584c6790ae1)) (q (w 0xac0f04b0b88c2 0x7400c8740961b 0x8ac5704b0f8026 0x2c4632d888095c3) (w 0x1a2a589c1a103c5 0x5a45834b158a12 0x2c5e28484ac960f 0x254a55ec8271579))) (q (q (w 0x2c5a207c40f0826 0x144c34549538782 0x17542ec856a9633 0x24423480b29637) (w 0x2c7e2f9899e963b 0x11a42fe83d308a5 0xc0a590c5270122 0x104c33d4b238216)) (q (w 0x1c1c3a585e8964b 0x17ea594c231164f 0xcac49b4b2b8eae 0x2c0e18d8b02965b) (w 0x2cbe13882750ded 0x1672598c35b0705 0x1d3a599c5ff0392 0x217c00e80130032)))) (q (q (q (w 0x2cde22d853a966b 0xe0a59cc3af151d 0xc641bf4b3b86ae 0x2cfe23a848e967b) (w 0x7825a0c3af095e 0x2bdc3604b438342 0x2d1e23c848e968b 0x2d0a5a4c5590add)) (q (w 0x6ac0f04b4382e2 0x2d363aa85fa9697 0x12b25a7c29b071d 0x17fc2d14b518782) (w 0x2d561d383ea96a7 0x78a57ec17515f9 0x13bc29b4b57834a 0x13bc196867e96b3))) (q (q (w 0x144c286870696b7 0x2cee1388b3a96bb 0x2d7e289850d0e4d 0x2d8623084d70a75) (w 0x2cda556c4791559 0x139c29b4b6389ca 0x26ec134891a96cb 0x14ea4ddca2b1452)) (q (w 0xa141114a2988be 0x5a416a4a2b8522 0xd043be4b6782da 0x2dae1e084b496d3) (w 0x2a3a5b6c0cf1301 0xd041694b6f930e 0x214c4dd876e96e3 0xa6c3bb49bb8f66)))))) (q (q (q (q (q (w 0x1df41a08b6696e7 0x2dde14380b296eb 0x4da5bcc32d06fd 0x9940e74b7b8222) (w 0xb5a5bec5a10b36 0x6ac0ef403d807a 0x2e0624283a296ff 0x2ca5c1c6930cd9)) (q (w 0x2ba5c2c287011e 0x1b940c04b87811a 0x2e2e19583849713 0x2e361d585e50ad5) (w 0xf9a5c7cacd1055 0x6bc1744b91878a 0x10c42c6435786ae 0x1f43a44b93886a))) (q (q (w 0x2e5605a80b7011a 0xf9a5cbc29f0c55 0x2dba5ccc399072e 0x6ec17a4b9b875e) (w 0x6061178180973b 0x19b25cfc3270cf9 0x14025d0c6530976 0x17a2280c50707fa)) (q (w 0x2e8e35285078e8e 0x1a725d2c6930ce5 0x3ac16b4ba782aa 0x52413380989753) (w 0x121c3244bab8296 0x2ebe4188106975b 0x291a5d8c3c70fc1 0x12f44f74a478cb2)))) (q (q (q (w 0x1dfa5d9c65513df 0x1541ef4bb581d6 0x12bc258851f176f 0x2eee25c88ae9773) (w 0x15da51ec0531479 0x14c2d24bbd8bd6 0x2f060398106977f 0x20c5e1c0e9027d)) (q (w 0x2f1e47584b0978b 0xf7a5e4c5090a69 0x121425884af0892 0x4125e6c6531797) (w 0x172c3394bcf80da 0x15d418a82dc97a3 0x293c0cc864505a6 0x16bc3f04bd38c9e))) (q (q (w 0x2f4e0768bd297ab 0x74a5ebca410af1 0x21fa5ecc2630cb2 0xbcc0d089f793ee) (w 0xf1c2d7868b06a2 0x17b40ca857497b7 0x2f7e328866a97bb 0x2f8632885c50cd5)) (q (w 0x2f8e07180e90e7d 0x2f962cd80c90b39 0x15d25f3c36f1491 0xf1c4a14be98aba) (w 0x115c35c83f697d7 0x2fbe23b887e97db 0x2fc6074807301f9 0x2fce2e0855d12fd))))) (q (q (q (q (w 0x73c047825d015d 0x178c22a861e97eb 0x2fe60d082f297ef 0x19442e0855d17c9) (w 0x19442e0866a97f7 0x10fe21f844097fb 0xfb2220c64b1395 0xebc2b749cb878e)) (q (w 0x30062ac85ab17ff 0x74a601c28f0715 0x172c0ce4c0584ba 0x30261a289a2980f) (w 0x302e1958ae10709 0x303626184c50921 0x303e0b1816505d1 0xe4c1c6830b11c5))) (q (q (w 0x192c2ae86489823 0x30560d582ec9827 0x248260bc32d1229 0x139c566492180ea) (w 0x306e22a83e89833 0x1f5260ec6910a95 0x17142e8883b1572 0x307e1ce83990b4e)) (q (w 0x20ca610cc191055 0x309625e8c239832 0xe52566c4f51599 0xe6c3154c2781da) (w 0x153a614c2a1073a 0x30a44014c2b8d2e 0x30be150862a985b 0x53a566cacd1055)))) (q (q (q (w 0xe644944097812e 0x63c1694c318736 0x30d661088329867 0x306a487c51f121d) (w 0x148407f854d00be 0x2aac25c83970732 0x306e41583970736 0x30de1cd83990945)) (q (w 0x1d41f585bb0fa9 0x3f41cb839900be 0xe5c41588e9019e 0x306e61a8c1b105e) (w 0xe540868acd0f0d 0x135c5c74acd9836 0x306e0f3859c971f 0x30e600e80130729))) (q (q (w 0x36c4804c3b88ca 0x2b365c78acc987b 0x235a61fc447029d 0x16ec1f54c418c9e) (w 0x12c2621c3970732 0x33c07e4c458cae 0x308e25c8c22988f 0xfa422a86970aa1)) (q (w 0x127c28480fd00be 0xe6c1cc882f097e 0x33c611865f072e 0xe5c1cd882b0926) (w 0x308e02f810687d3 0x31261ce83991571 0x309a61dc46b1875 0x30441694c27818a))))))) (q (q (q (q (q (q (w 0x25e29180969823 0x312e1ce83971295 0xdf2626c05f07d5 0x11242584c4f86b2) (w 0x12f40804c51895e 0x22be25b88ae98a7 0x19a262ac07701f9 0x30c44194c578ca2)) (q (w 0x316e1ac837e98b3 0x312262ec29903fd 0x9e41c14c498b66 0x318632682d698bf) (w 0x20ba61dc83f1875 0x309c0804c63893e 0x309e25e8c290fda 0x30a625e86950ce5))) (q (q (w 0x2b344228c271005 0x17143344acd986a 0x170462b4c278ca2 0x312c2e887d498af) (w 0x172c3344c4b906e 0x307e60f880298cb 0x19ba1eac3d50959 0x1542584c678c66)) (q (w 0x12ec33781050c66 0x307e60f8acd0ca6 0x12dc634c6910cd1 0xef42bc4c6b8ca6) (w 0x31be25e883298db 0x62618cc31105d 0x1554267844508d6 0x1a445c7883f0a9e)))) (q (q (q (w 0x133e5668c6f1066 0x133e2678c1f1861 0xe5c1cd8aab01fd 0x30c61b2838a983f) (w 0x14d2637c3330591 0x307c4154c7188aa 0x1c462187d4983f 0x307e60f8c4380be)) (q (w 0x20ac1cb8c4711d1 0x211460f84b9105e 0x30844198acd099e 0x133c4228acd1886) (w 0xfa65c783e8899f 0xc42566c2a118dd 0xe6424983eb019e 0x310e1cb839b183f))) (q (q (w 0x63c16c4c6f9056 0xec09c884098e7 0x15d421283bd01da 0x1fb4327818f0af2) (w 0xfa45c784cf185a 0x15742dd87d50b4e 0x16d441b85af1076 0x22cc40b43e998de)) (q (w 0x15342aa85090d2e 0x30ee00c8c3a902f 0x153c23584650a3a 0xef263ac83f0aaa) (w 0x183c2ba85730332 0x193c63a881708d6 0x2e62307c3e91006 0x16bc40bc81708aa))))) (q (q (q (q (w 0x157441d83e91006 0x31243ea460f8c1e 0x16fc2e6883b18eb 0x2a82307c8030c1e) (w 0xa040ea4aa181ca 0x205a63bc20103fa 0x200c30788370b6a 0x6461c43e987d2)) (q (w 0x7ec13083908c1f 0x5441c248178502 0x119441f8c3a9873 0xfa65c783e89877) (w 0x154a307c83f0c1d 0x147c1ea4b8f8a46 0x31ee2ae857898f3 0x2eaa63ec51d0c1d))) (q (q (w 0x3fc02884470156 0x30b43f644478292 0x278c3c343e987d2 0x31fe3488552985b) (w 0x19ca640c2a113c5 0x23046314c838ba2 0x1e1c64087ed0c9a 0xe6427e853f1056)) (q (w 0x14fe63f85090736 0x14fe29f86910aa9 0x200a3c3c4fd0a99 0x14fe1f488450a7e) (w 0x30b2631c35905d5 0x14742a54c2d89f6 0xa842fe860f185a 0x192c3f6882b12de)))) (q (q (q (w 0x19442e286690c9a 0x174463a460f907e 0x200c307883b0ce6 0x1a4429f83e9108a) (w 0x12ba29fc3e9108a 0x169c634460f8906 0x11541f488451732 0x312441d4b998a7e)) (q (w 0xfa442288030ca2 0x20ac1508c2c9893 0x18cc32684d50fda 0x30ec6248b990c5e) (w 0xfa442284cf1006 0x111463e44cf8a7e 0x19ba267c53f099e 0x320c3ea48038b92))) (q (q (w 0x1a441f48845099e 0x14fc23583e9108a 0xfa61f48845097a 0x402267c327058d) (w 0xfa461a453f81d6 0x2e6604080b687d3 0x5541bf4c2d88de 0x1c403a83949877)) (q (w 0x31a6273848e9893 0xbf24b9c48312e5 0xad44714c7586a2 0x7f40ff82f905e6) (w 0x16ec41d87d50386 0x31f61f4883f0b5e 0x312463fc2b705f1 0x16ec41d87d50386)))))) (q (q (q (q (q (w 0x20aa624c3e90b5e 0xe6c08080cf0926 0x196441d4c81872e 0x321e32a8a1e990b) (w 0xdf2644c05f0209 0x17b42bb4c8b86a2 0x323e22a8550991b 0x20cc335860317c9)) (q (w 0x192c25e85c117e6 0x15741f486591902 0x31266248c7c9923 0xfa432c882b1886) (w 0x31f62df8c91108a 0x20ec41585af1885 0x12f461a4c4398fa 0x30d66408c43108a))) (q (q (w 0xfa46108bb31065 0x30d42d38c4a9767 0x28045d9864d0fda 0x2ece6108833097a) (w 0xe6c41585b5183d 0x20dc5d98845072e 0x70c17c4bb3986a 0xd401f8102983f)) (q (w 0x14c02a8bc68207 0x322c1794c218cb6 0x20f432282f8986b 0x27264e482f69887) (w 0x169c2d78c851891 0x172c50f4c4987d2 0x19545d98103077e 0x2ece4158c2507d2)))) (q (q (q (w 0x2ecc4228c4918dd 0x309632782d89767 0x39416c4c49855e 0x15d2625c64f031e) (w 0x63c6244c6f8bda 0x3206193837e98fb 0x64009801d0e85 0x3b43a14c8590a6)) (q (w 0xf645c04c9181ca 0x2e0632b84ad095e 0x324e07180e90e85 0x325627e80810271) (w 0x196c2e584bb143d 0x63c15882d4943f 0x22ee13f88ba992f 0x32660df828103fd))) (q (q (w 0xf7264dc65905e9 0x32762ce859f0cae 0x327e20c84c307ed 0x32861ae835f0d81) (w 0x7f2651c0410335 0x6d2652c20104ba 0x329e2c6859104aa 0x1aaa654c55d1079)) (q (w 0x462655c0d501ba 0xc141114cad8616 0xac3558c9e995f 0xb1c33f82c90cfa) (w 0x32ce22882f29963 0x522416c82d0591 0x1be45954cad995a 0x1a1c1af835d086a))))) (q (q (q (q (w 0xcc433f4cb58d16 0xf4c22784b4996f 0x12fc0804cb98132 0x32f625c84ac9977) (w 0x2e8a654c5c31951 0x19f420c8ae9045e 0x2afc0c14ba38cfe 0x1bcc35386df01ea)) (q (w 0x13c2514cbf8dee 0x133a660c0f505da 0x2212661c16102ca 0x330c3cf4cc58a22) (w 0x331e23b862a9987 0x332e3da8cc98f62 0x1c403a88d70e71 0x1e6c63e87bc91af))) (q (q (w 0x293a666c5b10b52 0xf1c2c84a4f81da 0x33461a8837e999f 0x333a669c3671739) (w 0x27ba66ac16702c6 0x1ec24f7c6550c9a 0x58466bc56f075e 0x172c3de8cd982ce)) (q (w 0x2fac3da4cdb8b4e 0x336c33784bb0f62 0x1ee432a864d0f82 0x12ec6654cdb93de) (w 0x19340b381650cde 0x332e66d85c50caa 0x74a50dca1b0f55 0x12d42df85cd13e2)))) (q (q (q (w 0xbe41a8868b0a12 0x1ed432d888114a2 0x18ac23a82af08ee 0x336e3d8816502ce) (w 0x58466d8cd70f79 0x2d6266bc5a702ce 0x70439c4b5982aa 0x31f462582f901da)) (q (w 0x5845ff4cdb855e 0x337e3de8cdd82ce 0x7fc0fe836d11c5 0x1ce40e0807105e6) (w 0x335c3e280e501da 0x196c66a87b499c3 0x338432c87c1199a 0x32ba666cccb0f96))) (q (q (w 0x1d41698201046a 0x33863e2815f031a 0x26ac3bd84f51735 0x1f140af82d30f62) (w 0x70c3e085a914a2 0x336c3de82af05f2 0x2e6e66587cb199a 0x255466dc6330199)) (q (w 0x2e6c0c382230616 0x1f140af8ce10e72 0x7044408a5119ae 0x2e6e66682af05f2) (w 0x335e07280ed0e71 0x333417c81c11736 0xdbc1794b9b855e 0x27ea670c1bb199b))))))))) (q (q (q (q (q (q (q (q (w 0x16ec3cd49fb8392 0x332c3e58b9b19c7 0x339623880b49997 0x13a4673c3e3092d) (w 0x9e43b08ce50f72 0x1f042c883690f4e 0x73402b87b10ef6 0x59c0678cd701d6)) (q (w 0x78402f8a9d04de 0x1e6c665816102c6 0x220415782f91736 0x58c0f0805f01fa) (w 0x2e6c3cd8ccb02c2 0x1ed466a87c08ec3 0x332c3b0865b0cb2 0x2e6e61081048ec3))) (q (q (w 0x332e0b2816305d9 0xf9a66ac351181d 0x19345d04ce5882e 0x33ae21283bc99d3) (w 0x5943b089130f45 0x1744337476182c6 0x193425d8b8299db 0x2e0e3b087a70ca6)) (q (w 0x33260b381651991 0x1a1a5c1cb830f6a 0x139c44e4cef8a22 0x33ce2f4867c99e3) (w 0x3ac3d8899d0ef5 0x28745c04cf5819e 0x33e625c810099ef 0x2dba67dc075020d)))) (q (q (q (w 0x246a67ec3af0b6a 0x63c46b81fd037e 0x1ef432785c31866 0x1ee43d884e719fa) (w 0x1f2c3e2815f19f2 0x335c3b087a71706 0xc4456f4cff87b2 0x33fc3cd8ce31a03)) (q (w 0x2e0c3e583d919ae 0xf9429a87b899c7 0x13d424b85090972 0x1ec43bd84b50962) (w 0x340456f80cf01d6 0xf965c187cb0b76 0x15d42bc85eb0779 0x15740c78bd319ff))) (q (q (w 0x139c3de864f0b86 0xf943cd87b119ba 0x2eec3dc865719c6 0x335c46b4bd38cae) (w 0x63c10081c511af 0x1ef414b8a430c9e 0x1e6c5e985a70b6a 0x195c5c187cb07ca)) (q (w 0xf9667187610f4e 0xb64680818f0f35 0x33f43de89d7019e 0x1e9c444877b09ea) (w 0x2f4e5c187cb0ec2 0x7ec16c81c519ad 0x16ec3cd8297031e 0x33f43de8bd30b4e))))) (q (q (q (q (w 0x22243d8877b09ea 0xf94319864708ea 0x1d843d38b830f96 0x246c64b822287cb) (w 0x15d40df85ed17a7 0x193c2ae818f03f6 0x16ec3de879b052e 0x1f140af85a70b6a)) (q (w 0x1d843d38b830f96 0x7ec0df8bd299af 0x1f140af82970bda 0x63c2ba87610f4e) (w 0x2f4e2e1855d0c9e 0x33625a9c1bf16a5 0x2f4e5e987bd19ae 0x1ed466b8cf51a01))) (q (q (w 0xf965e9879b07ca 0x2f4e3278339192d 0x804327807111ad 0x63c5e988bb0b9a) (w 0x1d843d387c502be 0x1f042d88d008ec3 0x235e5c187cb07ca 0x1ec43bd84f519cd)) (q (w 0x164446b80cf01d6 0x16c40b3816315be 0xf943e087610f36 0x33623b0cb830f96) (w 0x1f043b087bd0b52 0xf965c187cb07ca 0x16743b0c44b07b9 0x2b7e03880fc91af)))) (q (q (q (w 0xbe403a82b70e71 0x19640e18adf01fa 0xa5c2e381fe8e73 0x1e6c2dd81e09707) (w 0x58c07e873900be 0xf946614c9782c2 0x335e46b883c9987 0x62603a81890401)) (q (w 0xe2a66cc2b505e9 0x139c2484ce3852e 0x33d62da8cdc99cf 0x1e7c0b081650595) (w 0x19543354d0187ca 0x341622285549a07 0x33724fdc65913f5 0x70c1ef4cdd8b72))) (q (q (w 0x172c66e87bc9a0f 0x1ed42e889de8f7b 0x330c3d386931992 0x33244ef87b499bb) (w 0x342666187a70d26 0x1eae31986350f55 0x33743cd87bd1a11 0x1041de47bd8f62)) (q (w 0xdd41c787a699bb 0x34261a8831504de 0x337e2d385cd19bd 0x1e9a685c4710aa5) (w 0x25aa686ccc304ae 0x330c3d387c502be 0x34242dd8a9c82bf 0x1e6c0af87a3181e)))))) (q (q (q (q (q (w 0xc54199877b1a1a 0x1f2c0b08165058e 0x57e1f2879f0f7a 0xfba3bdc3150725) (w 0x3e466547a780be 0x2e664800b000e 0xa5c3d18cd50715 0x16ec3e0879b0e72)) (q (w 0x1ce63de87cb0b5e 0xf9c342858f07a1 0x17a41f88b250a6a 0x1aec35f873b0e3e) (w 0x1c0b18c0f0016 0x19ec67a8cc9040a 0x59c315848b09ce 0x1ef43e58d0102ca))) (q (q (w 0x337c14b861c800f 0xfbc2f9879b08aa 0x1f0402f858f03c2 0x1c3d18c9701fa) (w 0x122c18a85e30e72 0x33c31582c70cf6 0x5940b186991a02 0x1ef43e5816702c2)) (q (w 0x139c0af83e50f3e 0x1ed425c87b10f72 0x340406781011992 0x2e1ce8730800f) (w 0x1ca20afc39d0e49 0xe742ad4161873a 0x5961ce872a82c7 0x294a0b3c5a914c9)))) (q (q (q (w 0x16a457d42058b52 0xf963288be4873b 0x22ba1f8c64f1811 0x1944609448b8ca6) (w 0x1c7e32d88c28ab7 0x327a392c5c71931 0x171c5a947298baa 0x1cc62788ae68e57)) (q (w 0x2f3239cc65b178d 0x195c65c479b802a 0x1e8e2d68a9a8f3f 0x168a3d8c65b0969) (w 0x312a2cfc59f0c72 0x13c457145a38566 0x103e208840e8f6b 0x2c923dcc41115cd))) (q (q (w 0x5e445e47bd89e2 0x136427283f68f83 0x1f2e2ac894a8f8b 0x24da457c5bb17a9) (w 0x93417f80bb15d6 0xbb40ef82cb058e 0x1c0d582a11292 0x77c11482c6926f)) (q (w 0x8a60d582a1126e 0xb2a49bcaed03bd 0xfa415082290046 0x6ac2d681e105be) (w 0x1e8c2eb81790ab2 0x252e0b0862a8453 0xf1c07982e30d56 0x127c250868b0792))))) (q (q (q (q (w 0xec400382df07d2 0x11dc2478477075e 0x2a6e0bf82ca94cb 0x29f254ec477127d) (w 0x32ac3e24ae38356 0x2b9e003893f0926 0x163a576c5d11a05 0x269e127824d134e)) (q (w 0x156457dc3c70b19 0x2c3e4388b0e96a7 0x6d25e3c6250921 0x7040fe41b5808e) (w 0x3c0784bcd80e2 0xaa41764bd5802a 0x263c2474be581e6 0xb45964c0989e2))) (q (q (w 0x1c248848f0cfe 0x1a6c35880de965b 0x10cc1f64c0f800e 0x612609c3c3114e) (w 0x3b45e04c4b844e 0x32660728100992f 0x327e23081530a75 0x1d407e4cb989de)) (q (w 0x332614b81f89987 0x41a665ca190715 0x18b460f4cd583ea 0x743b14cdf8c6a) (w 0x33d63bb80190026 0x14d2680cd050a9d 0x3d46074d0389ce 0x13f42a84d0581e6)))) (q (q (q (w 0x1314240455188d6 0x1316195867e8903 0x4ec1338241195d 0x9060a581490272) (w 0xbac174804b01f1 0x342602d84ac995f 0x1532686c0550959 0x145c3604ac19582)) (q (w 0xf9a687c0070a2a 0x119c0094d118b6a 0x1c4c5446d88da 0x27d600389f49317) (w 0x1a6a54ac0071529 0x1c006469b800e 0x1a7e003869e801b 0x1aaa49ac0071269))) (q (q (w 0x1c35046ab800e 0x1a9e00386a68d43 0x1be237bc0070ded 0x1c37946f9800e) (w 0x1a9600386a48de7 0x83a377c0070ddd 0x1c4cb420f800e 0x2d160038b44932f)) (q (w 0x2cba360c0070d81 0x1c5684b2f800e 0x32d60038cb495a3 0x20b2650c0071941) (w 0x1c658482d800e 0x2e8e0038ba29963 0x32fa655c0071955 0x115c3604007800e))))))) (q (q (q (q (q (q (w 0x1c40e081fe997f 0x345625d88489a27 0x345e07180e9108d 0xbe268cc6a70ded) (w 0x170c2ce4d1b9126 0x7e268ec55d0386 0x180430e4d1f80ee 0x8fc119861c8c03)) (q (w 0x60c35386e29a43 0x349603b81049a47 0x412693c64b15d9 0x24844238d2980e2) (w 0x34ae2ac8bfe9243 0x7400980190eb5 0x1aac1fb4d2d90d2 0xe141a98b2e9a5f))) (q (q (w 0xb1433f435386fe 0xd545d182c69a63 0x34ce3128627064e 0x34d60d7835f1291) (w 0x121469bc65b095d 0x34ee0bc82ca9a73 0x34f60ff803303f5 0x4fa69fc4b90aa9)) (q (w 0x266a6a0c2450486 0x350e2cf899b82d6 0x3516323863b05ed 0x13e6381873509f1) (w 0x1cd65c083df0959 0xb1c164802b1a45 0x90c11c838e9a47 0x1a2412a89488473)))) (q (q (q (w 0x124c1628570871f 0x164a6a3c3af0b6a 0x57c1e481b10bee 0x1b041fb87271956) (w 0x145c1e1849e8363 0xf2465581609a93 0x1a7c45a4d4b878e 0x35360be82c6916b)) (q (w 0x195c0e283d90b41 0x354605d8c0e9a9f 0x14ec24884571269 0x17ea6a9c3a90762) (w 0x6ec4ac4d55849e 0x256632a82f305ee 0xef26abc3a91a5d 0x196460f41038206))) (q (q (w 0x35661b48812983f 0x177c2ee85c507c9 0x356c25e88689ab7 0x2dca6adc38913f2) (w 0x9bc0f28b7380d2 0x1f926aec1790b6a 0x21f46ae8d5f852e 0x2c4c2ce4d5d9ab6)) (q (w 0x15d2589c5df0bba 0x18b466ec57319ba 0x1f942dd80691626 0x9bc67a85bf052e) (w 0x176c204840507fe 0x21c46ad887d0bbe 0xffc66e4b139aba 0x2c4a66ec5df0bb6))))) (q (q (q (q (w 0x16ec6af4b138536 0x347632c8d1c9abb 0x1e5a6b0c5110d15 0x1541ee4d638666) (w 0x359e6b189089acb 0x2a126b4c57710e1 0x1a40f24a858cb2 0x35b60bc81e49ad7)) (q (w 0x177c2ee81f31835 0x167402d859a9837 0x35c62ef85dd1adf 0x17740e689f10b49) (w 0xebc2494d738bbe 0x193c0678b0f1aeb 0x18a40b882d505a6 0x7b43f282e903be))) (q (q (w 0x10141ff826f0342 0x204c2d387fd0812 0x35e64ce87969aef 0x3f46bdc0cf01d6) (w 0x16941ec805510be 0x17746b88d731aee 0x214c3fe83510bbe 0x21a464783e69aef)) (q (w 0xebc67e84d709ce 0x129c324864f161e 0xffc2f083dd0952 0x169c2ef8409080a) (w 0x285c1f344a78782 0x33f426b84e710d2 0x10243278b0f075e 0x21f41e0840507fe)))) (q (q (q (w 0x31c38a4a178b4e 0x178401e82d70c92 0x7b40e74c8f8bbe 0x8742ee8a170b4a) (w 0x73a50bc2df0bbe 0x285c2ce8d7d852e 0xe242ef821d0bba 0xb7c58987fd10a6)) (q (w 0x129c2d24a179ab6 0x35f42ef85dd0b3a 0x214c10e82df142e 0xe1c1c48d77191e) (w 0x356c43e8b130ffa 0x35ec42f44a79ab2 0x129c316865705ae 0x214c58987fd070e))) (q (q (w 0x85c60d819c894f 0x285c6bd82d2942f 0x3024393815f0abe 0x174c23b85150c56) (w 0x10ec007857f107e 0x12d250bc68b0d12 0x285c59a8c1b87b2 0x10141ff868b0a12)) (q (w 0xa7c42983510812 0xe1c58987fd0c8e 0x3f250bc4a70c7a 0xe1c647ca3301da) (w 0x129c1598a170e2a 0xf2253cb130ffa 0x33d201ec62d0c7a 0x5c43f2829b1ad6)))))) (q (q (q (q (q (w 0x21c4327857b031e 0x10141ff826f19fa 0x139c2ef85db0812 0x129c43b887d0b5e) (w 0x12e44298d2d077a 0x102420283ff0976 0x214a50bc387191e 0x2c4e06780eb1af2)) (q (w 0x1a242c3c58705d1 0xa7c23b83510c56 0x2c4c46f881305ae 0x285c42f84a710ee) (w 0x6ac1744d5b870e 0x356e6ad88529ad7 0x3f26bbc51114c9 0x2c4c169819d03e2))) (q (q (w 0x285c42f8d5b0c9e 0x285e1c38c8f042e 0x356e50b8b130201 0x18f416a81f3180d) (w 0x85c32686730cda 0x285c1c48387191e 0x35f60d581e29af3 0x1c440987e5115e)) (q (w 0x1c54082805f1842 0x21f46ad8b351932 0x9bc6478a171af2 0xe1c204840507fe) (w 0x35aa1c3c4a710ee 0xd446ac8a178542 0x1ff425388771abe 0x16c46af4387870e)))) (q (q (q (w 0x323e25c8868894f 0x356632585cb19b9 0x6ac6adc2f31025 0x9bc03481e30342) (w 0xa6c67a87e5070e 0x129c1ff8409080a 0x204a253cd5910fa 0x13fc09f4b7f96fe)) (q (w 0x129e25388709ab3 0x35f26afcb1305b1 0x1ff4588881316e6 0x9bc42983af12d2) (w 0x1f942d68559070e 0x10142048b35094e 0x6ac4ab496987fe 0x35ae18f86f696e7))) (q (q (w 0x214a6afc2af1abd 0x67401e8315122a 0x18b444487971abe 0x2b8c40982af05ee) (w 0x129c2af8387042e 0x77a01ec9690fca 0x16b41c3826f17f2 0x1ff43f284a702f2)) (q (w 0x1ff40bc8b7f007a 0x129c2d6826f007a 0x2caa01ec2970fca 0xfc1de44a78df2) (w 0x193c169857b12d3 0x2dfe2ef85db07fe 0x357e61483e51a59 0x16fc58780691ad9))))) (q (q (q (q (w 0x102420283ff0b4e 0x21c43168574961f 0x6840b881790b3a 0x357403481e303ca) (w 0xa6c67a85db04de 0x357c43e82970fca 0x10242ef803d10ee 0x35762ee83ff080a)) (q (w 0x328e2ba8ca30ae5 0x357e2ef85db042e 0x18aa6b6c47f0c55 0x2c3c67a4d7982be) (w 0x10141ff826f0536 0x2c3e01e88770812 0x1c5267ac0e901f9 0x2c3c3f248d391a6))) (q (q (w 0x3cc2504b0f9aba 0x2c3e14b8b0e9abb 0xf443b838714a9 0x1c526bfcb0f0ffa) (w 0x53a6c0c0e501da 0x15c0a74d8380b2 0x3ac07281189b0b 0x26405480fd1b0f)) (q (w 0x88410e814b029e 0x2a61c38409080a 0x12a450e8c990741 0x10141ee87c90152) (w 0x2a458787fc8153 0x12a6282854e8153 0xe1c45385091b05 0x2a41ec885f0782)))) (q (q (q (w 0x2a6429803d10ee 0x26721c3c3151229 0x1e5c1c382d7019e 0x18f432b888910be) (w 0xebc43845058c5a 0x13d424b8b7f1b13 0x9bc2d381df02e2 0x6842cd81ed0fca)) (q (w 0x21dc42985050b4a 0x2a42ef85dd007a 0x1ff40758797019e 0x3ac3cb8387161e) (w 0x3f44298b0f0ffa 0x166c0f681cf00a6 0x35fc3fe85050b4a 0x177c10e85dd161e))) (q (q (w 0x214c054803d10ee 0xdf418a82da807b 0x1a4423886188153 0x17741f28b0f90d2) (w 0x214a6bfc5df0bb6 0x32240f14d8b88ee 0x177c2ce81a10b76 0x21f42ee87e504de)) (q (w 0x85c01e829d1afe 0xb46824c89843a 0x11dc4de8ac1091e 0xc9c2a684d710a6) (w 0x22cc1be8509065a 0x195c409885f06b2 0x20fc1e08c890cb2 0xa74238882704de)))))))) (q (q (q (q (q (q (q (w 0x2b0610e8217007a 0x22cc02b85091299 0x167c32c8813039e 0x177441385df0b36) (w 0x2532644c21d007a 0x195c1ee8d8d80b2 0x363e202821d0cb2 0x3646202849907b9)) (q (w 0x36446c9c4b910bd 0x2b042a18d8f1ae2 0x177423886191912 0x87410b829d0bb6) (w 0xebc6b44ac1807a 0xf726b4c5db074e 0x5c46b44d71880a 0x11540ef83e710a6))) (q (q (w 0x176c34c85bb0c32 0x21f456087e504de 0xf410b829d1afe 0x167410e81a10782) (w 0x35c26bfc5dd0bbe 0x195c1b885291b06 0x10141108d7f0cb2 0x2b0401e821d0812)) (q (w 0x38c1d04ac19912 0xe12644c0ff01d2 0xf4413826f065a 0x21a42908d0a9ae3) (w 0x185414e8d7102aa 0x209c10e82171582 0xadc50d4d71807a 0x322403983a1090a)))) (q (q (q (w 0xa743e48d710f2e 0x2b0401e821d042e 0x24d46344a1b87b2 0x194033845b08ae) (w 0x214c1d783eb07ce 0xf0450d84b910d2 0x169c3f2883f0ba6 0x286e56085bf10e2)) (q (w 0xebc18a84e7151d 0xbdc1a8885306fa 0x77c0bc87fd055e 0x21c401e882704de) (w 0x363e2908cbc9aff 0x16940d08d7f10d2 0x19642ef85dd1436 0x1f9456085a70b7e))) (q (q (w 0xfac1d788529437 0x22d42514d7f90e2 0x130c2198d2e9b23 0x128c1f380bb0822) (w 0xebc249848f093e 0x365641f85d308ee 0x10c6bf806710a6 0x1f9420283c107ba)) (q (w 0x2ba26bfc85f10e2 0x19f46078d97817a 0x33c169831509ea 0x214c1d78493091e) (w 0x5e403287fd1b16 0x77c0f18171004a 0x217c6bf85a50342 0x177c2ee86591436))))) (q (q (q (q (w 0x169c3f2826f107e 0x286e56085bf10e2 0x303c27084f30e4d 0x35fe41f85d30d42) (w 0x366607982a918c5 0x35fc6cdc3271031 0x124c24783c31b32 0x1941d784771b2a)) (q (w 0x13a46474d7f80ce 0x139c4344c8f9ae2 0x1e5c07580ff0972 0x18a44894c8f991e) (w 0x5e43fe8c8f127e 0x195c2d281a103be 0x177402f8d7f10be 0x209c2d3826f0bbe))) (q (q (w 0x16fc4388a1b1026 0x35c63f2803d1582 0x124c1ac80cf0151 0x1ff449a862d0c7a) (w 0x5e4218840f0b4a 0x6840d4817102f6 0x78c0f283eb07de 0x177c2e985dd1ae2)) (q (w 0x209c2d3826f107e 0xebc3f28a1b1026 0xf456085bf10e2 0x17c647848e8153) (w 0x1940338d9510be 0xf043f283af07d6 0x169c2df88710152 0x244a647c7fd1582)))) (q (q (q (w 0x18a4312856f03b6 0x366c6474d71875e 0x2a41e083eb1ae2 0x204c41385a7075e) (w 0x2b042df88711436 0x133a054c7e5007a 0x2b061508a1b82f2 0x171c054c0a910a5)) (q (w 0x35c614c8776991f 0x22c42ba4d7f82ae 0x176c110821d10e2 0x17745424d958bbe) (w 0x229c4294a858bbe 0x367607587969b33 0x4626cfc7fd05a6 0x166c06283a101de))) (q (q (w 0xb4c16a862d0296 0x313c4898315053e 0x6840e281e706e2 0x88410e87c90bba) (w 0x2a413785df0812 0x368601e882705be 0x36842cf8d8d1939 0x177c202821d0bba)) (q (w 0xdf26d0c03d05be 0x209c1378da3864e 0xd646d087fd007a 0x2a42e3803d104e) (w 0x369619387fc9b43 0x368440985c71509 0x22cc4094da18152 0x209c6478a851b4f)))))) (q (q (q (q (q (w 0x368428480a9007a 0x1b9c11686ee8153 0x36866bf8868991f 0x5443cb8ba91b49) (w 0xc5414c87771b53 0x9bc1ac8c4f0706 0x18f4316803d104e 0x18f43168da89b57)) (q (w 0x209c1378383062a 0x9bc6b8837d007a 0x204c52b803d104e 0xcb43cb4d719b56) (w 0xdf45d4c3151752 0x36b626b848e9b53 0x36be01e8327104d 0x204a4a2c4551289))) (q (q (w 0x36c61a882f306b2 0x9bc6d78db386fa 0x36526dac03d104e 0x343a6cac8710c9e) (w 0xd6445986890bee 0x20fc2e982f91026 0x2a443b803d104e 0x36e624e82ee9b6f)) (q (w 0xcac18d87b51b6d 0xf4413863510a6 0x36de05488770b52 0x15b26ddc2af05f1) (w 0x1e5a6dec22d0462 0x1ddc0a88dbf9172 0x9bc1ac83830532 0x37063fe803d104e)))) (q (q (q (w 0x35c46e08dbb1025 0x1dda6e0cdb50ffa 0x3ac3cb815100ee 0xdf41c1831505a6) (w 0x7c46dd881306b2 0x35c46da87fd1b82 0x35c601e882704de 0x37060388c990e29)) (q (w 0x368a6e1c1430275 0x2fac42f4da386a2 0x371e34888689b8b 0x313a6e4c5171961) (w 0x237445f4dcb864e 0x372c3fe4dcd8caa 0x372e1378dca9b9f 0xb5416c80eb0695))) (q (q (w 0x374e11082171ba3 0x217a5b9c5ad16e5 0x1a4432988691262 0xf441386730cde) (w 0x2dcc3fe864d1bab 0x2a443b826f10e2 0x192c6ea4dd78fca 0x37344094dd59bae)) (q (w 0x31c26e6cd711baa 0x37144294c7189ae 0x371605488770976 0x176c2ee8b0f1b9a) (w 0xf410b8d71053a 0x193c3fe4b0f843a 0x2ec06185730596 0x35a4350887102e2))))) (q (q (q (q (w 0x19403383a7075e 0x1cbc23183ed07ce 0x302428a87270e0a 0x11dc4de8d49093e) (w 0x176c2e983c710a6 0x21dc2d8883f0bbe 0x364e4348d930152 0x22cc6adc3511ab5)) (q (w 0x373601e88270d16 0xcb43fe853f0f2d 0x153426b867f064e 0x209c2388dcd0a12) (w 0x87410b803d053a 0x37560d589129b9b 0x21f44348d931b99 0xf414e809b161e))) (q (q (w 0x35c43f2821d042e 0x6ac56c89129b27 0xc6c19586c09b9b 0x37661d787ca9baf) (w 0x2bcc6d2c2af1b49 0x9bc1c2838306a2 0x21c26edc03d104e 0x1ff46af82c702f2)) (q (w 0x2bcc14f8635055e 0x357e3f2835106ee 0xbe401e8da5104d 0x376c6af8da586fa) (w 0x209c6b8826f0cb6 0x1a7c45b4d5f807a 0x19c6edc2a9116f 0x35f4177891300ca)))) (q (q (q (w 0x357c40981ab06b2 0x1f942d8883f0932 0x21f46b880a910ee 0x9bc01e8827161e) (w 0x37346ad868a9abf 0x357c42f8511078e 0x2c3c43e85b11b26 0x2a443b803d104e)) (q (w 0x21c2587cd710fca 0xf1c4fb4d5b94fa 0xf3c07a8a2e93ef 0x28be0d589f6879f) (w 0x1c526afc1551b39 0x38c62a4d7181c6 0x367626f867a9b27 0xc54193832d1b3d))) (q (q (w 0xf4413826f06fa 0x6ac56c82e89b3f 0x217c1e38d9895b3 0x214c3388a9c9b33) (w 0x185424c8d990a12 0x2c3c2e588710c2e 0x358230bc0a910ee 0x24c440982f306a2)) (q (w 0x185c434803d104e 0x185446e8ba08c2f 0x185c42f8653161e 0x2dcc67487fc8ce3) (w 0x21dc13786711026 0x21c430a87e50152 0x185c42f8b0f0b96 0x373a30bcb0f0ba2))))))) (q (q (q (q (q (q (w 0x191c627831505aa 0x209c13784b50c66 0x19c658781f3007a 0x101410e8d8d07bd) (w 0x19c401e82df0152 0x209c1ac89908ce3 0x14844348d7f007a 0x19c24c8c03d104e)) (q (w 0x3732338c9911b56 0x21dc58785a70782 0xf43f288270152 0x18b431e82d49323) (w 0xa7c31982d49aff 0x1ff40b88d7f096a 0x244c50b81df062a 0x169c1378991189e))) (q (q (w 0xf44138359161e 0x21dc33887e50356 0x209c1ac8b150152 0x36c46d24671807a) (w 0x196c01e882704de 0x36a2338c6711026 0x264601e882704de 0xbcc17c83510c5a)) (q (w 0x369606a88b49b33 0x1ff413783271869 0x30d601e88271b32 0x1ff44c88db7189d) (w 0x9bc2e688711b6a 0x197442f887d161e 0xd6405486710c2e 0xf44138c351026)))) (q (q (q (w 0x37346dc868a8c2f 0x1f9432ec1ab06b2 0x169c61a88130c2e 0x209c0548877161e) (w 0x185e338885f007a 0x1a8434280bb1119 0xfac0ed80650b26 0x1bcc2bd83a7078e)) (q (w 0x5cc1aa835b10e2 0xdf40b8817702f2 0x1ff419382c70592 0x1f9432e8813055e) (w 0x20fc2ef85db0ba6 0x21dc58785a704de 0x217c01e88270152 0x185c31a829f0ce2))) (q (q (w 0x209c1378db29323 0x343c4594c35807a 0xabc18d8b8d1026 0x30d41938dbd0ffa) (w 0x21c42ac8b530bee 0x21dc41f85d30b9a 0x185c338885f0152 0x209c58785a71322)) (q (w 0x7ac0e94617807a 0x79c2ba467180a6 0x185c2ef85db03da 0x2c3e02d83de9323) (w 0x2a430b86710209 0x16bc43b4b8d843a 0xdf26ccc0a9186b 0x256c40983271196))))) (q (q (q (q (w 0x26443fe862d0c6a 0x68413788711b2a 0x185c0f6803d104e 0x12e41e3885e9b53) (w 0x36a45c681671b57 0x2a443b86170342 0x127c3428d9e9b53 0x36ac42f859308ee)) (q (w 0x1f940ef81710972 0x9bc5c68d991b52 0x2a443b86170342 0x1ff25c6c86910a6) (w 0x15ec6ccc64f12fa 0x77c0078171077a 0x8740f687e503a6 0x9bc2ef85db07fe))) (q (q (w 0x209c5c686170342 0x2a443b85af007a 0x366466e4d9f90a6 0x209c5c688531b3e) (w 0x55c0354d99807a 0x1a7c1c283ef0d5e 0x24d423d8daf08b6 0xf2c2b78ae702fe)) (q (w 0x20fc2e981d7075e 0x10e42ac885304de 0x2e342d4816714a6 0x3664438803d104e) (w 0x185c0d080a910ee 0x68413789570fca 0x366443885a90c2e 0x2602035c0a910ee)))) (q (q (q (w 0x214c16980cf09ce 0x1ff45c68d9910e2 0x1abe30b81e700d6 0x1abc573c31512bd) (w 0x36fa357cb8d10a6 0x19c401e882702aa 0x367e10e80a90c2e 0x1be43e286850a6d)) (q (w 0xe141c1825905fe 0x1f940ef81751b3e 0x174c03587fd0d5e 0x10e4429826f107e) (w 0x2e342d4816714a6 0x3664438803d104e 0x185c0d080a910ee 0x1c54077834a80d7))) (q (q (w 0x23c449e8649018e 0x85c0ea8655055e 0x177c110821d0bc2 0x19340f380a9007a) (w 0x1abe30b806b10fa 0xc5401e8967104d 0x259e01e88271abe 0x7b4035834f10f9)) (q (w 0x1ac43e86910c2e 0x7044b0881294a7 0xa7c01e88270d5e 0x259c32682d50d5f) (w 0x185c0f38a5310d2 0xb624b3c06b10fa 0x19340f389670d5e 0x1abe035887d0c2e)))))) (q (q (q (q (q (w 0x199433184bb1759 0x75400a82bb13fe 0x88410e85e105be 0x21f405485df0812) (w 0xaee357861700d6 0xf441384bd1b41 0x19c4082806b10fa 0x198e30b821d0152)) (q (w 0x2a433884bb0209 0x1ac43e8617043a 0x270c1a8838092cf 0x22fc193866304de) (w 0xaec409861703da 0x1abc3fe806b10fa 0x356a15dc03d104e 0x217c15d86651322))) (q (q (w 0x684054887712ce 0xaee30b806b10fa 0x139c23b8d69091d 0x12ec434885310be) (w 0x21f415d8673097a 0x185c0f381ed00d6 0x172c6ec887083cf 0x21f405488770b4e)) (q (w 0x7b60f387e500d6 0x1a444348dc5179d 0x79c10b81d3053a 0x21f40548617043a) (w 0x2a7215dc03d00d6 0x217c438838189ce 0x11c425d864b10d2 0xaec30c86730cd6)))) (q (q (q (w 0xa742ed85dd03da 0x74432a803d042e 0x2a430b821d03ce 0x121a01ec06b10fa) (w 0x1784157864919d2 0x19340e886550bbe 0x1ac43e803d0ffa 0x8740f381d3002a)) (q (w 0x7b620480a90c2e 0x121c0f6861513b1 0x1ff432682af0c92 0x177c20485e1007a) (w 0x74432a81d3002a 0x2a430b821d03ce 0xf6429806b10fa 0xf42ed85dd0c35))) (q (q (w 0x2a632989d880d7 0x214a0f3c69300d5 0xf430e84551a06 0x217c28885db0bba) (w 0x214a054c64d0152 0x257c42941ed97d6 0x209c15dc327053b 0x371c05487fd03ce)) (q (w 0x258c409406b80d6 0x177c2ee8a850b3a 0x79e0bc82c68153 0x214a2f0c5c500d5) (w 0x1a4c5d0885f0702 0xebc3e587e48c2f 0x21dc03585a70ba2 0x214c2f0c5e10c33))))) (q (q (q (q (w 0x185e30b864d0ffa 0x21a434a84bd0cd9 0x17843fe46178c2e 0x178642986170c9a) (w 0x17441e38ab90fc9 0x217c2ac806b0b4e 0x195432988771026 0x21c22f0c5e10ca2)) (q (w 0x178603585e10b96 0x14d230bc4ef0f2d 0x11dc24746638a22 0xf1c4ea88528ccb) (w 0x171443b85a710be 0x115403585cb10e2 0xf42ed85dd0c3e 0x33a430c87fc8c3f))) (q (q (w 0x21c430f88530b8a 0x21da30cc06b0b96 0x1a4443485c503da 0x360a0f6c06b0c32) (w 0x191c1ef89f106e2 0x87428484af095a 0x1c5230fc4050442 0x1ddc5e7879b143a)) (q (w 0x17142f0882702ae 0x1a44434806b0cce 0x1abe0f6885f0c32 0x217c30f8b6510a5) (w 0x199c348886903da 0x1ac2e286190cc2 0xf7a035c6af0bc2 0xda41c841ed80b2)))) (q (q (q (w 0x1866553885e8bc3 0x33f230fcd950fc9 0x14445ed466189ce 0x15bc0c0856a8ccf) (w 0xd0430b867e8303 0xa8c16346af862a 0x144c2fa86868f97 0x264626f8b4692cf)) (q (w 0x145424f49c3875e 0x1d1a4eac3c708fa 0x2a542c84a538d4a 0x2ae63538b2e952b) (w 0x118a5a3cb2f0709 0x10cc343472d8e5a 0xedc2b74b8d886a 0xd543444bad82f6))) (q (q (w 0x1bcc0d486a097b7 0x35a618f867c9ab7 0xbca6cac0230d41 0xe9c4744d998386) (w 0xd6c1aa86f69b3f 0x1894342849e9b43 0x21dc1e385910b26 0x220417986590342)) (q (w 0x31540e94da986a2 0x19646c284511b02 0x87444082f3029e 0x24ac6aa4dab880a) (w 0x17c42981e31812 0xbe46c081a101fa 0x15fc32c8d731b16 0x35ce157883f0ba6)))))))))) (q (q (q (w 0x52407e80eb0231 0x74c00a805700a6 0x362e2048221043a 0x157c33e82750bd1) (w 0x20c418a874703ca 0x3f416b870300be 0x174c23b8d7b1812 0x214c3f282af107e)) (q (w 0xbe43168dd302e2 0x209c3f28d731b16 0x31f44384d73855e 0x6840e081671b02) (w 0x26f26d7c06b10fa 0x1bb44298ca7073a 0x19fc33e85590e52 0x18b46e98ba91162))) (q (w 0x21dc1e38daf05f2 0x8746b981d7183e 0xabc16f883f0442 0x145428b85090d12) (w 0x21f44138da90d16 0x39d80d6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1182075622925584638699248678375628351238979588),(5,222108194734179),(6,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(28,125355601207437),(30,1925297),(53,2040043),(75,123708951216303),(84,74357608920976456218583093),(96,1270064574820999191),(100,1121523314164293729),(129,14497185989),(158,7564052382712138514580),(175,218259904036963),(176,224307217989731),(177,213861857525859),(178,216060880781411),(179,544992186539229222),(192,722988418740655753939327975428),(193,10773348923201055662084),(194,10773348927599370608644),(196,1044931882184417413),(201,105565801316508),(205,810742502202318980),(206,1026915284316102788),(207,1026919682631049348),(216,79328117737037440745130288590112979553569099470962709),(218,10846928735012546469897),(219,10847144907794660253702),(220,10847144912193109417990),(231,819750800968704134),(232,1035927981531660455),(233,1035923583082487942),(234,1035927981531652230),(243,454896551270432809),(246,126457663250575),(258,544996034964398118),(263,1806001728584532012),(276,463926290647785513),(284,1153051809688305837),(288,70730351792705522761941140),(297,30239925592079),(299,140750441906345),(309,131401304367238),(327,8633945523490613641361),(334,15771377724),(342,14905230450026009223186),(349,129199126356021),(361,103366241058964),(366,15905554492),(377,12752183462),(381,99517413433477),(388,74357940935336641697374386),(391,9076897086833086128283),(392,1212425),(393,9224227824150620029085),(413,8633945525139679756445),(420,436900847075696657),(423,140754200363233),(425,122105418783588137889505312),(427,463906499438460975),(434,1053948428495978658),(448,55531847475285),(451,12684271645),(455,34088551882799),(458,80273342496835),(462,8670834506389405892695),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,124804368744580),(476,11953940565911115702276),(478,13691822212),(479,15302434948),(487,3837386685925653004295),(488,12027736550504854511622),(490,999917878962151559),(493,126458200178887),(494,117661570228358),(495,126457663250566),(498,9187550532977523703905),(500,1491011),(504,1031424932129906845),(507,15053020595190753755202),(509,923326993851793540),(512,932334193106534532),(515,986377388634980484),(517,119860593524899),(519,468429892288651341),(527,77380034159485224383545516),(533,1067447680156934276),(543,4058707082415199346758),(544,140754200477925),(547,999917878559064212),(552,113260906021007),(566,8634089656273022886021),(576,14757823148216879308818),(579,119861130453138),(581,136904298914002),(595,33551602663459632861003820),(596,77379554490088415020286108),(598,122060287959238),(601,135802303979668),(610,6174548013),(615,35737685082148),(622,53332421115933),(636,2150173130585465956269840052797468),(640,15034196124),(642,9113750045331497066581),(643,1747456585514975276),(671,14496997533),(680,1153045214564819101),(685,9224493560170953719986),(699,1062977070777794724),(702,144296340263207871467024375518977994047492),(707,4095641109555126394930),(715,12950091770787864870978),(719,1071984270166769830),(721,125906229469331),(752,140750441865392),(756,1639370194458083372),(760,130307430383788),(765,1648378493358686254),(768,71335183682455599869984942),(775,1108007568822436055),(776,77682671420237203461447816),(779,129203086041181),(780,1058452027586551894),(783,1058473467928412200),(784,122058542899357),(814,3837386685926324232233),(816,815218059786330197),(817,53332488675408),(818,50583374045252),(819,824225259175288919),(824,1035925232752582793),(825,140754200363224),(826,74357940935341591244529847),(827,16846110906),(845,1751936540138848260),(846,436900846605959197),(847,1769950938648330244),(848,1787965337157812228),(849,414377898519330836),(850,1751958533056086060),(851,1823994134176776196),(852,3318039),(853,1842008532686258180),(854,945855437886095507),(855,1058452027989205089),(857,3252501),(859,3318037),(860,3350805),(862,3252503),(864,262470492037476332793191841836),(865,3350807),(866,3186971),(867,3219739),(869,3318043),(870,3350811),(875,3318049),(876,3350817),(878,3219749),(879,3252517),(880,3285285),(882,3350821),(884,3252519),(886,3350823),(887,1769972931565568044),(888,14646976032994075500562),(889,1783483730447679532),(890,14757656497436332810258),(891,1819512527466643500),(892,1842030525603495980),(894,3285297),(896,3350833),(897,14352044320389790793794),(898,14499618272979467206722),(899,14942340130748496445506),(900,117268165960611931365933084),(901,3350845),(902,3187007),(905,3350847),(906,129202415255684),(907,3252549),(908,3318085),(910,3252551),(911,968374537145360519),(912,3318087),(913,14647120165776485146642),(914,127005338443912),(915,14610298737421724516418),(916,15053034108739421585474),(917,1108012515215138985),(918,262472305868950137102397882384),(920,6778691661),(921,3187055),(922,67103352950438942177542276),(923,864795044384964763),(924,972895730301067430),(925,3219821),(926,80273342496875),(927,756685010740740136),(928,1026900988382969956),(929,80273342496852),(932,864771401797632064),(935,963850593599782998),(937,819735405523927094),(940,1035908187637710950),(941,1008886589873487968),(942,810728206269186100),(944,131406002446470),(945,657604719426961424),(950,1053969319149887660),(957,140750441807933),(963,8302034751047790600349),(964,1121499673590669445),(973,1121522765549723795),(975,69823399128548118870745222),(977,495452590638030889),(979,75323526479940),(981,9039940542793661210792),(983,3984965149811403989012),(984,999917328870719671),(986,57181383336013),(988,6778658893),(990,5704917069),(992,454893802491289620),(994,123314344747336099095494722),(997,32989308690468),(1003,9003042556542897651821),(1015,3984965149812410720297),(1025,9187586568371612352681),(1026,3837377668281373466660),(1035,9445777906967457898660),(1036,3837377668281373466665),(1046,2150098844208105591415719610859524),(1048,73752887527039391577047177),(1050,1117012568181407864),(1052,8560329705973257527462),(1054,8560329705973257527465),(1056,8449473576404574765204),(1057,574473093641759578005508784260),(1059,1116972980930379896),(1087,56631157776466),(1088,135252682399925),(1089,846776247090651269),(1090,51682885672982),(1091,779213455781740692),(1092,1098984424098644125),(1093,3837386676579804168214),(1094,56631157776406),(1095,53332622811168),(1096,7121298999746523095177),(1097,1071984270166614182),(1098,1013432525396541492),(1099,51682885394454),(1100,34088551882774),(1101,864796143829500051),(1102,50583374045204),(1103,8634089648575770771613),(1104,9003056068993060806820),(1105,981885336094474395),(1106,495453140528439366),(1107,51682885673030),(1108,131407076188334),(1109,468429892154327076),(1110,118210252169394),(1111,126455112474729),(1112,6863004042621361627236),(1113,6308765751),(1114,2435213424755130548228),(1115,3173137230899041058820),(1116,12147990664),(1117,8633945523490613698722),(1118,30240126828564),(1119,1121530463204868279),(1120,1153058410180911319),(1121,1107986125593845895),(1122,1153058410180837559),(1123,1098981675319328915),(1124,846776247359185044),(1125,135252212596799),(1126,1108020213004820678),(1127,104465886945415),(1128,106115154387079),(1129,9076856534643418120324),(1130,7305734904839054360711),(1131,609136625549358436973200851078),(1132,105007722922016),(1133,81919253839900),(1134,135256373387430),(1135,1098981675453816980),(1136,1842001935952134150),(1137,1053947328648847525),(1138,104465886994601),(1139,1044941227764777096),(1140,47834460618772),(1141,14161469606),(1142,46733808001044),(1143,122060488810638),(1144,1121499673590669476),(1145,77379886544991440625787077),(1146,8560158544446727987336),(1147,140750441922729),(1148,118209782366374),(1149,14429741110),(1150,1044941227764793480),(1151,35737819201558),(1152,292763116192899092),(1153,6174449693),(1154,6509994013),(1155,454896551270359060),(1156,32989040254996),(1157,6510051357),(1158,1121531562716569781),(1159,8302025743849005637831),(1160,1810492),(1161,35737819299878),(1162,5704744989),(1163,1121531562716496053),(1164,106115489980583),(1165,8633945525140149616802),(1166,6174548021),(1167,122055791108238),(1168,9150557930998719463544),(1169,5704687645),(1170,74357940935341591244529842),(1171,45633759518740),(1172,53332153090118),(1173,13540387581146570522690),(1174,274854729019115366590001463342),(1175,4949482416688577983912224267509798),(1176,53332152950839),(1177,53332622712849),(1178,262468981064678267941168398340),(1179,31435871794148946349441060),(1180,1941564),(1181,32989040255012),(1182,1121496924677243028),(1183,55531511914578),(1184,55531847458898),(1185,53332153114694),(1186,941305654608928785),(1187,1098977826827305021),(1188,34088551882790),(1189,1837524729771737138),(1190,999904682607755406),(1191,81919790981188),(1192,1941596),(1193,118761684983879),(1194,74357940971350594772287636),(1195,3837377660034230853670),(1196,75264266203021708254060706),(1197,35737819324454),(1198,436895898602479645),(1199,6510256188),(1200,91813583446066),(1201,91813583446069),(1202,90713266470932),(1203,6913007695),(1204,13691822229),(1205,9445786914167249453213),(1206,1026926273861558336),(1207,77380034159485224383807692),(1208,35737685065760),(1209,135254628827351),(1210,9445786914166779691165),(1211,454892702174330888),(1212,71939794175205103886893088),(1213,1153058410315186357),(1214,53332018733109),(1215,9187541525778134745284),(1216,55531511914516),(1217,135252883726514),(1218,468429892288561160),(1219,1548380),(1220,1026919676791791668),(1221,3911169162470698262572),(1222,1026920776303419446),(1223,6174646341),(1224,6107603012),(1225,1035926876180766772),(1226,1098981675453816996),(1227,14647138180723541983236),(1228,7084401004151520624668),(1229,8634116660276118233255),(1230,47834460299284),(1231,1564782),(1232,8412580039323250475072),(1233,9003042535651304448173),(1234,53332488224785),(1235,3837386668333064380454),(1236,47834460495901),(1237,8633927506343123763357),(1238,436895897662758932),(1239,1026920778719633462),(1240,1098977826827509908),(1241,8117414155483744444549),(1242,436895898602676292),(1243,136902151225532),(1244,122602056810528),(1245,1153027619626319888),(1246,47834460635158),(1247,30240126844950),(1248,53332488675360),(1249,6778740821),(1250,15905333301),(1251,7674638263315883761806),(1252,9076653868803640696852),(1253,468430991934488584),(1254,936843839980814476),(1255,963862685744357416),(1256,945853788819980435),(1257,936845491261546632),(1258,6912958551),(1259,46734747344916),(1260,1121531563521933527),(1261,990912327162503316),(1262,136905574113505),(1263,140754200363223),(1264,140750441922733),(1265,46732801359901),(1266,1121531008530169908),(1267,468429892288282644),(1268,9445786914167249608866),(1269,140750441849005),(1270,8412580035474758303764),(1271,136904298651829),(1272,1107994922022486151),(1273,8117414164280978415764),(1274,33551491928950896100589612),(1275,468430992404308006),(1276,140754200355032),(1277,8781695141208258961583),(1278,125352446599252),(1279,14496882823),(1280,136904768757976),(1281,77379886400858108460286109),(1282,1153058409375260853),(1283,1121524412534521910),(1284,1153050160420847778),(1285,8412525993378942713876),(1286,1153045214162247888),(1287,1153045214162247887),(1288,1153045214162165917),(1289,9445746397715938082973),(1290,9445746396066469306525),(1291,463904850171043881),(1292,1564766),(1293,454899300049502249),(1294,1769605),(1295,136904567349431),(1296,136904701681880),(1297,136904701649112),(1298,103366241058973),(1299,16711999713),(1300,436899746557460497),(1301,1053948428160475298),(1302,55531042127901),(1303,3837386689776091324457),(1304,8781713156156255903920),(1305,103366240837765),(1306,990895284665163924),(1307,123708011692208),(1308,56630687973398),(1309,9150400294014161690706),(1310,9076843046387410083975),(1311,124807187701924),(1312,124806717800596),(1313,1040457422433992870),(1314,468418346275381265),(1315,127005875388551),(1316,136901949841586),(1317,122058542801041),(1318,864795044049420444),(1319,125906229543045),(1320,135252212621487),(1321,1643872141999194156),(1322,127006345191605),(1323,12282282047),(1324,12281438247),(1325,1035933473250533440),(1326,122058542801063),(1327,122058542866607),(1328,14899667119),(1329,1013406682913538184),(1330,423388948346871863),(1331,468430992874070054),(1332,468430991934390280),(1333,9187491977383724376245),(1334,792725353370058887),(1335,9445786914166779773090),(1336,14429905059),(1337,46734747541533),(1338,9076870068535266418886),(1339,12953510054),(1340,819740898450972726),(1341,1035913683047817277),(1342,56631627538470),(1343,98966516015165),(1344,7785350250756844961924),(1345,1026919679208005684),(1346,1058473471284535465),(1347,64986515114354796263473287),(1348,860283745827127432),(1349,68916889132202542184505492),(1350,743151119899574340),(1351,56826191711672146827321412),(1352,1108003719927611487),(1353,382843355748802580),(1354,144297005627753958997277645950011090026500),(1355,106115489988671),(1356,6510305342),(1357,454892702778163205),(1358,55531511930965),(1359,968371786755506323),(1360,118209647952019),(1361,118209647976595),(1362,34088551628819),(1363,118210453495989),(1364,490947890224078898),(1365,81919321194564),(1366,53332421550148),(1367,1026918033095172228),(1368,53332421550112),(1369,5963285945831363328468749115490310),(1370,45633893752854),(1371,122058542555271),(1372,2150098845719447346883892655210500),(1373,1117015317564457080),(1374,981897982156210240),(1375,247725470047715335),(1376,454899300183744553),(1377,876604),(1378,53881573171255),(1379,118761685901510),(1380,6174498845),(1381,401455),(1382,30240126771220),(1383,972895731106496695),(1384,32038895664264827462058000),(1385,3984965149810598518789),(1386,58830852235300),(1387,1648373543945617454),(1388,3837386676580274069545),(1389,247725470584791078),(1390,876636),(1391,11342610567),(1392,6174416941),(1393,463926292795285545),(1394,6174548027),(1395,12684370005),(1396,490947890223923237),(1397,468430992672219143),(1398,1153058410180567209),(1399,3837377684772437008389),(1400,486445941273698372),(1401,968378385771675814),(1402,876638),(1403,6308765755),(1404,3837377684776262672452),(1405,495453140528414807),(1406,468429891147505705),(1407,53332622827552),(1408,6510207008),(1409,4362559520),(1410,468427692862652424),(1411,108312969494662),(1412,3837377682025805750308),(1413,468427692124020744),(1414,3837107435808439205893),(1415,126457663250599),(1416,118210252169397),(1417,129204764188759),(1418,1826878),(1419,118761685827679),(1420,6510207038),(1421,58830852235332),(1422,113811265822860),(1423,1958079),(1424,127008023109777),(1425,698225385275562317756112273426),(1426,6174679117),(1427,269902968788186869195566759980),(1428,269902968788186869195566759997),(1429,1837529677708247086),(1430,17614137136308263362734176921129730054),(1431,14905446628855839596585),(1432,35737349513248),(1433,9076843046387410460847),(1434,981902380337037398),(1435,53332488593440),(1436,6936790980428728860757),(1437,292764215503298592),(1438,292768064599228445),(1439,116004651442244),(1440,74357129233564145076109397),(1441,752191854459822088),(1442,2150168177918171692144604718940204),(1443,122105418783588138090831904),(1444,468430992873914404),(1445,3837386668332527419400),(1446,1819515279198765102),(1447,1153027620231151761),(1448,122060287959111),(1449,495453140528439383),(1450,108308875231240),(1451,3837138965954975301639),(1452,53332622712861),(1453,6510092317),(1454,14942340134597927993410),(1455,14610298741271156064322),(1456,121502544691217),(1457,53332018831392),(1458,53332622876704),(1459,134153036538019),(1460,869298644079370268),(1461,1108007568553951303),(1462,81920395018325),(1463,6678189784575616131140),(1464,869294244891959444),(1465,3800484172986658979881),(1466,1098984424098521116),(1467,936844939492442252),(1468,35738288914461),(1469,986391683024453772),(1470,609136625549358428175966994566),(1471,1058471819131396260),(1472,8523395679932774629508),(1473,1040437628137422984),(1474,114360954527884),(1475,792713258406576263),(1476,15089670863666976956420),(1477,35737349496864),(1478,663631),(1479,1153045214162190543),(1480,468430991464718404),(1481,468430992672694351),(1482,515041091276020755919761637440),(1483,12013289554),(1484,7674768869354344947848),(1485,118761685704839),(1486,9076653868811560542377),(1487,7248289845),(1488,140754200461527),(1489,32039559756063628331434021),(1490,136904768684225),(1491,436900846606229533),(1493,999912377309855878),(1494,3837377684775725506565),(1495,73752887684667028473708692),(1496,1035920279111000104),(1497,67),(1498,815243901530341404),(1499,126457663250569),(1500,74357424422002278482460809),(1501,135255031472338),(1502,1044961021390258340),(1503,74357719596934552016199815),(1504,118757189099653),(1505,990895282651758725),(1506,990895283725639813),(1507,54432000286740),(1508,122602056810576),(1509,9076834030941080019078),(1510,1044935730206638215),(1511,14496702599),(1512,140754200338648),(1513,1031430430090764457),(1514,98966516703367),(1515,73753035317174659844440212),(1516,9113515823514512384134),(1517,7382507579),(1518,9003056068993060610221),(1519,1153058410180968679),(1520,140754200461543),(1521,756691059061342248),(1522,47832447107091),(1523,136901480038575),(1524,9003074085041173471396),(1525,56631359103061),(1526,83722024154955344087973954),(1527,56631157776469),(1528,10537279621),(1529,1121526065091354820),(1530,55012323650655255618715782),(1531,1153052358302605393),(1532,12752183335),(1533,1121527164602982497),(1534,1153058410180960485),(1535,468429893161099300),(1536,56631627522084),(1537,70729281746455554384216209),(1538,1035925232349929606),(1539,9187527981989809660036),(1540,5704925261),(1541,50581897322528),(1542,52232909922324),(1543,19949194611137382822494212),(1544,77379886400860857574842516),(1545,468422195707240456),(1546,463901001544704022),(1547,5704785949),(1548,6510256195),(1549,9076838537839242788999),(1550,9187491980684071469264),(1551,127005875388585),(1552,972895729294057607),(1553,14496727049),(1554,1031423832416878740),(1555,1153058410180960472),(1556,136904768757953),(1557,1013431976714764481),(1558,923334691171475592),(1559,53881573138485),(1560,8633945524590058242210),(1561,1031427680908943508),(1562,129208052293737),(1563,5839020054),(1564,292766964349378577),(1565,436884902144081949),(1566,382841706011574301),(1567,122059818131646),(1568,1031423831812767891),(1569,74357498235990273332420774),(1570,1040450275608510662),(1571,1114133),(1572,1031424932129833108),(1573,10773348927599706152964),(1574,75323526398020),(1575,35738154885168),(1576,1108004270019068111),(1577,16711950484),(1578,11342610577),(1579,9445854496202428293336),(1580,15033098307),(1581,35738154885152),(1582,1044928033423761544),(1583,292768063391268881),(1584,1121499673456427156),(1585,35737819299862),(1586,9445854497302812336344),(1587,1121531562716496083),(1588,53332018872388),(1589,1121530463204942039),(1590,73753035317191154062360708),(1591,9003056068993060544676),(1592,121510061416542),(1593,9003042531802678108308),(1594,1107986125593821247),(1595,70126183859670450447646854),(1596,1013428677844263047),(1597,9003056070092773687460),(1598,1031424932129874068),(1599,135252212498579),(1600,35738289086496),(1601,140754200232105),(1602,119860593524820),(1603,1121523865933775031),(1604,7969889745239352082566),(1605,105007723020336),(1606,1044961020786090148),(1607,10884056418588134064165),(1608,99515802632276),(1609,86321663098964),(1610,8301958157414907936913),(1611,118759403692165),(1612,14496997523),(1613,1040435979809603750),(1614,71939646596776409689276550),(1615,53332488200209),(1616,262470492037476332793527459884),(1617,604186074354943536044875022504),(1618,1044931332160127112),(1619,727940178971584252433408524294),(1620,1040457421293019305),(1621,15089819494550180372486),(1622,8191336258459638317198),(1623,10256777048639016419346),(1624,2150170650171030010138756093460486),(1625,927845989125062799),(1626,3911169162470899507244),(1627,6174449709),(1628,6509797393),(1629,136354475982996),(1630,123709958054086),(1631,2150175605558518084890695901233196),(1632,391858251249369095),(1633,11342610565),(1634,53332153114646),(1635,53881908928562),(1636,869287647956467848),(1637,106115489988702),(1638,12282355878),(1639,468430992672743462),(1640,105007723020320),(1641,9076667379610442653865),(1642,1049457471775875220),(1643,4990047236500344315675665480597638),(1644,1107989974488637606),(1645,1103479775576621203),(1646,134156191072485),(1647,134705678049449),(1648,12282355881),(1649,106115624304809),(1650,490949539357368390),(1651,53332018872340),(1652,140754200223925),(1653,15906414724),(1654,1121531563521802409),(1655,7382769751),(1656,53332153114644),(1657,1639365245045014572),(1658,10537205893),(1659,1040453574210543778),(1660,15101255828),(1661,118758598410373),(1662,815218059786289237),(1663,9003056068993060470916),(1664,1153045214430691535),(1665,53332622876752),(1666,215421516141055859897210675204),(1667,7600954875310838702214),(1668,999917878961823879),(1669,1153045214564909201),(1670,999917878961578119),(1671,262472003526792244406432153644),(1672,544991085618315332),(1673,1044935730676441223),(1674,136903760986196),(1675,1116979029250982008),(1676,262463237744553761983627837444),(1677,9076870068535266042022),(1678,1071983720276615337),(1679,792726454291169425),(1680,1071984268623061157),(1681,2028404386586195586886435954900998),(1682,14496899217),(1683,1153058409173934249),(1684,14496899207),(1685,468430992874053668),(1686,1008926177124515936),(1687,262470492037476332790507159556),(1688,50581091950613),(1689,3911155635727890817070),(1690,56628540252207),(1691,999917878962176183),(1692,999917878961954963),(1693,454892702778335252),(1694,1044931881915957381),(1695,1153045214430683344),(1696,1067474069576982676),(1697,589330189420618157237992784041),(1698,14161526967),(1699,36573990994972750910038069),(1700,5839142991),(1701,247617931981227830882779701269),(1702,454896551270432813),(1703,8560329705974398263431),(1704,19949194611138482535448580),(1705,2150175606163128537125401028362246),(1706,1648378493358686257),(1707,2150158272886700103058918511525892),(1708,67707889597673059761946764),(1709,17613609726801645310645872814238875652),(1710,423386199232012307),(1711,8670784948096169680929),(1712,6510272574),(1713,129203085746229),(1714,117661570228361),(1715,1058431678030454804),(1716,7248240693),(1717,14905446626656480772140),(1718,53881908641811),(1719,9076870068535266394247),(1720,1058432234095165572),(1722,55531042127892),(1723,436899747228983351),(1724,1787985133870661682),(1725,1058445428234313813),(1726,3837386668332997222408),(1727,135802303979684),(1728,129204764188806),(1729,122059146903687),(1730,122058542735495),(1731,981886985496125589),(1732,129207917781061),(1733,8671005664615723237543),(1734,8191250690618219151495),(1735,15101255878),(1736,215426352397799705313294729220),(1737,92919269843089),(1738,14647012043646870560774),(1739,4021845116713506611219),(1740,127006345191593),(1741,3837377668281709010985),(1742,7248502869),(1743,108307734503444),(1744,1819512527936544812),(1745,105007722962992),(1746,210469755947025351500909035524),(1747,129204830847041),(1749,1058467970974933173),(1750,121501739794500),(1757,135252212621478),(1758,468429893160902701),(1760,8670942591680146120836),(1761,8228238753808459735188),(1764,2150170652891113104271671736549382),(1765,97311141584949),(1766,3837386676580475396137),(1768,73751559383985732564910244),(1770,463906499438460969),(1771,262470492037476332793661726766),(1772,3837386693624247787561),(1773,25994340339658275512434692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676426,get4 s2676426 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676426 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41450e8dc11b15 0x196c17c852119ee 0xabc1ce885f0972 0x94350439d8f92) (w 0x2f940ef81e301ea 0x17ec6aa825505de 0x174c39387050ea2 0x11dc6044ba9907e)) (q (w 0x19745d488531ae7 0x22cc28a86890876 0x209c1ce881306b2 0x3f403880989753) (w 0x361c202821d18aa 0xdc4204894d0296 0x1f946c3c21d0442 0x204c45985091752))) (q (q (w 0x2e025d4c827073a 0x26443b80ff00e6 0xf046c68dcd1b02 0x25346c384ad0fca) (w 0x1424202821d0f92 0x209c1ce88131166 0xe765d4885f0972 0x1f262df8d8907d5)) (q (w 0x2ea61b4803d146d 0x28de01e8351146d 0xf7442985050b49 0x101410e85dd039e) (w 0x1545df4d878bbe 0x214c6bd850501fa 0x166a5dfc5df0bba 0x361c1ee85a503de)))) (q (q (q (w 0x10142ee8bbf0a0a 0x214c07e84990bbe 0xec435545059626 0xfac07a80f3177f) (w 0x141443b83c71472 0x214c23b8d7307ee 0x20fc2e980fd00be 0xb4a282cb131026)) (q (w 0x14542824b13862a 0x28dc34586890876 0x1c521cec39d1752 0x14160828a1d1a1a) (w 0x217c25c8c990a42 0x5cc6d0439d873a 0x9e4034837d03ca 0x56c5818b46946f))) (q (q (w 0xfdc38386d9146e 0x11dc53984df1a92 0x106441f85d310a6 0x1ff4193867d0cfe) (w 0x1f944138869073a 0x21dc0d08cce946f 0xd6c6998d9905e6 0x272a5a3c5d306a2)) (q (w 0x17ec0ad80a3013a 0x1a241bf837d049e 0x1c1c36c8755168e 0x29cc26f8d4907ee) (w 0x20fc2e9885308ee 0xc9c33e867f0832 0x21a4413839d0ffa 0x34e4282409d946e))))) (q (q (q (q (w 0x27442f84b90a42 0x32ac27c409d90d2 0x130c394804b024a 0xbac344837f0876) (w 0xd644ad88b31212 0x106404e88130542 0x209c193867d0cfe 0xe743fe883f0ba6)) (q (w 0x3304697409d90d2 0x11dc26f80d51a92 0xa8441f85d310a6 0x19f416384190056) (w 0x1ff4150867f1212 0x28e5d48813073a 0x252434482551a1d 0x35cc1c583510d16))) (q (q (w 0xc54198831f10a6 0xf441f85d30146 0x2ea4409839d0ffa 0x19fc26b8c2a8147) (w 0x38c28249cb8972 0x272c19987970202 0x28c42f84b90a42 0x21a41ce87fd013a)) (q (w 0x4140388d80813b 0x16d430f40a38202 0x169c035887d0b76 0x21f2282c09d073b) (w 0x27430fc06b0b76 0x1ac2d7887c9397 0x3cc6e44a37813a 0x256c175868b0096)))) (q (q (q (w 0x20fc2e98359064e 0x21dc54288130542 0x169c4e587e5146e 0x2d1e28287fd013a) (w 0xf42ed85dd1461 0x21a604e85a710d2 0x2d1c42f86570151 0x272c3f28a3710ee)) (q (w 0x14143fe809d0b4e 0x36aa04ec869104e 0x101429585291432 0x27428884990812) (w 0x2a604e85111b4e 0xf434586af152d 0x14440548827013a 0xebc40c40a9813a))) (q (q (w 0xaee15d809c8a0b 0x21da357c0a90ffa 0xbcc6cc81a113ee 0x234c5f888a290d3) (w 0x15c0e9865905ee 0x53c0a582f31966 0x1024202821d06d2 0x1bcc07989969147)) (q (w 0xac0bc8173000e 0x20fc2e98909058e 0xd74150809d0a22 0x1a41f6499786be) (w 0x14e41e181591397 0x14442e98cb50bf6 0x1b5c3ab8a2f013a 0x241419886f70df2)))))) (q (q (q (q (q (w 0xd741af899719de 0x1ff404e85110ba6 0x204c34586af0152 0x101429585291146) (w 0x27428884990812 0x265e3f286af104e 0x274288836910d1 0x1bcc35980e090d3)) (q (w 0x19f45d1822f08fe 0xac482867f09ce 0xe2c18a8909058e 0x174c1a8835d06be) (w 0x1a2c150809d007a 0x27428888691026 0x209c4cb80a90ffa 0x1d467a40a98d5e))) (q (q (w 0x21a626d8cbe8d5f 0x1dda4cbc4eb166d 0x13ac5144a3198aa 0x28de07a86a09453) (w 0xf3a59bc4bf0209 0x9642c74b478366 0x2a8c38a4ba384a2 0x1e5c3bb805300e6)) (q (w 0x5540ab8d5f01fa 0xa7c38f4ba9813a 0x33c07482c90e2a 0x1e5c3bb8c551b26) (w 0x2741bf815502ae 0xb1a615c0a910be 0xa841be894903b2 0x32bc00686be83b3)))) (q (q (q (w 0x12c05d802b1967 0x242444c8949058e 0x1dc45c87fd0542 0x5540ab87970eee) (w 0xd6404e883f06fe 0xd41de4cb58152 0x27265fc3ff01fa 0x185c29b429d853a)) (q (w 0x28c62308a308c2f 0x16942ce83c10f91 0x6840d588770cae 0x2a442f85df0bba) (w 0x13a44c088b08f93 0x3ac07d879703f2 0xf4110821d019e 0x36241f74ccf813a))) (q (q (w 0x1ddc38a84610b46 0x17c03a807700e2 0x2ea45b24d33813a 0x196c157885305f2) (w 0x357c30b4d7b813a 0x27230bc09d01d6 0x31c405b4d8796ca 0x2a8c38a807d027e)) (q (w 0x1ddc1ec81550f2e 0x1a432b85a50706 0x1f2443b805f03ba 0x177c2ee81a10356) (w 0x27414e8315007a 0x35ec40983590fca 0x31c630b80a910be 0x78c0328067116d))))) (q (q (q (q (w 0xba41548d8706f6 0xa7441f8c7105de 0x35ec40983590fca 0x214c054885f0ffa) (w 0x21f43308852916f 0x30cc438809d00d6 0x22dc14e83150c2e 0xaee41382bb0ffa)) (q (w 0x7e430bc29f12c9 0x1c401e81c10e3e 0x22de15b89d08e3f 0x17340cf4965890a) (w 0x35ee1d8849698e3 0xa7418a803d1995 0x22c543429d8576 0x85c07680eb1b02))) (q (q (w 0x2a442f803d07fe 0x139c59c42bb855e 0xaec16b864f10e2 0xe0c18a82790eee) (w 0xbe41a88ba906fe 0x217c32d82af1102 0xaee04e87e50152 0x2a1e0548aa310bd)) (q (w 0x22ae49f83af1155 0x19fa59cc7c903c1 0xa7418a837f0a5e 0x1f225d4c359013a) (w 0x19c55c4ccb8622 0x77c15382a900ca 0x5c466582e903c2 0xd6441f85d305a6)))) (q (q (q (w 0x13a46a984969b0f 0x36046af87970086 0x2ea46c380cf01d6 0x174c3fe82bb1026) (w 0x27441387e5107e 0x2ea603e8d588577 0x87438a809901d2 0x14ac204840507fe)) (q (w 0xd440a7814b021a 0x87604e829d0a12 0x360c57986470969 0x217c32d85091b0a) (w 0x8726acc29d0152 0x85c1a88d59068e 0x35c210ec2bd0442 0x55c62f4d5981d2))) (q (q (w 0x25945d4871498bf 0x14ac20483ff1ab2 0x2ea6054885f013a 0x524057812d01f9) (w 0xf45d4806d011a 0x317c3bb829d0a12 0x1f9441382bb043a 0x88410b8347013a)) (q (w 0x2572096c2bb057a 0x169210ecc3d0c52 0x21dc6ac865707b2 0x252450b81a11996) (w 0x1e5c096881306b2 0x177441382bb043a 0x1f94054885f0bbe 0x15425a412d813a))))))) (q (q (q (q (q (q (w 0x2a1c31e86470e2a 0x28cc0ce864f05ae 0xd0407580fd05a6 0x1424054885f042e) (w 0x2a430c419d853a 0xf41c3838a8577 0x36044638714868f 0x11ec1d88cb28c33)) (q (w 0x20fc24884970c52 0x231e04e84e90152 0x33c07e805f1671 0x66430c8043118e) (w 0x21c43278b7f02e2 0x204c1a383510cc2 0x21f404e87970576 0x6743cb838700d6))) (q (q (w 0x228a0cec12d0fca 0xf41c542bb8a12 0x3546594347825a 0x1f2403381db0596) (w 0x20fc1a889490352 0xd1a30cc2a10152 0x2743f2861915ce 0xaec409819d0ffa)) (q (w 0x4b6429829d025a 0x3ac0cecd3301f9 0x1c7c6ac42bb825a 0x55c5b04347819e) (w 0x1dc0448777027e 0xffc10b80fd00ea 0x2b7c4694217813a 0x1d418a8c2b06a2)))) (q (q (q (w 0x196c1a380fd042e 0x85e09680a910be 0x85c40983271969 0x209c09682bb0ffa) (w 0x125c0218d52842f 0x20fc2e980cf1b02 0x4b429d8a31013a 0x1e5c274882702aa)) (q (w 0x1ff21a3c09d042e 0x85c3cb8347043a 0x252210bc09d104e 0x174e1a883478342) (w 0xc540b8838b03f2 0x204c15082c9117a 0x33c6ac807111a2 0x7d42bd4619807a))) (q (q (w 0x12d4438862d19ba 0xfb41f783c1075e 0x1ddc38a8461090a 0x17c03a807700e2) (w 0x1ff430c8cbf01fa 0x217c2ef85db0576 0x27414e85090152 0x52215dc12d042e)) (q (w 0x14240518ccf00ae 0x4646c0812d053a 0xaec204822101ca 0x12d2051c12d033a) (w 0x11d41b482f31a0e 0x217c202865b12ba 0x27414e85090152 0xaec3cb812d042e))))) (q (q (q (q (w 0x359a054c0a30ffa 0x1e5c05187fd01b6 0x234405440a38576 0x4b410b80a31026) (w 0x16ec3f240a390a6 0x2a6035887d0146 0x28c2d38a851869 0x466054806b10fa)) (q (w 0xa84096c3270591 0x33c07587fd033b 0x204c04e852b1976 0x25e210bc06b0232) (w 0x176c2ee815509d2 0x27405185a7007a 0xa761ce80a28443 0x327215dc0dd0d41))) (q (q (w 0x6842d788771a9e 0xd6414e87fd1292 0x204c1108797042e 0x10142ee80a90232) (w 0x21f405185a70bbe 0x11cc30e406b80d6 0x187c05140a980ee 0x186405480fc8233)) (q (w 0xffc2ee829d0ffa 0x14ac01e85db080a 0x1f9405185a7013a 0x358c33f403d8232) (w 0x1e5c274839d0ffa 0x28c0358827007a 0x1d0201ec853013a 0x3542035c0ef01ce)))) (q (q (q (w 0x11dc442849f009a 0x5ec0f2409d9766 0x48c1be40a38046 0x2be424740a98706) (w 0x10e43434119876a 0x8866aa8688842f 0x88214ecda10a2e 0x464382439d8eae)) (q (w 0x17ec18187510c4e 0x1b3437c810b0d12 0x137c33f410b873a 0x1aac4e183f68233) (w 0xed62f3867c873b 0x7840f2824b0371 0x13ec27e8abc87ff 0x102621b8702880b))) (q (q (w 0x30422edc04f03c1 0xb4c01c81370d2e 0x177601e855f0682 0x137c381874719e5) (w 0x78c10181b88bbf 0x6161ff8c4b030a 0x10e41fb86ed07fd 0x33ca101c5d70b16)) (q (w 0xd6434446198636 0x1b9c37181848c3f 0xfda38ac69f0d4e 0x1a242eb871f8752) (w 0x10dc61b851506b2 0x78a3bbc4770946 0x20923cbc1e11896 0xb323e4c5d5173e)))))) (q (q (q (q (q (w 0x1b023f2c179064a 0xe643438af50872 0xab635382ac8ffb 0x145428b8d7307ed) (w 0x1b9c2c683fe9027 0x92c36086ef0876 0x1ff22c6c1e103ca 0x1ff6343868b04b2)) (q (w 0x9641fb871306c1 0x209e19583b48e27 0x20fe07583411515 0x1e5a429c4771ae9) (w 0x612172c62b05ca 0x58c0b086db0dda 0x1c54061862b10bf 0x58437182e490e3))) (q (q (w 0x21c407986ab0d4e 0x2ecc23b83e3078e 0x127c44283b1009a 0xc6c2ef42e588ee) (w 0x19f2438c4df0d82 0x186437748778636 0xffc37386198e76 0x92c13a8871079a)) (q (w 0x9c01781e503c2 0xf0c697473b882a 0xb94249487d8762 0x251a172c85308ee) (w 0x69c360485381d6 0xf8c0f048a3879a 0x234e0e685a0918f 0xbda4bcc83f0f21)))) (q (q (q (w 0x5ac1114a319432 0xbdc17c836306ce 0x13cc6974a85807a 0x2c32270c0d909c2) (w 0xac0f24a878046 0x1b402e4ae78046 0x1cb41f74af9811a 0x17643154b0d8786)) (q (w 0x137c10186869673 0x7840268bb309e2 0xb9404e80230056 0x221423b849f057a) (w 0x80c173868a8407 0x274011802b03c2 0x13d415e888505ca 0x127c02688b4813b))) (q (q (w 0xfd42fd868e8407 0xcd412c86f296c3 0x2454343868b1592 0x221423b820296ff) (w 0x2b745bf42039766 0xb40268d510d42 0x221405d848f093e 0xaf41728bb308ee)) (q (w 0xc8c166409d813a 0x3746d24b7f82e6 0x792608cbb31753 0x2ecc45a4c2b8456) (w 0x8241ae8b60986b 0x1d5c1e3857d10fa 0x22f4355817902e6 0x127c02682a101e6))))) (q (q (q (q (w 0x12442498415110a 0x352c3154b6188ee 0x312e23b83af186f 0x32d601683af0e29) (w 0x1a3c0d584390bf5 0x8241ae82a705d2 0x22f40bb8b608d1f 0xf8c1e383fe96c3)) (q (w 0xa840b9857c997f 0xe7438a457d82f2 0x6840f083c70056 0x1fa407e82f300be) (w 0x58238ac0cf0ff6 0x161454386ab073a 0x1c5417382e30c56 0x1a1c60483510872))) (q (q (w 0xb943fd80bb0d16 0x127c026809d1766 0x1ff204ec88508ee 0xa9416484df063e) (w 0x127c0bb81730406 0x11dc2488493082a 0x137c19887fc8407 0x80c16582cd0546)) (q (w 0x12442498415093e 0x1345d98ba908ee 0x80e4428477093e 0x1a2c198835f0de5) (w 0xe76046805c85cb 0x1a3c2be82e5058d 0x37465586a10eae 0x80c15080f316c2)))) (q (q (q (w 0x127c026809d15ea 0x2765d98477110a 0x1bcc45186e907fd 0xbfc345420383c2) (w 0x1a3e383800a85cb 0x18ac38ac3c3078e 0x1c9a5b0c4150ffb 0x1f2a5d4c4f109be)) (q (w 0xf8c65a47cb863e 0xc843404cb5878e 0x30d605d8c349997 0xf1c1fb86ed0371) (w 0x5dc45e4ccf8786 0x1c7c2474cdd81ba 0x33ce02283ec8e3f 0x341e1d483c910f9))) (q (q (w 0x7822edc0490bb5 0x176c251804b008a 0x34be02f81e28bb7 0xedc39482a50d55) (w 0x124424987af0596 0x10dc6c847af82f2 0x1ebc1db82a51a67 0x2ecc23b84930596)) (q (w 0x1a6c28347af82f2 0xa94166817716fe 0x2cbc5ab4d4b8592 0x2d5e38386c100ca) (w 0x78c3a382710d49 0x128c022804b0bd2 0x19f46a58b57086e 0x2dfc1648ac30546)))))))) (q (q (q (q (q (q (q (w 0xd843444b57864e 0x3642105c20b0bae 0x34388820b10fa 0x2ecc23b82a50546) (w 0x69c4fa85928417 0x1c4639386c102be 0x5842c981db07d9 0x18ac28b871090fb)) (q (w 0xb240b9831f16c2 0x2d5c1058b390596 0x124c606849109e2 0x118a105c4771766) (w 0x6941f681e304e6 0x1b041e480650e5e 0x33cc25142738e0a 0x354e21b8d4b8866))) (q (q (w 0xa8c15f8ac304e6 0xafe2ed81731766 0xc7c5b08d4b04e5 0x5cc15f8b390592) (w 0x13c4273820b0bb6 0x2ecc2498c0d0922 0x2a5c344420b88ee 0x1632139c5d7104a)) (q (w 0x9bc12582730406 0x189c15183150662 0xb2c16681e103ca 0x82c0008177004e) (w 0x124c60684f116ae 0x80e23b8bb30922 0x1b9c45a8cbf0945 0x11dc16185db0d3e)))) (q (q (q (w 0x82e5d980d501ba 0x176c3508d331751 0x2ecc06a80dd08ee 0x82c2478ac304e7) (w 0x80c23b82c30582 0xafe20b85e88417 0x2ecc45a8c370945 0x82c23b80d501ba)) (q (w 0x34c42ed458d8406 0x80c23b848d0b1a 0x3dc251458d813a 0xfdc35f8b57886e) (w 0x2ecc23b8cab001a 0xfaa006c0d501ba 0x177a35fc3c900ca 0x1afc00645df89e2))) (q (q (w 0x163424784c309e2 0x274101820b1672 0x9cc49f420388ee 0x5e456a85db0f5e) (w 0x80e04e84770406 0x10cc21d86ab10f9 0x18ac251871101e6 0x13c40b9831f16c2)) (q (w 0x124c45e8c0d0592 0x330459c8cdd0922 0x164a105c4770542 0x10cc1f342738356) (w 0x32ac409458d886e 0x2ce404e8bb30416 0x80c23b82a11982 0x255c12689488417))))) (q (q (q (q (w 0xcc435386f70346 0x22f416380d5063e 0x2ce4660820b02f2 0x11dc10182a119ba) (w 0xf8c0c242039766 0x30c0c2c4a31472 0x12c251420b8d56 0xf2435fc0650f2e)) (q (w 0x46a987070dc6 0x21f602b8bd88f5f 0x2ec37186eb0309 0x22d465a84a2830b) (w 0x2d860168bb308ee 0xea43d78707030a 0x6165d98477005a 0xab462481710bb5))) (q (q (w 0x83459c886f017a 0x1382106c0cf1766 0x16fc2b942ad81a6 0x2a960798aa489c3) (w 0x2efc5ecc2a90c55 0x7825dfc4770016 0x2f94355802f004e 0x30dc0d58bbe986f)) (q (w 0x128c0248796977f 0x1b7434f80f50352 0xbbc0d486aa8dbb 0x1dde1ac8aa50eee) (w 0x1ddc68282210151 0x11dc01686dd0ea2 0xd6455285171766 0x4941bf40a98cba)))) (q (q (q (w 0x157427041298252 0x88e01e822289c3 0xd9236ec03d11e5 0xf43b64365807a) (w 0x1dde01e89548edb 0x107a479c03d12e9 0xf44d5441f807a 0x246e01e891a92ab)) (q (w 0x227a19dc03d0675 0xf44b7489f807a 0x25d601e8a0292df 0x27a24d5c03d1411) (w 0xf447149e9807a 0x280e01e8a6e91c7 0xa3a009c03d0025 0xf400c428f807a))) (q (q (w 0x7601e801c8033 0x25aa504c03d1455 0xf4601496b807a 0x22ee01e88ba9457) (w 0x902236c03d08d9 0xf46184241807a 0x256601e895894df 0x266a601c03d1a85)) (q (w 0x10441f3403d807a 0x2f9454380de8823 0x30c6288809c9337 0x37c2f48ccb0de9) (w 0x58c35b874d0c56 0x1b8c37286e1044e 0x12c3cb81e30db6 0x141e480650946)))))) (q (q (q (q (q (w 0x80c23b802d0bb6 0xf8c42f4163891a 0x2ec05e84a30c56 0xb4101847716c2) (w 0x834408416382c6 0xea40b1420d8ff6 0x1b8421b86be82c7 0x83435886b50e06)) (q (w 0x2ecc002800101be 0x128c05e87fc8d6b 0x1afe5d98c35181e 0x1bac38286a916ad) (w 0x8c01583ff0dce 0x1ad45d986bf0006 0x193c32c87768d7f 0x1fec437881110ea))) (q (q (w 0x13c406786bf0f8e 0x58c24784f50986 0x58e04e820308ee 0x1b8607a83c90945) (w 0x8c42f446f588ee 0x1d341fb867b0232 0x1e5e5d986f50d56 0x34c3cb83111825)) (q (w 0xb42468163019e 0x19ec1188ca08623 0x303c55285150cfe 0x341425184370dea) (w 0x80c04e84770622 0xb424681631766 0xc461d4848d15ba 0x1a0414f864f128d)))) (q (q (q (w 0x17543fd8b3910de 0xb841108ae68deb 0x1d545ec862b181e 0x266c383815f0352) (w 0x13d42788ba90d72 0x2ecc10184771026 0x123c0d4c09d0986 0x58e23b81630622)) (q (w 0x10dc219831107cd 0x1e520b1c09d02c6 0xa7c32784f51112 0x2ce443788250443) (w 0xc4424781630ff6 0x237a0b1c20308ee 0xb86405878f0682 0xc4607e805f14d1))) (q (q (w 0x26aa3cbc69713d1 0x1e5c3c186970682 0x25e432782e116ea 0x145c0c2831085c3) (w 0x33c04e82030a2a 0x1aac409485f82c6 0xf3c5d98a87013a 0x217c0b181ab17ca)) (q (w 0x209411086f482c7 0x58c3fd8b3910de 0x58e067820308ee 0xdbc110cbf903c1) (w 0x3f40b8899900be 0x1e140758c4905ae 0x58c40082af133a 0x80c3f588210c9e))))) (q (q (q (q (w 0x204c3838bbe879f 0x303427887af0a2e 0x20941e784910926 0x2ecc101809d08ee) (w 0x4c3ae43cf82c6 0xbdc43e814e8deb 0x217e157836905e6 0x3ac170487d8f06)) (q (w 0xb860eb84d710fa 0x1d741c582371785 0x43402b833b0446 0x53c0b58263021e) (w 0x1e041b482f30296 0xb8626b82e10fd2 0x204c38387af177d 0x14545d9820308ee))) (q (q (w 0x21f6278809d0a2e 0x1fec444c64f1111 0x2ce44378795053e 0x267424982e110fa) (w 0x14241018477113a 0x27428883cf02c6 0x105c3d78b6082c7 0x83424781190d06)) (q (w 0x34c06c84f5065a 0x2ecc101809d08ee 0x186435d42e182c6 0x354451c43cf81ee) (w 0xb846b986bf0d6a 0x2ecc23b82030a2a 0x9d443842e1813a 0x123c1708ae704e2)))) (q (q (q (w 0x2ecc1018477030a 0x35cc04e85170a2a 0xdd4573418582c6 0x175c1068ac30d12) (w 0x58c1018477030a 0x123c2eb81a8830b 0xd64054865d0d12 0x27423b8517030a)) (q (w 0x56a054c1630406 0x9d41e7418580d2 0x1cec0f284a304e2 0x1ebc001802f004e) (w 0x303424884f10926 0x27410181630152 0x1c420d4c4771766 0x792106c31b0656))) (q (q (w 0x9d41178385030a 0x1c5410685df0cfa 0x1bb436c820b0c56 0x6a428b88130dca) (w 0x124c5d982030f5e 0x2674678809d181a 0x11dc054849109e2 0x193c429416382c6)) (q (w 0x21bc5618795053e 0x11dc0b187fb1672 0x58e054899d0406 0x11dc248887d0925) (w 0x53a0b1c0a902c6 0x88c39e8093133e 0x43416d81950332 0xc54075813b021e))))))) (q (q (q (q (q (q (w 0x2b0c3ca829f0c9e 0x175c3fd8b3910de 0x267426b81630f8e 0x80c23b80a90922) (w 0x128a054c09d0a12 0x2a20b1c1e3008a 0x24da0d4c477127e 0x20fc3c7420b9146)) (q (w 0x2aca106c7f5103e 0x94434442e184fa 0xb8456581df04aa 0x179c57483ff00d2) (w 0xbfc56b42e18cfa 0x15c40ba83370412 0x18ac2ac82e10cf2 0x1c1c3aa8005017a))) (q (q (w 0x2eb42ac83fe85c3 0x37c00080230056 0x1c2c38082e1066f 0x145c40986ed0d72) (w 0x2742618bb308ee 0x80c05484f509e2 0x1bda170c1a9091a 0x179c31582ab0416)) (q (w 0x1c22105c5590ada 0xb846ba42ab8d4a 0x2b52170c0a908ee 0x3ac1a082d302e2) (w 0x1e5427a8adc86eb 0xb843fd882506ea 0x58a170c0a90406 0x1a945978437034a)))) (q (q (q (w 0x303c35886b70e06 0x2a20b1cbb301be 0x2ba42b541a5875e 0x333a105c5590416) (w 0xf3e0ef837d04a2 0xcde35986e9066d 0x179c33c829d079d 0x145c38387550ae2)) (q (w 0x6141c1429d8986 0x1b04597825503c6 0x368433e86890636 0x82c14e817515d2) (w 0x124c05d80bd0946 0x30c423b8005034a 0x2a43da85170e0e 0x204c36c81a90986))) (q (q (w 0x5d6170809d1766 0x18ac33e831b0de1 0x1a842ed85670ad2 0x5d419b8493076e) (w 0x6a426185170e4e 0x2ecc101809d08ee 0x28b417080a90f6a 0x1e520bac0a908ee)) (q (w 0x5c427a8315144a 0x1fec56a8add1586 0x5d6054820302ea 0x10dc1d78afd1941) (w 0x11dc0798aa50946 0x2a40ba87b51766 0x42a0c2c09d0986 0x1ed45d984771942))))) (q (q (q (q (w 0x292085c0a902ea 0x2b4436b80a582ba 0x29413e415d8dee 0x1b2436286fd0d9e) (w 0xb9c0ae83030182 0x10dc219843d0946 0x28c54381a30216 0x156460780230052)) (q (w 0x176c2f386790c4e 0x2ecc10185710ade 0x61404e84c309ce 0x11dc0d284930352) (w 0x1ac2014c0a902ea 0x341406f84a30812 0x69424980290056 0x11dc0d484c3030a))) (q (q (w 0x1ed45d98203013a 0x11dc51680a902ea 0x33c58940298152 0x1e5427a89d70d02) (w 0x209456a817106ea 0x11dc01485d50ff6 0x1bba014c0a90406 0x56c36886c71646)) (q (w 0x10dc25182e706fe 0x2a1c13882790216 0x189c2ac8c0f0146 0x2ecc101856f0bb6) (w 0x27426184e70052 0x694249818509ea 0x2a42f3817508ee 0x58a051c1a90cf2)))) (q (q (q (w 0x28c0158ae9054e 0xa43da82030bce 0x61427a809d0986 0x11dc0d284930352) (w 0x58a051c0a902ea 0x19f4569831b0656 0x6140d284930146 0x11dc0d484c309ea)) (q (w 0x2a43da8203013a 0xebc58d40298052 0x3f2014c0a90052 0x643ac409d8f4e) (w 0x95a051c013003a 0xa8466040a58682 0x42e4b68c688153 0x32aa0aec55f08ee))) (q (q (w 0x27ac50141638152 0x22720bac697052e 0x193c5eb4185819e 0x246a0d2c18f0b9a) (w 0x6437a41a98376 0x31ba105c01d0407 0x1efa14ec5cd0316 0xb860b68169184a)) (q (w 0x323219bc07103a9 0x246a1bac5cd0316 0x8021e7c18f102e 0xe2a1ffc3bd00ea) (w 0x1cfa204c3651176 0x53a21ec013003a 0x58a2b3c095195a 0x2bac653416388ee)))))) (q (q (q (q (q (w 0x186624c8cba8bbf 0x60a340c89d019e 0x197c30c45698ad2 0x1be40b046b58a56) (w 0x1b162e18c7a8d7f 0xb1c691822706f9 0x1b262c481b68d8f 0x1ba618b83230ded)) (q (w 0xb62378c32d0efd 0x28e237ac16d02d2 0xc6c1bf470981ea 0x193c0c786c48e17) (w 0x1c461d3896d0d8b 0x1cee07180e90eb5 0x1e9e140828d0445 0x18aa3d7ccab0925))) (q (q (w 0x63c4ca46c98d92 0xdb411148538c9e 0x1564653487d86de 0xc4e31a83129147) (w 0x304249bc1871329 0x31f44d04947809a 0x25e623b889d019e 0x123c24f871114b5)) (q (w 0x434120471188ee 0x1c4086875c9333 0x1e8407e824100ea 0xe9c0d2898c9337) (w 0x124c1528d069343 0x27a608c84770592 0x10f252dc4d7127d 0xd8c111443d8032)))) (q (q (q (w 0x19142e3883c86c7 0x137c6834a69983e 0x2b4e1578c1e9567 0x2f945528251036d) (w 0x222438a8b9695ab 0x135c3bf883f0bba 0x341c355848f01b2 0x33c2518a3915aa)) (q (w 0x217c3e886e10a2a 0x1bb46b984770a12 0x2b5e01487d51026 0x1aac02f83b107d5) (w 0x2b5c24e80bb01fa 0x1b8406787d51026 0xa4284885f0fa2 0x177438a4ad788ee))) (q (q (w 0xab426f862b0efe 0x29543e88a6505c6 0xd4402683c70fc2 0x35cc3458885093e) (w 0x33c35a87dd15ae 0xa423b8d490faa 0x3cc51c8ad485c7 0x1bac3e886e10d56)) (q (w 0x145438383f710be 0x2ed22eec7d50a12 0x1ad601486b509d2 0x2aca38ac79d0f2d) (w 0x1f7438a87d101e6 0x1774442849f0d6a 0x124c24884150762 0x1f4c3e78d4905c6))))) (q (q (q (q (w 0xb8e01484770faa 0x10222eec1c31935 0x1ad609d8409821e 0xd0c13f86971405) (w 0xc5449c47158676 0x10a414a808890bf 0xd9435a81370716 0xd7c36444098812)) (q (w 0x2a364c2eb05da 0xc04554862b0b0a 0xc0634382e50cfa 0x1a1c21c83970e25) (w 0x341a2c2c477093e 0x1c1c180858501e6 0x127c34383970872 0x221427884df0926))) (q (q (w 0x161623b868b113a 0x2a12389c87d11c9 0xabc16984b3030e 0x29634b80a491cb) (w 0x197c24c81751975 0xb4c1c38b689273 0x1c7a49cc93902d2 0x24e2156c2ad0d56)) (q (w 0x1ff4251471f819e 0xebc35580f30552 0x124c3c18aa98762 0x7c409804311a2) (w 0x3ac07280ed09e2 0x11dc4ce8939113a 0xb8c38f85151766 0x31f44b683108e3f)))) (q (q (q (w 0x208c27a878501d6 0xc464008ad312f2 0x43c2f9803d0b39 0x208c09d86890b8e) (w 0x155c2ac87851942 0x15bc26b84f50bce 0x20844b6893f0ae2 0x12cc6198171030e)) (q (w 0x1d222b8cbb305a6 0x135c56f89991986 0xc5448a867f0f0a 0x145428484770ae2) (w 0xc446b987a90a2e 0x15c64ce87848623 0xc4618880cf01d6 0xab606c80d30559))) (q (q (w 0xc46171871f0621 0x3f40dd81c30ce1 0x19c61b482f30716 0x36426b899b0f01) (w 0x1a841d88493091e 0x3f403a875d0172 0x11dc33887e90dc2 0x1e02338cadf1766)) (q (w 0x19c418a89150e2a 0x14245d98d730e4e 0x1fac3d085170a2a 0xc4428882e30fea) (w 0xe4c14483648ce3 0x22ec5014715871a 0x234455487e88e3f 0x3a4071875d0086))))))))) (q (q (q (q (q (q (q (q (w 0x204c6b987810926 0x1fac33880cf133a 0xb8c23b85150622 0xd9c1b143119766) (w 0xb4c0f8838a86c7 0x137c1e3892c8ce3 0x96433883150cfe 0x3f424f86870872)) (q (w 0x11dc34583511ae6 0x19c617183111766 0x24e60de807103f1 0x19c42c2c0cf0b09) (w 0x9645a646718622 0x35243438707078e 0x1c446b984df093e 0xc445d984770d16))) (q (q (w 0x167a338c67105c6 0x17cc1c5889103ee 0x7de345868706a2 0x35cc12c84df1259) (w 0x2ecc34586870cfe 0x11dc24f83c71a92 0x264c0fb83150622 0x11dc07e849f0782)) (q (w 0x19c417183110fd6 0x7e463881fe83ef 0xc442c281f685c7 0xebc04d8b0c83ef) (w 0x193c0e687df00f2 0x1e74157877705f2 0x1f842598d730a2a 0x128c07e8a3300be)))) (q (q (q (w 0x14443ea84771472 0x9540db43118052 0x1f441ac868905de 0x128c51c83c90622) (w 0x1f5440986ed08ee 0x3cc35043118052 0x1ddc14f87d11982 0xec43ef864f05ae)) (q (w 0x3f402f83eb075e 0x11dc2598311093a 0x145c6b987270f3a 0xc4601487d50a2a) (w 0x1f422c2c65914a1 0x1f840db858511fe 0x1bb42518a390792 0xd4452f45858492))) (q (q (w 0x9dc627837d0fa2 0xfb41d7846310e2 0x127407e805f07d6 0x1dfc4aa82490b0a) (w 0xc4418a867f122a 0x204c6b987050e5e 0x14243ce87d508ee 0xa428885170a2a)) (q (w 0x227427a877e84ef 0xa413b80cf01d6 0x6dc3768b2a84ef 0xbbc2c58255009e) (w 0x145c23b84a30d12 0xfaa188c02906b2 0x16161d884930046 0x7da2c5c3b11aad))))) (q (q (q (q (w 0x29545d8427784ee 0x22cc3e8868b06a2 0xa423b8277093e 0x18b45ce427783ee) (w 0xbec16c895510fa 0x19c6157818d1106 0x4ec169810f1161 0xb843c88a6112aa)) (q (w 0x17dc43842e198fa 0x19ec1d785e88e23 0x1c1c3a5848d098a 0x1c944aa48719ae6) (w 0x26643a980751106 0x1e943c1880f15be 0x19c43ac48918a12 0x1692338c7930f86))) (q (q (w 0x19640e182f5163e 0x2f431585570ce2 0x1d6205ec2af0172 0x2b4c3c987c31332) (w 0x2b7c05e80df0042 0x128c1e08a391122 0x406f40bd8a12 0x13d405e80bb01ee)) (q (w 0x11dc438848f09ae 0x1ae428b851504ee 0x7dc5d988130d86 0xebc17089a0817b) (w 0xbd600d899885c3 0x124c4ce84d705c1 0x142423b80bd113a 0x1141f540bd84ee)))) (q (q (q (w 0xbca170c3c90946 0xebc388467190fa 0x21f43c98689044a 0x7c4678ad306a2) (w 0x2ecc4ce87830efa 0x227423b8493082a 0x3ac07280ed1123 0x145c0fb80bd019e)) (q (w 0xab468240bd84ee 0x11dc2c585850926 0x3d40fb8359154a 0x2f4188c311093a) (w 0x7dc28a85171766 0x1af45d48b2c817b 0x2bdc34580f706b6 0x11dc24f804d0732))) (q (q (w 0x9642fd48b1910a 0x221405d88b091ff 0x7dc05e84771a92 0x11dc26f87fc9163) (w 0x31f43a047fd8732 0x3f456f80750ea6 0x1341cc88b50172 0x22c424983b1075e)) (q (w 0x2f44428477093e 0x352444848b184ee 0x33c07680e501d6 0x9dc0fb88b108ee) (w 0x2f60fb80bd1166 0xab43c0899b0f9d 0x142401487ed05c2 0x33c05e85170a2a)))))) (q (q (q (q (q (w 0x11dc24784d70926 0x1fb443881f684ef 0x9dc05e85170a2a 0x233c1ba887c855b) (w 0x266c07480e30eba 0x135c3d084f50f02 0x1f3c4c482ad113a 0x2f428487e90052)) (q (w 0xbca13bc277074e 0x264c0e182ad9432 0x127c05e87e90f9e 0x9de014827708ee) (w 0x22cc28a85170621 0x7dc05e87ed04ee 0x124c278800c817b 0x145405e847705c2))) (q (q (w 0xb1a006c477091e 0x35541be41f7845e 0x8bc0c142778d12 0xb8619382cd0cfa) (w 0x88a188c69712d5 0xdd4310c87d0c42 0x1ea63d4878513da 0x21c61b4869711ed)) (q (w 0x13d41708a610f52 0xe9c05e802908ee 0x1b941d783b1091a 0x145c28a841507ee) (w 0x1ea6284800d072e 0x6c2448cacb06f9 0x35cc33d81b18ac6 0xb04198831f0c56)))) (q (q (q (w 0x2f423b867f113a 0x145c00687a9072e 0x228c38845638a2a 0x1a2413b822513d2) (w 0x207c1a8887d064e 0x227402188d1119e 0x1d4465d80cf0e76 0x29cc38286ed0f1e)) (q (w 0x11dc24c8d731026 0x145405e80290cbe 0x1eec00683970a2e 0x1ff22b1c5110ac6) (w 0xebc1cb8d07054a 0x1ea614b88f28e23 0xb8440087fd8d2e 0x1e9401483b1075e))) (q (q (w 0x204c37285111016 0x2f45398783072e 0x34246856308ee 0xc7c0d8862a85c3) (w 0x227433d8cb70582 0x35cc17081b18cfe 0x145c28a80bd08ee 0x15a2170c00d072e)) (q (w 0x19f4166822f005e 0x2f141114563864e 0x15c087810d0e7e 0xcec179814f0296) (w 0x158c3e98a6106d2 0x1f443ce84d7091a 0x29cc372877f0362 0x2f423b8d731026))))) (q (q (q (q (w 0xe5c28b85150a12 0x3601482e1001a 0x35406e86a11751 0xd820d8c493091e) (w 0x1b7c38783010ac6 0x137c5d487050e0e 0x6c412c8d73091a 0x127c02686870872)) (q (w 0x3462170c4771766 0x32dc17280d501ba 0x964170867f0922 0x221424f8687009a) (w 0xa423b868b1766 0x1c42006c00d017a 0x35246b981b109be 0x351c6a641b188ee))) (q (q (w 0x1bbc394862b02c2 0x1b9c376825106ba 0xf1c36482ed05d6 0xfa41508477093a) (w 0xfda170c51705be 0x3cc355858b0822 0xa417084a30b0a 0xb7c1f484770152)) (q (w 0x145c28a80bd001a 0x2a40d888a685c3 0xb7c1f480bd08ee 0x1aac4a541b1801a) (w 0x6c2180c3b1075e 0x145c2c541b185c2 0xfa4054848f0a2a 0x6c424880d505be)))) (q (q (q (w 0xb8605e800d08ee 0x12441708c4b114d 0x11dc15081b1091e 0x3405e82df07d2) (w 0x21d41a885dc801b 0x17642eb8afb0d12 0xebc362886e817b 0x17642eb8afb10ea)) (q (w 0xe9c014800d0fc6 0x21bc0678c728363 0x21ba170cb1b0926 0x6c458d82e10c9e) (w 0x1f8c2ec862b053e 0x343fd84770052 0x204414f80bc8363 0x176423b862b0542))) (q (q (w 0x3401487e30362 0x237c31986ac801b 0x1ffc4238955021a 0x40407e84bd00ea) (w 0x1e62014cadf14c2 0x40425e80bd982e 0x1e8449e87cc8363 0xa40d842e182d2)) (q (w 0x19343bb402985c2 0x21ac3fa81b18caa 0x2e72014c2e10052 0xb5c4d8895510fa) (w 0x128e15786550c9a 0x61c259887d1101 0x158e530895505a6 0x17242b4c8d70b41))))))) (q (q (q (q (q (q (w 0x3406780288b0b 0x370a014c5110a12 0x1776528888112aa 0x12cc4d8871312a9) (w 0x20d427e85dd0c5a 0xb842b185230a3a 0x21fc43c4563855e 0xa4006847715a6)) (q (w 0x128e17084a28053 0x33c17081b10051 0x33c6294029801a 0x177600680290ffe) (w 0x310a364c9931285 0xf0436485c90386 0x17743fa86551286 0xa600680290ffe))) (q (q (w 0xda417981a911c9 0x33c0d880cf1052 0x25d20d4c0cf05c2 0xadc54282890d26) (w 0x2b7c07e80750eba 0x8c415541b18caa 0x6c2364c2590bbb 0x1fd20d8c7eb019e)) (q (w 0x1d9a36fc51118a6 0x13a40678c550692 0x1e0436f8c530fea 0xb840d487ff0362) (w 0x334c48d41a9819e 0x3401481a88363 0x32ec00685628053 0x139c4e041a98932)))) (q (q (q (w 0x21f44aa893685c3 0xbe4179862d06de 0x39c07788470382 0x343e682af0352) (w 0xd264ce87988353 0xa40d48563801a 0x6a407584a28353 0x305c00f44a3801a)) (q (w 0x2bb236fc0ed01ca 0x1b7c3bb47118d22 0xabc17c816b0382 0x128c0d4864d0caa) (w 0x6c615781b08353 0x6c4542818711e1 0x195417c816b0ae2 0xabc0d484a30ac6))) (q (q (w 0xa0469e41a98052 0x1c443fa41b18ba2 0x1ffc251c9931286 0x35940ff4563801a) (w 0x112c111828d0ae3 0x1724449883d04d2 0xbe415a864505e6 0x279425186df8caa)) (q (w 0x6a43ff87a105be 0x282a251c499001a 0x1c4600687ff0c96 0x1c440d481c30ac5) (w 0xa60d484a30052 0x10220d4c5c917bd 0x10261a088831192 0x21e2251c5ff0b39))))) (q (q (q (q (w 0x7d40f484a31692 0xb5c16c895502e2 0x33431d86330c86 0x1d442382b3021a) (w 0x1f340758adf01fa 0x1c4627d88348ac7 0x158e00683af0ac5 0x2692389c261029d)) (q (w 0x336c16b481382ae 0x220e15980e7021a 0x343cc84f51539 0x148c41a45638ac6) (w 0x22c603888469147 0x15d4212828107fd 0xb4c52081a512aa 0x17340c7864f01d6))) (q (q (w 0x69451d8840834b 0x21cc1b987cd08ee 0x1d442341a5801a 0xf9a45acadf01fa) (w 0x158c0d248c98826 0x235e2e68200834b 0x22d4076884700e2 0x20a45e988bb0b46)) (q (w 0x21cc0c787cd034a 0x53a0d2c00d0ac6 0x3ac629456384be 0x12f42e88a0091bf) (w 0x2dba49bc1a511cb 0x2634405894b89ce 0x25d649b855f0052 0x1d6c03a85d11949)))) (q (q (q (w 0xc5433f84e715be 0xacc37a82d312aa 0x25e6075864d05b2 0x26644d0c50910fd) (w 0x19fc25184d710ca 0x25540f4863b0c86 0x220c07e86ad062a 0x11dc56f875b021a)) (q (w 0x35da4d2c18d01d6 0x7d44d249e589ce 0x25e407589e501fa 0x3ac37a8975126e) (w 0x1c524bcc1a50c9a 0x19fc40f83150d26 0x1eec3c784f5182e 0x24dc4bc81a513ca))) (q (q (w 0x139c16e493792ea 0x290418a880b0aea 0x173c0c78c3311be 0xb76075864d101a) (w 0x18f403a86110cd5 0x2b7c52082d90eb6 0x218c2e7818f0b46 0x23944f280eb0c9a)) (q (w 0x24dc0d2802905ba 0x19ac349834a85bb 0x15d431e82b10486 0x19346198a4105b2) (w 0x275a46fc18f0b9e 0x20343c188df019e 0x2794431497588ee 0x237e46f88e512f3)))))) (q (q (q (q (q (w 0x15d24d2cd290e81 0x18e467f49e999d6 0x12f44d285cf121a 0x275c3c749ed8c9a) (w 0x27b4500cce708ee 0x237c06780e501da 0x24dc16e897508ee 0x269246fc029034a)) (q (w 0x25e425e810101ca 0x25d446f818f031a 0x24dc0d2802905ba 0x3ac4aa82d2834b) (w 0x200e328880285bb 0x15e42ba803f19d5 0x18e431e82d9007f 0xac40c3822291bf))) (q (q (w 0x24de4aa82d705a6 0x25d6501823b0725 0x8cc2c2800f033d 0x18c431681fd03fe) (w 0x13ec27e801c8467 0x23944f287f492f3 0x6943ff80290fd2 0x210c0ff4029801a)) (q (w 0x210e0888834834b 0x26961e68517093d 0x173c0c788df12f5 0x1c4627e871093db) (w 0x282e6198a3f007d 0x80a4f6c64d13d9 0x15ba101c4fb12f2 0x156431584930586)))) (q (q (q (w 0x171c43c83af0adf 0x25e6006802908ee 0xebc01484770add 0x344c69e88468adf) (w 0x19c460f828d056e 0x318a51dc1c30f9a 0x28ec40a8a5f8542 0x112c3d385709477)) (q (w 0x307c53482b51126 0x1ebc1fb444b8386 0x22ca2b8c4df09e2 0x3d42b887af8a2e) (w 0x28ec22588150ae3 0xebc33f856f10f2 0x1f3442284770932 0xa4193800d12f2))) (q (q (w 0x15c24bcc00d10e6 0x22422b8c3af08ee 0xe9c555489186b6 0x29a62f9859e9477) (w 0x25e236fc1c30dbd 0x843a049798d22 0x266445a4a858d42 0x62c43e48b58f9a)) (q (w 0x3a442388cf179a 0x150c3e688b501c6 0x38c08045478a8e 0x26a43cc85471242) (w 0x344bc80290b9a 0x7bc63f88468a8f 0x22d607e8adf00ea 0x2486140828d0c41))))) (q (q (q (q (w 0x297c07a80f30d8d 0x1b1e150832706b2 0x2114554c55f03ae 0x151c0068029102a) (w 0x70c2c2454792f2 0x2aae43e895892f3 0x151a559c02f1525 0x18e42bc45478d22)) (q (w 0x25f44354ad78c5a 0x2bae2a38029001a 0x1b7c2b7c56f10c9 0x25f424c87bb10c6) (w 0x159433e4aed8052 0x19fa57dc62b058e 0xa8457d45718ae2 0xc9c23b880b10c6))) (q (q (w 0x2bf64be802895f7 0x151c0148aed15f6 0x27c41d04aed95d6 0x2664357875a961b) (w 0x2c4e3dd850915be 0x2c4c39d89211a25 0x135c24f87bb0a12 0x26a41e3878f0cfe)) (q (w 0x21942e7832708ee 0xa43dd84990dbe 0x25f42a38aeb15da 0x2aa401449218052) (w 0xfa457685471016 0x9740ea45479242 0x151e57e85469243 0x3443586971051)))) (q (q (q (w 0x1a44349881e9553 0x1b02554c5471552 0x2a5a575c4f109be 0x14ac3404a97862a) (w 0x17a2340caa909ce 0x1344a14a5394a6 0x139c23b84911822 0x2002576c02905be)) (q (w 0x33145768b1393ca 0x1a043498aa90a8e 0x21cc69588788a8f 0x7e42e685c702e2) (w 0x7041b687a703fe 0x3f40718847119e 0x25ba340c6af0f9a 0xef42a2826b06ea))) (q (q (w 0x38c2a889990292 0x3504311496f821a 0x21f44b7853d0a82 0x23ac17b88b503d6) (w 0x43408080cd0c76 0x1dc42382b701c6 0x1abc3e6868100e2 0x344d4879910d6)) (q (w 0x1b1a0f5c0290a8e 0x205452f83270ae2 0xa442281d703d6 0x2bf40068829001a) (w 0x1e620f5c00d1052 0x205415089e311e6 0x3414b87cd0bc2 0x7ae0f585470052)))))))) (q (q (q (q (q (q (w 0x7aa29ec65512f1 0x1724339457191ca 0x14f451e82328d03 0x6a431886550386) (w 0x15ba119cd270b92 0x1264119802912fa 0x7ac2a38029057a 0x8cc4be88628467)) (q (w 0x151c0f58d270052 0x8cc085881e8467 0x7ac693857108ee 0x2bec014410b8a8e) (w 0x202a119cafd0abe 0x2bf41f481d70d8e 0x42c2b880290466 0x207c0858b128467))) (q (q (w 0x2192085c5710466 0x13d424a423391ca 0x15be2e48c288a7b 0xcec2b8c269083d) (w 0x1b1e1c883930686 0x22d63dd80db0f1e 0x22d4363853d0f1d 0x14f63dd855f052e)) (q (w 0x17242b783af08ee 0x313408242338466 0x8cc1e383af097a 0x8cc2e8853c8467) (w 0x151c0148477075e 0xe4a119c1eb0216 0xe04119453d8676 0x15be10885708467)))) (q (q (q (w 0x15c60b4816b03f5 0x1e3a2c2c6510b09 0xa8466346c794e6 0x1b1c2b888f2916b) (w 0x174414b847711ca 0x25e64f2880c92df 0x11dc4f2887f101d 0x25e432581a90a22)) (q (w 0xa44b782970bc2 0x8cc0f5810b0a8e 0x42e1e08a688053 0x88a0d4c8430295) (w 0xbf432282b50946 0xfb20f5c65910fa 0x12f42a9423388c2 0x6de64781b68a8f))) (q (q (w 0x7922bec1770af9 0x1641ee484384de 0x25e62308a4492df 0x162a3b0c76116f9) (w 0x24c111458b872e 0x266627487988127 0x29163fb85b70f9d 0x3762534c0db1211)) (q (w 0x16bc0064aa98b66 0x2bee61787fa95db 0x208a505c18f1415 0x16ec0064afd8b5e) (w 0x274e14389d29627 0x20d258dc6591a35 0x4ec09f8111010e 0x2c8e1ac8a16963f))))) (q (q (q (q (w 0x2fe2595c0db0599 0xa8c54a4b2d90fa 0x2fba54ac627054a 0xd544fa4b4d8a12) (w 0x14125abc68b0d0e 0x2ccc11145058b72 0x2da62df8be896c3 0x1db25b7c245026d)) (q (w 0x12f42aa4b9790fa 0x88c15a8a48973b 0x5cc1634bad90fa 0x26ce07489b29763) (w 0x121a5dac3770a6d 0x78a065c0cb09a2 0x1b442344d180ca 0x293e1578a4e977f))) (q (q (w 0x2cca5e1c64b18ad 0xe6c49a4b338cb2 0x24d65d98c0e8737 0x35425e2c5b11af9) (w 0x1bd449b4bd79766 0x25d60b48974926f 0x77a5ecc6f50eed 0x148467b4be58b6e)) (q (w 0x159e00a856697d3 0x282a46fc62d11bd 0x6bc4d34a0b8c9e 0x2b560028ad4934f) (w 0x112a5fcc35d0d11 0xf24667444b8b8e 0x262e57a898a981f 0x2d4a180c3970601)))) (q (q (q (w 0x12e45f44b538b56 0x159e201856697d3 0x303a17ac0e305e9 0x9e40f143998732) (w 0x30461de8576981f 0x1882451c51d1145 0x52a525c87d1496 0x36c3c14c138222)) (q (w 0x158c4a64c258fd2 0x30c608681368ac7 0x30de2dd85b50fbd 0xbda621c41b0779) (w 0x328a625c6390c8a 0x315e2ae8b690476 0x127a634c5af10d9 0x16bc3fc45818b02))) (q (q (w 0x31c62d7880e98df 0x31a2639c0eb126d 0x35946014c698b6a 0x86e10d85ff0e4a) (w 0x6e2392c5b50f7d 0x5ac17c41b9808e 0xa7c17e4c0382da 0x32361388b3098f7)) (q (w 0x2e5a597cb2f0705 0x53a5cbc6591806 0x97c1114c8f8122 0x70c32c8cd6994b) (w 0x17cc44982fc994f 0x1444345868706a2 0xe8441e48938cb2 0xca437b483d874a)))))) (q (q (q (q (q (w 0x11f42634cad8632 0xcbc37b4cb58a2a 0xa8c1644cbf863a 0xbb402784a49983) (w 0x35942cf42ed81ea 0x331613c81e49987 0xa840bc8173000d 0x1282003c2df07d2)) (q (w 0x1ac40704ccb88fa 0xb1a070cbb30d36 0x3572358c0e10056 0x11fc2504ccf88fe) (w 0x2522250c0e1186a 0x2c261ac35f0346 0x1d44584cd3811a 0x2afe07a8abe9163))) (q (q (w 0x1db2044c2150111 0x35c3534cd786c6 0x79a65fccbf01a2 0x74c1794cdb8542) (w 0x33de06b8a9a99d7 0x315a67fc2a11829 0x189424f4c578b7e 0x28be2d98a2e9a0b)) (q (w 0x341e0bc85b903c9 0x272a68cc18705a9 0x1a43b949cb88c2 0x2e3e2328b8e9a37) (w 0x1a9a691c35d0ded 0x32b41a945db8bb6 0x116c276853a86a7 0xd4e59d835289db)))) (q (q (q (w 0x2cf259dc0691989 0xc1c0a34b3d86aa 0x33161438222860f 0x6e60f281b903bd) (w 0x326a694cccf01c1 0x2d9c3d04c9b839a 0x28ae10a8a2a96cf 0xe12695c06d01f9)) (q (w 0x1a1a194c32904ea 0x1db247fc68b11fe 0x1f4a3b6c3691456 0x4944844a2b8b76) (w 0x1ac44844127824e 0x34c662a875e8d63 0x5a40b58d1f0ec5 0x347e00d8011002e))) (q (q (w 0xee251bc0f3146d 0x9e1f683e7004e 0xe12358c2a10d61 0x16d441040a18142) (w 0x350e2da87909a67 0x351e0a7829310f9 0xf7255acab51471 0x352e2cd859d00b6)) (q (w 0x3826a6c35b06f9 0x1a9437d4d518176 0x55c3af4d5384f6 0xd643e84d5782aa) (w 0x35761ae868a9ab3 0x15146afc4cd09fd 0x2dc09f8137083a 0x12ec46688be9ac7))))) (q (q (q (q (w 0x139c42848cd8cb6 0x308439e4d6595ba 0x40450e810501c6 0x359e25c83330f2a) (w 0x359c3fd899f1101 0x219c32d85d71586 0x1a326b2c8111aca 0x16c42c74d678a12)) (q (w 0x29d26b8c5d90bae 0x249c2484a758bfa 0x2e962d38ba4924f 0x260a6b2cd6510b9) (w 0x940ef4d778caa 0x356e0d18d5a9afb 0x1c9c5d484e301c1 0x15326c0cbb30d42))) (q (q (w 0x341261fc523187e 0x262682cb930866 0x52c0a3844f00a2 0xc4e31783129b07) (w 0x16742cd805b039d 0x361619c8a088c5f 0x361e4f589ab1406 0x2bc26c4c3b10925)) (q (w 0x2bc26c5c3af0b56 0x29c43db4d91875e 0x110c00c83de94e3 0x3696235820a9b33) (w 0x127a6d3c46b1a7d 0x2e2a085c6870216 0xc6c6874b8b84ea 0xda44564da98656)))) (w 0x2ec61988bb0915b 0x18dc31f8b15095d 0x128669484a08c7f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,17614035657403322253988199937570127876),(5,222108194734179),(6,66527433515093),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(19,97926828761958442332684358),(20,761166618121920597),(28,125355601207437),(30,1040433780048076967),(31,9003056068993060470933),(53,8412530535465772695652),(68,918837137985609860),(73,837764099563708551),(75,123708951216303),(78,81370840432708),(80,2988665306904222900233),(81,1035947774888738918),(82,1013416031178530973),(84,391858251249393671),(94,1116978477548609601),(96,1270064574820999191),(100,1121523314164293729),(101,14363025563),(112,3099179116718851145732),(129,14497185989),(133,8560329672980928585810),(140,6107603004),(147,418865005472260125),(148,418870503634346005),(150,35737685082132),(158,7564052382712138514580),(174,7084004641198985355328),(175,218259904036963),(176,224307217989731),(177,123615875171906914477318165),(178,216060880781411),(179,544992186539229222),(186,1013416031178530978),(192,722988418740655753939327975428),(193,10773348923201055662084),(194,81919790997589),(196,1044931882184417413),(201,105565801316508),(205,810742502202318980),(206,35737819324436),(207,1026919682631049348),(210,70126110063686956488917124),(212,74961592098329422049026168),(216,1121492525825441925),(218,10846928735012546469897),(219,2150187976193350061137708989063174),(220,727940178934492593807220351012),(231,819750800968704134),(232,1035927981531660455),(233,1035923583082487942),(234,1035927981531652230),(236,2398355985748178935849),(243,454896551270432809),(245,8560329682332012560546),(246,126457663250575),(251,490925348289396781),(257,68010231742057156204273716),(258,544996034964398118),(261,981897982156111924),(262,564568365877355874538238672924),(263,1806001728584532012),(267,6308880455),(269,70126220897294127646212265),(270,436895897461628957),(272,7010586963918794817544),(273,102266259734690),(276,463926290647785513),(281,468427692258238472),(284,1153051809688305837),(288,8191345249716041629844),(297,30239925592079),(299,140750441906345),(309,131401304367238),(313,4058752127206894788649),(315,13503476072002699640892),(327,869296994543485073),(334,1099004218327802025),(341,262462633392378466706752110620),(342,12282282078),(349,119989023840511190087385094),(351,1639370194458026028),(361,103366241058964),(366,815247201072857245),(368,53332153114656),(369,54408155911284314405404804),(370,6308732987),(374,423386197420032007),(377,12752183462),(378,122060555919507),(381,99517413433477),(384,30830744715998680529911814),(387,104466289746062),(388,74357940935336641697374386),(391,9076897086833086128283),(392,1013416031312691357),(393,1103486374928408733),(404,292758717542432797),(411,8486322024707429556361),(413,869298643609600157),(419,91813382119477),(420,9150287688078344232980),(423,140754200363233),(425,122105418783585388170838045),(427,463906499438460975),(433,869299743725289634),(434,106115691282594),(442,125907236135081),(448,55531847475285),(451,12684271645),(455,34088551882799),(458,80273342496835),(460,262470492369517728868474404903),(461,32039670540121858879045636),(462,891803995416363143),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,124804368744580),(474,6778486829),(476,11953940565911115702276),(478,13691822212),(479,15302434948),(487,633895426261130433643538620578),(488,12027736550504854511622),(490,999917878962151559),(493,126458200178887),(494,117661570228358),(495,126457663250566),(498,9187550532977523703905),(500,1491011),(504,1031424932129906845),(507,15053020595190753755202),(509,923326993851793540),(511,8560208092838923411620),(512,932334193106534532),(514,8302030241949530955840),(515,986377388634980484),(516,7121258456904046452884),(517,119860593524899),(519,468429892288651341),(520,468425493705179204),(527,9445804950009255690412),(533,1067447680156934276),(542,981897982156013608),(543,4058707082415199346758),(544,140754200477925),(547,999917878559064212),(549,1040449173949063330),(552,113260906021007),(566,1013429776952729733),(576,14757823148216879308818),(579,119861130453138),(581,136904298914002),(592,28412966872730374338822148),(593,9076843046387410395302),(595,33551602663459632861003820),(596,77379554490088415020286108),(598,122060287959238),(601,135802303979668),(610,6174548013),(615,35737685082148),(616,468400752277372935),(622,53332421115933),(624,1099008066954502340),(630,53331481591837),(636,2150173130585465956269840052797468),(640,15034196124),(642,454910295635566633),(643,1747456585514975276),(670,9445602257236074447005),(671,14496997533),(675,1153058408905818320),(680,1153045214564819101),(685,9224493560170953719986),(689,999904682607779982),(691,122059683496071),(692,74357498236005668575559814),(695,9445777926209985183919),(696,127555161366691),(699,1062977070777794724),(702,2150098843603716500108249126813702),(704,4095650118955552137298),(706,75264155684703894810968198),(707,4095641109555126394930),(709,32039855016569794759639046),(710,57180980633668),(715,12950091770787864870978),(719,1071984270166769830),(721,125906229469331),(745,105014568083509),(749,8214633407304260020702206515888132),(750,269902967459890680502558244892),(751,727940178971584252433408524311),(752,140750441865392),(756,1639370194458083372),(760,130307430383788),(765,1648378493358686254),(768,71335183682455599869984942),(775,1108007568822436055),(776,77682671420237203461447816),(779,98417364082708),(780,136354475442263),(783,7382507575),(784,8191178623127905386653),(791,609138438975003871658447847592),(799,138003206561854),(814,3837386685926324232233),(816,815218059786330197),(817,53332488675408),(818,50583374045252),(819,824225259175288919),(824,100616858026146),(825,140754200363224),(826,74357940935341591244529847),(827,16846110906),(832,1153058409308422313),(839,262474119626695511910847709250),(845,1751936540138848260),(846,436900846605959197),(847,1769950938648330244),(848,1787965337157812228),(849,414377898519330836),(850,1751958533056086060),(851,1823994134176776196),(852,3318039),(853,1842008532686258180),(854,945855437886095507),(855,11342684293),(856,25389656068923176257732614),(857,3252501),(858,544751954893114210583598833812),(859,3318037),(860,3350805),(862,3252503),(863,32040297805993102333558828),(864,262470492037476332793191841836),(865,3350807),(866,1040457421158785193),(867,8264843959346011979829),(868,2251617368972795316747496375877660),(869,3318043),(870,3350811),(875,3318049),(876,3350817),(878,9445746394416664862917),(879,9187518997881305768098),(880,47834259185671),(882,3350821),(884,14905446628856040955950),(886,3350823),(887,1769972931565568044),(888,756690503667785768),(889,1783483730447679532),(890,134152566628500),(891,1819512527466643500),(892,1842030525603495980),(894,3285297),(896,3350833),(897,14352044320389790793794),(898,14499618272979467206722),(899,14942340130748496445506),(900,463918595878346759),(901,35738289135648),(902,3187007),(904,9150598491985956544632),(905,122057536102542),(906,1153027620096778402),(907,3252549),(908,3318085),(910,3252551),(911,9445602262733498425506),(912,3318087),(913,14647120165776485146642),(914,125355265302633),(915,14610298737421724516418),(916,15053034108739421585474),(917,1108012515215138985),(918,262472305868950137102397882384),(920,6778691661),(921,3187055),(922,67103352950438942177542276),(923,864795044384964763),(924,972895730301067430),(925,1008892638194090080),(926,80273342496875),(927,756685010740740136),(928,1026900988382969956),(929,80273342496852),(932,864771401797632064),(935,963850593599782998),(937,819735405523927094),(940,1035908187637710950),(941,1008886589873487968),(942,810728206269186100),(944,4990064567963310287404147288637574),(945,657604719426961424),(950,8523265060148270612625),(955,9076897063191639769236),(957,140750441807933),(963,8302034751047790600349),(964,1121499673590669445),(971,1013416031312847010),(973,1121522765549723795),(975,69823399128548118870745222),(977,495452590638030889),(979,102266461036706),(980,1153027618821652637),(981,9039940542793661210792),(983,47834057941047),(984,999917328870719671),(986,57181383336013),(988,6778658893),(990,5704917069),(992,454893802491289620),(994,123314344747336099095494722),(996,12885778485),(997,3959857188),(1003,9003042556542897651821),(1010,3726535066004918345748),(1015,3984965149812410720297),(1022,1013416030373167261),(1025,1121530463137759401),(1026,3837377668281373466660),(1033,53332488495121),(1035,9445777906967457898660),(1036,3837377668281373466665),(1043,6778527789),(1046,2150098844208105591415719610859524),(1048,73752887527039391577047177),(1050,1117012568181407864),(1052,8560329705973257527462),(1054,574474000446768720772995268740),(1055,8412706195644597207197),(1056,8449473576404574765204),(1057,797194311400980488),(1059,1116972980930379896),(1065,1031427681043259561),(1071,1941693),(1076,2150175606465212449601667782262828),(1080,123708011634857),(1083,7248289851),(1086,105015642783906),(1087,56631157776466),(1088,135252682399925),(1089,103366241001619),(1090,51682885672982),(1091,779213455781740692),(1092,1031430429688086685),(1093,3837386676579804168214),(1094,56631157776406),(1095,53332622811168),(1096,4362567727),(1097,8560329682331609342039),(1098,1013432525396541492),(1099,51682885394454),(1100,34088551882774),(1101,864796143829500051),(1102,50583374045204),(1103,1013422079700615325),(1104,9003056068993060806820),(1105,1117016417612955768),(1106,495453140528439366),(1107,51682885673030),(1108,131407076188334),(1109,468429892758446116),(1110,118210453495986),(1111,126455112474729),(1112,1116985626119446648),(1113,6308765751),(1114,441400597942820917),(1115,945856537599049875),(1116,12147990664),(1117,869296994543542434),(1118,30240126828564),(1119,1121530463204868279),(1120,1153058410180911319),(1121,1107986125593845895),(1122,1153058410180837559),(1123,3837242560841032974372),(1124,490949539155984452),(1125,135252212596799),(1126,1121523864994103479),(1127,104465886945415),(1128,106115154387079),(1129,74357498236005667501957255),(1130,7305734904839054360711),(1131,1031421083033829512),(1132,105007722922016),(1133,81919253839900),(1134,135256373387430),(1135,1112516666678747300),(1136,1842001935952134150),(1137,105015844151461),(1138,16711950505),(1139,1044941227764777096),(1140,47834460618772),(1141,14161469606),(1142,46733808001044),(1143,122060488810638),(1144,1121499673590669476),(1145,1153027619291414685),(1146,8560158544446727987336),(1147,140750441922729),(1148,118209782366374),(1149,14429741110),(1150,1044941227764793480),(1151,201217473757262),(1152,292763116192899092),(1153,6174449693),(1154,6509994013),(1155,454896551270359060),(1156,32989040254996),(1157,6510051357),(1158,1121531562716569781),(1159,8302025743849005637831),(1160,1810492),(1161,35737819299878),(1162,5704744989),(1163,1121531562716496053),(1164,106115489980583),(1165,869298644079460514),(1166,6174548021),(1167,122055791108238),(1168,1035927981732978822),(1169,5704687645),(1170,74357940935341591244529842),(1171,414377898989232148),(1172,53332153090118),(1173,13540387581146570522690),(1174,274854729019115366590001463342),(1175,4949482416688577983912224267509798),(1176,53332152950839),(1177,53332622712849),(1178,1918587496001439842308),(1179,9002826355171669549204),(1180,792729753027379335),(1181,32989040255012),(1182,1121496924677243028),(1183,55531511914578),(1184,55531847458898),(1185,53332153114694),(1186,941305654608928785),(1187,3136266277794537988117),(1188,34088551882790),(1189,6678189784575951675460),(1190,999904682607755406),(1191,81919790981188),(1192,1941596),(1193,118761684983879),(1194,851279847053607069),(1195,3837377660034230853670),(1196,9187334333253415149730),(1197,35737819324454),(1198,436895898602479645),(1199,6510256188),(1200,91813583446066),(1201,91813583446069),(1202,968374535735902355),(1203,6913007695),(1204,13691822229),(1205,1153027619761176733),(1206,1026926273861558336),(1207,117661570228367),(1208,35737685065760),(1209,135254628827351),(1210,140750441808037),(1211,454892702174330888),(1212,468427692124217361),(1213,1153058410315186357),(1214,53332018733109),(1215,9187541525778134745284),(1216,55531511914516),(1217,135252883726514),(1218,468429892288561160),(1219,1548380),(1220,1026919676791791668),(1221,459418844273319980),(1222,1026920776303419446),(1223,6174646341),(1224,6107603012),(1225,1035926876180766772),(1226,1098981675453816996),(1227,6510190624),(1228,9150287688079015387221),(1229,67103500366745203595444276),(1230,47834460299284),(1231,1564782),(1232,122602459422802),(1233,9003042535651304448173),(1234,56630687973455),(1235,468430989786751023),(1236,47834460495901),(1237,140750441906338),(1238,436895897662758932),(1239,1026920778719633462),(1240,1098977826827509908),(1241,990895282651799685),(1242,436895898602676292),(1243,136902151225532),(1244,122602056810528),(1245,1153027619626319888),(1246,47834460635158),(1247,30240126844950),(1248,53332488675360),(1249,6778740821),(1250,15905333301),(1251,7674638263315883761806),(1252,9076653868803640696852),(1253,468427692258435089),(1254,936843839980814476),(1255,963862685744357416),(1256,945853788819980435),(1257,114360954527880),(1258,6912958551),(1259,46734747344916),(1260,1121531563521933527),(1261,990912327162503316),(1262,136905574113505),(1263,140754200363223),(1264,140750441922733),(1265,46732801359901),(1266,53332153114679),(1267,468429892288282644),(1268,73753035317191153592598660),(1269,140750441849005),(1270,1153058409173917865),(1271,136904298651829),(1272,1107994922022486151),(1273,8117414164280978415764),(1274,33551491928950896100589612),(1275,468430992404308006),(1276,140754200355032),(1277,8781695141208258961583),(1278,125352446599252),(1279,14496882823),(1280,8264843954398209654804),(1281,1153027619291496610),(1282,1153058409375260853),(1283,1121524412534521910),(1284,106115355779234),(1285,1044961020249284777),(1286,1153045214162247888),(1287,1153045214162247887),(1288,1153045214162165917),(1289,9445746397715938082973),(1290,9445746396066469306525),(1291,463904850171043881),(1292,1564766),(1293,454899300049502249),(1294,1769605),(1295,136904567349431),(1296,136904701681880),(1297,136904701649112),(1298,103366241058973),(1299,16711999713),(1300,53331481591825),(1301,864783495552901184),(1302,55531042127901),(1303,463922444504588329),(1304,135252212596830),(1305,103366240837765),(1306,990895284665163924),(1307,14647106643980540108804),(1308,56630687973398),(1309,108311895253074),(1310,9076843046387410083975),(1311,124807187701924),(1312,124806717800596),(1313,1040457422433992870),(1314,8412526037911579992116),(1315,127005875388551),(1316,136901949841586),(1317,8191178622027722629265),(1318,864795044049420444),(1319,125906363785349),(1320,135252212621487),(1321,32947139744644019507281964),(1322,127006345191605),(1323,12282282047),(1324,12281438247),(1325,121502813560914),(1326,122058542801063),(1327,35737819324438),(1328,14899667119),(1329,1013406682913538184),(1330,423388948346871863),(1331,468430992874070054),(1332,382838957366747165),(1333,9187491977383724376245),(1334,792725353370058887),(1335,869298093988085922),(1336,12282257494),(1337,46734747541533),(1338,9076843046387611984070),(1339,12953510054),(1340,819740898450972726),(1341,1035913683047817277),(1342,56631627538470),(1343,98966516015165),(1344,7785350250756844961924),(1345,1026919679208005684),(1346,982993305351362778986130325510),(1347,468396903785209861),(1348,860283745827127432),(1349,68916889132202542184505492),(1350,743151119899574340),(1351,56826191711672146827321412),(1352,1108003719927611487),(1353,382843355748802580),(1354,17614380569785721819540063253036343300),(1355,106114683756605),(1356,6510305342),(1357,454892702778163205),(1358,55531511930965),(1359,968371786755506323),(1360,118209647952019),(1361,118209647976595),(1362,47832917008403),(1363,118210453495989),(1364,463926292661051433),(1365,1121496924073304226),(1366,53332421550148),(1367,1026918033095172228),(1368,53332421550112),(1369,3136216737647807332357),(1370,463918594536169494),(1371,122058542555271),(1372,2150098845719447346883892655210500),(1373,1117015317564457080),(1374,981897982156210240),(1375,391843407506776071),(1376,454899300183744553),(1377,876604),(1378,53881573171255),(1379,118761685901510),(1380,6174498845),(1381,401455),(1382,30240126771220),(1383,972895731106496695),(1384,32038895664264827462058000),(1385,127005875413161),(1386,10847144930335655264275),(1387,1112516666678870180),(1388,3837386676580274069545),(1389,247725470584791078),(1390,876636),(1391,11342610567),(1392,6174416941),(1393,463926292795285545),(1394,6174548027),(1395,468400752277233669),(1396,490947890223923237),(1397,262471398990104467996261335084),(1398,66527366406229),(1399,3837377684772437008389),(1400,486445941273698372),(1401,968378385771675814),(1402,876638),(1403,6308765755),(1404,108862792409223),(1405,810706763376115767),(1406,1035933475532513344),(1407,53332622827552),(1408,6510207008),(1409,4362559520),(1410,468427692862652424),(1411,108312969494662),(1412,3837377682025805750308),(1413,468427692124020744),(1414,74356280534697629862477956),(1415,126457663250599),(1416,118210252169397),(1417,66526292647977),(1418,1826878),(1419,118761685827679),(1420,6510207038),(1421,1071984270166646950),(1422,113811265822860),(1423,614084758006532751171148480632),(1424,127008023109777),(1425,463906499438485545),(1426,6174679117),(1427,269902968788186869195566759980),(1428,269902968788186869195566759997),(1429,382838957232390173),(1430,100616857993255),(1431,122105418783589237602459680),(1432,35737349513248),(1433,1044962122311065775),(1434,981902380337037398),(1435,136354475982984),(1436,7181320242),(1437,468410098126192657),(1438,35738087587869),(1439,116004651442244),(1440,74357129233564145076109397),(1441,752191854459822088),(1442,2150168177918171692144604718940204),(1443,468430991934283783),(1444,468430992873914404),(1445,3837386668332527419400),(1446,122602459422805),(1447,1153027620231151761),(1448,122060287959111),(1449,60480052568151),(1450,108308875231240),(1451,31133308248328310979305516),(1452,53332622712861),(1453,6510092317),(1454,14942340134597927993410),(1455,14610298741271156064322),(1456,609136625549358421578964369570),(1457,53332018831392),(1458,53332622876704),(1459,134153036390452),(1460,1099008066954502308),(1461,1108007568553951303),(1462,81920395018325),(1463,8744603462786566275220),(1464,869294244891959444),(1465,3800484172986658979881),(1466,1098984424098521116),(1467,936844939492442252),(1468,35738288914461),(1469,986391683024453772),(1470,609136625549358428175966994566),(1471,292763115857453076),(1472,8523395679932774629508),(1473,1040437628137422984),(1474,114360954527884),(1475,792713258406576263),(1476,15089670863666976956420),(1477,35737148137504),(1478,663631),(1479,140752589619407),(1480,468430991464718404),(1481,468430992672694351),(1482,515041091276020755919761637440),(1483,15503646892),(1484,7674768869354344947848),(1485,118761685704839),(1486,1153058408905801936),(1487,7248289845),(1488,140754200461527),(1489,468430992672546863),(1490,136903694753897),(1491,436900846606229533),(1492,14610298739071461736514),(1493,999912377309855878),(1494,1121496924207546530),(1495,73752887684667028473708692),(1496,29140413947945),(1497,67),(1498,3579091739246523310141),(1499,126457663250569),(1500,74357424422002278482460809),(1501,135255031472338),(1502,1044961021390258340),(1503,9150242665829321703544),(1504,118757189099653),(1505,1153058409308528856),(1506,4464575966839121977352),(1507,54432000286740),(1508,122602056810576),(1509,9076834030941080019078),(1510,1044935730206638215),(1511,14496702599),(1512,140754200338648),(1513,1031430430090764457),(1514,98966516703367),(1515,1918587497101152796676),(1516,1108019661034135700),(1517,7382507579),(1518,9003056068993060610221),(1519,1153058410180968679),(1520,140754200461543),(1521,756691059061342248),(1522,4464566955791106752548),(1523,136901480038575),(1524,127008694263970),(1525,56631359103061),(1526,83722024154955344087973954),(1527,56631157776469),(1528,10537279621),(1529,1121526065091354820),(1530,55012323650655255618715782),(1531,1153052358302605393),(1532,7382458423),(1533,1121527164602982497),(1534,1153058410180960485),(1535,468429893161099300),(1536,56631627522084),(1537,16510279843),(1538,1035925232349929606),(1539,9187527981989809660036),(1540,5704925261),(1541,50581897322528),(1542,52232909922324),(1543,3837215523849904463880),(1544,8707908163812231250052),(1545,122060489080989),(1546,463901001544704022),(1547,5704785949),(1548,6510256195),(1549,9076838537839242788999),(1550,9187491980684071469264),(1551,127005875388585),(1552,972895729294057607),(1553,14496727049),(1554,6715425576530815139861),(1555,1153058410180960472),(1556,136904768757953),(1557,4021858607171692167176),(1558,923334691171475592),(1559,53881573138485),(1560,846763051541749900),(1561,1031427680908943508),(1562,30240126918697),(1563,125355600846953),(1564,292766964349378577),(1565,436884902144081949),(1566,382841706011574301),(1567,1013430876934627518),(1568,1031423831812767891),(1569,14027366532),(1570,1040450275608510662),(1571,1114133),(1572,1031424932129833108),(1573,15235268791),(1574,75323526398020),(1575,35738154885168),(1576,1108004270019068111),(1577,16711950484),(1578,11342610577),(1579,73753182900152591254454440),(1580,15033098307),(1581,35738154885152),(1582,1044928033423761544),(1583,436884902143926289),(1584,1121499673456427156),(1585,35737819299862),(1586,9445854497302812336344),(1587,1121531562716496083),(1588,126459139006569),(1589,1121530463204942039),(1590,73753035317191154062360708),(1591,1035926878462746676),(1592,1035927977974374454),(1593,1098977826559041693),(1594,1107986125593821247),(1595,70126183859670450447646854),(1596,1013428677844263047),(1597,1107989974220062771),(1598,1031424932129874068),(1599,135252212498579),(1600,35738289086496),(1601,140754200232105),(1602,119860593524820),(1603,1121523865933775031),(1604,7969889745239352082566),(1605,105007723020336),(1606,35737282355232),(1607,122059683774609),(1608,99515802632276),(1609,86321663098964),(1610,8301958157414907936913),(1611,118759403692165),(1612,14496997523),(1613,1040435979809603719),(1614,71939646596776409689276550),(1615,53332488200209),(1616,262470492037476332793527459884),(1617,604186074354943536044875022504),(1618,860289795288826018),(1619,70126220951341721758015622),(1620,1040457421293019305),(1621,15089819494550180372486),(1622,14905446628856040898589),(1623,10256777048639016419346),(1624,2150170650171030010138756093460486),(1625,212945636320753039272520499204),(1626,50583642497050),(1627,6174449709),(1628,6509797393),(1629,136354475982996),(1630,123709958054086),(1631,262463237855265752723526688774),(1632,32989308690452),(1633,71939646596769812619509897),(1634,837766849014022289),(1635,53881908928562),(1636,869287647956467848),(1637,51683154124822),(1638,12282355878),(1639,51682885427219),(1640,105007723020320),(1641,936828446482432135),(1642,1049457471775875220),(1643,1040437629076996258),(1644,1107989974488637606),(1645,454896551404675113),(1646,382836208453361669),(1647,134705678049449),(1648,12282355881),(1649,106115624304809),(1650,490949539357368390),(1651,53332018872340),(1652,140754200223925),(1653,8486358058452586397830),(1654,1121531563521802409),(1655,7382769751),(1656,53332153114644),(1657,468418346409451527),(1658,10537205893),(1659,454892702778236933),(1660,15101255828),(1661,118758598410373),(1662,815218059786289237),(1663,463901001746030614),(1664,1153045214430691535),(1665,53332622876752),(1666,3837386685927398170694),(1667,454892702644117512),(1668,999917878961823879),(1669,1153045214564909201),(1670,999917878961578119),(1671,262472003526792244406432153644),(1672,544991085618315332),(1673,1044935730676441223),(1674,136903760986196),(1675,1116979029250982008),(1676,9002857884217955950761),(1677,1008885487810977801),(1678,1071983720276615337),(1679,96768365977616),(1680,1071984268623061157),(1681,14905446627756126617644),(1682,14496899217),(1683,1153058409173934249),(1685,9933299847),(1686,1008926177124515936),(1687,617050326775963686),(1688,761194108864921616),(1689,1026926276277772352),(1690,56628540252207),(1691,999917878962176183),(1692,999917878961954963),(1693,454892702778335252),(1694,1044931881915957381),(1695,1153045214430683344),(1696,1067474069576982676),(1697,1026906485068472348),(1698,14161526967),(1699,8191178624776501600398),(1700,5839142991),(1701,74357719601440902302318798),(1702,35738154827823),(1703,8560329705974398263431),(1704,3099179117818564100100),(1705,32038674262801896899411984),(1706,1648378493358686257),(1707,702640713217089569),(1708,819747495520755752),(1709,2150098843603716459575852614696964),(1710,6308716599),(1711,123160135041179),(1712,6510272574),(1713,537322803057337987338282827912),(1714,7181353014),(1715,14966177854),(1716,7248240693),(1717,14905446626656480772140),(1718,53881908641811),(1719,9076870068535266394247),(1720,544994385696464934),(1721,5839167565),(1722,55531042127892),(1723,136902151168178),(1724,1787985133870661682),(1725,50583239294981),(1726,3837138962656239099909),(1727,135802303979684),(1728,262471398731841019023376564228),(1729,855779597047955593),(1730,869298644079485090),(1731,140750441848994),(1732,46734747271173),(1733,59380540940373),(1734,8191250690618219151495),(1735,15101255878),(1736,486445941273698389),(1737,92919269843089),(1738,14647012043646870560774),(1739,4021845116713506611219),(1740,1035947775090065607),(1741,3837377668281709010985),(1742,7248502869),(1743,108307734503444),(1744,1819512527936544812),(1745,105007722962992),(1746,8302016732800855998516),(1747,1153045214430683341),(1748,262472003526792244406902038574),(1750,121501739794500),(1757,135252212621478),(1758,468429893160902701),(1765,97311141584949),(1766,3837386676580475396137),(1768,73751559383985732564910244),(1770,463906499438460969),(1771,262470492037476332793661726766),(1773,25994340339658275512434692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676426 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a22694c4db07ed 0x3440e4dab8be6 0xcb446d82d69b5f 0x32426d8c2bd062a) (w 0x195415782f913fe 0x19543d98d150eee 0x286452447778c9a 0x27bc4258511055e)) (q (w 0xc9461d47778eee 0x12f442589831036 0xbdc1a887770fe2 0x1f9440d4a198caa) (w 0x19543bb87f11306 0x28844268c1f0fb2 0x734649878b1432 0x1f96067865505f2))) (q (q (w 0x1fc250cc5c5117d 0x12f44258777120a 0x1dde3f286351432 0x12f468a88931095) (w 0x18d432a85c50cde 0x1e2c64981cd0fca 0x32446e47778eee 0x1dde3bb81008193)) (q (w 0xf943f2c5f319dd 0x34542888a309127 0x1954513884b0eee 0x2374322889291bb) (w 0x3454513884b0b8a 0x1a4c4b547778eee 0x27dc52c868a91bb 0x14443bb884f0b66)))) (q (q (q (w 0xa340c487429433 0x233c17b8959056e 0x6262e886550f66 0x1e9c6898d3d0e85) (w 0x1ecc15b82b505e2 0x80411e80b685e3 0x1154230876f00ee 0x2564288853892b3)) (q (w 0x256650c87d90ba2 0x55c3c58d930edd 0x1ecc5554a5982aa 0x1e2c35787429557) (w 0x256252cc15514b2 0x7045558a59051a 0x17440c482f105f2 0x256650c87d90caa))) (q (q (w 0xbc44ac89831035 0x28643ec85d10312 0x27fc0e941898caa 0xbdc17c826105e3) (w 0x1a4447288c50c6a 0x212a4acc655097a 0x6263bb89590312 0x28740828c210e85)) (q (w 0x2866482878a9307 0x21243bb879b1305 0x23120c4c1891a2a 0x142434347778d26) (w 0x5c44e285769307 0x180252cc327059a 0x1872300c3f90836 0x5bc2d045f18be2))))) (q (q (q (q (w 0x1a446134aab82d6 0x344e2e88570984f 0x37426c9c2970ae1 0x5a40b682130c9a) (w 0x2c8c39f4db3843e 0x16741ac8daa9b6b 0x194c0b7816b0f86 0x1e746e58d129b6f)) (q (w 0x23ec6db895b0356 0x6c3a489170eba 0x12ec32980170022 0x6c2e88db49a27) (w 0x1f0a6dac0170022 0x1e826dacdb50b8a 0x1d246898db51b66 0x23ec00b80110036))) (q (q (w 0x239449887ba9a27 0x36d61ac8a170f3a 0x6c3a986551805 0x1d246da80170022) (w 0x36cc3ae8d130f6e 0x300e00d8011002e 0x15a26d9c3271275 0x300c3e186510b8a)) (q (w 0x1f34689816f02d6 0x27142ba4c03802e 0x1d4a4e2c64b0b96 0x344e1a882fd06b2) (w 0x5c008816d0036 0x16726dac16b0cae 0x5ac0b786571b56 0x15a26d5c7c31b6a)))) (q (q (q (w 0x15a60b7816b002e 0x341de8ad70e49 0x17cc64e87b307f2 0x19643a983590d12) (w 0x5a46d587b70ad2 0x1f0c3a4816f02d6 0x15a600d80170022 0x1d0a56bca7f0cfd)) (q (w 0x6c2d38dab801a 0x1d0a6dac0170022 0x36de00b801b0022 0x15a2208c4150821) (w 0x13e26dac7b71b6a 0x5b46894db98832 0x1f0c32b874902d6 0x6c00b80111b6a))) (q (q (w 0x14662cb851882db 0x30242df87411386 0x6c3dd8bbb08ea 0x195c3e387ad002e) (w 0x1e822cbc4990022 0x1df418a8327144a 0x165c2738b5b0cfe 0x5a4344868b0876)) (q (w 0x36d43e18db70e92 0x6c00b80110ad2 0x16bc6d5416d82da 0x5b400b80110036) (w 0x2e4c5c845699806 0x1df62d88dcc8b2f 0x84e10f82130695 0x1a2a10fc6f50f41)))))) (q (q (q (q (q (w 0xd2e1ac877d12a6 0x1e84075821316cd 0x1bd627a8cfc8427 0x84c00f864f0e82) (w 0x443d08db701d6 0x1eea109c01b002e 0x193c3a086611776 0x84c10f862d0c66)) (q (w 0x5c008801b0e9e 0x300c3d085691b6e 0x87e2fa85188427 0xa8406a80dd1965) (w 0x289621b86c08efb 0x5c008819d0ea5 0x6cc3be4b918036 0x2e443d6835912b6))) (q (q (w 0x1d4c6db874902da 0x300c2b4821314e2 0x5b600d80170022 0x1a82109c0d50575) (w 0xf9c06a80dd0796 0x14d45ae83a9092e 0x1bcc37b86f90f8a 0x27215dc7c70f5a)) (q (w 0xf2c2c9409d88c2 0x33c04e45698366 0x11ec24847c5892e 0x162c5c8c0d514e3) (w 0x1a1428685690f8a 0x139c23087c70a6a 0x53c04887630b5e 0x5c008801b0a4e)))) (q (q (q (w 0xea4360456986a2 0x13a44848497065e 0xd7c088801f01b6 0x1304292814b06ba) (w 0x4400d85690816 0xd443e387ad002e 0x11845e4814e8ad3 0x4400d87630132)) (q (w 0xe2a3e2c219002e 0x1f145c9c29b130e 0x15a41fc835109ce 0x5c00d80110e9e) (w 0x11341ef456982da 0x12e4290814f095a 0x2e4c0b647c5802e 0x52c29380989793))) (q (q (w 0x86610c8017028e 0x2f2410c812f136d 0x12ec08080f109ce 0x1f143dd85690f9a) (w 0x5b415e857f06a2 0x4400b801b0e9e 0x15a6671816c8433 0x1d023e2c5af07d9)) (q (w 0x19bc24b85cf075e 0x194c257863309ce 0x1eec23087c50f9a 0x12b41e083df121e) (w 0x4c409785690286 0x6c07880170afe 0x4be082805f0022 0x1bbc35d8a7101f1))))) (q (q (q (q (w 0x139c33f8331063e 0x122a0a1c1af0366 0x1a54245c8c10c66 0x5b43e381430f76) (w 0x4400b801b0e9e 0x2eac22681488287 0x357415d4569895a 0x142429087bb08c2)) (q (w 0x2424165822d0ad2 0x4bc0a188470b5e 0x1d8c3a781af0542 0xaf4008801b002e) (w 0x4bc07d8cc8825f 0x4be0b6816b02d2 0xe6c36d8ac50d49 0xec41d483af0306))) (q (q (w 0x2424165809d045a 0x16bc23087c50b12 0x12e402f88470f76 0x4bc08080fd0976) (w 0x6cc15087c70ec6 0x443a7879d035e 0x347a04ec01b002e 0x1df404e809b052a)) (q (w 0xbac4a4879d0366 0x5b43d68219142e 0x4400d87430542 0x364c0b6409d802e) (w 0x2ea4248412f8ba2 0x314c0678d890d42 0x11dc38487c70f5a 0x1ecc39f8cff01e6)))) (q (q (q (w 0x27400d80170022 0x50c4f287ba8287 0x1f34097809d0f66 0x27604e87b315da) (w 0xf7a097c6931905 0x29dc3a941438886 0x5c008801b013a 0x2d9a04ec16d02d6)) (q (w 0x19fc3df83150c9e 0x8663d084e70cc2 0xe1c23a8d7f1771 0x33c075801f13ae) (w 0x1eec25c81050202 0x2bb43a7857f0432 0x443d081690f66 0x86604e801b002e))) (q (q (w 0x2dd45b383870f65 0x5b410c87cd0c9a 0x259c04ec09d0f42 0x145c256874e8433) (w 0x5c008801b0a12 0x162628b86868577 0x1d3c25c82bb0d0d 0x1eec1ef85f50b12)) (q (w 0x5c008801b0432 0x27604e842f0afe 0x5be0b781691141 0x2da10cc41d0a9d) (w 0xaee1de84270836 0x5a40b680eb16e1 0x196c1b482fc8b13 0xe8c1d084b485fb))))))) (q (q (q (q (q (q (w 0x15ec11d89f28b9f 0x12f4462423b9a82 0x159e29185668f5b 0x1efe07280ed0e9d) (w 0x1f16039806d0e9d 0x1f1e03880750e9d 0x1102450c3d314e9 0x26de32a88c58d26)) (q (w 0x254e1f389530a69 0x27ce118822b0709 0x356a538c55d1071 0x1cdc09f4b67863e) (w 0x1a445e847378272 0x2dd628d860e96e3 0x245a5dcc4651839 0xa5c0fd4bc98976))) (q (q (w 0x300e1968c5a97a3 0x1bda39ac5210e69 0x320e6468c1d96ba 0x1324222841d0415) (w 0x15542358894888b 0x2a743f948958a9e 0x1fc45b8848b0fee 0x122e25e889509ae)) (q (w 0x122a44ac6471775 0x33fe3fa848b8d22 0x200a689c4690415 0x12ec3f94d1f8976) (w 0x36962328da49a83 0x283c2a882030a9d 0x36ae0348bc48407 0x35026dac2b505ed)))) (q (q (q (w 0x2ffa6dbc93f08ee 0x18c41f24dbf82e2 0x19ae32885c50cd6 0x356a6e0c0cb061d) (w 0xd7c1554dc3854e 0x1a4c63242ab86ba 0x37162f9868698cb 0x12c2632c64b18c9)) (q (w 0x19b431985910782 0x371e2ac81ab0ca6 0x1fdc6e38ae30fe5 0x1ffc34986730b96) (w 0xf94318866e9b8f 0x1a4c4fc4dc98ca2 0x1ffc6e387f91b9f 0x374631a8d769b8f))) (q (q (w 0x1ffc6e387e90eee 0x1f3a3bbc7ff174a 0x1dde3ff8777025e 0xcec1a185ff083d) (w 0x371e237820a974b 0x23cc4d582850675 0x1ddc4f28d40850b 0x1fda6a0c7f10ffe)) (q (w 0x1fa432a88c51b6e 0x1ffc3f884e71a82 0xc545a747778eee 0x2ff63258bfc969f) (w 0xc3c32484d30ced 0x1ffc3bb8cfe861f 0x3326a0cb130eef 0x195c4504db78572))))) (q (q (q (q (w 0x374e2f584e09143 0x37663f9800d0fe1 0x4342814ddd8972 0x1b43ae8149022e) (w 0x107422280ab00e6 0x45e0268bd68157 0x140e24f8885005a 0x38c06682b90445)) (q (w 0x1e841de875d06ea 0x3a44c38d629bbf 0x195c3e7860f1bbe 0x16ec05380ad011a) (w 0x11cc6378a830156 0x13340a5814904ce 0x115433187f3088a 0x100c26587f509ae))) (q (q (w 0x2b6280841d09fe 0x135c6d284fb15ad 0xdd41a64ddf815a 0xe4c0818391060a) (w 0x40e3f587cf052e 0x2a0c2dd8da509f6 0x2b42a28549083a 0x40c4c440ad9bbe)) (q (w 0xf041f683e700d2 0x19fc32b84ab14fe 0x132c3f8800d0fe6 0x11c46d2876709f6) (w 0x135c22a85490a8a 0x40e056841d088a 0x4dc07180e9080d 0x12d40a483d9014e)))) (q (q (q (w 0x195c3d0867f062a 0x135c22284cb099a 0x107427f840308e6 0x1fca1a6c1030a02) (w 0x11541a686638cc6 0x40e08187f509ae 0xd360a1808d0291 0x377e06783a9092d)) (q (w 0x144c19d8d630e0a 0x52c2568267014e 0x5641a686d10292 0x135c3d087fb0fda) (w 0x2ac04d8103088a 0xdcc26684c10a56 0x11a410587f10236 0x1402055c29b083a))) (q (q (w 0x377c3604de18a56 0xc142fb84c5026e 0xd441b886890a26 0x52c3d88267014e) (w 0x1fac572834d0292 0x132c6f080ab0fe2 0x11a410584c1099a 0x107422287fb0fda)) (q (w 0x40c3fc853b0a6a 0x13fa053c4d708aa 0x29c23980ab8806 0x111a053c41d0a56) (w 0x13346c7814317aa 0x11142a282031b4a 0x40c05387f50a92 0x40e1e2858a814f)))))) (q (q (q (q (q (w 0x37620a1c3590555 0x1ffa053c0ad014e 0x183a056c0a719fe 0x198c101c6530976) (w 0x2b422284d708aa 0x107468980a70ffe 0x1fac26b89448557 0x29e05380ad0eee)) (q (w 0x29e05382ab0ecd 0x2b629285270415 0x10b2155c0910415 0xdb466c4085810a) (w 0x1e8414382930446 0xea44da434d8cb6 0x11162df88a0878b 0x115c343843907cd))) (q (q (w 0x1b466944398a26 0xfbc02483d0888f 0x115c29a447387ce 0x1b2434344cb8a26) (w 0x1a2c33f82ff0cf6 0x27fc6378ddc8a8b 0x15260e287770fea 0x183e3d082970a79)) (q (w 0x3c00a811b01e1 0x40a331c07101fa 0x125c2c8847b08f2 0x31bc2738bc70922) (w 0x1fec07e80cf11b6 0x1fe40d080710086 0x198c2a48777038a 0x183c13f88f28207)))) (q (q (q (w 0x9fc17145498f42 0x40c038800f0422 0xb8c19d8ce285c7 0x7fa171c7810f42) (w 0x1c417183890b9a 0xb8e3c085490206 0x5c45ff88db15bd 0x1fdc2ac829703f2)) (q (w 0x40c0388c6f05c6 0x1c45c187f90eee 0x169c47e42e38206 0x2da2a4c10300e2) (w 0xc5411e83930c26 0x7e42e6890b033e 0x32e43b3829503fe 0xb8c0818071001e))) (q (q (w 0x154c053854e8207 0x1fd46ee8104833f 0x1c43bb85490206 0xb8e1ec8c448207) (w 0x2a7a2a4c65b18fd 0x2e8c3444115822a 0x198e02a8cd28c1f 0x1b2628d851f0415)) (q (w 0x70c1ef844d029d 0x228653b836911a2 0xef2468c35918bd 0x341201dc03b084e) (w 0x8d465248fd8862 0x2edc2584235860a 0x110c2f8494598a2 0xa04395821b07f2))))) (q (q (q (q (w 0x17c603b8c5c8887 0x161400780710349 0x19445ef897b0c62 0x177a0d2c5c90976) (w 0x1616252849f0c4a 0x2954157830505ad 0x2952182c64f018e 0x19641828649061a)) (q (w 0xc1632782af0aba 0x177e40d832d0f15 0x15740e48bdd0445 0x36ec182801b0c9e) (w 0x90c16d43058cb2 0x26d632781950aea 0xb6c11184870611 0xf7401f85ed0806))) (q (q (w 0x193c00781990aea 0x100e5b186c08613 0x5ac0e683090741 0x19642ce859b13f6) (w 0xc2618282af0aba 0x15740ca803f1369 0x20e25dbc64f055e 0x157432c81cd13e2)) (q (w 0x2c4c4234839855e 0xe7c2b98603140a 0x20f43a1874f0e7e 0xc14327855d1072) (w 0x1a2241cca4f0612 0x17cc41c816b18ea 0xc2615786590612 0x234a41cc64f17b9)))) (q (q (q (w 0x4a41ec65907b2 0x234e1cf83bb0bfa 0x1a1c2e7c5090b9d 0x249446985790332) (w 0x7242f98bb70446 0x19642d0859b1556 0x20f4182864f055e 0x2d820e4c55d0612)) (q (w 0x15e41dd8013124a 0x19645db83a10332 0x20f4182864f055e 0xc240e483d30aba) (w 0x5a40b78c6c8393 0x193c2ae81c90022 0x7261dd857a82df 0x5ba182c64f0332))) (q (q (w 0x246c4d1416f8b7e 0x15ea184c64f06c6 0x278c3c643638076 0x1ffa469c8490fe6) (w 0x343f949a39bba 0x56a4f8c7f10ffe 0x27cc26286d909ea 0x2aae5d986c107ee)) (q (w 0x2c4e23c84df098d 0x1c0c344843b0d15 0x24b25b0c5e90e8e 0x1a24127843b0986) (w 0x1064561837d0d16 0x2ede193867f173e 0x1b02471c2b511c5 0xdfc341824d0826)))))))) (q (q (q (q (q (q (q (w 0x9366058ae5070a 0x14a22eec2ff0bb9 0x1b02294c3f907fa 0x2552341cb3d09da) (w 0x30cc420859d037e 0x193c0c7803f11be 0x24aa59ec5c70aba 0x19fc33e82770832)) (q (w 0x1a2c21d867f0986 0x21a429c42778d12 0x11b2434c88f0a6e 0xeb4464446d96ea) (w 0x1bdc20886a70cf6 0x19f21d6c5f713ea 0xcac1be888f8456 0xa9c2c38ac49193))) (q (q (w 0x2ad428a83ad0936 0xfa42eb868b154a 0x126e5a383c705be 0x333c43f847d0759) (w 0x2d1c24d835d0d0a 0xb7c1f485d7078e 0x17a41d983e6875b 0xece2eb8707086a)) (q (w 0x104433d841319c9 0x10d467986a08823 0x11f423f86c10766 0x1d3434384a5093e) (w 0x1bdc37c86f31a1e 0x126e12c86868767 0x12f408245878d16 0xd64196837c9257)))) (q (q (q (w 0x2b163298bc8956b 0x452101c5250405 0xcfc68c41158572 0x29d62df8a748573) (w 0xc222f8c5d10be1 0x122c4d1430986ce 0x26162da898486cf 0x129a2eec5d50bb9)) (q (w 0x1a5c6c344a78bae 0x109621286009347 0x362210dc2110435 0x2ecc3be460181ba) (w 0x93656e824c8efb 0x2d1e4048c4f1039 0x2f266548ad31505 0x293c0c78bcd0eb1))) (q (q (w 0x2f243fc8c690b46 0x21025e4c5a70b5e 0x1cac2ae82dd007e 0x63c2d788df101e) (w 0x2f243f489af0c9e 0xffc1ba48418b4e 0x2bec40843ff8316 0x367c52c45d98bb2)) (q (w 0x2f4252cc00d0b4e 0x20e40c78bd3007a 0x31ec3154afb8aba 0x2f2623b868906a2) (w 0x18ba5e6c5e309c1 0x2f4630e859d04ba 0x63c63e8a3b0aed 0x1a1a51dc85310be))))) (q (q (q (q (w 0x119422945818b02 0x2f762d7879288a7 0xf7400c805911dd 0x2ce4347862a91df) (w 0x1b140c789e88d1f 0x2f224f4c55d0c9e 0x2ce668e86590be6 0xfdc2c58cab11d1)) (q (w 0x352428a8b390bb2 0x169c23b810b1ae6 0x2ecc1528627001a 0x3c4f481c50086) (w 0x112a5e4c00d0b4e 0x14543834bdf8932 0x18ac0058d490216 0xfa44088d731817))) (q (q (w 0x169c23b8bc917be 0x157c00b857f001a 0x17646054bc9838a 0x342d384771ae6) (w 0x23a25efc3e90afe 0x1bb40b18ad50602 0x11dc16f83e90542 0x7142af8bde82c7)) (q (w 0x342d3800f13d2 0xc065e482df0542 0x23ba5e4c071188d 0x18742cf85eb07ae) (w 0x43c2f98da50f4e 0x1fac120861f0222 0x36426b87810206 0x162c474848f019e)))) (q (q (q (w 0x2ce43f482a90d56 0x1c1c34783f70016 0x42c6a485090a2a 0xc043fd87ed1ae6) (w 0x11dc24c81c513d2 0x5c2bf800d0b4e 0x2e2af8043001e 0x129c2cf82491b19)) (q (w 0xd6430f88c90be6 0x1a3c15382df0afe 0x35246b985090a2a 0x342d384770216) (w 0x28ac16f83e90afe 0x268c6a04103801a 0x268c3e74241802e 0xa8408182410603))) (q (q (w 0x169c08585150d1e 0x35cc2af80170afe 0x2c5d984771a92 0x14c6234103801a) (w 0x1f8c2c541038206 0xaa4477c5bb0483 0x23a424884df0d1e 0x10c2bf8bb30206)) (q (w 0x2c6a48d730abe 0x1f3a081c477001a 0x2ce62dd87d102de 0x137c34782a511dd) (w 0x15fc4748491072e 0x35246b9855f0086 0x23be0068b3908ee 0x14541608ac307ed)))))) (q (q (q (q (q (w 0x1d5c0b088ff0c56 0x2ce44778bb31956 0x11dc6b98d490206 0x2c2af80430afe) (w 0x2edc541400b801a 0x326c4108ad306a2 0x20dc61b857f10e2 0x162c5e488e88207)) (q (w 0xa7c08189af0552 0x16d443788370d1e 0x35246b980430afe 0x169c23b810b0a2a) (w 0x2c0068c37038a 0x40e26b82f48017 0x1abc2c58741091e 0x26f424f80bb0a2a))) (q (q (w 0x342da886f08ee 0x2a9417a8a848177 0x123c1ac84d71752 0x2ec1e083e11082) (w 0x30dc54181751042 0x21bc23b8d490e4a 0x2ee00685b5106e 0x1d3433d8cb70bd1)) (q (w 0x37406a8cab1b02 0x1a6c118850682c3 0x364069867b0cfe 0x70c4d740d389ea) (w 0x30dc2d3810b1166 0x36428480ba81b3 0x34c3c880a51042 0x30dc00581611506)))) (q (q (q (w 0x21bc23b8d491ae6 0x29600685b5106e 0x26f434780c30b15 0x23a424883e109be) (w 0x342da8d7308ee 0xfdc28a88fe8177 0x29405d40d98eae 0x35242da886f106e)) (q (w 0x2962bf800d08ee 0x294370844b135d 0x3424c8c370e4a 0x244417a40a588ee) (w 0x27a43f48c250582 0x33c07e80750ea6 0x1abc17a87528217 0x2674248878309ae))) (q (q (w 0x169c24c8ca70216 0x14242ae800b001a 0x352424f85150d1e 0x2942af857f1ae6) (w 0x17a45cf410b88ee 0x188418882251456 0x248c59987470efe 0x1f8c59c87d10e06)) (q (w 0x14546b9810b0f3a 0x15742af85a71a92 0x142400685bb014a 0xf243708477093e) (w 0x2042004c00908ee 0x2ea085c7e3194e 0x11dc6a488e9072e 0xd430382008177))))) (q (q (q (q (w 0x63c4f48b3d0aea 0x5d62ae864f0d8a 0x142424784d71335 0x2b5406f88b3005a) (w 0x1bb435c87eb0f02 0x36406780d302c2 0x169c0ba85d90176 0x16ec5d9855f0afe)) (q (w 0x35cc23b8d49001a 0x1cfa160c2df02da 0x904010848f0206 0x142428a877f01be) (w 0x34c0b086b9154a 0x2ec06c83591166 0x15fc16087e31456 0x342dd8bb30abe))) (q (q (w 0x40e6b984771a92 0x2ce465381750fd1 0x40c08580bb02c2 0x15fc2d3849902da) (w 0x16ec5d9855d0abe 0x35cc23b8d49001a 0x329c57d87e88207 0x42c05d81611672)) (q (w 0x157c2bf85a70932 0x342dd8bb30aba 0x40c6b984771a92 0x5843fe87808217) (w 0x17642b880bb01a6 0x15fc2d38afb052e 0x11dc6a48bb30abe 0x42c16f81031ae6)))) (q (q (q (w 0x2c0528009001a 0x2ec0b0830081a7 0x40c069879d0fc6 0x11dc2dd8d491ae6) (w 0x242af800b0afe 0x2600680a51766 0x1d62005cafb02e9 0x31bc01085a315be)) (q (w 0x2ec0b186ab019e 0x16ec45786e115aa 0x20ec06c86ed18d2 0x11dc6a488751ae6) (w 0x29600685af0012 0x1d46c1810d0eb1 0x311c6708adf0136 0xd441ad83551556))) (q (q (w 0x2edc5cf80cf0232 0xc444118a59064e 0x1f0c6a48d730a56 0x248c3c9883b10ea) (w 0x2946388a3b18de 0x11dc2d38c69115e 0x26004800d0b5e 0xcc433e822f1275)) (q (w 0x213c2d887d8814b 0x34e1088a4c8177 0xe841d18acf0ea5 0x40e349897a81b3) (w 0x130c33f410b8ba2 0x206c004881c82c3 0x2b6c0ef41639052 0x96421a84a682eb))))))) (q (q (q (q (q (q (w 0x1a2c343853513ea 0xb0651389588483 0x6640c78c4317a1 0x13845b4855d0cae) (w 0x31aa180c64f0b7e 0xeec27043978b96 0x148410c8a0c8793 0x41402a87348897)) (q (w 0x141e6c784b9143a 0x2ee22ecc47116ed 0x10dc10b46078a3e 0x48c092867e842f) (w 0xad414e82228d73 0x9642c946c58c8a 0x10742a946ed84a2 0x37443d6441d8a9e))) (q (q (w 0x145428b858a8e07 0x1cd60d5888a8e4b 0x135608884fb09a9 0x26aa1eec3dd16f9) (w 0xf844a147fd8d26 0x1ea21f0c477091e 0x32fc45e47a98d26 0x149425a483b9276)) (q (w 0x2c32420c4830cae 0x222e15780ed01ca 0x162a46bc26f11ad 0x125c248847908f6) (w 0x4142908d0c91d3 0x256615788f891df 0x144c64683290d05 0x2bc2341cba702aa)))) (q (q (q (w 0x10641cd497b8b52 0x266e1d784971aea 0x267626f84f10e59 0xfdc65086c3195d) (w 0x26f6314847908f6 0xebc03485b907dd 0x28ae42c89e988c2 0x19f251dc1670fed)) (q (w 0x1512526c5e71b7a 0x32d429b867f023a 0x161a52cc51109b6 0x1d1c15f45878a22) (w 0x2dd41ea820a9507 0x2aae27387f0950b 0x1ee61d587b907dd 0x3312561c3c31609))) (q (q (w 0x14842a54acf8526 0x2b4e29087f28a97 0x12ba1cbc64b072d 0x139c4dc4ad58c66) (w 0x122c3fa87f115b7 0x122c55587f495e3 0x2c163298cec95f7 0x2c143198653095d)) (q (w 0x55c6928766960b 0x197c3bb87eb0a6e 0x142424587f515f6 0x22cc3f54b05960a) (w 0x2cf6284865f0eee 0xbdc13085c505e1 0x233439c84b10c8e 0x2cf43f48b050ca6))))) (q (q (q (q (w 0x1e846268c8885e3 0x26242dc86630782 0x1d9c3c0846f0102 0x80c0ab81550416) (w 0x1ddc3f5855f15e2 0x1f3c24587f50cbe 0x1fc41788449160a 0x287c45987e885e3)) (q (w 0x142432f87770fd6 0x1fc2178c2f10fee 0x194c2e587f71682 0x320a331c2f115f6) (w 0x319c25747398a62 0xbc633182f10ca6 0x1992055c3f90155 0xe043f844af89ce))) (q (q (w 0x122c3fa82f10fe6 0x250c3fa46638fee 0x198c51089930916 0x402331c2f10fe6) (w 0x1fca331c66311b6 0x1fac0aa82f11382 0x198c277865f0eee 0x262a178c48b0fea)) (q (w 0x264c1e38b97044a 0x27944a187e90786 0x197c3bb87eb0a22 0x1fcc3f8848b0fea) (w 0x3672178c2f10976 0x122e3a683f70bd2 0x19fa331c9f30cf9 0x27322eec67b0bba)))) (q (q (q (w 0x36e433e466580fe 0x18d436247778cfe 0x328c0cb8b689327 0x18cc24285eb0eba) (w 0x111442087b10416 0x21062ae85bf107a 0x27061e9851f1979 0x34dc5c086330791)) (q (w 0x1e8429083c98bd6 0x12e45ba89c10416 0x1fc24e6c7f50cb2 0x2734578c7f30012) (w 0x273617887ff0fea 0x270c0348b8d0e59 0x10344c489851a22 0x2dd4256820b0782))) (q (q (w 0x1fc44f889c10a42 0x27343fb8a4506ce 0x19643f687fb0fea 0xd9e0eb82f10ffe) (w 0x10e44a987391315 0x1cc43f687fb1312 0xd9c273857f0fee 0x1a2c1ad86a48e73)) (q (w 0xf242f485090e8e 0x1e84222820b081a 0x1a2a1e4c55f0ff6 0xf2439c4953976a) (w 0x2b9432c89f112e6 0x1fc4273867b098a 0x29121e4c36705e2 0x75c16f83c91672)))))) (q (q (q (q (q (w 0x13721e4c2f10ffe 0x1042341c68302aa 0x143459388410782 0x2ce426589530a12) (w 0xb7c3f687fb097e 0x13144af852b03ae 0x1ffc3f884e70cf6 0xf241b3855f05e2)) (q (w 0xac23d80de8793 0x1acc4c088ab127e 0x2914398895316be 0x257c19683c90fee) (w 0x75c3f687fb09ce 0xbc43ff87f106ce 0x25e43b687668793 0xf243f587a11312))) (q (q (w 0x1fc4273867f062a 0xbc43ff8a4506ce 0x90c2ba473983ae 0x173c2ca876d032e) (w 0xadc3d881cd0f3e 0x3514179814f0c6a 0x19642848369115a 0x1e8466b82110aba)) (q (w 0xa446e2861c839b 0x340c22a85bf0bda 0x2ce44f88cd7039a 0x1fc41e487eb0e72) (w 0xd9c0eb82df0f42 0x2c6a0e6c2f10ffe 0xd4434485f30b8e 0x7343e781c305e6)))) (q (q (q (w 0xd9e01d8246839b 0x36441f3869917ed 0xf2617887f71312 0x17341ba842507fd) (w 0xdb443e87a70792 0x22a41e087f90f42 0x28ea1b6c1cd19c2 0xbcc31a81a10d8a)) (q (w 0x1e841e0836d05ee 0x196c0e687f90ffe 0xdb667082f113e2 0xa742748989091d) (w 0xbdc357887d0f02 0x11d432184851502 0xdb43d886330c8e 0x1fd44f8865b0f42))) (q (q (w 0x25043fb436d85e2 0x65c046875c86eb 0x17b4053857b138e 0x33c52582930476) (w 0x123c2488767074e 0x12141ba84e71026 0x1e8431984750c86 0x1b402c80ae832f)) (q (w 0x1fc1498b1d07be 0x272c3b340599496 0x65c25a83c100b2 0xdb43e786830f02) (w 0x1fb43fd87a10fea 0x27c432d8373039a 0x1f5c3fb405985e2 0x24fc33d8033006a))))) (q (q (q (q (w 0x2a143ae80e901fe 0x190c23a86330f0e 0x12e42a684d71776 0x36942a684d715ae) (w 0x16425c8b751a72 0xd617889f10cb6 0xd3202cc0e91781 0x65e0e68299180a)) (q (w 0x2dc0a2807719d5 0x2e1422381970166 0x24cc3b3846f0102 0x2b43fa8ba70f02) (w 0x27c401a85090a42 0x1ffc63782f1039a 0xd63f881cd05e2 0x1b0c025847f01ed))) (q (q (w 0x14c41fb89f710fe 0x93429d40ad88b6 0x164a07bc4ef065a 0x1bb41c1824b049e) (w 0x13ac5928534828b 0x8ee6a287b0832f 0x53c048808d07be 0x11843b385110fe6)) (q (w 0x2aac29b853b0a12 0xd43f58369039a 0x15c45081d28497 0x35141798a61096a) (w 0x7341b4814f0cb6 0x1d9a126c0350fd6 0x142429a84611726 0xd43f58369049a)))) (q (q (q (w 0x23f423e80ac849b 0x1fec29a887f111a 0x1fe42d782df0fda 0x9343f9824b039a) (w 0x1fcc28882f10ffe 0x1faa056caab049a 0x16c43e7803510e2 0xbc43ff81cd0ff2)) (q (w 0x196c17889f1006b 0x27c2125c0ad0fea 0x2b43fa80350932 0x31c4a2403585e2) (w 0x4040828a1d0eba 0x1fd40e684b91736 0xd43f9824b015a 0x2c9c4de893e806b))) (q (q (w 0x19c49a8496815b 0x104423d83ef0092 0x2b41e2845b0752 0x2c6454c87ed0b76) (w 0x19ec11887fb0286 0x1fa43f884e70cfe 0x31e17887ff006a 0x2b44de811d098d)) (q (w 0x19ec11881970d3a 0x50e27384cb0cfe 0xea40e6c123092d 0x2b4125c4e716c6) (w 0x132c06381430a1a 0x1fa424c87ed0ff6 0xd433f867b0462 0x1f3c3f887f509ce))))))))) (q (q (q (q (q (q (q (q (w 0x31c2dd89f0818f 0x31e17887ff0f9e 0x1774360811d1625 0x1a2c29a843506be) (w 0x65c4598d5d0d0e 0x8c43f687fb0a6e 0x1fa44af84e70cf6 0x105c0e6411d806a)) (q (w 0xd7c2ee8ca116c6 0x8c43f687fb06b2 0x1fa44af84e70cf6 0x474289850d006a) (w 0x1fdc39889f4823b 0x186c2e385cd0ff2 0x204c34c87670532 0x31c3f6837315ca))) (q (q (w 0x19ec2f187f10fea 0x2b20a1c5f305e2 0x1fec2e687f70e62 0x1fc424c80c70fda) (w 0x19fc33d82310996 0x73601a87e90fea 0x12643f687fb0159 0x19ec11884cb0fe2)) (q (w 0x2b601a87e90cfe 0x33c20683ff0d69 0x92c3fb84970f02 0x29c05687310752) (w 0x1fac14b81cd0c3a 0x1fc406387a10286 0x19ec11885e3062a 0x1a242f987f50cfe)))) (q (q (q (w 0x1fd2053c7f51532 0x29e3f880a7023a 0x29a056c4691b8d 0x1fc2053c7f51556) (w 0x1fa405387f313ca 0xaaa053c7f5006a 0x1dc05b80b50102 0x3da056c0ad0532)) (q (w 0x91421540c782aa 0x29fc48a87f0823b 0x33ec3ae41438f02 0x2b42b4810d0262) (w 0x1b2427d820b07aa 0x2b60a180a709fa 0x3694241863f09a9 0xd6405385210a9a))) (q (q (w 0x50c05680350fd2 0xbc43ff80a715e2 0x12e457840ad8fd6 0x4c605382f10ffe) (w 0x2fa41e08dcd0ff1 0xd43f487a11b1e 0x243f985bb014e 0x29c17887ff0fe2)) (q (w 0x1fac09880ad0f9e 0x129c124862e806b 0x50e02981d4815b 0x67c3f8800915a5) (w 0xbc43ff86970262 0x7b201ac0a7006a 0x3943a740a7889a 0x12fc64b8bcf1976))))) (q (q (q (q (w 0x197c29b81530ee2 0x4c642b878d09d2 0x1a4c1c68d850721 0x7363db8714833f) (w 0x27b420f82690721 0x107a0f6c2970ba2 0x82e19f8297079e 0x173442c86f51091)) (q (w 0x21841c882690416 0x246c19f878d03da 0xa5c3db81cd0682 0x1a4c3308860839b) (w 0x73434b88571092 0x17343e38200839b 0x73442c85a3031e 0x68c0ba41cd852e))) (q (q (w 0x7b65e9803482eb 0xb4a105c415131d 0xdac1b2891b032a 0x92e504838a848b) (w 0x9362ae85bf1071 0xaae153835d0605 0x2f62178c6511189 0x1282181c6330c76)) (q (w 0xdac19d42ed85da 0xdb61548dc2869b 0x2dcc137877b19b5 0xf264fa84a686eb) (w 0x32821e7c51d09a9 0xffe052868b032e 0x17dc0d789a704b5 0x19fa0d7c35f04a6)))) (q (q (q (w 0x113c0a34253863e 0xa946b6425b8296 0x154c2648554882b 0x1e34004878a8857) (w 0x2cd40048c84886b 0x11fe02982f2889f 0x213a205c42b0815 0x129a215c85b0012)) (q (w 0x11e459344c7842e 0x5e424884970416 0x19ec33f86a30462 0x135655380348993) (w 0xda45cb82910715 0x15a638783608aa7 0x165628985f90d0d 0xcc433e822f0599))) (q (q (w 0x29640cb8240845f 0x13bc33f83350642 0x177654b867e8483 0x13bc3c545f98d16) (w 0x1bbc2b4463f89ce 0x15d41218b6e8ad3 0x12f44054243910e 0x157444946839442)) (q (w 0x2022341c6830b82 0x2884341869d8976 0x15c44c98c1e8d07 0x17045998d270c1a) (w 0xa7c26746b58aba 0x133e0b8816f006a 0x5bc361c97d0069 0x1b2634181890d8b)))))) (q (q (q (q (q (w 0x2c1c15b84850ab5 0x1c3e2e0855d107a 0x1c3c38accef1039 0xef410a83fd0cee) (w 0x25fc2ba8ca30082 0x17cc3258bfd0c06 0x5bc2ae85c107ca 0x15741f286b5136e)) (q (w 0x1b2634186c90b82 0x4a387c4bb117d 0x2e7c40f43bb8776 0x2fcc2f184bd006a) (w 0x277239cc9b702de 0x133c324475d8c96 0xff409e86770196 0x85424983bd019e))) (q (q (w 0x15d46518c570082 0x215c23b8b9f0bc6 0x1e3c2e0864b0ca2 0x207c2ae884b1246) (w 0x1ce41d389b70eba 0x32e50f816f006a 0x1a0c06585c1190d 0x1ad468e40cb8d92)) (q (w 0x2022065c6830196 0x204425d88070052 0x85619586f8827b 0x1532267c0eb175d) (w 0x1412236c52108da 0xebc6cd4677864e 0x218c33b884a8d07 0x26a442b46b58196)))) (q (q (q (w 0x212c46e84bb0f1e 0x1eec35a881f1b9e 0x337c68f46b59016 0x1ad43ee87bb0dbe) (w 0x245442546b59016 0x3bc18a86c98f1e 0x305c42540ef8f12 0x1d6c07386df8f1e)) (q (w 0x19445ec8a4701de 0x1a4c40f82af0c9a 0x202c35a8035140a 0xccc59540ef8b8a) (w 0x289c07746b582f2 0x1a741c0880681df 0x3bc065880d13f2 0x1ce656288088d3b))) (q (q (w 0x11dc39c8a1b0069 0x2004247880d0c52 0x139c2e2869d0d26 0x203440383af01de) (w 0xf8409e469d8196 0xd456289171012 0x4f640384e712fa 0x202429e89a90f05)) (q (w 0x19ac25d80350bfe 0x1a4c34082970206 0x1944403813d1002 0x1f443d280ef0b8a) (w 0x2d643c1413d8d3a 0x35dc4be871487c3 0x4f450280350312 0x18c41f285f30c6a))))) (q (q (q (q (w 0x277a340c5c501de 0x1a065f086810b8a 0xece4c583c30765 0xf0e2fe83d30b3d) (w 0x32638780c91199 0x20840c48381103a 0x3bc2e280cb0ca2 0x167e3408693027a)) (q (w 0x3bc2e286510191 0xabc36140c9827a 0x1a06077859f027a 0xd234ec7bf17b1) (w 0x139c328869d123a 0x32409e8a4701de 0x32432686c28193 0x62434080ef0b3e))) (q (q (w 0x257c0c440c9827a 0x167c19380ef027a 0x1e440358bd88d03 0x291c0c4838116b2) (w 0x324288859f0196 0x193409e82af01de 0x1ae3288681006a 0x3262e48691069d)) (q (w 0x32e32885c50205 0x373a077cd5f026d 0x1934401413d8976 0x3de0b080f6869f) (w 0x107a1c0c50b1995 0x171410885ff17f6 0x18fc64981008a17 0x353c33f86911096)))) (q (q (q (w 0x212468a8d1f0c62 0x212a2cfc5c9064e 0x1ac2cf86911262 0x19cc4b181a48b3f) (w 0x1724035859f17fa 0x8442ff8442834b 0x2d6446d878b126e 0x345424c864d0a22)) (q (w 0xd4486884b069e 0x2c2e48651034a 0xd42e4837302da 0x1ecc3d441a5834a) (w 0x42a1a7c1a51036 0x241401a44438ca2 0x212c1a7878b0886 0x17240d2881b1852))) (q (q (w 0x14f4482878c834b 0x1a4c14b80350a16 0x1ac32889e50206 0xd3e2e48d93034a) (w 0x1b1a221cc2910ad 0x231401a8393174a 0x30a40818693052e 0x11dc2e48d930ca2)) (q (w 0x17241a78443034a 0x22d42b0893a8207 0x594617434f864e 0xa41a785bd0e8a) (w 0x219c0eb857f0cbe 0x1002014c47700d6 0x1cac0d8844905ea 0x31cc56f81bf0436))))))) (q (q (q (q (q (q (w 0x135c27a878f01d6 0x596328864d0b92 0x36a43c7824918e5 0x594532867f065a) (w 0x193400588630e62 0x215c40f8029006a 0xb7c1f480c910ce 0x5b40d285c900d6)) (q (w 0x2794035400b8206 0x2072014c00b034a 0x1efc62a40c98d86 0x1dc20b2c5f1038a) (w 0x207406481651026 0x40c0d284e70052 0x12c3be400b8016 0x297c4ad82cb0053))) (q (q (w 0x2b12064c2a106b2 0x12aa081c00b0b92 0xba20b2c3591ace 0xa615082eb0052) (w 0xa8432889610b39 0x1ac2e48d1f0c62 0x34f46b38b80834b 0x17cc30681650b32)) (q (w 0x19cc3198359034a 0x40c01a84bb1a3e 0x2c2e4806b0ca2 0x51a081c37302da) (w 0x1dc3a480c504d6 0x267c0828a1d0202 0x18c46a78dcf0be6 0x2c25d8dc91a3e)))) (q (q (q (w 0x207a062c1030b92 0x373c0628103144e 0x1e3a005c00b0976 0x1eec3498a2d050a) (w 0x31609e885708ee 0x194406288c510c5 0x31425e8a23018b 0x1714614884a818b)) (q (w 0xdb417740c5818a 0x40e16f83e905d6 0x340428e846b1579 0x208452d854f0aaa) (w 0x206c23b84bd1786 0x309a0b2c81d0d22 0x12f40b28bbb0c66 0x1ac3288359103e))) (q (q (w 0x12f410c854682cb 0x6c6326866c834b 0xb220b2c0c502c9 0x1b840ad86d30426) (w 0xb7c1f482a114e6 0x10bc6aa421988ee 0x1bbc39983dd17f2 0x3ac36886cf1a56)) (q (w 0xb7c2bf878f02b6 0x1dcc431855d10ce 0x9c410c8035122a 0xdf41bf827904ea) (w 0x2c3ee81650ca2 0x1ac062881f0b8a 0x86642584bb10ae 0x9243d7892d0c3d))))) (q (q (q (q (w 0x1e3c0758a8b12aa 0x135c27a84df006a 0x157c33f85050e62 0x12ec42b884b0432) (w 0x5b416f83e90afe 0x1ac00587dd10ce 0xd210cc0c5103e 0x194410c891703b2)) (q (w 0x1ac00587dd02ca 0x5962e280c5103e 0x2b62bf85f30159 0x31843d786450c3e) (w 0x1e3c56280eb10ae 0xcb4195831b006a 0x17140b28315064e 0x31440f82df0ca2))) (q (q (w 0x762062c06b0016 0x289c0624165864e 0xfa41988b66818b 0x276440e421985be) (w 0x1944325881b13ca 0x86e2e280c500d6 0x5e42dc84e71155 0x2c3e980c504d7)) (q (w 0xd3e10d88211036 0x2b1440e815d1035 0xd3c2e280c5006a 0xd20aec21b1042) (w 0x1a4c142421b951e 0x216435a878d069f 0x2124065803505e2 0x4f400587b70fb6)))) (q (q (q (w 0x1a4c3f2866a8197 0x32e0ae80cb018a 0x59209ec1791155 0xc340a5415d86b2) (w 0x88c1588dc10ab6 0x66c24385290bfe 0x5b4295800b0ca2 0x157432580cb06e6)) (q (w 0xbc61fe80c517f6 0x1aa1b6cc610069 0xf7606580c51262 0x2fcc2ba82f10779) (w 0x545fe824d0c06 0x2c3258761001e 0x15742e080c517f6 0x2164328806b05be))) (q (q (w 0x574035401587ba 0xf743ed8015006a 0x79c00ac0cb0016 0x1ac150800b0fb6) (w 0x1aa0aec0cb064e 0xf92178c0cb06b2 0x1ac16f86510ec2 0x9b21eec0c50016)) (q (w 0x17fc143808f1512 0x318401c8bf512aa 0xf743228a411062 0x2d6c3c680eb1a56) (w 0x245c68a8a2b0ee2 0x17140ae80350c9a 0xdcc0b682df0ca2 0x1f6c00a855f018a)))))) (q (q (q (q (q (w 0x5603580cb0016 0xbc400a8d610189 0x19fc27387d8802b 0x171456280148073) (w 0x38c488813882bb 0x111c05983fb0282 0x16423780811702 0xf0c25d8203087a)) (q (w 0x5940d087650efe 0x541b9816d12b6 0xdfc0ab8c3b0b8a 0xc9c062837d04de) (w 0x32c178815d006a 0x1dba005c06b0016 0xebc3ec401591a2 0x31618c86c080d7))) (q (q (w 0x1e32065c6f10fa5 0x22a09cc81d065a 0x57605a80b1046e 0x2a320b2c43b0a31) (w 0x7146a781fd0aae 0xa1e22e83f684db 0x3282178c5251a59 0x144c47443198752)) (q (w 0xcc40fb867c8787 0x19fc09282c883ef 0x49619682a11806 0x10f21eec51d1425) (w 0x14240d2854708ca 0xf1c25e83dd114e 0x696348800b0fc2 0xd21eec51b0879)))) (q (q (q (w 0x2e843ed43418682 0x1f64349806b095e 0x194c4f287da87cb 0x1a4c4db84410fa2) (w 0xff41f287de87fb 0x1f6449180350c9a 0xd3a1f2c77f0fba 0x10f21f2c3e50f3a)) (q (w 0x24243e843fd941e 0x1a4c4d583150e06 0xd41a7877f01b6 0x1e743ec83e51346) (w 0x23042908ad487cb 0xa6c5cc44498ca6 0x1f6400687da88bb 0x257c594867a890f))) (q (q (w 0x144c28684e70822 0x14163318da08957 0x142e3f0800b0fcd 0x146e3bf80cb1229) (w 0xe2294cce90069 0x151e1f287d3064e 0x169c3ec806b1295 0x2b142e587df158a)) (q (w 0x1f822a3c547006a 0x151c3ed800b17d6 0x3ac01a45478fb2 0x156e0678cf081d7) (w 0x158625a847519cd 0xd22ccc8b30fa1 0x136c29b42b38566 0x7de31481f68b3f))))) (q (q (q (q (w 0x282a2dec9f3173d 0xd1401a45c18b86 0x61e0c38034868b 0xd216ac2d50069) (w 0xbec01a42d985b2 0x1716440803485f7 0xd216bc2d70069 0xcfc01a43398672)) (q (w 0xb6e16d8034867f 0x3c2169c2d30069 0x39c01a40f1857a 0x396072803481cf) (w 0xd2076c0ed0069 0x193c01a45c98c9a 0xb4616880348c07 0xd20c6c18d0069))) (q (q (w 0xb3c01a42af855e 0xac61588034859f 0xd219ec33d0069 0x65401a418f831e) (w 0x6660cc8034832b 0x64a0cdc2bd0335 0x23d401a4193857a 0x19364ca80348c1b)) (q (w 0xd2327c8f10069 0x184401a465197b2 0x198e4aa80348c23 0xd2335c93d0069) (w 0x29ac01a466d922e 0x1a764f580348d03 0xd2361ca330069 0x294401a46c79362)))) (q (q (q (w 0x1c3e51f80348dc3 0xd238acaa30069 0x20c401a472b9882 0x1d1658880348e73) (w 0xd23aec9bb0069 0x30cc01a43f187e2 0x1d9655080348ec3 0xd23b3cc910069)) (q (w 0x312401a46ad8d5a 0x168e2d180348edb 0xd2259c4b30069 0x325c01a477b9932) (w 0x1e0667e80348efb 0xd23c3c2bd17a9 0x293c01a47899afe 0x198633080348f43))) (q (q (w 0xd23d2c83f0069 0x220c01a47a99112 0x1f5e42980348f9f 0xd23cbc7970069) (w 0xb7401a44098812 0x1f9646f803485bb 0x328a3f4c9ed0069 0xae401a47eb857a)) (q (w 0x1fb66d880348573 0xd23f8c9a30069 0x27bc01a47f394aa 0x1fde45c80348feb) (w 0x1cda3fccac50069 0x162401a4737857a 0x5be0b780348b13 0xd2184c3090069)))))))) (q (q (q (q (q (q (w 0xc1401a410b8216 0x1fee4da8034860b 0xd215ec2bd11a5 0x256401a43018602) (w 0x200e44580348fff 0xd237ac6f50069 0x67c01a41318262 0x1efe3df8034833f)) (q (w 0xd20e6c1cd0069 0x91401a43038606 0x9361268034848b 0xd2267c4cf0069) (w 0x252c01a41b18362 0x14fe29f80349063 0x2a6a01ac5c10069 0x213a1dbc3b711da))) (q (q (w 0xa122e0c8550016 0x73415082bd0d2e 0x1a2a41cc8090f6e 0x1fc20b2c68902ca) (w 0x2d3c3b8483f8f6e 0x194034848d105a 0x16ec1f683e700ce 0x1f6c417885d0d2e)) (q (w 0x2e3410b88491072 0xd7441f80a515d6 0x20bc42e835106be 0x13c40b288491012) (w 0x20bc42e852b09be 0x1edc4d548399092 0x1a5c41c867f062a 0x2e3410b83ec9073)))) (q (q (q (w 0x37455982cc9083 0x21c6606851890a7 0x1e5c49183110869 0x1e5e3db88491072) (w 0x17ac311841b0aed 0x188e3cb88568837 0x1f6c4b586b50f19 0x62432588590ba2)) (q (w 0x110c34a87ad0d02 0x1edc3118861097a 0xcf416d444390ae 0xc6c10a433d8562) (w 0x30ec1948da0842b 0x362340c1550e0e 0x5c45a440d982da 0x1a2c271821e8f5b))) (q (q (w 0x19fa10fc67f0d12 0x87e196821f09ee 0x27d441ccca10d11 0x19fc33d850d0462) (w 0xcc444781de9103 0x2254579488382e6 0x1a4429448878cb6 0x222e1818d369113)) (q (w 0x2236316863d05b1 0x1e62447c4350f31 0x5cc61548938f4a 0x80419b81fa9143) (w 0xebc58488aa866f 0x125c20b89bc9153 0x10642f448b58922 0xc9c33f8b9f1173))))) (q (q (q (q (w 0x23365ae88689183 0xc9c469c95f1091 0x23b6273862291bf 0x6c2141c2830715) (w 0x12f45b848f1911a 0x2b04160880891eb 0x218447288590fb6 0x18f434881b091fb)) (q (w 0x4e448a41b1897a 0x21240d884cf0f1a 0x17241b984bd11ca 0x1f6a0d8c86111fa) (w 0x216c41f88e506ea 0x202434a88590016 0x14ac0d8881d0886 0x6c643088f510c2))) (q (q (w 0xdd62d187c70c21 0x6840ab85f10ee1 0x6c442b895b1902 0x21841ba886106b2) (w 0x1e9c02b830686eb 0xb5463b81fd046a 0x168c0c787c70402 0x3454273891d0f6e)) (q (w 0xdd431c86450cde 0x215c16f800b0c96 0xc1e43085d10362 0xdd62d583af1061) (w 0x6c442b884912fa 0x2164430800b10b6 0x215a183c81d060e 0x2162267c1b111be)))) (q (q (q (w 0x133c42487e906ea 0x2184005885b060e 0xc1e0d88857103a 0x215a1bac3590051) (w 0x20722f8c1b111a6 0x230c3df4611899e 0x18442e48651055e 0x218418388090caa)) (q (w 0x184643088c5060f 0xa5c29e856f11ed 0xcde40b83368adf 0x15bc3c680db092d) (w 0xebc0e686930ba2 0x215c3db8d1509ce 0x218442c83070362 0x2184308812f039b))) (q (q (w 0x62c1b2456f860e 0x4bc47b8337039a 0x1edc14b86930ba2 0x15bc32a83070016) (w 0x139c42441cd90c2 0xdb2183c1b110ae 0x133c18380eb130e 0x3754404430790c2)) (q (w 0x133c183829f055e 0x2c42d81cd0fb6 0x5c416c41cd90c2 0x9e40578770860f) (w 0x4e42f8433784de 0x1ff20e6c1cd06e6 0x73440e88610f6e 0x67c3db836486db)))))) (q (q (q (q (q (w 0xdb419f87b710c2 0x240a1b6c1cd103a 0xdb442484cf89d2 0xd3a0d8c1b110ae) (w 0x21840e6881d0f6e 0x25220d8c1b10f1a 0x41a0e6c25504b2 0x2cec3b8436d81d6)) (q (w 0x664159874f1a56 0x180c16982d702e2 0x15be0d885bb062a 0xdcc2b780eb0271) (w 0x1c3c2e6803e8273 0x4e43ed818f0ec2 0x2d1a09cc603062a 0xdcc1be8351119e))) (q (q (w 0x63c09c87bf11ae 0x1f1c07e85a30f8e 0xacc183456f8b46 0x3f402f87c503c2) (w 0x17c609c8c5a860f 0x9740a785410169 0xf6c02e81d104c2 0x6542bd41d1811a)) (q (w 0xaec210811d0116 0x22e30180af016a 0x1574045826f168d 0x55442b856703a2) (w 0x1b469580eb0f1a 0xdcc007808d179e 0x9da0e8c56f0272 0x5c40d581e506f2)))) (q (q (q (w 0xacc2dd82d9060e 0x217407e805f0f8a 0x15bc3ed8603105e 0x1efa12ec1b10272) (w 0x17c416f825d03a2 0x1dc413c8b4683a3 0x1f6c09c837303a2 0x1fda0e8c2df0ade)) (q (w 0xbcc3c681a11a5e 0xdf41c2835102a2 0x99c2ec425d84f2 0x198c09981a105e6) (w 0xb5c18387c50d5a 0x3ac07e8cbb0606 0x1dc415786030f6e 0x5bc42d85b104ba))) (q (q (w 0x15bc3ed81d11012 0x4ce0d8865f0272 0x1efc3638b2d060d 0xabc30187b700da) (w 0x216c2d8825d0ee2 0x1f6c0e8880902de 0xc1e0d881390ade 0x5761fc846702b9)) (q (w 0xd440b88c4b0af5 0xec08e837d03be 0x11c405a80b104de 0x5741ed805d0342) (w 0x2c60d8885b0b62 0xe14095807b066d 0x2c442b815509d2 0x3f406787bf011a))))) (q (q (q (w 0x21243d08603060e 0x216c2d8825d0ee2 0x1f6c0e8880902de 0x1e340d881390ade) (w 0x1b459b407b8266 0x1e5c32f8cbb0f7e 0x2c603d881d0362 0x1e5c32f80eb1975)) (q (w 0x47603d881d0362 0x117c33d8b290cfd 0x54c289850d0a76 0x21743c6813109d2) (w 0x47442b81b1105e 0x6c43cb88490abe 0x1ec40e80b10ee2 0x13415480f880f7))) (q (q (w 0x16c456c891305de 0x1bcc25386bd0356 0x5e445c40b186b2 0x47610387cb1ad2) (w 0x1dfc29b850f01ed 0x32e3ed87dd0196 0x3de2f681950aed 0x1dfc0aa87d50195)) (w 0x46c27787dd0fa6 0x144412040cb8a56 0x4c6282837e8257 0x99c0490d55)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,17614035657403322253988199937570127876),(4,123703179010133),(5,2040039),(6,66527433515093),(9,119860593524869),(10,5313099188576056696873),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(19,97926828761958442332684358),(20,3173222820734921252885),(26,1040457420621815860),(28,92365486784552),(29,1613965),(30,1040433780048076967),(31,9003056068993060470933),(44,118757793079429),(53,92365755293736),(61,125908443381812),(66,71334740861516989099909253),(68,918837137985609860),(69,4645231401332481619262876438003764),(73,837764099563708551),(75,123708951216303),(78,1335399),(80,2988665306904222900233),(81,1035947774888738918),(82,3691421741),(83,15436669071),(84,391858251249393671),(85,15034196175),(86,40878466961410819453355845013490581548),(88,164715110778324099274295821119497682911273),(93,1035920281392980052),(94,1116978477548609601),(96,1270064574820999191),(98,17614096554156082120668584883545014301),(99,3579073717151499558941),(100,3173222822384188694564),(101,7896071247041629847581),(105,105565801275548),(108,65289927223913072338960438),(112,3099179116718851145732),(114,10000425012),(115,86321663205428),(117,10537312308),(118,10000310324),(119,67708000278137502019256460),(120,702643465285042229),(123,1044961020786090036),(129,32038821863774984626946052),(133,1121531560098865204),(138,118210050556051),(139,2619671861042086060036),(140,6107603004),(142,1639361395613409321),(146,35737819324445),(147,418865005472260125),(148,418870503634346005),(149,32040113279987428543070237),(150,35737685082132),(151,136903694753961),(152,1819512527936520224),(153,15089756444153048276996),(158,3837377681477190721577),(161,1035927981531652233),(162,3837386676580475330592),(175,218259904036963),(176,6376087612),(177,1117016417008877632),(178,32040076400021075927777342),(179,544992186539229222),(182,1573027),(183,127008962437172),(186,3837170492802037260324),(192,722988418740655753939327975428),(193,10773348923201055662084),(194,81919790997589),(195,95119098552372),(196,16711606356),(198,92919806599220),(199,125905424130100),(201,105565801119797),(202,125905692565556),(203,6510329933),(204,125905155432500),(205,774711505958502453),(206,35737819324436),(207,1121502422839345204),(210,75263934062534890323877928),(212,74961592098329422049026168),(215,468430989786759215),(216,14362280022),(218,10846928735012546469897),(219,2150187976193350061137708989063174),(220,727940178934492593807220351012),(228,73753182891143743805882501),(230,61026586763311),(231,819750800968704134),(233,1035923583082487942),(234,1035927981531652230),(236,2398355985748178935849),(243,454896551270432809),(245,8560329682332012560546),(246,1031430430090666036),(251,5570469933),(257,16711901399),(258,544996034964398118),(261,630853),(262,564568365877355874538238672924),(263,1806001728584532012),(265,14647097636781151133702),(266,1842030526073380910),(267,647239),(268,262461726476630302804435681284),(269,56823350899569048402034740),(270,436895897461628957),(271,262474421710517902988297093149),(272,7010586963918794817544),(273,102266259734690),(276,463926290647785513),(279,3557138452),(281,468427692258238472),(282,105016045478050),(284,1153051809688305837),(285,999917328065347767),(289,604184865318429917035959107732),(290,8449478085501290446900),(293,869299194305134754),(294,127008962355252),(297,6174498869),(299,140750441906345),(301,13893091482),(309,454916894383054889),(310,4706091021331335800389771000062020),(313,4058752127206894788649),(315,3911169147076663033916),(321,869299194305044625),(322,140750441693341),(323,123314344715804304164274193),(327,869296994543485073),(334,1099004218327802025),(341,32989308706842),(342,12282282078),(343,12282388532),(344,12550823988),(345,12013690932),(348,9002880400566489784372),(349,887305893347131524),(350,963856087936049202),(351,1639370194458026028),(352,16711950519),(359,98417364869172),(360,134701248585780),(361,103365100077108),(362,1098981675118133300),(363,1098981675118002228),(364,1098976176620339252),(365,9002857882567748780084),(366,783716505988866100),(368,53332153114656),(369,1040450275608510599),(370,6308732987),(374,232759024621528839717965176836),(376,8265145765950108827744),(377,12752183462),(378,122060555919507),(381,95118292983860),(382,968380035039117478),(384,71939794170730649237241908),(385,116010758864948),(386,8707894651364148551732),(388,8449478085502699847732),(391,9076897086833086054555),(392,1013416031312691357),(393,1103486374928408733),(396,2150158272886700103058921531826220),(404,292758717542432797),(412,106115557187636),(413,869298643609600157),(414,9002853371271070253108),(415,106115557072948),(416,106115556941876),(418,103915459944500),(419,91813382119477),(420,9150287688078344232980),(421,65289926904133854664515625),(422,869299744127860893),(423,136902150996125),(425,122105418783585388170838045),(427,463906499438460975),(433,9003074083391569952909),(434,106115691282594),(435,8707750515283405938852),(438,118757793005620),(442,3173222822384188694549),(448,53332421566486),(451,12684271645),(455,34088551882799),(458,80273342496835),(459,136904567431383),(460,262470492369517728868474404903),(461,32039670540121858879045636),(462,891803995416363143),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,124804368744580),(470,4095645615355454742572),(473,1215534910325526422864708261256103557937348652),(474,6778486829),(475,454910295165534213),(476,11953940565911115702276),(477,1031444175261311109),(478,13691822212),(479,15302434948),(481,32040113316030520622219270),(482,53332018872397),(484,274849892430330135542183084076),(487,1126023616599310493),(488,12027736550504854511622),(490,999917878962151559),(493,126458200178887),(494,68010305569566948811145256),(495,126457663250566),(496,6715317457704769298486),(498,136902151045160),(500,1491011),(504,1031424931592904756),(507,15053020595190753755202),(509,923326993851793540),(510,633893310235221335507496927272),(511,262472608248019525745343127605),(512,932334193106534532),(513,17614238560736589151031171746915254304),(514,8302030241949530955840),(515,986377388634980484),(516,7121204409859891691572),(517,77379554463061319026835619),(519,468429892288651341),(520,6979952710),(522,53881908666387),(525,9445777926760680521892),(526,1153045214564909261),(527,9445804950009255690412),(530,8560325190828690899118),(533,1035951623715627110),(538,1013427574372507676),(540,57181114851396),(542,981897982156013608),(543,4058707082415199346758),(544,140754200477925),(545,963876435411075158),(546,127008962699471),(547,114358941220999),(548,1153058408905769175),(549,1153045214162247885),(551,8302016735549635264633),(552,113260906021007),(553,8781663611061588770958),(558,7674768878700193783944),(566,74357239932043543249559685),(569,98531291680774055686422596),(575,104465886683271),(576,14757823148216879308818),(579,963862687355043880),(581,1010191112280821755587106193452),(589,6308749359),(592,28412966872730374338822148),(593,9076843046387410395302),(595,4095636594410358423596),(596,77379554490088415020286108),(597,262474724089596314775429103682),(598,122060287959238),(599,53332153114692),(601,135802303709236),(610,6174548013),(611,4095636590562067726380),(612,262471096758649564338632073236),(613,6510313551),(615,53332018634781),(616,468400752277372935),(618,118210453495860),(622,53332421115933),(624,1099008066954502340),(630,53331481591837),(636,2150173130585465956269840052797468),(640,15034196124),(641,232759024658543935502294417429),(643,123709488218274),(645,92367030632488),(652,262472306053458114634320543810),(653,864783497901547560),(660,140754200223796),(670,9445602257236074447005),(671,14496800820),(674,3911133132573228040220),(675,136900472741928),(676,118209782268051),(677,9445746396616225120464),(680,1153045214564819101),(681,127006546559159),(685,81920126541909),(688,74357129229051199331409940),(689,999904682607779982),(691,123708950937735),(692,32038895686787773938122796),(696,127555161366691),(699,1062977070777794724),(702,2150098843603716500108249126813702),(704,472934592031678546),(706,727940178971566247381821734952),(707,6510272559),(708,10940031028),(709,32039855016569794759639046),(710,57180980633668),(714,6510207023),(715,468430992672677956),(716,819747497466929192),(719,53332622925856),(721,125905423982644),(734,35737685041184),(736,8053899348),(738,135252682399796),(740,16712114228),(743,74356870735914802328141919),(745,105014568083509),(749,8214633407304260020702206515888132),(750,106114683994175),(751,105563585937469),(752,140750441865392),(756,1639370194458083372),(764,106114684010588),(765,1648378493358686254),(768,46734747541509),(769,16443547700),(771,9187491979584291397839),(774,8560158540048412770356),(775,495453140528414767),(779,98417364082708),(780,136354475442263),(783,7382507575),(784,8191178623127905386653),(785,963876431250325590),(791,609138438975003871658447847592),(799,10469777501),(806,1098981675453677620),(807,1121499673590530100),(808,1108019661033865268),(814,3837386685926324232233),(816,544991086759288884),(817,851275997957562420),(818,936843840786145422),(819,824225259175288919),(821,1121496923536261172),(822,1121531562716495924),(824,100616858026146),(825,140754200363224),(826,74357940935341591244529847),(827,454910295971110953),(832,17614238560734473457059873700251508765),(833,3837377677627557847081),(839,252569994480491213132006965298),(845,1751936540138848260),(846,140750441783348),(847,1769950938648330244),(848,1787965337157812228),(849,414377898519330836),(850,1751958533056086060),(851,1823994134176776196),(852,3318039),(853,1842008532686258180),(855,11342684293),(856,25389656068923176257732614),(857,3252501),(858,454910295165706269),(859,3318037),(860,2214830101),(863,32040297805993102333558828),(864,262470492037476332793191841836),(865,103363288014900),(866,8523427186980304887873),(867,1098976177224319028),(868,123155772080188),(869,3318043),(870,3350811),(875,3318049),(876,3350817),(878,9445746394416664862917),(879,123155772080193),(880,135252212572212),(882,3350821),(884,14905446628856040955950),(886,468430990793498671),(887,1769972931565568044),(888,756690503667785768),(889,1783483730447679532),(890,544991085953712157),(891,1819512527466643500),(892,1842030525603495980),(894,3285297),(896,3350833),(897,1153058408905580727),(898,14499618272979467206722),(899,14942340130748496445506),(900,463918595878346759),(901,35738289135648),(902,3187007),(903,124807187562548),(904,9150598491985956544632),(905,122057536102542),(906,118208037281844),(907,3252549),(908,3318085),(910,3252551),(911,9445602262733498425506),(912,3318087),(913,14647120165776485146642),(914,32040039493021579400593414),(915,14610298737421724516418),(916,15053034108739421585474),(917,1031417233333706804),(918,262472305868950137102397882384),(920,6778691661),(921,3187055),(922,3837386676579804192790),(923,66498004403234366580424757),(924,73752887513523093794529332),(925,1008892638194090080),(926,80273342496875),(927,756685010740740136),(928,1026900988382969956),(929,80273342496852),(930,118210252169268),(932,864771401797632064),(935,963850593599782998),(937,819735405523927094),(940,1035908187637710950),(941,1008886589873487968),(942,1153027613116497936),(945,657604719426961424),(946,118207835955252),(947,81922609545268),(950,1031424930988851252),(955,262472305868963647900608856092),(957,14496718900),(958,118756987674676),(960,544991086423744564),(963,85771907293237),(964,135802303840308),(971,1013427576855535702),(973,1121522765549723795),(975,69823399128548118870745222),(976,125906363392052),(977,495452590638030889),(978,8412706195643724701748),(980,1031430429486587956),(981,9039940542793661210792),(982,743151120033816644),(983,47834057941047),(984,999917328870719671),(986,57181383336013),(988,57181383270408),(990,5704917069),(991,963852242866847796),(992,454893802491289620),(995,963863238788849750),(996,12885778485),(997,3959857188),(999,103364630306868),(1003,1031427681043161140),(1010,1112516666678607924),(1013,604186074354943536044338118709),(1014,9002812794887784079412),(1015,3984965149812410720297),(1016,123708011462708),(1017,127006345191476),(1018,136904298651700),(1019,10537205812),(1020,136904768675892),(1021,70126147164345635039248436),(1022,136902151209122),(1023,118209782267956),(1025,9076694401207132921908),(1026,3837377668281373466660),(1033,53332488495121),(1036,3837377668281373466665),(1043,6778527789),(1046,2150098844208105591415719610859524),(1048,3837377684225969913908),(1050,1117012568181407864),(1052,272378848497768703975462723628),(1053,262463237633904823839481896966),(1054,8560329705974398378119),(1056,6979969032),(1057,797194311400980488),(1059,1116972980930379896),(1065,46733271146501),(1071,1941693),(1076,262472608247911428357827690528),(1080,2150173131189781296628164591108116),(1083,7248289851),(1086,105015642783906),(1087,56631157776466),(1088,17614360272528394442160963008290308151),(1089,468403501324902438),(1090,51682885672982),(1091,1013428126410530982),(1092,136904298913844),(1093,8191327264456335065140),(1094,135800693096500),(1095,1117016417008582684),(1096,4362567727),(1097,614087176374703329740239306780),(1098,135255031472307),(1099,51682885394454),(1100,34088551882774),(1101,864796143829500051),(1102,50583374045204),(1103,1013422079700615325),(1104,4021858611570007154696),(1105,1117016417612955768),(1106,495453140528439366),(1107,51682885673030),(1108,468429892288487460),(1109,468429892758446116),(1110,118210453495986),(1111,126455112474729),(1112,1116985626119446648),(1113,6308765751),(1114,18112881605794428115308804302784790548),(1115,945856537599049875),(1117,869296994543542434),(1118,30240126828564),(1119,1121530463204868279),(1120,1639365244306759724),(1122,136905708314817),(1123,3837242560841032974372),(1124,4362584109),(1125,135252212596799),(1126,8214638362086510350340341054668832),(1128,436884901674164241),(1130,7305734904839054360711),(1132,105007722922016),(1133,81919253839900),(1134,1121502422369583261),(1135,963823652343128117),(1136,1842001935952134150),(1137,860288146155643045),(1138,16711950505),(1139,1044941227764777096),(1140,3911124121526621863942),(1141,14161469606),(1142,7896075724802465906773),(1143,123709555400839),(1144,9445854480804768546868),(1145,1153027619291414685),(1146,16711983329),(1148,118209782366374),(1149,14429741110),(1151,201217473757262),(1152,292763116192899092),(1153,6174449693),(1154,6509994013),(1155,454896551270359060),(1156,32989040254996),(1157,6510051357),(1159,8302025743849005637831),(1160,1810492),(1161,35737819299878),(1162,5704744989),(1164,106115489980583),(1166,6174548021),(1167,122055791108238),(1168,1035927981732978822),(1169,5704687645),(1170,74357940935341591244529842),(1171,414377898989232148),(1172,53332153090118),(1173,16711950472),(1174,274854729019115366590001463342),(1175,4949482416688577983912224267509798),(1176,53332152950839),(1178,1918587496001439842308),(1180,792729753027379335),(1181,32989040255012),(1183,55531511914578),(1185,53332153114694),(1186,9076834030941080535177),(1187,3136266277794537988117),(1188,34088551882790),(1190,999904682607755406),(1191,81919790981188),(1192,1941596),(1193,436900847075991613),(1195,3837377660034230853670),(1197,35737819324454),(1198,436895898602479645),(1199,6510256188),(1202,968374535735902355),(1203,6913007695),(1204,13691822229),(1206,1026926273861558336),(1207,117661570228367),(1208,35737685065760),(1209,135254628827351),(1210,140750441808037),(1211,454892702174330888),(1212,468427692124217361),(1213,544994935452770372),(1214,53332018733109),(1215,9187541525778134745284),(1216,55531511914516),(1217,1826926),(1218,544991085953859592),(1219,1548380),(1222,1026920776303419446),(1224,6107603012),(1227,6510190624),(1228,9150287688079015387221),(1229,269902968825057839341090422788),(1230,262472305979648617592566333456),(1232,122602459422802),(1234,56630687973455),(1236,47834460495901),(1237,140750441906338),(1238,436895897662758932),(1239,1026920778719633462),(1241,990895282651799685),(1243,136904567169207),(1244,122602056810528),(1246,2150148369366570327995353840148524),(1247,30240126844950),(1249,6778740821),(1250,9187509997277844873269),(1252,9076653868803640696852),(1255,963862685744357416),(1256,945853788819980435),(1257,114360954527880),(1258,6912958551),(1259,46734747344916),(1261,990912327162503316),(1264,140750441922733),(1265,46732801359901),(1266,53332153114679),(1267,468429892288282644),(1268,454916894382956561),(1273,59927746158624),(1274,33551491928950896100589612),(1277,8781695141208258961583),(1278,125352446599252),(1279,14496882823),(1280,8264843954398209654804),(1281,1153027619291496610),(1283,1121524412534521910),(1284,106115355779234),(1286,1153045214162247888),(1287,1153045214162247887),(1288,1153045214162165917),(1290,9445746396066469306525),(1291,463904850171043881),(1292,85768417214517),(1294,1769605),(1295,136904567349431),(1298,2150170653798176453410861072367660),(1300,53331481591825),(1303,463922444504588329),(1304,135252212596830),(1306,990895284665163924),(1307,14647106643980540108804),(1308,56630687973398),(1310,9076843046387410083975),(1313,1040457422433992870),(1315,127005875388551),(1316,136901949841586),(1317,8191178622027722629265),(1318,57181383442477),(1321,32947139744644019507281964),(1323,12282282047),(1325,121502813560914),(1326,122058542801063),(1327,35737819324438),(1328,14899667119),(1329,1013406682913538184),(1330,423388948346871863),(1331,468430992874070054),(1332,382838957366747165),(1334,792725353370058887),(1335,869298093988085922),(1336,8560329707622524969126),(1337,46734747541533),(1338,1108012517295775942),(1339,12953510054),(1340,819740898450972726),(1341,1035913683047817277),(1342,56631627538470),(1345,1747456585514917932),(1347,468396903785209861),(1352,1108003719927611487),(1353,382843355748802580),(1354,17614380569785721819540063253036343300),(1355,106114683756605),(1356,6510305342),(1357,454892702778163205),(1358,55531511930965),(1359,968371786755506323),(1362,47832917008403),(1364,463926292661051433),(1366,53332421550148),(1367,1026918033095172228),(1368,53332421550112),(1370,35737819283485),(1371,122058542555271),(1372,2150098845719447346883892655210500),(1373,1117015317564457080),(1375,391843407506776071),(1377,468427693399597064),(1379,118761685901510),(1380,6174498845),(1381,401455),(1382,30240126771220),(1383,102266460979345),(1384,32038895664264827462058000),(1388,3837386676580274069545),(1389,122602056753184),(1390,876636),(1391,11342610567),(1392,6174416941),(1393,463926292795285545),(1394,6174548027),(1395,468400752277233669),(1396,490947890223923237),(1397,262471398990104467996261335084),(1398,66527366406229),(1399,3837377684772437008389),(1401,968378385771675814),(1402,876638),(1403,6308765755),(1404,108862792409223),(1406,1035933475532513344),(1407,53332622827552),(1408,6510207008),(1409,4362559520),(1411,108312969494662),(1413,468427692124020744),(1414,74356280534697629862477956),(1415,126457663250599),(1417,51683154108442),(1418,1826878),(1419,118761685827679),(1420,6510207038),(1423,614084758006532751171148480632),(1424,127008023109777),(1425,463906499438485545),(1427,269902968788186869195566759980),(1431,122105418783589237602459680),(1432,35737349513248),(1433,1044962122311065775),(1439,116004651442244),(1441,752191854459822088),(1442,2150168177918171692144604718940204),(1444,468430992873914404),(1445,3837386668332527419400),(1446,122602459422805),(1448,122060287959111),(1449,60480052568151),(1450,108308875231240),(1451,31133308248328310979305516),(1453,6510092317),(1454,14942340134597927993410),(1455,14610298741271156064322),(1456,269902968788186868095384010796),(1457,53332018831392),(1458,53332622876704),(1460,1099008066954502308),(1461,1108007568553951303),(1462,81920395018325),(1464,136904567431384),(1466,1108009218089877719),(1468,35738288914461),(1469,986391683024453772),(1471,292763115857453076),(1472,8523395679932774629508),(1473,1040437628137422984),(1474,114360954527884),(1475,792713258406576263),(1476,15089670863666976956420),(1477,35737148137504),(1478,663631),(1479,140752589619407),(1480,50583239565331),(1482,515041091276020755919761637440),(1483,15503646892),(1485,118761685704839),(1486,1153058408905801936),(1487,7248289845),(1488,140754200461527),(1489,468430992672546863),(1491,436900846606229533),(1492,14610298739071461736514),(1493,999912377309855878),(1494,1121496924207546530),(1496,29140413947945),(1497,67),(1499,459403450238091317),(1501,135255031472338),(1502,1044961021390258340),(1503,9150242665829321703544),(1506,4464575966839121977352),(1507,54432000286740),(1509,9076834030941080019078),(1510,1099005318040944749),(1511,14496702599),(1512,4990062093292194452270971035762856),(1515,1918587497101152796676),(1517,7382507579),(1518,1035913684323213340),(1521,756691059061342248),(1522,4464566955791106752548),(1523,136901480038575),(1524,127008694263970),(1525,56631359103061),(1526,83722024154955344087973954),(1527,56631157776469),(1528,10537279621),(1535,468429893161099300),(1536,56631627522084),(1539,9187527981989809660036),(1540,5704925261),(1543,3837215523849904463880),(1544,8707908163812231250052),(1545,122060489080989),(1546,463901001544704022),(1547,5704785949),(1548,6510256195),(1549,9076838537839242788999),(1550,262472608284849956900372332588),(1552,972895729294057607),(1553,14496727049),(1556,136904768757953),(1558,923334691171475592),(1559,53881573138485),(1560,846763051541749900),(1562,30240126918697),(1563,125355600846953),(1564,292766964349378577),(1565,436884902144081949),(1566,382841706011574301),(1567,1013430876934627518),(1569,14027366532),(1571,1114133),(1573,15235268791),(1574,75323526398020),(1577,16711950484),(1578,11342610577),(1580,15033098307),(1581,35738154885152),(1585,35737819299862),(1586,1121531562515169473),(1588,126459139006569),(1592,1035927977974374454),(1596,1013428677844263047),(1599,135252212498579),(1600,35738289086496),(1605,105007723020336),(1606,35737282355232),(1607,122059683774609),(1609,86321663098964),(1610,8301958157414907936913),(1614,71939646596776409689276550),(1615,53332488200209),(1616,262470492037476332793527459884),(1621,15089819494550180372486),(1622,14905446628856040898589),(1623,10256777048639016419346),(1624,2150170650171030010138756093460486),(1625,212945636320753039272520499204),(1627,6174449709),(1628,6509797393),(1629,136354475982996),(1630,123709958054086),(1632,32989308690452),(1633,71939646596769812619509897),(1635,53881908928562),(1636,869287647956467848),(1638,12282355878),(1639,51682885427219),(1640,105007723020320),(1642,1049457471775875220),(1643,1040437629076996258),(1645,454896551404675113),(1646,382836208453361669),(1651,53332018872340),(1655,7382769751),(1656,53332153114644),(1658,10537205893),(1659,454892702778236933),(1660,15101255828),(1664,1153045214430691535),(1665,53332622876752),(1667,454892702644117512),(1668,999917878961823879),(1669,1153045214564909201),(1670,999917878961578119),(1671,262472003526792244406432153644),(1672,544991085618315332),(1674,136903760986196),(1675,1116979029250982008),(1677,1008885487810977801),(1680,1071984268623061157),(1681,14905446627756126617644),(1684,123314344747336098625716290),(1685,9933299847),(1686,1008926177124515936),(1688,761194108864921616),(1689,1026926276277772352),(1690,56628540252207),(1691,999917878962176183),(1693,454892702778335252),(1695,1153045214430683344),(1697,1026906485068472348),(1698,14161526967),(1699,8191178624776501600398),(1700,5839142991),(1701,74357719601440902302318798),(1702,35738154827823),(1703,8560329705974398263431),(1704,3099179117818564100100),(1705,32038674262801896899411984),(1706,1648378493358686257),(1707,702640713217089569),(1708,819747495520755752),(1709,2150098843603716459575852614696964),(1710,6308716599),(1712,6510272574),(1713,537322803057337987338282827912),(1714,7181353014),(1716,7248240693),(1717,14905446626656480772140),(1719,9076870068535266394247),(1720,544994385696464934),(1721,5839167565),(1722,55531042127892),(1723,136902151168178),(1724,1787985133870661682),(1725,50583239294981),(1726,3837138962656239099909),(1728,262471398731841019023376564228),(1733,59380540940373),(1735,15101255878),(1737,127556302217379),(1738,14647012043646870560774),(1739,4021845116713506611219),(1740,1035947775090065607),(1744,1819512527936544812),(1745,105007722962992),(1747,1153045214430683341),(1749,4464575966839121977361),(1750,121501739794500),(1751,7896071221203576725568),(1753,35737819324452),(1754,135252682432695),(1755,945858736420978835),(1759,743151119899574357),(1760,9076897086833354563739),(1762,1957982),(1765,97311141584949),(1766,3837386676580475396137),(1769,1099005318041018564),(1771,262470492037476332793661726766),(1773,25994340339658275512434692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676426 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x167a09cc2b10495 0x126c54c415d8a1a 0x1d2c59386a516ba 0x19e42f484cb0e8e) (w 0x9062a387dc83a3 0x1662125c6550cd9 0x151c3ee84bd117e 0x2c3a12ec64b0b96)) (q (w 0x35646c78887187e 0x1f6c25c868b06a2 0xaa63f387d90012 0x1f744af84e712a5) (w 0x15fc12e87d90552 0xaa61cb824084bb 0x153c507846b07b9 0xc1e34b84b91a7e))) (q (q (w 0x1f9c2bf88af090e 0x97612e87d307ca 0x65c17f823103a1 0x1a2c4af84e70cf6) (w 0x97419bc7dd05ff 0x157c3ec87d50fc6 0xde6575867e84bb 0x1f6400485210fb5)) (q (w 0x53c236809887bb 0x3564599883d1702 0x1e7434583dd06a2 0x111432b85bf0aba) (w 0x1f6c18387d30972 0x2c3f387d90012 0x1f8c19b825d0fc2 0x2663ec855f0faa)))) (q (q (q (w 0x25f4257850319cd 0x11dc00487dd0196 0x1f6400587e70fb6 0x10cc24540cb8fa6) (w 0x17cc6ac868884bb 0x1f62183c7d90d8a 0xc0219bc7d30d8a 0xcdc4be867b0bc6)) (q (w 0x1f6427387d3060e 0xdae1b58a5c866f 0x1f644af83150aa5 0x16741b5862e87bb) (w 0x1dfa1b5c3dd0aba 0x33c091843d13b6 0x2d8c1d48497088a 0x17cc3448ca1081a))) (q (q (w 0x8c41ee87d106d6 0x144c33d895f062a 0x1f8c27383370a1a 0x195c04c85090faa) (w 0x19d411143378fb2 0xdae32b855d13f6 0x5321eec641079d 0x98c1ee864909a6)) (q (w 0x1dfc1b581cf04c2 0x10f433d848309ea 0x1e742f185ed0bd6 0x1f743ec80990a12) (w 0x166c1e98d6f066e 0x53632b855d0b3a 0x2f440b78d210fd5 0x15cc2ba80411886))))) (q (q (q (q (w 0x10632b855d029a 0x26428484b91a6d 0x10431983370fba 0x73c1308a5c8083) (w 0x14246b7859d0082 0x10632b855d0132 0x12e42a6860b0a9d 0xcdc3ee80990a12)) (q (w 0x2dd2020c5bf0082 0x8ea0a6c653096e 0xd7c37687d10782 0x17dc284868906a2) (w 0x8ee02087e10132 0x9861d4845b07cd 0x153a19bc0290fa1 0xdae04c85090972))) (q (q (w 0x8c3538d6b1269 0x2d8c1f7847b0246 0x2c9c1d4845b1812 0x19ec1e5823111d2) (w 0x144c273895f0956 0x3652091c5af0a1a 0x104423d83ef0796 0x17a424b848f0f7a)) (q (w 0xf762d7867b057e 0x187c2c981b507d9 0x2bac4fa84370866 0x1b9c1ee84f10986) (w 0x85437786f30e9a 0x6d62d7831b0656 0x164c15781a115e5 0x23241a886851ab2)))) (q (q (q (w 0x10ec5ed43dd845e 0xf72210cb2714a6 0x146421b858d091a 0x58433f84f10842) (w 0x1a5c3e981b50cfa 0x8ec09187dd06d6 0x1f8c15487e70b5e 0x2642af87d90faa)) (q (w 0x10602087e10932 0x11ec1e580231269 0x98406383ef092e 0xfcc1d483c508b6) (w 0x14443ee40c789ce 0x1043ed80990012 0x6943ec40998fb2 0x2643f385470fba))) (q (q (w 0xf9428d80410fb6 0x1063ec80990fce 0x294c3f088af1745 0x178c2af87e309c2) (w 0x11e41d383a916c2 0xc844eb84970c4a 0x1f8c33d867f066a 0x10426b855f0faa)) (q (w 0x1f9c3bf89230c06 0x40204cc7d911ea 0x26425c8161819e 0x23d43f380090fb6) (w 0x9240da40998fb2 0xf4c226894d0fc2 0x222c3e888b31b1e 0x1f543f1867f064e)))))) (q (q (q (q (q (w 0x10426b855f0fb2 0x6d625c851f06e6 0x2f8c0da83970fcd 0x10f428f84b907aa) (w 0x26402084fd09f6 0x240d287e6836b 0x6d43ed41a58fb2 0x23a20dac099034a)) (q (w 0x17dc344423b8086 0x196c24284b48553 0x252402588988643 0xf545f1810086d7) (w 0x243ed851f0972 0x6d43e983e50fce 0x26427e84fb087a 0xcda04cc0410fb2))) (q (q (w 0x125c609835106d2 0x144420683a909fe 0xc7c17f81d10a12 0x1f8c33f867b0462) (w 0x1f6426b855f0faa 0x2643ee80410a02 0x6d44be87d2836b 0x6d604c87dd0fb2)) (q (w 0x1f7219bc3a71799 0x1cfa01cc0990072 0x352c6b784cd0eca 0x15e418384ff0332) (w 0x2ac3ee85bf1ba6 0x6d430180990082 0x108c07743078aba 0x32a077c5010076)))) (q (q (q (w 0x3bc1838657139e 0xdcc0758039062a 0x10428087dd036a 0x31c0e840398132) (w 0x19fc33d84cb098a 0x1f8445780c795ca 0x157c3ea87e30072 0x1f640da804109ae)) (q (w 0x2643ee85470fce 0x6545048a6e8073 0xd043d482d30562 0x6d407580390fa6) (w 0x26402085010f3a 0x10610988e88073 0x32b204ccda11875 0xb6a065c3831596))) (q (q (w 0x3741db41b5929e 0xac1628b8883a3 0x22ac556849707ee 0x132c61b85e50bce) (w 0x139c3f3867b0cfe 0x1ac3ea87e30a8e 0xc1e3ec80390fbe 0xe43ef87310fb1)) (q (w 0x30dc2d5850a876f 0xff21eac0390fbe 0x1a441eec5210aa2 0xc1c3ee84b7029a) (w 0xff61938a9287e7 0xb0c57484890cfd 0xff61fe82c50847 0x944c283c11b1d))))) (q (q (q (q (w 0x26441fb86e50302 0x25ec5a4859707fa 0x1f8c2ac83f30fce 0x1f7c03587d90faa) (w 0xf5418387dd0072 0xf444c243f3876e 0x1c6c0c08001004a 0x11e41fb87050dca)) (q (w 0x26121fec62517fe 0xdb2218c3ef0862 0xff4218805f0972 0x12643ec87d50fc6) (w 0x1f7401c87df00d6 0x2c3f383b7060e 0xdb61ea83f30fc2 0x1b8c35b8d9701bd))) (q (q (w 0x1ac08d856b0302 0xe43ef8d750056 0xb4a0c0c7d907aa 0x6042b2867d062a) (w 0xdb46ba80cf02e2 0x6063ec80390fbe 0x1c741e8800501bd 0x282002cba90d66)) (q (w 0x41e840a1813e 0x118c0508985000a 0x1c1438e872f08e6 0x3442000c9911752) (w 0x4002c217171a 0x35d424781811152 0x1f643ea87e306da 0x1f7c03584990236)))) (q (q (q (w 0x1f9c1db83070072 0xf541f987e10016 0x20142118a928003 0x1ac3ec83270cfa) (w 0x41ea80390fbe 0x1a5c50a83dc8003 0x1f4c25c83070fba 0x618387dd0002)) (q (w 0x28600081a50fb5 0x151c3f38c37090d 0xe400080a10fba 0x1f6437889148003) (w 0x121a050c0010efe 0x1f4c1f287e707aa 0x30f2050c4990142 0x1f6444484950c52))) (q (q (w 0xf943e980010efe 0x1f6c01c87df00d6 0x1dfc3ec84f50142 0x36c294406b8002) (w 0x1dfc3ec869100d6 0x90405087db0002 0x13d4491878080d7 0x1f6401c87df0143)) (q (w 0x1ac3f380010efe 0xe62dd84d08003 0x1ae41a800b0145 0xb4a051c1990779) (w 0xa7c16a4181831a 0x16e46a78000834b 0xd7c1c742418b4e 0xfb40ee827a860f))))))) (q (q (q (q (q (q (w 0x1ca439681670e02 0x8ac5ab85170842 0x9a0eec3c70b5e 0x9e393872d0e2e) (w 0x2e342fa8517087d 0x9ee45488188457 0x4ca1b6c7d70001 0x4ce1f783e70046)) (q (w 0xf9c01180491269 0xd645db402387de 0xd7c0528d228093 0xede2738806871f) (w 0xef62bf84e70b81 0x15fc00589990b81 0x3be077813e87a3 0x202c40380091011))) (q (q (w 0x4c1dd8bbc87ab 0x3604384815e8777 0x19fc08c87270aca 0x35cc617893b173e) (w 0x35406e8477064e 0xf7619389090f5e 0x51e12d8451028d 0x2cc212dc65f0361)) (q (w 0xfdc09882151596 0x55c514815d0e0e 0x216433081b08263 0x6c4311884900f6) (w 0xfce349852887cb 0x4021fec2010001 0x135c106442381da 0x66443187810dea)))) (q (q (q (w 0x3b41b982d30302 0x83648a878e8303 0x604219c3150682 0x212c21184bb10d6) (w 0xf940768cf907ca 0x135c4c382568303 0x1424685854f00f2 0x7a12bc6970d16)) (q (w 0x10de18a8341122a 0xe341a882570209 0x1dec3a18697086e 0x1cac43142578972) (w 0x10de2dd85b50002 0x1e3c50484f50bf1 0x10f63dd8715022a 0x218c301855d061d))) (q (q (w 0x195c25a83c1130a 0xb5c1c3878e861f 0xb4a21fc6030f52 0x1e3c0b8845f8682) (w 0x218c1d786f51692 0x14241878865087e 0x1d9424282b3087a 0x39421b80fd00be)) (q (w 0x60412b875b1096 0x12ec3bd430f87ca 0x95c3ad830f10d6 0x2b620c0c3e50302) (w 0xd443142578b5e 0x16ec2da88650002 0x1bd4431430f8b5e 0x18c432282d6886f))))) (q (q (q (q (w 0xe2c0b88842887b 0x42dd843305a6 0x21ac07e805f00e2 0x191c0b882d4887f) (w 0x417181e50c66 0xb8e02f807101f6 0xf6432b86150b41 0x180c21b44638e1e)) (q (w 0x78c1478d1a886f 0x118c16a81a10562 0x118e000826f002e 0x2abc0ef81a11485) (w 0x3c000846302e2 0x9b2231c26f07b2 0xac41d782d503e6 0x118c01a88bb10c6))) (q (q (w 0xe2c13782e3086e 0x21ac00b830f071a 0xfcc21f80eb0f1e 0xd642584331096) (w 0x9fc3b98dab0001 0xb520f9c26f0506 0xa3c3c782b1086e 0x1a40b8877305ba)) (q (w 0x9bc0d58bc503be 0xa5c000426d8b5e 0xe2c0f9826d0507 0x202c01a88650866) (w 0xfcc43580170e8a 0xebc3d640359096 0x7b4158886305aa 0x16c58a84b483db)))) (q (q (q (w 0xae43c48cc90c8e 0x10dc0f68223030e 0x1c407e80eb0f1e 0xfcc4358351002e) (w 0x5c4463849283db 0x10dc16b82d5019e 0xb746df886283e7 0x18a40f9878f0f52)) (q (w 0x95c174829f0c4e 0x5c0f680010356 0x7b61f9886b06a2 0x169413786090a79) (w 0x17c0298a3d03ca 0xb7407e843d02e2 0xf6432b801701d6 0x9bc304839283e7))) (q (q (w 0x14c51e81e50b4a 0x195c07e843d00be 0x11d44eb426d87b2 0x654111830d0c92) (w 0xb3c4f388630aba 0x5c413680cf05a2 0x7cc3c78657002e 0x180c2df803e84db)) (q (w 0x76c21842b98e1e 0x5ec27982e90736 0x35d44f3821b0c52 0x33c15c8863075e) (w 0x7cc3c7826d05a6 0x21941a888670086 0xfcc435830f03da 0x2e0a0edc84b006a)))))) (q (q (q (q (q (w 0x76c0008071038a 0xc3c01a81ed10ca 0x76e42583f310d6 0x190c21e80fb0961) (w 0x195c1ec85a500ba 0x1c45a5800083db 0x63c00041f380be 0x279c12b886304db)) (q (w 0x3f402e80cf0782 0xba202ec17103e6 0x1e3c0d58437034a 0xb4c49c80eb0002) (w 0x97c0f6886500ba 0x76c48c826904ce 0x21ac187803506a2 0x193202ec84b07e6))) (q (q (w 0x5c44f341a5886e 0x33c075878f034a 0xc24029886301fa 0xc3c02e880b0ffe) (w 0x212c1f9886b002e 0x10cc1f28181006a 0x12e447740359096 0xd61f28181006a)) (q (w 0x404075863f0bf1 0x2d44255405d84de 0x2ecc3a1873d0cc2 0x142468684230a12) (w 0x19fa02ec77b00ba 0xc541a081818c7e 0x17ea0edc6c3034b 0x9f40d586fb0e66)))) (q (q (q (w 0xd440b8868903c2 0x132c18a838b05a6 0x9bc1b98ae10cfe 0xd043e741ed9596) (w 0x7b4273863f0e86 0x3ec02f80790136 0x7b6000805d03b6 0x12d4319864705ad)) (q (w 0x17e418a85090966 0x9141c541f38cfe 0x135c31f83410f4a 0x7b400b805503e6) (w 0x176137805d01f6 0xf920f6c09d0f85 0xb4a02ec03500ba 0x7ce0b880e5034a))) (q (q (w 0xb4a122c0eb08bd 0xcd4253425f930e 0x357433f8b8d0a8a 0x12b428485350d0e) (w 0x18fc56e825f01f6 0x9141b9807900aa 0x25445b4425f83b6 0x18fc33087410c06)) (q (w 0x1b40f987590e86 0x68c12281db04be 0x7940f18bc502e2 0x17c01a83e500ba) (w 0xacc16c405d8002 0x16ec02e41db81ca 0x180c16b405d8002 0x198433f880d062a))))) (q (q (q (q (w 0xedc40380e50566 0x32e43c141e58ea6 0xcc03982450ed2 0x20320f2c4d503ca) (w 0x191c54841f38f02 0x3ac3d485350966 0x9162308cb90f06 0x91465c83410f05)) (q (w 0xedc403876903e6 0x1b402980550ffe 0xd41f2805d03ca 0x1dbc14d85f880ab) (w 0x236c284853702a6 0x17601a80eb0c7e 0x11e44c08457164d 0x175420982310922))) (q (q (w 0x142429a8bb30cf6 0x18fc02e80cf0cfe 0x158202ec03501d6 0x5c067865b1006) (w 0x1a6c541867a82a7 0x12444c083b108f6 0x1e0c33f8335092e 0xf945d9804302a6)) (q (w 0xd4075863f019e 0x3b426a875282a7 0x54e1f2815301ca 0x17545d984cb1379) (w 0x19fc1188497082e 0x54c01a867b0922 0xd4075863f019e 0x1794440884e82a7)))) (q (q (q (w 0x1c3c3c4884d015a 0x1a24309823d01ee 0x29bc1a880b5015e 0x8c43ae838b011a) (w 0xaec33f84cb062a 0x3b45d9829b0bf2 0xb7c3b387b310a2 0x236c5648cb90ede)) (q (w 0x18fc33d80eb0c7e 0x135440340ad81d6 0xf9402e8153015a 0x15407e8055006a) (w 0x2b2419a89f480ab 0x21b423c83a90b1e 0x124424b8bc70f22 0x30742fc405d8f02))) (q (q (w 0xcd410285e50bee 0x2134427867b1592 0x2b745d9805d0f16 0xc5416980cf0c7e) (w 0x171c2e681a10cfe 0x18fc14b88e703f2 0x29ba02ec03500aa 0x18fc056c67f062a)) (q (w 0x5a40a9c187015f 0xd402a829700ba 0xf419c8a6e80bb 0x8040ff818f18d2) (w 0x1742d385710c1a 0x1d0a01ec055052e 0x1fdc01e405d8f02 0xa5c0a982d2807b)))))))) (q (q (q (q (q (q (q (w 0x10220a9c0e50036 0x2ba0f2c58901d6 0x79414b8153067e 0x7c65c8762815f) (w 0x54c00d80ae82a7 0x1d4038803503ca 0xf602a803d00ee 0x1563878363048d)) (q (w 0xb4a057c6530215 0x1f34537818716da 0x13a44c3885509d2 0x22c4100410b90aa) (w 0x54e2d1818f0b9a 0x1e640a9810b10e5 0xf9414b80af03ca 0x26aa057c035007a))) (q (q (w 0x17b402a410b8f9a 0x42c1c48365032a 0x1de202ac6030f9a 0x1e641c5829b193e) (w 0x15442a84e701d6 0x42c09c82d68217 0x180c3e6803500aa 0x1e6202ac03d10e6)) (q (w 0x15418a83411216 0x224a02ac03d006a 0x86a085c4d709d2 0x42c00085b9130e) (w 0x215401a83af0abe 0xfcc01e80af00aa 0x11a441a403587ca 0x1d0c2db800c807b)))) (q (q (q (w 0x186401a40af8e82 0x4e625f81068217 0xb4c0b487fd0215 0x42e16981690fe2) (w 0x41c4788033180d 0xcfc61484bd0d2a 0x1f343f841078216 0x1ecc3f841538012)) (q (w 0xd40838153031f 0xcfc3e6871e820f 0x54e01a80090672 0x30a425e8cd511e1) (w 0x54c3d9871e83cb 0x7940858339067e 0x602083c1070d2e 0x6940854153862a))) (q (q (w 0xd0418a81070d92 0x62442a41078216 0x69604e87f08217 0x236c5d983730255) (w 0x694083884b10a2 0x1a741b2412b806a 0x276349809d033e 0xd4095855b020d)) (q (w 0x67c576886a833f 0xd40d2812b013a 0x3ac0678a00813b 0xd40048477020e) (w 0x1c603880008257 0x3ac067812b0691 0x63c095c035020e 0x32e45e7876e831f))))) (q (q (q (q (w 0x12640c784bf1096 0x41c3b3803511b6 0x7b43f841078256 0x35da095c1070016) (w 0x213c4f2880f055e 0x2740958865006a 0x201ac1070016 0x3054000409d8ba2)) (q (w 0x29cc01a41078542 0x2394000412b88ee 0x67e1a7878e831f 0x69640588dd0f1d) (w 0xd3a0f2c7030f05 0x6940f2800b03da 0xa120d2c00b03da 0x1e4a0f2c00b03da))) (q (q (w 0x6940f2800b17d6 0x2794095c12b0d26 0xd3c4d4878e834b 0xd400581ed11ca) (w 0x7b40cf41f3834a 0x11dc53981a50016 0x1a540f2419f806a 0x2ea444e41a5833e)) (q (w 0x28dc62980cf134a 0x2ecc3c98795020e 0x18040cf8a730016 0xd423b812b03e6) (w 0x13f46d34107834a 0x534507806b0257 0x1ad455488650f26 0x434980350016)))) (q (q (q (w 0x41c0d884bb025e 0x1124431419f8cbe 0x1a4c3298c65033e 0x197c08381b10976) (w 0x278c1a78790833f 0x20d2ca070542 0x1eac0cf81a504d6 0x4bc6328ba10ce6)) (q (w 0xd400581ed0d26 0x41c0d886530976 0x2c3cd41078cbe 0x2514082419f8976) (w 0x69632984bb0016 0x8e20f2cae30001 0x1a2c30d841f06a2 0x212c67785110be6))) (q (q (w 0x174447282971a2a 0x4be0838693025e 0x6c45d086330349 0x7920d2c6930cbe) (w 0x197c2e0855f025e 0x41c0d28189100e 0x7962888a2e825f 0xa5c00581ed1405)) (q (w 0x212c0f28001053a 0x172c32586391852 0x694097884d118a 0x201c32f85c10d26) (w 0x2083c1070312 0x17943f7412f83fa 0x79629382f0834b 0x129a0f9c291048d)))))) (q (q (q (q (q (w 0x80630f81fd8876 0xac6a842398d16 0x2264122c36b047b 0x137c278816484bf) (w 0x1d6c0aa801e84cf 0x1de4004876e84d3 0x223c0a8826b8ee2 0x1b402982f90caa)) (q (w 0xdcc0b68507055e 0x14246a342918ace 0x18942ab887f0116 0xf1c0b38591109a) (w 0x212442a884f0176 0xe7446a81a1182e 0x223c0a8826b011a 0x141c1ed82911256))) (q (q (w 0xabc0078567148e 0x1efa045c37302da 0x1d9c25c88470012 0x41449580ed01ca) (w 0x2441a40bb81fa 0x36420387f50f7e 0x3ec3b383fb0802 0x5b416f80ed01ca)) (q (w 0x59e60b888e81b3 0x882148c4bd0972 0x1db4363817110fa 0xdf2110c2af0c06) (w 0x9dc44884e303ba 0xcb433f867d06a2 0x213431687b90b8a 0x21442dd82210e72)))) (q (q (q (w 0x414888490216 0x223c0a8826b18aa 0x36408084bd0972 0xabc04580bb00be) (w 0x14ac1b9816d1766 0xbe45a182dc8117 0x1ce461b862d0dc2 0x402f80eb055e)) (q (w 0x5bc45782208177 0xdcc0b680010176 0x2ee3fb805f01d6 0x1abc0048adf0e85) (w 0x12e43fb80bb0f8e 0x3ac18188b70202 0x18b436340bb8116 0x11fc029887d05f2))) (q (q (w 0x22342e240d9855e 0x211c17d803310fa 0xc0c45b80bb01b2 0xdcc0b68c530fee) (w 0x1e3a045c08b01d6 0xb746ab877302a2 0x1cc019888d0dc2 0xdcc0b680ed01fa)) (q (w 0x22dc3ad40bb8116 0x3ac07e830301b2 0x195432841dd82da 0x77436f42218b92) (w 0x77605d808b06e6 0x17141a883c30d15 0x10c3ca80cf0cb6 0x1e32148c8db01d6))))) (q (q (q (q (w 0x236c067829119e2 0x394134863f01d6 0x55405d808b01d6 0x78c1bd81808523) (w 0x17c65d85490342 0xdcc0b680d904d2 0x1e642dd808b0176 0x55414880fd0442)) (q (w 0x55c0aa8d310002 0x1a2a0c0c1dd0522 0x17141a889d10b9e 0xabc0368cbb0cb6) (w 0x88418180fd02da 0x36445b87628443 0x3f418181810442 0x5b40ee81570522))) (q (q (w 0x22e05d808b06e6 0x2ee08680e70275 0x366014836b11d1 0x1b72073c3a11b1d) (w 0x12e434b8a431886 0xe7c0b5816d03da 0x2c0f64181877e 0x1d3c3a180090f9a)) (q (w 0x364a0c0c39f0302 0x7760f6816d0b8e 0x576580815d1689 0x7b20eec1dd0001) (w 0x139c33d85e316d2 0x7c01d80ee8443 0x125c18a8333019e 0x139c110860312be)))) (q (q (q (w 0x1d6c58383a70e86 0x7e1cf83bf0302 0x7920c0c99b1b15 0x11bc22e41e58a42) (w 0x9a62ea8a528443 0x24b2148c3270fd9 0x175459342978bae 0xae6273899c853b)) (q (w 0x8aa15dc89b13a1 0x5dc003422b879a 0xb3e2d783ac800f 0x2168c5b50f71) (w 0xa2c00042898512 0xa3614680008517 0x20c3c1870001 0xa54000427f84fe))) (q (q (w 0xb8e2e68000852b 0x2178c5c30001 0xa6400042fb8b8e 0xa0614080008533) (w 0x20f8c1f10001 0x1d4000407780ee 0x1be037800080eb 0x20c6c18d0001)) (q (w 0x6ec00041ef83de 0x6f60de80008377 0x20dfc1bf0001 0x70c00041c5838a) (w 0x62e0c580008387 0x20c8c1910001 0x7a400041f583ea 0x7060e0800083d3))))))) (q (q (q (q (q (q (w 0x20fdc1fb0001 0x7fc00041f983f2 0x73e0eb81ce8003 0x66a0e9c1d703a5) (w 0x75c03c419b83ae 0x75e2ea8b6080f3 0x7920ffc2a70161 0x31a184c50905fe)) (q (w 0x1cf46c78d2d09ce 0x101c1fd83a1072a 0x169c2af80c78802 0x256c2df87590e86) (w 0xb8c2df87590356 0xbfc61a8122861b 0xe5439e8d8f1a5a 0x100420383fb0742))) (q (q (w 0x1d4c3a18847061f 0x1d4c1868749006a 0x16fc3ac855f05c6 0xc243d8430d8b96) (w 0xe841ca873d061a 0x1d0c2af83fb0746 0xcc4450867c861b 0xce66c7875a866b)) (q (w 0x1cf43d883090e85 0xe8c1d083fb072a 0x15406387488613 0x1d4c32f8499061e) (w 0x1562af87430612 0x9940e789830f61 0x195c2d0859b0be6 0xc341d183a1074a)))) (q (q (q (w 0x31c02a8758818f 0x180c136857880ab 0x9964a88572818f 0x2b6141818b0159) (w 0x2b4184c9510aed 0x31c273897d0e92 0xc343a183a5003e 0xe8402a8339015b)) (q (w 0x2b41d0833880ab 0x15602a85bb015b 0x8fc056819b0ff1 0x211c325897f0af2) (w 0xc3400f83a500aa 0x2b6141800080ab 0x183a0cdc1c30b41 0x29f43a7423f8bee))) (q (q (w 0xc3e5ae88fe861b 0x2ae219cc1771529 0xb8c063433f80ca 0x31c02e8740818f) (w 0x113a02ec01f074a 0x139c063c75b1b1e 0xfec1d0874300ba 0xd40b68401080e)) (q (w 0xd40b680e680bb 0x1742af80af0e9e 0x37c5f68022815f 0x257c0bd80bf065a) (w 0x22ac4e18981127e 0x2fe39884e7075e 0xe542db80af0eb6 0x1d2402e87430e7a))))) (q (q (q (q (w 0x169c132405d806a 0x1d3c3ad800d09ce 0x1d043018055089e 0xfec203840100ba) (w 0xe9400f803502da 0x16fc184405d8e86 0x1d3c02a816903da 0x7c27385bb001a)) (q (w 0x102a057c7410e86 0x15dc64e85eb0c0a 0x5b42df84450d2e 0x12e40b4816b03da) (w 0x1d6c004874f00aa 0xe9400f8741015e 0xebc13d401f8e86 0x1740bc85b70e86))) (q (q (w 0xb144c0401f803e 0x2be27388ab12be 0x15602a87410b6a 0x29943a986590335) (w 0x169c2d787590a22 0x139c02a874f001a 0xe8402e8743074a 0x1004063801f03ba)) (q (w 0x7741d083fb080e 0x27943a7401f803e 0x25f412587f90ea6 0x1d0c04e81070e92) (w 0x7c423818f0eb6 0x12ec5f5874e80bb 0x63c3ad874300ba 0x7c423800b0eb2)))) (q (q (q (w 0x1d6c5f5874280bb 0x1d6425d84bd0e9e 0x31e00f88470016 0x139c083891d0e91) (w 0x19cc348875b0e86 0x37e00f8847018e 0x1fe43a989310e9d 0x1a443ad80df0496)) (q (w 0x211c08387490ce6 0x12c206fc0c7003e 0x7b41d083a30ca6 0x31c00f88470016) (w 0x172c3a0830d018f 0x1d6402e81ab01be 0x39e00f88470016 0x2a743fa84e70eb5))) (q (q (w 0x31c073874f0ea6 0x37c2e587410e86 0x1d0a063c01f108e 0x172c3a085a70d06) (w 0x1d2402e80c701be 0x7e00f8847020e 0xb3431386790ad9 0x6ec19d405d8596)) (q (w 0xda447d82f30716 0x8bc2b440c785be 0x39e5658d5281bf 0xbbc15382550471) (w 0xd6430f882705d6 0x1d42a4801e82d3 0x5b62fa88a482d7 0x66e00581071045)))))) (q (q (q (q (q (w 0x88a0eec28d07f9 0x255a0f6c28d0502 0x8e62dc8977067e 0x3e436d80030305) (w 0xc5c19186a90d4a 0x6cc16482cb0dd2 0xa84174802905d6 0x7bc63f801e8307)) (q (w 0x7a0d9c07500e2 0x4e00e80190026 0xab200ec4b70c0d 0x1c400f41ef8386) (w 0x2e6c071801e8497 0xbca132c101143a 0x44c6db427b8382 0xab668481d28227))) (q (q (w 0xff2174c3251229 0x29c0a743098532 0xad40f6430d895a 0xb4a19fc8f90002) (w 0x2baa076c0ed031a 0x70c0b543418bea 0xbe40d08a6682d7 0x1c403a875b056e)) (q (w 0x2c43285ab0caa 0xd3e04e812e8693 0x4041b1c0eb0dbd 0x1cea1c4c107103e) (w 0xe4e080810500e2 0x11dc1c48a730f1e 0x248409743899096 0x238c000439587fa)))) (q (q (q (w 0x7721cdc2f305f2 0x75403881dd813a 0x7ea0eac2110016 0x754108c09d051a) (w 0x15d432188b683ab 0x26a432585ed0f1e 0x3ec1a4866b10c6 0x7043ad809d03ba)) (q (w 0xe2442581d50422 0x88c0de801e83ab 0xd8c16c82b10566 0x1724083881f0f76) (w 0xace0dd8bac8423 0x219c41983dd0421 0x202c4258107103e 0x8463dd81d50566))) (q (q (w 0x76c00f8071069d 0x7ea1a4c2110b92 0x41c40f809d1b96 0x202a1a4c3490422) (w 0x75410883490ce2 0x300443141d58f76 0x21f41a4c18b0423 0x21943dd880b05e6)) (q (w 0x7a1a7c1710016 0x53c086810f0126 0x36cc40f40938296 0x9b41084389820e) (w 0x212c00588650712 0xaca1c4c1d502e2 0xe24405834f0692 0x21943dd81d502e2))))) (q (q (q (q (w 0x8420eac84b0016 0x2c43281710322 0x4ba0c8c1d51096 0x1eec04e81dd0566) (w 0x7760c881d500ea 0x6440ee809d0729 0x2c0ea800f00ea 0x19541b18650801f)) (q (w 0x2762e48107103e 0x124c27a8a871269 0x1c24079858b091e 0x275423b87af1472) (w 0x202c42581ab0b66 0x41c40f8867013a 0x2760058865001e 0x6460058b2310c9))) (q (q (w 0x207c04e85571389 0x331c42541d5820e 0xb1c431817103aa 0x756007809d03ce) (w 0x41c0eec327103d 0x74a0eac09d03aa 0x2f9c07e82f900a6 0x33c14f86550016)) (q (w 0x41c40f81911016 0x6460ea800f013a 0x2dfc16483390599 0xf1c2d988671066) (w 0x644007800b10ca 0x274083881f064e 0x276006884a801f 0x21ac2d7800f10d6)))) (q (q (q (w 0x295c5db4191801e 0x75643281c31066 0x70c32c82af05f1 0x29da108c19110ca) (w 0x207c43282b38386 0x7560c8821103aa 0x21ac0ea85bb0139 0x2a94658409d801e)) (q (w 0xa846ae835d063e 0x8461ac827683ab 0xcb426b8a350f1d 0x224433d8223062a) (w 0x1be43fd81d70492 0x1a3c1fb829f054e 0x22cc46483630a2a 0x20cc01a881f06b2))) (q (q (w 0x15742af88670f76 0x169c6b9819110ca 0x212c23b8d49001a 0x3c435809d1016) (w 0x30bc0ea86be83af 0x75c05283070152 0x157c42584771a92 0x202c0c888671066)) (q (w 0x343c47f40a9813a 0x1be43ab85e503ab 0x19ec575884a83af 0x2a4431886703ae) (w 0x6444198307014a 0x2bba0ebc09d1016 0x28dc2da8a9b02fe 0x145c10b8625094a))))))))) (q (q (q (q (q (q (q (q (w 0x219c37981d71a92 0xa8405280a910c6 0x2744058833060e 0x32c20bfc00f10d6) (w 0xc7c28b8aa506d6 0xa840bf8d5d06ba 0x27440588671066 0x21dc2f2829682ff)) (q (w 0x129a0ebc61f0412 0xd64464861f1122 0x145c46484a6859b 0x7c04a8d2c8673) (w 0x43c1118083010e 0x2ec09f813b0222 0x14409c40bb8f76 0x1464a6810d003e))) (q (q (w 0x4dc1b884290111 0x8404d80510296 0xfdc36c86ab02b6 0x2ec26b867b0bca) (w 0x5a41c180f5129a 0x3ac19c82491596 0xb3418a832d0f1e 0x142428a851703ae)) (q (w 0xd64459861f154a 0x218c0bf8035103e 0x64404e880b0152 0x3c24c88671066) (w 0x70c17d8000801f 0x1462db89568043 0xbe017802d1179 0x22f4484831f000d)))) (q (q (q (w 0x22618f8cc0800f 0x2e1a04dc41904d1 0xe6c097409d80de 0x2ee1ad82a88153) (w 0x22943438ba31449 0x4e62ac89f50d12 0x56e2f3817d0ad9 0x255c0f0806115a1)) (q (w 0xc7441d80d11ab6 0x5e469d8175065e 0x1861508cf719b6 0x14c111818707f9) (w 0x1c40b54053837a 0x6fc251417d8042 0x14c0fd417f85f6 0x4400b801e80a7))) (q (q (w 0x4ac00940118036 0x7a00bca0f142a 0x4ae038801b80ea 0x4aa0c8c63316d5) (w 0x39432841bd856e 0xaa60e087fe83af 0x215a166cdaf1035 0x34404431d801e)) (q (w 0x165c0c04339900e 0x60c2ac83af03a2 0x60601482a106ae 0x4ce06a848d0265) (w 0x60e14c807707f9 0x125c18a80cf01dd 0x139c1d3803b12be 0x14c00d83fc81df))))) (q (q (q (q (w 0x3ac16e833d0502 0x9b430181db05c6 0x3bc0c982468037 0x17b40c585770076) (w 0x2592029c2e3051a 0x4a0c9c12b01f6 0x17b460841d18122 0x2241348b9e848f)) (q (w 0xe9c32281b4867b 0x178c30185770aea 0x6e008801a836b 0x16e097805b0729) (w 0x6d214ac2950715 0x5ac05441b5862a 0xbc42ae883d0386 0xd26235801282d7))) (q (q (w 0xfc11182b105b1 0x934136860302fe 0xd3e17d80110aba 0xd5e03f828b016d) (w 0xbec14081bf0001 0xd8e4d78338837f 0xf640e2806f0739 0x27604e8c9280df)) (q (w 0xdc60e28c9301f9 0x74a01cc1ad0071 0x84c416426384c6 0xe2618f895e8427) (w 0x2e4435082530de5 0x1c3c01f439b9766 0xe7e1588924873b 0x7a1d0cae71af5)))) (q (q (q (w 0x2045f8828f14da 0xa840ba883a851f 0x2afc070800682eb 0x15c13140e18542) (w 0x98e6be81e280af 0xce21d1cab7003d 0xd440043a58b76 0xeb601a8820874f)) (q (w 0x2d8c29b825d0a75 0x19f4278826884bb 0x1b400f43b18cfe 0xf0e032858a877f) (w 0x19ea1e6c2a11761 0x972118c67f0462 0x2b9437c895f06f6 0x9c405f8c1909ce))) (q (q (w 0x2b8456e82df07d2 0x50409b40bf89ce 0x67412f8db284bb 0x81c14e8d6884bf) (w 0x19ec65b829c86f7 0xfb41e0832087b7 0x4aa190c05f0256 0xbec0e1833f0a92)) (q (w 0xf96273853a867f 0x14dc23084570571 0x38c08a43f38a72 0xd5c5ca89d30446) (w 0x443b580770532 0x2ecc4c083da822b 0x2ac5d543578a26 0x1dc09582f5021a)))))) (q (q (q (q (q (w 0x10c1ab80cf01fa 0x2ecc2958b5f0082 0x144c2848b631562 0x14b456e83e50a5a) (w 0x2bd41f940ab87ca 0x2ae5d980ab06af 0x16f4581813101cd 0x74405a43e592e2)) (q (w 0x2ecc1f241d1985a 0xaaa1f9c51310a2 0x1b0444c80c1063e 0xfdc1838ca10d9a) (w 0x31c4038997014a 0x14341f9881b0506 0x21445d9811b0a26 0x31e42883e48183))) (q (q (w 0xd4414a813501f9 0x2dc063881b0d16 0x115c3b780770532 0x30429c845508c2) (w 0x14ea055cbb30156 0x2bc1ed40c18c7e 0x14b4063c50d0a26 0x2ac5b18bb30182)) (q (w 0x2ac50c8bb306ae 0x74423480128157 0x2422060c299185a 0xa40c081cd036e) (w 0x256c1ac804b0d1a 0x2bdc1508c630192 0x4ac67a801e8097 0x196c13d82f7056e)))) (q (q (q (w 0x23a402180548193 0x4406780e301d2 0x175c30f8d648087 0x4d619080fc80ab) (w 0xf04066863d0969 0x4ac1f68485021a 0x142429880fd00be 0x6de14185f88303)) (q (w 0x14d422a8461022a 0x12646b280430302 0x1c8423941158996 0x2bc1c781230752) (w 0x6061af84cb018e 0x52c086812b01f9 0x126428480d906a2 0xe3a021c4cb0086))) (q (q (w 0x118406c81590dae 0x46c24c80430a6a 0x139c56e81150996 0x322021c97d0156) (w 0xbc34f411586d2 0x32bc01486bb092e 0x2e441508bb306d6 0xa2c04e80fc8297)) (q (w 0x1dbc43e807700fe 0x206a04ec01102ae 0x276064809d06d2 0x17c17d83710159) (w 0x1a1c4fa83ed109e 0x136c1ff8217014a 0x3574459881b09d6 0x20ac42885330a5e))))) (q (q (q (q (w 0x46c1ac825e815b 0x29bc0c583fc839b 0x2134141805f05c6 0x1b0410585e507de) (w 0x94c0528307062a 0x14c4286867f0cf6 0x206c265882b10a2 0x130438241d18022)) (q (w 0x56403b80c10da2 0x14d4230845b0ede 0x2b426581cd03a2 0x46c055809d100e) (w 0x10e021882b10a2 0x5ac34489f50f25 0xddc11683170752 0x249c24b86a30f22))) (q (q (w 0x2ecc297850d1302 0x3f4067865b02aa 0x272204ecd5700ee 0x44112832310fa) (w 0x1e4c14c8020815b 0x2ecc26c84e513ea 0x2bdc6ab807702aa 0xddc34540218d0e)) (q (w 0x2740568021124e 0x1dc32d80fd019e 0x860aa8d570f06 0x208a04ec9230f05) (w 0x2b632d896d02d6 0xda43ba8c8f07bd 0x11c2c880ad0566 0x1ec41e083ed00c6)))) (q (q (q (w 0x124424b88e908ea 0x4d40678787178e 0x14c404e85130a12 0x359405580210a5e) (w 0x232a031c0430932 0xdc078868b056e 0x196c03b80fd016e 0x17e2056c76b0532)) (q (w 0xad40dd82230512 0x2b41b488ad05e6 0x18fc29a846108aa 0x10c0108063013a) (w 0x52a010c0110156 0x1e541ac804b0a5e 0x10c055849902aa 0xcbc18c404b8042))) (q (q (w 0x29a406c849708f2 0x209426580db12ba 0x18e16f83e90f0a 0xb7c1f484990301) (w 0x139c0a58add0a62 0x6dc24c80ab0042 0x8402584e700c6 0x10c50c84990086)) (q (w 0x10e32b816a8043 0x196c699816b15f9 0x7cc01d85768097 0xcec53785ed0316) (w 0x195c2ae817f00c7 0x26bc63888010506 0x12a055c0110b4e 0x844be80ab022a))))))) (q (q (q (q (q (q (w 0x2f7402187828157 0x1e0a056c21d1a86 0x133c5ee40c1920a 0x304025828302fa) (w 0x12e01080ab015a 0xd442b983130445 0xc542f1805301de 0x139c33f867b0296)) (q (w 0x2bf42ae865702fe 0x169c29584991a66 0x44010804b12fa 0x2ae087814680a7) (w 0x139c33f8a970295 0x12c24c80530506 0x2b61418a9680a7 0x3061a882830715))) (q (q (w 0x19fc0a580ad0f09 0x12644be863f120a 0x18a025c04b00a6 0x20ac024881b0506) (w 0x213c32b855d02fe 0x10c4038a190022 0x12c4fe85af109e 0x8fa010c0210b4e)) (q (w 0x31c09183c50c4a 0x203c55484e705fe 0x10e5d984991aca 0x1424255819109c1) (w 0xbfc077880d0bc6 0x195c27380af0cf6 0x845d9852b0086 0xfb2021c4991aca)))) (q (q (q (w 0x2cfa025c3e70786 0x6b40f040538b16 0xe4109406380ca 0x824172827d10a6) (w 0x14c25a4065840e 0x9f2029c3c10796 0xe403182271596 0x2d7c23086ff0082)) (q (w 0x14c130804b16ba 0x2e444b385090a1a 0xf2c37683608073 0x1bf40208a9900ca) (w 0x1b5436987050e1a 0x116c0ac86d10d9e 0xe429a853708c2 0x845d9896709ce))) (q (q (w 0x196c08d84991aca 0x154a029c97d0086 0xb0c34740658676 0x162c1f1804f03c2) (w 0x11d41e2848f0922 0x132c02583c1096a 0x12e2868509027a 0x2ecc025845b018d)) (q (w 0x10c32d84991aca 0x842738b9100a6 0x2ecc273813d05fe 0x10e24c8d650042) (w 0x154c3c9404b8c7e 0xbfc3c283150072 0x12646b289050cfe 0x25f409e809d0cb6))))) (q (q (q (q (w 0x840218bb30096 0x86402689be8073 0x29417f84ab0736 0x4f45c88cdd0cfe) (w 0x2ecc2738add186a 0x230201cc0390042 0x1be43a68327120e 0x2dfc01c885106b6)) (q (w 0x14bc64040438042 0x4b415180430d16 0x2ec40f382688087 0x2a1c11c82688097) (w 0xa9457981a11106 0xd441aa804b053e 0xdfa027cb9f064e 0x2244027868b0a5e))) (q (q (w 0x2ecc021832709d6 0x10e01c88510042 0xe8a027c08901bd 0x14243b782f51366) (w 0xcec0f1868700d2 0x9241288acb04b2 0x206c4288351009e 0x924032404f8022)) (q (w 0x2c644fa86c1109e 0x8bc044804f0d12 0x206c26b880710a2 0x13e00884db09d6) (w 0xa7438c83b90871 0x1f2c0f3874b02ee 0xa8c6b4831f023a 0x14e26d84eb040e)))) (q (q (q (w 0x220c14f81a105f9 0xb1433e40659762 0x2b2c02881df053a 0x1942b4859504a2) (w 0x201c42880211766 0xee204ec0391036 0x954239805115ce 0x1c5c38e89f51aaa)) (q (w 0x2d7c03287550dee 0x1a2458c852d16ba 0x13c029809d0d16 0x10c40d84eb09b6) (w 0x21440108bb30932 0x412021c039100e 0x1460cf804f8256 0x1a32032c011067d))) (q (q (w 0x129a04ec5130bea 0x139c42a40af849e 0x14625d8050818f 0x17b40c583670aed) (w 0x36d411140d9851a 0x31a06dc01110fa 0x2c8c1db40df80a2 0x37c27385c10216)) (q (w 0x34ac5f8801e81bf 0x45625d82648217 0x1a440a68a110025 0x48e25b811d803a) (w 0x219408a8b231015 0x12ec1c941158016 0x47208ac0df022a 0x45608a84b709ae)))))) (q (q (q (q (q (w 0x534009846b0a95 0x12ec00ec01d0d22 0x13d43c7411d9096 0x12ec26b801c825b) (w 0x135c08a811d025a 0x18dc1e7401d81be 0xd2408ac48316ea 0x14846c7854d121e)) (q (w 0x37c435811d8972 0x215206fc01d09ae 0x37c3cc812d89ea 0x139c40f401d803a) (w 0x306a09ac81b01bf 0x31c435413d8cae 0x12e434b8016818f 0x31c0968799002f))) (q (q (w 0x4d2063c01d1052 0x4b60638107003a 0x41c3c284f51035 0x74063812d0246) (w 0xea414e401d89ae 0x124424b867b08f2 0x191c02b8af2818f 0x88a02bc0a70f62)) (q (w 0x441b241238022 0x51e00888f2825b 0xcea0a6c0110cc5 0x4450141778022) (w 0x6060088a0882fb 0x29ba0c8c0111701 0x445f441ad8022 0x736008887c836f)))) (q (q (q (w 0x18820e8c01105b9 0x440f541e18022 0x7ce0088a4a83d7 0xc42103c01119ad) (w 0x4411a42098022 0x8660088b0c8427 0x200a10ec011159d 0x4414242238022)) (q (w 0x8b6008834c844f 0x7b2049c0110125 0x4414741ed8022 0x8d600e891c8023) (w 0x240a02bc057029d 0x2b1a11cc799003a 0x25cc254423f87a6 0x93e25c85210896))) (q (q (w 0xa8406880d71965 0x5541928c5a81af 0x12d4053814884a3 0x4aa12ac485021a) (w 0x18f431d80fd13a2 0x97e096838c84b3 0x21ec067823b1a2d 0x404071812a8477)) (q (w 0x2c5412a427d820a 0x8ec07e82590256 0x21e411c896710aa 0x1184681423b803a) (w 0xa0c2ee823a850b 0x9f411c423b803a 0x8ee11d88288517 0x16cc5ae83a912f1))))) (q (q (q (q (w 0x6a2147c4610a6a 0x142404941a99576 0x2fc41c583430a6e 0xa3c3bc81590536) (w 0xd7437786f70da2 0x2ec469a8a1706a2 0x46c43d88450542 0xa143bc42959052)) (q (w 0xadc2848abb0022 0x22b41798057056a 0x7414a881506d2 0x8ec11c882910f2) (w 0x2b6c186401190aa 0x1bdc368828f02b2 0x285c1a8835d0dde 0x8d400840579a6a))) (q (q (w 0x34ac5f888468023 0x46008886a8477 0x42142c4b918f1 0x20a2008c239002e) (w 0x2008c011046a 0x607d8d17038a 0x4dc0a480871575 0x5fc0bb81230f3e)) (q (w 0x44c0868a9f0c8a 0x4ac0388077090a 0xa0c000865701fa 0x4417d828b1052) (w 0x21ac42a897d0472 0x44e4be88548003 0xb2a0e2c9e90ef1 0x178c2bb81710052)))) (q (q (q (w 0x16fc15080ef0cf6 0x10345ae8534846b 0xd7c1ae86f70352 0x21cc222823506a2) (w 0x211424c846113d2 0x8e4435801110f6 0x41508bb110aa 0x345c5bd4235803a)) (q (w 0x8b4096813d00fe 0x2aec41a81a90906 0x8ec0bb8c30827b 0x11bc04080fb170a) (w 0x2c8414d813d185a 0x154c59981768353 0x2052145c55d0b7e 0x27a4439828b046a))) (q (q (w 0x4442a81a90ef2 0x611c800110d6 0x2cc68b817704b9 0x11bc040806d170a) (w 0x16409e8191185a 0x1de2036cb210536 0x99440a806d046a 0x600882390002)) (q (w 0x2154435897d1051 0xf4c38840018002 0x4411c811d1b1e 0xa2412f40018002) (w 0x2b2c0f14011828e 0xd44186406d834e 0x4760c488068167 0x363c506844b1b31)))))))) (q (q (q (q (q (q (w 0x7ec0a183fc827b 0x2ec448180568287 0x20945d984bb0542 0x206c005882300a2) (w 0x5844c04057820e 0x15c4008a1f1042 0x247408384bb1036 0x2c348813c80af)) (q (w 0x207a09ec2030976 0x15c083813d123a 0x10b2000c01d0002 0xe2a00ec0870bde) (w 0x26a442a405782ee 0x25e1b78096810f 0x5da0c4c1e901f9 0x460a3801104fe))) (q (q (w 0x21520a3c95f10a9 0x69e000886113ca 0xe2c14d80ab0301 0x1e64055c36905e6) (w 0x20a40d388150666 0x2a20a3c147062a 0xbec0e182f9037a 0x1cc5df40a98cb2)) (q (w 0x44e089814680e7 0x1e64000808710c1 0x20a434b8011010f 0x24a008c11310d6) (w 0x215200ec085003a 0x218443d884507ba 0x4640a80110002 0x5c40c58c0110e5)))) (q (q (q (w 0xbcc0e6828d03f2 0x1e6407e8d170382 0x2a443c88551352 0x21600088610022) (w 0x7341218a7d10e5 0x23ac0d982f70342 0x33431d86330c86 0x26a43cc810d1a2e)) (q (w 0x21e415b807110aa 0x44042812b0152 0x91a008c00110c2 0x27542c540858836) (w 0x3cc049c477091e 0x20a434b8226819b 0x1e6443d884507ba 0x2054089886b1352))) (q (q (w 0x436000886110aa 0x291c5d4829f1af1 0x21ec4228d17123a 0x21e4000886108ee) (w 0x2540e982f2828f 0x21ac04b8523029e 0x322c008810d0226 0x824414832704f2)) (q (w 0x44089886b010e 0x2d5400e4097821a 0x304c41a846b0bd6 0x218400885b3078e) (w 0x21c089886b0002 0x21845a68854803b 0x25c00e418b8002 0x1a0c6d1887300d2))))) (q (q (q (q (w 0x21c104882904f2 0x62c089886b021a 0x21e400885b310aa 0x82441483271222) (w 0x434089886b010e 0x1fc1498a62803b 0x25e17a81f300e6 0x21c42a84771342)) (q (w 0x21e40008861021a 0x44c435801d0ef2 0x24433281f28317 0x24627e87111146) (w 0x743bc84710316 0x434089886b010e 0x8dc109813e803b 0x17b40a3861d113e))) (q (q (w 0x20a42af85bf14ea 0x19642bf80870412 0x119421783f9021a 0x742fe811310d6) (w 0x157459981e110aa 0x434043801d0b7e 0x25bc2288a70828f 0x51c1be8351029e)) (q (w 0xc9c68388730b7e 0x1de413c8069003a 0x21c10488290002 0x434089886b0022) (w 0x15746e28d4a828f 0x148c68388730b7e 0x1a400e86590a12 0x20a4000877904f2)))) (q (q (q (w 0x21ac00880870412 0x51a008c10d0226 0x20a419380111222 0x44c43580870412) (w 0x5043324011821a 0x111c68b8c950e6e 0x82404b88a30102 0x442388087021a)) (q (w 0x11c4048811310d6 0x44c43580870022 0x41c4104011821a 0x206083881a803b) (w 0x24c408e40878022 0x40d880870123 0x3d435840878022 0x63c18e409781e6))) (q (q (w 0x4745918080821b 0x440c7800b109e 0x21e0008087063a 0x21c00089430361) (w 0x6c4008819b078e 0x44e043897d0002 0x4360088001021a 0x1a445ce8d010691)) (q (w 0x2e3c2024141897a 0x18dc31d83cf0282 0x41c25e87850cd2 0x1a440d880871352) (w 0x172c0008113063a 0x72083c0110c96 0x440cd81071552 0x4a00ec10d010e)))))) (q (q (q (q (w 0x1554680846b0a3a 0x12f434884d70a9e 0x4089831d0022 0x448e801c8003) (w 0x401c878a8003 0x1b0437686888023 0x2754208822f13ea 0x2241e385af0456)) (q (w 0x84424401d8002 0x213a043c0011096 0x20e2083c0010072 0x2c0447f85fb0a1a) (w 0xfd447f410d932e 0xed2089c7230902 0xe440341418662 0x175c6778866828f))) (q (q (w 0x62e6b7801e829f 0x13745ae8aff0e0d 0xeac18741a789da 0x118411983ef042e) (w 0x69e0aa81a68353 0xeca04cc3250132 0x6ce1348d0f0b6a 0xd743e5824505d5)) (q (w 0x17d424541bd8542 0xdac1ba823c8387 0x297c092819d1276 0x2c0a0cec32706b2) (w 0x136c5a286c10a5e 0x15640ad41e192ce 0x8ac167883882b7 0x16bc4ea83c70822)))) (q (w 0x4a43bb41e98002 0x7438381e11b42 0x10444ea867f0176 0x16bc00683c70456) (w 0x94c3270002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,983093),(2,66527232122948),(3,262469584494457800642984574994),(4,123703179010133),(5,2040039),(6,66527433515093),(7,15033172055),(8,7932802570418091630620),(9,14631420108),(10,5313099188576056696873),(11,123709488111773),(12,119860593524871),(13,125904617898024),(14,3911173662221229531156),(15,9798992004),(16,968340446848131112),(17,31435023095305515913355282),(19,144297005566901784471458764106455837065232),(20,3173222820734921252885),(23,37936842579973),(26,1581108),(28,7932644944431133925429),(29,1613965),(30,9150566960191360868472),(31,9003056068993060470933),(32,982956431121395484359301439494),(33,532361671695713885933244170293),(36,459403450238033973),(37,269893900368656104646276137001),(39,14496710696),(40,16711868456),(41,257520848053957488303023759401),(42,7181353025),(43,869299193499730077),(44,118757793079429),(45,70126183936238790938525736),(46,3837377682024798912532),(48,2150192940043060627783320254881821),(49,468430988847120391),(50,127008022913064),(53,981897982155620454),(54,468430989249814536),(55,1040449721154461736),(56,9195020328),(57,1116972981668618360),(58,9195003944),(59,9731907624),(60,648593671881523241),(61,125908443381812),(64,16710795328),(66,77379812776007551715410052),(67,1008853601168564264),(68,3959857172),(69,100609676443681),(72,1121449639368360001),(73,262474421562948464444480569350),(75,26297235899868785523523607),(76,32040113185411285874212893),(77,4021840619162602684460),(78,56631359037502),(80,66527232172061),(81,1031436478075674676),(82,3691421741),(83,15436669071),(84,15503646760),(85,106115490046109),(86,106107100438568),(87,4095636594410358448172),(88,164715110778324099274295821119497682911273),(89,1035949974583173183),(93,6912745519),(94,1116978477548609601),(95,257520847758724008682967146537),(96,106115489062952),(98,17614096554156082120668584883545014301),(99,30226540074124145634672660),(100,968378385771503656),(101,122105418783589237803712541),(102,2150190461443673820729187307282438),(105,105565801275548),(107,212945636320753040922526261254),(108,1044961020249219112),(109,135252212564140),(111,1008911875889078336),(112,17614035721776204296827974231720607748),(114,10000425012),(115,3910970979345800429584),(117,10537312308),(118,103363018915880),(119,1008914628963213397),(120,702643465285042229),(123,1044961020786090036),(129,32038821863774984626946052),(131,8486470605007728943157),(133,86321596088465),(134,7423624389056027241574131256623136),(137,990472030819377048266910359570),(138,1013430327178879133),(139,2619671861042086060036),(140,6107603004),(142,16710795318),(145,12483674284),(146,35737819324445),(147,418865005472260125),(148,32040334640916313124806700),(149,9799016488),(150,12953575596),(151,1044926384022028328),(152,3911146635675663081489),(153,1012666387638228292889223798805),(154,123158187974720),(156,2150192940648814926780930567127084),(158,16711950551),(160,6778429485),(161,70126183859674299409661992),(162,3837386676580475330592),(163,64986477964121884443721781),(165,3394588265863916740661),(166,103915527053364),(167,15033262167),(169,12684853345),(173,468430992873791533),(174,2150175606767259392028041145581600),(175,218259904036963),(176,1769493),(177,1117016417008877632),(178,32040076400021075927777342),(179,9150598488134309814337),(180,459422691691520022),(181,9076838541687533264936),(182,468430992874004550),(183,127008962437172),(186,2150192929464553828238399742648326),(187,106115557081245),(190,140750441808044),(191,1108012517094187048),(192,12953534641),(193,127554355863592),(194,81919790997589),(195,95118829191208),(196,91820295094312),(197,74357719601440902301761668),(198,90718635196456),(199,16711950376),(200,1040453574210543748),(201,8006855302525681213480),(202,125905692565556),(203,6510329933),(204,125905155432500),(205,16710942784),(206,47283362521141),(207,16711868563),(210,3837377673229712662569),(211,14942340134595981746205),(212,67299590911001026740531703687676043272),(214,106115489988780),(215,468430989786759215),(216,14362280022),(217,164714778471364769847073685873362020450348),(218,574473395282612384192801513524),(219,15503990999),(220,727940178934492593807220351012),(221,100617059360808),(222,3099318747001346293781),(223,127005338173480),(224,100616522227752),(225,8275497973018937586865060509663276),(226,74958714018887724314566697),(228,73753182891143743805882501),(230,12819292332),(231,819750800901324841),(232,95668518756404),(233,1035923583015108649),(234,60814330995143953291242691038579900460),(235,1108019661033857076),(236,2398355985748178935849),(237,134151425646644),(238,1008911876090208309),(242,122609976574048),(243,454896551270432809),(244,32040334640916312453718060),(245,1044962119425294502),(246,12483698728),(247,127005874700328),(248,97317853143080),(250,128104178720808),(251,5570469933),(252,792724804889280552),(253,1044931881714614312),(254,4095636603756207259692),(255,164715110778324099274295807606499777544233),(256,30831113574312914077466668),(258,544996034964398118),(259,127006546518188),(261,630853),(262,1008892084881104956),(263,1806001728584532012),(264,3911169147076663017527),(265,12819341489),(266,1842030526073380910),(267,647239),(268,9076694401208206639236),(269,56823350899569048402034740),(270,12483698833),(271,262474421710517902988297093149),(272,923344037020311688),(273,1107994922022248500),(276,463926290647785513),(277,6912925775),(278,106115691421853),(279,3557138452),(280,753709),(285,9150292207075094306936),(287,127008090284239),(288,8523413693776159121509),(293,80273543823400),(294,127008962355252),(295,1153056759638319260),(296,436884901674262557),(297,6174498869),(298,9076834034239614984339),(299,4464575975086398824489),(300,135800223334440),(301,16711860310),(304,468427693265363014),(305,468400752277372933),(307,32040076413531875413868606),(308,4021840609816753848364),(309,1117016417008484368),(310,125905154768936),(313,4058752127206894788649),(315,3911169147076663033916),(317,104465886666792),(318,14496800808),(320,11879702568),(321,12953460776),(322,123709488226439),(323,123314344715804304164274193),(326,11879686184),(328,1098976171250950205),(331,33551455035463848864268334),(332,11879456808),(334,32946918338680239438708780),(340,968374534258720808),(341,32989308706842),(342,69521425955105633276846121),(343,12282388532),(344,12550823988),(345,127006546518056),(348,32039965697035886888763408),(349,63475689939775533016580243),(350,963856087936049202),(351,1639370194458026028),(352,16711950519),(358,963875881494577216),(359,4464612022027037368364),(360,66527232106504),(361,103365100077108),(362,1098981675118133300),(363,1098981675118002228),(364,1098976176620339252),(365,9002857882567748780084),(368,53332153114656),(369,15638241320),(372,46733606690845),(374,232759024621528839717965176836),(376,128108608659496),(377,12752183462),(378,122060555919507),(381,15638257704),(383,3911160156921784868930),(384,71939794170730649237241908),(385,116010758864948),(386,8707894651364148551732),(387,3691421743),(388,1044925283235332136),(390,1035949974583173310),(398,15034138720),(404,292758717542432797),(410,468403501324902408),(411,1099005318040232005),(412,963870383936438326),(414,30225949688228049144086548),(416,2251609940426935249993090835267628),(418,103915459944500),(419,91813382119477),(420,123709689569486),(421,65289926904133854664515625),(423,1108012517294506024),(425,122105418783585388170838045),(433,1026938374999449654),(437,34088551882759),(438,1031427681042202664),(444,262468980880156775211914870828),(445,30226466255621553893367861),(448,53332421566486),(451,12684271645),(452,53332018683957),(458,70126183859667699789512744),(459,136904567431383),(460,262470492369517728868474404903),(461,262471096758536963352227266564),(462,73753035317170260656955444),(463,74357940935341591244529716),(464,3837337145229770563589),(466,963870383936028713),(467,100059853537332),(470,125351036977204),(472,3689731653699478339628),(475,100062068449334),(476,11953940565911115702276),(477,8560320694376492990597),(478,127001646866525),(479,80274080735364),(484,274849892430330135542183084076),(486,30240126902313),(487,1126023616599310493),(488,1040417283883409501),(490,963870383936372790),(496,6715317457704769298486),(500,1491011),(504,1031424931592904756),(507,15053020595190753755202),(510,1044931881580167208),(511,262472608248019525745343127605),(513,17614238560736589151031171746915254304),(519,468429892288651341),(520,6979952710),(522,53881908666387),(526,1153045214564909261),(527,9445804950009255690412),(528,18112881625604189011427455155325747244),(530,8560325190828690899118),(533,1035951623715627110),(538,1013427574372507676),(542,124807187431476),(544,140754200477925),(545,963876435411075158),(546,127008962699471),(553,8781663611061588770958),(575,104465886683271),(581,1010191112280821755587106193452),(592,28412966872730374338822148),(595,4095636594410358423596),(597,262474724089596314775429103682),(601,135802303709236),(610,6174548013),(611,4095636590562067726380),(612,262471096758649564338632073236),(613,6510313551),(618,118210453495860),(622,53332421115933),(624,1099008066954502340),(636,2150173130585465956269840052797468),(652,262472306053458114634320543810),(671,14496800820),(689,999904682607779982),(702,2150098843603716500108249126813702),(704,472934592031678546),(706,727940178971566247381821734952),(707,6510272559),(715,468430992672677956),(734,35737685041184),(736,8053899348),(738,135252682399796),(740,16712114228),(745,105014568083509),(749,8214633407304260020702206515888132),(751,105563585937469),(752,140750441865392),(764,106114684010588),(769,16443547700),(779,98417364082708),(783,7382507575),(799,10469777501),(806,1098981675453677620),(807,1121499673590530100),(808,1108019661033865268),(814,3837386685926324232233),(816,544991086759288884),(819,824225259175288919),(827,454910295971110953),(832,17614238560734473457059873700251508765),(847,1769950938648330244),(848,1787965337157812228),(850,1751958533056086060),(851,1823994134176776196),(852,3318039),(860,2214830101),(864,262470492037476332793191841836),(867,1098976177224319028),(869,3318043),(875,3318049),(880,135252212572212),(884,14905446628856040955950),(887,1769972931565568044),(889,1783483730447679532),(891,1819512527466643500),(892,1842030525603495980),(898,14499618272979467206722),(899,14942340130748496445506),(900,463918595878346759),(901,35738289135648),(904,9150598491985956544632),(905,122057536102542),(906,118208037281844),(907,3252549),(914,32040039493021579400593414),(915,14610298737421724516418),(920,6778691661),(922,3837386676579804192790),(925,1008892638194090080),(946,118207835955252),(955,262472305868963647900608856092),(957,14496718900),(958,118756987674676),(971,1013427576855535702),(976,125906363392052),(977,495452590638030889),(983,47834057941047),(986,57181383336013),(990,5704917069),(991,963852242866847796),(992,454893802491289620),(996,12885778485),(997,3959857188),(999,103364630306868),(1010,1112516666678607924),(1017,127006345191476),(1019,10537205812),(1020,136904768675892),(1033,53332488495121),(1036,3837377668281373466665),(1043,6778527789),(1048,3837377684225969913908),(1056,6979969032),(1071,1941693),(1076,262472608247911428357827690528),(1080,2150173131189781296628164591108116),(1083,7248289851),(1089,468403501324902438),(1090,51682885672982),(1093,8191327264456335065140),(1094,135800693096500),(1095,1117016417008582684),(1096,4362567727),(1098,135255031472307),(1099,51682885394454),(1107,51682885673030),(1108,468429892288487460),(1110,118210453495986),(1113,6308765751),(1114,18112881605794428115308804302784790548),(1115,945856537599049875),(1124,4362584109),(1126,8214638362086510350340341054668832),(1128,436884901674164241),(1132,105007722922016),(1133,81919253839900),(1135,963823652343128117),(1136,1842001935952134150),(1142,7896075724802465906773),(1146,16711983329),(1148,118209782366374),(1151,201217473757262),(1152,292763116192899092),(1154,6509994013),(1156,32989040254996),(1159,8302025743849005637831),(1160,1810492),(1161,35737819299878),(1162,5704744989),(1167,122055791108238),(1169,5704687645),(1172,53332153090118),(1175,4949482416688577983912224267509798),(1176,53332152950839),(1185,53332153114694),(1187,3136266277794537988117),(1190,999904682607755406),(1192,1941596),(1197,35737819324454),(1199,6510256188),(1203,6913007695),(1204,13691822229),(1209,135254628827351),(1210,140750441808037),(1212,468427692124217361),(1214,53332018733109),(1218,544991085953859592),(1222,1026920776303419446),(1224,6107603012),(1227,6510190624),(1238,436895897662758932),(1239,1026920778719633462),(1243,136904567169207),(1244,122602056810528),(1247,30240126844950),(1249,6778740821),(1256,945853788819980435),(1257,114360954527880),(1258,6912958551),(1264,140750441922733),(1266,53332153114679),(1273,59927746158624),(1274,33551491928950896100589612),(1278,125352446599252),(1279,14496882823),(1291,463904850171043881),(1295,136904567349431),(1304,135252212596830),(1307,14647106643980540108804),(1308,56630687973398),(1316,136901949841586),(1318,57181383442477),(1325,121502813560914),(1327,35737819324438),(1328,14899667119),(1338,1108012517295775942),(1339,12953510054),(1340,819740898450972726),(1341,1035913683047817277),(1347,468396903785209861),(1356,6510305342),(1358,55531511930965),(1364,463926292661051433),(1368,53332421550112),(1370,35737819283485),(1375,391843407506776071),(1377,468427693399597064),(1382,30240126771220),(1384,32038895664264827462058000),(1390,876636),(1393,463926292795285545),(1394,6174548027),(1395,468400752277233669),(1397,262471398990104467996261335084),(1401,968378385771675814),(1404,108862792409223),(1406,1035933475532513344),(1408,6510207008),(1409,4362559520),(1413,468427692124020744),(1417,51683154108442),(1418,1826878),(1419,118761685827679),(1420,6510207038),(1423,614084758006532751171148480632),(1425,463906499438485545),(1431,122105418783589237602459680),(1449,60480052568151),(1451,31133308248328310979305516),(1453,6510092317),(1454,14942340134597927993410),(1457,53332018831392),(1458,53332622876704),(1460,1099008066954502308),(1464,136904567431384),(1466,1108009218089877719),(1468,35738288914461),(1469,986391683024453772),(1477,35737148137504),(1480,50583239565331),(1483,15503646892),(1487,7248289845),(1491,436900846606229533),(1493,999912377309855878),(1497,67),(1499,459403450238091317),(1501,135255031472338),(1509,9076834030941080019078),(1510,1099005318040944749),(1511,14496702599),(1515,1918587497101152796676),(1522,4464566955791106752548),(1523,136901480038575),(1525,56631359103061),(1527,56631157776469),(1528,10537279621),(1540,5704925261),(1543,3837215523849904463880),(1545,122060489080989),(1547,5704785949),(1549,9076838537839242788999),(1552,972895729294057607),(1553,14496727049),(1558,923334691171475592),(1562,30240126918697),(1564,292766964349378577),(1565,436884902144081949),(1571,1114133),(1573,15235268791),(1574,75323526398020),(1580,15033098307),(1588,126459139006569),(1592,1035927977974374454),(1606,35737282355232),(1616,262470492037476332793527459884),(1621,15089819494550180372486),(1623,10256777048639016419346),(1627,6174449709),(1628,6509797393),(1629,136354475982996),(1630,123709958054086),(1633,71939646596769812619509897),(1638,12282355878),(1639,51682885427219),(1640,105007723020320),(1645,454896551404675113),(1646,382836208453361669),(1655,7382769751),(1656,53332153114644),(1660,15101255828),(1671,262472003526792244406432153644),(1684,123314344747336098625716290),(1685,9933299847),(1698,14161526967),(1700,5839142991),(1701,74357719601440902302318798),(1702,35738154827823),(1707,702640713217089569),(1709,2150098843603716459575852614696964),(1710,6308716599),(1712,6510272574),(1713,537322803057337987338282827912),(1714,7181353014),(1720,544994385696464934),(1728,262471398731841019023376564228),(1735,15101255878),(1750,121501739794500),(1760,9076897086833354563739),(1766,3837386676580475396137),(1769,1099005318041018564),(1771,262470492037476332793661726766),(1773,25994340339658275512434692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2676426 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1dda0f0c1f71251 0x8ac4ea801d0d72 0xc9c00085af001a 0x56403481a8803b) (w 0x1bdc3688751021a 0x24145d98c350dde 0x42dd81790f96 0x26e1aa809a8353)) (q (w 0x42dd805304a5 0x1b44034815880a7 0x21a425386ef1586 0x24142888cef00a6) (w 0x16ec0068bb30b0e 0x10640d941f38002 0x19f433f889106aa 0x14c37b41b384ee))) (q (q (w 0x42dd800d0b0e 0x1a403686c083ef 0x16ec208802706f6 0x1f2c09c406d8002) (w 0x1c1c0fb806d02f2 0x344ea822b0822 0x1b61e380010b76 0xcd40f08069004d)) (q (w 0x8ac208806d02b6 0x42dd800d13aa 0x7345794027878e 0x56e2758d2880db) (w 0xcf20fbc7971039 0x11641e44203845e 0x14d43438b1302b2 0x1bdc5d98b5d0a6e)))) (q (q (q (w 0x122104c6a50d9e 0x2a442d42279766 0x8cc02488088467 0xc740fb82339766) (w 0x35c48042358002 0xd641b582a11766 0x8de0db823481af 0x196c1a8889505ed)) (q (w 0x203a11ccbb3176e 0x213a11cc239033a 0x5c3c98333122a 0x8dc11c8823047b) (w 0xa5c3444237846a 0x270c1d780051942 0x29418380870e62 0x19440588671766))) (q (q (w 0x8dc431800110ca 0x6744054065846a 0xc74432865702d6 0x6b2043c23700ca) (w 0x248c3c7817701b2 0xbc40bf82831096 0xc7443286570aba 0x8dc043881f00ca)) (q (w 0x20340a081b280cb 0x1f245d983270152 0x21e000837300ca 0x58a054c0a907a9) (w 0x197c04383d50566 0x4032800f0932 0xe442e981fa810f 0x58c141869712ea))))) (q (q (q (q (w 0x197c04382fb044e 0x4032800f0932 0x89c0548000810f 0xff2054c0650932) (w 0x25d40be808500ea 0x2a40b182830d2e 0x126432f808705e2 0x10ac0008065001e)) (q (w 0x40328499001e 0xb1c01582ec810b 0x1a2c05682a10592 0x2022015c511120a) (w 0x279440d40878566 0x8cc40e40a99262 0x15fc04280a9015b 0x42bf80850042))) (q (q (w 0x357426388a681b3 0x2142888cef0056 0xaf20b5c307014a 0x364150816b04fa) (w 0x14ac000865f097e 0x214010857f010a 0x201a06cc0010afe 0x7bc400817792fa)) (q (w 0x15fc042851101b2 0xbfa056c57f015a 0x53c40383630abe 0x14ac06c8bb303de) (w 0x15fc04285110002 0x33c44a3888482fb 0x21a0bfc9430a22 0x8406c80ad02fa)))) (q (q (q (w 0x21e000857f010a 0x2b61a8834703f1 0x208c40080a5059d 0x7a206cc00119de) (w 0x2ecc4128801014a 0x145409384f882fb 0xdfc2ea84190a2e 0x2ecc33e867f0d16)) (q (w 0x27ca093c359064e 0x7633e8129003a 0x161437389d50e09 0x1a1c1e385f50822) (w 0xac407881118e2 0x21c5d980010a22 0x36449881768057 0x494193809681b3))) (q (q (w 0xf540be800914be 0x21c06c8085063a 0x16040b540978002 0xac23b800d18e2) (w 0xae04380010a22 0x24052885103d1 0xac042831d07aa 0xae0008bb3012e)) (q (w 0x2ecc40780491045 0x199c0bf884e8093 0xac16f8001010e 0x21445d9801c812f) (w 0xc740048163064e 0x432f8097010a 0x1a5c14185e0803b 0x25c18e801d0056)))))) (q (q (q (q (q (w 0x2ecc133867e803b 0x21741ac832712fa 0x52a015c01d1092 0x23b44af83150182) (w 0xac0fb881d063a 0xae000801d1092 0x19fc26b82f50255 0x2124491878d064e)) (q (w 0x311c1014085803a 0x2ecc28c821702da 0xc9c448895f10ba 0x137c2788509010a) (w 0x212419385af0cfe 0x4043801d10b6 0xae404f83ea810b 0x32ac24681330796))) (q (q (w 0x17d42de822f07ee 0x16bc042868716ae 0x2ecc33f84f109be 0x2124193885b10ba) (w 0x21600e8001010e 0x1e3404bc3150155 0x447689230cfe 0x2024042881d013f)) (q (w 0x7600e88490056 0x2ca010c0010042 0x12e40b2802b8a42 0x202c33f81190832) (w 0x6741938b9f100e 0x7424c80871766 0xa42fa8870810b 0xd4420886890d16)))) (q (q (q (w 0x363c29083c1061a 0x206c400881f0972 0x840328bb3010a 0x21c00e87c90932) (w 0xd642c18688810b 0x214043895b0092 0x214000808718e2 0x214043800115fa)) (q (w 0xc448f80f08093 0x4042908105014e 0x74043878f1b1e 0x584566403184fa) (w 0x2b41c540318062 0x2424165831502e2 0x17e2042c2a1188e 0x14243438d5d0682))) (q (q (w 0x4ac07d825904aa 0x248c3c78283010a 0xc425c88671096 0x21c5d981af014a) (w 0x7424c80650542 0x126400080650b5e 0xc60248021003a 0x9f43c18923100d)) (q (w 0xc4010880b0972 0x185c0fc4031803a 0x311c39d81c111f2 0xc413e84b901fa) (w 0x64c00e4049803a 0xa3402440658062 0x32413e81cd00ca 0x12600e80210062))))) (q (q (q (q (w 0x4146108bcb0255 0x74018865b010e 0x1e3c491884a8063 0x8402480310972) (w 0x2c8c3c9401d803a 0x8600e87830f0a 0x5640380151035 0x1e2c40382511035)) (q (w 0x201c591881a8063 0x400e81070072 0x55419480988093 0x202c0ce881e80cb) (w 0xf6457c40858932 0x1aa465780b9003e 0x2fc40d081d90dd2 0xa844ad8c3506b2))) (q (q (w 0x206c42880150062 0x21401c8049100e 0x560008499003a 0xc600e8bb300c9) (w 0x12600e82711a99 0x401c83271035 0xc400880430cfe 0x5416f84991aca)) (q (w 0x4600080391036 0xd541d8403183ba 0x19f433f841902ca 0x745d986770232) (w 0x212c16f8d650092 0x68403640498932 0x9d416381df053e 0xc4024822502e6)))) (q (q (q (w 0x4440f801d002a 0x153200accf90023 0x363c25c890f0692 0x6427e80318a42) (w 0x3a400f8285022a 0x4425c801501c6 0x35c1748806802b 0x5424c81b70042)) (q (w 0x244401840198022 0xc9c00c865b16ea 0x206a008c0110972 0x4400a87851246) (w 0x4600e80010b76 0x4c33d840d04d1 0x1be4293852502b6 0x35c41a8835d061a))) (q (q (w 0x6ac50b822912ce 0x30d400083cd1766 0x25e40ac4015803a 0x5600a81068033) (w 0x1a1c425840d0385 0x1be4284852103ca 0x35c41a8835d061a 0x2ecc0d58a170452)) (q (w 0x7461a8001079a 0x8411e88648043 0x265a00ac011002a 0x19ec13482bf0032) (w 0x1be436b874702b6 0x8a442886f70d4a 0x241401c896700a6 0x441b98bb3020e))))))) (q (q (q (q (q (q (w 0x7461a8001079a 0x85c2fa82728033 0xb140314021803a 0x8457584c90082) (w 0x285c1ae86f30762 0x212c43388651552 0x30d400a84b90032 0x5600e83cd1766)) (q (w 0x1e0a00cc1470001 0x64491880b002e 0x5400cc011100e 0x25e410583b8802b) (w 0x43408981590006 0x57c36b87510c56 0x1bdc377820f0e2e 0x2ecc02981a90de6))) (q (q (w 0xa8400a857f0932 0xdcc01c8851186a 0x7448283cd0022 0x1a5c12740038002) (w 0x21c200bc84b002e 0x1a2c34480290876 0x8843b940219766 0x22a2014c05f00d2)) (q (w 0x2104245837902f2 0x841ae86f90052 0x4424c8bb3081a 0x248c3c78867079a) (w 0x4a010c01d186a 0xa632b8973047e 0x1cec5d5807f16f5 0x304c60d812d045a)))) (q (q (q (w 0x195c00984830222 0x22a466d403183ca 0xc4222886302f2 0x5c491878f0042) (w 0x4400a86570006 0x1a5c20e4003803a 0xc25c85210052 0xe00c8011002a)) (q (w 0x1e2c02180970cfd 0x416f8039120a 0x72200ac0030022 0x7c2f1886302e2) (w 0x19f40f382c703ca 0x15c18a8a61038e 0x248c3c781810156 0xad45dd80151096))) (q (q (w 0x312c14f8635056e 0x29dc1b488ad1a8a 0x4400e80030cb6 0xe000801d0b76) (w 0x352402688e102b5 0x18a415288971252 0x19f40cb83550096 0x161c6b085110cfe)) (q (w 0x46193801d1766 0xffa00ac1bd0111 0xb9c1c084a5042e 0x1bcc00386a1150e) (w 0x14440a78015199e 0x2ecc61a89051ac2 0xa8455f852b079a 0xa1c5684017803a))))) (q (q (q (q (w 0x19c573884107de 0x1c070847d005e 0x1be40af84150c56 0x30d415080150de6) (w 0x2ecc00e83cd03d2 0x32dc26d8398800f 0x9c0f981e11106 0x65c2c3801d1766)) (q (w 0x98410440158a22 0x1b2c4df804d0212 0x2e4437b8d5b0736 0x139c1c48cdd186a) (w 0x2174424819d1246 0xce418e83cd1766 0x66000801d0006 0xc7400c800d002d))) (q (q (w 0x5e00080030672 0x5c19c819d03ed 0xaaa00cc0030002 0x34433f857d0242) (w 0x1c566833302ea 0x21441508abf1766 0xce400c800d024e 0xc00b852b003a)) (q (w 0x19c42040078002 0x3400e84a111fe 0xeac0d240218002 0x1bbc3a880211a1e) (w 0x8a43e080610f96 0x49c428800702f2 0xf3400c800d157e 0x2ecc00b852b186a)))) (q (q (q (w 0xc19c82a1003a 0xc46f40078002 0x207404f8848802f 0xc18e8007002e) (w 0x1bac2cb81b8802f 0x189c02386a71b02 0x220c06a80dd091a 0x12c0b98275066a)) (q (w 0x19f416f83b10406 0x22440b283550cee 0xc9c33f84df09e2 0x217400e8bb31092) (w 0x1c2958443103a 0xc7200bc003002e 0x1c16f80030022 0x4600b83730f92))) (q (q (w 0x5c00382df0029 0x2d4c4ea89f4802b 0x220c0d081ea8033 0x10ac0d985bf044a) (w 0x21440018bb3004e 0x44003801d064e 0x460008017001a 0xb431482a50bb5)) (q (w 0x79c02e87cb0dee 0x2ecc0bc81411032 0xc9c33f889110a2 0x400e8017001a) (w 0x84008884c8043 0x460008017001a 0xda434b89e1040d 0x9c00a884f063a)))))) (q (q (q (q (q (w 0xb34428801d1766 0x3400380030022 0x42dd8001002e 0x98c34f4001803a) (w 0x3e405886bb04ea 0xbbc1e582a70186 0x6ac6e685f71226 0x16ec5d9861f0bea)) (q (w 0x41cf400386b2 0x36000807a800f 0x4444e98c2d0079 0x460a4894d0ac6) (w 0x323458182011165 0x5e209829c802b 0x1b0200ecc0f0ef1 0x8ac4ea84111606))) (q (q (w 0x11fa010c3c7028a 0x7040fd812f0426 0x43fc402785c6 0x42e587f88053) (w 0xbe1e38734805b 0x12d2018c1b50cf5 0xb6401f86431372 0xa640f68d570562)) (q (w 0x180c03883fd00b6 0x9b43f2834f0c7e 0xe6000801b05c6 0xf600f80750729) (w 0x76c3f2834f0072 0x4171826d0c06 0xc4274039801a 0x259c058403f90a2)))) (q (q (q (w 0x2b7430f80bb098a 0x10601f84e715ca 0x12ac45a81170205 0x19ec26583a10656) (w 0x10410883591166 0xfc27380bf15ba 0x45ad855f0b76 0xc042978950807f)) (q (w 0x187c46485f3002a 0x42bf83591166 0x10623d8022802b 0xd4a021c0550005) (w 0x1de2023c155034e 0x5401f404991a2 0x3ac085401587d2 0x204c3c187690e2a))) (q (q (w 0xfe00083b716b6 0x8ec0244015802a 0x2d6c3cc80eb0e2a 0xe400a88150002) (w 0x139c5e6867a802b 0x4295860301de 0xc023885b0f1a 0x2184404884910ba)) (q (w 0x5601c83e9002a 0x206c09a803112bd 0x1daa018c0010a56 0xf465c80710612) (w 0xd400d81db0f0a 0x9b43f2834f0c06 0x10201cc00105c6 0xea422d8c090d72))))) (q (q (q (q (w 0x1434063829d16c6 0xbfc265867b0462 0x206c41281350b76 0xd4000852b0abe) (w 0xe61f480390002 0x10600080351039 0x20a201cc0150071 0x5401c8047806a)) (q (w 0x24c41f040158002 0x400a801b0a22 0x126449883a48073 0x205201cc0150072) (w 0xe601c80151262 0xb342d3826d0061 0xc600080350932 0x123c33d83371045))) (q (q (w 0xb3430180310b62 0x14ac40d80df08ee 0x540008499006a 0x401c80470072) (w 0x14ec2868016802b 0x20200bcb010a6e 0x172c3fc807b0122 0x1ec4f280318002)) (q (w 0x400a85cb0ff2 0xe45f5880e8073 0x2c3fc807b0062 0x5600080150b96) (w 0xb4a018c0010a7d 0x12ec0804039873a 0x43018038808f 0x212425c834a8073)))) (q (q (q (w 0x206c00d85b10cba 0x1dba024c001006a 0xff413782991872 0x76c01e80710bbe) (w 0x15fc301826d05c6 0x1243c580351036 0x12e00080151096 0x16c41ac865d043d)) (q (w 0xfa4024878b0096 0x206c00a884b10a2 0x1dba024c001006a 0x177c1bf81510306) (w 0x206c136801b0f16 0x24ba025c001006a 0x129c09f81a30076 0xc5418d832b015e))) (q (q (w 0x1a2413b868b0876 0x21441f486030b76 0x157401a881b06b2 0x4075884f0b7e) (w 0x2da405184e08077 0x135c27e867b0bc6 0x5442586030076 0x9da01dc001109e)) (q (w 0x16fc025803b0bbe 0x21540248359109e 0x212c01a881b11ea 0x400a83e910a2) (w 0x12600083448077 0x1712025c00105a9 0x416b404d8002 0x15e00082da80a7)))))))) (q (q (q (q (q (q (q (w 0x39202dc00105a5 0x42e4405d8002 0x18e000860280c3 0xac2032c001055d) (w 0x40ca40678002 0x1b6000819880d3 0x193203dc00111b5 0x4327407f8002)) (q (w 0x21600086508103 0x1b1a043c0010299 0x438a40898002 0x25e000821a8123) (w 0x1d9204cc00107e1 0x43bd409f8002 0x296000877c8147 0x1e82053c0010dc1))) (q (q (w 0x45eb40ab8002 0x2c60008660815b 0x12ca05cc0010f9d 0x40e840c18002) (w 0x32600087e48187 0x1fda068c0010fe5 0x418240d58002 0x366000816e81af)) (q (w 0x88a06ec0010601 0x43df40df8002 0x38e000830281c3 0x20c2072c0010499) (w 0x426a40e98002 0x3ae00080ea81df 0x222a078c00101ed 0x444640f78002)))) (q (q (q (w 0x3ee000826c81f3 0x8a01ac0010069 0x421e40238002 0x40e000818c8203) (w 0x61a045c0010115 0x40ed41078002 0x6e000801a8213 0x3b2086c00106d9)) (q (w 0x40eb40ed8002 0x44e00082a88223 0xe9a08ac0010759 0x41a741178002) (w 0x600080be8243 0x1c409784b913fd 0x3ec0318109007a 0x223c60b8162817f))) (q (q (w 0xc54106818f017e 0xff40f680670096 0x6c084803d00e2 0x15fc00a8063006a) (w 0xf601d82e301f6 0x21aa001c8670005 0x3c40f8003005a 0xd401e8015063a)) (q (w 0x3fc02c83be8007 0x2cc12b402d81d6 0x15fc6c785210782 0x17c00e404b8972) (w 0x3ac04880ff005a 0xd409e88290972 0xd441481ab017a 0x7609e804b0b66))))) (q (q (q (q (w 0x17d448988c903fd 0x58c1ac861f0bee 0x6ac32f8d710012 0x3fc3928c4c8097) (w 0xbc24f870901e6 0x2dc443d85b3078e 0x360202cc0eb08ee 0x24c24984f1150e)) (q (w 0x3d4079849f0e4a 0x28e443d85b3078e 0x11dc0d584bd0456 0xbc38480cc80cf) (w 0x223c2d987af09ea 0x19c5b8805910f6 0xd402581b108ee 0xec01e8003003a))) (q (q (w 0xbc47a8162805f 0xec01a8003003a 0x16cc32e4003807a 0x19f408c8420803b) (w 0x48a017c48b042a 0x4c25380070492 0x3742f185eb10ee 0x22cc46485f30876)) (q (w 0x195c40f83590d12 0x15740728035088a 0x540318865063a 0x9bc55a40078006) (w 0x48406987930286 0xb8c00d80c90072 0x7f2009c03501f6 0x1a2c344831b0656)))) (q (q (q (w 0x308c0f1403984ee 0x29ec13881a301d6 0x21d42dd82770072 0x1b41dd403d86b2) (w 0x12e429089730322 0x16632b84450b7e 0x4c25c83e9007a 0x208a009c003000e)) (q (w 0xd4001801300b2 0xec004800d000e 0x16443c4013800e 0x6c0b3403d872e) (w 0x274400f406791ea 0x24e31e863b01d6 0x17f404a83d708a5 0x72c66140958a46))) (q (q (w 0x24c04380fd0bfe 0x374c21380d7027e 0x18c388806b0bd6 0x23d443c85bf0aba) (w 0x18dc31d83cf01d6 0x2da442f805680d7 0x1ac04a809300da 0x23d443c80630c7a)) (q (w 0x370409d405781d6 0x352c2ff8123010e 0x3942ae80630e22 0x1c4c0e7406b8b7e) (w 0x29d404a859d089a 0x15c03585fd0a46 0x19c2df855d01d6 0x59c01e88f510f2)))))) (q (q (q (q (q (w 0x23d4001803b007a 0x23d44148013000e 0xe00380350026 0x1e3c18a791229) (w 0x4e00188070036 0x1ef4063847b0045 0xbc2788c090416 0x1a2434588c90bea)) (q (w 0x46c05d802b0037 0x12e440883e90abe 0xe5c40a88070b76 0x4c00180151016) (w 0xc40380070afe 0x1c02c880e800f 0x45c00180151016 0x23d440a40078006))) (q (q (w 0xc405800707aa 0x17400f4003802a 0x2ac084801e800f 0x9c00180fb00c6) (w 0x4e001810d01f6 0x18c026829119a1 0xc32d808b00ca 0x139c00b867a802b)) (q (w 0x1e3c0758084802f 0x157c1d8832d002e 0x2c0c5c5865b00c6 0xc0458015191a) (w 0x32f200acbb30026 0x196c03280ab0432 0x4441a88b150006 0xc32d8063009a)))) (q (q (q (w 0x3ac05e4015802a 0x8e00a800c802f 0x19fc13882750135 0xa441c2867d06fe) (w 0x4c03280630abe 0x212013c0030116 0xbcc0e980d30126 0x22407e81cd08fe)) (q (w 0xc74004801700a6 0x364032806305c2 0x5404583730026 0x8c01380030156) (w 0x25a41098424802b 0x21403480f10102 0x18c5248be7039a 0xc32a80d900ca))) (q (q (w 0x206a00ac0150b96 0xb32011c015006a 0xd441188290b62 0x4c00180d90932) (w 0xe1c3c24013802a 0x36c034809900fe 0x3432d80ef014e 0xc03180230026)) (q (w 0xc50f800d802a 0x212009c015103a 0x3432a8063030a 0x206c00981350006) (w 0x19542208691002a 0x344db8003001a 0x32c61d40038006 0x361ac8155034e))))) (q (q (q (q (w 0x1dbc02f88410261 0x1ec048810b01fa 0x201c4fe800d0f16 0x215400183e910a2) (w 0x1bda006c81b1092 0x212a009c997119a 0x3b400f400d801a 0x18fc2ef867e802b)) (q (w 0x196c05381070186 0x323438580128047 0xd440e682250046 0x20ac32d808b009a) (w 0x212400682df1aca 0x107a006c81b1096 0x3f408381f103ea 0xc542f980cf00b6))) (q (q (w 0x1a2434c8b19116a 0x139c262867b0cfe 0x341ac83e900aa 0x2b2009c03f0006) (w 0x2b9c17781e3008a 0xe458c88b50346 0x2d6c262867b0002 0x10c1ac805509ce)) (q (w 0x6009800d07d2 0x26344bc810b0ed1 0xc3c1809101d6 0x103c06286808047) (w 0x2e9c646853b0a26 0x13a40aa84dd0652 0x4c000880d0046 0xc006805507d2)))) (q (q (q (w 0x186c0f880fc8003 0xc542f980cf00b6 0x1a2458c85e3116a 0x139c262867b0cfe) (w 0xfa400680550d32 0x16ec00085a706b2 0xc00089af0002 0x270c39881648003)) (q (w 0x218c43383590027 0xfa4000880b0006 0xc5404b4001801a 0x1de402f8b0a8047) (w 0x244075810b01fa 0x9e0018873075e 0x3f40468037000d 0xa6403b80b5016e))) (q (q (w 0x14ec40984550ef2 0x9e013879909d2 0x1de404880eb0215 0x9c0aa81570f32) (w 0x1cc46eb867e804f 0x1e8c04e85f709ce 0x2a64439887b07d2 0xae001881506b2)) (q (w 0x144c383831b165d 0x1a2c1de87310cfe 0x21ec1f4802b10f2 0x205443983591532) (w 0x2d6c3cc402b8006 0xae0158026805f 0x4dc6b1810f0439 0x234043801f00fa))))))) (q (q (q (q (q (q (w 0x22cc2848011011e 0x2440758073005a 0x1de401581550f32 0x4640a802711a2) (w 0x4040488241003d 0x16e433f831501da 0x16ac43c83bd01d6 0x1a013c00310e6)) (q (w 0x1bc1fe80fd0206 0x204c3bc829900ee 0x16ac43c802707a2 0x21cc00885a70b72) (w 0x4435800d0006 0x1e27488128003 0x1dc07e80cf1359 0x2084058881e8023))) (q (q (w 0x3441480278006 0x21c00a40018002 0x29c07580e30576 0x56089865b009a) (w 0xae32d80651461 0x16c18581070245 0x3b400f805d013e 0x1340538153005b)) (q (w 0x5632d8113002a 0x2e2c33f831b0805 0x2ac4015851309ce 0x22c5d98015191a) (w 0x400682df1aca 0x21c050878e802b 0x1344318113005a 0xae001865b014e)))) (q (q (q (w 0x38c69582bb003d 0x29c02680eb17e2 0x2de43c740378cb6 0xe0c13c8773006e) (w 0x196c02683510056 0x3400080150116 0x1de200ac00d004e 0xebc3cc80070022)) (q (w 0x20a4089802d010e 0x196c053804d10e6 0xdc0e240078006 0xbc001800710e6) (w 0x400a886b1052 0x2c442c4001801a 0x218400688570006 0x3a2000c0350002))) (q (q (w 0x1440004007875e 0x3412d8000801b 0x46011867e801b 0x5600080eb008d) (w 0x1d7c5e780a5003d 0x19fa011cb5b11a2 0x2c5c345402794f2 0x134042835101be)) (q (w 0x194c0308023004e 0x8e31f819f0976 0x8c41080071035 0x5400180290b4e) (w 0x1e01a8001001a 0x212c27a83af0021 0x2c43288630b5a 0x543c7800d0002))))) (q (q (q (q (w 0x412d8003000e 0x2032003c0a90003 0x62006c0030cce 0x1a2c1aa8a4d032e) (w 0x3428885a90ab2 0x12641b1400d9766 0x2d9442740118006 0x144404581ef0a22)) (q (w 0x208a006c00d0022 0x34400866703de 0xb8442a400d8a22 0x3441488150116) (w 0x3332006c0070002 0x22c29b40118376 0x545f7880e802b 0x474273800b0a22))) (q (q (w 0x545f7819a802b 0x1c0008511023a 0x2e2c0ae4007801a 0x53c28881970b0e) (w 0xce2006c00118b2 0x34045880d0b6e 0xc00084991262 0x215400b8cba801b)) (q (w 0x360008499001a 0x208441485b70599 0x424c800d0006 0x24c400a4007800e) (w 0x208a006c001000e 0x2c006881b17de 0xd40008511000e 0x1c0078000800f)))) (q (q (q (w 0x213410f801a8003 0x15fc63486890bee 0xd6443788370a56 0x442c813d10e6) (w 0x2003c003022a 0x2164003886d036e 0x3ac07b40078006 0x2de434587910a12)) (q (w 0xd4400084b90116 0x454001865b009a 0xc42c8007101a 0x362d8865c800f) (w 0x1c00080091099 0x74406400f8006 0x408a82c1031e 0x21cc001800b10da))) (q (q (w 0x1e0018007001e 0x425c80a3009d 0x429580128017 0x212442e8007001f) (w 0x2174007401386b2 0x3840c480f8802b 0xd4413d804d05e6 0xf544248007002a)) (q (w 0x4295800b0026 0x1146ed400b9766 0x78c0ef8913004a 0xe40b482710346) (w 0x2ecc1ac834b0027 0x5600385b700aa 0xfda007c055001d 0x26343da80051322)))))) (q (q (q (q (q (w 0x3c1ad83550df2 0xc02a8827100e 0x14242bf82ac800b 0xbe41a8868b0072) (w 0x196c646804d014e 0x425c80650116 0x425c8015000a 0x2c2db80551766)) (q (w 0x12c0094005800e 0xdcc5d9800106b2 0x1c00585b700aa 0x27d2005c0051092) (w 0x216c0d082051386 0x3c1a880d105e6 0xf540458b030e62 0x209c00288490016))) (q (q (w 0x1c5d980010a56 0x215401880bc800b 0x409e80010972 0x2612002c0050362) (w 0xf0440d810500be 0x10425c80071b1e 0x2e00280350002 0x2c01a813d1051)) (q (w 0x1600080050082 0x30408080b90315 0x9dc17d831501da 0x1a2416785f30856) (w 0x2ecc24c83591192 0x4004885101d6 0x41c5cb400b800a 0x84008842b0186)))) (q (q (q (w 0x2c19c808b104e 0x245d9849910a2 0x2e00280070002 0x54408f82ab01cd) (w 0x23245bc867f06fa 0x21441b983590bbe 0x1424c84350012 0x4e4215400f8002)) (q (w 0xd4427b84e301a2 0x2c0c41380118cfe 0xce404585df16f2 0x2c4288435001e) (w 0x40048bb30932 0x2e1b98005000e 0x1264000803502c5 0x2e002800b001f))) (q (q (w 0xc000800913f9 0x352005c0050016 0x1c1d783c7189a 0x2e41254013800a) (w 0x7a00ac0ed01aa 0x1d4038854305ea 0xbec2ff81bf083e 0x21e2001c0030502)) (q (w 0x19fc26b80030026 0x5418a80870092 0x2c42a80010062 0x215401a8829017a) (w 0x135c00140138016 0xc5404380490cfe 0x21e405e8031002a 0x20a442a80130b56))))) (q (q (q (q (w 0x1c000800b006a 0x28dc20887268007 0x12740d18be502f6 0x145c28a831b015e) (w 0x84430f81690072 0x209c00683591166 0x2e00380050b6e 0xb44420802103a9)) (q (w 0x1be43ab80d500be 0x140038b03104e 0x177c0088b78801b 0x3234581800d086a) (w 0x214400583d50116 0x2424c852b1766 0x16dc41383730002 0x2600280070006))) (q (q (w 0x26004800f0009 0x20c58f8095003d 0x4ec09f810f0246 0x296c04380eb05ea) (w 0x142428a82970492 0xd64000868b0c3e 0x11dc39887af0f32 0x20a400e8879000e)) (q (w 0xc40a8855006a 0x305c0048845000a 0x2401a882910aa 0x1e401980f88017) (w 0x2364032847f05ee 0x1264000826b04f2 0x22dc05e400d8116 0x38c07e800d00e6)))) (q (q (w 0x20a40058855002e 0x240018005006a 0xc0c780008007 0x1457185c08013) (w 0x36b42a7400b800e 0xebc3458509097a 0x141ac800b08ee 0xc32f80010d22)) (q (w 0x1e0a005c0070012 0x12f454e84f50062 0x1c000800b023a 0x45a005c003000a) (w 0x1c005819b15c6 0xb040048003000a 0x10006 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h62 h63 h64 h75 h76 h79 h80 h92 h100 h106 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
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
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2676426 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4050,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1041 u92 92),(R u101 Z1894 101),(R Z2858 u127 127)⟩,⟨Z288,(R u120 Z1215 120),Z2086,(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92),(R u21 Z1458 21),(R (R Z2378 u106 106) u126 126),Z3551⟩,⟨Z904,(R (R Z1630 u64 64) u160 160),Z2600,Z3944⟩⟩,⟨⟨⟨Z35,Z4071,Z35,Z35⟩,(R u85 Z1073 85),(R u101 Z1935 101),(R u120 Z2910 120)⟩,⟨Z372,(R u57 Z1239 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3321⟩,⟨Z678,(R u62 Z1510 62),(R u79 Z2415 79),Z3649⟩,⟨Z936,(R u101 (R u65 Z1698 65) 101),Z2644,Z3984⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4093,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1110 85),(R Z1983 u167 167),(R u121 Z2941 121)⟩,⟨(R u1 Z417 1),Z1294,Z2276,Z3428⟩,⟨(R u79 Z765 79),Z1538,Z2466,Z3773⟩,⟨Z970,Z1765,Z2675,Z4003⟩⟩,⟨⟨⟨Z147,Z4130,Z147,Z147⟩,(R u85 Z1166 85),(R u36 Z2029 36),Z3083⟩,⟨(R Z481 u12 12),Z1352,Z2336,Z3493⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1574 u15 15),Z2545,Z3898⟩,⟨(R (R Z1013 u28 28) u148 148),(R u36 Z1821 36),(R u101 (R u85 Z2746 85) 101),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4055,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1050 21),(R u101 Z1901 101),(R u120 Z2890 120)⟩,⟨(R Z296 u69 69),Z1219,Z2124,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R (R Z639 u5 5) u15 15),(R u85 Z1482 85),Z2382,Z3598⟩,⟨Z921,Z1641,Z2610,Z3948⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4076,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1078 21),(R u101 Z1940 101),(R u57 Z2928 57)⟩,⟨Z385,(R u57 Z1251 57),Z2201,Z3326⟩,⟨Z690,Z1514,(R Z2429 u127 127),Z3668⟩,⟨Z944,(R u36 Z1723 36),Z2649,Z3988⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4114 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1129,(R u101 Z1995 101),(R u121 Z2945 121)⟩,⟨(R u65 Z449 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3446⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R Z1549 u126 126),Z2475,Z3811⟩,⟨Z980,(R u36 Z1774 36),Z2682,Z4008⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4136,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1170 85),(R u120 Z2047 120),Z3099⟩,⟨(R u76 Z496 76),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2342,Z3501⟩,⟨(R u85 (R u65 Z862 65) 85),(R u79 Z1585 79),Z2560,Z3902⟩,⟨Z1018,(R (R (R u36 Z1840 36) u44 44) u164 164),(R Z2776 u56 56),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4059,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1060 85),(R u37 Z1907 37),(R u120 Z2900 120)⟩,⟨(R u79 Z335 79),(R u120 Z1223 120),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z3307 120)⟩,⟨(R u79 Z648 79),(R u85 Z1493 85),(R u63 Z2388 63),Z3610⟩,⟨Z925,(R (R Z1657 u80 80) u92 92),(R (R Z2618 u59 59) u179 179),Z3953⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4084,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1085 21),(R u37 Z1959 37),(R u121 Z2932 121)⟩,⟨(R Z401 u80 80),(R u121 Z1268 121),(R Z2220 u75 75),Z3412⟩,⟨Z704,(R u62 Z1518 62),Z2444,Z3701⟩,⟨Z955,(R u36 Z1727 36),Z2656,(R Z3995 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4118 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1140 21),(R u101 Z2000 101),(R u121 Z3027 121)⟩,⟨Z465,Z1334,(R u101 Z2320 101),Z3470⟩,⟨Z791,Z1553,(R Z2485 u80 80),Z3820⟩,⟨Z984,Z1791,(R u120 Z2691 120),Z4018⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4143,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1187,(R u120 Z2057 120),(R Z3103 u92 92)⟩,⟨(R Z510 u106 106),Z1378,(R u62 Z2346 62),Z3519⟩,⟨Z883,(R Z1601 u127 127),(R (R Z2567 u58 58) u178 178),Z3908⟩,⟨Z1027,(R u37 Z1873 37),(R Z2804 u126 126),(R Z4039 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4066,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1065 85),(R u37 Z1913 37),(R u120 Z2906 120)⟩,⟨(R Z349 u69 69),(R u120 Z1227 120),Z2170,(R (R Z3313 u126 126) u127 127)⟩,⟨(R Z669 u69 69),Z1503,(R Z2404 u15 15),Z3639⟩,⟨Z929,(R u37 (R u1 Z1672 1) 37),Z2639,Z3958⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4088,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R u121 Z2936 121)⟩,⟨Z406,(R u121 Z1280 121),(R u76 Z2256 76),Z3420⟩,⟨(R Z719 u80 80),Z1527,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3756⟩,⟨Z962,Z1737,(R u36 Z2663 36),Z3999⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4125,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1144 21),Z2020,(R u121 Z3040 121)⟩,⟨Z477,(R Z1338 u92 92),Z2330,Z3475⟩,⟨(R (R Z798 u12 12) u15 15),(R u63 Z1560 63),(R u57 Z2490 57),Z3854⟩,⟨Z990,Z1811,(R u37 (R u21 Z2719 21) 37),(R Z4023 u106 106)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4151,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1199,(R u57 Z2070 57),(R u62 Z3178 62)⟩,⟨(R (R Z534 u12 12) u15 15),(R (R Z1391 u75 75) u92 92),Z2351,Z3525⟩,⟨Z898,Z1614,Z2591,Z3915⟩,⟨(R Z1036 u92 92),(R u101 Z1889 101),(R u63 Z2826 63),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4051,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1044 21),(R u101 Z1895 101),(R u120 Z2887 120)⟩,⟨Z290,Z1216,(R u121 Z2102 121),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R u76 (R Z615 u75 75) 76) u92 92),(R (R Z1470 u61 61) u157 157),(R Z2379 u126 126),Z3557⟩,⟨Z906,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2601,Z3945⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4072,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1936 101),(R u120 Z2911 120)⟩,⟨Z373,(R u57 Z1242 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3322⟩,⟨Z683,Z1511,(R u79 Z2417 79),Z3661⟩,⟨Z941,(R u101 (R u65 Z1703 65) 101),Z2645,Z3985⟩⟩,⟨⟨⟨Z88,Z4094,Z88,Z88⟩,(R u85 Z1111 85),(R u101 Z1985 101),(R u121 Z2942 121)⟩,⟨(R u1 Z420 1),Z1296,(R u37 Z2278 37),Z3430⟩,⟨(R u79 Z766 79),Z1540,Z2467,Z3774⟩,⟨Z971,(R u36 Z1770 36),Z2677,Z4004⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4133,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1167 85),(R Z2035 u56 56),Z3084⟩,⟨(R u76 Z486 76),Z1353,(R u62 Z2339 62),Z3495⟩,⟨(R u21 (R u1 Z842 1) 21),Z1580,Z2547,Z3899⟩,⟨(R (R Z1014 u28 28) u148 148),(R u36 Z1822 36),Z2753,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4056,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1052 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2893 120)⟩,⟨(R Z298 u69 69),Z1220,Z2126,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R (R Z640 u5 5) u15 15),(R u85 Z1487 85),Z2383,Z3604⟩,⟨Z922,(R (R Z1653 u80 80) u92 92),Z2613,(R Z3950 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4081 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1080 21),(R u101 Z1941 101),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z386,(R u57 Z1254 57),Z2217,Z3327⟩,⟨(R Z697 u142 142),(R u62 Z1515 62),Z2435,Z3670⟩,⟨Z945,(R u36 Z1724 36),(R u36 Z2650 36),Z3990⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4115 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1130 21),(R u101 Z1996 101),(R u121 Z2974 121)⟩,⟨(R u65 Z450 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2307 101),Z3447⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R Z1550 u126 126),Z2482,Z3816⟩,⟨Z981,(R u36 Z1775 36),(R u120 Z2684 120),Z4011⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4138,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1171 85),(R u120 Z2051 120),(R Z3100 u92 92)⟩,⟨(R u76 Z497 76),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u62 Z2343 62),Z3505⟩,⟨(R u85 (R u65 Z868 65) 85),(R u79 Z1587 79),(R (R Z2562 u58 58) u178 178),Z3903⟩,⟨Z1021,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2791 120),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4060,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1061 85),(R u37 Z1908 37),(R u120 Z2902 120)⟩,⟨(R u79 Z343 79),(R u120 Z1224 120),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z3308 120)⟩,⟨Z650,Z1496,(R u63 Z2390 63),Z3612⟩,⟨Z926,(R (R Z1658 u80 80) u92 92),(R (R Z2619 u59 59) u179 179),Z3954⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4085,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1103 85),(R u37 Z1960 37),(R u121 Z2933 121)⟩,⟨(R Z403 u80 80),(R u121 Z1271 121),(R Z2221 u75 75),Z3415⟩,⟨Z705,(R u62 Z1519 62),Z2450,Z3703⟩,⟨Z956,(R u36 Z1728 36),(R u36 Z2657 36),(R Z3996 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4119 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1141 21),Z2009,(R u121 Z3028 121)⟩,⟨Z466,(R Z1335 u92 92),(R u101 Z2322 101),Z3471⟩,⟨Z792,Z1554,(R Z2486 u80 80),Z3823⟩,⟨Z985,Z1808,Z2700,Z4019⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4145,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1188,(R Z2059 u100 100),(R Z3104 u92 92)⟩,⟨Z528,(R (R Z1388 u75 75) u92 92),Z2347,Z3521⟩,⟨Z894,Z1606,Z2588,Z3909⟩,⟨Z1028,(R u37 Z1875 37),Z2806,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4068 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1066 85),(R u101 Z1932 101),(R u120 Z2907 120)⟩,⟨Z353,(R u120 Z1228 120),Z2183,Z3317⟩,⟨Z671,(R u62 Z1504 62),Z2409,Z3644⟩,⟨Z930,(R u37 (R u1 Z1677 1) 37),Z2641,Z3981⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4089,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1107 85),(R u37 Z1972 37),(R u121 Z2937 121)⟩,⟨(R u1 Z408 1),Z1282,(R u76 Z2259 76),Z3424⟩,⟨(R Z720 u80 80),Z1529,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3765⟩,⟨Z967,Z1757,(R u36 Z2667 36),Z4000⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4126,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1154 u151 151),(R u36 Z2022 36),(R u121 Z3041 121)⟩,⟨Z478,Z1339,(R u62 Z2332 62),Z3488⟩,⟨(R (R Z799 u12 12) u15 15),(R u63 Z1562 63),Z2511,Z3866⟩,⟨Z992,(R Z1812 u100 100),(R u101 (R u85 Z2736 85) 101),Z4024⟩⟩,⟨⟨⟨Z247,Z4156,Z247,Z247⟩,(R Z1205 u56 56),(R u57 Z2074 57),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u76 Z606 76),(R (R Z1392 u75 75) u92 92),Z2359,Z3545⟩,⟨Z899,Z1620,Z2592,Z3941⟩,⟨(R Z1037 u92 92),(R u101 Z1890 101),(R Z2829 u56 56),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4052,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1045 21),(R u101 Z1896 101),(R u120 Z2888 120)⟩,⟨Z291,(R u120 Z1217 120),(R u121 Z2106 121),(R u63 Z3231 63)⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92),(R u85 Z1475 85),(R (R Z2380 u106 106) u126 126),Z3559⟩,⟨Z908,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2606,Z3946⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4073,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,(R u101 Z1937 101),(R u57 Z2926 57)⟩,⟨(R Z375 u136 136),(R u57 Z1245 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3323⟩,⟨Z684,Z1512,(R u79 Z2421 79),Z3663⟩,⟨Z942,(R u101 (R u65 Z1704 65) 101),Z2646,Z3986⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4097,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1112 85),(R u101 Z1986 101),(R u121 Z2943 121)⟩,⟨(R u65 Z437 65),Z1305,(R u37 Z2287 37),Z3441⟩,⟨(R u79 Z770 79),Z1543,Z2472,Z3794⟩,⟨Z972,(R u36 Z1771 36),(R u120 Z2678 120),Z4006⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4134,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1168 85),(R u120 Z2045 120),Z3090⟩,⟨(R u76 Z488 76),Z1355,Z2340,Z3496⟩,⟨(R u21 (R u1 Z847 1) 21),(R u79 Z1582 79),Z2548,Z3900⟩,⟨(R (R Z1015 u28 28) u148 148),(R u36 Z1831 36),(R u62 Z2770 62),Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4057,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1057 21),Z1905,(R u120 Z2894 120)⟩,⟨(R u79 Z331 79),(R u120 Z1221 120),Z2135,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u79 Z645 79),(R u85 Z1488 85),(R u63 Z2385 63),Z3606⟩,⟨Z923,(R (R Z1655 u80 80) u92 92),(R (R Z2615 u59 59) u179 179),Z3951⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4082 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1081 21),Z1957,(R u121 Z2930 121)⟩,⟨Z389,Z1256,(R Z2218 u75 75),Z3328⟩,⟨Z702,(R u62 Z1516 62),Z2437,Z3689⟩,⟨Z946,(R u36 Z1725 36),Z2651,Z3991⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4116 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1131 21),(R u101 Z1997 101),(R u121 Z2976 121)⟩,⟨(R Z455 u75 75),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3449⟩,⟨(R (R u79 Z774 79) u80 80),(R Z1551 u126 126),(R Z2483 u80 80),Z3817⟩,⟨Z982,Z1782,(R u120 Z2686 120),Z4012⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4141,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1180,Z2052,(R Z3101 u92 92)⟩,⟨(R u76 Z499 76),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2344,Z3506⟩,⟨(R u85 (R u65 Z873 65) 85),(R u79 Z1591 79),(R (R Z2563 u58 58) u178 178),Z3905⟩,⟨Z1022,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u120 Z2792 120),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4062,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1062 85),(R u37 Z1910 37),(R u120 Z2903 120)⟩,⟨(R u79 Z344 79),Z1225,(R (R Z2142 u58 58) u170 170),Z3309⟩,⟨(R u79 Z656 79),Z1500,(R u63 Z2394 63),Z3613⟩,⟨Z927,Z1659,Z2630,Z3955⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4086,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1104 85),(R u37 Z1961 37),(R u121 Z2934 121)⟩,⟨(R Z404 u80 80),(R u121 Z1274 121),(R Z2222 u75 75),Z3417⟩,⟨Z714,(R u62 Z1520 62),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3742⟩,⟨Z957,Z1729,(R u36 Z2661 36),Z3997⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4121 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1142 21),Z2011,(R u121 Z3029 121)⟩,⟨Z469,(R Z1336 u92 92),Z2325,Z3472⟩,⟨Z793,(R u63 Z1557 63),(R Z2487 u80 80),Z3824⟩,⟨Z988,Z1809,(R u37 (R u21 Z2710 21) 37),Z4020⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4148,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1193,Z2064,(R u121 Z3150 121)⟩,⟨Z532,(R Z1389 u92 92),(R u62 Z2348 62),Z3522⟩,⟨Z896,Z1608,Z2589,Z3911⟩,⟨Z1031,(R u37 Z1879 37),(R u63 Z2823 63),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4069,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1068 85),(R u101 Z1933 101),(R u120 Z2908 120)⟩,⟨Z370,Z1229,Z2188,Z3318⟩,⟨Z674,Z1506,(R u79 Z2412 79),Z3645⟩,⟨Z932,(R u37 (R u1 Z1678 1) 37),Z2642,Z3982⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4090,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1108 85),(R u37 Z1973 37),(R u121 Z2938 121)⟩,⟨(R u1 Z414 1),Z1288,(R u76 Z2268 76),Z3425⟩,⟨Z722,Z1532,Z2462,Z3767⟩,⟨Z968,(R (R Z1760 u100 100) u106 106),(R Z2669 u56 56),Z4001⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4127,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1156 85),(R u36 Z2024 36),(R Z3050 u127 127)⟩,⟨Z479,(R Z1340 u92 92),Z2333,Z3489⟩,⟨(R (R Z800 u12 12) u15 15),(R u63 Z1566 63),(R u121 Z2516 121),Z3868⟩,⟨Z995,(R Z1813 u100 100),(R u101 (R u85 Z2742 85) 101),Z4025⟩⟩,⟨⟨⟨Z284,Z4157,Z284,Z284⟩,(R Z1206 u56 56),(R u57 Z2076 57),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92),(R Z1393 u75 75),Z2370,Z3548⟩,⟨Z901,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2593,Z3942⟩,⟨(R Z1039 u92 92),(R u101 Z1891 101),(R u120 Z2838 120),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4054 u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1046 21),(R u101 Z1898 101),(R u120 Z2889 120)⟩,⟨Z293,(R u120 Z1218 120),(R Z2112 u106 106),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R u85 Z1481 85),(R (R Z2381 u106 106) u126 126),Z3560⟩,⟨Z920,Z1634,Z2607,Z3947⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4074,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1077 21),(R u101 Z1938 101),(R u57 Z2927 57)⟩,⟨Z383,(R u57 Z1248 57),Z2198,Z3325⟩,⟨Z687,(R u62 Z1513 62),(R u79 Z2426 79),Z3665⟩,⟨Z943,Z1712,Z2647,Z3987⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4098,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1128,(R u101 Z1988 101),(R u121 Z2944 121)⟩,⟨(R u65 Z441 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2299 u61 61) u173 173),Z3443⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R Z1548 u126 126),Z2473,Z3810⟩,⟨Z979,(R u36 Z1773 36),(R u120 Z2680 120),Z4007⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4135,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1169 85),Z2046,Z3095⟩,⟨Z491,Z1358,(R u62 Z2341 62),Z3500⟩,⟨(R u21 (R u1 Z849 1) 21),Z1584,Z2551,Z3901⟩,⟨Z1016,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u62 Z2771 62),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4058,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1906 37),(R u120 Z2899 120)⟩,⟨(R u79 Z334 79),Z1222,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨(R u79 Z647 79),(R u85 Z1490 85),Z2387,Z3608⟩,⟨Z924,(R Z1656 u80 80),(R (R Z2616 u59 59) u179 179),Z3952⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4083,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1083 21),Z1958,(R u121 Z2931 121)⟩,⟨(R Z400 u80 80),(R u121 Z1265 121),(R Z2219 u75 75),Z3352⟩,⟨Z703,Z1517,Z2439,Z3690⟩,⟨Z954,(R u36 Z1726 36),(R u36 Z2655 36),Z3992⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4117 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1133 21),(R u101 Z1999 101),(R u121 Z2981 121)⟩,⟨Z459,Z1322,(R u101 Z2317 101),Z3469⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R Z1552 u126 126),(R Z2484 u80 80),Z3818⟩,⟨Z983,Z1785,Z2688,Z4017⟩⟩,⟨⟨⟨Z173,Z4142,Z173,Z173⟩,Z1182,(R u120 Z2053 120),(R Z3102 u92 92)⟩,⟨Z502,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u62 Z2345 62),Z3517⟩,⟨(R u85 (R u65 Z875 65) 85),(R u79 Z1596 79),(R (R Z2565 u58 58) u178 178),(R Z3907 u106 106)⟩,⟨Z1025,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2798,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4065,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1064 85),(R u37 Z1911 37),(R u120 Z2904 120)⟩,⟨(R u79 Z346 79),(R u120 Z1226 120),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z3310 120)⟩,⟨(R u79 Z657 79),Z1501,(R u63 Z2399 63),Z3635⟩,⟨Z928,(R u37 (R u1 Z1666 1) 37),Z2636,Z3956⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4087,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1105 85),(R u37 Z1969 37),(R u121 Z2935 121)⟩,⟨(R Z405 u80 80),(R u121 Z1277 121),Z2255,Z3418⟩,⟨(R Z718 u80 80),Z1521,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3752⟩,⟨Z959,Z1732,Z2662,Z3998⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4124,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1143 21),(R u36 Z2016 36),(R u121 Z3039 121)⟩,⟨Z476,(R Z1337 u92 92),Z2329,Z3473⟩,⟨Z797,Z1558,Z2488,Z3825⟩,⟨Z989,Z1810,(R u37 (R u21 Z2716 21) 37),Z4021⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4149,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1196,(R u57 Z2067 57),(R (R Z3155 u126 126) u127 127)⟩,⟨(R (R Z533 u12 12) u15 15),(R (R Z1390 u75 75) u92 92),(R u62 Z2349 62),Z3524⟩,⟨Z897,Z1609,Z2590,Z3913⟩,⟨Z1034,(R u37 (R Z1888 u5 5) 37),(R u63 Z2824 63),Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4070,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1069 85),(R u101 Z1934 101),(R u120 Z2909 120)⟩,⟨Z371,Z1235,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3319⟩,⟨Z675,(R u62 Z1507 62),Z2413,Z3647⟩,⟨Z934,(R u101 (R u65 Z1692 65) 101),Z2643,Z3983⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4092,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1109 85),(R u37 Z1974 37),(R u121 Z2940 121)⟩,⟨(R u1 Z415 1),Z1293,(R (R Z2270 u100 100) u106 106),Z3427⟩,⟨(R Z723 u80 80),Z1537,Z2464,Z3769⟩,⟨Z969,(R (R Z1762 u100 100) u106 106),(R u120 Z2674 120),Z4002⟩⟩,⟨⟨⟨Z141,Z4128,Z141,Z141⟩,(R u85 Z1157 85),Z2026,Z3052⟩,⟨(R Z480 u12 12),Z1341,(R u62 Z2335 62),Z3491⟩,⟨Z830,(R u63 Z1571 63),Z2541,Z3896⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z1814 u100 100),(R u101 (R u85 Z2745 85) 101),Z4026⟩⟩,⟨⟨Z287,Z1213,(R u57 Z2080 57),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R (R u76 (R Z613 u75 75) 76) u80 80),(R u21 Z1449 21),(R (R Z2376 u106 106) u126 126),Z3550⟩,⟨Z903,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2594,Z3943⟩,⟨(R Z1040 u92 92),(R u101 Z1892 101),(R u120 Z2839 120),Z4047⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
