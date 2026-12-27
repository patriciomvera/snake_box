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
private def s2654356 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906250925) (lf 15101206673) (lf 17248821441)) (node (lf 918828891648401540) (lf 270245118056103956) (lf 6510321741) (lf 3342691)) (node (lf 1286173) (lf 35738356211759) (lf 9003074083391570215076) (lf 100066832859176)) (node (lf 56627600613383) (lf 43985163288584) (lf 17248919761) (lf 136354475212896))) (node (node (lf 1089541) (lf 12819226791) (lf 990910679371776148) (lf 3326229)) (node (lf 936845489248256136) (lf 104465887019174) (lf 53332690001999) (lf 105562780467216)) (node (lf 12819062927) (lf 35738356162593) (lf 9076843046387410583718) (lf 123157382692916)) (node (lf 8486322024707362447522) (lf 1053962173398220994) (lf 2007267) (lf 8486322024707362447522))) (node (node (lf 1543577607) (lf 11879702697) (lf 999917878962176198) (lf 3195179)) (node (lf 1220755) (lf 9224227824150620029082) (lf 53332690051105) (lf 117658213859356)) (node (lf 319523) (lf 581699) (lf 16712016103) (lf 12885450816)) (node (lf 128104984289447) (lf 15906480269) (lf 16443547829) (lf 128104984289447))) (node (node (lf 2751602697) (lf 3557187603) (lf 6376104027) (lf 3195211)) (node (lf 1252030384766599174) (lf 4094074909) (lf 6913040483) (lf 1335363)) (node (lf 125905692598437) (lf 1630279) (lf 7315693645) (lf 15436636262)) (node (lf 1925293) (lf 16040714439) (lf 1153058410315186392) (lf 1925293)))) (node (node (node (lf 548871) (lf 12684992653) (lf 5839151123) (lf 3195139)) (node (lf 13892722831) (lf 1098981675319574692) (lf 12839366271999406604316) (lf 3211631)) (node (lf 33537319477269) (lf 4228309039) (lf 56631493189671) (lf 117659019165736)) (node (lf 88859811084653856798556166) (lf 647245) (lf 1153052362330144976) (lf 15435915366))) (node (node (lf 2483200005) (lf 16040583343) (lf 1098999269854576788) (lf 3211553)) (node (lf 5570207763) (lf 135252682399910) (lf 6376054863) (lf 123154966773776)) (node (lf 14899429518) (lf 35738289045536) (lf 66527500755045) (lf 15772057652)) (node (lf 26940786663461) (lf 7315529805) (lf 2023651) (lf 26940786663461))) (node (node (lf 4764917767) (lf 106114751766697) (lf 1108007568553951430) (lf 3326251)) (node (lf 10537312389) (lf 4362575931) (lf 53332488618016) (lf 10469859356)) (node (lf 1368227) (lf 1630403) (lf 136904835899561) (lf 125357211287616)) (node (lf 128104447385737) (lf 6376005711) (lf 16712130743) (lf 128104447385737))) (node (node (lf 9731907717) (lf 12550840499) (lf 423388948615282714) (lf 3342667)) (node (lf 1769620) (lf 106115557187741) (lf 59930162520101) (lf 15033172003)) (node (lf 99517413499013) (lf 6912794631) (lf 15906676909) (lf 16643981379)) (node (lf 1532067) (lf 8781650092566125265038) (lf 7315628093) (lf 1532067)))) (node (node (node (lf 1335429) (lf 3288719399) (lf 1794259) (lf 3293443)) (node (lf 927837190414786694) (lf 1098981675319459988) (lf 15101305037) (lf 3252619)) (node (lf 103914386186381) (lf 106115691372719) (lf 468430992672604198) (lf 11275165736)) (node (lf 127005338443943) (lf 1679555) (lf 1153052362061512880) (lf 16644923512))) (node (node (lf 11074084997) (lf 35737416622121) (lf 47834326425623) (lf 3195173)) (node (lf 14161191059) (lf 4094124059) (lf 123710025162959) (lf 10469269532)) (node (lf 35736342732817) (lf 141300197744817) (lf 66527500754985) (lf 13087719478)) (node (lf 468400752277372964) (lf 14027432133) (lf 1859795) (lf 468400752277372964))) (node (node (lf 11208351879) (lf 11879686289) (lf 136904298930391) (lf 3211583)) (node (lf 1220741) (lf 35738221977645) (lf 141302345441489) (lf 11275624488)) (node (lf 29140078370853) (lf 6778626117) (lf 893035) (lf 136352327729216)) (node (lf 1044931881915957384) (lf 7449862223) (lf 2039929) (lf 1044931881915957384))) (node (node (lf 86321394720901) (lf 12550824083) (lf 14967070931) (lf 3277139)) (node (lf 10537361555) (lf 106115557073053) (lf 486445941139456036) (lf 15435874339)) (node (lf 6641602578041397330052) (lf 98531217821735768159698950) (lf 7449927759) (lf 126458199326806)) (node (lf 3288703013) (lf 53331750395921) (lf 7248511036) (lf 3288703013)))) (node (node (node (lf 1597575) (lf 7449468967) (lf 14698569875) (lf 3178773)) (node (lf 97316511015049) (lf 34088551858214) (lf 1008927827197264028) (lf 10939924496)) (node (lf 990878240020267148) (lf 12819292335) (lf 131407143297191) (lf 105565196386356)) (node (lf 127005875364007) (lf 1794255) (lf 679987) (lf 127005875364007))) (node (node (lf 11074183301) (lf 35737416572945) (lf 47834259308566) (lf 3227943)) (node (lf 29139004465157) (lf 12685107355) (lf 14967038159) (lf 100066027552796)) (node (lf 1297071879269613584) (lf 140750441922736) (lf 7047258153) (lf 126456051843126)) (node (lf 468400752277356552) (lf 15906480325) (lf 16712114405) (lf 468400752277356552))) (node (node (lf 1122313) (lf 7084346957107568115856) (lf 1843417) (lf 3293509)) (node (lf 12147990677) (lf 4362575917) (lf 1153045214564942032) (lf 12215148598)) (node (lf 55528894341157) (lf 15369609413) (lf 1958123) (lf 15033983072)) (node (lf 10994736881380318609442) (lf 14966989007) (lf 9445854497302812360920) (lf 10994736881380318609442))) (node (node (lf 112711552868493) (lf 33538661720085) (lf 1810525) (lf 3211615)) (node (lf 120407060603027) (lf 851282596235411612) (lf 9003074085041039229124) (lf 1925283)) (node (lf 30239724216359) (lf 127008023044231) (lf 16040911023) (lf 125359358771296)) (node (lf 7315234853) (lf 123709085573265) (lf 770110) (lf 7315234853))))) (node (node (node (node (lf 155653) (lf 12684992677) (lf 1008921229322190992) (lf 141303889002688)) (node (lf 918828892453707908) (lf 32988905898004) (lf 53332555702301) (lf 3178861)) (node (lf 33537319477275) (lf 4362592311) (lf 9003074085041038983332) (lf 105564391079976)) (node (lf 56628540203047) (lf 57179302821896) (lf 17248919729) (lf 126459138850916))) (node (node (lf 1409359877) (lf 11745419407) (lf 1098999269854691476) (lf 3211543)) (node (lf 936845489248239752) (lf 1107989974220161190) (lf 6510338135) (lf 9664225296)) (node (lf 14966546575) (lf 35738289143856) (lf 9076870068535266164902) (lf 125356405981236)) (node (lf 8486285992611741450374) (lf 1679437) (lf 2007251) (lf 8486285992611741450374))) (node (node (lf 2617319431) (lf 106114751783057) (lf 1108007568621101266) (lf 3244331)) (node (lf 99516339626131) (lf 1548349) (lf 53332622934096) (lf 123155772080156)) (node (lf 417827) (lf 680003) (lf 15638257833) (lf 13087801408)) (node (lf 128104447402121) (lf 8707854109071898083468) (lf 2007221) (lf 128104447402121))) (node (node (lf 9740061023700435124228) (lf 3959873587) (lf 6241869907) (lf 3244363)) (node (lf 1252047976952643590) (lf 4094009373) (lf 106993846205060452603936802) (lf 1597603)) (node (lf 99517145063557) (lf 5839118407) (lf 7315693613) (lf 1925187)) (node (lf 1433763) (lf 13893165199) (lf 1153058410180968664) (lf 1433763)))) (node (node (node (lf 9518817198302440767492) (lf 15906349229) (lf 6107586579) (lf 3227907)) (node (lf 11745222791) (lf 1098981675319574676) (lf 15101305051) (lf 3285391)) (node (lf 51129505521685) (lf 11732417495893935570990) (lf 61029808136231) (lf 123156577386536)) (node (lf 88859811120685952352403462) (lf 745551) (lf 1153052362330144944) (lf 15772467302))) (node (node (lf 4630683653) (lf 16040452239) (lf 1761367) (lf 3293473)) (node (lf 3422740499) (lf 1107989974220161190) (lf 12913153249393756520526) (lf 126453501706256)) (node (lf 14899724442) (lf 35738154827808) (lf 7047274597) (lf 136351522422836)) (node (lf 22542605918217) (lf 6241755205) (lf 2023635) (lf 22542605918217))) (node (node (lf 4765048839) (lf 11879686313) (lf 15101272279) (lf 3178801)) (node (lf 12147990677) (lf 33539064504349) (lf 123710025212113) (lf 15771861020)) (node (lf 1466531) (lf 1728707) (lf 16712016041) (lf 126456722931776)) (node (lf 792726454291169416) (lf 7449747535) (lf 16577781975) (lf 792726454291169416))) (node (node (lf 11342520453) (lf 12148170899) (lf 14967087323) (lf 3178833)) (node (lf 14496727176) (lf 103916399665309) (lf 59930430971941) (lf 15033720928)) (node (lf 125906229502117) (lf 56630687948871) (lf 15906480301) (lf 16644595832)) (node (lf 1925307) (lf 1712209) (lf 884828) (lf 1925307)))) (node (node (node (lf 1597573) (lf 4228259887) (lf 1728659) (lf 3326211)) (node (lf 1187857) (lf 1499191) (lf 15101304989) (lf 3187075)) (node (lf 121506572181645) (lf 12953575607) (lf 495453140528185382) (lf 15771959336)) (node (lf 100616656707719) (lf 1794253) (lf 1153051262549885104) (lf 100616656707719))) (node (node (lf 13221568645) (lf 35737416605737) (lf 52232641372183) (lf 3227941)) (node (lf 945853788618653843) (lf 279256166205636634) (lf 15101321431) (lf 10940022812)) (node (lf 53328528777233) (lf 106115624304816) (lf 7047274537) (lf 117659958689846)) (node (lf 3837138962656239321096) (lf 14832771277) (lf 1859763) (lf 3837138962656239321096))) (node (node (lf 13355835527) (lf 12953460905) (lf 15101272279) (lf 3350935)) (node (lf 1482901) (lf 35738221977629) (lf 9445746397716005191888) (lf 12080021539)) (node (lf 29139809902597) (lf 5167947781) (lf 909419) (lf 14362001475)) (node (lf 1044931881915941000) (lf 7449731087) (lf 141303956299993) (lf 1044931881915941000))) (node (node (lf 112709673787525) (lf 1482805) (lf 16846151899) (lf 3293523)) (node (lf 12550643867) (lf 103915996946589) (lf 468429893160960036) (lf 15436374118)) (node (lf 8412490009117514285188) (lf 127008023109831) (lf 7449927727) (lf 14362173526)) (node (lf 4094042157) (lf 6510223377) (lf 7449862207) (lf 4094042157)))) (node (node (node (lf 1335443) (lf 7449600047) (lf 14832836805) (lf 3227925)) (node (lf 114908697043081) (lf 34088551858198) (lf 1826911) (lf 92368640737296)) (node (lf 990895282651873428) (lf 864796144299327662) (lf 9076870068535266394310) (lf 12080144436)) (node (lf 127005338427527) (lf 1925327) (lf 6577340466) (lf 127005338427527))) (node (node (lf 13221666949) (lf 11215841098488869093392) (lf 51682885550102) (lf 3309863)) (node (lf 1243008891726479364) (lf 12819325107) (lf 1008928926708973774) (lf 105563585773596)) (node (lf 1297089471455658000) (lf 140750441906352) (lf 8121032745) (lf 12214689846)) (node (lf 97318121824421) (lf 13758931085) (lf 2040053) (lf 97318121824421))) (node (node (lf 2751537159) (lf 1466419) (lf 2040025) (lf 3342661)) (node (lf 12147925125) (lf 4362575901) (lf 1153045214564909264) (lf 12885426211)) (node (lf 55528894275589) (lf 13758931077) (lf 1925347) (lf 15301640259)) (node (lf 1433773) (lf 16040730831) (lf 1153058410315284712) (lf 1433773))) (node (node (lf 95118293049477) (lf 32988906012708) (lf 6510321755) (lf 3318163)) (node (lf 12550627475) (lf 1564735) (lf 9003074085041039229092) (lf 16643981347)) (node (lf 56628003282983) (lf 963883583311200390) (lf 131407143362735) (lf 126458870415456)) (node (lf 7315365933) (lf 14027448465) (lf 17249018081) (lf 7315365933))))) (node (node (node (node (lf 548869) (lf 11611185293) (lf 1728595) (lf 3162371)) (node (lf 9731956871) (lf 103915996995749) (lf 6510321693) (lf 3309933)) (node (lf 51129505521691) (lf 4362592303) (lf 1892455) (lf 11274838056)) (node (lf 56628540137479) (lf 57179973926920) (lf 17248886961) (lf 15772450916))) (node (node (lf 2483101701) (lf 16040452263) (lf 1098997070428668052) (lf 3227927)) (node (lf 1204243) (lf 135252682399922) (lf 6510338127) (lf 13087408144)) (node (lf 14966841499) (lf 35738289143840) (lf 9076870067985174806694) (lf 126455917625396)) (node (lf 8486322024707295297670) (lf 5436448837) (lf 2007219) (lf 8486322024707295297670))) (node (node (lf 4764803079) (lf 12953460911) (lf 1108004270019068102) (lf 3260715)) (node (lf 10537312403) (lf 35738222026805) (lf 53332622934048) (lf 125354795368476)) (node (lf 811043) (lf 811075) (lf 16712016101) (lf 117660629778496)) (node (lf 97318121808009) (lf 1695823) (lf 16712130791) (lf 97318121808009))) (node (node (lf 9731907719) (lf 3691405331) (lf 6376087635) (lf 3260747)) (node (lf 1212552) (lf 95507501207548606221221916) (lf 15504023779) (lf 14362001443)) (node (lf 125906229469349) (lf 6912925767) (lf 13429720636300764741676) (lf 1597547)) (node (lf 1532079) (lf 16040845519) (lf 16846119099) (lf 1532079)))) (node (node (node (lf 1106053) (lf 15906218125) (lf 12470404365078690807826) (lf 3252619)) (node (lf 13892706439) (lf 1098977826827436180) (lf 123709890977949) (lf 3309935)) (node (lf 51131384602653) (lf 106115691405495) (lf 495453140528414790) (lf 125355600674856)) (node (lf 100617059377319) (lf 12175328519692063703106) (lf 1071986469257216176) (lf 136354877866086))) (node (node (lf 4630814725) (lf 8781505959783715618958) (lf 52232641470535) (lf 3326241)) (node (lf 10403094675) (lf 1531963) (lf 123710025195735) (lf 15771762704)) (node (lf 122058542629006) (lf 106115691421873) (lf 57731273498665) (lf 105565330604086)) (node (lf 26940786663433) (lf 7315497029) (lf 2023603) (lf 26940786663433))) (node (node (lf 11208302727) (lf 106114751766673) (lf 16711885015) (lf 3309873)) (node (lf 1286293) (lf 4094124085) (lf 141302345490649) (lf 136349911810076)) (node (lf 1859747) (lf 1859779) (lf 1117020816129425576) (lf 12885778496)) (node (lf 1044931881915957412) (lf 6375989319) (lf 16577781943) (lf 1044931881915957412))) (node (node (lf 11342585993) (lf 12550856883) (lf 16846135515) (lf 3162451)) (node (lf 1769608) (lf 106115557138605) (lf 59930162274341) (lf 15301640227)) (node (lf 125905692565637) (lf 56630151012359) (lf 1067481769849749676) (lf 123159664394326)) (node (lf 1053944579064430754) (lf 6510223439) (lf 884796) (lf 1053944579064430754)))) (node (node (node (lf 1204359) (lf 7449485359) (lf 14698602707) (lf 3350935)) (node (lf 44533509398537) (lf 34638307680295) (lf 123709890863261) (lf 3219847)) (node (lf 121508719730829) (lf 12953575599) (lf 135805726957799) (lf 136350717116456)) (node (lf 127005875314855) (lf 1925325) (lf 811091) (lf 127005875314855))) (node (node (lf 11074117765) (lf 26941055115281) (lf 51682885648454) (lf 3309861)) (node (lf 1220629) (lf 12819341499) (lf 15101321423) (lf 92369446043676)) (node (lf 53330676293661) (lf 140750441922748) (lf 8121032805) (lf 123157516910646)) (node (lf 468396903785332744) (lf 15906513101) (lf 1728691) (lf 468396903785332744))) (node (node (lf 13356032135) (lf 11879653521) (lf 16711885015) (lf 3178821)) (node (lf 99516339626117) (lf 4362575925) (lf 1013431976714764496) (lf 12080930868)) (node (lf 55528894308389) (lf 6778560517) (lf 876643) (lf 14362894422)) (node (lf 483373) (lf 4058707078566841466894) (lf 141303956283609) (lf 483373))) (node (node (lf 95118293082253) (lf 33538661834773) (lf 14967070875) (lf 3178845)) (node (lf 14698127515) (lf 864795044787683500) (lf 486445941139210276) (lf 1925155)) (node (lf 8412526040113556504708) (lf 118211393151111) (lf 13503516619794991923246) (lf 15772336214)) (node (lf 7315267629) (lf 12396644407632502292496) (lf 901214) (lf 7315267629)))) (node (node (node (lf 1597587) (lf 11879702695) (lf 14564237461) (lf 3277077)) (node (lf 936828446616682632) (lf 30239925518358) (lf 53332690034775) (lf 98965710602256)) (node (lf 990895282651873420) (lf 1581121) (lf 9076870068535266394278) (lf 13087703092)) (node (lf 127005875298439) (lf 1794243) (lf 2023669) (lf 127005875298439))) (node (node (lf 13221798021) (lf 11215908654132681342992) (lf 122610110881991) (lf 3326247)) (node (lf 10537312403) (lf 12819325083) (lf 1843297) (lf 10469531676)) (node (lf 1335331) (lf 1597507) (lf 15638257893) (lf 15772074038)) (node (lf 92919941079177) (lf 15906611405) (lf 16712114357) (lf 92919941079177))) (node (node (lf 1140924421) (lf 3691421747) (lf 16711950553) (lf 3227975)) (node (lf 47832446984211) (lf 33538661785629) (lf 1153045214430691536) (lf 12886237248)) (node (lf 88255274378863047984037892) (lf 15369543813) (lf 2056427) (lf 15302418532)) (node (lf 1417379) (lf 14027448463) (lf 1153058410315284696) (lf 1417379))) (node (node (lf 112710479093893) (lf 32988906012692) (lf 53332555816989) (lf 3228003)) (node (lf 14698111123) (lf 35738356244535) (lf 8707908163813707907236) (lf 16644333688)) (node (lf 30239321546759) (lf 1035941177349128326) (lf 1076488969238724782) (lf 15033262176)) (node (lf 11879686309) (lf 15101206733) (lf 17249018049) (lf 11879686309))))) (node (node (node (node (lf 155655) (lf 15906218149) (lf 6107619411) (lf 3187075)) (node (lf 11745239183) (lf 846776247694688404) (lf 6241755165) (lf 3342701)) (node (lf 51129237069845) (lf 4228341815) (lf 61029808365607) (lf 13087604776)) (node (lf 88858040197222780681601030) (lf 57179973910536) (lf 15638077617) (lf 136354743648356))) (node (node (lf 4630585349) (lf 12819226767) (lf 1098999269451923604) (lf 3326231)) (node (lf 1543675923) (lf 135252212596902) (lf 6376087639) (lf 117657408552976)) (node (lf 12751945870) (lf 292768064666468384) (lf 1908841) (lf 12080472116)) (node (lf 1384489) (lf 6241787981) (lf 2056439) (lf 1384489))) (node (node (lf 2617434119) (lf 11879702673) (lf 1108007568621101254) (lf 3309867)) (node (lf 12147925139) (lf 35738222026781) (lf 53332622835744) (lf 126454307012636)) (node (lf 1351843) (lf 1614019) (lf 15638241449) (lf 123158187999296)) (node (lf 128104984289445) (lf 5436465223) (lf 16712130775) (lf 128104984289445))) (node (node (lf 11342520455) (lf 12282405043) (lf 6376087579) (lf 3293515)) (node (lf 14496727176) (lf 106115557187765) (lf 1876069) (lf 14362632278)) (node (lf 125905424130181) (lf 5839052807) (lf 15906676941) (lf 1925315)) (node (lf 1925295) (lf 14966972559) (lf 138004414546106) (lf 1925295)))) (node (node (node (lf 1204357) (lf 1433647) (lf 1761491) (lf 3260675)) (node (lf 13892968591) (lf 9002857884217955877012) (lf 14832853149) (lf 3342703)) (node (lf 51131384569877) (lf 12953575611) (lf 495453140528414758) (lf 126455112319016)) (node (lf 96218610196615) (lf 1695949) (lf 1153052362329948336) (lf 16643981419))) (node (node (lf 10000343173) (lf 1450033) (lf 52232641470487) (lf 3178789)) (node (lf 12013707411) (lf 4228358203) (lf 15101321435) (lf 136349106503696)) (node (lf 14899724430) (lf 141300197744829) (lf 8121032807) (lf 12214362166)) (node (lf 216195324652584968) (lf 7315628109) (lf 2056371) (lf 216195324652584968))) (node (node (lf 13355786375) (lf 12953460909) (lf 1777879) (lf 3178813)) (node (lf 12147925125) (lf 4094124061) (lf 141302345474257) (lf 11274616867)) (node (lf 1351717) (lf 1613893) (lf 1925227) (lf 15772155968)) (node (lf 1044928033423917192) (lf 7449731143) (lf 16577650871) (lf 1044928033423917192))) (node (node (lf 756683911430455428) (lf 12282388627) (lf 14832853147) (lf 3227987)) (node (lf 14496727176) (lf 106115557138589) (lf 486445941139456068) (lf 15302156388)) (node (lf 125906229436549) (lf 56630687883271) (lf 1957999) (lf 125358687682646)) (node (lf 1417261) (lf 6510223437) (lf 753724) (lf 1417261)))) (node (node (node (lf 1335431) (lf 4228243495) (lf 14430134419) (lf 3293449)) (node (lf 114908697059469) (lf 34638307581975) (lf 14832738461) (lf 85771570872336)) (node (lf 846763051944411276) (lf 12819325111) (lf 128108608413863) (lf 100067638165556)) (node (lf 127004935774343) (lf 1695939) (lf 811059) (lf 127004935774343))) (node (node (lf 13221601413) (lf 35737416605713) (lf 51682885648406) (lf 3211559)) (node (lf 29139004465171) (lf 12685107379) (lf 14967070935) (lf 98966515908636)) (node (lf 53330676293649) (lf 1153027620231151792) (lf 66527500738601) (lf 125356540198966)) (node (lf 468400752277372936) (lf 14832738501) (lf 9224480056518695862450) (lf 468400752277372936))) (node (node (lf 891803995215036551) (lf 12953460881) (lf 16711950553) (lf 3227973)) (node (lf 10537312389) (lf 35738221912093) (lf 1153045214564942040) (lf 12214255651)) (node (lf 55528088969221) (lf 11953940561512599404548) (lf 1941739) (lf 15033172035)) (node (lf 483375) (lf 14027448519) (lf 141303956185305) (lf 483375))) (node (node (lf 112710479126669) (lf 29140480991253) (lf 9224371956933029675162) (lf 3342685)) (node (lf 102814874558611) (lf 864795044787617948) (lf 128108474179749) (lf 1335403)) (node (lf 1368103) (lf 127007486173319) (lf 16040911055) (lf 136353804124246)) (node (lf 4094009381) (lf 15101206735) (lf 901182) (lf 4094009381)))) (node (node (node (lf 873787397950718084) (lf 12819243183) (lf 1098999269854691524) (lf 3293461)) (node (lf 936845489248256140) (lf 34088551759894) (lf 6510338139) (lf 100065222246416)) (node (lf 990895282651824268) (lf 35738356260897) (lf 8781695141208057757862) (lf 117659824472116)) (node (lf 6715398561535624495238) (lf 1925339) (lf 2056437) (lf 6715398561535624495238))) (node (node (lf 1105927) (lf 106114751783081) (lf 9076798002144061571270) (lf 3162411)) (node (lf 12147925139) (lf 16845889723) (lf 53332690051153) (lf 13087506460)) (node (lf 303139) (lf 565315) (lf 128108608659625) (lf 136351656640566)) (node (lf 97318121824393) (lf 14832738445) (lf 2007269) (lf 97318121824393))) (node (node (lf 2751537157) (lf 3959857203) (lf 1794139) (lf 3162443)) (node (lf 47832446984199) (lf 4094074925) (lf 1859683) (lf 1597475)) (node (lf 99517413531813) (lf 1026932878448541828) (lf 1941613) (lf 15435874371)) (node (lf 1532077) (lf 14966972615) (lf 1121531563521933528) (lf 1532077))) (node (node (lf 112711552966797) (lf 29140413874196) (lf 6241869853) (lf 3309923)) (node (lf 981886983818403986) (lf 4362592315) (lf 9003056068993060733092) (lf 98967321215016)) (node (lf 56628540153895) (lf 57179973926980) (lf 16040960209) (lf 15772418144)) (node (lf 12685025453) (lf 14027432081) (lf 141303956119745) (lf 12685025453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xaa23c9c3650869 0xa42150c2a10b5a 0xa92143c2870b4a 0x81408b429184ce) (w 0xeec04042a98406 0x1e5e177828a8f2b 0x13123ccc3650875 0x1684281479b8902)) (q (w 0x5e414c44fd89fa 0x190c0ae81d90612 0x182c303860d0c5e 0x1472281c00b0c0a) (w 0xe82317c5ad0b66 0x10da3cec4b5095e 0x168c210479f8b32 0x97414d44218852))) (q (q (w 0x11042d584468853 0x111e2ce828a8883 0x1e86137826d01fd 0xc3e187831503d9) (w 0x108a3d1c4e10a19 0x16742f047a581a6 0x1a5433045e18bc6 0x1e9e22c870a8bc7)) (q (w 0x110a3d4c5cf0549 0x170c3d247ab8966 0x5943c281ec8f4b 0x17e23d6c14702be) (w 0x63c0f647af8606 0x1ece31180e08f63 0x38a3dac0d30d6d 0x32c07247b78c46)))) (q (q (q (w 0x1eee12481ec8f73 0x1bfa3dec25d04fd 0x17242ef47bf81a6 0x1f0e069872a8f83) (w 0xe34323867b0ccd 0x17242ee47c583b2 0x31c135828a8f8f 0xf4e1e985f48f93)) (q (w 0x19260ec86150c91 0xa823e5c40f0845 0xa923e6c3130326 0x165c27947cf84de) (w 0x189634886248fa3 0xa9a3dac0cd0f69 0x99c14547d38b4a 0x189a3ebc5c30fab))) (q (q (w 0x7b2313c0e10c2a 0x1dac00f47d983fa 0x94c0e9476b8dfa 0x16d415347db82ca) (w 0x191c0ec47dd8b56 0x1f7e07a81288c8f 0xf7c23583b70741 0x11da3f0c4db09ba)) (q (w 0xce207cc41901f2 0x173c15347e384a6 0x5240a586d90fcb 0x1fa617085ee8fcf) (w 0x97413e47eb890a 0x1fbe24285ee8fdb 0x16323f8c4790bdd 0xc0c14c47f38abe))))) (q (q (q (q (w 0x1fde06480ee8feb 0xf7c3fcc4750975 0x9ea3fdc12f024e 0x128c21a47fd85c2) (w 0xe342f186888fff 0x1eba401c5751003 0xb4c19548058946 0x202609b84c6900f)) (q (w 0x2c32186910c15 0x20362af85ec9017 0x17b2407c25d04f5 0x99c14648118586) (w 0x205612e82989027 0xc6a40bc15509e5 0x20660978129057a 0x2ca309c6150c25))) (q (q (w 0x160c0e9461584d6 0x17aa2c1c16509f6 0x80c0f6481b8abe 0xa44146828b062e) (w 0x5540d8481d84ce 0x208613681ec903f 0x1fd2411c3031029 0x209e12e882582ee)) (q (w 0xcd2414c22f0655 0x159c27c482b861a 0xf5c2b583a0905b 0x15ae1a485910b16) (w 0x15b42c882010b11 0xb5419542018b12 0x20c625b8442905f 0xcec19c82f1061d)))) (q (q (q (w 0x20d629c81b49067 0x182e306860b0015 0xa92306c4030b11 0xed42b648378626) (w 0x17ba1dac58b0b22 0x192434748398586 0x20f61d685ea9077 0xa9241fc22f0651)) (q (w 0x20860a481991042 0x7b2420c2670511 0xbec2fb48438322 0x202e40581d8908b) (w 0x762423c34f09fd 0x198c1c646438c86 0x212617381ec8cc7 0x212e17982eb03d9))) (q (q (w 0x2a426c2030515 0x20ea302c6070c0a 0x17e410d857505fe 0x97414e46078bea) (w 0x20d60aa88349077 0x213e21c85990539 0x1312428c35d09fd 0x169415248538946)) (q (w 0x215e078811a90ab 0x1ffa42cc075013d 0xfcc404485b8b32 0x21761ae84209013) (w 0x16da42fc4a30e11 0x2ca430c41304de 0x2196062886381e2 0x177a433c0690139)))))) (q (q (q (q (q (w 0x177a434c45b0b76 0x1b4050486b88aa 0x21be07a811a90db 0x21c628b85c510d1) (w 0xcaa439c40f0885 0x16407248758472 0xe342f1867890ef 0x19e603888668bc7)) (q (w 0x242433c2b905e9 0xb8435d48798446 0x21f62de85de90f7 0xbda424c2ed1091) (w 0x954436487f8406 0x220622e85e090db 0x1352441c34f0841 0x103c212488587ae))) (q (q (w 0x9fc2cb84f0910f 0x10e42ca850c9113 0x223612283389117 0x1772447c2570671) (w 0x176a448c5bb08ae 0x176e2e285410bf6 0x7b2449c4b1087d 0x7b2174c2e905e2)) (q (w 0x93c19d4895849e 0x9a40b98288912f 0x154153489983be 0x15c42b987c49137) (w 0x227e2ca8510913b 0x68a450c5410bc1 0x13407648a38442 0xa9444d88a2914b)))) (q (q (q (w 0xa3244dc445054e 0x228e06780ef0062 0xba2453c5fb0bc1 0x22a619c833b0622) (w 0x9140f682e91055 0x2122415c8a9049e 0xbb444b48a9848a 0x22ae24d84da912f)) (q (w 0x1e7638e87290f39 0xcd419d824f061d 0x22be25984da915b 0x136a44dc7e71135) (w 0x1372458c3f70962 0x17e224ac3fd092a 0x145c15348b385f6 0xbc07448b5888a))) (q (q (w 0x177a45cc0ed116f 0x17ec45048bb8b72 0xa2c15a887e917b 0x117445e487f851a) (w 0xc341888894917b 0xa8a44ac3350676 0x227c21c48bf8332 0x230e300858a9183)) (q (w 0xa1a160c0f30581 0x46a017c02f0062 0x180419c48c581e6 0x23261b28438918f) (w 0x14823ecc21f0fb1 0x34c21248cb809e 0x16842d9828c919b 0x170c20788cc919f))))) (q (q (q (q (w 0x20e1e0808291a3 0x11021e0c6130015 0x1841c34613895a 0xce4188884891a7) (w 0x88415348d58676 0x143a46bc2670522 0x173445f48d989c2 0x236e2e68290917f)) (q (w 0xa82426c84d0519 0x138428848dd85f6 0x2072470c36511bf 0xd941c1481d91ae) (w 0x2396187833891c7 0x146a473c2930fcd 0xcc21248e989ca 0x167406880ef11d7))) (q (q (w 0xc4c15048ed8b56 0x23c616d86b891df 0x2252479c2db0d8d 0x5ca454c8d51152) (w 0x1e5246ac035040a 0x14443c4795806e 0x23560a388d490f3 0x179a0d0c1490341)) (q (w 0x15642be45e78aba 0xdf61a4837c8afb 0xd7a1bdc34906f5 0x5240cf435f868e) (w 0x6960a481a4833f 0x15b20d1c1490345 0x51c0b9456d8aae 0x5c60a3817082e7)))) (q (q (q (w 0x21020bac14702e9 0x16f440948f58b7a 0x234622788d09027 0x1e5a3ecc1470fb1) (w 0x15442b247978196 0x111e2d684468acb 0x62a0c3c141030d 0x5040c4418b8282)) (q (w 0x10361a1840c8313 0xdc21abc33f06ad 0x154c2ba43718682 0x138e2aa84e28aeb) (w 0xa920aec13f02b9 0x16fc42848f78b92 0x21562e4885490a3 0x2382466c5c31199))) (q (q (w 0xd1c3f048e18a56 0x20862e688208fc3 0x22622b5c1e10ad5 0x12a41e9489983d2) (w 0x22d62e588b487a7 0x160a44ec5531139 0xa4c44d45838b7a 0x140e09f85029137)) (q (w 0x2a308c6110015 0x183c00546098c12 0x183e31f81d88017 0x76231fc64103b1) (w 0x197c1c641d98c8a 0x1916330838c8c83 0xe3232fc6650719 0x19a41c646618cce))))))) (q (q (q (q (q (q (w 0x1996339840c871b 0x1032333c66f0819 0x19b420646698ce2 0x19b633e84e2881b) (w 0x138a337c68109c5 0x1a4c30744e38cfe 0x190634986408c1f 0x18c2206c6930819)) (q (w 0x1a5430446318d2a 0x18fe34a863e8c13 0x186a322c6950c89 0x1a44319461b8d22) (w 0x18e634886388c67 0x197232bc6910cad 0x1a44333465d8d22 0x19b6348866c8ccf))) (q (q (w 0x762005c68b0015 0x1a2c32f41d98d16 0x185e33d86168cbf 0x18aa30fc67b0c3d) (w 0x19ec32c462b8cf6 0x184633d86108cb3 0x1992330c67b0cc1 0x194c31e46658cf6)) (q (w 0x188632986208c7b 0x7a316c6530c59 0xe5c00f46538ece 0xd2e1a5801e872f) (w 0x7a1a3c347003d 0x1d9400f46718dbe 0xcf619e801e8ce7 0x7a1a4c349003d)))) (q (q (q (w 0xe4400f434d869a 0xe761ce801e8723 0x7a33dc707003d 0x1d0c00f467d8eba) (w 0x1a063aa801e8cff 0x7a345c731003d 0x1d6400f46918ec2 0x1a5638e801e8d27)) (q (w 0x7a352c6a5003d 0x741d0401f8d7e 0x1afe37183a0803b 0xe82009c0130741) (w 0x1be435f40198032 0x194e37c86528743 0x19ca338c13d0ce1 0x1b8419e46738dee))) (q (q (w 0xd360a6834c867b 0x138a337c1450cdd 0x51433644e3828a 0x19ee368867a8cdb) (w 0x19fa33ec6ef0cf9 0x1b9c340467f8dba 0x1a2e36c868a8d03 0x1a4a348c6f30d21)) (q (w 0x1b5434a46938dd6 0x1a6634c86a48d2b 0xa8200fc6b3003d 0x15242c146a59042) (w 0x160e2e7889a8a93 0x13d2359c1551111 0x1f4413d46bf82aa 0x97c40546d982aa))))) (q (q (q (q (w 0x9f40a986df84c2 0xc40b946e38506 0x1daa383c28d109a 0x1e440098019003a) (w 0x594135828c8e3b 0x304068867a8e63 0x1d561b287248e87 0x10ec20483670c15)) (q (w 0xb6c35b4759886e 0x104c1a3475d85aa 0x1c8a3b0c4210f4a 0x65428e47658a6a) (w 0x1f461a784268ecf 0x226413480390511 0xa1c46a811e9043 0x16ec22685dc9113))) (q (q (w 0x60440548998b8e 0x2084145489b82f6 0x90c0f6482184d2 0xbec1994243849a) (w 0x235624f85f8849b 0x2ca47cc17f11b1 0x23f613588fb882e 0xa6a47fc0c301e2)) (q (w 0x127c262490184ca 0x241623c84c49207 0x240a483c5990535 0x7f40b9447d88fa) (w 0x24260bf85109207 0x36c211490b89c2 0x6400e867e921b 0x5f414e490f8026)))) (q (q (q (w 0x2446189833282fb 0xb92489c5510bd9 0xdc1af42e58c9e 0x166a48ac3bb0c9f) (w 0x12e4220491784c6 0x84c10a85f69233 0x24762e784449237 0x8f611e860f0c95)) (q (w 0x19aa325c02b09e9 0x165c288491f8c82 0x248e10982989243 0x17c2492c5510bd5) (w 0xb242f7492783e6 0x13a6274859a9253 0x2362495c0490a21 0x13c2108c2150422))) (q (q (w 0x11c495492d89c2 0x24be01584f29257 0x192a498c4e109dd 0xebc27a464b82ae) (w 0x2a420649338756 0x173c155440d88c6 0x24de2a985f4926b 0x17d249cc2ff0bf1)) (q (w 0x129449dc4c70796 0x24fe17f8324927b 0xd1a4a0c3ed0709 0xa40da4943807a) (w 0x7400c867c928b 0x7d449349478026 0x25262e78290924f 0x250a4a5c49b0bf1)))))) (q (q (q (q (q (w 0x126c2204943828e 0x243e3a7890e929b 0x17e24a7c3611299 0xedc24c4951894a) (w 0xfec04f4953884a 0x5dc15549558112 0x25661d485ea92af 0x256e33086850ac9)) (q (w 0x24fa4aec68f0ae9 0x8cc323493f8592 0xc14194495f8462 0x15e40cc851c92c3) (w 0x4c00c868092c7 0x13224b2c775003a 0xc04194496787de 0x25a620784488603))) (q (q (w 0x1f524b5c9390f89 0x25b62e182ef01b2 0xd7a4b7c3610881 0x25c62118425076e) (w 0x2724b9c00f018e 0xe0a4bac08907f6 0x12142624977869e 0xedc009835e92f3)) (q (w 0x17ba4bdc423084a 0x25fe242897d85b6 0x2606252849f0cc1 0x8c418049838bf2) (w 0x103c22684228603 0x12dc25c890e930b 0x242e296890a921f 0x7b21f8c3f10991)))) (q (q (q (w 0xa224c3c24f048a 0x7a4c4c14b028e 0x262e06380d901b6 0x148428d8225033d) (w 0x263e0bf81b0931b 0xd2a236c46d0bcd 0x17f42ee45e7882e 0x264e03b811e9323)) (q (w 0x26561238087013d 0x265e06c884b0515 0x13ba4ccc2d90655 0xa724cdc3510ac2) (w 0xf1c286499d830a 0xcfc1bf43c78796 0x614288499f8682 0xb542f6436d86da))) (q (q (w 0x183c34185649343 0x26962fe85e09347 0x10924d3c0cb0515 0x13c1be49a98b76) (w 0x1eae22987aa9357 0x3aa465c04d1195 0x3ba4d6c2a7009a 0x21c09349af80d2)) (q (w 0x1f763ee84449363 0x111422183df06f9 0x26d62e384171367 0x17824dbc06501d9) (w 0x14bc38749b98a8a 0x26f62a288689377 0x26fe146884d02e5 0x270611185cd0345))))) (q (q (q (q (w 0xa2a4e1c411084d 0x227c3c949c58b86 0xbec1508177138f 0xd9429789c98bf2) (w 0x15a40b584fa9397 0x146c438851c939b 0x273e18c88f690e3 0x3924e8c4e509f5)) (q (w 0x11124e9c0c900d2 0xfac2c749d5881e 0x27660bb82a093af 0xcaa1e9c3d307a9) (w 0xa621eac2d9124e 0xa72493c1410286 0x1ac3fb49db82fe 0x277622a84428fef))) (q (q (w 0xcf24efc5fb09a5 0x242438249e1815a 0x149c2a0854b0ebe 0x4ba4f1c3450682) (w 0x3444f049e58456 0xd141a1859a93c3 0x27a638d89e784ba 0x1d6a4f3c9e70e5d)) (q (w 0x14d402c87050fb6 0xdfc1c085270a76 0x1e923edc33f0682 0xd043ff49eb88b2) (w 0x14dc27949ed8686 0x27c60b2828693df 0x22124f9c44f01cd 0xfdc26a48858962)))) (q (q (q (w 0x27de29d870493eb 0x116407449f98706 0x74009833c93f7 0x1af24ffc3f713fb) (w 0x1af623c849312fa 0x1cc21eec3dd025d 0x1b44fc4a018b82 0xfcc35180e500b2)) (q (w 0x1a8e19f83410fb6 0xcfc1a0853b0705 0x27e62e584448fb7 0xd1419f815513dd) (w 0x280e3ff875293df 0xd0422c844f0eae 0x27840744a058686 0xd0448449e1940a))) (q (q (w 0xff44ff4a07868a 0x282646f875e93ff 0x282e1a2833f102d 0x1112506c3030645) (w 0x392507c44307be 0xc0c1924a1180da 0x108c1db84249427 0x285e12a81d0942b)) (q (w 0x28a4a9c9530845 0x14cc5034a1984aa 0x286e11c8328940f 0x27fa50ec5bd0515) (w 0x17fc2f049ff8ec6 0x12442104a1f88ba 0x282c2a587049443 0x278c3974a0b8eb6)))))))) (q (q (q (q (q (q (q (w 0xdd61ba844093c7 0x27762e3840f13b9 0x3b42d1804f0889 0x27842e384550bbe) (w 0x17ec2ec4a2393c6 0x13722ecc5c708a2 0x11743ab4a2587fa 0x28a64f68752944f)) (q (w 0x11d41ec83fd0031 0x4ba23ac4d709ba 0x3fc25a808d057a 0x11bc24884930032) (w 0x28ae3ab80150ec6 0x17ec515876308e9 0x11d64f08a270eae 0x11d623a8a231451))) (q (q (w 0x3a2511c06703a1 0x28ae2278a2781a6 0x9f2516c30f0665 0x28ac4f44a2f85c2) (w 0x1fb2515ca290e5e 0x34c066871b0eba 0x1c12518c0e7016a 0x1f6e02c80670fb6)) (q (w 0x11640764a319462 0x28ba3edc7db1467 0x1f6c3ab4a3584ba 0x278423a87691456) (w 0x18043d7874088eb 0x1f6e26a84dd0936 0x12bc4f0c01913fd 0x137426b83fd07ee)))) (q (q (q (w 0x31c3b049ff8ec6 0x13e4518816f1286 0x1b843ed858109f6 0x17044ff86010e82) (w 0x267a2c0c4590e5e 0x14bc3edc7db07d6 0x13943af84590e5e 0x281c38245818b02)) (q (w 0x14f42a3875f13ff 0x23f22c0c72f0b02 0x104c21148fd817e 0x1d6c29a87da940f) (w 0x160622c872f0b02 0xce23edc01913f9 0x27f612081cd0442 0x2782515c1310655))) (q (q (w 0x27861d983f70ec6 0x10d43a988b10fb5 0x12444f084db0936 0x1af43a086010916) (w 0x11641a187630682 0x12d426d45818b02 0xcfc1a083828d7b 0x16044f3871a8fb7)) (q (w 0x27862a585e08b03 0x27fa4f3c3030535 0x22843af85e10a96 0x17ec2c087690e5e) (w 0x110a4ffc5810ed2 0x30419e4a37882a 0x1da422e89fe9473 0xb5413d45818b02))))) (q (q (q (q (w 0x28ee06580e893ff 0x261251cc0d11471 0x27a251ec5bb019a 0x278c39785c710fa) (w 0x116c2c087571452 0xffc03b80a293c7 0x28fe05a87ec9453 0xc92520c1a70a99)) (q (w 0x28c43a04a43826a 0x1cbc1ae833d0d46 0x278c3b485810eae 0x11d447e844f01a6) (w 0x1ac19e447591a2 0x74c39886a380ce 0x1da247ec1650b82 0xcf2518c9e30a6a))) (q (q (w 0x214413481cf0f62 0x233c14681ff0d46 0x5944f888fd0e62 0x34c2e18a310eb6) (w 0x27dc29387630dc2 0x14723d8c9e30ed2 0x11d450148fd833e 0x16043ab83410686)) (q (w 0x13a412d828c88eb 0xd0c27984ef029e 0x170c0698345067e 0x27a43d884750eb6) (w 0x113c3e543438e5e 0x1054418447581a6 0x1cbe17d82aa8b03 0xa9c150826d0fb1)))) (q (q (q (w 0x1c140ca81cf03a2 0x1d8c297853b0ebe 0x9bc15347b18686 0x1c140ca86a30f97) (w 0xd0c297853b0ebe 0x20c62e488ba8d47 0x1f6c45dc05901d9 0x27a617d832293c7)) (q (w 0x1ec24f8c1370655 0x185c31d46a38d46 0x6b404a818700c6 0xd0c1498009000a) (w 0x5dc0ca8a08800b 0x16ec22d85dc8013 0x25622780e880c7 0xa3230bc5271415))) (q (q (w 0x3aa3d8c0d30b86 0x1f7201dc0330076 0x1f762e7804d009e 0x21a24fbc5fb1121) (w 0x185c4344a038b92 0xd0c4f787690b92 0x152c434461789ce 0xa82504c5c913df)) (q (w 0x86400289e993d2 0x1434288899f02ee 0x149c2a1875f0fb6 0x161a183450682) (w 0x261a183410011 0x73417d822f0645 0x13cc0a780090542 0x14d41a18345067e)))))) (q (q (q (q (q (w 0x1c145048769000a 0x289a002c3430c2e 0x27b43ab800988b2 0x170c40e85cf0ea6) (w 0x1d04002871b01a6 0x161a187630dc2 0x3a407680671471 0x1f3451c433f88b2)) (q (w 0x1d4c22780e90686 0xcfe19f875713da 0x18a30bc5cf10e5 0x1f6e2e487cd8bfa) (w 0x1da4439c53713c5 0xcfc38283430fb6 0x1c12002ca05000a 0xcfe502833f10e6))) (q (q (w 0xb6c38d87b50fad 0x1f5e161834305aa 0x1d043ed833f0ed1 0x161a180050fae) (w 0x278a19fc5c91379 0x1f5e2938741940a 0xcfc3b486a30e81 0x1f5c002875b0686)) (q (w 0x1d7c29787408d47 0xcfc3b486a30b9a 0x161a180050eb6 0x1a8e13385c10519) (w 0x17040b280bf0519 0x81610281708e83 0x1a8a3adc56909f5 0xb54192475f82ca)))) (q (q (q (w 0x110c1bc85e68faf 0xa222f3c5cb0882 0x1eea439c16504d2 0x9040e847bb847e) (w 0x1734151499f8322 0x147c2e5837a937b 0x11841c649e38a3a 0xc243e249ed875e)) (q (w 0xf40b84a05860e 0x144410c81869417 0x31c30a4a318a1a 0xaf407f4a398826) (w 0x291e15a81ec948b 0x17b401483c113d9 0x27b613d85ef04fa 0x9f2524c8790541))) (q (q (w 0x291409446df8dbe 0x292e0608424948b 0x29362d5859d08b6 0xc1c1e5864912b9) (w 0x293e2fc85f50612 0x1102528c2df0bdd 0x7e44d14a5388a6 0x17bc2f683af09d2)) (q (w 0x37c0be815c9347 0x191c32186110c66 0x295e135867094ab 0x296609f814313fd) (w 0x19c20d7c1af0d9d 0x1cc6033806b0e62 0x14a4367875f0dd9 0xd94288475f8a62))))) (q (q (q (q (w 0x233252dc1450282 0x10141a78a5d88b6 0x4fc0a1859b09e6 0x149c2a286ed028a) (w 0x29862e4886914bf 0x109a2c1c8b50b05 0x13dc45ac2c30fe2 0x170406987b10516)) (q (w 0x5142cd840504ce 0x22d41454a638286 0xd3c45ac5c301a6 0x101453186ed09e6) (w 0x51409f81430b36 0x25e2531c52704ce 0xc5c3ec4979826a 0x19c15081d1039e))) (q (q (w 0x2fc06786710326 0x1b92532ca630dea 0x1bc43af85cf14b6 0x298437d8a650b9a) (w 0x74c0ff8a468ebf 0x4f40b1806b050e 0x99c3d84a658dea 0x20742d180b294cf)) (q (w 0x299c0af81ed057a 0x1bd409e8a650ce2 0x64c14888d714c6 0xaf63af8267054e) (w 0x298e05f80cf0ce1 0x1d7c1538193057a 0x11e440d42bd84ce 0xaf429d86ce8ebf)))) (q (q (q (w 0x392530ca610df6 0x6d402c8a6581a6 0x2984534c13f0282 0x296a15ec2bd0d9e) (w 0x16d41464a618a4e 0x29b61d6837e94d7 0x1b5a537c4790985 0x5040a182bd0fea)) (q (w 0x16f422a899094e3 0x264653886db0b8e 0x176c3788a61143d 0x176e4c886e50b7a) (w 0x176e2ed8a710db5 0x287e43485ad0f61 0x1782530c4a30be9 0x29d62fe8a7388b6))) (q (q (w 0x201436b4a5f94be 0x1b942ed86e9057a 0x176e52f86db1322 0x39403580670ce1) (w 0x264645c85e68dd3 0x297e207849313d5 0x176c37d853b14d1 0x1cc6531873094ef)) (q (w 0x298e424887303d9 0x73427d81910ad2 0x94c2e084e502ca 0x14d429d86ed0d9e) (w 0x1bec37a813d0a4e 0x29e653886db0bb6 0x15a40e6819114c5 0x1b6c37a813d04a6))))))) (q (q (q (q (q (q (w 0x17040b284fb14e2 0x295a531c53f09ca 0x6444248289005e 0x4f40e681d3032e) (w 0x295e53886db0dea 0x1ba414284131169 0xccc2e180d314ae 0x249c27982fb069e)) (q (w 0x150c53186ed14f2 0x1b5c0a2813f04a6 0xa1653886db057a 0xa143678a7914d1) (w 0x147c1eb89e2850b 0x17041738872857b 0x170403387308dd3 0x1ba43dd854703a6))) (q (q (w 0x1b6c37a813d02ca 0x29dc367413d94e2 0xd3c468413d827a 0x14a40a2813f09e6) (w 0xa14378813d0dda 0x1b92374c5db0df6 0x14a428886e906ca 0xa14378813d0dda)) (q (w 0x5140a085db0df6 0xa0417086b0827b 0x4fc0a180b5019a 0xdea0a2c13d0da6) (w 0x392140c51d07c2 0x9bc338428580ce 0xa1407282a700d6 0x296a1f0c5cd032a)))) (q (q (q (w 0x94c0d745db8a5e 0x249c17d8333045e 0x4fc0a080e500b2 0x14ec0da41af8db6) (w 0x3941f080590d9e 0x176c378813f0282 0x5043ed86fa8283 0x1b6c16181af0dae)) (q (w 0x4fc0a28a5904f6 0x5060a1813d0da6 0x5162e2854110d1 0x1b4c09f814304fd) (w 0x2d4441413d827a 0x50e1ec84dc827f 0x24520d7c40109b5 0x108c08f84210b7e))) (q (q (w 0x176e161833a87c3 0x3a40a0844f0dc9 0x138a09ec13d016a 0xd143364141868a) (w 0x19b61a2866e89c7 0x11d2337c5bb1309 0x14a446f44758b86 0x1ac62e288708ce3)) (q (w 0x2432367c5cf13a9 0x150c4cf46d38b86 0x1b6e294892c8daf 0x26d2372c5c312e5) (w 0x34c3b046e9802a 0x1bc62e189968ddb 0x148a37ac52d11f1 0x1d0228fc51f0b52))))) (q (q (q (q (w 0x104c372452384d6 0x1bee0aa87bc8dcb 0x26ea398c4e1102d 0x24ac40547418a76) (w 0x9ec10982af014e 0x205414e81b104fe 0x1d8609e817f04ba 0x1d840d881f304f5)) (q (w 0x9fa0f9c17f04ba 0xd0c12e81f30046 0x5fc29681b50526 0x1bd42a9815509c2) (w 0x1bd6336859a83e7 0xe1213fc15b04fd 0x5fc470476187d6 0xf427b835e8fb7))) (q (q (w 0x19c1a5480b942a 0x51c2da80310e0e 0x205e1b2850c8e0f 0x10143e8487189c2) (w 0x251a3e8c43506fe 0x10c0c348738f0a 0x374132829c91f3 0x8d611a83f4921b)) (q (w 0x26fa48ac0bf01d1 0x3ba493c0d30b86 0x128c3cc494788b2 0xfcc09984c892e7) (w 0x1ac0724985890a 0x109a4cfc0d3132f 0xe741a389b58932 0xa1614289bb8722)))) (q (q (q (w 0x594146814b0b6a 0x267c06985c30a46 0x9ac1424a5785de 0x170c146814b0b6a) (w 0xa16177899f01a6 0x109c209870701c9 0xe541cf835f0932 0x296617780d30b86)) (q (w 0x34c2e187071375 0xd7c4da4707828e 0x163425d89e4936b 0xe3c1de83b313cb) (w 0xee41d889e4877b 0x26d41c783bd084e 0x104c51c80fd061e 0x29940e480670e0e))) (q (q (w 0x51c52c88490f76 0xb9c1778a57050a 0x267c06985c305da 0x22cc1994285889e) (w 0x1dd452bc4a3077b 0x28b4129844f050a 0x2624143815f04a6 0xa1606985c3050a)) (q (w 0x9a40af87bb1459 0x34c2e1828b050e 0x262614286eb0efe 0x3920e5c18f0395) (w 0x1a4c13587b1037a 0x279252cc0d3031e 0xe1427883eb0abe 0x27963b6836509c2)))))) (q (q (q (q (q (w 0x27943bd85790a3d 0x14d44da838f06f6 0x1de407e814f0392 0x104c2918a390f62) (w 0x164033869304d6 0xbbc22780d30b86 0xbb4187845b0f02 0x212452c82e70f76)) (q (w 0xa143bf86eb1312 0xa1606980e5133e 0x267c0e88a230e0d 0x3ba383c16505de) (w 0x1b943834989838a 0x34c142898902ca 0x1eec0e581ec8e0f 0x254c4dd839f00ce))) (q (q (w 0xbbc0a585b504d6 0xa1c14682ed05ce 0xa144cf80d30b86 0x34c0de80ee8397) (w 0x25c23ddc1cb050a 0x34c2e1828b0b6a 0x72c0b28285133e 0x1c1c0e480ee92a7)) (q (w 0x34c0e587bb12a6 0x7434c41c9850a 0x72e35680190026 0x19a20a1c14309ad) (w 0xb642f7446588ca 0x89c1048a468e0f 0x4ac09481190236 0x1eee0278440844f)))) (q (q (q (w 0x1f124a9c4a70be9 0x262609e84a70952 0x2272303c13d0c0d 0x4f4371489d827a) (w 0x226e09e889a8dc7 0x2a302c13d0c09 0x4f4304400b827a 0xf0609e83c08c13)) (q (w 0x1842305c13d0c15 0x4f43234611827a 0x192609e86488c8f 0x183a321c13d0c85) (w 0x4f431f460f827a 0x76609e81d88c7f 0x25aa3acc13d0eb1 0x4f43e2496b827a))) (q (q (w 0x257e09e895e8f8b 0x293a11ec13d0479 0x4f4502499f827a 0x1b7e09e86de936b) (w 0x268a4ddc13d13d9 0x4f452a49a3827a 0x27961f687c4827b 0x27b622d844f0eed)) (q (w 0x13be3e2835109dd 0x2816308863b0311 0x24ac308863b030d 0xda42884187814e) (w 0x291e2e889ec9447 0x1c22527c62f054d 0x163252ac76f02aa 0x184431a457d8afa))))) (q (q (q (q (w 0x64349463582ba 0x29663bf801d0026 0xc9419582fd12bd 0x60c184881485fb) (w 0x298e2e7844294b7 0x5244214a69882e 0x1eec07348438a3e 0x190433a848894e3)) (q (w 0x179c1be84408ceb 0x9f4014863494ef 0x86440a463584f6 0xd8c21a4a798bee) (w 0x18243d94a7b8952 0x65c1bc85208f67 0x12743314a7d8b96 0x8542ba4a7f8942))) (q (q (w 0x170c06d84269503 0x2a16189873c9507 0x156c2ac85410d61 0x2a261298712950f) (w 0x128c2fc4a8b8a76 0x2a3e17086ca951b 0x1fb2548c04f06f5 0x3a405a80cd151e)) (q (w 0x1d9a547c3130e7a 0x1840dc47678b9a 0x39405a87bc9527 0x2a5e0aa81b8952b) (w 0x100c2c4853d10e6 0x95c0e5806108b2 0x2a3c54582530e26 0xe6c1ca8559045e)))) (q (q (q (w 0x1e441988557073e 0x34c1434331950e 0x1c4c03081b9029e 0x8bc12b82530396) (w 0x1ca41cf839b072a 0x1e44545832d0662 0x15428d4331950e 0x156c2ac8a878a3a)) (q (w 0xbc06780e4951f 0x2a661bd8524805f 0xa6254dc5070531 0xa143898a9d82fe) (w 0x1f5412d873d08b2 0xcb417d80d30516 0x392142c3310f16 0x34c1438173038a))) (q (q (w 0xbc0f082850b82 0x6da017ca27065a 0x97454e428582fe 0x2a2417d8a85065b) (w 0xbc39483310f16 0x156412b860c805f 0xcc62ab839b072a 0xcc2306c5311511)) (q (w 0x17f42a285e108ae 0x2a16150873c8663 0x1840db817702fe 0x72c389802f045e) (w 0xe541cf839b04ae 0xcc619887910c1a 0x1e12306c98f0e79 0x34c14643318662))))))))) (q (q (q (q (q (q (q (q (w 0x2a260608652931f 0x1cf415087dd0345 0x14140f38059050a 0xbc11780ed0e26) (w 0x113c38983310a5a 0xe541cd839f12ca 0x2a7e0bf881e953b 0x22d24c7c267131d)) (q (w 0x16ac4c78173007a 0x1cf413382a50b3a 0x139c01781e10fb6 0x263e54e87130662) (w 0xbc11789d90361 0x1c4c19881550a5a 0x251a54ec98f0e52 0x2a743064aa181a2))) (q (q (w 0x8bc4c7872902aa 0x94c38983310a5a 0x1836324895c8663 0x2a5a4aec1550e51) (w 0x149c29e887300c2 0x263e1cf839b072a 0x14743c2859d09f5 0x6e40bb814f02aa)) (q (w 0x8bc5458061036e 0x1c4c12b81cb0aae 0x1e2c358879104a6 0xe6c1cf855b0662) (w 0x13e2545c559072a 0x784505c4fb1416 0x166a54bc55b0aae 0x263c0e54a9d8812)))) (q (q (q (w 0xe6c1ca822f04ae 0x72e198878b073e 0x1c4a3e7c7cf0ca5 0x10da0e5ca8b0396) (w 0x94c0e5498f81ba 0x1e2c01788da8397 0x2a2e0e587290662 0x2a8e05f80cf0ca5)) (q (w 0x4ba552c053025d 0x2fc07f4aa780a2 0x24404c80e50196 0x7ac0f3812b025e) (w 0xbe017839f0736 0x10f445c89150691 0xe6c1bd86f9005e 0x24606080e8805f))) (q (q (w 0xbe01781cb0e51 0x13c0e58a650e51 0x134072402f805e 0x149428d81c1033e) (w 0x1e2c2ad81e70ab2 0x34c545802f0662 0x1dfa017c1cb0e52 0x17bc23c848513d6)) (q (w 0xa2c3cb82c30d96 0x34c01785ab0b5a 0xbe0e587290b86 0x1ac204cc0c101d5) (w 0x6da075c55b0ab2 0x5dc0e5c53b1176 0x1c4c117855b0a3a 0xcc607587910ab2))))) (q (q (q (q (w 0xb6c26a84930d95 0xc0c3d783230936 0x8bc19885cd0e7a 0xbc12c84010e9e) (w 0x2062198c1e703c2 0x67c3d780510936 0x146c28f85cd0e7a 0xbc2ac874f0ab6)) (q (w 0x14c40c419f83ce 0x17342e5837b087b 0xdea358c39b03ce 0x1dd245dc39b0856) (w 0x1ac454788bb08a6 0x16240cf8331099a 0x9642ab85590802 0xcc601781e703c2))) (q (q (w 0x113c266c39b06f5 0x2a9426646b1951e 0x17342e5831b0976 0xe7c1cd81eb0d62) (w 0x1336198802f03ce 0x1d3c19888050efd 0x23f2198c02f0e7a 0xcc43ba85cb06f2)) (q (w 0x67c2ad81e70ab2 0x1c4c11781ca8663 0x67c26680eb0f22 0xcc42e6851d02ee) (w 0xd22075c5590ab6 0x67e07380c9017a 0x1d3c11782db0655 0x12cc0d741cb805e)))) (q (q (q (w 0x9640e581350efe 0x79c0f080eb0b0a 0x160a0d7c02f0e9e 0x1a41a4841704de) (w 0x1be40d786cb033e 0xbc0f381e104b2 0x67e227837901d6 0x53c0aa8a670e51)) (q (w 0x1e1411781af8362 0xcc62598a528397 0x67c29281770395 0x14f42e6855b0ab2) (w 0x67e38980eb0a4e 0x1ca40e5c267124d 0x1e1438981b902aa 0x9843d98438899b))) (q (q (w 0x1ca416a827b0b32 0x257414987630396 0xfc266805f0396 0xe6c1b0837b001a) (w 0x1c4c017874f045e 0x6ba266c7750f0a 0x67c266852502ee 0x8bc2ad85590b9a)) (q (w 0x14f43c285270e26 0x5544ff419f81d6 0x8bc50641af84ba 0xbc0cf873d0e9e) (w 0x103c2278442899b 0x160e24d84a30eea 0x160a358c49309b1 0x1dfc25187750b96)))))) (q (q (q (q (q (w 0xc0c2fc849b0d62 0x1cf426682db0d96 0x3ac2c28587033e 0x150c075c02f0e9e) (w 0x133612a86ac833f 0x1eb427d4583826e 0x155c0f581e70f0a 0x15643b346b18ab6)) (q (w 0x32c36547678ab6 0xd2406a80fe8f5b 0x1674095851b015a 0xb0c12d82870512) (w 0x6ec18d8a0d0fea 0x1be42ac8177032e 0x156c1cf81eb03ce 0x1d3c14980eb045e))) (q (q (w 0x10f44f140ad805e 0x79c2ac80ad0a3e 0xbc149855b0736 0x8bc16a8322815b) (w 0x2b4394802f0e9e 0x150c017874f0606 0xb5439440ad81d6 0x1cf42a18766832f)) (q (w 0x1cf2056c0eb015a 0x67c3b386f98f5e 0x126c075802f0e9e 0x34454440ad815a) (w 0x67e2c1877e81d7 0x4c436589a7032d 0xb0c12a86ad1177 0x8bc1818a0d0652)))) (q (q (q (w 0x16b42ce802f0e9e 0x16b42ce88ba91fb 0x1d3c11783290586 0x8bc2668323005e) (w 0x1cf446e802f0e9e 0xb6c36544cd91fa 0x22ee19182c3134e 0x245601782d50e9d)) (q (w 0xbec15083030e79 0x24544d3c32312bb 0x2456017874f045e 0x1ac63c285c10d61) (w 0x1ca2219c433053d 0x99c15349ff8b86 0x7dc0fd84f094a7 0x4c43dc86ca94cb))) (q (q (w 0xc0c19482550d5a 0x1ca4017874f045e 0x1ee4529873c8f73 0x1ee648a8729099a) (w 0x1b2c098806d0d59 0xca416182870196 0x294c39e83030646 0x245439487b9038a)) (q (w 0xbc3a7822f099a 0x13362fd877e838b 0x28323dcc4a91375 0x1f4c3e04a8b85aa) (w 0x2a2c39447d38b92 0x2a2e1178a8a951f 0xa2414680cb05ed 0x2a7e2968a9e954b))))) (q (q (q (q (w 0x171c3bf88050ee9 0x1d3c2f085df0bf6 0x1ca42de8aa9805e 0x1e2c1178785153e) (w 0x2aa2555c713015a 0x1cf2554caab0b72 0x116c0e28aa90fa6 0x2aa622c877e8fa7)) (q (w 0x9ea555c5bf09f5 0x2a12556c2d502a6 0x17e43d78a8585f6 0x1b2a557c02f0e9e) (w 0xb5416d87291476 0x126c26a84790bde 0x9643a78401155e 0x28ee0f381e1005e))) (q (q (w 0x28ea557c17f0fe9 0x28ee0e2877f1552 0x2ac60bf89210fe9 0x2ace20785cf0f55) (w 0x24d40cbc267032d 0x8bc195832905f6 0x1e1255ac02f0e9e 0x1ca454b827b02aa)) (q (w 0x24d412d85a504ce 0x2a5e38982fb063e 0xa9c01781970e9d 0x2ad454b81978646) (w 0x1d3c0e2822f0b9e 0x18243db4a97805e 0x1fd402d805f04ca 0x5fc1818285053e)))) (q (q (q (w 0x1d8c2158a970e7a 0x2b43c587130a62 0x1d3c3e98791038a 0x17e23dbc22f005e) (w 0x128c1b28ab1150a 0x14c451d87b70eea 0xbc3a787d30f22 0x71438980ad0f16)) (q (w 0x1ede4708784838b 0x23023e9c365138d 0x1f4a1b7c36f01be 0x4d43d648c182fe) (w 0x18ce31986428f5b 0x24860bf89210531 0x1cf2448c5c91121 0x2a3a448c8911216))) (q (q (w 0x16d450682c30512 0x1d3c11784490b46 0x71e0e281c7005e 0xe6c0f3843d06f9) (w 0x71c0178293015a 0x1d3c181883e838f 0x12cc3bf8583005e 0x71a21ec02f0e9e)) (q (w 0x2ac20e3c43d11fa 0x1e2c0e2852706c2 0xbc389874f015a 0x16742d68288887b) (w 0x96c2d182888b07 0x1ca40a785830892 0x1fd419681b10586 0x149c117843d141a))))))) (q (q (q (q (q (q (w 0xbc3a78303038a 0x1e2c0e3871302fe 0x1d3c181894b015a 0x26ac07341c7805e) (w 0x25740cb443d888a 0x173c017874f045e 0x22ea0cbc1c70e7a 0x71e017874f045e)) (q (w 0xa8415382fb0b3a 0x8bc16a89e88b07 0xbc3a785830e52 0x1ca44ff81c68b07) (w 0x160c39e8303122a 0x17e20e3c02f0e9e 0x5fc1818ab10866 0x17cc05387988867))) (q (q (w 0x6ac02d85130c16 0x14041a783650706 0xbfc18287850c86 0x53c0a9815502a2) (w 0xb5413d827d0646 0x10cc39e82670e52 0x156c2ab854f0e26 0x714293822f0ec6)) (q (w 0xbc3a780ad0f16 0x169412d81970eea 0x8bc4d34583838e 0x1eba41fc02f0e9e) (w 0xb244cd873d1312 0xb54532872904ce 0x13844388573107e 0x1d8c2a785470f0a)))) (q (q (q (w 0x65c3ba80ad0f16 0x7142938583038e 0x68a0cbc02f0e9e 0x1b3a0dfc04d037e) (w 0x7160d181a100aa 0x13ea0e3c0550889 0x156c2ab81c10376 0x21043944583832e)) (q (w 0x6c416182d5029e 0x17cc38981a10646 0x16542df84350b06 0x238428885130f0a) (w 0x5dc11781e706ca 0x14bc017874f032e 0x10fa0d0c0ad0f16 0x173c0c9837d0966))) (q (q (w 0x112c0e2840f0736 0x20fe0f380ad032e 0x1cf40d288fd038d 0x79c22581c5107e) (w 0x1dd420780ad032e 0x180c2c441c78342 0x15640e082550806 0x65c2ab839b072a)) (q (w 0x71e01781c70ba2 0x1dd40e3844f0389 0x65c05681e70342 0x71e324868e8343) (w 0xbda41fc05506f9 0x16dc058865301aa 0x172413388f51026 0x79c2ae81e1034a))))) (q (q (q (q (w 0x2b4017855b03d6 0x6843c885bd0376 0x20a43a740d5832e 0x1d3c3d682c3005e) (w 0x22043c8455d805e 0x17ec0cb81c10342 0x1cf2409c1a10f22 0x1d3c06a8193104a)) (q (w 0xa2406ac25b005e 0x204c3bf855d0b7a 0x6843c881970376 0xa2406a828c8513) (w 0x1e440cb85bd0376 0x116c45240d58342 0x2b40f38293034a 0x6960cb81a10f22))) (q (q (w 0xbc3a7845d033d 0x6fc07681a10f22 0x67e0cb81e7015a 0x2b40df845501d9) (w 0x6843c8819703ce 0x215417d83268377 0x1f0416a819f045e 0x69439e81970382)) (q (w 0x35439481a10f22 0x1eda06ac02f0e9e 0x1dd406a85d50b06 0x5dc056878b0376) (w 0x29cc0cb81a10f22 0x65c0e081a10f22 0x96422d89b681ab 0x79c06a81e10346)))) (q (q (q (w 0x6843c880ad032e 0x11340e2402f805e 0x155c2ac858a815b 0x171c43540d5805e) (w 0x67e2fe80d4832f 0x67c3a78a030df1 0x16ec0cb87750946 0x1cf206ac0d5099a)) (q (w 0x15643b3851d104e 0x11ec44e41978ab6 0x6860aa827a833f 0x1c4a0d2c35f083d) (w 0x149c2a583651212 0x1cf43ba84e101aa 0x17142e485c70f16 0xbec4c141bb8f9a))) (q (q (w 0xb0c16683330c8e 0x6ec2a287848383 0x121436541bb81aa 0x96625184c2838b) (w 0x107c4d480cd0931 0x3542a587128513 0x13362cc87928933 0x1cf42aec5c900c5)) (q (w 0x1dd40dd874f100a 0x160c448877e8b07 0x1e2c24c877506ca 0x3542a287850a82) (w 0xd5427945839132 0xec1af415782ae 0x121436580cd0842 0x1dfc2eb839508f2)))))) (q (q (q (q (q (w 0x3542a285830bf6 0x175606680e88077 0xec26281350d96 0x175c0dd874f0946) (w 0x3542c185fb0efe 0x27744ae894a8077 0x6ec3a781e7015a 0x3542a08499034e)) (q (w 0xdf201dc03b0eea 0x11ec26140ad80a6 0x6ee358871281ab 0x17ba24cc4a31395) (w 0x71616182ef038a 0x12fc23d889d0be9 0x175e12f827a8b07 0x1ac625285710be9))) (q (q (w 0xd9420384a70869 0x1f0630786828f6f 0xebc0fa85651236 0x153c2f785ed0656) (w 0x226c28847cd927e 0x20964af832a9027 0x17d2413c91f07e9 0x2192414c3cb0792)) (q (w 0x17da420c41304de 0x11842f5485585fe 0x21ae16685ec90cb 0x191a440c1950541) (w 0x68a448c30505fe 0x2a9c43c8aa31422 0xa44150812f0b9a 0x231a45dc39b03ce)))) (q (q (q (w 0x194a463c313005e 0x23d607688b90f76 0x6dc0a981511135 0x23f63b1854f0372) (w 0x47a484c5cd0a49 0x26f43c5490b8102 0xbfc0db88fd02ee 0x242247ec32305f6)) (q (w 0x139c41a854d02ee 0x126c2fc83210f9a 0x10041bd858d09aa 0x16447e82390d5a) (w 0x29413780c101ce 0x155c1cd85590ca6 0x17bc23c802f0ab6 0x24394842b05aa))) (q (q (w 0x1b8a052c7130076 0x1d8c2a7828302a2 0x1b2c032890a906b 0x20d405a810b01ce) (w 0x7841958323060a 0x23f601f8479072a 0x2092484c0330841 0x246c41a4825927e)) (q (w 0x29405a803f11fa 0x1c4c55488b901d2 0xbd439482d50bde 0x1d3c00481e103d6) (w 0x19c54440a58efe 0x2aa407688b901d2 0x29a447a40a5814a 0x2943ba84530966))))) (q (q (q (q (w 0x42c33a40a58efe 0x17dc19283d108c2 0x1cf418187af0fda 0x17b42f783af014a) (w 0x1d8c2a7874f05aa 0x2963bf80090e52 0x27ea41ac0d710b9 0x2439487ed016a)) (q (w 0x39a463c8c70e7a 0xdc3ca865300ca 0x108408d811f01e2 0x11640f08493019a) (w 0x231c16182e10d96 0x1dfc05280090e52 0x14ec29a81ba8013 0x24293803b0f22))) (q (q (w 0xec29d8790814b 0x1e42463c0090377 0x23d6004803b0a5e 0x17e402380dd0f71) (w 0xc0c16a88230536 0x1cf412e87630a9e 0x1c4c47a878b0ece 0x1ca40048527118e)) (q (w 0x156446147b9814a 0x149c3bf802f0aae 0x172c0cb477f8012 0x23d43c587b90eea) (w 0x2429388c70e26 0x1dfc3a780a50e52 0x12ec45988ba8013 0x10ac1cf839b097a)))) (q (q (q (w 0x128c37c80090946 0x71412640a58012 0x1d3c004802f0bf2 0x29600484a3014a) (w 0x4bc0668097023d 0xbec23c86cb0806 0x17e42f789790b1e 0x78417a860305aa)) (q (w 0x155c1ca81eb0ab2 0xe6c25e84bb005e 0x24251842b073e 0xc7401d80a50e52) (w 0x65e11c8806812f 0x22040bb87d30f15 0x201400441e18542 0x1f3c4e987a08eff))) (q (q (w 0x1440d185cd054a 0x4bc09582a11492 0xe7c1cd81e70626 0x190c06e875883cf) (w 0xa40aa8151027a 0x1d8c2a787ed04f6 0xc1c12e80090946 0x1841c247598612)) (q (w 0x15d426383630272 0x24251854f133e 0x1924315868f1182 0x29843f582df0c8e) (w 0x153c18383090eb2 0x29439480090946 0x79c39e85f9012e 0xe7c1cd84bd0976)))))))) (q (q (q (q (q (q (q (w 0x1d3c00484a30856 0x7820f3c713012e 0x78600484a30626 0x1024321861b0175) (w 0x1fac2f689a303f2 0xb0c3f6827b0052 0xbec18383090666 0x974004802f0a9e)) (q (w 0x128c0f0873d0bf2 0x79c05287290012 0x279204bc0970e9e 0x12044b340a588f6) (w 0x79e24083f083c3 0xdba1f8c0df0c15 0x86c2874185830a 0x23fc329436f842e))) (q (q (w 0x1ab402680690c37 0x4dc3d680e50d96 0xbec1928009026a 0x173c1338291054e) (w 0x255a3acc0970eea 0x1eb613d81b104b6 0x155c2ac86030b15 0x2425e803b005e)) (q (w 0x16d4227843c8f73 0x173c1cd8177126a 0x1644f947cf816a 0xc843e64807816a) (w 0x1dd43e78807036e 0x288a3e6c2fb012e 0x9f437185970302 0x1ee429e878b0f9a)))) (q (q (q (w 0x153c0aa81510f0a 0x1c4c3ac87290ec6 0x181a3dcc74f060a 0x1314263879b0b06) (w 0x1eb41908233127a 0x1d8c2a789390f72 0xbec04b87750b9e 0x1d3c3ac87290012)) (q (w 0x2d44cb45838e26 0x9bc0c9827d0ca6 0x194e15282a104b6 0x25c3ba85cf0b06) (w 0x1d3c17d87590e52 0x160e3a786f90bf2 0xc8c40a81a904f5 0x2d404a41a984ba))) (q (q (w 0x25c3ba827d0df3 0x2524152872904b6 0x1d6604b87750b9e 0x2401781c50665) (w 0xd8402c8976838b 0x16fc22280e70a02 0x156c2ab840f089e 0x1d8e04b8775016a)) (q (w 0xc2411e88070509 0x1d8c2e5878b060e 0x25c3ba87130a9e 0xa162df8500847b) (w 0xfcc0308387069e 0x242ad8557047a 0x5443c2831d0e26 0x1fb413d814f02aa))))) (q (q (q (q (w 0x1cf40e2872904ba 0x1c4c2c182fb0eb2 0x2425e81c8838b 0x194a11ec583038a) (w 0x25c3ba82fb0b9e 0x71611e8729038a 0x71439e86f90fd9 0x8f439480970eea)) (q (w 0x19430d41c58bf2 0x39c36586ad0066 0x11e42628135026e 0x1dd422788d108ea) (w 0x1ca40698009012e 0x8f416a81c4847b 0x9bc431423d8e9e 0xb0c01783bc8a9f))) (q (q (w 0x10820e2c23d038a 0x4dc50d423d920a 0xe6c538837c877b 0x113c22084430b96) (w 0x25c3ba849b081e 0x14c0944583838a 0x33406080eb01fe 0x7ac22784410b06)) (q (w 0x126c04b8775073e 0xb5413e4097838a 0x25a0e2c25d01d7 0x1dfc39e41bb8376) (w 0x1e2c0dd87130ece 0x1dd404b85270a5e 0x2a520f5c03b0f22 0x13ec201814f00da)))) (q (q (q (w 0x14d43c285bf0b1a 0x7ac3a781c90e52 0x155c1cd83950ab2 0x2425e802f0ab6) (w 0x6ec38987670e7a 0xec3c8852f0f16 0x262004c0970a4e 0x13e427d8943037a)) (q (w 0x278c29a87850b7e 0x1c4c0048a7d089e 0x149c297878b0376 0x156c01d8791012e) (w 0x262ac839b0aae 0x17d2017c02d0371 0x158c2f6403b879e 0x26602581b4812f))) (q (q (w 0x1d320ddc3030bed 0xa0a0f5c5511342 0x25a1cac2d102b2 0xbbc444439b85b2) (w 0x1894070439f8196 0xb242f640e18cc6 0xbe013802e8aaf 0xa922acc19d0a41)) (q (w 0x25122adc5a71166 0xa40dc45838046 0x15542cd461b8046 0x54416882828ca7) (w 0x1b2e0fa81b88d5b 0xcd237cc0050f65 0x54428147138626 0x15a281c15504ba)))))) (q (q (q (q (q (w 0xabc2fc4729810a 0x50633081408e7b 0x175a3a7c36306ca 0x29c37c45d7859a) (w 0xe3431e818a8eb3 0x17c20c5c36306ca 0x1041c24763875a 0x26602280988ecf)) (q (w 0x10e402380410369 0xd410240998132 0x54416e8282806b 0xcb42f98512840b) (w 0x5fc37a477582fe 0xeb42b246f5853a 0x1e162b485008eff 0x27023c5c17f0a25))) (q (q (w 0x14f427c405180a2 0x1eb606e89008f23 0x43e087810b0649 0x7b23c8c4e50f21) (w 0x243f041ed8012 0xc3e004830e8f67 0x2072352c0090d49 0x2441947b98012)) (q (w 0xed600483b48f9b 0x21223e7c0091095 0x2417447e18012 0x806004820085d3) (w 0x22a2403c0091159 0x243ec481d8012 0x20ce00488948fb3 0x4a424c00911c9)))) (q (q (q (w 0x2412140138012 0x6600480188487 0x25ea00ec0090039 0x24378484b8012) (w 0x220600489868de3 0x89a415c0091055 0x2451642278012 0x2600488429113)) (q (w 0x20721d3c3a706fd 0x27640da481d8c02 0x225600986949087 0xa841528051025d) (w 0x17da028c2670626 0xb92454c219042e 0x6444a42e58c1e 0x5843ad4895803a))) (q (q (w 0x27f43f0475b8a8e 0x7433d48ad82ca 0x291409748bb8026 0x24ac51848c3811a) (w 0xb141688646918f 0x239616d86b4858b 0x23d60a581470519 0xc9247ec4011431)) (q (w 0x32434949018592 0xc5c0f64905817a 0x138451843178632 0x7400c801e9217) (w 0x3c411349158026 0x8461088326923f 0x7b2193c0191175 0x85c0c4430d861a))))) (q (q (q (q (w 0xc3a0c4c90d0f5a 0x92619a833b0492 0x235a186c3110619 0x7c419548bb8b9a) (w 0x247e00d891e926b 0xa824a2c21b0ae9 0x7e413d49499166 0x17dc540832292af)) (q (w 0x20ae300882a92bb 0x14824b3c91b0645 0x211c1c142818502 0xb960fd82e4908f) (w 0x15e428e49778436 0x260e20084dc92f7 0xdfa4c3c4b50e39 0x152c45349978752))) (q (q (w 0x1f3c14348a788ba 0x1e7426c40cb8196 0x267e12e89e689b3 0x9324b3c30512cd) (w 0x1f042b2424d8586 0x12bc1fe871c8f83 0x50e26e84d70286 0x4624d1c3190555)) (q (w 0x5240e649a781ea 0x18cc0ae49c1828e 0x271e1f983848c67 0x140a4e5c45d09b5) (w 0x1dd421a450382a6 0x14e029837a8eeb 0x1e0a4ecc3f311a5 0x13c23c1c5410a8a)))) (q (q (q (w 0x1b8a4f2c4e102aa 0xd841c149e7840a 0x27ce04581ec93d3 0x27f639185370dfd) (w 0x4bc09384af0f41 0x27fe2e68a4e8f43 0x47c07a807f0e39 0x8742c54a198236)) (q (w 0x279629689e48b17 0xcb2496c52d1259 0x8942c54a1b8606 0x282c0fe84fa844b) (w 0x98412f881283fb 0x14f44e8458b8b2e 0x274610681169027 0x2242511c3170d49))) (q (q (w 0x97c3e24a2d8cc2 0x268e0cc89a29463 0x268a51dc15104f5 0x1943b549a38b9a) (w 0x22c1158a98948b 0x8740df408b811e 0x6fe2278616811f 0x23f2115c52d0e61)) (q (w 0x17344b1452d80da 0x1cc647a87b88c2f 0x1d3a47ac4b31321 0x544614345868a) (w 0x22e111808a802b 0x622111c5af0ab5 0xd9c0c54007800e 0x62e49b86068313))))))) (q (q (q (q (q (q (w 0x23d21b3c52b10e1 0x15541a2452b88a6 0x561cc8014868b 0x6222adc0bd123d) (w 0x5dc3e941898682 0x181e1eb851a8683 0x4aa3a7c4af130d 0x14c43bd487181ea)) (q (w 0x14d438648c38e16 0x16cc15248f58a76 0x14bc39248fd8b52 0x258e2978738923f) (w 0x15e436b8a910011 0x104c431400983ca 0xa0c0ad86de8daf 0xfe426a4395872a))) (q (q (w 0xe601c84208dbf 0x218e0a58149054d 0x2582121c243013d 0x218c51149878462) (w 0xf6405049918b9a 0x7b2511c089025e 0x59c4284a49843e 0x18bc1554a4f89ca)) (q (w 0x17e42fa82fb0ade 0x9f2317c5cd0946 0xb5c3234a6984c2 0x101c23442c7858e) (w 0xb743234469894e 0x97c13e42dd8596 0x215e06288569503 0xb4616889350505)))) (q (q (q (w 0x37c14e804b0875 0x24d611c81b88097 0xe8400c801d068d 0x2a261ae8359150b) (w 0xfac2688883070d 0x220e32a835689a3 0x9740aa81510279 0x272547c2930686)) (q (w 0xde1af80370066 0x2ea54ac407086d 0x143028a978c32 0x263e204898e9533) (w 0x2a643ac8409086d 0xc240bc8814886f 0x1e8604287a08eb3 0x2a8e06080d10d25))) (q (q (w 0x192204ec0850139 0x24343d686f5042e 0x1bec281840901ba 0x1ef43f681f704ba) (w 0x5f606f817c83ef 0x2020fbc25d03ee 0x4fc14141df83be 0x1a9209fc1550db2)) (q (w 0x2e430846a5861a 0x68216ec2dd016e 0x2e413f46f584ba 0x16ac2da82a2954f) (w 0x2aa62ca84348547 0x4ba55ac5331181 0x21c51181270ff2 0x55429c81b88ff3))))) (q (q (q (q (w 0x2ade1a786be9447 0x14920abc53902ad 0x66e2bd819b06ee 0xd2a1bbc5ab084d) (w 0xfdc35e457b8742 0x14ec44f87748d7b 0x191a3bac17f06ca 0xb1c17e489f860e)) (q (w 0xfbc24184c885fb 0xbf618082fc8907 0x7b2180c0611269 0x263c54c4935848e) (w 0x2aee0ce89bc9573 0x1ee255ec0d3084d 0x19407247b981a6 0xb5c119832a957f))) (q (q (w 0x17e44a285f485af 0x2b0602f81b4928b 0x10ea561c6050ca9 0x1e4c1b28595118e) (w 0x91e12387f8958b 0x436086810b0fd9 0xfc2563ca110d2d 0x9c1ab43f181ba)) (q (w 0x29fa564c38506fe 0x13d253fcac90cae 0x1d22565c025004e 0x1be2566c74b0a52) (w 0x2b3e3c987990812 0x144a464c9071191 0xdea445c88b052e 0x15628d851d00aa)))) (q (q (q (w 0x2a62483c3050645 0x4cc2634ad1814e 0x4dc34b4ad387e6 0xc0c3804ad5826a) (w 0x2b6618385f895af 0x1b2456dc44f0ba9 0x19ca56ec925090a 0x22e407680bd0fba)) (q (w 0x114c17086c901d2 0x1c9c42282908fbb 0x173c2a989130fba 0x21d2148cadd0efa) (w 0xa4439d47dd826e 0x154c298850e8523 0x15dc474450f8aaa 0x10fe2d1843e8aab))) (q (q (w 0x1dca422c5271349 0x172441b42918522 0x21d601281b0906f 0x182c331847f1531) (w 0x122c26a48e9800a 0x12d436f49a5895e 0x12d41ee84d48dbf 0xf1c1e48aa887bb)) (q (w 0x111425c837c878f 0x60e0c188d88793 0x2124173c2e71101 0x65a424c897100e) (w 0x8a418d41978262 0x1ddc29b876e912f 0x641be48d98e12 0xff444a4aa987ae)))))) (q (q (q (q (q (w 0x10fe2ce843e95bb 0x26224ccc2331331 0x1ea256fc2d90592 0x124420f47a98626) (w 0xb7c51d4ae19512 0x252e4a584429477 0x2b8e2d285b51429 0xbda21bcab9086d)) (q (w 0x11ec1c64ab98572 0x105c13780b295cb 0x6b43b084d495cf 0x1d862f7832308f2) (w 0x12a415981050ce9 0x17e44c48805094e 0x2ba62b785f6820b 0xa9c11088a50345))) (q (q (w 0x229c3e385a5054a 0x22962e4845d0bf6 0x15f23e3c5fd0f8d 0x27022bec38f0762) (w 0x94c4e04aeb8a96 0x7742de8aa49383 0x7760f481470296 0x2ba2552ca1b0cf5)) (q (w 0x524379851d0606 0x2baa576c5c7029a 0x208c0bf86d11516 0x21f434a87e715da) (w 0x5c008801b0cfe 0x2a92545c4550b8e 0x5c008801b0a96 0x2a942a086f2954b)))) (q (q (q (w 0x2a940ee86d4954b 0x4400d867f1516 0x1baa3f3c7e7002e 0xcb436888a7100a) (w 0x17244314a8b8606 0x5c008801b0d16 0x1f9c373867f1516 0x4400b81dd0d2a)) (q (w 0x150414041dd8036 0x5240ee86f30b8a 0x5c37e87e7029a 0xaac181868a83bb) (w 0x52c00d854185f6 0x5242e580170022 0x172c574851c8b8b 0x1bcc2e28149029a))) (q (q (w 0x52400b82808b8b 0x124c26a4281829a 0x4b407f84590fcf 0xaf428f839907c6) (w 0x15bc24d86eb13c6 0x5242fb85f9151a 0x6c00b81e9029a 0x1734345831b0606)) (q (w 0x78c2e286e70502 0x44379867f03d2 0x17ba07fc01b002e 0x233423c84930eba) (w 0x16ac29e835f083e 0x5c008867f0b3a 0x4b622c838f0036 0x124c2f782db003d))))) (q (q (q (q (w 0x14941eb84d508f2 0x128c3758459025a 0x5340a485f90936 0x5c008801b0cfe) (w 0x1ed42e1828e825b 0xb0c16a82db0daa 0x10d20f1c1470296 0xe9a1ccc40708c2)) (q (w 0x150c36843a78756 0x1bdc370866112be 0xc0c4de868a8b8b 0x5240a5812d05f6) (w 0x6c33f80ff0de6 0x412096c0170022 0x7d41d785c504c6 0x12a425383251236))) (q (q (w 0x1ebc1818a0d0bda 0x14942e6868b0bde 0x1b9c0f1812d06f6 0x1bdc370814d0292) (w 0x5c00886f30cfe 0x19d2082c0ff0036 0x103c4a5412d875e 0x5240a58541089e)) (q (w 0x5c008801b0cfe 0x12ae2f184aa8b8b 0x41437985cb0b89 0x14542a085f6820b) (w 0x52c07f81050ade 0x4400d867f0292 0x17c207fc6f3002e 0x1ec2082c42108f2)))) (q (q (q (w 0x1b5228ac1470296 0x51c55545418f62 0x1d8411d45c5829a 0x19d419184590262) (w 0x17cc480864d0dd6 0x2274330849b0946 0x158c2b9857112d6 0x171433e836711c2)) (q (w 0x17b41cc83af0abe 0xd9437b86e10bde 0x6c00b852f03c6 0xa5c3cc423b8022) (w 0xc8c2f98ace8bc7 0x19ec0bf81ad00be 0xe0c021823b0a8e 0x17b42af8501069e))) (q (q (w 0x16fc0a6814703c6 0x3fc29783650dde 0x5c00881dd0cfe 0x116426a41ad8036) (w 0x12fc24d864d8dd6 0x16542f7843508f2 0xd3c1bf83eb0a1a 0x78c2f6855f0a02)) (q (w 0x1bbc2df814d028e 0x209a286c3650a5e 0x10d40308399097e 0x151c2ca867b0bde) (w 0xf1c28681ad0a22 0xd3c1bf83830752 0x16fc2f6855f0a02 0x1b840a681470dde)))))))))) (q (q (q (q (w 0x14bc0f183650dee 0x19fc0ee80ff0476 0x53600b80110036 0x17bc23c84bf0c99) (w 0x6b624d83eb03c6 0x6b41cc856312d5 0x1b841e385ef0bda 0x266c0f183650dee)) (q (w 0xd9c470821909c2 0x13b42f641ad8a5e 0x145434a837f101e 0x5340f18365035a) (w 0x6c33f80ff0a5e 0xe660ee80170022 0x18dc21c84090c11 0xe541cc88f9030e))) (q (q (w 0x9c02185150d2a 0x69c0d6838506fe 0xd9c470854d0432 0x8ec0a684e709c2) (w 0x1b841b2852f03c6 0x4400d867f0dee 0x3fc28285d1002e 0xf240df402783ba)) (q (w 0x536227840f0b9e 0x4161a784ed0209 0x19a4005836d0cbd 0x1b8427484630152) (w 0x24c42f784e10dee 0x1fb405a810502b6 0x113c0f1899b101e 0x1a2c12e852909c2)))) (w 0x442828681029a 0x4433f801b002e 0x2e07f80170036 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,10847144930335655264275),(4,70126220897294127646212265),(5,7084283877570961391669),(9,119860593524869),(10,122059683496071),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(19,12886237271),(23,468412297619251205),(26,98967322140813),(27,8412652158497456267406),(28,990910678431998085),(29,6308880455),(37,423386197420032007),(40,999905232430735528),(41,117661570228367),(42,74357719601440902302318798),(49,17181909238),(65,1067447680156934276),(69,9076838540038198648975),(71,126455716831369),(72,1769619),(74,1761428),(75,6778486829),(76,3837314625581896466439),(78,936828446482432135),(82,2150175606465212449601667782262828),(86,126457663250575),(101,815247201072857245),(106,53332622925904),(112,2150158270771006118239627001348102),(117,35737685082132),(124,9224371956933029240979),(127,12886237286),(134,418865005472260125),(135,418870503634346005),(150,269902968640626434001976442908),(158,1182075622925584638699248678375628351238979588),(159,66498889540674337745838121),(160,262474119626695511910847709250),(161,9445849982156702154872),(162,2040039),(166,126458267099270),(171,55531914207237),(174,10773348923201055662084),(184,810742502202318980),(185,1026915284316102788),(186,1026919682631049348),(190,391843407506776071),(193,4058752127208975163439),(194,468430991934283783),(196,262470492369517728868474404903),(197,459418844273319980),(203,292763115588919313),(205,9076838540037728886919),(207,274853822140296724579724247084),(208,454896551270432809),(209,1035923583082487942),(210,73752887702700670584455300),(212,2398355985748178935849),(215,454899300183744553),(221,7382507575),(223,14899929271),(224,32071195364873945711627603399510704172),(226,35737819324436),(227,1652879341253935148),(228,123158255804585),(229,1026921332502495364),(236,1806001728584532012),(238,12886237304),(239,918837137985609860),(240,6510190624),(241,10939277373),(243,53331481591825),(245,12885778485),(246,102266259734690),(249,463926290647785513),(251,262469584900308693211339366420),(254,604186074354943536044875063464),(256,9445804950009255952588),(258,238715522013962260),(264,257522661737749244834262409248),(273,16845824094),(274,1153051262549614759),(275,8191345249716041629844),(277,463926291520200745),(282,831924723608170158329017245737),(286,7969876226739861700640),(289,62871263900931769836355724),(291,8265105219807486288008),(292,1153027620096778402),(294,106114683756605),(300,53332488675408),(319,454892702778163205),(320,1108013067185864867),(322,1062975421309026468),(323,103366241058964),(324,616567892304239117781417164996),(328,7181353014),(336,12752183462),(337,116011228913830),(340,779213455781740692),(350,71939646596776409890603142),(352,9224227824150620029085),(354,14905446628856040955950),(355,14905446628856040898589),(360,292763115857379348),(363,292758717542432797),(366,262463237855265752723526688774),(370,269902967459890680502558244892),(371,869298644079485090),(372,869298643609600157),(382,122105418783585388170838045),(384,468410098126192657),(390,869299743725289634),(391,106115691282594),(395,105015642783906),(403,981897982156013608),(406,463904850171043881),(408,15101255878),(414,80273342496835),(415,16711983287),(416,752158319288500311),(417,1491011),(418,3689794720588882346055),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,124804368744580),(427,1459221259950268420),(431,125358017388676),(435,60480052568151),(439,468430992672546863),(440,12027736550504854511622),(442,999917878962151559),(443,1112523263144657044),(445,117661570228358),(446,126457663250566),(454,15053020595190753755202),(456,923326993851793540),(459,932334193106534532),(461,6778527789),(462,986377388634980484),(463,8412706195644597207197),(464,119860593524899),(467,57180846399558),(474,9445804950009255690412),(478,436884902143926289),(480,1842008532686258180),(489,4058707082415199346758),(490,50581897322528),(494,1013430876934627518),(496,8117540285413053407380),(504,14647106643980540108804),(518,1751951388109856789),(528,120960776175764),(532,34088551882774),(537,3837386685926324232233),(539,3468379714419549061124),(542,74357424381469331744735380),(543,1103503968993730758),(544,122060287959238),(547,135802303979668),(562,1801492083522560018),(564,50583642497050),(566,16846135482),(570,14765711541),(574,53332421115933),(577,53331481591837),(586,1153045214162165917),(588,824225259175288919),(597,262472306053458114634320543810),(614,56631157776435),(616,77681785935979920692674568),(620,77379554481075717401903156),(625,218259904036963),(628,490947890223923237),(631,147019596890410258641206522568857549652012),(638,1062977070777794724),(641,2150098843603716500108249126813702),(647,544994385696464934),(650,1482915),(655,1071984270166769830),(657,125906229469331),(661,127008694263970),(662,123706400710796),(672,97867542061108),(676,77682671420237203461447816),(679,945856537599049875),(682,9076843046387611984070),(683,7248289851),(684,74357498236005667501957255),(685,122060555919507),(686,17181909175),(690,1639370194458083372),(693,77380034150470326601253037),(694,130307430383788),(698,1648378493358686254),(701,65894242622850078675615876),(702,71335183682453949998563502),(704,135254628827351),(705,468396903785209861),(709,17614380569785721819540063253036343300),(738,129757943210147),(746,1769629),(747,3959857188),(748,1121530463204942039),(749,140750441807933),(752,140754200363224),(753,3800452665382124576807),(755,8523395679932774629508),(770,1751936540138848260),(771,74357719601440902302277839),(772,1769950938648330244),(773,1787965337157812228),(774,33551602663459632861003820),(775,1751958533056086060),(776,1823994134176776196),(777,1013430327178879174),(778,945855437886095507),(779,1044962122311065775),(781,468400752277233669),(783,3318037),(784,3350805),(786,3252503),(787,1842001935952134150),(789,3318049),(790,3350817),(791,8560329682331609342039),(792,3219749),(793,262473513614020486333089488900),(794,2028404386586195586886435954900998),(796,3252519),(798,3350823),(799,1769972931565568044),(800,14352044320389790793794),(801,1783483730447679532),(802,14499618272979467206722),(803,1819512527466643500),(804,1842030525603495980),(805,3984965149810598518789),(807,125358017388685),(809,7181320242),(811,3252549),(812,3318085),(814,3252551),(816,14942340130748496445506),(817,14610298737421724516418),(818,1824007332880343058),(819,1787978535861379090),(822,224307217989731),(823,136903963369620),(824,544992186539229222),(825,80273342496875),(826,262472305979671133941301526556),(828,936835043887792261),(829,756685010740740136),(830,1026900988382969956),(831,864771401797632064),(832,963850593599782998),(837,819735405523927094),(840,1035908187637710950),(841,1008886589873487968),(842,810728206269186100),(844,657604719426961424),(849,1031424932129833108),(850,1040437629076996258),(854,292763115857453076),(856,6913007695),(857,3984965149811403989012),(862,140752589619407),(863,3984965149812410720297),(869,4021858607171692167176),(871,118761685827767),(873,990910679371653253),(875,97867072176275),(876,3837377668281373466665),(877,544994935452770340),(879,1013430876934627473),(881,2150098844208105591415721020260358),(882,125358822563987),(884,1121522765549723795),(886,8117540269468389785732),(888,815249400767201437),(890,454896551404675113),(892,243207025469734916),(893,454893802491289620),(899,6174548013),(905,140750441906359),(910,1117012568181407864),(916,891803995416363143),(919,1107986125593821247),(920,1108019661034135700),(926,6308732987),(928,126455112474729),(929,92368977051688),(935,1117016417612955768),(938,1035926876180766772),(940,30240126918697),(941,1099004218327802025),(942,98966516015165),(943,1941725),(945,50582702825532),(946,1026919679208005684),(947,468418346409451527),(949,1116972980930379896),(954,4464575984431777882153),(959,1639370194458026028),(961,136904834859108),(962,9003042556542897725604),(965,4058752127206894788649),(968,1099008066954502340),(969,56631157776466),(970,108313439240333),(971,1098984424098644125),(972,56631157776406),(973,53332622811168),(974,1013432525396541492),(975,51682885394454),(976,68009087940328049276493959),(977,495453140528439366),(978,120960776290485),(979,119308286689320),(980,118210453495986),(981,135255031472338),(982,47832917008403),(983,6308765751),(985,9445746394416664862917),(986,9999646748),(987,6912958551),(988,1108019661034135714),(989,999917878961578119),(990,30240126828564),(991,92368976379944),(992,32947139744644019507281964),(993,136349442048052),(994,262470492037476332793191841836),(995,1121530462130938039),(996,134153036538003),(997,135252212498579),(998,1153027619291414685),(999,851279847053607069),(1000,604181235552049050617540902982),(1001,468430992404308006),(1002,1098981675453816980),(1003,35738289086496),(1004,105015844151461),(1005,463926292795285545),(1006,436884902009708561),(1007,122060488810638),(1008,869298644079460514),(1009,140750441922729),(1010,118209782366374),(1011,1013431976446263453),(1012,6174449693),(1013,6509994013),(1014,32989040254996),(1015,6510051357),(1016,1810492),(1017,1071984268623085677),(1018,35737819299878),(1019,118758598484101),(1020,67707741960663479440515208),(1021,1008923977631383694),(1022,29140413874205),(1023,53332153090118),(1024,13540387581146570522690),(1025,274854729019115366590001463342),(1026,53332152950839),(1027,140750441906338),(1028,53332622712849),(1029,73753072152123709762871444),(1030,1941564),(1031,32989040255012),(1032,1548396),(1033,1099008066954502308),(1034,34088551882790),(1035,495453140528414807),(1036,999904682607755406),(1037,1941596),(1038,1013416031312847010),(1039,3837377660034230853670),(1040,9003038032051945513128),(1041,35737819324454),(1042,14905446628855973748768),(1043,262472305868950137102397882384),(1044,663631),(1045,1013416031312691357),(1046,9003056068993060806852),(1047,35737685065760),(1048,1121523865933775031),(1049,1153027620096893090),(1050,1031445275443699845),(1051,136902151168178),(1052,1548380),(1053,30240126844950),(1054,6174646341),(1055,126457663250599),(1056,12282208403),(1057,7010586963918794817544),(1058,136903694753897),(1059,604184865318429912084599324680),(1060,140750441848994),(1061,73752887693693471329730708),(1062,1098977826827509908),(1063,391851654179504150),(1064,1044961022799282309),(1065,53332488675360),(1066,7382507579),(1067,120958896808083),(1068,7674638263315883761806),(1069,53332152991795),(1070,1031445275443626117),(1071,963862685744357416),(1072,9224480056518695641235),(1074,7248535643),(1075,864795044384964763),(1076,16712122600),(1077,7248240693),(1078,114360551874702),(1079,990912327162503316),(1080,122060489080989),(1081,1026940575633997924),(1082,3837138962656239099909),(1083,1212425),(1084,113260906021007),(1085,864776894657568821),(1086,1121531562716496053),(1087,73751559406503730701631636),(1088,106115355779234),(1089,1747451636101980164),(1090,8302025743849005637831),(1091,1098997070764212372),(1092,869298093988085922),(1093,33249297426088228964261943),(1094,140750441922735),(1095,140750441922705),(1096,1819512527936544812),(1097,74357239914028594649227462),(1098,981897982156111924),(1099,1076465876877131958),(1100,17181909207),(1101,2150190453584585897409895756611588),(1102,33551491928950896100589612),(1103,14905446627756126617644),(1104,140754200355032),(1105,1098997068482363525),(1106,136904634540215),(1107,16711950505),(1108,385063),(1109,1153045214162190431),(1110,633895426261130433643538620578),(1111,1153045214162247888),(1112,1153045214162247887),(1113,1564766),(1114,115461875736754),(1115,14496637061),(1116,1769605),(1117,127005875413167),(1118,16711999713),(1119,1040435979809603759),(1120,3837386689776091324457),(1121,8486511172590022500448),(1122,990895284665163924),(1123,727940178971584252433408524311),(1124,463918594536169494),(1125,9076843046387410083975),(1127,124806717800596),(1128,14430011573),(1129,468418346275381265),(1130,6510305342),(1131,135252212621487),(1132,9150611998933997396054),(1133,127006345191605),(1134,12282282047),(1135,468430992873930790),(1136,56631627538470),(1137,468430991934390280),(1138,756690503667785768),(1139,14429905059),(1140,262471398731841019023376564228),(1141,9002984000948427366533),(1142,16577659013),(1143,12953510054),(1144,819740898450972726),(1145,1035913683047817277),(1146,125355600846953),(1147,136901949841586),(1148,10846928735012546469897),(1149,968371786755506323),(1150,15235268791),(1151,118209647976595),(1153,1026918033095172228),(1154,1008892638194090080),(1155,35738154827823),(1156,990910675210543237),(1157,727940178971597763232290635782),(1158,47832447107091),(1159,1004420928095387712),(1160,106115490046128),(1161,876604),(1162,981897982155915292),(1163,53881573171255),(1164,118761685901510),(1165,401455),(1166,972895731106496695),(1167,1035926878462746676),(1168,3837386676580274069545),(1169,247725470584791078),(1170,876636),(1171,1026920232789540996),(1172,6174548027),(1173,468430992672219143),(1174,486445391383175204),(1175,3837377684772437008389),(1176,486445941273698372),(1177,468429892825489444),(1178,837766849014022289),(1179,876638),(1180,6308765755),(1181,53332622827552),(1182,6510207008),(1183,4362559520),(1184,468427692862652424),(1185,108312969494662),(1186,201217473757262),(1187,15100706952),(1188,12282282078),(1190,118761685827679),(1191,118761684983879),(1192,6510207038),(1193,7382720599),(1194,113811265822860),(1195,490925348289396781),(1196,6174679117),(1197,269902968788186869195566759980),(1198,13503476072002699640892),(1199,14905446628855839596585),(1200,35737349513248),(1201,1035927977974374454),(1202,981902380337037398),(1203,4362567727),(1204,135254830145734),(1205,2150168177918171692144604718940204),(1206,106115154485405),(1207,122060287959111),(1208,9003038047446651535492),(1209,56631359102998),(1210,113809185407112),(1211,2251617368972795316747496375877660),(1212,53332622712861),(1213,9076843046387410395302),(1214,6174547997),(1215,6510092317),(1216,14942340134597927993410),(1217,1153045214430691473),(1218,6509797393),(1219,35737282355232),(1220,262472003526792244406432153644),(1221,99515802632220),(1222,609136625549358428175966994566),(1223,51682885427219),(1224,15503646892),(1225,8117490733720443977873),(1226,114360954527884),(1227,490949539155984452),(1228,35737148137504),(1229,57181383442509),(1230,463901001544548359),(1231,35737819324438),(1232,7248289845),(1233,127005875388591),(1234,123709756735696),(1235,990912325082054796),(1236,1121515068565520532),(1237,126457663250569),(1238,9076770962401871954055),(1239,118757189099653),(1240,104465349951633),(1241,9076834030941080535174),(1242,262470492037476332793527459884),(1243,14496702599),(1244,140754200338648),(1245,2150170650171030010138756093460486),(1246,1040435979809603750),(1247,73752887527039391577047172),(1248,127556302217379),(1249,1098999270055903380),(1250,103366241173652),(1251,468427692258238472),(1252,6751976761970100199494),(1253,1153058408905818320),(1254,9003056068993060610221),(1255,136901480038575),(1256,8744603462786566275220),(1257,10537279621),(1258,135254427492550),(1259,1153052362329686097),(1260,468427692124217361),(1261,463901001544704022),(1262,16711925975),(1263,9187491980684071469264),(1264,140754200232105),(1266,486445391383273513),(1267,2150098844208105591414070947512326),(1268,109408386842632),(1269,123709823795381),(1270,14563606614),(1271,16712122537),(1272,436884902009765905),(1273,837764099563708551),(1274,1013431976714764495),(1275,16712122593),(1276,1040450275608510662),(1277,1843348),(1278,8412526037911579992116),(1279,1071984270166646950),(1280,1031423831812767891),(1281,16712007863),(1282,252559716987521837668862312452),(1283,1098999269854183571),(1284,16711606441),(1285,604186074354943536044875022504),(1287,1108004270019068111),(1288,11342610577),(1289,35738154885152),(1290,1098997070428741780),(1291,1044928033423761544),(1292,614084758006532751171148480632),(1293,463906499438485545),(1294,1121499673456427156),(1295,136904768397476),(1296,1013428677173084308),(1297,454892702644117512),(1298,1153045214430691533),(1299,1769653),(1300,923334691171475592),(1301,292766964349378577),(1302,262470492037476332793661743148),(1303,29140413816852),(1304,2150158270771006118239079124811820),(1305,1843336),(1306,30240126771220),(1307,1108007568822436055),(1308,12147966099),(1309,29140413947945),(1310,136903963369629),(1311,81917643251765),(1312,1117020816129425449),(1313,436884902144081949),(1314,9150242665829321703544),(1315,16711884886),(1316,860289795288826018),(1317,1098997070428668051),(1318,136905775153299),(1319,1044962122512277637),(1320,6174449709),(1321,135252212621478),(1322,8412679160296561352741),(1323,869298093987471447),(1324,1008926177124515936),(1325,56628540252207),(1326,136903292125365),(1327,123709488013469),(1328,7382769751),(1329,999917878962176183),(1330,468429893160902701),(1331,12282405028),(1332,32988905766931),(1333,1098994319703179412),(1334,490949539357368390),(1335,121502545199184),(1336,999917878961668231),(1337,17181909224),(1338,16712007873),(1339,67103352950438942177542276),(1340,34088551882799),(1341,5839142991),(1342,8560329705974398263431),(1343,17614380562366242903174474958121779266),(1344,32989308690452),(1345,990907379897245829),(1346,981897982156251268),(1347,9076870068535266394247),(1348,125908712800453),(1350,6510272574),(1351,17614035657403322253988199937570127876),(1352,117661570228361),(1353,468400752277356561),(1354,51683154124822),(1355,1747412049991974916),(1356,126112335646474244),(1357,4095641109555126394930),(1358,53881908641811),(1359,3800484172986658979881),(1360,15100608645),(1361,123155302629472),(1363,454892702778236933),(1364,1035947775090065607),(1366,292763116192997381),(1367,463906499438460969),(1368,3837386676580475396137),(1369,15101255863),(1370,463922444504588329),(1371,7268503610982702424105),(1372,864795043847962779),(1373,1040435979809603719),(1374,1098999269451923637),(1375,9933299847),(1376,468396903785332741),(1377,1463706163987136516),(1378,88859885128365020432220200),(1379,761194108864921616),(1380,11953958589105986699334),(1381,486445941138726917),(1382,8486529200182671515712),(1384,126113435359428612),(1385,53332622417937),(1386,702640713217089569),(1387,819747495520755752),(1388,6308716599),(1389,1761437),(1390,8302016732800855998516),(1391,262472003526792244406902038574),(1392,604183958476455248320439894221),(1393,118761014583444),(1394,123314344747336098625716290),(1395,968374535534575763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2654356,get4 s2654356 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2654356 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fb405a87f10845 0x1a2c227840f03c6 0x5c00d8011029a 0x141400586ef0b7e) (w 0x6c33f868101fe 0x52c2a080170022 0x14c4558400b828e 0x3fc4a785f881ff)) (q (w 0x9c00540ff8606 0xf343e2400b83ba 0x4162978384804f 0x3a400f80b5145d) (w 0x5c008801b0baa 0x6c340825d089e 0x7a0a5c0170022 0xfcc0824187945e))) (q (q (w 0x2844072869900b2 0x6b600b80110036 0x6c05a80cd030d 0x1baa0c3c0170022) (w 0x6c00f87eb13f6 0x9740c380170022 0x1641a788e283bb 0x116424980e70842)) (q (w 0x6b61b281ac8477 0x1bac0d687750cf5 0x14bc0c381dd0476 0x97400b80110036) (w 0x3a412e8186835b 0x52c0d686fd08b6 0x61e2fe89e08297 0x1a2a0d6c3d706f9)))) (q (q (q (w 0x4400d814b11de 0x52e0058149002e 0x52c0eec5150da9 0x8ee23d85ea8297) (w 0x135a1b6c4930841 0x122c26b437d8766 0x124424583a0872b 0xd2c1a484488733)) (q (w 0xf1e22689a88743 0x11e4242898b084d 0x116c14443c98b86 0x219421a42898b76) (w 0x3342104449880e 0x11fc52c891508b2 0xdb2231c47908f6 0x170c55e436d88b2))) (q (q (w 0x5625a80148a03 0x2712286c5c31385 0x194340451581a6 0x1ac340454180d2) (w 0xdbc108464d80ce 0xdcc2aa421189c2 0x19a640584248cbf 0x29ca01cc03d0071)) (q (w 0x103c1e346e18a96 0x122c2488aa8878f 0x2a2237bc4d709b6 0x179c222846b07be) (w 0x2ca3b0c5cb081e 0x123c00945af8b5e 0xdcc4494775892e 0x124451247b18b96))))) (q (q (q (q (w 0x7ec0fa832a9017 0x187e30f80ba83f7 0x47a431c0cd01c9 0xd5a432c11910ce) (w 0x180426e43a5874a 0x224e16d8a2a90cf 0x28da466c5fb1371 0xfdc4ef48e3895a)) (q (w 0x245625b8a889203 0x108a4a5c2530399 0x3341b6494f891e 0x1fe410e872886db) (w 0x3a210ec0850ff6 0xb6c509472988b6 0xf641d988948ff3 0x1ed4211498b88d6))) (q (q (w 0x28824d4c479090a 0x122c44a49b986b2 0x272c26b83f71387 0x17ec22e880b0f3a) (w 0x272e0d68440938b 0xdc24efc5b50f55 0xfdc56e437180b6 0x278e25984d693c3)) (q (w 0x1c8c39287550ce1 0x1bfc2988816941b 0x1a7403081049443 0x8041f58401144b) (w 0x2834510856f0a16 0x1c8c27086ff1016 0x2892506c4590e4a 0x1c941f584010eaa)))) (q (q (q (w 0x137c2b788169443 0x16fc2c9858903fa 0x13620fec6ff0a62 0x157c2b385eb08f2) (w 0x1bfc5068a2103fa 0x7f64e2872b0e4a 0x17dc17d8811066d 0x164c2c8855f0ade)) (q (w 0x28ca0fec1fd04a6 0xfac3aa810500b2 0x2714395872503fa 0x202c4e141058c02) (w 0x7f622589e31162 0x416082871f0c02 0x111219bc3790d9d 0x17742d1851106c2))) (q (q (w 0x1366270817f0b8e 0x1c8c26c87db0e3d 0x1cac2fe85e10a8a 0x1c942fe88a089b3) (w 0x20da26cc72b09b2 0x136438b87c70b4a 0x136639588450e56 0x1cac26c81870dfd)) (q (w 0xba226cc72b08b6 0x137e3e68807048a 0x164e35b875d1455 0x2ca2eec7b501c9) (w 0x2b8444a47cd84e2 0x1ec447188118b7e 0x112c48f87650b96 0x11cc2db47b1881e)))))) (q (q (q (q (q (w 0x1092057c0af0886 0x103c05784230ec2 0x2be27285cb0b7e 0x1e42239c5cb0cbd) (w 0x22542b3ca890ace 0x293c34a80af08e6 0x14ec27286ff14fa 0x16fc29386d5123e)) (q (w 0x16bc23b465f8eca 0x106c54484b701fa 0x1ada07ec40f083a 0x11e42428427018a) (w 0x16fc27c855f0bd6 0x1a54239840f01fa 0x1bfc2938a7d149e 0x1d9448f84e50a76))) (q (q (w 0x1ec439040fd8cbe 0x3c05740fd81fa 0x2be24589e0801f 0x106e2e5844f146d) (w 0x172c4c583d712d1 0x107420d8894883b 0x1c7a20dc3b31316 0x11e41f5841b04b2)) (q (w 0x1c8220dc0af0e42 0x21409440af815e 0x262c2278441035a 0xfec44a846f0836) (w 0x113c22041ad8766 0x12f40d6840307ae 0x7f20d6c3b31316 0x6b60d68721099e)))) (q (q (q (w 0x6b438f8259015d 0x2672057c47907d6 0x12e444a41ad9256 0xece22081fd896e) (w 0x237a20dc0c10d29 0x14f4239441d82ee 0x17d41e7837e88df 0x272239c4a507da)) (q (w 0xfb4261409d80ca 0x25dc2fa44cf894a 0x17e42f782af0bd6 0x136c05784d68b5f) (w 0x1d861bc89f88cbf 0x23aa3d8c5cf0f95 0x24434a47cb81a2 0x103c221859d0f96))) (q (q (w 0x3444844817889e 0x205e2598816906f 0x153407f81050e31 0x12c439288110e2e) (w 0x1d8430986ff0d9e 0x205c033804f0f76 0x3fe2e8844f081e 0x1f2c1a78a4b0d29)) (q (w 0x110c1b0859d0706 0x103c0fe83b30f76 0x90a082c059089e 0x2b8c05980fb0246) (w 0x1a453b86950182 0x261438c869d00ca 0x125c1df86b70eba 0x1b542f78105071e))))) (q (q (q (q (w 0x2bc23c80fd081e 0x8e42c940af889e 0xd3c4f48444820b 0x103c21184210b3a) (w 0x1a744a68ad283fb 0x30434a89b7009e 0x2bc41b81fd0f6a 0x113c07e80ff0e42)) (q (w 0x11ac54240af80b2 0x30433783c7142a 0x1114507804f0d2a 0x16ec2e389dd0f96) (w 0x113c20780af0e56 0x39a057c44f01da 0x1ed407340fd819a 0x7f62e5844281ff))) (q (q (w 0x23ea121c75d0fe1 0xdbc2fb43b381f6 0x110e300880a878f 0xef2235c48f134d) (w 0x7fc524454d8606 0x26ac2224593856a 0x86c0e34613941e 0x254c2fc89450e7a)) (q (w 0x1b450b41c7894e 0x10d42ca88c68d9f 0x1cc1e147cb8876 0xad414543c386b6) (w 0x170405888db04ce 0x16dc15f88da8163 0x99c27285cd0162 0x27340f640b18b82)))) (q (q (q (w 0x6c2e084e50332 0x2c62e68a530162 0x6240bc5c11399 0x16dc2088a89105a) (w 0x14641bd82ab057e 0x205c0f685c104ce 0x173414084e50c2e 0x21441a346178aee)) (q (w 0x250c45a482d89fe 0x674416816f0696 0x99c05886170a42 0x173414084e50b82) (w 0xd240b7882c8a43 0x139428e851b033a 0x173414080b10b82 0x250c46842818a42))) (q (q (w 0x139414080b1105a 0x11b423a40b18b82 0x103c2db80b103d2 0x173427282670502) (w 0xde42ac40b18b82 0x126c1d041e98b9a 0xa040f480b086f3 0x200a058c53d09ca)) (q (w 0x17dc10a83d108c2 0xebc48983230bf2 0x85616a85ef1342 0xa062458491064d) (w 0x224a1d0c26d0fb1 0x170c3dc446d8472 0xb6c16a80fe8a3b 0x84c1d487c48a43))))))) (q (q (q (q (q (q (w 0x24a419583250be2 0xabc17243d587aa 0x114021884e855f 0x25741d7880085cb) (w 0x17bc23085ef0bda 0x15662fb85f907a2 0x16de1aa8acb070d 0x1e6c26280a5098d)) (q (w 0x135402c84d0814b 0x116407e80cd0cbe 0x1c9c2ac875d0926 0x1ebc24d83030e36) (w 0x1c7c38b88050e42 0x17ac1a98996898f 0x227432383a70c22 0x7d42f643538ae6))) (q (q (w 0x185e16c832309a3 0x10bc1318a9b122d 0x1eb446484a706a6 0xa4c1a185530bf2) (w 0xd4a3cdc18506ca 0x17cc4c78793080e 0xd940c2879b060e 0x1e6e14983430aa6)) (q (w 0xf2c2b2835506fd 0x18323dcc5530cc2 0x1a1c32387b90712 0x2b223ecc5530c92) (w 0xe9c33083cb0b6e 0x196430887d90bd6 0xd4c2fc83090c8e 0xd0c2a980df085e)))) (q (q (q (w 0x29b21a9c4090526 0x10be1d385eb0752 0x1ee41e587670c15 0x10d420384090f8a) (w 0x262434385f50876 0x10d632386490c86 0x16de2fc821b0be9 0x1d9e24584910e39)) (q (w 0x1f223dcc53f149d 0x9c41d947c98b86 0x155629e85548767 0x3f220bc4170889) (w 0x152c367444588b2 0xabe2a882ae8d9f 0x1e2a306c5530c19 0x1804424478b8a62))) (q (q (w 0xee61dc857c8fb3 0x10f2004c1db0011 0x24941ea41db941e 0x2194101811e87ab) (w 0x1e544324035806a 0x194c0a0859a887b 0xe3425389448283 0x7e4407457d8d1e)) (q (w 0x19d2329c2df0bda 0x20062f585ed05c6 0xd241a5891d0d15 0x20de23085ee905b) (w 0x6c20f8c1f109e1 0xf2c30648459246 0x17d4261889d0436 0x33c14343cb8bf2))))) (q (q (q (q (w 0x213e45e88a49093 0x1762450c0c5140d 0xdf445745d98a8a 0x12c4480437d8966) (w 0xee1e6803a914b 0x426084810b0bdd 0x85e10b821b0a25 0xe961c283a50705)) (q (w 0x11da1cac4af0729 0x23da1e6c0f5091a 0xdec4c6448d84de 0x144e2fe880686f7) (w 0x1ef2172c04105c9 0x27aa16ec80f05ba 0x2722403c4110916 0x29aa457c3650946))) (q (q (w 0x14a449848bd8b46 0x197c221879c918f 0x158c53285ec8cbf 0x17bc08185ae9193) (w 0x128c23d8469098a 0x16be25185b68207 0x10bc2b887af01c1 0x102420383650a5e)) (q (w 0x16de1b1894081c3 0x24d21adc35b0841 0x12cc26948df84a2 0x17662dc85d889a7) (w 0x1c7a475c7b501d1 0x1c6409a80af10a6 0x23ac24285d109b2 0x136622d89c50e42)))) (q (q (q (w 0x17b2475c4a11275 0x1a344a248f783f6 0xabc2f7468d8cc2 0x16fc40942af8bd6) (w 0x17bc09685ec9203 0x20d44658694825b 0x1adc07f84930ab6 0x135207fc45909ca)) (q (w 0x17bc34e84790802 0x14f407f82db08da 0x1a5207fc4590b9a 0x34406085b51576) (w 0x17e44dc881105f6 0x126c3ce84b5095e 0x1a5207fc45901fe 0x22e415080c1033a))) (q (q (w 0x156e22c831301d2 0x3fe39080ff0e32 0xcc34e836d0209 0xce06880e700d2) (w 0x4161b682430841 0xd8c26a849b0315 0xd7c1c1849107fa 0x39c02c8105069e)) (q (w 0xbec3d082aa820b 0x1a542ac869d033a 0x33406082db08da 0xe6c01981050f6a) (w 0x2bc38f855b0e32 0x1734282871b0e4e 0x3fc4fe872308b2 0x13643958721034e)))))) (q (q (q (q (q (w 0xd740b687848067 0x2184150819d0d2a 0x17342fc822305f6 0x2bc019871f0946) (w 0x183207fc5bf09ca 0x41626785ef0e7a 0x109c401834f08e5 0x34408284790902)) (q (w 0x16d4137819d0d2a 0xa8453085af0b4a 0x40c2fc82fb054a 0x1a940f780ff13fa) (w 0x141438d87270daa 0x1c7c25181a70b9a 0x136439580af0066 0x10d42f640ff863a))) (q (q (w 0x2941c4803b063e 0x1c6c393839b0c1a 0x24e42fc85af14c2 0x1364395853b0946) (w 0x17b42408564820b 0x294343831f0bde 0x24e42fc85af0c92 0xd440942238946)) (q (w 0x1c1c2f684790abe 0x1c8c2df822305b2 0x25e435b87b5020a 0x1c7c25180ff0e32) (w 0x1c9c0d38033015e 0x27fa019c5050e36 0xbec2fb856f0a86 0xcc37f81950542)))) (q (q (q (w 0x32606489ae8067 0x19d4564889307e9 0x1c1c32a866b03ea 0x10bc4c486411002) (w 0xc1448f875506ce 0x17d44a985f70952 0x1c9438d872710aa 0x136439580af0e3e)) (q (w 0x38207fc033097a 0x1e643c985951256 0x1364395871b0e4e 0x238403088f8820b) (w 0x100456483850d3a 0x11e422c84d507d6 0x19042f7863b0caa 0x126c2538adf0cc2))) (q (q (w 0x247c3aa842f020a 0x1cac149871b0e4e 0x15cc057871f09b2 0x3fc01987250ae2) (w 0x1ffc02380e081ff 0x247c3aa87990fa6 0x1c9c38d80330e4a 0x1cac057871f0946)) (q (w 0x1c7c25185f509b2 0x3fc39040e1815e 0xf5426440e181c2 0x130a07fc48505b6) (w 0x1c92082c48112b2 0x136439580330932 0xa82111c0af0e3e 0x11640768339011e))))) (q (q (q (q (w 0x1c6401986010626 0xce111872101c2 0x2b0a047c9810be9 0x2b24172805f131e) (w 0x23241b185b70942 0xfb42ca843b06a6 0x23044018a7b06c6 0x29840818ad9020a)) (q (w 0x1c7c40284a30b5e 0x1c5c38d8727015e 0x14ec01986ff0e42 0x38626c872b0dfe) (w 0x1772111c5e30fa5 0x16dc02c8259090a 0x201408182231006 0x17e41848a61020a))) (q (q (w 0xcc38b87270e36 0x1c84057871f0946 0x2984111880307da 0x17e40818309020a) (w 0x2014251871b0e4e 0x2bc38f80330e2e 0x11ec40d42438e42 0x29842b788030b1a)) (q (w 0xfbc1f68a8d0612 0x94c38d872707d6 0x14bc29388050e32 0xcc38b80af0e3e) (w 0x1cac12180e10e42 0x2a3438f42e589b2 0xba21a9c721015e 0xf1412988890012)))) (q (q (q (w 0x11ec24288030d6e 0xc2412c810514c2 0x13943ad82e506a6 0x1d9448f852f0b7e) (w 0x201438c82430a4e 0x1b54057871f0946 0xcc38b871b0e4e 0x38426c872b0e42)) (q (w 0x20e10680828013 0x1d740198a130e2d 0x1cc20d80e681c3 0x2422c89a5112a) (w 0x1b44368089010a 0x4c434e84010a5a 0x1ce35b800901c2 0x1044235820907c1))) (q (q (w 0x135420089e1087a 0x124c1b685f90936 0x1c5c18180090f6a 0x1c6403981010066) (w 0x38622c800880e7 0x6ec29d879b098d 0x1bfc057871f0c2e 0x1c5c18180e100e6)) (q (w 0x136439580330e32 0x14c44b78ab08067 0x1804070865e80e7 0x2b2004c0090066) (w 0xb9c19c403387c6 0x922056c5fd066a 0x22b41da40af8dce 0x1932070c2ed04a6)))))))) (q (q (q (q (q (q (q (w 0x7244a384590dca 0x8a4070854701a6 0x1b9c05787e10672 0x18040e440af84a6) (w 0x5e442240af815e 0x8263f0800881c3 0x2592106c3ab1079 0x135c26d848b07ee)) (q (w 0x150407242299016 0x92644083328487 0xb9613183070565 0xb9e2d185ab0e61) (w 0x3a219ac0cd13f5 0x12c21b4353947e 0x7b410e867c8713 0x1bbc09380f301e2))) (q (q (w 0x201439b421d80ea 0x1bbc18783170e92 0x12bc25a88728757 0x12e425b8872876b) (w 0x13c04d83e887ab 0x15c1eb80a08137 0x21ba02bc21f0136 0x3cc093409b891e)) (q (w 0x4444d882e8843f 0x3c4032867c8223 0xf541da8127043a 0x1f3210ec07100ee) (w 0x7b433e8471017a 0x21c042812310e6 0x1dc03a86ef0112 0xeac10e412380e2)))) (q (q (q (w 0xed43bc80750246 0x48e03b83d50ede 0x1bbc03a830f025e 0x179413882c0843b) (w 0x21cc0f682e90cfa 0x8740448087010a 0x1dc03a86ef061e 0x454160421d80e2)) (q (w 0x19f42f280f904e2 0x21c042887303da 0x1dc03a86ef0112 0x48c097812300e2) (w 0x225c110805681f3 0x15e377831703da 0xc5c02b81e51031 0x1f7c43940578dde))) (q (q (w 0x874091807700ae 0x4a202bc07501f2 0x1c402b867d01e2 0x44c23b40578246) (w 0x106415f82bb0166 0x48443981ed0cfa 0x15c0448087010a 0x1dc038812301f2)) (q (w 0xba202bc6ef00ea 0x12441ad40f9862a 0x8bc2ed86f48227 0x15840e04115953e) (w 0x1bd452d822f03ea 0xf32090ca9f13ca 0x4144da4123895e 0x17ba094c6530bf2))))) (q (q (q (q (w 0x2adc21041c1859a 0x49a0f2c4790bd2 0x2a7210ec12b07ce 0xb842f6422184c2) (w 0xaee02682a084e3 0x202a15fc4790bd5 0x692160c60108b2 0x16742d488ed1416)) (q (w 0xc5628e8008834b 0xc2a1d5c96d0011 0x7e4141430b8ca2 0x23121dac2df0bda) (w 0xf36122888105d2 0xb3c08181050795 0x40e24285ef05c6 0x17ba0b4c1691091))) (q (q (w 0x67a167c5f9049a 0x18fc185419f8902 0x13ec10589d085c7 0xb1441242a98552) (w 0x2d40f242c5930e 0x19220f2c5eb0d66 0x1fc409f42d985b2 0xc4618888be8617)) (q (w 0x147a1e5c5390615 0x1f3c08f43d587ca 0xfd616a830a87d3 0x10d220cc9790d71) (w 0x62e0c5841b86c6 0x15b207fc83701fd 0x31c14744718416 0x1941a540c784d6)))) (q (q (q (w 0x108a064c0e70192 0x11de2dd845b117a 0x107a261c49d1529 0x11362dd840f089a) (w 0xd6e009877506b5 0x6a2263ca6509dd 0x119c15941a985aa 0xace1e8860d1006)) (q (w 0x137a233c7eb0d75 0x10444a744c98bfa 0x6a618181a889b3 0x1f1226fca1d0011) (w 0x11e412c44ef91aa 0x1476009857a89f7 0x14b64b885b5137d 0x1b4c06d803914d5))) (q (q (w 0x36e47287028073 0x15063a282db0d81 0x1832255c3d10955 0x6428e417982f2) (w 0x1b044bf87448a3b 0x343dc837a8ab7 0x12dc52c437b89ca 0x15ee32088828adb)) (q (w 0x168e16f89570bd9 0x1fe42f7810b04f9 0x22822edc2db04ba 0xbbc00445dd8926) (w 0x4cc447869a85df 0x217c2fc82fb098a 0x17f444c84850bfa 0x1322099c6b50e16)))))) (q (q (q (q (q (w 0xc9a099c1330da2 0x178e1ca84430d7a 0x4ce09985fd08ae 0x222f2ca89083d) (w 0xf24004463b944e 0x194643b85b68793 0x26c23582f10101 0x11bc47a40818726)) (q (w 0x12fc34643938e82 0x23dc44843ed87da 0x197e1ff80a288df 0x4c449f81fb1311) (w 0x1a1e1d784a90cea 0x4c40fd841b12d5 0x24e417d88710d6a 0x17bc1d786870bf2))) (q (q (w 0x2416a89a112ce 0x1a6c381845f100e 0xff42008601064e 0x1c4438284d509ae) (w 0x106e38582810f4e 0x10d43d285a30011 0x29ec01d8599080a 0x200c31b8ac48d1b)) (q (w 0xeec43246958c8a 0xdb406688db03de 0x1e4c35a870f0c1a 0x1c1434a840708fe) (w 0x148234ec3a30e22 0x1a341c285ed00b2 0x71a290c03b1052 0x101c2f787070f26)))) (q (q (q (w 0x1c1429086950d3a 0xc0c17d83a30e22 0x110c38182ff060a 0x1c0c56b85f50bf2) (w 0x12bc19385f90886 0xa043d3841b0936 0x1d0c04a441b8e16 0x12be52f8008812b)) (q (w 0x1e42290c0d90011 0xb543f7468d9512 0x1c0c3df80cd0d6a 0x1ebc380469d8266) (w 0x9ae13580088d4b 0x26fa34ec69d0e51 0x16ac2da85df09ee 0x11dc01c87a50842))) (q (q (w 0x28c413e40398b76 0xc94195821305a2 0xb4623d84c48427 0xfa223bc5990b45) (w 0x21433d40d981b2 0x7fc10588590786 0x3c407982e905ea 0x1dc3688119023e)) (q (w 0x4742c9812683ff 0x21404f88df01e6 0x7fc06b80c50cf6 0x27e03b86d1132a) (w 0x44a08ec5bf0acd 0x22089c45901a2 0x57c00441ff85e6 0x82e3cb800882bf))))) (q (q (q (q (w 0x22146c28d0011 0xbb4004428b8516 0x34e069800885db 0x22147c28f0011) (w 0x30c0044287850e 0x2fe05f80088187 0x22067c0cf0011 0x170c00442f38b7a)) (q (w 0xf0e2e0800885eb 0x220b1c1630011 0x9cc17c426784ce 0x9a6134800885f3) (w 0x22175c2eb0011 0x5ac004416582ca 0x5be0b7800882d7 0x5d20b8c27302e1))) (q (q (w 0x1e94004417584e6 0x13de398800887d3 0x222a4c5490011 0x2344004456790fa) (w 0x16f642680088b27 0x222e0c87f0011 0x228c00445c391ae 0x1ace46780088cf7)) (q (w 0x2235bc8ff0011 0x1bb400446bd9042 0x1b5650080088da7 0x22376c7d50011) (w 0x1bc400446e58dca 0x1bc64f580088ddf 0x2237fc8b50011 0x28e400446158c2a)))) (q (q (q (w 0x1a8e35180088e2f 0x2223ac4750011 0x111c00445238a46 0x1c6650f8008888f) (w 0x220e4c1c90011 0x2a0c004471b924e 0x72e0e580088e3f 0x221cfc39f0011)) (q (w 0x22ec004405180a2 0x1c8e40e80088e43 0x22065c0cb0011 0x1f6400445158a2a) (w 0x1c9e13988648e4b 0x22280c5010011 0x1f24004472994ba 0x143628680088e57))) (q (q (w 0xd2058c0b10011 0x9cc21e403584e6 0x1cc640b8008887b 0x2239ec8070011) (w 0x21240044743917a 0x1d6e53380088eab 0x22056c0ad0011 0xb9c00440af815e)) (q (w 0x31e063800885cf 0x6920b4c1690011 0x14b400441a584e6 0xe601c80088a5b) (w 0x27a004c0d90011 0x2a454b409f84e6 0x12ac2fc40d9881a 0x1b9c39242738bee))))))) (q (q (q (q (q (q (w 0x20a401d8384881b 0x1d76373882a8957 0x161c0d282b70549 0xce43f1824f1102) (w 0x8a424d85f905f6 0x104437384591066 0xb842f6855f0916 0x69630083f712ca)) (q (w 0x180422c87f109b9 0xb0436082e1034a 0x69637387230eba 0x1db2114c3070a05) (w 0xbac14741a5834a 0x16fc2f2424f84d2 0xb6215bc44b081e 0x16543c942c18592))) (q (q (w 0xbae068885c85b3 0x7c2281c00b1059 0x26d42fb41f183ea 0xb7c26881b08b0f) (w 0x16b414644d182a2 0x54436545e58b3a 0x1d761d785648d97 0x177a3b2c9810149)) (q (w 0x1ccc2e485df948e 0x1dba3bac7091436 0xb5422d85450616 0x1c242dd87750a4e) (w 0x186c13088e88eeb 0x13443568a3b0302 0x13042fc896b0642 0x259c3588661058a)))) (q (q (q (w 0x17b42f783af08f6 0x1dcc3ba87770a62 0xb1616a87090ea6 0x22441aa82610c3d) (w 0x158c36c81a10506 0xd4480876f14aa 0x12142af86c1019a 0x17bc2f6855908f2)) (q (w 0x1c243a987730a76 0x1dc40a28777063a 0x2222162c2d5058a 0x7b43a286e7048a) (w 0xa1c145816b04d2 0x91606985bf0dce 0x17bc24289fb0ed9 0xbbc36082c301a6))) (q (q (w 0x2332122c745048a 0x117445c461f88ba 0x6bc42787328eeb 0x1ddc453876f0e12) (w 0x1174069852c835f 0x6bc3ba88a705e6 0x45438441af8eee 0x5143b8840d114e)) (q (w 0x69439985ff0ede 0x1ddc25e81af0e8a 0x152208ac7770c3e 0x1a9a0d7c5230c9a) (w 0x1f5c0bb81370d9e 0xc0c08a876d1046 0x6be3bb81af0eee 0x16e40d785a90bbd))))) (q (q (q (q (w 0x1dda0d7c7770a96 0x1fdc4b8440d93de 0x16ac2e9855b019a 0x1db40d7840d0b3a) (w 0x6be3a28777022a 0x6be0d786e10eed 0x6bc3998a090eed 0x61c5238776835f)) (q (w 0x1db20d7c1af0eee 0xb160d78115058a 0x12143da8a470071 0x6bc08a876d08f2) (w 0x20e426f40398eee 0x1ddc16280390a42 0x99c5578732881b 0x1c24162840d04b6))) (q (q (w 0x1ddc0a28771035e 0xb1401c85ee881b 0xe6206831d0a82 0x1d143bb86e70a25) (w 0x1b9c18742c58072 0xbb43738777015a 0x2b601c8745058a 0x1ccc2a281210edd)) (q (w 0x1dcc2fe87c714e6 0x1db40a287710ea6 0x2b40d78709022a 0xe43a285bb148e) (w 0x9ac36b40398eee 0x4560698681015b 0x2afc353853b0601 0x1cac0a7816f0d02)))) (q (q (q (w 0xe412280d3050e 0x104c55c86148243 0x1a9c55f81150d02 0x18ec22c876d0fba) (w 0xc74069820302de 0x6be09082c3048a 0x3a422c89f10ed9 0x1a0455f86a70472)) (q (w 0xd743f8871e8407 0x1d0c146826b0406 0xf0c09082c3035e 0x392090c24501a6) (w 0x48438485230c9a 0x994071412181a6 0x24843fa829f0092 0x1834312817f0a62))) (q (q (w 0x1d720d7c3030c86 0x7542eb886b02aa 0x131425080fe8407 0x1c2438580db0d6a) (w 0x91617086b881ff 0xb1620984110a39 0x1ad409a870501fd 0x404242870b0e06)) (q (w 0x128c08140ff897a 0x11762378324881b 0x1164237c6010bc5 0x1fac08144a18e06) (w 0x1c1438884a10e16 0x139402a41038d6a 0x149c3a088f50b9a 0xbec23c83dd0836)))))) (q (q (q (q (q (w 0x17e42f78ad70ade 0x1e9c385842b0bea 0x1ad408182db12f2 0xe4c08e832680ab) (w 0x3b2081c74111ea 0x112c25980950f76 0xe4e24986de812b 0x11e430080db0bdd)) (q (w 0xe4c25a86df09b6 0x11fc516439387f2 0xc9411b85ef090e 0x1c0c06d81311126) (w 0x1ad41e287050e22 0x18044558054846f 0x8dc04a870907ee 0x27d211bc3930d36))) (q (q (w 0x8dc2498393896a 0x106c4dc88f4846f 0x25438484bd019a 0xf7611b8327046e) (w 0x48c2cf80cd09b1 0x1a6a1eec3dd0822 0x17b44b384010d0e 0x126c25385ef09aa)) (q (w 0x1c441ee80db00aa 0x25438484bd0e0a 0x11bc38182370502 0x8de2df870c812b) (w 0xf0204ac4590129 0x5ac1474045808a 0x22fc24c870e8503 0xc7407f86b50dde)))) (q (q (q (w 0x34c17a85bd062e 0x1b4421580950e16 0x1ad207fc70104ce 0x3fc38183ab0fde) (w 0x1c0413385150586 0x15207fc0950e16 0x25438584a30202 0xbbc134824880ab)) (q (w 0xbec02a86b50416 0x1b4438184a30bf2 0x201417a80950e16 0x15604a870b01fe) (w 0x27e24b83ff013d 0x200c29782230d29 0x2a241ae808081ff 0x194447a85bf084e))) (q (q (w 0x3fc1e28a7b080a 0xfcc12c847908f6 0x1c4404988090e06 0x16bc53080cd0e0a) (w 0x10ac42f81050bf2 0x11aa080c0950e16 0xf14193809b0222 0x1832105c0cd0da2)) (q (w 0x1e4c52885ef0562 0x3fc203847b08d2 0x1c14388809f0416 0x4142d78a6100aa) (w 0x25438585f905f6 0x1c2c215885f0e06 0x27e080869b012a 0x4142fc871101fd))))) (q (q (q (q (w 0x15416a85ef08f6 0x2543858a610b5e 0x23d40c540ff8e0a 0x1c3c2cc89010b46) (w 0xd407f86b114f6 0x24e44d084790abe 0x27c18e82d50bde 0x1c4442f85af020a)) (q (w 0x254385842b0e0a 0x1fac35a80cd00aa 0xd604a870b00aa 0x8da02ac49f05a1) (w 0xa406c842309d2 0x175c2f7827d08f2 0x103c16685ed04be 0x33401a8709089e))) (q (q (w 0x25438587eb0d6a 0x56c06c84e8813f 0x23d427940d984f6 0xd3c06c859704ee) (w 0x108c2df870d0842 0x1ad4066840f08f2 0x36601a8709089e 0x227410d84731005)) (q (w 0x298c24d85f50bf2 0xa0c3f684eb0e02 0x1c442f6856301b2 0x11ec240809f0e0a) (w 0x16fc3868421069e 0x33420784790846 0x25438587eb0d6a 0x27e01a8709089e)))) (q (q (q (w 0x11e404f82c307c1 0xd4384844f081e 0x1c2c3f586b5019a 0xd3c443409f812a) (w 0xd842ce80590706 0x40c48c8a0f01ce 0xf8424b848f064e 0x33404f85ef0586)) (q (w 0xd4384840f089e 0x25438587eb0d6a 0x27e227863a812b 0xd604a80350e12) (w 0x135a04ac4971325 0xd438a85fb08ae 0x36207fc7f101b3 0x4cc07f80db0926))) (q (q (w 0x1c2a06cc0350e2a 0xd438a80d90d3a 0x36424d86a481b3 0xd438a81330e06) (w 0x17ec01a87150aba 0xd438a869d0e16 0x3662e48566806b 0x36e2e3845111c5)) (q (w 0x191c07fc5730bed 0x11c21441019122 0x246c1634047902a 0xf6c30341038652) (w 0x82e0238a048267 0x88e06982e70de1 0x12ec3b583d90cf1 0x49c09780f501e2))))))))) (q (q (q (q (q (q (q (q (w 0x9261848a78846f 0x5142a58a750e95 0x209c32b8ac884ef 0x12a41e9428f8cc6) (w 0x112158c8290ae2 0x1161c3837f0046 0x4f2163c0f111f5 0x203c05c810705ca)) (q (w 0x17bc32982490fda 0x85205cc2e104ba 0x194c44f41078606 0x7bc393413d8612) (w 0x87443c812685a3 0xb962e88038843b 0x1174160891b12c1 0x79c02a8661071a))) (q (q (w 0x2bc46c42c1826e 0x2be09080390ba2 0x17dc14c817f1005 0xb3c26782fb093e) (w 0x22040a780e10666 0x1af4143873304b6 0xb0c2b086ed0a2a 0x1dcc00285ef0bd6)) (q (w 0x4843b780af0dce 0x72401a80d305ea 0xe7c36040af897a 0x7240908479090a) (w 0x18ea057c0af097a 0x2bc3b6832788b2 0x74c01a409f813e 0xd436a8778815f)))) (q (q (q (w 0x22020e9c53b0a6a 0x16cc145439f84d2 0x94c01a43ab8b42 0x5960b2803487a7) (w 0xa321ecc14b0de5 0x5a205fc0bf04d6 0x5bc3aa416985da 0xf6e24d8a6e82df)) (q (w 0x1b321eec2c31111 0xf8616182ef0fde 0x5dc02785250ef5 0xa6407287db0ade) (w 0x1cd43bc86930bee 0x111c12d826b151a 0x5a4488809f0756 0xd419982fb02d6))) (q (q (w 0xa1c0a3888902be 0x9ae14389030a2a 0x51c0af82531111 0xe7c4444253850e) (w 0x9ac1e1816b0516 0x5ae1298287028e 0x222417a86bd1101 0x94c0b5816902de)) (q (w 0x51c3928287028e 0xf843c04169850e 0x824187888c82d7 0x5be0b482ed03ba) (w 0x200a129c9fb0391 0x14ec46085f50ca2 0x1b2435c8209041e 0x1214240847b03ba))))) (q (q (q (q (w 0x1412980351072 0x27c251816905de 0x94c2fe816a84a7 0x94e0b4816f13f6) (w 0xb620b7c5fd02dd 0x1e2c49085110be6 0x1dec461817f06ca 0x1cd40e48035013e)) (q (w 0x27ec129816f0f02 0x12a441487d084d7 0x7e4549828e8517 0x17dc4da856303ea) (w 0xb6629d828b1006 0x7e40a082950361 0x10b44da856303ea 0xec40185f50bee))) (q (q (w 0x11e423f848705b2 0x1df429d85ef0bda 0x72401a826b0a0a 0x1b0c161800505ea) (w 0x83c04f873505de 0x1e040b486eb0412 0x6c64fd825302de 0xbd43e8849b00a1)) (q (w 0xc440e48741013e 0x99c0b481dd0412 0xa8c37f40518362 0x5a40ee82ed061a) (w 0x10740fcc1b104ce 0x1d6c0e58779007a 0x1dec1b281c90e82 0x5a40ee82090622)))) (q (q (q (w 0x94e04f81b104ce 0xd3c0d9817703f1 0x1844ad838303ea 0xa2c02888270bda) (w 0x17bc217847908fe 0x1dec1b2825309ce 0xb0c002877d0d86 0x53c01a82f505de)) (q (w 0xc440e487410eb6 0x99c0b481dd0412 0x1b1a028c09f0362 0x1442f78485115e) (w 0xbbc161809f0e82 0x77410483110392 0x5ac0d8826702d2 0x1c8a028c16f02d2))) (q (q (w 0x34c0d8805103ba 0x19e033803480a3 0xd204fc54b0069 0xf642644169914e) (w 0x514374416b828a 0x128c55a416f88aa 0x1ff426486c68363 0x1ce43c1825d02aa)) (q (w 0x17f43e3803514e6 0xf64028831d04ee 0x6ce22d85bb028a 0x1fac35c86f50d89) (w 0xb0c53980350a8a 0x1f1c0c3816b0a26 0x5141ec80510bfa 0x19f20e4c45b0b76)))))) (q (q (q (q (q (w 0x620fcc68b0dea 0x564058395002a 0x82639a86f50ef1 0xd7c526801503f1) (w 0x144104880b11da 0x5ac2dd87c70392 0x18c22d8187006a 0x562fe8a730a8a)) (q (w 0xb8412287db0d89 0xd401c8545002a 0x61c0b5889914e6 0x174402885fd0f8e) (w 0x560d9845b0b76 0x18e17084850be1 0x5ae34588e71059 0x7da0c3c1cf0069))) (q (q (w 0x157c2f6886b04f2 0xd0c1b2877b1026 0x1de40a7877d0526 0x8a440a41b382aa) (w 0x6ae32a83a50356 0x6cc21c80dd0c0a 0x54c0aa87790b7e 0x14ec3be82930686)) (q (w 0xfc206ec25d02fa 0xd0c0bf89db0b06 0x112424441c98526 0x19dc21784350bd6) (w 0x1afa0e7c77d0c92 0x8342cd866d0ac2 0xd8c4a2857d085a 0x190c34781c9039e)))) (q (q (q (w 0x3842eb82dd0c92 0x1df414983430f7a 0x97451d817d0a76 0x18140d981aa8393) (w 0x3743bc84090b7e 0x5f40e4815302aa 0x9743be82930686 0x12e42b640dd8a76)) (q (w 0x6ce1e8860c8357 0x2b420e4c5f90376 0x7de02381cf8052 0x16f40a783171085) (w 0x7e613383c30d46 0xc5c153859d0b79 0x82613382bb009a 0x2b5435481310d85))) (q (q (w 0xc42f285c30196 0x2c06780e500d2 0x1a4a018c327063a 0x39417382090a9e) (w 0x72a067c00b0a42 0x1a4c02c81d303f2 0xd418e800b0412 0xbcc2e484f68397)) (q (w 0x28440e5878103a7 0x1b0c09886a901ca 0xc9c18e8031019e 0x7e438d40cf81a6) (w 0x2b1c01a86cd0a76 0xc418e800b04ce 0x39402c8137026a 0x72e06780d303a6))))) (q (q (q (q (w 0x1d0454683210371 0x1940368115006a 0x1264353411580b2 0x4dc01881150d56) (w 0x53c074844f01ca 0x99c37787210eb6 0x34c0e5831d0016 0x21c11b4031819e)) (q (w 0xc435782090632 0x2c133844f0dde 0x39409b8327063a 0x33c06981d301d2) (w 0x83446340318396 0x30c08d40878ac2 0xd8c14540c381e2 0x4561a48330819f))) (q (q (w 0xf620a7c3611241 0x5141ec41cb8a7a 0x2c22c886683a7 0x7e61a383b1076e) (w 0xf620e9c1d30df9 0xd342e2857f057a 0x7e41af83470292 0x7e41a3835f0396)) (q (w 0x8360e583468413 0x136c3d983d50731 0x8341ec845909ba 0x82430083470292) (w 0x17120fcc1f906be 0x1b740f1820d101a 0x7e40054209868e 0x150c4e041f9868e)))) (q (q (q (w 0x1a62106c3d90016 0xb0c1af89d9012a 0x1b64170801f019a 0xd429b81f90d26) (w 0x7741a7867d041a 0xd1c00580150ed6 0x24f402a896a846f 0x78c4a5867e80ab)) (q (w 0x52429d80350bda 0xd1c2e2855f1286 0xd1c0e98527046e 0x74e10680348293) (w 0xe340a080a90089 0x120423d83ed04ea 0x11cc2af85eb0bda 0x52c1ec81dd1202))) (q (q (w 0x173c397404589ce 0xcf433980448283 0x7e43498943069e 0x1160a48347046e) (w 0xdfc2d7865d06e1 0xfb43e28663070e 0x17ac435848108f6 0xd41da84730abe)) (q (w 0xf6410681dd1202 0xcf433980450296 0xd1c0a48943069e 0x1160fc8693046e) (w 0xdd2063c2f5018d 0x12cc0d541498972 0x35e06b835a8357 0x26b208ec38f0239))))))) (q (q (q (q (q (q (w 0x15443e041dd8b92 0x60e2b9818283c7 0x200a0fcc2f51351 0x15444ad420d8aa6) (w 0x3e607c8110846f 0xac2088c45f08c5 0x54c547424586d6 0x9ae297879a84a7)) (q (w 0xc2a0e3c38b038d 0x92c01a41e583ca 0x57e0af80348497 0xd211fc23f0069) (w 0x14fc01a42758a8e 0x9e62a1803484ef 0xd212ac2550069 0x1b401a42418482))) (q (q (w 0x1ae035803480db 0xd20b1c1630069 0x63401a41c38386 0x63e0c78034831b) (w 0xd20c8c1910069 0x58401a4195832a 0x59e0b3803482c3 0xd20dec1bd0069)) (q (w 0x73401a41938326 0xd60e88034839b 0x5ca0d1c1a70345 0x69c0b84173834e) (w 0x1be0d3806e82e3 0x6ba0d3c5530565 0x1b2c2f641d184c6 0x334212428b85be)))) (q (q (q (w 0x1143f5801f089e 0xcc434942958696 0x164c2df8349052a 0x59427f4295808a) (w 0x81c0b842b18786 0x10fa103c4ff09f2 0x334425842107b6 0x29641f98985003e)) (q (w 0xd2c1a48045022a 0xa541cb839d0722 0x15cc1e34115889e 0x9d42df84fe8567) (w 0x2384110889a857b 0x1a2c2b1814d0d02 0x55c0f986db0bae 0x1414339833d02aa))) (q (q (w 0x13842cd415789c2 0xb662428a988443 0x56c11080a90bde 0x9740d687ed101e) (w 0x19f2110c52f09c2 0x11421385bf02ae 0x55e066814b0696 0x95c0dc80610d31)) (q (w 0x235417d8333045e 0x21c0aa82b30f8a 0x1ac4339833d09c2 0x22bc34040878a62) (w 0x19fc043867d052a 0x294416182d5059a 0x7c0ab84790bde 0x21e0a585310fd6))))) (q (q (q (q (w 0xcec19c82b505f1 0x17c20a5c36d0c02 0x334213847907ba 0x52c3498063003e) (w 0xd2c4d0867f07a6 0x13e40a381610abe 0x1142df8275057a 0x2b6c3404063869a)) (q (w 0x7c1e982cf0946 0x51e16a82e10cfe 0x172c21384fb0d01 0x1a020abc0450b3a) (w 0x15bc53085f506f2 0xd2c1a681570a36 0x45434041578692 0x1a4433e856f06ce))) (q (q (w 0x21ac26385ec822b 0xf4c2c6855f0476 0xacc08a82010c06 0x55c34884e10d62) (w 0xcf44c2801f019a 0x19f429a85d10ce6 0x12f41c8840300c6 0x45634c83f3072e)) (q (w 0xb340a381110f89 0xe440228673067a 0x266c15988c9072e 0x19f435884e10a6a) (w 0x534340414780c6 0x51c110868b0932 0x51e031867d0d22 0x28c03a8175015d)))) (q (q (q (w 0x7c066815707d6 0x45412a806d0fd6 0x28e031814704f2 0x95433f8a2b0d31) (w 0x7c170822f07a6 0x74c051869306da 0x20a41094115808a 0x44434c83870262)) (q (w 0x164036856109da 0x3b414189a10bde 0x19cc19e80e9016a 0xdb400f853505c2) (w 0x114051869308b2 0x19f40e98391072e 0x9ac0d3406380c6 0x17e42fb8249090e))) (q (q (w 0xc4c345825d0bde 0x44617d82e1067a 0x7bc08883310d01 0x19fc300814b0672) (w 0xdb400f811500c6 0x74c1a480a30d26 0x26044a24063808a 0xdb434984cf0147)) (q (w 0x191c324801f0d1e 0x7cc17085e90ac2 0x3841e581e50bae 0x19cc19e81550ca6) (w 0x5ac12e8063008a 0x81a070c681089e 0x19f42df82950396 0x18c1a6804501c2)))))) (q (q (q (q (q (w 0x386031853b0d02 0xac04c82d90d25 0xa0c2cc826108b2 0x68418586d90bde) (w 0x6c4345409982aa 0x81c29e8691010e 0x18c1a680450b7e 0x54c2c5411181c2)) (q (w 0xa0c13e8205022b 0x7c21282e1016a 0x444349836d08b2 0xf64348834b06ca) (w 0xcf42df82070a7a 0x14ec1a680450ce6 0xc2a088c0e100c6 0x44433e80630a76))) (q (q (w 0xdb400f82e108b2 0x21c345401f808a 0x1a4c088867d03e6 0x832043c063003e) (w 0x51e2f58561099e 0x17a453d859509e1 0x29840e381470c1a 0x175c16f80870b5e)) (q (w 0xcf400f86930132 0x554070853b0ce6 0x7e03181110cfa 0x1a2a031c2670a29) (w 0x11643498063100a 0xd2c21285930d02 0x11406982f50016 0x20e400f80510cfe)))) (q (q (q (w 0x2c1a5850108f2 0x2e022801f00a2 0xa2200fc06d01c9 0xe441a5804502d2) (w 0x1dac0a283d9073a 0x116c3b540878016 0xe4414440998016 0xf641ce80450696)) (q (w 0x2642f085fb028a 0x1ca204cc00b0ed6 0x5141ec834b008a 0xa22070c00b0ed6) (w 0x1bd434585c913ee 0xe741c8834b008a 0x151433e814507b2 0x21c07082d50132))) (q (q (w 0x2c3b580150cfe 0x8bc51183d28017 0x98c10c81c8808b 0x6ec1cd829b053e) (w 0x1ec400540878606 0x64c005409980d6 0x44612a865e81c3 0x51e0a280150e95)) (q (w 0x7b20a5c24b015d 0x2a0a6c24b0482 0x4e00e80190026 0x2a8200cc4511149) (w 0xaec005401d80d6 0x6544a4415781da 0x3b4033800a82d7 0x9f4014815c82eb))))) (q (q (q (q (w 0x18fc166825f0bae 0xb0c08d415d8c62 0x71e29b83f4834f 0x2a07bc0f70f99) (w 0x7262da841303ba 0x21420e5c1630eb5 0x59e13b84e502ce 0xce2208033025d)) (q (w 0x1f9401a826d0299 0x7961ae859283a7 0x34c3ad81c90cd1 0x26ca06cc0d905e6) (w 0x13c4ea41c9881e 0x51420786128403 0x65404c42138b8e 0x3b40338aa28133))) (q (q (w 0x19c482421981d2 0xd2110c0e901da 0x8ee15082a70742 0x3c407989f30015) (w 0x862097c12b025e 0x1bac18a421988b6 0x9b622d863a8497 0xa260a28a1b0ef5)) (q (w 0x9b4144833f0e69 0x1de400a87470432 0xa5610c826d0342 0xa5400a82d50e8d) (w 0x1340d1429584da 0x5144e780e5054e 0x1cd405a825b0b92 0x9b400a87470512)))) (q (q (q (w 0xa0a0d1c2950432 0x1d5c356827d022a 0x1dec1b285330efa 0xb540d18219028a) (w 0x45613680150e8e 0x24fc49482030061 0xa3c44986748347 0x4044af839b0e0e)) (q (w 0x10bc33086850346 0x1d5c12283650f6e 0x40621987350efa 0x7d441781650eb5) (w 0x68e3ab8779046e 0xab41c2814d13ad 0x242c2b7889d0086 0xd9447083670736))) (q (q (w 0xa3c09881a28087 0xb6c2f6855f0086 0xa4c18e86030dd6 0x9143db838d0c7a) (w 0x1d5c0808365085e 0x8da0a6c1150efa 0x17ac383855f0086 0xe3431e814d0cea)) (q (w 0xa4c1b287b7085e 0xc7430182450dd6 0x40408a877d0eae 0x6ec30b826a8087) (w 0x1e0402187350606 0x222c2fb4043822a 0x1cd4329836504d6 0x1d1c02881150f02)))))))) (q (q (q (q (q (q (q (w 0x6f442341018086 0x3942df80590386 0x64c3388aa30ef2 0xc4c47e82a102ee) (w 0x1d1c08a878106ca 0xe92080c1010086 0xa8402c81770ce2 0x10c3a3831301ca)) (q (w 0x10bc3db86630cae 0x4543c0824506ca 0x1f120a6c77d0eae 0xe140dc817b046a) (w 0x54c02f85d7036a 0x1d5c3be86410cd6 0xf041708a6880bf 0x2a8c066803f0d86))) (q (q (w 0xe3402f814d016a 0x1d5c1b287b7085e 0x14408082450efa 0x184202fc0430e8e) (w 0x243409e82291582 0x1cd40bf8185065a 0x1d1c028810100be 0x14bc3be87570086)) (q (w 0x1a8a021c1150f02 0x237410a405f82ca 0x4063bd81950eae 0x6542e68267054d) (w 0x23ba0a6c0430ef6 0x4043a3877b032a 0x1d1a080c043029a 0x99c0a6c2150626)))) (q (q (q (w 0x1d5c15082a705f6 0x92a0c2c77b0b9a 0x68e021877b0b9a 0x6740da8aa310ed) (w 0x10c3bd818502ee 0x40429b81a302aa 0x109a080c1150f02 0x2a8c1ae82850ebe)) (q (w 0x16d4137869302da 0x4043bc84e50b4a 0x1dec0c2819d1322 0xbec0a641018086) (w 0x17343ab8101054a 0x4060d180430ef6 0x1e0408080dd0e69 0x22c09340dd822a))) (q (q (w 0xaa42d6830f03da 0x104c07880f70166 0x33407280670d26 0x18dc00380b90d86) (w 0x37413b816702ba 0x194c12481070e8e 0x1cd43be86eb0eae 0x1394273842b0202)) (q (w 0x22e2df80430ef6 0x2fc2f28a870411 0x9dc0b381650562 0x34c02885bf09ca) (w 0x37618185588173 0x18411c8179036d 0x83c40c40f78a76 0x2964044860d029b))))) (q (q (q (q (w 0x26c07b86a9012a 0xb0c16d82c90d86 0x12a42b780b901ba 0x1ebc0dd86170936) (w 0x14406987470606 0x1dec3be87570116 0x1e0408087350086 0xd5427a408b822a)) (q (w 0x1de4003861102b6 0x191c02187570116 0x1df412486430c72 0x2e608087350ca6) (w 0x192c4998989086d 0xb8405c86fb02aa 0x92429a85eb0bda 0x1de43ab86530efa))) (q (q (w 0x1e0408087350116 0x26244a240b9822a 0x3de324868f0ac2 0x1ec199823f03d9) (w 0x47c34982fb01e6 0x5f40668857034e 0x2e4361803f008e 0x17b423c82c305c2)) (q (w 0x1df437580f70bd6 0x974329808b0ef2 0x1d5c08387470492 0x2e608087350086) (w 0x14d413f815b125d 0xec2ca843b07e2 0x190c05c8a7b0952 0x194c04587790efa)))) (q (q (q (w 0x1cd43ab824904ba 0x2e608a87810202 0x12a43d680471375 0x2e456c8307059a) (w 0x1cd43be875704ba 0x158410640478202 0x2e60dd81d70aae 0x185c0dd89670c19)) (q (w 0x185c30640f78606 0x23452c41158952 0x7b403d807f0016 0x47c08d80f501e6) (w 0x296203dc6eb0186 0x3d4005808d092e 0x77a03fc81901e2 0x4ac08b831b077e))) (q (q (w 0x4ec010809300fe 0x15841c6862d0782 0x206403d84790bd6 0x246c043832901be) (w 0x1b0c2908115041e 0x2e407b82c305b6 0x1eb424d84a70952 0x1d1c18187af0376)) (q (w 0x22c3bc804700a2 0x1d5c02181010e6a 0x14dc40f40218efa 0xb401587bc8087) (w 0x1fb41668252805b 0xb3454040478f7a 0x1fe11d818680f7 0x9a043c30501fd)))))) (q (q (q (q (q (w 0x17dc3d185f506de 0x13c2013c4e1113a 0x2ba045c56302b2 0x63c02681ed02be) (w 0x9e40c8897a811b 0x23604681cc8127 0x2a05cc45909b5 0x4600d8011002e)) (q (w 0x135c1fb848b0025 0x5e22c80b91016 0xdf41ca88b10025 0x740ba401b8896) (w 0x4a00ec4590122 0x5c4058395096a 0x240205cc4590123 0x2a061c1610ad2))) (q (q (w 0x3de03380df80d6 0x843b640ff84de 0x23406f80ae8203 0x1484065824f0482) (w 0x5941e180bf04ea 0x2be0448012811b 0x2fe03d81e31341 0x232065c15f0295)) (q (w 0xb7c319408d8022 0x37e3f687bd00f6 0x7a40ca809900fd 0x4a04cc27709ca) (w 0x64401a411587fa 0x182a01ac2790482 0xa02003c639000e 0x55a08bc3c303fe)))) (q (q (q (w 0x2a64023411b9172 0x6da095c25d02fa 0x144396413b90ea 0x994053829c8297) (w 0x56612e8a3a82af 0x21aa03bc0770221 0x196a088c1d5046e 0x344005415b8c42)) (q (w 0x113c0698a1481a3 0x21ea0afc2f5081e 0x1ec407b416185aa 0x59e13c819503a6) (w 0x2be51480af0141 0x28a405783fb0025 0x3dc07240af84aa 0x5d6079821c82db))) (q (q (w 0x17e20bcc3d30499 0x5c20a0c25b0282 0x6840f1418583de 0xd5c23941879476) (w 0x1a140a982370cb2 0xb3410185d70342 0x12040ea825f10d6 0x3dc076415388f6)) (q (w 0x440b3416f82de 0x108c2ce81da82cf 0x103c21589ed019a 0x1694163800a831f) (w 0x108c507858101ae 0x10ac4f680cd0ec2 0x63e0c785cb081e 0x67624286cd08f2))))) (q (q (q (q (w 0x6740b7c45502dd 0x63e0c786cc833b 0x1b120d0c0cd0d8d 0x12e448a41a3819a) (w 0x68411581a3034f 0x2774226866f069e 0x11e4242818f028a 0x274c005418f833a)) (q (w 0x69c3bc419d957e 0x36c24a8012834f 0x6d622880190bf6 0x5143bd822b034d) (w 0x2774226816f069e 0x4c1fe84d282df 0x115400c85fb01b6 0x660c7847902de))) (q (q (w 0x105447185a70245 0xcc426a8885022a 0x1da06dc4530966 0x36c3c0407780da) (w 0x36e00c8479031e 0x640c784b30f01 0x135420086ae822b 0x6fc39f87f90262)) (q (w 0x1e042298479022a 0x6406d86cd031e 0x215c07c81188033 0x31600880c501e2) (w 0x36e25684b1056d 0x121436689ed0ba9 0x6a07cc42b0f02 0x643a8801b8c02)))) (q (q (q (w 0x12143a340f981f2 0x45600c80f9002a 0x11e408a8a3d0d75 0x45607c80150032) (w 0x58437a855d0e59 0x542ec85fb0e92 0x3e408a81b502d2 0x2a00cc4790032)) (q (w 0x123c00940f9818a 0xb7c3214115892e 0x255438e4123859a 0x58600881ec8263) (w 0xe5a0b4c01105d1 0x44377416f8022 0x69e0088880831f 0x89a0dac0110bcd))) (q (q (w 0x4429541b98022 0x70e0088316837b 0x3a0e6c0111055 0x4418a400f8022) (w 0x75600888de83a7 0x3220ebc0110799 0x4400440c98022 0x77e00886d28013)) (q (w 0x3da008c011025d 0x4be07680e90182 0x6636680190fd1 0x1e1a0f4c3731231) (w 0x2f407b41ed8dea 0x6205ec0ed01d2 0x274c3b5401995b6 0x246c0db41f5957e))))))) (q (w 0x5240b7417b82f6 0x36c24880128293 0xeb43e240db8962 0x7fe559877882df) (w 0x80e22a821301d9 0x620d4c1a90e71 0x1d3c26a40198406 0x407)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,982955222011022847953982242820),(4,990887586070364212),(5,9798992004),(7,8523427206779501207699),(8,999903582424899716),(9,14631420108),(10,2040001),(11,17181712606),(12,14429388853),(13,15101255873),(14,1843240),(15,9933299752),(16,15033172055),(19,2150192940648814926780930567127084),(22,37936842579973),(23,468412297619251205),(24,100609676443681),(25,1035949974583173310),(26,127005338173480),(27,8412652158497456267406),(28,14362280022),(29,647239),(33,4464566958540355608614),(34,869292041639993352),(35,262469584494457800642984574994),(37,423386197420032007),(40,1581108),(41,117661570228367),(42,2150175606767259392028041145581600),(43,1026907036435193956),(47,1031424929914322984),(49,12617965620),(51,9195020328),(53,9195003944),(54,9731907624),(55,648593671881523241),(57,549710667369612975909875671081),(59,112710479126568),(61,3959857172),(63,9076843019995104477224),(64,8080543185334462185604),(65,130302598029444),(67,6912745519),(69,468429893160837165),(70,125904617898024),(71,14942358153944374018114),(72,17181712600),(73,1108012517094187048),(74,923341288241266833),(75,6778486829),(76,9076838541687533264936),(77,120409140994196),(78,114358941220999),(79,16712015912),(81,1002842052444821925357742030914),(82,262472608247911428357827690528),(86,86321596096564),(87,981871040161447976),(88,127008962437172),(92,2097377),(94,14496800808),(95,30225949688228049144086548),(97,127008962355240),(98,990898031430885521),(99,103365100068916),(100,7969943785685497561233),(101,1044930230432989224),(103,9003001981259123187791),(104,10000416902),(105,1220660),(106,53332622925904),(107,981903479848280197),(108,1121515066753056820),(109,1031448024693031127),(110,3911169147076663017527),(111,262473513503371548187735261188),(112,824250550828695592),(117,35737685082132),(123,9799016488),(124,8117436673481679880324),(126,14496800904),(127,100617327550504),(128,15034138720),(129,122105418783589237803712541),(130,6510329933),(131,459403450238033973),(132,2214830101),(134,418865005472260125),(135,418870503634346005),(136,30226466255621553893367861),(137,15101173893),(138,14832746653),(139,8449410521610939695156),(141,118760007983250),(142,127008962724045),(144,125908443381812),(145,1783483730649063470),(148,262472608248019525745343127605),(149,2150150836178598302867330175221764),(150,32040076400016677210128412),(151,1769512),(152,74961444515354236935045240),(153,9076843046387410673871),(157,468400752277372933),(158,1819512527802261557),(159,66498889540674337745838121),(160,968374536339439667),(161,9445849982156702154872),(162,2040039),(163,16710942784),(164,972895730904744068),(165,100059853537332),(166,999904682607493167),(167,7342272572326658105385),(169,31435650397201711384404009),(171,30239120072723),(172,30240126902313),(173,2662677),(174,118780872937270045722378280),(175,14430085172),(176,12483674284),(177,90718635196456),(178,125905154768936),(179,127008022913064),(180,106115557081245),(181,127005874700328),(182,9933307944),(183,2211045117290069521017846190424108),(184,774709854475821097),(185,1026915284114505769),(186,855786744746057872),(188,106107100438568),(189,468430989249814536),(190,391843407506776071),(193,468430992873807919),(194,743166509840703529),(195,269893900368656104646276137001),(196,262470492369517728868474404903),(197,1215534910325526422864708261256103557937348652),(198,100617059360808),(199,97868213100596),(200,127005338427432),(201,100616522227752),(202,127005875298344),(203,292763115588919313),(205,9076838540037728886919),(206,86321596088465),(207,33551491960485439341019180),(208,126453837250588),(209,125354325606428),(210,963876435411075158),(211,12953534641),(212,8486321985118030700585),(213,122609976574048),(214,3837386691972967055367),(215,164715110778324099274295821119497682911273),(216,463924093772029993),(217,4095636603756207259692),(218,1040453574210543748),(220,999920074092658836),(221,7382507575),(222,15503990999),(223,14899929271),(224,6174498869),(225,12819292332),(226,35737819324436),(227,7969538430927137841193),(228,1108011966667612294),(229,100614239846440),(230,123708011634845),(231,166648580919173126),(232,164715110778324099274295807606499777544233),(233,16510279732),(234,12483698833),(235,990898032773144724),(236,1806001728584532012),(237,9076834030941080535188),(238,9187451426844129263751),(239,990910674270978100),(240,6510190624),(241,4021840609816753848364),(242,125908510875700),(243,53331481591825),(244,127008090284239),(245,12885778485),(246,74961813071869564712034345),(248,468429893160804397),(249,463926290647785513),(250,9150292207075094306936),(251,18740379584585983353610261),(252,972892974743265332),(253,59927746158624),(254,1040453574210543826),(255,1026938924822200416),(256,1108004270018470023),(257,74961702841850857367634040),(258,238715522013962260),(259,604184865318429929678664278057),(261,16948995738812707946740435164724346884),(262,33551455035463848864268334),(264,31435871794158843229233184),(266,459403450238091317),(267,468430990793498671),(270,104464813080720),(271,104466155282574),(272,1008925074323669032),(273,123709823574068),(274,1153051262549614759),(277,463926291520200745),(283,32946918338680239438708780),(286,7969876226739861700640),(289,963851693916823638),(290,6912925775),(291,8265105219807486288008),(292,3691421743),(300,53332488675408),(307,12282388532),(308,12550823988),(309,4464612022027037368364),(310,2039860),(312,7248191517),(313,32040076400021075927777342),(314,15638241320),(315,128108608659496),(316,15638257704),(323,103365100077108),(325,468403501324902408),(326,1098976176620339252),(327,17614380562365940487211595967660310544),(328,7181353014),(336,12752183462),(337,116011228913830),(343,3394489174576815521820),(351,1810540),(352,3911146635675663081489),(354,14161658060),(360,66498004335675423829958701),(363,292758717542432797),(369,32038895686787773938122796),(370,16711860310),(373,125908847100037),(377,16712114228),(378,2007092),(382,122105418783585388170838045),(384,468410098126192657),(389,7969461869733136998441),(403,1843252),(406,463904850171043881),(408,15101255878),(410,1843357),(411,1040450275608289415),(416,752158319288500311),(417,1491011),(418,3689794720588882346055),(425,118751282782261),(435,60480052568151),(438,15101100189),(443,1112523263144657044),(445,609136625549371947772552855685),(452,28412966742138080242868228),(457,123709823844559),(461,6778527789),(466,11953958589105315053572),(467,57180846399558),(473,118210050556051),(474,3557138452),(476,8560325190828690899118),(478,436884902143926289),(481,16443547700),(484,7748515290158765678644),(485,972833048876195881),(489,12953460776),(500,120960776290356),(518,32040113279987428543070237),(523,1108004270018969747),(524,6715317457704769298486),(528,120960776175764),(535,6979952710),(542,544753163966507771204440555573),(544,122060287959238),(545,123709555318977),(546,15100780680),(562,1801492083522560018),(563,864776896872185909),(565,120407060545676),(566,35736879603729),(568,130307430383805),(570,14765711412),(571,5570469933),(574,53332421115933),(577,53331481591837),(582,136901949841555),(588,824225259175288919),(597,6979969032),(599,123709487816756),(609,53332421566486),(614,56631157776435),(616,468403501324902438),(620,1098998720098443412),(625,218259904036963),(628,490947890223923237),(631,2150175601931556113567875984637996),(635,1108019661033865268),(638,1062977070777794724),(641,65289927223913072338960438),(646,990912327699300404),(647,544994385696464934),(655,1071984270166769830),(672,963875883843239997),(678,436884901674164241),(682,1108012517295775942),(684,3911169147076663033916),(690,1639370194458083372),(693,77380034150470326601253037),(698,1648378493358686254),(701,262473514794756239832709087236),(704,135254628827351),(705,468396903785209861),(707,272378848497768703975462723628),(713,14430011444),(727,6510272559),(731,468427693399597064),(734,1098976177224319028),(736,73751559406502079957729332),(746,1769629),(747,3959857188),(749,35737819324445),(750,1099002018633326739),(772,1769950938648330244),(773,1787965337157812228),(774,4095636594410358423596),(775,1751958533056086060),(776,1823994134176776196),(779,4362584109),(781,468400752277233669),(787,1842001935952134150),(789,3318049),(791,8560329682331609342039),(794,2028404386586195586886435954900998),(798,3350823),(799,1769972931565568044),(801,1783483730447679532),(802,14499618272979467206722),(803,1819512527466643500),(804,1842030525603495980),(807,125358017388685),(809,3691421741),(816,14942340130748496445506),(818,1824007332880343058),(819,1787978535861379090),(820,9003060565444788527252),(826,262472305979671133941301526556),(829,1098997068280668212),(838,9003074084491283349710),(854,292763115857453076),(856,6913007695),(857,124805576818740),(859,118208037281844),(876,3837377668281373466665),(879,1013430876934627473),(881,2150098844208105591415721020260358),(882,125358822285364),(888,123709823795252),(890,454896551404675113),(891,9445768917363543703751),(892,243207025469734916),(905,140750441906359),(907,10335969332),(908,136904768258100),(910,1117012568181407864),(911,990907379896852532),(915,66498004403234366580424757),(920,1044961022799355956),(926,15101288500),(935,1117016417612955768),(940,30240126918697),(941,12282265652),(944,1040450275608510599),(945,50582702825532),(946,8214638362086510350340341054668832),(947,1117016417478754424),(949,1116972980930379896),(959,1639370194458026028),(968,1099008066954502340),(970,108313439240333),(972,56631157776406),(975,51682885394454),(980,118210453495986),(981,135255031472338),(983,6308765751),(987,6912958551),(990,30240126828564),(993,136349442048052),(994,262470492037476332793191841836),(997,727940178971566247381821734952),(1001,468430992404308006),(1005,463926292795285545),(1006,436884902009708561),(1011,1013431976446263453),(1013,6509994013),(1016,1810492),(1017,1071984268623085677),(1018,35737819299878),(1021,1008923977631383694),(1022,29140413874205),(1023,53332153090118),(1026,53332152950839),(1028,53332622712849),(1031,32989040255012),(1034,34088551882790),(1044,663631),(1048,1121523865933775031),(1053,30240126844950),(1055,126457663250599),(1056,12282208403),(1065,53332488675360),(1067,120958896808083),(1069,53332152991795),(1073,1286280),(1076,16712122600),(1091,1098997070764212372),(1096,1819512527936544812),(1102,33551491928950896100589612),(1108,385063),(1113,1564766),(1115,14496637061),(1119,1040435979809603759),(1124,57181383442477),(1129,468418346275381265),(1130,6510305342),(1141,53332153065504),(1143,12953510054),(1144,819740898450972726),(1145,1035913683047817277),(1152,129757876101284),(1154,1008892638194090080),(1155,35738154827823),(1159,1004420928095387712),(1161,876604),(1164,118761685901510),(1165,401455),(1174,486445391383175204),(1179,876638),(1180,6308765755),(1181,53332622827552),(1182,6510207008),(1183,4362559520),(1185,108312969494662),(1186,201217473757262),(1188,12282282078),(1192,6510207038),(1201,1035927977974374454),(1202,981902380337037398),(1203,4362567727),(1205,2150168177918171692144604718940204),(1208,9003038047446651535492),(1209,56631359102998),(1210,113809185407112),(1212,53332622712861),(1214,6174547997),(1215,6510092317),(1216,14942340134597927993410),(1217,1153045214430691473),(1220,262472003526792244406432153644),(1223,51682885427219),(1226,114360954527884),(1228,35737148137504),(1229,57181383442509),(1231,35737819324438),(1232,7248289845),(1233,127005875388591),(1234,123709756735696),(1239,118757189099653),(1242,262470492037476332793527459884),(1243,14496702599),(1244,1031448024223162516),(1246,1040435979809603750),(1251,468427692258238472),(1253,8486502191785355911302),(1258,135254427492550),(1260,468427692124217361),(1263,135255031472307),(1267,2150098844208105591414070947512326),(1268,109408386842632),(1274,1013431976714764495),(1277,1843348),(1281,16712007863),(1287,1108004270019068111),(1290,1098997070428741780),(1292,614084758006532751171148480632),(1293,463906499438485545),(1297,454892702644117512),(1300,923334691171475592),(1306,30240126771220),(1309,29140413947945),(1312,1117020816129425449),(1313,436884902144081949),(1314,9150242665829321703544),(1320,6174449709),(1323,869298093987471447),(1325,56628540252207),(1328,7382769751),(1335,121502545199184),(1336,999917878961668231),(1337,17181909224),(1341,5839142991),(1343,17614380562366242903174474958121779266),(1348,125908712800453),(1350,6510272574),(1352,117661570228361),(1356,126112335646474244),(1361,123155302629472),(1363,454892702778236933),(1366,292763116192997381),(1368,3837386676580475396137),(1370,463922444504588329),(1378,88859885128365020432220200),(1382,8486529200182671515712),(1385,53332622417937),(1388,6308716599),(1389,1761437),(1393,118761014583444),(1394,123314344747336098625716290),(1395,968374535534575763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2654356 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xcca104c4591371 0x654317420f82d2 0x1fec1f180528427 0x1fac43186cc80a7) (w 0x46417887948433 0x3c42098857084e 0xfcc2d28a6f0233 0x104c07886af0166)) (q (w 0x33410c80f700da 0x1b3400c87770946 0x183210cc7510fd6 0x298421d83cf1476) (w 0x9742fc8309060e 0x642518776844f 0x89e3cc82268453 0x1e3411ac5330fa5))) (q (q (w 0x69c10781998332 0x7d40bb821d01e6 0x1cfc18988410542 0x1fac36680cd044e) (w 0x86400c87770452 0x169408c40f38ea2 0x1b420980f10166 0x1b3406680e501ee)) (q (w 0x1d442f78479090a 0x10c41a2859a83eb 0x18437a825d070a 0x86625183f301aa) (w 0x17e4184820d14c1 0x1ddc2518769078a 0xddc1bd421d8032 0x2a22113c5bf06ba)))) (q (q (q (w 0x16fc11382070102 0x3d4093408189ca 0x81c0058a89010a 0x16fc066821d044e) (w 0x14f4272873f0032 0x49e39f81ed0f1a 0x13411380f90101 0x14e410e851f0f0e)) (q (w 0x6c43c682930a4e 0x20600c8777019a 0x86435780c5024d 0x14c10785790102) (w 0x12f40d8878d0526 0x11e40eb848108f6 0x121436680cd01ca 0x128c45980190eee))) (q (q (w 0x14e2f780190eee 0xa8410781770331 0x1b34066831303ae 0x1cfc2518479090a) (w 0x3cc0fa875100a6 0x14e2f780190eee 0x286438e807d0021 0xbec4da83c50976)) (q (w 0x17e408f878f0ed2 0x128c23c847b0902 0x1b34066809b05be 0x1ddc25e82c305c2) (w 0xfcc12c40118032 0x1f409c84c480fb 0x17e418486470c56 0xb7c00884a30f1e))))) (q (q (q (q (w 0x1ddc02982e1059a 0x5d40d340118032 0xc4c150833304ae 0x4439f82e10d9a) (w 0x4602982c30ea2 0x14e00c8777100a 0x65415380ff00fd 0x34203ec5cd04f2)) (q (w 0x206042807f8182 0x346066884102d9 0x452079c0691489 0x28a409840f992ea) (w 0x334235872704a2 0x47e18c824681ff 0x4418e80f901fd 0x584042821e81f3))) (q (q (w 0x1c403a876b0386 0x2104079811f01f2 0x1cfc25188090d5e 0x12f400c877700a6) (w 0x463f586cd0022 0x3a2029c06d015d 0x1fc077407180fe 0x2040504075936e)) (q (w 0x743c0408181ce 0x3d40dc40858022 0x110c3a780168143 0x443c084590c02) (w 0x1d441698352815f 0x116439f86cd015e 0x11642ea80110f02 0x1c7207ac0110f02)))) (q (q (q (w 0x1e02050c74f0142 0x1d4207cc01108b2 0x1b3405780ff88da 0x1e1a057c6af010a) (w 0x16140b884fd027e 0x20404180790776 0x30403f80f3013a 0x44c4c180850a66)) (q (w 0x443c084010406 0x2cc07d81d480f3 0x3cc4ca83b90826 0x39c57183bb1482) (w 0x80c03c84210412 0x2bc20080f9010a 0x443c0878d05c2 0x1b3417087f10d9a))) (q (q (w 0x1e04300814280f3 0x1142c740818022 0xf7c2aa878708e2 0x110c3b384cb07ca) (w 0x180438985cd002e 0x204008878101ea 0x214357806101f2 0x5e04286af01fe)) (q (w 0x80c08e83cb0f0d 0x21420082e1134a 0x1b3403c801701f2 0xb843f880110f02) (w 0x27d405040178d9a 0x288c3c383590e9e 0x1164249836d019a 0x1d44042823900c2)))))) (q (q (q (q (q (w 0x443c08017039a 0x324211404581ea 0xf9c01b85bf0bba 0xdb422c87e7071e) (w 0x3cc2224037819a 0x1e0400b80f51082 0x4602286af0022 0x1a84036845b00e9)) (q (w 0x11600a8748802f 0x24203ac45b0179 0x259c371407988ae 0x1aec56980168103) (w 0x442fe845b017a 0x29cc00c80390946 0xe200bc011013e 0x1ae2041c019100a))) (q (q (w 0x128c4bc808300ea 0x5c00c80390022 0x5e008809f1406 0x1aea03ac85b0ff9) (w 0xd940aa80750baa 0x5400c8039028e 0x1cb203ac01108b6 0x1142a28831156a)) (q (w 0x51c00a845b00ea 0x6401c80110946 0xbec246811a802b 0x5400b40458bf2) (w 0x644b98038802b 0x20e55686f880eb 0x102404181810469 0xd9440284a30ffe)))) (q (q (q (w 0x216c03a80190072 0x51402281a880eb 0xe42518015002e 0x116008845b0032) (w 0x5c022836500e9 0x5600c8039002a 0x1e200bc4bf14fd 0x5408080110bf6)) (q (w 0x10bc4c040118032 0x17e40d985f6802b 0x85c2fb401985c6 0x10bc1da889d0f8a) (w 0xd9429782450f6e 0x161a022c01100f6 0x24f44a28575093e 0xe2c4a2407583c2))) (q (q (w 0x25a03cc66708ca 0x22a40db408385be 0x29843be40859236 0x102c01340918aa6) (w 0x260449d8660812f 0x28a04ec48308fa 0x271c1c3803b06a2 0x4d404e40a187e6)) (q (w 0x166c0548078813b 0xab432181d909c6 0x62a03cc0c302c2 0x28e0f189890a6a) (w 0x20ec28583ef011d 0x23e0718383070e 0xc000802d004a 0x96008852f000a))))) (q (q (q (q (w 0x266c2cd80970c21 0x9406f84e1035a 0x1ec31f86470c46 0x296c12e80050f7a) (w 0x23a012c0110a5e 0x14001802d0046 0x17d2001c0110a5e 0x166c2838509002a)) (q (w 0x14bc12e81570152 0x400140158022 0x191c30e80150176 0x1fac52d800503b2) (w 0x175c0fb829a8007 0xa00ac25d060e 0x9400a863f0c46 0x7140fb880e8007))) (q (q (w 0xb54181899f0bb6 0x1f14260893e8047 0x96358847b12d6 0x161a045c4e10115) (w 0xd94217824504d6 0x23e008852f0f6e 0x94448810f0259 0x17bc04380450cc2)) (q (w 0xd94122842f0f6e 0x9616a80110a5e 0x1e642f783a7002d 0x21e008852f06ca) (w 0x9f400bc0170999 0x4429783650bde 0x18d400b85ee812f 0x29c008852f06ca)))) (q (q (q (w 0x2a60028087012e 0xfbc240876306fd 0x2f623b87fe815f 0x1edc02281090259) (w 0x183a022c2d5048a 0x2ec02d8619010a 0x1b64130802b1532 0x5542eb827b0506)) (q (w 0x282015c0110a76 0x1a2403a813900c2 0x1d6431f86470c52 0x5542eb87eb000a) (w 0x10a050c0110a76 0x10e008891b1152 0x4429d81530381 0x18a403081388183))) (q (q (w 0x294306863f0b6e 0x1fac2518a610182 0x4429d80050b5e 0xec414837e8187) (w 0x11fc3c88237069e 0x9c42f7855f075e 0xebc05140df85c2 0x17b42f7896705fe)) (q (w 0x30432340f38ab2 0x5ec3e240f58b5e 0x10bc147811100c2 0x9a07cc0110a76) (w 0x3d407c81550bae 0x1edc122842f0cc2 0x9e1b280110a76 0xa2c05e8061051d))))))) (q (q (q (q (q (q (w 0x91421780270116 0xd94008853b0f6e 0x22e1058814804f 0x3d612f82cb04f9) (w 0x17d207cc4e904f5 0x120457240fb8ae6 0x24b446a816e81ff 0x6417186b10456)) (q (w 0x55402180830bae 0x10e16a80808033 0x352040c3b5017d 0x175436140bf893a) (w 0x24c2278079146a 0x1a2412e85cb09ca 0x194c273824902ba 0x1f43b840798efa))) (q (q (w 0x24c08387328127 0x180405c4093800a 0x40404987450173 0xa9206ac1bd0127) (w 0x8542e782fb13be 0x8c39c4107800a 0x6c3a54107820e 0x35604980d5020e)) (q (w 0x22c23f86650279 0x9c405b85ef01f2 0x1451a82e1154e 0x22e124825d0efa) (w 0x22c361844f0441 0x1de43bd81670e6a 0x1cd2045c09301aa 0x1dec2e5809900f2)))) (q (q (q (w 0x1e606a808b0202 0x3ca045c4591349 0x7401040838106 0x28d435d407980f2) (w 0x852049c0b5019a 0x1f43994099800a 0x103c3b08070816f 0x2dc07cc44f01ab)) (q (w 0x1ae40368862816f 0x84c40487eb0d3e 0x141403c82770946 0xb540414107816e) (w 0x41c251816b0e6e 0x141403c81eb000a 0x20e008831d016e 0x2de13d81cf04f9))) (q (q (w 0x41e227840f03f9 0x20c18185050131 0x9ec01483888107 0x3fa014c25d04fa) (w 0x17412c83810076 0x14052813907e6 0x16bc323862b0c92 0x128c56c8653126e)) (q (w 0x48c003802d805a 0x143f585af0052 0x128c49b825d0096 0x5e4014400780f2) (w 0xa625187eb0bf2 0x1e2828083000d 0x1e4251816b0e59 0x12e04180070a0a))))) (q (q (q (q (w 0xf4c2828a5700f1 0xcbc2c8405d8096 0x2a441f183d7045a 0xd42bc81910a3e) (w 0x10ac35c805d02d2 0x12c1e98279000e 0x141403c87eb00fa 0x20c07c8744800f)) (q (w 0x4cc3f9404b800e 0x11e408a85eb0aee 0x16b42d285b30232 0x1b420980f10166) (w 0x3341e9827901ee 0x4ba025c04b10c6 0x12c360805d889e 0x141403c87eb000e))) (q (q (w 0x12e00e8100800f 0x1e44bf80d10d8d 0x2ea03ec0070e72 0x402083a502b6) (w 0x5c5284001814e 0x25c00080a9016e 0x141b28087015e 0x5e00e876c8003)) (q (w 0x1d2c396865304d5 0x1f12020c01114c2 0x412285630f6e 0x1f44d0893912c6) (w 0x414020880505aa 0x128c3f581eb0b5e 0x60088007000a 0x1d343968653011d)))) (q (q (q (w 0x43433a4041800a 0x15441d784a9094e 0x17b42f785f9064a 0x10418182d5000a) (w 0x1140fd408380f2 0x20c39d85ed004a 0x403c804105aa 0x1edc3224001800a)) (q (w 0x15c421787cb0c6e 0x1cec4b185f506ca 0x4425180290e72 0x40258007000a) (w 0x1c03e874a8003 0x42012c0010526 0x4012804b0932 0x1fc00f86aa804b))) (q (q (w 0x23bc363819315a6 0x1264251800701a2 0x9400e81010022 0x130413940018002) (w 0x17bc2fc83af08c2 0x1dcc00283250bda 0x1b0200ec30305aa 0x1ccc4bf801f81a2)) (q (w 0x400b8001003a 0x1dcc3f58002803b 0x43b8865314b6 0xe0008017000e) (w 0x1ccc0d287eb003d 0x400e87450006 0xe16a83528003 0x1b1a000c05d0001)))))) (q (q (q (q (q (w 0x435c86bb1436 0x1e06a8adb0fd6 0x5e39a80230e8d 0x1e00b844f000d) (w 0x5e2e7840f03b5 0x50400b80b501d5 0x103c50789d5107e 0x760df849b0b9e)) (q (w 0xa4c42080d70a05 0x6dc117856a803f 0xaac0bb85170a32 0xecc5738161024a) (w 0x964d185cf0002 0x140c4d787eb0d2d 0x1f740738059004a 0x2b8c301801f05aa))) (q (q (w 0xcdc03f85810026 0x414985d1003a 0x283c4ea81bf0022 0x7600385cf081e) (w 0x81407a82e309dd 0x3f41d180b50d76 0x3ec358890f002e 0x140e4874b0402)) (q (w 0x421582930522 0x1c0df849b0b9e 0x7c2334017803a 0x7400b83370b02) (w 0x1c2e7840f141e 0x7601f8042802f 0x28542df81c703fd 0x4420781bf0356)))) (q (q (q (w 0x8c4483401f8002 0x7c00340258002 0x241200fc0170e8e 0xa4c1488005003a) (w 0x405a86ad0856 0x279c01f8aa2803b 0x7436182d3004a 0x5c3a3801f016a)) (q (w 0xa4c1488001000a 0x1e227842b000e 0x1fa00bc1970001 0x114c07680e9009e) (w 0x4429d80070662 0xe8c0f140078002 0x12dc07f80130bd6 0xc1c01986490972))) (q (q (w 0x7cc358850f05f6 0x564002817f065a 0x7600087590022 0x1d41a789d90271) (w 0x16743158689110e 0x3040ed86470c7e 0x1fac00e87890342 0x1d640ac831d000a)) (q (w 0x7620780070002 0x16fc20f81e3057d 0x6ac3bc8a890746 0xcc25984b9096e) (w 0xcb40f982fb060e 0x103c000875902b2 0x6c3bd401f803a 0x113c003801d003e))))) (q (q (q (q (w 0xd3c4f48918803b 0x136450a88870026 0x39c0ed80590b3a 0x743f586b9019a) (w 0x180437b401f881e 0x7c39a83310966 0x762278007003a 0x45400580c500dd)) (q (w 0x284362401f81ae 0x1c18e80010fd6 0xa617086f4804b 0x24dc2df801f0049) (w 0x39c009849b142a 0x5642c08a0f020e 0x172c2828001000e 0x74207876100fe))) (q (q (w 0xa43bc4025889e 0x7c50a86c30b7e 0x1eac50780e70026 0x1d8403f80250b02) (w 0x4003844f081e 0x1a012c01d0b96 0x39a00dc7350036 0x7a43b080cd003e)) (q (w 0x113c20786b90b02 0x742e580010fd6 0x9400d8007004a 0x9bc227811a8037) (w 0x1c00d83130f52 0x1e00880010a76 0x1d1200dc0b90201 0x4aa00ec0070046)))) (q (q (q (w 0x2014251898f005a 0x7ac3ac87eb003a 0x189c07f401d8002 0x1e7c3ff8a7b0092) (w 0xbfc0c3859904c2 0x128c2f785ed020a 0x400285af151a 0x1c399801f85aa)) (q (w 0x760f5801d0e5a 0x1c08084590005 0xc04989fa8007 0xe003801d0202) (w 0x5c34f89b700e1 0xc39683350d72 0x1c00e810108b2 0x1dfc1d483868007))) (q (q (w 0x12ac07f85eb0aca 0x7843b2401d800a 0x1a0c00e80610272 0x191c30786490c56) (w 0x1fac00080050182 0x5600a807a803b 0x56400e81f30141 0x1c3b980010eb2)) (q (w 0xec0944023863a 0x160c14b84c30876 0x263c32180470c16 0x2a342518091002a) (w 0x56400287590fd6 0x412e817d097a 0x1c001801b0046 0x294423d8188802b)))))))) (q (q (q (q (q (q (q (w 0x9c06180bd09a2 0x4142d78001000a 0xc74080801b8946 0x54399873b0006) (w 0xe00180b9000e 0x98430d805b1531 0x78c0c382330516 0x17b406084810102)) (q (w 0x400289670bde 0xaa00ac4e705aa 0x543b789a10ac6 0xb5400387730002) (w 0xa2c042801c802b 0x4003877300c2 0x1a9c4208242803b 0x5400184e7003a))) (q (q (w 0x7600386c1019a 0x1400e80190edd 0x5400187730526 0x1c0808001000e) (w 0x108c1c982c4802b 0x124c06685bf1372 0x71c000401988b2 0x643b7401d8022)) (q (w 0x1d143608459003a 0xc00a84bd034a 0x664bf8015800e 0x22c05a89b912c9) (w 0x11e424380810dbe 0x116417085ef12ce 0x5c353840109ce 0x1c00c8101002a)))) (q (q (q (w 0x5c0e3876e802f 0x40422c80110002 0x5200bc0070032 0xc3a281a50fd6) (w 0x4a00ac017000e 0x2a2200bc09b012a 0xda00cc5bf09b2 0x40200ec49307f2)) (q (w 0xc1498007003e 0x7e00a831d03d6 0x8e401385550d55 0x13415582fb0646) (w 0x16ac2da8445009e 0x2a24211800b003a 0x124c2ee84d906ba 0xc00280cd06da))) (q (q (w 0x54000831d03d6 0x16fc00f845905aa 0x8e01380f2803b 0x7ac002830102a2) (w 0x4400a8001063a 0x22c346402585aa 0x11e42af86c70dbe 0x10042f785ed004e)) (q (w 0x16fc00e80250d2e 0x418e81eb000a 0x7c22c82d5002a 0x10f40f78022803b) (w 0xb5418e81eb000a 0x1b14249836d0346 0x5422c81c7003a 0x8e00f80010022))))) (q (q (q (q (w 0xebc0f1805705a1 0x17b42f789671272 0x8c20084d50936 0x7436281a30926) (w 0x11640e382d5063a 0x760008011003e 0x5400182930035 0x40400e80150122)) (q (w 0x6e19a8003800e 0x7400180b90d75 0x4043f580038036 0x24fc0f14007800e) (w 0x121c040810b05ae 0x413885ef12ce 0x1c22c830b05c2 0x6e001800105c2))) (q (q (w 0x1d2c06f81851201 0x157c23c82eb0172 0x1413880270bde 0x244c00384590616) (w 0x54000800305c2 0x1d2200ac5bf0036 0x116418580150172 0x400182e1000e)) (q (w 0x1edc44e40038036 0x14ec001400786ce 0x2a000c0010022 0x172c3b08373082e) (w 0x8cc09d86088007 0x2ac07181af0c46 0x1fd414f836904c6 0x15c40bf8ab10ae6)))) (q (q (q (w 0xc0c29d80050376 0xbec1a082a08023 0x2c43c685331486 0x48200ac0010946) (w 0x1cc417b401b8002 0x9a40008275011a 0x34c3598287051a 0x7600081650786)) (q (w 0x7200fc0010819 0x2a00ec00100a2 0x126c1618a71018e 0x7e406985f90bde) (w 0x8e000840f089e 0x29c42c481071395 0x126c2b7855f0cd2 0x17e42fb85eb0046))) (q (q (w 0x7e40f280d30786 0xc0c000840f089e 0x6bc044814c8047 0x156416182c9002e) (w 0x34c14983430022 0x4600083030c2e 0x126c25286c10d4e 0x17dc2fc897f077a)) (q (w 0xc0c01180390ee6 0x5e25e8603003a 0x11043a582fb029d 0x243c0da80238066) (w 0x14ec227815f03ca 0x7400b87510e8a 0x12bc47940178002 0x17bc24d80730ef6)))))) (q (q (q (q (q (w 0x9600083030bf2 0x2c00780031511 0x164c227840f0ec2 0x1b32001c00103ca) (w 0x943c084af12fa 0x113c23a84790006 0x74414c400f8002 0x17dc3b9817f0ae6)) (q (w 0xe41818617078a 0x150424989f4804b 0x17e424d802501ba 0x116439e89b90026) (w 0xc0c00787730eda 0x34c00e82930686 0x8a007c001002e 0x113c001873d01b6))) (q (q (w 0x1d443a287470a76 0x400e8017001e 0x3e00080ac8007 0x11ec00bc0cf0419) (w 0x414157802388f2 0x2a342fa8ab50612 0x1d443a6853b081a 0xd0c1e184a3100a)) (q (w 0x9600080d30526 0x940108001064d 0x4028801d0006 0x8342978ac48007) (w 0x24407f847b0c7a 0x41426288eb0b5e 0x9625e84a314c2 0x52c1f488f10fe1)))) (q (q (q (w 0x1adc0a440278002 0x79422780270032 0x6c20780d30b26 0x173c0e940198002) (w 0x6c00c80278002 0xbc2bd40198006 0x4dc46981e7017e 0x67434f83f30472)) (q (w 0x3c07280590b6e 0x439d853b01a6 0x14080897f0d72 0xc00e814b0856) (w 0x6e000801909ce 0x241b2819b0e71 0x32402c87950706 0x16ac1a780d301ce))) (q (q (w 0x16d408b80010b62 0x17741ae86f103be 0x4c1e1836d0926 0x1cf422c80d31372) (w 0x1fc40ef40098002 0x39c000806500d2 0x1ae4478846d0d3e 0x14ec00d84590012)) (q (w 0xc00e814b01a6 0x8a004c0010032 0x128c24c85ef020a 0x34c29d8a610b5e) (w 0xf0c00080630586 0x7400281010002 0x4e00c80090856 0x18c16187f10445))))) (q (q (q (q (w 0x2600480130002 0x1b34357800f0339 0x17c25180151012 0x9c3bb80630586) (w 0x1cfc028875101a6 0x4e00080090006 0x9c00989fb0201 0x24001873f01a6)) (q (w 0xe000826d0002 0x2609a809d05f9 0xbd2009c00105e5 0x413340158002) (w 0x6e00082688033 0x13da00ec0010f85 0x42de40238002 0xae00085c08053))) (q (q (w 0x1b92016c0010cf5 0x40c7402f8002 0xde00087168067 0x1c7a01dc0010e31) (w 0x41e4403f8002 0x10e000850c8083 0xaba022c00103a5 0x43ad40478002)) (q (w 0x12e00080d28093 0x58a026c00100a1 0x4018404f8002 0x14600080d88063) (w 0x32a02bc00100c5 0x40e540598002 0x6e00d81608003 0x544b888b701dd)))) (q (q (q (w 0xc227804b081e 0x2740818a4280b7 0x4202ec303026a 0x1ebc2fb89510936) (w 0x193c02140118606 0x14c03b848f08d6 0x1b044a882c10d4e 0x12c181877300ba)) (q (w 0x4436040438006 0x10c2a686a70012 0x16c39980390ee6 0x16c3a240098686) (w 0x1d9432340098012 0x16c3b6401183c2 0xe601380098012 0xcac17f81f10021))) (q (q (w 0x14a427083250422 0xa4401185cd0ee2 0x543a980310526 0x15c161804b0ede) (w 0x2401c87770006 0x44013876c8023 0x9c3a240118012 0x2602680090022)) (q (w 0x26004805b05c9 0x4600188050e91 0x11a011c8050011 0x60c18388c9033e) (w 0x2b342fc801f0bea 0x24251874d0ea2 0x138428282930686 0x4401180278006))))))) (q (q (q (q (q (w 0x6c01940118012 0x6e13c803500b2 0x1ac033800f0015 0x1aea005c04b0036) (w 0x1d343a5800b003e 0x241498343100a 0x126439b400b8022 0x414003400f8006)) (q (w 0x13842fc82ff1192 0x3c003c4a30a52 0x4dc012400f800a 0x1ce400d806d0d3e) (w 0x4401880248023 0x65401589bc8023 0x4435c86c70032 0x128c4bc80150096))) (q (q (w 0x1d2a007c005001e 0x3c396849902d6 0x6344a4400f8946 0xdc07040118946) (w 0xcc01582b90542 0x15c014801102c2 0x6400a804b0002 0x2c004800f0e7e)) (q (w 0x16ac02789708003 0x116c02588690076 0x40018013013e 0x16bc4cc80548003) (w 0x28a005c4a3020a 0x1cdc2f680070736 0x4140058031063e 0x2442d785f91272)))) (q (q (q (w 0x1400484a3100a 0x16ac02240078006 0x214c006803d0082 0xc4024802902e6) (w 0x74402873f0032 0xc00a8009000e 0x540138016800f 0x11ec23c81050096)) (q (w 0x17d42fc821b008e 0x1d2429b801f0946 0x400387510e9a 0x2e0018009000a) (w 0x29042af82250545 0x22fc2f6803d007e 0xa401982c302e6 0x1cb400c80570092))) (q (q (w 0x1aec02384790016 0x7c2fa82fb0436 0x1c3a6804b0bf2 0x2400084a3000a) (w 0x1600180150c06 0x8f2003c5d50831 0xc402481dd1286 0x12c01780070032)) (q (w 0x128c011800308b6 0x142003c0050012 0x1f6c3968019005a 0x5143a5801308b6) (w 0x2400380030e92 0x602680050002 0x27ec00080210011 0x96))))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2654356 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1106 85),(R u120 Z2057 120),(R u120 Z3310 120)⟩,⟨(R Z296 u69 69),(R (R Z1313 u58 58) u154 154),(R u62 Z2343 62),Z3774⟩,⟨Z671,Z1558,Z2592,Z4018⟩,⟨Z946,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u120 Z2899 120),Z4138⟩⟩,⟨⟨Z35,(R u85 Z1166 85),(R u106 Z2165 106),Z3420⟩,⟨(R Z404 u80 80),(R (R Z1388 u75 75) u92 92),Z2387,Z3903⟩,⟨(R u79 Z764 79),Z1614,Z2644,Z4041⟩,⟨Z984,(R u101 (R Z1904 u69 69) 101),(R u121 Z2932 121),Z984⟩⟩,⟨⟨(R u1 Z90 1),(R u120 Z1215 120),(R Z2218 u75 75),Z3519⟩,⟨(R u106 (R u76 Z489 76) 106),Z1496,Z2439,Z3951⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1672 1) 37),(R u120 Z2678 120),Z4065⟩,⟨Z1022,(R u101 Z1941 101),(R u121 Z2981 121),Z1022⟩⟩,⟨⟨(R u36 Z160 36),(R u57 Z1245 57),(R u37 Z2278 37),Z3663⟩,⟨(R (R Z533 u12 12) u15 15),(R u62 Z1519 62),(R u57 Z2490 57),Z3991⟩,⟨Z922,Z1765,(R u62 Z2770 62),Z4090⟩,⟨(R u85 Z1064 85),(R u101 Z1996 101),(R Z3103 u92 92),(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u85 Z1110 85),(R u57 Z2080 57),Z3319⟩,⟨(R u79 Z335 79),(R Z1336 u92 92),(R Z2351 u42 42),Z3820⟩,⟨Z683,(R u63 Z1571 63),Z2610,Z4024⟩,⟨Z959,(R u37 Z1873 37),(R u120 Z2906 120),Z4148⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1170 85),(R u106 Z2169 106),Z3470⟩,⟨(R u1 Z415 1),(R (R Z1392 u75 75) u92 92),(R u63 Z2399 63),Z3909⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2649,Z4045⟩,⟨Z990,(R u37 Z1908 37),(R u121 Z2936 121),Z990⟩⟩,⟨⟨(R u1 Z103 1),Z1219,(R Z2222 u75 75),Z3525⟩,⟨(R u76 Z496 76),(R u62 Z1504 62),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3955⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1698 65) 101),Z2688,Z4071⟩,⟨Z1031,(R u37 Z1960 37),(R u121 Z3029 121),Z1031⟩⟩,⟨⟨(R u76 Z178 76),(R u121 Z1268 121),(R (R Z2299 u61 61) u173 173),Z3670⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92),Z1529,Z2548,Z3999⟩,⟨Z926,(R u36 Z1775 36),(R u120 Z2792 120),Z4097⟩,⟨(R u85 Z1069 85),Z2009,(R u62 Z3178 62),(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1130 21),(R u121 (R u106 Z2096 106) 121),Z3325⟩,⟨(R Z349 u69 69),(R Z1340 u92 92),(R u106 Z2366 106),Z3854⟩,⟨Z705,Z1584,(R (R Z2618 u59 59) u179 179),Z4028⟩,⟨Z969,(R u101 Z1890 101),(R u120 Z2910 120),Z4157⟩⟩,⟨⟨(R u65 Z64 65),Z1187,Z2185,Z3489⟩,⟨(R u65 Z441 65),(R u21 Z1455 21),Z2413,Z3941⟩,⟨Z791,Z1641,Z2656,Z4052⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1932 101),(R u121 Z2942 121),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1224 120),Z2255,Z3608⟩,⟨(R u106 (R u76 Z500 76) 106),Z1511,Z2478,Z3982⟩,⟨Z894,(R u36 Z1724 36),(R u37 (R u21 Z2710 21) 37),Z4076⟩,⟨(R Z1040 u92 92),(R u37 Z1972 37),Z3052,(R Z1040 u92 92)⟩⟩,⟨⟨Z284,(R u121 Z1280 121),(R u101 Z2313 101),Z3703⟩,⟨(R u79 Z645 79),Z1540,(R (R Z2563 u58 58) u178 178),Z4003⟩,⟨Z930,Z1791,(R u63 Z2823 63),Z4126⟩,⟨(R u21 Z1077 21),Z2026,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1142 21),(R u121 Z2109 121),Z3412⟩,⟨Z385,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2379 u126 126),Z3899⟩,⟨(R Z719 u80 80),(R u79 Z1596 79),Z2639,Z4035⟩,⟨Z980,(R u101 Z1895 101),(R u57 Z2928 57),Z980⟩⟩,⟨⟨(R u65 Z69 65),Z1199,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3501⟩,⟨Z476,(R u85 Z1481 85),(R u79 Z2426 79),Z3945⟩,⟨(R (R Z798 u12 12) u15 15),(R (R Z1657 u80 80) u92 92),(R u36 Z2663 36),Z4058⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1937 101),(R u121 Z2974 121),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z141,Z1229,(R u106 (R u76 Z2262 76) 106),Z3639⟩,⟨(R u106 Z504 106),(R u62 Z1515 62),(R Z2485 u80 80),Z3986⟩,⟨Z901,(R u106 Z1755 106),(R u101 (R u85 Z2742 85) 101),Z4086⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1986 101),Z3099,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z289,Z1305,Z2329,Z3752⟩,⟨Z651,(R Z1551 u126 126),Z2588,Z4008⟩,⟨Z941,Z1811,(R u120 Z2839 120),Z4133⟩,⟨(R u21 Z1083 21),Z2046,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1107 85),(R Z2059 u100 100),(R (R Z3313 u126 126) u127 127)⟩,⟨(R Z298 u69 69),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2344,Z3810⟩,⟨Z674,(R u63 Z1560 63),Z2593,Z4019⟩,⟨Z954,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2900 120),Z4141⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1167 85),(R u106 Z2166 106),Z3424⟩,⟨(R Z405 u80 80),(R Z1389 u92 92),(R u63 Z2388 63),Z3904⟩,⟨(R u79 Z765 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2645,Z4042⟩,⟨Z985,Z1905,(R u121 Z2933 121),Z985⟩⟩,⟨⟨(R u1 Z91 1),Z1216,(R Z2219 u75 75),Z3521⟩,⟨Z491,Z1500,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3952⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1677 1) 37),(R u120 Z2680 120),Z4066⟩,⟨Z1025,Z1957,(R u121 (R u106 Z2982 106) 121),Z1025⟩⟩,⟨⟨(R Z162 u12 12),(R u57 Z1248 57),(R u37 Z2281 37),Z3665⟩,⟨(R (R Z534 u12 12) u15 15),(R u62 Z1520 62),Z2511,Z3992⟩,⟨Z923,(R u36 Z1770 36),(R u62 Z2771 62),Z4092⟩,⟨(R u85 Z1065 85),(R u101 Z1997 101),(R Z3104 u92 92),(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1111 85),(R u57 Z2083 57),Z3321⟩,⟨(R u79 Z343 79),(R Z1337 u92 92),(R u106 Z2356 106),Z3823⟩,⟨Z684,(R Z1574 u15 15),Z2613,Z4025⟩,⟨Z962,(R u37 Z1879 37),(R u120 Z2907 120),Z4149⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1171 85),Z2170,Z3473⟩,⟨(R u1 Z420 1),(R Z1393 u75 75),(R Z2404 u15 15),Z3911⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u36 Z2650 36),Z4047⟩,⟨Z992,(R u37 Z1910 37),(R u121 Z2937 121),Z992⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1221 120),(R u106 Z2250 106),Z3545⟩,⟨(R u76 Z497 76),Z1506,Z2463,Z3956⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1703 65) 101),(R u120 Z2691 120),Z4072⟩,⟨(R Z1036 u92 92),(R u37 Z1961 37),(R u121 Z3039 121),(R Z1036 u92 92)⟩⟩,⟨⟨(R u76 Z181 76),(R u121 Z1271 121),(R u101 Z2304 101),Z3689⟩,⟨(R (R u76 (R Z615 u75 75) 76) u92 92),Z1532,Z2554,Z4000⟩,⟨Z927,Z1782,(R u120 Z2795 120),Z4098⟩,⟨(R u85 Z1073 85),Z2011,(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190),(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1131 21),(R u121 (R u106 Z2100 106) 121),Z3327⟩,⟨Z353,Z1341,(R u106 Z2368 106),Z3866⟩,⟨Z715,(R u79 Z1585 79),(R (R Z2619 u59 59) u179 179),Z4029⟩,⟨Z970,(R u101 Z1891 101),(R u120 Z2911 120),Z970⟩⟩,⟨⟨(R u65 Z65 65),Z1193,Z2188,Z3491⟩,⟨(R Z455 u75 75),(R (R Z1470 u61 61) u157 157),(R u79 Z2415 79),Z3942⟩,⟨Z792,(R (R Z1653 u80 80) u92 92),(R u36 Z2657 36),Z4055⟩,⟨(R Z1012 u148 148),(R u101 Z1933 101),(R u121 Z2943 121),(R Z1012 u148 148)⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z1226 120),(R u76 Z2256 76),Z3613⟩,⟨(R u106 (R u76 Z501 76) 106),Z1512,Z2482,Z3983⟩,⟨Z897,(R u36 Z1725 36),(R u37 (R u21 Z2716 21) 37),Z4083⟩,⟨(R Z1041 u92 92),(R u37 Z1974 37),Z3084,(R Z1041 u92 92)⟩⟩,⟨⟨Z286,Z1288,(R u101 Z2316 101),Z3704⟩,⟨(R u79 Z647 79),Z1543,(R (R Z2565 u58 58) u178 178),Z4004⟩,⟨Z932,Z1808,(R u63 Z2824 63),Z4127⟩,⟨(R u21 Z1078 21),(R u36 Z2029 36),(R u63 Z3231 63),(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1144 21),(R u106 Z2154 106),Z3415⟩,⟨Z392,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2382,Z3900⟩,⟨(R Z720 u80 80),(R Z1601 u127 127),Z2641,Z4036⟩,⟨Z981,(R u101 Z1896 101),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z981⟩⟩,⟨⟨(R u65 Z70 65),(R Z1205 u56 56),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3505⟩,⟨(R (R Z481 u12 12) u42 42),(R u85 Z1484 85),(R Z2429 u127 127),Z3946⟩,⟨(R (R Z799 u12 12) u15 15),(R (R Z1658 u80 80) u92 92),(R u36 Z2667 36),Z4059⟩,⟨Z1016,(R u101 Z1938 101),(R u121 (R u106 Z2975 106) 121),Z1016⟩⟩,⟨⟨(R u36 Z151 36),Z1235,(R u106 (R u76 Z2265 76) 106),Z3641⟩,⟨(R u106 Z505 106),(R u62 Z1516 62),(R Z2486 u80 80),Z3987⟩,⟨Z903,(R u106 Z1756 106),(R u101 (R u85 Z2745 85) 101),Z4087⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),(R Z3100 u92 92),(R u85 Z1060 85)⟩⟩,⟨⟨Z290,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u62 Z2332 62),Z3756⟩,⟨(R u79 Z656 79),Z1553,Z2589,Z4011⟩,⟨Z943,(R Z1813 u100 100),Z2851,Z4134⟩,⟨(R u21 Z1085 21),(R u120 Z2047 120),(R u120 Z3307 120),(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1108 85),Z2064,Z3317⟩,⟨(R u79 Z331 79),Z1319,(R u62 Z2345 62),Z3816⟩,⟨Z675,(R u63 Z1562 63),Z2594,Z4020⟩,⟨Z956,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u120 Z2903 120),Z4143⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1168 85),(R u106 Z2167 106),Z3425⟩,⟨Z406,(R (R Z1390 u75 75) u92 92),(R u63 Z2390 63),Z3905⟩,⟨(R u79 Z766 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2646,Z4043⟩,⟨Z988,(R u37 Z1906 37),(R u121 Z2934 121),Z988⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1217 120),(R Z2220 u75 75),Z3522⟩,⟨(R u106 Z492 106),Z1501,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3953⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1678 1) 37),(R u120 Z2684 120),Z4069⟩,⟨Z1027,Z1958,(R u121 Z3027 121),Z1027⟩⟩,⟨⟨(R u76 Z172 76),(R u57 Z1251 57),(R u37 Z2287 37),Z3666⟩,⟨(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92),Z1521,(R u121 Z2516 121),Z3997⟩,⟨Z924,(R u36 Z1773 36),(R Z2776 u56 56),Z4093⟩,⟨(R u85 Z1066 85),(R u101 Z1998 101),(R u121 Z3150 121),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1112 85),(R Z2086 u42 42),Z3322⟩,⟨(R u79 Z344 79),(R Z1338 u92 92),Z2359,Z3824⟩,⟨Z687,Z1580,(R (R Z2615 u59 59) u179 179),Z4026⟩,⟨Z967,(R u37 (R Z1888 u5 5) 37),(R u120 Z2908 120),Z4151⟩⟩,⟨⟨(R u1 Z45 1),Z1180,Z2181,Z3475⟩,⟨(R u65 Z437 65),Z1447,Z2409,Z3913⟩,⟨(R (R u79 Z774 79) u80 80),Z1634,Z2651,Z4050⟩,⟨Z995,(R u37 Z1911 37),(R u121 Z2938 121),Z995⟩⟩,⟨⟨(R u65 Z117 65),Z1222,(R u106 Z2252 106),Z3550⟩,⟨(R u106 (R u76 Z498 76) 106),(R u62 Z1507 62),Z2467,Z3958⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1704 65) 101),(R Z2697 u100 100),Z4073⟩,⟨(R Z1037 u92 92),(R u37 Z1969 37),(R u121 Z3040 121),(R Z1037 u92 92)⟩⟩,⟨⟨(R u76 Z184 76),(R u121 Z1274 121),(R u101 Z2310 101),Z3697⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92),Z1537,Z2560,Z4001⟩,⟨Z928,Z1784,(R Z2804 u126 126),Z4124⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2016 36),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190),(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1133 21),(R u121 Z2102 121),Z3328⟩,⟨Z372,Z1352,Z2370,Z3868⟩,⟨Z717,(R u79 Z1587 79),Z2625,Z4031⟩,⟨Z971,(R u101 Z1892 101),(R u57 Z2926 57),Z971⟩⟩,⟨⟨(R u65 Z67 65),Z1194,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3495⟩,⟨Z459,(R u85 Z1475 85),(R u79 Z2417 79),Z3943⟩,⟨Z793,(R (R Z1655 u80 80) u92 92),(R u36 Z2661 36),Z4056⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1934 101),(R u121 Z2944 121),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1227 120),(R u76 Z2259 76),Z3632⟩,⟨Z502,(R u62 Z1513 62),(R Z2483 u80 80),Z3984⟩,⟨Z898,(R u36 Z1728 36),(R u37 (R u21 Z2719 21) 37),Z4084⟩,⟨(R u21 Z1046 21),(R Z1983 u167 167),Z3090,(R u21 Z1046 21)⟩⟩,⟨⟨Z287,Z1294,(R u101 Z2317 101),Z3742⟩,⟨(R u79 Z648 79),(R Z1548 u126 126),(R (R Z2567 u58 58) u178 178),Z4006⟩,⟨Z934,Z1809,(R Z2829 u56 56),Z4128⟩,⟨(R u21 Z1080 21),(R Z2035 u56 56),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1156 85),(R u106 Z2158 106),Z3417⟩,⟨(R Z401 u80 80),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2383,Z3901⟩,⟨(R Z721 u80 80),Z1606,Z2642,Z4037⟩,⟨Z982,(R u101 Z1898 101),(R u121 Z2930 121),Z982⟩⟩,⟨⟨(R u65 Z71 65),(R Z1206 u56 56),Z2201,Z3506⟩,⟨(R u76 Z486 76),(R u85 Z1487 85),Z2435,Z3947⟩,⟨Z830,Z1659,(R u120 Z2674 120),Z4060⟩,⟨Z1018,(R u101 Z1939 101),(R u121 Z2976 121),Z1018⟩⟩,⟨⟨(R u36 Z154 36),(R u57 Z1239 57),(R u76 Z2268 76),Z3645⟩,⟨Z528,Z1517,(R Z2487 u80 80),Z3988⟩,⟨Z906,(R u106 Z1758 106),(R u101 (R u85 Z2746 85) 101),Z4088⟩,⟨(R u85 Z1061 85),(R u101 Z1988 101),(R Z3101 u92 92),(R u85 Z1061 85)⟩⟩,⟨⟨Z291,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2333,Z3769⟩,⟨(R u79 Z657 79),Z1554,Z2590,Z4012⟩,⟨Z944,(R Z1814 u100 100),(R Z2858 u127 127),Z4135⟩,⟨(R u85 Z1103 85),(R u120 Z2051 120),(R u120 Z3308 120),(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1109 85),(R u57 Z2076 57),Z3318⟩,⟨(R u79 Z334 79),(R Z1335 u92 92),(R u62 Z2349 62),Z3817⟩,⟨Z678,(R u63 Z1566 63),Z2607,Z4021⟩,⟨Z957,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u120 Z2904 120),Z4145⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1169 85),(R u106 Z2168 106),Z3430⟩,⟨(R u1 Z408 1),(R (R Z1391 u75 75) u92 92),(R u63 Z2394 63),Z3908⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R (R Z1630 u64 64) u160 160),Z2647,Z4044⟩,⟨Z989,(R u37 Z1907 37),(R u121 Z2935 121),Z989⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1218 120),(R Z2221 u75 75),Z3524⟩,⟨(R u106 Z495 106),Z1503,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3954⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1692 65) 101),(R u120 Z2686 120),Z4070⟩,⟨Z1028,(R u37 Z1959 37),(R u121 Z3028 121),Z1028⟩⟩,⟨⟨(R u76 Z175 76),(R u121 Z1265 121),(R u37 Z2291 37),Z3668⟩,⟨(R (R u76 (R Z613 u75 75) 76) u80 80),Z1527,Z2541,Z3998⟩,⟨Z925,(R u36 Z1774 36),(R u120 Z2791 120),Z4094⟩,⟨(R u85 Z1068 85),(R u101 Z1999 101),(R (R Z3155 u126 126) u127 127),(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1129,(R u121 (R u106 Z2093 106) 121),Z3323⟩,⟨(R u79 Z346 79),Z1339,(R u106 Z2362 106),Z3825⟩,⟨Z690,(R u79 Z1582 79),(R (R Z2616 u59 59) u179 179),Z4027⟩,⟨Z968,(R u101 Z1889 101),(R u120 Z2909 120),Z4156⟩⟩,⟨⟨(R u65 Z63 65),Z1182,Z2183,Z3488⟩,⟨(R u65 Z440 65),(R u21 Z1449 21),(R u79 Z2412 79),Z3915⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),Z1636,(R u36 Z2655 36),Z4051⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1913 37),(R u121 Z2941 121),(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1223 120),(R u106 (R u76 Z2253 76) 106),Z3598⟩,⟨(R u76 Z499 76),(R u62 Z1510 62),Z2475,Z3981⟩,⟨Z883,Z1712,Z2700,Z4074⟩,⟨(R Z1039 u92 92),(R u37 Z1970 37),(R u121 Z3041 121),(R Z1039 u92 92)⟩⟩,⟨⟨(R Z190 u100 100),(R u121 Z1277 121),(R u101 Z2311 101),Z3701⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z1538,(R (R Z2562 u58 58) u178 178),Z4002⟩,⟨Z929,Z1785,Z2806,Z4125⟩,⟨Z1076,(R u36 Z2022 36),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1140 21),(R u121 Z2106 121),Z3357⟩,⟨Z383,Z1358,(R u106 Z2373 106),Z3896⟩,⟨(R Z718 u80 80),(R u79 Z1591 79),Z2630,Z4034⟩,⟨Z972,(R u101 Z1894 101),(R u57 Z2927 57),Z972⟩⟩,⟨⟨(R u65 Z68 65),Z1196,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3500⟩,⟨Z465,(R u85 Z1478 85),(R u79 Z2421 79),Z3944⟩,⟨Z797,(R Z1656 u80 80),Z2662,Z4057⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1936 101),(R u121 Z2945 121),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R Z139 u75 75),(R u120 Z1228 120),(R u106 Z2261 106),Z3635⟩,⟨(R u106 Z503 106),Z1514,(R Z2484 u80 80),Z3985⟩,⟨Z899,(R Z1737 u42 42),(R u101 (R u85 Z2736 85) 101),Z4085⟩,⟨(R u21 Z1050 21),(R u101 Z1985 101),Z3095,(R u21 Z1050 21)⟩⟩,⟨⟨Z288,Z1296,Z2325,Z3749⟩,⟨Z650,(R Z1550 u126 126),Z2583,Z4007⟩,⟨Z936,Z1810,(R u120 Z2838 120),Z4130⟩,⟨(R u21 Z1081 21),(R u120 Z2045 120),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1157 85),(R u106 Z2164 106),Z3418⟩,⟨(R Z403 u80 80),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u63 Z2385 63),Z3902⟩,⟨(R Z723 u80 80),Z1609,Z2643,Z4040⟩,⟨Z983,(R u101 Z1901 101),(R u121 Z2931 121),Z983⟩⟩,⟨⟨Z88,Z1213,Z2217,Z3517⟩,⟨(R u76 Z488 76),(R u85 Z1488 85),Z2437,Z3948⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1666 1) 37),Z2677,Z4062⟩,⟨Z1021,(R u101 Z1940 101),(R u121 (R u106 Z2980 106) 121),Z1021⟩⟩,⟨⟨(R u36 Z157 36),(R u57 Z1242 57),Z2276,Z3661⟩,⟨Z532,(R u62 Z1518 62),Z2488,Z3990⟩,⟨Z920,(R Z1761 u100 100),Z2753,Z4089⟩,⟨(R u85 Z1062 85),(R u101 Z1995 101),(R Z3102 u92 92),(R u85 Z1062 85)⟩⟩,⟨⟨Z293,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u62 Z2339 62),Z3773⟩,⟨(R Z669 u69 69),(R u63 Z1557 63),Z2591,Z4017⟩,⟨Z945,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u120 Z2888 120),Z4136⟩,⟨(R u85 Z1104 85),(R u120 Z2053 120),Z3309,(R u85 Z1104 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
