import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (lf 57349) (lf 1053944579064430754) (lf 6308945990) (lf 117658213859356)) (node (lf 86321394720901) (lf 136352328237236) (lf 9076843046387410583718) (lf 17047224384)) (node (lf 117110136283269) (lf 125908377215173) (lf 16712114357) (lf 117110136283269)) (node (lf 1843361) (lf 663629) (lf 3309867) (lf 1843361))) (node (node (lf 873787397950718084) (lf 7449600047) (lf 121510733455517) (lf 13423108168)) (node (lf 927837190414786694) (lf 174826644299830) (lf 128108608659657) (lf 16644595832)) (node (lf 12282159251) (lf 56630687883271) (lf 1153058410315284712) (lf 12282159251)) (node (lf 1351717) (lf 16040730831) (lf 3227975) (lf 1351717))) (node (node (lf 13221798021) (lf 12953460911) (lf 53332622835744) (lf 13087703092)) (node (lf 10403094675) (lf 9371810785588751548590) (lf 16040911023) (lf 136353669906516)) (node (lf 14698111123) (lf 44535120453701) (lf 3195139) (lf 14698111123)) (node (lf 3691372583) (lf 15101206735) (lf 3162479) (lf 3691372583))) (node (node (lf 1122313) (lf 1499191) (lf 1099005867797004484) (lf 123157516910646)) (node (lf 10182981059645083369476) (lf 581699) (lf 140753461969072) (lf 17047519332)) (node (lf 104464343285902) (lf 1044949476249731208) (lf 3277079) (lf 104464343285902)) (node (lf 3288653833) (lf 14430134419) (lf 116557896908816) (lf 3288653833)))) (node (node (node (lf 286727) (lf 368677) (lf 135254360342726) (lf 15771861020)) (node (lf 112710479126669) (lf 106115557187741) (lf 66527500755045) (lf 14228676692)) (node (lf 47832446984199) (lf 117111747289221) (lf 17114800375) (lf 47832446984199)) (node (lf 12953329821) (lf 14832771277) (lf 3211583) (lf 12953329821))) (node (node (lf 4630585349) (lf 11745419407) (lf 121510330736797) (lf 15033720928)) (node (lf 114908697059469) (lf 12953575607) (lf 15638241481) (lf 117661166649416)) (node (lf 14429905047) (lf 127007486189767) (lf 140754603065534) (lf 14429905047)) (node (lf 6778429477) (lf 16040714383) (lf 3195211) (lf 6778429477))) (node (node (lf 2617434119) (lf 12953460881) (lf 140752589652176) (lf 123157382692916)) (node (lf 7748434236364146507923) (lf 4362584112) (lf 140203773452463) (lf 126458199326806)) (node (lf 17594132414476) (lf 360328107062231048) (lf 3293443) (lf 17594132414476)) (node (lf 6912663591) (lf 14027432137) (lf 3342703) (lf 6912663591))) (node (node (lf 4899086345) (lf 3691298838) (lf 1099004218327990436) (lf 136351656640566)) (node (lf 99516339626131) (lf 1859779) (lf 2007267) (lf 16644923512)) (node (lf 53328528777233) (lf 181424653697090) (lf 3293473) (lf 53328528777233)) (node (lf 57177826181128) (lf 696340) (lf 126453501706256) (lf 57177826181128)))) (node (node (node (lf 1204357) (lf 11611185293) (lf 135254360244374) (lf 12080930868)) (node (lf 918828891648401540) (lf 103915996946589) (lf 8121032807) (lf 15033983072)) (node (lf 12282159251) (lf 8412634141899923931268) (lf 17114783959) (lf 12282159251)) (node (lf 15100813457) (lf 990906280989720716) (lf 3326271) (lf 15100813457))) (node (node (lf 2508919334607006007301) (lf 1450033) (lf 995415378645057692) (lf 1925283)) (node (lf 6493974569610265067656) (lf 17114341567) (lf 1925347) (lf 15772221512)) (node (lf 1220745) (lf 127008023109831) (lf 17249067233) (lf 1220745)) (node (lf 99517413499013) (lf 53331750395977) (lf 3342667) (lf 99517413499013))) (node (node (lf 10134560903) (lf 12282388627) (lf 140752589553824) (lf 136351522422836)) (node (lf 46732801122323) (lf 12953575601) (lf 16040927441) (lf 125359358771296)) (node (lf 8117414157133615890572) (lf 114912455614661) (lf 3178765) (lf 8117414157133615890572)) (node (lf 127005338427527) (lf 15101206729) (lf 85771570872336) (lf 127005338427527))) (node (node (lf 9731907717) (lf 9076653868811560468630) (lf 60480119693350) (lf 109964048269376)) (node (lf 12147990677) (lf 46734143692805) (lf 2023635) (lf 12147990677)) (node (lf 1297089471455658000) (lf 1925325) (lf 3309861) (lf 1297089471455658000)) (node (lf 163830319906850) (lf 1098999269653364932) (lf 10940022812) (lf 163830319906850)))) (node (node (node (lf 1335431) (lf 3288719399) (lf 14698569883) (lf 12886237248)) (node (lf 13892722831) (lf 864795044384964764) (lf 7047258185) (lf 15436636262)) (node (lf 1761431) (lf 47833655336967) (lf 16577650871) (lf 1761431)) (node (lf 1351843) (lf 6375989319) (lf 3227973) (lf 1351843))) (node (node (lf 13221568645) (lf 3288702993) (lf 1843297) (lf 2080931)) (node (lf 7674638256168252833928) (lf 12819292335) (lf 1957999) (lf 123159530176596)) (node (lf 10537361555) (lf 7896134315035445444742) (lf 17248821441) (lf 10537361555)) (node (lf 810742502000967812) (lf 12396644407632502292496) (lf 3318163) (lf 810742502000967812))) (node (node (lf 13355835527) (lf 3557064724) (lf 1876069) (lf 13087719478)) (node (lf 46732801122309) (lf 17248559281) (lf 17248886961) (lf 17047486560)) (node (lf 855771900466610318) (lf 1044949476249747652) (lf 3277077) (lf 855771900466610318)) (node (lf 8486322024707295297670) (lf 14430150867) (lf 105562780467216) (lf 8486322024707295297670))) (node (node (lf 900799099506311300) (lf 1581237) (lf 131407143297191) (lf 125357211287616)) (node (lf 14295670933) (lf 97926681115943859833552900) (lf 1728691) (lf 14295670933)) (node (lf 12953329821) (lf 1925339) (lf 3162411) (lf 12953329821)) (node (lf 1925293) (lf 9003002017000365523092) (lf 10469531676) (lf 1925293))))) (node (node (node (node (lf 286725) (lf 1417261) (lf 6308945942) (lf 123155772080156)) (node (lf 95117487743109) (lf 12685107355) (lf 9076870068535266164902) (lf 13422362691)) (node (lf 7822230220957683957892) (lf 117111478853765) (lf 16443547861) (lf 7822230220957683957892)) (node (lf 15100813457) (lf 630853) (lf 3326251) (lf 15100813457))) (node (node (lf 1089541) (lf 11879702695) (lf 123709890928845) (lf 14228414548)) (node (lf 1187857) (lf 174826644299822) (lf 16712016103) (lf 2080835)) (node (lf 14429642899) (lf 98530627489893313900199942) (lf 140754603131118) (lf 14429642899)) (node (lf 3557138469) (lf 14027448463) (lf 3260743) (lf 3557138469))) (node (node (lf 7231862348606289805445) (lf 11879702673) (lf 6510215200) (lf 109963242962996)) (node (lf 10403111059) (lf 1581121) (lf 17114718415) (lf 17047388244)) (node (lf 14698373275) (lf 40136939708425) (lf 3227907) (lf 14698373275)) (node (lf 3154436103) (lf 123709085573265) (lf 3211631) (lf 3154436103))) (node (node (lf 4899020807) (lf 34638307581975) (lf 1099005867797004452) (lf 125356540198966)) (node (lf 10537312403) (lf 1614019) (lf 1153052362061512880) (lf 15772467302)) (node (lf 104463940632718) (lf 647245) (lf 3277083) (lf 104463940632718)) (node (lf 3288637449) (lf 14698569875) (lf 117657408552976) (lf 3288637449)))) (node (node (node (lf 548883) (lf 11879686309) (lf 118211594469526) (lf 136349911810076)) (node (lf 112711552868493) (lf 103916399665309) (lf 57731273498697) (lf 14362001475)) (node (lf 1252030384766599174) (lf 125907840311429) (lf 16712130791) (lf 1252030384766599174)) (node (lf 15100813469) (lf 14027432077) (lf 3244351) (lf 15100813469))) (node (node (lf 2483200005) (lf 16040452263) (lf 1008927827197329612) (lf 15302156388)) (node (lf 114908697059465) (lf 140200686117047) (lf 16712016073) (lf 123158724870216)) (node (lf 118209782145159) (lf 127008023060679) (lf 140204243271870) (lf 118209782145159)) (node (lf 6778298373) (lf 1071971074416623758) (lf 3244363) (lf 6778298373))) (node (node (lf 4764917767) (lf 864788446912544912) (lf 123709823778976) (lf 125356405981236)) (node (lf 1220629) (lf 4362584096) (lf 131407143362735) (lf 15772336214)) (node (lf 6936696433977169445004) (lf 468414498119122952) (lf 3326211) (lf 6936696433977169445004)) (node (lf 6912532487) (lf 15101206733) (lf 3252619) (lf 6912532487))) (node (node (lf 9740205138888510980100) (lf 34088551759894) (lf 1099005867796758692) (lf 17047142454)) (node (lf 117108525670547) (lf 1613893) (lf 2007251) (lf 2081003)) (node (lf 53330676293661) (lf 1695949) (lf 3178789) (lf 53330676293661)) (node (lf 57177826164744) (lf 5704810516) (lf 15771762704) (lf 57177826164744)))) (node (node (node (lf 1335429) (lf 12684992653) (lf 1108003719927611542) (lf 12214255651)) (node (lf 918828892453707908) (lf 864795044787683500) (lf 7047274569) (lf 15301640259)) (node (lf 14429642899) (lf 1630279) (lf 17114783927) (lf 14429642899)) (node (lf 15101075617) (lf 1695823) (lf 3350935) (lf 15101075617))) (node (node (lf 9463472261) (lf 4362477615) (lf 1008927826794610844) (lf 16643981347)) (node (lf 7674566190327676371080) (lf 12819325111) (lf 827469) (lf 136352864600136)) (node (lf 87970997764232) (lf 118211393151111) (lf 17249067201) (lf 87970997764232)) (node (lf 125906229502117) (lf 53331750395921) (lf 3178833) (lf 125906229502117))) (node (node (lf 11208302727) (lf 1482805) (lf 1153045214430625952) (lf 17047126068)) (node (lf 29139004465157) (lf 17248559295) (lf 17248936145) (lf 126458870415456)) (node (lf 12819112087) (lf 110514274869385) (lf 3244301) (lf 12819112087)) (node (lf 819750800901554310) (lf 14027399313) (lf 10939924496) (lf 819750800901554310))) (node (node (lf 110510650499205) (lf 1499317) (lf 57181517430822) (lf 116561118134336)) (node (lf 14295474325) (lf 55530236715013) (lf 2023603) (lf 14295474325)) (node (lf 1297089473536073756) (lf 1695939) (lf 3326245) (lf 1297089473536073756)) (node (lf 1433773) (lf 990909030104334484) (lf 98966515908636) (lf 1433773)))) (node (node (node (lf 1597575) (lf 4228259887) (lf 120960977617050) (lf 548899)) (node (lf 11745222791) (lf 1564735) (lf 8121032777) (lf 1925187)) (node (lf 12282159239) (lf 56629748359175) (lf 2039929) (lf 12282159239)) (node (lf 1368227) (lf 7449731143) (lf 3293509) (lf 1368227))) (node (node (lf 11074117765) (lf 35737416605713) (lf 6510329936) (lf 100067638165556)) (node (lf 1204243) (lf 140200551833775) (lf 201218077605934) (lf 125358553464916)) (node (lf 12550643867) (lf 8486430125394151096454) (lf 1157564758855778496) (lf 12550643867)) (node (lf 1026915284114751620) (lf 123709085573321) (lf 3178861) (lf 1026915284114751620))) (node (node (lf 11208417415) (lf 3557064724) (lf 6778560549) (lf 109963377180726)) (node (lf 10182836931262867980292) (lf 9445602264933595480224) (lf 140753462165712) (lf 126459138850916)) (node (lf 87971266216078) (lf 936859236700815496) (lf 3293461) (lf 87971266216078)) (node (lf 3288653861) (lf 14698586323) (lf 9664225296) (lf 3288653861))) (node (node (lf 15944059559941) (lf 16711688373) (lf 9076870068535266394310) (lf 126456722931776)) (node (lf 99516339626117) (lf 117111747322053) (lf 1108019663920054450) (lf 99516339626117)) (node (lf 15100813469) (lf 1053962173398220994) (lf 3195179) (lf 15100813469)) (node (lf 1925295) (lf 1098999269653250196) (lf 13087506460) (lf 1925295))))) (node (node (node (node (lf 548869) (lf 3288703013) (lf 5839044630) (lf 125354795368476)) (node (lf 112709673787525) (lf 12819325083) (lf 9076870067985174806694) (lf 13423370312)) (node (lf 1237015) (lf 125907571875973) (lf 16443547829) (lf 1237015)) (node (lf 15101075617) (lf 630797) (lf 3178801) (lf 15101075617))) (node (node (lf 1409359877) (lf 12819243183) (lf 123709890928797) (lf 14362001443)) (node (lf 44533509398541) (lf 174826577117230) (lf 15638257865) (lf 2080963)) (node (lf 118209782145171) (lf 98531217785703672605851654) (lf 1153061708850118846) (lf 118209782145171)) (node (lf 6778363941) (lf 16040714439) (lf 3342663) (lf 6778363941))) (node (node (lf 1543577607) (lf 12953460909) (lf 141302345474257) (lf 116560312827956)) (node (lf 12013723795) (lf 35738356162593) (lf 17114718383) (lf 123159664394326)) (node (lf 981886983818403986) (lf 44535120437257) (lf 3252619) (lf 981886983818403986)) (node (lf 6912598055) (lf 14027448465) (lf 3244399) (lf 6912598055))) (node (node (lf 1140924421) (lf 4161200166) (lf 1044961022799544484) (lf 126456051843126)) (node (lf 12147925139) (lf 1630403) (lf 140753059315888) (lf 136354877866086)) (node (lf 1318945) (lf 630851) (lf 3178785) (lf 1318945)) (node (lf 57177826181156) (lf 1744981) (lf 123154966773776) (lf 57177826181156)))) (node (node (node (lf 9518817198302440767492) (lf 11879686285) (lf 135254360342678) (lf 17046929436)) (node (lf 95118293049477) (lf 106115557138589) (lf 7047274597) (lf 14362894422)) (node (lf 1252047976952643590) (lf 125908377182341) (lf 16712130775) (lf 1252047976952643590)) (node (lf 123705863938193) (lf 14832738501) (lf 3277119) (lf 123705863938193))) (node (node (lf 4630683653) (lf 12819226767) (lf 1008927827197329564) (lf 15435874339)) (node (lf 114908697043081) (lf 12953575599) (lf 1117020816129425608) (lf 125357748158536)) (node (lf 10134659209) (lf 118210990497927) (lf 17249067257) (lf 10134659209)) (node (lf 55528894341157) (lf 1712209) (lf 3260747) (lf 55528894341157))) (node (node (lf 4765048839) (lf 12550840499) (lf 140752589652128) (lf 126455917625396)) (node (lf 29139004465171) (lf 35738289045536) (lf 140203773255855) (lf 136353804124246)) (node (lf 8117288054694580748428) (lf 468418346611163144) (lf 3350935) (lf 8117288054694580748428)) (node (lf 56628540203047) (lf 123709085556881) (lf 3187075) (lf 56628540203047))) (node (node (lf 9731907719) (lf 12282290327) (lf 1892455) (lf 12885450816)) (node (lf 117110136283283) (lf 46734412161093) (lf 2007219) (lf 17047683192)) (node (lf 53330676293649) (lf 1679555) (lf 3195173) (lf 53330676293649)) (node (lf 385069) (lf 5704810516) (lf 136349106503696) (lf 385069)))) (node (node (node (lf 1597573) (lf 846773498580074636) (lf 14832853203) (lf 12215148598)) (node (lf 9731956871) (lf 864795044787683484) (lf 66527500738633) (lf 15302418532)) (node (lf 1237127) (lf 47834058006599) (lf 16577781975) (lf 1237127)) (node (lf 303139) (lf 5436465223) (lf 3178821) (lf 303139))) (node (node (lf 10000343173) (lf 3288719377) (lf 53332690001999) (lf 16644333688)) (node (lf 7674638256168252850316) (lf 140200551866551) (lf 827437) (lf 17047289928)) (node (lf 1269787) (lf 127007486173319) (lf 141304358772929) (lf 1269787)) (node (lf 125905692565637) (lf 53331750363153) (lf 3293521) (lf 125905692565637))) (node (node (lf 13355786375) (lf 434212) (lf 15504023779) (lf 105565330604086)) (node (lf 46731190509573) (lf 12953559217) (lf 17248936113) (lf 15772418144)) (node (lf 12819062935) (lf 128106595147913) (lf 3178773) (lf 12819062935)) (node (lf 1035927981531652258) (lf 15101206673) (lf 98965710602256) (lf 1035927981531652258))) (node (node (lf 13490004101) (lf 1581239) (lf 495453140528185382) (lf 117660629778496)) (node (lf 12147925125) (lf 55531042021381) (lf 1859795) (lf 12147925125)) (node (lf 1319069) (lf 1794255) (lf 3211559) (lf 1319069)) (node (lf 1417379) (lf 1098999269653364884) (lf 100066027552796) (lf 1417379)))) (node (node (node (lf 1335443) (lf 7449485359) (lf 123709890978005) (lf 1335363)) (node (lf 13892706439) (lf 35738356211759) (lf 15638257893) (lf 1925315)) (node (lf 14429642887) (lf 56630687948871) (lf 16712130793) (lf 14429642887)) (node (lf 1466531) (lf 5302181903) (lf 3342661) (lf 1466531))) (node (node (lf 13221601413) (lf 4362477585) (lf 53332622835744) (lf 105565196386356)) (node (lf 1543675923) (lf 17114325175) (lf 17114718439) (lf 126458065109076)) (node (lf 14698127515) (lf 8486466157489704943750) (lf 3162371) (lf 14698127515)) (node (lf 1026919682161262724) (lf 14027448521) (lf 3309933) (lf 1026919682161262724))) (node (node (lf 13355901063) (lf 12148056213) (lf 57181383196708) (lf 116560447045686)) (node (lf 10182981046450943836164) (lf 1597507) (lf 140753462165680) (lf 15772450916)) (node (lf 104464343318678) (lf 1044945627757707400) (lf 3326229) (lf 104464343318678)) (node (lf 2617548809) (lf 14295916691) (lf 13087408144) (lf 2617548809))) (node (node (lf 9887797121270329483268) (lf 2039989) (lf 9076870068535266394278) (lf 15772155968)) (node (lf 117108525670533) (lf 125907840344261) (lf 16712114405) (lf 117108525670533)) (node (lf 1319057) (lf 1679437) (lf 3244331) (lf 1319057)) (node (lf 1532067) (lf 1761367) (lf 109961632350236) (lf 1532067))))) (node (node (node (node (lf 155655) (lf 401453) (lf 51682885550102) (lf 126454307012636)) (node (lf 95118293082253) (lf 855787295844221082) (lf 1908841) (lf 14227767363)) (node (lf 47832446984211) (lf 125908377247941) (lf 16443416757) (lf 47832446984211)) (node (lf 10805813393) (lf 14027432133) (lf 3162431) (lf 10805813393))) (node (node (lf 2483101701) (lf 12819226791) (lf 123709890863261) (lf 14362632278)) (node (lf 2951695242168969052172) (lf 140200686117051) (lf 16712016101) (lf 116561655005256)) (node (lf 14429642887) (lf 118211393167559) (lf 140754603131070) (lf 14429642887)) (node (lf 3557072901) (lf 13893165199) (lf 3162443) (lf 3557072901))) (node (node (lf 4764803079) (lf 11879686289) (lf 123709890896033) (lf 117659824472116)) (node (lf 14161240211) (lf 35738289045536) (lf 140203773452495) (lf 125358687682646)) (node (lf 1286173) (lf 468418346611163204) (lf 3260675) (lf 1286173)) (node (lf 3691307015) (lf 123709085556937) (lf 3285391) (lf 3691307015))) (node (node (lf 4899020805) (lf 4161200150) (lf 9003056068993060733092) (lf 15772074038)) (node (lf 14295408787) (lf 1728707) (lf 2023669) (lf 17047535718)) (node (lf 35736342732817) (lf 647235) (lf 3244321) (lf 35736342732817)) (node (lf 57177155076104) (lf 696388) (lf 125353990062096) (lf 57177155076104)))) (node (node (node (lf 1106053) (lf 12684992677) (lf 1108003719927611542) (lf 12080021539)) (node (lf 112711552966797) (lf 106115557073053) (lf 66527500755017) (lf 15033172035)) (node (lf 1237139) (lf 7822338331541218279556) (lf 17114783975) (lf 1237139)) (node (lf 12953329809) (lf 13758931085) (lf 3309887) (lf 12953329809))) (node (node (lf 4630814725) (lf 8781505959783715618958) (lf 1008927827197264028) (lf 15436374118)) (node (lf 114909770817673) (lf 140200686117039) (lf 1958123) (lf 126457259802696)) (node (lf 1237129) (lf 127007083520135) (lf 141304358969569) (lf 1237129)) (node (lf 88255274414894044026257412) (lf 53331750412361) (lf 3293515) (lf 88255274414894044026257412))) (node (node (lf 9597689991) (lf 12148170899) (lf 1153045214430625952) (lf 15772057652)) (node (lf 46731190509587) (lf 4362469408) (lf 9372022478413690945710) (lf 17047404630)) (node (lf 8117414157133615939732) (lf 468418346611146760) (lf 3178761) (lf 8117414157133615939732)) (node (lf 88859811120685952352403462) (lf 14027432081) (lf 3219847) (lf 88859811120685952352403462))) (node (node (lf 13490004103) (lf 105015642742935) (lf 60480119693382) (lf 13087801408)) (node (lf 10537312389) (lf 55531042054213) (lf 2023651) (lf 10537312389)) (node (lf 1297071879269613584) (lf 1794253) (lf 3227941) (lf 1297071879269613584)) (node (lf 385059) (lf 121510330671253) (lf 17046831120) (lf 385059)))) (node (node (node (lf 1204359) (lf 1433647) (lf 14832853147) (lf 12885426211)) (node (lf 11745239183) (lf 864795044787617948) (lf 8121032805) (lf 15435874371)) (node (lf 1499287) (lf 56630687899719) (lf 16577781943) (lf 1499287)) (node (lf 319523) (lf 6376005711) (lf 3195205) (lf 319523))) (node (node (lf 11074084997) (lf 4362477613) (lf 192420978090062) (lf 2080803)) (node (lf 7674638256168252850312) (lf 17114325179) (lf 200117827764268) (lf 117661971955796)) (node (lf 18924920850) (lf 127008023044231) (lf 17249018081) (lf 18924920850)) (node (lf 125906229436549) (lf 12396576851988690042896) (lf 3211615) (lf 125906229436549))) (node (node (lf 11208351879) (lf 434196) (lf 8634112179769926238370) (lf 12214362166)) (node (lf 46732801187861) (lf 12953460897) (lf 17248886993) (lf 136354475212896)) (node (lf 12819062927) (lf 114912455598217) (lf 3227925) (lf 12819062927)) (node (lf 1035923583015338118) (lf 8265082710607389065360) (lf 100065222246416) (lf 1035923583015338118))) (node (node (lf 13490069641) (lf 2039991) (lf 60480052314150) (lf 123158187999296)) (node (lf 14295408773) (lf 97926681079912863791333380) (lf 1859763) (lf 14295408773)) (node (lf 10805813393) (lf 1925327) (lf 3309863) (lf 10805813393)) (node (lf 1532077) (lf 1098995421161226388) (lf 105563585773596) (lf 1532077)))) (node (node (node (lf 1597587) (lf 4228243495) (lf 123709890977949) (lf 1597603)) (node (lf 13892968591) (lf 1432179870104207406) (lf 136904835916005) (lf 16643981379)) (node (lf 14429905047) (lf 56630151012359) (lf 17249018089) (lf 14429905047)) (node (lf 1859747) (lf 14027448519) (lf 3211591) (lf 1859747))) (node (node (lf 11074183301) (lf 11215908654132681342992) (lf 6510329888) (lf 12080144436)) (node (lf 10134659219) (lf 17114325167) (lf 16040911055) (lf 15772319828)) (node (lf 12550627475) (lf 1646665) (lf 3187075) (lf 12550627475)) (node (lf 1368103) (lf 114912858284177) (lf 3342701) (lf 1368103))) (node (node (lf 13356032135) (lf 9002857884217955877012) (lf 128108474179749) (lf 117659958689846)) (node (lf 10182981059645553156114) (lf 565315) (lf 130857454665904) (lf 136354743648356)) (node (lf 104464343318670) (lf 1044949476249747592) (lf 3211543) (lf 104464343318670)) (node (lf 7046750245) (lf 14698602707) (lf 109960827043856) (lf 7046750245))) (node (node (lf 9887797121271134789636) (lf 2040001) (lf 8781695141208057757862) (lf 136352327729216)) (node (lf 117110136348821) (lf 112713432342661) (lf 16712114389) (lf 117110136348821)) (node (lf 1581217) (lf 5436448837) (lf 3260715) (lf 1581217)) (node (lf 1925307) (lf 52232641372183) (lf 116558702215196) (lf 1925307))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x802377c3170801 0x242153c2a7055e 0x1444204438f871e 0x1194274846a8de3) (w 0x11ae278852288cb 0xfce1fd84eb07e5 0x4641fdc5110819 0x43c08a80208de7)) (q (w 0x102c27884108deb 0xfda208c3270817 0x40608086f78606 0x8ba37cc0f907e9) (w 0x13fc290422f898a 0x1bf629a844c8df7 0x80237fc1810265 0xcac2074701857e))) (q (q (w 0x1c1617d83f08e07 0x102a37cc5070df1 0x157c0854707865a 0x1c2e0ba81588e13) (w 0x1c362f980f90bfd 0xfca2afc55f0219 0x5d40ad470f85f6 0x194c07c86c28e23)) (q (w 0x16042dc85ae8e27 0x8238ac1f106d2 0x15342c14717865a 0x5d4099458383e2) (w 0x3c407986448e33 0xe1c1af470d8e1a 0x82c100471b86ba 0x18d435080208e3b)))) (q (q (q (w 0xad615a82008d43 0x1c7e32481930c79 0x19da38bc2e50e2d 0x4ca390c18b0312) (w 0x16040f847238316 0x1c960c084508b03 0x464313868d0de9 0x1a2431186f48e4f)) (q (w 0x1ca60d4825a8deb 0x4ca395c4290e1d 0xc341fb472d80ee 0x1cc61ec840c8e5f) (w 0x18ea399c27d0c89 0x197239ac27704fa 0x17342bc473784ee 0x3740f885550e73))) (q (q (w 0x1cf618084668e77 0x1f40f887390aa1 0x15461e4836080fb 0x148239cc1a103c9) (w 0x172c2a1473f8a5a 0xd1a3a0c00d0afa 0xbc0f347438626 0x1d1e2e585aa8e8b)) (q (w 0x110a3a4c2ef07cd 0x6a422e474b82da 0x56c14282c08e9b 0x15342a542c182c2) (w 0x153612780c88a97 0x7923a7c0610691 0x126422e47518352 0xbbc33847538352))))) (q (q (q (q (w 0x88c0e947558cf2 0x15142a1800c8eaf 0x151627e84608a87 0x192a3acc13b02b9) (w 0x17223adc64305de 0x1d040f8475d8b06 0x1d7e1da84428e83 0x7c23b0c52d0ca5)) (q (w 0x16ac1b4457d8afa 0xa4414582008b57 0x1d9629686ea8ec7 0x323b3c13d0835) (w 0x14aa29ec53f0a7a 0xbac1f3453f857a 0x1d5e0cd87568ed3 0x2d23b5c30d08cd))) (q (q (w 0x4e4064476d848e 0x14aa3b8c0eb0edf 0x1c40594773856e 0x1dde06b82568eeb) (w 0x1dd23bcc23d059d 0x9f432947758102 0x1cc23bec52d0ef7 0x5f42f7477f8232)) (q (w 0xa540fb82988f03 0xa560cd81d283ef 0x2da14cc39f0895 0xf441ad4783812e) (w 0x1e1e26482008f0b 0x103a3c4c3df0811 0x1e2e28c812507c2 0xa26144828f0401)))) (q (q (q (w 0x165a147c2eb08d1 0x8440a845978b9e 0x1e3e1e084508f1b 0x12123c8c42708a5) (w 0x3dc1fa47938626 0xa1e09d82868f2b 0x1aba3cbc13b029d 0x1e23ccc49b0922)) (q (w 0x74a03cc093016a 0x74e113826f00b6 0x1c723cdc3170809 0x3e41fb4225844a) (w 0x1e7625e85228e3b 0x1e7e28383d90e39 0x11f22a5c54b0019 0x145424047a18a1e))) (q (q (w 0xd3a3d1c455093a 0xc5c23a47a580d2 0x1ea604b81608f4f 0x11ca15ac2bb0569) (w 0x12941af42bb862e 0x115423d47ab87a2 0x1ebe01c83f68f5b 0x149a197c32f0f55)) (q (w 0x1d1c2cc47ab8536 0x6ea2ccc2f706d2 0xe3a0ddc03b0422 0x66c0e9403d807a) (w 0x6ee0cc81ba83a7 0x133a0eac19b03a9 0xb9419e438f895e 0xcee172833a867b)))))) (q (q (q (q (q (w 0xce222bc2e908ad 0xb8c187433985ca 0xc461718310861f 0x75a0ecc19b03b1) (w 0x6640dc41d78336 0x6f60cc81bc8373 0x73a112c1990449 0xb7c17c41cf832e)) (q (w 0xbde16f82f685f3 0xc92191c2e10645 0x6540d7432585c2 0x133e281873c835f) (w 0x1daa39ec1870ee9 0x141c38e47478a06 0x122e24582ba8e3b 0x322a4c5490019))) (q (q (w 0x151c00645418a82 0x151e2bc81f0801b 0x7c22bcc57b03e1 0x169c1b441f18afe) (w 0x15fe2d483688af7 0xda22d3c5ad06d1 0x16c41b445a98b5e 0x161e2e6858686d3)) (q (w 0x151a2d6c5cd0b81 0x17342bd45478b9a 0x15b62e7856c8af7 0x15e22a0c5cf0a81) (w 0x173c2bf45798b9e 0x155e2e585568aff 0x16822b7c5cb0add 0x171c2d145a18b96)))) (q (q (q (w 0x362e3800c8b47 0x169a0f8c5c703e1 0x16e42ad45a78b8e 0x15a62dc85688ab7) (w 0x16d22cdc5b90b35 0x16e42a445af8b72 0x16a62dc85a88a93 0x15ca2c8c5930b21)) (q (w 0x164c2ae45738b26 0x164e34e80208abb 0x821b9c3730041 0xb8c01042e785ce) (w 0xb7616e802085c7 0x82172c2e50041 0xdb401042e985d2 0x16c634a802086db))) (q (q (w 0x822dac6850041 0x19bc01045b98d12 0x171e35280208b83 0x822e5c68d0041) (w 0x1a6401045cd8cb2 0x196634880208b9f 0x82320c6410041 0x17ec01045dd8bba)) (q (w 0x7e00f837a8043 0xdea2fdc61f06f5 0x6c1bd4015802a 0xdee31885fa8037) (w 0x115a2c9c6310b25 0x187416e4457833e 0xba60cf82e885bb 0x16d22d8c62b0b61))))) (q (q (q (q (w 0x188c2dc45b58c42 0x170630c85c08b73 0x172a2e3c6390b8d 0x18542e645cb8c4e) (w 0x173e31785ce8b9b 0x19022fdc6290cb1 0x174c2ee46158c22 0x862f880208ba7)) (q (w 0x140c1fb84f508d1 0x17c60d482548bbb 0x1ab2197c06f065d 0xd8230cc49b092e) (w 0xf4430fc4a90602 0x6c00f86a08c53 0xd82320c6e9002a 0x196625483d1060a))) (q (q (w 0x19be08d811105c5 0x1a1632183170c99 0xfcc37c83dd05c5 0x190c24a864a8d13) (w 0x7140e587408d1b 0x1a5603080b88d23 0xa1a34cc1c908e1 0x6540f24287849a)) (q (w 0x48c064469d832e 0x3a409c824f07c2 0x1dae19584848d4b 0x19aa3bac0cb07d5) (w 0x582154c2a90562 0x72423947b1812a 0x6c00f85c08f67 0x71c13447b5802a)))) (q (q (q (w 0x5400d85c68f6f 0xac416d47b98dd6 0x1eee04380b085b7 0x14aa3dec1270e0d) (w 0x141c08047bf8a22 0x48c09386a08203 0x1f0e16f83e68f83 0x1f1628c8129081d)) (q (w 0xb6a3e3c1a103cd 0x151c2c242db8a66 0x15ec2d9423f847e 0x86c132457b876e) (w 0x16ce25284de8b0b 0x11c23e4c04b08e5 0x1f223e5c21d0432 0x12f427147c98092))) (q (q (w 0x1f3e25e85288f9b 0x1f4625283d309bd 0x12f4252832b08f5 0x1f561d7834c8fa7) (w 0x79a3ebc04105c5 0x6c2d847d98056 0x14aa3edc015003e 0xf6438147dd897a)) (q (w 0x144425e84828fbf 0x1f5e0cc87d68fc3 0x102a3dac67d0f69 0xe3421747e38626) (w 0xf1405a47e587ee 0x7c17247e78132 0x14cc15885268fd3 0x16a42de84b68fd7))))))) (q (q (q (q (q (q (w 0x14ac13784128fdb 0x129425e847c84df 0x8cc11b85808fdf 0x5400d85ca8fe3) (w 0xa923f9c6cb003e 0x13d423d42a58b1a 0x129419584bd0826 0x74e0e9852a8feb)) (q (w 0x145425e87e10fea 0xf6437847e18656 0xf6420947f7865a 0x1fee3e0840a8ff3) (w 0x1ff629982a70a4d 0x14cc12282a70a49 0x1f8625287e0854f 0x11ca3ffc46b0811))) (q (q (w 0x72424686990736 0x1294195835e9003 0xef41e486409007 0xfdc1c68310900b) (w 0x44076880787ea 0x10bc0bb80b29013 0x202e1ba8099078a 0x1e720e1c1c303d1)) (q (w 0xebc220480d8a5a 0x1bac00f87b8901f 0x204624687b28f73 0x110a1d2c3a50a55) (w 0x90410043b38766 0xcb43f44813848a 0xf6408047e9864e 0x115e2588456902b)))) (q (q (q (w 0x205e1af803906b1 0x79240cc0ed07ed 0x1441ad481b8392 0x207e1f082e6903b) (w 0x1492410c20b0161 0x91c1218201056e 0x142439f482389c6 0x7343ae84ba8e7f)) (q (w 0x20963e186868ebb 0x12dc17b859b0b79 0xa740e682648b7b 0xb7c1a38682904f) (w 0xcc05a482985c2 0x129423d482b816e 0x14443e9482d897a 0x14ac25c84708fa7))) (q (q (w 0x10cc1b7842c905f 0x2dc019809286df 0x5ac21f4033816a 0x10b604980b8816b) (w 0x282219c3bb08a1 0x8b60ae815b045a 0x12f4153483186ea 0x46420648338a1e)) (q (w 0x8ac23c81d6906b 0x1bc173447980be 0x14f42ca82f6906f 0x20ee04380b89073) (w 0x118a41ec3db07f1 0x1154231483f8366 0x25c11180b09083 0xf442724843852a))))) (q (q (q (q (w 0x4ae09587f8908b 0x1142423c207059d 0x65c132484987a2 0x213622a84fa9097) (w 0x17e2427c1c904d1 0xeb41a44851827a 0x214e29b84488693 0x1a1a42ac0c105b9)) (q (w 0x17e416e87770f2a 0x18fc3cac13d0282 0x215e20b841904fa 0x215c42cc4ff1049) (w 0x215607b885490af 0x209242dc5330d45 0x11ba42ec63f0a0e 0x12e425e86970912))) (q (q (w 0x1a4c17086a30a46 0x1f0c343850310bf 0x105c3ca84e710b6 0x9e431f47958832) (w 0x1e5642b869f0f2a 0x1a0a42dc3d10891 0x5ac42848618602 0x106442a83f490c7)) (q (w 0x1d432c4419882e 0x1a1c3bb88508cb3 0x14c4273885f0a06 0x217442b869f0d46) (w 0x214420c882490a3 0x1f6052807c8833 0x211c16582cf053a 0x4f42fc84430292)))) (q (q (q (w 0x19b420c868f10c6 0xd94002861b0f2a 0xb3a052c1350cae 0x110c0a4884700fa) (w 0xd94002861b02d6 0xd9628787dc80fb 0xb8425d84770d2e 0x160c2e486a306ce)) (q (w 0xa6c30d88470833 0xf3c1c84795853a 0x26400a84290612 0x1e540b685db0102) (w 0xa6c0ba81610d36 0x1f42fc813905ba 0xb84202810504c6 0x106203ec29d026a))) (q (q (w 0x11ea09ac61b0476 0x143c263823b8652 0x1f0c03e86868833 0x1e5624b845c80fb) (w 0x1cea3cec50f0f39 0x95c0b582070432 0x186c13282cb0592 0x4ca002c00b000a)) (q (w 0x4e416e800b80e2 0x5ac0b685f90bb6 0x414165885502ca 0xb8403e8825080a) (w 0x1f63368657014a 0x1a1c39dc3d90de5 0x2a428c6a30f86 0x2144345485781de)))))) (q (q (q (q (q (w 0x20d203ec68f00fa 0xf6442a83f509ce 0x218e1e0844a90bb 0x4cc22580610691) (w 0xb7c17081810232 0x1a1c16f87750d06 0xf1c00a434990ba 0x217608c84110896)) (q (w 0xb72432c3bb0895 0x112a42ec69b10ba 0x217400f8867878e 0x6041a4869b10ca) (w 0x217617084048693 0x32c07b83eb0d0d 0x21a616f80750266 0xfac065874f0265))) (q (q (w 0x4ca3a7c2df05c2 0x1a1c42a83f30072 0x1a0c22583ad0e9e 0x126c1a5474f90d2) (w 0xb7c170806110d3 0x2174082874e90d7 0x1f41a4868b0302 0x1a241404349814a)) (q (w 0xd2416e80c1104a 0x14a21a4c51b0c3a 0x5416e474f8986 0x21be1e0886d803e) (w 0x1c92438c69b0712 0x21c435188738a62 0x1f6052807d0692 0x4cc03a886b0d05)))) (q (q (q (w 0x21a21a4c2dd02fe 0x103a434c2df05c2 0x6a43ca48718a2a 0xc042ee479585be) (w 0xfdc434886090eb 0xd2409980c700c2 0x1a4c082850302fe 0x21541708795080a)) (q (w 0x214434582790c7e 0x1a2a03ec07d104a 0x41408c8349880a 0x4e42fc485185c2) (w 0x1454381486181ae 0x21de17087b28e07 0xfda437c3cb10dd 0xf4440b48798602))) (q (q (w 0x3f416e487b8656 0x9f431f40c18182 0x21fe286840c90fb 0x1cfa440c17d0e59) (w 0x1ddc34348838956 0xfd41c683f6910b 0x1f963f283f4871b 0x1c4341875f0bb5)) (q (w 0x14b4293488780ea 0x31c0a282850d46 0x13fc42a87e509e2 0x221c0b685da818f) (w 0x554293485580e2 0x5d409986a30a5a 0x1a7c16e80c110aa 0x9fc33684f100fa))))) (q (q (q (q (w 0x18fa443c07d0d3e 0x1a4c341827d0ea6 0x221c1fb830d0606 0x1f434f84ff05be) (w 0x31c34782dd0182 0x4e4052807d0d3e 0x1f434f80a5018e 0x31e24988768183)) (q (w 0xb32060c0c11049 0xbfc2a84753847a 0x221e25c846e85ff 0x1c94437c69b10dd) (w 0x2174345452f8a5e 0x29429786a28e4b 0x1f6060807d0d3e 0x1482052c42307e5))) (q (q (w 0x17420640c1894e 0xccc205452f8812 0x121c43b4889824e 0x31e063868290ef) (w 0x103a445c5370a41 0xf2c229488d80b6 0x22460c5844c911f 0x1a8c406c50b1019)) (q (w 0x1a8c42c873e9127 0x1a5c32b80c70956 0x32c2ee48599126 0x224e12a82570342) (w 0x1c0244ac0cb04ad 0x58405b820d050a 0x176c0be80950166 0xd2c1d683b500c2)))) (q (q (q (w 0x1a6c30e82e11052 0xa1624d868305be 0x1c0607c82570c7d 0x4ca43cc50310f1) (w 0x1c6a3bac2df0eea 0xa143414897865a 0x1c02142c11500de 0x226608a81330196)) (q (w 0x5f433687790bb5 0x1a1c44c816502fe 0x1f43e186a3050a 0x21e2142c8590d3e) (w 0x1c0434347c38196 0xb7c06583eb0e03 0x226408a81329133 0xa14347818100de))) (q (q (w 0x474392489980fa 0x32c3804725820a 0x21ac380c1330eea 0x1a0c0c087258e4a) (w 0x1a7c142868f1132 0x21ba03ec07d10b2 0x3b434442858036 0x1c940db87d7061e)) (q (w 0xf2c341846308c2 0x141430e844b07a2 0x14c435147758302 0x20a2435c85b0faf) (w 0x21be0c0844b075a 0x1a5c4358683091e 0x1a5a3bac77508aa 0x1dd424e84a9018e)))))))) (q (q (q (q (q (q (q (w 0x60422547758cae 0x93c1f080c890d7 0x21aa44cc11301ca 0xf741fa486b87a2) (w 0x1a0c24a886e9137 0x12563ba869310d6 0xb3a3bac01b10d9 0x1a6c142486b82ce)) (q (w 0x107441242858782 0x21be1c4828490db 0x21b443787d708a1 0x1dd224ac4950302) (w 0xf7443c47758d36 0x21b603081328faf 0x8b244ec3a10a51 0x4cc02783a30156))) (q (q (w 0x112c428889f82b6 0x1f412b80cb0302 0x114224ac4950c7e 0x1a8c0c0886f0a62) (w 0x12564128495083a 0x120a428c7770bf1 0x21f2437c5150656 0x109c34385f90eee)) (q (w 0x125434f88530846 0x214620f885090a7 0x136c25f87750892 0x140427f863f0d0e) (w 0x1dd628584a30a42 0x221427f873f0d45 0x125434f818b0bf2 0x114413e88770c7e)))) (q (q (q (w 0x1a7c42987750d2e 0x1a7c29b8657092a 0xf7c2974775892a 0x20a4243888a90a7) (w 0x1dd41d684950d3e 0x31a414c77507a2 0x195c285869707a2 0x31e3ba84950d3e)) (q (w 0x106c31f88510d0d 0x20a4275850109fe 0x1a7c03e8285018e 0x1dd41e58775092a) (w 0xa161f08702818f 0x12561e780890171 0xd7a280c3bd09c5 0x5ac165450b8652))) (q (q (w 0xa6c158866d0eeb 0x47408982dc9053 0x11bc0d6875c90a3 0xb84244845d08e6) (w 0x1a7c16f861b06ce 0x19b20d6c65710b2 0x14cc14d8367800a 0x31c347885f0a56)) (q (w 0x1a5c25e850f08b2 0x216434f86a3035a 0x1cba0d6c3e50cae 0x1444206885101ee) (w 0xd9a30dc50307b2 0x31c347829b0562 0x98c23b43678cae 0x12f43368697000a))))) (q (q (q (q (w 0x149c29585330972 0x195c063868f05c2 0x11de3e18256800b 0xed4002868309e2) (w 0x5940be84430bb6 0x2174082836702ba 0x1a3c03e861b0d16 0x1a4c35183e5018e)) (q (w 0x1c9416e4005835a 0x1a7c43c830d0d06 0x22641ec80f910b2 0x4ca0d6c79f00fa) (w 0x1bc16e43678232 0x6b41b380390622 0xe343cf807d1132 0x6b607c850707b2))) (q (q (w 0x404428870705b9 0x5f42ed83b50d06 0x22640d681650886 0x31c347807d07b2) (w 0xa7413181348203 0x19b441482cb059e 0x5d40bf85db0bf2 0x1a8c42e816502fa)) (q (w 0x4d632b80c70d1e 0x215416e83dd0a99 0x4cc158804f0cda 0x41409a815d02b6) (w 0x404345885d0d46 0x3e4063868f00fa 0x1a1a002c0050c7e 0x1616f800507ce)))) (q (q (q (w 0x9c2027c3df0819 0x1464398407d8536 0x1182080c11f018f 0x103409ac4eb09ea) (w 0x6b60028519023e 0x32416f886107d5 0x9443eb8687026a 0x1a0c03a806f05ba)) (q (w 0x184098812f10d2 0x9dc34f82730c7e 0x5d42fc42dd800a 0x32c06b81050266) (w 0xb7c17083eb080a 0x17e644a83f686cf 0xb741b386870a06 0x1a2c00282730c7e))) (q (q (w 0x1f5a0d6c135035a 0x12a40d642dd81ce 0x41408f834886cf 0x127434b434985c2) (w 0x195e14d82c88c37 0x96c0ee84730c35 0x176c0be81330196 0x1a0c434806100d2)) (q (w 0x6b424382e106ce 0x9dc34f82730c7e 0x6b60028349000a 0x5440a6813b0525) (w 0xd9e28c827085c3 0x1a7a30dc5130a7d 0x9cc13b863f0f2a 0x6b43498697800a)))))) (q (q (q (q (q (w 0x5f40308700835b 0x1a0c43480690bb6 0x6b434b86930602 0xd2400282770d3e) (w 0x6e20d6c825000a 0xaf413843498422 0x1cc1ad45db8a26 0xa1e15b828680e7)) (q (w 0x91c12182010ec6 0x39407a85b88d27 0x103419b881e81eb 0x1d0234bc5150816) (w 0x1c064138269017a 0x1f7a383c50f08f5 0x143c24147258a2a 0x1040dc472f897a))) (q (q (w 0x34406c854a8e63 0xf74076854c8e83 0x1536288878881db 0x15ea3aec1150e31) (w 0x10ec1c083950682 0x1c123cac3e70802 0x4243db47058846 0x1f0e2c085490f6f)) (q (w 0xc923ebc20904a9 0x65412a47df872a 0xc4c203460f8c1e 0xaee0cb82ba880f) (w 0x1ac25d85ad0a9d 0x11c4239823d0736 0xaee34e81e70576 0x21e21cdc4550fa5)))) (q (q (q (w 0x124415d45ad87b2 0x6540048003032e 0x12e4294400383de 0xc3ee862c8013) (w 0x18cc425829b0c6e 0x656139861304fa 0x65428780030c59 0xe13e86330c6e)) (q (w 0x18b413e84910c65 0xa6c25c87be832b 0x65442584710c6e 0x9cc30981970c5a) (w 0x1f720cac0030c4a 0x184c42586370536 0x18940ca851504e6 0x109437c40038006))) (q (q (w 0x9e430b419587b2 0xd0421d40038006 0xe001860e832f 0xa120f7c4c30a01) (w 0xe841c742858226 0xc3a15dc4dd09ca 0xf5422843418082 0xf6443f43a18322)) (q (w 0x3d607c80f48a03 0x11c2307c48908e5 0x146409546138912 0x185e28887f48257) (w 0x1a22312c5071011 0x123434c462d81f2 0x18de1b5880a8c67 0x120a137c51904dd))))) (q (q (q (q (w 0x189223fc47f09de 0x125c36d448387ba 0x12243a646258922 0x1a763e581e48d13) (w 0x122a3a6c0031071 0x87423847cb8392 0x10422f83108feb 0xc5c237445f871a)) (q (w 0x1f6e36e87da88df 0x171a404c4a506b9 0x40a405c11d0226 0x10da081c017001e) (w 0x104a40fc57f0b6e 0x512412c51107be 0x5160b0816302ea 0x58e001854b06d1))) (q (q (w 0x36a413c10704d1 0x20a6001853d0aaa 0xc5420083970699 0x212e10281ae9073) (w 0x110a428c56b035d 0x21661da885582d2 0x17ea264c4c90a55 0x1e1a42ec115021e)) (q (w 0x1e1e2878485095e 0x6c00a801f0ba5 0x424414485f8bd6 0xf2c3c84861820e) (w 0x994024810c90d3 0x154205410d84ce 0xcac3c4487780a2 0xc0c03947898a2a)))) (q (q (q (w 0x21e62d2832480e7 0xfe627484f507f1 0x14f2348c0030d21 0xc006453d8006) (w 0x15060018540801b 0x150a2a5c0030a95 0xc2a445438006 0x160600185808a93)) (q (w 0x15f22c1c0030b05 0xc2a3457d8006 0x15e600185788a8f 0x1c520f8c00303e1) (w 0xc3f847158006 0x8fe001823e8fe3 0x1d02380c0030e01 0xc3e147418006))) (q (q (w 0x1f0e25484ce8007 0x11ca43ec5490b01 0x150c2e2487f8636 0x221610584de8b8b) (w 0x17ea445c53d0a9d 0x1b5400f80150036 0x22661ca81628bf7 0x1032450c7f1059d)) (q (w 0x4961f08519024a 0x4ca229c19308a5 0x1c22451c11d10ee 0x7c415247098a82) (w 0x229605e8828854b 0x14aa453c4350b55 0xbb40b148a9856a 0xfa41f380d5019e))))))) (q (q (q (q (q (q (w 0xfca455c319062a 0xd6a456c30301ee 0x22be18183f3006a 0x22c625783d109b5) (w 0xdc4230834108c5 0x15419c43418962 0x22d623286dc9167 0x11f245bc06903d5)) (q (w 0x6a40f548b9893a 0x11f402f847a9177 0xc9245ec4b1095e 0x1afa2d0c5ab0b42) (w 0x22fe06580f907d2 0x7a2460c1c904c9 0x9ec39848c38392 0x13f4253854508c6))) (q (q (w 0x182213dc4b103f2 0xdc41bb85fb10aa 0x68414748c586f2 0x231e2158150851f) (w 0x9741d688b1118a 0x118c26d83410e62 0xde41b884af03f2 0x9d433348b18962)) (q (w 0x1a40f488c58392 0xf445884a90d62 0xde41bb885f03f2 0x22dc35848b186e2) (w 0x118423484a90342 0x217c25888b1116f 0x22c61b8837906ee 0x217c2588231116d)))) (q (q (q (w 0xdc41bc83770492 0x4ac3c58592916f 0xc4c18b86670fe6 0xdc40f4834b0392) (w 0x1ac4034837906ee 0x22dc1758301061a 0xb6416b82d51162 0xddc124885f0462)) (q (w 0x1ba4248837106f2 0x1494375412b84f6 0x4ac27382d9095e 0x14a2095c6dd05a2) (w 0x9e4327427b895e 0x6a446281e485af 0xb5c095848d0462 0xb5e28785248257))) (q (q (w 0x22ea16cc54b10f1 0x127435887db00d2 0xddc1b88487094a 0x1cc4230478b86f2) (w 0x1cc625881f908c6 0x12c423e850f0dd5 0x1f6e09586e3095e 0x1fce45e82750529)) (q (w 0x6a436e846309ce 0x1f6c0df81e50342 0x4ac37181fb0462 0x1fcc23e47db8962) (w 0x125c36e873109ce 0x1ba412981fb0fb6 0x12c409586e304fe 0x1e2c42f47db895e))))) (q (q (q (q (w 0xddc1b882310492 0x1f6c09586e306f2 0x17402c81448257 0x15c0a2478b802e) (w 0x193a02dc01700b6 0x1b72095c2790256 0xbbc45a47db85de 0x9cc32747f385d6)) (q (w 0x14fe257853e90f3 0x38c17248b18a1e 0x22d60c3813301de 0x11f445e88b10529) (w 0x12c425786eb0a1e 0x95432748b183f6 0x195c16b48b784e6 0x136411884af0dd6))) (q (q (w 0xb5e09588b10cfa 0xa6c375850f0a55 0x14ac3754657895e 0x22ee29885249163) (w 0x22c6257829b1161 0x22c645885110dd5 0xd7a462c5110a45 0x140c23148c980ee)) (q (w 0x233628c88349197 0x157a467c1a90db9 0x1cc4467455f8a82 0x9c413984ed0c9e) (w 0xaf408b88b709db 0x22de37587318a26 0x1b72467c53109b5 0x144423186cb0916)))) (q (q (q (w 0x992468c4b109ce 0x14ac469c6670536 0x7240f281a111a2 0x8c425788b70cce) (w 0x1bac16b86e30922 0x23464588264916f 0x1012445c88b00d5 0x222c46ac3210212)) (q (w 0x1a6c46886cb104e 0x9c16b86e30146 0xaf408b84ec8147 0x7a405186670a26) (w 0x124445b823103ca 0x92c37582d70dc6 0x28e09581fb03f2 0x28c0e487310ccd))) (q (q (w 0x28e37582d70dc6 0x14b425785090a45 0x28e37580a30dd2 0xaf433381c911a5) (w 0x13b613d82d70dc6 0x13b2398c0e30b25 0x149a051c0a309b2 0xb22276c513057a)) (q (w 0x22de095867d0462 0x2346257829b0a51 0x1baa469c1190815 0x14c0eb40a38146) (w 0x223602f888c91af 0x22340ec833b04dd 0x28c1bb81fb095e 0x7661ec851105ae)))))) (q (q (q (q (q (w 0x123c05181bf08e5 0x1b2c16b86e3062e 0x76637586b103b2 0xc0436e868910f1) (w 0x75446b835b05d6 0x17c0fc824b07a6 0x28c0fd81d903ae 0x4ae16b86e30256)) (q (w 0x22dc14d827b0dd5 0x68412a41d989b2 0x193c1f387f30497 0x1ac40ec83410a0a) (w 0x16620ecc12b0d7e 0xe0c3a68473063e 0x95c1f3802d01a2 0x1b8c05181bf0d36))) (q (q (w 0x76419f845905ae 0x118a095c12b0d7e 0x8c425885050e72 0x193a137c0a3037e) (w 0x764254826f0256 0x4ae16b86e30922 0x28c0df82310ea1 0x1b8c09586dd0912)) (q (w 0x9cc0ea412b85ae 0xb5c0fd812b0c9e 0x9dc0ea412b8146 0x1ba416b80a303f6) (w 0x12bc26e40a38256 0x1172095c7650146 0x199a0eac1ab05e6 0x128c37182771182)))) (q (q (q (w 0x147437585250536 0x4ae257812b0a3e 0x16ea0ecc0590675 0x15243f8426f8a8e) (w 0x69411b81ea85af 0x9440908770863f 0xc84307434187ba 0x71c2a143218396)) (q (w 0xaf445d451d8afa 0x14fa28fc513095e 0xd2a29fc6eb0a26 0x1d72344c49d0fb6) (w 0x2304371473980da 0x12bc46885230a1e 0x11f23aec5310cce 0x230c371878706aa))) (q (q (w 0x7e403b85eb047a 0x12c40ff8631095e 0x9cc3ae435580c2 0xd2c14786dc8ebb) (w 0x72418b848b03ce 0x1ac445984850dc6 0x12c41bb84af06aa 0x1baa147c06107fa)) (q (w 0x9ea1aac6d50eba 0xa023aec5350562 0x1bac1aa851f0256 0x1bac36a875d0daa) (w 0x11040b685ea86ab 0x11061aa83ad07a6 0x5940be87790bd5 0x1b56034834c8a3f))))) (q (q (q (q (w 0x28c25784410b65 0x98c20387868883 0x7fc31881f9037e 0x127423144078962) (w 0x15242c081a50dba 0x7a408481a1004e 0x101c413826903ca 0xa74375869b0962)) (q (w 0x222a203c53f0cce 0x230c41381e5004e 0x1b8c0e488d50dde 0x1e5435f8507080e) (w 0x199c34d816d058a 0xd5421f83550a7e 0x9c104887c880f 0x1a6c16288c303ca))) (q (q (w 0x195c37181c9053a 0x16a41c084428b67 0x209c2d986dd9142 0x195c37181c911aa) (w 0x199c34d8407086a 0x2da203c3550a7e 0xce402c85b389ae 0x7e43c3847d051e)) (q (w 0xddc0ff8631095e 0x199c1fe80a30962 0x166375850f0a7e 0x14c45e80570b65) (w 0x143c2208059052a 0x14fc37580a303f6 0x1ac4082888080b3 0x1b8c0e486ef04d6)))) (q (q (q (w 0x1e5435f850700b2 0xb2c0b288bf0d36 0x101c164823d0bd6 0x16629f866706aa) (w 0x76c0f080310a91 0x1edc08383e701be 0xe0c1c2855b04ca 0x10d43f8871504ce)) (q (w 0xb2411982370d36 0x14fc33382cb02d6 0xeb421d41e186aa 0x101c0f0805909c2) (w 0x193c1aa80a3095e 0x28c25787d080b3 0x9e402c867c8147 0x4242a140598c9e))) (q (q (w 0xa3e129828083c3 0x16629f812b00b2 0x1bac158853304f5 0xb240ed826484f7) (w 0x16613d8058880f 0x110610f822108e1 0x1baa0e5c1cb10fd 0x1efc375453f857a)) (q (w 0x16ce02c86cb095e 0xb2413281db04a9 0x43400685608c63 0x11f41898688821b) (w 0x7243718515090a 0x1b2c25884af037e 0x14543b5468980b2 0x12bc0df81c90dc6))))))))) (q (q (q (q (q (q (q (q (w 0x9443b744af8962 0x9923aec3e10963 0x12be02c86cb095e 0xf9c17888a504cd) (w 0x9923b2c69b07d2 0x5ac13387650092 0x1b2c45883550596 0x22c425786b100b2)) (q (w 0x1b2c32782730cce 0x231a3b2c67d00b2 0x284077876b8102 0xddc1b881fb0b26) (w 0x4e41f2843906f2 0xa6c28f816102ba 0x13e420940a186aa 0x7fc02d878b06ce))) (q (q (w 0x164365851906f2 0x16c14980a080b7 0x19f40ff81f90536 0x3bc39840a184a6) (w 0xd9e0b6875283f7 0x7ec3ae876b0b25 0xd5421c837906e2 0x7ee0ba80590d96)) (q (w 0xf940fd853f00b5 0x1d9405083670bd6 0x7e414983550cfa 0xa043b2825303fe) (w 0x1d9412987770c12 0x28613c805b8256 0x77412c80d10219 0x1ac40e3868900ce)))) (q (q (q (w 0x1a6c14d84af04ca 0x28432785b300b2 0x16e02d82750cce 0x1afc1ec83fb0dd5) (w 0x46402c86cb00b6 0xb3202cc0590d96 0x17ac0b6823d0cae 0x126c37186b10146)) (q (w 0x4ac37480590922 0x3642a1405986aa 0x16413d867c80b7 0x100402588a480b3) (w 0x7aa050c1ad0806 0xe6420240a3805e 0xaf42988528821b 0x209c0b1412b897a))) (q (q (w 0x8640e741f98392 0x1ed20fdc1e703d6 0x79a0ffc41f084e 0x1624151404d809a) (w 0x7a40f681ce84f7 0x73e0fd884b035e 0x73a0fdc37f0885 0x15042a485750ae2)) (q (w 0x230c42581e68527 0x152416c85710392 0x79c42581e886ab 0xdde139865486e3) (w 0x19821bcc1a503c9 0xf441ac441384e6 0xddc31e44af894a 0xbc418a816286ef))))) (q (q (q (q (w 0x9e413a863a8a3f 0xc740e287148a7f 0xde61bc857c8aeb 0x1f62051c0290145) (w 0xac0f54593804a 0x12943974025804a 0x17ae17683688b67 0x96a304c2350af9)) (q (w 0x984140425b8346 0x195e0d687088c9f 0xa4e01682ef0525 0x1982053c0a71115) (w 0x1154383466784ea 0x19aa33ec49d097a 0x144c138468984ea 0x1a2634486808d37))) (q (q (w 0x79a11cc2390c11 0x15f411c82191116 0xa4a11cc1ad0a86 0xdda149c3170686) (w 0x12bc33d453f8a7e 0x1932304c6770ce2 0xbac324875b095e 0x29e05381e88d63)) (q (w 0x12c32bc0bd0cad 0xf9a35fc4030802 0xfa435f86cb805a 0x29e0d680a68d7f) (w 0x794371c1c10af9 0x3640d382588dd3 0xc542f583e68dd7 0x41c08486eb0a96)))) (q (q (q (w 0xb2414e857c8bd7 0x68c4508171047a 0x29a0b8c56704aa 0xd8c1ce807f0dc6) (w 0x152c2d282d90fbe 0x1fe0d685430aa6 0x29e0b1838307cd 0x76c132821b0af9)) (q (w 0x68c053831d00fe 0x95406b81ad0a86 0x159c2a4817102e6 0x17ac06b81ad0a86) (w 0x41c0d686eb07d2 0x7e416c407f8212 0x9e435841718802 0xc4c0b8831d0c12))) (q (q (w 0x100c08481070802 0xbac2598459035a 0xd8c053417187ce 0xf9c455874d014f) (w 0x100403f83e90142 0x100c08481ad020e 0xa741bc41738d7e 0x150c0b882c904c6)) (q (w 0x41c0d681090e92 0x116c11c41718806 0x1d241f38171040e 0x1fc084810702e6) (w 0x1b2c35f84030802 0xdfc1b4407f87d2 0xf9c21d8741072a 0x100c200804b07d2)))))) (q (q (q (q (q (w 0x195a0b8c07f035a 0x222a0b9c04b005a 0xdfc1aa843d02d2 0x65c0d6874d06c6) (w 0xb402580a102e6 0x100c05e83e70802 0x2860b883e900fe 0xf9c21d82f51131)) (q (w 0x2f4200804b0966 0x28403f81ad0806 0x15c0eb407f87d2 0xbb418c851e8143) (w 0x5841d4852a82e3 0x136023804c82e7 0x1014024804503cd 0xec1a4404d809a))) (q (q (w 0x18c3f881c2832f 0x70e2cc85a90e2a 0x7a42dd82330a8d 0x10140228049096e) (w 0x12da0e1c1c30732 0x5c420241db8706 0x34406c81ad0e12 0x115425e88b882e3)) (q (w 0xaac29341f98a1e 0x29c17b42d98a26 0x6b43a0859d02e2 0x29e1f480d101b2) (w 0x16f20b8c3830385 0xe5c2028045069a 0x3640d6881f0732 0x29c1c1804d0346)))) (q (q (q (w 0x1fb20e1c07f07d2 0x68c0e184350706 0x1fc0d680a7009a 0xe640858404814f) (w 0x1d0400683690ac2 0x42e06880d9035a 0x1ca2053c0a707cd 0x6a4259804d0216)) (q (w 0x11d2053c07f014e 0xe0c1b4410b8392 0x68c25b41c3835a 0xf9c0e1836304aa) (w 0x6b412b87410b7e 0x29e2f880a70f6e 0x10143cd8343039d 0x73e11e886a8387))) (q (q (w 0xdc417b859b0ae1 0x10140228049069a 0xc760008399072e 0x18c1b880490809) (w 0x16a42cc85710632 0x18f21a4c001063a 0x15dc0e1435584ea 0x10120e1c0bd0ae2)) (q (w 0xb40d687090526 0xbb41a485a90386 0x6b42cc81ad005a 0x127423041c3805a) (w 0xde608382668527 0x152c017802903cd 0x7e43264029904e 0xdc2017c64b0ca6))))) (q (q (q (q (w 0x4240e38405008e 0xa021cec56d0a82 0x5f409943a98a36 0x1154149443d8bca) (w 0x80602c82008527 0xa2228fc0590ec5 0x164112428980b2 0xad602c82b4844b)) (q (w 0x6a00ac0590029 0x16400f401b80b2 0xa9e02c82a6803f 0x204a2a9c0590ff9) (w 0x164411456180b2 0x15b602c88328acf 0x1a4a2b8c0590fd1 0x164454457780b2))) (q (q (w 0x5ac0fd836880b3 0xb40d688290a96 0x704151837883f7 0x164401680290a96) (w 0xe0c21a83690692 0xa60d680a700fe 0xa42c8c3830385 0xa603f8435014e)) (q (w 0xf9a2cdc209035d 0xc740e140298052 0x1fa2d2c0a700fe 0x4320e1c0a70386) (w 0x1fc2d281c30cae 0x18ba086c383005a 0x66c315863903f2 0x43608683e68387)))) (q (q (q (w 0x6b4053834900fd 0xf5429885668693 0x176428784bd093a 0x70c33c86810cf6) (w 0x6b41a481628acf 0xac429a87ce82c7 0x159c13c86530c9a 0x20e40308069087a)) (q (w 0xc74202874d020a 0x29c06781630732 0xa4065807f035a 0xe6440f4163805a) (w 0x1fc0b18861080a 0x43401481ad014e 0x1b4a0b1c383005a 0x58c1f3431d83f2))) (q (q (w 0xd26053853e82c7 0xa43d98399086d 0x164c03f839d0b6e 0x72441380a7035a) (w 0xa61f4834902c6 0x18520b1c4130c91 0x29c2c84413802a 0x10f61f3807f086a)) (q (w 0x5ac0fd884702e1 0x10d40d680a7019e 0xf9c016802900fe 0xd0c2cd81ea82e3) (w 0x16a42cc856f0fe2 0x10141c18435114e 0xb421e817110c2 0x6b4053807f07ce))))))) (q (q (q (q (q (q (w 0xe0c40f41718052 0xb2413181e483f7 0x10142b587f10b36 0x1edc1cc853d0a92) (w 0x3541ce85b7086e 0x6b4053807f019e 0xa608681710052 0x10141cc817103f5)) (q (w 0x29c1f3802d10c2 0x1fc08681ad0052 0xa742c0402987d2 0x15d434e8714821b) (w 0x229420283990b42 0x1fc22d84b5009a 0x1d2425981ad014e 0xfa401483e705ea))) (q (q (w 0x79410f857c80ff 0x13411c85430592 0x33c06a845b096a 0x1fc1f4874907ce) (w 0x29e1a48029035a 0x150c25a82390dd1 0x35422d804d035a 0x1d241f3807f019e)) (q (w 0xa601480a707d2 0x5400f801b0b9d 0x29e00d841280ff 0xafc1004171803e) (w 0x8e6125846483f7 0x952021c0810085 0xc6420242f588b6 0x143c15f84c88633)))) (q (q (q (w 0xc6608483188687 0xd260ba81810c05 0xe760ba817d0ba1 0x17da209c0970161) (w 0x80221bc1930316 0x1c42159c2b90566 0x25c38542b9827a 0x62c0c885d0887b)) (q (w 0xacc3ac82008993 0x236046814a8a87 0x159e08781150d41 0x1d7a143c2870401) (w 0x504418457582da 0x168608785cc8b23 0x7a2d2c10f0c29 0x19022dbc41f084e))) (q (q (w 0x133429545eb827a 0x18261d68742899b 0x29a349c2fd08c9 0xcf2053c41f0b6e) (w 0x16de1ae8361073e 0x171a2d0c1150b41 0x12da34ec115021e 0xadc3ac426f84de)) (q (w 0x1afe1e086408d63 0x532371c3c909c9 0x26405b46e9827a 0x17ae2f5815c8e0f) (w 0x1c2608781150b81 0x1e92385c0d70c19 0x129c36d4711876a 0x9dc32a472f8946))))) (q (q (q (q (w 0x9fc13e863c8e63 0x1d0e25f847e8e83 0x119a04dc09b0401 0x13723a6c305036e) (w 0x125c37047538972 0x1d7e24b864a8ebb 0x7c00a801b0b69 0x1d0e19487428ec7)) (q (w 0x1ee23b2c0230a81 0x1e0a3b5c4bd097e 0x12fc11d47718486 0x1e0e13087348477) (w 0x1aa3c3c3bd02e1 0xadc0fd406b82da 0xade24e884083f7 0x119a044c0890721))) (q (q (w 0x1d41828133007e 0x1e2e03181e8860b 0x16823cac06d0d41 0x12a434945a1822e) (w 0x1d0e25287428d27 0x1d323d2c5310741 0x129411d474d8a0a 0x1ed624888c28477)) (q (w 0x222a02cc51300b1 0x147c14347bf835a 0x5e00b8590850f 0x16622c8c49703c9) (w 0x7343fa42df85be 0x10ce0c08432839b 0xd7a2ccc29b1181 0x1ea42a1435f80de)))) (q (q (q (w 0x4f40ae45438566 0x133615f84cc8f53 0x181a3e8c0d70be9 0x124437340d781ae) (w 0xd441c3830e8fb3 0x18ac244862e861f 0x18e425e87a086a3 0x1692244c19b033e)) (q (w 0xf743b745a5822a 0x1e8601f83f28edf 0xb8a3edc09902c1 0xc1c1bd801b003e) (w 0x68c00147df861a 0x372001c261000a 0x1fa60d6853d0aaa 0x1fce3f4802b04a9))) (q (q (w 0x1a023fac0d30a91 0x25c11747fd84fe 0x204e1da86d4845f 0x1d3a0eac49903a9) (w 0xcd4242474f8562 0xb9a19ac4cb03a2 0xec42bf44cb86f6 0x208e13a8670903f)) (q (w 0x20a60f982430065 0xca418c3b10885 0x164c38040338132 0x90e12182009067) (w 0x1edc0e488270fd1 0x20e60e482570b26 0x1632420c07706c1 0x25c41441f183e2)))))) (q (q (q (q (q (w 0x1fce3f982569053 0x142a0f0c10703c1 0xefc383484b877e 0x1b9c24786b4877f) (w 0x193424786428e0f 0xd4e1a983f690c3 0x11d2435c3db0ecd 0x212a43cc40504c6)) (q (w 0x2f43f4484b80ee 0x21f608f87028fd3 0xaac43fc5330f9d 0x1de60b687789117) (w 0x10223d6c4bf0f59 0x205c171489989d6 0xf241c78884902f 0x14720f9c1f306d6))) (q (q (w 0x1074225438f8382 0x4d609a83f08a3b 0x1032442c2f107d5 0x17c13848a189ce) (w 0x22a61938408914b 0x1fc1718571095d 0x1fe00d801f002a 0x1024455c4f50909)) (q (w 0x6c19d48b18a2a 0xf2c0b848b3873e 0x114e1e58452916f 0x212244cc4e71131) (w 0x10844354185830a 0x175403b864290d7 0x1d408785d29173 0x17c0fc48bb80ee)))) (q (q (q (w 0xb9c20448bd8cfa 0x67c24048bf85ca 0x189c28a832b0336 0xd6444688168903) (w 0x189e1958515050a 0xc8e19185790b3d 0x167e0d2820703c9 0xa419187c904d1)) (q (w 0x72422082648647 0x13ac37947c98646 0x1cfa40bc4ab0e7e 0x17c430a488d89d6) (w 0x740098019118f 0x118a468c63504fa 0x67c27e8199094e 0x234631a88d10c56))) (q (q (w 0x18e246bc4250895 0x12cc0e148d98a1e 0x173413282190e2a 0xa6c16482070c36) (w 0x171c287861d0a56 0x18bc0098019003a 0x4c00e85c10726 0x236424248db8032)) (q (w 0x67c0cd88db0672 0x1032242c0190c5e 0x16e41ec83fd0e4e 0x236600c801d0026) (w 0x145446c87490385 0x4c2da84850c5e 0x18e2242c01d0032 0x12163178485097a))))) (q (q (q (q (w 0x18bc244c4a50911 0x1c9c2054485890a 0x6400e80130b96 0x1206252848091b3) (w 0x32c07c82570c29 0x236e00c8013003a 0x4cc11e80610f69 0x41444081750ba6)) (q (w 0xa5c2e681c904d2 0x7d4283825f04e6 0x17040fe8199033a 0x4c00e8019090a) (w 0xa5e2f885b083eb 0x236c0fa861510ea 0x66424380290b72 0x170600c8013003a))) (q (q (w 0x133c2d881f5118d 0x7400c819f0332 0xa20fac5c10026 0x7d431185d38922) (w 0x1ca42d841f5890a 0x16e407a84cf0c2a 0x17040fa80cb0ba6 0x74242819f0332)) (q (w 0x171a07ac0190026 0x7242e685a10bb6 0x4c242819b033a 0xc5c239801d0032) (w 0x121407a85b5091e 0x64009801d11a2 0x123c267862081eb 0x7d60cf8199090e)))) (q (q (q (w 0x724239831311b1 0x234407a84850922 0x7400c80130b9a 0x18e2242c61104e6) (w 0x6740cd811f0bb6 0x7400c80130b96 0xea612983a8833b 0x109c433419d833a)) (q (w 0x234407a819c899f 0x34402d40f5890a 0x6761d8871480b7 0x102a242c0d107d1) (w 0x741ba8145074e 0x820a2c29b03fa 0xdec0ae813d0eee 0x64009801d028a))) (q (q (w 0x51614d80f502fe 0xdac236833b0815 0x4c2e58727028a 0x18aa0fec019003a) (w 0x5140fe85f10d26 0x6400e85cb0332 0x18d20a2c0130e4e 0x51446041fd84fe)) (q (w 0x11b40fa8350828b 0x67c0cc87c283eb 0xcec1d381608333 0x102c23680190332) (w 0x3d40bf88c10536 0x6400e8013052e 0x172c39381450b72 0x51600c8013003a)))))))) (q (q (q (q (q (q (q (w 0x1f5c3da81cd0b01 0x34c2a4813300c2 0x740108257019a 0x5fc30e80190026) (w 0x67e0fa889501ea 0x23540cf81471071 0x67e46883e503ea 0x67c0fac105109d)) (q (w 0x174c0fe419f828a 0x3d40a2819f0c46 0x67e1cf833a828b 0x740a282750b99) (w 0x51607a80190026 0x3d40a282790c21 0x7f629a8450828b 0x11321a8c42507e5))) (q (q (w 0x107422645c18712 0x4a609485da8c3b 0x1886211841d06f5 0x1e32311c0870295) (w 0x1bf2315c469041e 0x141c41e46358326 0xb3608682cc8dfb 0x1e36088811b0b95)) (q (w 0x1f0e038806d0b95 0xf361e183cd0f71 0xfda41cc3310f59 0x1dec376445f88be) (w 0x1e8602087a08ef7 0x2c231bc6370bdd 0x1dea058c0b90746 0x96438943a38496)))) (q (q (q (w 0x16b412cc0cb0342 0x9d434045ad8d86 0x4cc11280788ef7 0x6040b0813f0366) (w 0x10940d082550ca6 0x18e434b838d1166 0x171c06483a70b5a 0xfd420e87df0666)) (q (w 0x202c20684f30816 0x140c12c83f70082 0x1e0203cc6c307b2 0x4cc0b28443076a) (w 0xf641fb80411016 0x16b412c86b50a06 0x1e603c86d90d86 0x202c17587e30695))) (q (q (w 0x140c1ec83f70082 0x1b0c2d682590d6a 0x1c1a03cc07900c2 0x10440580790d2e) (w 0xf641d1863907ee 0x9642d686c30a06 0x10a4210801480f3 0x145419884088193)) (q (w 0x1e7c175845c844b 0x1d7437081a1037a 0x1e636183a300f2 0x1041ec88a107ed) (w 0x1b0c08c8079007e 0x1062838818807f 0x10203cc423111d 0x171425d404187ba))))) (q (q (q (q (w 0x10fc1cb83b684b3 0x1bc2e343338886 0xb7432c8629076f 0x64403b80b889e7) (w 0xb3c118823d0bde 0x13ce1e884f30376 0x110c21a83810af5 0x1b64167823d016a)) (q (w 0x13ce351833f09e6 0x20c405a83970e29 0xe5c200457b8886 0xe561c083b9072a) (w 0x11641a681bb0d29 0x16fc38a84b7062a 0x18421643b98b06 0x1b841a781b70366))) (q (q (w 0xee41be84b30706 0x194c3f885af072a 0x126c0d086a304aa 0x17bc11b82330462) (w 0x6441ea837d847a 0x8dc2f7857b0db2 0x1ad4167823d0466 0x1b3c351814709e6)) (q (w 0xe561d186c3007e 0x18b41fa85030379 0x10843f387b88773 0x4e40a644018852) (w 0x171c0c380f30802 0x7ac118803700da 0x68403b86b50936 0x2b4272440180c2)))) (q (q (q (w 0xee422f84250a76 0x8c420081bb0a06 0x171c24d83dd03d6 0x18e403b806d0d6a) (w 0x3cc161851b0342 0xeda056c03700c2 0x126c3ae86b505ba 0x6ee030823d03d6)) (q (w 0x68401b80ad0bde 0xede34e8132815b 0x104c2f7440181e6 0xb3c3bc82010462) (w 0x5340a88283041e 0xecc2f7420f8c72 0x85c04f87150166 0x17c4370409f8d46))) (q (q (w 0x6c40da8653042f 0x6d612a86528363 0x80409d814b0516 0x10d41d6809f0362) (w 0x10fc42384430f72 0x18e410784290842 0x1e8204fc03b0342 0x100404f86d9084a)) (q (w 0x183407980ad02ea 0x1b0c01f86cf072a 0x5b431b409f8746 0x10a421086d90f72) (w 0xdc01d87a1084a 0x3cc0b283b6815b 0xe1401841b1815a 0x16a42a480df0706)))))) (q (q (q (q (q (w 0x1fc402683930ab6 0x10a421082550f72 0x1b3c0f581470d46 0xee40d086c3007e) (w 0x171c24d80bb07ba 0x17bc03b806d0d6a 0x2b40d880610376 0x1b0c0d0863901e6)) (q (w 0xdf2018c09f0746 0x7ac1dc841d079a 0x171c24d83dd01ce 0xdc03b806d0d6a) (w 0x1b640d0863900c2 0x82c01d8092809b 0xf3404c80b70166 0x2b6211841d0f72))) (q (q (w 0x65c0dc80951041 0x4cc07380f90b8e 0x13405687a10d3a 0x59c0b585ef0db2) (w 0xe8c36180310c1a 0x27c0b2803f0d9e 0x68413c81b48063 0x1c4a018c0310d02)) (q (w 0xbe201fc0cb04ae 0xcac257404d86fe 0x2b621083f4813f 0x1f3206fc0f306a1) (w 0x1bc30a41b18a62 0xdac1ba842e836b 0x15c419380148377 0x29618380a48417)))) (q (q (q (w 0xb1a107c41d02e1 0x8f432985090f56 0x107c2f9874102ce 0xf041ea81710baa) (w 0x11440c0844d0796 0x4ca0b3c5370302 0x1d24321428381de 0xbe64418652858f)) (q (w 0x5c20b3c1670c91 0x48c45f4351878a 0x22da1bec697024e 0x29c22643858782) (w 0x302053c78f10d2 0x1e410740c189fa 0x1ed2107c44d0f1e 0x2274228439580d2))) (q (q (w 0xede13f86508747 0x1d5a1dcc7cb0c8d 0x17e23d847d00be 0x12f414a82af0a49) (w 0x194c017850f117a 0x1d7c248864d04ea 0xabe1db8029092e 0xb0c324871f03f9)) (q (w 0x11cc40087c883fb 0x1b8c254864b0b3e 0x124431d81c9067e 0x191c32987e10c9a) (w 0x1ffa1e6c3b7055e 0x18cc30784b90626 0x42a200c1c90a22 0x5c425c854d0626))))) (q (q (q (q (w 0x192c25481ef09ba 0x1934248863b0802 0xabc32383b70fc2 0x7bc122855283df) (w 0xabc32385110c22 0x184c349864a83df 0xa9c0f284b90342 0x12440f783cd0462)) (q (w 0x18443f0864d0392 0xabc32386530a22 0x17520f7c3b70c76 0x15b4124864d072a) (w 0x9261db86110462 0xf3c05c808b0aa5 0x18403485d5031e 0xabc32385110c22))) (q (q (w 0xbbc1788370831f 0x15f411f856f0e22 0x1ed40f381cd040a 0xedc24d82c30392) (w 0xd3c1d684e0840b 0x12f426e849d0eb6 0x9240c782050c9a 0x63e32183b70936)) (q (w 0x63c32483cb03f9 0x63e329863b03de 0x193425687530c65 0x13720fec79d08b2) (w 0x2092102c4bd093a 0x11d40b881050626 0x231425c84c304d2 0x126c102864d0392)))) (q (q (q (w 0x7f432542058c86 0x190c124818f040a 0xedc28d863b03de 0x9d415786470ca6) (w 0x7be09d814a831f 0x13ea0fec49b0c85 0x140c1ec8697018a 0x20e2062c4550a2a)) (q (w 0x124432642058a2a 0x4600880c4847f 0x3162a688530675 0xe1c1ab85030621) (w 0x10ba124c3f307ea 0x16940ad81410272 0x1c4057806d0c2a 0x18f2055c3890156))) (q (q (w 0xf6420440af82da 0xf4c42a85d4854f 0xcac11f4357875a 0xe2421581fd0a9a) (w 0x22f419c423f8ca6 0x218434683718cfa 0x18f429982ae870f 0xeb41e985d50e96)) (q (w 0x194c11f8647070e 0xe24324842b06ea 0x8fe0fe83d10c8a 0x8fc157c41d0709) (w 0xe1c1ab8648870f 0x8fc21085f303fa 0x7f61c481fd0f0e 0x145420483130da9))))))) (q (q (q (q (q (q (w 0x105432280290c8e 0xe1432185d5083a 0x7f41d683d107aa 0xe1e299879c847f) (w 0xba1cac119009d 0x2a41a382ef1086 0x20940ad8313066e 0x105c23681190c36)) (q (w 0x19140c380ab0c86 0xdd41eb83ad03fa 0x10ac32984bd06de 0x234a017c389047e) (w 0xe52017c02f0656 0xe7c15340a98a2a 0x5c2017c02f0a2a 0xbe1c4802f0152))) (q (q (w 0x17cc1c3816b0c79 0x2bc2ea40a98842 0x2a40b883c50fd6 0x191422186530a1e) (w 0xeb401786470052 0x8fc32481fd0712 0x4641fd8652805f 0xe24308820b082a)) (q (w 0x2540ad40a991a6 0x464205819f00ba 0x105c0548165005e 0x110c1c483c502e2) (w 0xe7c46940ab875a 0xe2421c80ab07ae 0x40c44f40ab8152 0x2a44698119033e)))) (q (q (q (w 0x29c1078385082e 0x2ac3248445088e 0x11ac37840a7805e 0x17cc43583508153) (w 0x110c0b6816b0baa 0xa43228389075a 0x2ae0fe80a70c8e 0xb640ae81f50c75)) (q (w 0x14cc44e8171082e 0x2ac0b2863d0562 0xeb415786490886 0x1914017864d0712) (w 0x7f405386470052 0x59c328402f8ca6 0xf4c16340a7805e 0x18f41d6874b0baa))) (q (q (w 0x29e01780a7076e 0x191427f84d10a41 0x19442848523014e 0x142406040a7805e) (w 0x2ac053864a8157 0xe52053c02f0ca2 0x29c32940ab8a1a 0x2be2848652814f)) (q (w 0x29c01787610ca1 0x29e08c8880805f 0xfaa060c075106d 0x40e0d782f10056) (w 0x8120b3c2ed07cd 0x135c05c419f893a 0x1144017844c835f 0x81619b887083fb))))) (q (q (q (q (w 0x194a107c0f70f5d 0x3cc391423f8e76 0x17cc3868718854f 0x49e0938204855f) (w 0x1faa102c4210dd1 0x63422542c78a22 0x46c08885b8831b 0x13a427387ee85b3)) (q (w 0xbc61d2833885db 0x1ad219bc3e309f5 0x141441f43518936 0xe1611982a486df) (w 0x1b0432887770c15 0x19140148646872b 0x65e0cb8390874b 0x20221d6c1810a39))) (q (q (w 0x1c521e6c2e505c6 0xb3c165821b0702 0x11c20243d7908e 0xf8e281884c808f) (w 0xa521f5c8870a55 0xeac28b80570452 0x1d3a02bc47b08fe 0x47c3c642298a66)) (q (w 0x60e0c187da8803 0x1eb2028c0511175 0x12a43714409893a 0xdf628a837c8827) (w 0x42a20ac1770a85 0xdec03f442b8922 0x66e0cd862680ff 0x4d21bdc48d0b3d)))) (q (q (q (w 0x36444241358a06 0x8e61758238885b 0x1a4a217c03d05c1 0x14e40c24197832e) (w 0x12fc1948056830b 0xbf4149405787a2 0x54172867c888b 0x111e3dc801f0036)) (q (w 0x1154014848700ae 0x17c26f40578912 0x194c3bb860c80bf 0x109c02f84bd08bf) (w 0x11142738505032e 0xa4243805705fa 0x233a02bc45507a2 0x109c22f8445897a))) (q (q (w 0x8ec22382fd032e 0x121c02b82730a2e 0x122422a83d10052 0x65e298879c80af) (w 0x1a740c08881002d 0x171c3bb865301ca 0x65c3068659065e 0x62c225401780ae)) (q (w 0x15c00b841f07a2 0x62c0e78606802f 0x12441d088490bd2 0x144c15a852680af) (w 0x15c29887d88477 0x19ea02bc0170052 0x5c2e98057030a 0x5c3128028802f)))))) (q (q (q (q (q (w 0x121c222875c80af 0x15c00b83d10052 0x15e0cb8798802f 0xa20c2c3c10755) (w 0xa202bc01700ae 0x5e02b801706a2 0xb9417387c50b99 0x19cc00b867480af)) (q (w 0x16140f242b58cfe 0x111e20f889086a3 0x17a075c0eb1135 0x145423d81b7061e) (w 0x127414982b708aa 0x1704228405f8a0a 0x87c1108474861f 0xd34026834a88bf))) (q (q (w 0x186c23c85da809b 0x45c46684f90816 0x11d60ba87a888d7 0x1eca141c0750505) (w 0x133c10544798922 0x4f420f841a88f7 0xdfe1bf82de88fb 0x11a19ec4a50679)) (q (w 0x14cc3e64047808a 0x12b619588c88913 0x12be1ed841d0df1 0x12fe08983e107f5) (w 0xbbc0348499069d 0x13fc44142ef876a 0xd3e32286430ca2 0x211c1658385059d)))) (q (q (q (w 0x18ec08b82af02d6 0xe143bc88b8870b 0x13461e88872870b 0x18ec13a83850c79) (w 0xe1632184d10c92 0xbc1b0833d06b5 0x16941818075115a 0x192a26bc23f022a)) (q (w 0xd6c25483130c1e 0x2431944df86c2 0x137c180864b0013 0x15b424444df8392) (w 0x184426f864d094a 0xabc1ab82b10a66 0x8a426b84d10c92 0xbc12443578c8a))) (q (q (w 0xbb41a985b28493 0x1ed40f4864d037e 0x6ac12c42ed80c2 0x79c19086331002) (w 0x129424443538392 0x8d431e83530c9a 0x191c31f8231047a 0x9241c282ed047e)) (q (w 0x39c16e864b0ebe 0x22e430a80bb07ba 0x190c030807500de 0x11ca05dc645069e) (w 0x14c40fe4235838a 0x9260c0864883fb 0x1f52176c53110b5 0xc241f94315862a))))) (q (q (q (q (w 0x90e12382428613 0x103a1a9c17b0f21 0x1dc45a440f8232 0x1852239c40b065a) (w 0x304196820b05fe 0x1034205804f07c2 0x143425581190c22 0x8fc3a4864485ff)) (q (w 0xbfc32184a70c96 0x12261f3864485ff 0x1034275877d0a41 0xbfe08c82ff0a1a) (w 0x13fc27e875b0c89 0x137e39f865289af 0xcfc28d834f0ca5 0x13f426f434f87ca))) (q (q (w 0x1eca272c4ab0c96 0x1da41ae84e98626 0x20343268735091a 0x1222279c4ab0ca6) (w 0x22343b34489869e 0xe7c1e481710ca6 0x5c61ae8361005e 0xd3c32284f309c9)) (q (w 0x129c39f434f80c2 0x1d24325835d89fa 0xe7e1a786430ca6 0xe7c32284ff09bd) (w 0x190c17f83b8873f 0x192c3268735069e 0xd3e1cf84a70946 0xbe632184fd05f1)))) (q (q (q (w 0x2420b8c4ab02e1 0xf240a7814d0426 0x2034329402f805e 0xd6418988110c9a) (w 0x1d430a8139005e 0x5c4037813100ee 0x190c255873502ea 0x1222017c2f90c96)) (q (w 0x17cc321802f05d6 0x129c3e5864a805f 0xd2c26b873f0123 0x203432686850926) (w 0x1cd41a782ff0c8e 0xbe329802f067e 0x192c27981cf1171 0x1bec290864509fa))) (q (w 0xedc31e833f0956 0x2bc017877d0a36 0x135c0488520805f 0x193434284930696) (w 0xbc3218653101a 0xd3c39a877d015e 0x17c2ff0c8e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,26296165957182364101787652),(2,1491011),(4,9445881488104787583031),(5,720658413684662405),(6,1805979735667294212),(8,8523427204580276191379),(10,119860593524869),(11,123703179010133),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(18,57177826041861),(20,6980034645),(23,16711581748),(24,17047003220),(25,515045625780947561594479673489),(30,108313439240333),(31,17046872148),(32,117111143178387),(33,59243416400319521383055493),(35,5838544903),(38,802216581217963555740656402436),(39,135254628819094),(40,110511053152272),(43,7932829615108083712054),(44,1148548759145513122),(45,14647097636781151133702),(47,71939609694275016104263861),(53,653661659850430338636724617220),(57,7859249834636969386117),(60,1153045213960839328),(62,9076622340864584368191),(63,68010121102126211715899494),(68,8117504253867792244881),(70,56825896815999337094086789),(77,837764099563708551),(79,1040455223410761924),(80,126455515504783),(81,57179235549189),(82,1031448024021835924),(83,118210990080145),(84,1153061708313059526),(85,16711901399),(86,9002997513400737833108),(88,7637744768020833730696),(90,53332622712861),(93,9408650200846982250548),(96,950370033166598281),(98,77078097834465200235462856),(99,118211795673238),(100,995412629462950021),(107,8486204891529061244949),(111,123709353918621),(117,1098999269652930707),(118,959366236768223379),(122,1573027),(128,14430150839),(129,88255274563528775654801445),(133,495453140528185399),(134,1819489987813892140),(146,14429905043),(147,127008023134343),(148,1148536114761842854),(149,140203236532407),(154,1044961022397030596),(162,1335399),(177,123151745204276),(179,5704884297),(185,9408947476912409936022),(193,1013423728363749521),(194,1071980420265459854),(198,1013430876397346961),(199,1153027619559219252),(202,1013428127954018461),(203,17114652897),(204,125908377215139),(205,70126220901799928511668391),(206,29319439849515605972860972),(207,127008962699471),(214,67),(215,77682080885699778205286536),(216,9408884439714115485872),(218,7416401845837710262324),(220,98967590576260),(221,123160135065756),(222,125356406513796),(225,10939580516),(229,57181517455367),(230,468430989786751023),(231,4362313745),(233,1148553160882970775),(234,6778593285),(235,126455515504774),(236,1035941177416278159),(237,200117827706924),(240,14647106643980540108804),(247,6936818032816577216652),(248,21408104492),(249,76775349870719781553152165),(250,10134282295),(251,105565801316508),(252,140203236565158),(253,140200551743650),(254,1148541612118507572),(255,8302030241949530955840),(256,102266259734690),(258,8080633258976881049740),(261,8043748802220925706402),(263,1098995421160743045),(267,17047519285),(274,127008023134415),(276,17114456257),(278,7600779218981177393286),(279,9408695258289840373905),(282,57181517430831),(284,127558717317173),(285,1153061704621719714),(287,118211795648564),(289,102266460979345),(292,98966851813428),(293,1351733),(300,33550569483644323670048772),(301,3557138452),(311,54980682039340),(317,215508574527534),(321,905311496569012357),(322,127008023060627),(323,9408654724793481052317),(324,869298643609600157),(327,136352328237109),(329,134155922612420),(330,100067236438150),(331,1026900988382969909),(332,1013430876330582176),(338,34638240530476),(339,1013427024684040328),(340,12953575478),(343,6641503481251972415516),(345,105015642783906),(346,9150598488138068787264),(347,134155922612388),(348,120407060562062),(349,9445877007603427836078),(352,76773873915004057493356686),(355,17114521793),(358,14905261975772888137760),(363,2435262978644682784772),(364,954863736451006548),(365,1148524020469465248),(366,125908377215123),(367,3689700137299119480836),(368,544751652366511396798814388364),(369,887298196832829572),(370,896305396087570564),(371,950348591616016516),(372,124804368744580),(374,140202833838281),(375,454916894383218705),(376,77078097762397159763198086),(378,6778560565),(379,11953940561512800755716),(386,604184865318429932429323190405),(388,990909029768396933),(391,140752589529248),(392,1026932878649892996),(394,3837359664329499680776),(396,47833655205895),(398,9408870925062982385760),(399,468429890946179080),(400,544992186539368455),(401,17282053243866465858451222779660697638),(402,12027736546106405347334),(407,127008694149255),(409,12396648908482947579920),(410,9076838540037728886919),(411,9076897086833690034323),(412,963883583378350214),(413,1035941177416278150),(414,8597146621932096512134),(416,117110270566547),(417,17114652847),(420,10805313564),(424,468404600970723364),(425,1153045213625295005),(426,100617394061364),(427,5172512159164280917805527057489972),(430,17114800357),(431,1044949476249747591),(434,17114652862),(435,53330676531217),(436,224305607180354),(438,923326993851793540),(439,1044961022799421613),(440,9408879935014238273736),(441,932334193106534532),(443,105557411676212),(444,47832917008403),(445,56631627194406),(446,127008022741124),(447,3689713649197513220100),(450,9408650171709118660660),(451,17114652865),(454,1098995421161300116),(455,2435217939901039394820),(458,1117009267901300856),(461,1148544913942175945),(462,10804756496),(464,17181712529),(465,9445881507353221120160),(466,963886880570277940),(468,105565331071029),(470,123709756711120),(473,53331481591825),(479,7637857366808617689224),(486,69822882403525879189782660),(491,364834455200210976),(497,9076838541687399268530),(501,9408947467560789270598),(505,120960574849172),(508,1022438075987951764),(509,140202162667670),(512,100615448461398),(515,35738289102885),(516,1108012517295775942),(517,14430027926),(519,135254360342726),(520,118211393167510),(521,1153047412447191216),(522,6752283039184582787217),(524,9408884439714182586569),(533,544996034964144183),(534,46734143561733),(535,4462617919213926877172548737597584),(537,140752589545673),(539,123705863176220),(542,7010550964266418225297),(544,57181517373487),(546,1148545463832289488),(547,140752589643933),(553,1153045214430601409),(555,15436906723),(559,468430990793498671),(562,127558718357668),(565,17114521783),(567,495453140528324681),(569,7933005264291187835025),(570,120409275211926),(571,1031441426750709813),(572,66527366266935),(573,557138912068595405627115962525),(574,123709756686493),(575,1071984270166769830),(576,127007083225174),(577,1026937826452086931),(578,5704687635),(581,463926292795432998),(586,7563957791726800871560),(598,8560329699926614810769),(599,123709756711093),(600,7748456756011550802067),(607,17114521747),(612,123705862881296),(613,65894242622850078675615876),(614,140204243017903),(615,1013422629590401181),(616,17114603721),(628,109408387129399),(630,17181958327),(640,136903627808918),(645,8560329696078257004680),(655,851279847053607069),(663,135254360342663),(670,1751936540138848260),(671,4295409716),(672,1769950938648330244),(674,1121523865933856964),(675,26105724972),(676,1823994134176776196),(677,1842008532686258180),(678,140202431144134),(680,1044947826982289544),(683,3252501),(685,3318037),(686,3350805),(687,3173137230899041058820),(688,106115355779234),(691,136349576364152),(692,3318049),(697,3350821),(698,53331213426705),(699,9408654726442077364369),(700,26374160428),(702,26575487020),(703,216059269972034),(704,27112357932),(705,27447902252),(707,3187007),(712,544991083470569508),(713,57177154953221),(715,3219781),(716,12818636855),(717,1315106070263537668),(720,10134519862),(721,3285319),(723,220457316483138),(724,222656339738690),(725,217708537413698),(727,3318097),(728,1026900988382969956),(729,1148544912062988454),(730,900800198816596040),(731,70126184003803232857030790),(732,954843394345042004),(734,3689691127900639952900),(741,963850593599782998),(742,819735405523927094),(743,1035908187637710950),(745,66527366406229),(749,1148518522240155798),(750,1031441425810882708),(757,614080526692386123726627979384),(760,827445),(764,1098995421161226293),(765,1008926177124515936),(772,941361730507317316),(775,544992186539229222),(777,544996034964398118),(779,1148544913002537110),(780,125357748330601),(781,17114710199),(782,1153045214363558048),(783,1031441426616492168),(784,1013431426489106595),(785,56825896815999337094086801),(786,126459139006569),(789,4949474988141426546028659145416852),(790,8117526758669507674244),(792,35738289102901),(793,60480052568119),(794,140202833838273),(800,1117012568181407864),(807,136352328220727),(811,243207025671061508),(812,125909182521477),(819,123158255108150),(823,887309742778802308),(830,140203236565190),(834,8486403092793753395252),(836,17046175798),(840,3800326540951447289860),(841,125907840344228),(843,1040449722295435396),(844,60480119693367),(845,9408695262138332397718),(846,17046888580),(848,1116972980930379896),(850,118209647976595),(856,1148520720055378070),(863,9150598490336890814584),(869,5704425477),(878,436892049238138912),(881,1153049061714632880),(885,5704687621),(887,56631157776457),(888,140202162667718),(889,17114521810),(890,116558367064148),(891,9002970490153102114949),(892,120960574963893),(893,1153058410315186389),(894,8117553797861740028052),(895,123705125666952),(896,2089251616908381632627961441075204),(897,1040449725517078678),(898,9003024534998502449353),(900,105563250786368),(901,1144000072963760149),(903,990909029768831124),(904,468427692459982865),(906,351322556806316076),(907,7933005284632488460420),(909,1044947826982305928),(910,117112082825397),(912,88521222914112),(914,1040449725718405270),(915,10134519894),(916,6778429460),(917,959379434061930644),(918,905311496099233937),(919,136904834859108),(920,136902083084342),(921,136903425425460),(923,136903425425462),(924,86321596080263),(925,17114521813),(926,936835043887792261),(927,140204444647656),(929,127007486189734),(930,468412296947892229),(931,8560320698775009263749),(932,6778691657),(934,8560320698774204096645),(936,468429890140897318),(938,8412616123095850721344),(940,855786744276295830),(945,981897982156275784),(946,1769987775509184518),(948,1613909),(949,131407143452876),(950,7674624745369370738828),(951,7859114702455671259283),(952,936844940499099784),(953,140204243271867),(954,53330676531229),(955,5704687645),(956,6510092305),(957,17047150656),(959,16510542037),(961,16711606324),(962,1013420430366113928),(964,127008291610825),(965,468414496642482183),(967,140752589545632),(969,9076870067985174544455),(970,9150242665829321703544),(971,8117414171977224265876),(972,126457259958377),(973,56630687899670),(974,17181958375),(975,118211795779765),(977,1040457422433992870),(978,17114603665),(979,4058752127208035786790),(981,140754603130943),(984,855771900198133895),(985,57181517430839),(986,544992183452041224),(987,5838921735),(988,139652608147660),(989,53199119357155448965939336),(990,14430052487),(991,2656412220204165152772),(992,1117010915222388856),(993,963850594338021462),(995,90716688924680),(997,463926292795433015),(999,140754603008190),(1000,6715317451105015078933),(1001,1148544913740849353),(1003,434221),(1005,932349587208978577),(1006,140204243214526),(1007,1031444175731146949),(1010,73752740119739232385466516),(1011,932341890627543180),(1012,3099179117818564100100),(1013,17114775745),(1014,450402848791347244),(1016,27112513585),(1017,378331507636453382),(1018,122406174444905658178486278),(1019,1148536116775297159),(1020,1108003720128938134),(1021,1117010918376505464),(1022,17047691328),(1024,56631627472951),(1025,1040449725382860936),(1026,1117012568382709880),(1027,73752887671172173986431108),(1030,17114800359),(1031,436900846203641888),(1033,468427692459999249),(1034,968391031363379333),(1035,140204444410057),(1037,468430989786742820),(1038,7674750867053080666247),(1039,14499577735635018522690),(1041,109963444289600),(1043,47832447107091),(1044,7674764365205163180177),(1045,7674638256168252850309),(1046,9408947490108965724358),(1047,9408947467560789270566),(1048,53331481927712),(1049,2109625634377540860520278289195014),(1050,16510542034),(1053,62870636653085369849487496),(1056,1044949476249731217),(1058,1153049063056810160),(1059,4362444832),(1060,140752589496480),(1061,1044962121036144785),(1063,6912663574),(1064,14315123789751604518916),(1067,720662262109577349),(1068,53331213131793),(1069,140752589652169),(1070,123155436830816),(1071,981897982155816976),(1072,8486403092796035375156),(1073,123709823770784),(1074,1013430876330598560),(1077,14698586269),(1078,87970997764105),(1079,8781695141207319584934),(1081,17114603728),(1083,14429528199),(1084,33249297426088228964261943),(1085,8560329705424642711685),(1086,1040449725517078711),(1087,140203236270270),(1088,110510986133649),(1089,140204444647625),(1092,14430101639),(1093,140203236270263),(1097,125908377174069),(1098,1220661),(1099,8560257636834548449415),(1100,16443433158),(1105,118208238616711),(1106,74356280566225577106915463),(1107,14610258207774461231170),(1108,1108003719927685321),(1109,9076870067984168173734),(1110,120960574890117),(1111,8117526773515532419205),(1112,1071983719337214118),(1113,8486484173537817460935),(1118,140203236565127),(1120,6912720951),(1121,468430989786742792),(1125,1044961022799683748),(1126,14430126263),(1129,1761478),(1130,56630687752199),(1131,1013427028106674333)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xada048c435101d 0x21c3b640af8a06 0x53612481fc8263 0x194c25e85170a55) (w 0x5c6299818e829f 0x53e32982bd029d 0xf941d2846b0ca5 0x193401786510922)) (q (w 0xa0c0da418f829e 0xd042f98175055e 0xf5a0dac6450be6 0x5ac1c28443075e) (w 0x7f60c782610c7e 0xaf428983eb0c99 0x6d4323868510c2 0x194c0fe802f0ca2))) (q (q (w 0x63c322823f022e 0x5320a7c649029e 0xd540a786530872 0x19140b88652829b) (w 0x5c614e8546829f 0x53c0a6802f0501 0x1a1425c842a829f 0xac41b885290c9a)) (q (w 0x19440a6863b0452 0x63e2998647005e 0x63a0dac22906e1 0x192c11f8653067e) (w 0x194405d8356831f 0x190c0a6802f0c76 0x2ee329818f07ca 0xac41c380090c99)))) (q (q (q (w 0x2ec299814d0c76 0xbc1408653029e 0x5ac36e4009829a 0x2ee212818c805f) (w 0xd420a6c3a703b1 0x9e4004414f8382 0x63e20e8634831b 0x76622a849d06dd)) (q (w 0x94c161851b0c9d 0x84e139800883fb 0xaea11fc4230611 0x16f2124c2d1055a) (w 0x95422d82738706 0x95c06c83e70fae 0xa06288804e84f3 0x3e4156c4230e1d))) (q (q (w 0x91612286e2855f 0xaee36780170d85 0x1af2168c4a91089 0x1e5a17cc6c9002e) (w 0x5e412085610512 0xd601a837282f3 0x52120c05d02c1 0x147c0a842898616)) (q (w 0x9540d0846282a3 0x127c22a84fd05ff 0x22185c5f10dc2 0xc2e185827d84fa) (w 0x4cc42b806d05cd 0x540648308869f 0xc26406830a8193 0x22aa185c5f10cf1))))) (q (q (q (q (w 0xf6c056435180a6 0xd5626a80b8815b 0x57e04b82bf02bd 0x57c143851f0c45) (w 0xa1a074c0e90272 0x52e0af814b010e 0x24a15fc0150995 0x24e05b80b3041a)) (q (w 0x10c2059c01b057d 0xdac22484510316 0x1094075420d86ea 0xafe18185b681d7) (w 0x221abc2431055 0x3cc395428d851a 0xe1619388d286b3 0x4d21cfc4a510dd))) (q (q (w 0x65400441358602 0xe9607f8008832b 0x2a078c0f10011 0xdd4062400b82fa) (w 0x93e1278008818b 0x8fa07fc0ff02a1 0xa44004415181ee 0x3e607c8008847f)) (q (w 0x2212fc25f0011 0x39400440fb81f6 0x97612e800881cb 0x22148c5070011) (w 0x93400443758a0a 0xa2e1458008849b 0x220d9c1b30011 0x94c0dc41b7836e)))) (q (q (q (w 0x6f612981bc8373 0x220fbc25303ed 0x147c00443af8df2 0xee638e8008876f) (w 0x221ebc79f0011 0x18b4004442b8d4a 0x112624180088863 0x22076c0ed0011)) (q (w 0x15dc0044463902a 0xa1e143800888d7 0xb82241c74d0011 0x10400442e184a6) (w 0x122637e80088083 0x10ba1cac2530729 0xdbc004425384a6 0x10be257800886df))) (q (q (w 0x2202fc05f0011 0x76400442af855e 0x3a6074800883b3 0x220a5c14b0011) (w 0xf2c1a9400981fe 0x10e077804281ff 0xaae15585350745 0x936126828b04bd)) (q (w 0x102c26381d31161 0xeda0e9c32b0a2a 0x15220a5c14b02be 0x1b9a0afc38f0f16) (w 0xbb63c4828b85da 0x2fc1a9c7bd0b9d 0xc9c45784e707ea 0x10441dd82251152)))))) (q (q (q (q (q (w 0xbb403f40bf87b2 0x27c145407f817e 0x1fe203fc07f05f6 0xb9204fc32d103a) (w 0x2fe45680e7028a 0x22b4073814506d9 0xf6438284e7013e 0x1fc15683c705f6)) (q (w 0x1fe40968784813f 0xf6429780bf05c6 0x1fc0a280e7115a 0xfc43de82e2817f) (w 0x39c0a280bf09ce 0x2fe03f83d9115a 0xc0c03f814505c5 0xfd4273852f07e6))) (q (q (w 0x106a03fc3d9017e 0x1fc00f804f0186 0x2fc1fa84e71152 0x104203fc3d9013e) (w 0x108c20e801f0246 0x21dc01a409f80fe 0xd4a01ac3ef06b6 0x18bc01a83f70606)) (q (w 0x8941e8809f00fe 0x2fe1ec83271132 0xf6401a86f706e5 0x22240a283271132) (w 0xf4404f807f017e 0xb9437887b8806b 0xd400d8621002a 0x1fc20e8423013e)))) (q (q (q (w 0x5a41d9403587b2 0xbf4254846080ff 0x1bc08e8132813f 0x30e39f86ce817f) (w 0x201a091c5f10d8d 0x8e41f3412d87ba 0x13f425380c2844b 0x1b3413e86cd0246)) (q (w 0xa2e127876e8187 0x2f42af804b0f65 0x9a434582570b26 0xe1c36484910392) (w 0x197a025c0c3031a 0x12e33a804b04ea 0xb740cc80c10c3d 0x4d625481348333))) (q (q (w 0x6641c483bd0165 0x4d609a82dd07b6 0xc0409a84770771 0x66628783e2826b) (w 0x2ce1ee83db0165 0x14aa02ec05d1149 0x6cc12f42dd89de 0x11ac04087e68367)) (q (w 0xbc1cb80b485db 0x464239402f8886 0x994024826685f7 0xbd617a83e68093) (w 0x2a610584c30151 0x1602105c49b0f15 0xa74130800502be 0xc0618b87b282bf))))) (q (q (q (q (w 0x198432e80170cbd 0xcb61448464864f 0x1b3a1a9c17d0fb5 0x1e8c3cc435b8096) (w 0x514317436d8c32 0xe2624083cc86e7 0x5f41d1c7790bd9 0x47433f88770266)) (q (w 0x228a08ec0c3031a 0x47436b43b98302 0xa1a08ec0c30772 0xee63b8846b1076) (w 0x16c42dc84970051 0xf1e21384528777 0xf3633181350cb5 0xe221edc5f10da1))) (q (q (w 0x1b4a1c4c3fd050a 0x1b440d08317056e 0x1ecc36942b78352 0xa6c33b86d910fe) (w 0x7740f1826502be 0x41c29e8595009a 0x1b4428182b7080a 0x98400281a70352)) (q (w 0x1f5c3db849b0d72 0x6a624d802904aa 0x1240eec02b0fd1 0xc342ee41e384ce) (w 0x19bc06f82d8856f 0x86088811b0042 0x178c2f680170bc1 0x100400b80208223)))) (q (q (q (w 0x46e04a81588043 0x234a0acc1930c39 0x17c40c642d985ca 0xf8e2d882e301ea) (w 0x11640a2c1450385 0x1f628c807c8387 0x70e17181c307c5 0x12c2171c18710ad)) (q (w 0x3f406441218242 0x31628880c48193 0xd5a021c0710085 0x7407440fd8026) (w 0xd3e0c3834e81d3 0xbb20a5c1770295 0x69c00142ed8026 0xd5e0d6855e8007))) (q (q (w 0x19e433881350ce5 0xfbe24585ca87c7 0xb62200c50f1059 0xb9c2fc441b81ea) (w 0x140c230849d06e6 0x114e14b82e90386 0xfda239c2270529 0xa440c680f505ce)) (q (w 0xfde0e1845301f2 0xeec2e5818d0835 0x11821ddc3f708b2 0xb642e58029090e) (w 0x3d41dd85b106ea 0x16e417481c3031a 0x8942dc40f587ee 0x16c424380f507ee))))))) (q (q (q (q (q (q (w 0x172c0a282d88777 0xfdc2dc83bb0052 0x5142f880f4828b 0x516022835681eb) (w 0x70c13e8545052d 0x70e07a86a105d2 0xb94173850d081d 0x3d4350830906e6)) (q (w 0x16c425585b507de 0x173c0e481c3094e 0xb6607a86a10612 0x1a8416c87830b99) (w 0x129c14b42d981ea 0x3d435082d90386 0x110c1cb86dc81eb 0x8fc04641c3887e))) (q (q (w 0x3ec0a981fb02aa 0xc2413f867a811b 0x54e00782be81f7 0x7c00d801501e9) (w 0x7e1838464802b 0x6e20aac09503ad 0x11a41c882110076 0x1cac43585fa8423)) (q (w 0x43c07a429781e6 0xf84090410f822a 0x21f427a87d28243 0xb6627a809e857f) (w 0xb96205814d02c1 0x15420f9c1f30371 0xf5a173c2fd0952 0x26c07a42e9861a)))) (q (q (q (w 0x5740b081390276 0xf6c1ae86d88137 0x1f5c380413b84fa 0xb2217ec1c904ae) (w 0x84c330829d0466 0x3e41f486b8860f 0xa7431843578196 0x12443ee86d286e7)) (q (w 0x115423886d28723 0xe4401486b91196 0x92c36c813b0dae 0x19dc164829b0da2) (w 0xe5e24b87508723 0x1aac3d3849d0da5 0x121c01486b9026a 0x8841cb86d10722))) (q (q (w 0x144c11982c9043e 0x19dc18383730cc2 0xc1e36c813b0dae 0xc1c1b9c3870db1) (w 0x1b5c30986d08723 0x1e9a1cbc6d30276 0x1b5c09a86ab091e 0xe5e1cb86d30276)) (q (w 0x1b4c1cb85d30d71 0x88410f813b0dae 0x88618386d9070e 0x1b4c0e282650ccd) (w 0x71611083070722 0x100a110c57904f5 0x1aaa13dc4050732 0x17c436881350352))))) (q (q (q (q (w 0xa435c82750cc2 0xdcc369818d0922 0x17ea0d4c13b0dae 0x180c08b886b02e6) (w 0xc1e28981cf0692 0x25427b81d70bb5 0x5844658371012e 0x4d408b817d0fb6)) (q (w 0x19dc1fe83070bca 0x7e00f86d90352 0xfaa183c2bd0db1 0x7c24e86d3062e) (w 0x1aac24d86d90a26 0x92c09d86d7026a 0x6a414786b9060e 0x7e2f886d10276))) (q (q (w 0x121c24b82250da1 0x4ec36b801f0052 0xa54113852a803f 0x12f40fc8213117a) (w 0x124436886d30a1e 0x4ec36b86d9092e 0x38400685588497 0x209c2c987b7001b)) (q (w 0x84c0df8661060f 0xa436c868f03f2 0xc1a1b9c01f0496 0xdcc36981630392) (w 0x7c12580290d1e 0x209c2c98258860f 0x58c0e486331002 0x1b5c0e2868f0642)))) (q (q (q (w 0x1b4400f824b0276 0xc7c0864259860e 0x14f4084804704d6 0x209c07085550ab6) (w 0xa6c16e8792808f 0x340838379080a 0x143c02381bf038e 0x6ac016845c801b)) (q (w 0x11c0068162808f 0x1b4412c86d3097a 0x7c1258029060e 0x6a433b86d90d1e) (w 0x7e14d8266801b 0x58c36c804786ca 0x17940e7860281c3 0x1aac3a18881052e))) (q (q (w 0x1aaa0eac1d50d72 0x8f403385e51102 0x7540df859103ce 0x21b40f441ab8356) (w 0x17940e7823d0692 0x9920eac6ab1102 0x1fc40f281a502be 0x1a3c2a4810503aa)) (q (w 0x98c3f882c882bf 0x4240d5854902be 0x1b4c0708105020e 0x6a433b83570d1e) (w 0x4ec36b824b0052 0x1d942e140e182c6 0x209c0ea84bb10ba 0x7243e586331002)))))) (q (q (q (q (q (w 0x71434780e10642 0x92c0d4867706ae 0x3860b1813b0dae 0x15ac3f8859b03c9) (w 0x1edc347853d0a92 0x4ee0d48677104e 0xc4c18b867d0da5 0x6fc3e3846682bf)) (q (w 0x6960fc8455093a 0x1b4c0e487450275 0xa441a582eb034a 0x4d4355815f02c6) (w 0x1b4412580290d72 0xc720afc6d901c2 0x19c09d81bf0392 0x1b4409a86ab02be))) (q (q (w 0xa435c816301c2 0x3412b86d90496 0x19dc1c386d2801b 0x8f43da40678db2) (w 0xf0410640e180d2 0x19643de80f48277 0x6a63c7801482bf 0x5660c9807902b2)) (q (w 0x64c03c818f0029 0x6ae20e844e831f 0x3d20e2c3c10029 0x4e00e80130032) (w 0x66187861d0351 0x1b1200ec09702a9 0xa432f4155801a 0x144429341a98cba)))) (q (q (q (w 0x79e24a801483ab 0xa7a0e1c6870385 0xc3c00a41f183e2 0x14c4062813b0316) (w 0x8362988526818b 0x148a125c3df08f9 0x3fc12580150986 0x5212cc5110a62)) (q (w 0x98e1c281190502 0x52135c2250db5 0xa060be84750fb6 0x19cc2ff816b0385) (w 0x107c05480148387 0x14c442d8013084e 0xf9c17584648153 0xa7e1e58014852f))) (q (q (w 0x3740f181710aa9 0x1eac460402b8056 0x13a420541e38a22 0x1a6c11581d6860f) (w 0x17627c805d0a56 0xc1a02dc05b04ad 0x8fc0d941d783ea 0x12440eb41b386ea)) (q (w 0x233402e840a83eb 0x7a202ec11f0a22 0x4f40a5422b8f7e 0x1bd43d880f4847f) (w 0x4a426280a0860f 0x233428884f90a56 0x1aac1cd86d08143 0x126c24b86d30253))))) (q (q (q (q (w 0x82c29e431d8922 0x9cc15285bb043e 0x95417a81a303b6 0x36406881ad07ce) (w 0xe6c331420b84ae 0xb9210fc65b0cca 0xcfc2ba85d702fa 0xb64379431f8232)) (q (w 0xc7c32d826384c6 0x12d415242d986ea 0x199416c86630882 0x84c14d83650536) (w 0x84c10f42a58416 0xa94248849b092e 0xd94332421f8416 0xa9610981a90922))) (q (q (w 0x58c105821f0536 0x11040f841638416 0x19ea0f8c2550346 0xe6c338421f84ea) (w 0x195216cc88b0cf2 0x63433c431f831a 0x14443f586548643 0xd241b2821e8693)) (q (w 0x7c60b1829b03e2 0x125c16c82c70cf5 0xd240f884910936 0x7c60b1853f02c6) (w 0xf9c06c838305ed 0xa424b849b07d2 0xa842c48597054a 0x58c14d81f10096)))) (q (q (q (w 0x58e1c1826e81b3 0x7c617a83e70fae 0x9c104817110a1 0x9e3da81c903ca) (w 0x16ec0edc1db07cd 0x125414042a182e2 0x17a4303811908d6 0x8240f5806106ca)) (q (w 0x211c3bc816502d6 0xa6c00980270542 0x9e06c829d03e2 0x2004307837b0645) (w 0x1c03542a58392 0x5ac22d80db03d6 0xfa416783e7004a 0x1d240b885550a9e))) (q (q (w 0x7c401384b5000f 0x181a013c0d9053a 0x1ae35785e905f6 0x211c3bc816b06ca) (w 0x124424d84970542 0x36414d8013004e 0x7c400382a0804f 0x6fc1174007853a)) (q (w 0x180423581e5050e 0x1de40b585e30412 0xa40038203108e 0x7c4013829b0026) (w 0x1b1a003c0d9053a 0x9ec0df86c903f2 0x157406d80bd04d2 0xe0c16f82f70b3a)))))))) (q (q (q (q (q (q (q (w 0xfa41f3816b005a 0x126c24b82a1108e 0x9c0f880070922 0x512003c0d9053a) (w 0x9e2013c4850dd6 0x9a401381e90936 0x1bac24287d7071e 0x53a013c261000a)) (q (w 0x9cc2a385730206 0x76c01285bb0b7e 0xfb2081c3e907ce 0x882051c0a3004a) (w 0x40c1f3845b029e 0x5bc2214027804e 0xbdc067834500d2 0x163c2cb85410ad2))) (q (q (w 0x7ac0e382a30b12 0xf9c1c1820903ca 0x28c130800507d2 0x9e01384b503da) (w 0xfa41f3802d04e5 0x40e24b849b019f 0x161c1514145804e 0xf9c1c182f70b2a)) (q (w 0x5c60f684970936 0x5c40e3c6cb07d1 0x3641fe8027028a 0x40c0144027800e) (w 0x10143db83248207 0x162c2d181e104f6 0x40c0f682a30b1a 0xf9c248849b005a)))) (q (q (q (w 0x9c025802907d2 0x3641308005000e 0x12e434c86d2800f 0x1444013c52b06ca) (w 0x1b1406c829b000e 0x1c362831d000e 0x752003c007001a 0x1c14d802d8a62)) (q (w 0x1c14d820c81b3 0x5c06c865f0a26 0x14c43e740d9800e 0x12f434c82f882e3) (w 0xa6c01685290972 0x36600380d90a62 0x1244016817105f1 0x1e14d800701b2))) (q (q (w 0xb2206cc07101e9 0x1a444174171800e 0x14441bb84850dd6 0xd9433d41db8cda) (w 0x76e163817103b6 0xe3a0f2c06d01e9 0x9840028265090a 0x7b60c6867a83d7)) (q (w 0x28c0f5820986ca 0x1c0ed81711182 0x76e37581ea8147 0x83615482bd0ca9) (w 0x8be05180070592 0x9ce0fc88bd08e5 0xf9a13dc2b10cf5 0x9cc30b818d0eaa))))) (q (q (q (q (w 0x1c13088c104f6 0x1c0ed8267020a 0x28e0b8822f0146 0x1c05182c90095) (w 0x1f5c29f40a38052 0x8220edc0a302e2 0x1f5c13281c903f6 0x28c10180070026)) (q (w 0x1992051c1db02e2 0x198a0edc491043e 0x125c1b282bd04e6 0x826051817103b6) (w 0x952053c0f1014d 0x6340efc26503be 0x28c24880070cf6 0x77a117c1710412))) (q (q (w 0x1e10480a3000e 0xa4a02fc4bd00bd 0x1fac33c420986ea 0x1c1f382eb0412) (w 0x125c0b8822f0a1e 0x12fc0af40078146 0x58e0b183e68147 0x2840b0417188b2)) (q (w 0x16a050c11f030e 0x8dc119857d0396 0x8cc0b8405b835a 0x58a0b8c007046e) (w 0x58a0e5c233046e 0x87a104c007040e 0x82410c821d08e2 0x1164104c0070692)))) (q (q (q (w 0x29c32d417182e2 0x5ac10985f50bae 0x1d243f885af0666 0x8f40b182f50966) (w 0x84a053c2370466 0x29c330821987b6 0x8220b8c171000e 0x5c60b8853f0be2)) (q (w 0x8dc0b182f50425 0x5c402581a90466 0x76a0b8c0070052 0x1c0b884970396) (w 0x7ac10d81f082e3 0x1b220edc2070dd6 0xccc152816b00d6 0x58c2d784b30e92))) (q (q (w 0x4c11e82330fe2 0x1ae00382070052 0x7240e6822104c9 0x76c03581ed040e) (w 0xa6c013406b800e 0x1b1446080278a22 0x5c4014806b0da6 0x7b43d581de80d7)) (q (w 0x72c33d85330a22 0x7360038491092e 0x72c0e681030095 0x5c40358497040e) (w 0x84c0d4406b800e 0x8dc0b182f5014e 0xd9403540a78466 0x40c15e82728207)))))) (q (q (q (q (q (w 0xb1c33c410380d6 0x195415f867082c7 0x129413a865a82e3 0x1d240b8853309ba) (w 0x1ac25e823102c6 0xa400380a70096 0x2f413340a78206 0x5ac1f481c701b6)) (q (w 0x16bc3a48333058a 0x15f42c084b30aae 0x81c11e82330396 0x98402f806a81b7) (w 0x29c0ed80db0096 0x52081c029000e 0x74c2a6819b0792 0xe7c3e9832b09ea))) (q (q (w 0x63425e8671094a 0x12c08183210e92 0x1c05381db01b6 0xb5a053c02900d6) (w 0x34411c834b00c6 0x4a418986eb04ae 0x116424e867d0426 0x86423680670d1e)) (q (w 0x29c362806b000e 0x9c20340638052 0x1ac236806704aa 0x18c33080290d8a) (w 0xf4c2564027814e 0x1b443a486ab094a 0x1794031802700be 0x29c3628067047a)))) (q (q (q (w 0x1ac23680070052 0x126c10380ce804f 0x9e0038027092e 0x18e01382590bf9) (w 0x18c02d82590c0d 0x18e3bb8027000e 0x18c05482d10c09 0x14c400382310eee)) (q (w 0x1e942eb4063804e 0x18c035c21300cf 0x18e0138007047a 0x1c11e85f100d5) (w 0x19a031c063004e 0x9c003823d0256 0xb4436d406380c6 0x126c24b81970d5e))) (q (q (w 0x1c11880630922 0x17a2031c0270a62 0x1c11e87a503ea 0x14c43ce802700c6) (w 0x16c1094063804e 0x16c42486a880b7 0x44429880170322 0xbe4003823d0a36)) (q (w 0xfa202dc02700c6 0x7243d9831b1066 0x1c00b868b046e 0x10e402d832705f2) (w 0x1aa202dc063004e 0x9c00b805b09a2 0x12f4270405b80c6 0xf54298823100b6))))) (q (q (q (q (w 0x8f428d80630222 0xbe202dc027000e 0x16c24384910362 0x8f4031811107aa) (w 0x9c00382310a36 0x12c106802c800f 0xb60138017000e 0x14c40fa827b03a9)) (q (w 0x9c00b80070096 0x65c0134007805a 0x2842f04007800e 0xb0c00381c30ef2) (w 0x1c32e86b9057a 0x9e00386bd03ae 0x25409c80d90171 0x57404783cf0486))) (q (q (w 0xa043588161082a 0x1784016c177022e 0x1ae40e180130ef2 0x197415e82c3000e) (w 0x45c140404b800e 0x1f5c015825680b7 0x1943da402b84aa 0x4e418385e1047a)) (q (w 0x8c0ba86f502ba 0x18e3f882cc8047 0x18c2a485990045 0x7244138687108e) (w 0x79a011c00711aa 0x1eea031c2ed00e2 0x3d40fd815700da 0x52c11f8063060e)))) (q (q (q (w 0x178423580e901e2 0xac011816502da 0xb0c00981c3028e 0x12c35e81c9104e) (w 0x1c01386b70d72 0x101c14d83648047 0x8e025802304aa 0x18c013c73901e9)) (q (w 0x4c11f846b01d2 0x1de42f0817501e2 0x1ae416180230386 0x14c42764023800e) (w 0x1c32e80230057 0x1a9a032c1d70097 0x19435b831709a2 0x12c01180070f66))) (q (q (w 0x12c0cb86bc8097 0xb2011c023000e 0x70c025c013057a 0x1c3bc85e10586) (w 0x194139852a80cb 0x125c35d84bd0a1e 0x1c01184910d7a 0x124435e81970d72)) (q (w 0x19ca011c0070046 0x196003802304ea 0x8c339853303c5 0x13bc17f4067800e) (w 0x1aec254852709ce 0x63446085f10536 0x1c01186730a66 0x19c35b83010d4e))))))) (q (q (q (q (q (q (w 0x1af424880650cba 0xe1c3394065800e 0x1e03280070046 0x90419d40238e76) (w 0x5ac0174065829a 0x19e2ae859c805f 0x1252035c0f701e9 0x3e41c6408f830e)) (q (w 0x52053c29107b2 0x8c35a40a9878a 0x72c10582c8819f 0x34601186890e92) (w 0x33a06cc2750bb1 0x9d42fb40d181a2 0x3de161828e81d3 0x1f5c0ed814503d5))) (q (q (w 0x3440fe86eb07fa 0x21c0fd809a81a3 0x1dfa081c0130102 0xd7435d41298a2a) (w 0x51607986048257 0x3d2095c5f10255 0x53605f814b8506 0x112c14c824b053d)) (q (w 0x2220abc18b11a6 0x108400a4089879e 0x13c00a41638852 0x1044125864082cb) (w 0x6a6009820082e3 0x19ba0d8c013076d 0x4c2b041c38026 0x7360098696838f)))) (q (q (q (w 0x1620e9c01308d5 0x4c15940598026 0x76e009828683ab 0xdf20efc0130829) (w 0x4c00841eb8026 0x7b600981fa8023 0x15a060c0130181 0x4c11d40578026)) (q (w 0x7d6009824283e3 0x5e20fdc01308f5 0x4c1a741798026 0x26009800883fb) (w 0x1c5a100c0130861 0x4c01042078026 0x82600983b88043 0x23204dc0130135))) (q (q (w 0x4c11f408d8026 0x4e009802c8417 0x172016c53902b1 0x1cec376405d857a) (w 0x83619888d282b3 0x1b7a10cc7770d81 0x56410c421d8be2 0x1d40f941598c16)) (q (w 0x7ce25482e70d26 0x1c0c40280c11005 0xa1428a8119009e 0x13d4402819a8433) (w 0x66e20085b30a9a 0x2304117c29b05c9 0x1b940c481190463 0x19fc0ac82750cd2))))) (q (q (q (q (w 0x10341f081fc8473 0xa3c15e80a08477 0x1acc0ac85750bda 0x1b5c11c86ed0586) (w 0x38c10387fa8143 0x19fc0c481190506 0x8b2103c0a102b2 0x220405f86a10272)) (q (w 0x4641c28283040e 0x2840ac867f0312 0xb0c02e828e8143 0x1bb202ec6ed0142) (w 0x1740ab8425018a 0x133c0b840a182b2 0x174050818b0232 0x1d24359405d82b2))) (q (q (w 0x4a411286c08143 0x28436f805d093a 0x28602e81290d82 0x176050821900b9) (w 0x286252832b0335 0x234c228830f1165 0x9dc33141578302 0x5c608c850082b3)) (q (w 0x1ddc2fb81750461 0x19cc08c83090cf6 0x9fc398827f02e2 0x1c2c11d85ee8337) (w 0x1b0c12b85750196 0x4640cd850d0d6a 0x14dc0ab419b82e2 0x66c36c80ab0612)))) (q (q (q (w 0x66e08c823a82af 0x1ca42f480cb01ae 0x1abc35e86db05de 0xd740b883090a1a) (w 0x14b40f1420782ae 0x175a0f1c20702ae 0xbbc06587d10336 0x143432d86630e52)) (q (w 0x78c39b815706ba 0x1ddc302417182e2 0x1cec35d86d1018a 0x5c42f8830906ba) (w 0x85a062c15704ee 0xe14055801503e6 0x31440b80c50612 0x740b0405d80ba))) (q (q (w 0xf1c2f5401d84da 0x26404940ab8a72 0x9d442786688127 0xe1c37640c58dca) (w 0x31633f80c502af 0x42a0b8c6ef0dc9 0x14a437284b90926 0xac4299815707fe)) (q (w 0x872085c05d0d9a 0x5c402e8157836a 0x9d433486ed0216 0x31402e86cd0d66) (w 0xec0f7410b8cfe 0x9140e382d50372 0x32c32084130d26 0x5fc1ca825708ea)))))) (q (q (q (q (q (w 0x12a415882290a66 0x1bb42f886df026a 0x31433f810b020a 0x26e2b3809a8077) (w 0xb6c114816302f1 0x1aa062c18901e6 0x1c43ca406b81ce 0x42e04580b881cf)) (q (w 0x190404b81430351 0x5f41a9816102ba 0xce1e280328287 0xa7422187d70339) (w 0x5ac359869f0596 0x1b3433484350076 0x5c601d80b500ba 0x2141e783550c35))) (q (q (w 0x45c0be81f10286 0x14aa042c071057a 0x20c05c84ed09a6 0x144c0388085048e) (w 0x852042c2bd02fa 0x740458371037a 0x176c0d481f50c82 0x3d4128813f0282)) (q (w 0x57404b8095010a 0x17b40be87db02c2 0x51c16181f70ef2 0x1bb40b88117057a) (w 0xea00ec05d0076 0x12c2f6408581ee 0x182c01d86ed0ef2 0x210200ec085003a)))) (q (q (q (w 0xc0c03981bb067a 0x872039c3d3115a 0xe8a00ec01d026a 0x1b043bb860b0026) (w 0x1bb415e803b003a 0x187435f4013810a 0x604298887300f2 0x4c01686d6803b)) (q (w 0x8a4055403b851e 0x55c37240858562 0x1bb402e8669109e 0x22c08280848117) (w 0x1b043bb860b0316 0x1bb400986d70076 0x21624988c28077 0x17b201dc03b051d))) (q (q (w 0xac01d408b8f4a 0xae00986d70dda 0xac01dc4d10dd9 0x19e2009c0130dae) (w 0x10d4377402b84fe 0x9540b381a30fda 0x4d437040978e92 0x130c26d40ab8d6a)) (q (w 0x4fe13b866a8173 0x4320a1c7fd0025 0x9943eb82570fea 0x41c08487f30392) (w 0x1b9c0d68157909e 0x17406180130612 0x50e009813f0286 0x1fca0b0c4b30e29))))) (q (q (q (q (w 0xaa084c1070212 0x9dc1ae86550f96 0x17406180fb04fe 0x3d2015c0130286) (w 0x17c439740fb825a 0x14b418486bd0df6 0x4b600981430a12 0x30c0d681570cc5)) (q (w 0x4b41ae827700ba 0x17c40a180130056 0x4c18486e68057 0xac2f880aa825b) (w 0x220c2f886ac8287 0x4c27f814306ba 0x4ac361402b8056 0x62015c0130056))) (q (q (w 0x1cbc13540198302 0xac3a480130612 0x4ac0d680968257 0x25e02e80c30056) (w 0x7fa095c5370899 0x10dc2fb812b0276 0xac1f2877704fe 0x17404b81550a6e)) (q (w 0xd7436d412b8026 0x4b60098309025a 0x10b418c82fd0255 0x6b402e80c30056) (w 0x111c00a412b825a 0x3fe0c0878f01fe 0x4ac39487cb01ae 0x55400985370612)))) (q (q (q (w 0x174061802b012e 0x25e009813f00bb 0x17404b835d02b1 0xac13c85f10026) (w 0x4c06886c28027 0x1b9c01186c88057 0x1b6406886ce80bb 0x25e00980070d86)) (q (w 0x197c068c0230cd5 0x1a04011867481af 0x4b601186d88257 0xf2c0e2413b8d8a) (w 0xec41c18346827f 0x12741e080b88287 0x9ba05cc53106e2 0xc5c009849b0286))) (q (q (w 0x8cc22f82c882af 0x172425d846e82b3 0x126c137858306c6 0x1b1a0b3c5f10026) (w 0xb720b8c6e10046 0x3d20bcc419098e 0x33c3544189812a 0x18340118600819f)) (q (w 0x67600386c28337 0x5e60bc886b0029 0x2194059847d0029 0x5ee0bd8425055a) (w 0x95a0d1c25b04dd 0x5920dcc25503ba 0x1d8a0b2c119070a 0x60430e80790f1e))))))))) (q (q (q (q (q (q (q (q (w 0x19c06e41bb8a62 0x2f40008045009a 0x6629880188003 0x15a022c3a90025) (w 0x5d414180bf0242 0x1b0a026c11f04c2 0x31c04b40578eee 0x1141fe811f009a)) (q (w 0x15e0808056809b 0xff4011804d0336 0x13644a80450026 0x234c14c829f0895) (w 0x6fc03e82c880cf 0x7f42f7823d03d2 0x18441a812509f2 0x11428c811f0266))) (q (q (w 0x1340c580130046 0x6c213806680fb 0x3bc07a88890496 0x1340c5807d01c6) (w 0x66c02b80448037 0x4c01183fd0036 0xe423487548037 0x18407a834b006e)) (q (w 0x19c418981331146 0x1c8408c824b03f6 0x13d427588d30872 0x15c06583e880af) (w 0x40409288cd0ce6 0x6c026851b051e 0x404339404d8026 0x6c02685f70eee)))) (q (q (q (w 0x14c1b6401b808a 0x136009805500de 0x15e03a828501e9 0x19e02b887b0711) (w 0x136243804d112d 0x1d600981f30c49 0x1d402b832b0e35 0x4c0118165009a)) (q (w 0xa4a026c519090e 0x20d40e684eb0512 0x1e6430c819f009e 0x1464009801b009a) (w 0x27a00dc045023e 0x4640b2870309d6 0x19a026c4550a2a 0xb4c1244057865e))) (q (q (w 0x1ef407a814102ba 0x5427384ef060a 0x8c0f984a902ca 0x6c0bf81190026) (w 0xff42f88171070a 0xfa435d40678026 0x4cc06587250e52 0x1c6c250801b02fe)) (q (w 0xa1408c87030182 0x19c28a81650656 0x5fc08c823100cf 0x4c01186e70036) (w 0x1d4068801280eb 0x19c015812900eb 0x4a015c0130046 0x83400a4067825a))))) (q (q (q (q (w 0x1f608c8515009e 0xc3a015c02b00cd 0x1d4015807d0a72 0x6c13a801b02fe) (w 0x4600880f48037 0x6e2015c02d02a9 0xd6a024c2670092 0x213a033c2c30036)) (q (w 0x4d40da86af0212 0x5203ac3e50036 0x1ab4114886b06b2 0x17c405580750c0a) (w 0x1fc115407580ce 0x16fc13284b70436 0x34c001854b071e 0x17c412b8255019a))) (q (q (w 0x1edc3eb81ad00ea 0x884024400380ce 0x2441b440498fae 0x7a4034816f1062) (w 0x152c29e821b0aca 0x53c4138265034e 0x1edc0d680490382 0x50c1ff843a8093)) (q (w 0x16fc13484b70702 0x334069854b071e 0xc2f8804904ae 0x19c3db87d7035a) (w 0x11401583e50586 0x12e423740038036 0x6d433282a90a52 0x197c33183cd026a)))) (q (q (q (w 0xc022866b0a66 0x1b3a001c5f10036 0x6c001802b800e 0xa436140458026) (w 0x4c0018007008a 0x11600382ba8007 0x222024c2750ce9 0x21ac02d81630fbe)) (q (w 0x61c36782bd0fb6 0x18043bc85e3022e 0x6c09180030036 0x12400d80130056) (w 0x16e00d81550006 0x2941fa88630165 0x1094079818b0a06 0x16c30085f10d8e))) (q (q (w 0xaec02d40678036 0x6c0098067000e 0x19e0d6802e80b7 0x1e94367407580b6) (w 0x55402d81cf0bc6 0xa02dc01b00ea 0x12602d801b0092 0x4c40ea87590351)) (q (w 0x3d202dc099078a 0x21c04081d50236 0x1d61a0813d040a 0x1f7c0ef83f90c55) (w 0x140c05687de80fb 0x2261e180ba810f 0x18ac108838b05c1 0x58c3ef885f07f2)))))) (q (q (q (q (q (w 0x144c0b9850301e6 0xe7415e886b022e 0x17442f785f10bce 0xc00d81550ef2) (w 0x58c03e40978586 0x79203ac0750a06 0x16c04c87710e7a 0x45c1a08075078a)) (q (w 0x195a02dc18701e6 0x68c11b80250002 0x1e6c0ac814302ce 0xa40018261062e) (w 0x4c402c40018092 0xdc433e83c5074e 0x16c0014025897a 0x12c3704059812e))) (q (q (w 0x25c00180590be2 0xaf43ed83708097 0x41ce8607022e 0x1de422c81350bfa) (w 0x554025860d012e 0x12c30280030036 0x10242f440018be2 0x8f411985df02ce)) (q (w 0x80c138829b0592 0xa9c129805500a6 0x3d404484f109f2 0xc343ef83f50042) (w 0x37c21280eb015a 0xb0c00180f30316 0x4d400080130092 0x6430640218a06)))) (q (q (q (w 0x52010c0210002 0x14c43c780790356 0x8400c86e08097 0xa000c0010be2) (w 0xa010c1351046 0xc5c10f40538ef6 0x1a4175834d034a 0x1240018711076a)) (q (w 0x84001805301b2 0x6c0aa85030002 0xa010c00300b6 0x84185405984ea) (w 0xc07480590002 0x218c04340218002 0x109406f80f3086e 0x9d418580010042))) (q (q (w 0x63a02cc0010006 0xb42fb405b8556 0x602c80010042 0x9d41f1402180ce) (w 0x12401480030be2 0x8600d81550042 0x211c04882330e29 0x6b40b582cf1062)) (q (w 0x12400d81550002 0x8d40ab402d8042 0x84057867b062e 0x19e412a81a10fae) (w 0x12400d81550be2 0x860018275005a 0xb637080af0dcd 0x17c402cc0190155))))) (q (q (q (q (w 0x13d410840678042 0x543ef842307e2 0x59c01640758a06 0x75416482030466) (w 0xc403380030536 0x1e602485f10052 0x1d403c81170305 0x17bc37083d5075a)) (q (w 0x842f881cf0006 0xf5402540018002 0x6400040758322 0x14e02980018042) (w 0x1a41a582eb1125 0x19c33d85d9062e 0x64c02d40798092 0x2e403c405b8a62))) (q (q (w 0x14c03a805b0cf2 0xcfc001801b0002 0x67401085f100ce 0x600980490052) (w 0x6c35481350d8d 0x4c00084970936 0x196c08482688007 0x17f42ef8187004a)) (q (w 0xf8c0df802f0ef2 0x1e6405581b503f2 0xf9400d81ad026a 0x424b849b0006) (w 0x146c07b40038026 0x1fac1f140218026 0x2ac28783e50042 0xc312849b092e)))) (q (q (q (w 0x4ca010c0010026 0x21040c383030386 0x5142f3807707a6 0xf8c01787790c0a) (w 0x189405580211116 0x121c0d680030c32 0x424b849b07ca 0x2e405540038026)) (q (w 0x125c24d81350f32 0xc0aa80130002 0x111405540218036 0x8430c862507a2) (w 0x424b849b090e 0x6c00181550026 0x126c13c86c28007 0x4c00180070002))) (q (q (w 0x26441482c08003 0x4e000827c8007 0x19a200dc0010425 0x49c00840218426) (w 0x4600082e907b2 0x11fa012c0010515 0x9c2f740498c12 0x3e401182e90856)) (q (w 0x23c05440278002 0x943e180538412 0x21ac0e980630e4e 0x3e401386cf0bc6) (w 0x66c3bc800102ea 0x4ac1308005005e 0x1b3a013c001031a 0x66c26481950096))))))) (q (q (q (q (q (q (w 0x464001404b8002 0x60400c86cf0bde 0x634130804b028e 0x421780150782) (w 0x4400c86ce8007 0x29400180e100ba 0x4ac07c80270276 0x409a80cf031a)) (q (w 0x3d403680528023 0x74c031810f004a 0x4435817501f2 0x9c3bc85de804f) (w 0x1401785fd0097 0x63409a867104c2 0x14e22c80ab0002 0x12ec2e181430afd))) (q (q (w 0x10d4460829d00b7 0x72437783170f4e 0x19e24d8261000a 0x1b9c3bc80270bd1) (w 0x74402440758c0e 0x9426080f509c6 0x43c0fa81a905d6 0x17bc3a3824d08ce)) (q (w 0xf941ba80310a76 0x76422a818d01f2 0xbc2024c001093a 0x19f445e82730a1e) (w 0x1e4024860c80f3 0xbc03380750ef2 0xff409a8261000a 0x12624d80110872)))) (q (q (q (w 0x10d4460845f00b5 0x72437783170f4e 0x16e24d8261000a 0x1a0402d80790cf5) (w 0x4d40c682610092 0x14c000801107fa 0x14e22c80588093 0xb202cc31708f1)) (q (w 0x641f284590062 0x124006805300b2 0x1f041fd40118022 0x406183d905d2) (w 0x1a411e8084805b 0x170c40f84428093 0x98400288790976 0xa74029c3170926))) (q (q (w 0x5ac05a84350eea 0x1242f680270c16 0x40c6867f0dda 0x16403c86e480b3) (w 0x55437686b304c2 0xb400e813507fa 0x35a008c0110dda 0x204a00ec0110036)) (q (w 0x9c33285d7062e 0x17d424d866b00f2 0xc7c1fe8155005e 0x7422c83cd026a) (w 0xb60008011035a 0x2418b83350cc9 0x7f4030803d0696 0x13c417580f90266))))) (q (q (q (q (w 0x6cc08a800109ea 0xc341d7820109f2 0x62c06f842501d6 0x3e4052801506ea) (w 0x1992004c001085e 0x19ac1a583170332 0xf74127804105d6 0x184036807101ea)) (q (w 0x6dc15b403d8002 0x64401e81330b42 0x242fa81cf0bae 0xc7c07c849b005a) (w 0x740088459079a 0x17f2004c01b0002 0x8200ec683005e 0x4c00080090022))) (q (q (w 0x4625482968013 0x174010c4911035 0x72c06b80110342 0x13400484590d86) (w 0xae400a40118dda 0x3d404a80b7078a 0x1da40fa808f0086 0x10ac0ba85ef049a)) (q (w 0x66c2ba80f10232 0x8403081a1019e 0x1b0c06d83750f6a 0xbc02e80010012) (w 0x1b0c3b482928043 0x2400283750042 0x4437680d70002 0x5d4215814c8023)))) (q (q (q (w 0x86000811901e2 0xb6000837504c5 0x40c07387e703cd 0x7d408c842b0416) (w 0xdd4078824d030e 0xf60008009000e 0x4640be822f0ee9 0x24003803d0c16)) (q (w 0x1bc43ed8064807b 0x182c3ba829b02fa 0x47407a83e10476 0xf40db825d0f82) (w 0xb435985750bda 0x44003851100be 0x1b32008c0010012 0x24008802b8056))) (q (q (w 0x40c6812a8023 0x63433f402d8022 0x4008802d007b 0xbac14986e68023) (w 0x1b0c01483e70922 0x44004800706ea 0x13dc0d9402d8002 0x26a020c00106de)) (q (w 0x7b40ba82dd0906 0x3541bf40438002 0x5ac22183e907ce 0x10a026c0b5086a) (w 0x3c402081db098a 0xcfc254804d0c16 0x400486c108b2 0x76c0f6843c8083)))))) (q (q (q (q (q (w 0x159c12781390366 0x82c39c806301ea 0x40ba80f103a6 0x1362ba86b28087) (w 0x14e377843500a5 0xa54111836b0065 0x7640fc8371117a 0x14c37240338002)) (q (w 0x5ac3ba829d0066 0x17b40be80430c16 0x1bb402086b3009a 0xb400883fd0cd2) (w 0x44016803c8023 0x5dc10440118002 0x24399402d8002 0x4c00840338002))) (q (q (w 0xf60ce86c08023 0x97a019c0090066 0x41d240418002 0x13600080e48087) (w 0xa42029c001049d 0x40db405b8002 0x186000873280bf 0x10aa031c0010361)) (q (w 0x422440658002 0x1e600080ec80db 0xdda03ec00108c5 0x424440858002) (w 0x22600082ae810f 0x3c2047c001085d 0x407c40918002 0x25e000828c812b)))) (q (q (q (w 0x63204dc0010499 0x4046409f8002 0x2960008320811b 0x29a054c001063d) (w 0x4ec36b40018002 0x440068013014f 0x17bc0c0872c8157 0x134032860d039e)) (q (w 0xff404f812b0226 0x4c051815f0dda 0x4cc17181e4809b 0x60411740658122) (w 0x13423681191182 0xee009803a809b 0x14c41d080490221 0x2400986b30dda))) (q (q (w 0x13400480450076 0x4c15a403b8156 0x27c055804d0076 0xc24053403b8012) (w 0xec00886d3001a 0x7ac02f832c8023 0x67c24e8119009e 0x5c01d805d0a2a)) (q (w 0x11200bc0110066 0x5e00880170012 0xec37281970dd9 0x4600b80110026) (w 0x19ac00380130cd1 0x29a004c0090022 0x4ac33f400d801a 0x2600d80088023))))) (q (q (q (q (w 0x43a00bc09f0ce5 0xf4c44083610606 0xce04a8077094a 0x19fa01dc4a500ad) (w 0x17da022c09f0026 0x25437f4049813e 0x13e04f867e809b 0x66a01bc0370081)) (q (w 0x14c19b40218042 0x16c03580f50fca 0x14e21a80b48083 0x15e1f984cd02c5) (w 0x138202fc09f0d01 0x12e43bc85ef03ea 0x27c34086e10c66 0x1dac26d406b8012))) (q (q (w 0xef403586e7094a 0xd6404d80ad002a 0x19ac29d802f0c1a 0x16c00d80130d02) (w 0x1b0c018803f013e 0x1ae0d686d90d6a 0x43201ec0610079 0x5b41d988470b52)) (q (w 0x542f3839306ce 0x181439580ad004e 0x19e43568095005e 0x186004805b035a) (w 0x213c08280250295 0x540ba83ab013a 0xd64021805b015a 0x1bc01280f48123)))) (q (q (q (w 0xe7402182830266 0xef40484025828e 0x16c0568359002a 0xc4c31984b90086) (w 0x177a037c48d0f66 0x12c3384091804e 0x12e01e806100de 0xd7c14a822702f1)) (q (w 0x19ec25287430652 0xd6400a83bd0ef2 0x1be021805b015a 0x1be03787790ce1) (w 0x1d402884a50a15 0x541de8147004a 0xd64021805b015a 0x1764252884a804b))) (q (q (w 0xd6400a80250cf6 0x244021805b015a 0x9601e804b00de 0xcc38a880100b9) (w 0xa7411e85e30966 0x5ac16582cf108e 0x12e01180cf0336 0x1fdc03e84570081)) (q (w 0x1b3405083d90a22 0x1840d6804b0d66 0x44035803d001a 0x45403940118012) (w 0x12e440810f0083 0xff401787790ba2 0xffc4274051812a 0x1ec0a4405d8f66)))))))) (q (q (q (q (q (q (w 0x11c08381e1026e 0x169c2b1805d0cf6 0x1fc21f88a7086a 0x11e2fb849702d2) (w 0x176444080410e11 0xff40d68051008e 0x743384041812a 0xa743ba401d8082)) (q (w 0x73c02585ec8083 0x7402786b30c16 0xf40068061012a 0x9400883fd00d6) (w 0x312008c00d00d6 0x27c008401d812e 0x1de401385d68023 0x2a401780258bea))) (q (q (w 0xf40d6800d0022 0x4600d801300d6 0x1a741df84d902a5 0x220421980770066) (w 0x18340e781810bde 0xd4340801502f6 0xfc04f8089011e 0x42019c0110d6a)) (q (w 0x440dd803309a2 0x322008c03d0066 0x3ec09780810162 0x1b4056873900ca) (w 0x26c0fa800900b6 0x1de4306839d0bde 0x1a8c02d833f005e 0x17c018803f0db2)))) (q (q (q (w 0x15d42f140318022 0x6b40178601004e 0x2341b240338046 0x1541a84035821e) (w 0x2402d80fb100e 0x15c0318036808f 0x11c107803909f2 0x10c02d80350266)) (q (w 0x1d425e850f02ea 0x146c006802f067e 0xf3c0854035835a 0x6240ad4037848e) (w 0x54043841700f2 0xd940f680370622 0xde004810f012a 0xdc1b583c50125))) (q (q (w 0x12f42878095008e 0x20c0d7847e806f 0x1e740f681f5052a 0xce429587730686) (w 0x3e00784bd0a1e 0xf1404c877301f9 0x143c01b8071001e 0x17441ce800f897a)) (q (w 0x19c01a86070ef2 0xcc017833f0046 0xc40d6851b001a 0x3401780250022) (w 0x960d680310a36 0x4c2f687790019 0x5f40074033804e 0x1de437285ed001f))))) (q (q (q (q (w 0x3433480c300b2 0xcc19f80130e76 0x6c0188011004a 0x78400f852a804b) (w 0x12cc18a82f30b56 0x12f42ec80690e22 0x7433d80270a1e 0x2405287cb0932)) (q (w 0x19ec00785d8803b 0x740248859013e 0x8c006835b0f96 0x2a4002833f0a36) (w 0x440228009014a 0x212002c0250062 0x940028261013e 0x3840014005807a))) (q (q (w 0x4a400086ed0dce 0x633586cf0026 0x604047813f11ad 0x13400581e48007) (w 0x61418984048017 0x54400a876b0132 0x17bc00581050d3a 0x1b9c001860d039e)) (q (w 0xcfc036808f0f96 0x19ac00080090dc2 0x1400886c3007e 0x400c803c8003) (w 0x17a000c01b000a 0x1400080170032 0x82001c3e50003 0x437084970052)))) (q (q (q (w 0x16351802f0012 0x1435a87490001 0x29c00486e10d02 0x1b8424b80290056) (w 0x2400180010dda 0xec0eb86e6800b 0xa406b802b019e 0x2437086ed092e)) (q (w 0x1b82005c0030002 0x2c00480010e92 0x1b92002c0050036 0x1acc33480a103ae) (w 0x1b340018005000e 0x2e0018005000e 0x2c24680a10dc9 0x1c35986df0d9a))) (q (q (w 0x2e0048003000a 0xe8c03b83d30059 0x582006c003000e 0x5ac423804100a6) (w 0x1b7c34f800d0c16 0x1acc0048003000e 0x19a436b800b0cfe 0x2e0018005000e)) (q (w 0x1400387490dbd 0x2c00180090002 0x14c407f40018036 0x22a004c0050002) (w 0x19fc004860b039e 0xc0028001000e 0x9f0026 0x0)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h30 h44 h46 h58 h59 h62 h64 h76 h79 h92 h108 h111 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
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
  have u61 := (R (R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64) u190 190)
  have u54 := (R (R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64) u190 190)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3112 57) 61) 62)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 (R Z1075 u69 69) 85),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3951⟩,⟨Z284,(R u92 (R Z1442 u84 84) 92),Z2644,(R Z4078 u63 63)⟩,⟨Z505,Z1752,(R u121 Z2976 121),Z505⟩,⟨(R u79 (R u76 Z810 76) 79),(R u54 (R u37 Z1908 37) 54),Z3524,(R u79 (R u76 Z810 76) 79)⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1144 21),Z2362,Z3994⟩,⟨(R Z349 u69 69),(R (R (R Z1576 u15 15) u29 29) u63 63),Z2676,Z4098⟩,⟨(R u79 Z550 79),Z1785,(R Z3099 u108 108),(R u79 Z550 79)⟩,⟨Z883,(R u101 Z1987 101),Z3645,Z883⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1217 120),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4037⟩,⟨(R u65 Z437 65),Z1601,(R u120 Z2839 120),Z4121⟩,⟨(R u79 Z657 79),Z1819,Z3319,(R u79 Z657 79)⟩,⟨(R u20 Z941 20),(R u120 Z2045 120),Z3818,(R u20 Z941 20)⟩⟩,⟨⟨Z141,Z1341,(R Z2588 u118 118),Z4056⟩,⟨(R Z483 u12 12),(R u37 (R u1 Z1672 1) 37),(R u120 (R Z2909 u118 118) 120),(R Z4147 u63 63)⟩,⟨(R (R u79 Z775 79) u111 111),(R Z1870 u108 108),Z3427,(R (R u79 Z775 79) u111 111)⟩,⟨(R u20 Z995 20),(R u121 Z2106 121),Z3907,(R u20 Z995 20)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u54 (R u21 Z1083 21) 54),(R (R Z2217 u108 108) u111 111),Z3956⟩,⟨Z288,Z1529,Z2649,Z4082⟩,⟨Z532,Z1756,(R u121 Z3026 121),Z532⟩,⟨(R u76 Z815 76),(R u101 Z1933 101),Z3608,(R u76 Z815 76)⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1167 85),Z2373,Z4000⟩,⟨Z383,(R u79 Z1585 79),(R u120 Z2685 120),Z4104⟩,⟨(R u79 Z557 79),Z1797,(R (R Z3261 u111 111) u125 125),(R u79 Z557 79)⟩,⟨(R u20 Z898 20),(R u101 Z2000 101),Z3663,(R u20 Z898 20)⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1228 120),(R (R Z2482 u108 108) u111 111),Z4041⟩,⟨Z455,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2850,Z4126⟩,⟨(R (R (R Z695 u30 30) u46 46) u142 142),(R (R Z1840 u44 44) u164 164),Z3325,(R (R (R Z695 u30 30) u46 46) u142 142)⟩,⟨(R u20 Z945 20),(R u120 Z2049 120),Z3825,(R u20 Z945 20)⟩⟩,⟨⟨(R u20 Z160 20),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R Z2592 u118 118),Z4062⟩,⟨Z491,(R u101 (R u65 Z1704 65) 101),(R u121 Z2932 121),Z4157⟩,⟨Z792,(R (R (R u37 (R Z1888 u5 5) 37) u45 45) u53 53),Z3473,Z792⟩,⟨(R (R (R u20 Z1014 20) u28 28) u148 148),(R (R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58) u170 170),Z3911,(R (R (R u20 Z1014 20) u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1108 85),(R (R Z2221 u108 108) u111 111),Z3984⟩,⟨(R Z296 u69 69),Z1543,(R u20 Z2656 20),Z4086⟩,⟨(R u76 Z541 76),Z1761,(R u121 Z3037 121),(R u76 Z541 76)⟩,⟨(R u76 Z821 76),(R Z1957 u118 118),Z3612,(R u76 Z821 76)⟩⟩,⟨⟨(R Z61 u130 130),Z1182,(R Z2380 u126 126),Z4008⟩,⟨Z400,(R u79 Z1589 79),(R u101 (R u85 Z2745 85) 101),Z4109⟩,⟨(R u92 (R u76 Z605 76) 92),Z1808,(R u120 Z3298 120),(R u92 (R u76 Z605 76) 92)⟩,⟨Z926,Z2022,Z3670,Z926⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1277 121),(R (R Z2486 u108 108) u111 111),Z4047⟩,⟨Z469,(R u92 Z1637 92),(R u120 Z2891 120),Z4133⟩,⟨Z723,Z1845,Z3372,Z723⟩,⟨Z981,(R u120 Z2054 120),Z3896,Z981⟩⟩,⟨⟨(R u76 Z178 76),Z1393,(R (R (R Z2616 u49 49) u59 59) u179 179),Z4067⟩,⟨(R u76 Z497 76),Z1727,(R u121 Z2937 121),(R u76 Z497 76)⟩,⟨(R (R Z799 u12 12) u15 15),(R u101 Z1892 101),Z3495,(R (R Z799 u12 12) u15 15)⟩,⟨(R (R (R u21 (R Z1059 u5 5) 21) u29 29) u53 53),(R Z2164 u108 108),Z3942,(R (R (R u21 (R Z1059 u5 5) 21) u29 29) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1130 21),(R u101 Z2320 101),Z3988⟩,⟨(R u79 Z335 79),(R Z1552 u126 126),(R u20 Z2663 20),Z4090⟩,⟨(R u79 (R u76 Z545 76) 79),Z1774,(R u121 Z3041 121),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1969 37),Z3635,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u20 Z1194 20),Z2435,(R Z4016 u63 63)⟩,⟨Z405,(R u79 Z1596 79),Z2806,Z4115⟩,⟨(R u79 Z645 79),Z1813,(R u120 Z3310 120),(R u79 Z645 79)⟩,⟨(R Z930 u84 84),(R Z2035 u56 56),Z3756,(R Z930 u84 84)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2541,Z4052⟩,⟨Z479,(R u92 Z1650 92),(R u120 Z2903 120),(R Z4140 u63 63)⟩,⟨(R u79 Z771 79),(R Z1865 u108 108),Z3417,(R u79 Z771 79)⟩,⟨Z988,(R u121 Z2093 121),Z3903,Z988⟩⟩,⟨⟨(R Z190 u84 84),(R u92 (R u76 Z1432 76) 92),Z2639,Z4071⟩,⟨(R u76 Z501 76),Z1737,(R u121 Z2944 121),(R u76 Z501 76)⟩,⟨(R u79 Z806 79),(R u101 Z1901 101),Z3517,(R u79 Z806 79)⟩,⟨(R u85 Z1064 85),Z2168,Z3947,(R u85 Z1064 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1076,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3952⟩,⟨Z285,(R u85 Z1481 85),Z2645,Z4079⟩,⟨Z510,Z1753,(R u121 Z2980 121),Z510⟩,⟨(R u79 Z812 79),(R u54 (R u37 Z1911 37) 54),Z3525,(R u79 Z812 79)⟩⟩,⟨⟨Z35,(R u85 Z1156 85),Z2366,Z3996⟩,⟨Z353,(R (R (R Z1577 u15 15) u29 29) u63 63),(R u120 Z2678 120),(R Z4101 u63 63)⟩,⟨(R u79 Z551 79),Z1787,(R (R Z3258 u111 111) u125 125),(R u79 Z551 79)⟩,⟨(R u20 Z894 20),(R u101 Z1988 101),Z3647,(R u20 Z894 20)⟩⟩,⟨⟨Z87,(R u120 Z1218 120),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z4038⟩,⟨(R u65 Z443 65),Z1606,(R u120 Z2840 120),(R Z4123 u63 63)⟩,⟨(R u79 Z660 79),Z1822,Z3321,(R u79 Z660 79)⟩,⟨(R u20 Z942 20),Z2046,Z3820,(R u20 Z942 20)⟩⟩,⟨⟨(R u20 Z151 20),Z1358,(R Z2589 u118 118),Z4057⟩,⟨(R u76 Z486 76),(R u101 (R u65 Z1692 65) 101),(R u120 Z2910 120),Z4149⟩,⟨(R (R u79 Z776 79) u111 111),(R u37 Z1873 37),Z3446,(R (R u79 Z776 79) u111 111)⟩,⟨(R u20 Z1001 20),(R u121 Z2109 121),Z3908,(R u20 Z1001 20)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u85 Z1103 85),(R (R Z2218 u108 108) u111 111),Z3958⟩,⟨Z289,Z1532,Z2650,Z4083⟩,⟨(R (R Z533 u12 12) u15 15),Z1757,(R u121 Z3027 121),(R (R Z533 u12 12) u15 15)⟩,⟨(R u76 Z816 76),(R u101 Z1935 101),Z3609,(R u76 Z816 76)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1168 85),(R Z2376 u126 126),Z4002⟩,⟨Z386,Z1586,(R u120 Z2690 120),Z4105⟩,⟨Z558,Z1799,(R (R Z3263 u111 111) u125 125),Z558⟩,⟨(R u20 Z899 20),(R Z2009 u111 111),Z3665,(R u20 Z899 20)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1229 u84 84),(R (R Z2483 u108 108) u111 111),Z4042⟩,⟨Z459,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2851,Z4128⟩,⟨Z718,(R (R Z1842 u44 44) u164 164),Z3327,Z718⟩,⟨(R u20 Z946 20),(R u120 Z2051 120),Z3854,(R u20 Z946 20)⟩⟩,⟨⟨(R Z163 u12 12),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2593 u118 118),(R Z4064 u63 63)⟩,⟨Z492,Z1712,(R u121 Z2933 121),(R Z4161 u63 63)⟩,⟨Z793,(R u101 Z1889 101),Z3488,Z793⟩,⟨(R (R (R u20 Z1015 20) u28 28) u148 148),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3913,(R (R (R u20 Z1015 20) u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1110 85),(R Z2222 u111 111),Z3985⟩,⟨(R Z298 u69 69),(R Z1548 u126 126),(R u20 Z2657 20),Z4087⟩,⟨(R u76 Z542 76),Z1765,(R u121 Z3038 121),(R u76 Z542 76)⟩,⟨(R u76 Z822 76),Z1958,Z3613,(R u76 Z822 76)⟩⟩,⟨⟨(R u65 Z62 65),(R u20 Z1187 20),(R Z2381 u126 126),Z4011⟩,⟨Z401,(R u79 Z1591 79),(R u62 (R u54 Z2770 54) 62),Z4111⟩,⟨(R (R u76 Z613 76) u108 108),Z1809,(R u120 Z3299 120),(R (R u76 Z613 76) u108 108)⟩,⟨Z927,Z2026,Z3689,Z927⟩⟩,⟨⟨(R u65 Z117 65),Z1288,(R Z2487 u108 108),(R Z4049 u63 63)⟩,⟨Z476,(R u92 Z1639 92),(R u120 Z2893 120),Z4134⟩,⟨(R u79 Z756 79),Z1848,Z3375,(R u79 Z756 79)⟩,⟨(R Z983 u84 84),(R u120 Z2056 120),Z3899,(R Z983 u84 84)⟩⟩,⟨⟨Z180,(R u92 (R u76 Z1423 76) 92),(R (R (R Z2618 u49 49) u59 59) u179 179),Z4068⟩,⟨(R u76 Z498 76),Z1728,(R u121 Z2938 121),(R u76 Z498 76)⟩,⟨(R (R Z800 u12 12) u15 15),(R u101 Z1894 101),Z3496,(R (R Z800 u12 12) u15 15)⟩,⟨(R u85 Z1060 85),(R Z2165 u108 108),Z3944,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1131 21),(R (R Z2325 u111 111) u125 125),Z3989⟩,⟨(R u79 Z343 79),Z1553,(R u20 Z2667 20),Z4092⟩,⟨(R u76 Z546 76),Z1775,Z3052,(R u76 Z546 76)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1970 37),Z3639,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1196,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z4034⟩,⟨Z406,Z1597,(R (R (R Z2830 u53 53) u56 56) u63 63),Z4116⟩,⟨(R u79 Z647 79),Z1814,(R Z3313 u126 126),(R u79 Z647 79)⟩,⟨(R Z932 u84 84),Z2042,Z3810,(R Z932 u84 84)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u54 Z2560 54),Z4053⟩,⟨(R Z480 u12 12),Z1656,(R u120 (R Z2906 u118 118) 120),Z4141⟩,⟨(R (R u79 Z772 79) u111 111),(R Z1866 u108 108),Z3418,(R (R u79 Z772 79) u111 111)⟩,⟨(R u20 Z990 20),(R u121 Z2096 121),Z3904,(R u20 Z990 20)⟩⟩,⟨⟨Z258,(R u92 Z1433 92),Z2641,Z4072⟩,⟨Z502,Z1749,(R (R u121 Z2945 121) u125 125),Z502⟩,⟨(R u79 Z807 79),(R u101 (R Z1904 u69 69) 101),Z3519,(R u79 Z807 79)⟩,⟨(R u85 Z1068 85),(R Z2169 u108 108),Z3948,(R u85 Z1068 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u21 Z1077 21),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3953⟩,⟨Z286,(R u85 Z1487 85),Z2646,Z4080⟩,⟨Z512,Z1754,(R u121 Z2981 121),Z512⟩,⟨(R u79 Z813 79),(R u54 (R u37 Z1915 37) 54),Z3545,(R u79 Z813 79)⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1157 85),Z2368,Z3997⟩,⟨Z369,(R (R (R Z1579 u15 15) u29 29) u63 63),(R u120 Z2679 120),(R Z4102 u63 63)⟩,⟨Z554,Z1788,(R Z3259 u125 125),Z554⟩,⟨(R u20 Z896 20),(R u101 Z1996 101),Z3651,(R u20 Z896 20)⟩⟩,⟨⟨(R u1 Z90 1),(R u120 Z1223 120),Z2475,Z4039⟩,⟨(R u65 Z446 65),Z1614,(R u120 Z2841 120),Z4124⟩,⟨(R Z669 u69 69),Z1831,Z3322,(R Z669 u69 69)⟩,⟨(R u20 Z943 20),(R u120 Z2047 120),Z3821,(R u20 Z943 20)⟩⟩,⟨⟨(R u20 Z153 20),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R Z2590 u118 118),Z4058⟩,⟨(R u76 Z488 76),(R u101 (R u65 Z1698 65) 101),(R u120 (R Z2911 u118 118) 120),Z4151⟩,⟨Z777,(R u37 Z1874 37),Z3469,Z777⟩,⟨(R (R (R u20 Z1011 20) u28 28) u148 148),Z2117,Z3909,(R (R (R u20 Z1011 20) u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1105 85),(R (R Z2219 u108 108) u111 111),(R Z3960 u63 63)⟩,⟨Z290,Z1538,(R u20 Z2651 20),Z4084⟩,⟨(R (R Z534 u12 12) u15 15),Z1758,(R u121 Z3028 121),(R (R Z534 u12 12) u15 15)⟩,⟨Z818,(R u101 Z1936 101),Z3610,Z818⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1169 85),(R Z2378 u126 126),Z4003⟩,⟨Z392,(R u79 Z1587 79),(R Z2697 u84 84),Z4106⟩,⟨(R u76 Z593 76),Z1800,(R u120 Z3295 120),(R u76 Z593 76)⟩,⟨Z901,Z2011,Z3666,Z901⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1268 121),(R (R Z2484 u108 108) u111 111),Z4043⟩,⟨Z465,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2852,Z4130⟩,⟨Z719,(R (R Z1843 u44 44) u164 164),Z3328,Z719⟩,⟨Z954,Z2052,Z3866,Z954⟩⟩,⟨⟨(R u76 Z172 76),(R u92 Z1375 92),Z2594,Z4065⟩,⟨Z495,Z1723,(R u121 Z2934 121),(R Z4166 u63 63)⟩,⟨Z797,(R u101 Z1890 101),Z3489,Z797⟩,⟨(R u21 Z1044 21),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3915,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1128 u118 118),(R u101 Z2307 101),Z3986⟩,⟨(R u79 Z331 79),(R Z1549 u126 126),Z2661,Z4088⟩,⟨(R u79 (R u76 Z543 76) 79),Z1770,(R u121 Z3039 121),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1959 37),Z3632,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z63 65),(R u20 Z1188 20),Z2387,Z4012⟩,⟨Z403,Z1592,(R u62 (R u54 Z2771 54) 62),(R Z4113 u63 63)⟩,⟨Z618,Z1810,Z3300,Z618⟩,⟨Z928,Z2029,Z3694,Z928⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58) u154 154),(R u121 Z2516 121),Z4050⟩,⟨Z477,(R u92 Z1643 92),(R u120 Z2894 120),Z4136⟩,⟨(R u79 Z762 79),Z1854,Z3412,(R u79 Z762 79)⟩,⟨(R Z984 u84 84),(R u120 Z2057 120),Z3901,(R Z984 u84 84)⟩⟩,⟨⟨(R u76 Z182 76),(R u92 (R u76 Z1426 76) 92),(R (R Z2619 u59 59) u179 179),Z4069⟩,⟨(R u76 Z499 76),Z1732,(R u121 Z2942 121),(R u76 Z499 76)⟩,⟨(R u79 (R u76 Z804 76) 79),(R u101 Z1895 101),Z3500,(R u79 (R u76 Z804 76) 79)⟩,⟨(R u85 Z1061 85),(R Z2166 u108 108),Z3945,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1133 21),Z2356,Z3991⟩,⟨(R u79 Z344 79),Z1558,(R u120 Z2674 120),Z4094⟩,⟨(R u76 Z547 76),Z1782,(R u92 Z3087 92),(R u76 Z547 76)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1971 37),Z3641,(R u85 (R u65 Z873 65) 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u20 Z1199 20),(R (R (R Z2457 u44 44) u46 46) u176 176),Z4035⟩,⟨(R u1 Z408 1),(R u79 Z1598 79),(R u120 Z2837 120),Z4117⟩,⟨(R u79 Z648 79),Z1817,Z3317,(R u79 Z648 79)⟩,⟨(R Z933 u84 84),(R u120 Z2043 120),Z3816,(R Z933 u84 84)⟩⟩,⟨⟨(R u65 Z129 65),(R u92 Z1328 92),(R (R (R Z2565 u49 49) u58 58) u178 178),Z4054⟩,⟨(R Z481 u12 12),Z1659,(R u120 (R Z2907 u118 118) 120),Z4143⟩,⟨(R (R u79 Z773 79) u111 111),(R Z1868 u108 108),Z3420,(R (R u79 Z773 79) u111 111)⟩,⟨(R u20 Z992 20),(R u121 Z2100 121),Z3905,(R u20 Z992 20)⟩⟩,⟨⟨(R Z270 u5 5),(R u92 (R u76 Z1436 76) 92),Z2642,Z4074⟩,⟨Z503,Z1750,(R u121 Z2974 121),Z503⟩,⟨(R u79 (R u76 Z808 76) 79),Z1905,Z3521,(R u79 (R u76 Z808 76) 79)⟩,⟨(R u85 Z1069 85),Z2170,Z3949,(R u85 Z1069 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u54 (R u21 Z1080 21) 54),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3954⟩,⟨Z287,(R Z1496 u125 125),Z2647,Z4081⟩,⟨Z528,Z1755,(R u121 Z2982 121),Z528⟩,⟨(R u76 Z814 76),(R u101 Z1932 101),Z3606,(R u76 Z814 76)⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1166 85),Z2370,Z3998⟩,⟨(R Z377 u136 136),Z1583,(R u120 Z2684 120),Z4103⟩,⟨(R u79 Z556 79),Z1796,(R (R Z3260 u111 111) u125 125),(R u79 Z556 79)⟩,⟨(R u20 Z897 20),(R u101 Z1997 101),Z3661,(R u20 Z897 20)⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1224 120),Z2476,Z4040⟩,⟨(R u65 Z450 65),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2849,Z4125⟩,⟨Z671,(R (R Z1839 u44 44) u164 164),Z3323,Z671⟩,⟨(R u20 Z944 20),Z2048,Z3823,(R u20 Z944 20)⟩⟩,⟨⟨(R u20 Z157 20),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),Z2591,Z4060⟩,⟨(R u76 Z489 76),(R u101 (R u65 Z1703 65) 101),(R u121 Z2930 121),(R Z4153 u63 63)⟩,⟨Z791,(R u37 Z1878 37),Z3471,Z791⟩,⟨(R (R (R u20 Z1013 20) u28 28) u148 148),(R (R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58) u170 170),Z3910,(R (R (R u20 Z1013 20) u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1107 85),(R Z2220 u108 108),Z3983⟩,⟨Z293,Z1540,Z2655,Z4085⟩,⟨(R u79 (R u76 Z539 76) 79),Z1760,(R u121 Z3036 121),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z820 76),(R u101 Z1938 101),Z3611,(R u76 Z820 76)⟩⟩,⟨⟨(R u1 Z45 1),Z1180,(R Z2379 u126 126),Z4004⟩,⟨Z397,Z1588,(R u101 (R u85 Z2742 85) 101),Z4107⟩,⟨(R u92 (R u76 Z599 76) 92),Z1801,Z3296,(R u92 (R u76 Z599 76) 92)⟩,⟨Z908,Z2016,Z3668,Z908⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1271 121),(R Z2485 u111 111),Z4045⟩,⟨Z466,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2858,(R Z4132 u63 63)⟩,⟨Z720,(R (R Z1844 u44 44) u164 164),Z3351,Z720⟩,⟨Z962,(R u120 Z2053 120),Z3868,Z962⟩⟩,⟨⟨(R u76 Z176 76),Z1384,(R (R (R Z2615 u49 49) u59 59) u179 179),Z4066⟩,⟨(R u76 Z496 76),Z1726,(R u121 Z2936 121),(R u76 Z496 76)⟩,⟨(R (R Z798 u12 12) u15 15),(R u101 Z1891 101),Z3491,(R (R Z798 u12 12) u15 15)⟩,⟨(R u21 Z1049 21),Z2161,(R Z3917 u63 63),(R u21 Z1049 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1129,(R u101 Z2311 101),Z3987⟩,⟨(R u79 Z334 79),(R Z1550 u126 126),(R u20 Z2662 20),Z4089⟩,⟨(R u79 (R u76 Z544 76) 79),Z1773,(R u121 Z3040 121),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1960 37),Z3633,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z64 65),(R u20 Z1193 20),(R (R (R Z2406 u15 15) u45 45) u63 63),(R Z4015 u63 63)⟩,⟨Z404,(R u79 Z1595 79),(R (R u54 (R Z2776 u53 53) 54) u56 56),Z4114⟩,⟨(R (R (R (R Z644 u5 5) u15 15) u29 29) u45 45),Z1811,(R u120 Z3307 120),(R (R (R (R Z644 u5 5) u15 15) u29 29) u45 45)⟩,⟨Z929,(R Z2034 u56 56),Z3752,Z929⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58) u154 154),Z2537,Z4051⟩,⟨Z478,(R u92 Z1649 92),(R u120 Z2902 120),Z4138⟩,⟨(R u79 Z764 79),Z1857,Z3415,(R u79 Z764 79)⟩,⟨(R Z985 u84 84),Z2059,Z3902,(R Z985 u84 84)⟩⟩,⟨⟨(R u76 Z185 76),(R u92 (R u76 Z1430 76) 92),(R (R (R Z2620 u49 49) u59 59) u179 179),Z4070⟩,⟨(R u76 Z500 76),Z1735,(R u121 Z2943 121),(R u76 Z500 76)⟩,⟨(R u79 Z805 79),(R u101 Z1896 101),Z3505,(R u79 Z805 79)⟩,⟨(R u85 Z1062 85),(R Z2167 u108 108),Z3946,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1140 21),Z2359,Z3992⟩,⟨(R u79 Z346 79),(R (R Z1575 u29 29) u63 63),Z2675,Z4097⟩,⟨(R u76 Z548 76),Z1784,(R u92 Z3096 92),(R u76 Z548 76)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1985 101),Z3644,(R u85 (R u65 Z875 65) 85)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1206 u56 56),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z4036⟩,⟨(R u65 Z434 65),(R u79 Z1599 79),(R u120 Z2838 120),Z4119⟩,⟨(R u79 Z656 79),Z1818,Z3318,(R u79 Z656 79)⟩,⟨Z936,Z2044,Z3817,Z936⟩⟩,⟨⟨(R u65 Z130 65),Z1339,Z2583,Z4055⟩,⟨(R Z482 u12 12),(R u37 (R u1 Z1666 1) 37),(R u120 (R Z2908 u118 118) 120),Z4145⟩,⟨(R (R u79 Z774 79) u111 111),(R Z1869 u108 108),Z3424,(R (R u79 Z774 79) u111 111)⟩,⟨(R u20 Z993 20),(R u121 Z2102 121),Z3906,(R u20 Z993 20)⟩⟩,⟨⟨(R Z272 u5 5),(R u92 (R u76 Z1439 76) 92),Z2643,Z4076⟩,⟨Z504,Z1751,(R u121 Z2975 121),Z504⟩,⟨(R u79 (R u76 Z809 76) 79),(R u37 Z1906 37),Z3522,(R u79 (R u76 Z809 76) 79)⟩,⟨(R u85 Z1073 85),Z2188,Z3950,(R u85 Z1073 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
