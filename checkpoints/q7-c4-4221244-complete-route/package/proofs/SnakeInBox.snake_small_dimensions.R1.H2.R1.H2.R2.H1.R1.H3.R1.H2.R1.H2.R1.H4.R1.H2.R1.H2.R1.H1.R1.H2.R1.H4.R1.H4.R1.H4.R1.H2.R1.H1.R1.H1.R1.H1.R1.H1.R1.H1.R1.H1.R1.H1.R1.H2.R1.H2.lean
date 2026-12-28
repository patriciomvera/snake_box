import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2076024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117657408552976) (lf 57349) (lf 57349)) (lf 8560081976655523119240) (lf 468418346611146760) (lf 132507057823917)) (node (node (lf 92919001391241) (lf 125356540198966) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446953) (lf 101553901283135817486237712) (lf 2056403)) (node (lf 10256632912558071889926) (lf 4228358203) (lf 14698569883) (lf 141304224686273)) (node (lf 106113677861009) (lf 12819325111) (lf 1892455) (lf 3211583))) (node (node (node (lf 13221568645) (lf 131951596797976) (lf 13221568645) (lf 13221568645)) (lf 7315234853) (lf 1794253) (lf 16175194343)) (node (node (lf 918828892453707908) (lf 138551887888456) (lf 918828892453707908) (lf 918828892453707908)) (lf 8855301943827497320616) (lf 132505178546321) (lf 2023639)) (node (lf 17593863946248) (lf 1548349) (lf 1576312102422495310) (lf 3293449)) (node (lf 125905424130181) (lf 5167980613) (lf 9076870068535266164902) (lf 3342663))) (node (node (node (lf 11208351879) (lf 1490998) (lf 11208351879) (lf 11208351879)) (lf 7449485359) (lf 8707854109071898083468) (lf 508967238281003056)) (node (lf 7674638256168252850316) (lf 4094074917) (lf 1761367) (lf 2072701)) (node (lf 4093878299) (lf 95509714830349899919622172) (lf 141302345490649) (lf 3211553)) (node (lf 10846928735012546469894) (lf 43435608825863) (lf 57731139051561) (lf 3318163))) (node (node (node (lf 40134926016521) (lf 126455112319016) (lf 40134926016521) (lf 40134926016521)) (lf 16040583343) (lf 13893165199) (lf 1007715)) (node (lf 237593) (lf 16577388711) (lf 123709622509721) (lf 17248936159)) (node (lf 53330676293661) (lf 7084401006900703232156) (lf 59930162520133) (lf 3244331)) (node (lf 26940786663433) (lf 127008023109831) (lf 1049465172316979368) (lf 3309935)))) (node (node (node (node (lf 1204357) (lf 138548129792016) (lf 1204357) (lf 1204357)) (lf 163831125229612) (lf 119310502125705) (lf 139104127590605)) (node (node (lf 7379454317793297612932) (lf 109964048269376) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 97318524493969) (lf 114912858284177) (lf 1728691)) (node (lf 118207768879251) (lf 4228341787) (lf 123709890977949) (lf 3162371)) (node (lf 1351717) (lf 35738356260913) (lf 61029808136231) (lf 3326271))) (node (node (node (lf 882795696314450053) (lf 98966515908636) (lf 882795696314450053) (lf 882795696314450053)) (lf 11879686309) (lf 5436448837) (lf 16175194287)) (node (node (lf 113811198713999) (lf 131955757547606) (lf 113811198713999) (lf 113811198713999)) (lf 3959873587) (lf 1728595) (lf 16577650871)) (node (lf 972865490711134344) (lf 68723570860085) (lf 15101321431) (lf 3244303)) (node (lf 125906229436549) (lf 6778626117) (lf 7047274597) (lf 3293515))) (node (node (node (lf 13356032135) (lf 1835104) (lf 13356032135) (lf 13356032135)) (lf 4228243471) (lf 7449747535) (lf 132507192107217)) (node (lf 417811) (lf 1499191) (lf 531472590289027094) (lf 8389607484)) (node (lf 103914654638235) (lf 103916399665309) (lf 9445746397716005191888) (lf 3195173)) (node (lf 127005875314855) (lf 56630687948871) (lf 7047028777) (lf 3228003))) (node (node (node (lf 79791760605864921497911300) (lf 105565196386356) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737416622121) (lf 1712209) (lf 811059)) (node (lf 237573) (lf 12282405033) (lf 123159866687640) (lf 1153058960071049406)) (node (lf 53330676293649) (lf 9298023808193998979228) (lf 59930162274341) (lf 3178801)) (node (lf 216195324652584968) (lf 1035945575462789254) (lf 68727060930661) (lf 3195259)))) (node (node (node (node (lf 73733) (lf 98966247473176) (lf 73733) (lf 73733)) (lf 12483674284) (lf 8560262138234951729288) (lf 1135039063399170220)) (node (node (lf 9887797121271134789636) (lf 126456722931776) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 132503030849681) (lf 123709085556937) (lf 16443547829)) (node (lf 118209782145159) (lf 12819341499) (lf 139103322218653) (lf 3252619)) (node (lf 55528088969221) (lf 292768064666468384) (lf 4353927054535982366758) (lf 3227973))) (node (node (node (lf 4764803079) (lf 117658213859356) (lf 4764803079) (lf 4764803079)) (lf 11611185293) (lf 14027432133) (lf 131407143362735)) (node (node (lf 2951623176328392572936) (lf 131956428636256) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12550840499) (lf 6107619411) (lf 8255135803)) (node (lf 120407060603027) (lf 68723839311925) (lf 1008928926708973774) (lf 3293461)) (node (lf 30239724216359) (lf 112713432342661) (lf 62129454243881) (lf 3260753))) (node (node (node (lf 22541666164743) (lf 2064508) (lf 22541666164743) (lf 22541666164743)) (lf 11879702695) (lf 7449862223) (lf 9445818464107210014896)) (node (lf 14161207443) (lf 34638307581975) (lf 122609976533143) (lf 139104127525053)) (node (lf 8117414157133615939724) (lf 106115557138589) (lf 9445746397715736690848) (lf 3326245)) (node (lf 127005875298439) (lf 12027736546106405347334) (lf 128108608659625) (lf 3342697))) (node (node (node (lf 110510650499207) (lf 125356405981236) (lf 110510650499207) (lf 110510650499207)) (lf 62126769446959) (lf 53331750395977) (lf 2056437)) (node (lf 1237015) (lf 12282306713) (lf 8255168603) (lf 1126035162746568894)) (node (lf 10625756967207516209168) (lf 11732417495893935570990) (lf 486445941139210276) (lf 3227955)) (node (lf 468400752277356552) (lf 57729259987013) (lf 68727060930605) (lf 83572547584016)))) (node (node (node (node (lf 565253) (lf 117657945423896) (lf 565253) (lf 565253)) (lf 3288702989) (lf 745549) (lf 62129856897071)) (node (node (lf 112710479126669) (lf 123158724870216) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607917) (lf 123709085556881) (lf 7986798679)) (node (lf 2214797335) (lf 12819325083) (lf 1826911) (lf 3350935)) (node (lf 10773348927599370608644) (lf 35738154827808) (lf 131407143297191) (lf 3211591))) (node (node (node (lf 9597689991) (lf 131951865233436) (lf 9597689991) (lf 9597689991)) (lf 8707709976289488437388) (lf 15906480325) (lf 62129856946225)) (node (node (lf 97317584773257) (lf 138553766936676) (lf 97317584773257) (lf 97317584773257)) (lf 12550824083) (lf 14698569875) (lf 16980598971)) (node (lf 119859250946194) (lf 68723570810925) (lf 53332622835744) (lf 3326231)) (node (lf 56628540153895) (lf 125358017388676) (lf 62129454227529) (lf 3211615))) (node (node (node (lf 40133852209157) (lf 109962437656616) (lf 40133852209157) (lf 40133852209157)) (lf 12819226791) (lf 16040730831) (lf 9445818463007429755056)) (node (lf 3557007379) (lf 531454995955236886) (lf 9076770979996205891734) (lf 9445872513899808129212)) (node (lf 35736342732825) (lf 103915996946589) (lf 194620404039779) (lf 3309863)) (node (lf 1384489) (lf 113812943986823) (lf 132506789388489) (lf 3342701))) (node (node (node (lf 92918464454789) (lf 105565330604086) (lf 92918464454789) (lf 92918464454789)) (lf 62125695672361) (lf 62127843385361) (lf 2023651)) (node (lf 47830433718279) (lf 12953395353) (lf 14967087323) (lf 17248952545)) (node (lf 123705863938201) (lf 1432179320012849198) (lf 8707908163813707907236) (lf 3244349)) (node (lf 97318121808009) (lf 44535120437257) (lf 13429788193594314162220) (lf 98965710602256))))) (node (node (node (node (node (lf 155655) (lf 125353990062096) (lf 155655) (lf 155655)) (lf 385069) (lf 114912455614661) (lf 139104396091597)) (node (node (lf 110511187435657) (lf 126456051843126) (lf 110511187435657) (lf 110511187435657)) (lf 62125695639569) (lf 101553901350691461298487312) (lf 2056371)) (node (lf 10256777027746147745798) (lf 4094124083) (lf 16846119067) (lf 141304224555201)) (node (lf 123705863905425) (lf 12819292335) (lf 57731273252903) (lf 3244351))) (node (node (node (lf 11074117765) (lf 138548666662936) (lf 11074117765) (lf 11074117765)) (lf 4094009357) (lf 1794255) (lf 132507192058063)) (node (node (lf 1216014783430647814) (lf 123159664394326) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1466419) (lf 132506252353681) (lf 2023607)) (node (lf 10805780631) (lf 35738222026805) (lf 123710025195735) (lf 3178765)) (node (lf 99517413499013) (lf 55530505183301) (lf 9076870067985174806694) (lf 3162443))) (node (node (node (lf 13355835527) (lf 1572928) (lf 13355835527) (lf 13355835527)) (lf 4228243495) (lf 1695823) (lf 4169459615997977296944)) (node (lf 7674638256168252850312) (lf 32988906012708) (lf 52232641372183) (lf 68727732019261)) (node (lf 4093911069) (lf 95509714816837451367415836) (lf 141302345474265) (lf 3244321)) (node (lf 10847144907794660253702) (lf 56630687899719) (lf 7584161865) (lf 3342687))) (node (node (node (lf 40134926082057) (lf 131952670539816) (lf 40134926082057) (lf 40134926082057)) (lf 16040452239) (lf 16040845519) (lf 1007699)) (node (lf 204805) (lf 105015642742935) (lf 119311441666201) (lf 17248805055)) (node (lf 35736342700049) (lf 9298023808194401697964) (lf 59930162520101) (lf 3260715)) (node (lf 57727649128487) (lf 127008023044231) (lf 1080992019110232232) (lf 3342703)))) (node (node (node (node (lf 1204359) (lf 85772107743256) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 8560262142083443769540) (lf 139104127590573)) (node (node (lf 7379454317793767399558) (lf 117660629778496) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 132503030849705) (lf 132506252353743) (lf 9224480056518695862450)) (node (lf 118207768879239) (lf 8254906427) (lf 139103053766813) (lf 3187075)) (node (lf 29140078370853) (lf 35738356260897) (lf 4353927054535982596166) (lf 3350935))) (node (node (node (lf 1105927) (lf 100066027552796) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 7315529805) (lf 132507191861423)) (node (node (lf 95667176464518) (lf 138552827412566) (lf 95667176464518) (lf 95667176464518)) (lf 3691405331) (lf 712787) (lf 2056315)) (node (lf 1269787) (lf 68723570860061) (lf 15101321423) (lf 3178773)) (node (lf 810742502202318980) (lf 6778560517) (lf 57731273498697) (lf 3342667))) (node (node (node (lf 7305658333200028598407) (lf 1867876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449600047) (lf 6375989319) (lf 132507192107185)) (node (lf 679955) (lf 34638307680295) (lf 119311441649815) (lf 68727664902204)) (node (lf 846764701413228684) (lf 139100906021045) (lf 8302034753247350751392) (lf 3227941)) (node (lf 127004935774343) (lf 56630151012359) (lf 108807456308923179341512744) (lf 3309923))) (node (node (node (lf 79791760605869319544422404) (lf 109963242962996) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 26941189333009) (lf 53331750412361) (lf 679987)) (node (lf 434205) (lf 12282405017) (lf 119311374549144) (lf 1153058960070918334)) (node (lf 10625612834976674545680) (lf 1564735) (lf 486445941139456068) (lf 3211569)) (node (lf 468400752277372964) (lf 1035945575865442438) (lf 62129722662989) (lf 3219847)))) (node (node (node (node (lf 2483101701) (lf 100065759117336) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 8560262142083443769480) (lf 1135037413527748780)) (node (node (lf 86321394720901) (lf 131954281152576) (lf 86321394720901) (lf 86321394720901)) (lf 97318390276241) (lf 132505178579145) (lf 974951)) (node (lf 819738705199775878) (lf 12685107355) (lf 139103053652125) (lf 3260675)) (node (lf 55528894341157) (lf 35738289143856) (lf 131407277777095) (lf 3293509))) (node (node (node (lf 2617434119) (lf 123155772080156) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 14832771277) (lf 16040714415)) (node (node (lf 2951695233922430500872) (lf 138553498501216) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 12148170899) (lf 5839151123) (lf 1702428837122097210)) (node (lf 120409073885339) (lf 35738221912093) (lf 1843297) (lf 3326229)) (node (lf 25841275035655) (lf 125907571875973) (lf 7047274569) (lf 3293521))) (node (node (node (lf 40133852209159) (lf 98967321215016) (lf 40133852209159) (lf 40133852209159)) (lf 12819243183) (lf 6375989263) (lf 8892402629997261095088)) (node (lf 14161240211) (lf 279253416822489110) (lf 9076798002144061571270) (lf 9445872513900345131228)) (node (lf 990895282651873420) (lf 139101174472885) (lf 9445746396616225063072) (lf 3211559)) (node (lf 819750800968704134) (lf 12027736550504854511622) (lf 132506789404873) (lf 3178861))) (node (node (node (lf 92919001325703) (lf 126455917625396) (lf 92919001325703) (lf 92919001325703)) (lf 62125695688721) (lf 62128917192781) (lf 2007267)) (node (lf 30238247673875) (lf 12953493673) (lf 6376087579) (lf 17249050865)) (node (lf 10625756967207516176400) (lf 1432179870104240182) (lf 130307766132933) (lf 3277107)) (node (lf 97318121824421) (lf 40136939708425) (lf 68726792429645) (lf 85771570872336)))) (node (node (node (node (lf 4630814725) (lf 123155503644696) (lf 4630814725) (lf 4630814725)) (lf 7315267629) (lf 745551) (lf 1648379043718676558)) (node (node (lf 112710479093893) (lf 125357748158536) (lf 112710479093893) (lf 112710479093893)) (lf 132503030833297) (lf 132505178579089) (lf 7986798647)) (node (lf 1677910025) (lf 16845889723) (lf 53332690034775) (lf 3178761)) (node (lf 99517413531813) (lf 12953575585) (lf 9076870068535266394310) (lf 3227975))) (node (node (node (lf 10134560903) (lf 138548935098396) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 13758931085) (lf 62129856716849)) (node (node (lf 6493974569610265067656) (lf 131956831289446) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1482805) (lf 119861130453138) (lf 2056411)) (node (lf 1286173) (lf 68723570810909) (lf 6510329888) (lf 3244315)) (node (lf 56627600613383) (lf 1630279) (lf 62129454227497) (lf 3244383))) (node (node (node (lf 40134925950981) (lf 117659019165736) (lf 40134925950981) (lf 40134925950981)) (lf 11745419407) (lf 14027448463) (lf 1007735)) (node (lf 237587) (lf 531458844581478422) (lf 9076798002144061472918) (lf 9335178535360133824700)) (node (lf 53328528777241) (lf 139100905971885) (lf 15504023779) (lf 3326247)) (node (lf 26940786663461) (lf 127008023060679) (lf 132506789388457) (lf 3211631))) (node (node (node (lf 110510650499205) (lf 109963377180726) (lf 110510650499205) (lf 110510650499205)) (lf 35737416605713) (lf 62128917192721) (lf 2023635)) (node (lf 47832447000599) (lf 105565331554472) (lf 14832853147) (lf 17248952513)) (node (lf 106113677893777) (lf 12953575611) (lf 9003056068993060733092) (lf 3277117)) (node (lf 11342749833) (lf 468418346611163204) (lf 13429788191944442740780) (lf 100065222246416))))) (node (node (node (node (node (lf 141838207991812) (lf 126453501706256) (lf 141838207991812) (lf 141838207991812)) (lf 483373) (lf 119311039013063) (lf 139104396091565)) (node (node (lf 110512261177481) (lf 131953610063926) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446929) (lf 123709085573321) (lf 1859795)) (node (lf 10256777044238822162438) (lf 8254890043) (lf 9224371956933029675162) (lf 141303419248833)) (node (lf 123708011454617) (lf 864796144299327662) (lf 61029808365639) (lf 3277119))) (node (node (node (lf 13221601413) (lf 1277980) (lf 13221601413) (lf 13221601413)) (lf 7315365933) (lf 14631420108) (lf 132507192058031)) (node (node (lf 96216999387271) (lf 125358687682646) (lf 96216999387271) (lf 96216999387271)) (lf 3691421747) (lf 8855446076609906966728) (lf 16577781975)) (node (lf 10268893321) (lf 35738222026781) (lf 15101321435) (lf 3244301)) (node (lf 125906229502117) (lf 6778593349) (lf 1908841) (lf 3195211))) (node (node (node (lf 11208417415) (lf 1638472) (lf 11208417415) (lf 11208417415)) (lf 3154436111) (lf 5436465223) (lf 508967238012370992)) (node (lf 7674638256168252833928) (lf 12685058213) (lf 531476438915366982) (lf 8389607532)) (node (lf 4093878285) (lf 95509714830349899516968988) (lf 141302345474257) (lf 3293473)) (node (lf 10847144912193109417990) (lf 47833655336967) (lf 7584161833) (lf 3162467))) (node (node (node (lf 79790579942186610048679940) (lf 138549740404776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8781505959783715618958) (lf 16040714383) (lf 1007667)) (node (lf 434201) (lf 9076653868811560468630) (lf 123709622395033) (lf 16040845503)) (node (lf 53328528744465) (lf 9298023808194401697948) (lf 55531981545509) (lf 3309867)) (node (lf 26940786647049) (lf 963883583378350214) (lf 1080992018976014504) (lf 3252619)))) (node (node (node (node (lf 9798992004) (lf 1245208) (lf 9798992004) (lf 9798992004)) (lf 1532077) (lf 7969930299079227113608) (lf 130307497500845)) (node (node (lf 7379454317793767399556) (lf 123158187999296) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 106114751783057) (lf 123709085573265) (lf 16980549861)) (node (lf 118209782161559) (lf 8254873627) (lf 139103322218701) (lf 3195139)) (node (lf 55528357437477) (lf 35738356162593) (lf 4353927054535982596134) (lf 3178821))) (node (node (node (lf 1543577607) (lf 105563585773596) (lf 1543577607) (lf 1543577607)) (lf 15906250925) (lf 7315497029) (lf 16040911055)) (node (node (lf 113261375774854) (lf 125359358771296) (lf 113261375774854) (lf 113261375774854)) (lf 11289668611578937106450) (lf 745555) (lf 8389615707)) (node (lf 1270064574820999186) (lf 35738221977645) (lf 14967070935) (lf 3227925)) (node (lf 1026915284316102788) (lf 11953940561512800755716) (lf 57731273498665) (lf 3211601))) (node (node (node (lf 1122313) (lf 1884262) (lf 1122313) (lf 1122313)) (lf 7449468943) (lf 7449731143) (lf 132507057856721)) (node (lf 3422740499) (lf 34638307680279) (lf 122609976631447) (lf 8389492796)) (node (lf 990879889489084556) (lf 139100906021021) (lf 9445746397716005191840) (lf 3260709)) (node (lf 100617059360903) (lf 56630687883271) (lf 132506789404901) (lf 3342691))) (node (node (node (lf 84122371432583) (lf 117659824472116) (lf 84122371432583) (lf 84122371432583)) (lf 62125695688745) (lf 62127843434569) (lf 549504032302579762)) (node (lf 434181) (lf 12953510057) (lf 123159866572952) (lf 1153058959534047422)) (node (lf 10625756950164750401552) (lf 35738356244535) (lf 486445941139456036) (lf 3244337)) (node (lf 468396903785332744) (lf 1646665) (lf 62129722662957) (lf 3309947)))) (node (node (node (node (lf 4630585349) (lf 105563317338136) (lf 4630585349) (lf 4630585349)) (lf 3288703013) (lf 8560262142083443753096) (lf 1957999)) (node (node (lf 95117487743109) (lf 138551351017536) (lf 95117487743109) (lf 95117487743109)) (lf 132503030833321) (lf 114912724066449) (lf 974935)) (node (lf 963870385950048390) (lf 16845873339) (lf 1008927827197264028) (lf 3293443)) (node (lf 10773132750418941878276) (lf 35738289143840) (lf 131407277777063) (lf 3342661))) (node (node (node (lf 4764917767) (lf 125354795368476) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 15906513101) (lf 1080995317645164718)) (node (node (lf 2951695242168969052172) (lf 126459138850916) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 12550856883) (lf 14698602707) (lf 2072827)) (node (lf 102265051635858) (lf 68723839311917) (lf 53332689952801) (lf 3211543)) (node (lf 56628003282983) (lf 125907840311429) (lf 7047274537) (lf 3342673))) (node (node (node (lf 40134925950983) (lf 100066832859176) (lf 40134925950983) (lf 40134925950983)) (lf 11879702671) (lf 14027448519) (lf 9445818464107209818288)) (node (lf 945853788618670227) (lf 531458844581576742) (lf 8191327264458147414166) (lf 9445872513900345131196)) (node (lf 990895282853224588) (lf 139101174472877) (lf 1859683) (lf 3227943)) (node (lf 1035923583082487942) (lf 118211393167559) (lf 132506789404841) (lf 3244397))) (node (node (node (lf 110511187370119) (lf 131953475846196) (lf 110511187370119) (lf 110511187370119)) (lf 35737416605737) (lf 62128917192777) (lf 2007251)) (node (lf 47830433718291) (lf 12953493657) (lf 8255135771) (lf 17249050849)) (node (lf 88521223381137) (lf 1432179870104240174) (lf 9003074085041039229124) (lf 3309875)) (node (lf 11879653543) (lf 44535120453641) (lf 68726792429613) (lf 1179664)))) (node (node (node (node (lf 9463472261) (lf 125354526933016) (lf 9463472261) (lf 9463472261)) (lf 4094009381) (lf 181425459019852) (lf 1648379043718479918)) (node (node (lf 112711552966797) (lf 126457259802696) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607913) (lf 132506252353737) (lf 7986667575)) (node (lf 18143619768329) (lf 16845856923) (lf 53332690001999) (lf 3211529)) (node (lf 125905692598437) (lf 9445602264933595480224) (lf 9076870068535266394278) (lf 3260743))) (node (node (node (lf 11208302727) (lf 1376296) (lf 11208302727) (lf 11208302727)) (lf 3288719399) (lf 15906611405) (lf 62129722499121)) (node (node (lf 7674566190327676371080) (lf 138553901154406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094074931) (lf 680005) (lf 2056379)) (node (lf 2214830107) (lf 68723570745373) (lf 53332622835744) (lf 3277083)) (node (lf 56628540203047) (lf 47834058006599) (lf 7047258185) (lf 3277151))) (node (node (node (lf 22541666230281) (lf 123156577386536) (lf 22541666230281) (lf 22541666230281)) (lf 16040452263) (lf 14966972615) (lf 974931)) (node (lf 434195) (lf 12819292327) (lf 9076798001593970114710) (lf 9445872510601273245884)) (node (lf 35736342732817) (lf 139100905971869) (lf 15436906723) (lf 3162411)) (node (lf 22542605918217) (lf 118210990497927) (lf 128108474212521) (lf 3244399))) (node (node (node (lf 92919001325701) (lf 117659958689846) (lf 92919001325701) (lf 92919001325701)) (lf 62126769446957) (lf 101553901350691461298487368) (lf 2023603)) (node (lf 47832446984211) (lf 100067639099544) (lf 14967070931) (lf 17248821441)) (node (lf 123705863938193) (lf 12953575607) (lf 9003074083391570215076) (lf 3309885)) (node (lf 15637749925) (lf 468414498119122952) (lf 139104396091621) (lf 105562780467216))))) (node (node (node (node (node (lf 1106053) (lf 131951059927056) (lf 1106053) (lf 1106053)) (lf 483375) (lf 114912455614601) (lf 132507057627309)) (node (node (lf 110512261243017) (lf 138550679928886) (lf 110512261243017) (lf 110512261243017)) (lf 91882494649641645491191824) (lf 132505178595529) (lf 1859763)) (node (lf 100615582834835) (lf 4228341811) (lf 139103322218715) (lf 1157563658807279808)) (node (lf 864779649611399312) (lf 1581121) (lf 56631493189671) (lf 3309887))) (node (node (node (lf 13221798021) (lf 92369446043676) (lf 13221798021) (lf 13221798021)) (lf 3984766962290204639244) (lf 1679437) (lf 16175194319)) (node (node (lf 113809185431687) (lf 126458199326806) (lf 113809185431687) (lf 113809185431687)) (lf 3959857203) (lf 8855378520966094717072) (lf 16577781943)) (node (lf 14563877015) (lf 68723839311931) (lf 123710025162959) (lf 3211535)) (node (lf 125905692565637) (lf 4899512325) (lf 62129454243941) (lf 3244363))) (node (node (node (lf 13355901063) (lf 1753174) (lf 13355901063) (lf 13355901063)) (lf 7449468967) (lf 6376005711) (lf 508966138500743216)) (node (lf 188435) (lf 1098981675319574692) (lf 531476438915366934) (lf 68727664902204)) (node (lf 270233571774644236) (lf 139101174472891) (lf 141302345441489) (lf 3178789)) (node (lf 127005338443943) (lf 56629748359175) (lf 62129453998121) (lf 3195235))) (node (node (node (lf 79791760533807327459983364) (lf 100067638165556) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1450033) (lf 8781650092566125265038) (lf 811091)) (node (lf 3557007365) (lf 12953510069) (lf 123159866687688) (lf 1153058960071049438)) (node (lf 53330676293657) (lf 9298023808194401632412) (lf 59930430971973) (lf 3326251)) (node (lf 57727112224777) (lf 1035941177416278150) (lf 1941613) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 92369177608216) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 8560226109437932765320) (lf 1080994217999302828)) (node (node (lf 9887797112474236461060) (lf 125357211287616) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 132504104607919) (lf 132505178595473) (lf 16980549813)) (node (lf 118209782145171) (lf 4501284810151336230938) (lf 123709890863261) (lf 3227907)) (node (lf 55528894308389) (lf 35738221944865) (lf 4353900032388126785574) (lf 3195205))) (node (node (node (lf 2617319431) (lf 109961632350236) (lf 2617319431) (lf 2617319431)) (lf 12684992677) (lf 5167947789) (lf 16040911023)) (node (node (lf 1771031555610981269512) (lf 126458870415456) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 12282405043) (lf 679955) (lf 8389615675)) (node (lf 1270064576834265106) (lf 35738221977629) (lf 14967038159) (lf 3277077)) (node (lf 1368103) (lf 125907840344261) (lf 7584161895) (lf 3244369))) (node (node (node (lf 22541129293831) (lf 1966192) (lf 22541129293831) (lf 22541129293831)) (lf 4058562945784431820814) (lf 5302181903) (lf 9445818464107210014928)) (node (lf 10403111059) (lf 30239992635415) (lf 118211661586583) (lf 139105067180221)) (node (lf 990895282853224602) (lf 106115557138605) (lf 9445746397716005126304) (lf 3309861)) (node (lf 127005875364007) (lf 12027664488512367419398) (lf 128108608659657) (lf 3228009))) (node (node (node (lf 92918464454791) (lf 123157382692916) (lf 92918464454791) (lf 92918464454791)) (lf 35737416622097) (lf 62128917192783) (lf 2023669)) (node (lf 10182836931263069306884) (lf 12953510041) (lf 1794139) (lf 1153056760510791870)) (node (lf 10625756967207516209176) (lf 35738356211759) (lf 468429893160960036) (lf 3309873)) (node (lf 468400752277372936) (lf 44535120453701) (lf 68727060930637) (lf 3342715)))) (node (node (node (node (lf 303109) (lf 109961363914776) (lf 303109) (lf 303109)) (lf 4094042157) (lf 647245) (lf 62129856897103)) (node (node (lf 95118293082253) (lf 117661166649416) (lf 95118293082253) (lf 95118293082253)) (lf 106114751766673) (lf 132506252353741) (lf 974903)) (node (lf 1253401) (lf 12819325107) (lf 1135028616763637916) (lf 3326211)) (node (lf 10773348923201055662084) (lf 35738289045536) (lf 128108608413863) (lf 3162439))) (node (node (node (lf 4765048839) (lf 126454307012636) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 14832738501) (lf 1974385)) (node (node (lf 88520417992841) (lf 131956697071716) (lf 88520417992841) (lf 88520417992841)) (lf 12282388627) (lf 14430134419) (lf 16980599003)) (node (lf 119859250954395) (lf 68723839311901) (lf 6510329936) (lf 3277079)) (node (lf 30239321546759) (lf 112163609419908) (lf 7584161893) (lf 3162463))) (node (node (node (lf 22541666164741) (lf 105564391079976) (lf 22541666164741) (lf 22541666164741)) (lf 16040468655) (lf 14966989007) (lf 9445818464106941382832)) (node (lf 204819) (lf 531458844581576726) (lf 9076798002144061571222) (lf 9445872513900345000124)) (node (lf 1318945) (lf 139101174472861) (lf 6913040483) (lf 3260711)) (node (lf 1035927981531652230) (lf 127007486189767) (lf 128108608430249) (lf 3309933))) (node (node (node (lf 84122371432581) (lf 138550545711156) (lf 84122371432581) (lf 84122371432581)) (lf 26941055115281) (lf 53331750363153) (lf 2056439)) (node (lf 30238247673863) (lf 12148088985) (lf 549490837693284378) (lf 17249050817)) (node (lf 106113677893785) (lf 1432179870104207406) (lf 9003074085041039229092) (lf 3178813)) (node (lf 11879653541) (lf 57729796874309) (lf 13429734148748914294828) (lf 92368640737296)))) (node (node (node (node (lf 11074084997) (lf 126454038577176) (lf 11074084997) (lf 11074084997)) (lf 3020201997) (lf 1695949) (lf 1648378493358686254)) (node (node (lf 918828891648401540) (lf 131954818023496) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030800529) (lf 123709085524113) (lf 2023655)) (node (lf 2214797321) (lf 9224227824150620029082) (lf 1576312652513886286) (lf 3227913)) (node (lf 125906229469349) (lf 1613893) (lf 9076843046387410583718) (lf 3293511))) (node (node (node (lf 13355786375) (lf 1474612) (lf 13355786375) (lf 13355786375)) (lf 4228259887) (lf 15906480269) (lf 508967238281003088)) (node (node (lf 7674638247921714299016) (lf 138554572243056) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3557187621) (lf 671812) (lf 16846119099)) (node (lf 1946378253) (lf 95507501207548606221221916) (lf 6510215200) (lf 3178785)) (node (lf 56628540137479) (lf 56630151028807) (lf 7047258153) (lf 3293535))) (node (node (node (lf 40133852274697) (lf 125355600674856) (lf 40133852274697) (lf 40133852274697)) (lf 12819226767) (lf 16040714439) (lf 974899)) (node (lf 3557007385) (lf 12282290327) (lf 123709622509769) (lf 17249034479)) (node (lf 53328528777233) (lf 139100905906333) (lf 1876069) (lf 3195179)) (node (lf 57727112241189) (lf 127007083520135) (lf 132506789159081) (lf 3285391))) (node (node (node (lf 110511187370117) (lf 123157516910646) (lf 110511187370117) (lf 110511187370117)) (lf 35737416572945) (lf 101553310987325458780586000) (lf 2056419)) (node (lf 47832446984199) (lf 105565331456152) (lf 14967070875) (lf 141304224686305)) (node (lf 123708011454621) (lf 12953575599) (lf 9003074085041038983332) (lf 3162431)) (node (lf 15637815465) (lf 468418346611163144) (lf 132507057823949) (lf 109960827043856))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23061e4851d0989 0x230e44185af1109 0x12fa462c4ab098d 0x842463c6c50cc6) (w 0x103a1bdc37b06fe 0x1bf42a948c98bae 0x1b7433886d89197 0x1a8429784d28db3)) (q (w 0x163c33482d88dbb 0x15e4339857e919b 0x19f4343859c8af3 0x19ec34086e68aff) (w 0x5541898138919f 0x19ac26348d1829a 0xa9416b48d38cbe 0x235e35a86d291ab))) (q (q (w 0xb1a46cc6a109ad 0x19ec26d41fb83f6 0x149c1ea84d589aa 0x96416e81d689b7) (w 0x1d5e3ef875691b7 0x21d443b85fd10e1 0xbdc17a885691bb 0x23862ab858a91bf)) (q (w 0x238e35a86f70dad 0x1b5a472c7eb0f49 0x1a3c47148e78d6a 0x1bf42a648e986a6) (w 0x1ad41ad86d691d7 0x138c45148ed8dea 0x139444b48ef9132 0x12a477c8ef09c2)))) (q (q (q (w 0x199c2b7404b87ba 0x23ce1ed859e91e3 0xc3627a830d025d 0x205227ac3db09b1) (w 0x23d646f880f05e6 0x23de44484e51119 0x23e642284e51091 0x135247dc6b50da9)) (q (w 0x23fe29488fd87ba 0x22b2480c6f511cd 0x5dc41249038b52 0x241e39a8102920b) (w 0x242641682f9104d 0x916124824505a9 0x20ca485c49d0aa5 0x1b62486c82f09ca))) (q (q (w 0xbe4429490f8bfa 0x1ea246fc8df10d2 0x82420e87650f82 0x244e31482109223) (w 0x194248ac3dd0019 0xd4c36b49178c52 0x1c643b349198d1e 0x19a42b747678412)) (q (w 0xd7434786d69237 0x247e1b58396923b 0x248642d82f710d9 0x248e42982f110cd) (w 0x248c17b82eb10a9 0x104421884129247 0x1ce638c8738924b 0x144c493c6030db1))))) (q (q (q (q (w 0x20842db881c9253 0x24b61c082109257 0x21a2497c5e91039 0x2232498c86f030a) (w 0x2122499c17902ee 0x179c36c493582f2 0x23f629188fc926f 0x82249cc6b70a09)) (q (w 0x144448e47658eca 0x12e409885049277 0x42c084800c8263 0x1b3249fc847127b) (w 0x20c09449418bd2 0x251614283989287 0x7aa35fc6bf0d15 0x1ad437349478312))) (q (q (w 0x252e03087f09293 0x1d844a6c7e50e1d 0x8cc308494f800a 0x8424a8c5750af6) (w 0x1e9a4a9c34b06b6 0x253620e8005129a 0x1e9a4aac2a50585 0x18242ba49578fca)) (q (w 0x256e304857692b3 0x257615c86b90d15 0x2f24afc2a505a9 0xd7c10849618132) (w 0x1c6438b4963869a 0x1c6635d868a8e2f 0x259625f86670ad5 0x15d24b3c2b50d15)))) (q (q (q (w 0x7aa4b4c4bf073e 0x25b62dd896b831e 0x22224b7c6b70d15 0x13124b8c88f074a) (w 0x17a444249738d3a 0x12ac4b949759102 0x25de23a853e92e7 0x194422a86070849)) (q (w 0x8b432749798cae 0x193c309897b8cae 0x25fe35e821092fb 0x1b1a4c0c3310731) (w 0xe9425f49838be2 0x261e0708828930b 0x1b124c4c4690a7d 0x1c3c002498b8bce))) (q (q (w 0x17041fe470f8e22 0x263619086c88e23 0x263e44d85e9113d 0x1c4235fc4b50d7d) (w 0xe94438471180c6 0xe9443d499190d6 0x10b436249939102 0x265e0e38210932b)) (q (w 0x266623a85c707fd 0xe9c44d499b80c6 0x253c104499d8756 0x1d863b08208929f) (w 0x15aa4cfc66905a9 0x1e9c20e49a18cc2 0xd641a482108f4f 0x269633186c89347)))))) (q (q (q (q (q (w 0x16e41fd49a7897e 0x1a0c16349a9874a 0x26b630685769357 0x20ba4b6c28112d9) (w 0x3944c349af81c2 0x26c60498154930f 0x1fda4d9c2a3058d 0x15da4dac06300be)) (q (w 0x56c41649b78c16 0x1c2400249b982ce 0x3ec26447098e16 0x146429d470b8d3a) (w 0x26f61cf84be9377 0x1ba24dfc0f70241 0x197c16949c18d6a 0xa9416c42d385b6))) (q (q (w 0x8d418a836685b7 0x3c428c84d686cf 0x1994364465f8a76 0x21e40e488569387) (w 0x30c04c84a4938b 0x1322252c1750176 0x17a436249c78d3a 0x17c419c86c69393)) (q (w 0x107447287b89397 0x9fc1cc48e58a42 0x273e19d882c939b 0xda24e8c6630989) (w 0xe621b2c365041a 0x19421b4c33702b2 0x2b24e9c657086a 0x171c0f749d584b6)))) (q (q (q (w 0x18c0f749d780c6 0x276e070882a93b3 0x8424eec47907fd 0x149c26949df8c5e) (w 0x12d429184d293c3 0x43c25b84d893c7 0x14a437549e58d52 0x1ffa4f3c6a906fa)) (q (w 0x1e3a4f4c06300ba 0x199c2c7478f8fd6 0x27b62ad859c93d7 0x27be28684910aa5) (w 0x27c624585270aa1 0x27ce29185090a99 0x10024fac3bb0b45 0x27ac26449f788f2))) (q (q (w 0x27e62cc86f093d7 0x22724f3c6fd13cd 0x74a4fdc5c90b6a 0xb8e12c82e3008a) (w 0x13224fec5fd0da9 0x1c0c49d49ff8786 0x280e34a88c49403 0x167a502c5a30bc5)) (q (w 0x127432b4a078d3e 0x10fc0504a098bb2 0x1c5e38b80048143 0x1002505c52909a9) (w 0x11e43234a0d80c2 0x17142df88b6941f 0x284e24f80c29423 0x1632496c3831259))))) (q (q (q (q (w 0x14a446c4a158aae 0x285e30a86f091b3 0x2866140827f100d 0x163a50dc3150d15) (w 0x25fc3744a1d8aae 0xf402080ba943f 0x288e35189c09443 0x28961aa83470421)) (q (w 0x224a513c55b0b35 0x2732514c7fd0506 0x214441287f5066e 0x221c19b882a939b) (w 0x1bac314897e9457 0x255c3c84a2d8dde 0x17bc4abc3ad083a 0x19fc2be4a2f8bd2))) (q (q (w 0x1bb433b86ee9463 0x22841d288b88ddb 0x8c11881ac8ddf 0x275602089d48463) (w 0xd9a26dc4df09b5 0x1a3c47643678d9e 0x23fe26f88fe91db 0x26da4adc68d12b5)) (q (w 0x1a6446049b78d1a 0x1a6634c89fe9183 0x1238ac7150009 0x1c4c002470d8e1a) (w 0x1c4e3ae8208800b 0x8223aec75f0411 0x1dc415642098ec6 0x1d8e3b982ac8ebf)))) (q (q (q (w 0x1072156c7750559 0x1e9420e47718f46 0x1dd63d4841c8ee7 0x156220ec7ab0839) (w 0x1f342ac47a38f92 0x1ea63e385588f4b 0x15623d5c7cb0ab1 0x1fbc35945598f8a)) (q (w 0x1f1e3f486b28f8b 0x1dfa359c7ed0d65 0x1f9c3cb477f8fce 0x1ede3f387b68f2f) (w 0x1dc2389c7e70e25 0x1f9c2ac47718fce 0x1d263f587488ab3 0x1d72386c7eb0e19))) (q (q (w 0x1fac3b9475d8fd6 0x1ea63f587a88ee7 0x1c7a3e3c7eb0f8d 0x1f94396471f8fca) (w 0x1d2e3f2874a8e5b 0x1e423aac7e50ea9 0x1f943cd47918fca 0x1f263f287ce8f37)) (q (w 0x1e8a3afc7e50ebd 0x1f7c3a647a38fca 0x1e763ef879c8e9b 0x123d8c7df0f61) (w 0x1f7c10440058fbe 0x1c863e087208413 0x1d12398c7c10e61 0x1f043c947458f82))))))) (q (q (q (q (q (q (w 0x1e7e3e0879e8f27 0x1efa3d9c7c10f65 0x1f0438a47bf8f82 0x1dd63e087748e2b) (w 0x1d423c4c78b0f11 0x1e2c3ad47518f16 0x1cce3c587328eb7 0x1e2e36685e70af9)) (q (w 0x1f060c7891b0585 0x1f2e19783311075 0x1f362e485bf1135 0x176424e83b30829) (w 0x1f7e353859e8f9f 0xa541b047e58392 0x1b6436986590d72 0x1f9e2ed868d0bfa))) (q (q (w 0x1fa62ff84970c9d 0x14943f5c52b0849 0xa142f48a0e8fdb 0x12742ef84128fdf) (w 0x21ac1e188729237 0x28ce310865093ff 0x252437582610709 0xa141cb4a358d6a)) (q (w 0x21d42db8870946f 0x22042db88849473 0x212c2de88449477 0x16dc2e1889a947b) (w 0x16a42db88ba947f 0x14ac24585489483 0x283e2e18a0e9487 0x2916141805d03e1)))) (q (q (q (w 0xb5a523c18f0585 0x59c4bb4a498546 0x94c12f80ba9497 0x15b433086c4949b) (w 0x12bc256894c949f 0x294e23a840094a3 0x253a52ac4730a7d 0x1baa52bc1b50376)) (q (w 0x18543204a598d6a 0x296e47d89c10bce 0xa3614b828d0421 0x107252ec0f30e1d) (w 0x285252fc46f08e6 0x1cdc0824a618372 0x1e041bc4a63800a 0x299e1808a658eba))) (q (q (w 0x1bc417284cd0d15 0x15b430a81af0aaa 0x17b40c6864103d6 0xb440f744cd8d52) (w 0x296a535c12114d3 0xaa44a74a5b8d42 0x29be140839894db 0x6440db80d7129d)) (q (w 0x29c60f881ef031a 0x38c06b803314c5 0x20aa539c12103de 0x29d607087fb02f6) (w 0x297c184830b09ed 0x6c4528871714e2 0x7bc07180d7036e 0x14d42378473023e))))) (q (q (q (q (w 0x29de08c82d68613 0x292608c8a49058d 0x29e63ba87d70bf5 0x38c06b80f70e2d) (w 0x14438b4a7b8242 0x29f606b8a7b00ae 0x3cc53fc2ab05ad 0x2a0e17388409503)) (q (w 0xc2432385e711f5 0x2962542c68f1096 0x14ec28c8a878d42 0x2a165428a829513) (w 0xdce1b9820706ed 0xdde1b58a851511 0x292252dc68f14b5 0x1a3c08f81f10312))) (q (q (w 0xb3c2b2866c9493 0x2a1609081f103de 0x7742b685ed0ec9 0xb4c33482a90362) (w 0x14408d871505ae 0x13c407183ad150a 0x297c256853b097e 0x29f423a84730f2a)) (q (w 0x1a5c5408a490a7e 0x2a161be88409493 0xdde1bb8a4914b6 0xdac18489bb0dd9) (w 0x190430a86471492 0xc2634788fb0bce 0x229418482e710f9 0xc262e286f706ee)))) (q (q (q (w 0x52a1bbc43d0c1d 0x59c4214a498272 0x2a2616482fe94b7 0x162a545c1d9022e) (w 0x90c0e283cf0d26 0x1c340f587590f32 0x35c2b485610e2a 0x299a546c641097e)) (q (w 0x21041cc82af099a 0x2944546824b1086 0x11d4539805700a2 0x1ad429f847308de) (w 0x296c425836b0d1e 0x13360c482c680af 0x296c02b83971085 0x17141848a8b108e))) (q (q (w 0xc2635c86d680af 0x299e1a182090ef5 0x163a539c3330731 0x10f436b4a8b8372) (w 0x2a3e1ea86dc951b 0xe64548c0e11059 0xd4c1ae89b90642 0xe94200405780ae)) (q (w 0xb6254ac0631527 0x6dc5364a97836e 0x2a0416982d701c6 0x2a6e37b839c9533) (w 0x1bdc52c4a9d9086 0x2a641b58a9c953f 0x9b414082670232 0x2a8634b815704f2)))))) (q (q (q (q (q (w 0x312551c15b1049 0x24c03d84250912 0x2a9e5418842954b 0x2a8602b82811542) (w 0x2a841a9835d1371 0x99c5428a9a9373 0x29d254dc2811086 0x210a53ac28305ce)) (q (w 0x29d654d8a750502 0x213454dc62d0849 0x238c53086e70a26 0x146435a86a10dee) (w 0x13bc29d884b104a 0x29f434b8a5f01c2 0x210c347853f0c76 0x15c53a85c50502))) (q (q (w 0x2a4231dc8471372 0xa0431d835306ba 0x3dc52e405780ae 0x18ee2f4856a81ef) (w 0x1c4c4dcc777067d 0x1b34362830514bb 0x221c44085e914eb 0x2a8615d815b05ce)) (q (w 0x1ab4182876714bd 0x2aa636686c50a7e 0x2aae44388810bd2 0x2aaa556c5e9149d) (w 0x9b413c8aa105ce 0x20ea550c0570502 0x46416c4aab81c2 0x17a40ed86c50cca)))) (q (q (q (w 0x35c3874aaf955a 0xb643b081b701c6 0x2972558c6650d5e 0x2a6455886c90602) (w 0x2144557884a9533 0x1ab452f4aaf8d2e 0x14fc31e8ab18d8a 0x2a845578a7d10a2)) (q (w 0x2972550c0570b8a 0x1b14554830502b6 0x225444785e90d9a 0xa0413682791542) (w 0x26e2550c0570576 0x11cc35683050ee2 0x191c36686c508de 0x26e655685e9031a))) (q (q (w 0xdd4557c2090f09 0x212a55ac3011567 0xaec42880e11372 0xe1c2e28aa100ae) (w 0x59c4dc888e956f 0x92c5544ab982b6 0x26e40c68641072e 0x3844258aad0bd2)) (q (w 0x2adc15d88511572 0x15e2e280571542 0x23924dcc36b0739 0x19b2550c6c90d5a) (w 0x1abc3644aa98552 0x1d3a55cc32b156f 0x2af60cc8abb8e2a 0x23ea55fc6a10de1))))) (q (q (q (q (w 0x2b0e2f38ac18dee 0x59c421835d0d1e 0xcc3844ac59546 0x35c2b4812103da) (w 0x120425f805d01c6 0x1f5c3b887b3095a 0x10ac22385f90fa6 0x2142563c53f0a76)) (q (w 0xfb410d8ac7158a 0x2b263328a76958b 0x2a741bd86051581 0x59c0ab868f109e) (w 0x2a8c0b3884306ba 0x18141bd8a86953b 0x213c551c7011582 0x2b2e1ae85190d1e))) (q (q (w 0x1332566c7730f59 0xcc43c81ed055e 0x35c20e871714fa 0x120402e827f0242) (w 0xabc17f4acd959a 0xcc0f64acf858e 0xc3a568c0510242 0xd143b2810505a2)) (q (w 0x9dc135812103da 0x1ed4240805d04fe 0x1c5c38a87370ef6 0x15b43348ad1000a) (w 0x13c406b8acf0312 0xd745658acd09e6 0x76415d81170276 0x25941d583a907da)))) (q (q (q (w 0x14ec223868f158a 0x15c1338a9d0a7e 0x2a76302837a868b 0xd14562c0e11049) (w 0xe94422434590a2 0x1a3c5618acb92ca 0x21440b3884306a6 0x1dc43e985f89587)) (q (w 0x2b4e10d842b159b 0x2b1c56ac4ad1309 0x14ec223821b15a6 0xd145618acb0a7e) (w 0x86c566434580ae 0xa1c38987689587 0x2b2e10d85f8958f 0x2522569c6f31291))) (q (q (w 0x2a8c4424ad78c42 0x2b660c489b29547 0x3256dc6f3150d 0x2a9a56ec111021e) (w 0x8f41694adf82ce 0x46454c8ae1847e 0x8fc53a4a998436 0x1b3436282171592)) (q (w 0xaec56f86971532 0xb5254cc16702b6 0x26142404ac9847e 0x1b1429085f3095a) (w 0x1dbc35787b70f66 0x111c1438ac70ed2 0x1ede10b86cc8edf 0x1ec42404ae38bea)))))))) (q (q (q (q (q (q (q (w 0xcfc25f877b074a 0x239455080e1095a 0x25923d8c53f088e 0x1ec2572c5f30752) (w 0x14fc571876f040e 0x1ecc240476f95ca 0xc9c25f8765074a 0x111c4728aa1095a)) (q (w 0x2b9e1938ab68f63 0x1dbc13487b10a7d 0x19b23b7cae515c6 0x7b453182cf0d2e) (w 0x12fc2b4856115a2 0x239453a86ad095a 0x48407180e101ae 0x1dbc02e827f04d6))) (q (q (w 0x14fc2238ae315ca 0x10a44d086c48edf 0x2a643b747b18be6 0x1dbe1a280570576) (w 0x14ea567c189159d 0xd161a2876f1532 0x28523b7c0350b1d 0x22f254cc241047a)) (q (w 0xd4c1634ad18c42 0x2ba62ab856c95c7 0x2bae22584510b15 0x2bb61a983511075) (w 0x2b2a3b7c0330edd 0xdac16a4aef8856 0x23ec54e884e95e3 0xdd2579c68f150e)))) (q (q (q (w 0x188432b4af58616 0x2be62ab856a95ef 0x1092579c35315e5 0x2bee27c843d0a5e) (w 0xd4c47188fb1546 0x2a8e44388790d1e 0x221c43c87011109 0x2bfe173884295fb)) (q (w 0x2c0616386830dad 0x2b2c581c7670fb1 0x1bcc37b8892960b 0x22fc37d8894960f) (w 0x1a3c5804b07960e 0x2c2631086ec9603 0x174c585c3db0b35 0x155c3b74b0d8c42))) (q (q (w 0x1a4c50e4b0f8d26 0x2c4603183fe943b 0x324d0c9a10d8d 0x1444df4b13804e) (w 0xd161a2884a962b 0x1eda58bc01703d9 0x188438347b78436 0x285258cc6eb0de2)) (q (w 0x2bf45514b1b8d26 0x1a8431085a0963b 0x2c8637d839c963f 0x221a591cacf03e1) (w 0x2bb41738afd1602 0x2bb4471885095fb 0x2c96428868f02b6 0x2c8a593c51909a9))))) (q (q (q (q (w 0x1eba591c1d9022e 0x17424080d70e1e 0xc845504b2980a2 0x38c5728b291646) (w 0x10ac4b24aa1888e 0xd7444a4b2b8852 0x2c8c1908399105a 0x2cac07080e31652)) (q (w 0x14fc29d84471542 0xeec5934aa180ae 0x4841fe853b01e2 0xfb403183a509da) (w 0xd1429981171542 0x13c42b486c49543 0x1c3c52887a7097e 0x7c40f780d70066))) (q (q (w 0x111c0718b290242 0x90c0c68a669647 0xe5c0f881ef0602 0x225459480e10732) (w 0x14ec59584471646 0x482593c0e30a7e 0xfb403184ed0cbe 0x19bc33a868f164e)) (q (w 0xaec29981171542 0x2ca232fc34500ae 0x14ec595844701c6 0x28c0574aa18a7e) (w 0x1ebc0d880910902 0x1c3c57e87250e52 0x6240c6803301c2 0x4840f881ef01ae)))) (q (q (q (w 0x2c8c55080e3070e 0x14fc29d8b2b088e 0x1ebe32f834500ae 0x7bc25f803314a1) (w 0x1004595846b0242 0x2a8603183a501c6 0x1b323d7c3450f5e 0xc045384afd8ad2)) (q (w 0x269c335811905ae 0x6c453a8569097e 0x7c40c681ef0d2e 0x56c15d811f15be) (w 0x296c5928a7182ce 0x25223d7c3450f5e 0xb9c5514adf8c4e 0x2c9627c85149547))) (q (q (w 0x1a3c1ad860511f5 0xe1c5838aa2964f 0x28c04880ae9547 0x7bc070818d0362) (w 0x1c9c391805d03e2 0x1ed438687090902 0x38c53e8b1501ae 0x2cac2238b231546)) (q (w 0x15c550853f0a76 0x2b0232fc65f068a 0xd4c3478af315f6 0x296c32f4a7d90a2) (w 0xd14538865e94b7 0xd145838a7c868b 0x197c0b387af00ae 0x1bcc473405794b6)))))) (q (q (q (q (q (w 0x212a32fc68f068b 0x10ac463405780ae 0x1f5c2fb47af8852 0x181411c48e78eea) (w 0xcd44a74a5b812e 0x29f62df884a94e3 0x1ab4364405780ae 0x174c310859c9543)) (q (w 0x9a413a87649547 0x18940e7859c95e7 0x2c8e34b8a6095f7 0x211a594c6f3164d) (w 0x2b405f405780ae 0x1374342859a965b 0x2cbe2e983db0c42 0x1bc2598c4ed09ad))) (q (q (w 0x166c1718b338cfe 0x1a943108b1f165e 0x24b43754b1f87b6 0x2c9e35a86f3164e) (w 0x12fa59ac14109ed 0x1ae436d4b37895a 0x1bec1bd8a2c9673 0xa3c1bd8a1e9677)) (q (w 0x2c7a50fc6fb0532 0x11342c74b1f8ba6 0x1a6c2ab85ad14c2 0x18844e94a618372) (w 0x188450f8b3d8ba6 0x1ae436a4b3f8df6 0x2d0e31285a09683 0x2c025a2c1b303dd)))) (q (q (q (w 0xa3c1084b4786ba 0xeec26e428f8532 0x25925a5c0f11693 0xf542124b4d8bd2) (w 0x2a2e34d8a8a969f 0xe625a8c6ad0d89 0xf6c26a4b53866a 0x166c12e81d296ab)) (q (w 0x842054b578b3e 0xc843664b598826 0x2d76130863496b7 0x1032543ca871292) (w 0x2d7e03d83b1092a 0x2d861ee811109a9 0x25f25b1c4b70019 0x2640aa4b658c4e))) (q (q (w 0x2da6070883096cf 0x14f25b5c7a107a5 0x2db623583fb0896 0xb1a4c6c6ab1319) (w 0x2b841cb4b6f8642 0x2dce1fa812096e3 0x15aa5baca99072d 0x14f25bbc3a30be6)) (q (w 0xdc1e74aeb95d6 0xeb43c987d696f3 0x89400c8b7b8bee 0x17cc1d488c696fb) (w 0x2e060eb820096ff 0x1a6c1b781bd05a9 0x2e160df82d89707 0x1d943b0871501ee))))) (q (q (q (q (w 0x1124222858a970f 0xfea575caeb1713 0xa8c3364b8b8776 0x30c00e80c0971b) (w 0x9ee13d8398803b 0x134a5c7c5e70d99 0x8840ca4b918a5a 0x2c363508b0c9727)) (q (w 0x16325c3c69b170d 0x1aac33086f10c2a 0x1b1a5cac6930d92 0x117c1f34b978662) (w 0x117426883e49733 0x1cdc0804b9b808e 0x58429d4b9d800a 0x2e8603a800c973f))) (q (q (w 0x1b4a5d1c5190989 0x188450f4ba58bfa 0xe941fe4ba78d3e 0x2eae2ff86589753) (w 0x135a5d6c5e70ad5 0x16dc4314baf821a 0x1bdc4e04bb190be 0x2ed623a853c9767)) (q (w 0x21825dbc47b0a7d 0xeb25dcc8590b66 0x15da5ddc7090f1a 0x15da5dec601034a) (w 0x1ccc20e4bbf8ab6 0x8845664bc188d6 0x3d407c87169787 0x2f1e4c4840e978b)))) (q (q (q (w 0x19625e4c25103a9 0xa143224bcb893a 0x155c2d3856c979b 0xcd43db83988b4f) (w 0x2a040de8a6c979f 0x1542536c2d305ae 0x2f4e26f8bd1893a 0x2f56152869705ad)) (q (w 0x2f5e24e84df0a91 0x153a5ecc6f30da5 0xf5c2cd4bdb8946 0x2f7e34f862d17bb) (w 0x2f8634f86210dcd 0x23425f1c3051551 0x1a945854be58136 0x189c29586ec97cf))) (q (q (w 0xff62e483fc97d3 0x1b5227ac6a509e9 0x182c34686b506aa 0x2fb6288890097d7) (w 0x9fc1cb4bef86ba 0x2fce30a858a97e3 0xc7618e83190dd5 0x135a5fac17f0a9d)) (q (w 0x15da5fbc4d3008e 0x11426c4bf98bfa 0x1b9c5ae86ea97f7 0x1a5c33282d696bb) (w 0x2ffe152866c97fb 0x281a5d2c68d1749 0x281e1ef855b0396 0x300633b868117ed))))))) (q (q (q (q (q (q (w 0x300e38181850a99 0x1032602c4910a95 0x235a603c491075e 0x153246bc68d0bfa) (w 0x23f42124c098a52 0x14a42a448fd89b6 0x2d062fe8b409817 0x1f3a606c2530ca9)) (q (w 0x301c47e4c0f80fe 0x23f603a810b07ba 0x15ea603c2370c21 0x148c49c4c118ab6) (w 0x27f634689fc9273 0x304e29286bb0a09 0x103260ac6b50db5 0xf6c2d04c1780fe))) (q (q (w 0xcd44c14c198d4a 0x306e25a8bf69307 0xb0a60ec2810c89 0x12dc27a4c1f8662) (w 0x126c04c80c49843 0x30961ae890e9847 0x309e35a835d13f9 0x1de2614c4870cad)) (q (w 0x7642f04c2b8e5a 0x30be0b08394985b 0x134a618c6270cad 0x14b426b4c3387ce) (w 0x12d426b4c35896a 0x30e624e8414986f 0x30ee36d85e70c8d 0xb9261ec36b0725)))) (q (q (q (w 0x17f45ec4c3f8d52 0x1b625ecc68d0d6a 0x12dc46c4c418622 0x2b7e2958ade9887) (w 0xe52622c30b0725 0x10e41dc4c478616 0x2d92624c40b16b2 0x2d9637c841f0916)) (q (w 0x2d8a469c8d305b1 0x1a9426a84d707c6 0x143c04c814c96c7 0xdb4063894e9897) (w 0x313616a8b8305b2 0xfaa627c4ab0991 0x102c20a845f007e 0x314e34f859a98a3))) (q (q (w 0x16824b3c6a712cd 0x315631085a18d3e 0x20b20d5c0270355 0x156c3f24c5786ba) (w 0x31660b487f48fcb 0x2ce262dc1671019 0x1c5a59cc21112c6 0x30262ec0dd01da)) (q (w 0x12d449c4c5f846e 0x124421249398a0e 0x170c45d4c61890a 0x24b45114c638b66) (w 0x8d418882109447 0x2e42632c6d70da6 0x13525c8c6a1096a 0x15f2633c10d09c2))))) (q (q (q (q (w 0x17443f24c698c1a 0x3fc54b81968fcb 0x1d943b087150e96 0x31b611086cc98d7) (w 0x31be13184650c69 0x31c619c8c6d0585 0x3fc16c80370991 0x31d622283d098e7)) (q (w 0x319a63bc4310ca5 0x73c4f64c798a52 0x31ee2ad8b0c93db 0x26da63ec97f0d15) (w 0x1a7c4e04c7f834a 0x5a429f4c818c42 0x156c5854c8388f6 0x1bc434084dc9617))) (q (q (w 0x321e23b853e990b 0x2d0a644c69f0dd5 0x1a7c5ab4b43838e 0x322e1f7853696af) (w 0x30a2646c6150c7d 0x13944854c298c4e 0x10fc11b860e9217 0x32463bf8374991f)) (q (w 0x4a2649c6291449 0x115c2a94c95810e 0x27b635389ec992f 0xe6264cc4690a79) (w 0xeec2084c9b82ce 0x30860848c20993b 0xeda64fc69712bd 0x125c32c4ca1804e)))) (q (q (q (w 0x138c27a4ca38c06 0x60c251855089eb 0x329e35586ea994b 0x2bba603c43f180d) (w 0x1bdc5f54aef8c7a 0x32063798c8097d7 0x290a610c4e31841 0x16a450e4a438df2)) (q (w 0x2c6e2d48b1a943b 0x2d02587c5a9161d 0x13946074b418d1a 0x309e3798c26981f) (w 0x2d0a625c17d1895 0x16e43f74b438baa 0x2cbe3508b2e8fdf 0x23f2654c5a915d1))) (q (q (w 0x170454a48fd89c6 0x2c9e3518b26952b 0x2a1a59fc69f167d 0x16dc31d4a878d42) (w 0x313e34a8c4e8c77 0x2d4a639c69d18e5 0x1a744694b5384fa 0x2c6634f8b1891a7)) (q (w 0x22e04580070119 0x22d2046c5ad1645 0x15ba591c5b50b7e 0x3092655c557031e) (w 0x27ec5dc4c258a22 0x27a44a588169773 0x27a62d48caa9297 0x1b64656cc8f02a9)))))) (q (q (q (q (q (w 0x31c3b7894e995f 0x7ac161823f0602 0x1a6c152895f05b2 0x85c1614cb18372) (w 0x6e41528cb103d6 0x6e42d681ed0022 0x17b430e4cb18aae 0x25223eec7dd0ec2)) (q (w 0x1be45ed4cb38dea 0x54c004813897b7 0x20b20d6c231035a 0x142c48e4cb58a22) (w 0x1ecc3eb4cb78d6e 0x32ee21c86d89973 0xb5265ec4371941 0x163265fc3010606))) (q (q (w 0x90411f899f933e 0x1ad4351868a9983 0x18141ad86d89987 0x331e2868424998b) (w 0x13846524cc98a0e 0xf244a64ccb8a52 0x333e3dc851e999b 0x17ac2b54cd18ee6)) (q (w 0x13721d1c6670746 0x12fa669c6a1096a 0xaac16c4cd59776 0x265425f4cd781fa) (w 0x1b2400c8a70932b 0x91c30f4a71897e 0x1c2439580ee99b3 0x25cc22383fe99b7)))) (q (q (q (w 0x8540cc4cdd877a 0x33863a3819899bf 0x38c07280d71579 0x18c0f781ed042a) (w 0x234e07d88d2957b 0x28fc45b85bd113d 0x1a5434b887c947f 0x1a7c4ef85a299c7)) (q (w 0x325e64b854c93bf 0x3ec07e80ff19b5 0x339e28886da99cb 0x33a6350852909b9) (w 0x33ae24b850f0a9d 0x1b22676c5250849 0x58c13d4cef866a 0xb54019810284f7))) (q (q (w 0x12426a410385ae 0xfc26a4cf1808a 0xf6c4f14cf38076 0x1e841e84cf58d4a) (w 0x1264246842499ef 0x22042d4888299f3 0x208c178888699f7 0x2c2e2e78b0a99fb)) (q (w 0x107267fc3c70b1d 0x4e40a94d0198ba 0x194a011c0090046 0x1c6a681c2330452) (w 0x2aec0cb4d058e12 0x1d843aa81c09577 0x341e23a86448383 0x342630184930c9d))))) (q (q (q (q (w 0x342e289850b0849 0xe541cc836d15e5 0x343e27c84249a1b 0x1632688c47512ad) (w 0x135a689c2d90cd2 0x345625b86a9021e 0x32ea68bc5fd0cb1 0x324c5d94cbb886e)) (q (w 0x42c67981289927 0x33c4679804a9a33 0x5c55d404b8216 0x25405d4abb8586) (w 0x1e9268dc077051a 0x34761e183c518ba 0xd86105820f06c1 0x336a4a1c4e31285))) (q (q (w 0x146c3d34d1f818e 0x24b43784d218a3a 0x27d60d789f49a47 0x1672692c5e90ae1) (w 0x1e6c1e84d278b9a 0x6e40f74d298f4e 0xa940dc82d49a57 0x234a697c6931a5b)) (q (w 0x1a7c37448d38372 0x34ce02e81ee9a63 0x1c2a67bc71719ed 0x15d269ac2d90cd6) (w 0x2eca69bc5770356 0x3f42634bb38d3e 0x34ee37c864e9a73 0xb4a69ec1750251)))) (q (q (q (w 0x65269fca1d0986 0x8942b64d41802e 0x20c2094d43843a 0x30ce5fb8c329a8b) (w 0x351e1e787170f41 0x35126a4c3351221 0xe946554d4589c6 0x241e38689069957)) (q (w 0x27aa682cd0500cd 0xe5a4f5c3cd01fe 0x1d2c3b04d4b82ce 0x234a6a7c1951a9b) (w 0x4a2469c1b91a7e 0x7c26a8ca0301e2 0x1245fd4d5380c6 0x35563b387e297f7))) (q (q (w 0x24426abc1890585 0x63c2d34d598c32 0x2e4c2b545a78bd2 0xaa416a456b8ade) (w 0x356e58787149727 0x35760c6827503e1 0x357e0c883ab0add 0x35860dd83cd1439)) (q (w 0x152a699c2431a65 0x6dc3874d63893e 0xa041c94d658ec2 0x35a607d88c49acf) (w 0x1bb26b5c1191405 0x3ec5014d6d86d6 0x155c1d2863a9adf 0x35ce13e83929ae3))))))))) (q (q (q (q (q (q (q (q (w 0xbc69a4d75866a 0x1bb269ac0fb0062 0x2c3c6274d778dfa 0x35ee25589949af3) (w 0x335a6bec6610b19 0x3fc3874d7f8372 0x90c125858c9b03 0x33fe0dd8cfe9b07)) (q (w 0xe4c4af81db0585 0x1439b4d85854a 0xe944784d878206 0x36260b48bf091e3) (w 0x1c3a6c5c4e31929 0xdc0f74d8d81da 0x36461e880311b1f 0x364e22884470c89))) (q (q (w 0x347a6cac163146d 0x1a5450184c5006a 0x31c6274d978956 0x1ccc3cd80ef1b22) (w 0x7c26ccc41d0f4e 0x50c1c94d9b8036 0x112c2644d9d872e 0x1c326d0c8c51b3f)) (q (w 0x3fc38b4da3836e 0x369e37a8a589b4b 0x90c180821d0ec9 0xe640f781f10e2a) (w 0x46408d80f9072e 0x1c5c1e684c89b53 0xeb459b4dab978a 0x36be3ca841d1b5b)))) (q (q (q (w 0xf340f7802d189d 0xc0c1c94db18376 0x12fa6d9c2ad060e 0x13c43d38db58752) (w 0x36a446284c90896 0x35c07184ab0d2a 0x1c543878db30cda 0x35c07184ab0d2a)) (q (w 0x22ca6d9c5571b62 0x113430e4db7964e 0x32a40ed8a15143a 0x2a643ec87e31596) (w 0x2d1a565c6951b56 0x1d925a3c6ff0a22 0x35c071871515ce 0x13242258cd09b73))) (q (q (w 0x35e61e68d789b77 0x1044207849d09d1 0x188434f89489b7b 0x2b5e3538ad69b7f) (w 0xdac6e0cc8110a1 0x36de6db887e9b87 0x2b2a6e2cc750989 0xa0413a82691b72)) (q (w 0x12ac6b08db51b66 0x35c07182bb1597 0x13240288d8e9b67 0xe426c7cbc50e2e) (w 0x71410382430686 0x46408d8d5d03de 0x132422583d08687 0x13242258d909b8f))))) (q (q (q (q (w 0x1e846d484ab118a 0x38c25586951b1e 0x12ac4c28dc981ae 0x21445a388249b97) (w 0x7b40c488491b9b 0x373e0708a030236 0x7b40c48dcd1b6d 0x14646e3811b1b6f)) (q (w 0x1e843a981c51b9e 0x12ac34a87170e1a 0x9a406b80e301c2 0x146401b8db69b8f) (w 0x3e402888c50992 0x38425586951b8e 0x3e46dc4db79b96 0x1d826e3c26904ea))) (q (q (w 0x2a846684dcd95ce 0x373e0288121071e 0x2314264844b19ee 0x1a546db8ae51b8e) (w 0x372c06b80e30956 0x1c5c3da84829b6f 0x2cac38883c5077a 0x38c6db8a95074a)) (q (w 0x372c13f863701ae 0x2a56140884e8e23 0x35c0718a031b52 0x1d4c54a83429b6f) (w 0x3e4387870d0ef2 0x2a5625589848687 0x7b4347835d159d 0x14401b8839117e)))) (q (q (q (w 0x2a546e48cf70502 0x1a541a184c90896 0x38c1c381170956 0x1c440708db701ae) (w 0x36a21a1c2bb1b66 0x2b3e06b80e31b8e 0x37246c78ad50839 0x35c07184ab0d2a)) (q (w 0x373c3874da995ca 0x36a413a82691b9a 0x2b9456784c90896 0x38c25586950686) (w 0x36cc3888db701ae 0x35c0718aca8687 0x3484595853e8e23 0x59c07c870f0a76))) (q (q (w 0x1440318cf69597 0x231426481210a3a 0x59c25586951596 0x38c15d83430e22) (w 0x2b541e8434381ae 0x20f2388c7a1083a 0x1a3c5f743438686 0x2b3e38b87109597)) (q (w 0x2cae0dc8cd71299 0x1f743b0818d1951 0x234387836d06de 0x33da3eecd6111a6) (w 0x35c071844b152a 0xb4c1c681ee97df 0x2fbc58a81b700a2 0x112c07180d70fba)))))) (q (q (q (q (q (w 0x3ec46284ab0e16 0xdbc53647dd8d2a 0xd0c3ee883c9b53 0x1f761a98c568687) (w 0x315e41582e71059 0x2a9a156c3070559 0x8f40e243078686 0x10926d9c1ed03e2)) (q (w 0x371e2848db78a1e 0x20ac43f86b51401 0x280628d884305ce 0x13246e4c03703d9) (w 0xdd26e5c0f900a2 0x1c3412582a90f02 0x3584469808d05b2 0x38c34a80fb0372))) (q (q (w 0x8fc55948d381ae 0xb4c15481ef031a 0x6dc63980511b96 0x12ac38588d317de) (w 0xc1c34a80fb118a 0x3092183c83d0686 0x240442443438dfe 0x309c44248d38d1e)) (q (w 0x1b1a5f7c8811056 0x80c0e24c258d5e 0x36cc66f819903de 0x8741bc83909b9f) (w 0x337c0cc82050406 0x234c288884886f3 0x2142469c82506ba 0x6d413a88d31b72)))) (q (q (q (w 0x14ec1bc81ed03e2 0x1e043a78dcf1086 0x46c38687150ea6 0xaec07080e30232) (w 0x3e407a80fb060e 0xb9c43f48d39406 0x2a141a8839d0dfa 0x2a0c4694db998ae)) (q (w 0x1072469ca0301f6 0x2f145dd8b11088e 0x36e207ac4c301ea 0xa042414a83870e) (w 0x210c1bc81f104fe 0x34845dd841b1622 0x1e0438784c301ea 0x1c3438a874f0f5a))) (q (q (w 0xde615d80fb01f2 0x3e4241c70d199d 0x105c20c84290a7e 0xc1c25584bf06f2) (w 0x46406b80e311a6 0x5fc42443798236 0x88410e86ca8f5b 0x2a0c13381f10332)) (q (w 0x280462b88510f5a 0x348425f80f509e2 0x3e407d82bb0956 0x105c28f40f5870e) (w 0x10a429f47ad8832 0x3d43d684bf1403 0x1c3c3dc874f06f2 0xc1c255870d0e2a))))) (q (q (q (q (w 0x35c07180e111a6 0x3d608d811901f2 0x363c38b8cdf1b95 0x1f0c28f40f98ea2) (w 0x2a0e359866c86f3 0x1c543a9874f1b9d 0xf0c1e28c578e1a 0x147c20c8daf00c6)) (q (w 0x1f0c46984c90896 0x38c06b80f501f2 0xc1c25586950576 0x7c2544c1171512) (w 0x1abc19f821d042e 0x372c66f8d90999f 0x1dec384874d079a 0x1dee07c87a10eee))) (q (q (w 0x6e46958cdf03d9 0x363e38a8cf70e9e 0x14fc03184290759 0x2a2442181670242) (w 0x35c07a80f90f2a 0x1a5415d830701c6 0x372a544c4ab097e 0x147a56ccc7315b2)) (q (w 0x132422583ad0832 0xaec07c87c30f2a 0x36e625584bf0d2a 0x9dc0f8821f0165) (w 0x13c433682a90eca 0x373c0d880a30a3e 0x1d043a9874f02e2 0x1c3438a8abd0e4e)))) (q (q (q (w 0xfbc1e281210f4a 0x12fc6dc80630786 0x1f0c264844b01c2 0xaec07180d701f2) (w 0x5c61c386950956 0x2af60f68cdf03dd 0x1bdc5f78c8d0dd9 0x323654282e7110e)) (q (w 0xaa42c6824b06e9 0x6e416982d90cd2 0x2b643868cf70f02 0x2bb4646884b0d22) (w 0x2b661c386950992 0x1b14366811f199d 0x10a42168ad90a7e 0x1e5426483ad0ef6))) (q (q (w 0xe1c34a82bb01f2 0x2b661d0841c8ef7 0x5c428d84bf0ef6 0x132422580f91512) (w 0x38407180d701ea 0x12ac34a88d30a32 0x2eea07ac3070576 0x20f207cc01507e6)) (q (w 0x112c24140f581ea 0xcfc101837482e3 0x1c3438a87810efa 0x120e072883e860f) (w 0x1a8c17240f581ea 0x1df62148bba8ef7 0x36f2469c1670a7d 0x2b2c4114a898ba6))))))) (q (q (q (q (q (q (w 0x2b2e408881b1016 0x2852576c0f51019 0x2b0c30e8ca903b6 0x12742054ac38502) (w 0x333e2728c8d8ba6 0x33b26dccc1d10e9 0x1c0c60189ef192e 0x264443b893109ca)) (q (w 0x3d440682f510de 0x1962498c3870abe 0x373a4f7c5fd0bb2 0x15643d287470eb6) (w 0x300e0cc81ea8eb7 0x7b2612c3271849 0xf0c0dc8bbb0036 0xef44a64c9781f2))) (q (q (w 0xa0c23f494d874e 0x372e17588789b7b 0x37461e481b51221 0x374e3b0818d03d5) (w 0x1dd469487e11585 0xc1462247e184d2 0x76c2b64ac38d66 0xaa418782d50cc2)) (q (w 0x3116579838d071e 0x1d941c983050cd9 0x6c416882cf0aca 0x17e462281ef03e2) (w 0x247441a45f99aba 0x311635a86f311ae 0x167a6aecdcb1029 0x4458b4dcb83a2)))) (q (q (q (w 0x4400b81f0962f 0x208c17588869bab 0x20ac37a893a9baf 0x2e726ecc6b510fe) (w 0x174c62a4ddb81d2 0x37760c187f498ab 0x377e222844d0c7d 0x1341f988f71aa1)) (q (w 0x12ac34a84c5097e 0xb9c17a88129bc3 0x379613587609bc7 0x315a577caef03e1) (w 0x102a62bc019074a 0x102e272849d0bb2 0x36ce1f983c31b65 0x7c405ac0b51a09))) (q (q (w 0x88e10b82231bcf 0x314a6edc0c71bb5 0x37a62e686210ab6 0x1eaa6f5c0351739) (w 0x37b61de83c30eea 0x2a0a6f7c68d11c5 0x37c61de8ded0eea 0x1d82485c1791215)) (q (w 0x37926f9c27904da 0x144441a427784ee 0x258c41b4de5915a 0x17f44fe857d0ab6) (w 0x14444174df58d1a 0x17642bc4df79132 0x144441c4df98bfa 0x32d44464dfb9162))))) (q (q (q (q (w 0x37866f08814996b 0x9dc11e8d0503d9 0x315a6fec70f0ec2 0x1b2a62bc3c307e6) (w 0x3232195c6af0656 0x224c444889111ee 0x21ca47bc88d102a 0x21bc43a8991199e)) (q (w 0xb9c4094c8d873e 0x2c41434ccf9022 0x18fa700c47d1bff 0x7ba6dece011b7a) (w 0x37f40f540b5816a 0x161c0f54e0194ae 0xd043e282170cda 0x1c3c3bc8e010672))) (q (q (w 0x381619283949c07 0x2e72539c27514e5 0x131401a8e07818e 0x382650184ab0d2a) (w 0x3824705c019097d 0x19b2704c4ab01ea 0x6c43b04e0d8d62 0x93a708c1eb1c1f)) (q (w 0x2bcc1b781b1048a 0xe844a686b118d6 0x186c68e84bf0cda 0x1a5425583bd0786) (w 0xa9438b87e30e2a 0x3132127c18b031e 0x105c66a4c4d8372 0x385618287c49c27)))) (q (q (q (w 0x37be4118a251bdd 0x385e34686d10af9 0x386665f8df303d5 0x386e42885111049) (w 0x384270ec1b103d5 0xfcc5344e1f9bfa 0xb0414084bf0726 0x3fc07684ab049e)) (q (w 0x2bcc708424f81fa 0xa94161832d0646 0x1c54387824f14d3 0x93e07e80ff01da) (w 0x7ba708c1dd12bd 0x31ac0d8895f047e 0xfcc1d0841d0d62 0xa94255818b097e))) (q (q (w 0xfcc0f84e21877a 0xc141a084bf042e 0xa942558e210586 0x2b6425f4e2181d6) (w 0x34743368e210d5a 0xef43bc84ab054a 0x1a54255824f130a 0x3fc076870f0e2e)) (q (w 0x2446de424f81fa 0x36f612480a295b3 0xa1c33685850c7d 0x79463580b10616) (w 0x10b421780b51982 0x5bc25f8bbb0852 0x1d0c152818b189a 0x34b46de81b90eda)))))) (q (q (q (q (q (w 0x12ac0758e1319ee 0x37f2058c70f0e52 0xb0c635c217197e 0x33dc0dc80b103d6) (w 0x2c625582a51c26 0x18fc6f381e11bfd 0x36f6182866d0ac2 0x2441a08207197e)) (q (w 0xea4226844f0446 0x12fc67b8c7502de 0x63c65882c314d2 0x1c5425582a50162) (w 0x1d0c39287170f42 0x3ac38787790eda 0xc2c1b787608163 0x1eac13f866d0726))) (q (q (w 0x62c6868c4d02da 0x1d0c1528a690662 0x1abc70780b48edb 0x105c227866d0122) (w 0x1c5467b8c750f56 0x1c3c39287170f42 0x37fe21686cc9a1b 0x1d82707ccd5097e)) (q (w 0xb047074e21847e 0x38046864e238956 0xb0c19483391bfa 0xa943b6816f1c46) (w 0x1c3c3a187150956 0x37f46f3476d81d6 0x244194816f089e 0x29a46388cf718ea)))) (q (q (q (w 0x63c6588b7f0586 0x3ac12780b10eda 0x1c543d087250e86 0xa9407687170e1e) (w 0x3fc07e80f50d2a 0x214446b884e8163 0x385c2ad884c849f 0x156c70b444f93fa)) (q (w 0x7c41f984be8edb 0x34140ae81469a1b 0x105c20c8d8f025e 0x1cec25584bf1776) (w 0x4be07f80fd0e1e 0xbd443784e513fd 0x55c6f0880d1aa2 0x12fc5dd8429016a))) (q (q (w 0x28c2c081b9009a 0x1a542628cf71b1e 0x3f438787290956 0xe424ffca0301fe) (w 0x199416684f70282 0x38320a0cc4d02ba 0xe4630c87610552 0x20346a8c2f5107d)) (q (w 0x2c407a8de11c1b 0x38245018695098a 0x24c44214de18956 0x12ac34a84c50162) (w 0x232498ce091406 0x1c5c3f18cf70c3a 0x388e185866c9c2f 0x76c2b28e2585aa))))) (q (q (q (q (w 0x33244284e278552 0x223417a886e9c53 0x38a44984e2b9036 0x1a5426280b11c56) (w 0x3d47048a030956 0x15a459a86ca9263 0x6e459581eb0d5a 0x38a634a84c519ee)) (q (w 0x15a40d8832b0ec1 0x38ae0f881ef031a 0x2082646c2f51919 0x323440b881f1512) (w 0xf2447b8e2b009a 0x13141dd84c11c52 0x3fc07e870f0d2a 0xe7c572855f1406))) (q (q (w 0x2a262558d97097e 0x38a667b8a991c2d 0x19b40b9830d028d 0x2cc16882cf0726) (w 0x12fc1f983ef157a 0x87410f82030146 0x1cec3948d0d0332 0x1c543a7870f0e86)) (q (w 0x2bcc358894c8e53 0xe8455e82cf0cda 0x1ca43a784bf07e6 0xef438a83c30f56) (w 0x3fc26280b11b2e 0x3d47048a0301fa 0x51a686c6950956 0x9dc10b821902e6)))) (q (q (q (w 0x19b418686b10ec2 0x253455e81b1059e 0x343425f83f30742 0xef41e187ab0e52) (w 0x1a5426280b11b2e 0x1c3c3a1873b0956 0x3d407e87150e9e 0x85e7048a0301fe)) (q (w 0x1d84217821d025d 0xdbc1b68bbb03d6 0x12ac6ce84bf05a2 0x4be07f80fd0e1e) (w 0x27fc0dc82031805 0x2eec20b842f19ee 0x1d3c2558695098a 0x280c07f80fd0e2a))) (q (q (w 0x1a54262812f097e 0x4be5018d970956 0x9fc6828e131b1d 0x85c09780ff01fa) (w 0x12ac34a84c50162 0x4be07a8e091406 0x4bc10bce0d1085 0x1a5426280b101ea)) (q (w 0x4be7048a030956 0x12ac55086ad1669 0x199409f84f68433 0x92c12682d5016a) (w 0x1c5c3da8e1708fa 0xe4467b808d0372 0x6340a08de102ae 0x34ac59581eb1a0a)))))))) (q (q (q (q (q (q (q (w 0x33dc0dc808d0aae 0x3fc6cb8a950e1e 0x131405880f501fa 0x382450184ab0d2a) (w 0x374a09fc12f0752 0x3674168836f06da 0x23dc646880c8283 0x11341e486450282)) (q (w 0xeec1cf813f088a 0x4bc54a855f0e1e 0x1a5426280b11b2e 0x280c07e80ff0956) (w 0x12ac25f80f51c12 0x1d847138ca8827f 0x23454c82790c72 0x9363878cf71c52))) (q (q (w 0xc941ca813d0bf1 0xa045798d0506da 0x1c5c3ec871504fe 0xea412684431262) (w 0x2c46cb812f152a 0x3fc2558695098a 0x3d47048a0301fa 0x4f625584bf027e)) (q (w 0x1c3c0a086451511 0x10742268445152a 0x280c07e80ff0e2e 0x13145bf8d970432) (w 0x1b1209fc4ab0d2a 0x86616a81418cca 0x37f40d8823f0ad2 0x37cc13b8af3158e)))) (q (q (q (w 0x12fc55c813f0f6e 0x1c540978a95027a 0x3f407a8d970e1e 0x1a5426280b101fe) (w 0x382c7048a030956 0x235c44940b18956 0x12fa097c895111e 0x12ac34a84c51916)) (q (w 0x22246fc8892827b 0x27f41ab882e827f 0x10a429b43919bf2 0x12fc06380ed1776) (w 0x12ac34a84c5006a 0x4f6058813d1406 0x21c443b8bd910e9 0x640b08d96877b))) (q (q (w 0x17e625584bf0a76 0x1ca601a80191c0d 0x2c1c1de8919025d 0x14e40af8d04825f) (w 0x2eec20b84291b1e 0xd46cb87291916 0x31c25f84c50032 0x3d425586951406)) (q (w 0x376a09ec13d0162 0x1a5450184c5006a 0x29a45ce43bd8956 0x131401a87150e1e) (w 0x1ca650184ab0d2a 0x213239dc28302d5 0x342c65748d798aa 0x9da48cc83911ef))))) (q (q (q (q (w 0x2112498c1eb197e 0x22f246bc91911ae 0x235c45f86ef18aa 0x55c0b58931035e) (w 0x31d419084430a72 0xa9465882c319ee 0x3ac2af8b071bd6 0x1d0c62e87a10776)) (q (w 0x3b406e87290e1e 0x1a542628a03006a 0x2c425f8985031e 0x14e609e84ab01ea) (w 0x31d46828aef1951 0x261429c853708f6 0x1e8406e80ed031e 0x2c409e8c5d0fb2))) (q (q (w 0x1a54262803501ea 0x2a8229cca030956 0x31d4700841d0652 0x261429b85f5088a) (w 0x1e8429c8b7f149e 0xd40768c5d01ba 0x1a540c78a03098a 0x4f405880f50956)) (q (w 0x1ca663a85368a73 0x31d4682824d1a55 0x14ec29b815f088a 0x365c38b87a1077a) (w 0x3d44c284bf0756 0x14e4063813d0162 0x12ac34a84c5006a 0x24b452c40b19406)))) (q (q (q (w 0x1b4c442860b0d46 0x4f634686b5174a 0x93637a86f31161 0x1b621dec3ff0759) (w 0x153c314864912c6 0x379435181791966 0x207444088b7106a 0x253229cc24d115a)) (q (w 0x244a46bc3a1078a 0x19e451689490622 0x17646fc8575045e 0x1ad44fe85fd0d1a) (w 0x18a42c58df4845f 0x15f432a85550c2a 0xffc133818908d2 0xcc01681ef03da))) (q (q (w 0x1a3435a84c3173a 0xafc6d949138bfa 0x13c4386866d0ea6 0x132446b8d1d078a) (w 0x12ac1178df71226 0xe7c06e80ed0a32 0x14e409e8dfb01d6 0x4f60758519049a)) (q (w 0x211448988d70991 0x146425586f3045e 0x146c425884f073e 0x3ac25584bf027a) (w 0x2f4209ec0dd01da 0x4f4428453989ca 0x4f607a80b10d2a 0x212441285111215)))))) (q (q (q (q (q (w 0xc46e4490b908a 0xe94485880c9227 0x93425f884f01d6 0x2b5c426490b8956) (w 0x1c3c6b086f31082 0x12ac25f83a91a42 0x3b4485884f0a32 0xb40f6490b81ba)) (q (w 0x2c448588509233 0xcc48c490b81ea 0x4f2489c9130992 0x8bc6fb413d9216) (w 0x10b4323490b9bca 0x24c64ab84291233 0x1a8c37583211879 0xa0442086b51202))) (q (q (w 0x25364248e1b0d1a 0x14644a686f51091 0x2536428884b01d6 0x246652f89190839) (w 0x14d4323842d14f1 0x244c0c582c10732 0xa046c9891918ba 0x12fc28d86950956)) (q (w 0x2c44a689ff8956 0xdf454f494d827a 0x14442a64a798d46 0x1bdc37a888c9513) (w 0x2a7c351884095af 0x214428c8843150a 0x38024a6c94d0162 0x19b42f68a9f854e)))) (q (q (q (w 0x10742ab8ca909e2 0x2e74264844b19ee 0x37407683a50752 0x12ac0c7891318ba) (w 0x4f44a684bf0d2a 0x4f605880f50956 0x384c1b68e1107fd 0x147c3e2844b088e)) (q (w 0x1e9433684f10f86 0x1a54534818b189a 0x374387871518ba 0x3b425582a518e6) (w 0xb640dc8cf6929b 0x1644125861c95df 0x34743d581b91a5a 0x10642788daf0cda))) (q (q (w 0x1f8c25582a50836 0x19b418587c4966b 0xa944af85910f4a 0xb0c70a866c97a3) (w 0x2f440dc81dd0f4a 0x111c2288e1307fe 0x1f0c152851f0896 0x300e56b86ec83bb)) (q (w 0x300c44a8d771165 0x34b42c8836b0c2a 0x19b468e87ab0372 0x106c20c84f11b5e) (w 0x1c5462e851903ba 0x253425582a501ba 0x31cc07680b10d2a 0x77609e84ab054a))))) (q (q (q (q (w 0x2f4416881db0725 0x31341e8861b0992 0x27fc534818b0582 0x146c3f187a10e2a) (w 0x317428e84bf0742 0x37438786951a42 0x12ac1528c7301da 0x25362618aee8c37)) (q (w 0x213a09fc13f111d 0xe4609f884b0722 0x21424ffc6211a61 0x76c3218b070722) (w 0x187c161895f0312 0x1f1410383050616 0xa943d2866d0d56 0x1cec323430b8fc6))) (q (q (w 0x1644125861d14aa 0x253418581b91a5a 0xe84214842d0c36 0x146c69084bf073e) (w 0x1f8c39f81dd0a3a 0x37462e87090e1e 0x3b405880f501d6 0x12ac1528c730d2a)) (q (w 0x78456c41dd827a 0x11f411180911bce 0x78638487690e46 0x1b5c41b8511115d) (w 0x1ad4375866f0d3e 0x11fc14186408617 0x336405181e10c7e 0x1c9c0c78cb10362)))) (q (q (q (w 0x5bc1d283a90e1a 0x25aa051c7090e7e 0x28a0f0c18f18d6 0x1074278866d0ac2) (w 0x7841d487e30f6a 0x28e25582a5074a 0x88c0488dbd0681 0x28c223845308a2)) (q (w 0xea40b781e10362 0x63c25582a5074a 0x1cfc3918c5d01d6 0x37438487770ed2) (w 0x3482048c4ab097e 0x1c3c53480911b6a 0x63c16180dd0e2a 0xa940768c7303ba))) (q (q (w 0x3d42558695027a 0x364c2fb40918162 0x2d1209ec41d0147 0x1dd4488805515e6) (w 0x9a4389416f92ae 0xcc2fb81ef0fa6 0x11442648c1d005a 0x5be0b7844b088e)) (q (w 0x2eec5ce8db30991 0xaf433286cb085a 0xafc489870d0ea6 0x12fc06e80ed0956) (w 0x4f20eec4ab0d2a 0x2a8463886cd085a 0x1f641988ae715e6 0x786278866c827b))))))) (q (q (q (q (q (q (w 0x2e7426488d71a3a 0x88e25580dd01da 0x223444489330a71 0x349a15fc815105a) (w 0xd0634f855b0c42 0xe46351837d0dd5 0xb041948e0319ed 0x10645ce8e0f0992)) (q (w 0x4f411183ad082e 0x3ac62e87150f2a 0x12ac0ee80dd01da 0x10b40b742238d2a) (w 0x1a545738aa10d9a 0x17dc366416f8956 0x1f5c33686af1be6 0x1e343c987910ab2))) (q (q (w 0xffc0f78591075a 0x1144264802d0066 0x3b4668844b088e 0x12ac48982c10316) (w 0x244c1608aa11bfe 0x1a5425581dd0446 0x77607a80b10122 0x1543eb89990bed)) (q (w 0x10b44ab8775078a 0x77428e851b0d9a 0x88c489818b0582 0x3d4058809101da) (w 0x13220eec6950956 0x107439b844b0202 0x3b42558c5d000a 0x77425f410181ba)))) (q (q (q (w 0x17d454f41dd8956 0x33dc2ab8ca90cda 0x261420d84f10992 0x3b406e8101173a) (w 0x7740c78ae51226 0x2c407a84ab0d2a 0x6e42c841dd8122 0x6e41608e188447)) (q (w 0x2cd433687a51542 0x374387871509e2 0xa946398c5d01da 0x1d9223ec6950956) (w 0xb0419482771c3a 0x14fc63886cd02d6 0x107428f8429085a 0x1b3230dc7c3054a))) (q (q (w 0xb0c0c581e50146 0x7aa051c417054a 0x1d940d8895f047e 0x1abc05182c10672) (w 0xffc11187a50cda 0x112c2238451075a 0x4f423e861b082e 0x1e543ec873f097e)) (q (w 0x317438487150e1e 0x3ac05880f501ba 0x31cc34a80ed0122 0x28e0ee84ab054a) (w 0x6c44b5823f12bd 0xca419c87150eca 0x28c0c782c301ba 0x77415280ed18e6))))) (q (q (q (q (w 0x24625586950122 0x132434c83f31b9d 0x4f611081f08147 0x2af41d687930e9d) (w 0x1324016803307fe 0x776000844b088e 0x15455e80330991 0x1dd44ab874f078a)) (q (w 0x367223ec00103ba 0x375c43b461b86d6 0x1d3c3ac80a28e47 0x117c32740a3818e) (w 0x1cde593884e8e4f 0x12ac5ce8c570991 0x1cdc420473b8032 0x20923b4c723107e))) (q (q (w 0x1ad435186eb0c36 0x1cec5dd461b8dea 0x24ec30d88408eef 0xa0435a88490dea) (w 0x1c8c28c883f0ed2 0x21a435a83908c37 0x378c6ae476990ce 0x186c56b87691267)) (q (w 0x1cea30dc5190e46 0xe8423e87750146 0x24c4051c4ab0032 0x28c4ab47239baa) (w 0x3d430d47698032 0x1c8a30dc0910162 0x146439b87238502 0x2fba39bc51b0a3a)))) (q (q (q (w 0x10a429f81610e46 0x146c28e87370ed2 0x1a5441f84ab097e 0x186c428883f154e) (w 0x186e04880b101ea 0x1c8e34f862f1965 0x2e9445d873792a6 0x1a3c35a86d71096)) (q (w 0x22b45d288b09263 0x24c635a824d1262 0x364a4a6c5cd0ae9 0x114411189310502) (w 0x29fa534c5190896 0x1cdc4484a7f81fa 0x1cde34788e91202 0x1c5c00d801503d9))) (q (q (w 0x367466d4a9f99ae 0x21d2553c2811baa 0x2b6643888730682 0x2bbe00c88d719ed) (w 0x2cd640d82f51119 0x6dc5a2c0311579 0x6dc5a284c89807 0x2d163a4870d01fe)) (q (w 0x191a61ec091107d 0x1a644988c558502 0x6e41e84c5787de 0x1e346018a9f0f2e) (w 0x10646d783ad0ea2 0x1b4c2f38c5698d7 0x22ea62bc6b50d1e 0x62422782c70eda)))))) (q (q (q (q (q (w 0x2bcc55381f11096 0x2af415182a90596 0x1c543d287470cda 0x1a3c34a87170e12) (w 0x1bd435a8019073e 0xb2c06d88248597 0x1ad437a893b18ae 0xfcc2558699078a)) (q (w 0x1a542618c6b1092 0xb2e27880190a32 0x24c433682cd154d 0x1bb2166c0c70f4a) (w 0x163c30a866915e2 0x28d2227c1b90446 0x1b44425857d0cf2 0x7ac0c482c70696))) (q (q (w 0xa8c15482cf15e6 0x113c3d282cd0cda 0x1a3c1c382c90dea 0x31c38a8717073e) (w 0x8840f5476d8032 0xfe41408c4d0c8e 0x163c55e824d0cd2 0x2a9e00c81b9089e)) (q (w 0x182457989470af9 0x14542ad82a9059e 0x1e9416688af0cda 0x14643b688ad154e) (w 0x1c5c1cf868f0162 0x244672813b0e2a 0x3fc06387090e8e 0x3d425586950992)))) (q (q (q (w 0x31c07f8bbb0032 0x13bc27882cb0992 0x3d425586950832 0xb2e00c80910162) (w 0x6e466883a107a1 0xc07e8cd70992 0x1ee43de8b450f3a 0x12ac34a82cb0a3e)) (q (w 0xb2e00c80910162 0x110c5348cc91091 0x2c430d86950596 0xb2e25584bf187a) (w 0x1a6466b8c6b02e1 0x2142166c1b9079a 0x2a6c65942cb8596 0xbd4448476d8d3e))) (q (q (w 0x14344a3c76d103e 0x24c656c8931166a 0x24c46f9813d0c85 0x6bc0d88cd90ec2) (w 0x1d1c3368abd0552 0x1c5c38787090f4a 0x31ac1e283ef07e6 0x1f6c28f84ef09e2)) (q (w 0x14642558b450f72 0x1a7c3ee8872827b 0x29fc1b58a590616 0x6428c813d01b6) (w 0x12ac26182cd15ae 0x251c41f413d8032 0x4be35a812f0a1a 0x66410f821d028d))))) (q (q (w 0x5cc0978df303d6 0xb3c55e80611092 0x13cc5dd866d0552 0x147c20c84ef09e2) (w 0x1d043dc87a50e8e 0x2d1438b870f0e12 0x113c06380ff19ca 0x1464255813d0992)) (w 0x97cad70032 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(14,7674638256168252850309),(17,66498963705999737574629509),(37,67103352950436192794558599),(43,8412530502476195242009),(69,900812294652559497),(70,495452590638030889),(72,756661917841793065),(80,1067447680156934276),(81,10779734350194465790613156232206352887489084334104),(88,756661918311833641),(90,9500652770468108066127486679072313332726499426308),(122,92365956767769),(123,1787959290313760772),(124,30225949715258441121996806),(128,2393559569042402349379250429296646),(129,688330328327469298499432153106),(151,1550978285951964739217750152543449749999737420564912218136),(152,9224371956933029240979),(159,626456904327851912151236673600),(160,8389492787),(183,1393938148990080048393001680256567389678788612),(184,29017724957488105341894660),(213,887308094182588581),(214,4624934149143260406514033687306397),(224,17531416839961858464342022),(238,1315885540795222867401556191796951071764848647),(240,4353873006391846387762),(253,9002857884217955917961),(260,220455974060076),(267,4295393304),(268,4612217502561206722598),(273,35667370430758767548620841),(279,77380587593330983391797444),(280,125355601207437),(290,531454995955310607),(294,141304223629408),(295,1153047413453193328),(315,1783457341564592145),(317,292766964148019217),(326,106115355779217),(327,132504104681649),(342,14905252968024146075666),(351,5192893612736230152544372312473624),(357,415985333737669005947242553385),(361,34088551759894),(365,531454996156563478),(369,105014636109975),(387,1298230213516915670685481588277252),(388,9445872510600199241915),(390,155039394127890),(398,1153056759436763291),(405,68726724976669),(416,132506655170726),(417,9335137994716411764893),(418,1139544862318362812),(432,864795044384989340),(434,1135012671898681500),(435,1130533811484336284),(436,562985690770677785),(441,174826644299830),(443,1080994217999442092),(444,1837521430901375054),(445,12953575596),(456,1153058958460068023),(465,4169432590550513066057),(478,6571758233337409888185670548127748),(510,328801260268757000),(517,72846230253987597116801177),(526,224306412503116),(551,633892399851003345053795409961),(574,1315885540795222874830707695464215449885286407),(577,1474585),(594,39881383643390443131807643919503704200),(614,1098981675319574565),(618,999917878962077846),(621,1013428127551529110),(634,8523364151435908554902),(668,77380144799411770624311449),(684,213861857525859),(693,722988418740655753939327975428),(700,1062977070777794724),(703,1071984270166614182),(720,1071984270166769830),(723,4612194981816908029993),(764,3579091736497744150552),(781,50779459684774047973294121),(797,563012082607079492),(815,1139543211641372853),(844,463918595878494230),(857,1819522427433730106),(863,74357940935341591244529842),(876,1153060608667254972),(878,972895731106570438),(886,140753462083774),(887,1135032463845720133),(900,213856219611140),(901,391858252256043033),(902,216055242866692),(903,218254266122244),(904,123314197191389660987318278),(905,213858904293420),(906,222652312633348),(907,224851335888900),(908,9076897086833690296498),(911,3252489),(912,3318025),(913,1139537714419056815),(915,77380144848956864553672903),(916,98531217871284160220946438),(918,3252501),(920,3318037),(921,3350805),(923,76472860125378540301238336),(924,3350807),(925,160630558915378554280454427525160491958278),(930,3318049),(932,3219749),(933,3252517),(934,3285285),(936,3350821),(938,3252519),(939,3285287),(941,17282032998601409581726821136954605572),(942,216057927548972),(943,14646976032994075500562),(944,217707194990636),(945,14757656497436332810258),(946,222105241501740),(947,224854020571180),(948,10779734350194465790613156232317033351931341643800),(950,9335092956520913780940),(951,4353900032388126400519),(952,213861052039244),(953,216060075294796),(954,222657145061452),(955,10779734350193136278619063769465982399115545329668),(957,855784546461073558),(958,30226134187202777844858884),(959,3187007),(964,3350847),(965,73752924623199417563848764),(967,3219781),(968,3252549),(969,3318085),(971,3187015),(973,3252551),(974,3285319),(975,3318087),(977,218259904036963),(978,224307217989731),(979,217709342736460),(980,216060880781411),(981,222108194734179),(982,192420978090061),(983,8389271629),(984,563007134804615245),(985,3318097),(987,8389009453),(991,3318111),(992,3837377668281373466665),(994,1837536825943212090),(995,1769982831532654650),(996,3252585),(997,1134992872366907445),(998,125357748199465),(999,72846230253995843654844549),(1007,8560329705973257527462),(1008,11327953574855458891011099371614608005430279217158),(1010,1040457421293019305),(1011,42540427911503349861769561325069213852),(1012,77380144857964065217847501),(1013,123710025187532),(1014,15101321420),(1015,4612194980715517452305),(1120,463924093772251215),(1121,1080990366620786742),(1122,64877494984726),(1123,8389492804),(1124,69823140833611887920095368),(1125,8302025743848535761056),(1126,35667149065308140458000406),(1127,140753462083795),(1128,8117549265122436989068),(1129,53331683188761),(1130,531458844581601302),(1131,3320805786572240232466),(1132,1013428677844287638),(1133,126456656355462),(1134,8744567407048492089396),(1135,84116934918184),(1136,4353927054535982620742),(1137,1139544860908855484),(1138,427891448395448396),(1139,33853944789827131569438764),(1140,139102986444981),(1141,8302034753247350628512),(1142,1139534415548293293),(1143,977365238222078024),(1144,468429892154368036),(1145,74357498236005668642955430),(1146,99510097608728),(1147,633901773527669415401592455325),(1148,119307280056392),(1149,1153060609204256956),(1150,8449622213886123122823),(1151,1013428127148458119),(1152,1139544861244620988),(1153,1026943867390058592),(1154,106113677860892),(1155,3172948079714691497988),(1156,702645658804617244),(1157,42540427911501234278424630092731318300),(1158,8006589573650897764380),(1159,9445872508951536042172),(1160,3320765255823988736044),(1161,35667148993257142550298631),(1162,968384434159108228),(1163,9445818463007429492911),(1164,1010193228048634083570570797104),(1165,72846082639502610793832584),(1166,9445872513898734067869),(1167,105007722922016),(1168,963854438668599336),(1169,84116263829544),(1170,8560262140434176327816),(1171,9445872508950931939516),(1172,9445872508949925167261),(1173,1080989265095893016),(1174,12819292332),(1175,8412399913481976782872),(1177,99510097723416),(1178,88521223381088),(1179,1153060607593250925),(1180,1139534415481462938),(1181,9445872513899069612189),(1182,118207768879236),(1183,84122774044758),(1184,68727060865084),(1185,7933005263191407771793),(1186,508942496047562769),(1188,1153060609338491102),(1189,900803498021822473),(1190,73753367390112428683182276),(1191,2140029502323630850052),(1192,623995533130310267332200071364),(1193,139100905971886),(1194,32989040255012),(1195,30226466255621554296102916),(1196,76473561146694288360972484),(1197,9335097462319832735908),(1198,76473634987712128386293907),(1199,531458844581601318),(1200,62871706505693199774892168),(1201,139100905914525),(1202,59380608049220),(1203,75566866777478066511241399),(1204,9003074085041039229010),(1205,3837377660034230853670),(1206,4169419059958408093734),(1207,76473634987712128990462130),(1208,1026930679088717888),(1209,51682885550135),(1210,8855464076159572877366),(1211,62128917127200),(1212,633898146676441616215547707565),(1213,9445818464106941382829),(1214,633901471333153050184327495884),(1215,16845750444),(1216,562985691106377760),(1217,563017031214440493),(1218,6778667081),(1219,12080873497),(1220,14026547232),(1221,15905824890),(1222,16845873277),(1223,8855464086055177527368),(1224,1026930678283411508),(1225,1026930678417629238),(1226,68727664689229),(1227,1040433780048076967),(1228,4169401049959085973512),(1229,4169401049959085973529),(1230,125357747904517),(1231,35667370430758767011749926),(1232,4612172464368527114300),(1233,103915996954781),(1234,8389287996),(1235,8389165116),(1236,508962288599375942),(1237,1130537659506532516),(1238,73753035317191154129543332),(1239,109961632350233),(1240,8117414157133615865989),(1241,1098981675319459891),(1242,756683907134595081),(1243,9335097462319832473764),(1244,9445602263833278414911),(1245,14966071328),(1246,1613906),(1247,247715573369208839),(1248,1153060609338491070),(1249,8389099571),(1250,8523260544995784310824),(1251,391858252256043030),(1252,68727664943205),(1253,563017031214342189),(1254,9297861653860683423776),(1255,7084252354570109820981),(1256,554007631661555782),(1257,9445818464106941358256),(1258,13825794191),(1259,4169292949822187552793),(1260,3837251556495415623705),(1261,100066027552793),(1262,4169432575156477370376),(1263,8523413684433733386406),(1264,74357239914028594649227462),(1265,9076811514592278274246),(1266,972895730301067411),(1267,1126023616330735799),(1268,463926291520200745),(1269,35667149065317486306836487),(1270,8781695141208258961583),(1271,77380587593330982452273328),(1272,77380144799408473029337248),(1273,77379554476576516559077533),(1274,9076870067985173766183),(1275,4169432575156343152648),(1276,75566940564452161588019367),(1277,126457259827241),(1278,9445872513900143747260),(1279,1153058959735447742),(1280,53331481894944),(1281,6308945942),(1282,4990067045656851374555240179499174),(1283,8560329707622726180999),(1284,77380144857962415681773744),(1285,1013428677844189334),(1286,3837283095438514528273),(1287,508966136420106257),(1288,131956697014313),(1289,68009493737162027396350088),(1290,4353927054535982620710),(1291,1126035161672564847),(1292,1080943079768596521),(1293,74357940935336641697374386),(1294,56631627399206),(1295,1108018015457779889),(1296,6494006103054195196039),(1297,1153060608801169580),(1298,139101174472878),(1299,9076870068535266418886),(1300,8855301925678172479529),(1301,9297978754048064987190),(1302,9445840983753674440876),(1303,309519165997544756919897989124),(1304,9261364533069014925476),(1305,9445818463007429943472),(1306,77380587615845131224563894),(1307,508942496181780497),(1308,1080989266974941236),(1309,1080989267109158966),(1310,15302459497),(1311,131956697792617),(1312,131956831232101),(1313,1085491220020134095),(1314,4169432557562009690129),(1315,454896551270432809),(1316,65893393982526506971316364),(1317,508960089106292761),(1318,7047444454062500708488),(1319,563009334029361188),(1320,373841655125557252),(1321,4169432588350818648072),(1322,62128917159968),(1323,31131979875570177766735876),(1324,1153060609338359998),(1325,626470504595802700874704461969),(1326,19345063877848428137775132),(1327,1837530776884428881),(1328,463926292258414633),(1329,3173083187703512612868),(1330,283758665985802284),(1331,37478951172067865758367772),(1333,257510570782376071020819980296),(1334,2393579367619369442409394106056708),(1335,508942496047636512),(1336,309521885084402108867679502342),(1337,292758717542432797),(1338,37782916647936049514119196),(1339,4353710854812276629529),(1340,139103120662711),(1341,1842002486311985160),(1342,15301681193),(1343,531472588946726931),(1344,531458844581371923),(1345,1000293032796868319265371406386),(1346,12953575478),(1347,77380587588827933520355534),(1348,77380587521269540660183197),(1349,3837386691973973729321),(1350,77380587633871627382005948),(1351,972895731106570441),(1352,105563585773593),(1353,468429891953041416),(1354,6778708041),(1355,4353679326865501896711),(1356,4353900032388327940143),(1358,1139543212782264511),(1359,8295797713178085907367099583741958),(1360,8389353532),(1361,9076883578784056942758),(1362,539803519761609985081052635269),(1364,4501537032622733484087),(1365,138548935098393),(1366,563012082808430628),(1367,175375997321260),(1368,15053106176230070952017),(1369,288265014660677676),(1370,288265014862004268),(1371,8389099579),(1372,8389091357),(1373,247606143699950350403966746630),(1374,722988418703555085364703068164),(1375,1126030763626258622),(1376,1139544861982597308),(1377,14905527725537117085744),(1378,1277977),(1379,33852284393686771224117264),(1380,4353679326866038972454),(1381,5608368697541545656344),(1382,37480832969667857997201452),(1383,252570296269197233570323677188),(1384,1135039613288546406),(1385,1139545961830138078),(1386,6778740809),(1387,141304223498304),(1389,1139543211775811774),(1390,118209782145156),(1391,9445872511701120458959),(1392,30239858483222),(1393,9335151485721131761828),(1394,68726456885325),(1395,8389140539),(1396,486445941273698340),(1397,35667149065323536439697440),(1398,92369178132567),(1399,252566972055243693869542555654),(1400,860252403705200678),(1401,1819489987478298665),(1402,1432212305764409390),(1403,9445818460808339390640),(1404,486445941273698372),(1405,74357830281905344559374511),(1406,563005483389517861),(1407,12282404928),(1408,9445872497403912167588),(1409,200664764760108),(1410,307042983687456031321362907180),(1411,141295566585920),(1412,1153054011261960382),(1413,9076870067985376272585),(1414,1085494518957662409),(1415,56631627014151),(1416,3837283095438648746009),(1417,108312969494662),(1418,247720521641435143),(1419,57177356419077),(1420,76171551048213166906933438),(1421,60480052568102),(1422,64986478234348858208944182),(1423,8892371097102147199144),(1424,8892199942722308931744),(1425,126459138875433),(1426,1008928926910218396),(1427,1139543211775549621),(1428,139104395632813),(1429,19608202248872189333364267682101248004),(1430,515045322516465967765447049350),(1431,8892371097102147199126),(1432,609134207365628272593222172822),(1433,1108016365452378302),(1435,745540),(1436,76473561164703735578198173),(1437,1108018014384038060),(1438,9445818460256838688944),(1439,1085494517548261569),(1440,9445872508951535780027),(1441,9076883578782177681577),(1442,534943489022271305158343104555215197716484),(1443,9335137992514435580061),(1444,9076798001593969721415),(1445,9076798001593969074199),(1446,563012082808430660),(1447,981902929958609095),(1448,8389492827),(1449,563012080190726176),(1450,8523395679932774949014),(1451,70126220951332925597876358),(1452,8560262142083443769477),(1453,12684599404),(1454,77380476935390587122335950),(1455,7969916788280344584325),(1456,8191327264457543311495),(1457,8523395679932774531204),(1458,9298244508218461790415),(1459,8117490733720645378193),(1460,117658213859353),(1461,15053002578593220976646),(1462,3837359659931050475552),(1463,1098977826827436093),(1464,2398355982998862823446),(1465,2988701341748555882518),(1466,292185285143143903719556767776),(1467,4612154448320548937801),(1468,12027664488512367419431),(1469,277331515718200808123054522372),(1470,33853944789819434585333821),(1471,8389435469),(1472,4706088535477877643381044008779910),(1473,463906499438460975),(1474,4353895502396998729735),(1475,2089231806845254059076751080964100),(1476,4353900032388126875727),(1477,896273505820680260),(1478,806211411428261970),(1479,15905824828),(1480,120411020517574),(1481,531458844850053158),(1482,609133601721721462314133585958),(1483,563017030878896181),(1484,1076486768202145926),(1485,122608969900183),(1486,1992356458997280194564),(1487,53332622712861),(1488,905307647540011140),(1489,1004367593928802374),(1490,9445872513900143747292),(1491,132506654875825),(1492,468429891483254792),(1493,77380144830940816776732848),(1494,1067410293070250052),(1495,74357129233564152391721113),(1496,1080989266169634856),(1497,1139541563112169662),(1498,508960090515644448),(1499,62128916791313),(1500,126457260343401),(1501,30225949719762040749342724),(1502,73753367372096930460377261),(1503,9003074085041173471396),(1504,10219933115482406223945),(1505,37480832969667857997201445),(1506,1842020078028251140),(1507,70125114020586610859188256),(1508,1035925232349929606),(1509,77380144848956865694474416),(1510,4169459613797343305745),(1511,68723839180832),(1512,4549520820162584166756829808136070073176989734),(1513,77380144799411771564171424),(1514,34088551882774),(1515,77380144799411771899830473),(1516,139104396026076),(1517,8892344075504718184593),(1518,74357719601440902302261449),(1519,1044962122311262409),(1520,1153058959735447774),(1521,4353872999243007352887),(1522,66498963782546637051805829),(1523,8781695141208057897161),(1524,1153054010859184318),(1525,139103590424749),(1526,1139544861244358813),(1527,76471273520681237493497884),(1528,292768063391268881),(1529,8818075149170713051206),(1530,77379554490089513994952861),(1531,9076798002144061571207),(1532,76473561187228334476247204),(1533,9076770979996205637767),(1534,67624126308374),(1535,4501537032622733451317),(1536,1130525566757953671),(1537,5922721126020224298640542076559364),(1538,68010268698602297154412704),(1539,138554573168781),(1540,9445746396616225120416),(1541,9445746396616225120464),(1542,77380144857966262831538351),(1543,8892362091551219982469),(1544,9003056070092773687460),(1545,1013430877135978650),(1546,1139544861982818492),(1547,65289669010057028514816133),(1548,8781695141207319584934),(1549,9076798003793396162695),(1550,4169459613797343305769),(1551,562985691106394148),(1552,1040449724912705683),(1553,72845344589573134576918664),(1554,68726725025851),(1555,1139543212245295261),(1556,9445818460806728720560),(1557,2597141),(1558,1049465172316979241),(1559,436884902144081949),(1560,9445818460806795878576),(1561,609136020754362200886062203080),(1562,1108005919353659542),(1563,9076798003793396162710),(1564,72846340934460285912645768),(1565,5132068673496107718019775329861680),(1567,7932955736241568268438),(1568,9445872506202152755387),(1569,1013428677843796115),(1570,9335137989765655986204),(1571,553978492321488928),(1572,71637415128356456089854150),(1573,1013422626637562001),(1575,5839044630),(1576,591805464962424588981524570308),(1577,1071984270166999238),(1578,4169450606598088564777),(1580,79171347292193),(1581,83569393803297),(1582,27447959558),(1583,71636529450430094686429326),(1584,123709689569481),(1585,131956831232073),(1586,77380587633871626241040558),(1587,8302034750497363517593),(1588,73752924623204367514050724),(1590,68723503636517),(1591,131957436235919),(1592,68723033915437),(1593,391858251249369095),(1595,72846562344937562689806512),(1596,1013428126947401881),(1597,1085494519158989001),(1598,74357940935336640959070380),(1599,9335097462319832539309),(1600,139104396042430),(1601,62128917061649),(1602,74357719556396108056346774),(1603,53331213156369),(1604,1153058959064285374),(1607,131957302001805),(1608,1751935443647545390),(1609,9335160519309470974141),(1610,7969898756287098986646),(1611,141574580478012516496840492885108947304454),(1612,114905475432480),(1613,436884902009765913),(1614,8560262138234817019975),(1615,34088551882790),(1616,112163609419941),(1617,77380587593332632860598448),(1618,77380144799411771630887057),(1619,1153056759436787835),(1620,59380540940324),(1621,3837386693623442481193),(1622,72544293960510362747142301),(1623,633901773527669423098173849757),(1624,3800484172986658922532),(1625,1139545961628704990),(1626,9335047902374241239068),(1627,1153060607526084765),(1628,2990417),(1629,1153060606586691772),(1630,121509458256037),(1631,531458295094239270),(1632,35667149065299893718212646),(1633,9335151503865019818162),(1634,9445872508950931742893),(1635,1139534415615705294),(1636,139103322218702),(1637,9445818456958974501009),(1638,255042852133805447216663412740),(1639,869278294590521368),(1640,432397797070323788),(1641,999919528229519510),(1642,30226171098706973040885764),(1643,531472588476825619),(1645,1918587497650707283972),(1646,3837314623934776664072),(1647,10773348927599706152964),(1648,14315123789751604518916),(1649,14362787959),(1650,3209981195394148917252),(1651,76473782561670216627486877),(1652,1013428127752831126),(1653,77380144799411770892746909),(1654,123710025089228),(1655,68727664549933),(1656,999917878961823879),(1657,999917878961578119),(1658,8523409192380991725769),(1659,30830486416546749686530052),(1660,123709689569425),(1661,1035953270835454006),(1662,1135000023151853592),(1663,35667149065323534828773383),(1664,405366852517535750),(1665,8892402627796626940069),(1666,21761550277852453192908804),(1667,4169459613798484222000),(1668,77380587593335931865243849),(1669,139103053660317),(1671,122610379243724),(1672,2292159902540267738383500297412612),(1673,35667370430758766541848598),(1674,999917878961954963),(1675,77380587593332633129058480),(1676,8191327264454791602311),(1677,477901076598062975933941399685),(1678,3689794718938675339317),(1679,1918587497651042828292),(1680,1783478785128718412),(1681,9224480053219892322476),(1682,4612194982366663966756),(1684,30830929165428868883472390),(1685,3837386668332997222408),(1687,463904850171043881),(1688,1153058959534121150),(1689,31434395815932269334568977),(1690,4353823444801282973703),(1691,604186074354943536044875022504),(1692,4353854987594686193683),(1693,8892402629997261234384),(1694,7969700589106730508424),(1695,31133566525269388095316006),(1696,1315079681447624741),(1697,468429893160902701),(1698,70125630574459423940616337),(1699,25994783138088232987705348),(1700,309512213530320782689804173358),(1701,436884902143983641),(1702,161082346160172),(1703,17531343052985563626119172),(1704,12953264180),(1705,3837251556495415607321),(1706,201764276387884),(1707,90713736257586),(1708,279808000370424894123485380652),(1709,14942326625993236824068),(1711,468429893160738821),(1712,463926292795170823),(1713,68010268698602296885641361),(1714,143617668984422448746939432964),(1715,508942496182009897),(1716,531476438915145753),(1717,51682885247001),(1718,140753462083647),(1719,51682885427225),(1720,563012082741321801),(1721,508942496182009901),(1722,563012080190865453),(1724,56631627538439),(1725,68727664730189),(1726,4538430527368699109414),(1727,4353895519989520474131),(1728,14647106637931078631428),(1729,4353900032388126728239),(1730,35665710034617308832768041),(1731,2393537277658033766501095275806724),(1732,436884902143926289),(1733,7933005268139679883414),(1734,218256615030790),(1736,807168341448865030987638505513),(1737,508963938873499696),(1738,508942496181723153),(1740,9500898103172103058312315274605533783402658070532),(1741,3837233542096905895941),(1742,35738289045533),(1743,4353859491194313760790),(1744,531472590289100822),(1745,14499388562457818710020),(1746,15089828495700107870212),(1747,1139545960756265150),(1748,19608202186965514818696072651729846276),(1749,1012670619247540833861540921348),(1750,11953940569759406424068),(1751,15052993566995785515012),(1752,3837386685925183266823),(1755,1013431426824650909),(1756,594265624577617304826616905769),(1757,292182866996307241781923774486),(1759,1153060609002889438),(1760,132506654851196),(1761,132506654310463),(1762,6612357715470792687868834457649158),(1763,123709890871453),(1765,74357498236005667501957255),(1766,1783494176277905452),(1768,2089311044680134223620899460161575),(1770,57177826205701),(1772,9334872255941459755036),(1774,123705863905296),(1775,508966138500735047),(1778,9335079443514820132892),(1780,132506655170758),(1782,30226798351064124178899015),(1783,69219120609620348250325016),(1784,168799662134187121256359732244484675026994),(1785,1783487578738401321),(1787,9335047906772287815708),(1790,141569428867573553478963633728785825710084),(1794,292768064599228445),(1795,243207575561093124),(1798,12952436760),(1799,309515235992425754702242693124),(1807,4415689118737930970432831653042667662799323140),(1808,1783460090947706924),(1809,4353872999243141570610),(1810,35666927609797616454746150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076024,get4 s2076024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212441f8cc90e6d 0x4bc221844b089e 0x2532097c51915ae 0x21d4346813d8ab6) (w 0x5ce438887311ba 0x2b8413b8215158d 0x300c6c882a90e96 0x2bbc46b8c731226)) (q (w 0x642558b450f32 0xaa43a58df2843f 0x1e646398c031b22 0x12ac5a28aef11ae) (w 0x23a441f42cd8032 0x2c409784be8617 0x12ac30d869501ea 0x76404886c10596))) (q (q (w 0x624571813e825f 0x1a3c15182cf03d6 0x113e1548e24827f 0x1f1413b813f0cd9) (w 0x1b0455e8d05089e 0x1c243a3870f0e2e 0x341414381f0827f 0xc140cc814702be)) (q (w 0x19b43e2830d040a 0x1b0409f81b1059e 0x1d1c002873d0e2e 0x90430f413f8e12) (w 0x10bc09f863f0c8e 0x132421483a1085a 0x1c5c57787a5083a 0x4bc28d851d19b6)))) (q (q (q (w 0x1f6c3b5839f0162 0x1b0430d8019168a 0x12ac0ec80f50122 0xb3410f413f8d2a) (w 0x12ac09f80ff0992 0x1b0430d80910d2a 0x2c4097851b0a3a 0x2bd4336413f83b2)) (q (w 0x1e843d48789028f 0x388c6f8421f8f32 0x87c1e883a11bda 0x335c53f84c90362) (w 0x4fc00180fd0192 0x24434a84ab107e 0x146c28e86c10c36 0x4fe0ec80b1025e))) (q (q (w 0xe84682815f0a7d 0x146c28e841d0852 0x2a7c66d80b1025e 0x27ac3848747157a) (w 0x24407a869519ae 0x1b0430d80190372 0x12ac25f813f03b2 0x584500841c827f)) (q (w 0x57e00c8cdb0e2e 0xe8429f838d1b21 0x11f426482d30852 0x1e640af80ff036e) (w 0x24434a84ab168a 0x1474360861b01ea 0x4fc0ec80b10a36 0x19b210fc019025e))))) (q (q (q (q (w 0x37c213bc7a90f8e 0x9dc3cc83d10742 0x32453f84c906da 0x12ac10f800301fa) (w 0x1474360861b0d2a 0x764058812f0a36 0x87e25584bf027e 0x2af421483f91775)) (q (w 0x5843a384bf0a7e 0x27ac58b8cdb0e12 0x4fc10f81b919ae 0x12ac360861b025e) (w 0x76407a80910d2a 0x3240a38a7e825f 0x6454f87170362 0x1d340cc413f8f12))) (q (q (w 0x8840cc41478e5e 0x19b41818762843f 0x87c3a3874d0ab2 0x1da42788b511542) (w 0xc00c861b01ea 0x2c404881dd1226 0x9de34a84ab03b2 0x132433683f30eb5)) (q (w 0x12ac39d80c70192 0x76404880f50d2a 0x156433642878032 0x33541d680c90f1a) (w 0x12ac3b484f1050e 0x3d404880b10d2a 0xa1e13b801903b2 0x9dc1438e071b3d)))) (q (q (q (w 0x76407a80190162 0x2af213bc4ab0d2a 0x36442648033005a 0x1322143c91319be) (w 0xa1c70382cd87a2 0x1ee43de87490f3a 0x105c20c83a10a3e 0x3d434a84ab04ee)) (q (w 0x640ec80910162 0x3d4048821684ef 0x1abc554421783b2 0x1a6406380ee850f) (w 0x6420e89570e66 0x36c43a68cde859f 0x3bc66d872f1226 0x3d404886950956))) (q (q (w 0x24cc41f430383b2 0x77470384c8860b 0xc120eec4170896 0xc360ec809101ea) (w 0x11f446b8c971a51 0x24405886950956 0x6d46c844f383b2 0x1c6c3ae87970ab3)) (q (w 0x381c03384c90e3a 0x190e48981eb03e2 0x19c264855903dd 0x1cc40778003018e) (w 0x1d3c3cb87130e42 0xe3c32181990e8e 0x1b340b08169066a 0x28c214842d0a7e)))))) (q (q (q (q (q (w 0x147404880f50ed2 0x76457380b10a36 0x1a5425f8019042e 0x2f3c0b740a38956) (w 0x36c0b0833702be 0x146c28e80f50122 0x640ec82170162 0xc0a0b7c4ab097e)) (q (w 0x57a2acc6951afe 0x190e53f82d3036e 0xcd40f8821f0d99 0x24443a58af307e6) (w 0x1474690877512ae 0x1b32390cae70a36 0x10a4216853f0716 0x1324321836f0e42))) (q (q (w 0x64051816f19ca 0x12ac28e851b097e 0x3d404880b10d2a 0x1dda051c21703b2) (w 0x2a84366842d08fa 0x36c0748337097e 0x24405886950956 0x5be10b81d901ea)) (q (w 0x1d740cc81b503d5 0x1d2457986cd066a 0x33443dc87bf085a 0x24405882770a3e) (w 0x12fc00c8ae70146 0x1c8625581d9042e 0xc489814701dd 0x87c13481ea828f)))) (q (q (q (w 0x36bc2c387510ece 0x33bc26486990cda 0x13c45a880c70192 0x9dc39083030832) (w 0x28c04880b10d2a 0x12fc00c8ae702de 0x77425581d9042e 0x1a5425584bf0032)) (q (w 0x76404880b101ea 0x367416881ea82df 0x13243a38af3043e 0x31cc22587090e2a) (w 0x1b343dc86650a3e 0xcdc5a28aa10d92 0x12ac06d80e91572 0x76404880b10d2a))) (q (q (w 0x7760b780a3042e 0x1ef43d181e10a3d 0x335c0d882090ec2 0x112c0a38cdb0192) (w 0x33420a3cce50992 0xcd455086cd085a 0x156457380a3028e 0x6467284c90896)) (q (w 0x3d40ee8091097e 0x12ac34a821702de 0x1d92051c1d90162 0x11f40af414786de) (w 0x14fc25f842901b6 0x24434a84ab02c2 0x2c428d851d01ea 0x85c0ec80a30596))))) (q (q (q (q (w 0x13cc0648df082df 0x190c1b684c912ae 0x12fc0b7801919ca 0x2c428d851d0956) (w 0x1a5407a80910596 0x85c0ec80a30c36 0x173c3108c5283bb 0x10b462a88a1117e)) (q (w 0x156c0ee84290742 0x156426488bd0776 0x12ac25f801919ca 0x22e430d80910d2a) (w 0x28c09781d9042e 0xb426440a382de 0x2a640f5412f83de 0x112c6948dd11222))) (q (q (w 0x17d44898d1f0992 0x1b2436686af0ad2 0x3d404880b11542 0xeac4c28ae503b2) (w 0x28c2558695097e 0x19b40648cda82df 0x2d442b485611226 0x31c6dd41dd89e2)) (q (w 0x82601681ee83c3 0x362403342778066 0x6d450a81ef0496 0x3bc6cc87670006) (w 0x1c7c3968af3066a 0x261457383ab02de 0x12fc690841d0eea 0x1a54255851d0a36)))) (q (q (q (w 0x2b9407a80910162 0x4ba0dac1d90146 0x1c4c579844b0366 0x336c39587310ee2) (w 0xcd40ee81e101de 0x12fc573816f0756 0x2c407a86950956 0x7640518ae50122)) (q (w 0x5be186812f836a 0x36740f582430ec1 0x17d44898dfd0e1e 0x1b3406d80e90ad2) (w 0xcdc55c8985097e 0x3d434a84ab02de 0x5be0ec830d0146 0xdd42b083010d95))) (q (q (w 0x1c442788789027e 0x29fc0d881b91a52 0x2b9434a800319ae 0x28c0b784bf130a) (w 0x764058844b0956 0x63471081ee827f 0x244c01882a905a6 0x336c3968c73036e)) (q (w 0x3394264813f01de 0x1a5425584bf0756 0x5bc0ec80f50122 0xafc449413f8146) (w 0x17d41438e1e8367 0x387a0dac70f0ac2 0xcf436541dd8e1e 0xcac2b681dd0cc2))))))) (q (q (q (q (q (q (w 0x6d634a8913036a 0x2b942b48b510f4d 0x36c07481b50e1e 0x3d409f8985097e) (w 0x5bc05184ab03b2 0x2d411f821883bb 0x114c3668143028a 0x1d840d881dd088e)) (q (w 0xa1c0c680b10e1e 0x6d42b486950aca 0x3d44c280db01d2 0x4fc25584bf03b2) (w 0x31ca05ac0a302de 0x6d42b480b50282 0x261425f80db01d2 0x76407a84ab027e))) (q (q (w 0x6d205ac0a302de 0x36c074833715fa 0x12ac4c284bf025e 0x28c0b781d901ea) (w 0x2cac16640b5816a 0x1d92097c00301fa 0xb4c0c68d91047e 0x244c6b084c90552)) (q (w 0x1c3c07f8c73036e 0x34843ba879b025e 0x4be34a851d0a36 0x34a42ab8ac30cd9) (w 0x57c26480c90fc2 0x4fe3ba86951c0e 0x5be3598325188d 0x19b43af82ad1c09)))) (q (q (q (w 0x3bc2b2816102de 0x1cb409f80031226 0xeac1d48d210eea 0x1a542558985097e) (w 0x2d405180f50122 0x764058851b0a3a 0xea4097413f842e 0x12ac4c284bf0756)) (q (w 0x4fc0ec80a30162 0x2d605a8850825f 0x1b4c24e84910c1d 0x1bd435a88ed0a92) (w 0xbac420413f8d1e 0x3d60ec80f5101a 0x5be234849d1b71 0x76404880f5107d))) (q (q (w 0x13940b7854881eb 0x6d60ec8aec82df 0x20920eec12f1091 0x139454441e19276) (w 0x23e409f8844850f 0x2d42af85191992 0x110c0ee81b5130a 0x12ac25f83a919a2)) (q (w 0x764058812f0146 0xab40b7886a855b 0x110c22886f51992 0x2c428c809119a2) (w 0xea44c280b5025e 0x12ac0ec8217097e 0x5be0ee81b50146 0x6e430a8d6d1a7d))))) (q (q (q (q (w 0x1db210bc519011a 0x2114426813f0a1a 0x146437a821711f2 0x5bc277883f0abe) (w 0x3d409780b10122 0x6d40518985016a 0x2460ec84ab03ba 0xa941d48c731a01)) (q (w 0x28e2558811097e 0x20f2058c4831019 0xa9463940b58122 0x112c22383fa81eb) (w 0x4fe07a8c5c825f 0x5be04385df1871 0x6d629f8a551a21 0x77605882f315d9))) (q (q (w 0x2aea10bc39f0f15 0xbe405a42ad98e2 0x5aa0eec1dd057f 0x85448c427384e6) (w 0x3d41618c5d1576 0x37404884ab054a 0x67430085788597 0x2d6c16342cd8bb6)) (q (w 0x15ec2bc86870bce 0x1d0c13987608607 0x7760ee884284e7 0xc36351892d1459) (w 0x1eac0de86190b21 0xbcc41f432b9a3a 0x19f41588a3488a7 0x32cc3248cae88fb)))) (q (q (q (w 0x1b5c36c866f0d1a 0x204a279c54f0d6a 0x186e433855981ca 0x1c3a09fc4ab027d) (w 0x35c07b81211a6a 0x1a5430d813f1022 0x1c3c07f8ae081ef 0x1a541b78a7f072e)) (q (w 0x1b2e5e787648c87 0x14d469080f70839 0x6428d851d0852 0x37415282ac81ef) (w 0x28c408833101ea 0x186c07b88d31046 0x12fc28d851d0122 0x1a644ab40a38956))) (q (q (w 0xab657386ca81ef 0x179c3328d570af1 0x190c15645358d92 0x1b2e43288550d33) (w 0x1acc388c5f50d99 0x161c3b282cf0cda 0xdbc1b6838b0386 0xc1558a7f19ae)) (q (w 0x1dd4396875501de 0x6428d851d1a42 0x15a40cb42cf82c2 0x34841618c710e96) (w 0x1b34364842d0cca 0x1c7e43288530662 0xab41cc823f0729 0x1c8643388870662)))))) (q (q (q (q (q (w 0x4fc32182ad10ed 0x12ac25f80190e42 0x339416784c8855b 0x1b32321c13f059f) (w 0x219c44387218662 0x1b341c58bfc8e5f 0x21dc67287319af6 0x12ac25f842d0032)) (q (w 0x1cdc39088508e6f 0xb3e0b082ce8e6f 0x1a5469087750d96 0x1b2e00c851b0a3a) (w 0x5841c58ce517f9 0x10b46bd853f0d9a 0x248c43286cb0852 0x6415d82f705d6))) (q (q (w 0x1b2e08b84ab097e 0x31c416185690bed 0x1cbc19886c90cca 0xbc408b892319fa) (w 0x1f5c15681610c86 0x1474690841d0eea 0x1c7c17881170a36 0x12ac25f80190d96)) (q (w 0x1cee04881dd0d2a 0x14fc39781610e6d 0x132239bc429085a 0x2f1409087170062) (w 0x1a54255816701ae 0x204c16786988e83 0x10743ba87411046 0x146c28e86951a42)))) (q (q (q (w 0xb3e25584bf0032 0x12ac25f842d0e61 0x1d3633282c28e63 0x17a42f886c9032e) (w 0x221c39788850662 0x1cc2321c64310ce 0x208c409816119ca 0xb3c21488d30a7e)) (q (w 0x6404882bb0d96 0xb3e0ee84ab097e 0xab431b81610c85 0x10743ba873b0e96) (w 0x146c28e80911a42 0x12ac34a84bf0032 0x77416780a3022e 0x24641c782ca8147))) (q (q (w 0x1cdc05142ad827e 0x77425584bf059e 0xbac1748aec8147 0x1d04214841c8597) (w 0x12ac25f801911a6 0x190e16580a2859f 0x190c38f82f10162 0x12ac25f80190146)) (q (w 0x2032051c1dd0122 0x36a467b46438e16 0x12fc69a83f314e2 0x1a542648cef15ce) (w 0x350c3b246cb8956 0x3654142836f0732 0x19b42ef82a9117e 0x31842ab8069081e))))) (q (q (q (q (w 0x3e44508cf70e36 0x34d41f987090e2a 0x3ec1cf8121009a 0x1a634a870b0776) (w 0x191a1f9cda90ec1 0xaa41f9827d0bda 0x1ed4336870f08fe 0x22fc6d585571af2)) (q (w 0x103c46485df117a 0x26143778c61010a 0xeec07d839f0abe 0x1a40b188090e16) (w 0x12fc00c88b301ae 0xfce25580910d2a 0xdc389836f05a5 0x11fe0778cdb0e56))) (q (q (w 0x15842c387670f49 0x29fc66b866d06de 0x1efc34c471f8192 0x339428f87310f76) (w 0x105c00c86cd066e 0x12ac25f842d0832 0x12ac22586428a3f 0x17dc1f786448c87)) (q (w 0x1f541238cf7159e 0xdc3878a7114da 0x4841c5838f05a6 0x132438f847f0d96) (w 0x2a84677833719ca 0x190c66884f116a2 0x6415d80a31082 0x1a5457384ab097e)))) (q (q (q (w 0xbdc05a447f83ba 0x15ea23fc47f0c87 0xc8434cc2c70d0e 0x21540cf86910bba) (w 0x147c440887b0d9a 0x11fc1d483a1085a 0xaec05181dd0122 0x11fe25584bf073e)) (q (w 0x17746308085081d 0x1c7e2e88c108d97 0x1b2c45083c3117a 0x22e4404819f0d22) (w 0x13c403483f302c6 0xe7c0ee8cd109de 0x28c45984bf0032 0x1c2c22583bb01ae))) (q (q (w 0x24443282f71046 0x1a6255847f110e 0x156c45e83cd02e1 0x67c34885dd0af6) (w 0xea41d088b91142 0x35c38580690832 0x219444382f71046 0x12fc1cf801908fe)) (q (w 0x1a605180910956 0x15e42c585d11105 0x3344440844b08a2 0x198416181890ad2) (w 0x179c3648aa10cca 0x2154433872f0662 0x12fc1cf80a30122 0x12ac34a81dd00d2)))))))) (q (q (q (q (q (q (q (w 0xb0c2b48aba87e7 0xa94390833118e2 0x12ac25f80dd01ea 0x2441f9883f08ff) (w 0x147a1f9c1dd00d2 0xfcc216872f0e42 0x77403484bf0146 0x139464a43f38956)) (q (w 0x2aec10a83928a3f 0x6f43d546cb8586 0xcb435987610cda 0x2f4416886cb0646) (w 0x3c428f86ef0abe 0x334422584510992 0x24443286950956 0x1eb438a870f1166))) (q (q (w 0x70a397c7c3054a 0xb5c16c836f0b0e 0x283c30e45878986 0xb441cc859102da) (w 0x2aec36582150442 0x1d920b6c2a50586 0x5b4168c323065a 0x22842af87ab1706)) (q (w 0x1324078851f0dde 0x106c278866d0b0e 0x5e43a187590e5e 0x20ec3f1870f0e2a) (w 0x4fc07a82a51046 0x22cc07280eb01ba 0xfcc432888710ee 0x12fc00c80a30122)))) (q (q (q (w 0x12ac34a81dd00d2 0x2c41f9c2cb00d3 0x1bbe3a686c88837 0x1c84198872f8ad2) (w 0x20fa398c2f110a6 0x1e4c1de473787e6 0x65c264874f005a 0x31c4161844b088e)) (q (w 0x2a84080866519a2 0x1c84198842d0d92 0x106c08b87310e6e 0x12ac25f801907e6) (w 0x28c0ee80910d2a 0x1a642880690592 0x28e27280871235 0x18bc3168cc718c9))) (q (q (w 0x1ad434f8cb314b2 0x146c16741018dea 0x7f420842cf8a3a 0x19b415181fb058e) (w 0x1a3c34a84ab0aae 0x104415181fa83fb 0x22bc67b85d718e6 0xd740fe88990776)) (q (w 0x130427488991066 0xeec576868f0956 0x78637a81e083f7 0x112c66884f103f6) (w 0x1a435a8dd90e16 0x35c07080e3130a 0x12ac25f83a9073e 0x7ee0ee880d059e))))) (q (q (q (q (w 0x15e20fec1630fe5 0x10921dec5db0bfa 0x177434c43f38c12 0x20cc44c819f06ba) (w 0x32ca20dc68f115a 0x18fc2bd86150cf2 0x20d441c85dd033e 0x106c37a893b105e)) (q (w 0x334446b8429085a 0x12fc1cf868f0a32 0x13a603486b50956 0xb1c38a87ab1719) (w 0x67c1ae83c50786 0x1a3c45688330836 0x1ad434a84f103c2 0x31120f0c4ab0e16))) (q (q (w 0x235c27486f31216 0x14646ec870b03c2 0x38400c82cf00d2 0x77425f839f01ae) (w 0x112c38541e18956 0xb3c0708dd903c2 0x77425581fb101a 0x7861658aed00d2)) (q (w 0x13242c3836d1505 0x339400180c914fe 0x190c0f040c981de 0x5be272816e83c3) (w 0x8ba0fdc5570add 0x3ac408422f8de6 0x2072167c9871016 0x78405843c581ca)))) (q (q (q (w 0x49c64e84c88837 0x4fc06444e981e2 0x1dd420e872d0eaa 0x147434a84ab1a42) (w 0xea442540c98a36 0x1b04048813b0192 0x45c25584bf0032 0x774034841b1082)) (q (w 0x21cc1dd88c88d33 0x3fc6bc84690992 0x26440af853f010e 0x4fc0b080db10a6) (w 0x1a541d4841d0192 0xe7c03486c10122 0x12ac0f084bf0032 0x146c28e841b022e))) (q (q (w 0x3ac41a473183ba 0x210434c873110e2 0xe1c17d469983c2 0xb4c01b8cda8e63) (w 0x21d4323838d14fe 0x13241dd840f0942 0x33943fc80870bba 0x213a39bc11710d6)) (q (w 0x1cdc1568845045e 0x10b429f81690e62 0x4ec06484290742 0x1b0428c80910d2a) (w 0x12ac25f8019073e 0x210428d851d022e 0x77403481e10836 0x3da398c6990abe)))))) (q (q (q (q (q (w 0x57c214817301fe 0x58406d853f036a 0xe7c36084ab1052 0x8bc41c40f78032) (w 0xe8429f882f055a 0x3dc07580c90852 0x210434c855f0e62 0x1464048851d0a36)) (q (w 0x641cf80690d82 0x12ac0ee81e1097e 0xa1a064c41b022e 0x264407bc6f502f2) (w 0x3dc42c415f90de 0x36fc45740f790ba 0x5ce078851f1162 0x112c22884c911c2))) (q (q (w 0x13220dac24d0a32 0x19b42c3855702e6 0x9340da8cd109e2 0x113c3b041738a32) (w 0x9c413e85610386 0x11446c9863f11c2 0x19020dac44b088e 0xdbc138895f048e)) (q (w 0xb0c191832d0ec2 0x13c433685610aca 0x6d615281b519a2 0x112c22888e10385) (w 0x1acc6688207089e 0x81e3ac866d09e2 0x5cc44c8df709e5 0xb0c19081b5049a)))) (q (q (q (w 0x261407b82070aca 0x1b0428c80910d2a 0x1eb4387813b00d2 0x1c543ac813f0f86) (w 0x37425f801901ea 0x210415289350956 0x212c20d80c903ba 0x78425f851902be)) (q (w 0x324034841b0956 0x57e075882481ef 0x3de0f080f7107e 0x1920b9c1e1107d) (w 0x2446c98cdd050a 0x81e30a86ec836b 0x1d82143c9351049 0x13240b68323065a))) (q (q (w 0x19b42c387ab0656 0x1a540da8cd109e2 0x1c3c3f180eb0122 0xa9409f87c30f5a) (w 0x1d64384873f0e36 0x37425580f50e2a 0x1b04288824e82db 0xef41908d56836b)) (q (w 0x21240da883913fa 0x2eec05a816d049a 0x3ac06e87c30f5a 0x5cc09f80f5054a) (w 0x32442080f70abe 0x641cf80690d6a 0x45c25581dd097e 0xbc441e40698836))))) (q (q (q (q (w 0x32604880b1016b 0x5e40c18a370fe5 0x78406440f782ae 0x12ac385406980d2) (w 0x1a440cf871e8193 0x5ce0788c4e82db 0x6d614582950421 0x210a0f0c2bb0161)) (q (w 0x5fc421424d920a 0xab63a38196849f 0xcae0c281791059 0x2e7220dc7e51121) (w 0x14ec00c80351ad6 0x280c06384bf098a 0x114603486950956 0xd4278c0ed1c0d))) (q (q (w 0x12ac34a84c509e7 0x35bc40645879406 0x114603484510d33 0x1142359c45f0dcd) (w 0x95c4a942bf857e 0x124c68486d50cb2 0x1952398c68f0c06 0xd2c4a981b50c52)) (q (w 0x180c36986d50866 0x210a39bc68f0d6a 0x9f411342bf857e 0x1d8419685ed0326) (w 0x155c047866d0d62 0xa9439284811706 0x2eec3da8cf7083a 0x11141f785870e1e)))) (q (q (q (w 0x31c00c8c5d0852 0x12fc2fc816102d2 0x131401a853b0a6e 0xafc50184ab0d2a) (w 0x23e0348451022e 0x20fa113c9db1025 0x103a15fc84115fe 0x1ab427b4451886a)) (q (w 0x20fc165884089ef 0x247a165c0690d32 0x190c165458784ce 0xeec26242cb907e) (w 0x190e04788488bf3 0x24423f811709e1 0x64c161447f806a 0x11e45e64193865a))) (q (q (w 0xd407284f08d63 0x280c2558695098a 0x1a434c82cb00d2 0x5e40c187f289e3) (w 0x167c0e389628d33 0x1a342e8855b1202 0x13ca392c69f0a22 0xa5432844f3822e)) (q (w 0x320239dc5d50c42 0x8440a78caf0632 0xdb44af414f92c6 0x32ba39fc1c30eca) (w 0x258c0a786d90c0a 0x212c0c9873f0476 0x1bd4152884d0e4a 0x214442283c30a22))))))) (q (q (q (q (q (q (w 0x1c343a987150776 0x147c06e803501da 0x3c4048847f107a 0x1a5426284f3050e) (w 0x77450186430956 0x23c16580eb00d2 0xb2c075882509e2 0x23e30c864480d3)) (q (w 0x2461b78271072d 0x29fc0a7c2430385 0x176c32841c399ae 0x77643a887111ba) (w 0xb2e06b80e30e2d 0x147a1e1c2210c8d 0x301c014447f82f2 0x38440d44f18af2))) (q (q (w 0xec420644f39066 0x38440644918922 0x146450b4643904a 0x1cfe0ce89b68e4b) (w 0x14fa3a0c6250b39 0x3ec0b3870b16e6 0x1d6e0b48c868ea7 0x1b44145862b0ca9)) (q (w 0x1bfc5d2462b92a6 0x17f42ed85768da3 0x1d8e30582108ebf 0x16323b4c03719ed) (w 0x19023b5c619037a 0xb1a3b6c6470892 0xe7c181477786b2 0x9844b14303897e)))) (q (q (q (w 0x18ae245862a8f13 0x1e2e314828b1411 0x1e8e2ff83af0af1 0x10923d4c43d1649) (w 0x18a40ee47ab87b2 0x1b041a68963036a 0x18542d041dd8c6e 0x19bc33c857a8f5b)) (q (w 0xb6422587688f6b 0x1da625584c9118a 0x1ca6690872912e5 0x2ad23dcc2670c89) (w 0x2c0c2fb47bb8486 0x1f0e0b28bb68f7b 0x25123e3cdc50a6d 0x1d5469047d582c6))) (q (q (w 0x1f5e1e68ccc8eab 0x1eb23eec1bf129d 0x11ec32247ad8776 0x1fe62ee8a068fc3) (w 0x1c72438cd4d032d 0xf344e347498e92 0xdb41b7894e918b 0x51e1b6814691af)) (q (w 0x237628889631201 0x1a34368867f0ebd 0x23a624b842491c3 0x1f9c35b88ed8916) (w 0x141c63247e78da2 0x1ad452c81010e46 0x1c8e07f88c48203 0xdea462c4771419))))) (q (q (q (q (w 0x242e37588f997d6 0x1ad4374846314b1 0x8c611889aa9227 0x246664086051259) (w 0x24c66408a9d11f5 0x6ac1db83551975 0x17342ba8577004e 0x9e2ad868d0bfa)) (q (w 0x18846408a9d0ca1 0x6a42bd41ab974e 0x32ec1db49338766 0xfcc47d49358352) (w 0x18bc6f78a2509f2 0xdec52c8bb31226 0x16dc40e868d17d6 0x207c34f81ab1042))) (q (q (w 0xfce03485a50d82 0x12ac3e38c5d0f41 0x121c32c47c78d2a 0x1adc14783af084a) (w 0x16fc45649478aea 0x1a345fc494d90ba 0x25ce5088bb0929f 0x264641385c51071)) (q (w 0x27f45a0867f128d 0x6aa4a3c5fd0d1a 0x244c68749ab8b4a 0x23ec21e88f914b2) (w 0x26de346869f11c6 0x2eca4e3c9ab12e6 0x23e451289db8c5e 0x271e4e389ab12e6)))) (q (q (q (w 0x271a4f5c62f0b39 0xa3c48b4a0185f2 0x17f44fe8347144a 0x169459185c51176) (w 0x3ac41b428f8d6a 0xa3c17c8860868f 0xfce03483f31402 0x214a48bc5bf1039)) (q (w 0x2182429c8750b8a 0x271e4e3828f851e 0x24d23d4c7a911f5 0x9c2bb857506a6) (w 0x217c346855b0bfa 0x9e2d28bb910c6 0x24d643085c51175 0x1c7e1d981a10e3d))) (q (q (w 0x20721f9c6f707e5 0x280640b8821128e 0x2164431894710bd 0x169450082f9140f) (w 0x16bc2d48b0700d2 0xfcc36080690b6a 0x3ac484880a9403 0x1a42da8a0106ae)) (q (w 0x237c408490987e6 0x16d450083531212 0x1a246fc3f300d2 0xfce1f988df0b66) (w 0x276a0d5c5d30355 0x237e512835506f6 0x27ba484c5d9128d 0x24244404947893a)))))) (q (q (q (q (q (w 0x271a484c87b110a 0x276e03481d90b6a 0x281c4d585a9051d 0x6ac441428f8b4a) (w 0x16a46b482ed10f6 0x24220d5c0690d2a 0x1a540d582ed1ad2 0x22120d5c069051e)) (q (w 0x6ac43182ed1ad2 0x10f468741ab8d2a 0x230c4db8a3a9213 0x18dc4e38d6f05da) (w 0x276c03481ab0b5e 0xbb624183f28357 0x16dc2af828f12e5 0x24d2147c06905e6))) (q (q (w 0x18dc2d788f91912 0x1694503885f0d6a 0x1464034828f05e6 0xfcc4ed81ab05da) (w 0xd4c1ab89868357 0x22d20d5c3f30356 0x6aa147c8b70b5e 0xbcc17641ab8dee)) (q (w 0x170c2de8b07004e 0x6ac1f680690b92 0x1cea013c8430d82 0x265c4f541ab8c0a) (w 0x2562176c69f0422 0x12e421283f3875e 0xbb400682b90d16 0x1ad434f87f917be)))) (q (q (q (w 0x19c409985048573 0x188c5ee44838cea 0xd7c3148a228a0b 0x16b4574473b92c6) (w 0x19e0b480668ff3 0x15da419c1591065 0x1b6a4accd370452 0x1eb24c3c6b70a16)) (q (w 0x115c32747ad835e 0x142c51a8629084a 0x20ac4b1834d0a26 0x17345df434d8bfa) (w 0x265e0b0839888af 0x1d8a4d5c6351381 0x144c36947638d72 0x1d8c36c49b78c12))) (q (q (w 0x26aa3b1c9630dae 0x1544cc49ab9226 0x271e28887629333 0x35624edc62f13d9) (w 0x26422049eb8c2e 0x18241d78513092a 0x27be0c582c28883 0x12ea27fc4ff0271)) (q (w 0x259c18f80d30a02 0x1540f742b5856a 0x259e26f8cf4863f 0x2c2a500c52d19a5) (w 0x4ec1264a078d4a 0x1e8e2ec87a2849b 0x332a504c6f515bd 0x16e41d14a158df2))))) (q (q (q (q (w 0x285e37f8ca28747 0x12a512c69d19ad 0x1a7453f404b89c6 0x1d7e346875e946f) (w 0x251a499c6911265 0x1a9c57d49478dfe 0x14162e9850494b3 0x2c124dbc68d136d)) (q (w 0x16d46954a698436 0x29c63518d2294db 0x88a53fc5c11955 0x1bcc39b42238d36) (w 0x1dae34d876a8e6f 0x1cea3c5c6f90f15 0x1a343b1473b8de6 0x271e34689c68ec7))) (q (q (w 0x330223ec2af08f9 0x1a7469a4a83837a 0x70e00181c29513 0x18aa0eec6f303b9) (w 0x63c658462b8dfe 0xc1e18083069533 0x3352274c12509d1 0xc407c4a9b94a2)) (q (w 0x2a760c08d1a81f3 0x70a541c69b1505 0xd740ee41c38d3a 0x1da634e876883bb) (w 0x2a7e5048cc917b1 0xb92553cc510c9d 0x254a33bc6770d06 0x125c65d864f0c4a)))) (q (q (q (w 0x115c2ba81a9076e 0x1bfc34785cd0ab6 0x2a3447d4aa98bfa 0x2af62d881ea951b) (w 0x318230fcd550c3d 0x1c9c1f54ac38a4a 0x177448d849d0bfa 0x5840b3880a8e4f)) (q (w 0x484026840e9237 0x168c5cd8a70959f 0x73c31785cf05ca 0x156c15a821113b6) (w 0xd0256bc92d0d46 0x13e43764ad984b2 0x1cc4328851504a6 0x309c5d285fd0bb2))) (q (q (w 0x1ad44fe89530c52 0x1dc09447318de6 0x1ae411981ac95bf 0x8ce65b86d91602) (w 0x20aa4d7c9af102d 0x3ac4354ae181d6 0xd1c4394ae3905e 0x26ac188838495d3)) (q (w 0x8cc48e436186c2 0x339a119c35d0a22 0x1a3c65681550462 0x8cc37f835d0a22) (w 0x207c07088368463 0x9f413887668467 0x2bb63e688589357 0x2182577ca7d1079))))))))) (q (q (q (q (q (q (q (q (w 0x2bd6591885f0b52 0x217642e85b5115d 0x218a48bc917101d 0x2b5a431c5af0b6a) (w 0x1a3c35a89db12a6 0x2b5e2ad8c7f055e 0x2bee594892d1901 0x1f3457685bd10bd)) (q (w 0x213c2e2883c95fb 0x16f42e4885e9603 0x100c21883b690bf 0x254c314864e8807) (w 0x1bcc39889fd093a 0x314a398c5fd0d6a 0x1a22fcc5190bf2 0x46466d4b039602))) (q (q (w 0x14ec00c80c702c2 0x131401a84bf0f8e 0x9c34a84ab098e 0x2f8428c885f0b02) (w 0x1a457a86b50de6 0x25345048cec8f8f 0x2f8434f8d090f8e 0x169435a86f30c42)) (q (w 0x1a442f8aed15ea 0x16944ac8a328f8f 0x156c2fe868d00d2 0x25a242fc6f30f8e) (w 0x12ac2fe868d0ab6 0x25363e380690b4a 0x14dc06380350ef9 0x8bc28c84c7098a)))) (q (q (q (w 0xfb425f8019073e 0x12ac4a68bb910ba 0x1f1c2af80690d2a 0x14343138424845f) (w 0x2f64327877d8a0e 0x17f42d28bb9093a 0x1cc4554485d8dfe 0x1a42d2885d10be)) (q (w 0x8be581822f0f8e 0x1bcc64081ab1259 0x6d44bc82ec8357 0x18842fc8be085db) (w 0x169425586b50de6 0x33da2fcc69500d2 0x31c1f880190886 0x319427c84bf0a62))) (q (q (w 0x13141dd80351686 0x32045f08519098e 0x19e433f86730de6 0x1a425584c10bf2) (w 0x13e634a8581045e 0x2d0c3398cc918c9 0x146426283bb18a6 0x18845f0869f1412)) (q (w 0x13e437f86b51902 0x1a42d286950956 0x16a442644f9845e 0x14c627c884b00d2) (w 0x12fa2fcc903115d 0x25541a647c78956 0x1bcc5ec88fb0642 0xef42ba81890cf2))))) (q (q (q (q (w 0x169407587c7073e 0x1a34117838700d2 0xd3601385310bfa 0x209242ecd570ebd) (w 0x3ac37988fb0e76 0xd3429885fd0d1a 0x99c4c48658869b 0x20a40b0885f8732)) (q (w 0x1bcc47d81dd0642 0x1694013834d10de 0x17f4346855f00d2 0x10920eec22f0a62) (w 0xd36283850d1412 0x7742988bd90d46 0x109433c8a0890df 0x141c286832110ba))) (q (q (w 0x220c5ec88fb054a 0x217637f85fd0d1a 0x28c04387ab0e4d 0x3ac1678ae3121a) (w 0x2f64283850d0a22 0x1304437885d0b66 0x13e4298822f00d2 0x1c9e0ee86ff0a66)) (q (w 0xa2c4e3877d0fcd 0x21ac24e89470c9e 0x1bfc39388730b66 0x14c42fe84f903ba) (w 0x9c1c380690b4a 0x13f421241dd845e 0x2c9c39b8a2308c6 0x15746618b290de6)))) (q (q (q (w 0x6ae34782af0356 0x48428e8a8919ed 0x59c6b780fb0e16 0x13e625580d701c6) (w 0x146427ecd6f1081 0x77411782f7101a 0x6ac35a86f317c2 0x2eea393c22f03ba)) (q (w 0xc427c84290b52 0x1c2c3a981210a7e 0x1a406b816701f6 0x1cde25584bf0032) (w 0x1d4e40e85a9103d 0x17e467d873705ee 0x9c03481ab0e4e 0x1f1a0d5c1dd045e))) (q (q (w 0x67c1de8727873e 0x6ae11781ab03ba 0x1a3c4a983090421 0x16f42d4889c8613) (w 0x226c2d988b4877b 0x18ac212477d877a 0x141c286867f13fa 0x14c40cf88e10ebe)) (q (w 0x8bc0ee81ab0dfe 0x7762db884e8357 0x1a2147ca41051d 0x7760d5884b03ba) (w 0x14c633f86730dad 0x21ca315c5af1099 0x8ba3afc8750b5e 0xae2178c0b105e2)))))) (q (q (q (q (q (w 0x170c43d82b98e3e 0x1cfc34681ab110a 0x16940ee822f0ab6 0xc8c55d471f80d2) (w 0x10646d647ab840a 0x170c3d587e78f8a 0x1e543d28bff109e 0x1c7c15280f5027e)) (q (w 0x12ac36080dd01da 0x157c11781d900d2 0x6ac34a82f103ba 0x21aa38fc581004e) (w 0x1a3443a85c30572 0x8bc2ad873f0356 0x1c7c03485a503ba 0x1f142aa8bfe8573))) (q (q (w 0x2eec0c484190af6 0xb4425f82c3073e 0x169434a84ab1706 0x157c15287ab00d2) (w 0xb4606e80ed0e2a 0xb443d287e717fd 0x3b409f87ab0f2a 0xa9407a855f01ba)) (q (w 0x1d7c46186950956 0x1b0417882b918c6 0x8bc0ec802700d2 0x9e0ee868d0356) (w 0x5b215cc5af109d 0x774013822f0e4e 0x22c439b882085a3 0x22bc27c881e85e3)))) (q (q (q (w 0x1a463182f10b5e 0xd744d982d885e3 0x38438588390b06 0x12ac45d882101f6) (w 0xba4461819f0d1a 0x1a411781dd004e 0x13e634a81ab05a2 0x38c1ae89b30ed1)) (q (w 0x207c11980d701f6 0x67c34684f90b5e 0x9c17488c318c6 0xb44034822f03ba) (w 0x16bc44e41ab8356 0xbdc0d541dd913e 0x712013c027045e 0x237c47141ab805e))) (q (q (w 0x8be0e78210838b 0x15b2129c2530421 0x19fc63242d194d2 0xc94199876489f3) (w 0xc841c78c3a8667 0x1c2e127882c8adb 0x24a238fc1310849 0x3ec42047278e76)) (q (w 0x9401080bc8e7f 0x12c625884c68f4b 0x1092259c4b31a71 0x2a5a263c43108b2) (w 0x1a3422b40ff81fe 0x1f161528a468f57 0x24c23f3c321148d 0x6e416c485d91be))))) (q (q (q (q (w 0x11741f2486f854a 0xd541bd8c9290eb 0x21e4197882a91c3 0x82c106838491c7) (w 0x24362928be09207 0x772498c4870825 0x12142a441dd98c6 0xc266628308928f)) (q (w 0x14fa4a6c97b1259 0x298430e447188e2 0x8424acc7db011a 0xbc68242918522) (w 0x262613389b892d3 0xe641ca827d028d 0x26e62598da49367 0x15f42bc855b0bc5))) (q (q (w 0x7c41cf85e70312 0xa0c0308a0d0c8e 0x1a142be49c787da 0x288e2e78574941b) (w 0x130e1dd84c3159d 0x1dd44d980910665 0x106e20d88788667 0xe52519c0fd1b01)) (q (w 0x1e7c3ac4a41865e 0x27f4190885e8eb3 0x21ea3cfc6b50bfa 0x244a42fc8850b86) (w 0x16bc4104a698cf2 0x16a44474a89903e 0x16cc4354a979122 0x16cc40b486b90e6)))) (q (q (q (w 0x223a554c167103e 0x1092567c8930b6e 0x2902243c4870926 0x5f46b14a4182b2) (w 0x167402483e495c7 0x83c1844aed8b36 0x166422f86348613 0x1a0433b84dd04ba)) (q (w 0x166635186eb0dda 0x19de2dc83a51699 0x134a27ac10d09e9 0x84257ac52909be) (w 0x1af452c859b12f2 0x2e9c698867f0d76 0x2c161be86fb0c42 0x1aa44f3868115e9))) (q (q (w 0x2c960be854e9617 0x289a595c3a50add 0x1c145fa4a278c46 0x2d0633a84d2966b) (w 0x35925a1cb590019 0x171c6834b458362 0x2d6e21685f68b8f 0x190229ec1690a79)) (q (w 0x74a2ddc5e90b76 0x2dce2ce859b0092 0x4d25c6c6f5150d 0x2e7606783130292) (w 0x2a1a5d8c027108d 0x12742118bb112ce 0xf9a543c5070a92 0x2e7409a84d50016))))))) (q (q (q (q (q (q (w 0x2fdc1f343138626 0x1b5c3378c329767 0x24e45f083138626 0x60c2538179096a) (w 0x1adc21185490a9a 0x2ede54384210a0e 0x22945f08af9114d 0x1a3c36985e70da2)) (q (w 0x16f41d280eb10da 0x2edc44b8831114a 0x5e40c184a70da2 0x152435b84210846) (w 0x2a1c01385070a9a 0xf9c52c8210976f 0x30dc2698bf70226 0x1b6433786050c9a))) (q (q (w 0x4cc0a485310dae 0x153421184b51272 0x141c35b81310a92 0x2064072886c8293) (w 0x61c48e8149004e 0x1adc5db8a870a9a 0x52628385490946 0xc4c3528b8b09a5)) (q (w 0x12d449c85bd074a 0x108c40b8819103a 0x2a1c013854908d2 0x5240bf86b70da2) (w 0x21b65db85070a9a 0x193432482df0b39 0x2e7408985310db2 0x1a9461b8bf7019e)))) (q (q (q (w 0x108c25a89390626 0x15340bf85490d6e 0x16f454945318a0e 0x2004452889700be) (w 0x128c0a4886d0a62 0x152423486b70da2 0x2a1c5db80270a0e 0x834346860e80bf)) (q (w 0x2e7409a86d70db2 0xc4c3528c37019e 0x5f45d884b51272 0x108c543805f094e) (w 0x15342a486b70842 0x58c3fa405f8a0e 0xb92189c8430293 0xd5436c45318092))) (q (q (w 0x14941c843558c0a 0x192629389468723 0x2812326c3a515f1 0x168a35bc3bb0c2a) (w 0x168a117c55b045e 0x21b635284d30d0a 0x116448ec6a11965 0x1c0c21285270aa2)) (q (w 0x141c28684e1030a 0x1c0c27081851812 0x251e291805e8e07 0x2bd2502c66f1681) (w 0x1c0894a598d42 0x18b41f08c52950f 0x37a443a86ec9527 0x2f3c6e648758df2))))) (q (q (q (q (w 0x1a842948da695eb 0x37a4024834095f3 0x27be19c89ee8093 0x48401780310b1d) (w 0x2b9c6a4402f961e 0x43c06a4b0f934e 0x134a06ac4b7056e 0x2be25a0c67d0d12)) (q (w 0x9c43e4b8b86d6 0x2ede034888a973b 0x17ea4e3c479138d 0x10922fdc7670fb2) (w 0x2f162978bbf8a5a 0x30842718bfb1685 0x1d725a1c3db0d4a 0x2944227c799089e))) (q (q (w 0x86c0f54bcd879e 0x1d723fcc18d0ff2 0x1dbc3ed82d90552 0x1a434b8bcd0c3a) (w 0xc40668d468fb7 0x360c53682d305aa 0x3360dc86971506 0x2f3629488cf14b1)) (q (w 0x1eaa5e8c3310725 0x13842a847ab8bfa 0x2476294891c97bb 0xfea2ddc2810b75) (w 0x15f25c4cb89077e 0x1bcc4fe4beb8c12 0x143c6024bf58d6a 0x1b6c3048cac97f3)))) (q (q (q (w 0x361a1a2c513068a 0x182615280dd01da 0x36325fdcd8b05f5 0xf1c2c84bff81ba) (w 0x1372601c69b037e 0x14a45ee4c0587ce 0x17bc4634bdd8dfa 0x44c26e4c098742)) (q (w 0x16345bc858a9823 0x17a41d289a096f3 0x35c07187149343 0x30ee2e280689867) (w 0x2fda61ec52717ed 0x6144754c458a46 0x1af41768c5291d7 0x18842ea867f0d76))) (q (q (w 0x15f2176c6f917c2 0x17a1b3c2c506ce 0x198c4c2405f8dea 0x1b40064c478d8a) (w 0x155c6c18b7480db 0x270e4e18a4696eb 0x70e0e187550965 0x289a259c8f1097d)) (q (w 0xa0455e475587c2 0x289e1408bd091e3 0x118e22f846309a9 0x278635283e113c1) (w 0x86e112821b0731 0x52a4dfc053137d 0x13ec09c4abd819e 0x31361948b4489f7)))))) (q (q (q (q (q (w 0x31461ef8071081d 0x314e19e85f10d99 0x354a62bc2a5183d 0x111c2404c5d8b92) (w 0xe62631c53f0a76 0x30da635c33702ba 0x1be457b45238a46 0x31d63d7853e95ef)) (q (w 0x2f96210850f17c9 0x842131c2630159 0x196432b823504c2 0xaa45a24c7f8622) (w 0x2c163538b04990f 0x2eaa066c0cd0fb5 0x1a943aa4bab8926 0x32262ff813c8eab))) (q (q (w 0x322e5c88c1b07cd 0x1c3a131c46504c5 0x2eba02cc05900a6 0x32362718baf8d52) (w 0x324e6f4804907c9 0x19ac2578b4505b1 0x325e37d8be0992b 0x115464ec8cf0db9)) (q (w 0x1dbc5c24ca388b2 0x2e1600c89568edf 0x23e635088f91225 0x242e37b86a11215) (w 0x23e25c2cb85097d 0x1d42064cab8dee 0x2e362948b8c995b 0x2b4a658c07f1741)))) (q (q (q (w 0x189c2978ad38d42 0x331600b81989983 0x1d52665c3a1097d 0x11ac29b47558b9a) (w 0x232c56188ea999b 0x334637d86589587 0x353a59dc6a11675 0x8742b84cd39a86)) (q (w 0x335e35d8b5c99ab 0x2522584c6fb1611 0x1ad43758c6504c2 0x336618c825298cb) (w 0x2f9266ec5b90d61 0x337e0bc8be58012 0x96012843b076d 0x195c37386bd0369))) (q (q (w 0xc441158252836b 0x282c25b81128457 0x94e350852909a6 0x10ee339866f1545) (w 0x15fc2d08b9b05c9 0x15fe35385d50392 0x203c2e489c71041 0x1a9c1ef8dca9547)) (q (w 0x2e6e49682b487bf 0x27b4673c26105c9 0x2e6a67ac6a7039e 0x156c35382e50622) (w 0x1a041068691055e 0x1092068c0d1096e 0x10e41db86110a0a 0xd2c162857b0aee))))) (q (q (q (q (w 0x1a442ad86a7056a 0x12dc340820d0012 0xb7406842b58972 0x156c1578c7d056a) (w 0x83410786910d4e 0xad635d842481a3 0x6942bb8235058d 0x276c10842c58d22)) (q (w 0xabc2ad80d1058a 0xb765b4881881a3 0xb1c10884bb1435 0x15dc1f286010846) (w 0x1a4400381a91266 0x18441a582108973 0x15dc1da82c5058e 0x340d484b90af6))) (q (q (w 0x16742cd89ed03a2 0x1a44157855b0d4e 0xf7c1db44b981a2 0x25442bb81a91626) (w 0x1a2c25d84210c22 0xabc2ad86a712fe 0x188456b80d10d22 0x156c16243df8972)) (q (w 0xf7e1ef84bb855e 0x11c006893307c9 0x73c3188cf50fbe 0x344157855b07be) (w 0x1a445de43df8972 0xff603183fc87cb 0x12e635383e31b95 0x10941a586230c21)))) (q (q (q (w 0x2c4c1da82c70aee 0xd2e348855b001a 0xd2c2bd81a90019 0x73c25d82110d7e) (w 0xabc353859f0b36 0xf7c25c80d10d22 0x1b3c308434b8ab6 0x84434581cf0e82)) (q (w 0xb1c21286bf096a 0x6a42bd8577076a 0xabc35384bb001a 0x156c25c80d10d22) (w 0x3461ef834b07c2 0x330a1a5c60d1259 0x173442743df896e 0x12d44b744b981a2))) (q (q (w 0x10941da8bea8977 0x32311c6910352 0x1a9c25d862307be 0xf8c34882af0ab6) (w 0x2dbc3ea43df87c2 0x1b3c17388888d9f 0x205c42c8a450312 0x252c1ff46cf855e)) (q (w 0x26d41ff47df88f2 0x1b3c23c87df101e 0x43c1a58c3e8d9f 0x15f46038029001a) (w 0xff41cf81f10312 0x1ff43f8894b0502 0x22c36787ff0fee 0x169434882af0ab6)))))))) (q (q (q (q (q (q (w 0xf8c1dd85d10b9e 0x3442e6859705ce 0x24b40d287768117 0x1a44157810f187e) (w 0x2dc05c82648d9f 0x268c21e892d11a2 0xa4163857d06b2 0x1b3c00681a9076a)) (q (w 0xabc2ad808b0132 0x3442cb85930d22 0xb1a045c42107c6 0x1a2c0d483b506ce) (w 0xb9c08784cf001a 0xabc2ad86a705ca 0xf8c06885970d22 0x2de25c83df0116))) (q (q (w 0x2e640b8aa30fe1 0x15f2132c34b016d 0xd2e34881a9076a 0x1a2c18d813701a9) (w 0x9941a5800d096e 0x1a44157855b0d4e 0xf7c045842107c6 0x1c62045c0b70972)) (q (w 0x1a9c0458425096a 0xf8434882af0ab6 0x1a416e408b85d6 0x20646a98896816f) (w 0x211a06ac06910b6 0x1694045813780d2 0xd6c163408b81a2 0x339a132c691034a)))) (q (q (q (w 0x1a9c108822f039e 0x277a117c08b055e 0x69463442dd8d7a 0x33a4276431b8d22) (w 0x268a1a5c4b713ca 0xb1c2d182e504c2 0xda40c481af1062 0x22ac40c80d513ae)) (q (w 0x1a415786a70696 0x43c42340d58502 0x156c175806901aa 0x17442e785a50d22) (w 0x35625c808b01a2 0x2e21a5c111108d 0x55c13187a50626 0xb1c2be832114de))) (q (q (w 0x179c1a5800d0352 0x185460e864108d2 0x156c35382df0b46 0xb9c04585cf055e) (w 0x1694348828100d2 0x3442e884b90b9a 0x269a05cc0d505d6 0x6bc4eb8823042e)) (q (w 0xc841c9836b187e 0x1a44157855b058e 0x24b417240d58502 0x6240d281eb035e) (w 0x3442d282af0d4e 0xd241ac822e842f 0x85c16380d5016e 0x1a4415782eb0172))))) (q (q (q (q (w 0x12e414080d10b4a 0x3442e78844816f 0x3442e8883d016e 0x254c16340b795fe) (w 0x188c16f85a30c62 0x12ec088800d0352 0x1a44157855b0d4e 0x206205cc0b70116)) (q (w 0xd7426640d5804e 0x225c418828118ba 0xabc01380e11152 0x216a06ac0d50d22) (w 0x3565db80d5004e 0x173c2d282eb0172 0xb9c06885d10b9a 0x41c06a40b9816e))) (q (q (w 0x173c2d280b9021e 0xb9c06885d10b9a 0x32ec18d40b9816e 0x149c117842506b6) (w 0x137427686b90a82 0x12ec25b89e50d16 0x22c05c82eb1762 0x1a4405b80d10b9e)) (q (w 0x356353855b055e 0x7bc083ca191451 0x1b9417242179296 0x340e8822f8b46) (w 0x2ec425d852f0c46 0x1a4405b808b0172 0x354353855b055e 0x2be4132892c81ab)))) (q (q (q (w 0x2ec406a84d509da 0x22c05b80b905d6 0x22e15780d10b9e 0xb0c3e589cf1129) (w 0x2e63ec8b5a816f 0x13da068c3a512c9 0x9fc63540d5895a 0xc4e249841484cb)) (q (w 0x1b3411f842b1221 0x2f3c5738399072a 0xf443ac814e8697 0x4f465e87aa829f) (w 0xbb442b435b8bfa 0x2c921b3c88d1126 0x5f45ed43698946 0x14c619874e87bf))) (q (q (w 0x1a3437a8c64882b 0x2fcc37844b98a22 0x24d2266c6ab0cc2 0x149402f44cf90c6) (w 0x13de1068a9c80bf 0xfca2c9c1751361 0x19cc27c43f38d1a 0x165e0c28bdc89f3)) (q (w 0x19221c8c6bb0721 0x12d4622462389be 0x19262ec8baa8c63 0x2172345c52f1945) (w 0x1a7407f46b98dee 0x1b3e2de8ba881ff 0x327238cc22b18fd 0x19fc16e47598a5e)))))) (q (q (q (q (q (w 0x53e01b814e85bb 0x26e2398c5d90e61 0x1ad41a2469d8d3a 0x16b62d687f8868b) (w 0x12ca3bbc5b71341 0x1a6c68944b3874a 0x1f7e02488748f57 0x1dba3fbc36f16e1)) (q (w 0xd841b2476f8d36 0xbe2d4802e86c3 0x2b21b2c1d9138d 0x95606280bd04aa) (w 0x1fe645085b31179 0x216642685a91095 0x220a42dc49d15ed 0x5ca42ec87b0b66))) (q (q (w 0x101c46541738776 0xf5c6e381730252 0x2644267818509ca 0xbe4034885301d6) (w 0x16940058b5682e7 0x1a426789730ab6 0x31842848ac287af 0xf5c00680750826)) (q (w 0x61427285a502e6 0x214c17780eb1322 0x4a20b9c2f900d2 0x24003807f022a) (w 0x139426082ef02e6 0x213208ac2f5030a 0x39443b41738572 0x45405842b99046)))) (q (q (q (w 0x2c60348b0105e6 0x383a08ac42d1775 0x1c8217ac33701d2 0xf5e198839f0a6a) (w 0x13a2203cbdf19d9 0x1694255851f137a 0x133e581869500d2 0x20ea274c2f71051)) (q (w 0xbdc41f451f81d6 0x20a658180eb0a6b 0x13a434c87cb1289 0x5e40ab882d1072) (w 0x9c05884cf1052 0xa8c3b444cf9606 0x9c42842c5858a 0x1a6626781e089d3))) (q (q (w 0x1f2e07d82e91475 0x21424f89bd1191 0x201e2db88071053 0x58c40388291005) (w 0x35c67b80310242 0x280c1dd844b01c6 0x28e42c087cb189e 0x1a4567892b051e)) (q (w 0x2c0c26783ed0956 0x1b223e5c6990162 0x199416981210716 0x33dc3b480370062) (w 0x5b443380e301ae 0x280c22587c7073e 0x313c1dd87e50b02 0x35c16286108fcb))))) (q (q (q (q (w 0x5b42bb83af01c6 0x21a420d8691033e 0x16942c0855b0fca 0x2c0c27483ed00d2) (w 0x313c1dd87cb0d32 0xc0a058c0270162 0x1a4403485a50956 0x1a4058875f033e)) (q (w 0x1f2c34c8b0309d2 0x1d7c17488c28163 0x5b4045873e82db 0x1a4581869901f6) (w 0x1a64058883f0f96 0x2c4267880c8163 0x20ec3c589a28163 0x1e8c20382ec82db))) (q (q (w 0x1a42d280b10ab6 0x2bdc0f98340858b 0x2c424e85a5058a 0x61429c41f380d2) (w 0xebc64442c58e0a 0x2d445be8b368607 0x1092203c4191542 0x156c03485a517be)) (q (w 0x16741288b728837 0x19bc31084cf8ca6 0x169420d85ff0606 0x156c058849d00d2) (w 0x188469d41f383e6 0x1a9c28284250bfe 0x127403485a503e6 0x24320f9c55b0162)))) (w 0x7cc181c6f90d76 0x1f38162 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,220453289377796),(14,7674638256168252850309),(17,66498963705999737574629509),(18,13423386765),(19,2072663),(23,35667112162828185403334663),(36,132506655170695),(37,8191322753158112985223),(43,8412530502476195242009),(44,1787969185918369801),(47,139103322202328),(51,5354796317494725334120294602817540),(52,852055),(54,689131017068421252),(69,127008962437301),(70,495452590638030889),(71,4169432591649823129647),(72,508942495712141344),(80,1067447680156934276),(81,8892344063958369771673),(88,131956496474199),(90,12282175528),(91,9298023790043533295652),(92,15053047627235354779692),(100,47833453879321),(102,686641071869880262852758731574195205567320583862489497604),(104,59380608049225),(106,68725785714714),(122,391858251249393671),(123,68008017894027495310082076),(124,3689691127350883926025),(127,391843407506776071),(128,77380587615857228470034654),(129,688330328327469298499432153106),(131,1080969473349263401),(138,32946918257610494450909188),(151,468426593351049284),(152,9224371956933029240979),(155,1753192),(158,9003096605238333579460),(159,224855966801973),(160,8389492787),(163,1819489987813892140),(164,79169199546393),(167,30830486416546752706707495),(175,1278005),(182,41875570494983877535541979959224401948),(183,8892344063958235553945),(184,29017724957488105341894660),(185,16108011625),(201,454899300049502253),(213,10847144912193109417993),(214,4624934149143260406514033687306397),(217,5192846561944842181932413807198232),(218,633899657944423628240162783401),(224,17531416839961858464342022),(225,292184680458810123172515741715),(226,1139544861647274177),(238,131956832010345),(240,1245237),(249,1040457423105106007),(253,468430992873914404),(254,5756032705080064180249),(259,140752388079727),(260,3837138962656239214599),(267,594271672232197614029959929894),(268,4612217502561206722598),(269,59927746158624),(271,10773389486384832880644),(273,4058752127206894788649),(275,100066028355638),(277,12819341489),(279,4990044759108997717874793522708630),(280,76472970819332340091977885),(281,126454307422310),(290,531454995955310607),(294,88521223381056),(295,123705863938112),(297,68010047315145517354385542),(298,62871743399174749788635270),(305,16040190086),(306,562985690300915729),(313,8032113996839893140672429026410520),(315,468400752277250055),(317,292766964148019217),(323,88520954478620),(326,106115355779217),(327,131956832239721),(328,1085469776657350801),(342,14315123785353289572356),(346,16846012620),(348,138550545940604),(351,4295409716),(354,8892344075503443386521),(357,27447730182),(358,1085493417432424617),(359,12080873624),(360,20605305822063862181305002000046735396),(361,34088551759894),(365,531454996156563478),(366,1130530513351966886),(369,105014636109975),(374,1085494518890610857),(376,72544035688041542129819703),(378,309515235992425757451760058374),(385,132506655138011),(386,35187996393496),(387,158475367860924585164148883460),(388,9445872508950931792053),(389,139102986444852),(390,1153054010657661100),(393,72846340893921841952358536),(397,8449626711987857039533),(398,1153056759436763291),(399,3837251556495415623687),(405,1013398437112578076),(409,279801652587471656091822325789),(416,132506655170726),(417,9335137994716411764893),(418,9335151492318671143069),(419,126454307012661),(421,37782252641724884561920032),(422,1139545961830031581),(426,9445872508950931841197),(429,76473561187227784720392392),(432,5192905997578191579572448093700252),(434,604187283169560201597626425361),(435,69823657301866269429465128),(436,77380144799411771899355281),(441,174826644299830),(443,1080994217999442092),(444,1837521430901375054),(445,12953575596),(456,1153045214363394231),(465,508962288800735305),(478,126457259827301),(481,4169432579003291901989),(482,125354526933045),(491,8560320643240007573557),(495,8892344075504718160017),(498,8892375604550803300525),(505,9335097462319832735945),(510,328801260268757017),(513,114912321380484),(515,563011532784099400),(517,72846230253987597116801177),(522,161083352621065),(526,224306412503116),(541,1103514415360712870),(544,9335083938325132976273),(551,809648452620248495200854704166),(552,71637415024765417651994760),(553,12953395252),(555,9003096605238333579428),(561,1076479072627450006),(568,53331481927712),(574,9445872498503692230835),(575,8301940149613669589142),(577,9039904516195933970589),(579,132505782591689),(584,68010047270111171421732997),(594,39881383643390443131807643919503704200),(600,531476439183843350),(601,57181383237668),(604,9335160512714548953245),(605,76473634987712128990503090),(609,4706034071859284243751928628248601),(611,131406270963909),(614,609133601721712462811527700550),(615,40878649520431437027892218338399928488),(618,999917878962077846),(621,1013428127551529110),(628,1015895),(632,623994323909329218578687262853),(633,123155772538976),(634,8523364151435908800665),(635,7121222419309793493125),(636,9445872501254350430382),(637,121508518387858),(638,100061867073561),(639,122608030015634),(655,138548935098421),(657,9076811514592278274198),(664,74356280566225577106915463),(666,11342651444),(668,77380144799411770624311449),(670,436900846270685201),(684,100065759117365),(693,722988418740655753939327975428),(694,42041906573280111658965842854001745953),(700,1062977070777794724),(703,596759038545220537671904321705),(707,105015239254048),(713,8117414155484079988869),(715,1013428127618572441),(716,77380107892408975294390422),(720,1071984270166769830),(723,4612194981816908029993),(726,463926289976598566),(733,4612194985665198825513),(739,4169459609948582707241),(764,1035953273654026336),(765,37480722248663321169739820),(772,35666484797865655720411142),(781,100067638968374),(783,4095636594410358423596),(785,9445746396616157946057),(789,15435964521),(792,9076811514592278274183),(797,563012082607079492),(801,1278104),(804,9445818459157327061168),(806,486445941273698377),(815,1139543211641372853),(827,68727060865097),(837,1153040266292764879),(846,15089860038491833032708),(856,4169459613796873543697),(857,9445859000900963131591),(859,4990067044145435728508737131765831),(860,1139544862318452929),(863,74357940935341591244529842),(869,2028401911310838193864330094723078),(871,55530236723208),(872,9335178533710396661980),(876,1153060608667254972),(878,972895731106570438),(886,140753462083774),(887,68723503702052),(897,1139534415212847257),(900,213856219611140),(901,1013415480079679516),(902,216055242866692),(903,218254266122244),(904,68726255222829),(905,213858904293420),(906,222652312633348),(907,224851335888900),(908,9445818460806795747517),(911,75566055071188231870718099),(912,68726725025845),(913,463918595878346759),(914,1126035159524434015),(915,9445872508949925126301),(916,8032641370782863016200643201654790),(918,3252501),(919,4612176966316739493941),(920,1139543212245459125),(921,3350805),(923,436896996973273113),(924,3350807),(925,1139543209560957085),(928,74357830281905344559308966),(930,3318049),(932,2400521),(933,3252517),(934,67623992074276),(936,3350821),(937,1035953268822188056),(938,1085494519158989007),(939,3285287),(940,9445804941212290506950),(941,53331213426705),(942,216057927548972),(944,217707194990636),(945,9445872502353861918877),(946,222105241501740),(947,224854020571180),(948,252566064807373066346919247876),(949,4169432591651031146543),(950,508966138500735024),(951,3837386691972967055367),(952,213861052039244),(953,216060075294796),(954,222657145061452),(955,563012082606874684),(957,855784546461073558),(958,126459139653737),(959,3187007),(964,1139542110183596189),(965,8892362091551220162729),(967,3219781),(968,3252549),(969,3318085),(971,3187015),(973,3252551),(974,3285319),(975,633901773564580930585797074976),(977,1085493418036633764),(978,7674732831760427630725),(979,217709342736460),(980,633901773675225362940823044252),(981,4058752127205888016406),(982,1044962114592628775),(983,8389271629),(984,563007134804615245),(985,3318097),(986,1112516666678870180),(987,8389009453),(988,797199263834374224),(989,288265014861987879),(990,33853944789819433645621292),(991,3318111),(992,3837377668281373466665),(993,62128916733969),(994,454896551404675113),(995,712772),(996,3252585),(998,125357748199465),(999,72846230253995843654844549),(1002,508942496047505425),(1003,31133160660864922755940356),(1005,83818490218491243023856135620567292389526567418904580),(1006,255033179546521786635035754500),(1007,596759038545247573015174643902),(1008,4169459613798484017169),(1011,851235858467405865),(1012,77380144857964065217847501),(1013,123710025187532),(1014,15101321420),(1015,4612194980715517452305),(1019,292764215503224854),(1020,1135033563357347945),(1049,8264843959344669401113),(1068,15436906601),(1069,8892375605650247983280),(1070,1035937877672665142),(1071,1080973873946370102),(1077,1035937877538447412),(1078,71939609662750368669941926),(1079,4353895502397200211990),(1080,30225285519868054475153412),(1120,463924093772251215),(1121,1080990366620786742),(1122,3837359656632179826705),(1123,8389492804),(1126,35667149065308140458000406),(1127,140753462083795),(1128,8117549265122436989068),(1129,53331683188761),(1130,531458844581601302),(1131,19647369106213181461676036),(1132,1013428677844287638),(1133,126456656355462),(1134,1139544861244244125),(1135,139103724642493),(1136,1139545961829769405),(1137,7084369465202650300469),(1138,427891448395448396),(1139,33853944789827131569438764),(1140,1085491219885859022),(1141,8302034753247350628505),(1142,132506252427473),(1143,977365238222078024),(1144,4169428067156857503780),(1145,74357498236005668642955430),(1146,99510097608728),(1147,633901773527669415401592455325),(1148,9445872502353526644929),(1149,1153060609204256956),(1150,8449622213886123122823),(1151,1013428127148458119),(1152,1139544861244620988),(1153,105565935550637),(1154,106113677860892),(1155,3172948079714691497988),(1156,130307094978766),(1157,9335178527112857051329),(1159,9445872508951536042172),(1160,3320765255823988736044),(1161,1153060609338237118),(1162,968384434159108228),(1163,1026913084218613784),(1164,1139543212782575799),(1165,702645111263600673),(1166,139104194666711),(1167,105007722922016),(1168,963854438668599336),(1169,84116263829544),(1170,8560262140434176327816),(1171,9445872508950931939516),(1172,9445872508949925167261),(1173,1080989265095893016),(1174,12819292332),(1175,8412399913481976782872),(1176,72846340893922941464002696),(1179,1153060607593250925),(1180,1139534415481462938),(1181,9445872513899069612189),(1182,118207768879236),(1183,84122774044758),(1184,68727060865084),(1185,7933005263191407771793),(1187,9445872500154771898583),(1188,1153060609338491102),(1189,900803498021822473),(1190,77380144857964063808282807),(1191,9335137996365948010660),(1192,623995533130310267332200071364),(1193,139100905971886),(1194,32989040255012),(1195,30226466255621554296102916),(1196,118478862856832460708495401),(1197,9335097462319832735908),(1198,76473634987712128386293907),(1199,531458844581601318),(1200,62871706505693199774892168),(1201,139100905914525),(1203,1040455223679312073),(1204,21762103707197362225094660),(1205,3837377660034230853670),(1206,4169419059958408093734),(1208,1026930679088717888),(1210,8855464076159572877366),(1211,62128917127200),(1212,633898146676441616215547707565),(1213,9445818464106941382829),(1214,633901471333153050184327495884),(1215,16845750444),(1216,562985691106377760),(1217,563017031214440493),(1218,6778667081),(1219,9335151509363181977757),(1220,9445602263832203878449),(1221,15905824890),(1222,16845873277),(1223,8855464086055177527368),(1225,1026930678417629238),(1226,68727664689229),(1227,436884902009765917),(1228,4169401049959085973511),(1229,4169401049959085973529),(1230,125357747904517),(1231,35667370430758767011749926),(1233,103915996954781),(1234,8389287996),(1235,8389165116),(1236,508962288599375942),(1237,1842034374364053553),(1238,73753035317191154129543332),(1239,109961633005640),(1240,8117414157133615865989),(1241,14905478154053365456928),(1243,9445872513899338244253),(1245,14966071328),(1246,1613906),(1247,328793011515498503),(1248,1153060609338491070),(1249,563005482785480745),(1250,8523260544995784310824),(1252,68727664943205),(1253,563017031214342189),(1254,9297861653860683423776),(1256,554007631661555782),(1257,9445818464106941358256),(1258,13825794191),(1259,4169292949822187552793),(1260,3837251556495415623705),(1261,1044962122512392367),(1262,4169432575156477370376),(1264,8523409190731657134287),(1265,9076811514592278274246),(1266,972895730301067411),(1267,1126023616330735799),(1268,463926291520200745),(1269,34156250045217882449068076),(1271,562979093835259945),(1272,77380144799408473029337248),(1273,77379554476576516559077533),(1274,9076870067985173766183),(1275,4169432575156343152648),(1276,75566940564452161588019367),(1277,126457259827241),(1278,9445872513900143747260),(1279,1153058959735447742),(1280,120410953269398),(1281,6308945942),(1282,1103503968993730758),(1283,1071983720276877513),(1284,1139545961830031567),(1285,1013428677844189334),(1286,9003074083390563582116),(1287,508966136420106257),(1288,131956697014313),(1289,68009493737162027396350088),(1290,1085491219684073617),(1291,9335137996365679403184),(1292,1080943079768596521),(1294,56631627399206),(1295,1108018015457779889),(1296,6494006103054195196039),(1297,73753182900152593737654468),(1298,47832447107091),(1299,4612194960923569856553),(1301,9297978754048064987190),(1302,9445840983753674440876),(1303,309519165997544756919897989124),(1304,9261364533069014925476),(1305,1787976884513071108),(1306,77380587615845131224563894),(1307,47832917008403),(1309,1080989267109158966),(1310,15302459497),(1311,131956697792617),(1312,292768064196550681),(1313,1085491220020134095),(1315,454896551270432809),(1316,65893393982526506971316364),(1317,508960089106292761),(1318,7047444454062500708488),(1319,563009334029361188),(1320,373841655125557252),(1321,4169432588350818648072),(1322,62128917159968),(1323,31131979875570177766735876),(1324,1013428127752855750),(1325,626470504595802700874704461969),(1326,19345063877848428137775132),(1327,1837530776884428881),(1328,463926292258414633),(1329,3173083187703512612868),(1330,283758665985802284),(1331,37478951172067865758367772),(1332,1153060608063168702),(1333,257510570782376071020819980296),(1334,463901001410486280),(1335,508942496047636512),(1336,1126030763625996460),(1337,292758717542432797),(1338,37782916647936049514119196),(1339,4353710854812276629529),(1340,139103120662711),(1341,1842002486311985160),(1342,15301681193),(1343,463926291855745065),(1344,531458844581371923),(1345,468430989786751023),(1346,12953575478),(1347,819738705199775877),(1348,1080990364607520792),(1349,3837386691973973729321),(1350,9445872513900344877244),(1351,972895731106570441),(1352,105563585773593),(1353,1044962122311327951),(1354,6778708041),(1355,1035953271506542656),(1356,463926290647785513),(1357,30226023524754383364472836),(1359,1139545961830064353),(1360,8389353532),(1362,539803519761609985081052635269),(1363,42540184510209612712206304548660781252),(1364,69520614010075535597117473),(1365,138548935098393),(1366,563012082808430628),(1367,175375997321260),(1368,15053106176230070952017),(1369,288265014660677676),(1370,288265014862004268),(1371,8389099579),(1372,8389091357),(1373,247606143699950350403966746630),(1374,6936696433976968110220),(1375,1126030763626258622),(1376,1139544861982597308),(1378,1277977),(1379,33852284393686771224117264),(1380,4353679326866038972454),(1381,5608368697541545656344),(1382,37480832969667857997201452),(1383,1080989267780247616),(1384,1135039613288546406),(1385,1139543212849610967),(1386,6778740809),(1388,1085494519158792367),(1389,1139543211775811774),(1390,118209782145156),(1391,7969714099905612619909),(1392,100066027552821),(1393,68010268698602296885616785),(1394,68726456885325),(1395,8389140539),(1396,126455918067814),(1397,35667149065323536439697440),(1398,609138438975003871660595593416),(1399,15302197353),(1400,860252403705200678),(1401,1819489987478298665),(1402,1783494176277905440),(1403,8892375605650248040624),(1404,139103322169534),(1405,1139543212379529397),(1406,125357748715625),(1410,1085495069048840375),(1411,141295566585920),(1412,1085494518689046718),(1413,8302003217603390611639),(1414,1085494518957662409),(1415,37782252628212986369548334),(1416,3837283095438648746009),(1417,108312969494662),(1418,247720521641435143),(1419,57177356419077),(1420,76171551048213166906933438),(1421,60480052568102),(1422,64986478234348858208944182),(1423,8892371097102147199144),(1424,8892199942722308931744),(1425,126459138875433),(1427,1139543211775549621),(1428,139104395632813),(1429,468429893161000996),(1430,515045322516465967765447049350),(1431,8892371097102147199126),(1432,609134207365628272593222172822),(1433,1108016365452378302),(1434,72846082666534654589804701),(1435,745540),(1436,76473561164703735578198173),(1437,1085489570416959660),(1438,9445818460256838688944),(1439,1085494517548261569),(1440,999917878962077875),(1441,574474001627545014367587459225),(1442,17531453724441157293981700),(1443,9335137992514435580061),(1444,9076798001593969721415),(1445,9076798001593969074199),(1446,563012082808430660),(1447,981902929958609095),(1448,8389492827),(1449,563012080190726176),(1450,8523395679932774949014),(1452,8560262142083443769477),(1453,13429734148748914237484),(1454,77380476935390587122335950),(1455,7969916788280344584325),(1456,8191327264457543311495),(1457,8523395679932774531204),(1458,9298244508218461790415),(1459,8117490733720645378193),(1461,15053002578593220976646),(1462,3837359659931050475552),(1466,35667149065325183559393312),(1467,4612154448320548937801),(1468,6612357717889013334045957464637512),(1469,277331515718200808123054522372),(1471,8389435469),(1472,4706088535477877643381044008779910),(1473,463906499438460975),(1474,3689754183793585520712),(1475,2089231806845254059076751080964100),(1476,35667149065323535231688772),(1477,139103322169407),(1478,9335133491666540486862),(1479,15905824828),(1480,120411020517574),(1481,531458844850053158),(1482,609133601721721462314133585958),(1483,563017030878896181),(1484,1076486768202145926),(1486,139102583701558),(1487,53332622712861),(1488,905307647540011140),(1489,1004367593928802374),(1490,9445872513900143747292),(1491,132506654875825),(1494,1067410293070250052),(1495,8191327264458147291289),(1496,2072790),(1497,4990042282019735149658621567631559),(1498,508960090515644448),(1499,117660629925952),(1500,126457260343401),(1501,30225949719762040749342724),(1503,122609976590540),(1504,10219933115482406223945),(1505,37480832969667857997201445),(1506,14967038156),(1507,70125114020586610859188256),(1508,1035925232349929606),(1509,77380144848956865694474416),(1510,9445804946160092782790),(1511,68723839180832),(1512,562985691710398512),(1513,77380144799411771564171424),(1514,34088551882774),(1515,77380144799411771899830473),(1516,139104396026076),(1519,1044962122311262409),(1520,1153058959735447774),(1521,4353872999243007352887),(1522,1013422626838913157),(1523,8781695141208057897161),(1524,1153054010859184318),(1526,1139544861244358813),(1527,76471273520681237493497884),(1528,292768063391268881),(1530,139104396026044),(1531,9076798002144061571207),(1532,68010268680581851062206621),(1533,532374972499518631726086824086),(1534,67624126308374),(1535,26642653190),(1536,1130525566757953671),(1537,4058752127207096115207),(1538,4990042282019698233650276585357446),(1539,138554573168781),(1540,68727060668489),(1541,9445746396616225120464),(1542,77380144857966262831538351),(1543,8892362091551219982469),(1544,4990022472863264961743147158880390),(1545,1013430877135978650),(1546,1139544861982818492),(1547,65289669010057028514816133),(1548,8781695141207319584934),(1549,9076798003793396162695),(1551,562985691106394148),(1552,1040449724912705683),(1553,72845344589573134576918664),(1554,68726725025851),(1555,1139543212245295261),(1556,9445818460806728720560),(1557,2597141),(1558,1049465172316979241),(1559,436884902144081949),(1560,9445818460806795878576),(1561,27179294726),(1562,1108005919353659542),(1563,9076798003793396162710),(1564,72846340934460285912645768),(1565,7584014377),(1566,74357239914028594649227399),(1567,7932955736241568268438),(1568,9445872506202152755387),(1569,1013428677843796115),(1571,68726725320777),(1572,71637415128356456089854150),(1573,1013422626637562001),(1574,2535452245765937192140834678652932),(1575,5839044630),(1576,70126220870269782511984775),(1577,68727060406301),(1578,4169450606598088564777),(1579,562985691240636452),(1580,79171347292193),(1581,83569393803297),(1583,71636529450430094686429326),(1584,123709689569481),(1585,101553901355192311743774736),(1586,9445872511701321760988),(1587,8302034750497363517593),(1590,68723503636517),(1591,131957436235919),(1592,68723033915437),(1593,391858251249369095),(1594,68725986926624),(1595,72846562344937562689806512),(1596,1013428126947401881),(1597,1085494519158989001),(1600,139104396042430),(1601,62128917061649),(1602,74357719556396108056346774),(1603,16624611785777595736539140),(1604,9003096602489420095684),(1605,609136020754375712235035672776),(1606,8191322758109136871577),(1607,131957302001805),(1608,1751935443647545390),(1609,8892371100950370828488),(1610,292178936622176783153389289476),(1611,1126032413497737409),(1612,114905475432480),(1613,436884902009765913),(1615,34088551882790),(1616,112163609419941),(1618,77380144799411771630887057),(1619,1153056759436787835),(1620,59380540940324),(1621,1139536614236217537),(1622,65289669010057028514816135),(1623,633901773527669423098173849757),(1624,110511187443849),(1625,1139545961628704990),(1626,9335047902374241239068),(1627,1153060607526084765),(1628,2990417),(1631,531458295094239270),(1632,139104395911375),(1634,1315106070263595045),(1635,1139534415615705294),(1636,139103322218702),(1637,5503557705),(1638,53332622827593),(1639,869278294590521368),(1640,8892393620597372362928),(1641,17282012711228561125202492453550333956),(1642,3984965149812410785837),(1643,77380329334410901586665678),(1644,105015240130715),(1645,1918587497650707283972),(1646,4169459612147606102033),(1647,1013422626637553797),(1648,14315123789751604518916),(1649,14362787959),(1650,3209981195394148917252),(1652,1013428127752831126),(1653,77380144799411770892746909),(1655,68727664549933),(1656,999917878961823879),(1657,999917878961578119),(1660,123709689569425),(1661,1035953270835454006),(1663,35667149065323534828773383),(1665,8892402627796626940069),(1666,21761550277852453192908804),(1667,4169459613798484222000),(1669,139103053660317),(1674,999917878961954963),(1675,77380587593332633129058480),(1676,8191327264454791602311),(1679,1918587497651042828292),(1682,4612194982366663966756),(1687,463904850171043881),(1688,1153058959534121150),(1689,31434395815932269334568977),(1694,7969700589106730508424),(1696,1315079681447624741),(1697,468429893160902701),(1698,70125630574459423940616337),(1701,436884902143983641),(1702,161082346160172),(1704,12953264180),(1709,14942326625993236824068),(1711,468429893160738821),(1715,508942496182009897),(1719,51682885427225),(1720,563012082741321801),(1721,508942496182009901),(1722,563012080190865453),(1725,68727664730189),(1726,4538430527368699109414),(1729,4353900032388126728239),(1730,35665710034617308832768041),(1737,508963938873499696),(1738,508942496181723153),(1741,3837233542096905895941),(1744,531472590289100822),(1745,14499388562457818710020),(1750,11953940569759406424068),(1755,1013431426824650909),(1760,132506654851196),(1761,132506654310463),(1763,123709890871453),(1770,57177826205701),(1774,123705863905296),(1775,508966138500735047),(1778,9335079443514820132892),(1780,132506655170758),(1787,9335047906772287815708),(1798,12952436760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224420e83cd0595 0x141633289948837 0x22442c1841b05b2 0x313c22584ab00d2) (w 0x106e34a8d6f01f6 0xf3451280e302e1 0x313c6b780690b06 0x14cc426817181f6)) (q (w 0x2cd234cc4ef03e6 0xf9410846a78a12 0x1cfe16386870562 0x215c17b80eb10d1) (w 0x205444881b30b6a 0xbcc40841b38c6e 0x202c2da880f01d6 0x127416286a7103e))) (q (q (w 0x1c8c17a42f38a4a 0x203217ac4ab01b6 0x209a353c69905ee 0x218429c82f502f2) (w 0x20da391c3ed101e 0x14e4402817904ca 0x16d440f84e5194a 0x21cc09f87d084cb)) (q (w 0x1d7e2af80690b96 0x14cc40682870a71 0x1d7c17a85250df2 0x6cc13287230d4e) (w 0x1a4299869905e6 0x7cc2af863707da 0x6ce29280b10df2 0xbce25589bd02dd)))) (q (q (q (w 0x5b4348819f0e7d 0xbcc41180e10572 0x22f42da88650f16 0x169401381b302db) (w 0x210405881f300d2 0x8a44de85788367 0x1bac49686011796 0x1be435186bb0a4a)) (q (w 0x1a42d284ab0366 0x9c0b641b38162 0x7cc05880690b4a 0x204462b881482db) (w 0x103c1dd861b0192 0x1a42d2829d03f2 0x1e8c0cf8189075e 0xae637c80b083f3))) (q (q (w 0x19240d98c290849 0xae405880690b4a 0xbd620d887885e7 0x58c3e487f715e9) (w 0x3ec0b888050b96 0x1bb20b8c40700d2 0x189c2958163123e 0xbd40b884250ff6)) (q (w 0x101c0d981f30a66 0x2c431b855f02da 0xa7c0fc880d07da 0x12741798267053a) (w 0x58e15c816d0162 0x35c16c85050fad 0x101c627858301c6 0x3ec25580690d2a))))) (q (q (q (q (w 0x18dc2af81f310c2 0x203c0b683ed0162 0x9ea0b1c16310aa 0x2ff43624171866a) (w 0x1bb4327836b0bce 0x33ac0ab84c283f3 0x9ee28c849d075e 0x9ec212862703f1)) (q (w 0x146407088370572 0x12742d28d6f189e 0x3ec0b681b30162 0x58c2da881f1106) (w 0x21320b1c1f300d2 0x1e8c21241f983e6 0x25ec5e586270452 0x1694186849d0c02))) (q (q (w 0x1e8c0fb86488453 0x2c441e82290fd6 0x7e42da81630366 0x58e05886f900d2) (w 0x13141dd89bd0815 0xe7c0b7883c83ef 0x58c05884ab097e 0x2a9a0b7c0690b6a)) (q (w 0x2ba20fcc3af0bfe 0x313c078847f05ee 0x7cc05880a30776 0x992114c16f02c6) (w 0x45c03485190df2 0x5bc114886102c6 0x7dc0b680b103e6 0x58c05884ab0d2a)))) (q (q (q (w 0xb140fc87ea82db 0x5bc0b688910e0a 0x7cc0d9816309ca 0x127403485a50982) (w 0x159c59b41638162 0x1a45a8840702db 0x1a40b1885882df 0x131428c82ec8367)) (q (w 0x2c425580a30776 0x28e40686950366 0x10f41dd8ba30a91 0x1be44be864f1892) (w 0x28c48b84e50c42 0x169425580270d2a 0x58c058849d00d2 0x9442ce40a38366))) (q (q (w 0x58e34f867f12fe 0x34c428c892d09f9 0x1be457b816317c2 0x127403485a50c42) (w 0x7ce0d980a30162 0x7cc31086f912f5 0x1694058849d0366 0x23b44bd40b180d2)) (q (w 0x1be42d286210606 0x236c17086ea8367 0x1aec292820103ae 0xedc00384250042) (w 0x67432c848b092e 0x1df414a8601059a 0x169410581b31772 0x1f7c57e41b38df2)))))) (q (q (q (q (q (w 0x21120ebc6210afe 0x7de42681f38b66 0x1304186892d03ae 0x1a405881b30df2) (w 0x2c40f9806883af 0x324c51e41f3909a 0x2c4260852b03e6 0x2b644bf41f380d2)) (q (w 0xbb45f086ed15fa 0x2da0fcc6f90c42 0x8a615280270a12 0x5e44118c1f1029) (w 0x4d4072815504a3 0x8a4609831906c6 0x6240cf886b054a 0x27c35d86e70f6a))) (q (q (w 0x125c2518425076e 0x2ee42d280270916 0x75c0fc885d0efa 0x1be4376837b119e) (w 0x1a405881b303e6 0x304a09ac0070016 0x9440a542658452 0x946152851701ca)) (q (w 0x153c2758179016d 0x99421282511486 0x6240cf886b054a 0x19e41db809f0af6) (w 0x17fc14f8cd90cde 0x193c32b81b50e32 0x9c2608007026a 0x21743be8bb90b4a)))) (q (q (q (w 0xdec46781d703f2 0x6cc0f986f90dda 0x2aa09ac0690162 0x119c32b825f053e) (w 0x9c05b40ab8916 0x8a438f40b7854a 0x684435800d016e 0x1df45dc8189033e)) (q (w 0x1a4058842510ba 0x2dc4de857a816f 0x1aec373866f0cf2 0xfa43f480ab084a) (w 0x1304376837b026a 0x2ee437c85a50956 0x6cc0f981f90efa 0x2ae03480b103ae))) (q (q (w 0x2de41785b3106d 0x6d6034813581d6 0x1a142bd802502a5 0xc6428484831826) (w 0x1a4416342518622 0x169412881b510d6 0x7e431384250efa 0x84418b831103e6)) (q (w 0x2c40d980ab0c52 0x27c0a9425180d2 0x21ac0da822907be 0x9440c4819f0342) (w 0x2ee41bd83190622 0x8440eb885d0efa 0x2ac31384250c52 0x2c40d981f303f2))))) (q (q (q (q (w 0x4cc0da409f80d2 0x142409a41338162 0x67c43581331826 0x18a4108877d1772) (w 0x7e40558627084a 0x6cc04f8a2d0cf6 0x1be403480b103e6 0x192c0038b808267)) (q (w 0x1ed42bb83b70042 0x28b433786790266 0x75c37c85a5013e 0x7cc0fc877d1772) (w 0x18a405880690366 0x6d4435409f8156 0x152427582f702f2 0x1be424b84c10a9e))) (q (q (w 0x7cc0fc8bb9013e 0x2ae05880690366 0x15e40cf80eb10d5 0x2ac2878437016e) (w 0x2ee43be809f0bfe 0x16940d981f303f2 0x211204fc0b100d2 0x27c42740ab8162)) (q (w 0x27e03480ab0b86 0x2ae42285c3109d 0x14a437a8a0518c9 0x4ce01388a48163) (w 0x14e53d80530595 0x834107863514e1 0x2c0878c04826b 0xd740aa41538d52)))) (q (q (q (w 0x2c04441b38a22 0x27c44540898012 0x75e56481ea836b 0x7ce2e783b30af5) (w 0x1a942ad85cf11e5 0x67c20184ce83f3 0x156c352859b0352 0x1a442e6813d08ae)) (q (w 0x8a60ae8bf0841f 0x229a128c5830ed1 0x59c033425f804e 0x90c125859080cf) (w 0x9ee345855084cb 0xa762a684330aa1 0x25fa15ccbb31409 0x1fc09442c58c5e))) (q (q (w 0x16d40dc88cc859b 0x2fe45a742e18d26 0xbd62718b5485e7 0x160c0a78ccb0385) (w 0x3f45128a37189e 0x53e03486950956 0x2d620e1c5d307d5 0x11442ba42f798c2)) (q (w 0x4246214317875e 0xf64209436389c2 0xfa61658b6a87b3 0xfae5bb86671309) (w 0x100e11b843f0c25 0x101e29b87250c89 0x2d8a205c3e713c5 0x17a4558441b927a))))))) (q (q (q (q (q (q (w 0xa4614d8290887f 0x1d9215cc6750571 0x20c69e44519866 0x2e63b380b888af) (w 0x1f6420e85f716a1 0x130e2e48b1088ff 0x133e1f0852718cd 0xe42275c5cd1609)) (q (w 0x27e426e44fd8dfa 0x14e635a87068a0b 0x14fa22bc4e308ad 0x9042c8434b8696) (w 0x9941cb857f847a 0x26406045838d26 0x313c0b08ce48b23 0xb645a5858e8c37))) (q (q (w 0x12a633584a90cce 0xeb22c7c36f0e25 0x1e4452f8b370032 0x14fc5a98af50ece) (w 0x366a324c09114aa 0x17fc3294015802a 0x28611b80a08c97 0x335a11bcad508fd)) (q (w 0x137c179467b8846 0xbce1798a0a8d33 0x19520ebc1b103ad 0x189c24586ed0456) (w 0x141c28684250a56 0x1ad436885fd13fa 0x1aa664088a68d4f 0x2e1a1a9c353107d)))) (q (q (q (w 0x30f421240f381e6 0x17341f246d18c62 0x1aec37547238ab6 0x20417d47258d3e) (w 0x1ec006473f8252 0x137c4f2840d16c2 0x223a3afc3db093e 0x321a3b4c83f0116)) (q (w 0x14b433d478b8556 0x1f262168b7a8f6b 0x1bbc36687cb8ad2 0x198c07684bf18e2) (w 0x323ebc2a50d92 0x138c61083db195a 0xb6412187dc8fbf 0x1f76152869711aa))) (q (q (w 0xb361668ba10251 0x14fa3f2c6a11869 0x31d463147e9888e 0x201e01388be8fd7) (w 0xc32407c2e7107d 0x10f430948118a52 0x188e28b8622904f 0x119e1ea852708cd)) (q (w 0x27cc4f88db70aa5 0x188a293c70502fe 0xb3a2a9c41f0846 0x137c17382ef0a4e) (w 0x1a4c45342cf893a 0x28c40c42e78d2a 0x30e40e184908147 0x107c00384e500fe))))) (q (q (q (q (w 0x39440741c38762 0x28e16781c30146 0x70e1c88be90849 0x213c051870506fa) (w 0xb3e04f88308147 0x23fa1c8c5d91795 0x43c62144e58222 0x139626f84e5001a)) (q (w 0x211a293c09f114d 0x28c2728623813e 0x33ac38281c28147 0x5fc382837d0a52) (w 0x28c04f8897109e 0x28e17780a3135e 0x10ac2408cb90bed 0x10ae1da84248387))) (q (q (w 0x20fa240c0271061 0x13ec0a5405780ae 0x1c16072881489cb 0x2442414c0e500ad) (w 0x2b7c03648538f5e 0x146c258406d8252 0x168426384128963 0xcc30444118822)) (q (w 0x131e15282d705aa 0x146e16b878b05a5 0x20b41958dc70a99 0x3b419c8c4c8a9b) (w 0x144c46845a181ba 0x3ee07d88468c13 0x104601d80450821 0x1e2e44583371061)))) (q (q (q (w 0x252242ac0271115 0x299a42bc62d0a5e 0x17c40a04861997e 0x3252431c2d70a36) (w 0x18f40f748658cba 0x21a624c854e90cf 0x19c450286b30571 0x702359c5290573)) (q (w 0xde3208037047a 0x15242a881790a2d 0x1fea0e0c423083e 0x7f2435c8850faa) (w 0x31841ec41fd82b2 0x6e447843d9884a 0x163e1b6858e90e7 0x20fa43ac6a10cf5))) (q (q (w 0x14a45ae435186a2 0x21de33a8671151e 0x2522455c2570039 0x1a8429786dd08be) (w 0x2aec2f987a68dbb 0x3640738c730e1e 0x1b2436686630d5a 0x366152833b18e2)) (q (w 0x364364844513a1 0x1782073c6970676 0xf844bc86550c02 0x1aac4c5433b88aa) (w 0x2ea22ac6e70caa 0x159c5c245e184c6 0x17ce2558d7b0d8a 0x17cc332825105b1)))))) (q (q (q (q (q (w 0x1f1c0a78c4f0032 0x11420a7c69700d2 0x30620dec1bd037e 0x23d441f42518ba6) (w 0x216e2e9885a9193 0x232e3148c0d0dd1 0x2356211852d1915 0x28c2159c2b3107d)) (q (w 0x1c041aa48db8ce2 0x2e5c10a874c86ab 0x856196821b0732 0x86e2cb86fd0d15) (w 0x20fa1acc359107d 0x66c41f41a38346 0xd3e1a7883e8337 0x20fa163c2c7107d))) (q (q (w 0x1a4441f468f8d1e 0xba6174883e8d23 0x20fa175c2eb107d 0xac441f42af855e) (w 0xd261a4883e8563 0x20fa0cfc19f107d 0x6a441f41a5834a 0xbf615d82fc8353)) (q (w 0x20fa17dc2bb05f5 0x268c41f435d86ba 0x1d364a9883e8e03 0x20fa476cb1d107d) (w 0x2ca441f48f1964e 0x197e32f883e91e7 0x20fa47ac93b107d 0xd0c41f48ff984e)))) (q (q (q (w 0x243665b883e8687 0x20fa48bcbef107d 0x11f441f4933968e 0x8c6118883e88fb) (w 0x20fa1b0c2bb06c1 0x1cc441f493595f6 0xc26184883e8e63 0x20fa49dc2bb17f5)) (q (w 0xf9441f431b8636 0x22e045883e87cb 0x20fa107c20f107d 0xaec39f41b38366) (w 0x1c8e391883e8577 0x7c239fc4e111a9 0x7ca41fc5c50506 0x1adc2bc41f38ab6))) (q (q (w 0x19141ff8673035e 0x7bc1cf81890bce 0x20fc507847906ca 0x18dc141806113ee) (w 0x1ade0ec85c307da 0x20fe0f789f507fd 0x251609c84ff0cf5 0x17fc32c84310af1)) (q (w 0x1bc429c86ec8863 0x39c29b45398d3e 0x1b3206cc0d90a3a 0xd843a640e7866e) (w 0xee42b988f911f6 0x1c67983d9081a 0x107c4a3852904a6 0x23745c6845f090a))))) (q (q (q (q (w 0x1bd435084df10ee 0xd8657c891d04c2 0x92c22487b11221 0xf662f485bb18aa) (w 0x12161588349058d 0x2f4c630896710e9 0x35f22b9c5290aa2 0x305c3ef45bb8cb6)) (q (w 0xb8c37847b187b6 0x2f7c31685d710da 0x134c342868109aa 0x2d623efc3db0d4a) (w 0xb8c00686f10b2a 0x12dc34084d519e2 0x16561ed86a509a6 0x21b65a2831f0e29))) (q (q (w 0x17a42f88d4d043d 0x149428483de843f 0x21de19b86c890eb 0x44c2918b4f09b1) (w 0x2d3a291c4df0da2 0x2a2a283c5070a1a 0x1b9a368c2d50cd2 0x1b9e35086bb0a5a)) (q (w 0x19f434482b30a45 0xa446e381868567 0x125c32a85490aa2 0x132c1f084250c0e) (w 0xb8c106867f0b46 0xbb44088be10dda 0x14a431086f90606 0xb8e04580568523)))) (q (q (q (w 0x9ea176c12309a9 0x24c4212427b8a52 0x1dbc48344cb969e 0x148e33584af05b2) (w 0x19f60dc869b0da1 0x19f41b582070445 0x17062e084b2840f 0x1372368c4e502a9)) (q (w 0x23aa26cc4d90a82 0x150629485970866 0xebc2ff85d90ae9 0x11ec62c853e91d7) (w 0x4a247cc8431092 0x1d603a84e30216 0x42e20c8b7b16a1 0x255420cc58f0559))) (q (q (w 0x1942498c0ed098e 0x269a115c9c10456 0x257a1ebc33107ae 0x92e34b82470496) (w 0x1b3435785e910e1 0x1912438c6c918e2 0x92e2e2826d0496 0x1092047c26d011d)) (q (w 0x254e33f86bb11d6 0x2cca023c0470a61 0x2e3c2bc45318cf2 0x259637c8be88cf3) (w 0x68e1ac81a3058d 0x14f24b7c1a5058d 0x99c05f447788ee 0x14f66308548817f)))))))) (q (q (q (q (q (q (q (w 0x9f416182210c81 0x2a84488427d865a 0x25e623a853692e7 0x14a426f8c610b29) (w 0x111c23f459592ce 0x262e2708bae92fb 0x24c24c8c0e5098d 0xcc434b82a518e2)) (q (w 0x14dc1388d929263 0x1dc43ec846b0bee 0x65c3a387510e26 0x1bbc66587210b4a) (w 0x198c35686af07ae 0x3b4198855f0d92 0x65c3328c70832f 0x255a0cbc3310d92))) (q (q (w 0x10a625f842901c6 0x268600683b3182d 0xcc4390872f134d 0x24a446589628e5f) (w 0x124e21284930c06 0x1d6230ec61d16f1 0x14242128b4f0c4e 0x14a437c85490a1e)) (q (w 0x1923acc4df093a 0x1e9c38e812f08ee 0x39406e8bff0e1a 0x17ae2f585b9166e) (w 0x247457c87890db1 0x17aa38ec5110dea 0x16e423a83fb0062 0x4be0978ccc8b73)))) (q (q (q (w 0x12ca2f5c22519a9 0xf4c36747898582 0x1e642b580010026 0x12b420e87730ea2) (w 0x1b3a000c6671656 0x1b621e9c401088a 0x53a222c6ff06ba 0x13a46728a030a3a)) (q (w 0x157435f8cc6829f 0x11f43108a3518ca 0x282448e88f10d1e 0x14f2256c5290d42) (w 0x137c29486f500be 0xc7e2e4831e80bf 0x2a1a286c50d124d 0xbe441e453d8012))) (q (q (w 0x15ae352885685f3 0x1d92352c0eb1015 0x1afe1b7836d10da 0x1372367c3231689) (w 0x1b5a093c4d3024e 0x129a1bbc6d506ee 0x250226ec4230842 0x137c57146d78662)) (q (w 0x1e66174883c8ee7 0x1e9e2e984a11a05 0x336a2d5c5ab0c99 0x10041fd80110062) (w 0x163c07682ac87f7 0x21f2156c2a5183e 0xd9a326c87f013e 0x15321b3c88d0a52))))) (q (q (q (q (w 0xf6c52c485789c2 0x213c30a827c924f 0xdac15686f10156 0x1a5c15283ed05ae) (w 0x268e0138800855b 0x107e20f84230a29 0x19ea353c6ff0d4d 0x26d63508b3b0e4a)) (q (w 0xd4c185843d1581 0x10e421a840c8617 0xc2e347830a887b 0x1c5455c8c530ec9) (w 0x67c41e49b981b6 0x271e610800c833f 0x14ea4e7c01703d1 0x1eaa4e8c47111ca))) (q (q (w 0x16d403447ab8372 0x1ce039883c93bf 0x13dc062845b0159 0x1dc0c0820b052e) (w 0x6063008654815b 0x14bc549867f192d 0x1ba42c389d2852f 0xe943c487c088b7)) (q (w 0x161e492842489ef 0x8e2374c6030849 0x138410d47898532 0x164624c85908437) (w 0x1fb40a885030de1 0x12646e38635084a 0x288405e829b091a 0x140e020803d012e)))) (q (q (q (w 0x259425189610849 0x25c55e86d0924b 0x2032368c20d06b2 0x564412496185d6) (w 0x13450949e392c2 0xa044eb81ef108a 0x279637686f9109e 0x149429585910849)) (q (w 0x96c12e85b513ca 0x6bc0ea8bc90706 0x188a12dc84d107a 0x22452445258a52) (w 0x22604b8359017a 0x13546748543119d 0x136c044846508c2 0x1094246809f108e))) (q (q (w 0x14940aa85090a1e 0x24b41c08359012e 0x45c0ab825b0ef6 0x258415789e30292) (w 0xd6400584e48113 0x10c05e425b812e 0x2fdc5008547007e 0x213c2d88069108e)) (q (w 0x4e41ef867b0a02 0x25c12d815109fe 0x1a8c496838106b2 0x2e005884d107a) (w 0x151c49282a10185 0x14a46788a010dd6 0x140c034897f108e 0x1040e687010b6a)))))) (q (q (q (q (q (w 0x2c1728047007a 0x20f40a4884d0112 0x1a8c0ab8387055e 0x212417489e312c2) (w 0x22aa005c96102ce 0x2354378854704c6 0x1c041a489450d76 0x1dcc1ef814d11a2)) (q (w 0xf604985291362 0x19c433b857d1095 0x14c45388845003e 0x18cc23387a5017a) (w 0x259442785290152 0xa8400e403f925a 0x25fc37882e904c6 0x33e44b28611007e))) (q (q (w 0x214401e85091b8e 0x1b445f281b3125a 0x43c088800d0126 0x1a8c0a486230a52) (w 0x25840b3800b1092 0x564412838702ae 0x564406400b92c2 0x1af4378403d904a)) (q (w 0x52c6e384fb0c5a 0x109201fc0931362 0x1bc435d82dd07c2 0xb7c01f87010c5e) (w 0x5245f286d1125a 0x44401e880d001a 0x188c0868529021e 0xfe00586a302ae)))) (q (q (q (w 0x434020cc5b1091 0xbac01f80408087 0x2260b08824807f 0x2a648d88331035) (w 0x34442385951089 0x8c442885e9013e 0x213c0458aef1096 0x211c3af8844817b)) (q (w 0x2404f80d10772 0x214428784fb0bd2 0x212c118814b02aa 0x1c0404b808b15de) (w 0xe041c1892d0a4a 0xabc42780bd0ef6 0x55c01f814905d2 0xcec21240bd8016))) (q (q (w 0x233c675829b19d2 0x18842948811163e 0x2f431186f90606 0x2c01f82e90292) (w 0x10401e880d02ae 0xf662c88488017 0x1fd2005c2eb0015 0x2094006815d00ee)) (q (w 0x14443028444807f 0xd743478bec817b 0xa0448f8af8821f 0x214400582e9107a) (w 0x1e5c23783ce8273 0x29943a3808f04ca 0x4c10e80510332 0x157c4ec81eb03de))))) (q (q (q (q (w 0x352c180869300ae 0xb1a0a6c2810b8a 0x6bc61f8add0352 0xc846a5836b029a) (w 0x15c171884d14de 0x2124174883d0502 0xabc16484c10272 0x2ec4428868f0016)) (q (w 0xc240d6413990a2 0xd0c05e890d1266 0x1bfc321835d0a22 0x15c47f8642817b) (w 0x9c08b80bd1092 0x214409c884f107a 0x14b437440bd85d2 0x24b43798adb11f6))) (q (q (w 0x4e634788f31982 0x2a320a6c6ff0a19 0x1641ff41598d6a 0x576210860880b3) (w 0xb1a0d6c6f91815 0x20f20d9c9a70642 0xb041ca41cd8bbe 0x1dd456681470ae2)) (q (w 0xe9459b847116da 0x1ed2118c2a50326 0x1a8446a425b8d42 0xa8629787de8537) (w 0x150216ec4df0ae5 0x1a5c16d42df89c2 0xb966bd84e885b7 0xd6a174cd51199d)))) (q (q (q (w 0x1ad448543098d1a 0x54e25b81528677 0x20421a1c35f14b5 0x1a8439f43498df2) (w 0xd7e27187b086b7 0x2b2047c5b1011d 0x16f406840ad800e 0x5be0b784e881a3)) (q (w 0x2332058c6a10161 0x19bc15c43818d36 0xe0e35086b28573 0x13321dcc37b1369) (w 0x1a7c28243ff8cb6 0x1b60ba806c888b 0xf4a115c6f30455 0x1bd425643d38b7a))) (q (q (w 0xbc604f82f088c3 0x12a2017c557005d 0xa4c41e44678cba 0xa5614a883c8527) (w 0x20f20cdc19b1079 0x174441e448d8bb6 0x12b62ee883c8953 0x20f2266c5d51079)) (q (w 0x114c41e44db8bae 0xa7e14f883c88a7 0x20f2145c28b1079 0x7fc41e42898512) (w 0x7d60fa883c83ff 0x20f2040c0811079 0x21c41e4085810a 0x1f603e883c810f))))))) (q (q (q (q (q (q (w 0x20f203cc0791079 0x71c41e406f80de 0x72e0e5883c838f 0x20f20e4c1c91079) (w 0x68441e419d833a 0x139629a883c8343 0x74a100c2011079 0x7640ea41d383b2)) (q (w 0xbfe0ec82fe83ab 0x178a27fc1d90bc9 0x76417e450183b2 0x7660ec82fa85fb) (w 0xd9217dc5f309d1 0x62416343658c6e 0x14162f381408a07 0xfea286c25903a5))) (q (q (w 0x32c19b80ef1782 0x2b544c289a70322 0x32e5bf83a50966 0xe9425982c1134d) (w 0x111c550834a8a4b 0x2d44472434b8a7e 0x2dd43878af48a57 0xd2c29d4535805e)) (q (w 0x168c0e984cc8a83 0x2f84310867f0b36 0x1a0c33881a28a87 0x12f625e89e88347) (w 0x15c614a828b0421 0x26422b9c18f0b81 0x764043457d8d36 0xecc27845918252)))) (q (q (q (w 0x73420945958342 0x1bcc393459b810e 0x31401c80c08b63 0x1bb416286ea8073) (w 0xb161968d72818b 0x4340ab89430079 0x1a1411784d48b83 0x1a8427a83db0d12)) (q (w 0x1d8c657422f821a 0x244c1ce8d0b04ae 0x95e1b583571382 0xd5e1508b910b0d) (w 0x2afa2c3c36b1631 0x2a2c30a866915e2 0x88e0dc869b0446 0xc4a2e8c29f0079))) (q (q (w 0x25aa189c3af0bb2 0x25405643af8b7e 0x2bcc0a38b92815b 0xcd45a245d584ea) (w 0xd0445745d7864e 0x23822ecc1af0372 0x10cc46545db8d42 0x180c0ac86d30e9a)) (q (w 0x31922eec68f0d6a 0x14b42858a350906 0x18a437344838d42 0x1a842ee874d084a) (w 0x3ac41645df9982 0x33045ec8d0b0bc7 0x17965fa85df0bb6 0x1094301822b0db1))))) (q (q (q (q (w 0x1a8431084cd0dce 0x101450045f39982 0x2a6442544058fca 0x7ec5c48bc28c13) (w 0x280232dc5570b56 0x12d4646810d07ce 0x16c42f1465d8a5a 0x1f9c2f9466f8bba)) (q (w 0xa942f185131252 0x1774447866f10f2 0x1b9c21245e38d42 0x13340e387408be7) (w 0x19ee23e82c68cdf 0xe1c075819f0e9a 0xc441bb469b8d1a 0x267a359c3851206))) (q (q (w 0x12c4d046d38372 0x285c650404b896e 0x19fc2b88575129e 0x17f44878ba5062a) (w 0x194218ac48d0d1a 0x19bc1458555175a 0x31022bac4cd0c4a 0x15242128a35086a)) (q (w 0x1384381898b128e 0x3324632867515f2 0x10d629486a10ad6 0x1e600380790bc1) (w 0x86c63c804b0d65 0x1b7434582610d6a 0x281448e8cc908ca 0x17c28384df0a52)))) (q (q (q (w 0x290c474404b95f2 0x17e270835b035a 0x123430082950cb1 0x70624581c0835b) (w 0x1196246819f0af1 0x152660788fd0019 0xec428b8123186d 0x166c04389151872)) (q (w 0x137c3508529039a 0x145e0bc8363093a 0x10945a786271799 0x14a45eb850f0a12) (w 0x1896070870a8bc3 0x2bdc0b1c97b02c5 0xb7c212466f8c42 0x6744d6468b84b6))) (q (q (w 0x1af4212862f0422 0x1bac39286ed0ce2 0x2b41dc46dd8ab6 0xb7c20d8425094e) (w 0x14a410d84e10b2e 0x69c1da88da815b 0x5fc67541a78c1a 0x86c1ad8424876b)) (q (w 0x20742f385aa8773 0x259415a86ea894f 0x183635085290b2f 0x189c32b81811859) (w 0x233c67441818916 0xeec30a80f10dff 0x6e410386d305a6 0x11467447038a52)))))) (q (q (q (q (q (w 0x233c34f85430b46 0x14a45f0867f0c42 0x1c2e30386548a87 0x150c1f08425092e) (w 0x4440238ce88a87 0x30b40d38111801a 0x1a0c1a4860719a2 0x14a44f381530d02)) (q (w 0x259421284970d46 0x102a0d3c4fd06fa 0x37c41d440b8c62 0x30041cd86ea81bf) (w 0xb7426f86a10a52 0x25c14982388737 0x2d442044fd833a 0x182c0ce85768c63))) (q (q (w 0x1f4006419d8d1a 0x39440f407380e6 0x18c40f0407d8d26 0x213a351c8410f32) (w 0x2292387c84512ee 0x1a43978897032e 0x1c96034887c832f 0x21244218c5b0e1d)) (q (w 0x26ac20e47278c62 0x15f61c5857c8e7f 0x101e1b5838d080d 0x213c42284751322) (w 0x1a8426086970e1e 0x1c9c42186b503ba 0x1d061b589908e1f 0x21443afc72f1261)))) (q (q (q (w 0x1dce2608763822e 0x2124393870f1086 0xe341e187dc8e1f 0x264406e80f106da) (w 0x15f44d189550576 0x3b423a815702d2 0x22a444b885112ee 0x1a5c0348197114e)) (q (w 0x21240ee8bb70592 0x65e393870f09ce 0xaee60a835d1049 0x11d435a86a1080d) (w 0x65e0cb84e48787 0x25da203c0e5102d 0x65e42781970082 0xe2c37586ab0d91))) (q (q (w 0x38c6d644e786d6 0x210c0cb88448afb 0x30045cc84d2832f 0x1a8437586ed0d02) (w 0x65e0cb88488e1f 0x264c32dcb370cb5 0x20ac6858bd91102 0x1c9e36086371106)) (q (w 0x15023bac9bb15b5 0x1ec642887978662 0x5d43dacc230849 0x200c241829f0102) (w 0xb2431b8231106a 0x1f7e66086f30d82 0x1e7e379848d0f3d 0x3ac3cf875b0fbd))))) (q (q (q (q (w 0x8c4452475b908a 0x1a431b875b112e 0x196a3adc79f0d82 0x1d6c272465b874a) (w 0xa7c04087b48eb7 0x1d6c3d884e48f6b 0x2223adc631032e 0x2fd4115862912c6)) (q (w 0x17f6350848d0bfa 0x51c38a876f1099 0x12cc4c880dd0ac6 0x212c076819301a2) (w 0x1a5c03485fd054a 0x1a40cb88470ac7 0x1ed22fec6310eb6 0x20bc3ff8cc10906))) (q (q (w 0x13923dac6f3112e 0xb240cb87b50bfa 0x5a40ab80690c62 0x18c20b4c75b02c2) (w 0x5a60b480690ec6 0x11962f3839f08c9 0x10920b4c16909c9 0x142c4a7836b14d2)) (q (w 0x2dc0c484c7136e 0x169434b80eb12aa 0x2f6437980270d6a 0x13943be8bf50642) (w 0xf5c272450b822e 0x16943be850b0ff2 0x5a60cb863102d2 0x330439385b11049)))) (q (q (q (w 0x16c4417450b884e 0x1f428545fd90f6 0x330414d84250bfa 0xf1203ec069108e) (w 0x1b0431b879f0462 0x2062118c4070ac6 0x3ac03e823101ca 0x5a403484ed032e)) (q (w 0x8c62ee842480fb 0x1bcc3508cc10536 0x11c432d81328a17 0x229c44b81670f3e) (w 0x1f428582e71032 0x13b40cb86370d82 0x1ec203ec16900d2 0x4ce03e81690082))) (q (q (w 0x2cdc5a884651101 0x31d403488e515aa 0x1e6429f853b088e 0x2c4094563908a) (w 0x21442b1865b82ce 0x2d44232881c8ac7 0x1a44728ad5166e 0x14c11b89d088cb)) (q (w 0x31d4034863708ca 0x14fc29d8447179e 0x38c29a87c8846f 0x239459b8b5101ae) (w 0x111c11b889d102e 0x31d45e7853f0a76 0x10434b80690c6e 0x1f4099856310a2))))))))) (q (q (q (q (q (q (q (q (w 0x28b203ec169032e 0x6b438c8b9f0a32 0x10944db8433016e 0x1bcc5ec8bf51982) (w 0x1a843be85a50d6a 0x16cc44b40b78536 0x13a405b88a70267 0x1df42d283d70ff2)) (q (w 0x135c34482c6816f 0xc843b387f701e2 0x1464223834b08fe 0x14ec63a8bcf0a7e) (w 0x21740208ae70d22 0x1a8428587f90f32 0x2dc0cf83bd0c6e 0x97a11bc77d09da))) (q (q (w 0x70a099c0270266 0xa8c0a081b307ee 0xe5c137823d05aa 0x111c23f876706de) (w 0x14ec63a8bcf0a7e 0x217455481c395ce 0xb9c09987f90f32 0x2dc0cf8691046e)) (q (w 0x13b403e877d077a 0x210c0cb863702d2 0x10646ad87dc80fb 0x8541ca836d028e) (w 0x212205bcc570662 0x434471407d80fa 0xdac2318157072a 0x2be448e84b904f6)))) (q (q (q (w 0x1a8429486f5171a 0x2d4443413389c2 0x118c08686b282d3 0x247409982b90c66) (w 0x1bd435a8b8d15f2 0x4ce29484e102d2 0x1bd425c89b70fd9 0x4cc42341978d6a)) (q (w 0x20e2099c07d013e 0x65c13d836b01ee 0x1a8437a8b8d15f2 0x3de075885109c2) (w 0x247415c86330d65 0x1bd435a8b8d15f2 0x3dc42884e10a52 0x2ec442840f78592))) (q (q (w 0x1f409980f7042b 0x31940758cb481ef 0x1a8427086f50572 0x3dc0da88950a52) (w 0x220207bc07d0a66 0xab2099c8851282 0x213c0c989cb0d56 0x3c45ea836d0fba)) (q (w 0x1a8405b81570252 0x18c442680dd054a 0x14a41b184e100e6 0x3dc03e862301da) (w 0x2f541218870846f 0x255409480f105b6 0xa9403984e101da 0x1cc270812884df))))) (q (q (q (q (w 0x2ffc3b0429b86c6 0x2f5412181bf0697 0xa6c0dfc0f105b6 0xcac13783390652) (w 0xd8c05a887901d6 0x8dc0da88911126 0x153a07bc07d01ee 0x2e3448e851108b2)) (q (w 0x208a11bc5290dea 0x3dc0f040df81be 0xa6e557837081ef 0x23bc05880eb1bed) (w 0x2e3448e845f0a66 0x2c604f88971142 0x20bc3ff817d046d 0x2c440b8a411b2a))) (q (q (w 0x2be41b5889f1112 0x2c604f88971142 0x5e405a826f10f5 0x27c44b889f06c6) (w 0x9be19880eb105e 0x101a1b8c3cb0b15 0x3dc44480b104de 0x117c17640b180fa)) (q (w 0x1bd45c6891d04f6 0x3de29484e110a2 0x1fc41bb8c5f0da9 0x1d3434d815704ce) (w 0x11641ca83930d62 0xdac30a8c6f04c2 0x2e3457c891d0d1e 0x208c56586f50d6a)))) (q (q (q (w 0x282137c5290a66 0x99c36a80c1003a 0xe4c3a6815703fa 0x31bc1308459072a) (w 0x247434788f506d6 0x1bd435a8b8d15f2 0x7741378851003b 0x22fc00e88208143)) (q (w 0x1a6c253401d8142 0x247434782610daa 0x2b2c37a86b515f2 0x28629485331046) (w 0x3846f2819f0cf5 0x240436a85e70b56 0x14cc37a86b50d1e 0xc8405088510a52))) (q (q (w 0x85442680f7003a 0x139200ec0b100fa 0x29c21240a18162 0x33e401c80c30132) (w 0x25c0528210814f 0x102c2a380390186 0x1bc053842304b6 0x1c7c60840398d42)) (q (w 0x108435d84b507ce 0x153a037c6a10846 0x3406780d309b2 0xf9c5f28c4b0932) (w 0x1dbc4dc4097884a 0x3a433286611706 0x29e3cc8840814b 0x1cf420083a70009)))))) (q (q (q (q (q (w 0x18f416b812d023a 0x1abc61282a9061e 0x162002ca811542 0x1665418761077e) (w 0xa4c060c2890421 0x67c34884850072 0x1fd201cc84b0fea 0x11b432240cf82fa)) (q (w 0x302455089eb12e6 0x19042c482d881a7 0x260c2f8866507fe 0xdb41b5869701a6) (w 0x11b402c40d386de 0x3de3ea87f480b3 0x4761cc811901a5 0x110c6e3806f012d))) (q (q (w 0x14a4426811d0e7e 0x30241648aa10d42 0x1f5406780f706da 0x33c3bb803903ba) (w 0xe640680a70faa 0x309400286391805 0x1402c8972800b 0xe546ba8c0901c2)) (q (w 0xe4c13886971502 0x20340538039109a 0x384412884f03ba 0xfbc25f4005901a) (w 0x360c2c186450cce 0xe2c1c48a650c32 0xe63498327066a 0x26fc02ccc33028d)))) (q (q (q (w 0x26fc228406f8716 0x6f416940978122 0xc9c03780970232 0x3de053884d066a) (w 0x26fc1cb8a8308a1 0x1407b884e823b 0x2c403e80a1101a 0x210c03e8623003a)) (q (w 0x16241ff4005908a 0x28605a81e0803b 0x2144058c34d18c9 0x14a437c84e10572) (w 0x120c37440f78d42 0x208c4058a090e3a 0x28407580e501ee 0x1a8403e80050df2))) (q (q (w 0x332436c40f7842a 0x4b637c8cc10c0a 0x109410883191271 0x33040a6812d0c52) (w 0x36da096caf9123a 0x13841ad805f0382 0x21420a6c5290df2 0x15620dec321025a)) (q (w 0x1403e882b029a 0x77607b80eb0d82 0x1be427087410e1d 0x7f634b8529013e) (w 0x55c67587410c19 0x7f440f880b016e 0x77434b80e501ba 0x1437c80ed0142))))) (q (q (q (q (w 0x3ac03e8529013e 0x1f404f884701ee 0x221c54f846081ef 0x23c442841dd8d42) (w 0x3304664831483fb 0x1f442886f908c2 0x1392137c0f7000a 0x27411c429381ee)) (q (w 0x66c35d84250c0e 0x1be44b28a2d0dd6 0xe1204ec6a10a52 0x1b9c6098629063a) (w 0x14a437c84b50a12 0x122c61842398d42 0x12340cf8431084a 0xd6404e42b98df2))) (q (q (w 0xbb607b80a685af 0xc3e30986270ca9 0x1092149c2931019 0x33ac25182b9061e) (w 0xe4c0ab814904ce 0x28b41b58239072a 0xc3e35085290df2 0xc3c14a890305ad)) (q (w 0x3dc00280e1104a 0xbb416486c100fa 0x115216bc29304de 0xa7c187c4250c4e) (w 0x55c0a48ceb0946 0x47442643158df2 0x14a41b58239062a 0x27208ec2c90d42)))) (q (q (q (w 0x1be408e8a2d052a 0xc9c41286a10a52 0xb5c1908335066e 0x3dc03e80050526) (w 0x7dc422826f05da 0x2c2002c07d0c46 0x1f635085290df2 0xbe4002c0051085)) (q (w 0x21442f2884a813b 0x114c04e81e08163 0x2be44284005800a 0x1b241bd8ca6813b) (w 0x4b207bc321069e 0x185455f411d8bb6 0x640088a5283ef 0xa4e34084d284df))) (q (q (w 0xb5e39783d71101 0x1bcc66084830925 0x10f460a42ed8d6a 0xc7647c87f4862b) (w 0x11a430a87b900f1 0xf542688255157e 0x12240ff8d4480f3 0x1e45c88425154a)) (q (w 0x138c043809302ba 0xc7408480750d6a 0x3c449f8bd506d6 0x13043af88511276) (w 0x1431882c9022e 0x213a03cc843109e 0x57c03c8175063a 0x42635082ec80f3))))))) (q (q (q (q (q (q (w 0x1f74078824d0b21 0x31c419480dd01da 0x1dcc44a88910fae 0xb2427183ed0212) (w 0x140af8637054a 0x1f9203cc0790c62 0x132c6388329037e 0x2a5c44a83130fae)) (q (w 0x21c1f687731122 0x18dc2d282a509c6 0x6fc084815e837f 0x18c403c81730592) (w 0xa143f04079800a 0x1e603c81e0837f 0x1b6429686050619 0x1bcc6608d0b084a))) (q (q (w 0x12a0ffc5b10e76 0x1654006404b8dea 0x23f4186c4ad05db 0xcc405a80870266) (w 0x4ce1b1804b02d2 0x3ac5a7865d1055 0x10dc0bc83dd07aa 0x30e45eb85510b36)) (q (w 0x4cc24e81cd0df2 0x4ce04384df0a52 0x9f20b4c04b10a1 0x1f7442789cb003a) (w 0x2f5416d836b06da 0x2dc0ab893b01e2 0x7615282c90d42 0x5e445a80750619)))) (q (q (q (w 0x7445d83470dae 0x12c06e80ed02d2 0x4cc1b180870a52 0x1be41438550803b) (w 0x14cc075801d093a 0xbb200ec4df0a52 0x21c025828f11fa 0x145a05bc5a506c6)) (q (w 0x2f5c2a8859b0a0e 0x7405b849d0df2 0x1403c84df0a52 0x1e66608cc8803b) (w 0x2f5c03c85e101bd 0x78205bc5290df2 0x154200ec843003a 0x1e426f849d0a2e))) (q (q (w 0x4ce29486f917ae 0x5a645483d709d1 0x16bc12f83d71179 0x4dc2d2828f02d2) (w 0x9f63f1861c82d3 0x255a147c54109d1 0x1f1c39088c1085a 0x211c27484ab02de)) (q (w 0x2292176c0ed0c6e 0xcc4274885117ea 0xfb4176430d8642 0xf5c45a42ed8b52) (w 0xbb412f88bd0e5e 0x5a40e681371092 0x74311801d000a 0x182c27e401d9086))))) (q (q (q (q (w 0x9745e28abe82d3 0x11040b4821104b2 0x1ad4256819f0402 0x7405341cd810a) (w 0xbb623e84ba814f 0x17742ae84250a5a 0x1a3c66086f30e62 0x7427243138d42)) (q (w 0x26cc5f18764863b 0xeac2f68a511866 0x2442ab81fb1952 0x7320fdc697005e) (w 0x12141ae81690182 0x1a3c3fa884b033e 0x3502060c6431906 0x30cc3a789b31a86))) (q (q (w 0x2954575802f03f6 0x155c34b8041101a 0x7418e80050182 0x21344248851014e) (w 0x3065738648805f 0x5a627283ed0082 0x18ec00d876b19a5 0x24457a41cd8aae)) (q (w 0x207c0ca81670e96 0x7345a6801b066a 0x5a455685e90d9a 0xbc4248ae709ca) (w 0xbe053801d000a 0x5a64288313109d 0x42a0fdc4e51019 0x111c4728b370032)))) (q (q (q (w 0x234c29d8c75179e 0x1a41f681fb02ce 0x1d9c3cd827c8217 0x207c2ab8b7515ea) (w 0x14fc5e7844709ca 0x2b9c03483ed0a76 0x1394020427d8d2e 0x213213ec10b04fa)) (q (w 0x59c07180d70a6a 0x1a5c0b4810b04fa 0x74002802f1092 0xbe09b8843014e) (w 0x14025879906c1 0x104c2848698814f 0x127c0428ae302fa 0x29443b410b89be))) (q (q (w 0x5a600e81fa814b 0x2d443b688530c8d 0x15dc34382c683f7 0x18640fd427d8d22) (w 0xa1413e85e70c82 0x1fec1908335064e 0x18dc3cc810b10d6 0x220c113819f095a)) (q (w 0x214408b85290f32 0x162c01b858c868f 0x3094366833513d6 0x1a4c5bf855716a2) (w 0x18dc441888112ea 0xde42883470f32 0xc9c0fd85e704f9 0x1f5414281710642)))))) (q (q (q (q (q (w 0x42c0a480910fea 0x384412819f095a 0x5264a0884a8217 0x212c2f481cd1951) (w 0x42c0a48327109a 0x14a40b4803710a2 0xbc31b80a7000a 0x203201bc843003a)) (q (w 0x29e002884f0266 0x29c42787591589 0xbe0178005006e 0x4da01bc78b0d99) (w 0x29e315802f805e 0x42e017831d1511 0x52640980410385 0x16a40cf86910f32))) (q (q (w 0x206c40f87530d26 0x2144053802f09ca 0x74002810b0626 0x2122085c01d1192) (w 0x1a5c0cf86910386 0x5a608b804110b2 0x111c472816d0a55 0x17e40b3853b11a6)) (q (w 0x21040b4855f16fe 0xc4c3cc84c110a2 0x7401780a702e6 0x29e421810b000a) (w 0x28b41598719058d 0x67c34881ad0f46 0x14a437c849d0d42 0x5cc099879910b2)))) (q (q (q (w 0x1401785a5003a 0x1cdc45340a7814e 0xbc4454410b915e 0x1394544810b0b5e) (w 0x19e2099c7991186 0x4ca0b4c9a7073e 0x4ce053802f003a 0x23fc0b6c5a91149)) (q (w 0x206a0b8c02704be 0x67c34884e50292 0x53a0a4c6370abe 0x5ce0b787c70032) (w 0x33ec0b9816d114d 0x111c21441ad8bf2 0x234c255816f0a76 0x73643f887d02ce))) (q (q (w 0xde213ec1670385 0x5bc1e683c90596 0x9f44518d6f0192 0x1a440a481cd0216) (w 0xfb40d6855f033e 0x1e6409d863705ce 0x74002817110a2 0x32609980a7005e)) (q (w 0x9c12f873102d9 0x206c0e188128217 0x73413e84f28293 0x1a4427280a90292) (w 0xb9c1f6855f033e 0x1502054c8510c6e 0x17e40d6833702c2 0x214431b83ed0152))))) (q (q (q (q (w 0x4cc064810b0f32 0x29c017801d000a 0x1605386231086 0x26dc212401d85f2) (w 0x1bdc35a8cab04b6 0x7600e81e0805f 0x1a3412d81590849 0xdc2053c6f71956)) (q (w 0x28bc3308bbb0c2e 0x2a8436686c90bde 0xd4c05340a9934e 0x1a4c34b8882814f) (w 0x1400e84528193 0x7617c880c800b 0xe9420085b901a1 0x212c068c0ed08ea))) (q (q (w 0x42e4278843108a 0xc406e88d71321 0x9bc1d289a914a6 0x4ce0c986970982) (w 0x21242d284a90215 0x6244ea82008293 0x31644aa8081094a 0x11d468589770ada)) (q (w 0x211441286b50d1a 0x20607583d710a2 0x16742cf83e304c5 0x204421416d93aa) (w 0x179c1448b388103 0x342c4bb864718b2 0x2094346819d08ea 0x3ac1eb8851108a)))) (q (q (q (w 0x2a4c040884304ce 0x140a488410ab6 0x206055884f101a 0x2ae23a82a50265) (w 0x21240408a3f0215 0x217c392408181ca 0x4ce1eb82148217 0x52604080050952)) (q (w 0x225c45480d11149 0x21240a48a3f00d2 0x170c5db40d18102 0x3440a4c8891126) (w 0x2d440640818102 0x206072808101a3 0x1f9433a842b0af5 0x1e942bc417191b2))) (q (q (w 0x19043fd84690bce 0x48c13386b10c8a 0x156c2ce82010c2a 0x10d20d6c1a10952) (w 0x9405d41c38dea 0x13c421284dd03ea 0x5e46e38cdf0a96 0x1cc0d680eb1056)) (q (w 0x6840b8816d06c6 0x2a4c27085290836 0x70c34f84a90ab6 0x1b7c1564073800a) (w 0xdac2ce86dd10a2 0x1cc16d8bd5035e 0x6840b880f10386 0x14a434f84e10836)))))))) (q (q (q (q (q (q (w 0x156c2548a930abe 0x2040f08845000a 0x1cc2e1884480e7 0x1b5c4284073909e) (w 0x20340e1884b0177 0x22fc19889a682e3 0x208445b81c3074a 0x140398171113e)) (q (w 0x1ce42180e50102 0x315c198818902d1 0x1a7c254819710a2 0x6d407582cf000a) (w 0x42e03980810216 0x42c4528bb10175 0x27c03981b51152 0x7ca039c0a10102))) (q (q (w 0x12d44ae800d0342 0x1a340ce84250422 0x72c2ad84db07e6 0xd5a040c1f9038e) (w 0xf6c26d808709c6 0x1cc072880d010f 0x136c09940a1800a 0x2ee0508073000a)) (q (w 0x3d406e80ed0229 0x13a425587c70e42 0x201c454410b914a 0x28ec08585b70e5e) (w 0x1cc1f680bb026e 0x2ec495410b8142 0x2d4050881900d2 0x2ca05dc0e50216)))) (q (q (q (w 0x1ac122816b04e6 0x1d9452a8473085e 0x2eec3a1871b0652 0x2ffc3848abb0e2a) (w 0x12fc638801901ba 0x21e415280d901ea 0x1a541f68815016a 0x16dc44a80e50956)) (q (w 0x22345db88551116 0x1cc05080bb1126 0x12dc208800c80d7 0xf6c4938a0b05ee) (w 0x211c050c4df12ce 0x27c002807309b6 0xc245ec406b80d6 0x13341eb885080e7))) (q (q (w 0x2ce002806b00e6 0x10944e985d108b5 0x1ad466086f30dce 0x1334310869f10a2) (w 0x269a06cc0050177 0x1d7c068810b9326 0x1ac05980d90662 0x8ac47d40b38982)) (q (w 0x188434f86f31232 0x2ce07280b281a3 0x2c1c66085e30be5 0x3663108637112a) (w 0x1aa059c0b31085 0x121a05dc0050176 0x138c08acb431722 0xf6c3108251099a))))) (q (q (q (q (w 0x1562099cb0d0d0a 0x18dc05d83310fae 0x188412881c907da 0x1403580b30266) (w 0x1ac05981330e0a 0x13e457640b3800a 0x195c328848f1212 0x15d423b8801053e)) (q (w 0x146445283a50b7a 0x1bcc640894900e6 0x13a442888a3112e 0x1426686210d3e) (w 0x5a626683d68177 0x206440b8a950789 0x3940b4810b016a 0x42e05d8331000a))) (q (q (w 0x16f43658c710831 0x3b403484ab18e6 0xa9462b87d701ba 0xcc4072810b0ebe) (w 0x2cc03586370176 0x72421d80d08177 0x3ec263410b899a 0x42c671887d17aa)) (q (w 0x13a44288c8106d6 0x1cbc1e240fb800a 0x13340b482d7016a 0xfb407d83310fae) (w 0x1ac31b80050176 0x1c5c23f40bb8166 0xe9c1d080fd18e2 0xa9407a84bf189e)))) (q (q (q (w 0x324c1dd89c50886 0x16f44478de90682 0x222c25586371112 0x21e405a870481f7) (w 0xea439440b58176 0x2ffc3d087d10b96 0x2d407a84bf027e 0x225425580fb07da)) (q (w 0x22345db88551116 0x142c080b30176 0x23a2059c06b0c6e 0x2f8433f866f1526) (w 0x2d618186f90a52 0x1ac26680b30c46 0x19dc40e406b800a 0x2ee40b88210167))) (q (q (w 0x5642968d0b0a29 0x237c346833b038a 0x7207ac6f70ad6 0x212a00ec06b01ca) (w 0xa5c212406b8b6e 0x3ee31086fb0dce 0x202050c4db0141 0x136c34f855b17be)) (q (w 0x5b423480be8103 0x179c647863f0c82 0x2f7c30a8d0b182a 0x1a3c26d869f17ce) (w 0x2fe040808506ba 0x15ec2f3839f118d 0x156c0cf86910aee 0x1bcc2ee85f281fb)))))) (q (q (q (q (q (w 0x1d24032410b9982 0x11342f68cdd032a 0x4c4d48ddf0782 0x1961d283d308da) (w 0x1944c283a30001 0x7427240658966 0x22dc525881c827f 0x292c03241599136)) (q (w 0x16044228065874a 0x12a40ac81698982 0x11c420e41718b4a 0x59c59b8b6d00a6) (w 0x14e44f8821074a 0x12a42d2815902e2 0x44a0b8c8491086 0x14b460d8c370012))) (q (q (w 0x2a4c4ad8425076e 0x1a7c2ad819f0af6 0x5a402941978d1e 0x21244218a3f02b2) (w 0x13b40b882c9032e 0x1400e86a3027e 0x72c100405390a2 0x183c11681130336)) (q (w 0x305429684050262 0x122424a8d0b084a 0xd7434786b509b6 0x140c2b74131810a) (w 0x1554098840f073e 0xb2404280bf0d0e 0xf6c26d813f0d46 0x1402980810d1e)))) (q (q (q (w 0x1fd405fc01d06ba 0x140408c831096 0x2145e3413180a6 0x1fca0acc7f1010b) (w 0xe7c0ac80e1010a 0x2e7c3f48332810b 0x21459b882514aa 0xf6c26d81311236)) (q (w 0x4fc02980051906 0x14c040806b0d46 0x1ff2035c84f000a 0x38441680bf0f86) (w 0x224c406888f159e 0x14c040813f00d6 0x14e4288849000a 0x14aa035c4a901f9))) (q (q (w 0x14ec63a846f131e 0x2ec0b388d31496 0x2040c4c109ca 0xfac4c283a5025e) (w 0x28fc040889f116e 0x9c43b640818982 0x6543a387710e26 0x6c5a886cd1a86)) (q (w 0x2ab45a685e90aca 0x2b9c40e892b15ca 0x1e4421f857c8037 0x11bc57a87671222) (w 0x234c0488c75179e 0x6e573801b02ce 0x2041f68087109e 0x74002858100d6))))) (q (q (q (q (w 0x19dc035888e8103 0xcfc3a58778810b 0x1b343578d431a82 0x2d342f489c90aca) (w 0x1ac4478acf155a 0x2224043881501c2 0x140408893010a 0x212402986a3003a)) (q (w 0x206085885080a7 0x21e34f80858c42 0x419b846b07f5 0xfac4c289a7095e) (w 0x205c40e85bd074a 0x352c4bf85868003 0x194c13382950516 0x111c4728b510bce))) (q (q (w 0x14ec63a84690a32 0x1334310816711a6 0x160427280008177 0x2032000c06b0982) (w 0x130405d80010266 0x21c34f86210216 0x14029801d1086 0x14e10a80019092)) (q (w 0x22a444b80651149 0x5240358a3f00d2 0x28ec39240658b02 0x12c40a7408780d6) (w 0xcdc14740bf99ca 0x22a407ec17302c2 0x4bc272801a825f 0x2b3a00dc3ed00d6)))) (q (q (q (w 0x21c00d8bb700d6 0x1402980650f32 0x6e4248001003a 0xfdc1f8861b0a7d) (w 0x159c073406580d2 0x2674032889b017e 0x19634b80690f8e 0x19405d89211031)) (q (w 0x211a032c06b0d82 0x1a8c03283ed01fa 0x6c31b8001003a 0x21244218053000a) (w 0x402000c01d08a6 0x14a434f86f50d1e 0x7400088510037 0x14f42224053800a))) (q (w 0x12d41008923070a 0x82c106822d0d76 0x18441db80210856 0x15dc2bd8a930872) (w 0x22c254819f0d22 0x6c05085290ab6 0x196002801d0002 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1835048),(2,1884200),(5,100609676443681),(10,468412297619251205),(13,1139537714418999348),(14,434216),(17,66498963705999737574629509),(18,13423386765),(19,2072663),(23,76473413563734498691522717),(27,7896071240446439686230),(28,2535581006341208966993587477127222),(30,123154966519841),(31,47153752326257964072050721),(32,123155503390753),(33,8265109719557211693089),(35,9076694405056833142919),(36,132506655170695),(37,9335133488917090214041),(41,14429421608),(43,8412152194057900466201),(44,2398360486598288809990),(47,72846267147486191037251737),(50,8855468597905637949480),(51,653661659850430338636724617220),(52,852055),(54,7969700589106730516625),(55,22065294568456880000434201),(57,1139543212379906248),(58,968384431541919879),(60,1139543211977187543),(62,1139544862318403799),(64,9076883582631608811572),(66,9076883578783318114356),(68,85768417058849),(69,127008962437172),(70,495452590638030889),(71,508963388110790697),(72,508942495712141344),(75,279796514173041877709792477209),(78,123709488087164),(79,1843287),(80,1040455223410761768),(81,1013416031312281672),(82,37783101295548810526122013),(83,76473413563734498691522612),(84,20771581038278426161517612311626530820),(85,4360997870669785626263334492233781),(86,633897844186700768679728521369),(88,9445818451455309021248),(89,8412399913481976487960),(90,1085495069049102551),(91,72846082634999008079085621),(92,33853944789815585354924076),(94,824226905892225049),(96,309519165665534885491512893472),(98,9445840978256116301996),(100,15436529783),(101,2535558722513586104508782158880792),(102,686641071869880262852758731574195205567320583862489497604),(103,123705863938064),(104,9335151512112833814711),(105,22473063226839630182085694929294266269421290258454),(106,68725785714714),(108,72846304054482387015270464),(111,1134992878205894709),(121,2089231806845254059076751081005060),(122,9335092958720071229633),(123,77380329253325765113520180),(124,3689691127350883926025),(125,8892375605649576919233),(127,391843407506776071),(129,688330328327469298499432153106),(131,1080969473349263401),(132,76473450389653256993685661),(133,9335160519312491077684),(135,139103321694260),(136,4990029900503500637996551035306116),(138,40047699464042225935916238563135774873),(142,1139543211977138369),(147,9076798001593970114713),(150,1139543211977138364),(154,75566719199019677915766967),(155,1753192),(156,9335137987017347358772),(158,9003096605238333579460),(160,8389492787),(163,1819489987813892140),(166,623994626066979141990409805977),(169,69521425950597087592112275),(174,9334975827192111579276),(175,1278005),(177,633901169101698146527235145905),(182,74357498236005668642996367),(183,61578758774856),(192,5192893615155299776852430391975977),(201,454899300049502253),(207,125905154768936),(209,1130498624762978356),(210,125905692565556),(211,4888630234908134201198367970033705),(212,125905155432500),(213,10847144912193109417993),(217,9002812838872275779636),(218,123709420994624),(222,1085491219683835965),(223,4169459613798484156433),(224,633901471333094497890808225945),(226,1139544861647274177),(233,819750800901324841),(234,1035923583015108649),(235,35667148849124362691092516),(236,105565330513961),(238,596755108945871358279897497652),(240,1245237),(250,11879637032),(251,1126021967063269487),(252,1040457422434017446),(253,309519165960714308170534993964),(254,1085489568268910644),(255,1139543211305787549),(256,8560081975006121230376),(259,77379443278135985015545897),(260,3837138962656239214599),(263,596759038729724023150615117876),(266,1753212),(267,594271672232197614029959929894),(268,4612217502561206722598),(269,1013428127551463577),(271,309519165997400627436425879556),(273,619037122958247132054658932777),(275,100066028355638),(276,292768063391244305),(279,69823436044569110451110041),(280,77380587615855578330021940),(281,126454307422310),(283,76473413563732299667996829),(284,596755109093548899163058913437),(293,4169324478868675223593),(294,88521223381056),(295,123705863938112),(296,8892402627247341117606),(297,68010047315145517354385542),(298,62871743399174749788635270),(299,633901773749084380332930867263),(306,4353900032386247680047),(311,508963939007668229),(315,468400752277250055),(317,9445746394417134690464),(323,88520954478620),(326,106115355779217),(328,4990069519421014563541014614835351),(329,9261373532570816012486),(333,2361467000100808409132),(334,9445746397715736666272),(336,1040450275608486089),(343,12282388532),(344,12550823988),(346,16846012620),(348,72846230253996941488062504),(349,9335151509363247972380),(351,4295409716),(354,508942496181952557),(355,1098981675118133300),(358,7969898751338826875026),(360,20605305822063862181305002000046735396),(361,34088551759894),(365,30240126844950),(366,1153045214095024288),(367,1013428127417245849),(368,463909248217456662),(369,69822218027972258880102425),(370,8187994189),(371,15436791927),(372,106106496385048),(373,12282175540),(374,42540427923887283947870913058519384116),(377,4564091872093495685051750840246422),(378,8523395679382079217814),(381,36876111719873469288611909),(382,100065759109161),(383,105565331324969),(385,132506655138011),(386,35187996393496),(387,158475367860924585164148883460),(389,139101979811892),(390,8892294468828205129781),(391,5192905997880128003674963183009917),(394,5132053810961933878425690301759624),(395,604184865318429934631098302600),(397,8449626711987856973876),(399,328789163828887559),(405,1013398437112578076),(416,132506655170726),(417,76473450213997476484194449),(418,9335151492318671143069),(420,1085491219684319404),(421,261237918532993030),(424,106115556941876),(426,1139543211641413805),(428,103915459944500),(430,139100905775156),(431,8523364150336397279385),(433,123709487784083),(434,73752924114242076028510225),(435,69823399047449237495742504),(436,77380144799411771899355281),(441,174826644299830),(445,12953575596),(448,3837386676579804168214),(449,77380292395884008712102088),(456,77380144848955216427032752),(461,9445746393866439237767),(471,454892702644117542),(474,77380144799411770893017245),(476,69521536631060430337876121),(481,5131981978096757094546767362908193),(489,454906997973221384),(491,1044961016020475957),(492,20771479603946580021890959803962196009),(495,8892344075504718160017),(498,8892375604550803234868),(500,3763523143490420809734),(505,9335097462319832735945),(510,328801260268757017),(513,138554371768461),(514,986406529921523862),(522,161083352621065),(525,8523395679932774555780),(526,224306412503116),(527,123160135065756),(542,8744729581171271843976),(544,9335083938325132976273),(546,619039843300095640392799936662),(551,809648452620248495200854704166),(553,12952436776),(554,633899657944423622741664858237),(555,7933005261542140330129),(557,5192915902912300627595436560490528),(563,609133602643964089856338354214),(575,123315045791168742289932332),(576,139102583488540),(584,68010047270111171421732997),(596,128108608659496),(601,57181383237668),(606,463926292526833705),(609,360328107062009881),(614,132506789404712),(615,8523409190181364228249),(618,999917878962077846),(626,10268082216),(627,77380329253288373396168737),(628,1015895),(629,1085494519158808759),(634,8523364151435908800665),(635,468429891483115561),(637,121508518387858),(639,1080992018976014377),(640,1080992019110232105),(641,1098981675117215781),(642,15905824819),(646,860287595594170409),(653,35665599322618872151064580),(655,138548935098421),(657,19608222563471558847637949383503446020),(658,563007134804549685),(659,126458938441830),(661,4612172459419718238284),(664,130857119236286),(668,72544330867511510353576126),(673,348489191548199489154535333897286492471469),(676,72846230253995293899169938),(678,5192853998655858959553049280380956),(681,77380550627777544346738844),(693,1153060608331669711),(696,132503634845736),(697,55530236583977),(703,4353900032386247565359),(711,1751935993403334700),(713,8117414155484079988869),(715,77380329338911752434843838),(716,77380107892408975294390422),(720,4611960768244784373799),(723,4612194981816908029993),(726,463926289976598566),(733,554003234286264358),(736,67707778903695069574340641),(739,4169459609948582707241),(746,122105861505443157737021478),(747,309504657116664303963546468356),(748,72846230249426263531135015),(750,9445872511701120294964),(751,9445872508950596263988),(754,9445872508951536001088),(757,468429891147636781),(765,37480722248663321169739820),(766,76473450344616702910054428),(772,1026877343580725289),(783,4095636594410358423596),(785,1843414),(786,1013415480079679513),(797,563012082607079492),(801,1278104),(805,72846562326921515114274992),(806,117659958771766),(813,5608247083309310836769),(815,1139543211641372724),(823,77380513806356338425209040),(830,3837386676580274069545),(837,633897844149807280532712071321),(839,16980549684),(840,16443547700),(846,15089860038491833032708),(850,85772107948056),(851,139104396026081),(852,9335137986467725099094),(859,9076829470707073490961),(860,1139544862318452929),(863,17281444722056220637806851161548013572),(871,1318507669546836966703999601491972),(872,6383294111765681545268),(873,35667370430758767011749929),(883,140753462059223),(886,140753462083774),(887,68723503702052),(895,77380034118947329306837142),(896,103915527053364),(897,5192853996536622753972904786321449),(898,105563317338165),(900,213856219611140),(901,77380144857950869467300013),(902,216055242866692),(903,77379738957528052537032894),(904,68726255222829),(905,213858904293420),(906,222652312633348),(911,75566055071188231870718099),(912,68726725025845),(913,1085494519158644788),(914,117659958837302),(918,3252501),(919,68726255263797),(921,3350805),(924,3350807),(930,3318049),(933,3252517),(934,139100905914420),(936,3350821),(938,1085494519158989007),(939,3285287),(940,1085491219684466845),(942,216057927548972),(944,217707194990636),(946,222105241501740),(947,224854020571180),(948,8523260553794293334068),(949,4169432591651031146543),(952,213861052039244),(954,9335137987017480871968),(955,563012082606874684),(957,855784546461073558),(959,3187007),(964,72846488364282292471103628),(967,3219781),(969,3318085),(971,563003284097769504),(972,12281348136),(974,3285319),(979,72846562322402519974977681),(980,633901773675225362940823044252),(981,4058752127205888040982),(982,1044962114592628775),(983,8389271629),(985,3318097),(987,8389009453),(989,288265014861987879),(990,33853944789819433645621292),(991,3318111),(992,3837377668281373466665),(994,454896551404675113),(995,712772),(996,33853944789817235360546820),(997,33853944663714794848952324),(998,125357748199465),(999,72846230253995843654844549),(1003,4612190461172098981941),(1005,83818490218491243023856135620567292389526567418904580),(1010,120411020517526),(1013,101554381038103767474765840),(1015,4612194980715517452305),(1031,12953509940),(1043,1135037413527888044),(1044,1026874047126118425),(1055,40878588655868438485289975538365308936),(1067,5192853998655822066064901861277724),(1069,1085494518890438832),(1072,2515310963140226607498010661535772),(1073,309520677302267114360011931652),(1074,25087350827038277195972612),(1075,34156176262740237086933000),(1076,77379554490089513793355921),(1078,67294276837966923028887300281303449604),(1079,4353895502397200211990),(1081,4169428067157797052452),(1082,1085491219952541841),(1122,3837359656632179826705),(1123,8389492804),(1127,140753462083795),(1133,1130533264211607716),(1134,1139544861244244125),(1135,139103724642493),(1138,427891448395448396),(1139,33853944789827131569438764),(1141,9003096601389707141321),(1142,64986477977637079157751860),(1144,1139543211775549492),(1145,139104395567156),(1147,633901773527669415401592455325),(1151,1139543212245098548),(1154,106113677860892),(1155,3172948079714691497988),(1160,3320765255823988736044),(1162,968384434159108228),(1163,76471273209926263048142876),(1166,139104194666711),(1171,1040455223410835657),(1172,9445872508949925167261),(1174,12819292332),(1175,8412399913481976782872),(1178,1139543212379529268),(1179,1153060607593250925),(1182,118207768879236),(1185,7933005263191407771793),(1188,1153060609338491102),(1189,900803498021822473),(1190,77380144857964063808282807),(1192,623995533130310267332200071364),(1193,9261364535817794076873),(1194,32989040255012),(1195,30226466255621554296102916),(1196,118478862856832460708495401),(1199,531458844581601318),(1200,12281348120),(1201,139100905914525),(1202,132506252337342),(1203,1040455223679312073),(1204,21762103707197362225094660),(1205,3837377660034230853670),(1206,4169419059958408093734),(1207,9003042535650968838196),(1208,1026930679088717888),(1210,8855464076159572877366),(1211,62128917127200),(1212,62128917299273),(1213,9445818464106941382829),(1214,1010196855121254346185310306348),(1215,16845750444),(1216,562985691106377760),(1218,6778667081),(1219,9335151509363181977757),(1220,9445602263832203878449),(1221,8302034750498168823961),(1222,16845873277),(1224,531472039190913077),(1226,68727664689229),(1227,436884902009765917),(1228,4169401049959085973511),(1229,4169401049959085973529),(1234,8389287996),(1235,8389165116),(1239,109961633005640),(1246,1613906),(1249,563005482785480745),(1251,8523364146484884848772),(1252,68727664943205),(1254,9297861653860683423776),(1255,216195324652355589),(1257,9445818464106941358256),(1259,4169292949822187552793),(1260,3837251556495415623705),(1261,1044962122512392367),(1262,4169432575156477370376),(1263,6912925737),(1264,8523409190731657134287),(1271,562979093835259945),(1272,77380144799408473029337248),(1277,126457259827241),(1279,1153058959735447742),(1280,120410953269398),(1282,1103503968993730758),(1283,1071983720276877513),(1284,1139545961830031567),(1285,1013428677844189334),(1286,9003074083390563582116),(1287,508966136420106257),(1288,131956697014313),(1290,1085491219684073617),(1292,1080943079768596521),(1294,56631627399206),(1295,1108018015457779889),(1297,73753182900152593737654468),(1298,47832447107091),(1299,4612194960923569856553),(1301,9297978754048064987190),(1302,9445840983753674440876),(1305,1787976884513071108),(1311,131956697792617),(1315,454896551270432809),(1318,7047444454062500708488),(1319,563009334029361188),(1320,373841655125557252),(1322,62128917159968),(1323,31131979875570177766735876),(1324,1013428127752855750),(1326,19345063877848428137775132),(1328,463926292258414633),(1329,3173083187703512612868),(1330,283758665985802284),(1331,37478951172067865758367772),(1333,257510570782376071020819980296),(1334,463901001410486280),(1335,508942496047636512),(1337,292758717542432797),(1338,37782916647936049514119196),(1339,4353710854812276629529),(1340,139103120662711),(1342,15301681193),(1343,463926291855745065),(1344,531458844581371923),(1345,468430989786751023),(1346,12953575478),(1352,105563585773593),(1356,463926290647785513),(1357,30226023524754383364472836),(1359,1139545961830064353),(1360,8389353532),(1365,138548935098393),(1369,288265014660677676),(1370,288265014862004268),(1371,8389099579),(1375,1126030763626258622),(1378,1277977),(1379,33852284393686771224117264),(1381,5608368697541545656344),(1384,1135039613288546406),(1385,1139543212849610967),(1386,6778740809),(1389,1139543211775811774),(1390,118209782145156),(1392,100066027552821),(1394,68726456885325),(1395,8389140539),(1401,1819489987478298665),(1404,139103322169534),(1410,1085495069048840375),(1411,141295566585920),(1412,1085494518689046718),(1413,8302003217603390611639),(1414,1085494518957662409),(1415,37782252628212986369548334),(1417,108312969494662),(1418,247720521641435143),(1419,57177356419077),(1420,76171551048213166906933438),(1421,60480052568102),(1424,8892199942722308931744),(1425,126459138875433),(1430,515045322516465967765447049350),(1431,8892371097102147199126),(1432,609134207365628272593222172822),(1435,745540),(1437,1085489570416959660),(1438,9445818460256838688944),(1439,1085494517548261569),(1440,999917878962077875),(1442,17531453724441157293981700),(1444,9076798001593969721415),(1447,981902929958609095),(1448,8389492827),(1449,563012080190726176),(1453,13429734148748914237484),(1455,7969916788280344584325),(1456,8191327264457543311495),(1458,9298244508218461790415),(1459,8117490733720645378193),(1471,8389435469),(1477,139103322169407),(1478,9335133491666540486862),(1480,120411020517574),(1482,609133601721721462314133585958),(1486,139102583701558),(1487,53332622712861),(1491,132506654875825),(1498,508960090515644448),(1501,30225949719762040749342724),(1503,122609976590540),(1506,14967038156),(1511,68723839180832),(1512,562985691710398512),(1514,34088551882774),(1515,77380144799411771899830473),(1516,139104396026076),(1520,1153058959735447774),(1530,139104396026044),(1532,68010268680581851062206621),(1535,26642653190),(1539,138554573168781),(1540,68727060668489),(1552,1040449724912705683),(1557,2597141),(1558,1049465172316979241),(1559,436884902144081949),(1561,27179294726),(1565,7584014377),(1571,68726725320777),(1576,70126220870269782511984775),(1577,68727060406301),(1578,4169450606598088564777),(1580,79171347292193),(1584,123709689569481),(1585,101553901355192311743774736),(1590,68723503636517),(1594,68725986926624),(1595,72846562344937562689806512),(1596,1013428126947401881),(1597,1085494519158989001),(1600,139104396042430),(1601,62128917061649),(1602,74357719556396108056346774),(1604,9003096602489420095684),(1608,1751935443647545390),(1611,1126032413497737409),(1612,114905475432480),(1613,436884902009765913),(1615,34088551882790),(1624,110511187443849),(1625,1139545961628704990),(1631,531458295094239270),(1632,139104395911375),(1634,1315106070263595045),(1647,1013422626637553797),(1648,14315123789751604518916),(1653,77380144799411770892746909),(1655,68727664549933),(1663,35667149065323534828773383),(1666,21761550277852453192908804),(1667,4169459613798484222000),(1669,139103053660317),(1674,999917878961954963),(1675,77380587593332633129058480),(1676,8191327264454791602311),(1679,1918587497651042828292),(1682,4612194982366663966756),(1687,463904850171043881),(1689,31434395815932269334568977),(1701,436884902143983641),(1704,12953264180),(1711,468429893160738821),(1715,508942496182009897),(1720,563012082741321801),(1722,563012080190865453),(1729,4353900032388126728239),(1730,35665710034617308832768041),(1737,508963938873499696),(1744,531472590289100822),(1745,14499388562457818710020),(1760,132506654851196),(1761,132506654310463),(1763,123709890871453),(1770,57177826205701),(1774,123705863905296),(1780,132506655170758),(1798,12952436760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1c20a83d30ee1 0x220200bc017032a 0x1e6443d8975188e 0x400e80650142) (w 0x1112032c053000a 0xb5416c836b01e2 0xa8c3418689035e 0xedc01082c70402)) (q (w 0x10e4308822d046a 0x67c34885770af6 0x1a5c002855b0952 0x19a453b80968043) (w 0x18ec19a832700de 0x2cc42583a50eee 0x5a035c84f0d2e 0x1ddc56a8d250bd6))) (q (q (w 0x223c4b888151812 0x28fc299806b06ce 0x28442284e50142 0x6c02980650042) (w 0x7400285290142 0x404f88470002 0x1be45048230802f 0xd040fa82b88043)) (q (w 0x54401b40538606 0x27c0da845b02ae 0x1be424b864f0bce 0x27fc20183190622) (w 0x19bc3278571104e 0x109424b89d312f6 0x84428805316ca 0x133418186f9016a)))) (q (q (q (w 0x1434f80170c42 0x742298001003a 0x160dd831e8003 0x11d4002808f0695) (w 0xb1442683230502 0x1ad4378836b1ace 0x5e14085c70c2a 0x11d400b85190a6d)) (q (w 0x212442788450d42 0x8c01440178002 0x4d41d8809b0642 0x245465883990a26) (w 0x135450c8b4f07aa 0x1ad400084571a2a 0xf408684e30fca 0x14ea00ec10d08ae))) (q (q (w 0x209400e85190b82 0x78400b80eb1082 0x5e01388471092 0x169c00ec3d71095) (w 0x3162010c84d10a2 0x20340ab80431286 0x214442080e50f2e 0x213c01085010047)) (q (w 0x229c6c18a648043 0xb9c2e28c3b144e 0x22ec4ef88a8806f 0x62c33086af006e) (w 0x214419886ef0d92 0x212400b80010042 0x17ec20b861e802f 0xe1c16481d88043))))) (q (q (q (q (w 0x266200bc001002e 0xbbc0f04037878e 0x5c42180439082 0x19600b884280a7) (w 0x3ac425802f1049 0x213401388471532 0xbe000805300ca 0x101450084090185)) (q (w 0x25e442240658fca 0xb040eb406b8a32 0x21444f78b95156a 0x1a84152869700d6) (w 0x1714697836b0372 0x1a041dd822280df 0x21e35084d709aa 0x14dc23d89430fe9))) (q (q (w 0x3ac48280870a32 0x21bc078806f09c6 0x210c0f086970b8a 0x14c000802f002e) (w 0x9bc483406f909a 0x1a5c2e2886f006e 0xd41328ab4806f 0xdc07689070152)) (q (w 0xa944f785a71876 0x37434b886f1a5e 0x214445380e50b8a 0x461d805300de) (w 0x2124427802f002e 0x237463c8ae0802f 0x12c1c1826108be 0x1bd46598b8d15f2)))) (q (q (q (w 0x214427085290d42 0x9740ea402f802e 0xd602386f10ef6 0xd4421836b144d) (w 0x262c08686810d12 0x14a4350884118f2 0xbe000802f002e 0xbc10d86fd0d15)) (q (w 0x782017c1e1002e 0x21bc078808709c2 0x1a4c00b8529005e 0x21a017c0010b6a) (w 0xbc427403581e2 0x188c00b402f909a 0x9ec5c64017805e 0x91c30f402f8dea))) (q (q (w 0xde2e38d9303d6 0x14e430a85c71091 0x11e1408d6706d6 0x11d429b82c1006d) (w 0xa042e280170b02 0x2124191832d0002 0x210453c8017008e 0x29e442188450002)) (q (w 0x210408682f51082 0x258c49b4037802e 0x185431786e10c82 0x14e15b815c8097) (w 0x73c4b1817516cd 0xdac04c80530ef6 0x29bc6b3815718b2 0x55c5b38c5880a7)))))) (q (q (q (q (q (w 0x21240758825176a 0x19d4658831480df 0xf6c2718c2109ea 0x14c190806f108a) (w 0x212407588251a16 0x21040868001002e 0x14bc29684250a32 0xbbc4214037806e)) (q (w 0x2144420803700a7 0x1c1c1b58598806f 0x14c3608387144e 0x8c0354053821a) (w 0x952011c6c11092 0x138c041822f03a2 0x20b444487fd0132 0x11a423d815705de))) (q (q (w 0x25e4bc85370a76 0x8c04b82ef1119 0x1464297852d084a 0x210401b80eb00a6) (w 0x3152011c001002e 0xcb4191824b0042 0x2ac02384750b8e 0xe1c01180170b02)) (q (w 0x211400085c50502 0x1fd2010c01705ea 0x6fc68589630b26 0x14e430a862d0c5e) (w 0x24f45ea882506d6 0xe1c00b802101e2 0x42e2802301d6 0x139a010c84910a2)))) (q (q (q (w 0x1b0451389810e0e 0xe1c00b869f0042 0x17ea010c0010502 0x291c161836d0316) (w 0x92c62a83211ace 0x109c152847500de 0x37436740378b8a 0x1f14076896d0326)) (q (w 0x281c4224047854a 0x212c685804b006e 0xa0400b8851104a 0x14bc212851901d6) (w 0x42e280470a5a 0xeb44d340379092 0x3b40a386bf0f26 0x27bc1988a2701ba))) (q (q (w 0x10942138047006e 0xa04010852f0a5a 0x8c15280010b8a 0x28041f1800c8043) (w 0x23da01bc4250e3e 0x3d437b81770ad6 0x11e444882f11be 0xde21286bb006d)) (q (w 0x210c07a84f71095 0x712025c001002e 0x109442188250a26 0x138c5c882a1140a) (w 0x5c025804707b6 0x8400085c501d6 0xca455b404790a2 0x241c13682088097))))) (q (q (q (q (w 0x2d1464f82db1566 0x11c4f780dd0096 0xa9408b85c50982 0x401180ed0042) (w 0x241412b8824808f 0x214437b80eb1322 0x130400b869f1086 0x14e01080230d2e)) (q (w 0x93416d80f10599 0x3745a284e31842 0x27bc025806b104a 0xa9400b805301d6) (w 0x401180ed0042 0x213c0f08849008e 0x61416e80ac8043 0x337c0af40238dfa))) (q (q (w 0x133c08687e5084a 0x106c01181d909c2 0x84294801709c2 0xfca00bc1e10002) (w 0x211a010c55b0b9e 0x5e0008c3b002e 0x213a011cc3b108d 0x21846b34017802e)) (q (w 0x31541e181610442 0x6e423a8977011e 0x1714426884510e6 0x417580c91082) (w 0x3412023c01710a2 0x3c401882d90556 0x14e0dc80870446 0x2e7c21284411049)))) (q (q (q (w 0x14c28c852f0a5a 0x1fd44398a6d0026 0xa0435a85c5109a 0x45c02384e307da) (w 0x320c17580c91082 0x14e00b88510002 0x148c018844f079d 0x298450e81910ed6)) (q (w 0x29b40dc818d0aae 0x1714426884b10e6 0x11c1f6806f8502 0x210408b84c100a6) (w 0x400b82eb0192 0xbac42040479092 0x347c1694053802e 0x20fc0d7805b00aa))) (q (q (w 0x1a1409340558b46 0x109429783e100aa 0x179c1ae8345130e 0x55c0b080890786) (w 0x341c4bb8c550c2a 0x1a3c08b86a108ea 0x15642885c50502 0x146421b8b9f0575)) (q (w 0x10f424a841b06be 0x20c5c8842516be 0x21141ed84e30542 0x1a3c64187f500aa) (w 0x11c029800110a2 0x7da023c849002e 0x6e416987ab06d6 0x3544023884280ab))))))) (q (q (q (q (q (q (w 0x2d7c2124047802e 0x138c20d82a11722 0x2f4420405b87b6 0x8945338091101a) (w 0xc0455f86150c82 0x104537839706d6 0x402385c50502 0x8ca047c6b5002e)) (q (w 0x2cdc532856910e6 0x18d411d89110bf6 0x19042f386db083e 0xc941b58abf0c2a) (w 0x29cc1cb84470642 0x2e7c52a853f14de 0x11c047813b02c2 0x1ad400085c50502))) (q (q (w 0x23a04bc0170d1e 0x11c04b881b01c2 0x10429d8848811f 0x2144023808f0a32) (w 0x15c0538842811f 0x4023880d0982 0x2144424808f002e 0x25e08f8a6c811f)) (q (w 0x36c0f5896903e1 0x15c40e880b0ad2 0x109400c89af0042 0x14ec47284ef166e) (w 0x19042f386db1a16 0x11d423786150c5a 0xc841b5853f0a72 0x13045378a55072e)))) (q (q (q (w 0xa041c3808f008e 0x1a3c00085c51906 0x11c02086b5002e 0x15c07a88428043) (w 0x5c0008021101a 0x8604780470982 0xc2c42180410a75 0x5c0108519178a)) (q (w 0x864288849008e 0x2994121850303d5 0x1a0c35589c90182 0x146423a86eb0ce2) (w 0x14ec29f832106d6 0x1a845a98a6f072e 0x11e2e28ae70502 0xb4c00980311a3d))) (q (q (w 0x21cc0dc8a6d040e 0x17141408841109a 0x2c273816102ce 0x7ea018c0470d42) (w 0x1864009808f843e 0xa04369887314da 0xc204dc5c51aea 0x8436083870e0e)) (q (w 0x952018c001002e 0x26424a808300ea 0x1ac020803d0112 0x55c018852f178a) (w 0x5c1c38707008e 0xc601086c10002 0x5c041cd511085 0x14443340a18062))))) (q (q (q (q (w 0x239454d8b510376 0x15c071855f01ae 0x11bc23a84c1101a 0x171429d853f08e6) (w 0x18e453a4051909a 0x46413682790f56 0x203c42040a7812e 0x210c055c0170153)) (q (w 0x171405340ad8062 0x2b4406884d02b6 0x5c00080a100a2 0x1ff2018c0310042) (w 0x11d423d888900b6 0x354438380470a7e 0x843608001002e 0x1a4451140478062))) (q (q (w 0x179c2f4881d0ab6 0x239459b8b51073e 0x111c23a8473102e 0x11c260853b0a7e) (w 0x11e00b80210062 0x35c54d8b151081 0x11d4237847301c6 0xb8c02b853f0abe)) (q (w 0x42608017008e 0x2c42040478062 0x144175887880a3 0xb468f405b9aa2) (w 0x218c13b8d1e8143 0xa040b084e71baa 0x20c34b85c50d42 0x3544383805b022e)))) (q (q (q (w 0x843608001002e 0xb8c43c405b808e 0x130432d80ab102a 0x5c018804700b6) (w 0x29444de40838002 0x2c5c0e9802b18a2 0x281c2e781af0c5e 0x2032053c2c903f2)) (q (w 0xac1f440ab80b6 0x134c26a84b70226 0x266c27683bb0896 0x1092015c4c107da) (w 0x1c40228065062e 0x5b432281d304ce 0x173c30a862d0c5e 0x21141ed81f9140e))) (q (q (w 0x171435087f50056 0x14dc2ad85810002 0x16c04182c902ae 0x1a4402381650062) (w 0x426080ab00ae 0x18f40a0402b802e 0x2a6c0db82d903de 0x46408f80e301ae)) (q (w 0xac23a846f08e6 0x1a5c05580570abe 0x130400b80470106 0x8601080010b8a) (w 0x138c03a8b5f138d 0xf4035802b87b6 0xac3fe404582ae 0x14dc23d80451112)))))) (q (q (q (q (q (w 0x354429d815712f2 0x2102015cbc50a32 0xac260880d05c6 0x400b80310042) (w 0x1ac05387f4808b 0x11ec022880d00ae 0xac29b846908de 0x8428c8bc5084e)) (q (w 0x171426080170062 0xc9c04740218002 0x17145378091066a 0xc9c04d402b8502) (w 0x21ca018c6931ace 0x8442440458056 0x11e14080968043 0x29bc1cb833500b1))) (q (q (w 0xb1a02ccb150502 0xac4502840d1626 0x14242a284fb169e 0x2afa02dc1550296) (w 0x13ec31686bd0632 0x14a40aa814b1b8e 0x278421240658126 0x2afa035c6810d76)) (q (w 0x194380862f149a 0xd8c29480770126 0x1c62708cdf00d6 0x1d64b382a10849) (w 0xba03bc04d13b9 0x1a0452c402f8036 0x14a417080550776 0x20e294808701e2)))) (q (q (q (w 0xa8403f84910849 0x23e20d83db12ce 0x227440283bb00ed 0x21c26a806d0252) (w 0x1141c580d280db 0x210c2e282810062 0x1b4078884d108a 0x17140298d510d42)) (q (w 0x3c01788510002 0x138400b8d19001a 0xc601083630a52 0x1fd43f786b71095) (w 0xc4421884500e2 0x21440008d510d42 0x5c68c800d005e 0x841b1852909c2))) (q (q (w 0x301c5068a588063 0x6a41c080290776 0x1bc0dc86910766 0x171434b84c1109a) (w 0x210c03a802987da 0x2fe4166807f01e2 0x468c800d0062 0xd8c6a881170a52)) (q (w 0x84270802f00a6 0x21c4264031802e 0x29442640458a52 0x1b642185c5104a) (w 0x1340f8803f0055 0x171427083630252 0xa04007800710a2 0x218c06d86be800f))))) (q (q (q (q (w 0x3c4412884518a6 0x21442e28697000e 0x1b420d8281001e 0x14c01788510062) (w 0x138429480011aa2 0x354442180170042 0x4940144007802e 0x210c02280f1127a)) (q (w 0x17142708d51022e 0x40178007011e 0x842708529002e 0x2e2c4e6400780a6) (w 0x5e414388430452 0x1c0ab81831bba 0x8429980171aa2 0xd644b740078002))) (q (q (w 0x1f94179400f8d22 0xf8437f40298a52 0x312015c5290c5a 0x2fe403a402f86f6) (w 0xe4537403189be 0x2c4268845072e 0x214400b82811082 0x401085c5046e)) (q (w 0x1fd201cc017057e 0x13402e805b0126 0x2b7453781210642 0x21045b0800b1a2a) (w 0xa437e80f11086 0xe426f82dd17f2 0x14a40008017101a 0x190a014c0070042)))) (q (q (q (w 0xa60148039800e 0x212c19a8ad507b1 0xc044068845017a 0xa040058397007f) (w 0x212c3bb880f1086 0x2104045884510a2 0x6c00380010b8a 0x11600b80210052)) (q (w 0x2c1cb803f14dd 0x2c537403f8502 0x7c16382ff0642 0x10dc206803b001a) (w 0x318421288430a96 0x2d045058a05096e 0x249c4b382a10dfa 0x11426f82dd07b6))) (q (q (w 0x14a400b80010052 0x1fc200fc0070042 0x1a441b286bd051a 0xdac40e86eb073a) (w 0x208c40b87031ae2 0x1a5c29486a1103e 0xa637e80010b8a 0x29b201dc0071019)) (q (w 0x22f4450804580c6 0x18c536884c809b 0xec000801f0502 0x14c023889c80a7) (w 0x7c140804d00b2 0xec01082370002 0x26244eb40479086 0x213442281b90e06)))))))) (q (q (q (q (q (q (q (w 0x11c1a880290dfa 0x7c34b8007002e 0x8411b80010b8a 0x137c041884c8053) (w 0x842e2801f0052 0xdac38140298002 0x29442886f515f2 0x1a5c40f880b102a)) (q (w 0x11441740478b8a 0x2a4414080e1106e 0xa401c4045808e 0x371c43480368053) (w 0xbfa015c5290056 0x400f82c9000e 0x283c35b892e803f 0x2403240378506))) (q (q (w 0x24368802a8013 0x2b2c01b87f10013 0x4ec29986a1102e 0x1eb2015c3510dfa) (w 0x275c261864509fe 0x171414184790d6e 0xdc00487f4806f 0x21141a886fd0d42)) (q (w 0x7c37e802f0056 0x400385290d42 0xc400b80210052 0xe401480210a52) (w 0x7e26081048013 0x29ac0dc83971121 0xcc3868735003e 0x41c4a58121018e)))) (q (q (q (w 0x2034071817d042e 0x12014c5c502ae 0x384531882d0502 0x18c090823301ae) (w 0xa4022884501c6 0x2440681570982 0x160008021000e 0x93a00fc033003d)) (q (w 0x1cd400f8a6b072e 0x48406380330e1a 0x5f410b81071296 0xfa00fc15701c6) (w 0x210c5378a2b0116 0x16455540298b8a 0x7c01481570c4a 0x5c40680050036))) (q (q (w 0x1714003800902ae 0x3832002c0010042 0x5c002817f158a 0x2252002c0090042) (w 0x299200dc887017a 0xc9c19a80cf1a66 0x17140ab8a6f072e 0x43c083801b049e)) (q (w 0x2400b8ac502fa 0x6e00080210076 0x6c00fc2c905fd 0x94a00dc0070002) (w 0x203c11340298736 0xf6c58580288057 0x8ca014c6fd09be 0x5fc014802b0106))))) (q (q (q (q (w 0x2400284df0036 0x42e28021000e 0x152002c84f002e 0xa4a003c5b5006a) (w 0x1a8410380070776 0x2c5461940078b6a 0xe3408c82d28013 0x6e44ec85d50012)) (q (w 0x20a004c6970b6a 0x8a00dc5b509be 0x19b2010c001000a 0x175a011c2ab095e) (w 0x1e52014c9d91baa 0xeb428e8da10d3a 0x254400c842712ae 0x22140b784bf073e))) (q (q (w 0x22ec348855b0116 0x16d42e485bf1422 0x12ac01388b10b4a 0x22a434a809f00d2) (w 0x400b80050042 0x5e0058396800b 0x2282010c6a910a1 0x172400289fb1902)) (q (w 0x320445c402b8002 0x42df80051646 0x23c456d8b9c805f 0x7fc4124031800a) (w 0x211c42880339082 0xcbc4cb8848806b 0xde2748005006a 0xe6419087a90cbd)))) (q (q (q (w 0x4ec379868f0062 0x212401a885102c2 0xdac01b84e9000a 0x31ec2f288bc8063) (w 0x42da802b005e 0xde0028637160e 0xe602b85e510a1 0x18dc4238961160e)) (q (w 0xee000800509d2 0xec45985df0271 0x2c1c274884711da 0xca01dc0050c6e) (w 0xec428800501d6 0xc401dc8470067 0x31ec456403189d2 0xc7c384403f9132))) (q (q (w 0x1f2453287d30486 0x2b9c390818b16b6 0x269425f86ef0e5e 0x11619880ed01ba) (w 0x2112023cc7b1101 0x1360ab803d1286 0x400286370089 0x11c44140458062)) (q (w 0xbac40f404790f6 0x1a1427a40538b6a 0x1f3440e8055961a 0x14029808b00b3) (w 0x1c42029c0010b7e 0xfe43e5405b866a 0x7bc59b8b510026 0x111c12188e503d6)))))) (q (q (q (q (q (w 0x2f3c63a853b14ca 0x2b9c420800b0a7e 0x130400080050c6e 0x213202ec031008a) (w 0x16fc023805305c6 0x130402e85b50b92 0x14e0228001000a 0x176426808b1095)) (q (w 0x4032c5b51099 0x16d42df805c80db 0x40298841026e 0xa6a022c849008a) (w 0x1bbc330818b1b06 0x26341ce40538d92 0x7aa02ecba713fe 0x14c19c8a570582))) (q (q (w 0x37434980ed0096 0x2244177881e80a7 0x223c63d888880df 0x35444094071960a) (w 0x13ac425407590f2 0x6aa03bc8411086 0x63c4b581f10486 0x210403b806e80ff)) (q (w 0x14029807f01ca 0x1141b987850eae 0x2132029c0310002 0x17242df807180e2) (w 0x210402985a50b6a 0xafc02280050002 0x1da44484053808a 0x1eec0f44077901e)))) (q (q (q (w 0x1b344f7804f0582 0x31d4216866502d6 0x3b45ff83ad05ca 0x172407580e50f8e) (w 0x210203fc0690b7e 0x1e3c3a2807f00ee 0xdcc3c087870f06 0x211c03485b50b7e)) (q (w 0x114018800100a6 0x37448340319092 0x1a5c536886f005a 0x3704426404581da) (w 0x14000804500a7 0x1de260803106d6 0x1da03fc0dd1689 0x17745df407781ca))) (q (q (w 0x1a843798adb1982 0x1dc043c8510107 0x2e203bc36b000a 0x1cbc39089a713de) (w 0x3382047c331054a 0xcd463640918b1e 0x6e40f580130122 0x2d6c366409394da)) (q (w 0x25f429f4097934e 0x25c1c58c750a76 0xdb42c787670fa6 0xd04425409b86de) (w 0x8840f581af109a 0x24c04d83350d9a 0xdb41b78077011e 0x400286370062))))) (q (q (q (q (w 0x16b46af87da8127 0x2345308557143a 0xc03340a58372 0x5842b480ef03e2) (w 0xe644d386cd1baa 0x3ba001c72b0e36 0x1ab42b080150046 0x111c488852b166e)) (q (w 0xcdc1c5853b0a7e 0xdb42c7872b0006 0x1a5c57280cb06de 0x23c260809300b6) (w 0xc41b6836f00ee 0xe00080050c6e 0x326c2af83350135 0x23c260800300ae))) (q (q (w 0xc41b6836f00ee 0xe00080050c6e 0x213431082511089 0x3bc06382d9035e) (w 0xeb43ca87331936 0x5843328019085a 0x2f3c67789a70d9a 0x17242df809b066a)) (q (w 0x1dc04780030b6a 0x1a5c00080050c6e 0xe018836f06da 0x21bc022818b01e5) (w 0x4c1b7836d054a 0x29b42da81b903d6 0x256404840158d2e 0x8e1b7836d0eba)))) (q (q (q (w 0x22940b088ff1061 0x8c10e85ad0732 0x6e40f58013002a 0x8442885b514da) (w 0xdac002863709d2 0x5600180310002 0x2292011c003026d 0x36840d788a70682)) (q (w 0x1ccc07780c705b2 0x10b44ab83ad0f2a 0x58433286630032 0x326c4d38aa10d9a) (w 0x26c19a8bcf19de 0x8c2da85c90b7e 0xdbc0018015011e 0x4002863706da))) (q (q (w 0x2c2001c0310d2e 0x18dc2748847160e 0xc0403f4015800a 0xdc00a87c512d6) (w 0xdac00184e9108e 0x8e000803101da 0x6dc38a878706e9 0x80c0c581eb01ba)) (q (w 0x40768023040a 0x13a442380370062 0x211c043836b0006 0x8e1b5800509d2) (w 0x3b401680e5120d 0xb043eb403781ba 0xdc0f781e90b92 0x3744f78b4505b6))))))) (q (q (q (q (q (q (w 0xde07682a50096 0x1c4c3a88cc503ad 0x199435787d30fb2 0x11634b86c9012e) (w 0x21b463a804f18c5 0xcfc06d81430e12 0x1d3c3a587b30ef2 0x7ac0f781990e8e)) (q (w 0x11602283010f76 0x1abc2b481d71565 0x1b244d386cd0cca 0x31c16c405b8d2e) (w 0x30ac07740678556 0x15a459b4077867e 0x14fc223852b11ca 0x19c03b81430a76))) (q (q (w 0x16c18087bb03d6 0x1142af8ae500ae 0x11634b8dd5006e 0xfe4030816b0a7d) (w 0x30cc1d680db00b7 0x1e1c3c7870d0e8a 0x7c40db83750f02 0x1b34216822103d6)) (q (w 0x80c1028dd5134e 0x1ebc290853680c3 0x16c03bc3ad082e 0x35c3c787450f7e) (w 0xdd418387810f0e 0x7c45a888c7036e 0x87419e822503d6 0x80c1028dd500c2)))) (q (q (q (w 0x6342fa8a4e80b7 0x11601b804500b6 0x269c36680190f91 0x50c05787ea80b7) (w 0x1ecc3bc833f028a 0x79c0cc874f0e96 0x241a030c5bf0b92 0x502016c02d0236)) (q (w 0x219416c84bf0f92 0x1840f48067005a 0xdc3dd8ab30492 0x17242df805b0602) (w 0x2972016c697008a 0x444e7406181d2 0xc0401680610362 0x16fc2e4803700b6))) (q (q (w 0x32443c64011808a 0x269c366842d075a 0xb600085bf0b92 0x1e1c3c787bf00ed) (w 0x2d4446383750f02 0x1724260802d044a 0x80c10280010b7e 0xde00c89a6805b)) (q (w 0xdc1128019118d 0x13040228011005a 0xc400080050c6e 0x2c62008c0230006) (w 0x14dc28c884d192e 0x1aac07f8bbb0f5e 0x1f2451286c50282 0x1431b805b0f76))))) (q (q (q (q (w 0x17242da86c106d6 0x1f1c00c80690b7e 0x199407f402d8002 0x368426482e507a2) (w 0x1e3c3ce8a33075a 0xdd43c087850f06 0x6401682050406 0x1f1c2da85c90b7e)) (q (w 0x4442380690956 0x1a5c00080030046 0x272001c8490062 0x27c423800306d6) (w 0x17dc36240118006 0x4c0cc87510fb2 0x299412181eb03de 0x18dc3648331064e))) (q (q (w 0x109c35580110002 0x1a8437586bb084a 0xdac4b286f90a52 0x2132009c0050006) (w 0xc9c53282431636 0x185431080130d92 0x14a437586ed0d56 0x1400186f90d42)) (q (w 0xa008c01106d6 0x58a008c0110c46 0x18844ff885b0ba6 0x69a009c49d0df2) (w 0x2254051829907da 0x1431b8001110e 0x1f4c3bf83728047 0x109c31b86c70bee)))) (q (q (q (w 0x9601287888063 0x220443c88eb11b6 0x116303867f0ce2 0x205417483b50d49) (w 0x2222030c0050df2 0x18c051888f11d6 0x624022898b00c2 0xa6c12181eb03de)) (q (w 0x19c401883210602 0x109435586810cfe 0x8c4b286eb0d76 0x14a451686ed0c42) (w 0xdac57c86f90d42 0x27c0028637108e 0xc600080030022 0x2c6c441880f1121))) (q (q (w 0xc0414d8243075e 0x185400080310d92 0x188401186eb0d56 0x1a842948a2d0dda) (w 0x211c1b58af90df2 0xc008809f000a 0x18dc3de86c48023 0x2344264031884e)) (q (w 0x1aec21288510062 0x1bac30a86210d56 0x1a8457c85290dda 0x400289650df2) (w 0xdac1b6836f108e 0x223c2a4870e8063 0x188416f836309c2 0x1bac35d84250dda)))))) (q (q (q (q (q (w 0x259437c85290d42 0xc6c0d28024808b 0x22d2012c607185a 0xbf4012801b11d6) (w 0x11400f82990cb2 0x416486c90642 0x1884355867f0ce2 0x109430384970dda)) (q (w 0x28b44b286eb0d76 0x27c42385290d42 0x8ca00fc0050df2 0x23444882df076a) (w 0x1bb431086150002 0x1a8437586bb084a 0x1be404f88470a52 0x7e00f800512ca))) (q (q (w 0xc44238af910a2 0xdac001809f0022 0x27ec33889528023 0x14a405a86eb1646) (w 0x259437c80010d42 0x225a018c5a5000a 0x172401885270026 0x4e00280010b6a)) (q (w 0x1be435085291459 0x4410988470063 0xdac001809f0026 0x58401a4003800a) (w 0x460028849072e 0x44022c33100a1 0x1a400183970726 0x10c05440119086)))) (q (q (q (w 0x34bc42640118022 0x214464080830087 0x18e0008003000a 0x1de6ea80a114d9) (w 0x23642580cb1089 0x1aac36285e7041e 0x21343108b19165e 0x375428d80f100ee)) (q (w 0xe1c16480051a96 0x18c19b83310d82 0x1a5c00180010726 0x3c464240918022) (w 0x19f416986150776 0x24e35081b90da6 0x7ac25985d91159 0x1a0c58688990a06))) (q (q (w 0x188458c85310ce2 0x140488093115e 0xcc43608321070e 0xc000839300c6) (w 0x40a048c0110d2e 0x1ce40a081b100ce 0x11ac20e88e71222 0x4ac02680d50196)) (q (w 0x26428d814b01e2 0x1a40448dd50a6e 0xc9c198832102ae 0x10408b803d0726) (w 0xf62138697072e 0x14bc29684251092 0x18dc03180910a32 0x440008003000a))))) (q (q (q (q (w 0x24c56886ec8083 0x34bc029404d95b6 0x1404380050002 0x327c025807e80a7) (w 0x23ac01283e480c7 0x19fc35d8057084a 0x1bac40f86270ce2 0x2cec07b8d510dda)) (q (w 0x1400088910df6 0x6240d940258d42 0x83c44789710966 0x1aac44486c50bce) (w 0x2c6459786710d06 0x18c01286211612 0x21246ea851b01e2 0xb2403480050126))) (q (q (w 0x14c36086970002 0x19e00180110082 0x33203fc0ed00c5 0x19f4224858507ea) (w 0x1a453681b90da6 0x1bec02e40918d2e 0x55c048884d1086 0x18dc6ea853b0a6e)) (q (w 0x14640008003000a 0x14b42978425084e 0x10402980671092 0x222020c0030022) (w 0x2124428884103fe 0x1760018005072e 0x19e443837d1129 0x174048ca851085)))) (q (q (q (w 0x1141c9405d8082 0xc02e8091072e 0x1b4c42640458082 0x1a5c5698be10c2a) (w 0x1437986b50002 0x224494842480bb 0x1bcc660805d0a5a 0x124286405d800a)) (q (w 0x2cbc04680898682 0xb240028077109a 0x174428833102c2 0xe5c1c983211a96) (w 0x23607880030002 0x14bc296803d0849 0x375428d808d0a32 0x1431b805d10a2))) (q (q (w 0xe4c19083970082 0x11434b80030002 0x10c000403d9092 0x18844a488508087) (w 0x18dc58386a10086 0x18543694043800a 0x3834428889115a6 0x2c1c34b80010072)) (q (w 0x10c04280050c6e 0xe63508069000a 0xd5445c85731141 0x287c30386550866) (w 0x22412880d906f6 0x34bc64f81af109a 0x2c1c00082c90d42 0x109404080050c6e))))))))) (q (q (q (q (q (q (q (w 0xe4297852d0dca 0x3e201cc6a1000a 0x5044ca84bf0ad2 0x7ac23380db0cca) (w 0x6e433e807705aa 0x29b408d869714da 0x35444678b308087 0x1cd203bc6a10df6)) (q (w 0x19ac08182d51b46 0x1dc4b884bf018e 0x18840448b2f00ae 0x1a40028043109a) (w 0xe46ea82c90d42 0x3c400086970006 0x287c234870a8087 0x210c29b842506f6))) (q (q (w 0x1b8c297852d0dca 0x375428d80430a32 0xc002803900fe 0x1a5c00080410d42) (w 0x211c424803d008a 0x174420403d80d2 0x21240058851108e 0xe4c1908335065a)) (q (w 0xf40348003072e 0xee034803a8083 0x14a021c37b1085 0xe603488470072) (w 0x11636482250d89 0x211c59d8b190049 0x210a012c6c1000a 0x1442689ff0df6)))) (q (q (q (w 0x1aac16a81b90086 0xc01c80450cca 0x4020803d0426 0x4642480110d2e) (w 0xc00281bd0725 0x1a4423803d8022 0x1a8437c85968083 0x138417f40438a52)) (q (w 0x8e421289f1008b 0x2c5158ceb0086 0x1be41cb839302ae 0x1b041c38001000a) (w 0x440208bd10a52 0x5c326400b8006 0xc0208bd10016 0xa2005c0110a66))) (q (q (w 0x53444e881f1502 0x4b437c82dd106e 0x1aa014c3370642 0x114020c529053a) (w 0xa429486f917c2 0x1437c8703007a 0xe5c0ab82c9070e 0x4400586970726)) (q (w 0x2e09b80030002 0xc437686210045 0x14a400286f915b6 0x17c38285de8047) (w 0x1e40968be117ae 0x14a437c86b5023a 0xa403380228053 0xb7c42b4023800a))))) (q (q (q (q (w 0x394030403d8a52 0x10c4b280eb007a 0x11600285290df2 0x14e08b82eb00e9) (w 0x1d640d181530221 0x1bb4310803112ca 0x14a437586830d02 0x21e454886a10df2)) (q (w 0x10c022805300c2 0x1403488470a52 0x89a018c0110016 0x14c018880f076a) (w 0x14a437c8043008a 0x44034800b108e 0xb741dc4031800a 0x70401e832b0a9a))) (q (q (w 0x10e29486f909c2 0x14e382837d05f9 0x400280290086 0x70401e806a8087) (w 0x1be42948be109c2 0xa4075804300a6 0x210a014c001000a 0xc4542803d8016)) (q (w 0x14a400f804c8063 0x434b8069108e 0x102021c0050df2 0x1a8427084d70246) (w 0x188437c88cf17c2 0x150a020c0050a52 0xf41bd8ba706fe 0x10c42686210606)))) (q (q (q (w 0xc416486970e06 0x4437c800b108e 0xc002800100d2 0xac63d802e8017) (w 0x169400e4011800a 0x194005401d8b7e 0x1cc450402b8002 0x19cc068402f98f6)) (q (w 0xbc3e688b9161a 0x16fc2e485a5000a 0xb8c02c40318002 0xfc018801d0116) (w 0x1426080470056 0x2c2df85c90b6a 0xc341c9401d8002 0x2c2df8003000a))) (q (q (w 0x24d443e403d8002 0x210201fc4e910a2 0xc00e803d002e 0x140388046802f) (w 0x16fc2e485b50b4a 0x394037401d8002 0x16d44418891101e 0x117415a403d8002)) (q (w 0x2c2459f8de913fe 0x21e443d88810df6 0x2c6435582fa8087 0xeec26285190a3a) (w 0x223444787c71bd2 0x12ac2d28043160a 0x2244404027804e 0x13658288428087)))))) (q (q (q (q (q (w 0x16940b780270086 0x1a5400085bf0b92 0x1431b801d108e 0x2c00b801d807a) (w 0x5044ca87bc802f 0x8ec332866b004f 0x1240d781d305aa 0x12616486370682)) (q (w 0x122029ca7d0001 0x6bc4288cbf066a 0x1b4029834117ea 0xc00283930642) (w 0x1a5c000800b0b7e 0x1ae44284049802e 0x255444786730b42 0x6bc0ef83410b3a))) (q (q (w 0x16fc2d2800312be 0x5c34b80010016 0xac310869f0092 0x17fc07d4053800a) (w 0x188463d820f1112 0x1766a8881c80b3 0x130402c888f00ae 0x16fc2e485a5000a)) (q (w 0x141416a40598002 0xd0434881af027a 0x13a43e3839f1096 0xac0298059108e) (w 0xb2434b88490092 0x16fc0018005002e 0x1f3a001c0010016 0x1524006818700f6)))) (q (q (q (w 0xb740518b611a2a 0x220c294875909be 0x18dc2938b2313f6 0x1be400085c90b6a) (w 0x5e001800b000a 0x10c44b8c611299 0x5c31080b50606 0x42df85c90b4a)) (q (w 0x27c00980050df2 0x152200bc0030016 0x224452404386c6 0xb2401580b50093) (w 0xc04f8013002e 0x400585a50b7e 0x2e44d34003800a 0x2e198804b0e42))) (q (q (w 0x3ac03480350009 0x2ffc3308cfe8027 0x9a457387610d92 0x2a00bc33104ea) (w 0x9d4134855f0c6e 0x400180050026 0xae00280870017 0x2fd448b8321185d)) (q (w 0xd62af8637110e 0xd449688f310a1 0x14424802b06d6 0x11ac23f400b8016) (w 0xe3c63a853f18c6 0x1d9c3d987d3012e 0xae57387650e26 0x157c13482751092))))) (q (q (q (q (w 0x413f80050c6e 0x7b201ac00b0006 0x2ffc0378a57009e 0x25c07280ed0582) (w 0x1d843898ac70fa6 0x1edc06e80050c6e 0x13e000804b0006 0x39436485bb00dd)) (q (w 0xb0407c81ec80a7 0x15fc3338995097e 0x374349858d0b76 0x2c82030c241047a) (w 0x201441b889102f6 0x9ac029832100c2 0x2104027823d0482 0x3ac0018267000a))) (q (q (w 0xafc027c0910002 0xd601a80330abe 0x20ac53f810910f5 0x14e4418881110e) (w 0x19a415383a905a1 0x1860c78a470f82 0x42c21286e505d9 0x3304041868f0bba)) (q (w 0x4c032c8510de6 0xd42ae86a1000a 0x1446314013870e 0x2dfc0658af30f66) (w 0x20a40158ae70e5e 0x9d4134827f00d2 0x4009884900a3 0xd400180050c6e)))) (q (q (q (w 0x155c25e866c8027 0x1ae064888300cf 0x1ac037869300cd 0x1bbc07286c3057a) (w 0x4027818f149e 0x19e02b8304809f 0x21240348001009e 0x4e01a80130066)) (q (w 0x3ac5cf851911e1 0x4c4234033800a 0x1bcc68b401380d2 0xd401588bc806b) (w 0x9a413a88050942 0x27ec01e88af04fe 0x16942da85bf1646 0x1431b80010026))) (q (q (w 0x2142009c00304ce 0x34bc1b5838d0eea 0x21340008003000a 0x42c314874c806b) (w 0xd442886a117ea 0x18244264035800a 0x1574032803d8002 0xe1c00286a1006a)) (q (w 0xd60098849026e 0x4c00a8a991099 0xe41b580870002 0x1401a88470026) (w 0x2aca00ac84900d2 0x12c031823f011e 0x213201ac7b701da 0x2dfc41480cb014a))))))) (q (q (q (q (q (q (w 0x9fc134802b0abe 0xc01a87b700d2 0x12e00080050c6e 0x199433582a9004d) (w 0x2acc55a8ab6804f 0x6e4541802705aa 0x2612013c6970f6e 0x15c0528d5f0a46)) (q (w 0x9c2af8b7f0aae 0x12c42681b91506 0xc0028637006a 0x212403480010d2e) (w 0xaa009c013002a 0x563db827f04d2 0xb400c87c90431 0x4a00cc8470f8e))) (q (q (w 0x1a34068401380da 0x2c3928851004f 0x2e00980050b9a 0x17f424d84f71005) (w 0x10943018b3d0caa 0x43798cc10dce 0x14310800304ce 0x4c13f80eb10a2)) (q (w 0x20400180010016 0x1400986210d3e 0xd0c3d38896805b 0x24b4019848109ee) (w 0x214401f8801114a 0x2c01687250042 0xc133800104fe 0x1400986210b02)))) (q (q (q (w 0x2e01d884900d2 0x180c1c78c990ca9 0xdac28c84251b0a 0x32040858ad30dce) (w 0x1a7c13386f31982 0x14428802d8c42 0x2c34b80130006 0xce03488470002)) (q (w 0x4c0198dc30071 0x2e424800b000a 0x9d4015855f00a1 0x1092015c27f04d2) (w 0xce33886bb1912 0x14dc21284690c95 0x31da01cc5190a5a 0x25fc01984250c02))) (q (q (w 0x2c144ed8b190d76 0x1d5401c86c11082 0x99c00986210b9a 0x222019c0050006) (w 0xac4238033009a 0x18dc00080030016 0x1400985cd00d2 0x222402a88148067)) (q (w 0xbbc40b403b90f2 0x1bec32885d310f6 0x293c07285e70076 0x99c4258525031e) (w 0xac42380130c42 0x18dc00080030016 0x19c0198069000a 0x18dc000802b0066))))) (q (q (q (q (w 0x2c0348003000a 0x3bc063851a8057 0xe340b0838f006e 0x1ecc41480cb18c6) (w 0x1d942af8b7f0e5a 0x9a400a8ae70ec2 0x1edc34b806904fe 0x9435586c48067)) (q (w 0x1c8c10780390bce 0x99c2e687550112 0xb2400986210b02 0xac01a8033108e) (w 0x18dc00080030016 0x223a012c069000a 0x8fc563403780ba 0x76c3358cbf05aa))) (q (q (w 0x12cc4c289a7118a 0x1a1408a4039874a 0x94458683db09c6 0x188440a88890ba6) (w 0x2cfc2e980fa8077 0xe401d8d51102e 0x211c0128057006e 0x1a5c01a87b70066)) (q (w 0x1431b80010056 0x2c03480130006 0x9619889c28017 0xf4a005c00b1091) (w 0x12cc56a8b0f03ca 0xae5bf8269074a 0x16040028031008d 0xc600085bf0b92)))) (q (q (q (w 0x21f442880271149 0x16fc2d280050062 0xb445c40278002 0x124010402d805e) (w 0x257c02c40218b02 0x84008802d06d6 0x13a401382c90d2e 0x16fc2e48013000a)) (q (w 0x4001800b03c6 0x1431b80148023 0x4001800b0b7e 0x76005801d0022) (w 0x1a5c4af823f1569 0x8402c80188043 0x1a5c3db801500b6 0x18dc008801d0592))) (q (q (w 0x16fc2e48013000a 0x4001800b03c6 0x2a7c440400b9092 0xf7c06f4011910e) (w 0x14a45ec880900be 0x1e46e3851e8027 0x1be413381810026 0xd24001800104fe)) (q (w 0x2da009c00b000a 0x2c00280130086 0x2c35080111096 0x7f40024013800a) (w 0x1435080110026 0x22e2008c00b0a52 0x188405a891d0b9a 0x4600580050022)))))) (q (q (q (q (q (w 0x4445286a710a1 0x46005809f000a 0xe1c0ee80eb00a5 0x29fc45040138abe) (w 0x4b441d88bd0eb2 0x18dc0308321065e 0x1400981fd04d2 0x14a400880030002)) (q (w 0x247442840118016 0x2c00880138c42 0x2c04f8847000a 0x27c01188468023) (w 0x1e45ec40158016 0x9c45e8527116a 0x5400885b50b7e 0x2c04f80050002))) (q (q (w 0x2f6401e868e8023 0x2c002807900fa 0x2c00988510022 0x150a008c215000a) (w 0x82c37c86210606 0x5c3ac887a8027 0x14064888315c2 0x400580110006)) (q (w 0x666e38368802b 0x43ff8181105e 0x1437c800304ce 0x5a00ec00b0a52) (w 0x6441b40178d26 0x60400e8017100a 0x9fc00286f904ce 0x400585290006)))) (q (q (q (w 0xe4200bc01101d6 0x1d6441a80198c02 0x3ac00a8349002e 0x1437c800304ce) (w 0x143c18740158016 0x128c113836910ea 0x1a8437c87fb142a 0x3843f840178a52)) (q (w 0x3c32140218fe6 0x5c1a482af05d6 0x99c008827f002a 0x400580050006) (w 0x740708816801f 0x56001800104fe 0xa007c00f1095 0x7600080110056))) (q (q (w 0x3404a807b1659 0x2d842a980211a2a 0x543ac849d09be 0xd24175820b003a) (w 0x1be41338025002e 0x9fc00886c1000a 0x2c29480030002 0x74422400d801e)) (q (w 0xc133885b1096 0x1400580b50b9a 0x641a4400d801a 0x2d4441889d116a) (w 0x16942da85c90b7e 0xc1338001001a 0x36002800b0df2 0x285427080071009))))) (q (q (q (q (w 0x14a400080050df2 0xdac1c48b94800f 0x1a8440f81b90e06 0x2132007c6970a52) (w 0x1437c800f0012 0x9fc00680070022 0x2600580030002 0x3e40f801b102d)) (q (w 0x20da00ac0091089 0x38400a87590036 0x140038009001e 0x2c006800304fe) (w 0x125c22a40078002 0x9642d183e1084a 0x4c376867f12fe 0x1c310830317c2))) (q (q (w 0x4400286f904ce 0x2c29486a10006 0x8ca003c00d0592 0x201444e8a150eb2) (w 0x16942da85c9016a 0x9fc0058005000e 0x2c31180030002 0xafc0148044800f)) (q (w 0x2c003809f108e 0x1c0c1b5801e8013 0x1c42380110df2 0x4005809f000a) (w 0x26004884d0d2e 0x1bb41be80131675 0x3637c85290c42 0xa444068b4907f9)))) (q (q (q (w 0x233c35080011316 0x222429486f90c42 0x99c42d800d12e2 0x211c05a85cd0006) (w 0x1c002800b013e 0x20541dd83fc801f 0x25fc12c80410b46 0x22244b8800f0026)) (q (w 0x1bb42e6867f001a 0x188405a885b17c2 0x437c800304ce 0x1c42385290d42) (w 0x36005809f000a 0x27ec44880191675 0x3400485b51646 0x1be400388470a52))) (w 0xc133800b013e 0x50002 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h10 h15 h28 h44 h46 h60 h64 h79 h81 h92 h106 h127 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u42 := (R (R (R Z3970 u15 15) u79 79) u106 106)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2076024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3908,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1038,(R (R Z1844 u44 44) u164 164),Z2792⟩,⟨⟨Z184,Z4057,Z184,Z184⟩,Z1200,Z2034,(R u121 Z2940 121)⟩,⟨(R Z533 u15 15),(R u21 Z1449 21),(R u101 Z2320 101),Z3305⟩,⟨Z820,(R u127 Z1592 127),Z2594,Z3608⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3936,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1083 21),(R u101 Z1891 101),(R u127 Z2837 127)⟩,⟨⟨(R Z298 u69 69),Z4112,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1230,Z2056,(R u127 (R u121 Z3037 121) 127)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1500,(R (R Z2408 u15 15) u63 63),Z3357⟩,⟨Z925,(R u42 Z1723 42),Z2645,Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3965 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1133 21),Z1957,(R (R Z2881 u64 64) u184 184)⟩,⟨Z403,(R u10 Z1305 10),Z2170,Z3158⟩,⟨(R u10 Z677 10),Z1524,Z2467,Z3470⟩,⟨(R Z957 u17 17),Z1772,Z2663,Z3756⟩⟩,⟨⟨⟨Z160,Z4027,Z160,Z160⟩,(R u85 Z1170 85),(R u101 Z1997 101),(R u57 Z2923 57)⟩,⟨(R u42 (R u10 Z472 10) 42),(R u92 Z1376 92),Z2256,(R u127 Z3245 127)⟩,⟨Z793,Z1547,Z2547,Z3521⟩,⟨Z995,Z1808,(R Z2697 u124 124),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3916,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1853,Z2796⟩,⟨⟨Z191,Z4067,Z191,Z191⟩,Z1214,Z2044,(R u121 Z2944 121)⟩,⟨Z542,(R u21 Z1461 21),Z2359,Z3317⟩,⟨Z883,Z1608,Z2613,Z3612⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3944,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1103 85),(R u37 Z1906 37),(R u127 Z2841 127)⟩,⟨⟨Z336,Z4129,Z336,Z336⟩,(R u57 Z1248 57),Z2064,(R u121 Z3041 121)⟩,⟨(R Z613 u74 74),Z1507,(R u127 Z2414 127),Z3385⟩,⟨Z929,(R u42 Z1729 42),(R u60 Z2649 60),Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3972 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1143 21),(R u37 Z1961 37),Z2888⟩,⟨(R u10 (R u1 Z414 1) 10),Z1341,(R (R Z2194 u44 44) u171 171),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z700,Z1532,Z2482,Z3489⟩,⟨Z971,Z1782,(R u60 Z2667 60),Z3769⟩⟩,⟨⟨⟨Z164,Z4035,Z164,Z164⟩,Z1187,Z2011,(R u57 Z2927 57)⟩,⟨(R u42 (R u10 Z477 10) 42),(R u92 Z1422 92),(R (R Z2272 u106 106) u124 124),(R u127 Z3259 127)⟩,⟨Z797,Z1552,Z2560,Z3545⟩,⟨(R (R Z1010 u28 28) u148 148),(R Z1815 u97 97),Z2764,Z3867⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3923,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1868,(R Z2803 u117 117)⟩,⟨⟨(R Z272 u5 5),Z4072,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1218,Z2048,(R u121 Z2981 121)⟩,⟨Z558,(R u85 Z1475 85),Z2371,Z3322⟩,⟨Z899,(R (R Z1627 u28 28) u160 160),(R Z2619 u179 179),Z3635⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3951,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1108 85),(R u101 Z1932 101),Z2851⟩,⟨⟨(R Z375 u136 136),Z4137,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u121 Z1268 121),(R u57 Z2076 57),(R u57 Z3124 57)⟩,⟨Z651,Z1513,(R Z2430 u79 79),Z3418⟩,⟨Z941,Z1751,Z2654,Z3692⟩⟩,⟨⟨⟨Z149,(R (R Z3979 u15 15) u79 79),Z149,Z149⟩,(R u85 Z1156 85),(R u37 Z1972 37),Z2907⟩,⟨(R u65 Z447 65),Z1358,Z2214,Z3204⟩,⟨Z721,Z1538,Z2486,Z3496⟩,⟨Z982,(R Z1788 u33 33),Z2677,Z3800⟩⟩,⟨⟨⟨Z174,Z4042,Z174,Z174⟩,Z1191,Z2022,(R u121 Z2931 121)⟩,⟨Z512,(R u92 Z1428 92),(R u37 Z2290 37),(R u127 Z3263 127)⟩,⟨(R Z801 u15 15),(R Z1575 u63 63),(R (R Z2567 u58 58) u178 178),Z3557⟩,⟨(R (R Z1015 u28 28) u148 148),Z1821,Z2768,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3930,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u21 Z1079 21),(R u37 Z1875 37),Z2813⟩,⟨⟨Z288,Z4105,Z288,Z288⟩,Z1223,Z2052,(R u57 Z3013 57)⟩,⟨(R u10 Z566 10),(R u85 Z1487 85),Z2382,Z3328⟩,⟨(R Z908 u17 17),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2639,Z3644⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3957,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1128,(R u101 Z1937 101),Z2863⟩,⟨⟨Z396,Z4146,Z396,Z396⟩,(R u121 Z1280 121),(R u121 Z2109 121),(R u121 Z3138 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1518,(R (R (R Z2457 u44 44) u46 46) u176 176),Z3430⟩,⟨Z945,(R (R Z1763 u97 97) u106 106),Z2659,Z3752⟩⟩,⟨⟨⟨Z156,Z4022,Z156,Z156⟩,(R u85 Z1166 85),(R u101 Z1987 101),Z2911⟩,⟨(R u10 Z465 10),(R (R Z1365 u28 28) u155 155),Z2220,Z3208⟩,⟨Z789,Z1543,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3505⟩,⟨Z989,Z1798,Z2685,Z3817⟩⟩,⟨⟨⟨Z179,Z4050,Z179,Z179⟩,Z1195,Z2030,(R u121 Z2936 121)⟩,⟨Z521,(R u92 Z1437 92),(R u101 Z2304 101),(R u127 Z3298 127)⟩,⟨Z816,(R (R Z1579 u15 15) u63 63),Z2590,Z3601⟩,⟨Z1027,Z1831,(R Z2777 u53 53),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3910,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1044 21),Z1845,Z2793⟩,⟨⟨Z185,Z4058,Z185,Z185⟩,Z1201,Z2035,(R u121 Z2941 121)⟩,⟨(R Z534 u15 15),(R u21 Z1452 21),(R u101 Z2322 101),Z3306⟩,⟨Z821,(R u127 Z1597 127),Z2604,Z3609⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3938,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1084 21),(R u101 Z1895 101),Z2838⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4124,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1235,Z2057,(R u127 (R u121 Z3038 121) 127)⟩,⟨(R u92 Z597 92),Z1501,Z2409,Z3372⟩,⟨Z926,Z1724,Z2646,Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3966 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1140 21),Z1958,(R Z2882 u184 184)⟩,⟨Z404,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2188,Z3167⟩,⟨(R u10 Z683 10),Z1525,Z2473,Z3471⟩,⟨(R Z959 u17 17),Z1773,(R u60 Z2664 60),Z3757⟩⟩,⟨⟨⟨Z161,Z4030,Z161,Z161⟩,(R u85 Z1171 85),(R u101 Z1998 101),(R u57 Z2924 57)⟩,⟨(R u42 (R u10 Z474 10) 42),Z1384,Z2258,(R u127 Z3247 127)⟩,⟨Z794,Z1548,Z2548,Z3522⟩,⟨Z996,Z1811,(R Z2698 u124 124),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3918,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),Z1865,Z2797⟩,⟨⟨Z192,Z4069,Z192,Z192⟩,Z1215,Z2045,(R u121 Z2945 121)⟩,⟨Z547,(R u21 Z1462 21),Z2365,Z3318⟩,⟨Z894,Z1609,(R Z2615 u179 179),Z3613⟩⟩,⟨⟨⟨Z88,Z3945,Z88,Z88⟩,(R u85 Z1104 85),(R u37 Z1908 37),Z2842⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4131,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u57 Z1251 57),(R u57 (R u42 Z2067 42) 57),Z3105⟩,⟨Z618,Z1510,(R u127 Z2416 127),Z3412⟩,⟨(R Z930 u81 81),(R u42 Z1732 42),Z2650,Z3670⟩⟩,⟨⟨⟨Z139,(R (R Z3973 u15 15) u79 79),Z139,Z139⟩,(R u21 Z1144 21),(R u37 Z1969 37),Z2889⟩,⟨(R u10 (R u1 Z415 1) 10),Z1352,Z2205,(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨(R Z718 u74 74),Z1533,Z2483,Z3491⟩,⟨Z972,Z1784,Z2670,Z3773⟩⟩,⟨⟨⟨Z165,Z4038,Z165,Z165⟩,Z1188,Z2016,(R u57 Z2928 57)⟩,⟨(R u42 (R u10 Z478 10) 42),(R u92 Z1423 92),(R (R Z2273 u106 106) u124 124),(R u127 Z3260 127)⟩,⟨(R Z798 u15 15),Z1553,(R (R Z2562 u58 58) u178 178),Z3546⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z1817 u97 97),Z2765,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3924,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,Z1869,(R Z2804 u117 117)⟩,⟨⟨Z284,Z4075,Z284,Z284⟩,Z1220,Z2049,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z559 u79 79),(R u85 Z1481 85),Z2375,Z3323⟩,⟨Z901,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2626,Z3639⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3952,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),(R u101 Z1933 101),(R u127 Z2852 127)⟩,⟨⟨(R Z376 u136 136),Z4139,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u121 Z1271 121),(R u57 Z2080 57),(R (R Z3129 u53 53) u63 63)⟩,⟨Z654,Z1514,Z2435,Z3420⟩,⟨Z942,Z1754,(R u60 Z2655 60),Z3694⟩⟩,⟨⟨⟨Z150,Z4017,Z150,Z150⟩,(R u85 Z1157 85),(R u37 Z1973 37),Z2908⟩,⟨(R u65 Z450 65),(R (R Z1362 u28 28) u155 155),Z2217,Z3205⟩,⟨(R Z722 u74 74),Z1539,Z2487,Z3500⟩,⟨(R Z983 u81 81),(R Z1791 u33 33),Z2679,Z3810⟩⟩,⟨⟨⟨Z175,Z4043,Z175,Z175⟩,Z1192,Z2025,(R u121 Z2932 121)⟩,⟨Z515,(R u92 Z1431 92),(R u37 Z2291 37),(R u127 Z3292 127)⟩,⟨(R Z802 u15 15),(R (R Z1576 u15 15) u63 63),Z2579,Z3559⟩,⟨Z1016,Z1822,Z2770,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3931,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1080 21),(R u37 Z1879 37),(R (R Z2827 u53 53) u63 63)⟩,⟨⟨Z291,Z4106,Z291,Z291⟩,Z1224,Z2053,(R u57 Z3014 57)⟩,⟨(R u10 Z567 10),(R u85 Z1488 85),Z2383,Z3351⟩,⟨Z920,(R u92 Z1638 92),Z2641,Z3645⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3959,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,(R u101 Z1938 101),Z2869⟩,⟨⟨Z400,Z4150,Z400,Z400⟩,Z1288,(R (R Z2112 u97 97) u106 106),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z671,Z1519,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3445⟩,⟨Z946,Z1765,Z2660,Z3753⟩⟩,⟨⟨⟨Z157,Z4024,Z157,Z157⟩,(R u85 Z1167 85),(R u101 Z1988 101),(R u57 Z2919 57)⟩,⟨(R u42 (R u10 Z466 10) 42),(R (R Z1366 u28 28) u155 155),Z2221,Z3209⟩,⟨Z790,Z1544,(R u121 Z2516 121),Z3506⟩,⟨Z990,Z1799,Z2686,Z3820⟩⟩,⟨⟨⟨Z180,Z4053,Z180,Z180⟩,Z1196,Z2031,(R u121 Z2937 121)⟩,⟨Z522,(R (R u92 Z1442 92) u124 124),(R u101 Z2311 101),(R u127 Z3299 127)⟩,⟨Z817,(R u127 Z1583 127),Z2591,Z3602⟩,⟨(R u92 Z1029 92),(R (R Z1839 u44 44) u164 164),(R Z2778 u53 53),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3911,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1046 21),Z1849,Z2794⟩,⟨⟨Z186,Z4061,Z186,Z186⟩,Z1202,Z2042,(R u121 Z2942 121)⟩,⟨(R Z538 u15 15),(R u21 Z1456 21),Z2325,Z3310⟩,⟨Z822,(R Z1600 u79 79),Z2606,Z3610⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3940 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1085 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2839⟩,⟨⟨Z332,Z4125,Z332,Z332⟩,(R u57 Z1239 57),Z2058,(R u121 Z3039 121)⟩,⟨(R u92 Z599 92),Z1503,(R u127 Z2411 127),Z3375⟩,⟨Z927,(R u42 Z1726 42),Z2647,Z3663⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3969 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1141 21),(R u37 Z1959 37),(R (R Z2884 u64 64) u184 184)⟩,⟨Z405,(R u92 Z1325 92),(R (R Z2191 u44 44) u171 171),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u10 Z688 10),Z1526,Z2475,Z3473⟩,⟨(R Z962 u17 17),Z1774,(R u60 Z2665 60),Z3765⟩⟩,⟨⟨⟨Z162,Z4032,Z162,Z162⟩,Z1180,(R u101 Z2000 101),(R u57 Z2925 57)⟩,⟨(R u42 (R u10 Z475 10) 42),Z1393,Z2267,(R u127 Z3257 127)⟩,⟨Z795,Z1549,Z2551,Z3524⟩,⟨Z1001,(R Z1813 u97 97),(R Z2699 u124 124),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z3919 u15 15) u79 79),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1062 85),Z1866,Z2798⟩,⟨⟨Z193,Z4070,Z193,Z193⟩,Z1216,Z2046,(R u121 Z2977 121)⟩,⟨Z548,(R u21 Z1467 21),Z2369,Z3319⟩,⟨Z896,Z1614,(R Z2616 u179 179),Z3632⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3946,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1106 85),(R u37 Z1911 37),(R u127 Z2849 127)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4133,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R Z1256 u17 17),(R u57 (R u42 Z2070 42) 57),(R u57 Z3111 57)⟩,⟨(R (R Z640 u5 5) u15 15),Z1511,(R u127 Z2420 127),Z3415⟩,⟨(R Z932 u81 81),(R Z1735 u33 33),Z2651,Z3690⟩⟩,⟨⟨⟨Z141,(R (R Z3974 u15 15) u79 79),Z141,Z141⟩,(R u21 Z1145 21),(R u37 Z1970 37),Z2897⟩,⟨(R u1 Z420 1),Z1353,Z2209,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R Z719 u74 74),Z1536,Z2484,Z3493⟩,⟨Z979,Z1785,Z2674,Z3774⟩⟩,⟨⟨⟨Z172,Z4040,Z172,Z172⟩,Z1189,Z2017,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u42 (R u10 Z479 10) 42),(R u92 Z1425 92),(R (R Z2275 u106 106) u124 124),(R u127 Z3261 127)⟩,⟨(R Z799 u15 15),Z1554,(R (R Z2563 u58 58) u178 178),Z3547⟩,⟨(R (R Z1013 u28 28) u148 148),Z1818,Z2766,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3925,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1077 21),Z1870,Z2806⟩,⟨⟨Z285,Z4077,Z285,Z285⟩,Z1221,Z2050,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z564 u79 79),(R u85 Z1482 85),(R Z2377 u106 106),Z3325⟩,⟨(R Z904 u17 17),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2627,Z3641⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3953,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1111 85),(R u101 Z1934 101),(R Z2855 u117 117)⟩,⟨⟨(R Z377 u136 136),Z4141,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u121 Z1274 121),(R u121 Z2102 121),(R u127 (R u121 Z3132 121) 127)⟩,⟨(R (R Z665 u69 69) u79 79),Z1515,Z2444,Z3424⟩,⟨Z943,Z1757,(R u60 Z2656 60),Z3696⟩⟩,⟨⟨⟨Z151,Z4018,Z151,Z151⟩,(R u85 Z1158 85),(R u101 Z1985 101),Z2909⟩,⟨(R Z455 u74 74),(R (R Z1363 u28 28) u155 155),Z2218,Z3206⟩,⟨(R Z723 u74 74),Z1541,Z2488,Z3501⟩,⟨(R Z985 u81 81),Z1796,Z2680,Z3813⟩⟩,⟨⟨⟨Z176,Z4046,Z176,Z176⟩,Z1193,Z2028,(R u121 Z2933 121)⟩,⟨Z516,(R u92 Z1432 92),(R u37 Z2296 37),(R u127 Z3293 127)⟩,⟨Z814,(R (R Z1577 u15 15) u63 63),Z2588,Z3560⟩,⟨(R u92 Z1020 92),Z1825,Z2771,(R (R Z3897 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3932,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1081 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2830 u53 53) u63 63)⟩,⟨⟨Z293,Z4107,Z293,Z293⟩,Z1226,Z2054,(R u57 Z3015 57)⟩,⟨Z570,(R u85 Z1493 85),Z2387,Z3352⟩,⟨Z922,Z1656,Z2642,Z3647⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3963 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1130 21),(R u101 Z1939 101),Z2875⟩,⟨⟨Z401,Z4152,Z401,Z401⟩,(R u10 Z1294 10),(R u42 (R u10 Z2126 10) 42),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u10 Z672 10),Z1520,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3446⟩,⟨Z954,Z1770,(R u60 Z2661 60),Z3754⟩⟩,⟨⟨⟨Z158,Z4025,Z158,Z158⟩,(R u85 Z1168 85),(R u101 Z1995 101),(R u57 Z2921 57)⟩,⟨(R u42 (R u10 Z469 10) 42),(R u92 Z1372 92),Z2222,Z3210⟩,⟨Z791,Z1545,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3517⟩,⟨Z992,Z1800,Z2689,Z3821⟩⟩,⟨⟨⟨Z181,Z4055,Z181,Z181⟩,Z1197,Z2032,(R u121 Z2938 121)⟩,⟨Z528,(R (R u92 Z1444 92) u124 124),(R u101 Z2313 101),(R u127 Z3300 127)⟩,⟨Z818,(R u127 Z1586 127),Z2592,Z3603⟩,⟨(R u92 Z1030 92),(R (R Z1842 u44 44) u164 164),Z2790,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3914,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1050 21),Z1851,Z2795⟩,⟨⟨Z187,Z4063,Z187,Z187⟩,Z1206,Z2043,(R u121 Z2943 121)⟩,⟨Z541,(R u21 Z1458 21),Z2358,(R Z3316 u124 124)⟩,⟨(R Z824 u79 79),Z1606,Z2610,Z3611⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3943,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1102 u150 150),Z1905,(R u127 Z2840 127)⟩,⟨⟨Z333,Z4126,Z333,Z333⟩,(R u57 Z1242 57),Z2060,(R u121 Z3040 121)⟩,⟨(R u92 Z601 92),Z1504,Z2413,Z3384⟩,⟨Z928,(R u42 Z1727 42),Z2648,Z3665⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3971 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1142 21),(R u37 Z1960 37),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u10 (R u1 Z408 1) 10),(R Z1339 u74 74),(R (R Z2193 u44 44) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z695 u46 46) u142 142),Z1530,Z2478,Z3488⟩,⟨Z969,Z1775,Z2666,Z3767⟩⟩,⟨⟨⟨Z163,Z4034,Z163,Z163⟩,Z1182,Z2009,(R u57 Z2926 57)⟩,⟨(R u10 Z476 10),(R u92 Z1421 92),(R (R Z2270 u106 106) u124 124),(R u127 Z3258 127)⟩,⟨Z796,Z1550,Z2553,Z3525⟩,⟨Z1005,(R Z1814 u97 97),Z2753,Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,Z3922,Z35,Z35⟩,(R u85 Z1066 85),Z1867,(R Z2802 u117 117)⟩,⟨⟨(R Z269 u5 5),Z4071,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1217,Z2047,(R u121 Z2979 121)⟩,⟨Z554,(R Z1470 u157 157),Z2370,Z3321⟩,⟨Z898,Z1620,(R Z2618 u179 179),Z3633⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3949,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1107 85),(R u37 Z1912 37),(R u127 Z2850 127)⟩,⟨⟨(R Z374 u136 136),Z4134,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u121 Z1265 121),(R u57 (R u42 Z2074 42) 57),(R u57 Z3112 57)⟩,⟨(R (R Z644 u5 5) u15 15),Z1512,(R u127 Z2425 127),Z3417⟩,⟨Z936,Z1750,(R u60 Z2652 60),Z3691⟩⟩,⟨⟨⟨Z147,(R (R Z3977 u15 15) u79 79),Z147,Z147⟩,(R Z1154 u151 151),(R u37 Z1971 37),Z2906⟩,⟨(R u65 Z443 65),Z1355,Z2211,Z3193⟩,⟨(R Z720 u74 74),Z1537,Z2485,Z3495⟩,⟨Z980,(R Z1787 u33 33),Z2676,Z3795⟩⟩,⟨⟨⟨Z173,Z4041,Z173,Z173⟩,Z1190,Z2019,(R u121 Z2930 121)⟩,⟨(R u10 Z480 10),(R u92 Z1426 92),Z2276,(R u127 Z3262 127)⟩,⟨(R Z800 u15 15),Z1558,(R (R Z2565 u58 58) u178 178),Z3550⟩,⟨(R (R Z1014 u28 28) u148 148),Z1819,Z2767,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3928,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u21 Z1078 21),(R u37 Z1873 37),Z2812⟩,⟨⟨Z287,Z4104,Z287,Z287⟩,Z1222,Z2051,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z565,(R u85 Z1484 85),(R Z2380 u106 106),Z3327⟩,⟨(R Z906 u17 17),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2630,Z3642⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3954,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1112 85),(R u101 Z1936 101),Z2859⟩,⟨⟨Z384,Z4144,Z384,Z384⟩,(R u121 Z1277 121),(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨(R (R Z668 u69 69) u79 79),Z1516,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3427⟩,⟨Z944,(R (R Z1760 u97 97) u106 106),(R u60 Z2658 60),Z3750⟩⟩,⟨⟨⟨Z155,Z4019,Z155,Z155⟩,(R u85 Z1159 85),(R u101 Z1986 101),Z2910⟩,⟨(R u42 (R u10 Z463 10) 42),(R (R Z1364 u28 28) u155 155),Z2219,Z3207⟩,⟨Z777,Z1542,(R u57 Z2490 57),Z3503⟩,⟨(R Z988 u81 81),Z1797,Z2683,Z3816⟩⟩,⟨⟨⟨Z178,Z4048,Z178,Z178⟩,Z1194,Z2029,(R u121 Z2935 121)⟩,⟨Z520,(R u92 Z1434 92),(R (R Z2299 u46 46) u173 173),(R u127 Z3294 127)⟩,⟨Z815,(R (R Z1578 u15 15) u63 63),Z2589,Z3598⟩,⟨(R u92 Z1026 92),Z1830,(R Z2776 u53 53),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3933,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1082 21),(R u101 Z1889 101),(R (R Z2832 u53 53) u63 63)⟩,⟨⟨(R Z296 u69 69),Z4110,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1227,Z2055,(R u127 (R u121 Z3036 121) 127)⟩,⟨(R u10 Z576 10),Z1496,(R (R Z2406 u15 15) u63 63),Z3353⟩,⟨Z924,Z1712,Z2644,Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3964 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1131 21),(R u101 Z1941 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z402,Z4163,Z402,Z402⟩,(R u10 Z1296 10),(R (R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨(R u10 Z676 10),Z1521,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3469⟩,⟨Z956,Z1771,(R u60 Z2662 60),Z3755⟩⟩,⟨⟨⟨Z159,Z4026,Z159,Z159⟩,(R u85 Z1169 85),(R u101 Z1996 101),(R u57 Z2922 57)⟩,⟨(R u10 Z471 10),(R u92 Z1375 92),Z2254,(R u127 Z3239 127)⟩,⟨Z792,Z1546,Z2541,Z3519⟩,⟨Z993,Z1801,Z2692,Z3823⟩⟩,⟨⟨⟨Z182,Z4056,Z182,Z182⟩,Z1199,Z2033,(R u121 Z2939 121)⟩,⟨Z532,(R (R u92 Z1445 92) u124 124),(R u101 Z2317 101),Z3304⟩,⟨Z819,(R u127 Z1588 127),Z2593,Z3606⟩,⟨(R u92 Z1033 92),(R (R Z1843 u44 44) u164 164),Z2791,Z3906⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
