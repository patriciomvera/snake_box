import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1969143 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260783) (lf 57349) (lf 57349)) (lf 303139) (lf 34638576148511) (lf 9003074085041039229124)) (node (node (lf 110511187435657) (lf 10603487262) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034107016) (lf 47834058006599) (lf 130307497500845)) (node (node (lf 99516071190661) (lf 12214501430) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783057) (lf 14832738501) (lf 16980599003)) (node (node (lf 1286173) (lf 126458870415456) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 14832853147) (lf 3309861))) (node (node (node (lf 4630683653) (lf 105562780467216) (lf 4630683653) (lf 4630683653)) (lf 125905692598437) (lf 12819292335) (lf 9076870068535266394310)) (node (node (lf 25840603750407) (lf 138549069316126) (lf 25840603750407) (lf 25840603750407)) (lf 7315267629) (lf 127008023044231) (lf 7584210993)) (node (node (lf 100615985488019) (lf 126456722931776) (lf 100615985488019) (lf 100615985488019)) (lf 12550840499) (lf 16040714439) (lf 1139548161054572732)) (node (node (lf 8117414157133615890572) (lf 16912449643) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12819325083) (lf 139103322218715) (lf 3178813))) (node (node (node (lf 10134560903) (lf 100065759117336) (lf 10134560903) (lf 10134560903)) (lf 56628540203047) (lf 106115557105825) (lf 7047258185)) (node (node (lf 1204243) (lf 100066832859176) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 8560226109437932765320) (lf 2023635)) (node (node (lf 119307280507029) (lf 15436636262) (lf 119307280507029) (lf 119307280507029)) (lf 134702322458773) (lf 1008921229187940496) (lf 8389533761)) (node (lf 18144022470681) (lf 68723570810925) (lf 6510338141) (lf 3227975))) (node (node (node (lf 40134926016521) (lf 92369446043676) (lf 40134926016521) (lf 40134926016521)) (lf 1035927981531652230) (lf 1613893) (lf 909419)) (node (node (lf 46731190509587) (lf 12080144436) (lf 46731190509587) (lf 46731190509587)) (lf 16040583343) (lf 1794255) (lf 974903)) (node (node (lf 32437673631771) (lf 138551887888456) (lf 32437673631771) (lf 32437673631771)) (lf 105015777091735) (lf 1108004270019068054) (lf 3326217)) (node (lf 88521357598865) (lf 139101174472877) (lf 15504023779) (lf 3211615)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 106115691405471) (lf 9003074083391570215076)) (node (node (lf 7379454313395251101828) (lf 105563719991326) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 483375) (lf 56630687883271) (lf 1135037413930401964)) (node (node (lf 810731505810817156) (lf 126456051843126) (lf 810731505810817156) (lf 810731505810817156)) (lf 106114751733905) (lf 14832738445) (lf 2072701)) (node (node (lf 51131384602653) (lf 138553498501216) (lf 51131384602653) (lf 51131384602653)) (lf 864792845495894168) (lf 1810525) (lf 3260711))) (node (node (node (lf 11074084997) (lf 9664364560) (lf 11074084997) (lf 11074084997)) (lf 99517413499013) (lf 1581121) (lf 9076870067985174806694)) (node (node (lf 927837190414786694) (lf 12885426211) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094009357) (lf 44535120453701) (lf 974899)) (node (node (lf 118208171532423) (lf 138551351017536) (lf 118208171532423) (lf 118208171532423)) (lf 12550824083) (lf 62127843434569) (lf 16846282943)) (node (lf 52231030431771) (lf 9224227824150620029082) (lf 123709890863261) (lf 3211583))) (node (node (node (lf 13355835527) (lf 109961363914776) (lf 13355835527) (lf 13355835527)) (lf 88859811120685952352403462) (lf 869299194305118368) (lf 7584161833)) (node (node (lf 10403094675) (lf 109962437656616) (lf 10403094675) (lf 10403094675)) (lf 4228243495) (lf 647245) (lf 2056371)) (node (node (lf 88520954912905) (lf 917571) (lf 88520954912905) (lf 88520954912905)) (lf 9002839869819446395028) (lf 981902380672499858) (lf 1729450434148171840)) (node (lf 53328528793625) (lf 95509714830349899919687708) (lf 123709890961569) (lf 3195211))) (node (node (node (lf 84122371432583) (lf 10469531676) (lf 84122371432583) (lf 84122371432583)) (lf 26940786647049) (lf 55531042086981) (lf 1958123)) (node (node (lf 46730922074117) (lf 117659824472116) (lf 46730922074117) (lf 46730922074117)) (lf 26941189333009) (lf 1053962173398220994) (lf 2023655)) (node (node (lf 102815008792731) (lf 15435874388) (lf 102815008792731) (lf 102815008792731)) (lf 9076653869361651925142) (lf 123709622509769) (lf 3195157)) (node (lf 123708011454623) (lf 139100905971869) (lf 55531981545509) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3342715) (lf 1597575) (lf 1597575)) (lf 55528894308389) (lf 12953575607) (lf 4353927054535982596166)) (node (node (lf 95117487743109) (lf 10603888670) (lf 95117487743109) (lf 95117487743109)) (lf 1532077) (lf 127007486189767) (lf 13503516619794991923246)) (node (node (lf 100615582834835) (lf 138550679928886) (lf 100615582834835) (lf 100615582834835)) (lf 1466419) (lf 6376005711) (lf 8389501021)) (node (node (lf 103914654638235) (lf 15301738596) (lf 103914654638235) (lf 103914654638235)) (lf 4094124083) (lf 53332555767885) (lf 3195179))) (node (node (node (lf 11074183301) (lf 15771762704) (lf 11074183301) (lf 11074183301)) (lf 810742502202318980) (lf 4362592289) (lf 57731273498697)) (node (node (lf 2951695233922430500872) (lf 14362001443) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 12685025453) (lf 468418346611163144) (lf 67078128943154)) (node (node (lf 7895918115861830975622) (lf 1597524) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 32988906012708) (lf 123709085573321) (lf 16779231422)) (node (lf 105014166282391) (lf 33539064504349) (lf 1135028616763637916) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 125354526933016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100616656707719) (lf 1597507) (lf 128108608430249)) (node (node (lf 14161207443) (lf 125355600674856) (lf 14161207443) (lf 14161207443)) (lf 4058562945784431820814) (lf 745539) (lf 9224480056518695862450)) (node (node (lf 119309428072601) (lf 13422461000) (lf 119309428072601) (lf 119309428072601)) (lf 34638307680295) (lf 5704810516) (lf 3227907)) (node (lf 35736342700049) (lf 139101174472891) (lf 1013430876934635680) (lf 3342667))) (node (node (node (lf 110512261111943) (lf 117658213859356) (lf 110512261111943) (lf 110512261111943)) (lf 468400752277356552) (lf 125907840344261) (lf 68727060930661)) (node (node (lf 46732801187861) (lf 12080472116) (lf 46732801187861) (lf 46732801187861)) (lf 26941055115281) (lf 6241755205) (lf 16577781943)) (node (node (lf 120409073885339) (lf 16912449620) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719541) (lf 123159866687688) (lf 3326235)) (node (lf 123705863938193) (lf 9298023808194401632412) (lf 486445941139456036) (lf 3228003)))) (node (node (node (node (lf 1409359877) (lf 86871082516496) (lf 1409359877) (lf 1409359877)) (lf 88255274378863047984037892) (lf 105015911309471) (lf 131407277777095)) (node (node (lf 112711552835717) (lf 126454441230366) (lf 112711552835717) (lf 112711552835717)) (lf 128655344124076) (lf 127007083520135) (lf 16040714415)) (node (node (lf 118208171548823) (lf 12885590080) (lf 118208171548823) (lf 118208171548823)) (lf 3959873587) (lf 6375989263) (lf 139105067180221)) (node (node (lf 6936696433977169445004) (lf 15435956326) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 3959840795) (lf 51132995575837) (lf 3178801))) (node (node (node (lf 1105927) (lf 86871619387416) (lf 1105927) (lf 1105927)) (lf 56628003282983) (lf 106115691421857) (lf 7047274537)) (node (node (lf 7674638247921714299016) (lf 1925155) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906218149) (lf 114912455614601) (lf 2007251)) (node (node (lf 1677885448) (lf 15033983072) (lf 1677885448) (lf 1677885448)) (lf 103916265447589) (lf 123709085556881) (lf 1024113)) (node (lf 855771900802187414) (lf 35738221977629) (lf 52232909938719) (lf 3293509))) (node (node (node (lf 13745036271621) (lf 10201464856) (lf 13745036271621) (lf 13745036271621)) (lf 127005338427527) (lf 1614019) (lf 128108541313192)) (node (node (lf 1220629) (lf 11275206696) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 1679555) (lf 138554908639412)) (node (node (lf 7969822186296669536392) (lf 126457259802696) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 64874877435942) (lf 7919558726) (lf 3326211)) (node (lf 87046201075363972919820304) (lf 106115557138605) (lf 1013430876934635680) (lf 3277149))) (node (node (node (lf 92919001325701) (lf 10469859356) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034123428) (lf 918844288368394372) (lf 110016382146554406048989228)) (node (node (lf 99516071190675) (lf 105565330604086) (lf 99516071190675) (lf 99516071190675)) (lf 62125695639569) (lf 14027432133) (lf 8389615675)) (node (node (lf 981871590655615122) (lf 15772336214) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719513) (lf 1794139) (lf 3178789)) (node (lf 123708011454617) (lf 35738356244535) (lf 130307766132933) (lf 3244397))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (lf 319523) (lf 34638307647519) (lf 9003074085041039229092)) (node (node (lf 110512261177481) (lf 92369580261406) (lf 110512261177481) (lf 110512261177481)) (lf 385069) (lf 56630687899719) (lf 139104127393965)) (node (node (lf 99516339626117) (lf 117659958689846) (lf 99516339626117) (lf 99516339626117)) (lf 106114751766697) (lf 15906480325) (lf 16980598971)) (node (node (lf 33537051025429) (lf 15033262176) (lf 33537051025429) (lf 33537051025429)) (lf 106115288604825) (lf 14698569883) (lf 3326245))) (node (node (node (lf 4630814725) (lf 9664225296) (lf 4630814725) (lf 4630814725)) (lf 99517145063557) (lf 12819292319) (lf 9076870068535266394278)) (node (node (lf 9961593105864873598982) (lf 11274616867) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4094009381) (lf 7896134315035445444742) (lf 7584194609)) (node (node (lf 118208171532435) (lf 12885778496) (lf 118208171532435) (lf 118208171532435)) (lf 12148170899) (lf 16040714383) (lf 1139548160517701820)) (node (node (lf 1302559) (lf 16913358972) (lf 1302559) (lf 1302559)) (lf 16845889723) (lf 123709890977949) (lf 3244349))) (node (node (node (lf 11208302727) (lf 105563317338136) (lf 11208302727) (lf 11208302727)) (lf 56628540137479) (lf 106115288670369) (lf 7047258153)) (node (node (lf 3422724115) (lf 105564391079976) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 8560262138234951729288) (lf 2023603)) (node (node (lf 88520954929289) (lf 876611) (lf 88520954929289) (lf 88520954929289)) (lf 6936804533563976614036) (lf 14698602707) (lf 925793)) (node (lf 35736342749213) (lf 68723570810909) (lf 53332690051105) (lf 3260743))) (node (node (node (lf 40134926082057) (lf 98966515908636) (lf 40134926082057) (lf 40134926082057)) (lf 1384489) (lf 46734412161093) (lf 876643)) (node (node (lf 46732801122323) (lf 13087703092) (lf 46732801122323) (lf 46732801122323)) (lf 16040452239) (lf 1925327) (lf 7986798679)) (node (node (lf 50029859676187) (lf 14362001492) (lf 50029859676187) (lf 50029859676187)) (lf 105015642742935) (lf 9076770979996205891734) (lf 3178765)) (node (lf 106113677910169) (lf 139101174472861) (lf 1053968771944571074) (lf 3244383)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (lf 29140078370853) (lf 12953575611) (lf 9003074085041038983332)) (node (node (lf 7379454317793297612932) (lf 10603749406) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 876603) (lf 98531217785703672605851654) (lf 1957999)) (node (node (lf 810733704834072708) (lf 12214689846) (lf 810733704834072708) (lf 810733704834072708)) (lf 797232803100295312) (lf 15906480269) (lf 8389615709)) (node (node (lf 2213753419977885646860) (lf 126459138850916) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 864792845361676440) (lf 53332555817045) (lf 3309863))) (node (node (node (lf 13221568645) (lf 117657408552976) (lf 13221568645) (lf 13221568645)) (lf 125906229502117) (lf 35738356260913) (lf 1908841)) (node (node (lf 927837191354318991) (lf 1597475) (lf 927837191354318991) (lf 927837191354318991)) (lf 7315365933) (lf 40136939708425) (lf 1007715)) (node (node (lf 118209782210711) (lf 13422362691) (lf 118209782210711) (lf 118209782210711)) (lf 837769598330101906) (lf 62128917192777) (lf 16577847487)) (node (lf 52231030431759) (lf 1548349) (lf 139103322218653) (lf 3244351))) (node (node (node (lf 11208417415) (lf 10201235480) (lf 11208417415) (lf 11208417415)) (lf 100617059377319) (lf 869299194305052832) (lf 7047028777)) (node (node (lf 14161191059) (lf 11274977320) (lf 14161191059) (lf 14161191059)) (lf 7449468967) (lf 745549) (lf 1859795)) (node (node (lf 119307817394325) (lf 1597552) (lf 119307817394325) (lf 119307817394325)) (lf 9002857884217955877012) (lf 51132995510293) (lf 3162371)) (node (lf 18143888220177) (lf 95509714830349899919622172) (lf 123709890896033) (lf 3244363))) (node (node (node (lf 92918464454791) (lf 13087506460) (lf 92918464454791) (lf 92918464454791)) (lf 468400752277372964) (lf 46734412128261) (lf 1925347)) (node (node (lf 46732801155093) (lf 123157382692916) (lf 46732801155093) (lf 46732801155093)) (lf 62125695688745) (lf 1679437) (lf 2023639)) (node (node (lf 120407194837147) (lf 876628) (lf 120407194837147) (lf 120407194837147)) (lf 9076626847213796245654) (lf 123709622509721) (lf 3227925)) (node (lf 88521223381137) (lf 139100905906333) (lf 57731139018789) (lf 3342687)))) (node (node (node (node (lf 1597587) (lf 3342721) (lf 1597587) (lf 1597587)) (lf 55528088969221) (lf 106115691307167) (lf 4353927054535982596134)) (node (node (lf 95118293082253) (lf 117658348077086) (lf 95118293082253) (lf 95118293082253)) (lf 1532079) (lf 113812943986823) (lf 16040911055)) (node (node (lf 118207768879251) (lf 12885450816) (lf 118207768879251) (lf 118207768879251)) (lf 3691421747) (lf 6375989319) (lf 8389369917)) (node (node (lf 103914386186389) (lf 138553766936676) (lf 103914386186389) (lf 103914386186389)) (lf 8254890043) (lf 68725987057749) (lf 3244331))) (node (node (node (lf 13221666949) (lf 9664593936) (lf 13221666949) (lf 13221666949)) (lf 1026915284316102788) (lf 4362575921) (lf 57731273498665)) (node (node (lf 2951695242168969052172) (lf 15033172003) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 15906250925) (lf 468418346611146760) (lf 2023669)) (node (node (lf 7896026205551422750854) (lf 14362001475) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 32988906012692) (lf 123709085573265) (lf 16779165886)) (node (lf 105014032031895) (lf 68723570860085) (lf 53332690034775) (lf 3178821))) (node (node (node (lf 1122313) (lf 126454038577176) (lf 1122313) (lf 1122313)) (lf 127005875314855) (lf 565315) (lf 128108474212521)) (node (node (lf 12013756563) (lf 126455112319016) (lf 12013756563) (lf 12013756563)) (lf 11879702695) (lf 876635) (lf 16980549861)) (node (node (lf 6789122479188201341064) (lf 117661166649416) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34088551858214) (lf 50583239688212) (lf 3252619)) (node (lf 53328528744465) (lf 103916399665309) (lf 123709823844512) (lf 3178833))) (node (node (node (lf 84122371432581) (lf 123155772080156) (lf 84122371432581) (lf 84122371432581)) (lf 101716705222823) (lf 112713432342661) (lf 62129722662957)) (node (node (lf 46732801122309) (lf 15772057652) (lf 46732801122309) (lf 46732801122309)) (lf 62125695672361) (lf 7315497029) (lf 16577650871)) (node (node (lf 120407194820755) (lf 123159664394326) (lf 120407194820755) (lf 120407194820755)) (lf 101717107974313) (lf 123159866687640) (lf 3178785)) (node (lf 123708011454621) (lf 9298010295745849426076) (lf 468429893160960036) (lf 3309923)))) (node (node (node (node (lf 4630585349) (lf 92368640737296) (lf 4630585349) (lf 4630585349)) (lf 88255274414894044026257412) (lf 12819325111) (lf 131407277777063)) (node (node (lf 774704907479523460) (lf 10604077086) (lf 774704907479523460) (lf 774704907479523460)) (lf 1417261) (lf 127008023109831) (lf 1076488969238724782)) (node (node (lf 100615582834823) (lf 117660629778496) (lf 100615582834823) (lf 100615582834823)) (lf 3691405331) (lf 14027448519) (lf 139104127525053)) (node (node (lf 8117288054694580748428) (lf 138553901154406) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12819341499) (lf 68725718556701) (lf 3162419))) (node (node (node (lf 2617319431) (lf 10200834072) (lf 2617319431) (lf 2617319431)) (lf 30239321546759) (lf 106115691389105) (lf 57731273269289)) (node (node (lf 7674638256168252850316) (lf 917539) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906349229) (lf 128107132035209) (lf 2007219)) (node (node (lf 2147688456) (lf 15301640259) (lf 2147688456) (lf 2147688456)) (lf 101716973625493) (lf 123709085524113) (lf 1024097)) (node (lf 855771900802187406) (lf 68723839311925) (lf 52232641437727) (lf 3342661))) (node (node (node (lf 22541666164741) (lf 138548666662936) (lf 22541666164741) (lf 22541666164741)) (lf 127005875298439) (lf 1630403) (lf 128108407095464)) (node (node (lf 15944596496403) (lf 138549740404776) (lf 15944596496403) (lf 15944596496403)) (lf 12819226791) (lf 1794253) (lf 2023543)) (node (node (lf 7969822190145161576584) (lf 13422649416) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 64875347238950) (lf 119311441649815) (lf 3350935)) (node (lf 88521357631641) (lf 106115557138589) (lf 1859683) (lf 3293533))) (node (node (node (lf 110511187370117) (lf 15771861020) (lf 110511187370117) (lf 110511187370117)) (lf 8560081976655523119240) (lf 1026930679425286276) (lf 110016824881924623630434348)) (node (node (lf 99516339626131) (lf 12214362166) (lf 99516339626131) (lf 99516339626131)) (lf 91882494649641645491191824) (lf 14832771277) (lf 8255135803)) (node (node (lf 981886983952629915) (lf 14362214486) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107875993) (lf 6376104027) (lf 3195173)) (node (lf 123708011454609) (lf 35738356211759) (lf 130307766132901) (lf 3309933))))) (node (node (node (node (node (lf 155655) (lf 3342703) (lf 155655) (lf 155655)) (lf 417827) (lf 11732417495893935505438) (lf 8707908163813707907236)) (node (node (lf 110512261243017) (lf 98966650126366) (lf 110512261243017) (lf 110512261243017)) (lf 483373) (lf 47833655336967) (lf 1135037413930598572)) (node (node (lf 702645114753925252) (lf 123157516910646) (lf 702645114753925252) (lf 702645114753925252)) (lf 97318390276241) (lf 13758931085) (lf 2056411)) (node (node (lf 51131384569883) (lf 15772418144) (lf 51131384569883) (lf 51131384569883)) (lf 864792845495992488) (lf 16846119067) (lf 3211559))) (node (node (node (lf 9463472261) (lf 13087408144) (lf 9463472261) (lf 9463472261)) (lf 125906229469349) (lf 12819226783) (lf 9076843046387410583718)) (node (node (lf 113810124972175) (lf 12080021539) (lf 113810124972175) (lf 113810124972175)) (lf 3020201997) (lf 8486430125394151096454) (lf 4169459615997977296944)) (node (node (lf 118209782145171) (lf 15772155968) (lf 118209782145171) (lf 118209782145171)) (lf 12550856883) (lf 1071971074416623758) (lf 9335178535360133824700)) (node (node (lf 52229017165851) (lf 16912449648) (lf 52229017165851) (lf 52229017165851)) (lf 12550824091) (lf 139103053766813) (lf 3277117))) (node (node (node (lf 13355786375) (lf 10201096216) (lf 13355786375) (lf 13355786375)) (lf 88858040197222780681601030) (lf 7121298999747529801888) (lf 57731139051561)) (node (node (lf 27489535688723) (lf 11274838056) (lf 27489535688723) (lf 27489535688723)) (lf 4228259887) (lf 8560262142083443769480) (lf 2056419)) (node (node (lf 101715631349911) (lf 1925187) (lf 101715631349911) (lf 101715631349911)) (lf 9002857885867424759972) (lf 14430134419) (lf 925761)) (node (lf 18144022437905) (lf 68723570745373) (lf 6510338081) (lf 3342663))) (node (node (node (lf 79791760533807327459983364) (lf 100066027552796) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 22542605918217) (lf 55531042054213) (lf 1007723)) (node (node (lf 29139004497941) (lf 109963242962996) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 1794243) (lf 7986798647)) (node (node (lf 10404369013426501156891) (lf 15033172052) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 7010591510958326464662) (lf 1108004270018969750) (lf 3211535)) (node (lf 123705863954585) (lf 103915996946589) (lf 1876069) (lf 3277151)))) (node (node (node (node (lf 1597573) (lf 3277179) (lf 1597573) (lf 1597573)) (lf 55528357437477) (lf 106115691372719) (lf 1892455)) (node (node (lf 9887797121271134789636) (lf 13087522846) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 10994736881380318609442) (lf 98531217821735768159698950) (lf 62129856897071)) (node (node (lf 810733705035423876) (lf 15772074038) (lf 810733705035423876) (lf 810733705035423876)) (lf 864788446912512144) (lf 8707854109071898083468) (lf 8389615677)) (node (node (lf 3394471143134332141580) (lf 15301697636) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 1531963) (lf 68725718605909) (lf 3326247))) (node (node (node (lf 11074117765) (lf 123154966773776) (lf 11074117765) (lf 11074117765)) (lf 125905692565637) (lf 4362592317) (lf 62129454243941)) (node (node (lf 927837191354310790) (lf 13422362659) (lf 927837191354310790) (lf 927837191354310790)) (lf 3984766962290204639244) (lf 468418346611163204) (lf 1007667)) (node (node (lf 118209782145159) (lf 13423370312) (lf 118209782145159) (lf 118209782145159)) (lf 1482805) (lf 62127843385361) (lf 16779231470)) (node (lf 279240771163602958) (lf 35738222026805) (lf 139103053652125) (lf 3277119))) (node (node (node (lf 13355901063) (lf 117657945423896) (lf 13355901063) (lf 13355901063)) (lf 96218610196615) (lf 869299194036617376) (lf 128108608659657)) (node (node (lf 10403111059) (lf 117659019165736) (lf 10403111059) (lf 10403111059)) (lf 4228243471) (lf 876621) (lf 1859763)) (node (node (lf 119307280490633) (lf 16912449603) (lf 119307280490633) (lf 119307280490633)) (lf 9002857885867424645268) (lf 6174711876) (lf 3187075)) (node (lf 35736342732825) (lf 106115557187765) (lf 123709622460577) (lf 3260747))) (node (node (node (lf 92919001325703) (lf 109961632350236) (lf 92919001325703) (lf 92919001325703)) (lf 468396903785332744) (lf 55531042021381) (lf 2056427)) (node (node (lf 29139004465157) (lf 125356405981236) (lf 29139004465157) (lf 29139004465157)) (lf 35737416622097) (lf 5436448837) (lf 2023607)) (node (node (lf 102814874558611) (lf 1925204) (lf 102814874558611) (lf 102814874558611)) (lf 9076653869361651826838) (lf 119311441666201) (lf 3293461)) (node (lf 106113677893785) (lf 7084401006900703232156) (lf 59930162274341) (lf 3162467)))) (node (node (node (node (lf 106662426886276) (lf 83572547584016) (lf 106662426886276) (lf 106662426886276)) (lf 55528894341157) (lf 12953575599) (lf 4353900032388126785574)) (node (node (lf 95118293049477) (lf 123155906297886) (lf 95118293049477) (lf 95118293049477)) (lf 1925295) (lf 127008023060679) (lf 16040911023)) (node (node (lf 87421443301511) (lf 13087801408) (lf 87421443301511) (lf 87421443301511)) (lf 3959857203) (lf 7449731143) (lf 68726792364093)) (node (node (lf 103914654638229) (lf 15435915366) (lf 103914654638229) (lf 103914654638229)) (lf 4228341787) (lf 53332555767837) (lf 3260715))) (node (node (node (lf 13221798021) (lf 138548129792016) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 292768064666468384) (lf 7584161895)) (node (node (lf 6493974569610265067656) (lf 15301640227) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992677) (lf 114912455614661) (lf 2056437)) (node (node (lf 1253401) (lf 14362894422) (lf 1253401) (lf 1253401)) (lf 29140413874196) (lf 123709085556937) (lf 16510730430)) (node (lf 105014032031887) (lf 68723570860061) (lf 53332690001999) (lf 3227973))) (node (node (node (lf 22541666164743) (lf 10201423896) (lf 22541666164743) (lf 22541666164743)) (lf 127004935774343) (lf 581699) (lf 128108541542600)) (node (node (lf 14161240211) (lf 11275165736) (lf 14161240211) (lf 14161240211)) (lf 12819243183) (lf 12175328519692063703106) (lf 16980549813)) (node (node (lf 7969714099905612644488) (lf 123158724870216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 531458844581576742) (lf 1761367) (lf 3260675)) (node (lf 53330676293657) (lf 139100906021045) (lf 123709823778976) (lf 3178845))) (node (node (node (lf 92918464454789) (lf 125354795368476) (lf 92918464454789) (lf 92918464454789)) (lf 128104984289445) (lf 125907571875973) (lf 68727060930605)) (node (node (lf 83417800140907063963435012) (lf 12080513076) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737416605713) (lf 5167947789) (lf 2056315)) (node (node (lf 120409073901723) (lf 125358687682646) (lf 120409073901723) (lf 120409073901723)) (lf 101717107974297) (lf 119311374549144) (lf 3211553)) (node (lf 106113677861009) (lf 9298023808193998979228) (lf 486445941139210276) (lf 3342691)))) (node (node (node (node (lf 4630618117) (lf 98965710602256) (lf 4630618117) (lf 4630618117)) (lf 99517413531813) (lf 12819325087) (lf 128108608413863)) (node (node (lf 918828891648401540) (lf 15771877406) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288703013) (lf 118211393151111) (lf 7584211053)) (node (node (lf 118207768879239) (lf 123158187999296) (lf 118207768879239) (lf 118207768879239)) (lf 92484965266054652776169490) (lf 16040730831) (lf 1139548161054703836)) (node (node (lf 8117414157133615939732) (lf 917611) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12685107355) (lf 105181121531399715726917660) (lf 3277107))) (node (node (node (lf 4764803079) (lf 92369177608216) (lf 4764803079) (lf 4764803079)) (lf 56628540153895) (lf 106115691323553) (lf 7584161893)) (node (node (lf 7674638256168252850312) (lf 16912449571) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218125) (lf 8560262142083443769540) (lf 2056439)) (node (node (lf 17593863929864) (lf 15302418532) (lf 17593863929864) (lf 17593863929864)) (lf 134702591025301) (lf 941365585509941392) (lf 1024065)) (node (lf 855771900802154638) (lf 35738221912093) (lf 12913153249393756454942) (lf 3162439))) (node (node (node (lf 22541666230281) (lf 86871887822876) (lf 22541666230281) (lf 22541666230281)) (lf 819750800968704134) (lf 1728707) (lf 1925227)) (node (node (lf 46730922074131) (lf 100067638165556) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 1925325) (lf 974951)) (node (node (lf 7969822190145161560200) (lf 15772221512) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015777091763) (lf 1108004270019068102) (lf 3178761)) (node (lf 106113677910173) (lf 139101174472885) (lf 6913040483) (lf 3342685))) (node (node (node (lf 110512261111941) (lf 10469900316) (lf 110512261111941) (lf 110512261111941)) (lf 8560118005452542083208) (lf 1026932878448541828) (lf 139104127590605)) (node (node (lf 86321931657349) (lf 13087719478) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783081) (lf 15906513101) (lf 13946297033705294348346)) (node (node (lf 981886983818403986) (lf 138552827412566) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288703145) (lf 8255152219) (lf 3227941)) (node (lf 7084274890716363292816) (lf 35738356211743) (lf 134705812644037) (lf 3211631))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 811043) (lf 106115691405495) (lf 9003056068993060733092)) (node (node (lf 7379382255801213173892) (lf 100066161770526) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 876589) (lf 56630687948871) (lf 1067481769849749676)) (node (node (lf 810733705035423890) (lf 125356540198966) (lf 810733705035423890) (lf 810733705035423890)) (lf 106114751766673) (lf 15906611405) (lf 2056379)) (node (node (lf 33537319477269) (lf 15033303136) (lf 33537319477269) (lf 33537319477269)) (lf 833265998702641304) (lf 1126020867820241050) (lf 3227943))) (node (node (node (lf 10000343173) (lf 109960827043856) (lf 10000343173) (lf 10000343173)) (lf 125905424130181) (lf 7084410014100092207262) (lf 9076870068535266164902)) (node (node (lf 113811198713999) (lf 12214255651) (lf 113811198713999) (lf 113811198713999)) (lf 7315234853) (lf 1646665) (lf 1007735)) (node (node (lf 100615985488007) (lf 12885819456) (lf 100615985488007) (lf 100615985488007)) (lf 12282388627) (lf 1712209) (lf 1139544861982818492)) (node (lf 52231030448159) (lf 16845856923) (lf 139103322218701) (lf 3309885))) (node (node (node (lf 11208351879) (lf 13087473688) (lf 11208351879) (lf 11208351879)) (lf 88859811084653856798556166) (lf 869299194305118384) (lf 7584161865)) (node (node (lf 10134659219) (lf 13087604776) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 8560262142083443753096) (lf 2056403)) (node (node (lf 119307817394327) (lf 1597547) (lf 119307817394327) (lf 119307817394327)) (lf 9002857885867424759956) (lf 14698569875) (lf 794689)) (node (lf 35736342749209) (lf 95507501207548606221221916) (lf 123709890961617) (lf 3162443))) (node (node (node (lf 79791760605864921497911300) (lf 105563585773596) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 57727112241189) (lf 46734143692805) (lf 1941739)) (node (node (lf 46731190542357) (lf 12080283700) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622121) (lf 1925339) (lf 7986667575)) (node (node (lf 87421711769747) (lf 15301640276) (lf 87421711769747) (lf 87421711769747)) (lf 9076653869361651925158) (lf 1108003719927611542) (lf 3178773)) (node (lf 123705863954577) (lf 139100905971885) (lf 59930162520133) (lf 3293535)))) (node (node (node (node (lf 1204359) (lf 3309947) (lf 1204359) (lf 1204359)) (lf 29139809902597) (lf 106115691372703) (lf 56631493189671)) (node (node (lf 86321394720901) (lf 109961766567966) (lf 86321394720901) (lf 86321394720901)) (lf 1433773) (lf 118211393167559) (lf 13503521126143666798638)) (node (node (lf 87421443301523) (lf 12214730806) (lf 87421443301523) (lf 87421443301523)) (lf 864788446778294416) (lf 1695823) (lf 68727731888189)) (node (node (lf 88521223397525) (lf 15772450916) (lf 88521223397525) (lf 88521223397525)) (lf 4228358203) (lf 51133398294557) (lf 3162411))) (node (node (node (lf 13221601413) (lf 9664552976) (lf 13221601413) (lf 13221601413)) (lf 125906229436549) (lf 35738356162593) (lf 7047274597)) (node (node (lf 26940249612297) (lf 688163) (lf 26940249612297) (lf 26940249612297)) (lf 11879686309) (lf 468414498119122952) (lf 811059)) (node (node (lf 6715326495144419672198) (lf 688195) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 33538661720085) (lf 101553901350691461298487312) (lf 137455464202430)) (node (lf 88521357615255) (lf 35738222026781) (lf 1008927827197264028) (lf 3326271))) (node (node (node (lf 13356032135) (lf 123155503644696) (lf 13356032135) (lf 13356032135)) (lf 127005338443943) (lf 869298094524989600) (lf 128108608659625)) (node (node (lf 12013723795) (lf 123156577386536) (lf 12013723795) (lf 12013723795)) (lf 7449600047) (lf 745551) (lf 1728691)) (node (node (lf 119307817394313) (lf 16913031292) (lf 119307817394313) (lf 119307817394313)) (lf 1499191) (lf 6174711828) (lf 3195139)) (node (lf 53328528777233) (lf 106115557187741) (lf 123709823844560) (lf 3293515))) (node (node (node (lf 110511187370119) (lf 10469670940) (lf 110511187370119) (lf 110511187370119)) (lf 468400752277372936) (lf 97926681079912863791333380) (lf 1941613)) (node (node (lf 46731190509573) (lf 126455917625396) (lf 46731190509573) (lf 46731190509573)) (lf 35737416605737) (lf 6241787981) (lf 16577781975)) (node (node (lf 120407060603027) (lf 917588) (lf 120407060603027) (lf 120407060603027)) (lf 9076653868811560468630) (lf 123709622395033) (lf 3162395)) (node (lf 123705863938201) (lf 9298023808194401697948) (lf 486445941139456068) (lf 3195235)))) (node (node (node (node (lf 1089541) (lf 85771570872336) (lf 1089541) (lf 1089541)) (lf 88253503491431971867082756) (lf 12953575583) (lf 4353927054535982366758)) (node (node (lf 112710479093893) (lf 125354929586206) (lf 112710479093893) (lf 112710479093893)) (lf 1925307) (lf 118210990497927) (lf 131407143362735)) (node (node (lf 100615985504407) (lf 109964048269376) (lf 100615985504407) (lf 100615985504407)) (lf 3557187603) (lf 7449862223) (lf 563017030879117372)) (node (node (lf 121506840682645) (lf 15772467302) (lf 121506840682645) (lf 121506840682645)) (lf 8254906427) (lf 68725718556749) (lf 3309867))) (node (node (node (lf 7231862348606289805445) (lf 85772107743256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239724216359) (lf 106115691421873) (lf 7047274569)) (node (node (lf 7674566190327676371080) (lf 15435874339) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11611185293) (lf 128107132035271) (lf 2007267)) (node (node (lf 2147688468) (lf 15033172035) (lf 2147688468) (lf 2147688468)) (lf 32988905898004) (lf 114912724066449) (lf 137455464202430)) (node (lf 720663361889681550) (lf 35738221977645) (lf 53332690001951) (lf 3260741))) (node (node (node (lf 40134925950983) (lf 15771828248) (lf 40134925950983) (lf 40134925950983)) (lf 127005875364007) (lf 811075) (lf 128108541542568)) (node (node (lf 7748434236364146507923) (lf 15771959336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702671) (lf 1695949) (lf 16443547829)) (node (node (lf 7969822190145161576596) (lf 125357748158536) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 64875347238962) (lf 7919616087) (lf 3293443)) (node (lf 87046201075363972919820312) (lf 139100906021021) (lf 123709555343520) (lf 3244381))) (node (node (node (lf 110510650499205) (lf 126454307012636) (lf 110510650499205) (lf 110510650499205)) (lf 6789194545579406164104) (lf 125907840311429) (lf 68726792429613)) (node (node (lf 86321931657363) (lf 138550545711156) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446953) (lf 7315628109) (lf 8389615707)) (node (node (lf 837756402579759250) (lf 126458199326806) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719529) (lf 123159866572952) (lf 3326241)) (node (lf 123705863905425) (lf 1564735) (lf 130307497681061) (lf 3178861)))) (node (node (node (node (lf 2483200005) (lf 100065222246416) (lf 2483200005) (lf 2483200005)) (lf 95119098552453) (lf 105015642808479) (lf 131407143297191)) (node (node (lf 17043571204103) (lf 10604118046) (lf 17043571204103) (lf 17043571204103)) (lf 4094042157) (lf 127007486173319) (lf 7584211025)) (node (node (lf 118209782161559) (lf 125357211287616) (lf 118209782161559) (lf 118209782161559)) (lf 12282405043) (lf 14027448463) (lf 1139548161054703804)) (node (node (lf 8117414155484147122316) (lf 1925232) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16845873339) (lf 105181121517887267174711324) (lf 3309875))) (node (node (node (lf 4765048839) (lf 98966247473176) (lf 4765048839) (lf 4765048839)) (lf 56627600613383) (lf 106115557171377) (lf 62129454227497)) (node (node (lf 7674638256168252833928) (lf 98967321215016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488437388) (lf 7969930299079227113608) (lf 2023651)) (node (node (lf 88520954929301) (lf 15435874371) (lf 88520954929301) (lf 88520954929301)) (lf 103915996881045) (lf 1008921229322158224) (lf 8389533793)) (node (lf 1318945) (lf 33538661785629) (lf 1843297) (lf 3211591))) (node (node (node (lf 40133852274697) (lf 10469269532) (lf 40133852274697) (lf 40133852274697)) (lf 1035923583082487942) (lf 1859779) (lf 893035)) (node (node (lf 29139004465171) (lf 105565196386356) (lf 29139004465171) (lf 29139004465171)) (lf 12819226767) (lf 1695939) (lf 974935)) (node (node (lf 17044376608787) (lf 13422690376) (lf 17044376608787) (lf 17044376608787)) (lf 105015777091751) (lf 972895731106496662) (lf 3227913)) (node (lf 123705863954589) (lf 106115557073053) (lf 106993846205060452603936802) (lf 3162463))) (node (node (node (lf 92919001391241) (lf 138548935098396) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123400) (lf 1630279) (lf 139104127590573)) (node (node (lf 99516339658901) (lf 109963377180726) (lf 99516339658901) (lf 99516339658901)) (lf 97318524493969) (lf 14027432077) (lf 2072827)) (node (node (lf 981886983952621714) (lf 125359358771296) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288703129) (lf 8255168603) (lf 3260709)) (node (lf 8264866511433774596240) (lf 35738356146207) (lf 128108474179749) (lf 3244399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243a37ec6650df9 0xdb24d3c9090c6a 0xd321b2c3650d86 0xda21a1c3430d76) (w 0x88c1a1436d863e 0x105414c49a98206 0x1ad439149ab8816 0x3ac19947238e4e)) (q (w 0xdfc1a347278626 0x1bac2ae49ad87b6 0x181435b860a935f 0x2a617180a88c0b) (w 0x182e36186cd0c45 0x26c636086c70e59 0x3260c780c902ed 0x66c0d0839d02fd))) (q (q (w 0x26d618983569367 0x15624dbc6eb0ac1 0x1b042b249b98dce 0x1596247855f8abe) (w 0x22823c4c8030f11 0x26ee4c4892903d2 0x26f61c0837f1185 0x104e20484130531)) (q (w 0x1c824dfc5dd0c21 0x78c44a49c18dfe 0xf744e049c383f2 0xf7436a89c0938b) (w 0x1bfc1f38720938f 0x25942b789509393 0x25542b689729397 0x15ac2b78952939b)))) (q (q (q (w 0x125c02849cd939a 0x274620b8730939f 0x274e376842306d1 0x230c48b8653123d) (w 0x230c1bd88f893ab 0xde41c188c093af 0xddc42149d793ae 0x27664eb8841107a)) (q (w 0x210a4edc4950ac5 0x27764de883d06fa 0x277e48b856f1239 0x2786447856f1129) (w 0xa624f1c6ff0e3d 0x279610e8225131e 0x25fa4f3c4970abd 0x7b442e49e98c5e))) (q (q (w 0x27b6361834693d7 0x26aa4f7c3030531 0x15bc43949f192da 0xc4c19a49f390da) (w 0x237c1c188be93eb 0x1b5447349f7937a 0x1e5c3f487ce93f3 0xdaa4fdc28d09aa)) (q (w 0x8741a149fd84a2 0x28061ee872093ff 0x105c2264a038daa 0x1bb41b44a0583c6) (w 0x28261288364940f 0x26ac2234a0b881e 0x1122506c3dd043a 0x1abc2f94a0f8822))))) (q (q (q (q (w 0xfa436a87209423 0x285638182989427 0x285e45f837b11b9 0x285c1c083751181) (w 0x21841bd8864942f 0x130c27c84c49433 0x287615782989437 0x287e2b186b90e41)) (q (w 0x288642c863d10a1 0x52511c6ff1425 0x1bc43134a25864e 0xfa41a34a2784a6) (w 0x28ae20d82989453 0x28b647581f911bd 0x28be4b281f91231 0x28c64b981f91235))) (q (q (w 0x28ce0f781ed1239 0x28d60f781db1129 0xdaa51bc66f0e45 0x161a51cc6c10d9e) (w 0x1bb41b54a3b8e02 0x1e5e3cb828c947b 0x174a51fc1e50bad 0x95413f4a418b02)) (q (w 0x16ac5094a438ca2 0x1264512836a948b 0x1c72512c2530de2 0x5bc2c34a478d76) (w 0x1d1442c4a498a8e 0xc0c10e82809497 0x22364468014949b 0x28a2527c6f306d5)))) (q (q (q (w 0x113a514c31f0daa 0x572528c1ed07c6 0x1bfc3964a5381fa 0x2056030881494ab) (w 0x1c3c988070ea1 0x181c15c868894af 0xae41404a598c02 0xa6252dc6890566)) (q (w 0x1cda52ec3d507ce 0xc4c1984a5f8d92 0x298e40387ca94c3 0x180a532c67d0c01) (w 0xeac1a34a678cfa 0x29ae189835494d3 0x29b61eb83eb0531 0x1b423acc75b0eb1))) (q (q (w 0xad414c475b8e0a 0xdb41a483470832 0xc943684a6f863e 0x29ce108826a94e3) (w 0x1b4253ac3250531 0x3c42a74a778e02 0x17ca53dc59514f3 0x112253ec2110c8a)) (q (w 0x119448b4a7f880e 0x1b9c4da4a81923e 0xb4c139825c9507 0x2a16383829884e7) (w 0x113c22683df0825 0x11942a64a8783ba 0x2a2e07388629513 0x1a546c1dd0891)))))) (q (q (q (q (q (w 0x111a3a8c7530ea2 0x23b23a9c2db05a6 0x23fa547c8e508ca 0xda2548c90708ca) (w 0x11ea549c25714ea 0xc7c1a2447b806a 0xe8e1d186d0952b 0x27d254bc24f0531)) (q (w 0x295c1464a9981d6 0x2a6e1158a9494af 0x2a7610484610c0d 0xa32295c52b0959) (w 0x1abc1aa47938f26 0x1f2e3e584d4953f 0xa62550c3cd0531 0x219c551c3e507a6))) (q (q (w 0x5ac2c34aa5924a 0x39c4364aa78e0a 0x2aae073887c9553 0xcd2556c2b5068d) (w 0x3ac5454aaf81d6 0xcae069832a9517 0x206a558c3110695 0x180a559c06300be)) (q (w 0x1d2c0034ab58cfe 0x59c0dc474b8e9a 0x1d362ca854e8373 0x2a1255bc4110e5d) (w 0x8145574a858cda 0x181c48f4ab98402 0x4da55dc2090422 0xff41ad4abd81b2)))) (q (q (q (w 0x1bfc3974abf8dce 0xd6c35483529583 0xfc21adc3f706a7 0x1dba1cfc2bb073e) (w 0x94c46146a99012 0x3c4199476f91f2 0x153a562c3c31587 0xe943684ac781b2)) (q (w 0x2140ae43a7874e 0x2b2e1e188669593 0xfc2550c3d91541 0xa441fa4acd856a) (w 0x1abc2f843ef87de 0xc0455043f5866a 0x412567c44d0892 0x19fc4d54ad1818e))) (q (q (w 0x1bfc1ee871f0892 0x113c18389aa95a7 0x1b343044ad58892 0x1b24157834495af) (w 0x153a56cc2b30e3e 0x58c4fd4adb8b36 0x24c0d0416182c2 0x2b7634a829882c7)) (q (w 0x112416c82b10615 0xf3c14c4adf889a 0x2b8622684490562 0x1542571c5430ab9) (w 0xabc1a14ae588ca 0x10443984ae7889e 0x209a575c6f315d3 0x2a82576c06300ba))))) (q (q (q (q (w 0xa62577c3dd1346 0x1542578c3cf07be 0x8cc1a24af39502 0x113a57ac2910642) (w 0x13c1b54af783e6 0x17843114af9809a 0x2bf616d825e95f7 0x2bf257fc04302b5)) (q (w 0x158c1b5836915f2 0x10345784afd823e 0x1c5a580c44d089e 0x14d42ec4b038d3a) (w 0x2a3c2a84b058b4e 0x46c12f4b07894e 0x2c261b3836905a6 0x2212529c07b14a5))) (q (q (w 0x9c0ab4b0b882e 0xe6c5664b0d82b6 0xd0a566c349068e 0x14b42594b0f81fe) (w 0x2c46169844c8a5b 0x113a589c6c9068d 0x141c2e486870566 0xd9a58ac71f0e42)) (q (w 0x5a41d44b1784ae 0x1bb420883669633 0x2c760b4819c9637 0x97258fc6ed06d9) (w 0x2c8616d83630096 0x2872591c4830ab1 0xd341908a1d85aa 0x155a1a6c44f068e)))) (q (q (q (w 0xac3034b258dbe 0x18a4362872e964f 0x1b341a24b298dd2 0x1ba43124b2b8d6e) (w 0x1adc3668348965b 0x2cc616c872e965f 0x1762599c9ab089a 0x1d640034b3589fa)) (q (w 0xeac1fb84488eb3 0x10345888366966f 0x192432189909623 0x2cee12d836a9673) (w 0xd22515c4211455 0xd9a59ec6d7045e 0x10843978b3f85ba 0xdaa5a0c6ed0dfe))) (q (q (w 0xb6e18f836d05b6 0x17743094b438532 0x2c5e3788b16968b 0xd225a3c6f106d9) (w 0x240994aad955a 0xb4c1b24b498016 0x2d36515836c9697 0x120c5a7c5dd0c29)) (q (w 0x2d4e2cd854c96a3 0x2d425a6c6ed1699 0x104458f4b518dc6 0xc7c5a08a5c963f) (w 0x20d417c89a49683 0x20a417c896e96ab 0x7a4209844c96af 0x3c004810496b3))))))) (q (q (q (q (q (q (w 0xf841e8829896b7 0x2d7e0788ada96bb 0xfce147829307e5 0x2d865ae82d91581) (w 0x2d2e2068b4b0899 0x1cc25b1c2b30c05 0x2d9e1ab8b6587ee 0x1ed25b4c6ad0dea)) (q (w 0x1ed623784d514c6 0x1cf4531c7451349 0x192c324895e96d7 0xc7c08b89d296db) (w 0x2dc6362860896df 0x2a1414c841d0e61 0x1b24333871e96e7 0xf742248347069a))) (q (q (w 0x1ccc35e8734869b 0x21f456d89a48e67 0x258423289928e6b 0xb415b823296eb) (w 0x2a629180a896ef 0x129234dc6690d35 0x117c2f144a588b6 0x128e22d84a28bc7)) (q (w 0x11f22a4c45d0a91 0x116423c447d88b2 0x15962b4856488f3 0x1a22343c6670d0d) (w 0x199c34246898cce 0x11ee22c847a8d0b 0xe7a195c3a50655 0xdc458f439f8e32)))) (q (q (q (w 0x2c7e1ba8b6e874b 0x19ea4d6c0ff1359 0x197c33c467b8cbe 0x91610182448cf3) (w 0x91a124c2030491 0x81418e42478406 0x11be229846e863b 0x122a246c4550919)) (q (w 0x80410b448b88aa 0x1a3e330868e842f 0x177a348c6610d21 0x80410c45df8cc6) (w 0x86e100821a8433 0x279a4e4c6d51391 0x49c5054b6f8ad2 0x290e0388a429417))) (q (q (w 0x299a526c37d1499 0x1b4c55a4a678da6 0x2d463188b50956b 0x2a4a56cc3e715b1) (w 0x199c52d4a938de2 0x289622d8a2494b7 0x2da25bcc6e30c2d 0xb6c53746a78d4e)) (q (w 0x2b4e3698ad294df 0x1a591c6e31645 0x1d3c00347578eae 0x1e3aa80068e9f) (w 0xa323aac78f0519 0x1e54146478f8f22 0x1e463ce831c851b 0xc723cac79f0639))))) (q (q (q (q (w 0x1f1c26a431d8f36 0x1e763e484d48f37 0x13523cfc7cd09a9 0x1f4426a47c78f9e) (w 0x1f263f885de89ab 0x177a3e6c7f50bbd 0x1fcc2ef47cf8fde 0x177e3f685de8fa3)) (q (w 0x1bf23f6c80d0df9 0x203c37e47ef9022 0x1ef640487bc8dfb 0x1d523efc8090fbd) (w 0x202418e47559012 0x1e6e404879a863b 0x1da22efc8090bbd 0x202c3bd47699016))) (q (q (w 0x1d3e405874e8ef7 0x1e723c7c80b0f1d 0x202c3e7479d9016 0x1d7e403875e8f9f) (w 0x1df23b5c8070ed5 0x201c3c3477d900e 0x1f0640387c08f0f 0x1dfa3e4c8070f91)) (q (w 0x200c400477f9006 0x1ede40187b68fe3 0x1a3e1c8030f85 0x200c14640079006) (w 0x1e7e401879e851b 0x1ee23b6c7e90ed9 0x1fa43ed47b98fd2 0x1f9e3f487e68fb7)))) (q (q (q (w 0x1f1a3abc7e90ead 0x1ec43d747c78fd2 0x1e0e3d887828f5f 0x1e323b8c7b10ee1) (w 0x1ec43b0478d8f62 0x1dde3d887768ec3 0x5226fc4df0029 0x116400a445d88ba)) (q (w 0x1ec6455801488b3 0x523f4c9470029 0x116c00a445188a2 0x117e22f801488b7) (w 0x5226cc4d90029 0x231c00a44e589ca 0x1fd649e80148fe7 0x52400c92d0029))) (q (q (w 0x245400a48039262 0x20264a78014900f 0x52405c94b0029 0x23f400a480d926a) (w 0x20464a08014901f 0x52423c8470029 0x238c00a48ab9272 0x20964128014918f)) (q (w 0x13a200ac86b0029 0x3427440138026 0x4600884e8801b 0x1f32274c3771415) (w 0x81c3e847cd840e 0x177e10385de8fa3 0x1f223e7c2070f9d 0x1b5456c47c9840e)))))) (q (q (q (q (q (w 0x238e549836490d7 0x283247ec43716c1 0x1bcc57e491586fa 0xfd610883f4925b) (w 0x24c608d8111100d 0xcc249ac2110be9 0x21fa49cc2111422 0xd5a49ec3b90776)) (q (w 0x1bc4312494187fa 0x1c824a5c253128f 0xd1a4a7c6870576 0x1b243838aad07e2) (w 0x282e189833287e3 0x283611283230691 0x1542508ca2b140d 0x120c4774a9381e2))) (q (q (w 0xb842134ad991ca 0x2bf637f8a550e62 0x2d862dd85b90f8d 0x23d448783131281) (w 0xc7c111834896d3 0x18f44764b7b8daa 0x18f44874b7d91ea 0x191c4ab4b7f920e)) (q (w 0x18f44d24b818c7a 0x1ad41f84b839326 0x259c31e896e87e3 0x18bc31e8998970b) (w 0x253e4a7871c970f 0x11325c4c05d04e1 0x23f65ae88fd082a 0x11225c5c40d0899)))) (q (q (q (w 0xc441ab48fd91fa 0x2e3e0188344971b 0xb5414c8af50642 0xd34227844910d6) (w 0xd0c5bb81a095eb 0x2e4e07385529723 0x2e5628382b90d0d 0x1b0c38f8721068a)) (q (w 0xacc50a4b978d7a 0x295a50ac7230e42 0x1cc25ccc239047e 0x1b5457a4b9b8dfe) (w 0xae41194af587ba 0x1b241a283470062 0xa625cec7230e42 0x184a180c3070602))) (q (q (w 0x8f45a24b9f847a 0x2e8e1908b189743 0x2e9622583010e06 0x9aa52bc31914ad) (w 0xc025d3c2030402 0x153a5d4c81f121a 0xc6c1ab4bab81ce 0x4ac2078368975b)) (q (w 0x2ebe379831f06e2 0x4da5d8c0d90aa1 0x1bac5cd4bb3837e 0x2ede2c48a36976b) (w 0x2ee62088417110d 0x2a525ddc0dd026d 0x141c3434bbd86e2 0x364104834a977f))))) (q (q (q (q (w 0x2f0e38187209783 0x18525e2c4171769 0x123c4d74bc7847a 0x4400988069793) (w 0x11942594bcb801a 0x8ec1ac4bcd80c6 0x23c03b80be979f 0x2f4e2c4854e97a3)) (q (w 0xda25eac4170895 0x4ac4444bd786e2 0x2f6e09489e697b3 0x25345eec6710bdd) (w 0x2f7e22984571276 0x1eb25f0c7a1078d 0x1eb61c78405051a 0x1ac25f1c3f70895))) (q (q (w 0x1d5c3c04be58632 0x114c2a64be78436 0xd2c18f838897d3 0x7745ea4beb8686) (w 0x2fb65e2888e97ab 0x197c3cd87f70cf5 0xbec3aa87988fef 0xc7c1b8834685f7)) (q (w 0x2fbe2118b9a8f33 0x1ac4558c2091561 0x198c2f84bf18be2 0xb14161835297e7) (w 0x2fde234854c97eb 0x13525fcc5dd0be1 0x2bbc1a14bfb97ee 0x2ffe28b861097fb)))) (q (q (q (w 0x30061ee83db10fd 0x300e36a83dd0f31 0x1ab436a83dd17e1 0x1cec4b84bf18d5e) (w 0x301e1fb8354980b 0x30265da8417113d 0x17ba605c3970809 0xf744f14c0d8bba)) (q (w 0xf7454a4c0f8daa 0x17d2608c3710daa 0x167a609c4f109ee 0x1d443ec80dd01b6) (w 0x248a06dc7cb0f3e 0x17ba2cfc9a1138e 0x30041a14c158d5e 0x13dc2f74c1786e2))) (q (q (w 0x25344e389129833 0xebe1d7818a9837 0x12c25a7c6dd169d 0x197c5f94c1d80c6) (w 0x2f5e18f8bd697e7 0x4f260fc03508b1 0x15409d4c2180c6 0x30961f489c09847)) (q (w 0x1fd2613c01f04d9 0x1fd600680130022 0x2f5a614c6dd1689 0x1d0c4b74bd78de6) (w 0x30b651189289857 0x7740bf4c2f90ce 0x30c6095836e82ff 0x15325e5c9251795)))))))) (q (q (q (q (q (q (q (w 0x1cec4944c3389da 0x198c2f74c358e8e 0x2fc41ab4c378cbe 0x278c5cd866f07ee) (w 0x278a5f8c3dd0dd6 0xc441a34c398a0e 0x1d0c3a389269877 0x8cc15c89e2987b)) (q (w 0xf746088c030062 0x98c48789a50daa 0x302660489a48467 0x3644d286d517e1) (w 0x1cec11986e1026e 0x249a119c743187a 0x8cc0ea8bf18e86 0x1d0c39d8c08987b))) (q (q (w 0x8ce61e82330392 0x2642604c01308b5 0x159a119c7430466 0x8ca61ec7371642) (w 0xbbc3cb42339672 0x1b845d042e785ce 0x34008880c987f 0x25ea620c9790026)) (q (w 0x9b2119c2330e86 0x145430a4c43847a 0x1b942ee86331742 0x1340974515847a) (w 0x4460f4ba18aba 0x311e0738136988b 0x3126334866d0e59 0x1cca625c6c90691)))) (q (q (q (w 0x1892626c9ab0d2a 0x3022627c5670d96 0x2f1a604c48f092e 0x444054c518dca) (w 0x131a629c99f0026 0x130a62ac53708e6 0x97250dca1b08fa 0x976312862105ba)) (q (w 0x178a62ac07718a9 0xac25e45e38cd6 0x11f425e466b898a 0x2e3e5c7834698af) (w 0x295462cc2e10d35 0x2e844db4c5b976a 0x11cc29b84be9743 0x4b42af453780ee))) (q (q (w 0x151422e4c5d892e 0x3186073887098bf 0x2b6a246c7c50919 0x8141ac4c6381ce) (w 0x2fa44974c658406 0x1ac03a880698cf 0x92c210836680d7 0x114c256892a98d3)) (q (w 0x9405d4c6b88aa 0x92c1b34025817a 0x85e15382168177 0x154a636c3fd06a5) (w 0x1522637c46d01d2 0x3fc1a34c7181a2 0x31d629885d698e7 0x31de03d810102b9))))) (q (q (q (q (w 0x2b9e4d583d915cd 0x23f21a6c6d50699 0x2cea47ec4110dda 0x2d2c5704b3b8de2) (w 0x11942574ae18822 0x158263dc48318f3 0x1fca63ec56b0232 0x56263fc013001a)) (q (w 0x1582021c36b0086 0x18f446c4c81823e 0x1cc0ae4c8391a2 0xf7c5998af0990b) (w 0x321e037845c9667 0x322618f8aad1699 0x2c92645c2d90615 0x1040ae4c8d8b6e))) (q (q (w 0x2cbc3034c8f82ae 0x1d2c3d9846e9923 0x2a605487369927 0x2a264ac41106d1) (w 0x191c46c40a98d92 0x2cfe1708b3e992f 0x326609081270fe5 0x155a64dc0fb0fe5)) (q (w 0x10445cd4c9d8dc6 0x2e4a650c6ed193f 0x297c58d4b9388ca 0x97a52fc2570d2a) (w 0x3ac2a74ca38096 0x1ccc16c8af0994b 0x2a1c0ee84170892 0x1cc459f8a84994f)))) (q (q (q (w 0x236a654ca2b0e66 0x17c2964cab938e 0x1c0c15c8b428a5b 0x2a5439087230d7a) (w 0x2a542038a1c9687 0xd9402381bc995b 0x2a6e1f28a9a808f 0x17c2657c1031679)) (q (w 0x326a658c5dd0c5a 0x90452b4c9b8206 0x295e1a98357175a 0xd52659c57b0a9d) (w 0x208a65ac203040a 0x1562411c13b00be 0x32e636f8cb788aa 0x32ee49d863d17bd))) (q (q (w 0x114c65ec0eb0aa1 0x11241d08a1c997f 0x1b841ab4a1d889e 0x164c5f44cc18626) (w 0x331607281369987 0x154e07385950aa5 0x24ba663c6e7196d 0x27041f1886914f6)) (q (w 0x2382664c94d0b02 0x16042c28cc91402 0x114c2a84a01929a 0x25434387229993) (w 0x5bc1f181a108a2 0x364078886903da 0x1b5449788e11992 0x136c4a68a010da6)))))) (q (q (q (q (q (w 0x330c4974a018b02 0x2522500ca011993 0x11542568ccb8c8e 0x149c2b7892b08a6) (w 0x7e42c085d50ba6 0x4da500ca01126e 0x2b5c1a54ccd8382 0xb401786d70d12)) (q (w 0x11440d08cbb012a 0x5bc1ed81f3148a 0x154406c80e710d2 0x161426d84531292) (w 0x24ba04ac92f0b02 0x23840b7c453197a 0x2565008845012a 0x114c22a86470a55))) (q (q (w 0x161637586a68a57 0x28040b7c16f1089 0x33244e3894c9403 0x24dc2c08a0111c2) (w 0x1d144a44095812a 0x25604a8a019226 0x24da56bc63718d5 0x12443104ccf9992)) (q (w 0x17ca668c6e90d26 0x8941a14cd38c86 0x1d1c4894cd58702 0x25e04b89b299af) (w 0x26ce0f781e502f1 0x231266cc5310ba1 0x14c03c84af0c96 0x319a66dc45308aa)))) (q (q (q (w 0x3342b04cdd8b12 0x1bac2eb89b301aa 0xcca66fccc71266 0xc4c670c0f10772) (w 0x339623a84be99c7 0x5f2506c6d71419 0x24aa673c39d07b6 0x78c0bc4cdb99b6)) (q (w 0x192c2574ce983da 0x33b6229845519d7 0x115c229821119a5 0x12542f0825c99df) (w 0x24ac49f893b0dde 0x18ac32586390c86 0xf8c3914cf1918a 0x24dc295894899e7))) (q (q (w 0x32dc499452b8ad6 0x32da67ac56d196f 0x1b8467a892b0a56 0x32de04281588a57) (w 0x1144674807b02b9 0x21a42ca8c6699eb 0x24bc0fc81ed126e 0x114467a8cda99ef)) (q (w 0x336e0ab815d019a 0x2f1a4edc6ef13b5 0x1c825e3c45708aa 0x253443486d307c6) (w 0x174c49b8cc314f6 0x33bc358893b0dea 0xe0c47088c50626 0x1b8422b8cdb06fe))))) (q (q (q (q (w 0x337467b892f0a56 0x2ec450088fb012a 0xd0a66dc453125e 0xbf45ac4a1d943a) (w 0xf6c1ec8aa102f6 0x5ee4a28a1d073a 0x33be112837d0685 0x24fa67ac06319d9)) (q (w 0x11d45e386070c9a 0x33d4499892b19e2 0x231447d86e11972 0x33e42ac823299f3) (w 0x5f42288a45126e 0x1b341908323118a 0xd0c1a5837d0d92 0x336c42286e108aa))) (q (q (w 0xf7436a88fb012a 0x33ee66988c499f3 0x115c22984510446 0xdf467d4cfd8412) (w 0x24ec67e80d3068e 0xf7436a845708a6 0x126c12e4cfb8412 0x2f1c499893f0dde)) (q (w 0x252400986490ab2 0x115433e85fb0bee 0x231447d86e1128a 0x33bc117845113c6) (w 0x1b541ee8cf919f6 0x313414c45f7812a 0x24fc2f086ef074e 0x1b844a28cf1178e)))) (q (q (q (w 0x24ca1d3c8c511f6 0x3541d385fb9972 0x8bc115822508a2 0x114c66944518dae) (w 0x311c4344bc788ae 0x24dc0bd81bf03e6 0x23141be892f1986 0x824228893b178e)) (q (w 0x253404a8cdb108a 0x2f7c4a4417b8bee 0xdf4462864308a3 0x2f1e49d8ce70686) (w 0x2f7e49d862f08a1 0x24fc4ed8569199d 0x11425efc94d17be 0x17ea228c93b0c82))) (q (q (w 0x334228892b17be 0xd2a228cbc701aa 0x24ee367854519ce 0xd2c18885850d61) (w 0x1b5c370845719ce 0x2542fb817b08a2 0xf641d3458591f6 0x34c1a4834b06fa)) (q (w 0x114436b893b0b0a 0x17ec04a85f702f6 0x3642a8892e812b 0x256229809501a7) (w 0x2544708cdb02dd 0x5be3358c56812b 0x1b4c37f83e10e3d 0x1cf4489417b8cfe))))))) (q (q (q (q (q (q (w 0x291204ac94d012a 0x39c2a843a78dfe 0x1616229892f08a3 0x21142298553125d) (w 0x17de2d589c08aa7 0x39c2c48c2510d1 0x238436a855118ce 0x21144978453197e)) (q (w 0x25604a8cdb1277 0x11225e3c5330bad 0x1fc0a94bdf83f2 0x7cc2ea407f83c2) (w 0x1574026856083c3 0x315e24e855e989b 0x169c0bc80110252 0x159a667c00f0b56))) (q (q (w 0x77c2e94cd38252 0x339e02f813a99b7 0x31663968c590e61 0x1ac2664ccc91299) (w 0x11450f4cf18626 0x14ac434815507c6 0x33dc2c4859501b2 0x253437f8be90aa2)) (q (w 0x1bac08e84531986 0x23ec04a8cd7125e 0x330e6638932943f 0x21a250fc8fb143e) (w 0x284a2a9ca1f0aa6 0x24bc65f88e119ba 0x287c42286ff0aa6 0x332c63545539992)))) (q (q (q (w 0x178412a8b2c943f 0x16144344c6b8932 0x33262c189b68b0b 0x1c8a665c5851089) (w 0x333c2e94cd7966a 0x15ac00789451366 0x333e0fc85d29367 0x15ac08e8cc91365)) (q (w 0x25465c89331276 0x253249dc553126e 0x2b5c49f49b38e7a 0x157c2e884a10a4e) (w 0x149c50f493f9256 0x24ec4d94a1f9256 0x2b5e08e8cc29367 0x14c0368ced1189))) (q (q (w 0x114c06981549993 0x33240fc8ad70a56 0x337c298801081a7 0x251452085d30b52) (w 0x34c495856f03f2 0x5541bf810a8a57 0x15bc2958ad702b6 0x7e4069892b00de)) (q (w 0x222a069c009001e 0x24cc09b81290382 0x21144978cb901ce 0x24dc4d9891301a6) (w 0x21a447d80950aa6 0x14ac4f385fa8a57 0x2dbc499452b812a 0x11c425f4ad79972))))) (q (q (q (q (w 0x162466c80110a6a 0x25144a48cbb0a9a 0x29040f9892f08a6 0x2b5c020804d03e6) (w 0x24ec4d989130a56 0x14ae04a8553126e 0x24cc0948cdd127d 0x1742499c1e91972)) (q (w 0x208a2c0c581143e 0x5e40e0858103f6 0x5e6445892b10d2 0x7cc50f8cdd0bb1) (w 0x3c295893302f2 0x26cc48980d3108a 0x23ec04a8553126e 0x14ae1ed8cee82f3))) (q (q (w 0x154465d88e101b2 0x23144978949197e 0x2114495845319ea 0x16042b485fa8b03) (w 0x244c06981791996 0x154c49b893b1366 0x67204ac8fb012a 0x2532069c1f307b6)) (q (w 0x32fc470873d1446 0x5e62c28cdd125e 0x39c47080d310d1 0x154465f858901b2) (w 0x254497845318ce 0x330a04ac1791226 0x23ec04a88450ad6 0x5e608e8c56812b)))) (q (q (q (w 0x1a222a9c11d13cd 0x1ce460d4581857a 0x161666e89490e8a 0x17622fdc5e10c0d) (w 0x7bc2e948238b52 0x15442c480f110d2 0x114c65f884518ce 0x2542c2892f11c2)) (q (w 0x16163828586812b 0x1a22445c51d0e65 0xeec19848fb8576 0x24ae2a289da8777) (w 0x1572499c7431291 0x3fc0ce493b894a 0x24cc49b493f83da 0x150c2b04095812a))) (q (q (w 0x26ce2a289b69267 0x23f24f3c25304f9 0x1ce4489894d03f2 0x253604a89450e8a) (w 0x10a50fc06f02b5 0x253449b40438236 0x1b7c2ac494d8e86 0x25364a689489483)) (q (w 0x253256bc6f306dd 0x2536500809506f2 0x108c4e986c90e61 0x306e20883649403) (w 0x56262bc25306d5 0x1c8a015c02b0066 0x1b5c1a44c678736 0x2140ad4cbb863e)))))) (q (q (q (q (q (w 0xade15b82309987 0x21a2664c373068d 0x3ac09b486987b6 0x3400988029997) (w 0x2e8a66cc96d0022 0x128462f441d883a 0x2e8e377855f0ac2 0x317e11283210689)) (q (w 0xd9a4f7c2fd13dd 0x1ba43104cdd8de2 0x13dc2bd84d499bf 0x29c63788a7099db) (w 0x237a313c6e90c4d 0x39c07588671426 0xd601a823099eb 0x252a67bc3e910cd))) (q (q (w 0x3cc3ac4cf98bc2 0x4c4234cfb81c6 0x33f642b800d0022 0x28ee2d085431475) (w 0x33fe36386c10e61 0x340629885350021 0x340e31b86471331 0x1c7415d839b0531)) (q (w 0x3ac4b74d058e42 0x267c0068c529a0f 0x34260e08cc498a7 0x157a685c6eb15c5) (w 0x1822686c11f0ad6 0x314c11684770d02 0x343e35a8705150a 0x86267cc64f19f1)))) (q (q (q (w 0x1e4c3ab877d179e 0x148c34d4bcf8f2e 0x1b245884d1185c6 0x10442248af11666) (w 0x1562599c6ed06f2 0x9da689c359007e 0x103405d4d158562 0x27f609689fc9a2f)) (q (w 0x34665d382f71175 0x17ca68dc2510f61 0x3476103820108ca 0x22f268fc7391175) (w 0x3462690cd1f1942 0x348669088a90c56 0x22e41128b410689 0x347c45e86d5063e))) (q (q (w 0x2d044f14d2386e6 0x347c45e86d51172 0x348c45a85f10cde 0xdcc31582070402) (w 0x2dea690cd211146 0x1ec2691c3730202 0x22a2692c11b0222 0x92c5508d278e7a)) (q (w 0x348c1a1827d117a 0x3494080822300f2 0x34a61b98d211172 0x2a84693cd271179) (w 0x22e41a483430daa 0x1bb418f8d2905b6 0x8745a64d2b86e6 0xdcc69488b91a56))))) (q (q (q (q (w 0x3e408087b09a57 0x34a41b582511a56 0x34a61b9831f0dda 0x89414c85e30745) (w 0xd0645c8341043a 0x22f439e83a51151 0x14c09e43a38daa 0xac44548281039a)) (q (w 0xa641d183451542 0x3ec42f83410836 0x20ec69088b90196 0xdb416d80d91a52) (w 0xdcc18f836b04a6 0xac41d18b8e8683 0x9c140841b0532 0x9441a087b10446))) (q (q (w 0x22e41b582db06da 0xd061b98d21063e 0xe8e111802704f9 0x10413e821d1455) (w 0x22e41b183a30f62 0xe8e06383731a42 0x4da2f1c73d1179 0x347c45e4d2b839a)) (q (w 0x34ac4548c111a5b 0x1ec4111810310be 0x31c1d183670096 0x20ec1b9831f0682) (w 0xd0637680d91a52 0x22f45518c6310bd 0x88c5bd88af0686 0x484093824b0f62)))) (q (q (q (w 0x1bb44e9842306ce 0x20ec1b9831f1172 0x22ba1d1c3411a52 0x2a8c42f813701ce) (w 0xe8c44081c71172 0x4c2697cd291076 0xea4698c251019a 0x2d34515829906ce)) (q (w 0xd1c1a186b5043a 0xdcc18f88b91a5e 0xe8c37685550682 0xc7c3768c691a52) (w 0x88c13c43a386e6 0xd9c09282d50f62 0x27f4690824b05b6 0x31a618f86f306e6))) (q (q (w 0x2a8c09b80e710bd 0x71c11188af0686 0x4ac09288810f62 0x27f4694883b1172) (w 0x31a418f86f306e6 0x22061a083a31162 0xdcc1a08b7b0bc5 0x2ab436a85e296f7)) (q (w 0x151406b83a10532 0x22041b68b7b0f62 0x22c437989fd18d2 0xdcc18f88b90746) (w 0x33468d40d78682 0x101c1d4836d06ce 0x1ad4111821d0532 0x2a841a383430d66))))))))) (q (q (q (q (q (q (q (q (w 0xd041b9831f1172 0x2c6a1a0c0d71152 0x35c45483410496 0x1cca06bc31f06e6) (w 0x1bb418f8421167e 0xe8612b8afa8683 0x34641d1c6491175 0xdc445480d71146)) (q (w 0x2a1436840d78682 0x12545a788b68683 0x349a2f1c20308fe 0x35c45c8aa114ba) (w 0x22bc5e98b4281af 0xd1c5c780d91a4a 0xdd468f88bd0daa 0x1ec606b831f1172))) (q (q (w 0x2d32440c7431175 0x1bfc15c8a4515a2 0xd141a388b913c6 0xc7c06b86d5171e) (w 0x1ec469688811166 0x1ec63a288ba81af 0x1ec4454837101ad 0x27f6367834881af)) (q (w 0x2b462d386870e3d 0x319257dc6e90e61 0x35c5a1c8a70dc2 0x2dee1158ab481af) (w 0x2b02632c1e30891 0xfdc65a4c698dd2 0x346e44088b29a33 0x1cca305c2d90c15)))) (q (q (q (w 0x140c23c4d1f8d16 0x81c10286b09a43 0x3496374825c840f 0xdf436b83cd18bd) (w 0x34a60e5813c9a4f 0x128a2a9c56d0aa5 0x54a696c6230a42 0x252a697c11b00da)) (q (w 0x1c341984d2d9a5a 0x22941008205040e 0x2ae441d420781ae 0x35c55c88a48e1b) (w 0x112c68c88a69573 0x217c52881ed06f2 0xeac21980f11152 0x2e9c198833505ca))) (q (q (w 0x81c45e82010746 0x20ec06b88a5040a 0x10b453543a39572 0xe0c1bd88a9114e) (w 0x10ce06b88a50406 0x10b445481ed0891 0x27ba216c3ab07ee 0x29440f68a7f94fe)) (q (w 0x1ec44544ba79172 0x10b465a88a7174e 0xeac078885f0866 0x8041028331066a) (w 0x35c4528207117a 0x2ae441d83a31146 0xe8e1d58a36840f 0x10b628582bd0d0d))))) (q (q (q (q (w 0x15c2219c56f1591 0x28de0ab8153010a 0xcd255cc7bf0915 0x35c4528201040a) (w 0x217c2d587209593 0xcd419880f10756 0x35c4528201040a 0x34660f285d2974f)) (q (w 0xe82699c08502a9 0x81c45743a18de2 0x34d61598686840f 0x22da103c6df040d) (w 0x190431788ad13b6 0x34742f188ac916f 0x158c45b82071162 0x81c4588b43023e))) (q (q (w 0x1b4c45a86b90d66 0x47c5a14563915e 0x22b61d58bb68bc7 0x22c245ac1131255) (w 0x15822f1c2070bc6 0x22bc5d386bd0d8e 0x220445982071162 0x346a2b1c5e30ac6)) (q (w 0x81c45885630ad6 0x22a40f6844a840f 0xfdc1d582e50856 0x2b2407588ae8857) (w 0x81c41d80d7114a 0x158e2d38cd6840f 0x32d2103c2071179 0x2bc453f442b8856)))) (q (q (q (w 0x20ee45c8b4b1602 0x1b8465a8b370661 0x804102883b114e 0x113a41dc0d7114a) (w 0x9ac19882e50756 0x80410282030c92 0x220645d80d7114a 0x1b844538379141d)) (q (w 0x220441d88a29163 0x9aa2f1c5e303da 0x228c45386490856 0x22c42f1838306f2) (w 0x80c0f683310756 0x22ec562885f0402 0x22a410280d7114a 0x229438682070f62))) (q (q (w 0x211206bc8af01ae 0x115c3e84201929a 0x81622b87c88407 0x177a103c4570f99) (w 0x115c3e7442b88ae 0x160628585808bbf 0x8022f1c56917b5 0x15b445a470d997e)) (q (w 0x1f263178b4e8f63 0x2a6a3e6c62f1851 0xf6c49f47cf8dae 0x20ee32f8cec8fa3) (w 0x34ba422c6d718bd 0x1b9c4a0485f86f6 0xfc637f83f09103 0x2e5a317c62f17f1)))))) (q (q (q (q (q (w 0x19145e648a38d66 0x22963758c5a8c8b 0x297a453c6d51739 0x1b1468748a98de2) (w 0x22c60f68b32915f 0x344a459c63d17b9 0x1bac61e48b58dce 0x22e60f98ae0916f)) (q (w 0x2e9245dc6ed1951 0xa3c18748bd83ba 0x135c29f430d861a 0x2c086430f8a82) (w 0x18cc61f4107820e 0x14fe2cb8bf6821b 0x22a22a0c4ef1865 0xf8c45e48a98842))) (q (q (w 0x130c0198a1a917b 0x162c2c884d49257 0x25060098c44927f 0x205657688151091) (w 0x6824a6cbd911f1 0x286e39189db885a 0x1ad435986930e59 0x1e4c339868e94bf)) (q (w 0x1ffe06b87ff0cc2 0x219a53fc0d71925 0x1bb45f74a9b8b56 0xe3c1c88354958b) (w 0x2a7e54f86129593 0x1842163c2c7058a 0x2bea308c5dd0906 0x263c3fa4ae18dfe)))) (q (q (q (w 0x1bfc37686d08feb 0x2c062d58a1a95db 0x216c4888b1f1141 0x1abc19a4b3391ee) (w 0x2d0e1c08c72966f 0x2d2e036825104f9 0x1e745a7c7e10b79 0x1bac2a18566972f)) (q (w 0x2e962c6854c973b 0x35c3ac8a7f09aa 0x2ede18d8358974f 0x3d2348c2cb0d21) (w 0x2f3606b874b0ece 0x86a51bc381146d 0xbc42974bd9853a 0x3745f3452f85e6))) (q (q (w 0x4e414e80e901d6 0x35c031826f04da 0x2f9e0808c8497b7 0x2fbe08980f902ad) (w 0x257a5fcc2dd04ed 0x2e065c089910c82 0x1cda614c6950c4d 0x1d0c4d24c338d2a)) (q (w 0x19a456e4c3d8e76 0x315a56ec6e90c52 0x30fe35d86b306f6 0x4400680131049) (w 0x16ac39248259062 0x311637585669063 0x2c6a62dc5310ba9 0xfd262fc37704a6))))) (q (q (q (q (w 0xc7c6644c7381d6 0x12c027855e990b 0x104022855e9927 0x1bbc24a8ae29953) (w 0x6de0f381b695c7 0x122a65ac5b90aad 0x3a43ac8cbf8f8a 0x2eec09d8137007a)) (q (w 0x11ac2a84cc981ae 0x1efc3ce874f01d2 0xd4c5d6803f0916 0x16e44dc8cc9034e) (w 0x32235c0d7164a 0x1c72664c5390a66 0x4ea66bc94f0cfe 0x35c0b04ced838e))) (q (q (w 0x2e6606b8b9882c3 0x1a3a5c0d70e95 0x35c3a7400781ae 0x1d6606b87588e9f) (w 0x1d5a3a8c0d70ea1 0x35c3cb475781ae 0x1e4e06b87928f2f 0x1e3a3aac0d70ea9)) (q (w 0x35c146478f81ae 0x27ee06b89fa851b 0xbea173c0d705cd 0x35c06d42fb81ae) (w 0x1eb606b87ac81b7 0x33ea52bc0d714ad 0x35c5e74cfb81ae 0x216c1bd891081af)))) (q (q (q (w 0x343e3ab8796979f 0x1784129864f0c45 0x346e67d84d49a27 0x1e023aec74b0eb9) (w 0x22aa68ec2190eae 0x2614009800d0022 0x34de3ac84d49a5f 0x216257bcaf115ed)) (q (w 0x16844278d398e86 0x34f62838cfd1a77 0x34fe1ac86af0c25 0x10a422389dd047a) (w 0x349c1854d4187ba 0x110c15988a30532 0xf7442b81fb1a82 0xc2e42c86350db6))) (q (q (w 0x8f41358bc10a9d 0x112422589dd05ca 0x10a469c884f0616 0x1b0c2c483dd0daa) (w 0x1a6442588590c6a 0x1b544f1868b1a7a 0x271c376884107ba 0x1ccc57088531736)) (q (w 0x105c64688388617 0x2b1c1a544438616 0x212c52a86d50d86 0x278c15c89c70b12) (w 0xc2c4d583dd0daa 0x1bac52a46db90ae 0xf7456383429783 0x277269ec84b0b12))))))) (q (q (q (q (q (q (w 0x1a4c4298d3d021a 0x271c283842919fa 0xf7436a89e30572 0x215c4d5817b10a2) (w 0x104442086db0d16 0x110c4274d3d8616 0x110e4e38d3d0b42 0x2e8458a8743109d)) (q (w 0x1bfc1a286cf0646 0x1b6c3958443109a 0xf7436a89e30572 0x5ec42c8411082e) (w 0x110e42b830b1356 0x1a4c395c10d10a5 0x110c4ee8d3b19fa 0x5ec42886db0d16))) (q (q (w 0xc2c20889ab1082 0xf744e389e30a0e 0xc2e21488570daa 0x151437981250ac1) (w 0x1b6e10883348887 0x2172523c6c9148d 0x21ba58ac1c50396 0x34ee0758ba181ca)) (q (w 0x55269eca970c4d 0x273a6a0c11d1952 0x273e08e8c931952 0xcc4199801f1a39) (w 0xc0404880b49927 0xacc2254d1d80e6 0xdfc63b4d438576 0x121467d82069a8b)))) (q (q (q (w 0x71c09b4d478906 0xa3c14983ec9a93 0x35361b98a949a97 0x353e2da85b30f95) (w 0xd94508824b14e9 0x4041ba8b3c94eb 0x354e51587369aa3 0x24a259ac5071669)) (q (w 0x34da6aac7450e72 0x153407780e108c6 0x355e242848115b6 0x243262bc6f118ad) (w 0x1ba46244d598822 0x344e3788d129ab7 0x17d26aec6b31891 0x1841384d5f8ce2))) (q (q (w 0x1f2c3e0848a9ac3 0x334e2508cd29ac7 0x199c33686d50e3d 0x359e2a7896c9acb) (w 0x21ec06c896d0b36 0x312436189ad068e 0x10dc6b289a30876 0x8f41374d5d9aba)) (q (w 0xc4c11e83549ad3 0x26d26b6c6dd1ad7 0x35644cb8d6f8dba 0x35744798d5b07ee) (w 0x56c063815c9ab3 0x35c631a899e9abb 0x35ce3338bd30e45 0x2af26bac23d06a5))))) (q (q (q (q (w 0x9d44128343038a 0x35d447988d70612 0x10dc21d83f7136a 0x24346ad89970dba) (w 0x33f420b889d0822 0x137427184e71ab2 0x35de0e2813684eb 0x25b447980eb1ae5)) (q (w 0x33f421b8d739aca 0x137427184e71ab2 0x279433a85f09af3 0x16413e8a570412) (w 0x267c0e2813b00a6 0x8d41218309104a 0xd4c47986af11ae 0x24344da83571aea))) (q (q (w 0xa5420b8411113a 0xfdc4a2865d052e 0x139c6ac8cfd0876 0x265c36e84dd09c6) (w 0x35e44d182751ab6 0x1666ad89971ae2 0x4e213ac1c50275 0x19a4399429781d6)) (q (w 0x138e39c89a28877 0xda202cc0590875 0x35921b4c3671946 0xa5614a89a315de) (w 0x32fa33ac6e90e5d 0xd430048258eb2 0x12c57f40358c06 0x27961d5834a932f)))) (q (q (q (w 0xc7c36a83750691 0x328e39e89a295ff 0x17c265fc745133d 0x1cb267ec2a30556) (w 0x19a43368d598dd6 0x32fe65f89249ab7 0x313449d405980b2 0x359610782709277)) (q (w 0x1562032c75d00c9 0x1df43c9475d8912 0x35e61fb87329ae3 0x35ee35986c30689) (w 0x32c26bec06304e1 0x1c726bfc2090ce2 0x3606333866d0b56 0x79408c8b0d1745))) (q (q (w 0x19b43768ab68233 0x85c2f74ab78cd2 0x3ac57242178be6 0x2e962328ba49b07) (w 0x17ca6c2c0dd0271 0x1f226c3c21308da 0x8fe11f8d898912 0x19b436a83e91061)) (q (w 0x16246b348318cce 0x8444c786d30e3a 0xf8c43d80e5066e 0xa544798d730756) (w 0x199e333866d0e12 0x23ca336c0630965 0x1d42418c87b1062 0x24924c7c7930476)))))) (q (q (q (q (q (w 0x235c4cf86670e8a 0x138e4cf84e310ae 0x25e21b6c37306d9 0x235e59286679ab6) (w 0x31224bcc6eb0e5d 0x39c4184c498dda 0x72c2ce483181d6 0x1e7c3af87d900ce)) (q (w 0x12ac01e84f10f96 0x15442a785130036 0x290465981370272 0x98c4a2865d1062) (w 0x26144d188d709c6 0x1d0c333896d10ae 0xf44dc44e3933e 0x174c29d85749063))) (q (q (w 0xfc3ac48578baa 0x268e1ca816491af 0x138a6adc0c5038a 0xd0a271c99f0e72) (w 0x16ac6794d678756 0x362e11a83529ae7 0x2c942dc8d570ab1 0x166c36f89450cba)) (q (w 0xa542b7895d12da 0xf6c43d8a05113a 0x7e402c837f089e 0x16c42e9465d89c6) (w 0xf6c38484e709ba 0x7e402c837f089e 0x32fc14a865d09c6 0x1acc6c04059930a)))) (q (q (q (w 0xc4c6708a5510f6 0x25b43348c49121a 0x23cc4928ca3124a 0x2a0a14ac98500b2) (w 0x2adc486843b07ee 0x16602c88f3052a 0x199a14ac5ab0ba5 0x15b465b405980b2)) (q (w 0x137610482768877 0x16602c8743133d 0x8442328b3714f9 0x139e2b68cc289c7) (w 0x9ba2d8c0550271 0x122c01e865d807e 0x1efc334c5590ccf 0x1f14333487b8f3a))) (q (q (w 0x227602a87590ab2 0x1562479cd630ab1 0xeac4e0490d8a26 0x9bc11d874e924b) (w 0x144c333889d0f7e 0x26e407480dd0aae 0x29fc2a6489d9972 0x25763ae8758928b)) (q (w 0x1354237857b0a99 0x30642a6496d8f76 0x1e44358498588d2 0x2daa3c8c6650516) (w 0x267e4c3887d074e 0x1ac253ec68f0c25 0x9945a24ab78afa 0x2ffa59bc66117e6))))) (q (q (q (q (w 0x19a5ffcc9d090e 0x2ffc3e54c1983a2 0x2ffe00387510f22 0x31263cf87d90b39) (w 0x267a64ec4cf0b39 0x2b1444f499f8e8a 0x2dac65bc90f1947 0x355e6a48cbf8e8a)) (q (w 0x1f7e28987df0b79 0x1f7c3ea873d0b39 0x15442a784f11a92 0x19a3efccb30e8e) (w 0x236a6c0c4d50ec2 0x18c63d4d8d8e7a 0x363e073899e98f7 0x15432e4d579aae))) (q (q (w 0x199a32ec7590ab2 0x1f142ab85590a26 0x37407486df0cba 0x1e4633187909b23) (w 0x150461b857b01b5 0x19142328a89090a 0x355a6c9c51301d2 0x2e942454d578e8e)) (q (w 0x1d645d2c7c509aa 0x233c1d38d8c9b2b 0x2edc3308d369b1b 0x1e726cbc23d021a) (w 0x2edc3df826517e6 0x20c46cb88250916 0x32cc278846508da 0x32e42a785510272)))) (q (q (q (w 0x1b7c2ab89b90a26 0x1e4c106862e9b33 0xfe41fd86610ffe 0x8fc6ba810d0ea2) (w 0x150461b8d948fff 0x209432284651b26 0x150606e80e90a26 0x1541a9842f04dd)) (q (w 0x1ffc2a08c230476 0x32e46cc80e901ba 0x1b7c2ab89b90a26 0x7444188d80885f) (w 0x32cc278846508da 0x153c2a881370272 0x155c4dc85131972 0x353c6c646458dbe))) (q (q (w 0x177424489850ea2 0x1b7c2ab89b91972 0x39c43080dd01d2 0x355c21788d50c8a) (w 0x14fc1d388da8fff 0x15ec49f84d5119e 0x32e43ac88251512 0x1b7c2ab89b90a26)) (q (w 0x39c43080dd01d2 0x355c21788d50c8a 0x10c41a946458ffe 0x1914418803f0276) (w 0x1302218cd571372 0x33da260c53b0cae 0xe94433464587ba 0x1d0c48747ff90ca)))))))) (q (q (q (q (q (q (q (w 0x23e4562888899ef 0x271636a89c51aaf 0x9226c0c53b0ba9 0x363613682710586) (w 0x366e2d185a91795 0x2bcc41084c11239 0x304401881048983 0x360448240319806)) (q (w 0xc46cec8ff103e 0x1c24260859d0302 0x360448e40318b12 0x153c2c48af31042) (w 0x12c58d44c1837e 0x36741b883a50262 0x68c0d280c50622 0x3042c4855503b2))) (q (q (w 0x2622025c5c3037e 0x2b6c4b088351b02 0x1f5401884c10096 0x2cdc26a879b0eee) (w 0x11fc28981bf0b86 0x156409b805300ba 0x11845ff80c11b0a 0x153c2a88cb30b12)) (q (w 0x179419681350dbe 0x8fc3068b250862 0x17744c28d8718f6 0x21941d389048063) (w 0x19146ab87990097 0x355449341a58daa 0x30044dd84488983 0x2cde1b88b1a8eef)))) (q (q (q (w 0x2d143478b030eed 0x1dde1b88b37046a 0x17b41728b891751 0xf6c0f987170896) (w 0x1ddc4328911120a 0xa240d284c11772 0xc443ca8391071a 0x15fc3fe854d0d62)) (q (w 0x133c2d98cb50af6 0x3745ff874f0eae 0x261401880d901ce 0x1b7c2ee823f1b0e) (w 0xc65928431065a 0x15643ea85130f35 0x15442788cb30b3a 0x170c09b41a58a9e))) (q (q (w 0x16c43ac438d8a9e 0x2c0e2dd8d568eef 0x1efc2ac80050915 0x1dde26a879d0eee) (w 0x32cc36f89231606 0x2c0e2a7855109e2 0x2fcc48582091821 0x27162dd89c49713)) (q (w 0x1b7c5818b890eee 0x153c27885891966 0x2c0e2a8846d08ca 0x248c3bbc90d0eed) (w 0x15442788cb30dbe 0x1b7c4864b898a9e 0x1fa412d8b1a9753 0xf6c1a1810301f6))))) (q (q (q (q (w 0xc7c1b88adb10f2 0x242c4d089950412 0x2c0c5c4877717e6 0x32cc278846508da) (w 0x1dde36f854f0aa2 0x15643f4c03f04d9 0x15042ac4b0380aa 0x19145f54b899606)) (q (w 0xc745f04beb8daa 0x17a438b86b10722 0x15ec2bf854d0bda 0x18a41af8736863b) (w 0xd0c1a586b50d6e 0x29c55186f1063e 0x168c5e586930a4a 0x208429d85d50b52))) (q (q (w 0x82406c85bd038a 0x11fc48e80e710ce 0x4ec0df86df0ab2 0x121448b805904d2) (w 0x19743ac87e50ab2 0x248c07484d50f3e 0xc7429f892111f2 0x39c06e8b89041a)) (q (w 0x243436f832d0eee 0x2fac4948c350dbe 0x82407380d9026a 0xc421887771712) (w 0x1cc2053c6df164a 0x291448285b71772 0x21941a586c30d92 0x149636a8c030c8a)))) (q (q (q (w 0x22ea5f0cc171221 0xc7c1b8834307b2 0x6fc6ce8beb80b2 0x16f4242813b038a) (w 0x1d643f2855904d2 0x82426a879f0cba 0x152c61b890d182f 0x37407480d90b12)) (q (w 0x4c52f834a98f7 0x168c5e8880f0646 0x23fc29d83db0b52 0x207c4848865120a) (w 0x4ec0e281bf17d6 0xb9413480390b7a 0x1e7c43d87590fca 0x1641048c1709aa))) (q (q (w 0x21ee39c899c903f 0x2a2443d890d103d 0xc7429f80e918f6 0x364104852517c2) (w 0x39c06e8b89041a 0x1cec36f832d0eee 0x824053852517c2 0x1ddc06c80e71712)) (q (w 0x10c436f8b250062 0x82443483428063 0x15442f980d901ce 0x114c22b891306e2) (w 0x32d420240a7812a 0xb3c26a83190f52 0x25744c283590e9e 0x8f411f8d75021a)))))) (q (q (q (q (q (w 0x155c4dc85130bba 0x366406e80e90dbe 0x1e3c3d48404863b 0x9bc106846b058a) (w 0x2c0c24283530632 0x150411d88b500aa 0x26e42898d99063a 0xd4a18ec6df0aae)) (q (w 0x8ec17281bf17c6 0xf6c2a0889d1846 0x248c43c810d08ca 0x39c18e8661186e) (w 0xc44dc8d990aae 0xc621886df014e 0x220c2078c99008d 0x13543b08067038a))) (q (q (w 0x36142ac81370a26 0x40c64d803917fe 0x1b7c1ed81f31722 0x23041b885e5065a) (w 0x162465984311186 0x233c232854f09e2 0x23542a8846d071a 0x177401888c5164a)) (q (w 0xc761ee88a6808f 0x1e7401c8ab90ab1 0x11c5c88ba91936 0x2b6c43083db03e6) (w 0xe34467831d11b6 0x32cc2c484f108ca 0x179436f854f0aa2 0x23041b888d5118a)))) (q (q (q (w 0x2c9421880311186 0x7cc50e8198808f 0x17941ed834316ee 0x1cfc46c419980b2) (w 0x218446d8199119e 0x11c06c80e71806 0x10c446188c106e2 0x72c6ad40478062)) (q (w 0x1d640338bad0636 0x20c426a87710ec2 0x32cc278846508da 0x153c2a881370272) (w 0x1b7c2ab89b90a26 0x2a1458c82988333 0x2d1412087970536 0x112c39982d90d16))) (q (q (w 0x7cc1888319082e 0x15fc46788830d62 0x13543ab85b3196a 0x17744ae8489130a) (w 0x26e428988d5118a 0x2c0222bc0590aae 0x105c570452583e6 0x233c2db88830a83)) (q (w 0x1ce446c47778a4a 0x234c3bb881f91b6 0x218407480dd08ae 0x23540cc80d901ce) (w 0x179436f8557118a 0x664073886107b6 0x231446a88c3008e 0x1e52018c4310062))))) (q (q (q (q (w 0x922023c21b050a 0x2f6410d826f0506 0x360441742499b1a 0x170c3da895b1306) (w 0x18c02d805d037e 0x156409c81370a26 0x32cc2c4845309e2 0xc436f854f0aa2)) (q (w 0x7cc44a4283964a 0x13242de443183ba 0x2f6458144578996 0x19763c1865d0eb2) (w 0x1dfc003821b1605 0x16f210dc2870f22 0x37465c865d0fd6 0x144c196803101d2))) (q (q (w 0x2c942bd86df0ab2 0x1dde59285c10506 0x219c49486d71849 0x1bf43584791923e) (w 0x165c4cf87908dfb 0x1974073821b09aa 0xcb407480dd1972 0x1352434c5890dbe)) (q (w 0x162449187910b2e 0x18c6ba8824913b 0x71c67683fd1846 0x1ddc2db8869113a) (w 0x156428980e70af6 0x37465c865d164a 0xcb4018828301d2 0x1e0412447778dbe)))) (q (q (q (w 0x21a63a787570f0a 0x25b40318483090a 0x144c44ec5bd0996 0x19743f58b250ab2) (w 0xa0c07480dd1972 0x248c01886df065a 0xd1c34a8aa294bf 0x1ac411a83110c52)) (q (w 0x81c5ed85e10dd2 0x25b424184851242 0xe242de84cb0afe 0x219c36b8a5f069e) (w 0x36409a891f1246 0x1564289847f01ce 0x32e432e87eb164a 0xc414180e901ba))) (q (q (w 0x297e02c86df065a 0x1564289821b1139 0x37465c865d0fd6 0x2dd244ec6df01d2) (w 0xd2438b86d50dae 0x9c410482a70546 0xc4418c879705ce 0x1d5c5ed86b1046e)) (q (w 0x18c2418485040e 0x132c2bf896d094e 0xd3c1c485bd09a6 0x36409a8a5f113a) (w 0x1fac59285590a26 0x3a406e8cb90cba 0x1b7c19680310506 0x4ea1c4c7770a9a))))))) (q (q (q (q (q (q (w 0x2f6433345c58b8a 0x1d2c3bf84891606 0x19743e287a10f4a 0x35a45ec826c8eff) (w 0x1d5c4128781047a 0x1d1c5f88388913b 0x16ac26043898712 0x208452fc53b0baa)) (q (w 0x219c09d81bf038a 0x2ae62a68463122e 0x17441081f114bd 0x135423189171572) (w 0x19744918867123a 0x32d42a6832d1972 0xe242db8d8f0dbe 0x3a407380310eee))) (q (q (w 0x1564289828301ba 0x264a1c4cb250dbe 0x1dde43a897f0a4a 0x297e45a8ab11605) (w 0x1564289857b0b79 0x37465c865d0fd6 0x2ac636f832d01d2 0x144c23784cb0b79)) (q (w 0x19743f587bb0ab2 0x153436f832d1972 0x9c415280b09573 0x1ac418c879705e2) (w 0x28c2de84d30afe 0x1e040ec8249046e 0x2f6c3b287750f0a 0x4ec103874f0eae)))) (q (q (q (w 0x18c24184a9090a 0x39c558854d1572 0x19743f585590a26 0xcb407480dd1972) (w 0x20920ecc4290dbe 0x1b5c1ed8a5f173e 0x198c4c688790436 0x244210dc32d0cc2)) (q (w 0xbcc13542a5938e 0xd2c30982090d1e 0x100418886af0f2e 0x8f46ba83590806) (w 0xa9452f846b0eae 0x30043bb86d70f32 0x156410d84d50b2e 0xcb465c865d100a))) (q (q (w 0x1dd62c486df196a 0x6fc3e585d11305 0x4ec3a8852709de 0x18c242866d0aea) (w 0x16242a58775094e 0x39c06c81350aaa 0x156465c80dd01d2 0x24422e8c6df196a)) (q (w 0xa9443289050b56 0x30043bb86d70f32 0xdc40f98a0e8cdb 0x21d4483897f07b6) (w 0x9b45ec826e8eeb 0xf6c3cc890e941f 0x1dd436b873910fa 0x1b5c1a5466d8cda))))) (q (q (q (q (w 0xf2415687770412 0x1a3c39c82f31802 0xc4435787970c26 0x1d5c1ac84030802) (w 0x11ac244823d1aea 0x86c27984f50cda 0x1eec2ac846f0efe 0xcb465c865d100a)) (q (w 0x86e2a684290dbe 0x1c5c2e985ab1341 0x260c43c87a7078e 0x197c332828b050e) (w 0x4ec26a8757037e 0x18c23184850aea 0x17442a6821b094e 0x4d42aa81d9196a))) (q (q (w 0x156428980e701b2 0x3a406e8cb90cba 0x76621486df065a 0x86e4838c031325) (w 0x86c36b879919ed 0xacc645421b9802 0x278c2258733117a 0x264c0ee84170daa)) (q (w 0x1646008875112e 0xab61678404850f 0xd6435783190c26 0x20943d4823d06a6) (w 0xa1c36b8a5f0e9e 0x1b7c2ac8c010436 0x32e406c873b0852 0x86c03185c48437)))) (q (q (q (w 0x144c1c481d90b6e 0x39c07480dd0ab2 0xc436f8b250506 0x6c2558a7e83b3) (w 0x6c25587b48437 0xa0e2ac81390a26 0x1b7c143cb251966 0x13c446a88c50062)) (q (w 0xe260ec854f0aa2 0x153c2a884f1050d 0x144c3a78b4e850f 0x230c6c783888793) (w 0x764461874703b2 0x233c1d3881e8ba3 0x7641c480e710c2 0x1ccc645844a8cbb))) (q (q (w 0x105c1ed817b117a 0x236a336c05903ba 0x16dc441866d0e76 0x21842ab85d10cba) (w 0x764468838901ce 0xcda018c6df0062 0x76663982110e2a 0x23da1c4c73d11bd)) (q (w 0x174646e8885158a 0x19761e5828d0f49 0x2072336c013118d 0x1bb41b747159b02) (w 0x1dfe6cc85d08eeb 0x197c0d28189026d 0x6266398211066e 0x153c2a884530dbe)))))) (q (q (q (q (q (w 0x237c6a4877e8f4b 0x23c4141477f8f4a 0xc5c358428388a6 0xa1c10d86650cc6) (w 0xa0e14185590272 0x32cc2d886df0efe 0x153c2a884f108a6 0x237c3ef85588eff)) (q (w 0x2b6c2a786df03b2 0x1dfe0188b250efe 0x114c65985b10505 0xa0e2a7855109e2) (w 0x4dc02e81bf0e29 0x16244758a8f0272 0xa0c2f2854f0aa2 0x154422981890dbe))) (q (q (w 0x62636f82830a9e 0x7cc09c805d0e29 0x76443188eb151e 0x17943bf818915b6) (w 0x153c2a885890506 0x62659280310dbe 0x17420ecccb50ba1 0x13543ac805519da)) (q (w 0x1b7c0ec88f111c2 0x364417b88f480ab 0x364c02a89850bba 0x37436f85590a26) (w 0x15621780eb11c2 0x1520ecc7570f29 0xf8c29240558e7a 0x10be39c88f48507)))) (q (q (q (w 0x237c141852591ee 0x2a2c06c85e500aa 0x23d202ac0eb11d6 0x237c07587158e8a) (w 0x1dfe0c4803101d6 0x14c429d800d0139 0xaf433e87010aea 0x1c842ea81a10ba6)) (q (w 0x16ac6b983e30da6 0x149404ec05903e6 0x155406c8a8b11da 0x1dfc09a8b2500aa) (w 0xc40c480eb11d6 0x3a402d813880ab 0x270202ac05500b7 0x1d0c47a418987c6))) (q (q (w 0x112456283868eff 0x1e9620b81dd07c6 0x237c3d2873b11ed 0x22141c68a8b0e8e) (w 0xc409a8b250b6e 0x3ac1c647a580aa 0x15602a8b250f4a 0x8561db8215066d)) (q (w 0x4e409b803d1831 0x1d8636f87610ab2 0x1d843d2c90d09a9 0x231436f846d08ca) (w 0x153c2a884f111aa 0x3ac4618b251966 0xa1c02a8031117e 0x3ac46a88c50dbe))))) (q (q (q (q (w 0x1d860188055117e 0x175429a8d0118fd 0x2b6c43081f318b6 0x1cc45cd870511b6) (w 0x230446486ed0822 0x2354462819908ca 0x3ac2a785890aa2 0x1544678031117e)) (q (w 0x1b7c14380590ec2 0x22fc07588d5118a 0x2362018c03100aa 0x15401887618e86) (w 0x1e9e49283368063 0x213c41b83a710b5 0x288c4c443a7907e 0x3404006866c8fbf))) (q (q (w 0x210456288388cdb 0x23fc562888e917b 0x241458f8894918b 0x2ac665f8d5694bf) (w 0x2ae64ef8d191111 0x2474580c745130d 0x2c6638a88de9607 0x1ac25a2c2cf1689)) (q (w 0xf945c8470b8e16 0x261c3848d54969f 0x20fc185885a96ef 0x3e403788089713) (w 0x15bc6a2815702b6 0xdfc0fc831d16ea 0x3fc1ed8b90973f 0xdd45144b9186fe)))) (q (q (w 0x1e341244bd181fe 0x1e3621582070ef2 0x32225edc3751479 0x23e436b80ff06ea) (w 0x16446f891f0ffe 0x29fc011826c97c3 0x2f8e10d8483047a 0x2ffe23384811a6d)) (q (w 0x113a60bc3791835 0x28144504c1987ba 0x308e1bf81f91832 0x3fc3e883db1439) (w 0x10a41bf87ff1466 0x7ff80b2 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(18,7674638256168252850309),(21,7969880750134456926341),(24,756661917842055193),(26,604186074354943536044875022504),(33,609131788111892360949530787975),(35,8194816467083355486296141260275716),(37,9334872255941459755036),(42,6198574430962116272153),(44,235),(45,46731995848709),(50,178283313818643190094904737796),(53,7084310912915574169664),(63,55616823417926319323906193),(74,1491011),(75,4462669916623847844076646281920645),(78,626466879183574066222173716628),(83,54707730715239597847609369),(84,9076653866610255323270),(93,74355948497810652570968233),(100,837758051981418645),(105,68010194790009567702106260),(107,1315888263053569973222074402470783355667496964),(109,168797668150216573936684183442075429158916),(131,98966516727957),(134,495452590638030889),(140,69823768090473733498855577),(176,2150128559605231334346751075393563),(177,66497856833787026402869393),(183,70126110225837986101665990),(188,972895730904801415),(189,139103590424749),(191,65893578449967793822720146),(196,1139544860908855453),(204,2150185508172285532132468093820948),(210,20605427521471732980563638494874009620),(219,8301750990182512992398),(220,7010483411371720622227),(236,163425616602537183589726994436),(240,1013430876397641885),(256,548888),(257,222108194734179),(258,218259904036963),(259,224307217989731),(266,454899300049461268),(267,722988418740655753939327975428),(268,10773348923201055662084),(269,247610980067397176060280905734),(281,8412530502476195242009),(287,463926292795170823),(290,10846928735012546469894),(291,10847144907794660253702),(292,400220582430492951235215441899464352120836),(302,609136625549358428175966994566),(313,833265998501306502),(314,17044108091400),(321,9335079445720085012628),(323,292185889495310207192488157204),(326,1806001728584532012),(330,1139534415279685789),(331,46732801155080),(338,8117436687227991064630),(342,11732629165626513375262),(347,810740302977540228),(355,35667149065299893718212646),(365,9076626847213997645974),(371,14905446628855839596585),(381,277330607695589446404865884176),(384,1053948428160475281),(389,1139516820744765464),(390,105564995911824),(391,123159329702032),(398,76472970796820940098805928),(405,100067639189659),(416,74357940935336640959070380),(417,846777897163456660),(422,9334921797192333394068),(425,4161200166),(429,12818243622),(434,855785096552431766),(436,609136019573626447386241253544),(438,9076653868811761819798),(452,105565196886068),(454,436901396361715732),(463,1130533811484336284),(464,8781695141208258961583),(465,139102985756733),(466,106115154485398),(467,5608368697541545656344),(471,19647221428669554555518988),(477,562985691106394148),(484,1947346557761475259192859433156612),(503,1135012671898681500),(504,9261130317297867784340),(505,1135011022027219100),(506,3984965149811403989012),(521,1053948428495978655),(526,9224218816401206665373),(533,213861857525859),(534,15906668685),(535,12080619572),(536,869283249305419806),(537,68009493773195773224362132),(541,64987179224159199817810068),(545,118761685704851),(552,46733807820825),(555,1576312652513779742),(556,108311694327940),(557,109411205955716),(558,116008275722372),(559,124804368744580),(565,160630891526648311721886512743624787353625),(567,11953940561512800755716),(572,112163609419908),(573,125357748953253),(574,125358017388676),(581,12027736546106405347334),(582,15053002578593220976646),(593,963883583378350214),(594,1035941177416278150),(608,16913006656),(618,15053020595190753755202),(620,112709740839044),(622,6789194545579405934629),(623,113809252466820),(625,3726625148993387438100),(626,120406322233476),(627,64987179224159200287596694),(628,869295344739147911),(650,463926292258414633),(658,16912908340),(661,8449478080004202143892),(662,4169432575156343218193),(663,831924723608170158329017245737),(667,7969916788280344584325),(671,68726255427661),(672,139103724642463),(676,119861130453138),(681,118210990121095),(687,118761685827734),(689,9335065929974206136480),(690,1013428127551529110),(704,16913375373),(706,120960977617050),(719,990891432146198592),(728,22541666254855),(738,53332689494024),(744,810716106271916062),(751,216060880781411),(753,1013428127148531847),(763,1139544861244358813),(765,9003056070092773687460),(770,1062977070777794724),(773,8560329680133324923046),(776,35667370430758769629257801),(787,1071984270166769830),(791,59380540940324),(802,1139514621720789020),(814,307041168638452088749129302044),(819,807168341448865030987638505513),(820,6612357716075550745579128770396201),(821,8560262142083443769477),(822,4746640986166338136201148935602228),(826,137454927274174),(828,13429734148748914294828),(829,13429788193594314162220),(834,138554371768492),(835,130307430383788),(836,138554371571884),(839,1648379043718479918),(840,1648378493358686247),(845,131407076245678),(851,16509788215),(852,3186971),(877,454892702778335252),(894,122106083105086464753877042),(901,563014831184781362),(902,5704802357),(906,12080128052),(913,139104060407996),(915,382838957366747161),(917,69518842933491073288577048),(921,1949886),(922,1134992875521220628),(933,1751936540138848260),(934,53332018438164),(935,1769950938648330244),(936,1787965337157812228),(937,869298094524981415),(938,1751958533056086060),(939,1823994134176776196),(940,1842008532686258180),(941,9076897086833690296498),(942,64878098964487),(943,3252489),(944,11275083816),(948,3219733),(949,3252501),(950,3318037),(951,8523260544995784310824),(952,3350811),(954,855784546461073558),(955,564558995521572183847755055132),(957,3219749),(958,3252517),(959,12080390196),(961,3350821),(963,3252519),(964,3285287),(966,17282032998601409581726821136954605572),(967,1769972931565568044),(968,66498004443748618063052828),(969,1783483730447679532),(970,14905230450026009223186),(971,1819512527466643500),(972,9002880406064719110292),(973,14352044320389790793794),(974,14499618272979467206722),(975,14794766178158820032578),(978,1010194739279686570953226682434),(979,9335151500555947638804),(982,32038895686789422668677150),(983,3350847),(984,1040449724912705683),(986,2150183033198643116711202311913476),(987,3285317),(988,3318085),(990,3187015),(992,3252551),(993,3285319),(995,14942340130748496445506),(996,56631627399206),(997,14610298737421724516418),(998,60480052568102),(999,8449437548707872874653),(1000,8117436686676624883865),(1005,3318109),(1007,8265132236456240054368),(1011,3318111),(1012,3837242545447534395399),(1014,1801508028924248122),(1015,1837536825943212090),(1016,3285359),(1017,756685010740740136),(1018,1026940575633997924),(1019,307042983687519092713074475052),(1023,544751954634774214708954578972),(1024,900800198816596040),(1025,80273342496852),(1027,864771401797632064),(1028,1134987379439861884),(1029,80273342496880),(1030,963850593599782998),(1031,819735405523927094),(1032,1035908187637710950),(1034,900803498021822473),(1039,16912810024),(1041,8302007725051778171037),(1042,252563344724350999821138575364),(1048,47832446869511),(1053,15053034108739421585474),(1058,8449455565305607004329),(1059,684627416702812184),(1067,8302025742745802571921),(1071,6752269527285920596103),(1076,141574414324461043250913283661286479020036),(1077,1139511872942645421),(1085,1024107),(1088,391848905400533023),(1093,14027448510),(1094,711649014467035166),(1102,9500875786090858470990399611101419866932400668676),(1105,9335165015761937170613),(1106,139103657713870),(1107,76472970796818191319736488),(1108,1040437629144195247),(1109,1008886589873487968),(1110,139095536541757),(1111,9261296962578238447728),(1112,1053948427958984857),(1113,563012082607079492),(1114,47832447205383),(1115,75566645344482791060209831),(1116,70730462351584871453008022),(1117,1053943480156831916),(1118,1139494272232570904),(1122,1139520661719793694),(1123,810728206269186100),(1131,15089756444154457636868),(1137,70730683699002957085638806),(1145,19608263125812468257639789166294745094),(1149,138554371571901),(1150,9335106449725059424416),(1158,64877562093647),(1162,76473192036146037067686053),(1170,139104597278781),(1173,70126110225834137407889544),(1174,4665489063924366747346849066451097),(1176,7084373967159050666048),(1177,1108005919353659542),(1178,3984965149812410720297),(1180,3837377668281373466665),(1181,74357424381469331744735432),(1182,1134992872366907445),(1183,123314344747336099095494722),(1184,8634058124478226407589),(1186,2028468767024873448570838644211716),(1187,8560329705973257527462),(1189,8560329705973257527465),(1190,7932964725840985636894),(1191,9335178535359596953804),(1198,123617018951115823372189700),(1206,67792777968065419576748815993490915332),(1212,137454927143102),(1218,468429893161099341),(1223,17613609726801645310645872814238875652),(1227,7969822193993922060423),(1231,99512245297180),(1233,10404369016175280226331),(1235,126456051867702),(1236,6936804533563372576901),(1237,128655814025388),(1238,9002880402216092672153),(1239,118761685926086),(1240,1949907),(1241,118761685434515),(1242,64875347238965),(1243,118761685926038),(1244,5839044663),(1245,9297884160865784561694),(1246,833265447134036008),(1247,4353927054535982620742),(1248,139104597278908),(1249,869283249036984350),(1250,626464157476630468185081511990),(1251,139102986444981),(1252,139102986346669),(1253,977365238222061640),(1254,977365238222078024),(1255,7969961824273598365831),(1256,137455463833759),(1257,828762948696793238),(1258,8597047484457519939624),(1259,833250047998476328),(1260,833201119059836952),(1261,71637267518359673010102420),(1262,833265441161150488),(1263,8006751703237483102272),(1264,8006598580850152505374),(1265,139104597409980),(1266,9002826357370357186621),(1267,70126220762173494038659208),(1268,1026943867390058592),(1269,7121168378863580069916),(1270,9113790554088039424148),(1271,1053948428160475305),(1272,106115691282516),(1273,8006589573650897764380),(1274,30240126828564),(1275,833250047998459944),(1276,139104663273524),(1277,262470492037476332793191841836),(1278,9002961468658854166676),(1279,6936804533563641110676),(1280,1107986675685122198),(1281,1139548159443738805),(1282,869295894964723865),(1283,855785096552530070),(1284,7010591510957722353799),(1285,32989040254996),(1286,8449437547607555735699),(1287,722988418703555085364703068164),(1288,8633904989444767056022),(1289,1139548159443640477),(1290,76473561155696537263022254),(1291,833250047327371304),(1292,6825997952930667626524),(1293,76472970796818189708927124),(1294,579414275993158908073238290580),(1295,65289410679057909309161607),(1296,125354526973976),(1297,139102986346653),(1298,571989054014914226403918659716),(1299,8781695141206178586793),(1300,9334881264245931221140),(1301,128655679742124),(1302,6641553030194527731764),(1303,725163659089313856),(1304,7895931627206777421888),(1305,725165861937872960),(1306,725165861937872926),(1307,554661821809682296806736838804),(1308,950360688727212182),(1309,1139534415481462938),(1310,828762948696850582),(1311,1013428677374107801),(1312,712774),(1313,8523301086745796616327),(1314,1139548159779184797),(1315,139104060407987),(1316,1126020867819806867),(1317,10201079832),(1318,8560158544446727987336),(1319,7932928714643804045462),(1320,9334921797191997825177),(1321,65289410679057909577621637),(1322,16980558062),(1323,2393586807651500715191901595156484),(1324,623995532908949338447685451972),(1325,76171071437359852419358856),(1326,1139539361270243502),(1327,8264956580673515601950),(1328,32989040255012),(1329,16912449601),(1330,76473561146694288360972484),(1331,9335097462319832735908),(1332,9002839869819446263869),(1333,531458844581601318),(1334,1139539361270186141),(1335,4990076947966431863398354706940052),(1336,75566866777478066511241399),(1337,3837377660034230853670),(1338,70729171038966764644147350),(1339,76473634987712128990462130),(1340,50583239565341),(1341,53332018634781),(1342,7423654102639543060811161566298150),(1343,247610980104290664207699984388),(1344,8412616123095850721344),(1345,47832917008437),(1346,16845750444),(1347,8633945522391034880157),(1348,55531511914569),(1349,810733700538114069),(1350,7121298999747529662621),(1351,8412616116498780954676),(1352,8412616117598292582454),(1353,46733808017437),(1354,9002857885867559002276),(1355,8634116660276118233255),(1356,382836208453320729),(1357,9335065932722111774748),(1358,9003056068993059692581),(1359,35667370430758767011749926),(1360,1053948428361834670),(1361,1053946228801650845),(1362,7084401004151520624668),(1363,990912328638914717),(1364,7379400237759766667285),(1365,702623120225411093),(1366,9002839869819446468756),(1367,382835108740366361),(1368,139101106257950),(1369,756683907134595081),(1370,9335097462319832473764),(1371,531478638341349426),(1372,557139515682738756138060742686),(1373,4949482415780776796520441406890021),(1374,9999482905),(1375,391848905400434719),(1376,139104731644094),(1377,382838957232504861),(1378,16980041887),(1379,9999974485),(1380,531458295094239270),(1381,7084252354570109820981),(1382,5111771392894879038909064716451988),(1383,70729281746453355025399953),(1384,626473226745166385817568379052),(1385,76473192198282221259759776),(1386,8633945524590595014801),(1387,7932955736241568268438),(1388,8486403092793753395252),(1389,68725181227028),(1390,8523413684433733386406),(1391,72240439020971640621367440),(1392,16980435134),(1393,1040451924943102153),(1394,55531042054164),(1395,70729281750956954652770452),(1396,137455463833783),(1397,137453383458999),(1398,9335151503865019818162),(1399,869298644079460476),(1400,1053948428361777309),(1401,8412616123095850680340),(1402,626468390451434468412533047456),(1403,70730462351584870983385245),(1404,9076694401758298259591),(1405,16779108542),(1406,9335160492370966266014),(1407,9334876759545651339412),(1408,15033172033),(1409,15033958496),(1410,9335065929974206242976),(1411,8412525992278625779732),(1412,4990042272347147856988088550359193),(1413,869299743522979870),(1414,7969822190145161576581),(1415,6936804533563037032601),(1416,74356059178275094828277920),(1417,9261364506677715837076),(1418,711654505246302225),(1419,8523251547150365376687),(1420,12886376500),(1421,869295895434641574),(1422,66497856896837421320347796),(1423,100617461948569),(1424,105014636109975),(1425,6912925769),(1426,770135),(1427,73753035317191151377784965),(1428,1071983718196297894),(1429,1022420481855627428),(1430,1044962122311188646),(1431,1022418282630906004),(1432,1126035159524974767),(1433,9297717489193711812632),(1434,1067476821242126496),(1435,869295345544609958),(1436,15301681193),(1437,8523224525002509566087),(1438,8449437547608159715461),(1439,9076874545743393079471),(1440,9335106447526036168885),(1441,73751411787513494880100505),(1442,35667149065325183425175590),(1443,8523251547150365401238),(1444,963870386419851397),(1445,70124486763719268796407943),(1446,8633904989444968382614),(1447,4624934138867132626823659052572820),(1448,463926292795432998),(1449,68725181546525),(1450,1134986279256465449),(1451,79170474745897),(1452,70730462351584870983368863),(1453,85772108734599),(1454,1139539361538744494),(1455,68725181423645),(1456,122407650373614628820762655),(1457,73753035317191152250495140),(1458,16779231295),(1459,1126035154692137010),(1460,6715425555641906241567),(1461,2064449),(1462,13422633001),(1463,1013428127148458119),(1464,9261364533069014925476),(1465,1108014162871943327),(1466,9298185943824139460677),(1467,123158188236896),(1468,4058752127208035762214),(1469,9335097462319832539309),(1470,125356406022196),(1471,125356540239926),(1472,15302459497),(1473,138553766936681),(1474,15301681236),(1475,15435898981),(1476,869278299288141848),(1477,7121271975400449630368),(1478,98414210039863),(1479,9002857885867424759941),(1480,564567155955470666312765907097),(1481,3726656680789190877209),(1482,130307430523045),(1483,262472306053458110236139733022),(1484,2150190453584585897409895756611588),(1485,16980558014),(1486,120410953269398),(1487,310374907631885341806146844309800585175109),(1488,702607724915138581),(1489,1040450275608019076),(1490,555361594152593699966346006912925086269446),(1491,170158797759864815615706548080821821030404),(1492,6376054863),(1493,50583239368729),(1494,64875347238931),(1495,968380035039142047),(1496,9999917124),(1497,10804731924),(1498,16980304062),(1499,64874877337619),(1500,106115690315806),(1501,46731391868947),(1502,9002880406064719110308),(1503,130307430523052),(1504,16980492503),(1505,1139544860908814523),(1506,139102650900639),(1507,1013428677307007121),(1508,972895731106570441),(1509,981897982156210240),(1510,163423802254450952530827460612),(1511,9297992271997732044824),(1512,1139511323186667673),(1513,14831755284),(1514,869298093987979421),(1515,7932969250889076744342),(1516,10773348927599706152964),(1517,6752323580377926148246),(1518,4612194982366664212548),(1519,8301904132363603345561),(1520,475415222032659902390795141148),(1521,1159778963275878535142117317764359790344159238),(1522,549504032302391351),(1523,65288783476248604302254213),(1524,6174711875),(1525,869295345544495252),(1526,9335020885181033152542),(1527,65289927187903518518485139),(1528,12885696576),(1529,58830852235300),(1530,3691388975),(1531,55531511914573),(1532,72240106916522971331068040),(1533,1010191112317746775529590734914),(1534,58337460013472183867310204),(1535,144294679154210597108698960016868626284550),(1536,869298644079050780),(1537,1139516820879220884),(1538,16912228436),(1539,860252403705200678),(1540,70730204196258027646017668),(1541,11732683208822041722910),(1542,486445941273698372),(1543,139104060186805),(1544,1139516820879220900),(1545,468429892825489444),(1546,486445941139210291),(1547,869295344537772182),(1548,9334921797192333525152),(1549,869295895434543254),(1550,3837283095438648746009),(1551,108312969494662),(1552,328785314934104084),(1553,68009198611783642810122270),(1555,3837107435808439205893),(1556,1044962120431952038),(1557,794708),(1558,8117432183076997267520),(1559,8117432183074782183452),(1560,74356870862035935812698271),(1561,1126035162276544687),(1562,16913006689),(1564,1139544860976062652),(1565,9002857885867424514099),(1566,2064481),(1567,9039945028248259469462),(1568,981902380337037398),(1569,3837386668332527419400),(1570,118211594469526),(1571,46731391901721),(1572,2515281263158786803703400460992540),(1573,9261364504478491115668),(1574,1108004270019068039),(1575,74357498235999620187865238),(1576,3837386691973973729321),(1577,119860593524848),(1578,8560262140434175893637),(1579,8523224525002509721750),(1580,137455464136910),(1581,1013430876330598560),(1582,972895730502393991),(1583,1040437629077045417),(1584,7895909072374262341653),(1585,68725181227033),(1586,7121298999747529662617),(1587,1139540462862327995),(1588,139104194715838),(1589,8560329707622726180999),(1590,35737819201567),(1591,454914145603756037),(1592,119861130453143),(1594,1013428677307343008),(1595,65289410679069454651039877),(1596,3837377677628094857224),(1598,9076811512392851906713),(1600,9076770979996205768857),(1601,125355600715816),(1602,9002857885317668872340),(1603,7785431306752970793092),(1606,6510272543),(1607,7969822190145161560199),(1608,604184865318294815096062640276),(1609,2028404386586195586886435954900998),(1610,9076667380160534036630),(1611,92366023761960),(1614,105181121531399714988720156),(1615,139104731275447),(1616,16980123831),(1617,139100502753310),(1618,50583239565337),(1619,1053948428026110109),(1620,118761685328007),(1621,8117436686677362835496),(1622,4949487357567111440831694130028721),(1623,8449437547608159789189),(1624,508966138433806372),(1625,52232909922324),(1627,139095737548830),(1628,712771),(1629,8449437548707872800916),(1630,46733808017433),(1631,4362518558),(1632,4161200181),(1633,65289410679062857581273238),(1634,29139205857305),(1635,5839020087),(1636,8634089656273022886021),(1637,46732801212441),(1638,17044376592404),(1639,1013430876934512793),(1640,1044962122311262409),(1641,9076838533990616129671),(1642,8449455562006065258644),(1643,9335178535359059951789),(1644,119860593524820),(1645,1013430876934234269),(1646,8523251547150365376678),(1647,1071984270166999238),(1648,382841706011574301),(1649,382841706145816605),(1650,69218973103236599478550661),(1651,40134322102289),(1652,8043649699386536173714),(1653,328801260268757000),(1654,35736208482312),(1655,8449478083853298245780),(1656,549504032302358581),(1657,1139540462862344349),(1658,626473225859560463716573192213),(1660,1040457421293019305),(1661,15089819494550180372486),(1662,468429893160902701),(1663,1728702),(1664,8634089656273023344775),(1665,15435898953),(1666,76473782561669116780339374),(1667,61576208130069),(1668,29139138748441),(1669,120411020517574),(1670,1013428126947401881),(1671,262463237744553761983627837444),(1672,16040902799),(1673,1071983720276615337),(1674,57128534157826009028919432),(1675,74356059178275094828277929),(1677,2150158272886700134584118252052486),(1678,4746561748331088942179590742327429),(1679,1556591),(1680,130305551278212),(1681,9334876759545986883717),(1682,70126220951332925597876358),(1683,1031430430090764457),(1684,130618134431408136),(1685,35736074264596),(1686,40878466961410820634091620507504132230),(1687,1008926177124515936),(1688,529893651406141811864989008023),(1689,65289410611503914898604180),(1690,130307430383793),(1691,262470492037476332790507159556),(1692,10201341976),(1693,85765463941141),(1694,589330189420618157237992784041),(1695,4353927054535982243878),(1696,7969961801733610045575),(1697,1067459227310989472),(1698,65289410719601851297374341),(1699,2028486098790218399601680219283477),(1700,35736208482324),(1701,864795044384989340),(1702,9002857885317668872356),(1703,119687567288493311217205314),(1704,8449433044008532385925),(1705,9224480053220697628844),(1706,16913006705),(1707,1139516263136411678),(1708,16779165911),(1710,7969822190145161552008),(1711,4612194982366663966756),(1712,3837251556495415607313),(1713,2150187984958800258232302042628102),(1714,3837161484502867968005),(1715,828761848245551165),(1716,3837386668332997222408),(1717,4353895506245625225257),(1718,463904850171043881),(1719,56629010030645),(1720,1319612968828518444),(1721,1139540463197888669),(1722,56629010030633),(1723,17044108115985),(1724,1949759),(1725,1112492474403037348),(1726,3837251556495415607321),(1727,743162665577013349),(1729,454910296507981849),(1731,3837377684775725506565),(1732,463926292795146247),(1733,11207688247),(1734,727940178934492589958258294790),(1738,1393940871581444104355520597332455419044478980),(1739,160630393045874908299324217344137413836804),(1741,8302030241949530955840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1969143,get4 s1969143 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1969143 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x237443183791171 0x1ffe02c87ff11d6 0x22e632685e11659 0x23e2612c7451339) (w 0x30de494886717a2 0x2662639c3930d61 0x22e64c8895f1172 0x21fc5c8c1ed1721)) (q (w 0x31ee600837f114e 0x210a63fc3791929 0x31ec5c44c37986e 0x1892644cc3718f7) (w 0x46c00a4c8b84b6 0x163c2cc8d36802b 0x64613458f81de 0x6400f8270984f))) (q (q (w 0x216c1ba8910992b 0x199433186b09933 0x32d623184d49937 0x33de1bf81f90699) (w 0x34666018841120a 0x3062174c2e90f25 0xcda6adc37f03f2 0x9c26c0c20b076e)) (q (w 0x119443442a18542 0xaac33d48698042 0xaae10883f5066e 0x153449a88ad1271) (w 0x24e60598064915b 0x80414f82a904e2 0x30de61b88de8553 0xbac13782cb0d49)))) (q (q (q (w 0x241c56288969b0b 0x36465b589289b1f 0x11ba6c9cc251245 0x1f643cd87b70902) (w 0x1ede278859d0faa 0x120424187c70405 0x1ecc243842a8fab 0x1ac43ea846f0f6a)) (q (w 0x121e27887b70e1e 0x12043ea87c70df9 0x14ec2b785d89b33 0x20cc4af8859130e) (w 0x21941f188f89b3b 0x368602c8a2a9b3f 0xbae17982eb0f25 0xbce2cb858d0f95))) (q (q (w 0xba23bacda10ee9 0x22c449142e985e2 0x16442a890b10f2 0x261c2d5887c85e3) (w 0x2a6e54d891c9b47 0x214443a88b1123d 0x9b26d2c059120e 0x1e4c17482c300ca)) (q (w 0x21a2161c2010ea2 0x1c5a434c4830956 0xd1a6d3c6f9076a 0xdd418f8da99682) (w 0x32762648c9c9b57 0x9aa6d6c93904dd 0x36be1008b990586 0x2ada6d6c2011b59))))) (q (q (q (q (w 0x8442788bff0406 0x326c4fa854f0aa2 0x2ade24186df0626 0x36c653582650965) (w 0x36ce13582370f25 0x153c2a884f114fd 0x36de11e83589b6b 0x25162648c9d1289)) (q (w 0x15f46dcc3930fdd 0x247455c88429b77 0xe1c54388389573 0x2ae2543c059106e) (w 0x247443389290b56 0x1b4c38d86089b7b 0x228450d885c8e37 0x21726dfc44b082e))) (q (q (w 0x370620b88a10b56 0x36fc6e084171129 0xb9454389c30896 0xe4c35885e70d4a) (w 0xeac3a48dbd0796 0xb0c6d947498bca 0x3cc10789f48587 0xeb41738db2950f)) (q (w 0x36ce1898331076e 0x36c26dfc26514d5 0x16743f784ef072e 0x3c43ee854b0afa) (w 0x29ac162826e8afb 0x135437d80d7046e 0x15f42a684ab08c6 0x15f624083130416)))) (q (q (q (w 0x153414f84ab04e1 0xcc41c98dbb0796 0xa7e07883130afa 0xbcc37b8cb50a99) (w 0x326c6a386b1053e 0xa7e24087a30626 0xe4e3ac87dd1289 0x1e4a166c2cd0145)) (q (w 0x178438d43cb858a 0x23bc37489d08903 0xe5c358457d910a 0x23ba37dc3550def) (w 0x167c47845418a82 0xd541ca818c8b3f 0x2bc17483191592 0x209444e823d00ca))) (q (q (w 0x152c53f84c909ea 0xcca057c2010ea2 0x2ffc18b8d9918e6 0x86c6b2418d8faa) (w 0xde447e439594fe 0x23d450189268f47 0x25161bf834291fb 0x2e6a53fc37f17f9)) (q (w 0x243c33f86ed1456 0x16436986ff0e3a 0x2b2618a82e69457 0xee467081c3086a) (w 0x1f645cd859d07ee 0x241c3e3879f0dda 0x1624515898d1b1e 0x636242818c97fb)))))) (q (q (q (q (q (w 0x15642898bfd1349 0x13c465982010dbe 0x363a5fec5510a9e 0x2b2419a4c739456) (w 0xc000820f072a 0x26843e3818d0f6a 0x16dc2da855918e6 0x32cc10086df17fa)) (q (w 0x15442a784f10b12 0x2b265158990872b 0x2ff64c185ab10f1 0x32d6231848517fd) (w 0x3c44c88da31455 0x6f429187369acb 0x45c21181db18a6 0x227c37685a50b5a))) (q (q (w 0x31cc42c890f10fa 0x3c437f8d650b6e 0x38c65a855898e7 0x26926d1c5b91acb) (w 0xc4592839518e6 0x16d43ed8c9c872b 0x19ec3fb83b90ff6 0x32cc6c083371826)) (q (w 0x19ee108854f07ea 0x1f6e4828ac51129 0x1fa23fbc1e510b9 0x33ec3f4c559007a) (w 0x32dc2dd85b909aa 0x2fcc10088ad08d2 0x1fee4d286df0422 0xc41008b250cf6)))) (q (q (q (w 0x2b244d24395872a 0x21f233dc54f0b12 0x2164493890f1162 0x19ec07888ad80b2) (w 0x20dc04e88508cf7 0xaac3a887f89593 0xcd4609846d062e 0x1fec108854f0aa2)) (q (w 0xe5433d82110fd2 0xc410086df164a 0x182401682b68557 0xade3a282aa805b) (w 0xe564838ca1123d 0x6363da818d0ab1 0x1c8233dc337041e 0x1fee37f83950da6))) (q (q (w 0x2624208837917bd 0x1fec494885b1222 0x8042dd867b0756 0x184a33dc4f10b12) (w 0x1abc18b83151732 0xccc484820f0416 0x1bb4374868b066e 0x1fec5cd87330756)) (q (w 0x83e1008d571772 0x45c4e886c918fd 0x216c48888a10dda 0x162433d820f1252) (w 0x242c0fc87a2841f 0x21544c189231342 0x32cc107467b80b2 0x83e33d854f0aa2))))) (q (q (q (q (w 0x367c43285ab0ff5 0x1f6c5dc8b9b0dda 0x2a6c66b47a39aae 0x1bb45cd84111b42) (w 0x16ac4824b998dfe 0x2e646cf88650ff6 0x368c3da87fb89d6 0x1b4c3d185bb0b72)) (q (w 0x2e6607980f10402 0x216c48888b110fd 0x31225efc0591252 0x16ec2dc854d0ff6) (w 0x369436987a31732 0x19ec10780f117be 0xc436f87430402 0x83e15b82ab164a))) (q (q (w 0x213a15bc0570961 0xc5c3ac47a39592 0xcd4236883b0ff7 0x8442a7855107ea) (w 0x36ba41dc201121a 0x15fc3588673062a 0x209426a85dd0c5e 0x119423485590a26)) (q (w 0x33ec07180f317e6 0x8443f482011076 0x353c2ce46738dbe 0x19cc2a68c130af6) (w 0x38c67d87510fba 0x1fa441d80f101e6 0xaac107821117e6 0x2c9401882010dbe)))) (q (q (q (w 0xaae3db8558841f 0x1ac428b86170405 0x1fb455b84d5046e 0x1d5c6da875901ae) (w 0xec40c280c5000e 0x22d436f8c9b150e 0x13c418983331966 0x27d4105854f0aa2)) (q (w 0xaac2da818c800f 0x154465984f1000e 0x1b7c64d8a870a9e 0x36fc25840078626) (w 0x144c288839307f2 0x15fc3f585bd0fde 0x36cc6db82070d62 0x3c436f8c9b1102))) (q (q (w 0x38c3a8875719f6 0x80418988b5000e 0x8f4412418d950e 0x1ede2ac83590ce7) (w 0x38c18985bb1b46 0x185c167868e8fdb 0x351c101823d1ad6 0x132c2bf896d0d62)) (q (w 0x20141898c9b099e 0x1ac41cb87ee9077 0xc4c5358617040e 0xcc46dc86b0872f) (w 0xe5c11e8265040e 0x144428b83930962 0x1fac18985bd0a26 0x185c1fb8d1e8727))))))) (q (q (q (q (q (q (w 0x351c101823d1ad6 0x132c2bf896d0d62 0x33ec0788393099e 0x326c3f680e30eae) (w 0x19ca1c9c2010626 0xc4c2ac8359053e 0x3274071875119f6 0x1b7c0c683930a9a)) (q (w 0x1c67d87dd01e2 0xc4c45a8a87164a 0x6360188201041e 0x24fc2a684630f6d) (w 0x1d440c685b51a9e 0x80400380e319f6 0x326c5438b250062 0x83c18988b50dbe))) (q (q (w 0x1e841548748800f 0x8043a5877303ae 0x21dc2d58980831b 0x1cc435986e90e42) (w 0x8043db429f8dfe 0x632154c31308ca 0xaa428885190a2e 0xd3c19684650fda)) (q (w 0x36410883131936 0x38c67d881301e2 0x15ec2ce418d8402 0x6342a642a99826) (w 0x1f7407882110552 0x2fda0c6c20119f6 0x6342da8d4f127e 0x33ec3ab87511b66)))) (q (q (q (w 0x8444fa833101c6 0x2a1c64d88b5000e 0x80436f820f0626 0x2ba2003cb250062) (w 0x1ce4456418d8dda 0x1c5af873d041f 0x33ec3d242a98062 0x15c25743938402)) (q (w 0x121c2ac4057890a 0x154465983330b26 0x326c5438b5f0a9e 0x185a1cbc3130dbe) (w 0xb146d64487847a 0x23406b823714d6 0x1d2c3b183130416 0x1c3c198408d8402))) (q (q (w 0x81c35886f9011a 0x12b439e81d7090e 0x144428c85170b76 0x152c2cb82f30a26) (w 0x1b7c64d8b5f0b26 0x1d2c3b9875119f6 0xc4c45a839701c6 0x20ea046ca870402)) (q (w 0x2a1c07187570e72 0xc4c45a839719f6 0x1cec2de41d78dbe 0x1ba44cc44af8fd6) (w 0xb441fb87390e62 0x82c134826501ae 0xc4c10086df0662 0x9aa06bc5170a32))))) (q (q (q (q (w 0x1e5c11b8a6b058a 0x1be406b832f0782 0x121c10386b10dea 0x144428b846f0962) (w 0x75c25784c90a26 0x1eec046854d0fda 0xe5c0718cfb0eae 0x1c59280310402)) (q (w 0x22d436f8c9b150e 0x29aa046c2a90626 0x1e5c11b8a73058a 0x38c1d983c10eae) (w 0x23410889f50662 0xc4c5438c9b116a 0x80436f80070552 0x12ac12440078062))) (q (q (w 0x11bc046c5591646 0x75e0e185bc81af 0x210c1ba89311479 0x2c6a105c8df11f2) (w 0xa9446e424986f2 0x82e1058b890492 0x16242ce818b03ae 0x1e7c3ec879d0fc2)) (q (w 0x170413682350402 0x743ca83990722 0x5c00180230036 0x1e043c587b301ae) (w 0x80436f87c70f36 0x15442788cb30622 0x35e36f890d0a9e 0xada023c781008d)))) (q (q (q (w 0x1f1c23785130a22 0x43f480470f72 0x32cc27880d7000a 0x80436f854f0aa2) (w 0x62e08d88aa81af 0x262448e89c711d5 0x9263ed898883af 0x35a132c5b50b76)) (q (w 0x35e0038b250062 0x16544ce87450cf5 0x242c5e888790a9e 0xc447888551342) (w 0x31206bc0d7000e 0x5841d7415f82be 0x9c411c82ef05ce 0x6c00e8d8d04da))) (q (q (w 0x70c0af87590046 0x31243c587e10b7a 0x13c43e3879d09aa 0x363c3a28a2a803b) (w 0x80400e85bb1666 0xa9c138401d8b12 0x1c018801c82c3 0x32cc36f80d71936)) (q (w 0x762a78551164a 0x1ed411cc4850ab1 0x237a134c001121a 0x23e2154c8dd193e) (w 0x1b0c154831f1406 0xc7c48842a98d92 0x8d410582a911ee 0x5c011801b04da)))))) (q (q (q (q (q (w 0x8042de815f0eb2 0x1e7426a8c490fc2 0x13c4134801d0b12 0x326c2a88cb30a9e) (w 0x804592800701ae 0x2cca00bc6df0062 0x5c2dd85d1138a 0x16242788269003a)) (q (w 0x326c2a785511966 0x2c9401882010dbe 0x153a00bc0d7000e 0x2c9400b801d8b82) (w 0x15642448666802f 0x163c3f4805717b2 0x1e043df80e101de 0x152c3e3879d1892))) (q (q (w 0x44408d880881af 0xc7c59e8aad169a 0x264c4888c990dae 0x82e02c88f710b6) (w 0x16e42dd82691a6d 0x1e043c5808c8553 0x2d8413487b5011b 0xade2dc85bb0042)) (q (w 0xc7c42c83751b51 0x82c48780590daa 0xb4638a874501b2 0xbbe10088690ab1) (w 0x237a197ca5f109d 0x210a1cbc8dd1942 0x1b5468c88f91b56 0x36410582d1072e)))) (q (q (q (w 0x1f1c04642d180b2 0x804010846304d2 0x23601082010f6a 0x76465d82090fd1) (w 0x326c4c683750186 0x364100828b10aa 0xe66070858e8517 0x5c003803105a1)) (q (w 0x2374562888485a3 0x2c7c44443af8b6e 0x12be60183b39086 0xdfc5dc83dd18c9) (w 0x12bc420888711f2 0x16dc06c83af0e8e 0x5c16885b71666 0x5e0038b250062))) (q (q (w 0x8f418d8bff1ac5 0x16ec55f88810ab2 0xaa418d815e85a3 0x2b64345848682bf) (w 0x105c374873311de 0x22141d7c6ff13a2 0x239423382ab02be 0x1c5446f8ccf0ade)) (q (w 0x1b7c475883f11e2 0x13c42c48cb30402 0xb42155c54f0aa2 0x1b7c55f823b184a) (w 0x153c2a884f11966 0x119c5f1848a895f 0x1e740af87bf0006 0x12bc2cf82691892))))) (q (q (q (q (w 0x32cc36f85bb0ab2 0x153c2a884f10b12 0x1ba434a8a5482bf 0x266428cca5d095f) (w 0x16436a86ff0e42 0x121c30bc7450b3b 0x2e5a339c5130a2e 0x19ce36f8673184a)) (q (w 0x271c4e085191241 0x121c28cc0590daa 0x167c5cb85130a2e 0x6c136467b8402) (w 0x1c3e5db87590046 0x1b7c15586730cf5 0x154427885891966 0xaae100815f0a9e))) (q (q (w 0x1b7c339c90d172d 0xaac3a4c9a10cf7 0x154465984f102be 0x20920afc2010a9e) (w 0x12ca155c021196a 0x13bc5e688b90032 0xaac2a680d70732 0x8ec11e8745133a)) (q (w 0xff455f8bad046a 0x1b7c2ac847f0402 0x23940708cb48ec7 0x333c1f1856f10c6) (w 0x19b23b9c8f10e42 0x23942b785d70a62 0x168443180e1196a 0x23c43b985a70b56)))) (q (q (q (w 0xf8c431466d80b2 0x162406b87210b32 0x1b4c37f866d0a9a 0x23c447688df145a) (w 0x19b610088eb107e 0x2bc0d381ab1271 0x13b427a8353113a 0xaa465a823d0912)) (q (w 0x271c3c880e10a32 0x15643b1866d0402 0x8436f85bb0b72 0x10046cc477382be) (w 0xaa43da80c3175a 0x842ac85b90b76 0x7e457384488f2b 0x261c3cec05906fe))) (q (q (w 0x1e7e4938b8907ba 0x208449082f91ad1 0x12fc0fb864d00a6 0x277c29885d7097a) (w 0x210c48f8bcb122e 0x1e9467b8b888f4b 0x2e6a3cfc79f0b42 0xdfc4d583470d86)) (q (w 0x25fc48e817b07ba 0x1e9602c86d5109e 0x1e542d384630f3d 0x1e9423f82010ee6) (w 0x1d8c36f85590cda 0x57c06c85bb0b72 0x33dc491477388c2 0x16643c8479f90aa)))))))) (q (q (q (q (q (q (q (w 0x15342c480d7138e 0x19b43d2879f0ee6 0x57c06c82010ec6 0x1b7c2ac85b90b76) (w 0x227404f80b08cdb 0x14c41a8b550182 0x323c0ae853b1012 0x25842b78d450bae)) (q (w 0x1e54276846309ea 0x15642dd80d90042 0xdfc0fc89a10dbe 0x30043ce409f91ee) (w 0x27c2a680d70b32 0x216c4c48a631252 0x16e433689a111ee 0x36410086df0b76))) (q (q (w 0xf4507409f82be 0x156206bc23b0163 0x1dec3a7823b0162 0x19b633f82308163) (w 0x185a3b1c0070e29 0x8f424546179646 0x1ecc06b870f0f7a 0x134c4b6846f0f06)) (q (w 0x12044cc47738996 0x9c44c882090696 0xc4418c82e70e8a 0x1d643ab82070d62) (w 0x1b5406c82010dbe 0x2bea173c02108c2 0x3845d6887707ee 0x1bfc522861705ce)))) (q (q (q (w 0x12ac59184850dbe 0x80436f87731602 0xb9e2bf84d30042 0x1a2c3578c070e65) (w 0x120611e84870c2a 0xc436f82e70ab1 0x122a173c007164a 0x326c11e8b9708c6)) (q (w 0x140618bb70ab2 0x1f843f280b10f86 0x80436f82e70b7a 0x840038b250062) (w 0x27c0af86df121a 0xc45928007002e 0xfec53e42e78ec6 0x8f41ac83530d5e))) (q (q (w 0x1f943f887450b3a 0x162436f85130b7a 0x27c2a685590af6 0x1c00b82e70dbe) (w 0xb9e3b18031164a 0x2c8c5db87730791 0x298a30bc23d0912 0x1a4c62942e785ce)) (q (w 0x24823b1c6e914aa 0x169c3b1885319ee 0x167647a859d0f4a 0x167417581610d49) (w 0xc6411b86910f26 0x81c3bc86b1141e 0x12ac3ac87510e96 0x15fc3b984850952))))) (q (q (q (q (w 0x1ff42de84d30af2 0x58610080b10fc2 0xa7c374864511dd 0x2eb41fb84a99736) (w 0x364010816101c2 0x156401082010c2e 0x22141d788de82c3 0x5864868160875f)) (q (w 0xa622cec0591355 0x164209429980b2 0x185e02c89148827 0x29ba348c05911c5) (w 0x16453646a580b2 0x1e4602c8aa28f07 0x2a823c9c05914b1 0x164578479580b2))) (q (q (w 0x1e9602c8ad28f3f 0x2d723dbc05916b1 0x16452e47bb80b2 0x1f6602c8b728f7b) (w 0x2d323edc0591681 0x16456747ed80b2 0x1ff602c8a108fe3 0x2bd2006c0590019)) (q (w 0x16456a481380b2 0x21a602c8a149077 0x42180c0590601 0x164009401180b2) (w 0x227602c8ae68027 0x22ea456c0591811 0x16450e48bb80b2 0x245602c8ca691c7)))) (q (q (q (w 0x22c249cc0591959 0x16468248b180b2 0x26ae02c89ee92db 0x33224e2c0591a01) (w 0x1644a049ef80b2 0x284602c8af69283 0x34f250ac0591aa5 0x16468e4a1d80b2)) (q (w 0x296602c8a96947b 0xbea02cc05914e9 0x1df45fa82e9053a 0x1fa406b86670632) (w 0x1efc1558cb5116a 0xbaa174c0210162 0x35c33383190efa 0xaac65a87bf116a))) (q (q (w 0x2c2a06bc0210162 0x642598dbd138e 0x12a41fb8bad0162 0x16f42cc84ef0fc2) (w 0x167c2bd8201172e 0x27c0b0854d0b12 0x1b7c02a8b2502be 0x1c38482e7002e)) (q (w 0x271c2be44a984c6 0x144c28884ad1572 0x15342c486ff0952 0x57c04f82e702c2) (w 0x1b7c02a8b25000e 0x12a61318709002e 0x643d78d850809 0x13dc27787eb0632)))))) (q (q (q (q (q (w 0x16f41a98359179a 0x1d74289858f172e 0x12a411e8481176e 0x16242bd859f11fa) (w 0x1b7c0b086ff0a9a 0x57c173809f0402 0x2c940038709002e 0x1bea0b0c26300aa)) (q (w 0x35c17444a98632 0x80400386df0ab2 0x16d4384801700aa 0x98c59281610b66) (w 0xdfc0f187a481af 0x21544c6889b1246 0x5842db805501ae 0x237a06bc263164a))) (q (q (w 0x1ac2256c8850a82 0x177c3d784f79816 0x3662288c7bf0f8a 0x122c23187d50dee) (w 0x156464d82370a22 0x140618bb7175a 0x1c36f84ad01ae 0x1c2400b80550402)) (q (w 0x5842d985b50b6e 0xd5206bc263164a 0x185434786af059e 0x36b2167c23d090e) (w 0xb3c0578353059a 0x13d403281cf0e86 0x16dc26a84ed08c6 0x2c940b085b30b6a)))) (q (q (q (w 0x1d943878805179a 0x1d2c3bc8a0f0162 0x80436f8bb70eba 0x8411e800700aa) (w 0xb361318709002e 0x13343308be3090d 0x8f45db875d059a 0x15410086df01ae)) (q (w 0x35e1318709002e 0xb3638489c7185d 0xb3e5db8c2701e9 0x121e11e82cd0959) (w 0x167c3cd8767059e 0x15342c485950b22 0x80400386df01ae 0x16dc384801700aa))) (q (q (w 0x2c940b085b30b6a 0x121c38740d784c6 0x16442cf8269127e 0x153c2a885890b2a) (w 0x80400386df01ae 0x16dc384801700aa 0x2c940b085b30b6a 0x35e0b0874704c6)) (q (w 0x25840b0c64d0f25 0x1b5c23084eb08c6 0x13dc5d644878bc2 0x1c3c3ac82370186) (w 0x9a4266c7af0042 0x16dc26a8d4f040a 0x266a27bc5b30b6a 0x1cec47b8993090e))))) (q (q (q (q (w 0x121e13180d7000e 0x13da288c73b1341 0x80459286df090e 0x35c288826300aa) (w 0x121c39d8016890f 0x17042a6448784c6 0x62a243cb25090e 0x11c358418b8222)) (q (w 0x11bc3d987b90856 0x1fa400280210472 0x19942bf808c808f 0x15436f890d008e) (w 0x11e1318007164a 0x156435884ab0f19 0x15436f82ef0186 0xbbe0108263000e))) (q (q (w 0x30c3d9842b0d61 0x15fc1778ba708de 0x1c59286df011a 0x98c00b80550402) (w 0x242a023c0470042 0x11a046c8f10516 0x840468b25121a 0x1b7c1318055000e)) (q (w 0x1fa45ec8668808f 0xbbe24585588517 0x1f943bd87c30516 0x132c23185bd0fc2) (w 0x2c9436f80470992 0x11e0108263000e 0x60e0c181870359 0x61e1b8837f1081)))) (q (q (q (w 0x23d40d6c7950686 0x1d5417582c1124e 0xa743b680f51b4e 0x9bc3bc87810efa) (w 0x156401e803f141e 0x36400287e90412 0xaac070820e85d7 0xadc27982eb0ab2)) (q (w 0x23402385bb0b72 0x80436f854b0042 0x1c2438017164a 0x1e6a023c26300aa) (w 0x3d40468767121a 0x23610080050002 0x1a9215bc2010ce5 0xdfc36b81170de2))) (q (q (w 0x242c44d8923132a 0xadc42a88f1131a 0x32bc49842b781b2 0x219c18f837517c2) (w 0x1c2a175c8f91086 0x10ae1008bcd0186 0x10ac00c801f1b19 0xbc41798787040a)) (q (w 0x165c04682b70b76 0x11c2a6859b0af6 0x80400386df002e 0x121c1318b2500aa) (w 0x15642428772808f 0x1c59286df04d2 0x23613180550402 0xf1438b82a70541))))))) (q (q (q (q (q (q (w 0x86c50782370f2e 0x15fc35883190ab2 0x1d5c10384d50ef2 0x2c9404687590e96) (w 0x98c02a8201000e 0x1b7c070890d0dbe 0x842a58047164a 0x1c5c39c86788543)) (q (w 0x1fe42028285071e 0x1ac410382050f5e 0x2eb411b8b970afe 0x2345e680c3176e) (w 0x1b7c15085590a26 0x1541008007164a 0x152c023848704c6 0xeac3ce408d8042))) (q (q (w 0x23c44c189230e2e 0x23432f866510aa 0x364131800700aa 0x2bba046c54b090e) (w 0x105c39984490d2a 0x22844dd837f040f 0x216c142c9291336 0x154003808d11ee)) (q (w 0x23624380d704c6 0x177c3e1828b0999 0x1f843f287eb0ef6 0x132c23180210b7a) (w 0x2c9436f808d0992 0x98c02a8201000e 0x2482046c047090e 0xb643ca428b95f6)))) (q (q (q (w 0xdfc0fc879d089a 0x1a9c37488530543 0x23d415bc9870e66 0xfdc37a828b0e72) (w 0x80c0618bad0d62 0x3641008b610552 0x1c243809f0042 0x2341318055164a)) (q (w 0x29a2101c6df008e 0x1c5c1bf83110dae 0x23c464d898d1246 0xa2e32f866510aa) (w 0x245c36b85e102c1 0x58646f891f1242 0x1efc15b85df0d61 0x30c5d6848b07ee))) (q (q (w 0x16ec10082e9000a 0x13ac23181610b72 0x2c9404f828b0406 0x2342ac80d90a96) (w 0x121c23086df008e 0x98c02a800701ae 0x23439c809e82c3 0x1c0238b25090e)) (q (w 0x23d2046c26300aa 0x98c003808d02c2 0xe9c14288f6811b 0x8045cb85990b2e) (w 0x1c59280550af6 0x153424380d704c6 0x1b7c592890d011a 0x80e39c892682c3))))) (q (q (q (q (w 0x2eb435883f7056d 0x2f92142c0d90186 0x14bc25942b78df2 0x80a174c019192a) (w 0x3d439c88f5050a 0x358c15b879705d2 0x1f4c167823b046e 0x2d843cd876b040a)) (q (w 0x15642cd859705e6 0x1b7c0b085bb013e 0x121c02a8201000e 0x11c046854d0af6) (w 0x21e2023c263164a 0xc4436b859b135a 0x26344d0892302c3 0x11c42a88f11936))) (q (q (w 0x15436f808d0a9a 0x11e06b8263000e 0x9aa046c2eb123d 0xd0c222820905ca) (w 0x73c17c80b2840b 0x13d40518065134a 0xb0450784ed08c6 0x1d943bc854d09aa)) (q (w 0x1d2c2c7875915de 0x309c10280b1179a 0x78c20b8bb70eba 0x24a4450823d06fe) (w 0x5c4d088f710b6 0x16dc2da85b30e76 0x8040038b250dbe 0x36406b826300aa)))) (q (q (q (w 0xecc47c4065808e 0x213c0f488388147 0x24c450340b39386 0xdd436b8d51159a) (w 0x23e4421891f063e 0x10445888368839f 0x243c102c31f0dda 0x21640c3898703f2)) (q (w 0x1ce447a81cf04d7 0x35c1318055000e 0x194023860d01b2 0xf6c3cc41cf8302) (w 0x7b40fc8872850b 0x241414288728583 0xba61508732859f 0xbc616082eb913a))) (q (q (w 0xbc44208285106d 0x23436b8187059e 0x1b24584408d9b4a 0x1bb4208818d089a) (w 0x237446f8a2d06f2 0x1540e7808d107e 0x183406c8263000e 0x277a0e7c065008e)) (q (w 0x16f2167c15d1646 0x120428984830ee6 0x2c9405887e100ca 0x309c5e6859b0a9a) (w 0x98c00380550402 0x11c11e8bb70eba 0x36b2058c6df039e 0x13d40d381ab015e)))))) (q (q (q (q (q (w 0xd4c591855909da 0x309c5e68b250552 0x98c00380550402 0x1b7c11e8bb70eba) (w 0x2f342cd854d0162 0x8f45db875d184e 0x80400386df039e 0x2be023826300aa)) (q (w 0x263449181610515 0x2bc42a88f11936 0x98c00380550dbe 0x2c8c4b040af81b2) (w 0x283c029815d0ade 0x309c3ae874b0ef2 0x26ec11e837f176e 0x216c4948989013e))) (q (q (w 0x194057801711ee 0x2c9436f80d9008e 0x98c02a8201000e 0x35c260404781ae) (w 0x27e2c9854e80cb 0x2192057c32f11d5 0x3fc08080f9002a 0x1f3c45d40158ffe)) (q (w 0x544208837063e 0x566d28187011a 0x20fc46e88b110c5 0x153c56d8589002a) (w 0x194131800700aa 0x19ea00ac047013e 0x32cc046c0550402 0x153c04f8597164a)))) (q (q (q (w 0x226a058c04704c6 0xdfc0588879122a 0x2c60238adb00ca 0xc6c06281a91759) (w 0x32d45f18d6282c3 0x80459286df04d2 0xbc20d5c26300aa 0x6ac4c1887901fe)) (q (w 0x2c42dd855902c2 0x27c03286df06fe 0x2b6c5928cb30aa2 0x11c00a854f0b2e) (w 0x2c639c885880cb 0x196131805500ca 0x2c920d5c00d118d 0x98c00388f1011a))) (q (q (w 0x2340b082a8811b 0x174c2b788e508ce 0x23ac41f88f1145a 0x32cc2c4859700ca) (w 0x27c00a854f0aa2 0x15410080070dbe 0x560238263164a 0x5400b801d02bd)) (q (w 0x98c02a8007164a 0xfec3cb4015808e 0x7639e8014802f 0x10a400e8c3505cd) (w 0x5613180d7002a 0x60c2ac82c50ccd 0x1f043a880a1047e 0x1b7c3e58b9713f6))))) (q (q (q (q (w 0x2cc0c38448803b 0x742dc80a31772 0x8041d583c5076a 0x1bd40c6890e808f) (w 0x1fa42f68717124e 0x80436f87cb0ea2 0x15400a854d0a7e 0x36542ac406584c6)) (q (w 0x9ac2f6860d0fd2 0x16e42bf80a30e2e 0x80436f804700ca 0x2a2429f80ef01c2) (w 0x1cec39c854d11ea 0x1540038b25002a 0x2c9436f890d04c6 0x19667e83c6808f))) (q (q (w 0x98c02a8047041d 0x17746c640478a9e 0x400c801f1b0e 0x166c107400181ea) (w 0x11e1318055008e 0x2fca046c3db0891 0x3fc1ed83430412 0x11e43d80468143)) (q (w 0x1e4406bcb3f1429 0xd241a186b507ca 0x1bb418f837501fe 0x213c475890510e6) (w 0x1dac3c3800082bf 0x11e39e80468003 0x10142f3838f0e2d 0x16e42bf87af099a)))) (q (q (q (w 0x8dc11e8d63174a 0x1b7c0028bb7175a 0x153c29f80550402 0x54023854d1512) (w 0x5861318b250a26 0xd4c10683cb04dd 0x8ec3f4803d0632 0x3d45e6876b116a)) (q (w 0x1534236855902c2 0x80400386df0a9e 0x54023826300aa 0x27ec2008b9682c3) (w 0x21645c8887c8307 0x162439c88f5124e 0x98c02a80070bca 0xb0a0b0c01502c2))) (q (q (w 0x1d442f38677056e 0x1d4416141cf8402 0xf1438b420f8402 0x369c2f8820f0d56) (w 0x73e36f87e9039e 0x23d41a1837f124d 0x1c5c39c83ab10b2 0x36400387cb0afe)) (q (w 0x2c9429f85ed0412 0x3bc0e782010ea2 0x2a242a68adb01c2 0x98c02a81610b36) (w 0x2c944868047002a 0x16e43d6420f8dbe 0x9bc39d8bf5003a 0x1ab4289803d0e2e))))))))) (q (q (q (q (q (q (q (q (w 0x22d411d855906a6 0x17a42f682b7041e 0x38407781cf041a 0x166c56d8a890a9a) (w 0x80459286df02c2 0x11c29f826300aa 0x3646b3401d802a 0x21e42cd8adb0e2e)) (q (w 0x2fcc1bf82090142 0x199442a88f11246 0x1c02a801d0cbe 0x7639e801504c6) (w 0x2e6c1cb86451145 0xdfc61b8bb91666 0x16dc5998b89072e 0x34641cb4047986e))) (q (q (w 0x3840238c3717be 0x154003854f01b2 0x742f28263164a 0xf741a14047802a) (w 0x1fa405181870412 0x353c5998751072e 0x355a050c2010b6e 0x28e59985d11a32)) (q (w 0x29fc48888a91335 0x23da0b0cd191932 0x2e240b081cf872e 0x24a457f88f882c3) (w 0x8240b088df1086 0x1f2c3a887e9047e 0x80405185bb0b72 0x11c050c6df0142)))) (q (q (q (w 0x1c592846d08d2 0x7400a826300aa 0x11e2a6854f01b2 0x28e0028d9705dd) (w 0x83433382c50f2d 0x8fc2ac831906a6 0x1d4445a823b0fd2 0x353c3e387c10146)) (q (w 0x28e36f85b50b66 0x586600837f0891 0x584107c4ad11ed 0x16e46de83a70166) (w 0x8f41fb85131ac6 0x2edc5d680e10ab2 0x58610086df000a 0x8f425482ad06a5))) (q (q (w 0x9a636f85dd021a 0x9ae45082071335 0x2e24059837f1026 0x31d45e5428b841e) (w 0x277c2d085a703ca 0x2ae4540891d1112 0x9a414588431252 0x1f2a134c5e504c6)) (q (w 0x1eac13485bb0b72 0x9a2145c4690402 0x60c3c785b90f52 0x8342898667058a) (w 0x8fc2ac831906a6 0x1d4445a823b0fd2 0x58436f828b0f82 0x11a4100846d0146))))) (q (q (q (q (w 0x542a78a890a9a 0x2c94003801d008e 0xe5a023c26300aa 0x16dc2ca8b331912) (w 0x15bc6a240a38b12 0x46c0888b751012 0xa940fc8b9f063a 0x229a0b0cb89030e)) (q (w 0x24a447c83750fb6 0x3bc05041879086 0x16642a880d901c2 0x73c0c38c8902c2) (w 0x11c051858903ae 0x1c00a85e5003a 0x2861318055164a 0x28e59285c1008d))) (q (q (w 0x2dd424283990aa1 0x174c2ac856f12c2 0x166418e87490b76 0x80436f8c7b06fe) (w 0x54592857b0bca 0x75c02a8b8903f2 0x7402385890146 0x286a0b0c263000e)) (q (w 0x3641cc886307c6 0x2a3c02b8b070b76 0x333c2b788e5075e 0x2e240fc816111ee) (w 0x2c9402a82010dbe 0x75c00a80a10bca 0x7402385890146 0x365a02bc263000e)))) (q (q (q (w 0x145411f89851b0e 0x15410086df0bba 0x24a2051c01504c6 0x1c02b88df0a32) (w 0x2840518589003a 0x98c59280470af6 0x202202bc747008f 0x21fc06081ef14a6)) (q (w 0x15bc47b8c990002 0xbdc4d2400190b6 0x1d6411f85590cce 0x10c3e0800101c2) (w 0x1bb42b787cb09aa 0x25842dd85b9063e 0x2ccc48889891932 0x2c9436f88f710b6))) (q (q (w 0x7402a8201000e 0x153c06c8a8900ae 0x11c2a6846908da 0x1a1a000c01504c6) (w 0x27242e7871d0a6a 0x203a021c6d50dfe 0x2714050c00d0026 0x221c0f28a3f18ea)) (q (w 0x1f6c1a340c18ade 0x61e18f837502c3 0x10c2d085a70182 0x2bc46288bd0ade) (w 0x61c48240af8daa 0xbdc33340c18daa 0x169c48485590ec6 0x1d44021823f0b42)))))) (q (q (q (q (q (w 0x12c47f80e10ade 0x153c02b85e50dbe 0x1f2c3e0846d1512 0x11c2a684690b76) (w 0x80459285b9002a 0x22ea070c26300aa 0x38418f8375155a 0x30436a854f01b2)) (q (w 0x15400380af1496 0x36454480570bca 0x5413180470a9e 0x11c00387150002) (w 0x3684398400184c6 0x1bfc4e480af8dda 0x38641f885b1082 0x243a0c3cb6b008d))) (q (q (w 0x272445d423f8e8a 0xa2e1ba8269863e 0x3840238187047e 0x1c00e80010b12) (w 0x1c38a826300aa 0x2afa000c263008e 0x28c5cb8d630476 0x402b80550402)) (q (w 0x11c2a684691512 0x98c5928513002a 0xab600988088553 0xfec1fc828d0fc9) (w 0x1abc44083570b7a 0x31246098985041a 0x5402a82010dbe 0x402b8047003a)))) (q (q (q (w 0x8361318b250af6 0x98c02a8a4b008d 0x1ba4345872a851b 0x11a15bcb9b0e66) (w 0x2952161c0571602 0xb9e37482c58d26 0xa52177c74510f9 0x15bc4af42958ade)) (q (w 0xaa6154855885e3 0x44408431d8dbe 0x169c3b1800d0026 0x35e41a9432f8b42) (w 0x436086823d0d16 0x15bc27e876312b1 0x1bfc38e85d30baa 0x169c3b1899886d3))) (q (q (w 0xda60f2874506d2 0x10c2d387450ec5 0xda44f0888f1132 0xe5e36a85e5021a) (w 0x323c25d84b904b9 0x1ba42eb86b702ba 0x23bc0f283690ade 0x4341c2888511ca)) (q (w 0x1c18e8579072e 0x41a780570852 0x5406c8a89030e 0x11c2a782c3051a) (w 0x16e4154410d84c6 0x43659286df021a 0x16642c782d10aa1 0x2afc1068bad0476))))) (q (q (q (q (w 0x80436f85bb07fa 0x15ec000804700aa 0x8361318b25021a 0x1ba415b84250fb1) (w 0x20fc42988391392 0x97627e894e8477 0x1b5438e81e50baa 0x1ba457e428d8dfe)) (q (w 0x27041ea828d1132 0xd3c214828d8daa 0x179402b8b010476 0x16242bd80a3041a) (w 0x11c0008187021a 0x1540038b25002a 0x11c003871504c6 0x16dc4c1400184c6))) (q (q (w 0x204c0f181f91136 0x17945928d9306fe 0x23c402a8855002a 0x44d08263000e) (w 0xc441e4001803a 0x88c0d640078002 0x364090824b108e 0xc7c37683a506ce)) (q (w 0x2104207809f09d2 0x2764421885b1072 0x135200ac0070002 0x2fa406e846912ba) (w 0x1b7c637854f0a9a 0xc618f8c5e803b 0x1564023c03d0b89 0x37423487cb0ea2)))) (q (q (q (w 0x29c637854f0a9a 0x542d985b50dbe 0x15639d885a802b 0x26e423480471ac5) (w 0x154544854d003a 0x16cc00a834f012a 0x1e5422440158b6a 0x105c18f86ed1622)) (q (w 0x210c41c88410166 0x105c046404793b2 0x243a02ac1df06fa 0x108c66e40578062) (w 0x26ec135408d863e 0x15342348672813f 0x912051c6df014e 0x1d5c0ec878b0512))) (q (q (w 0x17744df86130912 0xb2c6c481d8814f 0x2014053868f0512 0x31bc2a780c312ba) (w 0x177400086df0d62 0x177405386b0821b 0x436196810c814f 0x1a2c6aa8bb90e65)) (q (w 0x31bc2a780c3014e 0x177400086df0d62 0x112417e8aee814f 0xcb4053810c830f) (w 0x1dbc1b9808c814f 0x266402b888911f2 0x24a41be809e80af 0x15fc05380570e72))))))) (q (q (q (q (q (q (w 0x405184cf09a2 0x540038001008e 0x11241e689aa808f 0x2cc20b8057889a) (w 0x2364ee88431072 0x22844c4805510fd 0x1e5c1a88b44813f 0x19438b867714ae)) (q (w 0x1d2c3ab83190f42 0x2542ee84890d62 0xfdc02b4065869e 0xfc09d8353037e) (w 0x27c0328d951062 0x25419686df06fa 0x39c4dc8c6f069e 0x1534234854f01ba))) (q (q (w 0x27c4944057924e 0x39c02b873900cb 0x144c5cb857f0a9e 0x2342a689b908d2) (w 0x54023834f012a 0x2ef200ac0070002 0x63410e83d90d6a 0x216a023c31f1176)) (q (w 0x11c48740578162 0xdf4023408d86fa 0x28c39c89108147 0x11aa046c007011a) (w 0x1b7c6638a89003a 0x39c5528342814f 0xa3c10e854f01b2 0x23e418f83731176)))) (q (q (q (w 0x1c02b80a7011a 0x5600a85b90b76 0x23d2046c47f0ab1 0x22d468d410d81d6) (w 0x7660758524835b 0x5600a80570a9e 0x83646f8ca51085 0x113422482fd0f3d)) (q (w 0x7cc11dc3770822 0x2a2c46e88eb048b 0xbac467426b81d6 0x227c20b82e88513) (w 0x105c0c342a9930e 0x1ce445089891846 0x4d405982890552 0x44de8c3d158e))) (q (q (w 0xc4c45a4187802a 0x3c448a887c8553 0x1d0c15bc8f5113e 0x14fc0d642c3830e) (w 0x27dc4ec88db0626 0x80400082c30706 0x16cc2da8015026a 0x245443041ad8a9e)) (q (w 0xb0e44188bf01e2 0x1ce44c4843312c1 0x416182b71512 0x4d40d680b3030e) (w 0x207a059c0d9002a 0x153a0c3c0010706 0x130400a81870166 0x61e1548cfa8167))))) (q (q (q (q (w 0x6b639c81f9130d 0x1ce40d682eb130d 0x6b606c8001137a 0x2624161c1f905d5) (w 0x44de80d9035a 0xb2e1ec859c835b 0x1122168c44d089e 0xbf418187950b3a)) (q (w 0x6b42a742d185a2 0x22c415488c0835b 0x2d7c26a886119f6 0x236c45f853f0a9e) (w 0xba609a82010002 0x16dc5168b5f0581 0xc7639c898685d7 0x10cc39c8a8912bd))) (q (q (w 0xbac2a7831d01b2 0x2a244b042eb8b6e 0x153c4c480d90866 0xba4175898903f2) (w 0x16dc2dd85b9035a 0xba41c180150166 0x16ec2db8015035a 0x5626080b30b72)) (q (w 0x33bc07383db10f9 0x2ce06c899110b2 0x216c67780e71801 0x7a442e41ad9326) (w 0x21ca174c43110e6 0x2ca175c97f0a56 0x3640d680070e72 0x1e52059c007002a)))) (q (q (q (w 0x2cc2a741ad8496 0x4c00881aa8167 0x113c181859c86a3 0x76402b43698892) (w 0x207a059c54f0166 0x167439841d98002 0xf6436186c9070b 0x89436b8cef0692)) (q (w 0x26221cbc3831322 0x36416187430e72 0xb0e06c83970706 0x10cc4af8da30a99) (w 0x7b461e8987056e 0x1b7c47a80f110fa 0x3641c181350402 0x28b407882c0856f))) (q (q (w 0x76416182b6872f 0x1d0c15bc0150166 0xebe39c88f68733 0x1ce4450891510fd) (w 0x35942a643b38706 0x1ce44c4843312c2 0x80436f83b30b72 0xebc0788383026a)) (q (w 0xb0c15b8399072e 0x2cc0ec80d9002a 0x2c8c49040158a9e 0x230c4ea864f0167) (w 0x5426041d9923e 0x1bb408b8a00802b 0x1fc05481bc856f 0x217c08b842313a6)))))) (q (q (q (q (q (w 0x367c546407f8dda 0x2a64328bb9110e 0x22d436a83dd1875 0x156400e82ab095a) (w 0x25436f80a90a9a 0x39c06c86ff031a 0x7425641bd81ba 0x1c245c481bd06fa)) (q (w 0x33ec5fd41bd800e 0x3ac42082c38552 0x1bfc0c68095037a 0x16dc2da85b30a9e) (w 0x12c13541bd802a 0x9ae07386ff031a 0xd3454589151109 0xba607380d905d2))) (q (q (w 0x2a2a053c5b9014d 0xe6606c88eb0506 0xdf417485bb014d 0x1c245c4826b0732) (w 0x20da053c5e5000e 0x3ac078884f0506 0x153c2f280d9014e 0x21d2053c015037a)) (q (w 0xf746778897122a 0x39c075877f06fa 0x16dc00380d91a72 0x6f600a80a70a9e) (w 0x1c243d180f11711 0x274545426b81b2 0x3ac06c88ed11d6 0xf74677877685d3)))) (q (q (q (w 0x36413580e705d2 0x15540de854f0e12 0x29e0538007002a 0x33ec45f89f70699) (w 0x26fc234848909aa 0x1ba4345854d11a6 0x78c20b8b9b0e66 0x80400086df1106)) (q (w 0x16cc2da85b7026a 0xc844d541bd81b2 0xf741a183470c2e 0xf444d5426b8daa) (w 0xba60f18a0506d2 0x2a21a6c383110a 0x9ac1a680f10586 0x80406c81bd0706))) (q (q (w 0x1bfc0c680a7026a 0x16cc2da85b7002a 0x4c3f940a98a9e 0xb0e4e281bd801a) (w 0x2c142eb85a10a62 0x2a24464856f199e 0xece00088cf03f2 0xed62ce89ab0899)) (q (w 0xf161b483e107a2 0xe0c06c826b072e 0x1a6c30d8276872f 0xa3c181821d149a) (w 0x138445186870e5a 0x141c0fc81490b5e 0x9ac4f180ff06d2 0x1bfc36a83dd138e))))) (q (q (q (q (w 0x28b41e243c78706 0x7e41e243cb8706 0xe5e1cb854e880b 0x5405380a90766) (w 0xece00087608153 0xe0c215cac704d5 0xf140f189ea8863 0x10c41a68a7b0706)) (q (w 0x5405385b70766 0x21841f185f6869b 0x36415088bf01e2 0x5ec2ce87330a9e) (w 0x446888cf0da6 0x26ac2ce84468543 0xf741e38d2702f6 0xe5c15043b38706))) (q (q (w 0x29c00a80a9069a 0x349c3818ad0814f 0xbf443589ab10d2 0x2a636a83dd1832) (w 0x113c22484071355 0x1eec4d58b8a8543 0x353a1a6c2a107a2 0x22d43a8854d08d2)) (q (w 0x23e41888225123e 0x191451483470686 0x39c07480dd10ce 0x4461891301b2) (w 0xe5e10686d51086 0x130c155801d13a9 0x11fc23080531062 0x15344dc8cb5122e)))) (q (q (q (w 0x2482155c91301ba 0x130c32889d5003a 0x4ec0e988210106 0x11fc65a89170556) (w 0x23e42a689b908c2 0x153c06e839706e6 0x16fc2da85b30ae6 0x446189130aaa)) (q (w 0x219a00ec20d1086 0x247452280839756 0x1bfc421820d003a 0x2fc200ec015014e) (w 0x1f6c64241d3814e 0xc8457e420d8daa 0x23425f42ab8d86 0x169c2e5847d072f))) (q (q (w 0x245c4ef80850086 0x2bf437489211646 0xd1c112822307aa 0x1b7c0f282ab0692) (w 0x230c10686d5123a 0x8745df43c78002 0x33541a189e30e42 0x2ca218c6d50dfe)) (q (w 0x10945cd80b38dd2 0x2ce0598afc888b 0x10c41ea87bd088a 0x8341e38433122e) (w 0x36448e80011186 0x1c843698a1a878f 0x13f438e44318dfe 0x222c55386b31796)))))))) (q (q (q (q (q (w 0x1bfc2128cff1736 0x111405780b2888b 0x10c41eb83eb0f06 0x28cc2ea85d313be) (w 0x237c07888671536 0x247437f80d9078e 0x50462b869a878f 0x5062ea85d30a3a)) (q (w 0x5400e83c70a9d 0x2ca1e3c0a703a6 0x277c1eb8783088a 0x28cc2ea85d30862) (w 0x36407888671536 0xf1c4fb837b0a9e 0x230c00e81d3123a 0x560008015014e))) (q (q (w 0x210200ec6b313d9 0x34c2053c8dd01d6 0xc941d48367035e 0x2ce37680590532) (w 0x74e41c80eb1109 0x15621e3c1db00fd 0x1a222c759007a 0x52231c37506e6)) (q (w 0x1114676446b8e8e 0x1562222c6df01ba 0xff455f8bad11ae 0x3242240cb9709aa) (w 0x193c2fd44858ca6 0x3400882ac890f 0x12265b58014855b 0x91a245c56f1a65)))) (q (q (q (w 0xd641fd84a98c1e 0x111426a43fb86ae 0x3ac47544ab972e 0x1e444d444ad909e) (w 0x49c090824b1012 0x1bb421189d306ce 0x292c00a4121863e 0xfc1ad8730824f)) (q (w 0xd6e43b88250dd2 0x39c25dc747133d 0x49e00a81270a9e 0x15641fd83f90df9) (w 0x3d400280c3175a 0x28fc63a82c2800b 0x1202061c56f03ca 0x220c07ac5bb0b72))) (q (q (w 0x10c2d085a70186 0x233c46088c90ade 0x122400a80010dbe 0x11ac09381350402) (w 0x10c2e583968187 0x2a442b780850866 0xe0423086df0182 0xb0e0f284328183)) (q (w 0x340098801111a 0xa342d085a70022 0x16ec4df8b010702 0x1b7c28785130a2e) (w 0xa362f284650852 0xb0e42e82c310d9 0xe040f2843312bd 0x16e43a28987113e))))) (q (q (q (w 0x364060828d0902 0x80424480150dbe 0x11b4061846b026a 0x49c2f2846508d2) (w 0x17742f940c38a9e 0x30e061854c851b 0x1b0c15584251735 0x1b5466a83490f7a)) (q (w 0x12061c08397844a 0x3643a288d91322 0x10a400080c30a9e 0x30e0938489002a) (w 0x1ef437f86ed01ad 0x153c06c8160824f 0x30c231831f0daa 0x43442c40c38912))) (q (q (w 0x20dc078883e821b 0x3ac42841619516 0x1d1408644c191da 0x5406184c98a9e) (w 0x133611f80148997 0x2a3c14ac1ef0529 0xa5446444cf91d6 0xfec2ac4295919e)) (q (w 0x24345cb857f0d62 0x115c00086df1102 0x1d5c3c581870fd6 0x2542a680210552) (w 0xc4c440854f01c6 0x133c2358015099a 0x122426580c30a9a 0x3fb88d6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,57180443811881),(2,2476732816170026592050177164159856742001121577708049047556),(3,756688307261988949),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,32040371570447552690692160),(11,122105418783589787358388268),(14,1112492474403037332),(18,7674638256168252850309),(21,7969880750134456926341),(22,604186074244249544311061151885),(24,1040437629077069993),(26,604186074354943536044875022504),(33,76472970819353783790280885),(35,869295895434666153),(37,9334872255941459755036),(42,8301904127414525747357),(43,16912678936),(44,7010591510957923836054),(45,46731995848709),(50,623976489928727216567789797404),(53,7084310912915574169664),(63,55617339971800228359774356),(65,7084252336429577273369),(70,13355630679),(74,1491011),(75,4462669916623847844076646281920645),(78,626466879183574066222173716628),(79,623980117149110595602885099548),(80,8043708269823003770934),(81,106115154485417),(83,6715425574331791884309),(84,76472859994754359898742944),(87,16778715308),(88,10201571352),(89,340317927623949055728903462128794763272344),(93,74355948497810652570968233),(96,2821354635376364161998024171767772275527950390),(97,54707804515732190803976277),(100,837758051981418645),(105,68010194790009567702106260),(107,75566940352761537215455404),(109,168797668150216573936684183442075429158916),(112,8117252007748908253208),(122,160630891404973661744994152093211894734852),(131,98966516727957),(134,810731503327289365),(140,69823768090473733498855577),(144,623977397139857506920849186940),(147,76471531788648106408951980),(160,325347331776384351882660129466678932349077),(175,67705896862850665047883800),(176,810733705034899477),(177,66497856833787026402869393),(183,70126110225837986101665990),(188,972895730904801415),(189,139103590424749),(191,65893578449967793822720146),(193,144295676237479092629783422816950273032236),(195,123615875171906914477318165),(196,1139544860908855453),(197,8264965587876461969504),(198,16778797239),(204,2150185508172285532132468093820948),(210,20605427521471732980563638494874009620),(213,65894058146388948185825332),(214,7121294493398921978023),(219,8301750990182512992398),(220,7010483411371720622227),(222,8043708269822064246824),(231,810716106943021108),(233,6641539518845151330325),(235,8265132205116064530484),(236,8597047484458526572584),(240,1013430876397641885),(256,548888),(257,12885925952),(258,69520355899816578330722464),(259,69822587354719134703411324),(261,76167787430468789033402392),(262,9334881264245931319444),(263,6641386368968620933150),(266,454899300049461268),(267,722988418740655753939327975428),(268,10773348923201055662084),(269,247610980067397176060280905734),(281,8412530502476195242009),(284,64877025107975),(285,869295344739156125),(287,12214345782),(290,1013416031312748701),(291,10847144907794660253702),(292,1008874492694806558),(302,76473782561670766584889553),(306,8264699843608314503222),(308,1139531664353321141),(309,9334921797192333467796),(313,833265998501306502),(314,17044108091400),(321,9335079445720085012628),(322,9002880403315805626516),(323,292185889495310207192488157204),(324,3914960670149321575993781892415528),(325,1139531664286195865),(326,468430992873914404),(330,76470756903783322289242152),(331,46732801155080),(332,12483674284),(335,9334908288587172413468),(336,7121289990349184639136),(338,8117436687227991064630),(340,47832447229959),(341,9334917292493194551454),(342,1135026966690889852),(347,101167351980185),(352,869283249036984348),(353,4563997773838954817330486108733468),(354,139104731586767),(355,35667149065299893718212646),(357,106115691421877),(358,1139531664151019548),(359,31905204258392112301820115273258819648),(360,869295895300350112),(365,9076626847213997645974),(371,16980435151),(372,9334921797191528079513),(373,554655474949129313402942652444),(375,10469515292),(376,1013429223438549064),(377,119688268305299409180672066),(381,277330607695589446404865884176),(384,106115355779217),(389,1139516820744765464),(390,105564995911824),(391,123159329702032),(398,15033409632),(405,100067639189659),(407,9335065932723051692134),(416,74357940935336640959070380),(417,846777897163456660),(422,9334921797192467685536),(424,981897982156111924),(425,4161200166),(429,340308288935855189304779622224553329180676),(434,855785096552431766),(436,869298094524932256),(438,9076653868811761819798),(450,137455463833772),(452,105565196886068),(454,436901396361715732),(457,160630891384678872741281714289239547617286),(458,1139536056761712694),(459,5132016664297093884500533201543316),(460,5132014188719098807328698655776789),(463,1130533811484336284),(464,8781695141208258961583),(465,139102985756733),(466,106115154485398),(467,5608368697541545656344),(471,138550545621044),(473,1139516820744904857),(474,7121280983149191700640),(477,562985691106394148),(482,1139516820946231456),(483,55617339971799678469742740),(484,1947346557761475259192859433156612),(485,626455997190787883948183126068),(503,1135012671898681500),(504,9261130317297867784340),(505,1135011022027219100),(506,3984965149811403989012),(509,4624840047261130333124452330168405),(514,9335065917328412975257),(521,106115691282591),(526,9224218816401206665373),(533,76471679362599595767726165),(534,15906668685),(535,12080619572),(536,9335043396579886342292),(537,68009493773195773224362132),(541,64987179224159199817810068),(545,118761685704851),(546,8295720955152477789341877734121476),(552,46733807820825),(556,108311694327940),(557,109411205955716),(558,116008275722372),(559,124804368744580),(561,6826119565517125247061),(565,32040371579456401548435541),(567,11953940561512800755716),(572,112163609419908),(573,125357748953253),(574,125358017388676),(576,626466877965944835573003002004),(578,4949474980584754675682891867127956),(579,9003051565391419875492),(580,76166237813891858655010901),(581,68009493705636830541693076),(582,15053002578593220976646),(593,963883583378350214),(594,1035941177416278150),(596,88859700516782703827542022),(597,9683518912409016312699511052106507168000598253572),(598,8264952076524132671509),(599,16980435119),(605,12147236892),(608,8412526029114077519893),(612,810731501985112129),(613,45943092323526129287356501),(614,450642214671448867615971909686),(618,15053020595190753755202),(620,112709740839044),(622,6789194545579405934629),(623,113809252466820),(625,3726625148993387438100),(626,120406322233476),(627,64987179224159200287596694),(652,1139531664151330880),(662,4169432575156343218193),(667,7969916788280344584325),(676,119861130453138),(681,118210990121095),(687,118761685827734),(689,9335065929974206136480),(690,1013428127551529110),(704,16913375373),(706,120960977617050),(718,12953575596),(728,22541666254855),(753,1013428127148531847),(763,1139544861244358813),(770,1062977070777794724),(773,8560329680133324923046),(776,35667370430758769629257801),(787,1071984270166769830),(791,59380540940324),(814,307041168638452088749129302044),(821,8560262142083443769477),(822,76473302878739515617616004),(825,2393586805536950568140959593807902),(826,137454927274174),(829,262472306053458115183942058014),(834,138554371768492),(835,130307430383788),(836,138554371571884),(840,8523251547150365327510),(845,131407076245678),(852,3186971),(877,454892702778335252),(891,531478636327821362),(902,5704802357),(906,12080128052),(909,76473007717346079250292900),(913,139104060407996),(915,382838957366747161),(921,1949886),(922,1134992875521220628),(933,1751936540138848260),(934,53332018438164),(935,1769950938648330244),(936,1787965337157812228),(937,869298094524981415),(938,1751958533056086060),(939,1823994134176776196),(940,1842008532686258180),(941,9076897086833690296498),(942,64878098964487),(943,3252489),(944,11275083816),(945,1139537713949147248),(948,3219733),(951,8523260544995784310824),(952,3350811),(954,824256599887757462),(959,12080390196),(961,139100905914525),(964,3285287),(967,1769972931565568044),(968,103915996954781),(969,76171329691790631067287748),(970,106115557138606),(971,1819512527466643500),(972,9002880406064719110292),(974,8301904131263621701780),(975,106115557081245),(979,9335151500555947638804),(982,32038895686789422668677150),(984,1040449724912705683),(986,2150183033198643116711202311913476),(987,8301904129064263057567),(988,3318085),(989,139101174472878),(990,139100905971886),(996,56631627399206),(997,14610298737421724516418),(998,60480052568102),(999,8449437548707872874653),(1000,8117436686676624883865),(1004,135251608567967),(1005,1139514621923090613),(1007,8265132236456240054368),(1011,3318111),(1014,828762948898226326),(1015,1837536825943212090),(1016,7121298997548305088657),(1017,756685010740740136),(1018,1026940575633997924),(1019,8301759998481479745564),(1021,15089733919010300411908),(1022,828762948696899734),(1024,900800198816596040),(1025,80273342496852),(1027,864771401797632064),(1028,1134987379439861884),(1029,80273342496880),(1030,963850593599782998),(1031,819735405523927094),(1032,1035908187637710950),(1034,900803498021822473),(1041,8302007725051778171037),(1042,252563344724350999821138575364),(1048,47832446869511),(1053,869298094524858513),(1058,8449455565305607004329),(1067,8302025742745802571921),(1071,6752269527285920596103),(1077,1139511872942645421),(1085,1024107),(1088,391848905400533023),(1093,14027448510),(1102,7121303501147932459156),(1106,139103657713870),(1109,1008886589873487968),(1110,8043748802220925706372),(1111,9261296962578238447728),(1112,106115154288793),(1113,563012082607079492),(1114,47832447205383),(1115,75566645344482791060209831),(1116,7305658312306623021128),(1117,101167352135852),(1118,1139494272232570904),(1123,810728206269186100),(1137,58337607600939420448153748),(1145,19608263125812468257639789166294745094),(1149,138554371571901),(1170,139104597278781),(1173,70126110225834137407889544),(1174,4665489063924366747346849066451097),(1176,7084373967159050666048),(1177,1108005919353659542),(1178,3984965149812410720297),(1180,604173076889564994062798725297),(1181,74357424381469331744735432),(1182,1134992872366907445),(1184,981897982156251301),(1186,7121289988698641997972),(1187,8560329705973257527462),(1189,8560329705973257527465),(1190,7932964725840985636894),(1191,9335178535359596953804),(1198,123617018951115823372189700),(1206,9335178535359059845294),(1212,137454927143102),(1218,468429893161099341),(1223,17613609726801645310645872814238875652),(1227,7969822193993922060423),(1231,99512245297180),(1233,10404369016175280226331),(1235,126456051867702),(1237,106115355779241),(1239,118761685926086),(1240,1949907),(1241,118761685434515),(1242,64875347238965),(1243,118761685926038),(1244,5839044663),(1247,4353927054535982620742),(1248,139104597278908),(1249,869283249036984350),(1250,1013429776953188487),(1251,139102986444981),(1253,977365238222061640),(1254,977365238222078024),(1255,7969961824273598365831),(1256,137455463833759),(1257,828762948696793238),(1259,833250047998476328),(1260,833201119059836952),(1261,71637267518359673010102420),(1263,8006751703237483102272),(1265,139104597409980),(1266,9002826357370357186621),(1267,70126220762173494038659208),(1268,1026943867390058592),(1271,1013429776952729733),(1272,106115691282516),(1273,8006589573650897764380),(1274,30240126828564),(1275,833250047998459944),(1276,139104663273524),(1277,262470492037476332793191841836),(1278,9002961468658854166676),(1279,6936804533563641110676),(1281,1139548159443738805),(1284,7010591510957722353799),(1285,32989040254996),(1286,8449437547607555735699),(1288,8301904129064263073949),(1289,1139548159443640477),(1290,1126035162746249388),(1291,833250047327371304),(1292,6825997952930667626524),(1293,76472970796818189708927124),(1294,71939646596761015184359593),(1295,65289410679057909309161607),(1296,125354526973976),(1297,139102986346653),(1298,571989054014914226403918659716),(1299,8781695141206178586793),(1300,9334881264245931221140),(1301,1139536614570983478),(1303,725163659089313856),(1304,7895931627206777421888),(1305,725165861937872960),(1306,725165861937872926),(1307,554661821809682296806736838804),(1308,950360688727212182),(1309,1139534415481462938),(1310,477901076598062975933941399685),(1311,1013428677374107801),(1312,712774),(1313,8523301086745796616327),(1314,1139548159779184797),(1315,139104060407987),(1316,1126020867819806867),(1317,10201079832),(1318,8560158544446727987336),(1319,7932928714643804045462),(1320,9334921797191997825177),(1322,16980558062),(1323,2393586807651500715191901595156484),(1324,1040433780048076967),(1325,76171071437359852419358856),(1328,32989040255012),(1330,76473561146694288360972484),(1331,9335097462319832735908),(1333,531458844581601318),(1336,75566866777478066511241399),(1337,3837377660034230853670),(1339,76473634987712128990462130),(1340,50583239565341),(1341,53332018634781),(1344,8412616123095850721344),(1345,47832917008437),(1346,16845750444),(1348,55531511914569),(1349,810733700538114069),(1351,8412616116498780954676),(1353,46733808017437),(1354,9002857885867559002276),(1356,382836208453320729),(1357,9335047902374241239068),(1358,9003056068993059692581),(1359,35667370430758767011749926),(1362,7084401004151520624668),(1363,990912328638914717),(1364,7379400237759766667285),(1365,702623120225411093),(1366,9002839869819446468756),(1367,382835108740366361),(1368,139101106257950),(1369,756683907134595081),(1370,9335097462319832473764),(1373,4949482415780776796520441406890021),(1374,9999482905),(1375,391848905400434719),(1376,139104731644094),(1377,382838957232504861),(1378,16980041887),(1381,7084252354570109820981),(1387,7932955736241568268438),(1389,68725181227028),(1390,8523413684433733386406),(1391,72240439020971640621367440),(1392,16980435134),(1393,1040451924943102153),(1394,55531042054164),(1397,137453383458999),(1398,9335151503865019818162),(1399,869298644079460476),(1401,8412616123095850680340),(1404,9076694401758298259591),(1405,16779108542),(1406,9335160492370966266014),(1409,15033958496),(1410,9335065929974206242976),(1414,7969822190145161576581),(1415,6936804533563037032601),(1417,9261364506677715837076),(1418,711654505246302225),(1419,8523251547150365376687),(1420,12886376500),(1421,869295895434641574),(1422,66497856896837421320347796),(1424,105014636109975),(1425,6912925769),(1426,770135),(1427,73753035317191151377784965),(1428,1071983718196297894),(1429,1022420481855627428),(1430,1044962122311188646),(1431,1022418282630906004),(1432,1126035159524974767),(1433,9297717489193711812632),(1434,1067476821242126496),(1435,869295345544609958),(1436,15301681193),(1437,8523224525002509566087),(1438,8449437547608159715461),(1439,9076874545743393079471),(1441,73751411787513494880100505),(1443,8523251547150365401238),(1444,963870386419851397),(1445,70124486763719268796407943),(1447,4624934138867132626823659052572820),(1448,463926292795432998),(1449,68725181546525),(1450,1134986279256465449),(1451,79170474745897),(1453,85772108734599),(1455,68725181423645),(1457,73753035317191152250495140),(1458,16779231295),(1459,1126035154692137010),(1460,6715425555641906241567),(1461,2064449),(1462,13422633001),(1463,1013428127148458119),(1464,9261364533069014925476),(1466,9298185943824139460677),(1467,123158188236896),(1468,4058752127208035762214),(1469,9335097462319832539309),(1470,125356406022196),(1471,125356540239926),(1472,15302459497),(1473,138553766936681),(1474,15301681236),(1475,15435898981),(1476,869278299288141848),(1478,98414210039863),(1479,9002857885867424759941),(1481,3726656680789190877209),(1482,130307430523045),(1483,262472306053458110236139733022),(1485,16980558014),(1486,120410953269398),(1488,702607724915138581),(1489,1040450275608019076),(1492,6376054863),(1493,50583239368729),(1494,64875347238931),(1495,968380035039142047),(1496,9999917124),(1497,10804731924),(1498,16980304062),(1499,64874877337619),(1500,106115690315806),(1501,46731391868947),(1502,9002880406064719110308),(1503,130307430523052),(1504,16980492503),(1505,1139544860908814523),(1506,139102650900639),(1507,1013428677307007121),(1508,972895731106570441),(1509,981897982156210240),(1510,163423802254450952530827460612),(1511,9297992271997732044824),(1513,14831755284),(1514,869298093987979421),(1515,7932969250889076744342),(1517,6752323580377926148246),(1518,4612194982366664212548),(1519,9297717494691404152856),(1523,65288783476248604302254213),(1525,869295345544495252),(1526,9335020885181033152542),(1527,65289927187903518518485139),(1529,58830852235300),(1532,72240106916522971331068040),(1534,1139532208941039644),(1536,869298644079050780),(1537,1139516820879220884),(1538,16912228436),(1542,486445941273698372),(1543,139104060186805),(1544,1139516820879220900),(1545,468429892825489444),(1546,486445941139210291),(1547,869295344537772182),(1549,869295895434543254),(1550,3837283095438648746009),(1551,108312969494662),(1552,328785314934104084),(1554,876609),(1556,1044962120431952038),(1557,794708),(1558,8117432183076997267520),(1560,74356870862035935812698271),(1561,1126035162276544687),(1562,16913006689),(1564,1139544860976062652),(1566,2064481),(1567,9039945028248259469462),(1568,981902380337037398),(1569,3837386668332527419400),(1570,118211594469526),(1571,46731391901721),(1572,2515281263158786803703400460992540),(1573,9261364504478491115668),(1574,1108004270019068039),(1575,74357498235999620187865238),(1576,3837386691973973729321),(1577,119860593524848),(1578,8560262140434175893637),(1579,8523224525002509721750),(1580,137455464136910),(1581,1013430876330598560),(1582,972895730502393991),(1583,1040437629077045417),(1584,7895909072374262341653),(1585,68725181227033),(1587,1139540462862327995),(1588,139104194715838),(1589,8560329707622726180999),(1590,35737819201567),(1592,119861130453143),(1594,1013428677307343008),(1595,65289410679069454651039877),(1596,3837377677628094857224),(1598,9076811512392851906713),(1600,9076770979996205768857),(1601,125355600715816),(1602,9002857885317668872340),(1603,7785431306752970793092),(1605,74357498236005667501957255),(1606,6510272543),(1607,7969822190145161560199),(1609,2028404386586195586886435954900998),(1611,92366023761960),(1613,7919722546),(1614,12839492374438441771036),(1616,16980123831),(1617,139100502753310),(1620,118761685328007),(1621,8117436686677362835496),(1623,8449437547608159789189),(1624,508966138433806372),(1626,2150158273491421285300415744196626),(1628,712771),(1630,46733808017433),(1631,4362518558),(1632,4161200181),(1633,65289410679062857581273238),(1634,29139205857305),(1637,46732801212441),(1638,17044376592404),(1639,1013430876934512793),(1640,1044962122311262409),(1641,9076838533990616129671),(1642,8449455562006065258644),(1643,9335178535359059951789),(1644,119860593524820),(1645,1013430876934234269),(1646,8523251547150365376678),(1647,1071984270166999238),(1648,382841706011574301),(1649,382841706145816605),(1650,69218973103236599478550661),(1651,40134322102289),(1652,8043649699386536173714),(1653,328801260268757000),(1654,35736208482312),(1655,8449478083853298245780),(1656,549504032302358581),(1657,1139540462862344349),(1658,626473225859560463716573192213),(1660,1040457421293019305),(1661,15089819494550180372486),(1663,1728702),(1665,15435898953),(1667,61576208130069),(1668,29139138748441),(1669,120411020517574),(1670,1013428126947401881),(1671,262463237744553761983627837444),(1672,16040902799),(1673,1071983720276615337),(1674,57128534157826009028919432),(1675,74356059178275094828277929),(1679,1556591),(1680,130305551278212),(1681,9334876759545986883717),(1682,70126220951332925597876358),(1683,1031430430090764457),(1684,130618134431408136),(1685,35736074264596),(1686,40878466961410820634091620507504132230),(1687,1008926177124515936),(1690,130307430383793),(1693,85765463941141),(1695,4353927054535982243878),(1696,7969961801733610045575),(1697,1067459227310989472),(1698,65289410719601851297374341),(1700,35736208482324),(1701,864795044384989340),(1702,9002857885317668872356),(1704,8449433044008532385925),(1706,16913006705),(1708,16779165911),(1709,9335065917328211706009),(1710,7969822190145161552008),(1711,4612194982366663966756),(1712,3837251556495415607313),(1713,2150187984958800258232302042628102),(1718,463904850171043881),(1719,56629010030645),(1720,1319612968828518444),(1721,1139540463197888669),(1722,56629010030633),(1723,17044108115985),(1725,1112492474403037348),(1726,3837251556495415607321),(1727,743162665577013349),(1729,454910296507981849),(1733,11207688247),(1735,1139536056761630750),(1736,16913006716),(1737,1572971),(1741,8302030241949530955840),(1742,66496823541364131321020432),(1744,12819292332),(1745,160630891384671444496140338824457916506133),(1754,247613700187371261035693522948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1969143 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168408781150355 0x31d42e9848b160a 0x11a407a888503ca 0x23ac54788ed0ade) (w 0x3c4177410f917e 0x436f83fb021e 0x8406c80950912 0x54061854f0a9a)) (q (w 0x86266846b0996 0x43e00a80c30e29 0x45651a87f710e5 0x314a0d5c74511b1) (w 0x109467f888b154e 0xf5c1f5867d0532 0x10c42ea871d113e 0x21f436986ff0b56))) (q (q (w 0x220408a8745130e 0x84087831301e2 0x364244846b099a 0x8626580150a9e) (w 0x261c087c1ef10f9 0xdec21943d781e2 0xfee46c895f07d7 0xf5c4c3889f1b46)) (q (w 0x23d42a7854d01b2 0x80400086df158a 0x843a384c9026a 0x1d1400a84890186) (w 0x1e0c2184015802a 0x30e14a88608043 0x3a409d883101b5 0xa562e0801481b7)))) (q (q (q (w 0xf5e450812110fd 0x221c482805511f1 0x1cf400389b910ca 0x2542bd8b970a26) (w 0x12aa02ac0150b2e 0x542bd8d4901d2 0xb4222bc5bb012a 0x23e4234c37d03e6)) (q (w 0x1c420890508ae 0x3a4418875888d7 0x122609b813b1776 0x3a40ccc199050d) (w 0x2eb41a9803f0ea2 0x1b7c4dc8489034e 0x11ac05884898002 0x2542dd84d50f96))) (q (q (w 0x2c600a857b0b2e 0x2c44328489106d 0x1542dd87cb09aa 0x25400a857b0b2e) (w 0x27e04f8d9080ab 0x10d436b822513c9 0x295c4c282f51326 0x220441283110d5e)) (q (w 0x20d4418805f07fa 0x7cc0f8813b1252 0x2c64dc86df037e 0xdf460088e301a5) (w 0x27c05889a51aaa 0x154406c80e901ba 0x26e42898c4909e2 0x244442d898910fe))))) (q (q (q (q (w 0x542bd858900aa 0x2e5a02ac007012a 0x26e409b85130382 0x1664488885b01ce) (w 0x542bd80550b36 0x271c5584055812a 0x27e00a858900aa 0x1bfc00a85891425)) (q (w 0x257411c835a8163 0x154407480dd0ea2 0x16f427887eb0fc6 0xe9c4dc85131892) (w 0x1c2400a857b0dbe 0x144c4dc435b8dfe 0x2c41ad8599172e 0x25400a857b013e))) (q (q (w 0x115a04fc29500aa 0x210402588f90b32 0x542c48055138e 0x15444cf8cf48163) (w 0x15ec1d38c4909e2 0x271c37f8709052a 0xd6e2dd80150b12 0x12241d3ca4b1085)) (q (w 0xd6c2cc87cb09aa 0x271c04f85bb0162 0x542bd858900aa 0x19ca02ac095052a) (w 0x1b7c0258b330b2e 0x4d404a80150af6 0x2ac204fc29500aa 0x27c2cd8911054a)))) (q (q (q (w 0x236a04fc0150b12 0x10ca032c2cd00ca 0x236c4c489610702 0xe0416188728163) (w 0x12cc05880c31446 0x154406c80050032 0x1f9c3b4878900ca 0x13bc27887e10fca)) (q (w 0x1b7c5cb85bd0b2e 0x542bd85890002 0x45404f8135012a 0x230a002c055052a) (w 0xf6c47140658512 0x233a04fc0ff0fa2 0x2ea400240c3946e 0xa263a2889e800b))) (q (q (w 0x19ea161ccab1185 0x542bd80050b32 0x1f7a002c095052a 0xb362c48a330e7a) (w 0x15c42538cb111e5 0x22ac1048039191e 0x261c06683430ce2 0x15543e883db05d6)) (q (w 0x288c4c483810dbe 0x165c5bb887301fe 0x288c06189891692 0x155443980ff059a) (w 0x68c04a857b0b12 0x30e00088cf0b76 0x214112865304f9 0x32d4236895512fe)))))) (q (q (q (q (q (w 0x156411a80ef0aa2 0xff455f80f5175a 0x30c2cd859903ae 0x1b7c46789050702) (w 0x542bd85890002 0x1402a8095052a 0x1cf44fb80648187 0x443080ff03de)) (q (w 0x1cf443340658b36 0x166c0fc81ef059b 0x247c1048d5e86b7 0x115e1c08cd50686) (w 0x2b740ec85db1165 0xf945528a591852 0x11fc07f845707a6 0x121a0ecc6df0ab2))) (q (q (w 0x2a041e9c6d7044a 0x764493445788c2 0x1564241892108ae 0x10cc48b80010dbe) (w 0x166c1c0809f01fe 0xa54032873d0b12 0x5402a80c306b6 0x76416882cc83b3)) (q (w 0x166c032838106b6 0x30c02a8295002a 0x76616a888a80cb 0x93427e82770022) (w 0x203c2e782cd8b0a 0x5240a5833f0192 0xa3216ac0f90202 0xd2448380c10412)))) (q (q (q (w 0xaac00088c1072e 0xf5457e86e91212 0x542c486d51382 0x1b416640c18346) (w 0xb5440781770baa 0x30407c8101067e 0xf543de8afd0d82 0x12c4e081810e3a)) (q (w 0x244415286ff0daa 0x162400088c1142e 0x68c02a8295002a 0x12e03280c3000a) (w 0x162400081ab0585 0xbbc43340c1802a 0x245c4ef8042854b 0x14641c083971646))) (q (q (w 0x2f2c0ec82768087 0x161412684fd03b3 0x52c06488070b9e 0x3e4080833f0292) (w 0x1ef457e86c10086 0x1b544e0871d07aa 0x7e41c089290dfe 0x1d1417a88328293)) (q (w 0x9044fd83bd086a 0x3bc2a88cb51ac6 0x3d42ac803f0632 0xff455f8881175a) (w 0x7dc15285990292 0x1b7c0df81f903de 0x68c00a857b0b12 0x52604a80c10b76))))) (q (q (q (q (w 0x27e1c0809f1859 0x27c43f89c710cd 0x25842408956813f 0x644c284330966) (w 0xfc3578bcd01b2 0x22045d685510ab2 0x27c21483fd157e 0x1b7c62484ef09e2)) (q (w 0xe0409a80950b12 0x161412681d88033 0x5343608177100e 0x2bf407c8101067e) (w 0x13f41ea87bd0086 0x1c744e085d50ba6 0xb4449486ff0daa 0xbd46ce40438702))) (q (q (w 0x27ec1de84350e8a 0x154465a8d630482 0x156401f831901de 0x2afc44080f5175a) (w 0x166402183fd0386 0x3040a480190302 0x16ec06180650096 0x15409a80050346)) (q (w 0x15ec2c486df012a 0x2602002c295002a 0xd9c11a825316f2 0x2e5c21185130a2e) (w 0x6649b86ed112a 0x31c5f58d7f05d5 0x2c6c4c082510262 0x24744c383a50062)))) (q (q (q (w 0x3a42224031863e 0x16ec26a80311a92 0x166c2cb80190346 0xc7c00a857b0aaa) (w 0x233c49b800508c6 0xc614a884f0002 0x21cc6a485990031 0x75c1068a2301b2)) (q (w 0x162442780311312 0x118c18f80150af6 0xa5400088cf000a 0x88c0c587ec8033) (w 0xf9c0934031843a 0x166c4c486d51a9a 0x6409a803102be 0xa5400a8001119e))) (q (q (w 0x14231831f069e 0x22ec3e78b4e8033 0x1c43080ff03de 0xc6231831f0002) (w 0x8746d080d70165 0xc7c64283430d6a 0x368405d40438dda 0xc7c02183e50f22)) (q (w 0x28c10140438dda 0x642cd80050062 0x27fa018c0150b12 0x12e2108da10f22) (w 0x4c43c880cd0339 0xdb41b382510496 0x12e18f86ed0096 0xd0a018c73d0061))))))) (q (q (q (q (q (q (w 0x368410e80559a2a 0xc7c5ed83670286 0x9445ed40658dda 0x87403c8054813f) (w 0x2ee08d809e80ab 0x446d828b000d 0x364021804a8183 0xf5c05189291a92)) (q (w 0x15540c08a230242 0x12e134887e8087 0x2ecc1688d2b1251 0x10c02580e704d2) (w 0x304231834f01c2 0x1cdc34587cc8087 0x12e11a86ed06c6 0x28e042856f02b1))) (q (q (w 0x12c0518b5112c1 0x19411a82531336 0x7e40f7846307e2 0x12e09a834f0416) (w 0x40409f809f1011 0x30418f804b01f2 0x6401880430516 0x6600280150b12)) (q (w 0x4446d080551011 0x1bb418f8bdb06ce 0x94c5a8899a8097 0x217c058804b046a) (w 0x4d41a780010416 0x2ec404404b88c6 0x6402580f90202 0xc406080430516)))) (q (q (q (w 0x162414a8005063e 0x12245cb4005802a 0x164c2cb82f309aa 0x26e428980150af6) (w 0x164406d838c8033 0x26e4289857b0b86 0x5840f98b188063 0xc447581bf026e)) (q (w 0x54470883f0032 0x10c42788bb08087 0x16240c083e31892 0x12c54581988097) (w 0x10c47a874511be 0x144c00c88f70062 0x436f883f1372 0x1447080150af6))) (q (q (w 0xf3c1ef83b48033 0x22fc1c4803186d2 0x166c43181ef0002 0x542c988eb0032) (w 0x1cf44fb4043800a 0x10e00c80010086 0x1400a85c111d5 0x1c541e588de8097)) (q (w 0x23dc00088bf0b7e 0x1402580190086 0x10e002842e8033 0x1aec52a81410041) (w 0x1bfc398842112da 0x73a025c37b0dda 0x1400c80430e2a 0x11b401e8066800b))))) (q (q (q (q (w 0x156409c81c508ca 0x2e5c3af8137050e 0x165c2c9857b05e6 0x164c18e40198aa2) (w 0xf040c14043802a 0x61c5418a0b0806 0x46c504405589aa 0x2eb44d180c480cb)) (q (w 0xcd42a880230ea2 0x1b7c1548313030e 0x1b7c0cc40678ee2 0x15ec1328c48813f) (w 0x24dc04f855109e2 0x342412440a38002 0x213c256809f0146 0x540008295126e))) (q (q (w 0x28e0218005065a 0x2f3c46d807f1141 0x202203fc13511b6 0x1fc032832701fa) (w 0x45c0ed842313a6 0x4d446d88a1179e 0x2c61bd83c680ff 0x26244828ca11605)) (q (w 0x154205dc043052a 0x16f427887eb19f6 0x1f5a060c57b172e 0x30464e87dd00ce) (w 0xf12033c2a90af6 0x247451980c18706 0x80443980671102 0x30e1898989026a)))) (q (q (q (w 0x270c3a885bb0f95 0x6141c183c5018a 0xccc2a8891d0046 0x3c42cc8ce113ea) (w 0x2ec15483130186 0x80414a88cf1312 0x402180a3026a 0x10e00280150af6)) (q (w 0x542bd85970cf5 0x1438680430b7e 0x1b7c07581a48147 0x2ee02185bf000a) (w 0x2ea061c8bd10b5 0x1405180c30e1a 0x210412288428177 0x640d240c3906e))) (q (q (w 0x436f80eb1972 0x10c2df8005002a 0x292c06140198b76 0x1c02180bb0032) (w 0x1b7c3868672800f 0x1402185bf0af6 0x6600a80070b32 0x210442d8ca11085)) (q (w 0x166c00c8ccd1496 0x1400a800701e2 0x219401888f8800f 0x22c446140199182) (w 0x3f440340bb90c2 0x108c058806501ee 0x2172032c23b1112 0x6405d8065056e)))))) (q (q (q (q (q (w 0x1964eb85bf022a 0x16fc4328a330031 0x7bc433401993ae 0x8e448b40b183f2) (w 0x1b7c06c8cfb0866 0x2a02061c1350402 0xb3c219892119f2 0x35e2df807901fa)) (q (w 0x120c06dccf91241 0x330c48b40e19502 0x129c07040ef93be 0x11fc06b893101de) (w 0x30c2a885590b7e 0x2ec4eb86df0476 0x30e05880010032 0x11341f983031509))) (q (q (w 0x35e20882a1031a 0x165c26a80c310ce 0xcb400a857b0e12 0x275c09a8201000a) (w 0x6405d80650b76 0x10c00380b10002 0x3284025886680cb 0x2ec058806517be)) (q (w 0x542c480010032 0x6600381350086 0x62032c1ef05dd 0x8fc00c40b18e7a) (w 0xccc23387fa8177 0x1b7c11c83930aa2 0x30e10085bb09aa 0x1fc562804b1105)))) (q (q (q (w 0x2e6c210802080ff 0x2daa070c6ed11b6 0x154406c80e10096 0x1fc2dd8c4909e2) (w 0x162400080bb0162 0x4d410085bf0af6 0x10c003801900ca 0xc1429e404b802a)) (q (w 0x82443b825304ee 0x12cc609861100a6 0x1b4c27584f110ea 0x149c2dd896d1892) (w 0x10846d0856f13e6 0x175442e868b0a3a 0x2b1452a8b9b0ba6 0x1bb439e887f0dfe))) (q (q (w 0x12c43288611432 0x436f801900ca 0x16fc00a857b0b12 0x1c09a82010086) (w 0x161c08881768033 0x14d434d8bcb187e 0x277c48b85cf0a62 0x1ae40f281f90b7e)) (q (w 0x12c2538af28097 0x108420d896d0da6 0x1bfc376872d0e62 0x449488c311f2) (w 0x1407881810b12 0x7e400a80190b36 0xa22025c0070086 0xbb4419406583ca))))) (q (q (q (q (w 0x8544fd83ff086a 0x16ec06187450f6a 0xcdc18a802300ca 0x12c1dc8a9319c2) (w 0x10c2bd81bf03ee 0x3c400381350402 0x5400c8599000a 0x23e41e289108097)) (q (w 0x230465088c280cb 0x35c494407f91b6 0x25b43698af28163 0x2e6c2e984210ade) (w 0x1bb405886ff1942 0x44eb807f00ca 0x1c021832d0b12 0x166c00280f10302))) (q (q (w 0x19602580150032 0x30c3a282f10ba5 0x12c03283b90ce6 0x4d410080190b32) (w 0x15ec2c486df000e 0x10c2df8005002a 0x660718c92800f 0x2542bd85bb00a9)) (q (w 0x540518597069e 0x1400380430b7e 0x1e1425486b08097 0x38c0c3874f0fde) (w 0x1004278855101e6 0x31241ac85590806 0x12c03385bb1506 0x542bd80010dbe)))) (q (q (q (w 0xc4c15480430b7e 0x14003834f012a 0x1ac42f482188087 0x1d643a587ef0ef2) (w 0xec40c283bf018a 0x27d419985510046 0x25402180f10b36 0x1c1a782a90626)) (q (w 0x15ec00086df000a 0x8946a64005802a 0x106414c40078dae 0x2e244214015883e) (w 0x160028b248087 0x111c17e83030165 0x1484396404b8822 0x1666d0805880ab))) (q (q (w 0x19636a87bd0e41 0x36d2033c2250909 0x26ac22540a38046 0x82058c79f02d2) (w 0x1a742f74021895e 0x82059c5dd0f9a 0x440de40218b56 0x28600880a08177)) (q (w 0x315a061c4070531 0x2c7414c40d7863e 0x1b344a540e18f06 0x252a077c65118ae) (w 0x337207ac8110ca2 0x2741cc411584a6 0x20fc47580d902c2 0xf745898a02822f)))))))) (q (q (q (q (q (q (q (w 0x26ac14041218daa 0x49e1128d270ca6 0x1eda09fc3030825 0x5061f083d11356) (w 0x9da061c40d0185 0x1d620a1c24d00da 0x20020a4c0dd01d2 0x21d207ac45f01ea)) (q (w 0x3ba0a6c9931452 0x27414140ef944a 0x94c3098994813b 0x57e3318661046a) (w 0x235448580471b25 0x23c448584630002 0x16242154047800a 0x60643d800482d3))) (q (q (w 0x21520c1cc250009 0xecc0df80d9026e 0x60c49182d104d6 0x446a81811342) (w 0xf220c0c00511e2 0x4e46a488310036 0x2fcc4c6401b8aa2 0x21e20c2c209044a)) (q (w 0x364073834b07d2 0x1d1c4d0801b0daa 0xc4418d81850e7a 0x215449189b90d62) (w 0x1b7c0c0838106fa 0x250c33184d30cca 0x14478800111aa 0x326a00dcb25008e)))) (q (q (q (w 0x57c58d40478626 0x1b24023890b1246 0x23540c18923031a 0x6c023890b0002) (w 0x248a0afc0050dbe 0x242c0af83770306 0x1446a801b008e 0xda000c6df0002)) (q (w 0xac46d040058b02 0x6e376836704ee 0x11e43980e7109d 0x57e29a8473097d) (w 0x60642e80e71071 0x10720c1c2211569 0x17520c2c299150a 0xfa4587418789fa))) (q (q (w 0x66633f82988317 0x2a20d1cab50531 0x126449541a583f2 0x169c34341bd8ca2) (w 0x211459581a2839f 0x9f414082d30f7a 0x68e11280850ca6 0x1e603c806d1011)) (q (w 0xd5a0ebcd210c05 0xfc41241d9982a 0x180c0198d2083b7 0x87414c41e58c0e) (w 0x7de1a383430642 0x80e34682410c25 0x19e0338a0d08b1 0x82e2d185a90025))))) (q (q (q (q (w 0xaa106c2e10f05 0x2cac0f2402b9692 0x8946bd421599de 0x16842d383508477) (w 0x43408783fa847f 0x11d4302410f81b2 0x9ea124c653044e 0x922125c22116c6)) (q (w 0x161138475000a 0x93635986bf0c0d 0x155c1ac851303b5 0x2be422d41db8ab2) (w 0x9962f4855084a3 0x306a134c2c90f59 0x2c40dd428186ee 0xa0e088836a8163))) (q (q (w 0xda2018c1f30061 0x1132143c1ed0f3e 0x7b4143841505fa 0x36d40118550850f) (w 0x194c6354289866a 0x59435487788517 0xedc1d682190b16 0xcd42a78003018a)) (q (w 0x29ec18982890666 0xc1417f829882cb 0xa8632889e6852b 0x2b0200bc3f9002d) (w 0xa963748695084a 0xac62d587831381 0xcda15bc67f13c5 0x1972051c5510146)))) (q (q (q (w 0x1bfc02542c38546 0x2c2025c377069a 0xf8c2258d1105fa 0x2e6c374873303ba) (w 0x4fc22440b1882e 0x4fe0f48141089e 0x5062ee82110be1 0x1cc4166c17b0b39)) (q (w 0xcdc1d183f4859f 0x1ef415b87d885a7 0x167215bcb9b084a 0x29444f184490566) (w 0x1a6a0f6c3e303da 0x7a444142d585ba 0xfdc5d9844885d7 0xc4c1998a830756))) (q (q (w 0xad411842ed81d6 0x180433686068463 0x8bc30342ef8da6 0x16745cd42f188ea) (w 0x18f4428817b82f6 0x442986e910b2 0xbd659c8c8285e7 0x21f217fcb6d1191)) (q (w 0x9fa182c8610c92 0x1ba40bd43159356 0x31a21adc2f5067f 0x29ec43e43638d2a) (w 0x18f453d887486db 0x18f44bf436d86da 0x7e41b6838d930e 0xdb61c18287078a)))))) (q (q (q (q (q (w 0xe4e1c18405130d 0x188a1b6c33f06d9 0xdb41ad43978d2a 0xe66324899886db) (w 0x21dc0fc8a7b1301 0x234c1c18287078a 0x4179836d0732 0x20f4324885885e7)) (q (w 0x23d432488be86db 0xe661cc88d28747 0xcfc5be435b86b6 0x2e1c4c543ad8766) (w 0xe0c4ac88ef0346 0xbcc021835b075a 0x2e02021c0010e12 0x10c2538d03067e))) (q (q (w 0x89c24340438002 0x296418a42f388ea 0x1a6a1d6c383010a 0x32341c943b385b2) (w 0x23641c182e9113e 0x431c863510b2 0xc4c56140438086 0xf842ce836285d3)) (q (w 0x2ecc1a643638f76 0xe6419f8990869b 0x18e4324864304c6 0xcfc5bf43938002) (w 0x45a19fc04b134e 0x154208bc13501d6 0x23c21dac9f50bd6 0x199433183bd99e2)))) (q (q (q (w 0xf1636f8cb9013e 0x1fc650838705d9 0xe4c09a8709117e 0x3ac1e2407f8086) (w 0x21f2107c5b7041e 0x43444f80b10e9a 0x1c242db820f0c6a 0x2c941c98001026a)) (q (w 0xf12058c04300fe 0xe4c2aa80b1022e 0x4d42aa833f0086 0x1fe03f80430002) (w 0x271a058c5e505e9 0x2c408bc37d02d2 0x2bec1cc40b18002 0x234437f8635059a))) (q (q (w 0x4058811711b2 0xd3203fc39300fe 0x18d447a40b186ee 0x1c9c1b1811791de) (w 0x5a61d583dd0002 0x83e1ad863511b1 0x83c0588363134d 0x2a2c1c9800102d2)) (q (w 0x10c03f83dd07c6 0x264431a898a8087 0xdf4112821480ff 0x83e324892682d3) (w 0x2f2a10ac3b50001 0x249a176c5a10b4e 0x29641cb433f8c8e 0x29921a6c6e90532))))) (q (q (q (q (w 0x151c5e5835b88e2 0x33441a683290da2 0x178417988070306 0x2484369828b0dd2) (w 0x249c31e8635123e 0x230c19f89170dfe 0x10c000862b041e 0x6f603881bc8087)) (q (w 0xd601a82af0c05 0x83e38085a50e49 0x1c720ccc7030331 0x1c8a145c67d0b5a) (w 0x6663c187210332 0x270466b839b07d9 0x97438e42f38dfe 0xa64341872284bb))) (q (q (w 0x16ac0cc43298f06 0xcfe34a83a08333 0x35606a85830a91 0xe4e1928a710752) (w 0x35421cbc56915c5 0xdcc06b43b5863e 0xf1e1bd8b4a81af 0x273a1e4c6e7176d)) (q (w 0x1b9c5d643cb8ada 0x9ae1be826a879f 0xa2a178c6d705e1 0x10dc49c428b8da6) (w 0xf5e371861087a3 0x313a1efc6ed1429 0x115441243e78dde 0x86e22a821a87e3)))) (q (q (q (w 0x612093c37d024d 0xdf416841858f22 0x2a61be80a885a3 0x69211cc6e70471) (w 0xe040d141a58706 0x80e37282028347 0x12143c383050d 0x19441d6400580fa)) (q (w 0x6663698198875b 0x1d721f9c4530f69 0xc7c15543f58dce 0x8161b882048557) (w 0x5a2033c6d700cd 0x90416341698dae 0xfe63198a72858f 0x10c2103c1e9040d))) (q (q (w 0x18cc0a043fb8b56 0x76e65c81da8283 0xf5a1e8c37107a1 0xf410d43d78c62) (w 0xff60fa8a3c8437 0xb1a08cc56b0231 0x18f405942c78dca 0x76e37381da8167)) (q (w 0xffe0e8805f0279 0x100638f8d35089d 0xdba201c5010e39 0x32203c6bd0d92) (w 0xd32209c5350a62 0x2d0c10e86cd0642 0x62e36a83e90316 0xe4c14c869507bd))))))) (q (q (q (q (q (q (w 0x21221efcda10bc2 0x39c43044199552 0x3c443b441b907a 0xe6c213441d91de) (w 0xfc220fcd4b1736 0x3a44dc8353007e 0x28a45554423879e 0x10ae06c890f10b2)) (q (w 0xd32218c7bd03ed 0x18e44c044358526 0x18e446c4437919e 0x1ef41ef44458c6a) (w 0x2dec36a86ff067e 0x11141cc84538bc2 0x261a22ac62b05ea 0x220a22bc8cf0c92))) (q (q (w 0xbfa231c89f0c92 0x11e217fcb6d192e 0x2502233c4b509f2 0x19fc55a8601041e) (w 0x1784369878307be 0x28aa107c33f0dfe 0x2e6a1efcc530b42 0x192405d85a105e6)) (q (w 0xc1453d845707be 0x10a42aa8cd1041e 0xbfc2f0835b0086 0xd3c17a86d30c56) (w 0xe8c22283990de2 0x2a7419b420f8002 0x18ac07883b90aa2 0x19244ce42f38002)))) (q (q (q (w 0x1d1c021433791aa 0x2304324890e86b7 0x189411a8abe8773 0x43158a4108fe) (w 0x11b615b846308d7 0xc1423182a50561 0x1b4c02182f308d6 0xe6437482f50bc2)) (q (w 0xd6c22b8001088a 0x41d1820f0772 0x1ba423683b8841f 0x1784021855508aa) (w 0xbd436984450732 0x2902107c20f0002 0xdec02c42a588fe 0xd6e4f4898080b3))) (q (q (w 0x4ec2da883107e1 0x3a40ea8b251372 0x1b54218445581ba 0x1ef45e182988863) (w 0x75409b44578daa 0x10ac31e814c83ab 0x2dfc5be814d86e6 0x115406c80eb01ce)) (q (w 0x10c384860d03aa 0x28845c084a7041e 0x2e1c03f41d58002 0x18f46a4889e80ff) (w 0x35246c7442b8002 0x28841a78ac50856 0x21e2215c0430002 0x1bfc522809f1a56))))) (q (q (q (q (w 0xf14021820f04c6 0x98c215809516fe 0x7541c68a21041e 0x5320eac00100fe) (w 0x39c06c8709069e 0x53651080eb16fa 0x144c21183f715c1 0x5345bf8b251372)) (q (w 0x129c1078a2103aa 0x403f860d1702 0xcd41888cdc829b 0xabc1048b7d1b42) (w 0x21431589e704fe 0xdec03f82531702 0x7561078001029a 0x44408d845b01e9))) (q (q (w 0x83c0ea80d71a46 0x1fc3068b81094e 0x5920eac14d0002 0xc4c44082150552) (w 0x118404684c282cb 0x431586df0aa2 0x8561c6856f011b 0x129c1318b7d02ca)) (q (w 0x8041078b81010a 0x7545bf814d026a 0x21f20b2c0430002 0x16540eac8750c7a) (w 0x1fc315818b0a9e 0x83c0a681650702 0x53404282150002 0x59610780011702)))) (q (q (q (w 0x62e36683250699 0xabc1298da119ba 0x94c1bd827d04fe 0x2e04042807f0c56) (w 0x129c0ed42018002 0x8045bf8313042b 0x83c5be80e301e6 0x403f860d1702)) (q (w 0x2872100c165029a 0x93c13f82d9054a 0xe04218828f0526 0x2140b280d90402) (w 0x18ac5c0807f029a 0x261a0a6c20f0002 0x10c0b2c7450e8e 0x121c10487a68403))) (q (q (w 0x15442a784610b12 0xb660a6820f0da6 0x53410782a519f1 0x10c6a48ca2866b) (w 0x14c429a83de86f7 0x21642b78085098e 0x83c315895f06f6 0x340c1a78201029a)) (q (w 0x419a855108c2 0x3524562889886f7 0xf1600086350086 0x214c2b780850119) (w 0xdec31a8959078a 0xcd46818201041e 0x7bc1f5408d8002 0x18d44ac841d10a6)))))) (q (q (q (q (q (w 0x36407580f1021e 0xcd46818117011a 0x80410782630002 0x7bc21a80e0811b) (w 0x21f4086889f0b56 0x60c36f820116d2 0xbcc000862b041e 0x5342f086d3011a)) (q (w 0x38616c80d90086 0x21941a682930561 0x43e18981da81e3 0x3cc070864701e2) (w 0x1b4c17982d901c6 0x1834021808d0402 0x53410785e10306 0x2212070c0010c56))) (q (q (w 0xd3423582930fb2 0x60c07088dd0dd2 0x83c000862b0bc2 0x386021808d029a) (w 0xf3c23787b9002d 0xa2401183b709e2 0x15444fa8a0b0a9e 0x1b7c1898c9b0552)) (q (w 0x3c610a8958802f 0x227c2d5856f19b5 0x18d443e810d12be 0x5c07180f301e2) (w 0x269c1898ce11102 0x40708d03022e 0x254100814d0bca 0x257a00bc043011a)))) (q (q (q (w 0x2562046c859010a 0x2162070c95f0c6a 0x11441ea88450702 0xf4c0c18461069a) (w 0x83c000862b0bc2 0x1d1400b84bb029a 0x39c69540f18086 0x340c4af81a310b2)) (q (w 0x5c3a284bb01e2 0x4021820f029a 0x10e10882d2802f 0x2702078c701129d) (w 0x95c14c414d86c6 0x16842d38cd88347 0x94c3788d2c8403 0x8462d5886e841f))) (q (q (w 0x8561d883bf0f2d 0xdba025c3630095 0x1e3a154cda1064a 0xe3c12387851936) (w 0x282c16488310546 0x27d454183590272 0x21ba123c6e70626 0x72c40e409d813a)) (q (w 0x18a4291805085a7 0x30c34842d9893e 0x37c076875685e7 0xefc3d640df842a) (w 0x10e06c804281db 0x8561be821d0689 0xcd61478291084d 0xdee37f842512d9))))) (q (q (q (q (w 0x8f40a086a307f1 0xec611e8b508283 0x282a1dbc4150e65 0xc6468743bf81ca) (w 0xd641e483f50406 0x177436f862f0426 0xdf411d4213847a 0x1a641db423b87ba)) (q (w 0x38668180e0876f 0x280c11286c90689 0x173a1e2c3dd06fa 0x1a6c39943df8a62) (w 0xfd6327834c87d7 0x29520bfc17f033d 0x30aa0cfc3d70d16 0xfe600b8965002e))) (q (q (w 0x239c20ecb651505 0x1ba41738201138e 0x1bfc00b83b112d2 0x108e65089008763) (w 0x25bc3a289190762 0x259c4a883f91196 0x73c4f143b1802e 0x9f421f83031382)) (q (w 0x18bc029820904f6 0x1a7c34e82350962 0x67c35983d716a2 0x25bc3a289190c82) (w 0x67e241801712ce 0x212c06c8ccd1121 0x694135886f027e 0x4fe00b846906fa)))) (q (q (q (w 0xec43068655033d 0x67e00b83f912a2 0x67c4b486e90839 0x1d1448c813f11ce) (w 0xfe41d8896f0dfe 0x1d1448c8423002e 0x5320cfc01712de 0x34fa0d2c2e70402)) (q (w 0x1b7c0e7c23d1a3e 0x25a421188cb0c96 0x1b4c4a882cd034a 0x9ee00b83f9033e) (w 0x246413ec74512dd 0x9ee00b827b0763 0x2e6a1ebc3830809 0x2e8211dc2cd0476))) (q (q (w 0x2c648080b1048a 0x212c11d88e71372 0x6944b4848307ae 0x67c369801712a2) (w 0x5c1d8827b07f2 0xf8c5d08332833f 0x272c667427b8756 0x101610085bf094e)) (q (w 0x212c68480430139 0x27441008891080a 0x5044b486e905ce 0x18fc1fc819f0aaa) (w 0x5c4b786ff1196 0x1a1c14d82128087 0x278c2d389690cde 0x27e41ee89c7034a))))))))) (q (q (q (q (q (q (q (q (w 0x25ac497804311ce 0x25bc4b3863f07f2 0x5c21180171196 0x6940e789688087) (w 0xfe44658649059a 0x10c369801712de 0xec400b84230dce 0x1acc5cd4043802e)) (q (w 0x27654183f71382 0x39468480ed1415 0x9ec04e821101db 0x25ac1898a830406) (w 0x24641eb884b0bba 0x5c1fc80430e8a 0x2244684886e813b 0x212c04e80b0833f))) (q (q (w 0x10c3a2891907ae 0x10a04ec01707f2 0xa7a09fc3f9027e 0x22445418d0907ee) (w 0xd8c02589d11202 0x239c04e89690dd2 0x24641eb884b027e 0x1bfc4b78b850e8a)) (q (w 0x10c1fc85bf0aaa 0x21ba025c01712ce 0xd6416485f701da 0x25ac1898a8304f6) (w 0x212c11d88e70da6 0x12c13e891907ae 0x1b7c00b83f90086 0x8ec42588e70162)))) (q (q (q (w 0x12c13e891907ae 0x12e00b83f90086 0x337204ecd430d0d 0x95c61440b184b6) (w 0x36e06d88f881db 0x23fa09fc4831371 0x18020d2c90f0c8e 0x21620e7c4fd09f2)) (q (w 0x21f2109c8530c6a 0x21f211dc8770c6a 0x230a13dc86d0c8e 0xdec67f429f85d6) (w 0x187c290869a85d7 0x1b1c203856705ba 0xdee37687310e66 0x1b1c1fcc5690ab9))) (q (q (w 0xd0a202c6f315d6 0x94c11183730036 0x72409b401b863e 0x107635c855c86e7) (w 0x1e4a11bc237131d 0x5da212c6b30d7e 0x6bc066839d0322 0xae406480368857)) (q (w 0x12e422d8291057a 0x15746268687096a 0x1c8439186b30da6 0xde06681af0856) (w 0x1392218c74512f5 0x12dc499824d045e 0x9362f1855f096a 0x93421ac4311235))))) (q (q (q (q (w 0x5cc2e7804b04ba 0x77c0ba83ed035e 0x1c7415d85d303d2 0x14f438085a10e42) (w 0x174c0f384db09c2 0x161a0efc5a10b9e 0x168438081df05d6 0x6bc2b0843483bf)) (q (w 0x77c35986b90b0e 0x174c38081e90096 0xdc49941af8b42 0x1acc35c85870862) (w 0x1c0400b84db129e 0x64451d843083bf 0x1c040ef86d30e42 0x173c29d81fd002e))) (q (q (w 0x6bc2d085d30852 0xfb419c815883bf 0x335c1ce86070192 0x12dc25c872104ba) (w 0x157c35986bf096a 0x150c51d80370ac2 0x173c0d7870109b6 0xde2d085d303de)) (q (w 0x5c21481df0862 0x333c01b8a308193 0xde2d085d30b7e 0x280c0f98a8b026d) (w 0x6fc380891b109a 0x77e00b85a10ba6 0xdc0ef83971149 0xde00b84e10192)))) (q (q (q (w 0x5dc2af800f0949 0x1292064c39d0856 0x1acc49d41df989a 0x10d2064c0c90e42) (w 0x1b4c34341e7802e 0x1c84391829103fb 0x24cc066842b02ee 0x150c51d80c90dde)) (q (w 0x14f40fd81f103ce 0x1c0426d84e1006e 0x6bc2d085d30b9e 0x3260258962806f) (w 0x3364258cc510dd 0x333c4258d0911cd 0x64443783b11406 0x6bc44885d30b0e))) (q (q (w 0x1c042d08721006e 0x6442a180c88323 0x1d145174191806e 0x16844b785d30b7e) (w 0x1d1448c41e7806e 0x79c425819f03e6 0xdc4b7819113f2 0xde2d085d3035e)) (q (w 0x138429e85690191 0xec20c8c03709b6 0x16840c885d503e6 0x64c01088a48323) (w 0x9c05680b48043 0xacc15e81090012 0x1b4c3438a1b051e 0x28ec01087210e46)))))) (q (q (q (q (q (w 0x13840c881f110ae 0x16845098a4909b6 0x1ae417540218e02 0x1684010816b0b0e) (w 0x331447340218e02 0x5ae13e89191406 0x224448c86eb13a1 0x21bc0b581c1039a)) (q (w 0x1c0401080c91096 0x15ac06440218b42 0x28a010c0370042 0x71c40c40a3862e) (w 0x714410416b83a2 0x1c8a0b5c16b1112 0x5c474419187c2 0x17c4a8419391ce))) (q (q (w 0x5c401419f9052 0x716247855c835f 0x25d20e8c4651819 0x15a40e241e79726) (w 0x110c335845c838b 0x14c424781c518ba 0x20620e2c6f30ad2 0x4dc58a88171a12)) (q (w 0x17840d18628849b 0x2acc40a88c88347 0x15a463a425d827a 0x17602e827484fb) (w 0xbae620801719b1 0x1bbc2ae86cb0c51 0x105428e869a862f 0x7e42eb8bb51782)))) (q (q (q (w 0x11742ae43e18ad6 0x4c00683ed88b6 0x16842d3856b0022 0xf8417383e10dde) (w 0xf862b581f90ba6 0x10ae2b581f90bad 0xfe220ec6b30839 0x2ecc13e43f98dd6)) (q (w 0x1a4c24d8cde8863 0xefe1e183be887f 0xf0e36186cf0ab9 0x25c2221c21f04ed) (w 0x2592228c73f0096 0x1e540fb4455802e 0x4401446386fa 0x11b633e860888d7))) (q (q (w 0x138a237c64708d5 0x7a42eb447181d6 0x18d431288108903 0x120e22d845f0c56) (w 0x1fd2242c063052d 0x1226315863d0f26 0x18f424486d70fe9 0x2f14650812e8917)) (q (w 0x1ce469788090ad6 0x1bac2ae85670e86 0x116c27287451796 0x127e22e84d909be) (w 0x127c620864908d5 0x129627284d909be 0x8d4407831306b1 0x1b7c31a848301ea))))) (q (q (q (q (w 0x11643fa84250002 0x200c25287f308b6 0x139424f82eb1882 0x122207ac4df09b2) (w 0x116422f80010db2 0x127c17588031882 0x179426f84d909ca 0x207ac32d01ea)) (q (w 0x127c62080f50c56 0x200c26c84df09ca 0x6bc245846a81eb 0x127c620845908be) (w 0x231c26c84df09ca 0x127c620846f01ea 0x3d627284df09b2 0x20320d7c39f0c11))) (q (q (w 0x7da1cfc1110236 0x157a0fbc3470c16 0x18c621445f8a42 0xc54192811488d7) (w 0x35f208ac37704a6 0x14d452d446f8c96 0x92623a8249098e 0x120e456848f0019)) (q (w 0x25e26d85a9012d 0x1cba244c2e30159 0x6c42eb448b95be 0x4a409183ec894b) (w 0x2f1c16941299746 0x6fc2d5823f10c6 0x14f211fc1bf0ba6 0x18b460642d389f6)))) (q (q (q (w 0x1cbc1d9844687db 0x8de18c82368767 0x1884311804f04e5 0x1226291848884e7) (w 0x12a6472864711e9 0x12ae474800111cd 0x3202256c77f11d5 0x26c44d744af8de6)) (q (w 0x12d628e851b0963 0x5ea25bc74311d5 0x1bac167417b8dd6 0x12ee03d8c86859f) (w 0x7cc1ef8b0506a1 0x64c2b480370b56 0x239c0b0813686a3 0x20fc2b4823f07bf))) (q (q (w 0x237c1a8819307c2 0x8fe47a84b70e8a 0x51e2b381470ab9 0x1bcc193812506d5) (w 0x33e4026828086a3 0x13263828c58896f 0x1cc44b682e114a9 0x193c0c144cb8dfe)) (q (w 0x141423c41838bc2 0x151409744cd805e 0x4be375855d0abe 0x322a016c02d0a19) (w 0xe4a267c6f10932 0xb841b744d19b42 0x134e37882570742 0x1bc41b7839b09a1))))))) (q (q (q (q (q (q (w 0xa4436b831f0bc2 0x134606885450d8e 0xc7c1cd835f068d 0x180c281868886bf) (w 0x2d1c1ea83390c0e 0xa4436b85e10726 0x34606885450d8e 0x32c068835f09a1)) (q (w 0x178418f83410dae 0xa4414986d70de2 0x3344382801281a3 0xd2c06581e50da2) (w 0x181c30185030576 0x1bc412b82990456 0x34436b831f0bc2 0xdbc39486d08527))) (q (q (w 0xc7c06380cb0683 0x178414986230dae 0xaec1a540cb8de2 0xa4e36b822b0c06) (w 0x32c149833f0531 0x32e18f85e101a2 0xd2c34483d50531 0x180c0f284770526)) (q (w 0x116c11782f10c0e 0x188c31083a104b6 0x1b5c18f85e10de2 0x133c23c40d18196) (w 0x1e4c301822f183e 0x1b442a484db0d12 0xc7c2f086f1150a 0xaee22980cb0dae)))) (q (q (q (w 0xcc0f284cf08b1 0x178411582930c0e 0xd7e06586d7063e 0xbc425142bb8576) (w 0x134c4a3804d08b6 0x178415d82570d2e 0x34606880cb063e 0x33aa07ac0f51015)) (q (w 0x128464542bb80c6 0xf5434443938de2 0x307c23b834b0c06 0x1b5c2f084590066) (w 0x8bc24f880a8743 0xd7c14c83a10c0e 0xc7c378862504ae 0x3441c980cb0dae))) (q (q (w 0x1c6434442578bc2 0xd2c00685430da2 0x181c30181e508ee 0x1bc41af845b045e) (w 0xe4c06586d7063e 0x95c24d84950bc2 0x1c1462940cb81a2 0x116c2a286d10936)) (q (w 0x1bc42f0831f0942 0x1a046d040d18dae 0x95e2a28aec83cb 0x1822068c4db01a1) (w 0x7942108a850456 0xaec23080d10026 0xdd456b86d110b2 0x116c1a881250a8a))))) (q (q (q (q (w 0x1b5c18f85e10de2 0x126c250861d08fe 0x19344af864f11b2 0x33b444f40d18196) (w 0x150c00641e59862 0x368445786810da2 0x118430481e50842 0xc7c2f086f10576)) (q (w 0x126c30e847f0dae 0x19344af8063045e 0x193c46c83b510b2 0x2cdc49341e58196) (w 0x32c30e831f03ca 0xd7e2a18a7683cb 0xe86006847708d9 0xe82068c1e501a1))) (q (q (w 0x127a0f2c6d7045e 0x1bc41af81e504ae 0x128436b831f0bc2 0x25820f2c0d10936) (w 0xdc46aa42578e72 0x187418f86f106ce 0xd9e06881e50196 0x1b5c11784770c11)) (q (w 0x3440f28d548743 0x1a0404c82be81a3 0xd4412887950456 0xdc420680c307a2) (w 0xd9c06886d7063e 0x266065861d0de2 0x1d6a068c8fb0c11 0x4a0f2c00d0a86)))) (q (q (q (w 0xd4618f85450eb6 0x2641a881e508b5 0x1b5c18f85e10de2 0x4c204cc49b0942) (w 0x337457c836b081e 0x4c618f86f106e2 0x79604c82a512c5 0xed41ba828304a1)) (q (w 0x2ab46d04251863e 0xcc0d74283863e 0x116c1178103171e 0x1b4414180c70262) (w 0xdac25184e118e2 0xc7c2f08cdd15f2 0x1874128864d0dae 0x4c604c86f10196))) (q (q (w 0x21c403181cd0279 0x2334426891b12a6 0x318442641af8002 0x3420d7c001035e) (w 0x34636b833907d2 0x23344268d7d12a5 0x233448d82f70002 0x193c326862b0002)) (q (w 0x18641b08732839b 0xd2a141c1310196 0x6bc36b80fb01a2 0x3c25184d708f2) (w 0xaf405c40d18016 0x307400a85270566 0x4f441581c71126 0x246c4a9806307fe)))))) (q (q (q (q (q (w 0x11fc00088cd109a 0x11406c828306de 0x6bc081845b0092 0x794098837101a2) (w 0x1bc430e82510132 0xc7c315864d0c9e 0x254a00ac0cb0bc2 0x4466884d0576)) (q (w 0x1b5c00a860908c2 0x94404c81e508fe 0x193432786f10c3a 0x562f080cb0c56) (w 0x541a583e51b41 0x193431586d7035e 0xdc404c82510c9e 0xa0c1b781e50262))) (q (q (w 0xc7c37880cb0c3a 0x5410481cc802b 0x9440f2813106e2 0x26437880cb0c3a) (w 0x25bc000897a802b 0x32c3158099002a 0x12659f81a2802b 0x1e6455683cd0f2a)) (q (w 0x1b5c18f86f106e2 0x8ac5de4099802a 0x2e636b80c30f2a 0x3466aa8b6b124d) (w 0xdc40588b3f0171 0x1bc412d8629063e 0x25b2058c0150bc2 0x2f041768bb50d2a)))) (q (q (q (w 0x1d143a1891d05ce 0xcbc26540fb8dfe 0x3ec493816505ce 0xbca07dc4350c1a) (w 0x8bc11580f5018e 0xdc46018c110162 0x1b5c378804301f6 0x2e2021c0cb0c9e)) (q (w 0xdc43788b4705b6 0x1e541ec80488197 0x31c07a8b8f079a 0xdc404c80b10196) (w 0x5436b831f0de2 0x5402180d0802b 0x212c00b884c802b 0x232c00b88cc8087))) (q (q (w 0x1404118871a8093 0x1bfc36984cb0e3e 0xdbc6d081830cfa 0x96c00a85e10de2) (w 0x1824280896c8133 0x36840c1871f0462 0x1b4c00a85e10842 0x2b02058c67d0dfe)) (q (w 0x1b4c2f086030c32 0xad41fa40c78cfa 0x2c406389e30462 0x1b4c00a85e10de2) (w 0x100c30440b18cfa 0x2c467c89e30462 0x542f08099064a 0x4433e86ff0da6))))) (q (q (q (q (w 0x189432685748163 0x134063c11b025a 0x96c2f086f10162 0x178437880c68163) (w 0x2b2c49440c784b6 0x23da065c331127a 0xc4420880cb0712 0x96c0a88b3b06ca)) (q (w 0xde462285748197 0x10441b783650d9e 0x25f43a0891a81f7 0x3ec068411b92f6) (w 0x189432680b1018e 0x3d412d85e10de2 0x3ee39c897c818f 0x884098c2a90531))) (q (q (w 0x1bc43278487067e 0x128424c857482a3 0x26945af887c8347 0x68c06341af92de) (w 0x7bc06541a381ea 0x119c28082090baa 0x368434086010c06 0x5457c83650d76)) (q (w 0x128424c8571009a 0x32e37885e104b6 0x46e08d80010761 0x2c400880cb06f2) (w 0x12640d182ff0942 0x1cba065c0f5018e 0xbfc08d41c7880e 0x18640e3841103cb)))) (q (q (q (w 0x2c412d86f10196 0x31c02684990942 0x8841e340b181ea 0x2c402cc64f00b2) (w 0x3d4063804d0346 0x126425081e48163 0x31e07a804d00b2 0x1bfc17785010e49)) (q (w 0x178411880c70da6 0x13460b8059002a 0x3d4008868104b6 0x31c533811a818f) (w 0x16417f84a10022 0x96c0268c170932 0xcfc09885e101ea 0x3d4026825b0de2))) (q (q (w 0x1bc46d081c6818f 0x186407a825b009a 0x1bc40e340cb818e 0x31c30c825b009a) (w 0xc3415f413181ea 0x56408581eb032a 0x3d4026804502b6 0xd74576811a832b)) (q (w 0x17f42828549032a 0x128400a85e10bfe 0x305c24c805905fe 0x1a0407a825b009a) (w 0x128404c81e4832b 0x13460b849900b2 0xb204cc0f504b6 0x7ac0f78197061e)))))))) (q (q (q (q (q (q (w 0xd740ad81590216 0x4c40ca80990d76 0x16406380cb0d02 0x2c400880150bc2) (w 0x3d402680450932 0x258c0e6897a80b3 0x1804304804b0412 0x1aec6d0868103ca)) (q (w 0x17843788af906ca 0x13424c84a104b6 0xe2a04cc0150716 0x291c08d40b1802a) (w 0x14040588af905fe 0x4437880990a06 0x16407a84990942 0x141427f802c8133))) (q (q (w 0x19d2016c5090a16 0xd62f080350c32 0x3340d7800101f5 0x8c4225817f037e) (w 0x178433a86190c06 0xbfc25583250212 0x101c01a84a10932 0xdbc35d814d002a)) (q (w 0x134378825b0822 0x5435d802d01ea 0x30cc14c86810bc2 0x10441b78325080e) (w 0x3d402686f104b6 0x180430c872e805b 0x1a0401685e10a02 0x1aec1928c330532)))) (q (q (q (w 0x264208840706de 0x134008825b0de2 0xd32016c05901ea 0x140c19286030442) (w 0x178437881510682 0x1cd201acd130c9e 0x34202cc96f02c2 0xa042a480350da6)) (q (w 0x96c250804d005a 0x2f1a016c0f50022 0x394694403583f6 0x2c634181908133) (w 0x31e36287070699 0xfaa065c3771a2d 0x1bcc065841118be 0x16ac36984ca8197))) (q (q (w 0x3962228398819b 0xff207dc11f073d 0xf6410a411b8522 0x54637385568263) (w 0x2e20bfc7050319 0x16b419440b9881a 0x65636a83c48323 0x25a0cbc64118f1)) (q (w 0x1bbc09440978016 0x68e31d846a8253 0x34fa0e3c6d5056d 0x1f412441cd8dca) (w 0x17e02f827483cb 0x9720f5c41f07dd 0xb5c0564215826a 0x84a05bc0bf016e))))) (q (q (q (q (w 0x84e69383d914b2 0x69412984b7041d 0x42e018810a8463 0x2e0c5be8b5f03a9) (w 0x57408581e501fa 0x5c04283831aba 0x7e42b780010c56 0xcc15284c28217)) (q (w 0x7e40ae80010c56 0x13459640338ade 0x357401980f5132e 0x7e42b7862b02b6) (w 0x42c07282f50bc2 0x44469240338002 0x39417a85e10c56 0x19244d2404d8002))) (q (q (w 0x2d7c182411191b6 0x3de088815701ee 0x2d7c2ec820b0609 0x3dc02684910972) (w 0xcc03d806f01ea 0xe8c07281f90ade 0x400b810b0222 0x18ac0078d248067)) (q (w 0x39417a804d8bc2 0x168c66740f78002 0x3d403784c5138a 0x15bc31582a501ee) (w 0xcc1bc8b5f060a 0x41d180170222 0x1ad44e8406f8216 0x4cc29a8793084a)))) (q (q (q (w 0x3f423a8155098e 0x1bc005800900f6 0xcc1bc8b5f060a 0x3941d185e10222) (w 0x5c2aa810b05ea 0x7e42b780010c56 0x39400a804c8067 0x2cb2026c00105ea)) (q (w 0xa9402680f5132e 0x18ac17a80e50bc2 0x3d2026c56f0002 0x49c6ae807f037a) (w 0x351402680850866 0x15bc0fc803306fe 0xc408240338002 0x1adc312404d8066))) (q (q (w 0xf3402681f7003a 0x126412a8a43062a 0x3d4038812700fe 0x1361be80010c56) (w 0x2e0c2348c6303a9 0x5c033806f9442 0x3c1be80330002 0x5c0374067809a)) (q (w 0x4e4109406f8002 0xd144d5805304f2 0x1b5c1128d27024e 0xc8c03380d900de) (w 0xcc000862b009a 0x49c037404d86fa 0x136019804d00fa 0x13c409c821b1481)))))) (q (q (q (q (w 0x41a033c5510a9e 0xc602680330062 0x5441e081a904d1 0x282c06283c9079e) (w 0x179418988b50512 0x216c510883f13b2 0x1be000801710aa 0x199433183bd1215)) (q (w 0xfcc001806680e3 0x15442a784f1094e 0x31636f807101b2 0x31452085131649) (w 0x2dfc2f289110b1a 0x1b7c2a78071013e 0x25403780170002 0x13406c803106ee))) (q (q (w 0x129c214803304c6 0x243c50588f48063 0x35c2037c7390e26 0xd6410c82c9071e) (w 0x2a6415183570046 0x23dc48887270626 0x1c42a8854f00de 0x2e0c2f280170dbe)) (q (w 0x5c000806f10b6 0x144c1f940238a9e 0x29040338b250006 0x98c01980228007) (w 0x3cc0874023809a 0x43431a883f01c6 0x82c0ce40678002 0x188412785230f3e)))) (q (q (q (w 0x6ec37481f30c4a 0xfdc0d381d302ce 0xf407a83530276 0x17841f88039007e) (w 0x26e408b851308fe 0x3ac07480dd164a 0x5840f9862b00ce 0x43431e84c10c6a)) (q (w 0x3ac47b403d8002 0x1401e406790b6 0x434053863d0982 0x129c00b80010046) (w 0x8e018804d0066 0x266a01ec24502c1 0x16411d863516be 0x5c0008117048a))) (w 0xdf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,17614299407966004827251711629588635668),(2,9298190447976543060101),(3,1031427681043259561),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,127008962437301),(11,16979255381),(12,16617074115553979831828115480689942534),(13,69822218406320263755006085),(14,1112492474403037332),(16,139103322202196),(17,68009493813735317299716181),(18,7674638256168252850309),(21,534854781771479588856430534789),(22,571997517196726891597939228804),(24,68009493813728169131958357),(25,8301940162807540146261),(26,1013428677307277457),(27,139103322202328),(30,557131355101536601391841845269),(33,139102583455768),(35,8264843990133075779605),(36,139102583586856),(37,2072663),(38,68009493813734767543902293),(42,137455463948487),(43,16912678936),(44,1135006072614092912),(45,46731995848709),(46,22542068949009),(47,40134254993425),(50,1139548159443640494),(51,9297969744653746610197),(53,7084310912915574169664),(55,4665511340194985734109259637645397),(60,9297920205609078169724),(63,15436906601),(65,7084252336429577273369),(70,761183661088899096),(74,1491011),(75,68009641239055924328562821),(76,238706724847099912),(78,8744783623816507539616),(79,262469585601320996808448745492),(80,981897982156128310),(81,2028451431934945550567630908325894),(84,9335065917328211648672),(87,16778715308),(88,1139531665762689197),(89,508963389520248870),(91,515045321926098099812703469702),(92,1031430430359216309),(93,981897982156013608),(96,1139516819939524761),(97,106115691372716),(99,1130531065322373289),(100,16980295764),(101,7933027799333499977897),(102,1139545961024725149),(104,2064576),(105,68010194790009567702106260),(106,14363025563),(107,1040432131384615062),(109,69218308948374753267679286),(111,262463237855265752723526688774),(112,15436677225),(114,15436415081),(118,1044962120432017583),(119,69822882502625414171771012),(120,9335151504965202829516),(122,9798992004),(125,824242854582845526),(134,810731503327289365),(136,138549740404841),(138,70126220802709739915255944),(140,8523409190179820527769),(141,7121222419309793493125),(144,9335043399330276221076),(147,8449514115399096279176),(148,1040450275608092804),(151,65289927250954462923260038),(152,9002880402216092803241),(159,56630687899703),(160,4169428086949006450729),(161,55617081744409742328144007),(163,9076766473646993842329),(164,15089819494548301324294),(166,1139544861647274177),(175,68010047270111171421732997),(176,810733705034899477),(177,66497856833787026402869393),(178,1835073),(180,70126147047260292071727273),(181,864777999537676313),(183,70126110225837986101665990),(188,972895730904801415),(189,139103590604993),(191,14698422455),(192,5829873772402676318229),(193,1139537714687090857),(194,815247201609703581),(195,1067476821510561952),(196,1139544860908855453),(197,8560329682332482371753),(198,16778797239),(200,1139523418150256797),(201,139102583685172),(202,9335083946570933510313),(203,454910296508121096),(204,1139536614907035805),(207,900799095948648457),(209,3800358072196287201305),(210,109963377451062),(213,11274821672),(214,7121294493398921978023),(215,138548935000117),(219,8301750990182512992398),(220,7010483411371720622227),(226,8560302678328783478967),(227,1139545961024364703),(230,495453140528062502),(231,9003056068993060839629),(232,3984965150914137202761),(234,125354795409436),(235,604184865318429931882050519172),(236,35667296643781373064626231),(237,30830818457931282513018884),(239,609136020532996765652872659143),(240,1013430876397641885),(243,564565338840071053879502151705),(245,74356022307304395924291740),(246,9335151485721332916377),(254,1139545411805610156),(256,1139534415615606868),(257,4169432591651031146543),(258,8486371569251938271392),(259,69823767986873899437777020),(261,1013431426018943123),(262,1139542110183596189),(263,574474002033391393988452622470),(264,1139534415614607388),(266,7379454313388203778068),(267,722988418740655753939327975428),(280,38552297681425854047698018602723385398),(281,8412530502476195242009),(283,2150098842696874520912291057254404),(284,47833655205895),(287,139101711269940),(290,1013416031312748701),(291,30830818381368988665061396),(293,604184865318429917036764512392),(294,5829873768002482282516),(299,138551887798344),(306,454917993894551572),(309,1139516820744904852),(313,609138438975003871658649239729),(317,109961632620572),(318,1013428127551529120),(322,9002880403315805626516),(323,106114214764697),(325,1139548160047816861),(326,468430992873914404),(329,70126147164347284642439316),(330,102266461036689),(331,46732801155080),(332,12483674284),(335,8301791526421677801502),(336,69822882502625414171885704),(341,1139516270989172894),(342,1135026966690889852),(344,1139544861244244125),(349,328801260268757017),(352,869283249036984348),(353,307041168638452088749129244700),(354,139104731586767),(355,468430989786751023),(357,106115691421877),(358,139103590424767),(359,1139548160047898817),(360,106115020169376),(361,995410430440046736),(362,131407076245671),(364,609136323133350497794323972231),(371,16980435151),(372,382838957366747165),(373,1139530566855147724),(376,8560320698774204096645),(378,15302197353),(381,277330607695589446404865884176),(383,13423149161),(384,106115355779217),(386,92369446576156),(389,1139516820744765464),(395,8781690629361354981542),(398,15033409632),(405,100067639189659),(407,9335065932723051692134),(410,864796144030818462),(411,11275165801),(417,846777897163456660),(422,8560329705972452130985),(425,4161200166),(429,1035953273654026336),(431,76473634987712128990503090),(433,139103724642493),(436,869298094524932256),(438,92369178140696),(441,53328394526740),(445,118210252169366),(450,137455463833772),(454,125359358812256),(457,8560329705974398378119),(458,1139536056761712694),(459,1040455223679312073),(464,8707894651364148945029),(465,98967321649204),(466,106115154485398),(467,12886147096),(470,69822882543159460287029401),(471,138550545621044),(473,619044377067026558689062912184),(475,13893116079),(476,100066833276982),(477,562985691106394148),(479,562980193548083225),(481,118761685827763),(485,968384431072067719),(489,1040457421158785193),(491,1139534413736255641),(495,6641530511643682013209),(496,1139534415212847257),(499,8560329699925943435414),(502,508966138433806404),(504,30830486416546749686530052),(508,1013428127752855750),(509,9335065914578023194772),(512,5132068673496402938026534823723168),(514,8302003217603390611639),(521,1013429776953188485),(524,7379400274594278998037),(525,6198808653876867432469),(526,134704671678662),(529,139101173612598),(533,1013428127618572441),(534,15906668685),(535,12080619572),(536,8302003220902125445140),(537,68009493773195773224362132),(538,14362869846),(539,1035951070872674400),(541,64987179224159199817810068),(543,1044962122311327951),(545,55617081735402543207481477),(546,11275149415),(552,62128917241940),(554,139103254085719),(555,1139531664151920812),(557,109411205955716),(558,116008275722372),(559,1076479072627450006),(561,9002880402215824334996),(567,328789163828871193),(568,3726625148993387438105),(573,125357748953253),(574,125358017388676),(576,1013428677374386335),(577,981902929958609095),(578,382846104058011673),(580,131402243891334),(581,619044375701895434691239215248),(582,15053002578593220976646),(594,8302007725050838638743),(596,109963243233332),(598,15033860148),(599,972895731106373785),(600,130856380981446),(602,118761685917903),(605,950370032562618505),(612,135255367049422),(613,139104731693276),(614,13423386765),(615,8560329705973458854023),(622,6789194545579405934629),(625,3726625148993387438100),(626,120406322233476),(627,64987179224159200287596694),(652,1139531664151330880),(662,4169432575156343218193),(667,7969916788280344584325),(681,118210990121095),(687,118761685827734),(689,9335065929974206136480),(690,1013428127551529110),(706,120960977617050),(718,12953575596),(728,22541666254855),(770,1062977070777794724),(787,1071984270166769830),(834,138554371768492),(845,131407076245678),(877,454892702778335252),(891,531478636327821362),(913,139104060407996),(915,382838957366747161),(921,1949886),(933,1751936540138848260),(937,869298094524981415),(938,1751958533056086060),(944,11275083816),(945,1139537713949147248),(951,8523260544995784310824),(954,824256599887757462),(961,139100905914525),(968,103915996954781),(970,106115557138606),(974,8301904131263621701780),(975,106115557081245),(984,1040449724912705683),(989,139101174472878),(990,139100905971886),(996,56631627399206),(1005,1139514621923090613),(1016,7121298997548305088657),(1022,828762948696899734),(1027,864771401797632064),(1028,1134987379439861884),(1034,900803498021822473),(1041,8302007725051778171037),(1053,869298094524858513),(1067,8302025742745802571921),(1077,1139511872942645421),(1093,14027448510),(1102,7121303501147932459156),(1106,139103657713870),(1109,1008886589873487968),(1115,75566645344482791060209831),(1116,7305658312306623021128),(1149,138554371571901),(1170,139104597278781),(1174,4665489063924366747346849066451097),(1177,1108005919353659542),(1178,3984965149812410720297),(1181,74357424381469331744735432),(1186,7121289988698641997972),(1190,7932964725840985636894),(1191,9335178535359596953804),(1212,137454927143102),(1237,106115355779241),(1239,118761685926086),(1241,118761685434515),(1242,64875347238965),(1243,118761685926038),(1244,5839044663),(1247,4353927054535982620742),(1248,139104597278908),(1250,1013429776953188487),(1251,139102986444981),(1254,977365238222078024),(1256,137455463833759),(1261,71637267518359673010102420),(1265,139104597409980),(1271,1013429776952729733),(1272,106115691282516),(1274,30240126828564),(1276,139104663273524),(1278,9002961468658854166676),(1281,1139548159443738805),(1286,8449437547607555735699),(1288,8301904129064263073949),(1293,76472970796818189708927124),(1295,65289410679057909309161607),(1299,8781695141206178586793),(1304,7895931627206777421888),(1308,950360688727212182),(1309,1139534415481462938),(1311,1013428677374107801),(1312,712774),(1316,1126020867819806867),(1318,8560158544446727987336),(1319,7932928714643804045462),(1322,16980558062),(1324,1040433780048076967),(1328,32989040255012),(1333,531458844581601318),(1336,75566866777478066511241399),(1340,50583239565341),(1344,8412616123095850721344),(1346,16845750444),(1348,55531511914569),(1353,46733808017437),(1354,9002857885867559002276),(1356,382836208453320729),(1357,9335047902374241239068),(1359,35667370430758767011749926),(1362,7084401004151520624668),(1367,382835108740366361),(1369,756683907134595081),(1373,4949482415780776796520441406890021),(1374,9999482905),(1376,139104731644094),(1377,382838957232504861),(1389,68725181227028),(1394,55531042054164),(1397,137453383458999),(1399,869298644079460476),(1401,8412616123095850680340),(1406,9335160492370966266014),(1410,9335065929974206242976),(1414,7969822190145161576581),(1419,8523251547150365376687),(1421,869295895434641574),(1424,105014636109975),(1426,770135),(1427,73753035317191151377784965),(1428,1071983718196297894),(1431,1022418282630906004),(1432,1126035159524974767),(1434,1067476821242126496),(1437,8523224525002509566087),(1438,8449437547608159715461),(1439,9076874545743393079471),(1449,68725181546525),(1450,1134986279256465449),(1451,79170474745897),(1453,85772108734599),(1455,68725181423645),(1459,1126035154692137010),(1462,13422633001),(1463,1013428127148458119),(1464,9261364533069014925476),(1466,9298185943824139460677),(1472,15302459497),(1473,138553766936681),(1476,869278299288141848),(1478,98414210039863),(1479,9002857885867424759941),(1482,130307430523045),(1485,16980558014),(1486,120410953269398),(1489,1040450275608019076),(1493,50583239368729),(1494,64875347238931),(1495,968380035039142047),(1497,10804731924),(1498,16980304062),(1500,106115690315806),(1503,130307430523052),(1504,16980492503),(1506,139102650900639),(1508,972895731106570441),(1509,981897982156210240),(1513,14831755284),(1514,869298093987979421),(1515,7932969250889076744342),(1518,4612194982366664212548),(1523,65288783476248604302254213),(1526,9335020885181033152542),(1527,65289927187903518518485139),(1532,72240106916522971331068040),(1534,1139532208941039644),(1538,16912228436),(1542,486445941273698372),(1543,139104060186805),(1552,328785314934104084),(1562,16913006689),(1564,1139544860976062652),(1566,2064481),(1568,981902380337037398),(1569,3837386668332527419400),(1570,118211594469526),(1571,46731391901721),(1573,9261364504478491115668),(1576,3837386691973973729321),(1577,119860593524848),(1578,8560262140434175893637),(1580,137455464136910),(1581,1013430876330598560),(1585,68725181227033),(1587,1139540462862327995),(1590,35737819201567),(1594,1013428677307343008),(1595,65289410679069454651039877),(1598,9076811512392851906713),(1616,16980123831),(1620,118761685328007),(1623,8449437547608159789189),(1630,46733808017433),(1631,4362518558),(1632,4161200181),(1634,29139205857305),(1637,46732801212441),(1638,17044376592404),(1639,1013430876934512793),(1640,1044962122311262409),(1641,9076838533990616129671),(1644,119860593524820),(1647,1071984270166999238),(1649,382841706145816605),(1650,69218973103236599478550661),(1651,40134322102289),(1652,8043649699386536173714),(1657,1139540462862344349),(1660,1040457421293019305),(1667,61576208130069),(1668,29139138748441),(1669,120411020517574),(1670,1013428126947401881),(1672,16040902799),(1682,70126220951332925597876358),(1683,1031430430090764457),(1684,130618134431408136),(1693,85765463941141),(1696,7969961801733610045575),(1698,65289410719601851297374341),(1706,16913006705),(1708,16779165911),(1709,9335065917328211706009),(1712,3837251556495415607313),(1718,463904850171043881),(1719,56629010030645),(1721,1139540463197888669),(1722,56629010030633),(1723,17044108115985),(1729,454910296507981849),(1733,11207688247),(1736,16913006716),(1741,8302030241949530955840),(1744,12819292332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1969143 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133c22d80cf1635 0x178467c80ef04a6 0x8c315806f06ee 0x1be0008033009a) (w 0x2e0c56d824503a9 0x134011803d00de 0xf600080170066 0xa8408a821f0185)) (q (w 0xf403e800500fe 0x18ac00b802306ee 0x91a002c0310002 0xc4c1ac89f504ce) (w 0x8e00086df01d6 0x3741f880391a49 0x27c23f851301d2 0x17843158a41164a))) (q (q (w 0xbd404a83b901ca 0xc60008337088a 0x2a141d480d50da1 0x1ba413986950532) (w 0x7cc2aa83f70896 0x18ac07285e10526 0xc141ed8311068e 0xe8c36b80d918c6)) (q (w 0x5c08883b90046 0xf600082f5088a 0x82c14c816d01a5 0x188c24c845b0d2a) (w 0x129c3748cd11172 0xc1401e8353046a 0xbc4018864918c6 0x3942f083110526)))) (q (q (q (w 0xee401183a30c56 0xcc1b682f50bca 0x129c22280170222 0x76c06c80050002) (w 0x11141dc80e901ba 0x129c002803306da 0x163400140318002 0xc42a8854f09e2)) (q (w 0x444019836d0bca 0xbd42538337002e 0x28a001c001000a 0x153c38983330b62) (w 0x129c39c88d91292 0x3ac2f280170222 0xbd400180150746 0x4002836d01ca))) (q (q (w 0xe00b80d10066 0x1c9c07587130a9d 0x16a453c827a800b 0x3841e984a90b12) (w 0xb2018c2ff1702 0x33e4107800f0012 0xb626d84d70bc2 0x6bc5af864712c1)) (q (w 0x191c4d2403384f6 0xe14493403d92c2 0x82411086b50776 0x249a026c6050c02) (w 0x1a0406383850e7a 0xf437485e1009a 0x18ac01681a50626 0x2e0407083d30952))))) (q (q (q (q (w 0x400b800305fe 0xc40c3404d8aaa 0x1834011884903de 0x694019804d0c8e) (w 0xf4c254862b005a 0xc17f8b8101c2 0xc62aa8001002e 0x8241dd8287122d)) (q (w 0x8c42480310c0a 0xc4c019804d0c8e 0xf430683d30952 0x38401681a5002e) (w 0x155431582ff1702 0x257a011c0010006 0xc00b803d0e72 0xc4c00c40318002))) (q (q (w 0xd3414d83e50952 0x66c0d083ab073a 0x17945b682ff0c56 0x2540708b810bc2) (w 0x216200cc0d9034a 0x7c40f7883319ce 0x154411c8019037e 0xc43238003034a)) (q (w 0x2d4c13d40198002 0x118426685010032 0xb400b803d0046 0xc17f8b8101c2) (w 0x662aa80010c56 0x26e423f8d8b0c49 0x1ba45c085e10c56 0x1cc41fb800101c2)))) (q (q (q (w 0xc07086e90e0a 0x11fc4dc40238002 0x8c629869319be 0x3845c085e10c56) (w 0x5c01e87390032 0x34411880030002 0xbfc31580170aaa 0x40708b810bc2)) (q (w 0x3407a40198006 0xf4c11281d68047 0x4a2016c5e10dae 0xe5c2b484810826) (w 0x2c007808a8063 0xe441c783568017 0xf608089448067 0x243c46c8d6d1331))) (q (q (w 0x25c400c897c809b 0x12d42eb406f8ad6 0x1f60ef841c80e3 0x1d2c18c86f71759) (w 0xa9c10b87790eaa 0x17741468c0d003e 0x349c4d58278803f 0x364204fc37d044a)) (q (w 0x4040ae80a383f2 0x30f44c4406f80de 0x2022061c019014f 0x1cc2062c10101f2) (w 0x37c4fa40c78e0a 0x1a440440cf94c2 0x30c4b8406980e6 0x44c40440d392fa)))))) (q (q (q (q (q (w 0x1ad462540d5823a 0x30c6ac897c81bb 0x1ae44fe40df92e2 0x2bbc2208bf881c7) (w 0x5740378989186a 0x37406f80791012 0x26da037c3810686 0x30c4be806f0226)) (q (w 0x1be1c080e312e2 0x1bc06fc56b014d 0x1be4b880c312fa 0x30f44c4856b136d) (w 0x88c06a88090a8a 0x25c4061897d00de 0x1b406f815880df 0x30c4be806f023a))) (q (q (w 0x2622037c38112e2 0x56a051cc3d0146 0x40406a80a301be 0x1bc07c80790702) (w 0x1be4b880c312fa 0x1e608e856d143d 0x15ac43f85951311 0x25f40a9815b01fe)) (q (w 0x293a06fc9710186 0x2fbc40440e3863e 0x15b41bf8d4500f2 0x3964b880c312fa) (w 0x3a62b581131365 0xb4a072c0e501a1 0x10ac5f3889d1116 0x314068837f199e)))) (q (q (q (w 0x29c2b5811d01aa 0x25c407280c312fa 0x1b1c22f872c81ab 0x1bac2b580d5136e) (w 0x25c4061897d014e 0x65c1d0899281df 0x350402980690112 0x2584074806f02aa)) (q (w 0x11fc4db86cb01ca 0x3bc1568b350abe 0x15ac37580d51266 0x29c4b880c312fa) (w 0x37c19d860880d3 0x153c022899308c2 0x3640628ae50aa2 0x157c072896100d2))) (q (q (w 0x2cd44db86cb0d72 0x35449980ef055a 0x30c4be856b0dd6 0x1a605180a712e2) (w 0x174a037c4930989 0x5242464089837e 0x23a400c88e68147 0x3163a288de814f)) (q (w 0xe1a06ac4610575 0x37e225883b0822 0x29c203ec6b900f9 0xeba072c299150a) (w 0x23d43a288df1942 0x1824113865881df 0x123c06540f38c02 0x32e57584050d92))))) (q (q (q (q (w 0x12b207bcbc10325 0x138426440a7814e 0x22140e083de81fb 0x29c1f08bc5107e) (w 0x218c21788f7095a 0x762062c8f5018a 0x23b44fc866f08ca 0x66415887830e46)) (q (w 0xfdc17080c50b56 0x2ed407b88e50952 0x1b8421788f7047e 0x29c25680ef11ba) (w 0x21f40738858814f 0xdc63a82ea818b 0x21c207bcb0501df 0x316c2c485ab1756))) (q (q (w 0x1acc492410592c6 0x168430680fd0666 0x27446bb8892820f 0x3ac08389770dd2) (w 0x271c41580a70626 0x41462085a110ae 0x1bfc077856f109a 0x3be4b18ca11206)) (q (w 0x3bc2d385350ba9 0x169c2e940ef92e6 0x4162ba803705d6 0x222c43882cd03cd) (w 0x174c2eb85890b56 0x213408289630aea 0x2a244ba410592a6 0x29e40534107859a)))) (q (q (q (w 0x1eec083844906fe 0x169c4388c41076e 0x41e2c485a10b56 0x270443883ab05d1) (w 0x5044ba86d30312 0x240c08389c7014e 0x4141eb88cd1942 0x25f421a80ef12a6)) (q (w 0x25ec3a189730e72 0x119449a410592c6 0x29c083c66f12ea 0x2e6c28c8723059a) (w 0xd8c4b186e90b42 0x1b4c083410b92ee 0x271c0a68723014e 0x233408582eb0b4e))) (q (q (w 0x25dc1b1896305ce 0xdc2b182ea820f 0xb9c08380c10aea 0x191c082897706c6) (w 0x25cc4be80ef12a6 0x10d43a187390e8a 0x1e5405340c192f6 0x6fc623896281df)) (q (w 0x7cc42688710182 0x25ec3a189731462 0x29a060c4290182 0x30421a41059a4e) (w 0x42e1ee80a6820f 0x112a087c04b1809 0x31a088c3d9060e 0x5448f41158dd2))))))) (q (q (q (q (q (q (w 0xc6c11b4117814e 0x36414280c48253 0x50663a8c528267 0x314a0a4c5a90b46) (w 0x15a401b827d0ac6 0x55600b896e82a3 0x261a0abc4311149 0x2f1444f815706e6)) (q (w 0x55e683815512f6 0x7cc0a4c1490ba5 0xefc43e41598ad2 0x269461e898702b2) (w 0xc4b7416782ae 0x25ec61e898702db 0x55e4af815702ce 0x2f146838373113d))) (q (q (w 0x59e61e804b12f6 0xc443e8d09113d 0x644b7403182b2 0xc40c4c97b02b3) (w 0x55c4af8167130e 0xcc16482c28063 0x157a019c35906ae 0x1bac49941578906)) (q (w 0xc0c26e80ce82cf 0x9041218383011a 0x984535804d10fa 0x167420584150322) (w 0xd3c4a4899d07ee 0x15b40b381570dc2 0x266424b803110b2 0x5544bd895f092a)))) (q (q (q (w 0x1fc4df40cf987a 0x2b0a0c8c9991322 0xa2c4f1887d0756 0x1a2c0c886d30cfa) (w 0x11fc24a80cf1582 0x1bfc37583130dc2 0x15b40b3815712de 0x5544bd803110b2)) (q (w 0x15b42af895f187a 0x25ec4af803110b2 0x21f2067cc3d02aa 0x1c8c67983ab05d2) (w 0x25bc25f84fb09fa 0xa1c026415788e6 0x253c1fb86930b5e 0x5ec5cd84b10d72))) (q (q (w 0x342c0ab8c531792 0x1bac2b685bf069e 0x1ec37f815512f6 0x12542478c58809b) (w 0x47408980f5009a 0x25ec37586ff019e 0x21644af8c3d02aa 0x3f4629404d8062)) (q (w 0x261c21586eb0a6a 0x25ea03dc495091e 0x261c03d80cf82da 0xc685897a80f7) (w 0x55e42c856f12de 0x25ec21585350281 0x55c2b781f90006 0x25bc4c3885900f6))))) (q (q (q (q (w 0xe4af8031009a 0x31dc5f7807901e9 0x7e42b780cf0063 0x542026c0a706fe) (w 0x31456d407b87ba 0x26940a4896f10fa 0x62402680a700f6 0x4da03dc95f0006)) (q (w 0x7cc4b780cf818a 0x13442c807b037e 0x622026c95f0006 0x1364af804d0ad2) (w 0x13403dcc3d130d 0x30f20a0c97b02aa 0x5040268987178a 0xdfc2b680308293))) (q (q (w 0x54636a8c3c8063 0x1bfc46c82cf0465 0x21642aa8c3d05a2 0xc053895f0062) (w 0xc60a0804d130e 0xa642ce8a850751 0x3e4089843a82ab 0x5b608e855e82af)) (q (w 0x1e5421c82dd12f1 0x88c4a280dd04ee 0x55c2a980f50202 0x9ac61e419186fa) (w 0x64442c813701b2 0x64605381bf130e 0x644029813b0119 0x504026800312be)))) (q (q (q (w 0xd12046c031037e 0x3d20c8c32102a2 0xdf40ab81938aa6 0x118c0c7815482af) (w 0x88c0ab81ff02a2 0xc0c18483210322 0x23422082fd1356 0xc053895f06fa)) (q (w 0x5240a0804d130e 0x5ec61e40318062 0x23642aa8233011b 0x40407c81928293) (w 0x2344c34151814e 0x55e5ca8342811b 0xf744f189c702a2 0xdfc4c38c3d0daa))) (q (q (w 0x55c4e34151814e 0x5420abc3dd13c6 0xc40a48859011a 0x29c02689870282) (w 0x49a001c95f0006 0x2af459e4031810a 0x2f5c096812501ea 0x13605c831f06e2)) (q (w 0x243a042c1ad013d 0x1ee03d80031942 0xc9c3d885451259 0x1e42738b0d01ea) (w 0x29a046c11f0ada 0x70443e40b986e2 0x2ebc0268caf113e 0x208a026c371063e)))))) (q (q (q (q (q (w 0x47e29a856903e6 0x4d4650804d00b2 0x49e241840480b3 0x20cc29d808f016d) (w 0x1740df805310fa 0x43409b82971a12 0x4ac026889f014e 0x16409384e11266)) (q (w 0x25bc3798569026a 0xbc263404d8012 0x14ec0fd8077016e 0x4ac44f805d1066) (w 0xbe0e280090ad2 0x21f202cc37101c5 0x164053811f0132 0x11fc02987c9046a))) (q (q (w 0x315425e84c71066 0x24cc629853508e6 0x266432b81c5005e 0x2644379856904c6) (w 0x1254202402f809a 0x49407a402f805e 0x15a44d9404d825a 0x1645b780f480b3)) (q (w 0x5644bd802f009a 0x32c0c4402f921e 0xbe487802f11b2 0x7e41bc808d0311) (w 0x164017885880b3 0x257c001890f00f6 0x1e04280068007 0x302017c2290079)))) (q (q (q (w 0x11544b9403d8096 0x17623b800c80b3 0x247c48c8471122d 0x2162068b1680ef) (w 0x29a046c4711325 0x1dc42140998466 0x32e08e80f480ef 0x2541ab812906a5)) (q (w 0x1a4c39940e3869e 0x32e0658ba2823f 0x32e06581131745 0x44e41d82cb0fe1) (w 0x49e2c48d9b0105 0x8a02dc05b01c5 0x14a405140118022 0x82c2d180108047))) (q (q (w 0x4c00840a38b52 0x12cc01181388023 0x16942d680108027 0x38e0cf813a8047) (w 0x117a094c5350021 0x22945e084b5094a 0x107402a807c8283 0x271403740558d6a)) (q (w 0x15a42e9406f8022 0x52637580fc80fb 0x54639181fd0e41 0x3c20acc3db014d) (w 0x12d405140f189b6 0x1ad45e48c588313 0xf641a2418f8d72 0x148452a41918456))))) (q (q (q (q (w 0x6e20c9c6eb135e 0x48e0ee84170246 0x1220ccc4890169 0x2e3c0534049978a) (w 0x233400c88ca8337 0x67e39c88da833b 0x16ac0cf41a59942 0x1d8446781f30baa)) (q (w 0x1b442f088d0834f 0xc4406c833d15ca 0xd5c04981a101be 0x1674180879f1422) (w 0x1cb40b8869507ee 0x1c142c380fd0e62 0x14e429980bb0a86 0x232441e805f1036))) (q (q (w 0x7cc2e385690ad6 0x6446686eb0dc2 0x174a049c761119e 0x6446680930312) (w 0x233c0f981a71196 0x24e0d288c10ec2 0x24c4418049033d 0x6745da819e8093)) (q (w 0x3332049c761119e 0x2334215883d0836 0x105c44188cb0032 0x21843b088cf0126) (w 0x16840cf40938092 0x171c27d84b50176 0x233c00c88cd0126 0x333443040df8ec2)))) (q (q (q (w 0x72c09d41898092 0x2ec29c881b1566 0x220c20b888b018e 0x232441e841b0312) (w 0x37c2e9807d0ad6 0x233c00c88cd0dd6 0x24c02488610ec2 0x106c0c4407d9196)) (q (w 0x20f4214829f0092 0x1d84467807d03f2 0x2aba024c8d91196 0x1f607586af04ca) (w 0x9605e80250115 0x1260d580491185 0x29a045c0ff014d 0x1ad45b840938646))) (q (q (w 0x37e1bf80a68177 0x10aa07fc64f02d1 0xf940534169896a 0x67611480a68313) (w 0x29a0cfc21d014d 0xd2405341a5868a 0x6a61a380a6834f 0x29a0d5c3cd014d)) (q (w 0xd2c05341ad87b2 0x6e61a180a6835f 0x29a084c32d0211 0x3e405341038206) (w 0x40608080a681f3 0x29a0ddc6d5014d 0xdf405341bd8dae 0x74e11180a6838b)))))))) (q (q (q (q (q (q (q (w 0x29a0eac31f014d 0x89405341d78642 0x76e11580a683b3 0xe2a0eec22f014d) (w 0xcb41c341df865a 0x79e52680a683cb 0x29a0f7ca95014d 0x1e4405341f1954a)) (q (w 0x7f6196832a83ef 0x29a0ffc3a5014d 0x1ef4053420b90d6 0x84e3ed80a6841f) (w 0x29a10bcb3d014d 0x28340534219965e 0x8765eb80a68437 0x29a111c9c7014d))) (q (q (w 0x280c0534225913a 0x8a65f780a6844f 0x29a115c30b014d 0x1e74053422f9ab6) (w 0x8ce15580a68463 0x582102c205014d 0x35c0534161865a 0x81e10380a681af)) (q (w 0x4320c2c185014d 0xb44053410d865a 0x2a605480a6846f 0x29a090c121014d) (w 0x71c053401d803a 0x7ae19681ea838f 0x29a0cac195014d 0x4c4053423988ae)))) (q (q (q (w 0x19603280a68263 0x29a00dc01b014d 0x54053423b928a 0x19e1968066802b) (w 0x29a016c02d014d 0x1a4053409f813e 0x37606e80a680d3 0x29a003c007014d)) (q (w 0x44405341338266 0xbe01780a68223 0x29a11fcc0f014d 0x55c05340318062) (w 0x44e08980a682af 0x29a0c8c191014d 0x22dc31340a781fe 0x1a4c51386c50d96))) (q (q (w 0x159207fc49b087e 0x9065da88a506c2 0x5ec4f181eb041d 0x1bc25f847d0bf2) (w 0xdc09780091952 0x148429884d70282 0x15a40c782b1114a 0x2ed45e082e10dd6)) (q (w 0x4a6298812880df 0x4be0fb81630309 0x175c09483970291 0x58e10c86068283) (w 0x194418b8b210e6d 0x1b1c2af8cd10d26 0x1254377855d0d96 0x63e06c8138830b))))) (q (q (q (q (w 0x120a0f5c003124d 0x31420fbc5a10b4e 0x25ba10cc3550d5e 0x5c06142438e72) (w 0x2c1401b80108187 0x2f72122c56904fa 0x4da123c91f1502 0x22648c80eb0112)) (q (w 0x2bcc59d8cf903bd 0x159c367854508ba 0x4ea124c6ef009a 0x57c29b805302d6) (w 0x157c5e5804d0256 0x12542b48397030a 0x7c40d0415f922e 0x196c07f80ed1b36))) (q (q (w 0xa5c0c7808f002a 0x20840df81c110ce 0x98c031805f0276 0x1340af84a71232) (w 0x110a0b5c34f129a 0x1cc4057829506c2 0x150c382858502e2 0x23c6cd80b713de)) (q (w 0x4b40df81c110ce 0x1ac1a7894d0256 0x3ac00d408f824a 0x1ac047813701b2) (w 0x2464377805f1042 0x23e1a7894d024a 0x18a449485db048d 0x36c047869305ce)))) (q (q (q (w 0x18340b588c30ede 0x191c25389190dde 0xd3c026892702be 0x22406c801a811f) (w 0x129c48c812715e6 0x22405188668037 0x1ac00d80151a12 0x4940af805f1042)) (q (w 0x126c1a7894d009a 0x6e461808f0ab6 0x18c2428197022d 0x2464047847f0036) (w 0x4bc04b401b82be 0x366c2a2845d1796 0x31145ce80ed0072 0x208423f801310ce))) (q (q (w 0x65c06c80e7037e 0x244c09c813b0a5a 0x191c48c860d0aaa 0x2a0432d80ff00c6) (w 0x246409a891f00ee 0x6c493815f094e 0x1a04300401384c6 0xe65e5805d0ffa)) (q (w 0x2e7412486b90d9e 0x6c0af84a7188a 0x77c48c80eb0bc2 0x98c09a8013002a) (w 0x2abc06a8aba80d7 0x355203bc3110d76 0xdac30f80899782 0x249c377806b00ee)))))) (q (q (q (q (q (w 0x77c48c801b02be 0x17841318135002a 0xe422e406b8026 0x2e7435c86cf0a8a) (w 0xe4c035847f188a 0x540ef85e10036 0xe613181350026 0x1b1c51c861b0e59)) (q (w 0x77c00d86ef188a 0x98c09a8013002a 0x4c30c80888027 0x3fc01c4013924e) (w 0x2c9c12540138026 0xc9c0c5845b0442 0x355200ac5e10d76 0x2bcc00a87750306))) (q (q (w 0x3ac25383e70942 0x2bca00ac91901ae 0x35c07580150c9e 0x6c00988c30ede) (w 0x24641a7815f094e 0x1b0c0d34013924e 0x1b9410c40158d66 0x37c089401b847a)) (q (w 0x10ac27d8cce8073 0x1de07d81fe80d7 0x22606e80150915 0x23e0c4819d035d) (w 0x12ba04bc1290b9d 0x3640d740a38ad6 0x2ed41068722815f 0x25a05bc5ab1782)))) (q (q (q (w 0x209a04bc569006e 0x4206ac2150396 0x2f0403785a70d26 0x70401940d7812e) (w 0xc4c4fa81370666 0x15a401b80d68067 0x36e09a834f01af 0xf200bc0170181)) (q (w 0x7e407b40db81b6 0x3b600b884b0ade 0x36c07683e101ad 0xe0c02440d7869e) (w 0x3b61f0803c81b7 0x19bc5728d7302c1 0x2164428846507da 0x2124173817b10a6))) (q (q (w 0x3b4021884b01ae 0x3de0b08ae48087 0x3065e2813f0181 0x32407dc6ef0589) (w 0x30644880c112d2 0x34ec0f983e307f5 0x1c24060803301b2 0x25ac02186e10852)) (q (w 0x3040bd80168183 0x3ac572889681ff 0x5c02180ff178a 0x2ff42ea40ff8182) (w 0x20bc0df81c10a66 0x3fc019805f026e 0x1c242df80c101d6 0x30637080430852))))) (q (q (q (q (w 0x10a4384803317d9 0x3ac00b895b0dc2 0x10c06b80c112a2 0x1b4c2d3814c8087) (w 0x28ec0fe835e8183 0x3fc060801081ff 0x38436985e10dde 0x10c06b834f1702)) (q (w 0x16745da40c1807a 0x860108cd881ff 0x225c232807d0bdd 0x1d42724117911e) (w 0x6d42b380b5008a 0x150c216809d0366 0x2760b981750602 0xeac1f182e9106d))) (q (q (w 0x276c06c8ae4824b 0x3de42880f703e6 0x21242d387230cfa 0x49e06b884b024a) (w 0x1c8c0a8867f01ed 0x49c00885a10e02 0x10c424884b024a 0x2c407f40f781ae)) (q (w 0x49e65e80f6824b 0x113c29e809d03c9 0xcc44b81e90baa 0x19fc15986b3131a) (w 0x1c0439181510e42 0xd3c00885a11476 0x3ac02184290e12 0x35c07b87270756)))) (q (q (q (w 0x169c09241298dc2 0x61c39141298252 0x27429e412b8b4e 0x3c439185d50d66) (w 0x4ac00885a11476 0x256c019409d83d2 0x3ac2f7811708ca 0xce370807d0bca)) (q (w 0x27401985ed024d 0x4a42f286db0092 0x3ac54c87270756 0x10c18984290e12) (w 0xce07b80c101ae 0xcc10081250041 0x32400b80218086 0x27c2010c0ed0042))) (q (q (w 0x37c11784490416 0x42c1f081f9002e 0x70410840338042 0x4ec5e289c11122) (w 0x25440dd804900c6 0x38a021c10b1096 0x10c05481bf03f6 0x8406480331096)) (q (w 0x84111404381ae 0x205409d822a80fb 0x12425a85d7037e 0xd4010803301ae) (w 0x1f42d380370022 0x39c02f8816813b 0x2e2409b81810832 0x2f1404e80a9037e))))))) (q (q (q (q (q (q (w 0x16ac2d38011006a 0x84384803700fa 0xd606b80330086 0x212442884650be9) (w 0x1d4c13f862b026e 0x26ac11c80870412 0x19bc098819b034a 0x3645ad86c90e06)) (q (w 0x4841138723032a 0x6fc0f981fb0b92 0x6ec08580a9038a 0x35c01980430042) (w 0x5f40db407d806a 0x2f4012800b0082 0x2e20480a50602 0x2a244288bab10e9))) (q (q (w 0x106406a886c804b 0x162400580251092 0xd42e385c90b42 0x10c03e80330b56) (w 0x3334436400b81ae 0x944248419111e 0xcc2d585890016 0x5ec5da80d70086)) (q (w 0x88c2d385a10022 0x2e02180170042 0x5e01d803f032d 0x8638f8bbf0e41) (w 0x27a012c63103a1 0xd6327810514b2 0xee26b84e10b5d 0x1a201fc1bb02ad)))) (q (q (q (w 0x2a244bf4041863a 0xfc0ee823a8087 0x40406f80410216 0x54112873080fb) (w 0x15ac0ae802901ba 0x37c080807d03f2 0x8a407a4015820e 0xa62b580df03f2)) (q (w 0x1f60dd810b0351 0x22ac07c80930082 0x41c00a802901be 0xa637580c6802b) (w 0x24e0858c390445 0x55417e8d610091 0x69410482e5055e 0xecc06f86b50d92))) (q (q (w 0x260431b80df088e 0x1060858040813b 0x6a049c1bb0125 0x67c13b401b8c6e) (w 0x167421e801b0092 0x2604020809d07ee 0x1284022804f12aa 0x5b423f8497093a)) (q (w 0x1bac0b3890519d2 0x2400780df00ee 0x20b40838015023a 0x67c2ce401b83ea) (w 0x11606f84390372 0x13e02480611885 0x8240fa882d008a 0x11606f84390372))))) (q (q (q (q (w 0x51c05586cb05b1 0x128408e805105be 0x124030826c813b 0x27404fc23504aa) (w 0x20b40f180451302 0x6e4104801d03ea 0x25fa022c0df0872 0x19044c08049014e)) (q (w 0x241204ec6370c96 0x274022807780ee 0x15b400a80090872 0x53c0a589cd020e) (w 0x119414640458036 0x37c0dc82090c6e 0x25fc0ec804e814b 0x37c0dc8209014a))) (q (q (w 0xbe44c3404f8c6e 0x18dc030823d04de 0x50c0ec8042814b 0x1a42cd80a50092) (w 0x13c08580ef0882 0x20b416080df1302 0x47410e890503ea 0x1441718b288087)) (q (w 0x6a2027c0ef04b2 0x2aa052c6b70d9a 0x14416c862905c6 0x6e410480a5013e) (w 0x20b40f180df009e 0x191c4c3404f83ea 0x10c37784a1009e 0x27340a5814f008a)))) (q (q (q (w 0x544b2811d0036 0x104224401b820e 0x37c1b4404181be 0x10c6ba80488087) (w 0xb94227404387ee 0x37c0a9805304e2 0x76c2ce4045823a 0x11406c8ae512fe)) (q (w 0x37c03c89550412 0x6943678566808b 0x1284377811d037a 0x13c572897e809f) (w 0x2604022823b01b2 0x1e44aa809d0086 0x10e4b2804101be 0x37c02183690091))) (q (q (w 0x1160ec80488087 0x6c004804300ed 0x1672021c107002a 0x6c0208043035a) (w 0x15ac654815a8037 0x5408e801b03f2 0x1cec00ac10701be 0xbe0d6802e8037)) (q (w 0x1004017814b0195 0x2ed4167859d007e 0x7b401d801101fa 0x1bac11186ff0126) (w 0x6c03481bb0216 0x542df810701be 0x6e39d8068802b 0xbe35a86c90351)))))) (q (q (q (q (q (w 0xee39c873b130d 0x8c439c801b130d 0x10606f807d00d2 0x167414c8b31088d) (w 0x13e39d89648087 0x37c017801d0085 0x1a200ec04103ae 0x740ed803f0076)) (q (w 0x7611d823101be 0x9c410489f10111 0x12400c864916ae 0x14c0d68015005f) (w 0x129c0f5815d0102 0x7e4219801d0852 0xe201dc56f01be 0xbc4b7403983f2))) (q (q (w 0x37c414895100c2 0xec0fc801d035a 0x5400c80150092 0xbe0fc82370072) (w 0x58c015814301e9 0x2e040de81d90436 0x155406f80010c56 0x78c22080ef002a)) (q (w 0xbc2b8801d046e 0x2015c0150aaa 0xae00a802b05fe 0xc41d6807f0001) (w 0xe60d581ad002a 0x12401dc6490001 0x129c21481eb0072 0xae00e802b002a)))) (q (q (q (w 0x74085804f00d1 0x732015c02b005e 0x1c1ad402f847a 0x214000862b086e) (w 0x37c00a896501de 0x1e01581d5003a 0x1c00e810b0035 0x6e11b8204800f)) (q (w 0x1c0fc80ef010a 0x37c00e802b03aa 0x7e4306801a800f 0xcc12180688037) (w 0x5400c801b1202 0x5408789648037 0x129c001401d8036 0x5431a80008007))) (q (q (w 0x11444b2402b8006 0x6c00a80030056 0x5407080008007 0xe00e80030c1a) (w 0x124070802d1701 0x1c08084a70c96 0x2b6c43a401b8c56 0x1c04580d9006a)) (q (w 0x12403681e70186 0x262a00ec0150076 0x12400e80e10062 0x3d403d803b0c7a) (w 0xc00380f90202 0x6c00a80190c56 0x1a2000c0150002 0x25bc00a804b0e72))))) (q (q (q (q (w 0x147c05640018002 0xa3c183811b017e 0x5a2001c07303ea 0xae40f740078ad6) (w 0x2ed46d0821313c6 0x7a42ea40158376 0x76000822a8037 0x502015c1bd0321)) (q (w 0x15ac035402d8ad2 0xe00480028063 0x152019c10d0265 0x167401440358d66) (w 0xe618180488053 0x12201dc21f0091 0xbf4024403f833e 0x10e1bb80488083))) (q (q (w 0x122027c1c50091 0x74c024405180ea 0x186129804880ab 0x122034c2210091) (w 0x9dc024406b84f2 0x1b6131825e8093 0x195a039c2630cb1 0x1b9400f407584c6)) (q (w 0xd6418c82fa803f 0x2dd203bc05f18da 0x34a203cc4610c12 0x40c047407b81ce) (w 0x111a03ec6c90d6a 0x10c58d407f809e 0x40410b406180c2 0xe04880028103)))) (q (q (q (w 0xe340b2817b1239 0x21618e898900b2 0x6341fb8cc11209 0x22602c86ff176a) (w 0x259443980471999 0x400e82270046 0x225437f80fb0112 0x1640b2891d178a)) (q (w 0x764c387391312 0xbc0278b8d0349 0x295448282b90d16 0x2e6c65083f70b3a) (w 0x1bac11f81bb0216 0x260404486dd00b2 0x261c39c8989003a 0x760428165123a))) (q (q (w 0x692023c03f0b39 0x6e202cc1ad007e 0x11e027807f008e 0x2f1444f81c91995) (w 0x1d1c4938c3d007a 0x692042c01d0e86 0x264367803f009e 0x2e6c0bd81930b3a)) (q (w 0xfe08581bb0dd6 0x88c01f8023019d 0x21642bb81c9010a 0x227c02581eb094e) (w 0x249c61e803d178a 0x8e00e87430e8e 0x32841fb8cc1121d 0x30f401e8001176a))))))))) (q (q (q (q (q (q (q (w 0x1d0c3a389270046 0x743a1896f003a 0x153c11980ae803b 0x338c022820f038e) (w 0x1b4c26585890852 0x34340628bd28047 0x2ed41708023121e 0x4429080cd10fa)) (q (w 0x132c2d085a71782 0x12c08386eb0da6 0x278a011c745003a 0x21f454981bb041e) (w 0xb84012866f016e 0x41c3a28bb51782 0xf6232801d0096 0xb8403283f71981))) (q (q (w 0xcbc37f8bb51782 0x1d1401e899901f6 0xfe00e804b020e 0x243c0518cbd074d) (w 0x132c03286b9007e 0xf44cc80fb065e 0x1bfc214895f08ca 0x2ed45e082e10dd6)) (q (w 0x264400e804b020e 0x82042c7450046 0x8621383350736 0x343400a8cc5074d) (w 0x1d8c0d880210482 0x16842af841d10fa 0x7dc0df85a70b56 0x21412280970ad2)))) (q (q (q (w 0x1bfc4b784290046 0x1d145da8bc105c2 0x8e00e804b020e 0x3082042c23d153d) (w 0x34340e183a7018a 0x74042890f197e 0x1b743a2887d0852 0x339407a40858c72)) (q (w 0x2262a283cb0976 0x6fc04480cf074d 0x257c122856907f2 0x3444290851d010a) (w 0x16843b180111332 0x1b4c06684cb0b4e 0x2ed41fb86eb0852 0x41c3a28bc10d16))) (q (q (w 0x432042c01d0096 0x19435c84e30146 0x243c07d832f0996 0x1bfc01e803f1332) (w 0x2ed45e082e10dd6 0x264400e804b020e 0x1d201ec0850e8a 0x169c2d0816f0ec6)) (q (w 0x25c2b481f70b96 0x21401e895f048a 0x41c00e896f0046 0x42011c7450096) (w 0xe5201ec5a70b42 0x210201fc91f0016 0x741d384110016 0x34ec0f0891880eb))))) (q (q (q (q (w 0x6fc03a813701d6 0x173c2ea80650ad6 0x2f0417086ff0046 0x740258107176a) (w 0x51453c8080810b 0x157c1e188070042 0x24644338071006a 0x15ac6868a3f02f2)) (q (w 0xb8437f80e9000e 0x2142d58589176a 0x229428e85210046 0x7402581071782) (w 0x1d40bd8082806b 0x1c60258107176a 0x11940058ca111fd 0x1c401f854d1502))) (q (q (w 0x8c04285ab0b12 0xd45e088a50a3a 0xd600e804b020e 0x1c648c800b0845) (w 0x3457e84fd18cd 0x31f405180370b9e 0x2ed42b583e10196 0x3ec01e84cb0d72)) (q (w 0xf4042400d8dd6 0x8c038803501f6 0xde00e804b020e 0x4e0098cc111f1) (w 0x2600480510331 0x14652481091435 0x4f424480530169 0x21940bb81c1001e)))) (q (q (q (w 0xacc0fd800900a2 0x14f42388a3b085a 0x2c447f80a10e46 0x2f1420587bb1772) (w 0x4c00580ff1942 0x3403a80eb006e 0x132c03286d3007e 0x1c401a80fb007a)) (q (w 0xfdc37586ff0046 0x41c5da8bc105c2 0x82004c01d0096 0x1bfc0038d0d0112) (w 0x148c0c984b505c2 0x6c420e8bc1007a 0x25c0fb85690abe 0x52005c02d176a))) (q (q (w 0x32841208a9b198a 0xb9c005806f00ea 0x25c016803d037e 0x2ed401185bf0012) (w 0x2600e804b020e 0x11ec02a809b0a19 0x36375893a8017 0x112a007c00901a1)) (q (w 0xc4c19983ab1766 0x216c48880670027 0x56007800912e2 0x243c42c810d0025) (w 0x3c00a873912de 0x9c5ad80868027 0x69c024815903f6 0x13c022807f089a)))))) (q (q (q (q (q (w 0x1a6c02082dd0026 0x1ad4007801d0e52 0x14042ea40158d92 0x133427c82bf0872) (w 0xe434080690c12 0x86007801d0b3a 0x10a4004825703d5 0xc40084023801e)) (q (w 0x6412140278292 0x2400e810701a6 0x8400a87328033 0x524008800f004e) (w 0x1bac62c86c50d6a 0x2a00ac01d0032 0x1ac2e485cd03f6 0x1fc0278159089a))) (q (q (w 0x10416e86850026 0x44394869b051e 0x3400780270292 0x643758c590d8e) (w 0x5432a801d0012 0x216c6c189928017 0x360c4c8400d92e2 0x3439c896f10b2)) (q (w 0x13c02c400d8012 0x2c399859d001a 0x3c0138023002a 0x1bac62c86c90d6a) (w 0x1cca005c01d0032 0x10440218b1b05aa 0x3164364800f0016 0x2442005c0190dd6)))) (q (q (q (w 0x4e004899b005e 0x1ce44cc802f121d 0x2442009c68b0026 0x243a00ac99b1aea) (w 0x5439c89991aea 0x24009873307ee 0x216c03381368027 0x33c42c401592e2)) (q (w 0x6fc00a873912de 0x3cc28385d503c2 0xdec02681cf00ba 0x1b2434d8b3f0172) (w 0x1cc00984110e66 0x316435a86c50016 0x9c0a480110dd6 0x7400780090032))) (q (q (w 0x23442d401581c2 0x11c44c8402192e2 0x1ce44b78859005f 0x2cfc05c80150042) (w 0x4c20887330d36 0x9c62c86c90016 0x1bac00e8023001e 0x2e004801901c2)) (q (w 0x17540f081fb0499 0x19c2a785890036 0x2442d801d001e 0xc443648b668027) (w 0x11407781bd034a 0x244436e8013009e 0x3c004899b12e2 0x78443e40138dd6))))) (q (q (q (q (w 0x3642a785890b36 0x13c02280ef0372 0x25bc4878859000a 0x1c28e80130e72) (w 0x3c00e83b70032 0x56027802a8027 0x6e4cd8d6f1221 0x1ce44cc8d6f121d)) (q (w 0x167436480150036 0x4c399872d07ee 0x3c00c80090dd6 0x5c00f8ae48027) (w 0x177400680b30406 0x25c4488899316ea 0x2544d289a11336 0x6400e80070026))) (q (q (w 0x8c070800b001e 0x1c44012400d8012 0x26644c884650a9a 0x4c006873912de) (w 0x32f2006c00b0046 0x4e4b8885b00f2 0x25bc42c8033026d 0x23ec0df80130e72)) (q (w 0xec223844d01de 0x1b14542804d0072 0x634021837b0d6a 0xedc26b800d0822) (w 0x74004800b000e 0x732006c00f0032 0x18c11e826f0d42 0x26944cd885b1222)))) (q (q (q (w 0x3c00c8009000e 0x2f5444f4013803a 0xa74077887d00ee 0xb1c0d1800518c6) (w 0x8f4031826f05ca 0x266448788590dba 0x4c39c899d12de 0x3c1db8019000e)) (q (w 0x121442d4005803a 0x121442c401392e2 0x2e4009873912de 0x1b24096806d1636) (w 0x14208818d06f6 0x2c00383b7001a 0x64011800f01c2 0xa2002c01d0012))) (q (q (w 0x32c008853d0006 0x15ac21580310232 0xa62005c0db000e 0x112c38386950072) (w 0x26d2006c7310e66 0x2ecc006c00d07ee 0x1bac03387270756 0x2c4b8885b0dc2)) (q (w 0x3c0048019000a 0x7ec0894013803a 0x81c450805f106a 0x216c4888013009e) (w 0x64002800b0046 0x4e00e800f0012 0x2ecc19983ab0019 0x25bc07586e10dd6))))))) (q (q (q (q (w 0x64002800b10b2 0x243c189801d001e 0x111a006c0130e72 0x1a5414c80ef0072) (w 0x13c39887330e0e 0x113c06c8bb2802b 0x167401c81ad008e 0x34007804f002a)) (q (w 0x1bac009873910b2 0x3c00c80050016 0x1b24030400b803a 0x14007800b031a) (w 0xa420b80028017 0x32c008853d022a 0x1c2b5842b0062 0x1e00480568007))) (q (q (w 0x1c011848512e1 0x6400280030016 0x3600e800f0012 0x3439c848512dd) (w 0xc003800b0046 0x740078019000a 0x4e0fd8110801b 0x11bc104818f035d)) (q (w 0xa64077801316aa 0x1ad436487070d2a 0x7400787310e66 0x16a00ac00900c6) (w 0x5e1fb859d0536 0x25c448886e1002a 0x64375800f1342 0x334c07a40158012)))) (q (q (q (w 0x21f444f812300fa 0x4c419807b00be 0x1b1c38386950532 0x7400787310e66) (w 0x243c37080170dd6 0x5439c899d12de 0xc0038063001a 0x740078019000a)) (q (w 0x2ea006c00b0046 0x4e340822d08ee 0x8439c802f12dd 0x66a00ac0070012) (w 0x4c00a80b901de 0x44026869501ca 0x1ad436286c70d92 0x5fc1bd811f0e66))) (q (q (w 0xc0068411031a 0x7400c80050016 0x62001c023001e 0x1600e8003005a) (w 0x6fc0038d3b026d 0x3c00281f903e6 0x311c43f4005803a 0xb44b881bf03e6)) (q (w 0x7ac00c80070e72 0xc2538429003a 0x2400780050002 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h11 h28 h41 h44 h58 h60 h64 h81 h106 h111 h120 h127 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1969143 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3822,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R u1 Z836 1) 21),Z1565,Z2588⟩,⟨⟨Z185,Z3961,Z185,Z185⟩,Z1041,Z1770,Z2798⟩,⟨⟨Z499,(R Z4054 u106 106),Z499,Z499⟩,Z1216,(R u101 Z1936 101),(R u121 Z3137 121)⟩,⟨⟨Z671,Z4134,Z671,Z671⟩,Z1434,(R u101 Z2311 101),Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3903,(R u1 Z44 1),(R u1 Z44 1)⟩,Z922,(R u127 Z1597 127),Z2641⟩,⟨⟨Z317,Z3979,Z317,Z317⟩,(R u21 Z1080 21),Z1811,(R u64 Z2868 64)⟩,⟨⟨Z550,Z4072,Z550,Z550⟩,(R u121 Z1268 121),(R u101 Z1996 101),(R Z3207 u128 128)⟩,⟨⟨Z723,Z4158,Z723,Z723⟩,(R u85 Z1487 85),Z2358,Z3598⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3924,(R u65 Z116 65),(R u65 Z116 65)⟩,Z954,Z1646,(R u60 Z2661 60)⟩,⟨⟨Z406,Z4018,Z406,Z406⟩,Z1129,Z1867,(R u121 Z2937 121)⟩,⟨⟨Z595,Z4090,Z595,Z595⟩,Z1334,(R Z2063 u120 120),(R u64 Z3279 64)⟩,⟨Z778,Z1518,(R u64 Z2438 64),Z3645⟩⟩,⟨⟨⟨Z160,Z3943,Z160,Z160⟩,(R Z988 u81 81),Z1712,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z466,Z4036,Z466,Z466⟩,(R u85 Z1170 85),(R u101 Z1895 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z621,Z4112,Z621,Z621⟩,Z1373,(R Z2219 u111 111),Z3359⟩,⟨Z808,Z1541,(R u121 Z2516 121),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,Z883,Z1582,Z2592⟩,⟨⟨Z190,Z3966,Z190,Z190⟩,(R u21 Z1050 21),Z1785,(R Z2803 u120 120)⟩,⟨⟨(R Z509 u106 106),Z4058,(R Z509 u106 106),(R Z509 u106 106)⟩,Z1225,(R u101 Z1940 101),Z3158⟩,⟨⟨Z687,Z4139,Z687,Z687⟩,(R Z1445 u124 124),Z2329,Z3503⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3907 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,Z926,Z1606,Z2646⟩,⟨⟨(R Z349 u69 69),Z3987,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1084 21),Z1819,(R u57 Z2922 57)⟩,⟨⟨Z556,Z4077,Z556,Z556⟩,(R u121 Z1280 121),Z2017,(R u127 Z3252 127)⟩,⟨Z740,Z1496,Z2370,Z3608⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3928,(R u65 Z127 65),(R u65 Z127 65)⟩,Z962,(R Z1655 u128 128),(R u60 Z2665 60)⟩,⟨⟨(R u65 Z437 65),Z4022,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1140 21),(R u37 Z1873 37),(R u121 Z2941 121)⟩,⟨⟨Z602,(R Z4095 u120 120),Z602,Z602⟩,Z1338,(R Z2112 u106 106),(R u64 (R Z3288 u63 63) 64)⟩,⟨Z784,Z1523,Z2474,Z3663⟩⟩,⟨⟨⟨Z172,Z3947,Z172,Z172⟩,Z1001,Z1729,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z474,Z4040,Z474,Z474⟩,Z1188,(R u101 (R Z1904 u69 69) 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z647,(R Z4117 u106 106),Z647,Z647⟩,Z1390,Z2254,Z3413⟩,⟨Z813,Z1545,Z2551,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3872,(R u65 Z27 65),(R u65 Z27 65)⟩,Z898,(R u127 Z1586 127),(R Z2615 u179 179)⟩,⟨⟨Z285,(R Z3970 u106 106),Z285,Z285⟩,(R u85 Z1062 85),Z1797,(R Z2832 u63 63)⟩,⟨⟨Z541,Z4063,Z541,Z541⟩,Z1235,(R u37 Z1960 37),(R u64 Z3172 64)⟩,⟨⟨Z700,(R Z4144 u120 120),Z700,Z700⟩,(R u21 Z1452 21),Z2340,Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3913,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z930 u81 81),(R u64 Z1616 64),Z2650⟩,⟨⟨(R Z376 u136 136),Z3997,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1104 85),(R (R Z1843 u44 44) u164 164),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u185 185)⟩,⟨⟨Z560,(R Z4082 u106 106),Z560,Z560⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2042,(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨Z756,Z1506,(R Z2380 u106 106),Z3613⟩⟩,⟨⟨⟨Z139,Z3932,Z139,Z139⟩,Z970,Z1659,Z2683⟩,⟨⟨(R u65 Z447 65),Z4026,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1154 u151 151),(R u37 Z1882 37),(R u121 Z2945 121)⟩,⟨⟨Z610,(R Z4103 u106 106),Z610,Z610⟩,Z1352,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3321⟩,⟨Z794,Z1530,(R Z2483 u111 111),Z3670⟩⟩,⟨⟨⟨Z177,Z3951,Z177,Z177⟩,(R (R Z1015 u28 28) u148 148),Z1750,Z2764⟩,⟨⟨Z478,Z4044,Z478,Z478⟩,Z1194,(R u37 Z1910 37),(R u121 Z3040 121)⟩,⟨⟨Z654,(R Z4122 u106 106),Z654,Z654⟩,Z1421,(R (R Z2270 u106 106) u124 124),Z3449⟩,⟨Z818,Z1550,(R (R Z2563 u58 58) u178 178),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3897,(R u1 Z37 1),(R u1 Z37 1)⟩,Z906,Z1591,Z2626⟩,⟨⟨Z292,Z3974,Z292,Z292⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1801,(R u127 Z2852 127)⟩,⟨⟨Z545,(R Z4068 u106 106),Z545,Z545⟩,(R u57 Z1248 57),(R u37 Z1973 37),Z3193⟩,⟨⟨Z718,(R Z4150 u120 120),Z718,Z718⟩,(R u21 Z1464 21),Z2347,Z3545⟩⟩,⟨⟨⟨Z88,Z3919,Z88,Z88⟩,Z943,Z1635,(R u60 Z2656 60)⟩,⟨⟨Z402,Z4006,Z402,Z402⟩,(R u85 Z1109 85),Z1851,(R u121 Z2933 121)⟩,⟨⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),Z4086,(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140)⟩,Z1325,Z2052,(R u64 (R u60 Z3275 60) 64)⟩,⟨(R Z773 u111 111),Z1512,Z2395,Z3639⟩⟩,⟨⟨⟨Z152,(R Z3936 u120 120),Z152,Z152⟩,Z981,(R u101 (R u65 Z1692 65) 101),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z459,(R Z4030 u120 120),Z459,Z459⟩,(R u85 Z1159 85),(R u101 Z1890 101),(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z615,Z4107,Z615,Z615⟩,(R (R (R Z1365 u11 11) u28 28) u155 155),(R (R (R (R Z2194 u11 11) u41 41) u44 44) u171 171),Z3327⟩,⟨Z801,Z1537,(R Z2487 u128 128),Z3746⟩⟩,⟨⟨⟨Z181,Z3955,Z181,Z181⟩,Z1037,(R Z1760 u106 106),Z2776⟩,⟨⟨Z488,Z4050,Z488,Z488⟩,Z1201,(R u101 Z1932 101),(R u57 Z3112 57)⟩,⟨⟨(R Z666 u69 69),Z4128,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1426,Z2276,Z3488⟩,⟨Z822,Z1554,Z2579,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R u1 Z842 1) 21),Z1570,Z2589⟩,⟨⟨Z186,Z3963,Z186,Z186⟩,(R u21 Z1044 21),Z1773,Z2799⟩,⟨⟨Z502,Z4055,Z502,Z502⟩,Z1219,(R u101 Z1937 101),(R u121 Z3138 121)⟩,⟨⟨Z677,Z4135,Z677,Z677⟩,Z1437,(R u101 Z2320 101),Z3496⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3904,(R u1 Z45 1),(R u1 Z45 1)⟩,Z923,(R u127 Z1598 127),Z2642⟩,⟨⟨(R Z326 u5 5),Z3981,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1081 21),Z1813,(R u64 Z2874 64)⟩,⟨⟨Z551,Z4073,Z551,Z551⟩,(R u121 Z1271 121),(R u101 Z2000 101),(R Z3208 u128 128)⟩,⟨⟨Z724,Z4159,Z724,Z724⟩,(R u85 Z1488 85),Z2359,Z3601⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3925,(R u65 Z117 65),(R u65 Z117 65)⟩,Z956,Z1649,(R u60 Z2662 60)⟩,⟨⟨(R u1 Z414 1),Z4019,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1130 21),Z1868,(R u121 Z2938 121)⟩,⟨⟨Z596,Z4091,Z596,Z596⟩,Z1335,(R u121 Z2102 121),(R u64 (R u60 Z3281 60) 64)⟩,⟨Z780,Z1519,Z2439,Z3647⟩⟩,⟨⟨⟨Z161,Z3944,Z161,Z161⟩,Z989,Z1723,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z469,Z4037,Z469,Z469⟩,(R u85 Z1171 85),(R u101 Z1896 101),(R u57 Z3013 57)⟩,⟨⟨Z622,(R Z4114 u106 106),Z622,Z622⟩,Z1384,Z2220,Z3372⟩,⟨Z809,Z1542,(R Z2537 u81 81),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,Z894,(R u127 Z1583 127),Z2593⟩,⟨⟨Z191,Z3967,Z191,Z191⟩,(R u21 Z1057 21),Z1788,Z2806⟩,⟨⟨(R Z510 u106 106),Z4059,(R Z510 u106 106),(R Z510 u106 106)⟩,(R Z1231 u120 120),(R u101 Z1941 101),(R u64 Z3161 64)⟩,⟨⟨(R Z692 u142 142),Z4141,(R Z692 u142 142),(R Z692 u142 142)⟩,(R Z1446 u124 124),Z2330,Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3908,(R u65 Z65 65),(R u65 Z65 65)⟩,Z927,Z1608,Z2647⟩,⟨⟨(R Z350 u69 69),Z3990,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1085 21),Z1822,(R u57 Z2923 57)⟩,⟨⟨Z557,Z4079,Z557,Z557⟩,(R Z1282 u81 81),Z2028,(R u127 Z3255 127)⟩,⟨Z744,Z1500,Z2371,Z3609⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3929 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,Z967,(R Z1656 u128 128),(R u60 Z2667 60)⟩,⟨⟨(R u65 Z441 65),(R Z4023 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1142 21),(R u37 Z1875 37),(R u121 Z2942 121)⟩,⟨⟨Z604,(R Z4096 u120 120),Z604,Z604⟩,Z1339,Z2135,Z3317⟩,⟨Z788,Z1524,Z2476,Z3665⟩⟩,⟨⟨⟨Z173,Z3948,Z173,Z173⟩,(R (R Z1011 u28 28) u148 148),Z1730,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z475,Z4041,Z475,Z475⟩,Z1189,Z1905,(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z648,(R Z4118 u106 106),Z648,Z648⟩,Z1391,Z2256,Z3415⟩,⟨Z814,Z1546,Z2557,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3892,(R u65 Z32 65),(R u65 Z32 65)⟩,Z899,Z1587,(R Z2616 u179 179)⟩,⟨⟨Z287,Z3971,Z287,Z287⟩,(R u85 Z1066 85),Z1798,(R u127 Z2849 127)⟩,⟨⟨Z542,Z4065,Z542,Z542⟩,(R u57 Z1239 57),(R u37 Z1969 37),(R u64 Z3174 64)⟩,⟨⟨Z703,Z4146,Z703,Z703⟩,(R u21 Z1456 21),Z2341,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3914 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z932 u81 81),(R u64 Z1621 64),Z2651⟩,⟨⟨(R Z377 u136 136),Z3999,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1106 85),(R (R Z1844 u44 44) u164 164),(R u121 Z2930 121)⟩,⟨⟨Z564,Z4083,Z564,Z564⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2046,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨Z762,Z1507,Z2383,Z3632⟩⟩,⟨⟨⟨Z141,Z3933,Z141,Z141⟩,Z971,(R u37 (R u1 Z1666 1) 37),Z2689⟩,⟨⟨(R u65 Z449 65),Z4027,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1156 85),(R u37 Z1885 37),(R u121 Z2977 121)⟩,⟨⟨Z612,Z4104,Z612,Z612⟩,(R (R (R Z1362 u11 11) u28 28) u155 155),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3322⟩,⟨Z795,Z1532,(R (R Z2484 u111 111) u128 128),Z3689⟩⟩,⟨⟨⟨Z178,Z3952,Z178,Z178⟩,Z1020,Z1751,Z2766⟩,⟨⟨Z479,Z4045,Z479,Z479⟩,Z1195,(R u37 Z1911 37),(R u121 Z3041 121)⟩,⟨⟨Z657,Z4124,Z657,Z657⟩,Z1422,(R (R Z2272 u106 106) u124 124),Z3469⟩,⟨Z819,Z1551,(R (R Z2565 u58 58) u178 178),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3900,(R u1 Z39 1),(R u1 Z39 1)⟩,Z908,(R u127 Z1592 127),Z2627⟩,⟨⟨(R Z294 u69 69),Z3975,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1076,Z1808,(R Z2855 u120 120)⟩,⟨⟨Z546,Z4069,Z546,Z546⟩,(R u57 Z1251 57),(R u101 Z1985 101),Z3204⟩,⟨⟨Z719,Z4152,Z719,Z719⟩,(R u85 Z1475 85),Z2348,Z3553⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3920,(R u1 Z91 1),(R u1 Z91 1)⟩,Z944,Z1637,Z2657⟩,⟨⟨Z403,(R Z4009 u120 120),Z403,Z403⟩,(R u85 Z1111 85),Z1863,(R u121 Z2934 121)⟩,⟨⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),Z4087,(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140)⟩,Z1328,Z2055,(R u64 (R u60 Z3276 60) 64)⟩,⟨(R Z774 u111 111),Z1513,Z2400,Z3641⟩⟩,⟨⟨⟨Z155,Z3938,Z155,Z155⟩,Z982,(R u101 (R u65 Z1698 65) 101),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z460,Z4032,Z460,Z460⟩,(R u85 Z1166 85),(R u101 Z1891 101),Z2999⟩,⟨⟨Z616,Z4108,Z616,Z616⟩,(R (R (R Z1366 u11 11) u28 28) u155 155),Z2205,Z3328⟩,⟨Z804,Z1538,Z2488,Z3747⟩⟩,⟨⟨⟨Z182,Z3956,Z182,Z182⟩,Z1038,(R Z1762 u106 106),Z2777⟩,⟨⟨Z491,Z4051,Z491,Z491⟩,Z1206,(R u101 Z1933 101),(R u57 Z3124 57)⟩,⟨⟨(R Z668 u69 69),(R Z4129 u120 120),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1428,(R u37 Z2278 37),Z3489⟩,⟨Z823,Z1558,Z2580,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3825,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R u1 Z847 1) 21),(R Z1577 u63 63),Z2590⟩,⟨⟨Z187,Z3964,Z187,Z187⟩,(R u21 Z1046 21),Z1774,(R Z2801 u120 120)⟩,⟨⟨(R Z507 u106 106),Z4056,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1220,(R u101 Z1938 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z681,Z4136,Z681,Z681⟩,(R Z1442 u124 124),(R u101 Z2322 101),Z3500⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3905,(R u65 Z62 65),(R u65 Z62 65)⟩,Z924,(R u127 Z1599 127),Z2644⟩,⟨⟨Z335,Z3983,Z335,Z335⟩,(R u21 Z1082 21),Z1814,(R Z2882 u184 184)⟩,⟨⟨Z554,Z4074,Z554,Z554⟩,(R u121 Z1274 121),(R Z2009 u111 111),Z3209⟩,⟨⟨Z728,(R Z4163 u120 120),Z728,Z728⟩,(R u85 Z1490 85),Z2365,Z3602⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3926,(R u65 Z118 65),(R u65 Z118 65)⟩,Z957,Z1653,Z2663⟩,⟨⟨(R (R (R Z429 u11 11) u41 41) u137 137),Z4020,(R (R (R Z429 u11 11) u41 41) u137 137),(R (R (R Z429 u11 11) u41 41) u137 137)⟩,(R u21 Z1131 21),Z1869,(R u121 Z2939 121)⟩,⟨⟨Z597,Z4092,Z597,Z597⟩,Z1336,(R u121 Z2106 121),(R u64 (R u60 Z3282 60) 64)⟩,⟨Z782,Z1520,(R u64 Z2445 64),Z3651⟩⟩,⟨⟨⟨Z163,Z3945,Z163,Z163⟩,Z992,Z1726,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z471,Z4038,Z471,Z471⟩,Z1182,(R u101 Z1898 101),(R u57 Z3014 57)⟩,⟨⟨(R Z642 u5 5),(R Z4115 u106 106),(R Z642 u5 5),(R Z642 u5 5)⟩,Z1388,(R Z2221 u111 111),Z3384⟩,⟨Z810,Z1543,Z2541,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3870,(R u65 Z23 65),(R u65 Z23 65)⟩,Z896,Z1584,Z2594⟩,⟨⟨(R Z272 u5 5),Z3968,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 (R Z1059 u5 5) 21),Z1791,Z2813⟩,⟨⟨(R Z511 u106 106),Z4060,(R Z511 u106 106),(R Z511 u106 106)⟩,(R Z1233 u120 120),Z1957,(R u64 Z3162 64)⟩,⟨⟨(R Z695 u142 142),Z4142,(R Z695 u142 142),(R Z695 u142 142)⟩,Z1447,Z2335,Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3909,(R u65 Z67 65),(R u65 Z67 65)⟩,Z928,(R u64 Z1610 64),Z2648⟩,⟨⟨(R Z352 u69 69),Z3993,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1102 u150 150),(R (R Z1839 u44 44) u164 164),(R u57 Z2925 57)⟩,⟨⟨Z558,Z4080,Z558,Z558⟩,Z1288,Z2030,(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨(R (R Z745 u11 11) u143 143),Z1501,Z2375,Z3610⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3930,(R u65 Z129 65),(R u65 Z129 65)⟩,Z968,(R Z1657 u128 128),Z2676⟩,⟨⟨(R u65 Z443 65),Z4024,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1143 21),(R u37 Z1876 37),(R u121 Z2943 121)⟩,⟨⟨Z606,Z4099,Z606,Z606⟩,Z1340,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3318⟩,⟨Z789,Z1527,Z2479,Z3666⟩⟩,⟨⟨⟨Z175,Z3949,Z175,Z175⟩,(R (R Z1013 u28 28) u148 148),Z1732,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z476,Z4042,Z476,Z476⟩,Z1190,(R u37 Z1906 37),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z650,(R Z4119 u106 106),Z650,Z650⟩,Z1392,Z2258,Z3418⟩,⟨Z815,Z1547,Z2560,Z3765⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3895,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z901,(R u127 Z1588 127),(R Z2618 u179 179)⟩,⟨⟨Z290,Z3972,Z290,Z290⟩,(R u85 Z1068 85),Z1799,(R u127 Z2850 127)⟩,⟨⟨Z543,Z4066,Z543,Z543⟩,(R u57 Z1242 57),(R u37 Z1970 37),Z3178⟩,⟨⟨Z709,Z4148,Z709,Z709⟩,(R u21 Z1461 21),Z2342,Z3522⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3916,(R u65 Z71 65),(R u65 Z71 65)⟩,Z936,(R (R Z1627 u28 28) u160 160),(R u60 Z2652 60)⟩,⟨⟨Z400,Z4001,Z400,Z400⟩,(R u85 Z1107 85),Z1845,(R u121 Z2931 121)⟩,⟨⟨Z565,Z4084,Z565,Z565⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2048,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨Z764,Z1510,Z2387,Z3635⟩⟩,⟨⟨⟨Z149,Z3934,Z149,Z149⟩,Z972,(R u37 (R u1 Z1672 1) 37),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u65 Z450 65),Z4028,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1157 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2979 121)⟩,⟨⟨Z613,Z4105,Z613,Z613⟩,(R (R Z1363 u28 28) u155 155),Z2170,Z3323⟩,⟨Z796,Z1533,(R (R Z2485 u111 111) u128 128),Z3742⟩⟩,⟨⟨⟨Z179,Z3953,Z179,Z179⟩,Z1028,Z1754,Z2768⟩,⟨⟨Z480,(R Z4046 u120 120),Z480,Z480⟩,Z1196,(R u37 Z1912 37),Z3105⟩,⟨⟨Z660,Z4125,Z660,Z660⟩,Z1423,(R (R Z2273 u106 106) u124 124),Z3470⟩,⟨Z820,Z1552,(R (R Z2567 u58 58) u178 178),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3901,(R u1 Z42 1),(R u1 Z42 1)⟩,Z920,(R u127 Z1595 127),Z2630⟩,⟨⟨(R Z296 u69 69),Z3976,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1077 21),Z1809,(R u64 Z2861 64)⟩,⟨⟨Z547,Z4070,Z547,Z547⟩,Z1256,(R u101 Z1987 101),(R Z3205 u128 128)⟩,⟨⟨Z720,(R Z4154 u120 120),Z720,Z720⟩,(R u85 Z1481 85),Z2353,Z3559⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3922,(R u1 Z92 1),(R u1 Z92 1)⟩,Z945,Z1640,(R u60 Z2658 60)⟩,⟨⟨Z404,Z4013,Z404,Z404⟩,(R u85 Z1112 85),Z1865,(R u121 Z2935 121)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4088,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,Z1330,(R Z2060 u120 120),(R u64 (R u60 Z3277 60) 64)⟩,⟨(R Z775 u111 111),Z1514,(R Z2406 u63 63),Z3642⟩⟩,⟨⟨⟨Z158,Z3940,Z158,Z158⟩,(R Z983 u81 81),(R u101 (R u65 Z1703 65) 101),Z2700⟩,⟨⟨Z463,Z4034,Z463,Z463⟩,(R u85 Z1168 85),(R u101 Z1892 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z617,Z4109,Z617,Z617⟩,Z1368,(R Z2217 u111 111),Z3351⟩,⟨Z806,Z1539,(R u57 Z2490 57),Z3749⟩⟩,⟨⟨⟨Z183,(R Z3957 u120 120),Z183,Z183⟩,Z1039,(R Z1763 u106 106),Z2796⟩,⟨⟨Z496,Z4052,Z496,Z496⟩,Z1213,(R u101 Z1934 101),(R Z3129 u63 63)⟩,⟨⟨(R Z669 u69 69),Z4131,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1431,(R u37 Z2284 37),Z3491⟩,⟨Z824,Z1559,Z2581,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z849 1) 21),Z1580,Z2591⟩,⟨⟨Z189,Z3965,Z189,Z189⟩,(R u21 Z1048 21),Z1782,(R Z2802 u120 120)⟩,⟨⟨(R Z508 u106 106),Z4057,(R Z508 u106 106),(R Z508 u106 106)⟩,Z1222,(R u101 Z1939 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z683,(R Z4137 u120 120),Z683,Z683⟩,(R Z1444 u124 124),(R Z2325 u111 111),Z3501⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3906,(R u65 Z63 65),(R u65 Z63 65)⟩,Z925,Z1600,Z2645⟩,⟨⟨Z336,Z3985,Z336,Z336⟩,(R u21 Z1083 21),Z1818,(R u57 Z2919 57)⟩,⟨⟨Z555,(R Z4075 u120 120),Z555,Z555⟩,(R u121 Z1277 121),Z2011,(R Z3210 u128 128)⟩,⟨Z734,(R u85 Z1493 85),Z2369,Z3603⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3927,(R u65 Z126 65),(R u65 Z126 65)⟩,Z959,(R Z1654 u128 128),(R u60 Z2664 60)⟩,⟨⟨(R u65 Z434 65),Z4021,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1133 21),Z1870,(R u121 Z2940 121)⟩,⟨⟨Z598,Z4093,Z598,Z598⟩,Z1337,(R u121 Z2109 121),(R u64 (R u60 Z3283 60) 64)⟩,⟨Z783,Z1521,Z2472,Z3661⟩⟩,⟨⟨⟨Z164,Z3946,Z164,Z164⟩,Z993,Z1727,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z472,(R Z4039 u106 106),Z472,Z472⟩,Z1187,(R u101 Z1901 101),(R u57 Z3015 57)⟩,⟨⟨Z645,(R Z4116 u106 106),Z645,Z645⟩,Z1389,(R Z2222 u111 111),Z3412⟩,⟨Z812,Z1544,Z2547,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3871,(R u65 Z25 65),(R u65 Z25 65)⟩,Z897,Z1585,Z2610⟩,⟨⟨Z284,Z3969,Z284,Z284⟩,(R u85 Z1060 85),Z1796,(R Z2830 u63 63)⟩,⟨⟨Z539,(R Z4061 u120 120),Z539,Z539⟩,(R Z1234 u120 120),Z1958,Z3168⟩,⟨⟨Z698,Z4143,Z698,Z698⟩,(R u21 Z1449 21),Z2336,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3912,(R u65 Z68 65),(R u65 Z68 65)⟩,Z929,Z1614,(R u60 Z2649 60)⟩,⟨⟨Z370,(R Z3995 u106 106),Z370,Z370⟩,(R u85 Z1103 85),(R (R Z1842 u44 44) u164 164),(R u57 Z2927 57)⟩,⟨⟨Z559,(R Z4081 u106 106),Z559,Z559⟩,Z1305,Z2035,(R (R u127 Z3259 127) u128 128)⟩,⟨Z751,Z1503,(R Z2377 u106 106),Z3612⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3931,(R u65 Z130 65),(R u65 Z130 65)⟩,Z969,(R Z1658 u128 128),Z2677⟩,⟨⟨(R u65 Z446 65),Z4025,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1144 21),(R u37 Z1879 37),(R u121 Z2944 121)⟩,⟨⟨Z609,Z4100,Z609,Z609⟩,Z1341,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3319⟩,⟨Z792,Z1529,(R (R Z2482 u111 111) u128 128),Z3668⟩⟩,⟨⟨⟨Z176,(R Z3950 u106 106),Z176,Z176⟩,(R (R Z1014 u28 28) u148 148),Z1735,Z2753⟩,⟨⟨Z477,Z4043,Z477,Z477⟩,Z1193,(R u37 Z1907 37),(R u121 Z3039 121)⟩,⟨⟨Z651,(R (R Z4120 u106 106) u120 120),Z651,Z651⟩,Z1393,Z2267,Z3441⟩,⟨Z816,Z1549,(R (R Z2562 u58 58) u178 178),Z3767⟩⟩⟩,⟨⟨⟨⟨Z35,Z3896,Z35,Z35⟩,Z904,(R u127 Z1589 127),(R Z2619 u179 179)⟩,⟨⟨Z291,Z3973,Z291,Z291⟩,(R u85 Z1073 85),Z1800,Z2851⟩,⟨⟨Z544,Z4067,Z544,Z544⟩,(R u57 Z1245 57),(R u37 Z1972 37),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨Z710,Z4149,Z710,Z710⟩,(R u21 Z1462 21),Z2346,Z3524⟩⟩,⟨⟨⟨Z87,Z3918,Z87,Z87⟩,Z941,Z1634,(R u60 Z2655 60)⟩,⟨⟨Z401,Z4003,Z401,Z401⟩,(R u85 Z1108 85),Z1850,(R u121 Z2932 121)⟩,⟨⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),Z4085,(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2050,(R u127 (R Z3263 u111 111) 127)⟩,⟨(R Z772 u111 111),Z1511,Z2389,Z3637⟩⟩,⟨⟨⟨Z151,Z3935,Z151,Z151⟩,Z980,(R u37 (R u1 Z1678 1) 37),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨Z455,Z4029,Z455,Z455⟩,(R u85 Z1158 85),(R u101 Z1889 101),(R u121 Z2981 121)⟩,⟨⟨Z614,Z4106,Z614,Z614⟩,(R (R (R Z1364 u11 11) u28 28) u155 155),(R (R (R (R Z2193 u11 11) u41 41) u44 44) u171 171),Z3325⟩,⟨Z800,Z1536,(R (R Z2486 u111 111) u128 128),Z3745⟩⟩,⟨⟨⟨Z180,Z3954,Z180,Z180⟩,Z1036,Z1757,Z2771⟩,⟨⟨Z486,Z4048,Z486,Z486⟩,Z1200,(R u37 Z1913 37),(R u57 Z3111 57)⟩,⟨⟨(R Z665 u69 69),Z4126,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1425,(R (R Z2275 u106 106) u124 124),Z3475⟩,⟨Z821,Z1553,Z2574,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3902,(R u1 Z43 1),(R u1 Z43 1)⟩,Z921,Z1596,Z2639⟩,⟨⟨Z305,(R Z3977 u120 120),Z305,Z305⟩,(R u21 Z1078 21),Z1810,(R u64 Z2867 64)⟩,⟨⟨Z548,Z4071,Z548,Z548⟩,(R u121 Z1265 121),(R u101 Z1988 101),(R Z3206 u128 128)⟩,⟨⟨Z722,(R Z4155 u120 120),Z722,Z722⟩,(R u85 Z1482 85),Z2354,Z3560⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3923,(R u1 Z104 1),(R u1 Z104 1)⟩,Z946,Z1643,Z2660⟩,⟨⟨Z405,Z4017,Z405,Z405⟩,Z1128,Z1866,(R u121 Z2936 121)⟩,⟨⟨Z592,Z4089,Z592,Z592⟩,Z1331,(R Z2062 u120 120),(R u64 Z3278 64)⟩,⟨Z777,Z1517,Z2435,Z3644⟩⟩,⟨⟨⟨Z159,Z3941,Z159,Z159⟩,(R Z985 u81 81),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z465,Z4035,Z465,Z465⟩,(R u85 Z1169 85),(R u101 Z1894 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z619,(R Z4110 u120 120),Z619,Z619⟩,Z1372,(R Z2218 u111 111),Z3353⟩,⟨Z807,Z1540,Z2511,Z3750⟩⟩,⟨⟨⟨Z184,Z3959,Z184,Z184⟩,Z1040,Z1765,Z2797⟩,⟨⟨Z497,Z4053,Z497,Z497⟩,Z1214,(R u101 Z1935 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R Z670 u69 69),Z4133,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1432,(R u37 Z2290 37),Z3493⟩,⟨Z825,Z1561,Z2583,Z3821⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
