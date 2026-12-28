import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2080943 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 57349) (lf 57349)) (lf 1417261) (lf 110514274869385) (lf 57731273498697)) (node (node (lf 13490004101) (lf 16107044899) (lf 13490004101) (lf 13490004101)) (lf 132504104607913) (lf 14966972615) (lf 8855504637150434525356)) (node (node (lf 14429642887) (lf 125357748158536) (lf 14429642887) (lf 14429642887)) (lf 12685107379) (lf 122610110881991) (lf 958565)) (node (lf 125905424130181) (lf 106115624304816) (lf 123710025195735) (lf 3227913))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (lf 8707709976289488437388) (lf 745549) (lf 62129453998121)) (node (node (lf 113261375774854) (lf 105565196386356) (lf 113261375774854) (lf 113261375774854)) (lf 1466515) (lf 62128917192721) (lf 16040911023)) (node (node (lf 4093878293) (lf 126458199326806) (lf 4093878293) (lf 4093878293)) (lf 68723839311901) (lf 6376104027) (lf 8389615707)) (node (lf 127005338443943) (lf 46734143692805) (lf 1013431976714764496) (lf 3211559))) (node (node (node (lf 1543577607) (lf 126453501706256) (lf 1543577607) (lf 1543577607)) (lf 16040583343) (lf 1679437) (lf 1080992018976014504)) (node (node (lf 3422740499) (lf 12885590080) (lf 3422740499) (lf 3422740499)) (lf 9002857885867424759972) (lf 132505178546321) (lf 1085498367919587536)) (node (node (lf 778255) (lf 15435915366) (lf 778255) (lf 778255)) (lf 106115557073053) (lf 68725718605909) (lf 563017031416119388)) (node (lf 468400752277356552) (lf 43435608825863) (lf 4280131071041755430980) (lf 3195197))) (node (node (node (lf 22541129293831) (lf 126454307012636) (lf 22541129293831) (lf 22541129293831)) (lf 62125695639569) (lf 15906611405) (lf 68726792429645)) (node (node (lf 10537312403) (lf 15033983072) (lf 10537312403) (lf 10537312403)) (lf 12953526441) (lf 51132995625029) (lf 811091)) (node (lf 811043) (lf 1432179870104240174) (lf 123709890863261) (lf 16779165918)) (node (lf 385069) (lf 127008023044231) (lf 4353927054535982596166) (lf 3162443)))) (node (node (node (node (lf 286727) (lf 3178861) (lf 286727) (lf 286727)) (lf 4094009381) (lf 114912455598217) (lf 62129454243881)) (node (node (lf 110512261177481) (lf 11274838056) (lf 110512261177481) (lf 110512261177481)) (lf 8855301943827497320616) (lf 14966972559) (lf 62129856897103)) (node (node (lf 14564139145) (lf 131954818023496) (lf 14564139145) (lf 14564139145)) (lf 16845856923) (lf 122609976533143) (lf 8389566549)) (node (lf 125906229436549) (lf 565315) (lf 15101321423) (lf 3227925))) (node (node (node (lf 4630814725) (lf 85771570872336) (lf 4630814725) (lf 4630814725)) (lf 4228243495) (lf 876635) (lf 128108608659625)) (node (node (lf 5436219409) (lf 12080283700) (lf 5436219409) (lf 5436219409)) (lf 33538661834773) (lf 132505178595529) (lf 1974385)) (node (node (lf 846763051944411276) (lf 138552827412566) (lf 846763051944411276) (lf 846763051944411276)) (lf 95507501207548606221221916) (lf 8255168603) (lf 2072827)) (node (lf 11745419399) (lf 97926090784102505085681668) (lf 123709958062288) (lf 3326247))) (node (node (node (lf 4764917767) (lf 138548129792016) (lf 4764917767) (lf 4764917767)) (lf 26941189333009) (lf 6241755205) (lf 876643)) (node (node (lf 10403111059) (lf 126456722931776) (lf 10403111059) (lf 10403111059)) (lf 9002857885867424645268) (lf 8855378520966094717072) (lf 1085498367650955440)) (node (node (lf 794653) (lf 16107044971) (lf 794653) (lf 794653)) (lf 139100905971885) (lf 53332555767837) (lf 4612235521360850026556)) (node (lf 128104984289447) (lf 56630687948871) (lf 130307497435301) (lf 3277119))) (node (node (node (lf 9740061023700435124228) (lf 138548935098396) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 97318524493969) (lf 1695823) (lf 110016824881924623630434348)) (node (node (lf 12147925125) (lf 15436636262) (lf 12147925125) (lf 12147925125)) (lf 12953526453) (lf 522468140014780484) (lf 2056437)) (node (lf 29139809902597) (lf 1581247) (lf 1008927827197264028) (lf 137454927200446)) (node (lf 483375) (lf 8486466157489704943750) (lf 4353927053985891008550) (lf 3293515)))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 128107132035209) (lf 7584161893)) (node (node (lf 95117487743109) (lf 117659019165736) (lf 95117487743109) (lf 95117487743109)) (lf 3959857203) (lf 62127843434569) (lf 13503516619794991923246)) (node (node (lf 972878684649324680) (lf 15301640276) (lf 972878684649324680) (lf 972878684649324680)) (lf 68723839311931) (lf 999917878962077846) (lf 7852433461)) (node (lf 1368103) (lf 1614019) (lf 1843297) (lf 3244321))) (node (node (node (lf 13221568645) (lf 105562780467216) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 1794253) (lf 132506789388489)) (node (node (lf 936845489248256140) (lf 126455917625396) (lf 936845489248256140) (lf 936845489248256140)) (lf 522450545680990244) (lf 123709085556937) (lf 508967238281003088)) (node (node (lf 8117414155484147122316) (lf 15772418144) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557187741) (lf 16846135515) (lf 2056379)) (node (lf 1384489) (lf 125907571875973) (lf 106993846205060452603936802) (lf 3260715))) (node (node (node (lf 13355786375) (lf 105563585773596) (lf 13355786375) (lf 13355786375)) (lf 62125695688721) (lf 6241755149) (lf 1925347)) (node (node (lf 1220629) (lf 138551351017536) (lf 1220629) (lf 1220629)) (lf 104465954128038) (lf 6107603027) (lf 958547)) (node (node (lf 4362313745) (lf 138554572243056) (lf 4362313745) (lf 4362313745)) (lf 9298023808194401697964) (lf 68725718556749) (lf 1139548161054703836)) (node (lf 128105521225897) (lf 98531217821735768159698950) (lf 8707908163813707907236) (lf 3227973))) (node (node (node (lf 110510650499207) (lf 1597475) (lf 110510650499207) (lf 110510650499207)) (lf 132503030849681) (lf 6375989319) (lf 132507057823917)) (node (node (lf 5838659603) (lf 1925315) (lf 5838659603) (lf 5838659603)) (lf 4228358203) (lf 1761367) (lf 2056419)) (node (lf 88253503491431971867082756) (lf 1581121) (lf 1826911) (lf 3227907)) (node (lf 10994736881380318609442) (lf 44535120453641) (lf 1071984270166999238) (lf 3293521)))) (node (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (lf 11611185293) (lf 8560262138234951729288) (lf 7047258153)) (node (node (lf 112710479093893) (lf 11275165736) (lf 112710479093893) (lf 112710479093893)) (lf 1482931) (lf 62128917192781) (lf 16175194319)) (node (node (lf 119859250954395) (lf 16107044948) (lf 119859250954395) (lf 119859250954395)) (lf 35738221977645) (lf 14564384969) (lf 974951)) (node (lf 10846892702916925472774) (lf 1613893) (lf 53332622934096) (lf 3227941))) (node (node (node (lf 13221666949) (lf 9664364560) (lf 13221666949) (lf 13221666949)) (lf 12819226791) (lf 1925327) (lf 1080992019110461640)) (node (node (lf 1543675923) (lf 138550545711156) (lf 1543675923) (lf 1543675923)) (lf 522450545680875540) (lf 123709085556881) (lf 508966138500743216)) (node (node (lf 188431) (lf 15301697636) (lf 188431) (lf 188431)) (lf 139100906021021) (lf 14698569883) (lf 68727732019261)) (node (lf 216195324652584968) (lf 1026932878448541828) (lf 59930162520101) (lf 3244337))) (node (node (node (lf 13355901063) (lf 10469670940) (lf 13355901063) (lf 13355901063)) (lf 62126769446957) (lf 14027432077) (lf 62129722662989)) (node (node (lf 46732801187861) (lf 1597524) (lf 46732801187861) (lf 46732801187861)) (lf 104465551376534) (lf 14698602707) (lf 974899)) (node (lf 1297089473536032784) (lf 9298023808193998979228) (lf 139103322218715) (lf 9335178535360133824700)) (node (lf 8560081976655523119240) (lf 118210990497927) (lf 1892455) (lf 3211591))) (node (node (node (lf 9731907717) (lf 15033172003) (lf 9731907717) (lf 9731907717)) (lf 106114751766673) (lf 14027448519) (lf 139104127590605)) (node (node (lf 1237127) (lf 16913031292) (lf 1237127) (lf 1237127)) (lf 8254906427) (lf 531476438915366934) (lf 1859763)) (node (lf 95119098552453) (lf 106115691421873) (lf 6510338135) (lf 3326211)) (node (lf 1532079) (lf 468418346611163144) (lf 1071983720075411622) (lf 3293533))))) (node (node (node (node (node (lf 155653) (lf 3228003) (lf 155653) (lf 155653)) (lf 3288703013) (lf 119311039013063) (lf 57731273498665)) (node (node (lf 110512261111941) (lf 16912449571) (lf 110512261111941) (lf 110512261111941)) (lf 132503030800529) (lf 16040714439) (lf 9298240007368015970476)) (node (node (lf 14563860629) (lf 126457259802696) (lf 14563860629) (lf 14563860629)) (lf 12685107355) (lf 122610110881943) (lf 958549)) (node (lf 99517413499013) (lf 106115624272048) (lf 15101321435) (lf 3326217))) (node (node (node (lf 4630585349) (lf 3277179) (lf 4630585349) (lf 4630585349)) (lf 1433647) (lf 876621) (lf 7047028777)) (node (node (lf 1140957193) (lf 12080144436) (lf 1140957193) (lf 1140957193)) (lf 12550824083) (lf 101553310987325458780586000) (lf 131407143362735)) (node (node (lf 6241361941) (lf 14362173526) (lf 6241361941) (lf 6241361941)) (lf 33538661785629) (lf 8255152219) (lf 8389615675)) (node (lf 11342766215) (lf 55530236715013) (lf 1013431976714764496) (lf 3227943))) (node (node (node (lf 2617319431) (lf 9664552976) (lf 2617319431) (lf 2617319431)) (lf 16040452239) (lf 5436448837) (lf 1925227)) (node (node (lf 3025491222364862709779) (lf 117660629778496) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 9002857885867424759956) (lf 132506252353681) (lf 1085498367919587504)) (node (node (lf 778303) (lf 15772467302) (lf 778303) (lf 778303)) (lf 139101174472877) (lf 51133398294557) (lf 563017031416119356)) (node (lf 97318121824421) (lf 56630687899719) (lf 4280131071041755430948) (lf 3244349))) (node (node (node (lf 40134925950983) (lf 10469859356) (lf 40134925950983) (lf 40134925950983)) (lf 62126769446929) (lf 14832738445) (lf 68726792429613)) (node (node (lf 12147925139) (lf 15301640259) (lf 12147925139) (lf 12147925139)) (lf 1581241) (lf 51132995624981) (lf 811059)) (node (lf 1351717) (lf 12953575611) (lf 139103322218653) (lf 16779165886)) (node (lf 368675) (lf 7896134315035445444742) (lf 4353927054535982596134) (lf 3195211)))) (node (node (node (node (lf 548883) (lf 3195245) (lf 548883) (lf 548883)) (lf 7315234853) (lf 119310502109321) (lf 7047274569)) (node (node (lf 13490266249) (lf 13087604776) (lf 13490266249) (lf 13490266249)) (lf 8855234388183685070992) (lf 16040714383) (lf 62129856897071)) (node (node (lf 101165137297544) (lf 138551887888456) (lf 101165137297544) (lf 101165137297544)) (lf 9224227824150620029082) (lf 999917878962176198) (lf 8389566517)) (node (lf 810742502202318980) (lf 581699) (lf 14967070935) (lf 3277077))) (node (node (node (lf 9463472261) (lf 9663963152) (lf 9463472261) (lf 9463472261)) (lf 7449468967) (lf 12175328519692063703106) (lf 132506789404873)) (node (node (lf 2951695233922430500872) (lf 117659824472116) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 29140480991253) (lf 114912858284177) (lf 62129856946225)) (node (node (lf 990878240020267148) (lf 125359358771296) (lf 990878240020267148) (lf 990878240020267148)) (lf 95509714830349899919622172) (lf 4501428942933745877018) (lf 16980599003)) (node (lf 15503581351) (lf 97926681079912863791333380) (lf 123709823844560) (lf 3162411))) (node (node (node (lf 4765048839) (lf 10469269532) (lf 4765048839) (lf 4765048839)) (lf 62125695688745) (lf 7315497029) (lf 1007723)) (node (node (lf 14161207443) (lf 12885778496) (lf 14161207443) (lf 14161207443)) (lf 12819308711) (lf 8855446076609906966672) (lf 1085497268139327664)) (node (node (lf 532497) (lf 16108052592) (lf 532497) (lf 532497)) (lf 139100905971869) (lf 68725987057741) (lf 563013732344234044)) (node (lf 101716705222821) (lf 56630151012359) (lf 134705543946405) (lf 3326271))) (node (node (node (lf 9740205138888510980100) (lf 11274616867) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 132503030849705) (lf 5436465223) (lf 110016824868412175078228012)) (node (node (lf 99516339626117) (lf 876611) (lf 99516339626117) (lf 99516339626117)) (lf 12416622761) (lf 522468140014780436) (lf 2007267)) (node (lf 55528894308389) (lf 12953575599) (lf 1135030266232520860) (lf 3162371)) (node (lf 876591) (lf 1646665) (lf 131407277777063) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3211631) (lf 1597573) (lf 1597573)) (lf 12685025453) (lf 8560262142083443769540) (lf 62129454227529)) (node (node (lf 112709673787525) (lf 123156577386536) (lf 112709673787525) (lf 112709673787525)) (lf 3557187603) (lf 62128917192783) (lf 16175194343)) (node (node (lf 118759605059720) (lf 15435874388) (lf 118759605059720) (lf 118759605059720)) (lf 33539064504349) (lf 999917328870719638) (lf 16980549861)) (node (lf 25841275035655) (lf 1630403) (lf 53332690051153) (lf 3326241))) (node (node (node (lf 11074117765) (lf 9664225296) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 1925325) (lf 132506789388457)) (node (node (lf 936845489248256136) (lf 12080472116) (lf 936845489248256136) (lf 936845489248256136)) (lf 522450545680990228) (lf 132505178579145) (lf 508967238281003056)) (node (node (lf 990895282651824268) (lf 131956428636256) (lf 990895282651824268) (lf 990895282651824268)) (lf 139101174472891) (lf 14832853147) (lf 16846119099)) (node (lf 26940786663461) (lf 125907840311429) (lf 15504023779) (lf 3309867))) (node (node (node (lf 11208351879) (lf 10469531676) (lf 11208351879) (lf 11208351879)) (lf 35737416605737) (lf 14027432133) (lf 2056427)) (node (node (lf 46731190509587) (lf 13422362691) (lf 46731190509587) (lf 46731190509587)) (lf 104465954128022) (lf 5704933395) (lf 958515)) (node (lf 6509797393) (lf 9298023808194401697948) (lf 51132995575837) (lf 1139548161054703804)) (node (lf 128104984289417) (lf 118211393167559) (lf 9003056068993060733092) (lf 3260741))) (node (node (node (lf 11342520455) (lf 13422362659) (lf 11342520455) (lf 11342520455)) (lf 106114751766697) (lf 7449731143) (lf 139104396091597)) (node (node (lf 5838659591) (lf 16107044931) (lf 5838659591) (lf 5838659591)) (lf 4094124083) (lf 52232641372183) (lf 2056403)) (node (lf 88255274378863047984037892) (lf 4362592317) (lf 53332690034775) (lf 3252619)) (node (lf 1433773) (lf 44535120437257) (lf 1071984270166999206) (lf 3178845)))) (node (node (node (node (lf 106662426886276) (lf 3252619) (lf 106662426886276) (lf 106662426886276)) (lf 15906218149) (lf 8560262142083443769480) (lf 57731139051561)) (node (node (lf 112711552966797) (lf 15771959336) (lf 112711552966797) (lf 112711552966797)) (lf 12550840499) (lf 62128917192777) (lf 16175194287)) (node (node (lf 119859250946194) (lf 16912449620) (lf 119859250946194) (lf 119859250946194)) (lf 35738221977629) (lf 15101272265) (lf 974935)) (node (lf 10847144907794593103878) (lf 46734412161093) (lf 123710025212121) (lf 3260709))) (node (node (node (lf 13221798021) (lf 117657408552976) (lf 13221798021) (lf 13221798021)) (lf 11745419407) (lf 1794243) (lf 1080992019110461608)) (node (node (lf 1812111379) (lf 12885450816) (lf 1812111379) (lf 1812111379)) (lf 103916265447589) (lf 132505178579089) (lf 132507192107217)) (node (node (lf 516119) (lf 15772450916) (lf 516119) (lf 516119)) (lf 106115557138605) (lf 9224371956933029675162) (lf 68727731888189)) (node (lf 468400752277372964) (lf 1630279) (lf 55531981545509) (lf 3277107))) (node (node (node (lf 13356032135) (lf 117658213859356) (lf 13356032135) (lf 13356032135)) (lf 62125695672337) (lf 14832738501) (lf 62129722662957)) (node (node (lf 46732801122309) (lf 14362001475) (lf 46732801122309) (lf 46732801122309)) (lf 12953526453) (lf 14430134419) (lf 1007715)) (node (lf 303139) (lf 1564735) (lf 123709890977949) (lf 1139544861982818492)) (node (lf 8560118005452542083208) (lf 127007083520135) (lf 61029808365639) (lf 3227975))) (node (node (node (lf 92918464454789) (lf 15301640227) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607917) (lf 14966989007) (lf 139104127590573)) (node (node (lf 14429642887) (lf 13422461000) (lf 14429642887) (lf 14429642887)) (lf 3959840795) (lf 531472590289027094) (lf 1728691)) (node (lf 125905692598437) (lf 869299194305118384) (lf 6510338127) (lf 3350935)) (node (lf 1925295) (lf 468418346611146760) (lf 1908841) (lf 3342685))))) (node (node (node (node (node (lf 286725) (lf 3309923) (lf 286725) (lf 286725)) (lf 4094042157) (lf 128106595147913) (lf 7584161895)) (node (node (lf 11342585993) (lf 98967321215016) (lf 11342585993) (lf 11342585993)) (lf 132504104607889) (lf 13893165199) (lf 9298226494919463764140)) (node (node (lf 12416376969) (lf 13422649416) (lf 12416376969) (lf 12416376969)) (lf 16845873339) (lf 122609976631495) (lf 958517)) (node (lf 125906229502117) (lf 106115490054320) (lf 123710025162959) (lf 3244301))) (node (node (node (lf 2483200005) (lf 3309947) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 745551) (lf 132506789404901)) (node (node (lf 3288473609) (lf 13087703092) (lf 3288473609) (lf 3288473609)) (lf 1482805) (lf 101553901350691461298487312) (lf 16040714415)) (node (node (lf 103914386186381) (lf 15772336214) (lf 103914386186381) (lf 103914386186381)) (lf 68723570810925) (lf 6241869851) (lf 8255135803)) (node (lf 15503532199) (lf 55531042086981) (lf 123709958095064) (lf 3260711))) (node (node (node (lf 4764803079) (lf 15771762704) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 6241787981) (lf 893035)) (node (node (lf 10134659219) (lf 123158187999296) (lf 10134659219) (lf 10134659219)) (lf 9002839869819446395028) (lf 8855446076609906966728) (lf 8892402629997261095088)) (node (node (lf 237585) (lf 131956831289446) (lf 237585) (lf 237585)) (lf 139101174472861) (lf 53332555767885) (lf 563017031415988284)) (node (lf 101716705222823) (lf 47833655336967) (lf 4280113054993776934948) (lf 3277117))) (node (node (node (lf 40134925950981) (lf 15771861020) (lf 40134925950981) (lf 40134925950981)) (lf 91882494649641645491191824) (lf 15906480269) (lf 110016824881924623630630988)) (node (node (lf 10537312389) (lf 15302418532) (lf 10537312389) (lf 10537312389)) (lf 1515689) (lf 46734814781461) (lf 679987)) (node (lf 29140078370853) (lf 12953575611) (lf 139103053652125) (lf 16779034814)) (node (lf 483373) (lf 8486430125394151096454) (lf 4353900032388126785574) (lf 3244363)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244397) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315365933) (lf 128107668971721) (lf 7047274537)) (node (node (lf 9887797121271134789636) (lf 109962437656616) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8855301943827497320592) (lf 1712209) (lf 13503521126143666995278)) (node (node (lf 118757323341960) (lf 14362001492) (lf 118757323341960) (lf 118757323341960)) (lf 1548349) (lf 999917878962176150) (lf 7852564565)) (node (lf 1026915284316102788) (lf 680003) (lf 14967038159) (lf 3293461))) (node (node (node (lf 10000343173) (lf 92368640737296) (lf 10000343173) (lf 10000343173)) (lf 7449600047) (lf 1695949) (lf 132506789404841)) (node (node (lf 792713258540826760) (lf 123157382692916) (lf 792713258540826760) (lf 792713258540826760)) (lf 33538661720085) (lf 132506252353743) (lf 62129722695729)) (node (node (lf 990895282651873428) (lf 126458870415456) (lf 990895282651873428) (lf 990895282651873428)) (lf 95509714816837451367415836) (lf 14967087323) (lf 16980598971)) (node (lf 15503515783) (lf 125907840344261) (lf 1859683) (lf 3195179))) (node (node (node (lf 10134560903) (lf 92369446043676) (lf 10134560903) (lf 10134560903)) (lf 35737416622097) (lf 5167947789) (lf 1941739)) (node (node (lf 14161240211) (lf 15772155968) (lf 14161240211) (lf 14161240211)) (lf 12013854871) (lf 1728595) (lf 1007733)) (node (node (lf 794641) (lf 16912449643) (lf 794641) (lf 794641)) (lf 139100905906333) (lf 53332555702301) (lf 139105067180221)) (node (lf 128104984289445) (lf 56630687883271) (lf 9003074085041039229124) (lf 3350935))) (node (node (node (lf 9731907719) (lf 12080021539) (lf 9731907719) (lf 9731907719)) (lf 106114751783057) (lf 6376005711) (lf 139104396091621)) (node (node (lf 810733704834072708) (lf 1925187) (lf 810733704834072708) (lf 810733704834072708)) (lf 12953526441) (lf 522464291522641940) (lf 2007251)) (node (lf 55528088969221) (lf 1564859) (lf 1135028616763637916) (lf 3187075)) (node (lf 483363) (lf 44535120453701) (lf 128108608413863) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 7969930299079227113608) (lf 62129454227497)) (node (node (lf 95118293082253) (lf 125355600674856) (lf 95118293082253) (lf 95118293082253)) (lf 3959840787) (lf 53331750395977) (lf 132507192058063)) (node (node (lf 118759605043336) (lf 876628) (lf 118759605043336) (lf 118759605043336)) (lf 68723570860085) (lf 123709622509769) (lf 16980549813)) (node (lf 56628003282983) (lf 1728707) (lf 6510338141) (lf 3178789))) (node (node (node (lf 13221601413) (lf 13087408144) (lf 13221601413) (lf 13221601413)) (lf 11879702671) (lf 1695939) (lf 128108474212521)) (node (node (lf 936845489248239752) (lf 15772057652) (lf 936845489248239752) (lf 936845489248239752)) (lf 522446697188851732) (lf 114912724066449) (lf 4169459615997977296944)) (node (node (lf 221207) (lf 138553498501216) (lf 221207) (lf 221207)) (lf 103916399665309) (lf 14967070931) (lf 2072701)) (node (lf 22542605918217) (lf 918844288368394372) (lf 1876069) (lf 3326251))) (node (node (node (lf 13355835527) (lf 13087506460) (lf 13355835527) (lf 13355835527)) (lf 26941055115281) (lf 14832771277) (lf 1941613)) (node (node (lf 46732801122323) (lf 13423370312) (lf 46732801122323) (lf 46732801122323)) (lf 101167016493206) (lf 6107619411) (lf 1007735)) (node (lf 6510092317) (lf 9298023808194401632412) (lf 68725718556701) (lf 1139548161054572732)) (node (lf 6789194545579406164104) (lf 127007486189767) (lf 9003074083391570215076) (lf 3293509))) (node (node (node (lf 13490004103) (lf 688163) (lf 13490004103) (lf 13490004103)) (lf 97318390276241) (lf 7449862223) (lf 139104396091565)) (node (node (lf 1237139) (lf 16107724912) (lf 1237139) (lf 1237139)) (lf 8254890043) (lf 531476438915366982) (lf 2056371)) (node (lf 88255274414894044026257412) (lf 4362575921) (lf 6510338139) (lf 3260675)) (node (lf 1532077) (lf 468418346611163204) (lf 1044962122311188646) (lf 3195229)))) (node (node (node (node (lf 1089541) (lf 3162491) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 8560262142083443753096) (lf 7584161865)) (node (node (lf 3154255887) (lf 131952670539816) (lf 3154255887) (lf 3154255887)) (lf 12148170899) (lf 53331750363153) (lf 132507191861423)) (node (node (lf 1286173) (lf 123159664394326) (lf 1286173) (lf 1286173)) (lf 68723839311925) (lf 123159866687688) (lf 7986798679)) (node (lf 11745435815) (lf 55530505183301) (lf 123710025179345) (lf 3309861))) (node (node (node (lf 7231862348606289805445) (lf 123154966773776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452263) (lf 1925339) (lf 1049465172316979368)) (node (node (lf 3422724115) (lf 13087801408) (lf 3422724115) (lf 3422724115)) (lf 101716973625493) (lf 132506252353737) (lf 132507192107185)) (node (node (lf 778263) (lf 131956697071716) (lf 778263) (lf 778263)) (lf 106115557138589) (lf 1810525) (lf 68727329366109)) (node (lf 468396903785332744) (lf 47834058006599) (lf 59930430971973) (lf 3309875))) (node (node (node (lf 7305658333200028598407) (lf 123155772080156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416572945) (lf 15906480325) (lf 68727060930637)) (node (node (lf 10182836931262867980292) (lf 14362894422) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12416622761) (lf 14698569875) (lf 1007699)) (node (lf 319523) (lf 4362592315) (lf 139103053766813) (lf 16846282943)) (node (lf 8560118009301034123400) (lf 127008023109831) (lf 56631493189671) (lf 3260743))) (node (node (node (lf 110510650499205) (lf 15435874339) (lf 110510650499205) (lf 110510650499205)) (lf 132503030833297) (lf 16040730831) (lf 130307497500845)) (node (node (lf 1761431) (lf 117661166649416) (lf 1761431) (lf 1761431)) (lf 4501284810151336230938) (lf 531476438915268630) (lf 1126034062429536434)) (node (lf 99517145063557) (lf 869299194305118384) (lf 6376087639) (lf 3178761)) (node (lf 1925307) (lf 114912455614661) (lf 62129454243941) (lf 3318163))))) (node (node (node (node (node (lf 155655) (lf 3342691) (lf 155655) (lf 155655)) (lf 7315267629) (lf 119311039013061) (lf 62129454243913)) (node (node (lf 13490069641) (lf 105564391079976) (lf 13490069641) (lf 13490069641)) (lf 7084346957107568115856) (lf 16040845519) (lf 1957999)) (node (node (lf 14564139159) (lf 15772221512) (lf 14564139159) (lf 14564139159)) (lf 12819325083) (lf 122609976631447) (lf 8389566565)) (node (lf 125905692565637) (lf 1597507) (lf 15101321431) (lf 3178773))) (node (node (node (lf 4630683653) (lf 3342715) (lf 4630683653) (lf 4630683653)) (lf 7449485359) (lf 876623) (lf 128108608659657)) (node (node (lf 5435957257) (lf 109963242962996) (lf 5435957257) (lf 5435957257)) (lf 33538661834789) (lf 123709085573321) (lf 8855513644349823500462)) (node (node (lf 121508719730837) (lf 131955757547606) (lf 121508719730837) (lf 121508719730837)) (lf 68723570810909) (lf 6376087635) (lf 13946297033705294348346)) (node (lf 127004935774343) (lf 55531042021381) (lf 123709958095056) (lf 3309863))) (node (node (node (lf 2617434119) (lf 131951059927056) (lf 2617434119) (lf 2617434119)) (lf 35737416622121) (lf 7315529805) (lf 909419)) (node (node (lf 14161191059) (lf 125357211287616) (lf 14161191059) (lf 14161191059)) (lf 9002857884217955877012) (lf 8265082710607389065360) (lf 1085498367919390896)) (node (node (lf 532509) (lf 138553901154406) (lf 532509) (lf 532509)) (lf 103915996946589) (lf 68725987057749) (lf 563017030879117372)) (node (lf 97318121824393) (lf 56629748359175) (lf 4280131071041755185188) (lf 3326269))) (node (node (node (lf 40134926016521) (lf 131951865233436) (lf 40134926016521) (lf 40134926016521)) (lf 106114751783081) (lf 8707854109071898083468) (lf 110016382146554406048989228)) (node (node (lf 12147990677) (lf 15435874371) (lf 12147990677) (lf 12147990677)) (lf 106115288703145) (lf 51132995510293) (lf 4501537042519412064306)) (node (lf 55528357437477) (lf 12953575599) (lf 1135030266232520908) (lf 15973728446)) (node (lf 876589) (lf 8486466154191170060422) (lf 4353927054535982366758) (lf 3260747)))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 1106053) (lf 1106053)) (lf 3984766962290204639244) (lf 119311039013001) (lf 57731273269289)) (node (node (lf 86321394720901) (lf 11274977320) (lf 86321394720901) (lf 86321394720901)) (lf 1466419) (lf 53331750412361) (lf 13503521126143666798638)) (node (node (lf 118759605059732) (lf 15033172052) (lf 118759605059732) (lf 118759605059732)) (lf 35738222026805) (lf 972895731106496662) (lf 7852564533)) (node (lf 1026919682362613892) (lf 811075) (lf 1008928926708973774) (lf 3326229))) (node (node (node (lf 11074084997) (lf 98965710602256) (lf 11074084997) (lf 11074084997)) (lf 4058562945784431820814) (lf 1679555) (lf 128108608430249)) (node (node (lf 936828446616682632) (lf 125356405981236) (lf 936828446616682632) (lf 936828446616682632)) (lf 270245118056103956) (lf 123709085573265) (lf 62129722499121)) (node (node (lf 990895282651873420) (lf 15033262176) (lf 990895282651873420) (lf 990895282651873420)) (lf 106115557187765) (lf 14832853203) (lf 2056411)) (node (lf 1035923583082487942) (lf 112713432342661) (lf 6913040483) (lf 3244331))) (node (node (node (lf 11208302727) (lf 98966515908636) (lf 11208302727) (lf 11208302727)) (lf 62126769446959) (lf 7315628109) (lf 1958123)) (node (node (lf 7748434236364146507923) (lf 131954281152576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819161239) (lf 5839167571) (lf 958563)) (node (node (lf 794689) (lf 16913358972) (lf 794689) (lf 794689)) (lf 7084401006900703232156) (lf 68725987057693) (lf 139104127525053)) (node (lf 101716705222793) (lf 98531217785703672605851654) (lf 9003074085041039229092) (lf 3178821))) (node (node (node (lf 92918464454791) (lf 12885426211) (lf 92918464454791) (lf 92918464454791)) (lf 132504104607919) (lf 7449747535) (lf 132507057823949)) (node (node (lf 1237015) (lf 1597547) (lf 1237015) (lf 1237015)) (lf 1531963) (lf 522468140014665748) (lf 2007219)) (node (lf 55528894275589) (lf 1564847) (lf 1135030266232406172) (lf 3195139)) (node (lf 876603) (lf 40136939708425) (lf 131407143297191) (lf 3211601)))) (node (node (node (node (lf 1597575) (lf 3309935) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 8560226109437932765320) (lf 7047258185)) (node (node (lf 112710479126669) (lf 126455112319016) (lf 112710479126669) (lf 112710479126669)) (lf 11289668610479358230546) (lf 62127843418185) (lf 132507192058031)) (node (node (lf 1946378259) (lf 1925204) (lf 1946378259) (lf 1946378259)) (lf 68723570860061) (lf 15101272279) (lf 16443547829)) (node (lf 56627600613383) (lf 1859779) (lf 6510338129) (lf 3195173))) (node (node (node (lf 11074183301) (lf 109960827043856) (lf 11074183301) (lf 11074183301)) (lf 16040468655) (lf 1794255) (lf 132506789159081)) (node (node (lf 1204243) (lf 131953475846196) (lf 1204243) (lf 1204243)) (lf 4279914870218672078868) (lf 132506252353741) (lf 508967238012370992)) (node (node (lf 778267) (lf 126459138850916) (lf 778267) (lf 778267)) (lf 139100906021045) (lf 14967070875) (lf 68727732019293)) (node (lf 26940786647049) (lf 1026930679425286276) (lf 59930162520133) (lf 3178801))) (node (node (node (lf 11208417415) (lf 109961632350236) (lf 11208417415) (lf 11208417415)) (lf 62125695672361) (lf 15906513101) (lf 68727060930661)) (node (node (lf 46731190509573) (lf 688195) (lf 46731190509573) (lf 46731190509573)) (lf 104465954029718) (lf 5839151123) (lf 974931)) (node (lf 6510092305) (lf 9298010295745849426076) (lf 105181121531399715726917660) (lf 1139548160517701820)) (node (lf 8560118009301034123428) (lf 127008023060679) (lf 9003074085041038983332) (lf 3342661))) (node (node (node (lf 110512261111943) (lf 14362001443) (lf 110512261111943) (lf 110512261111943)) (lf 132503030833321) (lf 4058707078566841466894) (lf 132507057627309)) (node (node (lf 14429642899) (lf 16912449603) (lf 14429642899) (lf 14429642899)) (lf 4228341811) (lf 423386199232135190) (lf 1859795)) (node (lf 99517413531813) (lf 35738289143856) (lf 53332690001999) (lf 3293443)) (node (lf 1925293) (lf 468414498119122952) (lf 1071984270166769830) (lf 3277149)))) (node (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (lf 15906218125) (lf 647245) (lf 7584161833)) (node (node (lf 113261375783055) (lf 138549740404776) (lf 113261375783055) (lf 113261375783055)) (lf 1532083) (lf 62127843385361) (lf 16040911055)) (node (node (lf 33537051025429) (lf 125358687682646) (lf 33537051025429) (lf 33537051025429)) (lf 68723839311917) (lf 1794139) (lf 2056315)) (node (lf 96218610196615) (lf 55531042054213) (lf 123709890961617) (lf 3162407))) (node (node (node (lf 1105927) (lf 125353990062096) (lf 1105927) (lf 1105927)) (lf 12819226767) (lf 1053962173398220994) (lf 1080992019110232232)) (node (node (lf 5570207763) (lf 109964048269376) (lf 5570207763) (lf 5570207763)) (lf 6936804533563976614036) (lf 123709085524113) (lf 132507192074417)) (node (node (lf 516111) (lf 138553766936676) (lf 516111) (lf 516111)) (lf 139101174472885) (lf 53332555817045) (lf 68726792364093)) (node (lf 468400752277372936) (lf 56630151028807) (lf 59930162274341) (lf 3178813))) (node (node (node (lf 1122313) (lf 125354795368476) (lf 1122313) (lf 1122313)) (lf 62126769446953) (lf 13758931085) (lf 68727060930605)) (node (node (lf 10182981046450943836164) (lf 15033172035) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1515701) (lf 981902380672499858) (lf 1007667)) (node (lf 417827) (lf 4362592303) (lf 139103322218701) (lf 16040845503)) (node (lf 8560118009301034107016) (lf 127007486173319) (lf 61029808136231) (lf 3342663))) (node (node (node (lf 11342520453) (lf 1925155) (lf 11342520453) (lf 11342520453)) (lf 106114751733905) (lf 14027448463) (lf 139104127393965)) (node (node (lf 14429642899) (lf 123158724870216) (lf 14429642899) (lf 14429642899)) (lf 12819341499) (lf 119311441748119) (lf 1024117)) (node (lf 125906229469349) (lf 106115624304824) (lf 6376054863) (lf 3211529)) (node (lf 128655344124076) (lf 119310502125765) (lf 7047274597) (lf 3162467))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13d2393c64b0e4d 0x15dc27a49538786 0x141c2c749558792 0x141e37d853505b2) (w 0xafe15f86ef0591 0x60e0758183068e 0xafa29ac29905a5 0x13e24abc0eb02fa)) (q (w 0x8640944959899e 0x1b74274495b842e 0xdac0ff495d8e82 0x18bc20b436586ca) (w 0x13f436b84f692bf 0x1d6c374875689ef 0x1b5e2bc84f689fb 0xcf43abc2e90585))) (q (q (w 0x25862c6850a8eb7 0xb624b1c3c309ed 0x7fc1b78763047a 0x259627e8339069a) (w 0x17462e886eb0bad 0x1d822ebc6f90be5 0xc0c08d49678de6 0x13e24b4c12b0266)) (q (w 0x1d424b5c6d90dca 0x133c275496d8e52 0x16141e9851092df 0x1e9640a87a492e3) (w 0x22dc45c866d115d 0xbac174888692e7 0x25de2d785e092eb 0x1f8a4bcc7290ea9)))) (q (q (q (w 0x1c544bc497b9042 0xd243aa497d867e 0x146c47d497f8e52 0x181435b4981921e) (w 0x23fc28c891c9307 0x145c28d88fc930b 0xf6402e4985930a 0x261e349876280bb)) (q (w 0x17324c4c6e10b89 0xb94443498b8cda 0x6942fa498d85c6 0x17d24c8c3d7131f) (w 0xf5c287499387ae 0x13be38184ee932b 0x265e45f851b1189 0x7fa4ccc7290ea5))) (q (q (w 0x266e0bb817f1276 0x161c4cec3d90a21 0x26862ff892a933f 0x7fa4d1c0e70215) (w 0x12f42d549a584e6 0x215c28d885c934f 0xae436982ae9353 0xae633684fc855f)) (q (w 0x25d445082ed1109 0x1ecc3fe87e88da7 0x7fa4d5c1f10856 0x68c16a49ad8d36) (w 0x26c60bb82be935f 0x19b44d9c69b0d85 0x1c5419f8754936b 0x7c43bd87b4936f))))) (q (q (q (q (w 0x26e60d182d68f6b 0x17124ddc36906fd 0xb9444249bd8dc6 0xb9442649bf85be) (w 0x1064229841a9383 0x271610881fe9387 0x13f24e3c2e51131 0x272e2b289c98ce6)) (q (w 0xb0a4e6c4cf09d9 0x67416b49cf8696 0x274e1b681fe93a3 0x13f24eac28103bd) (w 0x1c0c4e649d78caa 0x26762c0899c939b 0x14ea4ecc6fb05a9 0x1b94276453b8e56))) (q (q (w 0x1ece3d981f093b7 0x25944eec6ef0ea1 0x277e13b81de92cb 0x2786139817703bd) (w 0x1b2a4f1c2810705 0x273a4f2c67504ee 0x7724e7c2990e2a 0x4324f3c6370502)) (q (w 0x21c08949e9810e 0x8e4118837a93d7 0x27be072811493db 0xaca399c7330df9) (w 0x25ec40949f18dca 0x58c0dd497b8856 0x27d6394876093e7 0x1ebc4fbc81b0ee1)))) (q (q (q (w 0x86c34149f9801a 0x77a4fdc5cd0ba6 0x27f634182150436 0x27fe19b834903fd) (w 0x10ac00689f70fc9 0x280640d87e493ef 0x1732501c6db0b85 0x19e42e74a058cf2)) (q (w 0x282618682c2940f 0x282e19c834d03fd 0x33a3bcc77b0ef1 0x1b842e0477b853a) (w 0x1bf2507c4e9141b 0xe642e64a11853e 0x5ac0dd4a1389d2 0x7fa50bc615142b))) (q (q (w 0x3642754a19853e 0x287638885491437 0x171250fc1630569 0xdfa510c16b0c36) (w 0xe7c45f4a2386c6 0xc341c04a25918e 0x11e433b843e944f 0x28a61c986c90d86)) (q (w 0x28ae36482150d81 0x7fa516c6c10d0a 0x197c3a14a2f8e62 0x28ce1cf84e89463) (w 0x1dc63b987710019 0x13aa3b9c7090e89 0x242251ac2b50dca 0x1cca51bc9010cae)))))) (q (q (q (q (q (w 0xe7c4574a3989b2 0xc743b94a3b914e 0x28fe2258740947b 0x29060d58a1905a5) (w 0xb02521c03b076d 0x6840ff4a458532 0x126c31083f8948f 0x27e64fc81f09493)) (q (w 0xaca525c1851489 0x1c2451e831d0dbe 0x293638482b2947b 0x7c2527c49b07e9) (w 0x1b743a047af8f5e 0x1b6c2e04a5189d6 0x1f963f2842a94a7 0x7fa52ac32f03fd))) (q (q (w 0x214452bc347066a 0x1b743a24a59919a 0xfd252ec4e914b7 0x285a52fc39f0c26) (w 0x276c15a4a6184be 0x85c1614a638e22 0x126c250883694cb 0x29a6047813294cf)) (q (w 0x13b2535c67b0b9d 0x15142744a6d8732 0x1db43b5800c94df 0x1db607784f68ed7) (w 0x13a2517c653145d 0x1ca43b14a718732 0x29d604a80b094e7 0xacc53bc6df0e89)))) (q (q (q (w 0x29ee0d2888694f3 0x2b405980970989 0x29fe03c80ae94fb 0xaca540c4cf1439) (w 0x2a0e385832701b2 0x13a2542c0d109d5 0x195c3a04a87944a 0x197c19287429513)) (q (w 0x2a3611d80ac9517 0x452181c30306a1 0x3bc27d43518116 0x295619d8a54951f) (w 0x137a548c21706a9 0x7d41ac4a938196 0x14f42d3435386a6 0x2a5623c85a286b3))) (q (q (w 0x2a5e15a86e30b85 0x2a6636484570d85 0x1bf211dc23b0141 0x10f432888f11526) (w 0x1b842f04a938ca6 0x9b452a4a9b89f6 0xd9254ec38306fe 0xcfc3a9837f0cf6)) (q (w 0x9e41b24a9f8e52 0xb02550c37f070a 0x8543a986f50422 0x2a962aa84ea9547) (w 0x17d2553c4bd0c75 0x1a840ff4aa98b66 0x8dc109828a9557 0x142a556c38306fe))))) (q (q (q (q (w 0xcc40ff4aaf8b0a 0x2ac61c1837f0426 0x2ace26c85810a15 0x2ad607f84db0a1d) (w 0x2ade1c28211057d 0x2ae636385eb0d95 0x2aee1b485870ec9 0x2af619f894f14a9)) (q (w 0xcc6198834103fd 0x20ba55fc693116d 0x1c342764ac1893e 0x2b164638a251587) (w 0x7d414d818d0581 0x16402d82d4958f 0x2b2e0b182be9593 0x17ca566c6e10bc9))) (q (q (w 0x8e40d74acf8b66 0x2b4e027811295a3 0xb541698ac915a1 0xb12568c0fd0a1e) (w 0x2b560748115005e 0xe0c1c283670661 0x7fc1988a2295af 0x2b6656b827b04de)) (q (w 0x2b6e2af84b10b55 0xfac2678a3b09d9 0x12b42c285a895bb 0x2b8607c81ae95bf) (w 0x2b8e16882d30462 0x1d0a572c08113dd 0xeec2fc4ae78cae 0x17ac1684ae98d0e)))) (q (q (q (w 0xb52575c3690ec6 0x17b607e850f0bda 0x2bb60c880ef05a9 0xb6089802d021d) (w 0xb1416182ff1521 0x2bbe07382be9523 0x19c578c49f07f5 0x2bd6118838295e7)) (q (w 0xd8c1b3827b03fd 0xb4257bc37f070a 0xeec2f24af98356 0x2bf61cc841495f7) (w 0x142a57fc36905a1 0x17bc3b44b018b0e 0x2c160688aca9607 0x2c1e311860d1205))) (q (q (w 0x2c2637f87031235 0x2c2e381855512dd 0x44a586c66d0ea5 0xf0c27d4b0f8a2e) (w 0x271611989c49623 0x2712589c0510be9 0xe1416182c90536 0x2c5638d89588593)) (q (w 0x18fa58bc5b30bf1 0x1be41604b198bf2 0x1be41624b1b8dd6 0x8dc3b14b1d8dd6) (w 0x3258fc3650706 0x161c28847798ef2 0x2c8e10a85d49643 0x2952592c06707f5))))))) (q (q (q (q (q (q (w 0x127c35c4b2784de 0xd9c57a82d09653 0x187c30c893c95eb 0x2cb60d682d49657) (w 0xe141c1836714a9 0x274e1b789d2965f 0x2cc638b81890589 0xb42599c6870ec5)) (q (w 0xdbc3b18b35847a 0x8e416a4b378e52 0x178a59cc2990a6a 0x29941624b3b8b5e) (w 0x2cf62c3850c94cb 0x1da2565c30d1595 0x9744234b3f8d0e 0xc1437e4b4184be))) (q (q (w 0x2d0e11882d6860b 0x2d25a2c9d30a69 0x16bc2f24b478986 0x2d2e38e83c31693) (w 0x27fa5a6c3690a69 0x1d8a5a7c299166e 0x14c0564b51945e 0xccc0ff4b53809e)) (q (w 0x3645524b558686 0x7e41ab4b578e22 0x8dc5394b5983e6 0x1bd43b14b5b96aa) (w 0x2d7e2d985f096bb 0x2d0e1b38b430705 0x2d864188261119d 0x1d9c3b2869b145d)))) (q (q (q (w 0x10ac50087d096c7 0x195c32e8a018756 0x188c30f890896cb 0x2cbc5938af696cf) (w 0x2cbe37885d4964f 0x19343a94b698ea2 0xdfc16182c90dea 0xe7c49f42c9867e)) (q (w 0x8640c64b6b9216 0x14c11d4b6d8066 0xfa61c983e88477 0xf92353c64f0d4d) (w 0xe4c1f143e58726 0x137e1ca84de87c7 0xed21dcc3910771 0xe441db43b58722))) (q (q (w 0x25c628a8970876f 0x1a021f3c39307cd 0x193434146818c9a 0x1a1632686848d07) (w 0x2d32521c3911485 0x39c3ad4b4d85b6 0x199632286648eb7 0x19a2335c6450cd5)) (q (w 0x191433346698c8a 0x6660ae81988ccf 0xa5a0cdc15d0335 0xe241d5429782be) (w 0xf461c583d08757 0x5c21e7c38b079d 0x191c347417182b6 0xea61c483a88d1f))))) (q (q (q (q (w 0x1a32348c6470d21 0x19242d8468d8c8e 0x5ce0ad81728b63 0x25fa0bac15b02e9) (w 0x14544cf497f8e2a 0x278617389e0933f 0x29aa503c713140d 0x18045a54a6b8e26)) (q (w 0x254e38e89529697 0x28824aac71d12a9 0x1c4c5b44a218e1e 0x2a963848aa496d3) (w 0x28a2551c3491545 0x19344fe4a2983ee 0x2d963228b6493fb 0x259254fc713153d))) (q (q (w 0x1c7458849658e52 0x1dde3bb800c9623 0x323b7c76f0019 0x1eac0f8400d8eea) (w 0x1eae3d681f08eeb 0xa5a0f8c7b103e1 0x1ef414b47ad8f76 0x1ec63f0842a852f)) (q (w 0x10aa3ddc7e30855 0x1fa421547bd8fce 0x10ae3f5842a8fc3 0x16c23f1c8030b61) (w 0x20042d847e7900e 0x1fae40285b08fd3 0x1c9a2d8c7ff0b61 0x209c39347ff9046)))) (q (q (q (w 0x200e41287269003 0x1e7a393c81d0e4d 0x207c3ba479f903e 0x1ec640f87b08eeb) (w 0x1c9a2d8c81f0b61 0x20843cb4727903e 0x1f0641087c08f2f 0x202a3fac8210fe9)) (q (w 0x20843b748059042 0x1eae41087aa8edf 0x1fa23ddc8210f75 0x206c3c047e99042) (w 0x1e2640d87888f03 0x1e8a3ccc81b0f31 0x206c3e847a39036 0x1f6e40d87da8fa3))) (q (q (w 0x1e6a3f1c81b0fc5 0x20543e9479b902a 0x1f7640a87dc8fa7 0x7c2006c8150019) (w 0x20543de41f1902a 0x1e363fe878c8f7b 0x1fc23eac7fd0fa9 0x1ff43fc47f18ffa)) (q (w 0x1dde3fe87768ff3 0x1f2a3f0c7fd0fc1 0x1f343d447cb8f9a 0x1e0e3e687828f53) (w 0x1f1a3c7c7cd0f1d 0x1f343c947c78f9a 0x1f36478801a8f27 0x6a21ac4350035)))))) (q (q (q (q (q (w 0xe4400d4395872a 0x1ff6438801a8723 0x6a403c8ef0035 0xe4c00d4387870e) (w 0xe5e1cb801a8727 0x6a217c42f0035 0x222c00d443b8876 0x2056472801a9017)) (q (w 0x6a40dc8d50035 0x22f400d481d91b2 0x208647c801a903f 0x6a411c8f50035) (w 0x23a400d482591ba 0x21c6470801a904f 0x6a445c8a50035 0x215400d4835906a))) (q (q (w 0x6600c843e8037 0x10fa009c013087d 0x5843f34017802e 0x1f9e0b087ea887f) (w 0x1fa22d8c1610b61 0x5843f147e982c2 0x1fae38a8aa28fc7 0x2bca42aca4105ad)) (q (w 0xde45ad48a58c42 0x22f61c48b6486f3 0x207a46ac16b152d 0x175246cc0f901ea) (w 0x171a46ec74b0caa 0x26f415848e182d6 0x21a2474c16b11cb 0x2402477c31b063a)))) (q (q (q (w 0x27e2478c6230c32 0x5a447ac2930522 0x23a247cc2af0566 0xec420e48e98e1e) (w 0xe424dec631097a 0x2b9a520c0f901ea 0x1c1c5734a978e16 0x1cb413b834e9547)) (q (w 0x19b427e87510d96 0x1b02573c6330e26 0x5a579c66f096e 0x1d525adc5830b12) (w 0xb0a5b2c681043a 0x1bd43988a6506aa 0x2dc64e982d296df 0x2ca25b9c0f905a5))) (q (q (w 0x106a5bac2630cae 0x22c25bbc4bd0c6e 0x1b0a5bcc8a70786 0x15f43f04b7b8d26) (w 0xe4c20c4b7d8afe 0x2dfe07a80f91482 0x1c5414c817d0589 0x22dc30888ae9703)) (q (w 0x184430e89009707 0x24fc3088950970b 0x2dbe3748b6e970f 0x2e262ff86111289) (w 0x16825b2cb650ea1 0x22ba5c5c589095a 0x27125c6c8a70c2e 0x7740ed82d106da))))) (q (q (q (q (w 0x694349862d0bae 0x1a4c31685d6971f 0x3e407a880a9723 0x3e407a888a9727) (w 0x2ca630e8b28972b 0x1a4c5cbc1a50be5 0x2e6e31985b31733 0x2e760b5870f0561)) (q (w 0xde45cfc36b0705 0x2e721bcc37f16aa 0xb0254bca970dbe 0x2b1c14d8ba1806e) (w 0x1fac11981ff158f 0xb26164838506fe 0x1fae15f8b6d0265 0x1c1c2e186db0e81))) (q (q (w 0x134c26889f69747 0x2e9624d83fa93ef 0x1b8415f81630b89 0x1c3427784e901a2) (w 0x2ea64ed82b2974f 0x1dce3b986df1499 0x27e60ca819713f1 0xb22526c7290ec9)) (q (w 0x2932164c33f0e2a 0x86c0c64bab86d2 0x1bd416082c3006e 0x6ea0c6c4fd0eaa) (w 0xb0a5d6c1630322 0x7fa563c29b158e 0x10aa5d7c27904da 0xee25d8c4930932)))) (q (q (q (w 0x1d825d9c03908b6 0x2ede3438bb58ae2 0x2ee632286470d65 0x2eee0ae815b0375) (w 0x2ef63f0880f0cd5 0x13a25dfc0d109d9 0x66c0dd4bc18a7e 0x2f1629e89d69787)) (q (w 0x1a025e3c2db1489 0x1a1c35b4bc988c2 0x2f3638c85e09797 0x1f125e7c72d0ea9) (w 0x1d525e8c32d03e2 0x6440f4bd388c2 0x2d25eac013002e 0x13aa5ebc08f00fa))) (q (q (w 0xb6c1694bd98a7a 0x2f760778b4c97b7 0x2f7e32286470d61 0x56c0b085c310f5) (w 0x2f8e08d812e97c3 0x25325f2c6570b81 0x2f9e322864b0e86 0xdea5f4c7bf0651)) (q (w 0x151c5d14beb86d2 0x192c3a04bed8cae 0x2fc6391874497df 0xe242744bf3862e) (w 0x20243344bf5871a 0x1eda5fbc6450f62 0x171a3dbc2650eea 0x1ec43f64bf9804e)))))))) (q (q (q (q (q (q (q (w 0x2ff6103866897f7 0x9c1d487790fad 0xa643ab43a98712 0x2ffe34989f48eaf) (w 0x27fa600c6490b85 0x2d8a601c64f047a 0xb6c1b4837d0676 0x2fbe3228bee980b)) (q (w 0x6f2603c5af0dcd 0x1d2a604c15d02b6 0xe945074c0b840a 0xc445f84c0d8cc2) (w 0x110c5298740981f 0x1242f24c118cc2 0x89c1128b3a9827 0x305e2d785c2982b))) (q (q (w 0xe944fb4c198e02 0x306e5fa84eb09de 0x21a255ecabd057d 0x1d5a60ec33f067a) (w 0x304a60fc715067e 0x111c5fe4c13808e 0x308e34986c89843 0x2fe2612c5af0b81)) (q (w 0x6440de4bf982da 0x112422785c6984f 0x2ff43da88109853 0x113c2e04c2b8c8a) (w 0x30be3498766985b 0x17c2618c4c10d89 0x1a4c3158c3387ae 0x30de2608416986b)))) (q (q (q (w 0x66a5a4c7191691 0x30023cfc8090f3e 0x8143a14c018c8a 0x16e43734c398cc6) (w 0x294c3a145b98e6e 0x2f6e14c8bda94a7 0x30e261dc03b0721 0x205261cc6631406)) (q (w 0x30f60098019002e 0x2cea605c2071815 0x1a4c2fb4c3f8e32 0x2f564668bd49883) (w 0x310e2218447141d 0x1702622c27d0d8d 0x27d2623c6450c92 0x19d44cc4c498d32))) (q (q (w 0x7fa625c7150692 0x64416c4ac7958e 0x313e00c8392989b 0x3146221844712b9) (w 0x314e3f0880f0ccd 0x31563b482cf0a25 0x1d1262bc6550d95 0x94c3d94c598e42)) (q (w 0x6ac2f94c5b848e 0x274c5264c5d8d2e 0x301413d8b6298bf 0x5c4124c0586d2) (w 0x318649280190026 0x1a4c28986f70be1 0x1da2631c62b07ae 0x274c3b24c658de2))))) (q (q (q (q (w 0x14aa633c7291896 0x1344274411f823e 0x2b1e4ff8ac698d3 0x9ec137836516a1) (w 0x18ac3498a9896a3 0x1d4a635c69316a2 0x64c0df4c6d8e5a 0x31c600b8c3a98df)) (q (w 0x2f0257dcafb0a25 0x120c3b44bc189a2 0x9ec13781fe98e7 0x193c329876084df) (w 0x2e9c1868a5c98eb 0x151c32b8a0e98ef 0xf646274c798e1a 0x9c40584c4f87a6))) (q (q (w 0x6400b882284e3 0xebc20e4c7b9296 0xf5c2884c7d896a 0x270c1dc841898ff) (w 0x31f603e8c7c9903 0x320e20d80310825 0x1a9a5d0cba10585 0x29344fa8c858482)) (q (w 0xebc25a8414990f 0x404288407d80fa 0x136c1ca4c8987b2 0x32361dc84149917) (w 0x4ca647c6991459 0x1a6c3b14c91812e 0x325614e82c69927 0x1c1c1ce86610b81)))) (q (q (q (w 0x325e5fa88d6873b 0x199c1d587d5101d 0x13ac10680271933 0x19841d2895c9937) (w 0x11ac2f046618e0e 0x204c3474c9d88de 0x32861b782d0993f 0xe2c1c483f511a5)) (q (w 0x31de3838c769947 0x2162652c19d05a1 0x3102653c5470a9e 0x18dc1eb8ca9834a) (w 0x32b62c5850a9957 0x32be349862b0be1 0x178a5ccc62d1731 0x1c7c36d87690d0e))) (q (q (w 0x1d0a658c7190e8a 0x14241f14cb3863a 0x46a65ac0590902 0x10c42b54cb78192) (w 0x12041f4456b8ade 0x20407481148adf 0xd9419d8ab69973 0x32ee2b884f4956f)) (q (w 0xde265ec66d0ea1 0x9bc5cf437986d2 0x2e7e57b833316aa 0x294a63bc39f18ed) (w 0x2d0c5584cbf8cae 0x1a4c5a84ab186d2 0x330e1cf83f69983 0x143c2c2805107c9)))))) (q (q (q (q (q (w 0x13c5894cc58a1a 0x331e33786ca9627 0x332616a804f0221 0x32fe387831d197d) (w 0x2272665c0fd0a19 0x2662666c8950c22 0x1a6c5aa837d0d7a 0x1e408a46bd94e6)) (q (w 0x3f44ec850e999f 0x334e25086b899a3 0x2c7e1a08b1f0661 0x2d1266ac0750729) (w 0x178266bc29914ca 0x2c5266cc689077e 0x182c44b4cdb8af2 0x13408a4cdd911a))) (q (q (w 0x1f3c1d54cdf821e 0x3bc58a4ce18ed6 0x1c0c068896e99c7 0x339e1b482d299cb) (w 0xdea674c5790b31 0x2b344a94ceb8682 0x19c40c285ce959b 0x33be30e889c99db)) (q (w 0x173a678c70d1465 0x185c63b4cf38b66 0x123c3c7842a99eb 0x39403c810a99ef) (w 0x2cd61208b3499f3 0x2d2a67dc71d12b1 0x1a9a67ec2d10322 0x2cdc2f58cff890e)))) (q (q (q (w 0xda453986bd149a 0x2d7457f45eb95fe 0x2fda35ec1ab0d42 0x1c1c5f24b5d8416) (w 0x1d9459a8a2e97cb 0x6ba680c9d30ece 0x12f43654d038462 0x292e1a38a4a9a0b)) (q (w 0x1ada075c0eb1661 0x28342764d0784c6 0x342e1cf84ee9a13 0x17f62d785fd0b85) (w 0x1454686c4bd0b51 0x148429384ea9a1f 0x2a5e18e8a968a4f 0x2fd2688c07f13dd))) (q (q (w 0x13ba689c5470e12 0x15545fa4d158a92 0x14542d04d178e12 0x293a68dc4bd1a33) (w 0x34761c4838b0c3a 0xe2438086110b81 0x130c2d34d1f871e 0x347e32b8d1e9a43)) (q (w 0x1a7c691c3d50be1 0x349e30c85c49a4b 0x2a52694c6930ec1 0x2644b44a958b0a) (w 0xe341c584fa9a57 0xfdc31188889a5b 0xe241c5805f00fe 0x1a642c487669a5f))))) (q (q (q (q (w 0x6400983869a63 0x36418d82b29a67 0x20469788d29a6b 0xe2c31183f69a5f) (w 0x5ac6934d378712 0x349e382838f0712 0x17e269cc34509f9 0x2d244734d3b8d3e)) (q (w 0x34427688d69a7b 0x239c4ca88d29a7f 0x1ca41a187529a83 0x5ca6a1c67b0e26) (w 0x158c4bc4d458f32 0x4cc015810c9a8f 0x12bc2d4402b81ca 0xc2418387649a93))) (q (q (w 0x142c02c850c8613 0xe241c58a4e9a97 0x1d846428764949f 0xe345df810c990b) (w 0x23da6a6c7030712 0x1c4c65e4d4f9a26 0x16cc0d385f4997b 0x34dc4444d5187b6)) (q (w 0x35561d684149aa7 0x19b44b64d578962 0x3444e64d598e26 0x267e07d899e9ab7) (w 0x38c14e84db019d 0x267400b40cf81ee 0x161c2d0499d92e2 0x34ce00b8d329abb)))) (q (q (q (w 0x34ca636c66d18d9 0x8cc3634d3391da 0x26f604089bc9abf 0x3ec1ec8d571339) (w 0x87c341499d80ea 0x35862d985d29aaf 0xfda29dc5810a75 0x2c326b1c3890716)) (q (w 0xe345df4b0d8e26 0x16146994d658712 0x11f43b34d678b02 0x1ca43ac4d6988f6) (w 0x28c618f8a309ad7 0x1ada6b6c4d91a95 0xc741584d6f84be 0x35ce26d89949ae3))) (q (q (w 0x2c326bac0e7021d 0x34fa6bbc7290696 0x174269fc389071a 0x1a743614d7982c6) (w 0x35ee0d8863c8d3b 0x1b226bec0750869 0x1fc1c34d7f8d32 0x151c2744d8180e6)) (q (w 0x2ad46be84189b07 0x35f64768c4f1a66 0x361626c858b0a19 0x2dc26bec0fd1afa) (w 0x3f44768ad102f6 0xb8c0ab88ba9b0f 0xe1c15084db1b0e 0xf5c41988df0ba2))))))) (q (q (q (q (q (q (w 0x12d4258845707b2 0x35f66be841d0832 0x237a6c3c191037d 0xb8c45d8157167a) (w 0xa8426d899515a2 0x21c03a8833070e 0x35f607e8d7d0116 0x359c6c4c4d90a19)) (q (w 0x20ca6b3c4b11a66 0x36146998c7d02ae 0x359c46f82e31176 0x20420e841908f2) (w 0x345446b4c7d81fa 0x44406880e510a6 0x11e46b388df18fa 0x35f4040841d0832))) (q (q (w 0x271263ec0fd0712 0x77416a82d7053e 0x22240d282e503b6 0x23b4305862311ce) (w 0x3f46a688d69acf 0x173438988f69afb 0x2efc0884d8b9a26 0x354e1728d52977f)) (q (w 0x36046c6c2a105a9 0x188c4738889034a 0x354c6b18d8f8c16 0x234c6be805f01fa) (w 0x4f427a4c7d98fa 0xe2c6bec4fb1aa7 0x236c38d8d91871a 0x12f420e4c7d98fa)))) (q (q (q (w 0x344077810c9b27 0x365e2bc84f49b2b 0x1c6c6ccc38d0716 0x2a3a6cec8db1b37) (w 0x367e38d838d0716 0x76a6d0c13d09f5 0x1d40894da3834a 0x332607c8cc89b4b)) (q (w 0xe346b1805f177d 0x17ec46b87030712 0x33425dfc0fd18fa 0x3440c88111080a) (w 0xe2c38184ed0bca 0x17ec1c78389071a 0x189c473871901fa 0x31f45df88d311ae))) (q (q (w 0x344077810e977f 0x235c38184ed09f6 0x1c6c1c4838d0716 0x13ea5dfcbbf11b6) (w 0x3bc07e88db0e36 0x36a61c6838b1b4f 0x35326d5cab5070d 0x36b64698d3700be)) (q (w 0x34bc20280751b55 0xb944448dad1a9a 0x10165df8c7d11ae 0x237a697c35b06ed) (w 0x104441985a302ae 0x17c69b88d3010e 0x14f40688571021a 0x235c64b84ed09ea))))) (q (q (q (q (w 0xe2c20288db0e36 0x22ec63e8389071a 0x1c14172888905c6 0x10165df82df1146) (w 0x236c208c71b1a59 0x10166d48404977f 0x13ea63ec51b11a5 0xe2c07e88db071a)) (q (w 0x274c42a4d2d81de 0x86c6c54d3791da 0x362e68e88f29a9b 0x34dc6a685d10ce2) (w 0x293447b4d4d8b66 0x17c468982cb0a02 0x347447986930be6 0x239c2d98da91a9a))) (q (q (w 0x146446988d70e32 0x1c6c46d851711be 0x18946c54d4d880a 0x146446f88d31a9a) (w 0x1c6446d88e70a2e 0x169a6a6c4050e36 0x328c29e8571091a 0x1c0c6d5cc9709ea)) (q (w 0x237c28b88db11ae 0x189c47988d31a3a 0xe341c585fb0c4a 0x236c6a68d909b5b) (w 0x364620288df0a2e 0x1c4c4c54daf8af2 0x347447b88f31317 0x146446b88d31a26)))) (q (q (q (w 0x36bc27a4db1880a 0xe341c58db111b6 0x10146a68dad0b66 0x3440854d919b22) (w 0x359e6c78d669b5b 0x2e7a6c7cdad09d9 0x35f446d4b9f85c6 0x35f61c6838b0a2e)) (q (w 0x293c47b8d5911e5 0x35f446f4a4f9a26 0x1c0c64b853d149e 0x236a527c8d70c16) (w 0x146c28c88df1b32 0x35342028a4f11a6 0x34f2202cd9111ce 0x35360c88d3d834a))) (q (q (w 0x228c6becd271111 0xb5a6c8c2df05ca 0x17fc6a04d9986d2 0x22c6be4d418c2e) (w 0x228c6b188d31b5b 0x214c08889cf00be 0x344c2a480d111ee 0xe346a08c9709da)) (q (w 0x1c046c880fd0712 0x282c4294d4191ae 0x152447b86550eb2 0x325c68985c10a7a) (w 0x235c1c7838911da 0x239c0d288889b5f 0x8e46d785ff0c32 0x1bb437d89d905a6)))))) (q (q (q (q (q (w 0x364407e8d410de6 0x273c4294d418e02 0x152406888f71146 0x325c2768d131a4e) (w 0x235c3808389071a 0x325c69e8888992f 0x34f60c886170716 0xb541508d811b1d)) (q (w 0xe3464b8d3d1112 0x234c46b87010712 0x364407e8d410a32 0x10144718d9b11b6) (w 0x12f4045841c992f 0x186447988d31112 0x101447186110c2e 0x238a69ecc9711be))) (q (q (w 0x44a6c0c4051b5a 0x36046c94d9b9b52 0x366a6d6cc9711be 0x234c6d7cd6300be) (w 0x238c68f88f31b5a 0x363a68fcd3d080a 0x358c6d48d8f80be 0x146c46b88d30c2e)) (q (w 0x325c46f8389071a 0x36b620288e30e02 0x36b468f85fb1b5d 0x36b46c08d9a9a3f) (w 0x366c68f88d29b37 0x35f61728d7c9a3f 0x347e20288e31a3e 0x366e2af867f0ea1)))) (q (q (q (w 0x13645268d3313a6 0x2c842c383dd0dda 0x3f428b8729167a 0x1c6c38c88db11ce) (w 0x36b664b88df11da 0x274c2418d9b1a65 0x1bcc4768a4d13ea 0x23dc28284d90dda)) (q (w 0x141664b88df1a3e 0x2c8269ec5fb1a79 0x3f464b88df0a0a 0x325c46f80fd167a) (w 0x36041fb88d28a0b 0x34f41c4838b00be 0x238c6be81129b03 0x236c6cf8d81080a))) (q (q (w 0xe2c6d545058a0a 0x23dc6d68701071a 0x185c28b88db1a3e 0x237c282851b11a6) (w 0x141620288e3192e 0x34f268fc1a505a9 0x1014471861718fa 0x2ce263ecc9711be)) (q (w 0x345c4298a571b52 0xb1446b871511ee 0x34fc2e28163057e 0x1c041c7838911da) (w 0xb7c14c840511c6 0x101663e85051146 0x141601880390221 0x2cf263ec0fd021d))))) (q (q (q (q (w 0x1446684c9789b6 0xe2c6a64cd1809e 0x34f62fd8d669a2f 0x162c46d871b09e9) (w 0x15c4243845d1a66 0xe2c52687630ea2 0x34fe3948405071a 0xe241c68d8f1ac5)) (q (w 0x34f669e88d70e06 0x1a4c6c54d4d91a6 0x14f43ac4d6391a6 0x344c27488f71acf) (w 0x1a7c10b8d330e5e 0x1c0c1c4838d1a6e 0xeb42e485cb11ae 0x4422e5c4051ac6))) (q (q (w 0xf5c20088db1ab6 0x235c202838907fe 0x114c36288f287ff 0xffc46983b51a3a) (w 0x172c2f88d370422 0x10142e48a410b66 0x2734068810e8803 0x6b41c38ab511b6)) (q (w 0x234c1ff851b0bea 0xffe46b83891a7a 0x100446f84051482 0x29ac69b44018b66) (w 0x29042d983fe8b93 0x16cc2e443ff880a 0x101452088d71a9e 0xffe1ff88df0802)))) (q (q (q (w 0x10141ff83b11a99 0xffe1c6838b1b4e 0x100614c87170589 0x42c527840b11a5) (w 0x34438c8405021e 0xe241c68d2d09da 0x172638c88d70e06 0x38c16245cb91ce)) (q (w 0x172a520c71702fe 0x22c08943ff87fe 0x3592527c51b0b97 0x34f269bc8d70e06) (w 0x239c31388d31a5a 0x34f26a6c3ff0b92 0x34f638d88db01fa 0x239c31388d31a9a))) (q (q (w 0x237a1ffc3ff0b92 0x14641eb8d411642 0x239c07e8d3d11a6 0x238c38d871911b6) (w 0x14646a045c987fe 0x239e6ce83ff11c6 0x43a696c5c91a59 0x239c46f851b1a6e)) (q (w 0x3bc5df48e79a5a 0xedc01c850518fa 0x141620283ff11ce 0xe341c58a8f0215) (w 0xedc01c80310b92 0x236c20283ff11ce 0x20ca282c5050a2e 0x75424e88f30506))))))))) (q (q (q (q (q (q (q (q (w 0x185c68b8ca31a3a 0x290c693888911a6 0x239c1db803111c6 0x141446f840507fe) (w 0xb1438a8d4e8b93 0x237c2e488a30532 0xedc52180390a0a 0x235c20283ff11ce)) (q (w 0x3122282cd9107ff 0xbe41bb45c98b12 0x34fc1a689d285f3 0x23b447b871312f2) (w 0x36442984e90a7a 0xe2428288e309da 0xb7c451838d0e22 0x34ca282c8d707fe))) (q (q (w 0x2a542d184d908a6 0x145c5908587167a 0x4ec2084405880a 0x13a429e840511b6) (w 0x1c446d4838d0712 0xc7446f837711ae 0x22ec16f88a30a0a 0x97c208c3ff05c6)) (q (w 0xb8c45d82e51112 0x15c42d3450587fe 0x20cc38d84f50986 0x1044202825d11b6) (w 0x14f46d4850511e6 0xe341c588df09d2 0x222417188bb0712 0xb7c451871105ca)))) (q (q (q (w 0x22ec0a788d707fe 0x62a1ffc3ff05c6 0x1fc43d344058432 0xb741614411894a) (w 0xb740bf84008a0b 0x18bc04181da8fe3 0x320c22e83b89067 0x12b464748538826)) (q (w 0x6440e4889885a 0x234e48b80170026 0x238e07180e91039 0x144428683e11915) (w 0x384072881c91cf 0x5fc14d82c091e7 0x269613389a49487 0x282c34b826b0d85))) (q (q (w 0x133c27d4a9589fa 0x120c02883e8977f 0x10aa624c413083a 0x62a63ec44f0a42) (w 0xd2c4284c838076 0x179411581989917 0x16cc4c74c8f8bc2 0x33663038cd89947)) (q (w 0x345e06a80db0ef1 0x14ea68ec54714b9 0x5a29dc55909b2 0x2512693c4a70962) (w 0x29ca696c60b0c3a 0xbfc0ff4d3393a6 0x34de3aa8751043a 0x31ee4a5801318f5))))) (q (q (q (q (w 0x32b247ac8f50565 0x3a45324cad89b2 0x43c043851c9a7b 0x9d40ec4d3f8216) (w 0x14426a0c07b02f2 0x17526a6c0fd0a2e 0x328a6a7c3b30cfa 0x82c3a54ca38c52)) (q (w 0x90c24586a69ab7 0xc946ad82b09ac7 0x359637a8af49ab7 0xda41bf8331163e) (w 0x11ac1e74b1f85c6 0x56c0af8d709afb 0x362e3f088029b03 0x1b126c0c70b1b01))) (q (q (w 0x3143fe4d8f88a6 0x3a45984d918586 0xa6407c80f50ffa 0x367610981d49b37) (w 0x17926cfc3990ba1 0x5840ae871d0786 0x36a607e850e9b4f 0x26ba2f6c5ed15a1)) (q (w 0x1a1c36349af8202 0x21f432a87190bc6 0x18c431584c117c2 0x97c12e88811056) (w 0x5840ae8bbb048a 0x97c5dd4dab8bf6 0x36aa6d7c8811b5b 0x161c6a64dab8dfe)))) (q (q (q (w 0x220432b8be09b63 0x21ac31a863710f6 0x36ae37f85fb1b56 0xb5407481a30ff9) (w 0xa646cd87f11482 0x36d61cf85c49b67 0x5840ad8db310f6 0x21cc16f86ff0bf6)) (q (w 0x36d26dbc8751b56 0x29726dac16102b6 0x212c1f785550642 0x21f452587190bca) (w 0x1c5c6cd8625168a 0x36d412f887b1102 0x36dc4358bbb037a 0x21fc0ae8dab10e6))) (q (q (w 0x1bfc2fd816102b6 0x2faa6d5c2df10ea 0x36e63a58db7861a 0x21bc5a682df1b35) (w 0x2e846c84dbb9b56 0x6ac593863a9743 0xb7c57f887f14aa 0x36ec6d5886f0532)) (q (w 0x27b457581ae9b23 0x36445d086e915fe 0xa6416f8aff00ae 0x2e866d5886f169a) (w 0x6740e48a5506f9 0x21bc1b48aff1742 0xa6443f82df1b56 0x19a4402877e9743)))))) (q (q (q (q (q (w 0x17146da844b00d6 0x2b1a6c8c87b17c2 0x2d3c59b8c4b161a 0x1ca438a829910fe) (w 0x21fc16d85ea958f 0x2e8444187150532 0x240028d908bd7 0x160f1816102b6)) (q (w 0x6c45d08ac71105 0x17ac43785fb1b5e 0x78e3438d328013 0xb02004c2df0011) (w 0xa6443f817f169e 0xb745d088830e2a 0x21fc5a789988bd7 0x19545d088830e2a))) (q (q (w 0x17ac43d87010b86 0xb742fd816102b6 0x2e02004c00910d6 0x1ff22f5c2dd01d2) (w 0x2f82563c0f901ea 0x15c46584b818caa 0x295c4258555162a 0x21f4167819d0bfe)) (q (w 0x368c0ed8883061a 0x1fc2f58875057e 0x2b1c43b80e902fa 0x21fc0ae80ef01fa) (w 0x36cc43d87010012 0x22c43945eb85ba 0x15541098c7703be 0xbfc441884b06aa)))) (q (q (q (w 0x21d438a8a5514ae 0x2443f82c5057e 0x21f42ff85351672 0xa642f582d5034a) (w 0xd5616e8db310f6 0x21fc1aa81771689 0x1ff21aac2dd0bd6 0xd545d0c0e301d2)) (q (w 0xa642f582d50346 0x8cc0eb435585ba 0x21dc58a88748bd7 0x2f8659c80ef01fa) (w 0x2cd45f085710ecd 0x13e25f0c29906de 0x1c6c3b48c778ae2 0x368e25e86c49b23))) (q (q (w 0x21d2567c1ab159d 0x6ac6504dab8e06 0x30c661888729943 0x2f826d7c58710f1) (w 0x30d443b4be185be 0x16cc61a4db38e36 0x21f430c887b1b77 0x220431188730c1a)) (q (w 0x133c43a4dbd8c3e 0x5840af871f0dce 0x187c4408db31b56 0x21cc30c887b0b66) (w 0x21ac306887d0c46 0x15c44b34dab86aa 0x36ac37e84cd09ea 0x36cc34985f10776))))) (q (q (q (q (w 0x21cc306887d0b66 0x21dc30f88810c46 0x186443d87171b7a 0xa64004835510d6) (w 0x36ce26180b29b57 0x20ac6d9815510f1 0x21bc12f825d1102 0x39c029884b169a)) (q (w 0x17c5dd82451742 0x36ac0ad815d037a 0xa6416a835510d6 0x6f402f810b05be) (w 0x21ac6d5815b02ba 0x30c2029c2df06aa 0x5742f18da70d0e 0x2dec43e4ba182c2))) (q (q (w 0x974440882b1742 0x2e8638d824504be 0x2e844378a551375 0x21dc38085c30caa) (w 0x14c6cd80fd10f6 0x5840ad887f05be 0x36ac5dd8be10012 0x1bf2004c35510d6)) (q (w 0x2d2443e4053945e 0xd560ae83bb07ae 0x36b25d0ccd10225 0x6145354be18c3e) (w 0x33463498a729863 0x366e26081571055 0x30ca4b7c70312dd 0x5dc0eb4c338b66)))) (q (q (q (w 0x36b622e83b49b57 0x290a6dfc6670e85 0x290e1738717065e 0x278a6e0c3ed0b31) (w 0x120c1f149e386d2 0x1cc0854dc38be6 0xa843fe4dc581f2 0x371408582d500fe)) (q (w 0x3bc36b47fd834a 0x13c41dd83e70ffa 0x369a1f3cdc507d6 0x370c4c746d78c16) (w 0x246c0886c8ffb 0x369e22b85cc9b03 0x26ea6e3c29f05a1 0xac4437830d05c6))) (q (q (w 0x1c2c0ad815f1b02 0x336a6e4c00910da 0xeec6514cdb81de 0x29c629e8a709b97) (w 0x269a511ca231349 0x185c6da49a78a36 0x3736004886d0e22 0x32f44d3887b10e6)) (q (w 0x13ac06c884a9b9f 0x21b4388853d0ac6 0xc344eb4dd18012 0x56c06c82b49ba7) (w 0x24436871102be 0x155c39387f29bab 0x13ac27685230892 0x57c373859103da))))))) (q (q (q (q (q (q (w 0x24436871102c2 0x7b66ea8dc9099e 0x1a06232821f0d01 0x1d5427e81330e26) (w 0x56c0af82b1061a 0xd42393c00910da 0x34439343518a36 0x373c6ea884b03da)) (q (w 0x1c7c6e488831ba2 0x1c440b0815f0dce 0x7b6267800910da 0xf9c43e8ca310f5) (w 0x42a1f3c6d71b9a 0x21cc04586d799b6 0x22c28e43e787ce 0x21e2393c10f0216))) (q (q (w 0x102c08743e787ce 0x16cc04085cd158e 0x220443e87130cda 0x187c306887b10e6) (w 0x6f42fd86190c46 0x1b5c0ad815d00be 0x372444183e710d6 0x19b43ac43e790f2)) (q (w 0xd422f83b90e26 0xe64274853d0266 0x2eec12e80048773 0x105c2fd86311812) (w 0x15e427a8d9b0776 0x3724278810d0a3a 0x244368711099e 0x165f0888110f2)))) (q (q (q (w 0x97443980871055 0x17c0de81b90c46 0x220466d83b9000a 0x574171886f17c2) (w 0x1b9c38f8dc91106 0x1c44158830d02c2 0x287442583e702b6 0x133c004886d10f2)) (q (w 0xb94435815f03da 0xad2002c1ed07ce 0x24436815b02be 0x1c4400280d10373) (w 0x2d52002c00910da 0x22c08641ed8d36 0x21fc1718af68773 0x11ec2d543e7861a))) (q (q (w 0x1b5e1b48a728817 0x1638d800510e9 0x21f2415c3bb0831 0x185c2ff8873132a) (w 0x36d41aa8872958f 0x21b4382800510ee 0x3f42878ac70012 0x21ec376800510ee)) (q (w 0x43a1aac8750e26 0x2f12563c0fd05c6 0x16cc4c84bbb861a 0x2f1607b8d729323) (w 0x2f8600280fd10ed 0xb944358dbd0379 0x574086810f00be 0x6e4068800510ee))))) (q (q (q (q (w 0x24436870502b6 0x78c3584c0997c2 0x21fc4cc86550cf6 0xec1da41e38e26) (w 0x173c2e685650077 0x21ea66dc71309fa 0x21e424d8dcd03c6 0x1874158830d0a2e)) (q (w 0x57c382851910e6 0x21dc604887502b6 0x78e004886d000a 0x220243cc6f119b5) (w 0x21e458641e383c6 0x36442582b1061a 0x21ec0f1866d0372 0x146443a88731b9a))) (q (q (w 0x21dc0ad815f1812 0x244368705000a 0x19d43498d328373 0x265628c899490f3) (w 0x1bcc5868b810ea5 0xac41aa850d061a 0x21dc0ad815f17c2 0x244368705000a)) (q (w 0xd560f181b90bf6 0x78c38c8bff10f9 0x1bcc57d887c9703 0xc3443d8b0d0c4a) (w 0x57407e82b11b9a 0x1c140b0815b02be 0x6e42fd800910da 0x14644398b8103c6)))) (q (q (q (w 0xd54002887710ea 0x6e626185a882c3 0x78c0a783e710dd 0x1c140ad88830562) (w 0x36bc0af800910da 0x1443b888302c2 0x9ba0f1cd8102c3 0x3f41c182d3053e)) (q (w 0x21bc43f82e306d2 0x16002887703c6 0x2d0c56b83311445 0x9146db435590fe) (w 0x57430f81bb0562 0x21b4382815b02be 0x1600288810012 0x2f84002835510d5))) (q (q (w 0x21b4541884b05c6 0x78c437815f0012 0x17c1fd400582c2 0x1600288748013) (w 0x56e04282e50215 0x1f8a0aec38f0fcd 0xe3c21f415f871e 0x78e1c785b082c3)) (q (w 0x355a1aac38f0fd1 0x1abc610438f88ca 0x10fe28c8bc487cf 0x30fa2d8c5ff1691) (w 0x1c5c52547e38bfe 0x1fa63898c6c8fcf 0x31f2425c51b1379 0xbac520486b8c8a)))))) (q (q (q (q (q (w 0x21be1728dc490db 0x2382439c6291321 0x184c5ba48758e1e 0x21ee3948b6e90ef) (w 0x198243ec5ff1831 0x14644ce46618aa2 0x220621c888890ff 0x2ea2441c2db164d)) (q (w 0x1c2452e48898e22 0x26463228bbc91c3 0x30324cec70d141d 0x1c3462149bd8e12) (w 0x1b463688a5a941f 0x2a6a0c6c7150319 0x18445f24a238e3a 0x292e38d8bbe9483))) (q (q (w 0x294a46ac70f11a9 0x1c1c6084a538e0e 0x2a0e3848c5094bb 0x16e254dc2031871) (w 0x18b454a45b98e7a 0x2a5637f8cb08e7b 0x31aa436c29d10d9 0x15444de4afb8866)) (q (w 0x283e2228a0e937b 0x297235ec36f0d79 0x15445414a5d888a 0x2a6e3838a9a9507) (w 0x2c9e20c80391901 0x2d0e3068619126d 0x2d2629f85450855 0x16bc0b5870f0b89)))) (q (q (q (w 0x2dd600c8c7096df 0x2dba5c0cb0719b9 0x2eec43a4ba98bfe 0x2ef630b88e919e2) (w 0x13f4340c6810265 0x1a7c2c48760977f 0x5bc15a4bc58dd2 0x2f960028ce097c3)) (q (w 0x21425ffcbd90ea1 0x117427e4c098ac6 0xee22d803a981b 0x1782608c0e911b1) (w 0x30862d78c198786 0x1bf261cc93b1879 0xd2427e4c3d8e52 0x145c0dc4c3f8cea))) (q (q (w 0x1b8c15a4c438b0e 0x68c0ed46cf8d9e 0x3c0764c5180e6 0x13642894c6b802a) (w 0x10ac2a084e898db 0x154451f84e898e3 0x32c6115869098fb 0x143b5878701b9)) (q (w 0x3376101817499b7 0x43a667c0e9199d 0x2422670c0f701c6 0x2e165c2893d0c2e) (w 0x2ca26abc6a10bed 0x16bc4964d738cae 0x366e07a88709b03 0x20a2501ca031545))))) (q (q (q (q (w 0x36d60a48daf829a 0x17e4555c64f1555 0x128424e89089b6f 0x102e20585a4893b) (w 0x144a6dec5630eb1 0x15842d34dc58b0e 0x8ac35b4dc9896e 0x69457f4dcd844a)) (q (w 0xa642824dcf85c2 0x13402885108a0b 0x2ace1eb8ab29ba3 0x1c600780711919) (w 0x168a646c7df079d 0x1d425ecc70317b2 0x2d965b28dd58cf6 0x27e247cc00511f1))) (q (q (w 0x143b549f9800a 0x36002800c8ed7 0x27da3b7c0050edd 0x143bc49f7800a) (w 0x1dc600287708ef3 0x1eca3bbc0050eed 0x143da47b3800a 0x1ebe00287ae8f6b)) (q (w 0x1eaa3bac0050ee9 0x140f847ab800a 0x306e0028c1a83e3 0x316a4d5c0051355) (w 0x143db4c5b800a 0x2f460028bd08f6f 0x30aa1d4c0050751 0x1447a4c2b800a)))) (q (q (q (w 0x160028d1691eb 0x7722c7c52d0b1d 0x30ca68bc0730346 0xf1c2f24c338c4e) (w 0x376624d88fc9baf 0x22426edc5d705a9 0x1df26eec91f02d6 0x1ddc3ce477d8ed6)) (q (w 0x2140894ddf82e6 0x1ebc3d181989bc3 0x379624d86b69bc7 0x1b9c60d85231b15) (w 0x362e3ff86e69837 0x64009801710e1 0x12cc3604de79262 0x1de42154de98ce6))) (q (q (w 0xe126f6c46b1bd7 0x3fc2864def8662 0x1b2a6f9c4db1be3 0x116c6064df58cda) (w 0x7b60f68a72981b 0x37de0ee802f03ad 0x4ca4eec6f513b9 0x2ce26fcc21f043a)) (q (w 0x37440864dfb85be 0xb8c1694dd181f6 0x377a6fec6fb01fa 0x377e15882b3004a) (w 0x1e45d780910159 0x38061748cb89bff 0xf0c1e2800502c1 0x381616e8a449c07)))))))) (q (q (q (q (q (q (q (w 0x336a703c51913d1 0x15cc3f24e098172 0x67450c4e0b8aee 0x29e250cc2d716e2) (w 0x2cc2706c55501b2 0x1da2707c0e905be 0x1c4469a4e1193a6 0x384e1cd8dea9a6b)) (q (w 0xed401880390229 0x385e06c84ee9c2b 0x1d4a70cc1a50bf1 0x386e32686530e26) (w 0x253a70ec54709d5 0x193429e854709fa 0x388632b85c69c3f 0x702711c6250be5))) (q (q (w 0x2b242fc4e2582d6 0x389e328864f035a 0x31d2714c50118e9 0x38b64988e2b8b0e) (w 0x38be3f287db079d 0xb52718cb0b10c9 0x1c543a94e3381fa 0x245a71ac64d0ca6)) (q (w 0x38c606880e71c62 0x38de08980c50229 0x38e607a80f90f99 0x38ee32786530ec5) (w 0x197c4d54e3d86d2 0xb4457082d29c7f 0x32363bc8c8c95c3 0x17e416c83bb0ed9)))) (q (q (q (w 0x390652589168edb 0x2e5e3278651172d 0x241c61c80671c49 0x10cc2fd862b0c4a) (w 0x173221ec43d0872 0x245a641c5cf1906 0x3bc7204e43899e 0x3916072810a9c83)) (q (w 0x391e07180e90f99 0xa22569c05715a5 0x7ec0fb862b0c5e 0x3f40894e499c7a) (w 0x193c26186c09c97 0xa1c1448e4d8c9a 0x393e71e81fb03ee 0xa6438a82df0589))) (q (q (w 0x38f40a788cc9ca3 0x395672184f49ca7 0x394c4984e578e36 0xe4a727ce4f1cb3) (w 0x396e08680e501c2 0xa1c62181551261 0x23340fd81f70512 0x389445a4e5d9c7a)) (q (w 0x136c15085ed05be 0x396c02f80790726 0x91407e8e5d10ca 0x24ec2fd82871136) (w 0x7ec0fb82890c4a 0x38a41f08e4f1c7a 0xc3470f8ba68bdb 0xd6c48b8377073e))))) (q (q (q (q (w 0x22d414c82df05a6 0x91407e81bb02d6 0x38b449d8e3d119a 0x193c2f685f90322) (w 0x241c2fd889b0ca2 0xa2472786251c92 0x17b60fd8e3d03ee 0x24ec1fb839f122d)) (q (w 0x14842368dea9c3f 0x13ec1fa80b9088a 0xe7c27684e909ea 0x245c4768643099e) (w 0xf8c01f8e1f00ca 0x241c44d84390776 0x16e2321c9251276 0x15545298cdb017a))) (q (q (w 0xafc38a830d129e 0x13b427480d1058a 0x390c16f8917073e 0x5ac03188b50532) (w 0x6ec0df81630042 0x1c6c32185f90322 0x194432785ed124a 0x17ec44d824511da)) (q (w 0x24ec3808e49120e 0x7dc1448e4f0c4a 0x297a2f6c1fb1c7a 0x266c2e746438776) (w 0x19340fe81fb1276 0x36f443248ed8ca2 0x266e18e831b129e 0x266a286c9d90a19)))) (q (q (q (w 0x145c286499b861a 0x7440d28e5901fa 0xdda6dec5ed172e 0xa641ad88b51336) (w 0x16471382d70dde 0x39240e88dbd07c6 0x39640d28b970bf2 0x193421c864f0ca6)) (q (w 0x38f446682450ca2 0x15c472b499b8bda 0xf84492899b0776 0x74c0e881129b7b) (w 0x36f41f18501172e 0x266c2f68439196a 0x19443278e188a03 0x7f40fb8db69337))) (q (q (w 0x7242f84dbd8ca2 0x17b4328864f1b7a 0x14047248b969b7b 0x13a2280c5ed1b7a) (w 0x29c43ac45ed8a7a 0x245c38984cf0b9a 0x194c186831d129e 0x13ba538c6510c9a)) (q (w 0x158c27e4dbd855a 0x194c2c387689c33 0xd6c3b14e1f8c9e 0x38a632786531c4f) (w 0xc744328e19129d 0x38a41bb830d0636 0x38f446682450c9a 0x1f32721ce591c5b)))))) (q (q (q (q (q (w 0x3c43bc47cd82fa 0x34bc71d4e498856 0x38f446682451a5f 0x393e14c82d09c77) (w 0x23b649d871711d9 0xb7416a89571c71 0x1c544a7832110ca 0x22d471e88cd0dde)) (q (w 0x2a4c16a4e57861a 0x38ec72b82dd0532 0x170a71dce43116a 0x76a72ec209041a) (w 0xb7414c89af0f9a 0xb7414c82d501fe 0x1f3671d8e43116a 0x1f340e782991c65))) (q (q (w 0x73e72188b51c76 0xb423e6c65714a5 0x21c20d49af8dde 0xa4414989f89c77) (w 0x397e3bc87de9c87 0x2dba71dc5191c75 0x5a40e04e61873e 0x2b361e18acc9cc7)) (q (w 0xa1c1448e4d1cb1 0x38f40fd81f7039e 0x1df63be806a839f 0x393639085410e81) (w 0x42a72cc4330769 0x389c1bb4e419c82 0x9143278653063a 0x1752713ce3d119a)))) (q (q (q (w 0x193438b80e91cb2 0x49c3a84e598ca2 0x253c70d8713069e 0x390472c88b51c4e) (w 0x19340fe865303ee 0x14044a183c31c7a 0x18d47158925120e 0x73c0e981cd03a2)) (q (w 0xafa093ce531262 0x22d443280e705be 0x386c4a7831d0642 0x23341228377061a) (w 0x15c472a41d39c7a 0x1c7432786530ec2 0x250c71589250786 0xa2431889070a02))) (q (q (w 0x38f40fd81f7024e 0x49e7298931039e 0x133c58a8d9509d5 0x14f42b889171b2b) (w 0x146c04389a70372 0x18f43808e2b124a 0x7ec0fb82870512 0x386e49d8e3d0a02)) (q (w 0xc7445a8e571489 0x38a41228377061a 0x7440e68e3d119a 0x394c49881cf1c36) (w 0x38b445a4127824e 0x9141bb830d1c6a 0x24c471e88cd1c52 0x49e093894f1ca6))))) (q (q (q (q (w 0x6ea0e6c0fd05ad 0x71c0d741cf93f2 0x70c2e741c7809e 0x49c328864d0392) (w 0xa1c03881ae83a3 0x16d42d883bb16ee 0x250c71e843303ee 0x140409381c70322)) (q (w 0x241a038c4bd03f6 0x145c28d89250786 0x58c71481d2850f 0x644122860d0376) (w 0x74e2808943024e 0x23341228a711a5d 0x72448b87031c7a 0x10ce09381d31136))) (q (q (w 0x24941bb835b1c3d 0x1c4c4a78433063a 0x72447681d1116a 0x233412281d31136) (w 0x74649d81271c7a 0xa2425f81c90835 0x38f40fb8071051a 0x16c41dd81fb038e)) (q (w 0x49c0c885011286 0xf0c6d8892480e3 0xeec1438071120e 0x49c0c881d10b62) (w 0x1c649885011286 0x1c2093c68b1355 0x1c671e88cd029e 0x17f20e3c56310c9)))) (q (q (q (w 0x726385865702d6 0xaba0e8c7770f4d 0x166c3a841d382c6 0x15602a83e48513) (w 0xac2146c54719e9 0x150463444338522 0x1dd44044501873e 0x29c63bb8c5a91db)) (q (w 0x17125fdcbfb0949 0x16c2697c16d074e 0x1ae270dc197079a 0x168a70fc659141e) (w 0x97c1bb4e27897e 0x1c8429087409c5b 0x1c8c18a87429c6b 0x394e16e85349c83))) (q (q (w 0x29062d7839f1481 0x1ac272ac25906ed 0x273272bc6b7040e 0xa4417e4e598732) (w 0x399e4cd89429ccb 0x1ac2734c4450d71 0x1fc449d4e6b8cae 0x6440d185b11c8e)) (q (w 0x1bfc2678c7c9c8f 0xfe41e189429cdb 0x211412e8067087a 0x123425e84c3120e) (w 0x193432786c30d8e 0xa1c733443d80e2 0xa244fa4e678776 0x193432786530e2a))))))) (q (q (q (q (q (q (w 0x21142618ab88513 0x6bc12f825d1296 0x7ec02f804f037e 0x226c0c880710c9a) (w 0x347c723894283f7 0xb5408581fb1cce 0x36da723c29905be 0x36441f18943059e)) (q (w 0x391c07780f91622 0x7dc144894f1c62 0x10e40fe864f0ca6 0x146c48384f10ca2) (w 0x7de4668917099e 0xb7c14c8a93021d 0x133c27580d10e2a 0x1d4429e89170e06))) (q (q (w 0x13c432686530e2a 0x4440fd82d483fb 0x194c5da8b1483f7 0xb7c0fd80ef0c9e) (w 0x23340fe894f1c62 0x241a0fdc9170532 0x22c0c889431696 0xa2608882d51a3e)) (q (w 0xa2471c807f0229 0xa640fd87f11276 0x7f44a78e3105be 0x7de71e893103ee) (w 0x1c4c4a186410be1 0x1d441dd82871cce 0x16742cd84f50d8e 0x193c3298c750ae2)))) (q (q (q (w 0x1c6c03886510c9a 0x7ee48b84cf0a36 0x167412f86c71295 0x193c7148c7506ee) (w 0x292a0fec0710c9a 0x7f444d8e671aa6 0xc7448b84cf0e36 0x22d446681fb129e)) (q (w 0x7ee71e893103ee 0xc3418d81c709f9 0x38b44a541c78c9a 0x172c48341fd887a) (w 0xb944cd89430786 0xeec0e381fd1136 0x2c5426780ef09ea 0x38a463a8571122e))) (q (q (w 0x4ec6c841c78e36 0x193c329837706b6 0x130c36341fd899e 0x97c12e894b108a) (w 0xa1e038864d0c9e 0xc7414381fd122d 0x37840a5884483fb 0xa1e1728d111c72)) (q (w 0x226c143814710c9 0x23340e3894f03fa 0x24c40fb81fb116a 0x38ac49241c79c7a) (w 0x241a0e3c931038e 0x188c0fbc94b1b46 0x1c4326864f0c3e 0x7ee0e385fb1262))))) (q (q (q (q (w 0x193c302860b03ed 0x17ec49880710c9a 0x2e5c44d4071838e 0x17ec038894303f6) (w 0x1b6c2f14071838e 0x7de03383f8838f 0x1c6466814f00e1 0xac40dd828f1899)) (q (w 0x7f60cb8dd683f7 0x2882143c5090bf1 0xa260b5839f0d9e 0x1d5a21cc3a109dd) (w 0xb8c5f5443d8e2e 0x1c671e80708a13 0x26222cec5190b95 0x1b9450e464d873e))) (q (q (w 0x36c3b8464f9a6a 0x194e23986b68ca3 0xf3c022804b037d 0x11d423686b68d9f) (w 0x21160248e088eaf 0x133c38d8b1509ea 0x2e4525486587fe 0x1e3c3ed80dd0d9e)) (q (w 0x226e1ff842b0fca 0x22d600f816d0381 0x194a466c0290381 0x1de43ef86cf1afa) (w 0x1c6c58a84f50092 0x4841bb4653899e 0x2a0c32e86b8920f 0xbdc1798376922f)))) (q (q (q (w 0xbec29542f7852e 0xe9461684e885f7 0x7bc3d686e68a57 0x11cc34747ad8c96) (w 0x21f40d98b3b0b62 0x3054408881917fa 0x1f5c1d58c70924b 0x1ef43fb85569263)) (q (w 0x250e21285569277 0x319a4a5cd7d09e9 0x19243d6494f8ae2 0x1c0c2a08c589313) (w 0x10ac28083ce9337 0xcfc6454a218fbe 0x1b7c17d82969527 0x2e5e5a6885085f7))) (q (q (w 0x6f40e082250335 0x15e02b8afe976b 0x6325f5c04b0379 0x1fcc2ab4c2d867e) (w 0x5d40f2829698b3 0x31d63918dbe98e3 0x15043d889ab1012 0x354e39187429917)) (q (w 0x5d40df81e10335 0x2ed26c8cbb519ba 0x322c62c4da38f52 0x1ac44a44c598f62) (w 0x31d61888c749b7f 0x1b9a179c2f30dcd 0x1e746c848039006 0x37863b787770f42)))))) (q (q (q (q (q (w 0x26ea714c07118cd 0x26ee42f833d05b6 0x38ae0de8cdd037d 0x38c601183ef17c9) (w 0x5ac71cc31b055d 0xcac0f887c49c7b 0x391e00c888a8f8b 0xa5a214c4290aad)) (q (w 0x5c7234e678eee 0x17845da4e6f8026 0x26ac3d584750f42 0x39c60de81c1044a) (w 0x39ce389834512f1 0x207a73ac1e10655 0x4cc03a8b6d192a 0x1c54549802b021a))) (q (q (w 0x2144468899701ce 0x97c492402b917e 0x3043bb877905ee 0xdda17bc5af0dce) (w 0x7a40f08229065a 0x1ac12e81bb0336 0x1ea43c185bb176a 0x1f643ef86e70f82)) (q (w 0xbdc64683cf0182 0x1c6c27a804907fe 0x14f4077802b0892 0x4c723402b8b6a) (w 0x16ac56d8d2705ef 0x28ec45c851b0816 0x150c2a0802b115a 0x1c0c212851f0a46)))) (q (q (q (w 0x16d429e8b15099e 0xae038839f074e 0x234416f897f1689 0xb7c5a2432d80e2) (w 0x12f42094a9380e2 0x349e28d8c958c56 0x155a6bac2df1ae9 0x39de3f98e47828e)) (q (w 0xffc19680f10ed6 0x124224853d01de 0x2c54267871b09ea 0x13ac276802b074e) (w 0x21c273cc4cf0e06 0x34f453281ad01c6 0xb7c14c8a9305aa 0x35bc45b4d3d925a))) (q (q (w 0xf244588c951cf7 0x39241dd846b08e6 0x39f651d88a10a36 0xe641ff8e79115a) (w 0x1c6c27a80490892 0xac1d385b5162a 0x133c38184eb09da 0x1241e48e489cf3)) (q (w 0x265c6ba88509cff 0x3a0e1a387ea9d03 0x215c16f8a9301ce 0x269c6ba88669d0b) (w 0x11cc6b78e850a36 0x39fc7408e2f08d6 0x112429e80ef07fe 0xe7c1d385b50092))))) (q (q (q (q (w 0x2c54267871b09ea 0x11241cc83ff1cfa 0x133c38d84f50092 0xac1d385b5162a) (w 0x17c43758d3c9aeb 0x39ac499862b0d26 0x38bc496846b08e6 0x35d445688ff1cfe)) (q (w 0xffc0158e791616 0xeec275844901de 0x2c5438d84f50092 0x133c276839f074e) (w 0x1d4410402b8e06 0x3804087811301c6 0xba46168b6b0a36 0x34f44be89349a7b))) (q (q (w 0x35d62da8b1501de 0x102c5ad858305ed 0x22e428d85a515b6 0x16d46ba88ad1476) (w 0xcf43f542f780e2 0x2e5c6bac2e901ce 0x2c7c4274e6b86e2 0xac17b8b0b1cd6)) (q (w 0x13ac29e8b1501de 0x1c0c26784ed0b6a 0x343d6402b80e2 0x192c32486e70182) (w 0x13b41ff83a70056 0x1c6c27a80490e06 0x3642015cb15099e 0x1ec43f287950f46)))) (q (q (q (w 0x19b431886ca85ef 0xffc0788be48f5b 0x39f63d48d909cf3 0x273e07382df139d) (w 0x78c0b087951cf9 0x1242248e789cfb 0x1b9c29182f69cf3 0xf0c6f080c11cfa)) (q (w 0xbde73c83bd07de 0x12422483ff099e 0x3bc19688a09cf3 0x39fe16f82d49cfb) (w 0x22e44578d59116d 0x1b9c1478e7e9d03 0x1ec473b4e858a46 0x582743c3ff1cef))) (q (q (w 0x5860de85dd1b46 0x2ed43d087f51c8d 0x5847428e870792 0x64402480ef099e) (w 0x189c62047f5837a 0x24ac47f892d1266 0x97c3fa8e809b47 0x8c01481c11cfa)) (q (w 0x14f458a87031cf2 0x133c38d84f50892 0x39c16f8cd68feb 0x22844638b970e2e) (w 0xc4462c4cd780e2 0x354a62cc5411356 0x31d43d54e478622 0xf245da87a1100a)))))))))) (q (q (q (q (q (w 0x894129825f18b2 0x8c01481c1037a 0x1c0c66b82f70892 0x112407784cf0e36) (w 0xef46f542f78092 0x2c2c17b48058742 0x13ac27683ff0fea 0x133c38d84f50e06)) (q (w 0x128a17bc02b162a 0xb8c6cc44a384c2 0x1e54078876a8feb 0x6fc0de802919ba) (w 0x38c263ac04907fe 0x1fd40c88c7501e2 0x12422480ef07fe 0x39e619f838498eb))) (q (q (w 0x133c38d8c7509e9 0xcf421e4c75962a 0xdc45cb89bb01ce 0x213c1718ab09377) (w 0x2aa24ddc0711376 0x31d417b4ab18c4e 0x133c38184eb09da 0x97c5dc42f78056)) (q (w 0x39f616f82c298eb 0x3a1e0738e85861a 0x253458588630e86 0x14f463a89491ab2) (w 0xa3c38b864509d6 0x1c6c38186490dce 0x2712744c64b099e 0x39e4160837f0e5a)))) (q (q (q (w 0x2a944a6833f136e 0x232c174875b10c6 0x1b9c38b828f1d12 0x192c32488b31272) (w 0x13ac29e802b05ee 0x1c4267871b0e06 0x23444e788508057 0xf240ca89aa85ef)) (q (w 0x39e60a782f6867f 0x39e2744c2f50dcd 0x228273cc5490a8e 0x39e673c8e8b829e) (w 0x2512746c2f71141 0x2ac649e89091562 0x21a2673c2e319cd 0x339a747cd7512fa))) (q (q (w 0x1ca41a287550dde 0x16d474788b9109e 0x151c58a853d01de 0x1d6a748ce790a92) (w 0x1c5c1b88b970532 0x2c5429e80ef1d1e 0x213a749c5490a8e 0x3a4c45c88af1ce6)) (q (w 0x151c29e8e791d22 0x1c0c275802b0a92 0x2f7458a402b899e 0xbde74782f697bb) (w 0x6a73cc1ad0be9 0xd941694e8f81f2 0x154c6f54e9180e2 0x702749c0d70a86))))) (q (w 0x309a74ac01f004a 0x219473f801f004a 0xcb42aa8c278532 0x3a5e58a80ef0a7a) (w 0xfea74cc2991cfd 0x309a5fdc3bd17f6 0x309e0918b1501de 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,617050328923709508),(6,1805979735667294212),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,415979288739577498482359214100),(22,118759605059717),(29,121509458256037),(41,9003029036946714640556),(42,1035941177416278159),(43,869295895098876039),(46,64987179143083960426365063),(56,235),(62,7969916788280344584325),(103,118209647952019),(117,8449437547608159789189),(143,302085782737004513073710735381),(147,18777597050402363529304283675741339692),(173,92918800089233),(174,222108194734179),(175,218259904036963),(176,257521754969624567618824372230),(184,10773132750418941878276),(185,10773348923201055662084),(186,10773348927599370608644),(193,828761848849604741),(198,76472970796818191319736488),(204,1324083581899038726),(205,1324114368627269638),(220,1085491220154351761),(227,4538430527368699109414),(228,4612194981816908029993),(230,118210252177574),(231,144297005627674727207321776929832091926532),(232,1328598175166021636),(233,90713736257556),(241,213861857525859),(246,9335137997463043424445),(248,1806001728584532012),(251,3837283095438648746001),(253,3854029241768288956469143056752676),(254,35667149065323534828773383),(285,13825794191),(311,1085496166010273969),(312,8892267488467496321164),(323,71939609680768615469858967),(324,3726625148993387438100),(326,55617265986633110162939977),(331,1819486138784964626),(343,32988905898004),(348,1139543212245614780),(351,846777897163456660),(356,76473192193778621632389288),(377,36876591452319023630884923),(379,68916889100670195013779484),(380,553978492321488944),(381,1000283964893958988116212998162),(385,9298023808193998979227),(386,9003029036947452944562),(388,14899699867),(406,8117432183076527505472),(408,1053948428361777309),(415,144296839210555928168030771995941166981159),(424,1013420429426368660),(425,1135012671898681500),(426,216060880781411),(428,123709957996637),(434,128655814025388),(444,139103925969080),(451,80273342496835),(455,138554573168781),(456,108311694327940),(457,109411205955716),(458,116008275722372),(459,124804368744580),(462,4612154448320548937801),(468,25390246441303524251942918),(469,11953940561512800755716),(474,112163609419908),(475,125357748953220),(476,972888031773245588),(487,12027736546106405347334),(488,12027736550504854511622),(497,963883583378350214),(498,1035941177416278150),(499,1639378441399312433),(500,1035945575865442438),(511,67),(512,1031425481885646996),(514,810740302977540228),(517,123709823844559),(520,89162411699641512257749008),(532,105181121580940961096761372),(533,15053020595190753755202),(535,112709740839044),(537,522450546083668004),(538,113809252466820),(540,414377899861377029),(541,120406322233476),(542,1031430430157873300),(543,127008023060627),(590,1080973868241920017),(593,6815169430293048153002001983479849),(623,119861130453138),(631,50583239688212),(635,51682885550102),(638,139104060407996),(640,4612208491515607687241),(642,1098981675319500948),(643,8265145763751085457574),(644,12953551024),(646,8191327264456402321558),(659,522469789684899860),(661,35062686146509021792321613),(666,104465954152598),(669,1139534415481462938),(693,138553499295900),(695,1035950524204638342),(711,1008928926910300366),(718,968384433152663702),(728,56631627399206),(732,309520677154868823049275588645),(740,139104395993295),(741,972888032780034198),(744,1062977070777794724),(747,1071984270166614182),(757,70124745022643199228035236),(758,995359295028215876),(766,4280153591239049781284),(801,7342313103625336520777),(806,35062686146501874832449572),(807,436895897461628957),(808,119989023840511190087385094),(809,1260133678131183026085248648736104383881822212),(816,68726255427661),(818,13429788193594314358860),(819,13429734148748914294828),(820,13429788193594314162220),(821,13429788191944442740780),(832,72544293960510362747117716),(833,1135039063399170220),(834,1135037413527748780),(838,1648379043718676558),(839,1648379043718479918),(840,1648378493358686254),(846,8892393620597305114799),(851,1080995317645164718),(862,127006546526383),(871,807168341448865030987638505513),(872,68725651431484),(873,101709120962600),(875,16980492481),(915,8265105216508548792468),(921,9003029041896664555698),(926,626470506366951372618804306077),(939,508963938873499696),(941,1098984424098644125),(949,1751936540138848260),(950,589329282504707858800415850583),(951,1769950938648330244),(952,1787965337157812228),(953,4612100396326377136148),(954,1751958533056086060),(955,1823994134176776196),(956,1842008532686258180),(957,7748447747163028619411),(958,21763099804354644795244548),(960,3252489),(961,3350793),(964,3252501),(966,3318037),(967,3350805),(969,3350817),(971,3219749),(972,3252517),(973,3285285),(975,1643869942170574854),(977,3252519),(978,3285287),(980,3350823),(981,1769972931565568044),(982,9335137994715271078064),(983,1783483730447679532),(984,14352044320389790793794),(985,1819512527466643500),(986,1842030525603495980),(987,277330607695589446404865884176),(989,14499618272979467206722),(990,14794766178158820032578),(992,3219773),(994,307041168638452088749129302044),(995,3350845),(997,3350847),(998,4612194982366663966780),(1000,3252549),(1001,3285317),(1002,3318085),(1005,3252551),(1006,3285319),(1008,14942340130748496445506),(1009,60480052568102),(1010,14610298737421724516418),(1011,1031425481885720733),(1012,1139543212245352635),(1013,564567155771016743521914953876),(1016,125906229469332),(1018,12953370774),(1020,3318109),(1022,574474002033391393987513073798),(1023,1801508028924248122),(1024,1837536825943212090),(1025,8194400524672609390241772781125682),(1026,144294679154210597108698960016868626284550),(1027,80273342496875),(1029,756685010740740136),(1034,1026900988382969956),(1037,900800198816596040),(1038,80273342496852),(1039,864771401797632064),(1040,1134987379439861884),(1041,1080944183911415920),(1042,963850593599782998),(1043,1035908187637710950),(1045,8560262138234817019975),(1049,69822882502617717389164677),(1050,657604719426961424),(1058,21460868502579972841578500),(1061,1085493419378811013),(1065,71637415128356456089854150),(1066,8634116662475946819734),(1074,28412966877247168575610884),(1077,15053034108739421585474),(1078,125906229469331),(1079,11342610567),(1080,1008886589873487968),(1081,1040457422434017449),(1082,3984965149812410720297),(1083,4612194980715517452305),(1084,1139543212782600423),(1085,9261130317297867784340),(1086,59380540940324),(1087,8634107674520226177159),(1088,9298244508218461790415),(1089,132506856202421),(1092,382843355748802580),(1093,810728206269186100),(1101,649855940684398061813355949069501236170217301732237680644),(1106,508946894631018513),(1114,3837377657284981858309),(1118,309519165997544756919897989124),(1126,3837233542096905895941),(1129,119860593524820),(1130,3984965149811403989012),(1132,105563250786368),(1134,4949474988140540958171541778694204),(1136,563000536661000252),(1137,99515802632276),(1138,35062686146492527439945764),(1139,8523395679932774531204),(1140,3837377668281373466665),(1142,1643872141999194156),(1143,1134992872366907445),(1144,125357748199465),(1145,86321663098964),(1146,19275956037725488262696618093675855876),(1148,19275956037725488262696618095085256710),(1155,292768063861006357),(1163,4612194982365590298672),(1170,67793143096009265356912377650185904169),(1176,4549522180959663712017986005454338909389996036),(1181,2515281263158786803703400460992540),(1185,105181121531399714988720156),(1189,6612357715470792687868834457649158),(1191,1139543212580839519),(1193,463922444504809545),(1194,463924093772251215),(1195,6936804533563372576901),(1196,531476438915391510),(1197,779213455781740692),(1198,4612208495363965493316),(1199,69823140833611887920095368),(1200,972895731106570438),(1201,463922444504735766),(1202,9335115479466718240918),(1203,15973728467),(1204,8117549263472565567628),(1205,51682885394454),(1206,139104597410012),(1207,50583374045204),(1208,1013428127551529110),(1209,8744567407048492089396),(1210,101716972797992),(1211,4353927054535982620742),(1212,139104597278908),(1213,13540387581146570522690),(1214,139102986444981),(1215,139102986346669),(1216,119303454752840),(1217,508967237945262128),(1218,119303454769224),(1219,137455128600766),(1220,120896935915540699075215378),(1221,9335137996365948010692),(1222,12415664168),(1223,1044962122311188649),(1224,307042076661112988414421516332),(1225,8560329705974398525606),(1226,1040449725517078678),(1227,977386678698704960),(1228,139104597409980),(1229,68725584339004),(1230,3984965149814021595204),(1231,123709488177287),(1232,1026943867390058592),(1233,828761847775805576),(1234,1053948428160475305),(1235,132506252443849),(1236,977366887489404956),(1237,262470492037476332793191841836),(1238,1085498917540806828),(1239,134702926594214),(1240,6936804533563641110676),(1241,1085497268139065519),(1242,9335137996365947601071),(1243,1139548159443738805),(1244,855785095612776583),(1245,869277198165901340),(1246,563007134804648013),(1247,12415565864),(1248,101715294879772),(1249,8560262140434176327816),(1250,1053947328648847525),(1251,12416016424),(1252,1139543211641512124),(1253,1139543210634739869),(1254,47834460618772),(1255,16980025501),(1256,855785096015585430),(1257,15705039020),(1258,72846340790327503502999688),(1259,139102986403949),(1260,116010826121366),(1261,522464290582978580),(1262,139104060407987),(1263,72846340749789059542712456),(1264,8560158544446727987336),(1265,132504104665257),(1266,9335137996364538290345),(1267,72845197092194933510815880),(1268,972888030498160785),(1269,972888032779878545),(1270,869298094524981415),(1271,972878685118988421),(1272,522463190534496276),(1273,743151116342337574),(1274,16980492510),(1275,262468981064678267941168398340),(1276,2150190453584585897409895756611588),(1277,5111771407403575510474127448834244),(1278,623994324093810174514053849224),(1279,1139539361270243502),(1280,2150183033198643116711202311913476),(1281,309520072839564499570345345060),(1282,76473561146694288360972484),(1283,9335097462319832735908),(1284,9002839869819446263869),(1285,1139539361270186141),(1286,4280131071041755308100),(1287,468429892288651341),(1288,1126034062429536443),(1289,4949492321115697447244426442874962),(1290,3837377660034230853670),(1291,4169419053361002782758),(1292,8633932011591884415126),(1293,4280059003001081602077),(1294,436895898602479645),(1295,743157713747722260),(1296,4549522180959663716974581976554782967875518470),(1297,4058752127208035762198),(1298,8412616123095850721344),(1299,106115624206397),(1300,72846562326915467196104877),(1301,1085498367650955437),(1302,623994626362167588914137268428),(1303,16845750444),(1304,4612235521361185349677),(1305,4280099539246220197961),(1306,4280059002999135305748),(1307,8855464086055177527368),(1308,9003029041897000100018),(1309,8412616116498780954676),(1310,4612100396326712680468),(1311,4612235521359776161861),(1312,4612194981816908292169),(1313,1031430430090764457),(1314,1098981675520925860),(1315,8634116660276118233255),(1316,4169401049959085973512),(1317,47834460635158),(1318,16980361406),(1319,1013420429426368662),(1320,4612208495363965493268),(1321,4612172464368527114300),(1322,1053948428361834670),(1323,1053946228801650845),(1324,7084401004151520624668),(1325,563013731270418492),(1326,563007134804615245),(1327,4169419070955336572998),(1328,4169419059958408093734),(1329,382843355278901268),(1330,9002839869819446468756),(1331,900799097895395409),(1332,8117414155483744444549),(1333,9335097462319832473764),(1334,887272903971323924),(1335,4280081520999218651204),(1336,2150098845719447346883892655210500),(1337,16980492478),(1338,7674638263315883761806),(1339,563013731270230067),(1340,4612208486565724725268),(1341,1040437078246555688),(1342,4868332964281059952613237246247048),(1343,936828446616682629),(1344,436896998315434013),(1345,68725181653069),(1346,671100122327326802),(1347,564561111289186329257218555968),(1348,4612235521361185644636),(1349,4612235521361185251373),(1350,6494042135699504857224),(1351,680108420758126662),(1352,5111771392894879038909064716451988),(1353,12148113558),(1354,549702806031294986360667471910),(1355,4612194980714980483113),(1356,1085498367650930864),(1357,563007134804353069),(1358,8633945525690106814609),(1359,9335106469516872712373),(1360,1053948428294750353),(1361,563017031214735420),(1362,562996688168656916),(1363,70428415521770479946375336),(1364,1044962122512515238),(1365,131407143190700),(1366,72544367589844177684594832),(1367,8302007728900404797638),(1368,72542854835190057105391688),(1369,8523409192380991725769),(1370,118761685827731),(1371,8633945526239862628500),(1372,8892393620047616409767),(1373,137454054727873),(1374,58337460013472183867310204),(1375,1076487316615069748),(1376,6641476447009623318580),(1377,454910297112084500),(1378,68916151280401209981665300),(1379,118761685786772),(1380,109413756452999),(1381,828761847171096613),(1382,35667149065321336745304102),(1383,1071984270167023791),(1384,69521204589670401026965672),(1385,118759605198983),(1386,9002983986656991133829),(1387,1053948428026249373),(1388,1085496166010257565),(1389,1139534415280054473),(1390,564555063856052548669203185684),(1391,1085491219751690447),(1392,8486358059002610696360),(1393,8486358059002610720936),(1394,972888032779935877),(1395,5132046386041928847735396098187420),(1396,1040455769877504071),(1397,9224421502574499659954),(1398,101167015452695),(1399,846777897163456669),(1400,4169432575156343152648),(1401,8892402627798036652237),(1402,106115221569711),(1403,1085496166010290360),(1404,1040435979876712623),(1405,1085494517548261569),(1406,7969930299079226622021),(1407,106115221569702),(1408,1013428677844287686),(1409,9224412490427845296295),(1410,846777897162416149),(1411,126457259827241),(1412,2064501),(1413,562997787881611284),(1414,1139548160853319868),(1415,1013428126007607432),(1416,463918595878494230),(1417,1044962122310688903),(1418,51682885672982),(1419,1071983720276738214),(1420,594283158540450264216363139238),(1421,1022420481855627428),(1422,1022418282630906004),(1423,15705055389),(1424,1013428677844189334),(1425,73752924623199418436657316),(1426,3837283095438514528273),(1427,70126110225834137407889544),(1428,508966136420106257),(1429,131956697014313),(1430,1040432680938946695),(1431,9261364533069014925476),(1432,8449437547608159715461),(1433,16778772591),(1434,131403989008559),(1435,139100570402991),(1436,101167217893526),(1437,4353927054535982620710),(1438,1013428677844287638),(1439,137453853196399),(1440,1080943079768596521),(1441,126459138875433),(1442,1053943480022565014),(1443,8892344050210917417096),(1444,123314344747336099095494722),(1445,463926292795432998),(1446,12953493654),(1447,1139539361270268085),(1448,1085498367785050289),(1449,792725353370058887),(1450,1139539361538744494),(1451,562996688168853533),(1452,1135011022027219100),(1453,1053966022829768839),(1454,307042983687519092713074475045),(1455,1071984270167023814),(1456,8855301925678172479529),(1457,132506050871468),(1458,76473782561672415315329197),(1459,131954817966121),(1460,9335115476717939490980),(1461,9298185943824139460677),(1462,125355601207437),(1463,3837386693623106936873),(1464,1053943479821238422),(1465,104465954128007),(1466,8634058124478226407589),(1467,72846082639502610793832584),(1468,8486403092793753395252),(1469,1085497268139516080),(1470,14942340133497879494722),(1471,8560262138231797121156),(1472,126457260343401),(1473,1080989266974941236),(1474,131956697792617),(1475,1135039062794535017),(1476,131956831232101),(1477,1085491220020134095),(1478,1026930678283706420),(1479,8892384612846750998664),(1480,1085494515803168934),(1481,92369111253032),(1482,98966181019700),(1483,815237304527880220),(1484,132506655146153),(1485,132506655170729),(1486,454896551270432809),(1487,139104396067009),(1488,972895729361272967),(1489,4612172464368527310884),(1490,4169432588350818648072),(1491,465521072037195040879723323460),(1492,463926291520200745),(1493,16980361409),(1494,752191854459879465),(1495,1053948428160475281),(1496,123314603042287727034376258),(1497,125359158239381),(1498,88859885123832280323784710),(1499,16778125407),(1500,62129588469808),(1501,139095536541757),(1502,626428188391663516322424594473),(1503,76473413554722349822222484),(1504,522470889196527684),(1505,727940178934465571109608914950),(1506,134705678393551),(1507,1098984424568430756),(1508,1080994217999442092),(1509,1076422440328495152),(1510,495453140528414790),(1511,1139544860908814523),(1512,307041168527758110209454997532),(1513,9335178535360200810684),(1514,981897982156210240),(1515,7674750854955835465861),(1516,68010268680583492544380948),(1517,106115624247446),(1518,869294240193765461),(1519,62129588469840),(1520,4280099517803394138117),(1521,66498963705999737037668492),(1522,247610980104290664207699984388),(1523,138546250604604),(1524,117268165960611931365933084),(1525,3837242545447534395399),(1526,37783101295547713162223652),(1527,68727262240860),(1528,563013731270230075),(1529,563013731270221853),(1530,63777849122883),(1531,307042983687519092713074475052),(1532,35062833733974056664997893),(1533,10231693542385259751144403881091225305852630138888),(1534,13429788193594314162225),(1535,626473226745202354682075955220),(1536,522476387627212836),(1537,1139542110049312935),(1538,132506050896053),(1539,36876591452321773685194802),(1540,9335065932722111774748),(1541,563013731270139949),(1542,139101979844796),(1543,563013731270271035),(1544,864790644392108096),(1545,4353900032388126400519),(1546,4353900032388327940143),(1547,4280131071041889673252),(1548,35667370430758769427931209),(1549,6227608346210064836291588935745451496490587640208394081583108),(1550,869298644079050780),(1551,139101174407316),(1552,35667370430758769629257801),(1553,1085495069048963248),(1554,4280131071041889673284),(1555,3671373658202311953033027398213653),(1556,4280113054993441464356),(1557,307042983687456031321362907180),(1558,76472970796820940098805928),(1559,132506655113406),(1560,9335097462319832539309),(1561,1071983720276877513),(1562,1085494518957662409),(1563,72846340826363998915141768),(1564,1026940575633997924),(1565,108312969494662),(1566,1139544861311647922),(1567,1139543211641315501),(1568,1085495069048881318),(1569,132506252402833),(1570,8892402629995650195601),(1571,522476387627212868),(1572,591805464962424588981524570308),(1573,139104395632813),(1574,104465551245351),(1575,70730204196258027646017668),(1576,1044936279962452103),(1577,2271899778577775274351287710793772),(1578,75566645376010738036424871),(1579,1085495067505197165),(1580,766334582169882323106033408076405398339142056031988056092),(1581,14905446628855839596585),(1582,1085495069049110703),(1583,139103926206636),(1584,981902380337037398),(1585,8892371097102147199126),(1586,130857119236286),(1587,1139543212581175477),(1588,522468140417458244),(1589,98966516703367),(1590,999919528229519510),(1591,3837138965954975301639),(1592,1000343807017002160010809196548),(1593,1126021966526472382),(1594,508965588744806441),(1595,1004367593928802326),(1596,37783101295547713162223684),(1597,1080983771162443888),(1598,4612235521359306440781),(1599,8523395679932774949014),(1600,70126110225834137407783044),(1601,604186074354943536044875022504),(1602,1126031863674814670),(1603,1139542662556926158),(1604,999917878962102407),(1605,11419275137333308504604321499189398591094802202668),(1606,252563344724350999821138575364),(1607,727944410248868925175312482310),(1608,8117490733720443977873),(1609,137455128264879),(1610,72846304040972138493558980),(1611,1013428677843796115),(1612,277331515718200808123054522372),(1613,157909629654286698483545790378371950616637),(1614,4353900032388126875727),(1615,1765472634030112814),(1616,127005942497455),(1617,127008962560169),(1618,855785096216961193),(1619,85770296369245),(1620,1085495069048881321),(1621,1085494518219350185),(1622,120411020517574),(1623,1085494518957547718),(1624,1648378493358686247),(1625,4612235521360849805365),(1626,122608969900183),(1627,119859250946199),(1628,972888032780132485),(1629,1004367593928802374),(1630,1139548160853319900),(1631,37783101295547711215902773),(1632,1085496168560468145),(1633,3837377677628094857224),(1634,569520428118590078569229238409),(1635,8892375604549595537584),(1636,972878686528372871),(1637,122060287959250),(1638,1080989266169634856),(1639,972878686729674885),(1640,139104396042430),(1641,4169450606599229276177),(1642,950370032092782724),(1643,7084225319228450177052),(1644,4353940564784773193801),(1645,19949194611137382822494212),(1646,10773348927599706152964),(1647,118759605043335),(1648,972895729361526931),(1649,83019436843093),(1650,81919790997589),(1651,12953469078),(1652,53332488675408),(1653,7121298997547969650845),(1654,73753367372096930460377261),(1655,1080956276592681000),(1656,454914145604223049),(1657,9003074085041173471396),(1658,55617265986633109827395657),(1659,685850821877394178768682688578),(1660,828748653166469253),(1661,463922444504834070),(1662,57430765635211376213024841),(1663,1080995317645303982),(1664,1053964370944868524),(1665,1035925232349929606),(1666,8892393620598513279152),(1667,4169459613797343305745),(1668,35062833733974059618172948),(1669,454914145604149268),(1670,1085491220154351817),(1671,1085491220154343625),(1672,972878685924466821),(1673,68725986992195),(1674,436895897662758932),(1675,1044936280432255111),(1676,8302034753247283642569),(1677,8892344075504718635209),(1678,4612208489316181639228),(1679,1040432680939102358),(1680,1085491220154384529),(1681,8781695141208057831625),(1682,1044962122311262409),(1683,8892371098750475092164),(1684,137455128600798),(1685,66498963782544987180384389),(1686,131956831232073),(1687,35062686146509021791985669),(1688,132506252337342),(1689,139104194740396),(1690,382841706011574301),(1691,76473782561669116780339374),(1692,1139540462862344349),(1693,1040455772629680294),(1694,37887561966782878638445658054773612613),(1695,8265105216507273707665),(1696,8560068465856640852101),(1697,139103590424749),(1698,14647165178680061501444),(1699,1139544861244358813),(1700,1013431976446255249),(1701,999917878962176135),(1702,123709958054086),(1703,73752924623204365970473093),(1704,8560329707622726180999),(1705,563013732343971899),(1706,69218973103238798703640712),(1707,1044962120431952038),(1708,139104396026076),(1709,4612208486565254938669),(1710,1013430876934693072),(1711,8892402629995650343087),(1712,9003056070092773687460),(1713,131957436235919),(1714,138001662804143),(1715,9335178535360133562461),(1716,14027448510),(1717,1139544861982818492),(1718,999919528296767623),(1719,4169459613797343305769),(1720,4612208471721847963684),(1721,4612194980715517313041),(1722,8412706195644597207197),(1723,1139543212245295261),(1724,1062977070777794597),(1725,1049465172316979241),(1726,12027736547755672788998),(1727,1085495067505451184),(1728,1035951066376331360),(1729,4612208489316181753924),(1730,120411020517526),(1731,752158315597078536),(1732,999919528296767638),(1733,8113270886258002708545983775981618),(1734,101166211055763),(1735,72846562344937562689806512),(1736,48855051566222284086320996748709904388),(1737,72846340934460285912645768),(1738,65287012296047264428384341),(1739,531478088182808646),(1740,106115221471382),(1741,1008889338652557408),(1742,57128534157826009028919432),(1743,1062977070777532485),(1744,531476988671180870),(1745,554656985552744779010596929608),(1746,972888032779878535),(1747,73753035317191154398240964),(1748,118761685926086),(1749,70124486754715918436475046),(1750,130305551278212),(1751,85771571437596),(1752,15101255878),(1753,8892344050210917433480),(1754,10470162529),(1755,8523413684433733386406),(1756,58337459990927244474024028),(1757,1085494519158989001),(1758,3394583752918373408805),(1759,8854932610720404930640),(1760,3579091739247060246597),(1761,574474002033391393989526339718),(1762,1013428127752831126),(1763,104466155503782),(1764,1085491220154261661),(1765,127008962322503),(1766,508963937866604583),(1767,127006546477225),(1768,999917878961668231),(1769,139102985756733),(1770,9335178535359664062637),(1771,35667149065323534828748807),(1772,7896107245602079424593),(1773,8781695141205238923414),(1774,8412679160296561352741),(1775,19275834343267866352692088810019897350),(1776,17282032998591435869878471911140278276),(1777,32038674249289998237229062),(1778,4169459613798484222000),(1779,1008926177124515936),(1780,9335137999664684048585),(1781,262470492037476332790507159556),(1782,2150158271677700505475193753354244),(1783,8633945522391035003037),(1784,999917878962176147),(1785,122060287959187),(1786,9335137996365947863216),(1787,8560118009301034123397),(1788,1067474069576982676),(1789,12148138134),(1790,118211661537470),(1791,70729281728432906785898629),(1792,972888033384112261),(1793,2028486098790218399601680219283477),(1794,1098981675319500964),(1795,968384430870790289),(1796,19949194611138482535448580),(1797,119687567288493311217205314),(1798,4612208482717434028061),(1799,125906229543045),(1800,1126030764431622316),(1801,17614096571487847391846150224063021060),(1802,972889683121447096),(1803,414377899526103069),(1804,1139540463197847709),(1805,463926292795170823),(1806,4612208489316181753876),(1807,4169432590550647283760),(1808,37783212016546201601605668),(1809,8892402627248280846502),(1810,3837377660034230853640),(1811,8302034753247350694033),(1812,139104395968693),(1813,722988418703555085364703068164),(1814,508942496182009897),(1815,2150187984958800258232302042628102),(1816,247610980067397176060280905734),(1817,118209849475238),(1818,563013732344258651),(1819,118759605035144),(1820,292763115253374996),(1821,8560257638483816398993),(1822,3726535066004918345748),(1823,20771479616327491572077834781940203566),(1824,563013732343963701),(1825,2150190453584401461496005454520324),(1826,828748653166395525),(1827,563013732344012859),(1828,2150158273491163044391430826016772),(1829,118761685713032),(1830,563013732344225877),(1831,104465954152614),(1832,139100368961684),(1833,104465752727702),(1834,508942496182009901),(1835,508967238012370989),(1836,108307734503444),(1837,7969889742490103251078),(1838,4280113054993776877613),(1839,1472713363241877508),(1840,31435871794169839217975337),(1841,3837161484502867968005),(1842,4501284810151336255514),(1843,19949416080169151068422148),(1844,4169450606598961078320),(1845,68916889154720540321300508),(1846,563017029469773901),(1847,8634058124478226268212),(1848,723417223406414272396168302601731627726755276753735843846),(1849,1139536614571647133),(1850,95509714830349899919646748),(1851,2515281263158786803703400460992577),(1852,1044962122311188615),(1853,594265624577617304826616905769),(1854,1098981675319574676),(1855,99517749051542),(1856,8117378108542367334452),(1857,564567155623429275735309918356),(1858,1098977826827305021),(1859,1098977826827378749),(1860,35667591764654508822978610),(1861,105565196656692),(1862,864759302471450652),(1863,702644564796669980),(1864,869295895099048086),(1865,2150165700526935801809428260470790),(1866,468400752277233669),(1867,261366933688288733279390945074641960771605),(1868,12148064406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080943,get4 s2080943 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080943 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a6e32586490dcd 0x3a6274ec62b1881 0x10f46ba4e9f81de 0x1ac221ecc1d10d2) (w 0x365260ec46b08e6 0x13a402f83ef132e 0x133c38d84f50e06 0x3a8612487ae9b2b)) (q (w 0x3a8e0b28319055d 0x3a960b28205055d 0x702753c2070381 0xe7c6f043e787ce) (w 0x18c42094de1804e 0x19a2754c51b097a 0x5ac46a82af041a 0x3ab6171810a9d57))) (q (q (w 0x13a443a8bbb11d1 0x1c45cf893c9777 0xfbc1e18bb4973f 0xcfc3d18bb49d5f) (w 0x2802758c1bd0f5e 0x22e2759c95512a6 0x21e44b2443d887a 0x1c442f8937127a)) (q (w 0x219c505897890f3 0x21e43898b690cda 0x1ad243cc0710732 0x1ad612581bf0456) (w 0x3ad6312869316bd 0x316c75bc35f06ed 0x1b9c14882a70f5e 0xf0c402815d0a46)))) (q (q (q (w 0x5ac3b8877717ca 0x11241ff84cf02d2 0x1df40e04eb98092 0x1e8462d814b1d5e) (w 0x1241ff876f0eee 0x8c1ba81c09d77 0xad415782911d76 0x234275ccea31d72)) (q (w 0x88c35a887919ce 0x19ac14782910f5e 0x148c2a185410dce 0xf0c40283ed02ba) (w 0x1ddc7188be51022 0x5ac0b287790ee2 0xffc267816302d2 0x194a35ac4490a7a))) (q (q (w 0x92c2a181bb067e 0x1cfc33487af0656 0x3abc5f288d51cba 0x1dbc40887c30f42) (w 0x13b422487790ee2 0x1c6c27a804909d6 0x1b8c1578b15099e 0x21e638182b50522)) (q (w 0x1efc2a185410655 0x3a9411287751d62 0x21e401181bd0382 0x1ad415a82af0522) (w 0x112407783ff1d72 0x12438184eb09da 0x2c54267871b09ea 0x1f4c1de83aa8d6b))))) (q (q (q (q (w 0x155c3f987f70f62 0x1f840ae47bf8892 0x78a3e9c3bd0786 0xeac50087cf0792) (w 0x1efc39d86e70fa6 0x1f8440147bf8892 0x1ad23f9c3bd0fa6 0x253235acb1501e2)) (q (w 0x25246ac8be7063a 0x24e467388cb18ea 0x191474d88d5051e 0x3bc275853d0d6a) (w 0x1c6c381802b162a 0x52c3be46b5899e 0x1ddc62d81bf1007 0xd7417e487987fe))) (q (q (w 0x380c0ae85dd10f2 0x133c29185250dce 0x36c1ff80d50eee 0x3ae615682ab02d6) (w 0x21e61ff89f910f1 0x24ac48089a71279 0x200275fcd591d7b 0xac4373830f0a46)) (q (w 0x10a621184289d83 0x274a699c0711a65 0x92c3d749d380e2 0x113c3354ec384ae) (w 0x15442a087e49d8b 0x3b264e982d89d8f 0x232a12ac2551d41 0x3a860388863163e)))) (q (q (q (w 0x3b2e495856310bd 0x3b3647f856310ad 0x3b3e33686310ba1 0x3b46499856310cd) (w 0xaa462d820f10f1 0x3b4e1ff87770522 0x231276acead117d 0x2c7c4634c099812)) (q (w 0x365276bc07110be 0xac414782d906d2 0x70458a80ef0e06 0x6f26cac1bb0322) (w 0x1ebc12a82250efa 0x10ca76cc3ff0ee2 0x301c0cd4433862a 0x2ed2603c1e905ea))) (q (q (w 0xd7c3d74edb8efa 0xb8c16b4edd86ba 0xfbc6f04edf93a6 0x1fd47464de18786) (w 0x3a5e74b88a09dc3 0x1d22771ce991141 0xb0a18bc723062e 0x3b9616f8299169e)) (q (w 0x22fc46489971929 0x22c2773c8c5119e 0x22b445b8a3b1a4e 0xe647738b4d0732) (w 0x11140db83fa9a4f 0x3ae476e855706ee 0x1fec06c8165055a 0x3ba627383ff000a)))))) (q (q (q (q (q (w 0x6ec1bb835f0335 0x3bae14882a918b6 0x142678ee91d82 0x10a470183c307fe) (w 0x3641ff80050ff6 0x1a3c0e382fc9d83 0x316c09a8c8d1dd3 0xddc20f81b3048e)) (q (w 0xab475c8edd0aae 0x1ddc3b881650556 0x10a440c80b901b6 0x1241ff80050ff6) (w 0x107c4a14eb981b2 0xffc40181c09287 0x3b741878e649007 0x1494401825318b6))) (q (q (w 0xffc3bb87710a46 0xc3c62d81ce9ddb 0x113c76982b10632 0x1ddc776855708a2) (w 0xffc4a18c8d0852 0x3ae476e8e2c839f 0x3b040e78165055a 0x36438d87030852)) (q (w 0x143fd87770ee2 0x12406d876f0f42 0x316a214c3ff0172 0x3b7433383771aa6) (w 0xac275cc73517ce 0x35bc75c81651dd6 0x10ac23584730792 0xc744cd855117ce)))) (q (q (q (w 0x1dc438184290e6a 0x1e8400288110eee 0x2e402480db0ede 0x3734530442987fe) (w 0x73c33487af07e2 0x2ed418e8319061e 0x21d45b788e91852 0x139c214816b188e)) (q (w 0x1fec3b880d90e06 0x1dbc3d080051022 0xffc05c804901b6 0x1c9462d8376839f) (w 0x3a6c37388051dba 0x3abc0b282ab055a 0x1dc42678e030736 0x36c3b787a10eee))) (q (q (w 0x97c09a8ee88853 0x21e41bb81e90366 0x59415582ad1dba 0x21e61ff80b90ee2) (w 0xac475cc30f1d75 0x113464688791da6 0x2f9420f84230896 0x206405c80db0852)) (q (w 0x108e02483ff000a 0xac41488c5b1005 0x5ac6788c011d72 0x133c0e784e90846) (w 0x36c3bb871b0e06 0x73e1ff80b90092 0xfec211c06702b1 0x1fec2918557088a))))) (q (q (q (q (w 0x200e2118bb48853 0x3b1c21486e70556 0x13d41de83c31c06 0x1dc43c88005099e) (w 0xffc06d876f0f42 0x10a627380d91d42 0x1df404e813b045d 0x56204ec3ff037e)) (q (w 0x3ae604e887984aa 0xffc3b887910f5e 0x3aec09d82fc9d77 0x149437385dd0bb6) (w 0x250c64685570a46 0x3ae2292c3ff0092 0x27e43d786e70bb6 0x1243b887911002))) (q (q (w 0x4d417e45db87fe 0x56409c80aa826b 0x178c09cc1b50157 0x1dc43c881350db6) (w 0x4ec1ff8049191a 0x3ae60f486b90d1e 0x178c347826102b1 0x4ec09a4ebb83d2)) (q (w 0x3ae40d98ebb0db6 0x113c22281358bb6 0xab4292842108a2 0x1e4440c81650556) (w 0x1fec4a18c8d0ee2 0x149605c83ff0092 0xffc4fc8ed90375 0x1adc332820e8bb7)))) (q (q (q (w 0x1df42ef80a70146 0x21e41ff81c10376 0x1e4414882a90bb6 0xffc6468ea10ee2) (w 0x1df405281ba8147 0x29e37381610bba 0x32342ab85230146 0x83a051c3ff1286)) (q (w 0xa4415485db10f2 0x3a841ff87710f22 0x1b9c2ee81ba841f 0x8161958801040a) (w 0x814053c2f5014d 0x1144227820f0562 0x323429280a30842 0x1f0c40887fb1286))) (q (q (w 0xffc02480b90ee2 0x4e404e40a39d42 0x21e41ff87710f22 0x23437387230f5e) (w 0x1e443c281650556 0x2761ff80b90ee2 0x368c55889a71da9 0x9540dd86530322)) (q (w 0x3bc75087710776 0x1e845da877d00be 0x1c6c27a80490ede 0x10cc1ff8b15099e) (w 0x11cc1e4815d013a 0x28c2a88ec708d6 0x14068853d0852 0x2e406d87770ee2))))))) (q (q (q (q (q (q (w 0x73c750804907fe 0x133c38d870309ea 0x2aa04ec0d9162a 0x234373872510f2) (w 0x3abc40281650556 0xfbc1f68e030736 0x1e443c280d9099e 0x36c3b787a10ee2)) (q (w 0x2361ff80b90092 0xaac156874b0269 0x1dc43c8881902ca 0x2e41ff8049191a) (w 0x176c19282048147 0x29c1ff87710f86 0x3234051820f0562 0x1084221844b089a))) (q (q (w 0x13a40468be5083e 0x12406d8005013a 0x73c75083ff0172 0x133c38d870309ea) (w 0x200a046c0d9162a 0x2760b587910786 0x23a4646873f1285 0x364273887516de)) (q (w 0x28e00287fb01b6 0x6ec6ca8e750335 0x1f0c5da877d04aa 0x3a8404e80a302d6) (w 0x1dc43b787a1039e 0x12404680d901b6 0x1ad458a80b909ea 0x29e267871b07fe)))) (q (q (q (w 0x176c10682071b29 0x274051816b10fa 0x1dbc3d081cf1d42 0x23406c80db0ee2) (w 0x2c5405c84f50092 0x133c38d83ff0d6a 0xaa439c86e68157 0x2e8c12a85b71b2a)) (q (w 0x2ac5da80a70efa 0x27405184e902d6 0x1dbc3d081cf1d42 0x23406c80db0ee2) (w 0x2c5405c84f50092 0x133c38d83ff0d6a 0x2943be40a38e06 0xac46038a15037a))) (q (q (w 0x5ac04e80a30522 0x1dbc3d081cf011a 0xffc06c80db0ee2 0x13d402486b50172) (w 0x2c54267871b0e06 0x97c2228410811b 0x3a541fd8bb504ba 0x3a4c432801f004a)) (q (w 0x37842748c271166 0x133c38183bd0786 0x51c432409d87fe 0x29628d89e88147) (w 0x309c45688a7105e 0x9c74a84e904ba 0x3bc068809d0146 0x13d402486b50172))))) (q (q (q (q (w 0x2c54267871b0e06 0x3a4c274409d811a 0x28e26783bd1bc2 0x2192053c6b104c9) (w 0x5143be40ab8246 0x1b9c2ee8135837e 0xa5c3a58c8d1002 0x824105841f0842)) (q (w 0x1de40ba8be503ca 0x1241ff87770f3a 0x32344fc81348273 0x349a09ac3ff084a) (w 0xeec23583c90d72 0x81639286e6839f 0x73c21582fb026a 0x59c2dd83a50b7e))) (q (q (w 0x1de407781390b6a 0x12400689890eee 0x3b8a09ac4cf07fe 0x6ec02f81911d5a) (w 0x4d607781350382 0x305417d82050f5d 0x1dc43bc8c8d0856 0x4e600689890eee)) (q (w 0x11cc1e486b11a4d 0xe942df813908d6 0x80c66e85b50b76 0x1ddc3ce83bb099e) (w 0x58437341cf87fe 0x954605877d1002 0x1dc43bc82971db2 0xffc00689890eee)))) (q (q (q (w 0x38ac2ef86b082c3 0x1dc43dc877d04ca 0x5141ff87770f3a 0x32340b081e503d2) (w 0x107c21084430896 0x349a0b0c3ff17ca 0x3b647618a9b124a 0x16d41ff87710ef2)) (q (w 0x9843be4203874a 0x1e846938205976a 0x4e2107c3ff0ede 0x79410783c90b5e) (w 0x5842da83a50406 0x2ac2748135039e 0x219400689890146 0x2e407780d107fe))) (q (q (w 0x1c0c27a80490776 0x28e58a84cf0e36 0xf0c21587a90335 0x269c45b40ab877a) (w 0x39ac32b88ad114e 0x2ac4dd85b517f2 0x3a5c77085510a82 0x13a40c882250a7a)) (q (w 0x9474a8ea1037a 0x28c06b801f004e 0x12407786b507fe 0x133c38d870309ea) (w 0x23604e808d162a 0x13ac276844917c9 0x148c17a8800813b 0x4d6225874a8147)))))) (q (q (q (q (q (w 0x133c4cd8721023d 0xa3c673411f8aaa 0x233a09cce9b1196 0x58646888c71ab2) (w 0x232c49c8e731299 0x370427441cf90c6 0x1fcc74482b28407 0x133c3e988050526)) (q (w 0x2d2400284ed041f 0xef4267853f0a8a 0x1c0c0a781390406 0x13d402480ef07fe) (w 0x4e62678b150e36 0x1c0c09c85470405 0x4e6267871b09ea 0x80e5f28e311cc5))) (q (q (w 0x3a6c3738eb302b9 0x5943e3832b05ea 0xacc15a87d70faa 0x99600182930756) (w 0x3ac4465836905b1 0xa3c1488191044a 0x5a475282b5037a 0x9945f28e310406)) (q (w 0xffc38184e7029e 0x13d40248a1d01de 0x4e458a84cf0e36 0x362a101c5450a7e) (w 0x7040cd82ab03d2 0x340a6877d037e 0xffc05c876f0f42 0x2e43bb895502ba)))) (q (q (q (w 0xffc38d84f50092 0xaac12a8eda801b 0x1dbc3d087710522 0x534053425587fe) (w 0x20040f281e91d8a 0x1ee440882550dce 0x2e43bb815d0ee2 0x11ac239800d07fe)) (q (w 0x53c0e78b4912aa 0x80c27680db000a 0xffc381853d0a7e 0x1c6c27a8049143a) (w 0x3609c8b15099e 0xde2053cb9f118d 0x110c2cc41cf85c6 0x13a405c80db17ca))) (q (q (w 0xffc381800d09d6 0x133c38d84f50092 0x360468139162a 0x1423584431261) (w 0x13a45f7859901b6 0x4e4006854709d6 0x1c0c58a84f50092 0x2341ff84cf0e36)) (q (w 0x64474f8e80801b 0x940e081bd04be 0x14f458a8865003e 0xac04685490a8e) (w 0x350c76f4139801a 0x3a3421e897d115e 0x7c01281bd0322 0x34458a886501de))))) (q (q (q (q (w 0x14f409c800d0056 0x4e604685490a8e 0x9c101c14910c9 0x234267870309d2) (w 0x3609c800d0056 0x211209ccb97109d 0x2c5427484f5004e 0xffc267871b0e06)) (q (w 0x35f46e68eaa84ab 0x3b643ef8811142a 0x1de43bb85db0f66 0xe7c10682930522) (w 0xabc2a28547074e 0x13ac27688d5056a 0x1c0c0b58c0107fe 0x19a410286b684cb))) (q (q (w 0x11ac23983bd041a 0x2d2443a8b6f11d2 0x14408854509ce 0x3541ff876f0f42) (w 0x2c54024826501b6 0x3004267871b09ea 0x2ed2102c16b0e06 0x1df214bc1c1124a)) (q (w 0x1e840b58297029a 0x141ff80490ede 0x99406d80d507fe 0x1c6c27a8b150092) (w 0x81427483a519e2 0x3438184cf011a 0x1df41f3887c852f 0xa5c2cc84a11afa)))) (q (q (q (w 0x36c0b5820519e2 0x1440887df01aa 0xffc046800d04ca 0x133c38d84f50092) (w 0xc544cd4205962a 0x11ac6be85db0856 0x2e8c67885990cc6 0x1f7c10285470cc2)) (q (w 0x99406d800501aa 0x2c5460084f50092 0x133c38d870302d6 0x816006808d07fe) (w 0x894024879f17f9 0x3a3469c843c84cb 0x1954132825f0272 0x34bc5fc81bd0b5e))) (q (q (w 0x219400f8025116a 0x1c0c29e85450a92 0xac068800d011a 0x13d458a80ef040a) (w 0x2af209cc4cf0e36 0xe9c101426585d2 0x234381813909d2 0x133c102802b001a)) (q (w 0xe9c08f8dec8273 0x2fbc27482550b32 0x12409c85470cc2 0x1c0c58a80b909ea) (w 0x2341ff84cf0e36 0x36102802b001a 0x1fdc0b48e390aad 0x3cc21587bd0ef2)))))))) (q (q (q (q (q (q (q (w 0xae49c857f01e2 0x1ca43a8867b18bd 0xac046c0710e26 0x7da015c53d0ae2) (w 0x169c424890b091a 0x254408fcd21134e 0xffc279802b126a 0x39da015c53d0ae2)) (q (w 0x4e629e808d1272 0x242c0fbc3c5041d 0x24fc4a88ea90407 0x11c409c894d126a) (w 0x1c6c01584fb0776 0x1124293857107fe 0x133c276839909d6 0x2da2015c5790e06))) (q (q (w 0x19b415c830d03a6 0x8161fc83aa83a7 0xfec0338d21107d 0x234495893d1d7a) (w 0x15e42bf8139088a 0xffc29e84e70a42 0x282c27e41398ae2 0x27d42d3869b0d76)) (q (w 0x24ac49e885f1d96 0x158c431420f80e2 0xf144024297925e 0xbfc4d642fb8736) (w 0x3b3c10b8b6313ea 0xcae0388729161a 0x15f409e82fb09f5 0xa5c1f3c0d5099e)))) (q (q (q (w 0xffc1958ecd01b2 0x3b4406c83990ae2 0x3642b8820f011a 0x133c09c84e90af2) (w 0x13ec07980048273 0x133c1cd82fb0856 0x146c686441181aa 0x21242468b24884b)) (q (w 0x13a429e8d210b4e 0x133c212890b07ce 0x24d2214c94d0ae2 0x10f64a884290af2) (w 0xffc38d87030272 0x250a015c00d0056 0xc6c40785770ff2 0xabc614866917ee))) (q (q (w 0x13ac46a85271d46 0x2faa09cc16b099e 0x113607984fb008a 0x15fc2be842b000a) (w 0x14961d28451899e 0x30041ff84cf1776 0x10f438d870302d6 0x3409c871b087b)) (q (w 0xae015870307fe 0x47a053c1d3014d 0x253449a84250406 0x29e1cc83ff014e) (w 0x47e4a8808d1279 0x112408f8579014d 0x13ac27685270a7a 0x3b32053c571099e))))) (q (q (q (q (w 0xf9c75f8ecb0656 0x364750857107fe 0x10a449a411f8732 0x47e1ff811f0273) (w 0x1c44678b1f10cd 0x80e046820e83a7 0x47c274853d0272 0x15c41ff84cf03a6)) (q (w 0x29e053857901b2 0xa4c75587711019 0x13b415a8c29074e 0x113421e816b09d6) (w 0x3401580a702d6 0x1c0c26783ff0e36 0x29e0a183768057 0x1ae42c9893b0636))) (q (q (w 0x149c75184491322 0x31d438184eb09da 0x1ae208fc25f0eae 0x280422181398896) (w 0x15f406d875707ce 0x24ec2278e68841f 0x15f410784e90853 0x10f606c8757099e)) (q (w 0x10a2202c0330809 0x10f2214c7570a42 0x10aa2a2c25f07fe 0x264209ccbb10272) (w 0x5942cb86b90896 0x31d409c8005089a 0x133c08f825f0eae 0x13a209cc5730e36)))) (q (q (q (w 0x133c38181390b2a 0x1c0c63a811f0a8a 0x341ff84cf0e36 0x2eac463411f8056) (w 0x151607984fa8273 0xa4c500877903ee 0x133c15782b302d2 0x27e42f141f78856)) (q (w 0x232c0e7894c8b27 0xa9c37341cf80e2 0x1a2c115815d0376 0x1ffc4c8824b0d66) (w 0x1ef418983230f6a 0x2df40fb842b1276 0x149c22484cf0afe 0xffc26784eb09da))) (q (q (w 0x30245b241f7839e 0x1ca4526836913a6 0x16562b185a4854f 0x2804153c441054d) (w 0x1c4c2bf857d07ce 0x36c06c857107fe 0x234458f88688b2f 0xa9c49d45df80e2)) (q (w 0x165c2bf857d09d2 0x3642ef8ed70e26 0xffc26781cf03ee 0x6fa0fbc6a90ae2) (w 0x15e40fb42a780be 0xac006871b0e06 0x18c1fc402b823e 0x59419182ae823f)))))) (q (q (q (q (q (w 0xc8e149877883ef 0x235415a83a710d6 0x15fc0b584eb09da 0x14922cbc3ff099e) (w 0xffc38185971802 0x1c6c267816b089a 0x148470585568a4b 0x1fec29284e91852)) (q (w 0x36c06a80050ee2 0x3004226859701b2 0x1c6c381802b02d6 0xae00683ff099e) (w 0x202421587570ccd 0x23e43b58779048e 0xa4c15781691d46 0x316c63745258566))) (q (q (w 0x28043f089ab00c6 0x202412387748ca7 0x1040238667037e 0x11b423a84fb1ade) (w 0x1d0c292865308e2 0x2f9c0b486df0522 0xc7475182af0566 0x10aa292c7350e36)) (q (w 0x1de475086538afe 0x8ba332c3ff0526 0x3922117c1b7036a 0xacc3df84fb0afe) (w 0x2d5c38d86651d36 0x13ac2a885250a8e 0x133c1ff84ed0a4e 0x92425246658e06)))) (q (q (q (w 0x64c1fc81bf0496 0x26ac1e280630fde 0x15fc252ca010f76 0x5941ff82911d42) (w 0x572334c71b089a 0xfe42f383ab0faa 0x11b423a8041008e 0x1efc25286e709f6)) (q (w 0x3a6c15983150e76 0x199422681650cd2 0x14942a38b570e36 0x13b429384eb0aa2) (w 0x129638184cf07fe 0x8947508eb11ce1 0x7043718291064a 0x8c15a82af037a))) (q (q (w 0x1494252800102d2 0x13ac27685270aa2 0x2d5c1ff871b0e06 0x112c22844a5899e) (w 0x1b7c27387490c8a 0x14961ff82ab0552 0x19962a883ff08a1 0xaa429284e917ce)) (q (w 0x1cd438d87030556 0xf9a292c4a5099e 0x19a62678e9b07fe 0x1ad62d986931c45) (w 0x1d2a392c3690ec9 0xf3c6d04757855a 0xac418a83250bb6 0x107c225871b0eae))))) (q (q (q (q (w 0x1f5c3ef86690756 0x35406d83ff000a 0x1c6c26785251d36 0x107e25284e70e06) (w 0x176e06d83e71401 0x1c8c76186670e95 0x1f440f1880f0dce 0x179c1d587cf0faa)) (q (w 0x10402383f9037e 0x11c4236847509f6 0x3a6c06d83ff0bb6 0x1134156816509ce) (w 0xab44cd8135099e 0x1494273841f089a 0x1294381871b099e 0x194a0f1c00d0056))) (q (q (w 0xfda20fc3ff000a 0x322a329c3c500c6 0x29c2a8824704be 0x57c40646698e06) (w 0x19a23c2c6e70cce 0x133c74d83ff0afe 0x5623c8c7030e36 0x1b9c39189ab0492)) (q (w 0x12c1e681bf02be 0x1e4c07984fb008a 0x3b1c74d83ff0856 0x1c6c2678e9b07fe) (w 0x154429085470e06 0xab420f87910afe 0x14842a8866502ca 0x149474d81e309d2)))) (q (q (q (w 0x3438d8703094a 0x78e267802b16ae 0x300422684510b2d 0x1c0c0f1816b137a) (w 0x341ff84cf0e36 0x15fc763402b8056 0x2c441f78d9083c7 0x1de4060824989f6)) (q (w 0x236416a40c18756 0x2bfa1f7c8a105be 0x22da1f7c3ef05c6 0x51c1f744519d52) (w 0xffc3de87f70aae 0x8c2bc81bd0322 0x1f3c060801d0052 0x1ec4215879d0f4e))) (q (q (w 0xa3c1ff871b0fc2 0x13ac27684490a4e 0x12962bf84cf0e06 0x47a292c79d18e1) (w 0x1f841d5847108da 0x422685250faa 0x149c22484a5000e 0x1c6c38184eb09da)) (q (w 0x21c208fc3ff099e 0x25f445644a581f2 0x32292c935118a 0x253a08fc02b023e) (w 0x31d40e7455780e2 0x73e4a685571292 0x22ca2cbcc671291 0x47c015800d039e))))))) (q (q (q (q (q (q (w 0x45c07880c2823f 0x15fc2248e76822f 0x1c6c08f8e9b07fe 0x13ac276800d0a4e) (w 0x15120e7c4cf0e06 0x45008545878a 0xeac3ea879c8ccb 0x10402383f91c56)) (q (w 0x4238846d09f6 0x38ac02384fa8757 0x28043ce83c500c6 0xeae00083ab0fc2) (w 0xa643c8cbab1141 0x1e7c14c88b88f3f 0x8c0de819107de 0x45c3bc801d0052))) (q (q (w 0x10ac49d857107fe 0x13ac22483ab039e 0x47c74d84ed0a4e 0xffc006802b0e06) (w 0x342bf871b099e 0x241a08bc00d0af2 0x97c526842906b6 0x14f42b888b31d02)) (q (w 0x13ec1e686ce823f 0x113432980f319ba 0x1f6406980d71d26 0x1f843dd893b0f3a) (w 0x25220e7c4e7099e 0x80c2a981cf0aae 0x148429e857107fe 0x154c21443ef8afe)))) (q (q (q (w 0xfbc63a825f039e 0xffc08f85210afe 0x3e4410411f8e36 0x29945a280f5039f) (w 0xb7c38b82991662 0xfbe03888b9127e 0x15642af85c91cdd 0x1c44568e81116e)) (q (w 0x110c10689908aaf 0x97c6b783770d66 0x1d841ad86870aae 0x37aa106c7290eca) (w 0x1e7e2be857f0756 0x9222cbc0710b2d 0x280405c879d0f4e 0x9c3cf8b7d0756))) (q (q (w 0x3b92124c57d0afe 0xfbc03887a18e2a 0x15fc2be820d01a2 0x47c274857107fe) (w 0x1c0c26780d107de 0x47c3d08790823f 0x1c4068857107de 0x10040b1844c823f)) (q (w 0x24e416f80bd1cce 0x3441ff81ef1d36 0x1e8637885cc841b 0x323dcc0d31d25) (w 0x15e408b802b023e 0x1ad44a44117801a 0x1ef631285cc823f 0x47e49c811f1281))))) (q (q (q (q (w 0x1f0e01382fb1919 0x1c41748ab706fd 0x1f4e33d818a8f9f 0x17523ebc25f0d71) (w 0x16cc3de47ef93e6 0xd9603883648f7b 0x25920ffc07103fd 0x1c442a47f380e2)) (q (w 0x1fe60388a0a8fef 0x27ea3fdc07114ad 0x1c452a47ff80e2 0xcc603883309003) (w 0x28b2401c071153d 0x1c456b480580e2 0x203e0388882901b 0x2bda41fc0711389))) (q (q (w 0x1c45aa484580e2 0x219603889fe90ab 0x2d12435c071169d 0x1c454e487580e2) (w 0x220e0388b7090f3 0x4a45ac071171d 0x1c4164401380e2 0x24960388aa08593)) (q (w 0x5a498c071175d 0x1c400c401780e2 0x250e0388b5a8033 0x2ada4a7c07116a1) (w 0x1c4137496580e2 0x25f60388cc084df 0x2b621bcc07106f1 0x1c462749ad80e2)))) (q (q (q (w 0x27a60388d00938b 0x2c7a43fc07110fd 0x1c469b49f380e2 0x269603889a493f7) (w 0x2dd239ec0710e79 0x1c46f749ff80e2 0x28b60388e109417 0x291a52ac0711bfd)) (q (w 0x1c40f64a4780e2 0x1c60388a1883db 0x28660d88735022d 0x1a4252bc425116d) (w 0x2fbc4a64a9b844e 0x302c1048bc2953b 0x1f043d4832903c2 0x13ec1e787d90fbe))) (q (q (w 0x5d2104c3ff1c12 0x360a3e0c78b0f36 0x15e40064a9f8e06 0x3d42524aa18362) (w 0x83610688b2894b 0x13ec02380411c55 0x2ac6090874a808f 0x38ac3ce878d01ba)) (q (w 0x3cc27d80450096 0x8243a54ab7800e 0x1f641aa86e70e46 0x1f0c1e780d3017a) (w 0x112c55b813d09f6 0x15fc2be82490736 0x133c2738027041a 0x341ff871b0e06)))))) (q (q (q (q (q (w 0x8260d8802b022e 0x1ec43cd8471008d 0x37410687870f16 0x11e1ff80070002) (w 0xb7c66b80eb11b1 0x74a075c8510532 0x92c35c4355980a 0x3aa3c5c6b10d22)) (q (w 0x20ba1aaced706aa 0x74c1aa88ad1a42 0x1cdc03383f10f16 0x2f427d86e71c5e) (w 0x14f466d8e091b22 0xffc75087e1102e 0x7c0128bb486ab 0x1e643d1815f06aa))) (q (q (w 0x11c2bf8ea11d8e 0x13a42aa85210aa2 0x1c0c26781170412 0x15c41ff802b0e36) (w 0x57e55081b1001a 0x1f3c1c182371001 0x1c5c504420985d2 0x232c3a482e9051e)) (q (w 0x192c4598e9b1272 0x1d6c43143558c8a 0x1d2614787170aaa 0x1e3c58880b901b9) (w 0x9c1ff842b1402 0x3ae07588c68eb7 0xb4a3e1c2450375 0x1c5c7078a9111b2)))) (q (q (q (w 0x2826463829905be 0xa641b48af515c1 0x1dc40ba844c956f 0x245c6058ec30f32) (w 0xac38d8703099e 0x2ada48bc1b107fe 0x28265048ab785b6 0x22dc4568425114d)) (q (w 0x112c18b89171412 0xac38d82490736 0x6c4006857107fe 0x57c2ec80d11432) (w 0x35c069811d1542 0x1c0c267855509d2 0x25941048766862f 0x245e07582db0413))) (q (q (w 0x1c941c186f515c5 0x245c45082e306d2 0x342b8802b062e 0x57c2ec80d10362) (w 0x265c0778b1082bf 0xd5218bc1150216 0x3a6c49c88cb0e92 0x1c0c267815f1166)) (q (w 0x3440d8802b0e36 0x3aa0afc1b1022e 0x22840af84cf154a 0x286446881b10056) (w 0xd562a3896e81d7 0x39c07480e31d1d 0x213a3a4c9171376 0xac585874913e6))))) (q (q (q (q (w 0x3ac0d8800d0ae2 0x4c44540eb82be 0x6c4075811682bf 0x1d2c225824881d7) (w 0x1554190820d09d2 0x1c6c38184cf01ae 0x6c41ff802b001a 0xc3409a420d81d6)) (q (w 0x1c5c16f82c30492 0x3441ff885f0532 0xffc0798e08826b 0x1c5c14c8e7c8e93) (w 0x52c03549179256 0x1e5c3d487831b22 0x1e0e1e787d90fbe 0x1c22687c101b9))) (q (q (w 0x1c5c14c82c28f2f 0x2b9466f88148f83 0xb7c3e089010a36 0x4d60688135122e) (w 0x2de44568451115d 0x2dc2ec87d7026a 0xeec3cb8cdb0f06 0xc3418f874909f6)) (q (w 0x110c1cd844b0e96 0xac006871b0492 0xe641068aa107fe 0x6c407584e9004e) (w 0x342bf8703099e 0x2dcc00d41358362 0xb7c38b8e0f1522 0x29a124c85f0532)))) (q (q (q (w 0x572053c66904a6 0x5d437381bb0bba 0xc4418f873b18b6 0x3b1c3f08799014e) (w 0x382405e84fb08e2 0x1c6c38184cf19b6 0x148407583ff0056 0x5d62a881b1001a)) (q (w 0x94c12f857f18b1 0x5d474a8451848e 0x4d42908551008e 0x3438d8703099e) (w 0x3ac0d883ff0056 0x3a12023c20d1542 0x24e45f38717051e 0x133c02388b31d36))) (q (q (w 0x2864015871b0e06 0x13ea023c0d10362 0x3c43e880c10f7e 0x1f94215879d0f4e) (w 0xeac2bf8b7d0f3e 0x29a060c71b07fe 0xffc01580c10afe 0xd54006852709da)) (q (w 0x11c27585511616 0x6c407584cf0e06 0x8c22881c0814f 0x13b458583550052) (w 0x1c0c02384eb0aa2 0x6c41ff800d01d6 0x3a1a053c0a7099e 0x2f9c431828f0e2e))))))))) (q (q (q (q (q (q (q (q (w 0x29c4598e9b1272 0xac38d8703099e 0x6c40238b0b1432 0x13ea023c1b1022e) (w 0x1d2a053c1bf0082 0x30632b8ba31596 0x16dc2268e670dcd 0x3ae2948e350b7e)) (q (w 0x1dc422685bf1561 0x3ac2bf871b0fca 0x6c400683ff0056 0x11c4de80d701a6) (w 0x1c6c5f984cf09d2 0x295c51d40eb8e06 0x4d672e8328822f 0x26ac0bacc150375))) (q (q (w 0xcfc0ba420d867e 0x11c41068e2e82eb 0x198c2268e0909f6 0x1d143a587230b7e) (w 0xffc015800d1336 0xe9c67889bd0362 0x1c0c267871b09d2 0x1c8c09a420d808e)) (q (w 0x2f471785af0dce 0x1f1c27d80dd000e 0x1f9421587490f12 0x2f466d43ab87fe) (w 0x16fc2db844d0dce 0x11461ff85291c6a 0x834228857f0755 0x3ac0d8800d0056)))) (q (q (q (w 0x13a41d38cf1137a 0x11c38184cf0e36 0x3ae38184cf09d6 0x22b44628d7510b9) (w 0x2ed42118e2e8757 0x2f437385b90b5e 0x1e4c27d80dd000e 0x10ac3a487890f46)) (q (w 0x1cdc29083ff0fca 0x2df43d344238afe 0x9469785af176a 0x294c2118001003e) (w 0xffc38d8703099e 0x151c2aa8551001a 0x139c0d8802b008e 0x2a40df442381d6))) (q (q (w 0x301c0ac8b2500ce 0x1ea43e387930652 0x13ec2388a211c5e 0x1c6c26780070172) (w 0x1544006852107fe 0x59c2e085af0dc6 0x1554273873f0b8e 0x6c401580eb0a8e)) (q (w 0x1ec2054c0470e06 0x2a406e87870afe 0x1c0c211873f17f2 0x1544006852107fe) (w 0x6c401580470aaa 0xfc435c40a981d6 0x16bc5da4159837e 0x400f80251a5e))))) (q (q (q (q (w 0x5d43d9432981ba 0x1cdc33186e7052a 0x30a0bac5af0b86 0x1d0c36f80c3826e) (w 0x4d62d781e9026a 0x26ac39182f31aa5 0x5d40b385bf026a 0x1f1c27d8e2f0b5e)) (q (w 0xffc21587e101e2 0x2fa209ac0070a42 0x15fc09a41e98eea 0xe7c2a8800d0e36) (w 0x155426780a909da 0x1c0c0d8802b01d6 0x301408b4135808e 0x16d41d581d31dce))) (q (q (w 0x1e2a0e9c39f0732 0xeec36781d30946 0x113407985bf09f6 0x1dc440b87ed1c36) (w 0x1f943f087b10fb6 0x15c41ff871b099e 0xe9c0d8802b001a 0x4d42bf8047073e)) (q (w 0x13b42a8800d0a42 0x151c2aa84cf0152 0x1c0c0d880eb0a7a 0xafc0b18c008153) (w 0x2fba075c0e7067a 0xb8c07588630aaa 0x1c0c05488b31196 0x2a602381b10056)))) (q (q (q (w 0x6540df815700d5 0x37444d87b5000e 0x1e043c48c5b063e 0x33c460783a7041a) (w 0xd54705842b0fc2 0x15dc2b98547153e 0xac0068703099e 0x6c402389bd07fe)) (q (w 0x52c03581be81d7 0x1f943f0878118b6 0x11c4035ce2f067e 0xffc00380b909f6) (w 0x11c40c980a6826b 0x1e343d8877518b6 0xffc06e8cdb0f0e 0xe9c18f8451026a))) (q (q (w 0x33c42748c0f041a 0x1c6c38184cf12de 0x11c4de802b001a 0x2cd451640a78362) (w 0x1ba41a387fb026b 0xb7c07382c5057e 0x55e456885d0532 0x16fc72383ff00d5)) (q (w 0x13ec717817502ce 0x14841ff87e101e2 0x1c0c267857f000e 0x6c44de800d0e36) (w 0xe7c1d380a9014e 0x391c62d406b808e 0x113427d85bf0d9e 0x1f6c3b880f31c36)))))) (q (q (q (q (q (w 0x15fc38d87e50fc2 0x133c1d3839f00d6 0x11c4de83ff0e06 0x3405480a70a42) (w 0x16e42e0406b8362 0x2aa0bac5af02ea 0x2ae0dd83770452 0x2ac62d814305f9)) (q (w 0x1f842e387370e7e 0x2ae29084711c5e 0x6d411781590d19 0x2fec65886b282b3) (w 0x52c0a08159037e 0xc444d58c5b06be 0x2ac0b385b914a6 0x1f8440b81751c5e))) (q (q (w 0x2f405d84fb08e2 0x148438d80070172 0x1e243d183288157 0x13b405581e30177) (w 0xac38184cf00d6 0x3ac02389bd07fe 0x6c400680a9014e 0x6ec11487ae80d7)) (q (w 0x113476c8771120e 0x34c06b85bf0cc6 0x2c2c67884e90e96 0x1ac2aa832117e6) (w 0xffc38d8703099e 0x218a035c0a9008e 0x58c2aa830d15de 0x30045f78be705be)))) (q (q (q (w 0xac381806b1166 0x1ae39a80470362 0x29e38185550e95 0x3a342ef8c1f0f21) (w 0x133c27580d101a6 0x342b8802b0e06 0x251a054c06b0362 0x307c16f82650d7a)) (q (w 0x3ae3c888b88157 0x394446840ab8156 0x386c0b180ab1142 0x15f43f28771089a) (w 0x1c6c2b883ff0afe 0xe9c1d280a90157 0x11c0d8802b001a 0x1c0c27580d100d6))) (q (q (w 0x1c0c26784e9099e 0x208428d8e008153 0x30b407c80f516d6 0x6320a0c2db1a7a) (w 0x56646882df10d6 0x34406980d70155 0xbdc0a0855309da 0x133c29280eb02b2)) (q (w 0x15e429e85710e06 0x11c2da806b0152 0x2a60d8800d0056 0x2082055c7b909d9) (w 0x2ec43480b715ca 0x2ee28d88b905be 0x1b3c64a825f12a1 0x3cc4a384fb0776))))) (q (q (q (q (w 0x34c3bc80eb9c36 0x10ac66487db0176 0x15f414c851b0fca 0x24d416f890b0afe) (w 0xac006871b1172 0x33c4550806b07fe 0xe9c1cc84eb01a2 0x6c405484e9074a)) (q (w 0x2ee0238703099e 0xb0c5168b3510c9 0xb7c0a0c72914ca 0x342b887150532) (w 0x133c0d884eb01a2 0x39ea0acc0bb0e06 0x16a40bac48d097a 0x229c28d89f50d0e))) (q (q (w 0xac05d8159115a 0x33c4550800d0ae2 0x11c26781b10152 0x5664e987648177) (w 0x2b9408780f51041 0x48c434418d8a36 0x242c28d8cc9031a 0x344550806b126a)) (q (w 0x348470f8950831b 0xfec59281b71092 0x1ee449d8c29141e 0x1c0c273818d0ca6) (w 0x14f4023857107fe 0x2a8403589350a42 0x6360d8800d0afe 0x105420c85d9154d)))) (q (q (q (w 0x13ec04083bb1c5e 0x1dc405b80f11042 0x3aa0c9c51b0fca 0x6b455340eb8e36) (w 0x2b246408e99082a 0x64c00780f900ea 0x1f9428d87db01d6 0xe9c1cf83a516d6)) (q (w 0xa640c684ed0732 0x133c49a82df0afe 0x16d41ff871b0e06 0x2ec29080a9008e) (w 0x6c4006806b1542 0x6360a3885c81d7 0xb7c14c897f13d1 0x2ec29e80eb0327))) (q (q (w 0x3ae0d8800d0ae2 0x16bc6b78abf1161 0x1a1c381852b141e 0x146c0ba85a083a7) (w 0x194c3dc8adc82eb 0x24ec0ba88a71476 0x15fc4fa868703a6 0x133c07588ad1172)) (q (w 0x15c41ff802b0e06 0x2a403580470b6a 0x2ec290853d1542 0x2082054c1b1001a) (w 0x146c2ca40bb8032 0x6400b882681d7 0xba416441758026 0x232c63a859683a7))))))) (q (q (q (q (q (q (w 0x16d4006857103a6 0x6c401588b3008e 0x3603580a9129a 0x1dc2015c62f0825) (w 0x13ec06b80d3079a 0x133c4de84eb0fca 0x3102023c71b0e06 0xcc2035c1a50c5a)) (q (w 0xda41c1837f04ce 0x22fa06bc2e10153 0x2a1410441d399e2 0x78e4ba8703099e) (w 0x344104420d801a 0xe1419d83648413 0xd941bf422f8706 0x99c139880104cb))) (q (q (w 0x27cc426422f845e 0x227c4428b57052b 0x2032164c00d099e 0x2e8a179c9330502) (w 0x217417986570eae 0x22b4275870301b2 0x2422179c703099e 0x45c27442f799e2)) (q (w 0x215a08bc703099e 0x282c08b80d919e2 0xdac14085b5099e 0x133c17b82810706) (w 0xab451d411785e6 0x195c5d1899d0e96 0x1c0c0688351022e 0x133c27582f30b6a)))) (q (q (q (w 0x45e2bc85710e06 0x3441a88cf11215 0x133c08b84eb126a 0x15c410682c90e06) (w 0x83416482ed0af2 0x18dc6c941178ae2 0xeec547420d8116 0x22c5bb81110593)) (q (w 0x133c0e942f38a36 0x74c4c6835083a7 0x2314006888701a2 0x133c2bc811709d6) (w 0x1c8c0f441178e06 0x57e00b815e83a7 0x9cc1b241e98032 0x173a17bc37f070a))) (q (q (w 0xca6319817b0ce2 0x78e006857103c5 0x78c44280d90529 0x3438184cf09d6) (w 0x15c4176820883c7 0x24241f384e88413 0x22dc2bc893306a2 0xffc38d8703099e)) (q (w 0xbb44f180d105da 0x1c9214ac1e30412 0xbdc18687450e3e 0xbb42b887031172) (w 0x22f41228db8867b 0x133c2748411041e 0x15fc06d871b0e06 0x1044274420f8afa))))) (q (q (q (q (w 0x83c49a83511216 0x1c0c267857f0afa 0xcf417683ff0e36 0x45c10482950af2) (w 0x17420f1c1e301a2 0x18cc0bd82098ce2 0x2c7418688dc841f 0x78e0f1896e852b)) (q (w 0xa5638b8295057d 0xa5219ec0d10fe1 0x22fa14ac97502fe 0x274c5b1433f87ce) (w 0x22ec1a8833e8757 0xe6414a88a1118a 0x34438d84cf09d2 0x3444388d1118e))) (q (q (w 0x45c0f185790e06 0x133c275800d131a 0x15c45d541178e06 0x6440541e3822e) (w 0x26941c142958026 0xbdc1a1833306ca 0x1c544358504867f 0x34400688870823)) (q (w 0x27d435d8bbe8847 0x1ca43aa84fd0e26 0xd340ac44518b4e 0x3644288c0908a2) (w 0x15c406884231142 0x1a9a0acc8c50e52 0x11f435d81031a3e 0x108e2d385a509fa)))) (q (q (q (w 0x1c0c267815909d5 0xb940f18579022e 0x45e00681e3110e 0xf20accc13191d) (w 0xc743a541e3811e 0x141636f82b08947 0x30444684251139 0x3582292c70319e2)) (q (w 0x5c05d45278c52 0x146c1dc40bb8026 0x6145c988828773 0x149444a84011662) (w 0x15c400684cf1126 0xa644b780d10af2 0x3e4441452585be 0x2dc0be81770876))) (q (q (w 0xf34023877102ae 0x12cc254892d1bce 0x22c31b8417116a 0xe645fa88ff1266) (w 0xa64152870309d2 0xeec2678cf105be 0x206c0c189e88a53 0x37442b80b710de)) (q (w 0x154e14c82a501a2 0x11c43d8d291205 0xd444848553023a 0x10ac3f2878f0a52) (w 0xdc42b8847109e6 0x13a40138bf50af2 0x3042678cf10a4a 0x45c4b780d105be)))))) (q (q (q (q (q (w 0xbcc4a240478e06 0x6442d8892d1206 0x13ec0778d1f1cfe 0x149414c8579008e) (w 0xb7c06084cf19e2 0x1c0c38d896f01a2 0xb440c189d2808f 0x24dc43781a5102a)) (q (w 0x2dc06982490eb6 0x15fc3f286650ee2 0xdc429287f1008e 0x13a40138bf501a2) (w 0x25bc38184cf0e36 0xb7c14c82a5022e 0x22541a88900808f 0xc3448b82c30e2e))) (q (q (w 0xe941cd844b0e96 0x3442bc800d008e 0x1c0c26784e912de 0x11e2be82df0532) (w 0x16fc124c5050e89 0x2214179c4a3063a 0x22b41a88a3a89e7 0x13cc17282f30b6a)) (q (w 0xfe444642f38e06 0x174402088970c4e 0x11d40b184fb0bc2 0x176c158847108da) (w 0x266c20f86df0db6 0xc7432a844b0e8a 0x2fd444288950946 0x13a402382f30732)))) (q (q (q (w 0x34438d8703099e 0x3408b857912de 0x13ec6e588b089e7 0x1dc406980b90eb6) (w 0x1c6c26787e50cca 0x229a069c8af004e 0x15f4069839b06a2 0xbcc5fa88ad0afe)) (q (w 0x1c0c26784e9008e 0x45c2bc896f01a2 0x13ce27982e5001a 0x1e7402087d50409) (w 0x11c4236817309f6 0x1b7c2ed8d5b0562 0x112c3a2899b083e 0xbcc27984a3063a))) (q (q (w 0x13a45fa8027008e 0x1c0c267896f01a2 0x15e408b800d0e36 0x2dac67283508083) (w 0x11e16f800d113e 0xeec1e1806b128d 0x146c0458b7680d7 0x16d402384e8822f)) (q (w 0x10449a8703099e 0x2a143f840478af2 0x1c0c2678047127e 0x11e0068041113e) (w 0xb941a883e71215 0x22e427584e901a2 0x227c47b8935008e 0x1c0c26785790082))))) (q (q (q (q (w 0x1742020c00d0e36 0x13ea023c6330cda 0x146c1064205878a 0xbce2d785c4841b) (w 0x4d643287290269 0x15c44b780d10281 0x10416f82990e2a 0x41c41584fa8283)) (q (w 0x3ac446410781de 0x1be42fa40eb9126 0x11463fc845088db 0x1c0c2678a3b09d1) (w 0x18dc68244718b6a 0x274c33a827708e2 0x22144568557116e 0x379a238c735001a))) (q (q (w 0x19d44e584fd0aba 0x21744e986990ff2 0xd42279c36f1266 0x2274484850585ca) (w 0x25dc1e6841e8a4b 0x240c7668203074a 0xf9c2928693084a 0x34406c84f30afa)) (q (w 0x1a1c23884eb09d2 0x1c0c26789f5149a 0x15e41ff800d0e36 0x11c62b880410282) (w 0x229c2da839b01a5 0x15fc2be83511476 0x3444288ad137e 0x3440a0857907fe)))) (q (q (q (w 0x1c0c26784e912de 0x12341228bca81a7 0x18bc4af8df70bee 0x9140ef4141834a) (w 0x24ac21e86350302 0x24b41e6841f074a 0x13ec43883bb0282 0x21bc08580ef01ea)) (q (w 0x15f41f388ff0116 0x34267889305ca 0x1c6c38180d107fe 0x3ac42641418732) (w 0x3b34228885681d7 0xf9c07582e506a2 0x3640a08a4d06de 0x25bc06884e901a6))) (q (q (w 0x133c2bc83ff08e2 0x15c4006871b0e06 0x8ba020c0410e6a 0xbac1a840d385ce) (w 0x227c49a890b0283 0x10f6040880a87cf 0x11c638b817f0a4d 0x5dc0be84a510e9)) (q (w 0x38141a48134894b 0x55c2aa89350e2a 0x15c40068893094a 0xb7c14c85790082) (w 0x55e3f38e82826b 0x3442680e713d2 0x3292294c2df0532 0xa641a38a5913a6)))))))) (q (q (q (q (w 0xb440d1881e8aa7 0x86443a89d30192 0xa64099812d057e 0x1fec4d8412d92ae) (w 0x4b210cc36f13a6 0xf0c413412d8aa6 0x13ec3fd89571036 0x3bc07a819d034a)) (q (w 0xa6410c8e5305a2 0x39c1a8886f01ce 0x154e16f871b099e 0x39fa2abcd9d057d) (w 0x1fc2ab45958346 0x274c00d855782ee 0xa6473f82d101ea 0x6945a588608b2f))) (q (q (w 0x217c42b85970322 0x165e3f8835110de 0x6c2d8c0f90b29 0x154c2cb80e301d2) (w 0x14f42b885550a52 0x4d416f82990082 0x340c9889e826b 0x1c5443589788a53)) (q (w 0x22c28d81108b2f 0x274c2ab88208b6f 0xa6473f82d101ea 0x6945a589468aaf) (w 0xf9c2ab85b98322 0xb7c00683ef10de 0x3a42d8882087cf 0x14a40c983e701c6)))) (q (q (q (w 0x15c42bc8299026a 0x5c209ac0410a7a 0x195c52985c7063e 0xeec5bc8ca3115e) (w 0x3bc5ca84fb003a 0x2b041fd431f910a 0xc7c085805f010a 0xc7e453888505ca)) (q (w 0xfec5bc805f1169 0x22dc2d3848d07ea 0xb941a888a7063e 0x328c5bc431f910a) (w 0x1de407884fb0776 0xe7c51d83a10cca 0x133c1a888a7063e 0x2214172853d0ae2))) (q (q (w 0x213c4f988a1001a 0x1c6c38188ad0aaa 0x15e42a885210856 0x228c0208ec70f32) (w 0x2c8c0ea431f826a 0x1be428d8a3b02f6 0xb5408989d30dde 0xe640d1807305ae)) (q (w 0x3942768b951116 0xf9e17280d101c2 0x213c1f3857f063d 0x10438184cf0aaa) (w 0x15e4456800d110a 0x31f826a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(4,617050328923709508),(6,57180443811881),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(21,69823436013043914066395305),(22,118759605059717),(29,121509458256037),(32,3911178170220648521813),(35,9335137994714465509540),(41,9003029036946714640556),(42,1035941177416278159),(43,869295895098876039),(46,64987179143083960426365063),(53,76171218727541678595973191),(56,855785095814258838),(62,7969916788280344584325),(70,139103590662364),(78,19275834390316237638592738916032364548),(81,1837536825943236669),(82,1013420427144495249),(83,563009332753956893),(84,106115221495965),(85,19275956104581807240535029031027056646),(93,1135026966690889852),(96,3732411546100996199905200733724764),(97,3505250696663526440979),(103,118209647952019),(105,12953493673),(107,12953395357),(117,76472749201651541129625628),(131,4706016739187171397768692284186706),(139,1085491218744918185),(143,747659117976141924),(147,18777597050402363529304283675741339692),(150,4462605537395719264116240061825052),(154,54707804515732190468415540),(156,1139536064949289024),(160,1013420429225042068),(171,66497709295870381309272212),(172,727944410248868925175312482327),(173,92918800089233),(174,222108194734179),(175,8043708269822869651508),(176,8117432151737895780416),(184,10773132750418941878276),(185,10773348923201055662084),(186,1035947774888738918),(193,828761848849604741),(198,123155772080193),(201,139103120883893),(204,1324083581899038726),(205,1324114368627269638),(220,1085491220154351761),(227,4538430527368699109414),(228,4612194981816908029993),(230,118210252177574),(231,1134990129024237692),(232,1328598175166021636),(233,2535605765745018684318307206922268),(241,59243416400319521383055493),(244,981897982156111924),(246,1139543209829449917),(248,1806001728584532012),(251,238715522013962260),(253,3854029241768288956469143056752676),(254,35667149065323534828773383),(255,12483674284),(257,76472749435847519725420572),(258,4353823459647911280647),(260,8892375604548789969060),(262,1085491218744901801),(263,1085493417432424617),(268,7047484998005629886612),(279,106115221594281),(285,13825794191),(292,4612208486565724725284),(298,28413151353713248478396437),(306,106115490054316),(311,132504104681649),(312,8892267488467496321164),(323,71939609680768615469858967),(324,3726625148993387438100),(326,55617265986633110162939977),(330,8043708269822064246824),(331,1139532208941039644),(339,617050326775963686),(343,32988905898004),(348,1139543212245614780),(351,846777897163456660),(356,896299346894184530),(377,4280113056093489889316),(379,106115490054313),(380,553978492321488944),(381,2150158273491421285300415744196626),(385,9298023808193998979227),(386,9003029036947452944562),(388,14899699867),(395,3894678250570851045391907603234880),(399,37782843041127382022529076),(401,15089733919010300411908),(404,9003096601389706879145),(405,9335137994716210602180),(406,8117432183076527505472),(408,106115557081245),(414,125906229469205),(415,139101174431913),(424,1013420429426368660),(425,1135012671898681500),(426,563003285574426644),(428,123709957996637),(434,12953575596),(444,16980123832),(451,80273342496835),(455,138554573168781),(456,108311694327940),(457,109411205955716),(458,116008275722372),(459,124804368744580),(462,4612154448320548937801),(468,25390246441303524251942918),(469,16175055020),(474,112163609419908),(475,125357748953220),(476,1013420428419580052),(487,12027736546106405347334),(488,12027736550504854511622),(497,963883583378350214),(498,1035941177416278150),(499,4563987870318677409744444512157748),(500,1035945575865442438),(503,1134988478280138804),(511,67),(512,1031425481885646996),(514,98967322140813),(517,123709823844559),(520,1139511872942579860),(527,2150170653798582344836374688079878),(529,344405470574455672083563541523581105414293),(530,132506252460233),(532,20605326109426132610780269359451734044),(533,15053020595190753755202),(535,112709740839044),(537,563013729055580196),(538,113809252466820),(540,414377899861377029),(541,120406322233476),(542,7416347802642181832744),(543,127008023060627),(550,35667148993257142550298631),(552,76472860125378539831926932),(566,1044962120431984806),(568,1040457421158785193),(590,1080973868241920017),(593,4612208495363965329461),(594,8264970106870460358752),(623,119861130453138),(631,50583239688212),(633,76473376643203855874261020),(635,51682885550102),(638,139104060407996),(640,4612208491515607687241),(642,123708548391060),(643,8265145763751085457574),(644,12953551024),(646,8191327264456402321558),(658,8855450546668120375336),(659,9003051565391419875492),(661,35062686146509021792321613),(666,104465954152598),(669,1139534415481462938),(674,531472590289051655),(681,8301850077621121638485),(693,138553499295900),(695,1035950524204638342),(711,1008928926910300366),(713,1315893708569132548068715563213403113769811972),(714,815249400431558791),(715,139102986371253),(718,968384433152663702),(731,8301940157860812079252),(732,76168562387387866105438281),(740,139104395993295),(741,972888032780034198),(744,1062977070777794724),(747,1071984270166614182),(751,138546787123228),(757,70124745022643199228035236),(758,995359295028215876),(766,4280153591239049781284),(801,7342313103625336520777),(806,35062686146501874832449572),(807,436895897461628957),(808,119989023840511190087385094),(816,68726255427661),(818,160630891486090920759429394964380205465607),(819,13429734148748914294828),(821,13429788191944442740780),(832,72544293960510362747117716),(833,1135039063399170220),(834,1135037413527748780),(839,1648379043718479918),(840,1648378493358686254),(846,8892393620597305114799),(851,1080995317645164718),(858,132506655170726),(862,127006546526383),(872,68725651431484),(873,101709120962600),(875,16980492481),(914,16779034817),(915,8265105216508548792468),(921,9003029041896664555698),(926,76473450484245343721824413),(949,1751936540138848260),(950,589329282504707858800415850583),(951,1769950938648330244),(952,1787965337157812228),(953,4612100396326377136148),(954,1751958533056086060),(955,1823994134176776196),(956,1842008532686258180),(957,7748447747163028619411),(958,21763099804354644795244548),(962,166077403523392643218638004635030149021740),(965,906206264896267624863316426793),(972,3252517),(973,3285285),(976,9261364533069216522436),(977,3252519),(978,3285287),(981,1769972931565568044),(982,9335137994715271078064),(983,1783483730447679532),(985,1819512527466643500),(986,1842030525603495980),(987,277330607695589446404865884176),(988,262471398990104467994314973190),(989,14499618272979467206722),(990,9003096605238333579460),(993,797194311400996900),(994,307041168638452088749129302044),(997,3350847),(998,4612194982366663966780),(999,106115490029716),(1001,76473302878739515617616004),(1003,4169450606598088564777),(1005,3252551),(1006,3285319),(1008,14942340130748496445506),(1009,60480052568102),(1010,14610298737421724516418),(1011,1031425481885720733),(1012,1139543212245352635),(1013,564567155771016743521914953876),(1015,4949492320208892266954423460503590),(1016,125906229469332),(1017,1139540462862049430),(1018,12953370774),(1019,1040435979876663446),(1020,139100905914525),(1021,103915996954781),(1022,574474002033391393987513073798),(1023,623995533130310267332200071364),(1024,106115557138606),(1025,1139536612759634101),(1026,76171219038349435975893196),(1027,80273342496875),(1029,756685010740740136),(1030,106115221553309),(1031,16174817461),(1034,1026900988382969956),(1037,900800198816596040),(1038,80273342496852),(1039,864771401797632064),(1040,1134987379439861884),(1041,1080944183911415920),(1042,963850593599782998),(1043,1035908187637710950),(1045,8560262138234817019975),(1049,69822882502617717389164677),(1050,657604719426961424),(1055,105015844151461),(1058,132504104698040),(1061,1085493419378811013),(1065,71637415128356456089854150),(1066,139101174472878),(1074,139100905971886),(1077,139100905996469),(1078,125906229469331),(1079,11342610567),(1080,1008886589873487968),(1081,1040457422434017449),(1082,101167217868950),(1083,4612194980715517452305),(1084,869299194036658321),(1086,59380540940324),(1087,1031448024156020871),(1088,9298244508218461790415),(1089,101167016542358),(1092,382843355748802580),(1093,810728206269186100),(1106,508946894631018513),(1114,1085494516138713224),(1118,309519165997544756919897989124),(1126,3837233542096905895941),(1129,119860593524820),(1130,3984965149811403989012),(1132,105563250786368),(1136,563000536661000252),(1137,99515802632276),(1138,35062686146492527439945764),(1139,8523395679932774531204),(1140,3837377668281373466665),(1142,1643872141999194156),(1143,1134992872366907445),(1144,125357748199465),(1145,86321663098964),(1146,19275956037725488262696618093675855876),(1148,19275956037725488262696618095085256710),(1170,106115490054289),(1176,106115355779217),(1181,2515281263158786803703400460992540),(1185,123710025072775),(1189,6612357715470792687868834457649158),(1191,132507124637873),(1193,463922444504809545),(1194,463924093772251215),(1195,6936804533563372576901),(1196,531476438915391510),(1197,779213455781740692),(1198,4612208495363965493316),(1199,69823140833611887920095368),(1200,972895731106570438),(1201,463922444504735766),(1203,15973728467),(1204,8117549263472565567628),(1205,51682885394454),(1206,139104597410012),(1207,50583374045204),(1208,1013428127551529110),(1209,8744567407048492089396),(1212,139104597278908),(1213,13540387581146570522690),(1214,132506654875825),(1216,119303454752840),(1217,508967237945262128),(1218,119303454769224),(1219,137455128600766),(1220,120896935915540699075215378),(1221,9335137996365948010692),(1222,12415664168),(1223,1044962122311188649),(1224,307042076661112988414421516332),(1225,8560329705974398525606),(1226,1040449725517078678),(1227,977386678698704960),(1228,139104597409980),(1229,68725584339004),(1230,3984965149814021595204),(1231,123709488177287),(1232,1026943867390058592),(1233,828761847775805576),(1234,106115355779241),(1235,132506252443849),(1236,977366887489404956),(1237,262470492037476332793191841836),(1238,132504104665245),(1239,134702926594214),(1241,1085497268139065519),(1242,9335137996365947601071),(1243,1139548159443738805),(1244,855785095612776583),(1247,12415565864),(1248,101715294879772),(1249,8560262140434176327816),(1250,8043748802220925706372),(1251,12416016424),(1252,1139543211641512124),(1253,1139543210634739869),(1254,47834460618772),(1255,16980025501),(1256,855785096015585430),(1257,1564844),(1258,72846340790327503502999688),(1259,139102986403949),(1260,116010826121366),(1261,522464290582978580),(1262,139104060407987),(1263,72846340749789059542712456),(1264,8560158544446727987336),(1265,132504104665257),(1266,9335137996364538290345),(1267,72845197092194933510815880),(1269,972888032779878545),(1270,869298094524981415),(1271,972878685118988421),(1272,522463190534496276),(1273,1581213),(1274,16980492510),(1275,262468981064678267941168398340),(1276,2150190453584585897409895756611588),(1277,9335178535359059845294),(1278,623994324093810174514053849224),(1279,981897982156251301),(1280,2150183033198643116711202311913476),(1281,309520072839564499570345345060),(1282,76473561146694288360972484),(1283,9335097462319832735908),(1285,869295894964846749),(1286,4280131071041755308100),(1288,1126034062429536443),(1289,4949492321115697447244426442874962),(1290,3837377660034230853670),(1291,4169419053361002782758),(1293,4280059003001081602077),(1294,436895898602479645),(1295,743157713747722260),(1297,4058752127208035762198),(1298,8412616123095850721344),(1299,106115624206397),(1300,72846562326915467196104877),(1301,1085498367650955437),(1302,137454927200428),(1303,16845750444),(1304,4612235521361185349677),(1305,4280099539246220197961),(1306,4280059002999135305748),(1307,8855464086055177527368),(1308,9003029041897000100018),(1309,8412616116498780954676),(1310,4612100396326712680468),(1311,4612235521359776161861),(1312,4612194981816908292169),(1313,1031430430090764457),(1314,1098981675520925860),(1315,1040433780048076967),(1316,4169401049959085973512),(1317,47834460635158),(1318,16980361406),(1319,1013420429426368662),(1320,4612208495363965493268),(1321,4612172464368527114300),(1322,7121280977100065587333),(1325,563013731270418492),(1326,563007134804615245),(1327,4169419070955336572998),(1328,4169419059958408093734),(1329,382843355278901268),(1330,9002839869819446468756),(1331,900799097895395409),(1332,8117414155483744444549),(1333,9335097462319832473764),(1334,887272903971323924),(1335,4280081520999218651204),(1336,2150098845719447346883892655210500),(1337,16980492478),(1338,7674638263315883761806),(1339,563013731270230067),(1340,4612208486565724725268),(1341,1040437078246555688),(1342,4868332964281059952613237246247048),(1343,936828446616682629),(1344,436896998315434013),(1345,68725181653069),(1347,564561111289186329257218555968),(1348,4612235521361185644636),(1349,4612235521361185251373),(1350,6494042135699504857224),(1353,12148113558),(1354,549702806031294986360667471910),(1355,4612194980714980483113),(1356,1085498367650930864),(1357,1648378493358686257),(1358,138546250604636),(1361,563017031214735420),(1362,562996688168656916),(1364,1044962122512515238),(1365,131407143190700),(1366,72544367589844177684594832),(1367,8302007728900404797638),(1369,8523409192380991725769),(1370,118761685827731),(1371,126456790687912),(1372,8892393620047616409767),(1373,137454054727873),(1377,454910297112084500),(1378,68916151280401209981665300),(1379,118761685786772),(1380,109413756452999),(1382,35667149065321336745304102),(1383,1071984270167023791),(1384,69521204589670401026965672),(1385,118759605198983),(1386,9002983986656991133829),(1389,1139534415280054473),(1391,1085491219751690447),(1392,8486358059002610696360),(1393,8486358059002610720936),(1394,972888032779935877),(1395,5132046386041928847735396098187420),(1396,1040455769877504071),(1397,9224421502574499659954),(1398,101167015452695),(1400,4169432575156343152648),(1401,8892402627798036652237),(1404,1040435979876712623),(1405,1085494517548261569),(1406,7969930299079226622021),(1407,106115221569702),(1408,1013428677844287686),(1409,9224412490427845296295),(1410,846777897162416149),(1411,126457259827241),(1412,2064501),(1413,562997787881611284),(1414,1139548160853319868),(1415,1013428126007607432),(1416,463918595878494230),(1417,1044962122310688903),(1418,51682885672982),(1419,1071983720276738214),(1420,594283158540450264216363139238),(1421,1022420481855627428),(1422,1022418282630906004),(1424,1013428677844189334),(1426,3837283095438514528273),(1427,70126110225834137407889544),(1428,508966136420106257),(1429,131956697014313),(1430,1040432680938946695),(1431,9261364533069014925476),(1433,16778772591),(1435,139100570402991),(1436,101167217893526),(1437,4353927054535982620710),(1438,1013428677844287638),(1439,137453853196399),(1440,1080943079768596521),(1441,126459138875433),(1443,8892344050210917417096),(1444,123314344747336099095494722),(1445,463926292795432998),(1446,12953493654),(1449,792725353370058887),(1451,562996688168853533),(1452,1135011022027219100),(1454,307042983687519092713074475045),(1455,1071984270167023814),(1456,8855301925678172479529),(1457,132506050871468),(1458,76473782561672415315329197),(1459,131954817966121),(1461,9298185943824139460677),(1462,125355601207437),(1468,8486403092793753395252),(1469,1085497268139516080),(1470,14942340133497879494722),(1471,8560262138231797121156),(1472,126457260343401),(1473,1080989266974941236),(1474,131956697792617),(1475,1135039062794535017),(1476,131956831232101),(1477,1085491220020134095),(1478,1026930678283706420),(1480,1085494515803168934),(1482,98966181019700),(1484,132506655146153),(1485,132506655170729),(1486,454896551270432809),(1488,972895729361272967),(1489,4612172464368527310884),(1490,4169432588350818648072),(1491,465521072037195040879723323460),(1492,463926291520200745),(1493,16980361409),(1494,752191854459879465),(1497,125359158239381),(1499,16778125407),(1500,62129588469808),(1502,626428188391663516322424594473),(1503,76473413554722349822222484),(1504,522470889196527684),(1506,134705678393551),(1507,1098984424568430756),(1508,1080994217999442092),(1510,495453140528414790),(1511,1139544860908814523),(1512,307041168527758110209454997532),(1513,9335178535360200810684),(1514,981897982156210240),(1515,7674750854955835465861),(1516,68010268680583492544380948),(1517,106115624247446),(1518,869294240193765461),(1519,62129588469840),(1520,4280099517803394138117),(1521,66498963705999737037668492),(1522,247610980104290664207699984388),(1523,138546250604604),(1526,37783101295547713162223652),(1528,563013731270230075),(1535,626473226745202354682075955220),(1536,522476387627212836),(1537,1139542110049312935),(1538,132506050896053),(1540,9335047902374241239068),(1541,563013731270139949),(1542,139101979844796),(1543,563013731270271035),(1544,864790644392108096),(1547,4280131071041889673252),(1548,35667370430758769427931209),(1549,6227608346210064836291588935745451496490587640208394081583108),(1550,508966138500735047),(1552,35667370430758769629257801),(1553,1085495069048963248),(1554,4280131071041889673284),(1556,4280113054993441464356),(1557,307042983687456031321362907180),(1559,132506655113406),(1560,9335097462319832539309),(1561,1071983720276877513),(1562,1085494518957662409),(1563,72846340826363998915141768),(1564,1026940575633997924),(1565,108312969494662),(1566,1139544861311647922),(1567,1139543211641315501),(1569,132506252402833),(1570,8892402629995650195601),(1571,522476387627212868),(1572,591805464962424588981524570308),(1573,139104395632813),(1574,104465551245351),(1576,1044936279962452103),(1577,2271899778577775274351287710793772),(1578,75566645376010738036424871),(1579,1085495067505197165),(1582,1085495069049110703),(1584,981902380337037398),(1585,8892371097102147199126),(1586,130857119236286),(1588,522468140417458244),(1589,98966516703367),(1590,999919528229519510),(1593,1126021966526472382),(1594,508965588744806441),(1595,1004367593928802326),(1596,37783101295547713162223684),(1597,1080983771162443888),(1598,4612235521359306440781),(1599,8523395679932774949014),(1601,604186074354943536044875022504),(1602,1126031863674814670),(1603,1139542662556926158),(1604,999917878962102407),(1608,8117490733720443977873),(1609,137455128264879),(1611,1013428677843796115),(1612,277331515718200808123054522372),(1613,157909629654286698483545790378371950616637),(1614,4353900032388126875727),(1615,1765472634030112814),(1616,127005942497455),(1617,127008962560169),(1619,85770296369245),(1620,1085495069048881321),(1621,1085494518219350185),(1622,120411020517574),(1623,1085494518957547718),(1625,4612235521360849805365),(1626,122608969900183),(1627,119859250946199),(1628,972888032780132485),(1629,1004367593928802374),(1630,1139548160853319900),(1631,37783101295547711215902773),(1633,3837377677628094857224),(1634,569520428118590078569229238409),(1635,8892375604549595537584),(1637,122060287959250),(1638,1080989266169634856),(1639,972878686729674885),(1640,139104396042430),(1641,4169450606599229276177),(1642,950370032092782724),(1644,4353940564784773193801),(1645,19949194611137382822494212),(1647,118759605043335),(1648,972895729361526931),(1649,83019436843093),(1651,12953469078),(1652,53332488675408),(1653,7121298997547969650845),(1654,73753367372096930460377261),(1655,1080956276592681000),(1656,454914145604223049),(1657,9003074085041173471396),(1658,55617265986633109827395657),(1659,685850821877394178768682688578),(1660,828748653166469253),(1661,463922444504834070),(1662,57430765635211376213024841),(1663,1080995317645303982),(1665,1035925232349929606),(1666,8892393620598513279152),(1667,4169459613797343305745),(1668,35062833733974059618172948),(1669,454914145604149268),(1671,1085491220154343625),(1672,972878685924466821),(1673,68725986992195),(1674,436895897662758932),(1675,1044936280432255111),(1676,8302034753247283642569),(1677,8892344075504718635209),(1678,4612208489316181639228),(1679,1040432680939102358),(1680,1085491220154384529),(1681,8781695141208057831625),(1682,1044962122311262409),(1684,137455128600798),(1685,66498963782544987180384389),(1686,131956831232073),(1688,132506252337342),(1689,16980492460),(1690,382841706011574301),(1692,1139540462862344349),(1693,1040455772629680294),(1695,8265105216507273707665),(1696,8560068465856640852101),(1697,139103590424749),(1698,14647165178680061501444),(1699,1139544861244358813),(1700,1013431976446255249),(1701,999917878962176135),(1702,123709958054086),(1703,73752924623204365970473093),(1704,8560329707622726180999),(1706,69218973103238798703640712),(1707,1044962120431952038),(1708,139104396026076),(1710,1013430876934693072),(1711,8892402629995650343087),(1712,9003056070092773687460),(1713,131957436235919),(1714,138001662804143),(1715,9335178535360133562461),(1716,14027448510),(1717,1139544861982818492),(1718,999919528296767623),(1719,4169459613797343305769),(1720,4612208471721847963684),(1721,4612194980715517313041),(1723,1139543212245295261),(1724,1062977070777794597),(1725,1049465172316979241),(1727,1085495067505451184),(1728,1035951066376331360),(1729,4612208489316181753924),(1730,120411020517526),(1731,752158315597078536),(1732,999919528296767638),(1734,101166211055763),(1735,72846562344937562689806512),(1737,72846340934460285912645768),(1739,531478088182808646),(1740,106115221471382),(1741,1008889338652557408),(1743,1062977070777532485),(1746,972888032779878535),(1747,73753035317191154398240964),(1748,118761685926086),(1749,70124486754715918436475046),(1750,130305551278212),(1751,85771571437596),(1752,15101255878),(1753,8892344050210917433480),(1754,10470162529),(1755,8523413684433733386406),(1757,1085494519158989001),(1758,3394583752918373408805),(1759,8854932610720404930640),(1761,574474002033391393989526339718),(1762,1013428127752831126),(1763,104466155503782),(1764,1085491220154261661),(1767,127006546477225),(1768,999917878961668231),(1769,139102985756733),(1770,9335178535359664062637),(1771,35667149065323534828748807),(1772,7896107245602079424593),(1773,8781695141205238923414),(1774,8412679160296561352741),(1775,19275834343267866352692088810019897350),(1777,32038674249289998237229062),(1778,4169459613798484222000),(1779,1008926177124515936),(1780,9335137999664684048585),(1781,262470492037476332790507159556),(1784,999917878962176147),(1785,122060287959187),(1786,9335137996365947863216),(1788,1067474069576982676),(1789,12148138134),(1790,118211661537470),(1792,972888033384112261),(1794,1098981675319500964),(1795,968384430870790289),(1798,4612208482717434028061),(1799,125906229543045),(1801,17614096571487847391846150224063021060),(1802,972889683121447096),(1803,414377899526103069),(1804,1139540463197847709),(1806,4612208489316181753876),(1808,37783212016546201601605668),(1810,3837377660034230853640),(1811,8302034753247350694033),(1812,139104395968693),(1814,508942496182009897),(1816,247610980067397176060280905734),(1817,118209849475238),(1819,118759605035144),(1820,292763115253374996),(1821,8560257638483816398993),(1822,3726535066004918345748),(1823,20771479616327491572077834781940203566),(1824,563013732343963701),(1825,2150190453584401461496005454520324),(1826,828748653166395525),(1827,563013732344012859),(1829,118761685713032),(1830,563013732344225877),(1831,104465954152614),(1833,104465752727702),(1834,508942496182009901),(1835,508967238012370989),(1836,108307734503444),(1837,7969889742490103251078),(1839,1472713363241877508),(1840,31435871794169839217975337),(1842,4501284810151336255514),(1843,19949416080169151068422148),(1846,563017029469773901),(1852,1044962122311188615),(1861,105565196656692),(1862,864759302471450652),(1864,869295895099048086),(1866,468400752277233669),(1868,12148064406),(1870,1085494517279801510),(1873,292763115857453076),(1875,4021858607171692167176),(1876,8892362091551220351172),(1882,132506655170758),(1883,35738154827823),(1891,119688268305299409180672066),(1892,97868078956694),(1894,9335047906772287815708),(1899,125351036977180),(1902,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080943 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27d43fc842308a1 0x1d941b789fb0dde 0x1ee2211c2e50e52 0x133c27683f5078a) (w 0x28ec211884f0e06 0x169c28d848d114e 0xdbc4fd87130b4a 0x22e4394857f0eca)) (q (w 0x22142bc88ad063e 0x15c400681351146 0x11b209ac0410a7a 0x24b46e781a50c5e) (w 0xeec1e283cd11fe 0x30a18fc0f309f6 0x21c400e87710526 0x21bc08580ef01ea))) (q (q (w 0x30e449808b11be 0x43a236c0f91371 0x30c28e8d111b36 0x30e42e889309e2) (w 0x14a607080e510e1 0xc7c002846d0186 0x133c763842b06d2 0x4d42a882ed11be)) (q (w 0x217400688930a42 0x1c6c02085470aaa 0x1f3449940c38afe 0x22c65188b51256) (w 0xf141e688ff125a 0x1407984fb0776 0x237c38d84cf09ce 0x342a3889305ca)))) (q (q (q (w 0x1dc42df8664863f 0x1b7c14980290e86 0xc7c27682b3055e 0x14842678ec70856) (w 0x231418e88df0aa2 0x4d402085470186 0x7fa061c71b0e06 0x76418fc26b04ee)) (q (w 0x15fc06145578c6e 0xacc1878c1a8187 0xe9c2d787710526 0xde446245b189da) (w 0x176e13184288b8f 0x80c2958d291b01 0x4ca101c7291266 0x20f45168095069a))) (q (q (w 0x10a435882630d0e 0x133c27680d10406 0x113c394853d0e06 0x15fc49d8449088a) (w 0x1041ff85210ae2 0x224c172885d0b8e 0x15e40618935001a 0x2eac0a388c48407)) (q (w 0x15e449a85710406 0xbb419f40c38186 0x21344f988868407 0x3cc10288be8853) (w 0x133c068800506a2 0x2892102c3ff0e36 0xc5c1a888c91946 0x1644267807f01ca))))) (q (q (q (q (w 0xf0c65188c8862f 0x172c45f452b944a 0xfac29545c7932e 0xeec18b88d90b8e) (w 0xe843b843178b22 0x3bc07880f30b8e 0x8144e6831709f6 0x164438d84cf01ae)) (q (w 0x34214898d07fe 0x2d641398a2e840b 0xda417b87250706 0x10ac102885105ef) (w 0x148439a85510fca 0xffc09a82a50082 0x10a42b8857f131a 0x2142102c0c3001a))) (q (q (w 0x8142ef8bab0846 0x14f42b8800d0852 0x389a102c0c30082 0xe84191452b8a36) (w 0x151420f84ed0566 0x10ac38d8703099e 0x2232191c3ff0afe 0x24022e5c82d0a56)) (q (w 0x24244818cbf1946 0x13ec69083bb079a 0x107c1a880f3106e 0xb9426780d109ce) (w 0x154418e83230b96 0x14f438d85210296 0x280220fc00d0ae2 0x1b7c01487430b7e)))) (q (q (q (w 0x107c27682b3055e 0x154418e857f0646 0xffc2908703099e 0x10409a80c3040a) (w 0x29341b784508b97 0x108c4854451913e 0x1ac2ed89508bbb 0x1dbc3bf80690846)) (q (w 0x17742a283f507f6 0x35422882e506a2 0x112427680d101b6 0x172c2bf893b088a) (w 0x3438d8703099e 0x1644290853d0ae2 0x4d4061820507fe 0x12fc5ec40698082))) (q (q (w 0x52c4d488571052 0x154418e841f0646 0x16442908571099e 0x75413a84c880d7) (w 0x58c43081a51a52 0xfec6148c2100be 0x1c4c220844910be 0x12342bf89fb1276)) (q (w 0xdbc4e9851b1352 0x16942d3868708fa 0x21a439489f5149a 0x1a442689c100d6) (w 0x3438d8703040a 0x104290853d0ae2 0xffc0618591026a 0x227c5d5888680d3)))))) (q (q (q (q (q (w 0x81617b88d080d7 0x146c4fd87131589 0x2eac52685a506de 0x263403582050e52) (w 0x14f42b8800d099e 0x36408e80c3054a 0x1040348555026a 0x3812020c069028e)) (q (w 0x33aa034c71702fe 0x1ae1b4807104e6 0x344428bdd110d 0x234420888a08187) (w 0x8162418760826b 0x43c027843d0a39 0xa8427580d10216 0x221c1b48ce705ae))) (q (q (w 0x164438184cf09e2 0x1c9a17bc00d131a 0x13c44b7832381a2 0x274c038441f8b22) (w 0x10f62ae8bd480e3 0x2c54077841f05ed 0x227a17bc00d131a 0x107e4c6888706f2)) (q (w 0x3bc19f806b10d1 0x3420f898d162a 0x114633a87f280d7 0x1d6410d821503a9) (w 0x207c0d182d50dde 0xd3408580e501c2 0x1474070810e842b 0x1fc039808b103e)))) (q (q (q (w 0x2c540778071042a 0x2144394859109e2 0x152420f806b11a2 0x263417b853d0a8e) (w 0x1b9a035c041001a 0x28e3bc85bb0146 0x1d4c365823710c9 0x1c5433984b31bd2)) (q (w 0xacc5f080a2842b 0x394a051c4ed056a 0x6a17bc0e70432 0x14860098019002e) (w 0x3132035c14f00d5 0x225c0ff8b3b053e 0x34cc66886870d36 0x3564228889513a6))) (q (q (w 0x77c10b84fc88a3 0x151631b82770cea 0x3443f885b7150d 0x2d3438184cf12de) (w 0x2c540778b4d118a 0x169e00686d30186 0xe0c1398ce300e1 0x1b4c06188a106d2)) (q (w 0x39c09645bb801a 0x3044196411d823a 0x4744288555026a 0x16ec2d3853d045e) (w 0x1ac00686d30186 0x9544b740c38082 0x104061811d828e 0x4d624683fa825b))))) (q (q (q (q (w 0x224c42e82eb05ed 0x215c1e18860845f 0x16dc14c85531a3e 0x21340ab887484ab) (w 0x39c0ab425584aa 0x95217bc84d10ea 0xa642ca4255801a 0x38c074801b065b)) (q (w 0x26fc17b825501ce 0x155429e80ef001a 0x13d4077800d045e 0x155458a84cf0e36) (w 0xa84445422f823a 0x42c5bc807f1a3e 0x26fc1f3886f0b6e 0x213c12ac885099e))) (q (q (w 0x4742aa822f115a 0x133c58a80ef09ea 0x476006871b0e06 0x21d425283490581) (w 0x3bc38a82eb0532 0x344498935162a 0x2ce44fd8534845f 0x2c54394871501de)) (q (w 0x2082160c00d113e 0x16e448542f78346 0x16dc20883ef1d32 0x2c54077853d0582) (w 0x30c08e812d045e 0x344df804100d6 0x165c17b8e98845f 0x3bc11780e301d2)))) (q (q (q (w 0x344df82c1162a 0x30c08e812d0a7a 0x2aa061c04100d6 0x1c0c26783bd05f6) (w 0x293c45340ab8a86 0x13d412a884f0156 0xffc38d8703099e 0x3c400689bf110a)) (q (w 0x2c5407788ad01e6 0x104035812d0186 0x30e014809c8157 0xe7c4968ca31255) (w 0x1c9a08ec8ff0786 0x4b6176885d0a52 0xdf2117c4cf16ad 0x4b411789350686))) (q (q (w 0xda4038846d04e6 0x224c46282ed09e2 0xc8a096cce3001a 0x16fc04e422f81de) (w 0xa4c01482fb0e86 0xacc15784ed0dbe 0x2764cd8703099e 0xc7404e82e5045d)) (q (w 0x3444988df09e2 0x13c4191422f8092 0x3444982e501de 0xad405180c284ab) (w 0x1d62051c4ed09d6 0x1c4c160c67b069a 0x16c42a1892b10ba 0x178c34587af1356))))))) (q (q (q (q (q (q (w 0xb5449681910792 0xa3c37182911a3e 0x22c2a289330146 0x80439488df07d6) (w 0x14f417280ef00e2 0x13ac27680f10892 0x124117893504aa 0x224c267871b09ea)) (q (w 0x4b458a8703001a 0x47402080ab00d6 0x224c381825509da 0x1c6c27a83bb001a) (w 0x1ac0208b15099e 0x4b624f8d06823b 0x8be2b18df90fe5 0x9565b58ca3128d))) (q (q (w 0xbde42b80d7117d 0x328c46489f310c1 0x1dc47638cf11dae 0xeec1e183bd078a) (w 0xbdc27a83ff099e 0x133c4c6842906a2 0x344020800d0e36 0x2ac06c80db01aa)) (q (w 0xa8468f42f7823a 0x3d469588d88647 0x1fcc6fc8070878b 0x16242c18bd5078a) (w 0xde460488510846 0xbdc20f898d0bbe 0x1ac00680d101b2 0x13d217bc11d0156)))) (q (q (q (w 0x1c0c26784ed062e 0x10a44c680d70e36 0xda41398382862f 0xf1418b8850878b) (w 0x26342148ce300e2 0x1042678b57001a 0xc5e17b811d0156 0x2b1429e87131ba9)) (q (w 0x171c39483eb09d6 0x3bc03883c511a2 0x133c4c6841f162a 0xbdc18b800d0e06) (w 0x13a217bc06b0082 0x133c1de82fb1d8e 0x29441643178e06 0x56c41b40a5911a))) (q (q (w 0x3bc0a580a50772 0x36c3b8831701a2 0xc744cd809d01aa 0x27602483ff001a) (w 0xf0c1778aab112d 0x93c12c80a50f66 0x34cc34386b304c6 0x114432a8df9113a)) (q (w 0x227c42685630fe6 0x52c42440a58e36 0xa8468f886082b7 0x8bc42b801b0786) (w 0x42c03f808502b6 0xee4172886f00e2 0x274077800d014a 0x36c3bb80d901a2))))) (q (q (q (q (w 0x2961ff80d50092 0x18b434982770d85 0x1c6c05284f482b7 0xbdc0208b15099e) (w 0xa52052c0ab023a 0x146c56d8295802e 0x3ae075888d0b12 0x1ac435c88131535)) (q (w 0xf0c1d083ed0ede 0x307449d851f01d6 0x11443f9889d0caa 0x12407783ff109a) (w 0x13b427584490a7a 0x3444f8703014a 0x133c38d84f5013a 0x2ac17b8041162a))) (q (q (w 0x3c40a3811d00d6 0x3ae17b8041162a 0xc5e1728a4f1215 0x22c28d82e50225) (w 0x160c0708be2878b 0x108c117834d043e 0xa3c169836d0fe6 0x1c41ff80f10146)) (q (w 0x13ac29e831705ca 0xf1442b80ef099e 0x1c4c49b40a381de 0xb4c59b8d1f13f6) (w 0x1b9c147872905ca 0x954078877702ba 0xe7c1d0893b0a46 0x28c1f583c3077a)))) (q (q (q (w 0x1241dd80ef07fe 0x13b427584490a7a 0x347c48140a3899e 0xf143f283c905ca) (w 0xabc17d80290ee2 0xc6c2a1828f0526 0xffc07580a31a6a 0x13d404e804901de)) (q (w 0x4740208b150e36 0x13b4275844900d6 0x2ac17b84cf014a 0x1a2c35b40418e06) (w 0x27614c8d1e80d7 0x28e413862f131d 0x77a052c1a505a1 0x5fc5218635134a))) (q (q (w 0x25cc31986c28157 0x384a075c8b7115e 0x28c40d411d8742 0x18a40ed40a3872e) (w 0x5fc6b0415d834e 0x19b438987a0845f 0xfd212accbd0c66 0xe9c73342f7888a)) (q (w 0x201c49c80b70b82 0x218c186895700d2 0x192c32285550e86 0x22cc475864903de) (w 0x24e46518940816f 0x13ec60083bb079a 0x6942f1894083df 0xbee32486470322)))))) (q (q (q (q (q (w 0x328c49c839f0b81 0x1c6c3818c191282 0x226432486470c8a 0xf3a18bc00d0082) (w 0x1e943ee81990bc6 0x3e405b894c8333 0x2f44b7853d0326 0xeec18b81991312)) (q (w 0xbec16a80ef09f6 0x1c6c38184cf0dce 0x191c0f584270c96 0xa6400688990c92) (w 0x15c402088b305be 0x5c407781ee816f 0x262417d879b05aa 0x133c05b80070002))) (q (q (w 0x22640f3871b0e06 0x22cc16f8299001a 0xbec16a40b78082 0x226438d8b1501de) (w 0x2dc0c9c00d0082 0x104459829905be 0x6660738350816f 0x58c0bf8c011271)) (q (w 0xc7457f88ca83cf 0x7ae32586450e86 0x218c49782970845 0x7ac4a680d90af2) (w 0xa3c006889905f6 0x2dc324864b0dce 0x10426787030e36 0xb2416a40b78ae2)))) (q (q (q (w 0x1b9c17d828f062e 0x1c0c32484cf0c96 0x1c6c020800d1132 0x1ac424685a083d7) (w 0x1914106851b1292 0x15e449785710c8e 0x25bc276853d0732 0x1c0c0068899016e)) (q (w 0x1040f58905099e 0x1c6c373828f0326 0x192438184cf0c96 0x3402089c70082) (w 0x1066e185f4801b 0xf205bc36f13f5 0x274a01ec5d1071e 0xb440ea81938426))) (q (q (w 0x12c41d7841483d7 0xa5e2b88b3e83df 0x17ca164c17b14d5 0x18cc2e742fb8d2e) (w 0x19ec0ff43178cda 0x18bc1ed8b268743 0xf166d685ce877b 0xf3e07387fb057d)) (q (w 0x36b21f3c54919e1 0xfb62e985cf0072 0x38721f7c22303fd 0x197471f44118e12) (w 0x156c2b08018883f 0x1ae423786b28847 0x10a634f89f4884f 0x111633783ad0ba1))))) (q (q (q (q (w 0x57e2ad842302bd 0x1fe418f869b01d5 0x3ae35487350672 0x11462ac855f03d1) (w 0x106420e847907d1 0x11be068852488db 0x18d40c083b10ba1 0xa60148888894b)) (q (w 0x3662276cac90725 0x23b433344fb85c2 0x148e6a28edc8a3f 0x37aa292c94b0b31) (w 0x175a1e4c3cd0792 0xf36168829f1556 0x5ca2a1c6351aa1 0x151615982b50632))) (q (q (w 0x154e13a826903fd 0x1c4c65e86f1062d 0x1fe418f869c8b2b 0x12dc4ff43398672) (w 0x2b9c12a872b095a 0xaba12accbd0b2a 0x30e38888890186 0x178221ec5650879)) (q (w 0x350c1b245958dc6 0x169e35f894e8b2f 0x1ca43b184871499 0x4761c4811c8b63) (w 0x16de16889ed15c1 0x23e22dcc23d05ad 0x374c46a41f783ee 0x1c7460c45bb855e)))) (q (q (q (w 0x171e11e86a68b83 0x274a2e5c67506c9 0x177666885db8cea 0x39122efc2170315) (w 0x8c42fb46538102 0x17343e985d28cc7 0x172c36146658e26 0x172e4be869319a2)) (q (w 0x19a61d881890ba5 0x13ac29280050fbd 0x1496381871b099e 0xeb44ff84a90d95) (w 0x173c2e6872b04de 0x224c30c892a8d1b 0x1b3e5958ccc8d3b 0x219a39dcb671119))) (q (q (w 0x7723a4c84d0c3e 0x1bc43464757934a 0x19b43898b0d0fd2 0x1d6e2fd85ca8d1b) (w 0x6400983910cc9 0x29342d8852d002e 0x25e44cc84610b2e 0x1d6c36787130b66)) (q (w 0x1a8453946658bf6 0x1b3c2cb88550edf 0x24aa332c6650eb6 0x17ca3b8c9330c22) (w 0x9bc4d947778d42 0x19b4586833310aa 0x17ec5a1861f128a 0x1864442477f8e52)))))))) (q (q (q (q (q (q (q (w 0x187c4424781915e 0x200c3674783916e 0x199633282e90eb6 0x80c332877f112d) (w 0x187c4a24665801a 0x604293475b912e 0x1a3444a45278762 0x17ec101888d113a)) (q (w 0x183430285ff001a 0x2632346c665001a 0x1dfe332800d0c1a 0x9bc19f89b51129) (w 0x342ff860d0bf6 0x22c0ce8756867f 0x215419f8909113a 0x181430685fb0666))) (q (q (w 0x1994346877f001a 0x14f43788a128667 0x1c4c33682b9161a 0xccc305800c8573) (w 0xd943b743338cca 0x1eb219fc8550686 0x165c5264665897a 0x4c00b881a8d1b)) (q (w 0x181449b47578032 0x1a545ea476f927a 0x303458686c30e56 0x320c2e682170422) (w 0x1c4c33685b30b9e 0x183446388cf1192 0x17ec0d886190c3e 0x116c39e8ae68eff)))) (q (q (q (w 0x17340c083b508a6 0x19b438985b3062e 0x182c46788c71192 0x17ec1f5861d0c2e) (w 0x22d218bc77f110e 0x1dfc443808b131a 0xccc0068317117e 0xce619c843c8e7b)) (q (w 0x14f419c8a1b10a1 0x231c0b0866d161a 0x133c39e88c90bfe 0x22842fd87030e6a) (w 0x34394877f110e 0x56a0b0c6a90666 0x56e3498d330cea 0xce60ff8a470eed))) (q (q (w 0x2f5439ec3ad1409 0xce415186fd09ba 0x149c40f82c91a4a 0x232438985430b66) (w 0x233c3088605118e 0xc5c45f872902c2 0x342fd877f110e 0x1a4c69941618666)) (q (w 0x17fc46483179896 0x149e0b08333001a 0x2f5434b84a90d81 0x2c343f4872b03fe) (w 0xff433144a98cda 0x219434b86c10d86 0x30c42e683ad0952 0x183445f88c90b66))))) (q (q (q (q (w 0x19b438a85fb0c46 0x300c204855687fb 0x9ac45f86c30d96 0x232443283370c16) (w 0x173c37885b3161a 0xff4443817f008e 0x17ec29388c70cda 0x58438a8333001a)) (q (w 0x291c35185f287fb 0x1cac3968bd503fe 0x1c0c2f687548953 0x12a438a822f0732) (w 0x16cc0bf8a0714d6 0x8bc19b8338845f 0x23240bf85b314d6 0x18443028887118e))) (q (q (w 0x5841fe88cf0c3e 0xccc00685fb099e 0x8be0bd89de82c3 0x348a03bc0770779) (w 0x8c436143338d2a 0xd3434d8d32877b 0x180c60b43fd8ff2 0xef611e83bc8953)) (q (w 0x149e64182110b9d 0x150e395855d0eb1 0x1fe22abc62519e5 0x17b61a68d330d42) (w 0xe82301c6a714e5 0x15943a843a18e5a 0xe8427e46638cf2 0x180a1d0c7f90eaa)))) (q (q (q (w 0xbfc1a746038b62 0xd3e394897916ca 0x1fe40ff867f09f9 0x1cb60318a488e57) (w 0x2b3a1d0c5630741 0x1a2409347778d42 0x12d404b8466824f 0x1dfe33c83ad0aca)) (q (w 0x29a23c4c1650561 0x14dc08d478d81ca 0x33429c84de8a6f 0x33614f8a110616) (w 0x2aca185c063037d 0x162c63645398a2a 0x1e4614c8e0e8f1f 0x111204ec2dd0139))) (q (q (w 0xb9462844458c62 0x1e5e1728d168f27 0x6623cdc61f18e9 0x1c5c334419985d6) (w 0xcce31583328cd3 0x27da331c7130cc5 0x81c615438d871a 0x1e761ff8cda840f)) (q (w 0x3082387c70f17c1 0xe245f2479f8e3a 0x1e9e30d8e608f4b 0x38c23bec3ff0ef9) (w 0x1c2c54547a98716 0x140638685008f5b 0x2aa3d8c7011511 0x1c1c71040ab85ce)))))) (q (q (q (q (q (w 0x1efe3858cb28f73 0xe82251c70b0945 0x1c2468e43a18e26 0x1f1e3848c7c8f83) (w 0x2b323e6c7111469 0x1c2c706471d8e3a 0xe261c48a008fa3 0x107a10cc2dd0431)) (q (w 0xe2c1e4441f8c8a 0x49e32381268793 0x17123e9c6ff0e89 0x1c0406045c58e1a) (w 0x41e08281068183 0x1e7a3eac71117fd 0x1143d4479f8c02 0x1f6617089e28f53))) (q (q (w 0x1f423eec2e306f1 0xd2c07547d1864e 0x30630880c081d7 0x2b0a1a5c39f1779) (w 0x1bd416c47df873e 0xfa402c80708fd3 0x12f408b88b513ca 0x1d623f6c5c90116)) (q (w 0x1e8629e83990f42 0x3034360869710c9 0x17340c483b5096e 0x1c5431285b30aae) (w 0x2f4c4cc46978cda 0x4545d984148fe3 0x17e465a8a2c9007 0x6ac350862705b2)))) (q (q (q (w 0x16cc06681ff0eee 0x14b43b3485593a6 0x85436185690466 0x35dc65e866d0c62) (w 0x1ca458688650d36 0x8ce14f8854842b 0x225a437c8f11119 0x21ee5a188950bfe)) (q (w 0x133c4e687a109d5 0x1e86381800d0bf6 0x2236449860d1259 0x225e302860d1139) (w 0x1ca43bb886510a9 0x16cc61882990e2a 0x1b3c44b875b10ab 0x187c499489b8bf6))) (q (q (w 0x185c44a489d9126 0x1cea46cc8f110de 0x225239dcb6719de 0x1b0244ac6170c46) (w 0x2c3425e88650d36 0x8563368729042a 0x27fa119c23303fd 0x19ec53585cd0a86)) (q (w 0x16cc38987f90466 0x232119c7770e52 0x150e63d85830ab2 0x160c2ac834f1499) (w 0x22742a1861f052a 0x349411987491502 0x1cf40b0837109e2 0x1c4c2fd873b0b66))))) (q (q (q (q (w 0x1e0c44b875b0d9e 0x187c4a44233801a 0x5543ce434f9132 0x13ac29280270172) (w 0x1bac4fd853d09d2 0x12474e85f10472 0x13e427a838b0776 0x17ec381871b099e)) (q (w 0x225443785d902c2 0x34a42b8869319a2 0x8e6006887b0e52 0x160c61c86190529) (w 0x37a411c869d0b92 0x17ec39486931a52 0x3444a886f10f6 0x17ec2938b7a8473))) (q (q (w 0x16cc3368713001a 0xef417d438b8472 0x19b42d982b910ca 0x17ec38184cf0716) (w 0x1e9215cc239001a 0x166405c80490886 0xcac2b884f909ea 0x13ac27480270732)) (q (w 0x22341f58d590a7a 0x1c6c26782b91702 0x8e42da8703001a 0x2e637c82d28093) (w 0x1a640ba860d0529 0x356436085590abe 0x19b42fd8b81097a 0xe2c10a86968573)))) (q (q (q (w 0x8e400685fb0572 0x226c11980498092 0x126006804909e2 0x85618f8a290671) (w 0x32a2119c3bb1495 0x34a42b884f50776 0x17ec38d84cf0e52 0x22c211cc049001a)) (q (w 0x24b215cc8af0bfe 0xc7e00685ff029e 0x24aa195c2e500e1 0x58411c831f029e) (w 0xe2e4d0892c863f 0x15c427c80ef0655 0x12f44f289d316c6 0x185c2ff89030887))) (q (q (w 0x342fd871b099e 0x110c48045258092 0x133c29289370c16 0x3402485fb0e36) (w 0x356218fc31f0472 0x1c0c26784e90a7a 0x14960a781608887 0x2172293c08b13bd)) (q (w 0x26641fe853d1436 0x1c0c26785251ab2 0x149618f866d0e26 0xb945ca822f0655) (w 0x3ac0aa884e845f 0x58429288ad1332 0xc7c33687130b6a 0x17240ba40eb8092))))))) (q (q (q (q (q (q (w 0x14966ac85590abe 0x133c34bc7290fa9 0x1cf618f866d0e26 0x356476682e50fd9) (w 0x1494305873d01b2 0xc7c00685fb09e2 0x3ac2c882390092 0x19b438986968a4b)) (q (w 0x95434c84508d2f 0x1994360826b0742 0x22c430588a7097a 0x19b411c80eb0a4a) (w 0xdc400685fb063e 0x110a075c04902c2 0x3ac0bf80470732 0x7fa023c049063e))) (q (q (w 0x3ae38a8865179e 0x58630b85ff1205 0x584480860b126d 0x64009839682c3) (w 0x2e243b74239802e 0x217c308886684ab 0x292c1cc882a863f 0xe8600685fb139a)) (q (w 0xb4437c829f0671 0x84419cc1a513a6 0x69417281db03ba 0x2e1404582550bf6) (w 0x110e0238049001a 0xeec38d84cf1b2d 0x149622180491946 0x33ea332c3bb1b2d)))) (q (q (q (w 0x19ec19580ef0af2 0x4061830d0f42 0x25144aa83890006 0x3469687131292) (w 0x14fc4e684490092 0xffc38184cf09d6 0x602384430b6a 0x2c5407782c100e1)) (q (w 0x430288610af2 0x3422187130e52 0x152429e804905ca 0x638184cf09d6) (w 0x30e45b86051161 0x11c00685250002 0x342fd83388003 0x342fd85b30592))) (q (q (w 0xb0602482e50886 0x15e467182e50e4d 0x124278800101a2 0x24b430289328003) (w 0x11c00682c10002 0x129c25885428003 0x242428d808b083a 0x422180490bf6)) (q (w 0xb044e683991a5a 0x293a292c00d008e 0x146c04583a101de 0x1494302890305ca) (w 0xb0469680010092 0x240a1d0c00d008e 0x34423786050a0a 0x341608d2d0742))))) (q (q (q (q (w 0x402380490362 0x6742f582d08003 0x5fc2e8874f01d6 0x1a41a482dd0532) (w 0x17ec38184cf14da 0x3400084430092 0x1242218001067a 0x242430289028003)) (q (w 0x1260b585ba808f 0x16c20cdc0430335 0xcfc4bc42c186d2 0x2c649880b0867b) (w 0xe862ac855f11a5 0x170a221c1a50ff9 0x158c42c4207840e 0xe5c1c9898e88df))) (q (q (w 0x274c14f82d88a4b 0x16ee14882b28a87 0x272a2f5c4b911a5 0x135427c472787fa) (w 0x1dac3c380de8e7b 0x3d4191474f87fe 0xd943fb432385ca 0x155e38985568ed7)) (q (w 0xea23b7c30d1739 0xf8a1d4c2af0526 0x22c4f347a18902 0xbb41be47a585da) (w 0x1bec16847d58502 0xa04173837c8fdb 0xd0c1b281ec8fef 0x1ff62c18d2883db)))) (q (q (q (w 0xf0c27b8aed1695 0x11e69680469057 0x1d92214c5890851 0x30fc075486f98ee) (w 0x223651589d281d7 0x1c0425481b30fc5 0x225604384148367 0x1f2244dc2e30705)) (q (w 0xea447441f183e2 0x2e921d4c16b173a 0x355a3e4c0650746 0x15342cc489d8356) (w 0x1e6c4a444998932 0x17442d9863e8a9b 0xe6432a81630baa 0x19c59286b90382))) (q (q (w 0x25023cdc3eb04c2 0x36fa46ec6470f3e 0x327a475c6450c8e 0x1e7c5a587bb0456) (w 0x114c2e648dd91ba 0x231a476c4c508ae 0x219a47bc8c90bfe 0x229a47cc8610c0a)) (q (w 0x2322483c8b10c16 0x56248bc8cf0c0a 0xb74727493b83a2 0xb9419c494b834a) (w 0x1f5c2df81c092af 0x259624d825f174a 0x17bc4b7c4830d4d 0x1bcc3f48513047a)))))) (q (q (q (q (q (w 0x31e23f4c7650ece 0x7524b9c613073e 0x5f41e78269151a 0x9a61758085011e) (w 0x248a4bac5330acd 0x25044a489051956 0x3f44ca49779132 0x161c28a850a92ff)) (q (w 0x17c451481fe9313 0x1bc4397873118ba 0xda4349897d0ec6 0x24144398938931f) (w 0x25241a7861d0c22 0x265e2fd898f069f 0x262655d86f31311 0x268654e85471229))) (q (q (w 0xcfc1c049a9929a 0xf5c4c4892f1352 0x265c5dc824506d2 0x2f9a4c4c9231292) (w 0x161c5d58381061a 0x26c61b4849b125e 0x9144d889891209 0x265c4a48bb911d6)) (q (w 0x24124c4c9231282 0x2e6c61988990c46 0x24521a7c34f0d26 0x1f9a4cbcc47073e) (w 0x265c49c811f0596 0xc8448288b310c6 0x2f9c4e98c350f7e 0x27d43b386f1129a)))) (q (q (q (w 0x191435486931a52 0x1f9e2c389410c96 0x79e0f382dd03ad 0x253416489d31499) (w 0x18a40f388b30f7e 0x161c32586450b66 0x1f9c2a641e7834a 0x153418b89a88593)) (q (w 0x232c44c82c9125e 0x248c4a08b4d013a 0xc5e0a7892e85bb 0xb2649188cb0592) (w 0x189449c816b1801 0x25041648989131e 0x15361cf85c48593 0x3f416e87031229))) (q (q (w 0x248c4a08939069e 0x9140f3892e8b8b 0x232c5ef8bb90936 0x21cc08f8989120a) (w 0xb2444c81a51732 0xd3c2e288b30e0a 0x248c4a089390b66 0xf5c28a802a823f)) (q (w 0x123448a839f120a 0xe644a087e711d6 0x18b44c7402b988e 0x250408f87011312) (w 0xae380802a83cf 0x210c1eb808912bd 0x123424d84a1120a 0x25340ad894911d6))))) (q (q (q (q (w 0x232c015892f0f7e 0x2264623839903ce 0x248c32586450592 0xae4a0811f0e02) (w 0x184430c861712ed 0x3f416e415b823e 0x1c040ad802b1166 0x17a2015c923023e)) (q (w 0x191c28681910e32 0x161c6d883bb0c92 0x56e3068bcc823f 0x26820f3c4ff13b1) (w 0x151c3e942c98dfe 0x5c009880685bb 0x362437689fb0abe 0x29343948df3167a))) (q (q (w 0x2934241836f0b0e 0xd3e590858713ea 0x17841dd8db1062d 0x271c465860d0e32) (w 0xc5e324864705c6 0x13fe0a787dd1195 0x13fc4978517069d 0x145c08f434f81fa)) (q (w 0xb24497411f81fa 0xc5c1a7894d023e 0x2d7a015c9230056 0x1bb4285411f8d2a) (w 0xc5e4f884ea8593 0x37921a7c6550f7d 0x3f416c44ff8c42 0x17a622586668b8b)))) (q (q (q (w 0x191e32b86150d65 0x2222324cd4b07c9 0x2742325c0d90636 0x342445747d385c2) (w 0x16c16c47e79476 0xd0e1a184fc9087 0x218e45480011155 0x2072439c5830e49)) (q (w 0xe7c61248898002 0xeec3438b189133 0x318400088d291d7 0x142c37b85f8920b) (w 0x11e400b83e49293 0xe4c1ca8b00929b 0x25de2c28d4892bf 0x1d1e3a386cd0e95))) (q (q (w 0x1d2e34f83dd0be1 0x1e8675a87a10ecd 0x293204fc489013d 0x21c45344898b0e) (w 0x16c35a4989905e 0xb8c4d649979d6a 0x1e2619287889343 0x74e3a381d30e81)) (q (w 0x26a639d83ad0d9d 0x26b6460800d1185 0x19aa3cdc49f0f35 0x2baa4d8c7b51022) (w 0x84c0ff8a2f0602 0xda435e838306fe 0x1af614f826e8603 0x26ce3918721083d))))))))) (q (q (q (q (q (q (q (q (w 0x26d65118bb709ed 0x17424dcc39d1355 0xacc0b186df069e 0x14924ddc31d055e) (w 0x6940ed879300fe 0x243a4dec32305ca 0x1bfc6b849c78002 0x16342c581e893a3)) (q (w 0x278e18e837693bf 0x16a22abc66d0aad 0x112417b49e58a2e 0x279e006881c85ef) (w 0xfd24f4c58713e9 0x390a4f8cc9d077e 0x1ca458649f7804e 0x194606a865093ff))) (q (q (w 0x1662500c4d309d5 0xf942894a058286 0x282623c83e4940f 0x1662507c6d109d5) (w 0x161c4f2457b8af6 0x284e30e89e693cb 0x25761cd865d12b9 0x151c50cc6ff14a1)) (q (w 0x15543688aa49443 0x283e3818a0e9453 0x28d632b839f14a5 0xe541c985170a15) (w 0x53c6f34a3b8b0e 0x10bc21a843b1476 0xa6438a8c3c949f 0x25762a8895c94a3)))) (q (q (q (w 0x225252bc5470b31 0x12843ab88350a32 0xe4421d848d0936 0x225621784350726) (w 0x20545df80d111a9 0x195440587130c3e 0x34e406b888b12f2 0x148439489b7068a)) (q (w 0x14f42a385491042 0x293c5ea86a90b32 0x161c6f388950ae2 0x207421d842f086a) (w 0x148407e85128a43 0x279a290c3950726 0x10d42908c610c3e 0x28a44ac43b085e))) (q (q (w 0x202c1c9800d0c0a 0x1484630881d112a 0x28e21a842f0876 0x209c61c84711015) (w 0x10ec30386130c42 0x28c21784350722 0x202e38487408c0f 0x17e42f881a50c81)) (q (w 0x318450980a2912b 0x10ec21a842f0a42 0x23562c08d4a8147 0x1cbc39882150be1) (w 0x34a4349862d0de2 0x104c6d387fe842b 0x1b743668a328e63 0xb6c02b8b4c8d9b))))) (q (q (q (q (w 0x3a441240578532 0x3e419649b781c6 0x3d407c8824865b 0x284e2aa8cf493cf) (w 0x28ce03c806d1049 0x2966039807f1049 0x29a669a80d913b5 0x6d43eb868f1675)) (q (w 0x20643ca8a5d02e2 0x1ed43ba89ab0e72 0xbd4001800b17a2 0x1c2453b82b68007) (w 0x5c653b8b9c8017 0x6d6386864d09d1 0x2b208fc3dd023d 0xcc215bc0b508fe))) (q (q (w 0x97c4f1426d84da 0x193636f8aa285eb 0x1e56748829f03fd 0x1ed624184870a21) (w 0x4a240cc3dd155d 0x46a064c0c50192 0x4843a34a5d8a66 0xc0c099412183a6)) (q (w 0xb8c5d041d38256 0x29ae2c08d888607 0x29b6173828103ad 0x129420e84b113f9) (w 0x18cc36549fd8762 0xf4c0094a778cde 0x11540f449c5938a 0x7a2540c52d08f6)))) (q (q (q (w 0x34aa542c4b9095e 0x282543c4310ac2 0x2ab43b142438486 0x3ec07b888a9513) (w 0x2e9403183d09517 0x188624d862114be 0x2a3e25684b703d1 0x16942d585811509)) (q (w 0x25dc2b081e88b03 0x16922c0c5810ab6 0x57e56f8dc902be 0xdf24bbc5471151) (w 0x1b344054a918d7a 0x202e0a4884e8d9b 0x9b6406826d1249 0x183445885fb131d))) (q (q (w 0x27944564925801a 0xa7c137889a9537 0xb8c1b480fd05a6 0x249649288ab153b) (w 0x213a54fc4b3198d 0x19bc3de4aa182a2 0x32b46b683e49547 0x90e2458242954f)) (q (w 0x122e48384bd0185 0x2aae453861d116d 0x22a2556c4bf0986 0x2ac64558aaf801a) (w 0x2a044fa4ab38a2e 0x15744054abd88fa 0x1144456845503d2 0x2e6c4424451957a)))))) (q (q (q (q (q (w 0x13144838b8d0c46 0x14646654abd914e 0x328c75a8782957f 0x28b435d84a49583) (w 0x1834442820f045e 0x17ec56088b10186 0x101e2018407081e 0x2e0c15c8ca90f01)) (q (w 0x100e2fd8403080e 0x1e0404582e51169 0x132a203cb830572 0xc8c4ab85251a82) (w 0x3a2a207cb9b034a 0xf6c2078783131e 0x101c45685fb1582 0x11b2207c455157a))) (q (q (w 0x22c117800f0762 0x22c4061860d110a 0x2afc2018407081e 0x11542fd8a81157a) (w 0x159c21b85310a5e 0xf8a117c45108aa 0x2a82201ceb5132e 0x115425381e90ab6)) (q (w 0x101e1178aad105e 0x18744428215116d 0x2a0420388a70c46 0xd5a10ac22f0916) (w 0x38541c182ff041e 0x221414086d3070a 0x22dc547855b1142 0x229c5c686230c3a)))) (q (q (q (w 0x8bc2cf845108aa 0x3b41a84357842a 0x22c36989fd1c6e 0x1e0c5c1855b0c3e) (w 0x129c25e81e9116e 0x114422a821506ae 0x856117859f0bf6 0x8be253853903d1)) (q (w 0x159c29785190a15 0x34455822f07ae 0x114422a8a811152 0x10dc2b34357842a) (w 0x22aa203c4c5070b 0x14bc454800d1996 0x85422a8a8103d2 0x2c5c457440f8b3e))) (q (q (w 0x2bc435c81910b7e 0x98403381bf0382 0x26e2245c8b7110a 0x1c84391825104b6) (w 0x195c3d886b90db6 0x16cc31485f084a3 0x22cc4518251115e 0x11e423e8469091a)) (q (w 0x20bc24584af105e 0x103c23e8479095e 0x22dc10a853d091a 0xd5c45384511172) (w 0xd5c2288455080e 0x96e2988d2884a3 0xd5e1288a81151e 0x11541ab825b0acd))))) (q (q (q (q (w 0x946540825108a2 0x12f4417814d1159 0x11e4642425b8982 0x11544e2825b0a62) (w 0x7a212dc2511502 0x96c22a84a7195a 0x12ac0f443578a32 0x22b40a6882f195a)) (q (w 0x115428c825b06ae 0x203449286d284b7 0x3a2c14283711152 0xe1426342859016) (w 0x114422a8591050a 0x31ac6e8428584b6 0xd5c5048cac86af 0x57c547825b06af))) (q (q (w 0xa144568a810b3e 0x156c1ab415f84a2 0xa16128825b1502 0x11f41abc96712c1) (w 0x2a0414281e9129a 0x101c128825b08aa 0x114412d815f08aa 0x9442cf840684a3)) (q (w 0x114422a825b02be 0xd5a0afc2151562 0x22b210ac47d08f2 0x2eb42e74251829e) (w 0xa16013838884b7 0x13aa203c5970b61 0x2282142c4e9050a 0xb34289440f8fba)))) (q (q (q (w 0x160441742cd8df6 0x51c0a588ad109e 0x321a228c863029e 0x20466a448b8b0e) (w 0x218c28c8450894b 0x12ae07e8ce688a3 0x27d2207c451081d 0x131e34c84518b1a)) (q (w 0x47a265c39b14dd 0x1141e8411f8c4a 0x16921e8c3f507f6 0xb520afc5a902be) (w 0xa12292c2a101fe 0x57a142c4cf0ae6 0xcc41bd452f8b0e 0x16063978c848a63))) (q (q (w 0x1d944fd824113e9 0x39454346d38e52 0x61420047818022 0x202e16f8a9301c6) (w 0xd601a845f0769 0x117e45380e710ad 0xe7c32b8a0d0fbd 0x1da437a82d0929b)) (q (w 0x3e407a881c92cf 0x28c436f87889373 0x32d416c49fb8e16 0x18b40d285d70bee) (w 0x158425c85aa941b 0x23762ec88dc94df 0x12061f1848118e5 0x2a061af835d0ee9))))))) (q (q (q (q (q (q (w 0x1cca550c3db1cf1 0x274c066473389ba 0x2b3c12082d8955b 0xbfc55642418356) (w 0x1c5c14c85b305b2 0x32c26d86f303ea 0xbfc16582c2955b 0xccc00c4abd8532)) (q (w 0x173c22e83b50d06 0x14d419b82bb0ba6 0x4438b85b3019a 0x32c26d86f303ea) (w 0x2af455640cb89ba 0x14c38b80c70196 0x7e438b85b30532 0x1cbc00c405383ea))) (q (q (w 0x31c1f686fd1a4a 0x173c22e821d058e 0x6ac0ff81850ba6 0x14c38b82990b66) (w 0xb643ae86fc8197 0x1c5c14c80c5018e 0x3162d980cb0be6 0x6142e7821d058d)) (q (w 0x1ddc0ff40c78e2e 0x16cc02980c5018e 0x137c18240538532 0x19c421b82c703fe) (w 0x19a42e783e307da 0x31638b800f0312 0xb1c341833703fd 0x173c1f683b3018e)))) (q (q (q (w 0x62433480c50ba6 0x17c456781ad0726 0x1c5c14c85b30be6 0x2a841da40c580a6) (w 0x1ffc2e781891876 0x1bf426f84310d06 0x1c5c14c85b3145e 0x314349885500a6)) (q (w 0xfb455083908197 0x61406385d30072 0x14c38b82990b66 0xf8a065c0cb018f) (w 0x17d402c83930cd2 0x32c0d586a30482 0x31402982990b66 0x32e38b8cec818b))) (q (q (w 0x39e2066c0a31045 0x1a54341424187c2 0xb1c2e78013066e 0xe4401c8c3b0766) (w 0x208a15dc7170b66 0x174c0c485210d26 0x31c0ff8a390576 0xa642fa85f10356)) (q (w 0x31412080530e2e 0x1d3434142bb8b66 0x7fc37e81ab05f6 0xb1c0098a3909b2) (w 0x174c2e783ed0766 0xa6406383930312 0x16cc12080530e2e 0x31415d83dd07ae))))) (q (q (q (q (w 0x31625c80b280a7 0x2f1a063c00d124d 0x1c5c1b28801030a 0xaee07c8b2c8313) (w 0x332182c0f51015 0xa643c882df0576 0x14e18280530c4a 0xc1614c8a651105)) (q (w 0xc84507433385be 0xf8e5a08b60866f 0x13762fc875f05b1 0x1e4a26fc14b1079) (w 0x1486314832b02f6 0xf7e0d683df1a75 0x20fa2fcc39f1339 0xb5c0ee8683853e))) (q (q (w 0x26f4172808b1a3e 0x18ac20c46958c5e 0x1a8e1c98391019a 0xd0a34ac1a50d29) (w 0xec2ab43438cfe 0x23201dc66d0f7a 0x136c445408d8ac6 0x8fc04f4557998a)) (q (w 0x1bf644b875a813f 0x1f4a3a6c0fd13cd 0x7d452a475b86ce 0x1ef639788728ebb) (w 0x23523e9c70b1c81 0x18c454f480b89b2 0x8562c682149047 0x39320c4c3670311)))) (q (q (q (w 0x159439548558e12 0x21ce30b8cc28e57 0x17aa44bc70d1131 0x19144d844af895e) (w 0x1e2638587888bd7 0xc0a44cc011150d 0x12c4117430381f2 0xd5e2c68356845f)) (q (w 0x28d23e4c61b0f91 0x1c2c12448d58c22 0x6d61cf81b48493 0x5c23d0c9970f41) (w 0x20c4fe41718e0e 0x259630d89649363 0x2823cdc1b10f35 0x8d605a80af046a))) (q (q (w 0x279e485860b128d 0x27f64a385ff127d 0xd8c1b289a51b55 0x308a1b1c1a51296) (w 0x2a40764a0f897a 0x2e0c5ab831e81db 0x3b44d880e5170e 0x22c1768e37022a)) (q (w 0x342fd84cf0002 0x8cc20c40ed8a36 0x45400685fb0072 0xe628d811301de) (w 0x33456980590be9 0x17ec0898e370072 0x1bf436785b30a36 0x254201cc00d01da)))))) (q (q (q (q (q (w 0x1d224d8c89f0c3e 0x26c408780e116ae 0x20403a80cd01ea 0x1e0c28d84cf0072) (w 0xb8c006800101da 0x1b3c02986fc8073 0x1dc06640ed801a 0xd440558e3704aa)) (q (w 0xba470080ed0116 0xe6006851b0072 0x221a03bc605128d 0x26ea076c8cf0c3e) (w 0x14c3c149bb9cb2 0x28e600686cf0dfa 0x1c0c00685fb1375 0x92432a8d789377))) (q (q (w 0xc741cc84e70946 0x74c10b813294ab 0x37e40e94217880a 0x2dfc0864405871e) (w 0x6406644098812 0x168c69289430b06 0x17444d483b10812 0x13a429e8217080a)) (q (w 0x1d244dd80d114aa 0x146c51c82a516ae 0x1bf44d885b301da 0x342fd84cf0d9e) (w 0x3b638180010072 0x1dc4a842178a0a 0x30c12a89bb00ef 0xe6420c83db122e)))) (q (q (q (w 0x38407289cd019a 0x17ec0cc821701a2 0x146c0008039001a 0x5020ccc0ed0116) (w 0x2d5c58580c301a2 0x133c00688f900ee 0x5060cc80ed0002 0xd441dc8399020d)) (q (w 0x2c2c2aa80d109d2 0x1c0c00685fb099e 0x181a083c0ed0e36 0x5fc436866902ba) (w 0x213c433815d85d6 0x85e2d9808b0bf6 0x41c45c815d12a1 0x342fd8001042e))) (q (q (w 0x16cc0cc80ed0116 0x58c4de415d8282 0x21a447780d9055e 0x27041a8421791a2) (w 0x1f4442889bb01a2 0x342fd815d042e 0x3b40d880010072 0xc7a01cc1410332)) (q (w 0x66401c8b87020e 0x29b201cc001001a 0x32c0bf8a43148e 0xeb455140ed8b66) (w 0x215464d8c68820f 0x133c21085411336 0xe4c75a41418e06 0x57600c80170026))))) (q (q (q (q (w 0x371a0ccc72f0ff9 0x9dc682421793a6 0xe6475442eb8ce2 0x14f427a84e90776) (w 0x133c21289a70ae2 0xc7e01c87030e36 0x273407780d10771 0x8341dd83991496)) (q (w 0x31a208bc039022e 0x150442a81410b7a 0x21ea0a0c703001a 0x45e006831f022e) (w 0x83649f8619113d 0x11841dd8cbb0b41 0x1a4c40286c110a6 0x133c000871b0a36))) (q (q (w 0xe425e800d0bf6 0x17ca01cc117063e 0x45e3788a2f0462 0x1d5c0ae86171871) (w 0x66451584ad096e 0x1d920aec5fb0d26 0x160c0ec81df0596 0xed400980310e5e)) (q (w 0x5ec36584ad096e 0x58413b8671041e 0xc62fd815d1702 0xa0c464814b1081) (w 0x5d425b8a770502 0x23620aecb8102c2 0x5d63498a0d0f42 0xa0c45f814b106d)))) (q (q (q (w 0x1d5c25b8a770502 0x2e040b0815d0c16 0x274c2c4858302ea 0xe401884f10756) (w 0x182c4304031801a 0x164290415d90ae 0x5d62d98ca30886 0x11a107c0130199)) (q (w 0xc439d8b8502ea 0xe400685fb09e2 0x11c40bf83c48063 0x229a01cc5b30e2e) (w 0x14c442417580a6 0x36a20bac1750c46 0x24b2118c393072a 0x2442165c92b1752))) (q (q (w 0xd4648f831f8002 0xee604d867708cd 0x7d40fc86a71459 0x5407f8a06878b) (w 0xb6c1b282d0880b 0x230401888c28813 0x189c1d885d28843 0x16cc31389928887)) (q (w 0x9c6261827088e3 0x1ac2282c0011225 0x141449045218bd6 0xa7c19481fe8a0b) (w 0x8b42f343298df2 0x8542d4422d8452 0x168632482c88a83 0x3892231c4630169)))))))) (q (q (q (q (q (q (q (w 0x26940eb45a38c36 0xb9e173817f1486 0x16f601880fd1251 0x1c2303c51918fd) (w 0x73c3c987970422 0x149c03b41cf9042 0x1de2fd89bd13ce 0x5ec0e7832313f9)) (q (w 0x1de2fd807702f2 0x255c0778cfb128d 0x24d42bc80770656 0xb9400685fb0062) (w 0x73e0c081de80ef 0x3ad2191cb5913d9 0x18344a3832b8cca 0x1dc44f89b1041a))) (q (q (w 0x24d4267871b001a 0x359414540778062 0xe0c1bf82131512 0x18ac1f4420d86d2) (w 0x1e403688208a4f 0x24a403b891a80db 0x3a407184ec8c37 0x53c46846498532)) (q (w 0x1344269811c8ccb 0x3692334c4ef09d6 0xb5239dc0fb0a32 0x2d3433247498532) (w 0x246c03b892901fa 0x1e4e07b8c968ccb 0x16f448d47978a2e 0xb7c32483048b7b)))) (q (q (q (w 0x16f459e8b210dda 0x24a433289350a2e 0x30922dec91b00ee 0xe32332c7010bfe) (w 0xe7c27787df089e 0x87c23286848f43 0x166414b86b6843f 0x22ac01888a8852f)) (q (w 0x1f7e0af88ac88cb 0xbe23fec7dd1171 0x49c17986e70006 0x188438c85af0d16) (w 0x1de43ed83e7017a 0x1e8421587e5071a 0xe7c52f8bc108e6 0x18c32c865b1152))) (q (q (w 0x25943e487d71ade 0x185445188b30936 0x13c4380840f114e 0xe12f88b910c6) (w 0x18c08680d10f41 0x218a032c05f00ca 0x1f9a05ec8b91b62 0x17c032810d01a2)) (q (w 0xeec1fa88730922 0xe7c55980fd017a 0x229c30a85b51166 0x22e44318701081e) (w 0x1ff44508003115a 0x2a2c47340039152 0x22b43c685871566 0x229429e8547105e))))) (q (q (q (q (w 0x23541cf85f9061a 0x51c4278ab10cae 0x3462032c0030c2a 0x151c4568587045e) (w 0x252205ecab10a7a 0x1054343805f1b0e 0x18544ce83990c8e 0x14541eb825f0cae)) (q (w 0x2f45588587045e 0x18540018065114e 0x19645888a904a2 0x2aba05ec1211431) (w 0x151c54d41218c2a 0xc09088ab1152 0x26744c48afc845f 0xf5c28c8a9b0942))) (q (q (w 0x185411785f9114e 0x22a400188b10cae 0x1ae424681211156 0x48600186570c2a) (w 0x18545588ab30a5d 0x22b42a380bc845f 0x195c38388b3045e 0x95c125800300ca)) (q (w 0x160c54240658242 0x22a205ec5ab0b4a 0x2acc05e406580ca 0x2f44bb88ac817b) (w 0x2f600186150a7a 0x48632b81b30c8d 0x1c8c09383a51151 0x228c05e87b10e42)))) (q (q (q (w 0x195c2fe81670cca 0xc03281210e0e 0x14bc028856e817b 0x229c3ef8413083a) (w 0x22b4246849f1566 0x20bc1308cd30d72 0x18ec3328399017a 0x185435481b10b6a)) (q (w 0x1942ec80030cae 0x1a2c0ca85e28007 0x2f637685a080cb 0x4861ec80871cb5) (w 0x21520b3c42d0709 0x6ce408842b0cce 0xca2117c1791065 0x16146a642f98dde))) (q (q (w 0x6b4445432987ba 0x18a40bd89bc870b 0x22543af8512871b 0x222c55883e107cf) (w 0xe3434a8aab02f2 0x9d40a5882e8827 0xf84445807f03aa 0x1a5427d88a107ce)) (q (w 0xa845c88413071a 0xb5c4ec82d50df2 0x75220ec071034a 0x21dc41780850aa6) (w 0x104c20e88631172 0x1a54453838d115e 0x22844ec82d700e2 0xa7c15086f909f6)))))) (q (q (q (q (q (w 0x69416a8b91116e 0x18a41c6833880e3 0x218c6b988b8871b 0x91413a882f01fa) (w 0x69445a81d5116e 0xe36038838d115e 0x229c1c6807f1729 0x5e45ca438d80e2)) (q (w 0x1da21c6c071071a 0x7fc6db86a1196a 0x29437a86f9053e 0x1c40d2838d13a6) (w 0xce41178b94814b 0x69403880a50c5e 0x2960d889be80e3 0x1864558407180e2))) (q (q (w 0x2ac2117c071110a 0x2bcc0f443398f06 0x28421c6c6930332 0x39b2209c1ff145e) (w 0x15dc3b482850e3e 0x133c2a384f50ae2 0xe341dd88ad1152 0x349419c86931d6a)) (q (w 0x1c445983eb0c4e 0x22e437f88ab0e36 0x8bc45785b310c6 0xa140ba8ab0850b) (w 0x5d6038822f115e 0x8be61a86f712fd 0x265428c86ed0e61 0x189c2d983d701fa)))) (q (q (q (w 0x22dc00188af0762 0x2214453840f045e 0x2c0c289428580e2 0xce46a789de8673) (w 0x1dac37a86ef030e 0xb8c6738dfd0fea 0x22dc00188af0b66 0x5d407e8071110a)) (q (w 0x17bc2e240039d16 0x2cf437986fb0ed2 0x22b455985871b62 0xa1431180fd0006) (w 0xe038888502ea 0x24947454285985e 0xc1428587115a 0x5d403888851152))) (q (q (w 0xa162c382508007 0x1a4c49288a10ece 0x1c60ba8071110a 0x5d40018a8b0fd1) (w 0x5d4450828500e2 0x1fd4150838480e3 0x5d40018a8b19ce 0x3a2a001c8a900e2)) (q (w 0x7a2038c00306d2 0xca44738a6b0f02 0x51c42780fd0a2e 0x22a401888ab0b0e) (w 0x22b400183691142 0x145c0af400380e2 0x942038c2510b0e 0x1c603888ab0062))))) (q (q (q (q (w 0x57e11282270bcd 0x1d02038c0711151 0x5d62a58599088e 0x52442782e304d9) (w 0x1c4450814d105e 0x1d6c17c82d283d3 0x73e04181ce84a3 0x73c1288a8b08c9)) (q (w 0x17ec48382eb06ca 0x1c4450828105c2 0x22c430688850572 0x7a44568aaf0006) (w 0x1ef45478a9a839f 0x7a445681cf1156 0x155a0e7c0711142 0x3f41818113005a))) (q (q (w 0x1c445082e31566 0x30c55881e9115a 0x832038c003039e 0x14ba054c0a904da) (w 0x7a44568ab10a2a 0x1c400181cf0186 0x1c601188cc8007 0x1602061c66f0d89)) (q (w 0x121402a41cf886e 0x253c35f8c4880ab 0x7a61b482e30706 0x12b43b381930d8d) (w 0x157c63085890d32 0x32f43368b0d0ab2 0x1af457142518e52 0xa142c2e30706)))) (q (q (q (w 0x36468542b99002 0xbae521800285c3 0xbe62ac855f18c1 0x31821c2c449147d) (w 0x32a1c6c5830b12 0x1d92207c5b30c4a 0x152448d441d8e5e 0xcce37683328857)) (q (w 0x111e1fa8ae90d6d 0x11260018053118d 0x13ba232c58b039d 0xc448c44858bd2) (w 0x112c64c44fb924e 0x338439d80cc8a5f 0xba617485191972 0x152e00182990955))) (q (q (w 0x2462055c08b0155 0x15c0014553801a 0x10fc26d8ad080af 0x167401680cd0542) (w 0x155e07e85190e76 0x1c6c07789591231 0xb8c2ab89270af2 0x68c0d686fc8adf)) (q (w 0x28744338653019a 0x155c493800d099e 0x339c3fa82a11232 0x24cc48482e30ade) (w 0x1b3c1b182548adf 0x1e442a982db0bf6 0x3e407a8927019a 0x15bc0018b4d05d2))))))) (q (w 0xb6c00142e99212 0xb8c2ab84fa85b7 0xeaa1b1c90905d2 0xc8c3ca44fb8b0e) (w 0xc8e1b28bdb05ae 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,1474612),(2,15089819494550180372486),(4,617050328923709508),(5,37782326446705681499455508),(6,6980034645),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(20,3136216737647807332357),(21,876630),(22,118759605059717),(24,15100207189),(26,13423386765),(28,70126220964844823924514948),(29,76473561187227784720392392),(30,5111761501465224958596606862622853),(32,70126220951341722898841734),(35,131956832010345),(36,76472675126447617643716628),(41,15504023733),(42,126457260597391),(43,12953116724),(46,64987179143083960426365063),(50,35667481111223211684913193),(52,125906699329705),(53,4169432591649823129647),(54,1134987380178100348),(56,468412297619251205),(59,138546787311701),(62,7969916788280344584325),(70,1139536614907429021),(78,127005741097110),(79,122608365469839),(81,80273342496881),(82,12416524340),(83,563009332753956893),(84,131954348851357),(85,1031434828539928745),(88,7674714831655569309836),(91,1139548161054572735),(92,124807321944214),(93,1135026966690889852),(94,74055192953587822306640072),(96,55617266090229096805867612),(97,72846562326921515114274992),(98,8301958167859664371848),(99,1080981565830135893),(100,846763051743076492),(101,8892375604550803300525),(102,131951194325124),(103,118209647952019),(105,12953493673),(107,12953395357),(117,1139543211641315502),(118,72846340961489029965455529),(131,9003096602489420095689),(139,9261337509272361509036),(142,262470492295739760873408970758),(143,1085494519158989007),(144,65289927264474607587082385),(147,279808000370424893023302664236),(150,4169459613796873543697),(154,941309501624582152),(156,1139536064949289024),(160,4612190471619271630920),(171,66497709295870381309272212),(172,727944410248868925175312482327),(173,495452590436827177),(174,1035937875927834652),(175,4353900032386247565359),(176,126459139653737),(179,138553499295951),(184,4612140932571314167849),(185,10773348923201055662084),(186,4612235521360111845453),(193,828761848849604741),(196,125907034955957),(198,123155772080193),(201,12819341489),(204,132506655138011),(205,1324114368627269641),(217,67793163363561775000773786327532978220),(218,3837377681477190885412),(220,1085491220154351761),(227,4538430527368699109414),(228,4612194981816908029993),(230,118210252177574),(231,131956832190683),(232,1328598175166021636),(233,623988277804270929959699251340),(241,59243416400319521383055493),(243,977399330800861350),(244,596756620140138458204406841537),(245,57128534180344007165771912),(246,139104395731133),(247,68010047270111171421732997),(248,1436706559140151340),(251,19275956037725488262696616445012508678),(253,3854029241768288956469143056752676),(254,35667149065323534828773383),(255,12483674284),(257,16980123817),(258,137453853335751),(259,168799330070611756824142206481096799272996),(260,8892375604548789969060),(262,1080970025790406800),(263,8855419053362740609158),(266,118761685917903),(267,102816686637222),(268,860287045972762772),(271,138554371768461),(278,4353900032386247680047),(279,132506655056073),(280,972895726811005060),(281,109407246131222),(282,7674773355910401163398),(284,124809201172684),(285,13825794191),(288,1044962122311327879),(289,16040190086),(292,563000534983155748),(296,9335137994716412035158),(298,131956832239721),(301,4949492321115697447272464794386473),(306,106115490054316),(308,815244451823886469),(310,106115221397649),(311,132504104681649),(312,8892344049661161619596),(322,1085493966987051176),(323,71939609680768615469858967),(324,3726625148993387438100),(326,55617265986633110162939977),(330,981897982156013608),(331,619027447788554420687454470192),(339,617050326775963686),(343,32988905898004),(347,932341889620869256),(348,106115557081140),(349,127005942497415),(351,846777897163456660),(352,16980238529),(356,1103503968993730758),(357,69521647351997886754103337),(358,999917328065257639),(365,12953526324),(366,563017030140862524),(368,3726656680789191073821),(371,8560320680630919962790),(372,1080987068824158280),(373,1031430430090666036),(377,4280113056093489889316),(378,4612194960923569856553),(379,468425493705203782),(380,9335065932723589333078),(381,8892375605650314879142),(384,128108608364728),(385,118761685786759),(386,1098979476296089748),(388,14899699867),(389,3837251556495415623687),(395,4280059002999605207060),(399,139103522553943),(401,9298028309044310278294),(404,127008694264015),(405,72846304058932653953048658),(406,12148088967),(408,106115557081245),(409,116010624663700),(411,4612100396326712483860),(412,619039843300095640392799936662),(414,1139544861647274177),(415,139103724642493),(417,1139531665762689197),(421,76468284715779237832204329),(423,1067421839351357493),(424,139103523487844),(425,1135012671898681500),(426,563003285574426644),(427,1071975473000079558),(428,123709957996637),(433,131954348261448),(434,12953575596),(444,16980123832),(450,563017031415865413),(451,80273342496835),(452,262473514794756239832910438404),(453,1035953273654026336),(454,1013432526067826774),(455,138554573168781),(456,108311694327940),(457,109411205955716),(458,116008275722372),(459,124804368744580),(462,4612154448320548937801),(464,1139534415615606868),(468,2109620688057955812204622354128902),(469,16175055020),(474,112163609419908),(475,125357748953220),(476,72845898136035275568423069),(478,1085497268139057319),(482,9224453027224081776827),(484,262474421489161483201370275844),(486,8560329686181108613286),(487,828761848916770973),(488,807168341448901064183173947460),(495,127008761307271),(497,1080969473349263401),(498,1035941177416278150),(499,39881525674734889878969593107135848598),(500,1035945575865442438),(502,73753035317191153793925269),(503,12483657775),(510,139104395698333),(511,67),(512,1031425481885646996),(513,8892371100950370828488),(514,69521425950599287018160275),(515,139103590539457),(516,869294245831606438),(517,123709823844559),(519,1085494519158710445),(520,563003285440184340),(521,1099002567986626732),(526,14899962046),(527,309519165997544756919495245870),(528,123709420994624),(529,1013431426018943123),(530,132506252460233),(531,508966138500735024),(532,139103724904655),(533,1134975282328608797),(535,112709740839044),(537,563013729055580196),(538,113809252466820),(540,414377899861377029),(541,120406322233476),(542,9335047910077265846336),(543,127008023060627),(545,73752998423703006441930885),(546,1085493418036633764),(547,4685796217515883806402185171337264),(548,1040437073750261812),(550,35667148993257142550298631),(552,139104194584783),(559,900801843922632732),(561,8154397742013869072520),(562,131956832166103),(566,574473699433001609407595872390),(567,1139534415614607388),(568,1040457422434017446),(576,9224335917139552092294),(578,901254202544546668358113001492),(580,139103322169534),(581,9335133491666540486862),(588,508960090515677213),(590,1080973868241920017),(593,563009333223759925),(594,116011966808201),(596,4280131070491999150116),(597,14429986994),(599,1013429776952729684),(611,139104395911375),(613,4280081520999218651209),(622,69823805015477732058120342),(623,123154966773825),(630,896317492863058052),(631,50583239688212),(633,76473376643203855874261020),(635,51682885550102),(637,132506252402860),(638,139104060407996),(639,4169459609948582707241),(640,563005484866117705),(642,139103657705574),(643,8265145763751085457574),(644,12953551024),(646,8191327264456402321558),(655,277331515939669825596911108140),(656,20605326119329653072569700807524859948),(657,262473513872351464558688509956),(658,118209849376915),(659,72846377778403339872559238),(660,1008892638194090080),(661,1013431976714641553),(663,33853944789817235360546820),(664,7121298997547969659037),(666,104465954152598),(667,122608030015634),(668,1040455223679312073),(669,1139534415481462938),(672,1013431976446320847),(673,102815881281686),(674,5922750836580945777829956307550212),(677,14429986868),(678,3837377684775725768740),(683,131955825385656),(693,138553499295900),(701,53332488618063),(711,1008928926910300366),(713,1315893708569132548068715563213403113769811972),(714,4353927054535982366771),(715,139103590424767),(721,3726571094802407170056),(723,132506789093553),(728,16980238526),(731,69520355926840925075423400),(732,1076464776895651990),(733,522450546083667988),(734,16912916604),(736,4058752127208774099017),(738,118210252128422),(739,1080995317645164711),(740,139104395993295),(741,1139543212447031489),(744,1062977070777794724),(747,1071984270166614182),(749,139104396091583),(750,139104396091623),(751,851279296895164548),(756,13429734148748914237484),(757,37480722248663321169739820),(758,139103724609693),(769,1139542662556663982),(771,1040453574143320214),(781,16913186940),(801,7342313103625336520777),(803,4612194985665198686249),(804,109413756477589),(805,382843356084346909),(806,563012082606768179),(807,436895897461628957),(808,14647097636781151133702),(816,68726255427661),(817,1139548160047816861),(820,287234129043011769866463117318),(821,13429788191944442740780),(832,72544293960510362747117716),(833,105015374389413),(834,1135037413527748780),(838,139103590662337),(839,1648379043718479918),(840,1648378493358686254),(843,76473450452639872719429652),(846,1026943871617933408),(849,69823435981488475943780484),(851,1080995317645164718),(858,132506655170726),(870,4612172462718655832137),(872,68725651431484),(873,139104597295324),(875,16980492481),(903,454892702778163205),(910,3837386689776091471910),(914,16779034817),(915,139104395829405),(917,1139523418150256797),(918,4169401049959085973511),(921,9003029041895120978067),(926,531476439183843350),(931,68726725247036),(932,101167217819798),(933,1044962122311327951),(934,10134519894),(935,3099179116718851145732),(939,981897982156275784),(942,869289845570257029),(949,1040437629144105110),(950,589329282504707858800415850583),(951,851235858467405865),(952,1080989269927731296),(953,4612100396326377136148),(954,1751958533056086060),(955,127558852845743),(956,1842008532686258180),(957,7748447747163028619411),(958,2656412220204165152772),(959,9335083938325132976273),(960,123708816728197),(962,166077403523392643218638004635030149021740),(964,562979093835259945),(965,906206264896267624863316426793),(967,120410953269398),(968,15369412741),(969,123709555400851),(970,869295894830612630),(971,15101255827),(972,3252517),(973,604187283169560201597626425361),(974,1918587496001439842308),(975,495452590638293065),(977,3252519),(978,1085478024068276390),(979,3800484189480675614761),(980,3689691127350883926025),(981,1769972931565568044),(982,563017031214342189),(983,1783483730447679532),(984,563017031214735452),(985,1819512527466643500),(986,1076479072627450006),(987,277330607695589446404865884176),(988,4612194982366663966756),(989,14499618272979467206722),(990,15101288641),(991,563017030878896181),(992,563003285440069692),(993,797194311400996900),(994,307041168638452088749129302044),(995,563017029335531597),(997,3350847),(998,414377898519330836),(999,106115490029716),(1000,68725181423645),(1001,68726724976693),(1002,1085473625820594345),(1004,16174817449),(1006,2072769),(1008,14942340130748496445506),(1009,60480052568102),(1010,14610298737421724516418),(1012,1080985970789564566),(1013,564567155771016743521914953876),(1014,116011228922022),(1015,4949492320208892266954423460503590),(1016,1139548161054449852),(1017,1139540462862049430),(1018,12953370774),(1019,8892199942722308972713),(1020,139100905914525),(1021,103915996954781),(1023,623995533130310267332200071364),(1025,564567459035597412695130177672),(1027,80273342496875),(1029,1013430327178879111),(1030,106115221553309),(1031,16174817461),(1034,1026900988382969956),(1036,8523409190731657134287),(1037,900800198816596040),(1038,80273342496852),(1039,864771401797632064),(1040,1134987379439861884),(1041,1085493418036633776),(1042,963850593599782998),(1043,1035908187637710950),(1045,55617155207089475902169161),(1050,657604719426961424),(1055,105015844151461),(1057,896320791397974151),(1058,132504104698040),(1061,1085493419378811013),(1066,68726725238869),(1074,139100905971886),(1077,139100905996469),(1078,125906229469331),(1079,9224227785661001383958),(1080,1008886589873487968),(1081,454910296508121096),(1082,101167217868950),(1083,4612194980715517452305),(1084,869299194036658321),(1086,59380540940324),(1087,1031448024156020871),(1088,9298244508218461790415),(1089,101167016542358),(1092,1139490979067232343),(1094,1085498367650955455),(1099,3984965150914137202761),(1100,1013422626637512837),(1101,12953567408),(1102,127558852591791),(1118,309519165997544756919897989124),(1129,119860593524820),(1134,2271884921785777626877429379833922),(1136,563000536661000252),(1137,99515802632276),(1138,35062686146492527439945764),(1139,8523395679932774531204),(1140,3837377668281373466665),(1141,594281647124804217713315405895),(1142,4949502224636011730346007116497096),(1143,1134992872366907445),(1144,125357748199465),(1145,86321663098964),(1146,19275956037725488262696618093675855876),(1147,1035953271506542656),(1154,1139530566855147724),(1176,106115355779217),(1181,160630559239959005243519546030396255813636),(1188,71939609662750368669941926),(1189,127006345175209),(1190,309520072839546483521494786068),(1191,132507124637873),(1193,463922444504809545),(1194,463924093772251215),(1197,779213455781740692),(1198,4612208498112274735177),(1199,8302007728896109232260),(1200,972895731106570438),(1201,463922444504735766),(1203,1071978769857052838),(1204,8117549263472565567628),(1205,51682885394454),(1206,139104597410012),(1207,1080995317645107374),(1208,1013428127551529110),(1209,4612194980717128228937),(1210,1135030266232406171),(1212,139104597278908),(1213,13540387581146570522690),(1214,132506654875825),(1215,127008023134409),(1216,119303454752840),(1217,508967237945262128),(1218,119303454769224),(1219,137455128600766),(1221,9335137996365948010692),(1222,12415664168),(1223,132506722296001),(1224,307042076661112988414421516332),(1227,132506655170695),(1228,139104597409980),(1229,68725584339004),(1231,123709488177287),(1232,16174817437),(1233,828761847775805576),(1235,132506252443849),(1237,262470492037476332793191841836),(1238,117660629925952),(1239,134702926594214),(1241,37783470270965980770877486),(1242,9223840467846710214678),(1243,963869836059918422),(1244,10134519892),(1247,12415565864),(1249,8560262140434176327816),(1250,981902929958609095),(1251,139103254085719),(1252,1139543211641512124),(1253,1139543210634739869),(1255,16980025501),(1256,562985691106394148),(1257,1564844),(1258,72846340790327503502999688),(1259,139102986403949),(1260,116010826121366),(1261,522464290582978580),(1262,139104060407987),(1264,8560158544446727987336),(1265,562985691710398512),(1266,15101255888),(1268,139104194666711),(1269,972888032779878545),(1271,972878685118988421),(1272,35667149065323535231688772),(1273,1581213),(1274,16980492510),(1275,17614360203194986091019809019274780693),(1276,2150190453584585897409895756611588),(1277,4612194960922965811241),(1279,139104396026044),(1280,522468140014272531),(1281,309520072839564499570345345060),(1282,53332488618047),(1284,1035942826683719814),(1285,869295894964846749),(1287,8892375605650247983280),(1289,55617265986633109357535261),(1290,3837377660034230853670),(1291,4169419053361002782758),(1293,4280059003001081602077),(1294,436895898602479645),(1295,743157713747722260),(1296,563009333559468052),(1297,4058752127208035762198),(1298,8412616123095850721344),(1299,106115624206397),(1300,562996686692261908),(1301,1085498367650955437),(1302,137454927200428),(1303,16845750444),(1304,4612235521361185349677),(1305,963850594338021462),(1306,37783101295547712356819004),(1307,8855464086055177527368),(1309,1013428123457339524),(1310,4612100396326712680468),(1312,4612194981816908292169),(1314,1098981675520925860),(1315,1040433780048076967),(1316,4169401049959085973512),(1318,16980361406),(1319,968354193227153473),(1320,139103389237429),(1321,4612172464368527114300),(1322,574473393843658247406673633301),(1323,563003286044188752),(1324,963863238788849750),(1325,563013731270418492),(1326,121508518387858),(1327,4169419070955336572998),(1328,4169419059958408093734),(1329,382843355278901268),(1331,900799097895395409),(1332,4280027468456700321821),(1333,1013430327178879126),(1335,1013428677172764817),(1336,2150098845719447346883892655210500),(1337,16980492478),(1338,7674638263315883761806),(1340,4612208486565724725268),(1341,1040437078246555688),(1342,4868332964281059952613237246247048),(1343,936828446616682629),(1344,1751958533525987372),(1345,68725181653069),(1350,6494042135699504857224),(1352,8892199942722308997299),(1353,12148113558),(1354,549702806031294986360667471910),(1355,4612194980714980483113),(1356,1085498367650930864),(1358,16174997697),(1360,1044962122311213191),(1361,9003096602489420095684),(1362,562996688168656916),(1363,69521425968616984666554568),(1364,1044962122512515238),(1370,118761685827731),(1371,126456790687912),(1372,8892393620047616409767),(1373,137454054727873),(1375,122060220809417),(1379,118761685786772),(1380,109413756452999),(1386,9002983986656991133829),(1391,1085491219751690447),(1392,8486358059002610696360),(1393,8486358059002610720936),(1394,972888032779935877),(1400,4169432575156343152648),(1401,8892402627798036652237),(1404,1040435979876712623),(1405,1085494517548261569),(1407,106115221569702),(1410,846777897162416149),(1411,126457259827241),(1412,2064501),(1413,562997787881611284),(1415,1013428126007607432),(1416,463918595878494230),(1417,1044962122310688903),(1418,51682885672982),(1419,1071983720276738214),(1421,1022420481855627428),(1422,1022418282630906004),(1427,70126110225834137407889544),(1428,508966136420106257),(1429,131956697014313),(1431,9261364533069014925476),(1433,16778772591),(1435,139100570402991),(1441,126459138875433),(1443,8892344050210917417096),(1444,123314344747336099095494722),(1445,463926292795432998),(1446,12953493654),(1449,792725353370058887),(1451,562996688168853533),(1452,1135011022027219100),(1454,307042983687519092713074475045),(1457,132506050871468),(1462,125355601207437),(1470,14942340133497879494722),(1472,126457260343401),(1474,131956697792617),(1477,1085491220020134095),(1486,454896551270432809),(1489,4612172464368527310884),(1490,4169432588350818648072),(1491,465521072037195040879723323460),(1492,463926291520200745),(1493,16980361409),(1494,752191854459879465),(1503,76473413554722349822222484),(1504,522470889196527684),(1506,134705678393551),(1508,1080994217999442092),(1514,981897982156210240),(1515,7674750854955835465861),(1526,37783101295547713162223652),(1528,563013731270230075),(1538,132506050896053),(1540,9335047902374241239068),(1541,563013731270139949),(1543,563013731270271035),(1550,508966138500735047),(1553,1085495069048963248),(1559,132506655113406),(1562,1085494518957662409),(1563,72846340826363998915141768),(1566,1139544861311647922),(1569,132506252402833),(1570,8892402629995650195601),(1573,139104395632813),(1577,2271899778577775274351287710793772),(1578,75566645376010738036424871),(1579,1085495067505197165),(1584,981902380337037398),(1585,8892371097102147199126),(1586,130857119236286),(1604,999917878962102407),(1608,8117490733720443977873),(1609,137455128264879),(1616,127005942497455),(1619,85770296369245),(1622,120411020517574),(1623,1085494518957547718),(1627,119859250946199),(1631,37783101295547711215902773),(1634,569520428118590078569229238409),(1637,122060287959250),(1639,972878686729674885),(1640,139104396042430),(1644,4353940564784773193801),(1647,118759605043335),(1651,12953469078),(1652,53332488675408),(1656,454914145604223049),(1658,55617265986633109827395657),(1659,685850821877394178768682688578),(1660,828748653166469253),(1662,57430765635211376213024841),(1663,1080995317645303982),(1665,1035925232349929606),(1666,8892393620598513279152),(1669,454914145604149268),(1671,1085491220154343625),(1673,68725986992195),(1674,436895897662758932),(1677,8892344075504718635209),(1680,1085491220154384529),(1682,1044962122311262409),(1684,137455128600798),(1688,132506252337342),(1689,16980492460),(1690,382841706011574301),(1695,8265105216507273707665),(1699,1139544861244358813),(1702,123709958054086),(1706,69218973103238798703640712),(1708,139104396026076),(1710,1013430876934693072),(1711,8892402629995650343087),(1713,131957436235919),(1715,9335178535360133562461),(1716,14027448510),(1717,1139544861982818492),(1719,4169459613797343305769),(1724,1062977070777794597),(1725,1049465172316979241),(1727,1085495067505451184),(1729,4612208489316181753924),(1730,120411020517526),(1734,101166211055763),(1735,72846562344937562689806512),(1737,72846340934460285912645768),(1741,1008889338652557408),(1743,1062977070777532485),(1751,85771571437596),(1752,15101255878),(1753,8892344050210917433480),(1754,10470162529),(1755,8523413684433733386406),(1757,1085494519158989001),(1758,3394583752918373408805),(1762,1013428127752831126),(1764,1085491220154261661),(1771,35667149065323534828748807),(1772,7896107245602079424593),(1773,8781695141205238923414),(1774,8412679160296561352741),(1775,19275834343267866352692088810019897350),(1777,32038674249289998237229062),(1779,1008926177124515936),(1784,999917878962176147),(1785,122060287959187),(1786,9335137996365947863216),(1789,12148138134),(1790,118211661537470),(1795,968384430870790289),(1803,414377899526103069),(1804,1139540463197847709),(1812,139104395968693),(1814,508942496182009897),(1817,118209849475238),(1819,118759605035144),(1820,292763115253374996),(1821,8560257638483816398993),(1822,3726535066004918345748),(1825,2150190453584401461496005454520324),(1826,828748653166395525),(1827,563013732344012859),(1829,118761685713032),(1833,104465752727702),(1834,508942496182009901),(1835,508967238012370989),(1839,1472713363241877508),(1842,4501284810151336255514),(1862,864759302471450652),(1866,468400752277233669),(1868,12148064406),(1870,1085494517279801510),(1873,292763115857453076),(1875,4021858607171692167176),(1876,8892362091551220351172),(1882,132506655170758),(1883,35738154827823),(1892,97868078956694),(1902,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2080943 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a122a9ca910b6d 0x161c687456f88c2 0x1c6c38c89208aef 0x364c29381ee8b03) (w 0x10b4007851b0102 0x4a0f7c577075e 0x7bc1b487bd1a62 0xe646bc41ef86c6)) (q (w 0x216c0188858875f 0x15de3188d048a4f 0x1616630803111a5 0x16761b487bd1a62) (w 0xb5a2d0c80f0005 0xd8a026c04f009a 0x29ac4e2459d8b3a 0x16de28a80ff156a))) (q (q (w 0x4044058971002d 0x16dc4af45e78a2a 0x7bc2ce85e70a2a 0x267c3c9842e8b3b) (w 0xc448945b78a2a 0x301400145e79242 0x116c57d81e88bdf 0x16dc25e851b134e)) (q (w 0x7a61b181ef0b3a 0x149425b8ab91989 0x1d5c13d821d09b6 0x44c53583230462) (w 0xc0c56f8845005a 0xb8c4d080fd0a2e 0x7a447d803111fa 0x154a0f4c3630fba)))) (q (q (q (w 0xc044c741ef8faa 0xc8e26b83c88603 0x340a2a9c7d31355 0xdf61be87f712fa) (w 0xd8a2cec00d121d 0x24722dbc003101e 0x1ccc00c45f9938e 0x185623e84c48bfb)) (q (w 0x1b32310c6df0f7d 0x116430a46538cae 0x185631082b288b3 0x24a21b3c36715f1) (w 0x28a32cc8c3152e 0x45466f80f500f2 0x1c1c5014665821e 0x297409446678cae))) (q (q (w 0x1af654189aa8d2b 0xd56000835500ed 0x1cf235fc9750251 0x1eb42a945738ae6) (w 0x1b3607d80cc8aa7 0x5c00c8a4f1209 0x239a367c55f0026 0x3dc47346cd8d9a)) (q (w 0xc343e046cd8d9a 0x1bf62a38ba70dbf 0x216a383c56512d1 0x83a390c8c30642) (w 0x108c2ad820f802e 0x6410747318ac2 0x230400088c2841f 0x1ee41868b048e67))))) (q (q (q (q (w 0xe7c3868a35129a 0x1a7c22846138c26 0x127624e884688a3 0x1c362ae8565041d) (w 0x83a151c2a30bf9 0x81405e44b18962 0x1d1a05ec6e90592 0x1c2c52982b309ce)) (q (w 0x360a102c6570c9a 0x120c4fa42c9899e 0x11da2fec58d12c2 0x9b44164477877e) (w 0x9b61b8898d029a 0x9b613681491099 0x2244326c031111d 0x9b44f288928e77))) (q (q (w 0x1cee13688930e76 0x115410a87bd0529 0xc4448873b0b3e 0x169210ac26d1126) (w 0x161c10a859f8a2e 0x9b444980311122 0x1445044215911e 0x15404a8a75015a)) (q (w 0x1cee3158a0e84db 0x221a39ec0311121 0x357c3b14757842a 0x1c2c53c475b8d36) (w 0x39e07380028f07 0x1e3621b858b154d 0x2cba14ec29d0005 0x52442c47938dd2)))) (q (q (q (w 0x1eb6077896a8f43 0x7660ec82bd03b9 0xa15ec3470005 0xb14001417782ee) (w 0x60e0c18002858b 0xa1a3c5350005 0xcbc00142c38586 0xcee19d8002865f)) (q (w 0xa163c2c70005 0x38c00142bf857e 0x3a6074800281c7 0xa29ac7150005) (w 0x5f400147158e2e 0xb7e16f800282fb 0xa14cc2990005 0xcd4001429b8536))) (q (q (w 0x5fe0bf8002866b 0x62a0c2c1850005 0xa940c7418b854a 0xd4e1528352831f) (w 0xa1a4c3490005 0x2914001471793c2 0x1f263fd80028f73 0xa3e9cb4d0005)) (q (w 0x21ac00147d590ca 0x1f6e43a80028faf 0xa3efcad50005 0x2c6c00147e790f2) (w 0x1fee58e80028fef 0xa3fec2a516b1 0x312c00148019c52 0x1fae3f58002900b)))))) (q (q (q (q (q (w 0xa067c0cf0005 0x1dec001480b91c6 0x100620080028ef7 0xa407c86d0005) (w 0x33d4001482d999e 0x20ce6fd8002905f 0xa3c8c7910005 0x394c001428d851a)) (q (w 0x211e4e78002908b 0xa427ca930005 0x3a6400147cf8f9e 0x306060800290a7) (w 0xa431cab70005 0x1a4001409d813a 0x34e069800280d3 0xa0abc1570005))) (q (q (w 0xf3c00142198432 0x21964a58002879f 0xa075c0eb0005 0x268c001426984d2) (w 0x74e15281d290d7 0xa152c2a50bbd 0x2944001432d865a 0x6260c480028bbf)) (q (w 0xa076c0ed0005 0xe40014305860a 0x32e06580028073 0xa029c0530005) (w 0x1d2400144098812 0xb9e17380028e93 0xa2dec5bd0005 0x284c00146498c92)))) (q (q (q (w 0x21d64db800290db 0xa199c3330005 0x2ac001437d86fa 0x103e20780028157) (w 0xa37ec6fd0005 0x76400146138c26 0xe9c4ed870e8007 0xe9e28b878c83b3)) (q (w 0x1c3e30f82610381 0x22f2221c5b30885 0xa4157478d80e2 0x27cc293402981b6) (w 0xb6c3f3820c90f3 0x1f4443c420d86d2 0x1f7430d890d041a 0x23ac2e8420d8d52))) (q (q (w 0x1adc1fc86eb0322 0x6fc1cc81630caa 0x1c3c594849f0f36 0x1aa4130806715e2) (w 0x19e0d8861d07d6 0x8320f1c0e503c5 0x34c448420d8362 0x35c293470f841a)) (q (w 0x834448870f0fa2 0x35e3ee861b121a 0x16843e889a10a4d 0x1f7430d80d7124e) (w 0x114c2e840d7921a 0x2432106c66f0d96 0x114e06882b30e22 0x17da2d0c0d71239))))) (q (q (q (q (w 0x1a7c37886f718aa 0x17de1ee858d0e96 0x8e62f98a990471 0x12c2387c6871459) (w 0x86443244a7894e 0xa6c19a82c68963 0x129c29c81ce858f 0xcd62c385a91a1e)) (q (w 0x71a29cc7fb0ba5 0xb3c3b441c78daa 0x1bcc288869f1292 0xd1a285c3d70a16) (w 0x1c2c30a479b85be 0x1f9e1b188ce8c2b 0xafa3fdc95311f5 0x1d8243cc0e9014a))) (q (q (w 0x1da43dc72f0b16 0x3f419940778002 0x161c2a048859996 0x1a5634a81328a83) (w 0x3a9a18bc711062d 0x15b4205488b82ca 0x1692205c42d086e 0x10b62c389e508aa)) (q (w 0xeb433786310b99 0x146407d810c8adb 0x384217410d80ea 0x151c2d045a581ca) (w 0x1f4e3a687d28b43 0xc7442d8e191251 0x8d244ac30d0636 0x25a421b8431098a)))) (q (q (q (w 0x4400780e5011e 0x13163c8874c886f 0x228653981930d85 0x28f418e8a550f81) (w 0x58c16248a38a8e 0x229e2d0890c914b 0x22a638a82990585 0x1d343dc81850fb5)) (q (w 0xc3438a88a901d2 0x21c0738114830b 0x51c4c2883b10b6 0x22a647e814f0296) (w 0x51c08580e710b5 0x1002407c80f14b2 0x5fc40780f910ea 0x6f414e88a4901f))) (q (q (w 0x21d6085805f1466 0x216c0c882a710d5 0xddc1ad815105ae 0x9c4493415184ba) (w 0x70416b825f047e 0x1dec3e481250322 0x21d40b1805f1466 0x42c69f83330586)) (q (w 0xa6438a80e70802 0x248430681511076 0x203c44884c500a6 0x51c42d4125830a) (w 0x13141694125824a 0x49446182990312 0x5461718300824b 0xa120c2c2e303dd))))))) (q (q (q (q (q (q (w 0x230c1b481510fb2 0x19447a4189924e 0xacc0b281690dc6 0x92c0354065855e) (w 0x1cbc2b68de680d7 0x164421423f8de2 0xa1637f874084e3 0x1d8a153c9d30ec5)) (q (w 0x1ca405b430186ca 0x13160228778816f 0x964158820b0d65 0x12c6f1420b8632) (w 0x8540a7888684b3 0x224c2c3859e842b 0x854449873d042a 0x53c4494215911e))) (q (q (w 0x1cf624d8a568b3f 0x13a23bdc8a300a5 0x145c66547d99b3e 0xe6c24a83f4901f) (w 0x210e06c8316892b 0x36469a86e50d2d 0x223c19b884c8d2f 0xcde3ab82150a7a)) (q (w 0x34428b85871109 0x224442687d1066e 0x150219bc88f0062 0xc4448884d8a2e) (w 0x157c2ac8295111e 0xcde10a8337113e 0x15842ad85410529 0x19344488517042a)))) (q (q (q (w 0x3fc2894215866e 0x116c35f40ff89b6 0x167a14ac56b006a 0x397a10ac757042a) (w 0xf44269804501b6 0x132c24a84ef174a 0xcde24d87110736 0xe6e38886510cd1)) (q (w 0x128c3e085bf0491 0xd5a1e8c547063a 0x7621abc9c50d32 0x176c52641d981b6) (w 0x116e2ae858b09fa 0x21ca265cdbd0369 0x1b3a235c3fb08d6 0x188c18544d38ab2))) (q (q (w 0x15062af89c88617 0x25e22aec2ed0429 0x1d822b5c4290742 0x1d5223dc47b08fa) (w 0x81223ec7531792 0x1a410a459f863a 0x303c27385ba80d3 0x165415843118622)) (q (w 0x36c32881730796 0xc343fb41738f32 0x1944fc8dd68797 0x1b8c148829302d2) (w 0x183c15982af0db2 0x1656300889680cb 0xfec1fa801f0989 0x7c022879c898b))))) (q (q (q (q (w 0xb9a00fc3fb07ea 0x11631482eb148e 0x21a2173c2ed13a9 0x219a175cca70856) (w 0xa5409942ed9c2e 0xb5403f874c852b 0x3774172819d03d6 0x277447287f902c6)) (q (w 0x247c380889509fa 0xe341d5442b8ac6 0xff421589cb0cea 0x185c3808a6910b6) (w 0x94448f890d073e 0x2cdc075456391fa 0xbe42b1829905be 0xbe44d340eb8b92))) (q (q (w 0x302075c5c901d6 0x1f4c49480e9114e 0x49448f81890fba 0xdc4060c8c305b6) (w 0x158e0ef821485f3 0x209c10a80ed1029 0x17ec30586230c2e 0x115c20a40ed819a)) (q (w 0x5fc10a441588ba 0x38c14e82c488af 0xbe62a582f8853b 0x20ca22eca670939) (w 0xccc289449d81fa 0x5414c82df09da 0x1da199c0fb001e 0x186400642c98592)))) (q (q (q (w 0xb0a276c815103a 0x219a161c6e90dea 0x187c2ce454b8292 0x176e2bc890e8b7f) (w 0x337c08a802f0199 0x180630f800c805f 0x36d442e81451079 0x2ca432b892a828b)) (q (w 0x218a130c26100ce 0xa6415c836701a6 0x28a069c2db0f9e 0x34c07480e300ae) (w 0x32051c3eb0b6e 0x15c40543678c0a 0x5fc173460f81a6 0x11c0b08b8100e6))) (q (q (w 0xbe440d800d0bf6 0x176406980e301d2 0x34305860f0146 0x24da051c2f90c1e) (w 0xb9c001817f034e 0x1cc05180d30502 0x11c01c8b848007 0x188c07682150006)) (q (w 0x38c07483eb0c2e 0x217a001c5fb01a6 0x39c0688045154a 0x1c5c03b84cf01a6) (w 0xbe4300821500e6 0x11c05589368073 0x180430882150072 0x38c07480cd05d2)))))) (q (q (q (q (q (w 0xc42fd80a301a6 0x218201cc00305f2 0x34c073892d0292 0x11617c80310146) (w 0x1a72055c1a70f49 0xf6c05583551d6a 0xbe401880d301a2 0x85201cc039008a)) (q (w 0x2a9422f404580e6 0x133c06980d10072 0xe17c800300ee 0xc4001835510e1) (w 0x34c07180e901a2 0xa6415d400385f2 0x146c40185aa8073 0xbe4001800c80e7))) (q (q (w 0x202c01c89128007 0x28c06982db0006 0x2d423f80a08007 0x1e40f982790eba) (w 0xc9c2a787468073 0x2ae33886c68147 0x1a8a069c1db0429 0x1b22076c519087e)) (q (w 0x1a4c201897d08f2 0x1b1a0b0c6251d6a 0x1bc4694417f88aa 0x30ba0d3c58d0e96) (w 0x9e62c681db86d2 0x12ec1c083410289 0xb62173c6770d8e 0xb9c20981ab050e)))) (q (q (q (w 0x1ba437886f30dea 0x9e46f3897d0ec6 0xda40ed869310f6 0x584692823e84f3) (w 0x1bc437482790c4a 0x58634983690ec6 0x2a646118d691bcd 0xda43b1872f12fa)) (q (w 0x1a742ce423f8d26 0x18b413c891d02c2 0x11543604161847e 0x73617181cc847f) (w 0x1dc4496847111fd 0xa1e49986050c3a 0xa2427184cb11d1 0x1864173c34b073e))) (q (q (w 0x270c6f342e9842a 0xd2e07e884e85f3 0x100e296846118c1 0x117e47e83671205) (w 0xa64168819d0f91 0x32434a40a5814a 0x3260fa82bd012a 0x3442d80fd161d)) (q (w 0x51c16f885910ba 0x5dc0ef83cf0bf6 0x21416f81f304ea 0x9a4293885c83bf) (w 0xa0c11d8db284d3 0x2140668871086a 0xb4407a814704d2 0x77c4e9834b0fb6))))) (q (q (q (q (w 0xcb416f814f0532 0x294293814483bf 0x42c0f580fd059e 0x3a40be807f10f2) (w 0x20d2052c2df0532 0x149c28e41eb8296 0x42c087808b0432 0x512134c84505be)) (q (w 0x43c10c82690a2e 0x7ac07a884501c6 0x51c19682df014a 0x20b441c40a583be) (w 0x20920a2c2df1372 0x514018883b105a 0x3d407c80fd05be 0xb441de8ae0828b))) (q (q (w 0x22644e989270d0a 0x247c0648a410c7a 0x4944548825121a 0xb7c14c89211076) (w 0x146c08180f501f2 0x51429388470b7a 0x3f40a380a50296 0x24444e98cfc83bf)) (q (w 0x26044dc87910306 0xb7c14c85e70062 0x5140ef80fd0a4e 0x5160a781470296) (w 0x2b8c1688a8d15c1 0x23c064807913a6 0x217441e887101ce 0xa6407c80f5028a)))) (q (q (q (w 0x2940a3814b05be 0x36c429340c9829e 0x16c08580e710ba 0x20cc42981af009e) (w 0xb7c05281470192 0x166c184405b829e 0xcc3f5812903fe 0xf3c3e48183005e)) (q (w 0xaec0738ca1019a 0x16c029829905be 0x32dc0fa82a6805f 0x1f245b681290586) (w 0xb7c0738ca1079e 0x1a4c0cc80530532 0x862017c05b005e 0x16c017886501ce))) (q (q (w 0x51c293402f81ea 0xbe07e802f0067 0x4a43b2836d14b9 0x1fac0b38b6d0b1e) (w 0x12c43e483cf0586 0x3d442380e71942 0x16c029829905be 0x632052c02f01fa)) (q (w 0x29401780c9829e 0x2960a784de805f 0x8ec2b3845514ea 0x20fc4ad81670a66) (w 0x211c07383cf02ae 0x214c419809d0192 0x213c0fa82df068e 0x108a064c05b005e)))))))) (q (q (q (q (q (q (q (w 0x256c2ad811b178a 0x39c1e78157060a 0x7d441982df013a 0x145c019409d909e) (w 0x32404e82df021e 0x6a087c05b005e 0x43c07480e3028e 0xb7c15d80c9013a)) (q (w 0x27614c805b005e 0x32641d80311071 0x43e3a680311371 0x100a0a2c14f10e1) (w 0x25e440089990b62 0x55e402853513a6 0x83a0b3c7290fe1 0x1c1a0c1c58b0b1a))) (q (q (w 0x18cc4c541df8862 0x1464174881a83d7 0x8c440a8889104a 0x86640e8889104a) (w 0x852134c5190461 0xa944ff42bd8c6e 0x7ac389866d0baa 0x20841c88397019a)) (q (w 0x7ac10c882083d7 0x80e101882083d7 0x7ac1018145103d 0x28ec48241458b22) (w 0x21c421a842f0876 0x129a0a2c821028a 0x161c1c641eb897a 0x86658580768407)))) (q (q (q (w 0x10ca152c0031d19 0x163428542c38e16 0x1e603c81e2859f 0x10b20f1c5150669) (w 0xdac64942e98a2e 0xee389803a8613 0x1012196c2990811 0xb7c324433589b6)) (q (w 0xdae322851e868f 0x14e2035c60900d5 0x3c01c438d8e2a 0x5060a080768073) (w 0x4821dec64518a5 0x1c440ec41218a32 0x100e18e861483b3 0x2572202c3650839))) (q (q (w 0x185c23544098e12 0x9ce1398214883b 0x85213ac2750429 0x5e410a427784ee) (w 0x5de0bb821482f3 0x852133c2670429 0xa0410a427f84fe 0x108e31982148503)) (q (w 0x852216c6290429 0x18b410a44318c6a 0x11ae31782148867 0x852141c2830429) (w 0x9ac10a41c38386 0x7160e2821484d7 0x852042c0850429 0x22c10a40898112))))) (q (q (q (q (w 0x1fe03f82148117 0x85203dc07b0429 0x5f410a406f80de 0xb96172821482fb) (w 0x8520cec19d0429 0x68410a419f833e 0x6960d282148343 0x8520bdc17b0429)) (q (w 0x20c10a41818302 0x72e0e582148107 0x8520d1c1a30429 0x75410a41d783ae) (w 0x7760ee821483ab 0x62a0d7c1b1035d 0x6c40c7418b8362 0x8560d8828a831f))) (q (q (w 0x18fa145c1b10c81 0x6c431d44718362 0x5141cb85de8363 0x21c20a2c821072a) (w 0xe541c9814f1b8a 0x169c406801a88f3 0x145c1718de70292 0x10d421d842f019a)) (q (w 0x13c43a68479103e 0x115c2e9447f8462 0x3ad441344a78e2a 0x53c27d88708963) (w 0x11fc1cb80cd0196 0x32c001881e8197 0x62e10d818a8197 0x173210dc6ef0955)))) (q (q (q (w 0x21c20c5c5d30316 0x207c11888a30a2e 0x62c40e81450436 0xe5c1c8847f0196) (w 0x86e2ae880c8197 0x1f4423c801b103e 0x70c0a28503103a 0xb9407e82d70a26)) (q (w 0xe541c9823113a6 0xe442e9817b094e 0x207a118c47f072e 0x3f467384799146) (w 0x51411886ef103a 0xe5c1c8847f094e 0x13ec0bd82088463 0x32c23f80cd0722))) (q (q (w 0x6942fa420990e2 0x32c118820888ff 0x146404584188197 0xaf40448c368413) (w 0x206c15e82088463 0x8261c980cd0722 0x26fc417853d1ab9 0x68c40f4419828a)) (q (w 0x12ee1b285308957 0x54c00d819d08f2 0x774438883502f6 0x22c75482310ac6) (w 0x182c40a881b094e 0xe440a285fb0bfe 0x20740668393072e 0x8c631089d082a7)))))) (q (q (q (q (q (w 0x17fc104800d1049 0x54a0c7c815031e 0x228c40f855d0502 0x18c4412800d0c1a) (w 0xfac0a2818f0196 0x207a0c7c0cd103a 0x63c23cc003029e 0xe5c1c98caf104e)) (q (w 0x1aec180418f819a 0x105c40f86e90ce2 0x22c45185d30ba2 0x17ec2ff860d102a) (w 0x32bc4138391028a 0x63c06683970726 0x9a4412418f88f2 0x63e40e818f001a))) (q (q (w 0x206a180c3690309 0x108c2534417831e 0x63c146881a88f3 0x26fc0a2881d10e2) (w 0xe441cb8479102a 0x20bc104418f819a 0x51440e818f0b0a 0x26fc21a843b085e)) (q (w 0xe441cb8479102a 0x17c09a418f819a 0xe7c30b81150832 0x161407382090a2e) (w 0x151c2aa88710036 0x26fc23c8815031e 0x20741cb8391019a 0x10d421d842f028a)))) (q (q (q (w 0x13b451d88248037 0x4d600d81158b6a 0xc8406e8cf7003d 0x33c43e0816d017e) (w 0xe7c0da85011a16 0x21c420b86610a8e 0x201c1c38619026a 0x207c00d8145103a)) (q (w 0x1834258401f8006 0x20540658825001a 0x3341c9801b003e 0x188c20b401b903a) (w 0x2fe0658824803f 0x205440e801f001a 0x21c401880be803f 0x7e40e8815003e))) (q (q (w 0x9a440d40bf822a 0x2fc4388547036a 0x18640b584ed104a 0x20740a2801f0b6a) (w 0xab4685401f8036 0xe7c2a381b50f82 0x32c40a8617017f 0x105a065c1450412)) (q (w 0x32c412800d0c2e 0x37640e801b003e 0x157414081530961 0x37440a88a3103e) (w 0x32c412800d0bf6 0xe4c00d881d028a 0x161200dc0cd003e 0x10d400d88711476))))) (q (q (q (q (w 0x17c200dc42f0876 0xe5c06686930726 0x1b8c39f85c2803f 0x32e38582b5055e) (w 0x7a06ec19d0661 0x113200fc0cd0866 0x33615883a90dca 0x1adc60e82570cd5)) (q (w 0x1c0c500411588e6 0x5161418b46826b 0x54e0d283db1d39 0xb9403f85250035) (w 0x63e186822082db 0x6d6172808b01a5 0x2d2104c2e51c65 0x1ee048827500f6))) (q (q (w 0xce205ac1a30035 0x37f43fa8ce70dea 0x138427287cc84d3 0x7fa190c16b1752) (w 0x128a1c3c27704d6 0xec401e43918a8e 0x157457f403d8302 0x2df43d94393834a)) (q (w 0x44c07c801a872f 0x13400d41139c6e 0x11400d404d8226 0x38400d43a98226) (w 0xb8c563802d0606 0x5e40ea402d81fa 0x68c08082d682f3 0x105e18c8e548607)))) (q (q (q (w 0x6ba20cc0f50035 0xa8429282d306de 0x22c03a801b087e 0x20607e81110102) (w 0x44607e8e070149 0x1bec37b84dd0a21 0x10be07e897f07ae 0x44601681111189)) (q (w 0xf5c1678cad05f1 0x187c302808b125a 0xeb43f742f98bf6 0x6b446281b104be) (w 0xbe40c881a3005a 0x143c37b86ed1266 0x163400b89c3082a 0x1d407d8d850a22))) (q (q (w 0x12d46aa42f987b2 0x141c217809f0362 0x5c28789c30b1a 0xf646c285110b1a) (w 0x17607d807500ba 0x1f8a03ac1a50411 0x339c0c886f51666 0x1fd204fc3690fea)) (q (w 0xafa07dc0f90346 0x5b20bec0e902fa 0x1a0c0ee416d834a 0x7fa1ecc2d705aa) (w 0x274c14f82d7033a 0x115c20044359106 0x6c07a8d8c8877 0x42a239c04500fe))))))) (q (q (q (q (q (q (w 0x86442e4479810a 0x86606880e7121e 0x129e0d2843303b9 0x6040d18d9b0869) (w 0x108c2b181dd02f6 0x129c49687e31256 0x934499883d010a 0x9141138225049e)) (q (w 0x93618e8eb705ca 0x1672127c6191429 0x91c75b44b18bf6 0x231404e831d049a) (w 0x132e27885f9126a 0x282c26ecb5710b9 0x1834499855d0502 0x243c00684cf06ce))) (q (q (w 0x13c42fc8935125a 0x138626580030446 0x92c323822b1429 0xe6048803889c7) (w 0x584048c5bf1265 0x1672276c4cb09cb 0x13b4280c92d0c1a 0x140e1508ce689db)) (q (w 0x6c139807f02f1 0x1be437d82a10826 0xe4c07d81a50dde 0x13b427081798aba) (w 0x16ea111c2230996 0x11ac24044cb862a 0x1bd437c8db70be6 0x6940f981f90d42)))) (q (q (q (w 0xda40bc839301f6 0x7e627884e502f3 0x15c44b144818a02 0x133c26e44e192ce) (w 0x24cc140890f101a 0x13c42fc89350c0a 0x15740fc892d0006 0x140a0fcc59d0902)) (q (w 0xbdc607448181ea 0x204c10087bb0f56 0x11d4270868f13a6 0x2c444b1868709aa) (w 0xbde37f83c31446 0x5ec0c084190869 0x182c47f808b0ac6 0x6940d1892d0716))) (q (q (w 0x7721c5c5fb05ca 0x16742fd838b08e6 0x1ad4495438b85ca 0x7e405288c48833) (w 0x254a1c5c38b0506 0x1e1209ecb11027a 0x28b2155c1650556 0xdac0d58201145e)) (q (w 0x1bfc39b82ab0586 0x5941cb42ab925a 0x15c415582311c8e 0x23841dd855109ea) (w 0x295434986b51d6a 0x1864306892b125a 0x243c00684cf0bf6 0x88c49788df063a))))) (q (q (q (q (w 0x231438d838b0d52 0x17e449a86ff03f2 0x14c49642ab89e2 0xe2c30c860d1256) (w 0xaae15584738b3a 0x132c0b5844f06d5 0xabc75184030f06 0xe2c1558473063a)) (q (w 0x231411186ff0d52 0x13c42fc893503f2 0x25aa048c0910557 0x27444f183970276) (w 0x8c432f865d0586 0xe5c356859c872f 0x88c49788df0462 0x17e449a82ab1266))) (q (q (w 0x88e0fc88c509e2 0x91417284b10ac5 0x24cc131883d010a 0x58c0fc88c50556) (w 0x21ba118c0910446 0x10d438f86dd01de 0x148a131c2011462 0x3e407a8871003a)) (q (w 0x33fc3b14473925e 0x7cc37a81a50eca 0x11cc21a82d305ae 0x278c1ad82e504c6) (w 0x1c6c04882230462 0x24cc49a88c50dfe 0x7e427885f90556 0x115c4df84008123)))) (q (q (q (w 0x24649580910432 0x242057c109015d 0x24615589330b7e 0x24cc04886110b39) (w 0xf6406940918556 0xb440c981d681a7 0x231413c892c83f3 0x162c39242199266)) (q (w 0xdf416842238e52 0xda416d829900ae 0x7be1b481ee80af 0xcec15c819d0659) (w 0x98e2c583aa8463 0x1d443ea84550eb5 0x14d4394867302ce 0xb6e402834a8557))) (q (q (w 0x38f2196c9350bf2 0xb2c5ce87e313ee 0x24b449788df1256 0x1a5c487433b8636) (w 0xeac27982010676 0x21ec5268d290d0e 0x1ca42fc86a90b16 0x5ac34b892a8677)) (q (w 0xdf648780d91c72 0x379c1be872710b9 0x131c462832d0676 0x2932196c9350bf2) (w 0x379c2c5887b09e6 0x217426386a90e4e 0x23140a389350bf2 0x2f5434d887a8677)))))) (q (q (q (q (q (w 0x7b426382ab0faa 0x14f442188c086fb 0x356421e8851061a 0x27fc1be81ed098e) (w 0xf9407b878e86fb 0xf6428c8df087b3 0x176426d83d98b16 0x11ce51284ee8803)) (q (w 0xa0e36582831b69 0xa0c15e8d0b117d 0xaac22a88c101b2 0x231c2008bd50ce6) (w 0x10f4428853d06fa 0x19cc11f4455898e 0x1a4c219887b17aa 0x6c26384551192))) (q (q (w 0x19cc45084fc847f 0x1a4c219887b17aa 0x12cc2394455898e 0x214406c85490506) (w 0x19cc450869b0ff2 0x3452141c8c10556 0x1fcc428447581b2 0xaf451280f708ea)) (q (w 0xaac46084fd0506 0x2f5207bc01b0ce6 0x8fc22a80f707b2 0xdf400d84db098e) (w 0x3642a487cc81ef 0x1004464423f82d6 0x131c394858b1a52 0x8fc39388508507)))) (q (q (q (w 0xa0c5ea82ab1182 0xdf426388c701ee 0x27c45ae40f78036 0xa0e2d7859505e6) (w 0x2afc07e83e50f1d 0xaf6263858b09b2 0x1c9c179c14910a1 0xaf626382bd0026)) (q (w 0x10cc53d83870471 0xdb43938851047e 0x23041558cd10d26 0x1a4c43d84c7118e) (w 0x25f40bf84fc8473 0x5c339823903da 0x5fe263869310f6 0x8fc428843d0fe5))) (q (q (w 0x40443e86551182 0x12ac10443d982d6 0xf644ee800f002a 0x131c463817f1192) (w 0x19cc1318016801f 0x3e263800f0cea 0xdf4007843d05e5 0x1574181400f898e)) (q (w 0x98e30d817f86d2 0x8fe49f823f0b79 0x36418b830d0601 0x98c11f89970006) (w 0x158a11fc86905d6 0x67c02781ff02ee 0x27c3d68b9c809f 0x1d8c34981ae833f))))) (q (q (q (q (w 0x3f467386f50612 0xbea131c369039a 0xbb20d0c4330342 0xd0c1398a0b0a7a) (w 0x9942ae800303e6 0xe7c00182e70aba 0x219c2a482e084cb 0x88c1078265068a)) (q (w 0xc1f5893d170a 0x5c00c801a8447 0x157c2ac80138026 0x661a38884802f) (w 0x203a132c7dd1181 0x114400b86d30dda 0x12dc5ea42e18b0e 0x19c413b86ca85d7))) (q (q (w 0x2e2c17542ed8846 0xbae28b83a71aba 0xbee43488ef1085 0x6a181c4ad0b51) (w 0x2ea18bc84b10fe 0x145c18188691b92 0xa2430d891b01b2 0x189457940bb9236)) (q (w 0x45e51581168687 0x83a1a2c6931846 0x10121ecc46505d2 0x1b3410784c90072) (w 0x213428b89e505d2 0xecc3c944018b0e 0xf620c3c67d030e 0xe9c00943b3909a)))) (q (q (q (w 0x101617483d9909a 0x1a6436480ab1af5 0x13c0eb40ab895a 0x75e33b86c6809f) (w 0x3bc4da4455896e 0x4041388dc488eb 0x1b2c6bd81870036 0x1bcc37a84fb0cee)) (q (w 0x12dc2c38abb066a 0x1ef41b48d310026 0x1b1c3378d7a830f 0xae4137869b1532) (w 0x15e02b832f0462 0x91405984590159 0x2b63438d631306 0x15243ac87f910a1))) (q (q (w 0x163462a42318a7a 0x8ec6b1805509b6 0x9d403d80b30036 0x9b4289407b8346) (w 0x9be03f801a8167 0x53c4d64045808a 0x1ee215cc5f904e3 0x1f6c3ea832f82ee)) (q (w 0x26fc29a80fd1066 0x3d40718304866b 0x26fc3ef83a881c7 0x3a405a43a98532) (w 0x26fc071830510a6 0x68c03781d4816b 0x68c080874880df 0xd241974101937e))))))))) (q (q (q (q (q (q (q (q (w 0x2f520d1c535137e 0x21413a8095056e 0x53442888310e56 0x7d40f984650292) (w 0xb9407e8435029e 0x11403d81e683ab 0x4b407f8513107a 0x27d434387b50906)) (q (w 0x1cac6f3858d08f6 0x7cc0fa814710ba 0x24cc17280fd086a 0x11940ea88ff118a) (w 0x11c15c8729008e 0x3fc037881e80f7 0x15c413a8cf904da 0x53439e88511062))) (q (q (w 0x25cc463817b0292 0x234446088bf119e 0xb9407e8435029e 0x1b8c2a2412d80f6) (w 0x1ebc66c81730f32 0x11e20b9c1271356 0x5cc26580a501a2 0xa410084091336)) (q (w 0xc74520824d086a 0x24d438c82e501fa 0x24b447f88c51266 0x13c4015812d121e) (w 0x1ec38283ff008e 0x4b6023827080f7 0x4b4048c0911239 0x1a423e407b80f6)))) (q (q (q (w 0x158a096c7d70346 0x6c03f817d0426 0xf3c31c8119019e 0x2d40fa81770e2a) (w 0x3f41a5849d0202 0x1ec232807f937e 0x40604e89ac819f 0x1ee023807b019e)) (q (w 0x26fc39485350259 0x35427384c4819f 0x4740108ba48233 0x1a2423b40218ef2) (w 0x14fc0108b48825b 0x38c08183a88043 0xb9438a843b016a 0xafc1cc86de816b))) (q (q (w 0x38e2118457071a 0xa520b9c2ab0025 0x1f04277830d01a2 0x5f62a38399006a) (w 0x9ac027826f0ac5 0x108c07383cf058e 0x115c4df8715053a 0x274c67e831e809f)) (q (w 0x20144df80b50532 0xeec07e878e83ab 0xa0c220849517aa 0xdf451288c71782) (w 0x1ec3548735098e 0x26b438c87031176 0x22fc46088c90c16 0xd4c11041e7829e))))) (q (q (q (q (w 0x5ec2e8803502fa 0xd621182770ce2 0x8864c680fd0869 0x882135c48f0af5) (w 0x1ec05f88c7006a 0x22fc464860b135a 0x53c46081e711a2 0xfb41e58a28806b)) (q (w 0x13c071885101a2 0x231c21184570e2a 0x1ec01a89bf051a 0x79c46888bf1182) (w 0x2140524035829e 0x14a401f88f4809f 0x804027810b01a2 0xb9412680fd086a))) (q (q (w 0x2474381892f11be 0xc74014860b001a 0x231419d87d110ba 0x21b41e7885c809f) (w 0xd2c24e892b02ee 0xcd42de89bf016a 0x182c006891d009e 0xd448788ff125a)) (q (w 0xb94725403580f6 0x1e5c0228517009f 0x234331820280f7 0x195421540e38e52) (w 0x38c1a8839f0b2a 0x1ec30d81470a4e 0x38e01a8031008e 0x14f460484cd1435)))) (q (q (q (w 0x122c05e86d30bfa 0x108446885870a2e 0x1c0c01a859101c6 0x2f403d85e6817b) (w 0x1bc41240bd806a 0x42c0bd827501c2 0x214172843519f2 0x25a410181ce80df)) (q (w 0x1e41cc88e10a7a 0x40c0c08781011e 0x32403780f5021e 0x149c18e80310296) (w 0x394089406f8fa2 0x52c06480850cca 0xc449382e500de 0x81448f87d10a4e))) (q (q (w 0x11c18e807b124e 0x1be05e80350062 0xd4037807b0841 0x2f60f8836080df) (w 0x1bc018807b11f9 0xe9c03f406f806a 0x38e037809c80ff 0xd4071807f0841)) (q (w 0x1ec01a406f80de 0x5640b781d080f7 0x1b8410082b11bbe 0x3cc09e84350dca) (w 0xb944da80ef01e2 0xf0c38c88d70e52 0x107a03fc705121a 0x1b8426a87bf19b2)))))) (q (q (q (q (q (w 0x8b409e835d0dba 0x1702071c7190786 0x1b844f187bf0d56 0x246c09e80e30dba) (w 0x244c48688d700fe 0x38e47d80471232 0x1e7c5a5868b1bc5 0x1c4c4da831f01e6)) (q (w 0x246c42c87291a8e 0xc7418c831b061e 0x245402380e3061a 0x23ec48683c31232) (w 0x27446040e39226 0xd446080e301e3 0x5a037c06f00f6 0x3ac30d40e38b92))) (q (q (w 0xc4037807b02b3 0x5c27e416f806a 0x14ea0bbc4c70cea 0x1a6c00981ff060e) (w 0x27a4263854102ee 0x158400941778912 0x1bec56483e4839f 0xb944078d4d0606)) (q (w 0x7462c3806f0a2e 0x32404280950289 0xee20a2c3ab0296 0x43c21a82ed076e) (w 0x80c25b85610f02 0x1f4429382e5028a 0xc4037816f00f6 0x35fa0a2c09d006a)))) (q (q (q (w 0x115c1068013095a 0x5c369416f8846 0xc3c1158de2802f 0x3cc3cf8b4b0632) (w 0x35644da831f00fe 0x1ca40ea85c90742 0x24341e1860b122a 0x15f42bf88dc80ff)) (q (w 0x24442d7882b073a 0xb9446b8299016a 0xbdc079893a83ab 0x179401281910456) (w 0x135c4e882b30b82 0xc7409e86e50dc2 0x1fc584891b03aa 0x235c48a86a905ca))) (q (q (w 0x24341e187190c16 0x51447d891300f6 0x1082012c03500de 0x96012803503a2) (w 0xda4353823d0399 0x212201ac2c10dae 0x6c21a8039029a 0x24d40bf848101fa)) (q (w 0x1be012855d006a 0x391203dc0351215 0x120407e801b008a 0x217203fc55d02fe) (w 0x6c21a80391b5e 0x5fc24080fd00fe 0x1bc00187d10aba 0x7b4180406f804a))))) (q (q (q (q (w 0x2a740374145926a 0x7b40bb406f804a 0x1be202806e82ff 0x94487807f0f41) (w 0x15741c1406f80de 0x1ba03fc28106d2 0x52442d406f880a 0x3ec022801b13de)) (q (w 0x34012855d0902 0x3448e806f008e 0x11e037851d008e 0x12040b180450ac5) (w 0x57406c83270016 0xe2c2ae821b0a8e 0x342fd80770502 0xdc402386a90312))) (q (q (w 0x1e82005c06f004a 0x120407d801b13de 0xfe402f855d121e 0x182c1e1890f0936) (w 0x243c10d87a0808f 0x243402389190502 0x147400588fb1226 0x11d2005c06f004a)) (q (w 0x99c023c795145e 0x15741b4838304e6 0xc447d860b0786 0x9400585e701ae) (w 0x2e012800300de 0x2c28c808b009d 0x3c15e80f6804b 0x116c009400f91a2)))) (q (q (q (w 0x13e263872707fa 0x1be265836b0805 0x24207bc14f1239 0x746012815d829e) (w 0x22c1728ae50225 0x44e00580330a36 0x33a20e8c02503a2 0x255401383891506)) (q (w 0xfac0a082c906aa 0x151c26788cb0e0a 0x231430285ff0c36 0x10844d687331186) (w 0x9400581d11192 0x5060a7890e804f 0x75601381d19182 0x9401381131181))) (q (q (w 0x70c10b402783aa 0x208c22283870396 0xeac69885830b0a 0x44e25e82ed13a6) (w 0x2c9a0e1c0270139 0x146405a8081068e 0x26b205ac9bf0116 0x96006802501ee)) (q (w 0x662c380191b61 0x215421386bd0d71 0x9c28a80188397 0xd5c00941d58016) (w 0x346c28a85610ab6 0x75401241e78b0e 0x149c39080a6804b 0x7e40ce87c8814f))))))) (q (q (q (q (q (q (w 0xa64218845700d2 0x940804069937e 0x17ec05a4025804e 0x2d6013800b004a) (w 0x4062a38a5b0821 0x42828605124d 0x23dc03482f2833b 0x9c00581c3118a)) (q (w 0x44c48f4027804a 0x179c30285ff124e 0x9405a80270062 0x70c46040258016) (w 0x8f40ee4025804a 0x165c301876304ce 0x198c00940278e52 0x1a6394840708ca))) (q (q (w 0x2d65f682ad1441 0x44e49683671239 0xfba0e1c55d0aad 0x64412c817b042e) (w 0x19542f185e10ba2 0x13441c28285024e 0xc941cc86dd0dc2 0x4042778411062a)) (q (w 0x40638187190a8e 0x7720bdc27f06f5 0x9fc044817b01ba 0x15741bc40898aba) (w 0x2c0e1802481bb 0xf4068810082f7 0x3ec013801b0c36 0xffc2ae808b0902)))) (q (q (q (w 0xfac01283630226 0x5ec00689211246 0x13aa080c00b0862 0x2fb43a386dd055a) (w 0x1c0c2d087b10cae 0x37430d41d5801a 0x40448f81d501bb 0xd8c0bd8113001a)) (q (w 0x40600583eb004a 0x11b408182730869 0x6041d8803d0ac6 0x120407d8827007b) (w 0x9540ce855d0116 0xd8c08085fb0c0a 0x5ec00583eb004a 0x35e01880d68203))) (q (q (w 0xc012817b0202 0x53441c4101804a 0x243c00580890207 0x22601283690202) (w 0x70c013803d0035 0x10c4045848101f6 0x9e00580250aba 0x53441c827f17ad)) (q (w 0x243c04489ef081a 0x6c2ae800b0116 0x94080848101f6 0x3f44f58102807b) (w 0x15cc19140898a32 0x3bc24c84f709f2 0x1c645d5809f0ae2 0x246c32b80a2813f))))) (q (q (q (q (w 0x2454044890d013e 0x6c00e803d10b2 0xd8c2ae848101f6 0x244c00583eb004a) (w 0x40448780271222 0x1cc20583e8807b 0x22c1d9851b01f6 0x1ef40f5855d0152)) (q (w 0xdc4013803d04ca 0xc00580250202 0x2e012807f004a 0x364327854908e5) (w 0x231c05f88d0804b 0xf841214027917e 0xf611d85f30bea 0x26b2039c3371321))) (q (q (w 0x1fe45f88cf0c3a 0x3f4172816d01a5 0x10b42d98241034a 0x127c21b883c813f) (w 0xf8452f870d003e 0x24cc47f83bb07ba 0xf9c0d282e50a4a 0x167c0a3893510ba)) (q (w 0xb5c37c892b008a 0x82404f89d90a4a 0x24cc14380fd05ca 0x28e00581a5029e) (w 0x1be4463864307cd 0x82404f82d713b2 0x23144c6849b01fa 0x69405188bf119e)))) (q (q (q (w 0x57403f409f8016 0xb94286407f813e 0x27e2c3851701fa 0x28e00581a500fe) (w 0x2c4c02c82e501a5 0x16cc2168aa90082 0x1d32054c00b034a 0xb9416a868101ca)) (q (w 0x17b44bc84fd0dde 0x192c293842909a6 0x247c2cf839f0c36 0x23f4493861d0152) (w 0xc40d280a30842 0xf3203fc00b00fe 0x6d40ee821113a6 0x694235808b05ca))) (q (q (w 0x1fe005807f0117 0x266201dc03b1ab1 0x28e34985dd1142 0x131c11c887b17a9) (w 0x129a054c69311a2 0x3d41b68045070e 0x175c1728ddb05a2 0x1163498433034a)) (q (w 0x4a03fc07f0016 0x1bc41a2874b096e 0x3d60cc85871a52 0x2c1b481a50399) (w 0x114411140fb80fe 0x1c342b4410192a2 0x1a3419e81670b16 0x576228833f0e26)))))) (q (q (q (q (q (w 0x240451b80b50409 0x1be423f40b59212 0x37403f416d8726 0x194c47e40dd81f6) (w 0x17ec216800d123e 0x5b402c804082f7 0x15740d2836905ae 0x31a0c0c3930df2)) (q (w 0x2c0c085fb02f6 0x9cc0ee40c780fe 0x1a8400f84130106 0x1be415085d707b6) (w 0xe4c0b689af0fda 0x11ac1b4855d034a 0x1fc0058547018e 0x3bc119847e8107))) (q (q (w 0x3416b86f90bf6 0xda42ae81a50726 0x1fc0058083123a 0x4a041c0dd01f6) (w 0x31e349887b034e 0x166438f85711a51 0x31c30d85470e82 0x2a642e5848d0caa)) (q (w 0x10cc0b08c230d86 0x2c04182810d26 0x2aea041c07f0e06 0x20c06b83930dea) (w 0x1d203fc00b00fe 0x25cc46340758532 0x1d40054083917e 0xa6c162407580fe)))) (q (q (q (w 0x1c540d083ed03fe 0x10cc2d9840f08ae 0x126c1cf8446818f 0x68c4e982d081bb) (w 0x186c14c89bf034a 0x3ee03a807f0016 0x34940ff82a3003d 0x1c5408384430342)) (q (w 0x10cc2d9840f08ae 0xa3445f401f82a6 0x26fc029808b118e 0x1fc00580fb029e) (w 0x185c04588fe81f7 0x247400680531256 0x1fc005807501f6 0x41e14c839281f7))) (q (q (w 0x3ee005807f01f6 0x33a00bc587002d 0x184c47e40cf80fe 0x26fc029808b123e) (w 0x3ec018807f0016 0x1d449380cf0c36 0x5ca03ac0fb0062 0x71406340cf8b92)) (q (w 0x66435a816f003e 0xc409780a6803f 0xbfc25b86c10caa 0x15bc4c3821f060e) (w 0x28ac1a286c1070e 0x220400984b71532 0x3d4067861b003e 0x1d434984330332))))) (q (q (q (q (w 0x41c07d807f0016 0x74400fc00b00fe 0x1fe0a788c080eb 0xda40d281cd02f1) (w 0x1d603a800b014f 0x2efc37782bb11e5 0x15aa063c5ed0ad6 0xcc2f680c70e26)) (q (w 0x2304172842909a6 0x2c0d2809f014e 0x42a019c01f00ea 0x3440428079021e) (w 0xe64201883902c6 0x32fc32b88770cce 0x21618e861d05ca 0x104028805901a5))) (q (q (w 0x6942d9842d1552 0x128c09185268083 0x244432b80850806 0x27c019891b0082) (w 0x29c04588c111f6 0x7c48c807505ca 0x1612019c00b034a 0x11401940418b06)) (q (w 0xbc46040338016 0x26fc0d2810705aa 0x7c019800b0532 0xdbc2dc8a2c8017) (w 0x25bc166401f83e6 0xbe16b82d30ed2 0x174437b82110165 0x1d642b283b50316)))) (q (q (q (w 0x1fe401789d30cf6 0xce3898729003e 0x82c1f886e302b5 0x1acc24b85eb1116) (w 0xd7c3b486871ade 0x1ca439a835b06ba 0xc2c002404584be 0x654408853d09d6)) (q (w 0x17ac335875909a2 0x125c24886551322 0x1cd43818d6f0d66 0xc3420b87a704be) (w 0xc2a002ce2d061e 0x359c1cd4051832e 0x1a2451687af0cf6 0xc3418786870d16))) (q (q (w 0x1147168417000a 0x1c4c3d387290e06 0x16005825f00a2 0x11676e865100c9) (w 0xddc022816503f5 0x1ca405b8759061a 0x159442e405984be 0x83c33c8059028e)) (q (w 0x144002858d0b16 0x97c3d3892b0e26 0x24b449988ff01fa 0x40158703029e) (w 0x160058b0707fe 0x17200fc01f005d 0x634088852905f2 0x140a780598a32)))))))) (q (q (q (q (q (q (w 0x1600080f70016 0x16447f80510089 0x44c4fd831d05ea 0x24b4499893504be) (w 0x140a788df125e 0xaca002c00b0e06 0xd6c52640458232 0xa44178804480b3)) (q (w 0x281409680bd1692 0x22fc24d813f00d6 0x11630f83ff0e06 0x17636b85c70fe9) (w 0x4b41b087cb1691 0x4fc0f281e1140a 0x17445f80450936 0x1642b8858d01fa))) (q (q (w 0x116000802b07fe 0x195433d870f0d61 0x139c00440598e52 0xc3451682b3015a) (w 0x14f41188d6b03e6 0x22fc24d87290e06 0x58c36e87d88013 0x1d614882b105fa)) (q (w 0x21615a83af09dd 0x1a943da8109005d 0xbe07e8769015a 0xcc02a8a09015d) (w 0x4400a80ff1be6 0x274c04a812914ba 0x1c3404280d1005e 0x4dc03a830d0eb2)))) (q (q (q (w 0xbbc14880090b32 0x1c4c07e84710e52 0x19c418849b00b2 0x2c30f87a7118e) (w 0x2600288bf0e06 0x7da008c3c70e59 0x2442880d90626 0x126c03583ff0e06)) (q (w 0x2c00288bf0022 0x1940a487c48013 0x4400487af0ca2 0x1c0c45f849b00d6) (w 0x401583ff0e6a 0x260058005008a 0x1ec34682e70271 0x395a00ac00b0e6a))) (q (q (w 0x2424d82010e1e 0x187c3948015117e 0xfd2004c00b000a 0x139c0108811022a) (w 0x19415880d50232 0x4424d81e50522 0x860938520802b 0xabc34481191691)) (q (w 0x5401081651cae 0x1c4c33c8d6b061a 0x1ac2cc88c70a7e 0x214424d87a7087a) (w 0x110407e805d117e 0x16342c581490026 0x1438180090ae2 0x2c30f83ff0e6a))))) (q (q (q (q (w 0x3b22004c0010056 0xd343fc8a2d047a 0x10f42d280990262 0x28741e288510236) (w 0x13341ca89c507a6 0x14446f98c890df6 0x14646c28729157e 0x6c420d401581fa)) (q (w 0x21c090877f096a 0x53400988511062 0x361400a858d0292 0xd4005851901fa) (w 0x2322004c0050012 0x260028009006a 0x2400ac7dd1185 0x152a004c0050002))) (q (q (w 0x1f9c3d3893d00d2 0x540048945119e 0x6002800b0002 0x9ac2ba839b0fc9) (w 0xffc39e84090022 0x133420840098a8e 0x484703850f01a2 0x20c400488bf0a32)) (q (w 0x1f4442880fd029a 0x1446488c311a2 0x2c300802b0002 0x34450f83ec8023) (w 0x1b414786ef0216 0x120467388490172 0x19c1b480fd05c6 0x1c0c3d38009127e)))) (q (q (q (w 0x8600586010056 0x2e467c86ef0315 0x5f407e82e319ce 0x1f440a68857106e) (w 0x8448580b506d2 0x2c30f800108e2 0x27ac41440218022 0x146407e82e3005a)) (q (w 0x84008814d0292 0xbe18685088043 0xa3c14f84531262 0xce1718ce71a7e) (w 0x35428489f90f85 0x9243e6830d064a 0xec403c81630586 0x20ec019874d003a))) (q (q (w 0xffc004814d08be 0x247c3e8885b0a8e 0x2c300861f0392 0xac00080210c36) (w 0x26008800b0c02 0x240c00f85710e79 0xb8c67385570dea 0x24844a3836901fa)) (q (w 0x180400080110012 0x35409a40098016 0x118401b812a8023 0x1ffc29b818b071e) (w 0x5f42e6801f0ba6 0x2e437a86ef053e 0x3f4171848119ce 0xfac23888cf06d2)))))) (q (q (q (q (q (w 0x340c487d110ce 0x44a880bf127a 0x1f9c00589450c1a 0x2c2000c009000a) (w 0x23b4130883d012e 0xb42ab898508e2 0x1f440e4885d1256 0x174009823b126a)) (q (w 0xa7c00f858d0b16 0x339c05c86f50dde 0xd9c07e82e3039a 0x2c49689330226) (w 0x1400088c506d2 0x1e040a388688003 0x261d98000800b 0x1acc71686551129))) (q (q (w 0x27d4526868706b6 0x314064402184be 0x26bc0a582d9020a 0x1acc32a896d13ba) (w 0x8f411b86871ac6 0x80c12f860314e6 0x1834010858909a6 0x230c493800b0bce)) (q (w 0x38b433f8894805b 0x80c016835b13a6 0x183446189270042 0x23f2016c00b0bce) (w 0x1cc46b7852b0922 0x72c20f84690d12 0x52c1af835d0192 0x97c306892311b6)))) (q (q (q (w 0xc449380d71186 0xd600585e71336 0x124423383ad08bd 0x35bc25c80970caa) (w 0x49c06481cb083e 0x11040a5835f06ba 0xd42c482030e62 0xbd448f85271336)) (q (w 0x19643e8831d13f6 0x248c46d802d0c36 0x230c12f85e70c1a 0x4018892701ae) (w 0x107a000c00b0012 0x14f439884a308d2 0xd740a580c90a56 0x3992004c2f506be))) (q (q (w 0x92c20f89b3062a 0x18c524804b037e 0x1f9440b839b0f16 0x28142ba81370fc2) (w 0x1cf420483ff04d6 0xb62016c61f0936 0x35ac37686ef0672 0x1c343fc80358caa)) (q (w 0x1a1c34f86a10d66 0x51c1ad885d0ece 0x97c394861f1c5a 0xd435940378016) (w 0xd639487670d0e 0x38408d83e10f1d 0x254099812f0a52 0x3f401a836d13a6))))) (q (q (q (q (w 0xf7c2948128806b 0xdb404a85b314ba 0x1d9c516828b01fe 0x1c3434f85f707ba) (w 0xc6c42e80a5006a 0x40a78037061a 0x97c39480fd0c3e 0x289447440358016)) (q (w 0x15d40394037918e 0x1c4c118859904d6 0x195424d83ff0b6a 0x6442d680dc808b) (w 0x231c0b58a170a9a 0x28b41b78201008a 0x13fc35c86870ece 0x231424d87290bb2))) (q (q (w 0x114358404b9756 0x1ca42ec86870d42 0xcdc4bd40558936 0x166413586910aea) (w 0xdbc02282310d62 0x1c4c02c80550ece 0x126c39483ff0bb2 0x29f2022cbab118a)) (q (w 0x21442d6805f007a 0x5ac2a685f707f6 0x231c1458a25004a 0x92c1f18257008a) (w 0x187c000804b048a 0x126c278802b0016 0xd45d588bf118a 0x9600080fd0c0e)))) (q (q (w 0x1a8435987f913ad 0x3440ef40358d0e 0xf614782a10566 0x6b43fc85290265) (w 0x1c3401e82d90356 0x2941ad885d012e 0x24aa022ce2d028e 0xa241f081ad162e)) (w 0x25c0d10a52 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,131956831068213),(1,1581108),(2,9298172435774640717889),(4,21925033696004681219992378603549343571571693232169),(5,40),(6,6980034645),(7,596756620103145844678716817461),(8,50583239565331),(9,14631420108),(10,139102582915136),(11,1139544861244580046),(12,123709555400756),(13,9798992004),(15,619042563678369206433966653590),(16,42041399458568845249919093431930888233),(18,5132043908650766820920664169029685),(19,5111731781231510079123517793108021),(20,46733271146501),(21,876630),(22,20771479608898642668863410878359707689),(23,12953452605),(24,15100207189),(25,67707741974159982657716277),(26,626469901719511033483226841136),(27,4624884623680571655880621641080873),(28,106114483101829),(29,1139543212379906248),(30,626459623931299189347276259381),(32,1013432526067843276),(34,189339001193896801619032864321272949107980000410640425),(35,477900472172100673021447692358),(36,76472675126447617643716628),(37,323987199310903819553665594186758768468009),(38,972881985465892996),(39,139104395911325),(40,463910897015136263),(41,15504023604),(43,72846267070916750028054580),(45,15435571252),(55,20771540470982128857504572824577474580),(56,468412297619251205),(59,8322211925),(60,882795697455374469),(62,7969916788280344584325),(63,12885696596),(64,972895730502402196),(65,564561111289226873199542313024),(68,968384433152073812),(70,1139536614907429021),(72,15034138720),(78,532532),(81,1139544862318461159),(82,15033565249),(84,596756922814319714429095911488),(85,596756620472148321934062755881),(91,139104597278911),(92,124807321944214),(93,41875570485079451153790747331587907625),(94,3910998008641085620268),(95,37782769240641387679522869),(96,117653516058676),(97,72846562326921515114274992),(100,123709420601360),(101,37782769240639186508480532),(102,1315901875013570764798486632463878536372232228),(107,123709421002837),(113,139104395993309),(115,10537312308),(116,10000310324),(117,9335137992516649533505),(118,8523364146483743998084),(120,12885590068),(122,1085495069049102551),(123,123159664312385),(128,39881525674731564520921555680440787017),(129,9664471124),(134,118210990080135),(136,67707815860243507650396256),(139,75868987583445778883543217),(142,262470492295739760873408970758),(143,1085494519158989007),(144,7933005284632152948881),(146,1031441974760751156),(158,56630687973449),(160,15033073729),(162,8892366594600554430560),(168,16175128769),(171,9335137986467590750260),(172,8892344071100228616257),(174,76473413568238098923053249),(175,4353900032386247565359),(176,1085494518823264352),(179,139104597156028),(184,4612140932571314167849),(186,4612235521360111845453),(187,1139543211977138364),(191,1139543211977138369),(193,131956362371276),(194,1085493966987051196),(195,596756620472184350732222595113),(196,117655261069376),(199,8707655931444088373309),(201,12819341489),(204,132506655138011),(205,1324114368627269641),(207,477875988730677551899395661865),(215,1035923583015108649),(217,67793163363561775000773786327532978220),(220,1085491220154351761),(227,554003234286264358),(229,170159960996672405586308530137545950216236),(230,118210453553318),(231,1013431426824650909),(233,623988277804234892915739033653),(234,4340913537819722923058535999381557),(235,8892402614602286104749),(236,55531041890309),(237,132506655113409),(241,15101255881),(243,1085491219684466845),(244,123708011053128),(245,123709689569481),(246,139104395731133),(247,1085493966987034808),(254,35667149065323534828773383),(255,12483674284),(257,123710025072726),(259,168799330070611756824142206481096799272996),(263,131956026753228),(266,8855234388183684874281),(268,8265109680521260826688),(271,138554371768461),(279,132506655056073),(280,42041906573284950277145126338453741632),(282,7674773355910401163398),(285,13825794191),(287,623994624701609288176048545877),(289,16040190086),(292,563000534983155748),(295,454892702644117542),(296,9335137994716412035158),(301,4949492321115697447272464794386473),(305,1085485720649383977),(306,16979230784),(308,8523395679381542650006),(309,53332488609865),(316,8892371098201658761312),(331,619027447788554420687454470192),(338,68174016315420),(339,16779165868),(343,32988905898004),(353,68723436593188),(357,69521647351997886754103337),(359,1040450275608486089),(365,139104395911220),(366,563017030140862524),(367,1515572),(368,139103724904663),(371,76468395468302923394883625),(372,15101255885),(373,596756620472206876977166549056),(378,4612194960923569856553),(381,76168082578369572420198453),(384,132506587766972),(388,137455128289455),(389,328789163828887559),(392,37783211890426168165752885),(395,8892362091552159899794),(400,3800484189481346703401),(404,127008694264015),(405,72846304058932653953048658),(406,8892339555405973422121),(408,106115557081245),(409,999917324709453876),(413,1085490668384518240),(415,139103724642493),(417,8892402627248280838349),(423,1067421839351357493),(424,139103523487844),(428,123709957996637),(434,12953575596),(437,33853944789819433645621292),(446,1139543212245573696),(450,563017031415865413),(456,4612172460519162650677),(458,116008275722372),(459,20771479608894108053220108665159532580),(464,1139534415615606868),(469,16175055020),(478,277331515718263861816842534956),(484,262474421489161483201370275844),(488,4612140935321771057205),(492,1035951623783416008),(510,139104395698333),(511,67),(512,8855477610603995529409),(514,126458938450120),(520,563003285440184340),(522,8744729581171271843976),(524,8892371098198369665120),(526,3726625152293264719880),(527,309519165997544756919495245870),(530,132506252460233),(532,139103724904655),(535,1040450275608436902),(540,414377899861377029),(543,127008023060627),(548,1040437073750261812),(550,35667148993257142550298631),(554,8892402623948134940845),(558,1080973871396167761),(561,8154397742013869072520),(567,1139534415614607388),(576,1581203),(578,901254202544546668358113001492),(590,14429839412),(594,116011966808201),(596,4280131070491999150116),(599,1013429776952729684),(605,7121271971552024690845),(617,1139534415615606849),(623,123154966773825),(625,37783101295547710209122345),(631,50583239688212),(635,51682885550102),(637,132506252402860),(638,139104060407996),(643,8265145763751085457574),(644,12953551024),(659,123709420699676),(660,1008892638194090080),(663,33853944789817235360546820),(667,122608030015634),(673,102815881281686),(681,170161456479584663999728471862468642512942),(683,131955825385656),(694,9003096601389707141321),(697,531478088451285014),(699,8892393618949245837488),(704,15436791927),(706,1013429777288773836),(713,1315893708569132548068715563213403113769811972),(714,486445391383535689),(715,139103590424767),(721,3726571094802407170056),(722,112710479159430),(731,106110388863028),(734,16912449588),(738,118210252128422),(740,139104395993295),(749,123151678365780),(750,139104396091623),(755,126458938441830),(756,13429734148748914237484),(758,139103724609693),(759,132506050895924),(768,62128246136873),(771,1040453574143320214),(781,16913186940),(808,14647097636781151133702),(816,68726255427661),(817,1139548160047816861),(818,972878684515082353),(820,287234129043011769866463117318),(858,132506655170726),(870,8855477608954795319428),(872,68725651431484),(894,455599717226260582550557196340),(902,1139542661952815261),(910,3837386689776091471910),(925,1085494518890438832),(926,4612194978517903646793),(931,68726725247036),(934,10134519894),(935,3099179116718851145732),(942,869289845570257029),(949,1040437629144105110),(950,589329282504707858800415850583),(951,851235858467405865),(953,4612100396326377136148),(954,1751958533056086060),(955,127558852845743),(956,1842008532686258180),(957,70126220964803586600640577),(958,2656412220204165152772),(960,123708816728197),(964,562979093835259945),(966,20771479616326887109168025268530839593),(967,120410953269398),(970,869295894830612630),(971,15101255827),(973,12751913012),(976,10469777492),(977,3252519),(979,3800484189480675614761),(980,3689691127350883926025),(983,1783483730447679532),(986,1076479072627450006),(987,277330607695589446404865884176),(990,15101288641),(992,563003285440069692),(995,563017029335531597),(998,414377898519330836),(1000,68725181423645),(1006,2072769),(1011,131948912115776),(1012,1080985970789564566),(1018,12953370774),(1020,139100905914525),(1021,7379161551928325472338),(1022,1135011021691519029),(1024,139104395968564),(1031,123709958054098),(1036,8523409190731657134287),(1037,900800198816596040),(1065,11141300276),(1066,68726725238869),(1094,1085498367650955455),(1101,12953567408),(1102,127558852591791),(1105,70126146709437536547643445),(1140,3837377668281373466665),(1144,125357748199465),(1146,19275956037725488262696618093675855876),(1176,106115355779217),(1191,132507124637873),(1201,463922444504735766),(1205,51682885394454),(1206,139104597410012),(1214,132506654875825),(1215,127008023134409),(1216,119303454752840),(1218,119303454769224),(1219,137455128600766),(1223,132506722296001),(1229,68725584339004),(1232,16174817437),(1235,132506252443849),(1237,262470492037476332793191841836),(1244,10134519892),(1256,562985691106394148),(1257,1564844),(1265,562985691710398512),(1268,139104194666711),(1273,1581213),(1276,2150190453584585897409895756611588),(1277,4612194960922965811241),(1279,139104396026044),(1290,3837377660034230853670),(1294,436895898602479645),(1296,563009333559468052),(1298,8412616123095850721344),(1299,106115624206397),(1303,16845750444),(1318,16980361406),(1322,574473393843658247406673633301),(1328,4169419059958408093734),(1329,382843355278901268),(1335,1013428677172764817),(1336,2150098845719447346883892655210500),(1343,936828446616682629),(1344,1751958533525987372),(1354,549702806031294986360667471910),(1355,4612194980714980483113),(1358,16174997697),(1360,1044962122311213191),(1361,9003096602489420095684),(1364,1044962122512515238),(1411,126457259827241),(1418,51682885672982),(1429,131956697014313),(1441,126459138875433),(1443,8892344050210917417096),(1449,792725353370058887),(1457,132506050871468),(1486,454896551270432809),(1489,4612172464368527310884),(1492,463926291520200745),(1494,752191854459879465),(1503,76473413554722349822222484),(1528,563013731270230075),(1541,563013731270139949),(1543,563013731270271035),(1550,508966138500735047),(1553,1085495069048963248),(1559,132506655113406),(1562,1085494518957662409),(1566,1139544861311647922),(1569,132506252402833),(1570,8892402629995650195601),(1579,1085495067505197165),(1585,8892371097102147199126),(1586,130857119236286),(1604,999917878962102407),(1608,8117490733720443977873),(1619,85770296369245),(1637,122060287959250),(1640,139104396042430),(1651,12953469078),(1660,828748653166469253),(1673,68725986992195),(1677,8892344075504718635209),(1680,1085491220154384529),(1682,1044962122311262409),(1684,137455128600798),(1688,132506252337342),(1689,16980492460),(1695,8265105216507273707665),(1708,139104396026076),(1725,1049465172316979241),(1730,120411020517526),(1735,72846562344937562689806512),(1757,1085494519158989001),(1772,7896107245602079424593),(1785,122060287959187),(1786,9335137996365947863216),(1795,968384430870790289),(1821,8560257638483816398993),(1825,2150190453584401461496005454520324),(1827,563013732344012859),(1866,468400752277233669),(1873,292763115857453076),(1882,132506655170758),(1902,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2080943 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x12e0258c9109bd 0x44421781ad0a51 0xd402588ff130a 0xc3418d885d0e1a) (w 0x4381814f008a 0x4c07e84f10c3e 0x97c012858d0b16 0x6ac28340358016)) (q (w 0x166461e80b70462 0x126c2d987130cf2 0x15c439488bf006e 0x10bc0d685a4806f) (w 0xf401b85191c0e 0x1c343ee8831012e 0x16342c5801301fa 0xf63ee8850806f))) (q (q (w 0x6b429b81f50a85 0x25c07085a5025e 0x1f7418688311922 0x52401e870d006e) (w 0x187c0008703029a 0x162c00980fd0016 0x1bbc0b340378b1a 0xdc462833f19ce)) (q (w 0x16342c58013006a 0x9607e8001004a 0x6a01ac36904d1 0x12043fa8cf9035a) (w 0x2344424886905c6 0x24d40a7814d0292 0x9607e8001004a 0xde17a835b0fd1)))) (q (q (q (w 0xd2016c5470059 0xb4462403581fa 0x181c01b8035117e 0x23d201bc0fd0bb2) (w 0xf041fc403d8ca2 0x23fc022c49100c6 0xf401f85291c0e 0xd7c1ae8edd1356)) (q (w 0x266c052814f10ba 0xc744fd82f50052 0xac30f83ff0e06 0x8d2025c7d109e2) (w 0x1464043842f035a 0x214445f8831012e 0x11743ae881a80ab 0x1dac2ab81ad0476))) (q (q (w 0x15417184810fea 0x1cf42cc848d0942 0x4a202cc0fd0a8e 0xd0404d85290a6e) (w 0x339c3b581ad053e 0x217417184810fea 0x11040258059118a 0x15c42c6858b0026)) (q (w 0x3f401287d1006e 0x2c27880010056 0xc5439182dc804b 0x1fe43868758806f) (w 0x6ac50e841510ce 0x1bb426684a50026 0x25fc3c782cf085e 0x1ca41eb8519087e))))) (q (q (q (q (w 0x574080404b81fa 0x12c484814f119e 0x944a889330002 0x940a789328097) (w 0x26c2d2812880b3 0xd040d680130a6e 0x1fd42c6858b053e 0xb8c2408ce70ed6)) (q (w 0x3f402c88cf006a 0x12c3e888670002 0x140094025804a 0x3f401a8d8511a2) (w 0x1628b85870652 0x1d92025c1e30801 0xd6c02cc80f0de6 0x2c002858705ea))) (q (q (w 0x1f443c0885080bb 0xca407e8d850026 0x12c002851700ba 0x417085170d9a) (w 0x219a002c0250b0e 0x361400987810fa2 0x1b344a8832901fa 0x1417085870a2e)) (q (w 0x52002c001004a 0x1804002891d029e 0x189c6ec40158016 0xd6c451871f052e) (w 0xc7417a891f0e8a 0x962a3825f152e 0x28bc122848d052d 0x23c01c850914fe)))) (q (q (q (w 0x2a843a683310142 0x189c01987771a4a 0xb40a688fd1076 0x151c49185d906d2) (w 0x247c2d987d110b6 0x1c0c01288c303aa 0x2c300861f123a 0x1400080150c36)) (q (w 0x1c4c33c896c802b 0x3540a5877c804b 0xb9c02481c10086 0x247c0b581d914c2) (w 0x187c0108203004a 0x230c269825f0c02 0x10a4005860101ae 0x80c04b82348043))) (q (q (w 0x23f425f8009010e 0xf4234803f008a 0x3b7406481cb083e 0x52c4cd835f06ba) (w 0xa44fd852713c6 0x236c30f87030fa2 0x186c18e825f1246 0x35c46180010042)) (q (w 0x140058601002a 0x2cac45187e68003 0x1dc49985fb0c46 0x44938031001a) (w 0x274000c00b000a 0x23140a482a4800b 0x2600080050006 0xe5200ac10d0469)))))) (q (q (q (q (q (w 0x2046f98c8901d2 0x8628c82df1996 0x6bc42880e70665 0x127407e88530292) (w 0x2c00080258006 0x21c00a402d829e 0x1cf42cc88bf091a 0x214441880e7012e)) (q (w 0x151c0018149029a 0xb42c681830ae2 0x560048001029e 0xc02980210105) (w 0x13bc357878c805b 0x187c24d85471442 0xb60a7802c8067 0x124c20884d10065))) (q (q (w 0x24000802c8067 0x1f4076402d802a 0xf5c28c8087021a 0x3440a788bf1062) (w 0x1cf42cc84a10066 0x60c2b885470006 0x40048015005a 0x27446240098016)) (q (w 0x2600480010006 0x1bcc39788190025 0x2428b8018802b 0x1446740098002) (w 0x1600080030012 0x404e86010181 0x10e2004c00b000a 0x14c4a2402d9d2a)))) (q (q (q (w 0x249c006860d1656 0x2c00080050012 0x7a002c1410003 0x1bd41718369006a) (w 0x6a004c0fd19ce 0x25c67c893116a6 0x60c2cc8ca70206 0x23ec24d80090ae2)) (q (w 0xb8c673829f0112 0x246424081cd01fa 0x43ee891b06d2 0x144608001121e) (w 0x1ed400b40058002 0xd6c3b2401793d2 0x1bb400b891b05ea 0x2440788c10de6))) (q (q (w 0x246428b801901fa 0x1400580010b0e 0x246c3ee807e800b 0x2162004c001121e) (w 0x1994026814901ca 0x5e48789190a3a 0x1b7426b81750791 0x15cc27c84f7003a)) (q (w 0x6648a80ef1372 0xec45548bad00f1 0x30742a9401b8c4e 0x12ea00ec4e30cae) (w 0x189c00d889d048a 0x5d442c801d1222 0x244c36e83bb0292 0x15cc27c84f70072))))) (q (q (q (q (w 0x245407789b90032 0x53441c857911ae 0xbc159401b85c6 0xa3c14f80d11262) (w 0x5c00d8ce71a7e 0x23041b4848105c6 0x53441c8009029e 0x1c1448789190c3e)) (q (w 0x14486871b0016 0xc07840098002 0x260008009002f 0x23433185890081) (w 0x6e3948009000a 0x196c721876f09f9 0x16bc2e180230caa 0x5ac382861f1752))) (q (q (w 0x2efc2f68912803b 0x1240e080d1003a 0x6c488816b14c2 0x24540a3885908de) (w 0x187c132825f11ae 0x4004800b1232 0x246c0008265013a 0x5a406f401b8002)) (q (w 0xe5c3c382b309ae 0xd7c540896b09f2 0xc7437f813b0286 0x245438d82f513f6) (w 0x2464002890d11ae 0x51c005801b0002 0x83c0498a7e800b 0x3e44dc84870486)))) (q (q (q (w 0x1e541538765095e 0x1ff41098a2f042a 0x27cc1b4837f0706 0x1446087bd05c6) (w 0x6c39a80090016 0xda444d40058002 0x1412f88c1048a 0x5c000800b1232)) (q (w 0x1c453140018002 0xcea002c16901b6 0x261b88001029e 0x45838cd11215) (w 0x24fa00bc00b0c46 0x18640008b4319a2 0x3c0c4401b8016 0x612007c0770d52))) (q (q (w 0x4668800f03da 0x7bc198823e803b 0x73417181a9035a 0x2c00e88d104c6) (w 0x1dc00086a90312 0xcec13c8144803b 0x1aa403b8189003a 0xdf44a3401d8002)) (q (w 0x183400b801b1b76 0x217a00bc0010016 0x2400e401b809e 0xb6c2de401f86b6) (w 0x435480770312 0x7e004801f0047 0x1442948e0711fd 0xf476e402f807e))))))) (q (q (q (q (q (q (w 0x6442e2403386be 0x5943c481bb051e 0x168c0c88418806b 0x381c47f80630616) (w 0xfc0178529125a 0x217407e80350066 0xa41ff814f014a 0x1f441ad87030002)) (q (w 0xac00f831d0016 0x36ec495402f89e2 0x1864496803591fe 0x4017860d0c46) (w 0x53c048800b029e 0xe62b68012805f 0x2182017c02f0139 0xef201fc8c91342))) (q (q (w 0x112c0b2852f04d6 0x1f044cd87470492 0x472020c5470052 0x14bc268826b0616) (w 0xab4510841109de 0x2f411481bb02d2 0xffc0208325062a 0x2f2021c5470022)) (q (w 0x5c41618229064a 0x151c021816b142a 0x231c6dd88be8087 0x186401f8045931e) (w 0x10c2fd860d0c46 0x4354800b0fa2 0x1e6a021c4f10056 0xd6c021804981fa)))) (q (q (q (w 0x704114819a8087 0x10a025c16b142a 0x2c5200fc01f005e 0x7c0c485790276) (w 0x7e01780010d52 0x18340068a9d1239 0x7c4628161125a 0x7e000800b005e)) (q (w 0x1d1a017c44b06d5 0x10e2a387c10bd2 0x1362a384851441 0x151c510852f09dd) (w 0x1d0c2a8836a809f 0x161c02c40518e8a 0x56400f805986b6 0x17600f80310002))) (q (q (w 0x1c0c1b983590e89 0x1c7c3978013096e 0x7c69885870eca 0x19602e835b0002) (w 0x1c2f386870b25 0x1401e89870ec6 0x27438f86d50db6 0xd6c38186a900a2)) (q (w 0x7c01888db0002 0x3b741af835d0016 0x65c019400786e6 0x2740ec8a150096) (w 0xac76e87a306e6 0x1c005870311b6 0xc4015805d00ca 0x18ac08b4007803e))))) (q (q (q (q (w 0x12f434989870e76 0x9ec1f581868067 0x1aa400588d103d2 0x1640c4404b8002) (w 0x1c01880010d52 0x1cbc01c4007803e 0x2d0c58386e90de2 0x2c2c380f50eca)) (q (w 0xe62fd80011a62 0xe42f3803311f9 0x4005860d0c46 0xe62c38b628067) (w 0x16635480eb0311 0x158404b80d103a5 0x27406485271d46 0x2c02c814b028e))) (q (q (w 0x80c06b86a90312 0x1c10080390756 0xd6c00f80310066 0xc7404e40078002) (w 0x1c1bb8009003f 0x7600e802280b3 0x1b841c287a90bc9 0xab427584ef0dba)) (q (w 0x93c0dd81bf152a 0x44002803713f2 0x12438187190a8e 0x22ec006802b0016) (w 0x1ad432a825a80bb 0x2c01387410c4a 0x151c39a87030002 0x1ba438f8c350092)))) (q (q (q (w 0x2324349876518ca 0x7400088c500ba 0x1760008a9d00b2 0xab427783f3009d) (w 0x93c0dd81bf0082 0x44002803713f2 0x644185404f8a8e 0x9c0d986b50ef2)) (q (w 0xfac05f802d04d6 0x123402788c900aa 0x1f440088599029a 0x231445d85470092) (w 0xac00086a90016 0x16400e8735001a 0x163400984410ae2 0x454e805d0b16))) (q (q (w 0x13e54e88c4805b 0x3a02ac36911a1 0xda401180010152 0x3e000805506fa) (w 0x8e00783690659 0xb4000800b0012 0x7e00f837680bb 0x1040b18671031d)) (q (w 0x6ec04a827d118e 0x5344fc8831049e 0x1aa44648005006e 0x151c0088d130002) (w 0x1600587d110a2 0x6ec18582ad0cd1 0x9ac35a80410322 0x318c45f8027017e)))))) (q (q (q (q (q (w 0x1aa44e980fd000a 0x3401587030002 0x2c68985470e6a 0x9e031811c800b) (w 0x1bf2002c3690009 0x9402988c7144a 0x86005802105be 0x400280258bde)) (q (w 0x19dc6228830800b 0x4c3af89d3029a 0x75a01bc58b0b1a 0x123401b8365129e) (w 0x1d7c2b880010b32 0xde2c5858d0026 0x7c0278547000a 0xb4003800100ba))) (q (q (w 0x1407b8188800b 0x1600680010d52 0x1aa40c4800f0039 0x922016c00d0002) (w 0x5940168547064a 0x13c0c4405d8016 0x19600680010d52 0x624032805d0091)) (q (w 0x16400680010d52 0xdc0104067800a 0x1742a3806706ca 0x141008065005a) (w 0x435480590312 0x310c4244005801a 0xddc18681770296 0x56400280070002)))) (q (q (q (w 0x7c0028001001a 0x1a4c0254007800e 0x452680390ece 0x346c175401f8b0e) (w 0x1ca40bf80e31a52 0x15400f402d8b0e 0xf6200fc001005a 0x52016c2e903c6)) (q (w 0x161c694851705d2 0x624000802d002b 0x43548007005b 0x242a002c005001a) (w 0x28a003cdbb0076 0x23c449f8c350dd6 0x188c2fd8001000e 0xfa003c00b0c32))) (q (q (w 0x16dc00b80398fa2 0x1aa402288c906d2 0x188c30685fb0002 0x16da00bc00b0c32) (w 0x188c30688c90072 0x5c0c480770016 0x231a01cc0010d52 0x17ec4c788c50656)) (q (w 0x133c38d800b0c32 0x435480170312 0x263c22440178072 0x1402c80168077) (w 0x179c0f18b068097 0x12c002800b0c1a 0x23f40f5888c80b3 0x16434980f50332))))) (q (q (q (q (w 0x400586230bf6 0x12c00280310066 0xce3cb8316800b 0x12e07e81211c75) (w 0x1661b8814f0659 0xe443e08c0f005d 0xfda017c31d0a8e 0x113c1de81b7077e)) (q (w 0x391c60783110586 0xc744cd83ff04a6 0xf436d81fc80bb 0x91c02e87af00a2) (w 0xc7401483ff04a6 0x1462a8806e807b 0x23fc31884c10095 0x20f442e8719007a))) (q (q (w 0x1aa43e8802f125a 0x91c12e85b50e06 0xac000800904a6 0x16c0058005001a) (w 0x20241ba8042805f 0x1c0c2a38c0f0eea 0x3c2cb832c8097 0x4005801d00aa)) (q (w 0x15618a8bf0801f 0xfc4fc80610379 0x10c06d82ad0ca2 0x1dd43db8809009a) (w 0x1f4400086a90f5e 0x14605801107fe 0x1c0c2a3800b00aa 0x1d140e3803e8087)))) (q (q (q (w 0x1ea40de404d8a8e 0x10443e384e9055a 0x178c0e3815f0dc2 0x151c00887030e32) (w 0x232202ac227044a 0x13418680550702 0x40218225044e 0xac00282450e06)) (q (w 0x13600587d1001a 0x10c46480550081 0x2c1ff804d06d2 0xac00280010d52) (w 0x16d40248043801a 0x92026c02f001e 0x151c021804d006e 0xbc00785b50002))) (q (q (w 0x3e000802f009e 0x81a00dc01b127d 0x23a43718291074a 0xaba012c16b173a) (w 0x5ac0b8802f89ce 0x16c495831d0596 0x3c0058009029e 0x2c011801c8013)) (q (w 0xc84373400f8002 0xaa401f87190b5e 0x2e8c12487cd0e72 0x2c3e8804302d6) (w 0x762a387030002 0x12401b83690041 0x13c2a3801d0043 0x260008009001e)))))))) (q (q (q (q (q (q (w 0x55c12383750049 0x216c1fe89ff06a2 0x624002861b02aa 0x2c00680010d52) (w 0xf4402d401d8e06 0x91c129801d0096 0xac0048189123a 0x4354800b001a)) (q (w 0x12c4a34009800a 0x94c42084c11bea 0x24b44a0825d048e 0x18645a18b070072) (w 0x2c00485fb0c1a 0x1412280010d52 0x302c123804a8013 0x28a00ec7030a8e))) (q (q (w 0x3c0c440238e26 0x16400680010d52 0x4a007c0010016 0xde374872f1546) (w 0x1664009848d0185 0x363a01cc5710b16 0x28bc01b80130ce2 0xe43bb87650e5e)) (q (w 0x1a4c2a38625023e 0x400282450012 0xfd42ba8026806f 0x9ac246859907f2) (w 0x274c02286710d8a 0x1a4c1228011006e 0x53c0c4802b0a8e 0x1aa40058005001e)))) (q (q (q (w 0xeec31285b5001a 0xec00080091d6a 0x53c00485b50c4a 0x289c02040118002) (w 0x344c35488c706d2 0x142411788be804f 0x9c05f8171061a 0x6242a38009048a)) (q (w 0x2c002800f029e 0x4400680010d52 0x1aa40a781890042 0x3c2a3800d0002) (w 0x18c1618a708023 0x35452a83f7036e 0x8402887728043 0xd41dd831d0052))) (q (q (w 0x16d43128eb500a6 0x94c123892f11be 0x862ec86a90432 0x5ac0b8802f11d1) (w 0x24ac04e8027863a 0x3c38180050042 0x435482190016 0x4448e80090bb2)) (q (w 0x8c48f400d801a 0x17ec00080070c36 0x1dc003c00b0c32 0x22007c00d0012) (w 0x3c00685fb0ef6 0x4449c801c8023 0x3430c80010d52 0x5c007800b000a))))) (q (q (q (q (w 0xd4048400f801a 0x343118619001e 0x26000800b0012 0x161c6ac8d211091) (w 0xbec2ad81ce801b 0x2ac006853d01c6 0x14005825d048a 0xcc004800109f6)) (q (w 0x6a006c0090002 0x16c000800d028e 0x27a4312893e801b 0x4006869301ea) (w 0x94430d400d8012 0xc4000800d123e 0x1e9c485400d8012 0x5dc434894703ce))) (q (q (w 0x1aa4012830d0636 0x35ec62b400f848e 0x462da83eb0b2a 0x1c0c00788010b79) (w 0x34002800b0002 0x272007c0090b0e 0x1cec4f4890b0176 0x161c00786930332)) (q (w 0x2c0008009048a 0x40ac800d000a 0x622006c0090062 0xc400086a9003e) (w 0x38c6ac400f8012 0x18640038947126e 0x2c007800d0c1a 0x1e00480310002)))) (q (q (q (w 0x240008c43106d 0x1c0c38c803c801b 0x3c6218840801f 0x97400086a9001a) (w 0x1c0058009000a 0x3e3388576801b 0x13ec00681e710be 0x400282450fa2)) (q (w 0x24018802b000e 0x9c02d400d80b6 0x36006800b000e 0x3400080150011) (w 0x24dc00784fa801b 0x188c30c80f51206 0x2c00685fb0c1a 0x40048005048a))) (q (q (w 0xf416f8124801b 0x9143548011123e 0x3e38185811246 0x109404384630405) (w 0x91400788fd134e 0x32426180070062 0x4002800b04ba 0x3e004800d0bce)) (q (w 0xe7c4d5805f0839 0x21547238b470cc2 0x189432a821f123e 0x1cec61186c711fa) (w 0x914381800f0d26 0x94c12380070e6a 0x130c01888db1246 0x2c12e800d0192)))))) (q (q (q (q (q (w 0x1e0008009000a 0x17ec3068c230bcd 0x3406484c3000e 0x914000800b04ba) (w 0xb2002c009000a 0x2400280310d52 0x161c0ed40058002 0x260028140800f)) (q (w 0x332006c14710b1 0xff4006400f82d6 0x5ac254865509fa 0x17241d08d591222) (w 0x400480051236 0x20e2006c7050016 0x14000814b1886 0x1b4409e40118012))) (q (q (w 0x6e469089810a7a 0x20e400080090b22 0x1d3a00ac0050296 0x3cc4e882b302d2) (w 0x1fec4b186e509ae 0x158453789a71302 0x160c2c2814710b2 0x20e400a85710b12)) (q (w 0x400485910296 0x3418e87050016 0x244c0088005121a 0x13f2006c05b000a) (w 0xe8400984550326 0x172466885dd1a66 0x1b1a008c1990d26 0x34a413e871f069e)))) (q (q (q (w 0x1d3a00ac6930756 0x1b94149844d028e 0x2e740b880cb0746 0x24440b5800f11d2) (w 0x243422083430e36 0x542c485870026 0xc740a588390986 0x664349800b0e0a)) (q (w 0x2400680111236 0x2604e80050002 0x1a4c0cc83430025 0x244475a83d50282) (w 0x188c30c891311f6 0x400580090c1a 0xcc43d04009800a 0x98c18081cd0352))) (q (q (w 0x23041b4800b0002 0x1448780050012 0x87431885ce801b 0xc240ff88fb02c6) (w 0x1bbc14f871d0562 0x24440c8828f0dea 0x67c3fa8ce70172 0x2c30687190032)) (q (w 0xc38282e306d2 0x23040f6891b061a 0x176c00280010012 0x400488c10602) (w 0x344868913121e 0x23040008151000a 0x11a001c0050012 0xe0c486827b0786))))) (q (q (w 0xb8c18084050ffa 0xda448982651342 0x12dc02b83eb1182 0x1ef41f58d310026) (w 0x244c30681e906d2 0x2c46080010d52 0x2e00280090006 0x11543b681ab145d)) (q (w 0x4c2b886f10dea 0xda46988c2f0ec6 0x25f40cc8007121a 0x4001800b0d26) (w 0x280091182 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  intro h15 h16 h28 h44 h60 h64 h76 h81 h91 h106 h127 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080943 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1076,Z1848,Z2650⟩,⟨⟨(R u76 Z182 76),Z4009,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1226,(R u101 Z1995 101),Z2802⟩,⟨⟨(R u91 Z558 91),Z4106,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u85 Z1478 85),Z2201,(R u60 (R u57 Z2948 57) 60)⟩,⟨Z925,(R (R Z1656 u80 80) u128 128),Z2409,Z3353⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1128,(R u37 Z1875 37),Z2666⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4035,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u121 (R u91 Z1277 91) 121),Z2031,(R u127 Z2850 127)⟩,⟨⟨(R u16 Z683 16),Z4126,(R u16 Z683 16),(R u16 Z683 16)⟩,Z1516,(R u37 Z2278 37),(R u57 Z3111 57)⟩,⟨Z969,Z1727,(R Z2482 u128 128),Z3500⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3911,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1170 85),Z1905,(R Z2699 u124 124)⟩,⟨⟨(R u1 Z420 1),(R Z4068 u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1336,Z2056,(R Z2906 u128 128)⟩,⟨⟨(R u16 (R u15 Z733 15) 16),Z4148,(R u16 (R u15 Z733 15) 16),(R u16 (R u15 Z733 15) 16)⟩,Z1540,Z2335,(R (R Z3179 u64 64) u190 190)⟩,⟨(R (R Z1015 u28 28) u148 148),Z1772,(R Z2562 u178 178),Z3599⟩⟩,⟨⟨⟨Z147,Z3954,Z147,Z147⟩,Z1201,(R u101 Z1939 101),Z2770⟩,⟨⟨(R u76 Z486 76),Z4086,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u91 Z1425 91),Z2122,(R u57 Z2926 57)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1575 u27 27) u63 63),Z2370,(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨(R u21 Z1044 21),Z1811,(R Z2615 u179 179),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3810,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1081 21),Z1857,Z2654⟩,⟨⟨Z186,Z4020,Z186,Z186⟩,Z1230,(R u101 Z1999 101),Z2812⟩,⟨⟨(R u76 Z611 76),Z4110,(R u76 Z611 76),(R u76 Z611 76)⟩,(R u85 Z1493 85),Z2214,(R u57 Z2952 57)⟩,⟨Z929,(R u37 (R u1 Z1666 1) 37),(R u127 Z2416 127),Z3415⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3896,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1140 21),(R u37 Z1885 37),Z2677⟩,⟨⟨(R u16 Z373 16),(R Z4039 u106 106),(R u16 Z373 16),(R u16 Z373 16)⟩,Z1294,Z2043,Z2859⟩,⟨⟨(R Z718 u80 80),Z4131,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1521,(R u37 Z2290 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨(R u91 Z979 91),Z1734,(R (R Z2486 u80 80) u128 128),Z3506⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3916,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1188,(R u37 Z1910 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z443 65),Z4072,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1340,Z2060,(R Z2910 u128 128)⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4154,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,Z1544,Z2342,(R Z3183 u190 190)⟩,⟨Z1022,Z1782,Z2586,Z3610⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3959,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1214,Z1958,Z2777⟩,⟨⟨(R u76 Z499 76),Z4090,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u76 Z1432 76),(R (R Z2138 u44 44) u170 170),(R u121 Z2931 121)⟩,⟨Z897,(R u127 (R u91 Z1586 91) 127),(R Z2377 u106 106),(R u127 (R Z3263 u123 123) 127)⟩,⟨(R u21 Z1050 21),Z1817,(R Z2620 u179 179),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),Z1863,(R u60 Z2658 60)⟩,⟨⟨Z285,Z4024,Z285,Z285⟩,(R u57 Z1242 57),Z2017,(R Z2832 u63 63)⟩,⟨⟨(R u76 Z615 76),(R Z4116 u106 106),(R u76 Z615 76),(R u76 Z615 76)⟩,Z1504,(R Z2221 u123 123),(R u57 Z2956 57)⟩,⟨Z936,(R u101 (R u65 Z1692 65) 101),Z2435,Z3471⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3903,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),(R u101 Z1891 101),Z2685⟩,⟨⟨(R Z403 u80 80),Z4043,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1310 u28 28) u154 154),Z2048,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z722,Z4136,Z722,Z722⟩,Z1529,(R u101 Z2310 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z989,Z1754,Z2511,Z3522⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3946,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1192,(R u37 Z1914 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z459,Z4077,Z459,Z459⟩,(R (R u91 Z1389 91) u123 123),(R u57 Z2070 57),(R u57 Z2917 57)⟩,⟨⟨(R u16 Z791 16),Z4163,(R u16 Z791 16),(R u16 Z791 16)⟩,Z1548,Z2346,(R Z3205 u128 128)⟩,⟨Z1033,Z1791,Z2590,Z3635⟩⟩,⟨⟨⟨Z174,Z3990,Z174,Z174⟩,Z1218,(R u37 Z1969 37),Z2792⟩,⟨⟨(R u15 Z525 15),Z4094,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u21 Z1449 21),Z2170,(R u121 Z2939 121)⟩,⟨Z904,Z1606,Z2382,Z3321⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1825,(R Z2641 u123 123),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1108 85),Z1868,(R u60 Z2662 60)⟩,⟨⟨Z291,Z4028,Z291,Z291⟩,(R u121 (R u91 Z1265 91) 121),Z2025,(R u127 Z2840 127)⟩,⟨⟨(R (R Z668 u69 69) u79 79),(R Z4120 u106 106),(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1511,(R u76 Z2258 76),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z957 u27 27),Z1712,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3907 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1166 85),(R u101 Z1896 101),(R Z2694 u124 124)⟩,⟨⟨(R u1 Z408 1),Z4048,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1314 u28 28) u154 154),Z2052,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4142,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,Z1536,(R u101 Z2320 101),Z3167⟩,⟨(R (R Z1010 u28 28) u148 148),(R Z1763 u106 106),Z2548,Z3547⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3950 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1197,(R u101 Z1935 101),Z2765⟩,⟨⟨Z478,(R Z4082 u106 106),Z478,Z478⟩,(R (R u91 Z1393 91) u123 123),(R u121 Z2102 121),(R u57 Z2922 57)⟩,⟨(R u16 (R Z803 u12 12) 16),Z1552,Z2358,Z3209⟩,⟨Z1038,Z1800,Z2594,Z3644⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3999,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1222,(R u101 Z1985 101),Z2796⟩,⟨⟨(R u91 (R u76 Z546 76) 91),Z4100,(R u91 (R u76 Z546 76) 91),(R u91 (R u76 Z546 76) 91)⟩,(R u21 Z1462 21),(R (R Z2193 u44 44) u171 171),(R u121 Z2943 121)⟩,⟨Z921,Z1634,(R u15 Z2389 15),Z3327⟩,⟨(R u85 Z1066 85),(R (R Z1843 u44 44) u164 164),(R Z2646 u123 123),Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3769,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1077 21),Z1849,Z2651⟩,⟨⟨Z183,Z4013,Z183,Z183⟩,Z1227,(R u101 Z1996 101),Z2803⟩,⟨⟨(R u76 Z595 76),Z4107,(R u76 Z595 76),(R u76 Z595 76)⟩,(R u85 Z1481 85),Z2203,(R u60 (R u57 Z2949 57) 60)⟩,⟨Z926,(R (R Z1657 u80 80) u128 128),(R u127 Z2411 127),Z3359⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3870,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1129,(R u37 Z1876 37),(R u60 Z2667 60)⟩,⟨⟨(R u16 Z364 16),Z4036,(R u16 Z364 16),(R u16 Z364 16)⟩,(R u121 Z1280 121),Z2033,Z2851⟩,⟨⟨(R u16 Z684 16),Z4127,(R u16 Z684 16),(R u16 Z684 16)⟩,Z1517,(R u37 Z2284 37),(R u57 Z3112 57)⟩,⟨(R u91 Z970 91),Z1728,(R Z2483 u80 80),Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3912,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1171 85),(R u37 Z1906 37),Z2700⟩,⟨⟨(R Z429 u137 137),Z4069,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1337,Z2057,(R Z2907 u128 128)⟩,⟨⟨(R u16 (R u15 Z734 15) 16),Z4149,(R u16 (R u15 Z734 15) 16),(R u16 (R u15 Z734 15) 16)⟩,Z1541,Z2336,(R (R Z3180 u64 64) u190 190)⟩,⟨Z1016,Z1773,(R Z2563 u178 178),Z3601⟩⟩,⟨⟨⟨Z151,Z3955,Z151,Z151⟩,Z1202,(R u101 Z1940 101),Z2771⟩,⟨⟨(R u76 Z488 76),Z4087,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u91 (R u76 Z1426 76) 91),Z2124,(R u57 Z2927 57)⟩,⟨Z883,(R u91 Z1580 91),Z2371,(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨(R u21 Z1045 21),Z1813,(R Z2616 u179 179),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3811,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1083 21),Z1859,(R u60 Z2655 60)⟩,⟨⟨(R u76 Z187 76),Z4021,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1231,(R u101 Z2000 101),Z2813⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4112,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,Z1496,(R Z2217 u123 123),(R u57 Z2953 57)⟩,⟨(R Z930 u81 81),(R u37 (R u1 Z1672 1) 37),(R u127 Z2420 127),Z3417⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3898,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1142 21),(R u37 (R Z1888 u5 5) 37),Z2679⟩,⟨⟨(R Z376 u136 136),Z4040,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1296,Z2044,Z2863⟩,⟨⟨(R Z719 u80 80),Z4133,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1524,(R Z2299 u173 173),(R u121 Z3137 121)⟩,⟨(R u91 Z980 91),Z1735,(R (R Z2487 u80 80) u128 128),Z3517⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3941,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1189,(R u37 Z1911 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z447 65),Z4073,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1372 91),Z2061,(R Z2911 u128 128)⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4155,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,Z1545,Z2343,(R (R Z3184 u64 64) u190 190)⟩,⟨Z1026,Z1784,Z2587,Z3612⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3981,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1215,(R u37 Z1959 37),Z2778⟩,⟨⟨Z502,Z4091,Z502,Z502⟩,(R u76 Z1434 76),(R (R Z2140 u44 44) u170 170),(R u121 Z2932 121)⟩,⟨Z898,(R u127 Z1588 127),(R Z2378 u106 106),Z3317⟩,⟨(R u21 Z1052 21),Z1818,Z2627,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3820,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1104 85),Z1865,Z2659⟩,⟨⟨Z286,Z4025,Z286,Z286⟩,(R u57 Z1245 57),Z2019,(R u127 Z2837 127)⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4117 u106 106),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,Z1506,(R Z2222 u123 123),(R u121 Z2977 121)⟩,⟨Z942,(R u101 (R u65 Z1698 65) 101),Z2437,Z3475⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3904,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1157 85),(R u101 Z1892 101),Z2686⟩,⟨⟨(R Z404 u80 80),Z4044,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1311 u28 28) u154 154),Z2049,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R Z723 u80 80),Z4137,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1530,(R u101 Z2311 101),(R u121 Z3150 121)⟩,⟨Z990,Z1757,(R u121 Z2516 121),Z3524⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3947,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1193,(R u101 Z1932 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z466,Z4079,Z466,Z466⟩,(R (R u91 Z1390 91) u123 123),(R u57 Z2074 57),(R u57 Z2918 57)⟩,⟨(R u16 Z792 16),Z1549,Z2347,(R Z3206 u128 128)⟩,⟨Z1034,Z1796,Z2591,Z3637⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3993,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1219,(R u37 Z1970 37),Z2793⟩,⟨⟨(R u15 Z530 15),Z4095,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u21 Z1452 21),Z2188,(R u121 Z2940 121)⟩,⟨Z906,(R u16 Z1609 16),Z2383,Z3322⟩,⟨(R u85 Z1060 85),Z1831,(R Z2642 u123 123),Z3742⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3854,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1109 85),Z1869,Z2663⟩,⟨⟨Z293,Z4029,Z293,Z293⟩,(R u121 Z1268 121),Z2028,(R u127 Z2841 127)⟩,⟨⟨(R (R Z670 u69 69) u79 79),(R Z4122 u106 106),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1512,(R u76 Z2267 76),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z962 u27 27),Z1723,Z2462,Z3493⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3908,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1167 85),(R u101 Z1898 101),(R Z2695 u124 124)⟩,⟨⟨(R u1 Z411 1),Z4065,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1325,Z2053,Z2888⟩,⟨⟨(R u16 (R u15 Z730 15) 16),Z4143,(R u16 (R u15 Z730 15) 16),(R u16 (R u15 Z730 15) 16)⟩,Z1537,Z2325,Z3168⟩,⟨(R (R Z1011 u28 28) u148 148),Z1765,Z2551,Z3559⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3951,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1198,(R u101 Z1936 101),Z2766⟩,⟨⟨Z479,Z4083,Z479,Z479⟩,(R u91 Z1421 91),(R u121 Z2106 121),(R u57 Z2923 57)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1553,Z2359,(R Z3210 u128 128)⟩,⟨Z1039,Z1801,Z2606,Z3645⟩⟩,⟨⟨⟨Z179,Z4001,Z179,Z179⟩,Z1223,(R u101 Z1986 101),Z2797⟩,⟨⟨(R u76 Z547 76),(R Z4103 u106 106),(R u76 Z547 76),(R u76 Z547 76)⟩,(R u21 Z1464 21),(R (R Z2194 u44 44) u171 171),(R u121 Z2944 121)⟩,⟨Z922,(R Z1653 u80 80),(R u15 Z2391 15),Z3328⟩,⟨(R u85 Z1068 85),(R (R Z1844 u44 44) u164 164),Z2647,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3773,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1078 21),Z1854,(R u60 Z2652 60)⟩,⟨⟨(R u76 Z184 76),Z4017,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1228,(R u101 Z1997 101),Z2804⟩,⟨⟨(R u76 Z599 76),Z4108,(R u76 Z599 76),(R u76 Z599 76)⟩,(R u85 Z1482 85),Z2207,(R u60 (R u57 Z2950 57) 60)⟩,⟨Z927,(R (R Z1658 u80 80) u128 128),Z2413,Z3375⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3871,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1130 21),(R u37 Z1879 37),Z2674⟩,⟨⟨(R u16 Z370 16),Z4037,(R u16 Z370 16),(R u16 Z370 16)⟩,Z1288,Z2035,(R u127 Z2852 127)⟩,⟨⟨Z705,Z4128,Z705,Z705⟩,Z1518,(R u37 Z2285 37),(R u57 Z3124 57)⟩,⟨(R u91 Z971 91),Z1729,(R (R Z2484 u80 80) u128 128),Z3503⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3913,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,(R u37 Z1907 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z434 65),Z4070,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1338,Z2058,Z2908⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z4150,(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,Z1542,Z2340,(R (R Z3181 u64 64) u190 190)⟩,⟨Z1020,Z1774,(R Z2565 u178 178),Z3602⟩⟩,⟨⟨⟨Z157,Z3956,Z157,Z157⟩,Z1206,(R u101 Z1941 101),Z2774⟩,⟨⟨(R u76 Z496 76),Z4088,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u91 (R u76 Z1428 76) 91),Z2126,(R u57 Z2928 57)⟩,⟨Z894,(R u127 Z1583 127),Z2375,(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩,⟨(R u21 Z1046 21),Z1814,(R Z2618 u179 179),Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3813,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1085 21),Z1861,(R u60 Z2656 60)⟩,⟨⟨(R Z272 u5 5),Z4022,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1232,Z2011,(R Z2827 u63 63)⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4114 u106 106),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,Z1500,(R Z2219 u123 123),(R u57 Z2954 57)⟩,⟨(R Z932 u81 81),(R u37 (R u1 Z1677 1) 37),(R u127 Z2425 127),Z3418⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3900,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1144 21),(R u101 Z1889 101),Z2680⟩,⟨⟨(R Z400 u80 80),Z4041,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1305,Z2045,Z2872⟩,⟨⟨(R Z720 u80 80),Z4134,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1525,(R u101 Z2304 101),(R u121 Z3138 121)⟩,⟨(R u91 Z982 91),Z1750,Z2488,Z3519⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3943,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1190,(R u37 Z1912 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z450 65),Z4074,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1381 91),Z2064,(R u57 Z2915 57)⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4158,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,Z1546,Z2344,Z3193⟩,⟨Z1028,Z1785,Z2588,Z3613⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3983,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1216,(R u37 Z1960 37),Z2790⟩,⟨⟨(R Z510 u106 106),Z4092,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u76 Z1437 76),(R (R Z2141 u44 44) u170 170),(R u121 Z2933 121)⟩,⟨Z899,(R u127 (R u91 Z1592 91) 127),(R Z2380 u106 106),Z3318⟩,⟨(R u21 Z1053 21),Z1819,Z2630,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),Z1866,Z2660⟩,⟨⟨Z287,Z4026,Z287,Z287⟩,(R u57 Z1254 57),Z2022,Z2838⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4118 u106 106),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,Z1507,Z2254,(R u121 Z2979 121)⟩,⟨Z943,(R u101 (R u65 Z1703 65) 101),(R u16 Z2439 16),Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3905,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1158 85),(R u101 Z1894 101),Z2689⟩,⟨⟨(R Z405 u80 80),Z4045,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1312 u28 28) u154 154),Z2050,(R Z2882 u184 184)⟩,⟨⟨(R u16 (R u15 Z725 15) 16),Z4139,(R u16 (R u15 Z725 15) 16),(R u16 (R u15 Z725 15) 16)⟩,Z1532,(R u101 Z2313 101),Z3158⟩,⟨Z992,(R Z1760 u106 106),Z2541,Z3525⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3948,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1194,(R u101 Z1933 101),Z2753⟩,⟨⟨Z469,Z4080,Z469,Z469⟩,(R (R u91 Z1391 91) u123 123),(R u57 Z2076 57),(R u57 Z2919 57)⟩,⟨(R u16 Z793 16),Z1550,Z2348,(R Z3207 u128 128)⟩,⟨Z1036,Z1797,Z2592,Z3639⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z3995 u106 106),(R u76 Z176 76),(R u76 Z176 76)⟩,Z1220,(R u37 Z1972 37),Z2794⟩,⟨⟨(R u91 (R u76 Z541 76) 91),Z4096,(R u91 (R u76 Z541 76) 91),(R u91 (R u76 Z541 76) 91)⟩,(R u21 Z1456 21),(R (R Z2191 u44 44) u171 171),(R u121 Z2941 121)⟩,⟨Z908,(R u16 Z1620 16),(R u15 Z2386 15),Z3323⟩,⟨(R u85 Z1062 85),(R (R Z1839 u44 44) u164 164),(R Z2644 u123 123),Z3743⟩⟩⟩,⟨⟨⟨⟨Z35,Z3865,Z35,Z35⟩,(R u85 Z1111 85),Z1870,(R u60 Z2664 60)⟩,⟨⟨(R u15 Z308 15),Z4030,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u121 Z1271 121),Z2029,Z2842⟩,⟨⟨Z671,Z4124,Z671,Z671⟩,Z1513,(R (R Z2270 u106 106) u124 124),(R u57 Z3013 57)⟩,⟨(R u91 Z967 91),Z1724,Z2466,Z3495⟩⟩,⟨⟨⟨Z87,Z3909,Z87,Z87⟩,(R u85 Z1168 85),(R u101 Z1901 101),(R Z2697 u124 124)⟩,⟨⟨(R u1 Z414 1),Z4066,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1328,Z2054,Z2889⟩,⟨⟨(R u16 (R u15 Z731 15) 16),Z4144,(R u16 (R u15 Z731 15) 16),(R u16 (R u15 Z731 15) 16)⟩,Z1538,Z2329,Z3175⟩,⟨(R (R Z1013 u28 28) u148 148),Z1770,Z2553,Z3560⟩⟩,⟨⟨⟨Z139,Z3952,Z139,Z139⟩,Z1199,(R u101 Z1937 101),Z2767⟩,⟨⟨(R Z480 u12 12),Z4084,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u91 Z1422 91),(R u121 Z2109 121),(R u57 Z2924 57)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u15 Z1556 15),Z2365,(R u127 Z3252 127)⟩,⟨Z1040,Z1808,Z2610,Z3647⟩⟩,⟨⟨⟨Z180,Z4003,Z180,Z180⟩,Z1224,(R u101 Z1987 101),Z2798⟩,⟨⟨(R u91 (R u76 Z548 76) 91),Z4104,(R u91 (R u76 Z548 76) 91),(R u91 (R u76 Z548 76) 91)⟩,(R Z1470 u157 157),(R (R Z2195 u44 44) u171 171),(R (R u121 Z2945 121) u123 123)⟩,⟨Z923,(R Z1654 u128 128),(R u15 Z2395 15),Z3351⟩,⟨(R u85 Z1073 85),Z1845,Z2648,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3774,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1080 21),Z1855,Z2653⟩,⟨⟨(R u76 Z185 76),Z4019,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1229,(R u101 Z1998 101),Z2806⟩,⟨⟨(R u76 Z601 76),Z4109,(R u76 Z601 76),(R u76 Z601 76)⟩,(R u85 Z1487 85),Z2209,(R u57 Z2951 57)⟩,⟨Z928,Z1659,(R u127 Z2414 127),Z3412⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3872,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1133 21),(R u37 Z1880 37),Z2676⟩,⟨⟨(R u16 Z371 16),Z4038,(R u16 Z371 16),(R u16 Z371 16)⟩,Z1293,Z2042,Z2855⟩,⟨⟨Z716,Z4129,Z716,Z716⟩,Z1519,(R u37 Z2287 37),(R Z3129 u63 63)⟩,⟨Z972,Z1732,(R (R Z2485 u80 80) u128 128),Z3505⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3914,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1187,(R u37 Z1908 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z441 65),Z4071,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1339,Z2059,(R Z2909 u128 128)⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4152,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,Z1543,Z2341,(R (R Z3182 u64 64) u190 190)⟩,⟨Z1021,Z1775,(R Z2567 u178 178),Z3604⟩⟩,⟨⟨⟨Z160,Z3957,Z160,Z160⟩,Z1213,Z1957,Z2776⟩,⟨⟨(R u76 Z497 76),Z4089,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1431,Z2135,(R (R u57 Z2929 57) u185 185)⟩,⟨Z896,(R u91 Z1584 91),(R Z2376 u106 106),(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨(R u21 Z1048 21),Z1815,(R Z2619 u179 179),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1102 u150 150),Z1862,Z2657⟩,⟨⟨Z284,(R Z4023 u106 106),Z284,Z284⟩,Z1235,Z2016,(R Z2830 u63 63)⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4115 u106 106),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,Z1501,(R Z2220 u123 123),(R u57 Z2955 57)⟩,⟨(R Z933 u81 81),(R u37 (R u1 Z1678 1) 37),(R Z2430 u79 79),Z3420⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3901,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1154 u151 151),(R u101 Z1890 101),Z2683⟩,⟨⟨(R Z401 u80 80),Z4042,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1309 u28 28) u154 154),Z2046,Z2875⟩,⟨⟨(R Z721 u80 80),Z4135,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1527,(R u101 Z2307 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R Z985 u81 81),Z1751,(R u57 Z2490 57),Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3944,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1191,(R u37 Z1913 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z455,Z4075,Z455,Z455⟩,(R u91 Z1384 91),(R u57 Z2067 57),(R u57 Z2916 57)⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4159,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,Z1547,Z2345,Z3204⟩,⟨Z1032,Z1788,Z2589,Z3632⟩⟩,⟨⟨⟨Z173,Z3987,Z173,Z173⟩,Z1217,(R u37 Z1961 37),Z2791⟩,⟨⟨Z512,Z4093,Z512,Z512⟩,Z1447,(R (R Z2143 u44 44) u170 170),(R u121 Z2934 121)⟩,⟨Z903,(R u127 (R u91 Z1597 91) 127),(R Z2381 u106 106),Z3319⟩,⟨(R u21 Z1057 21),Z1822,Z2639,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3824,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1107 85),Z1867,(R u60 Z2661 60)⟩,⟨⟨Z288,Z4027,Z288,Z288⟩,(R Z1256 u27 27),Z2023,Z2839⟩,⟨⟨(R u15 Z619 15),(R Z4119 u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,Z1510,(R u76 Z2256 76),(R u121 Z2981 121)⟩,⟨Z946,(R u101 (R u65 Z1704 65) 101),(R u16 Z2444 16),Z3489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3906,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1159 85),(R u101 Z1895 101),Z2692⟩,⟨⟨Z406,Z4046,Z406,Z406⟩,(R Z1313 u154 154),Z2051,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u16 (R u15 Z728 15) 16),Z4141,(R u16 (R u15 Z728 15) 16),(R u16 (R u15 Z728 15) 16)⟩,Z1533,(R u101 Z2317 101),Z3166⟩,⟨Z1001,(R Z1762 u106 106),Z2547,Z3545⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3949,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1195,(R u101 Z1934 101),Z2764⟩,⟨⟨Z477,(R Z4081 u106 106),Z477,Z477⟩,(R (R u91 Z1392 91) u123 123),(R u57 Z2080 57),(R u57 Z2921 57)⟩,⟨(R u16 Z797 16),Z1551,Z2353,(R Z3208 u128 128)⟩,⟨Z1037,Z1799,Z2593,Z3641⟩⟩,⟨⟨⟨Z177,Z3997,Z177,Z177⟩,Z1221,(R Z1983 u167 167),Z2795⟩,⟨⟨(R u76 Z542 76),Z4099,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u21 Z1458 21),(R (R Z2192 u44 44) u171 171),(R u121 Z2942 121)⟩,⟨Z920,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2387,Z3325⟩,⟨(R u85 Z1064 85),(R (R Z1842 u44 44) u164 164),(R Z2645 u123 123),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1112 85),(R u37 Z1873 37),(R u60 Z2665 60)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4032,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u121 (R u91 Z1274 91) 121),Z2030,(R u127 Z2849 127)⟩,⟨⟨Z677,Z4125,Z677,Z677⟩,Z1515,Z2276,Z3105⟩,⟨Z968,Z1726,Z2472,Z3498⟩⟩,⟨⟨⟨Z88,Z3910,Z88,Z88⟩,(R u85 Z1169 85),(R u101 (R Z1904 u69 69) 101),(R Z2698 u124 124)⟩,⟨⟨(R u1 Z415 1),Z4067,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1335,Z2055,Z2892⟩,⟨⟨(R u16 (R u15 Z732 15) 16),Z4146,(R u16 (R u15 Z732 15) 16),(R u16 (R u15 Z732 15) 16)⟩,Z1539,Z2330,Z3178⟩,⟨(R (R Z1014 u28 28) u148 148),Z1771,Z2560,Z3598⟩⟩,⟨⟨⟨Z141,Z3953,Z141,Z141⟩,Z1200,(R u101 Z1938 101),Z2768⟩,⟨⟨(R Z481 u12 12),Z4085,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u91 (R u76 Z1423 76) 91),(R Z2112 u106 106),(R u57 Z2925 57)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u15 Z1561 15),Z2369,(R u127 Z3257 127)⟩,⟨Z1041,Z1810,Z2613,Z3651⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4006,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1225,(R u101 Z1988 101),Z2799⟩,⟨⟨(R u91 Z554 91),Z4105,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u85 Z1475 85),Z2200,(R u60 (R u57 Z2947 57) 60)⟩,⟨Z924,(R (R Z1655 u80 80) u128 128),(R u15 Z2400 15),Z3352⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1846,(R u60 Z2649 60),Z3765⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
