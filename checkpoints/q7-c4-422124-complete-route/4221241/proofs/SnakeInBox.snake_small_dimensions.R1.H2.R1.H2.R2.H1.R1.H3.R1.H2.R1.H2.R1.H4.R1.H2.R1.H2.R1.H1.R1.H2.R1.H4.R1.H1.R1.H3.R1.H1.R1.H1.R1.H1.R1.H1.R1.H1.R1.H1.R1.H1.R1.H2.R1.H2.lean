import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2755172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 57349) (lf 57349)) (lf 52231030431767) (lf 1548449) (lf 69825364353055)) (node (node (lf 4899086345) (lf 83572547584016) (lf 4899086345) (lf 4899086345)) (lf 385063) (lf 128107668906121) (lf 136905372803273)) (node (node (lf 10403094675) (lf 136350046027806) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 62127843434513) (lf 811091)) (node (node (lf 13745371906056) (lf 117661166649416) (lf 13745371906056) (lf 13745371906056)) (lf 4228358203) (lf 9076798002144061571270) (lf 69826371108926))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1409359877) (lf 1409359877)) (lf 18144022437905) (lf 6778593349) (lf 140202699514015)) (node (node (lf 112710479126669) (lf 138548129792016) (lf 112710479126669) (lf 112710479126669)) (lf 3221536804) (lf 1925325) (lf 62129722662989)) (node (node (lf 1677893637) (lf 1335396) (lf 1677893637) (lf 1677893637)) (lf 11216124826914795126800) (lf 132506252353743) (lf 1859795)) (node (node (lf 7969822186296669536392) (lf 136353804124246) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1548349) (lf 1117015867454570696) (lf 2040049))) (node (node (node (lf 7231862348606289805445) (lf 3178833) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10805829785) (lf 56630687948871) (lf 1859683)) (node (node (lf 927837191354310790) (lf 136349643374616) (lf 927837191354310790) (lf 927837191354310790)) (lf 1532079) (lf 14832738501) (lf 62129856897071)) (node (node (lf 810733704834072708) (lf 109963242962996) (lf 810733704834072708) (lf 810733704834072708)) (lf 12148170899) (lf 8855446076609906933904) (lf 9187586568371679461560)) (node (node (lf 120409073901723) (lf 16912449636) (lf 120409073901723) (lf 120409073901723)) (lf 139100906021021) (lf 14967070875) (lf 3178765))) (node (node (node (lf 11208417415) (lf 3178861) (lf 11208417415) (lf 11208417415)) (lf 1351843) (lf 1646665) (lf 60480052543558)) (node (node (lf 6493974569610265067656) (lf 136349911810076) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686309) (lf 14027448519) (lf 1974385)) (node (node (lf 5838659591) (lf 15033983072) (lf 5838659591) (lf 5838659591)) (lf 9002857885867424645268) (lf 557076) (lf 2072701)) (node (node (lf 121506572230797) (lf 136355548954736) (lf 121506572230797) (lf 121506572230797)) (lf 69823216607263) (lf 1826911) (lf 3211553)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326257) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 122606218076303) (lf 1597507) (lf 123710025195735)) (node (node (lf 110510650499207) (lf 10939924496) (lf 110510650499207) (lf 110510650499207)) (lf 6912532487) (lf 8560262138234951729288) (lf 136355549880520)) (node (node (lf 14161240211) (lf 12080930868) (lf 14161240211) (lf 14161240211)) (lf 12819226791) (lf 53331750395921) (lf 2023669)) (node (node (lf 101715094462613) (lf 13422649416) (lf 101715094462613) (lf 101715094462613)) (lf 8254906427) (lf 9076798002144061472918) (lf 17114587327))) (node (node (node (lf 4630683653) (lf 3162439) (lf 4630683653) (lf 4630683653)) (lf 53328528777241) (lf 5167947781) (lf 9371954918370892693662)) (node (node (lf 112711552966797) (lf 10200834072) (lf 112711552966797) (lf 112711552966797)) (lf 385069) (lf 1794243) (lf 62129722466349)) (node (node (lf 3557007381) (lf 1925155) (lf 3557007381) (lf 3557007381)) (lf 11879686289) (lf 132505178579145) (lf 16980582645)) (node (node (lf 32437673631771) (lf 126458870415456) (lf 32437673631771) (lf 32437673631771)) (lf 33538661785629) (lf 1794139) (lf 3162371))) (node (node (node (lf 4764803079) (lf 3293521) (lf 4764803079) (lf 4764803079)) (lf 88521223381137) (lf 98531217785703672605851654) (lf 59930162520133)) (node (node (lf 44533509529617) (lf 10469269532) (lf 44533509529617) (lf 44533509529617)) (lf 1053944579064430754) (lf 14832738445) (lf 69826438291535)) (node (node (lf 47830433718291) (lf 126455917625396) (lf 47830433718291) (lf 47830433718291)) (lf 29140480991253) (lf 745555) (lf 8389615675)) (node (node (lf 981886983952621714) (lf 131956831289446) (lf 981886983952621714) (lf 981886983952621714)) (lf 12684992669) (lf 123709890977949) (lf 3178773))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (lf 1351717) (lf 43985364631620) (lf 128108608413863)) (node (node (lf 7674638256168252850312) (lf 10940039198) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218125) (lf 14966972615) (lf 62129722499121)) (node (node (lf 87421443301511) (lf 876611) (lf 87421443301511) (lf 87421443301511)) (lf 4228177943) (lf 51682885648406) (lf 8389607484)) (node (node (lf 8117288054694580748428) (lf 139654620758136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12819226783) (lf 53332690001999) (lf 3178789)))) (node (node (node (node (lf 1597573) (lf 3309885) (lf 1597573) (lf 1597573)) (lf 8191075032088930599054) (lf 811075) (lf 123710025162911)) (node (node (lf 110511187370117) (lf 109960827043856) (lf 110511187370117) (lf 110511187370117)) (lf 127005338427527) (lf 876621) (lf 876643)) (node (node (lf 1677893651) (lf 1597603) (lf 1677893651) (lf 1677893651)) (lf 16040583343) (lf 62128917192721) (lf 2007219)) (node (node (lf 119307280507017) (lf 138551887888456) (lf 119307280507017) (lf 119307280507017)) (lf 12685107355) (lf 123709622509721) (lf 17114800369))) (node (node (node (lf 10000343173) (lf 3293511) (lf 10000343173) (lf 10000343173)) (lf 10625756950164884652056) (lf 112163408068740) (lf 53332622835744)) (node (node (lf 96216999387271) (lf 109961363914776) (lf 96216999387271) (lf 96216999387271)) (lf 483375) (lf 5436448837) (lf 110016824881924623630434348)) (node (node (lf 99516071190675) (lf 16107462768) (lf 99516071190675) (lf 99516071190675)) (lf 1080961229026328720) (lf 132506252353737) (lf 16712130775)) (node (node (lf 10404369013426501148690) (lf 136354475212896) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11658617006051033448476) (lf 8255135771) (lf 3252619))) (node (node (node (lf 2582715319200744800263) (lf 3277151) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 15100813469) (lf 127008023060679) (lf 59380406698052)) (node (node (lf 2951695242168969052172) (lf 109961632350236) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 3288702989) (lf 5436465223) (lf 110621361578709332567638062)) (node (node (lf 1677910023) (lf 136351522422836) (lf 1677910023) (lf 1677910023)) (lf 29140413874196) (lf 14698602707) (lf 114248139091603012690067514)) (node (node (lf 33537051025429) (lf 16107044971) (lf 33537051025429) (lf 33537051025429)) (lf 139100905906333) (lf 139103322218653) (lf 3227927))) (node (node (node (lf 40133852209159) (lf 3285391) (lf 40133852209159) (lf 40133852209159)) (lf 3557072901) (lf 119311039013063) (lf 9076870068535266394278)) (node (node (lf 1812111379) (lf 109961766567966) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 16040714383) (lf 62129789599792)) (node (node (lf 118208171532423) (lf 16107044931) (lf 118208171532423) (lf 118208171532423)) (lf 4161060886) (lf 119311441748167) (lf 2089087)) (node (lf 8117414157133615890572) (lf 140200551768223) (lf 53332689936415) (lf 3309861)))) (node (node (node (node (lf 1335443) (lf 3277119) (lf 1335443) (lf 1335443)) (lf 8191210140077751713934) (lf 1859779) (lf 140202699612319)) (node (node (lf 9887797121271134789636) (lf 126453501706256) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288653861) (lf 12175328519692063703106) (lf 1925347)) (node (node (lf 15944596496389) (lf 14362632278) (lf 15944596496389) (lf 15944596496389)) (lf 7583703087) (lf 101553901350691461298487312) (lf 2023603)) (node (node (lf 119307817394313) (lf 126458199326806) (lf 119307817394313) (lf 119307817394313)) (lf 16845889723) (lf 136904298930377) (lf 2072825))) (node (node (node (lf 13221601413) (lf 3244363) (lf 13221601413) (lf 13221601413)) (lf 88521357631633) (lf 43435608825863) (lf 6510215200)) (node (node (lf 96217938911367) (lf 126454038577176) (lf 96217938911367) (lf 96217938911367)) (lf 1433773) (lf 14027432133) (lf 1135037413930401964)) (node (node (lf 99516071190661) (lf 17046683683) (lf 99516071190661) (lf 99516071190661)) (lf 3557187603) (lf 8855446076609906966728) (lf 2039929)) (node (node (lf 102814874558611) (lf 876644) (lf 102814874558611) (lf 102814874558611)) (lf 12685107357) (lf 16846135515) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3195235) (lf 13355786375) (lf 13355786375)) (lf 303139) (lf 127007486173319) (lf 1892455)) (node (node (lf 97316511015049) (lf 126454307012636) (lf 97316511015049) (lf 97316511015049)) (lf 7315234853) (lf 7449731143) (lf 140203773452495)) (node (node (lf 5838659603) (lf 13423370312) (lf 5838659603) (lf 5838659603)) (lf 9002857885867424759972) (lf 5570600981) (lf 17114816731)) (node (node (lf 270233571774644244) (lf 16912449643) (lf 270233571774644244) (lf 270233571774644244)) (lf 69823216705567) (lf 1135030266232520860) (lf 3277083))) (node (node (node (lf 40133852209157) (lf 3187075) (lf 40133852209157) (lf 40133852209157)) (lf 88255274414894044026257412) (lf 119310502125705) (lf 9076870067985174806694)) (node (node (lf 3422740499) (lf 126454441230366) (lf 3422740499) (lf 3422740499)) (lf 7449468967) (lf 62127843434569) (lf 8892402629997261095088)) (node (node (lf 13745439023113) (lf 16912449603) (lf 13745439023113) (lf 13745439023113)) (lf 136901614280857) (lf 135804250415255) (lf 69826438225983)) (node (lf 52229017165847) (lf 1564849) (lf 69825364451359) (lf 3244331))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 286725) (lf 286725)) (lf 52231030431759) (lf 1515697) (lf 105784551419033653416149022)) (node (node (lf 4899151881) (lf 85771570872336) (lf 4899151881) (lf 4899151881)) (lf 6912598055) (lf 8560262142083443769540) (lf 136355549880550)) (node (node (lf 12013707411) (lf 138549069316126) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 53331750395977) (lf 811059)) (node (node (lf 17593863946248) (lf 123158724870216) (lf 17593863946248) (lf 17593863946248)) (lf 4094124083) (lf 8191327264458147414166) (lf 572024230268092478))) (node (node (node (lf 2483101701) (lf 3227973) (lf 2483101701) (lf 2483101701)) (lf 53328528793625) (lf 4899512325) (lf 9371954918371161194702)) (node (node (lf 112711552868493) (lf 139647641436176) (lf 112711552868493) (lf 112711552868493)) (lf 2550431752) (lf 1695939) (lf 62129722662957)) (node (node (lf 3556974613) (lf 15435874339) (lf 3556974613) (lf 3556974613)) (lf 11879702673) (lf 123709085573265) (lf 1859763)) (node (node (lf 7969822190145161576584) (lf 138552827412566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33539064504349) (lf 1008925627905540248) (lf 2040033))) (node (node (node (lf 1105927) (lf 3211601) (lf 1105927) (lf 1105927)) (lf 123705863954585) (lf 56630151012359) (lf 6913040483)) (node (node (lf 1187857) (lf 138548666662936) (lf 1187857) (lf 1187857)) (lf 1925295) (lf 15906480325) (lf 69826572574799)) (node (node (lf 1237015) (lf 117659824472116) (lf 1237015) (lf 1237015)) (lf 12550824083) (lf 8855446076609772716176) (lf 2056315)) (node (node (lf 837756402579759250) (lf 17046683748) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685058221) (lf 16846119067) (lf 3244301))) (node (node (node (lf 13355901063) (lf 3195245) (lf 13355901063) (lf 13355901063)) (lf 1368227) (lf 44535120453701) (lf 60480052543526)) (node (node (lf 7674566190327676371080) (lf 138548935098396) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12684992677) (lf 14966989007) (lf 62129856946257)) (node (node (lf 84023517438318590189256710) (lf 819267) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4228276263) (lf 1761367) (lf 68727732019261)) (node (node (lf 88521223348365) (lf 138554572243056) (lf 88521223348365) (lf 88521223348365)) (lf 11732696719070832476190) (lf 53332690034775) (lf 3244321)))) (node (node (node (node (lf 1106053) (lf 3178813) (lf 1106053) (lf 1106053)) (lf 105014031999119) (lf 565315) (lf 123710025195679)) (node (node (lf 110511187370119) (lf 98965710602256) (lf 110511187370119) (lf 110511187370119)) (lf 6912598055) (lf 8560262142083443769480) (lf 1925227)) (node (node (lf 7748434236364146507923) (lf 548899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11745419407) (lf 62128917192777) (lf 2056437)) (node (node (lf 88520954929289) (lf 15772221512) (lf 88520954929289) (lf 88520954929289)) (lf 8254873627) (lf 9076798001593970114710) (lf 9408965512754617893054))) (node (node (node (lf 4630814725) (lf 3211591) (lf 4630814725) (lf 4630814725)) (lf 53328528777233) (lf 6778560517) (lf 1843297)) (node (node (lf 918828892453707908) (lf 10939990040) (lf 918828892453707908) (lf 918828892453707908)) (lf 368675) (lf 1925339) (lf 68726792429645)) (node (node (lf 3556941829) (lf 1335403) (lf 3556941829) (lf 3556941829)) (lf 16174686381) (lf 114912724066449) (lf 16712114357)) (node (node (lf 10404224882845128286226) (lf 15033262176) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570810925) (lf 6376087635) (lf 3187075))) (node (node (node (lf 2617434119) (lf 3342673) (lf 2617434119) (lf 2617434119)) (lf 10805813401) (lf 98531217821735768159698950) (lf 59930162520101)) (node (node (lf 1771031555610981269512) (lf 10940022812) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 1417261) (lf 15906480269) (lf 69826438291503)) (node (node (lf 17044108140551) (lf 12080472116) (lf 17044108140551) (lf 17044108140551)) (lf 33538661720085) (lf 679955) (lf 8523833435)) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (lf 16980091037) (lf 139103053766813) (lf 3227925))) (node (node (node (lf 13745036271623) (lf 3211631) (lf 13745036271623) (lf 13745036271623)) (lf 3557138469) (lf 40136872591368) (lf 127008828350631)) (node (node (lf 7674638256168252833928) (lf 98966650126366) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488437388) (lf 16040714439) (lf 62129789829200)) (node (node (lf 118208171548823) (lf 1925187) (lf 118208171548823) (lf 118208171548823)) (lf 4161159206) (lf 47834259308566) (lf 68727664902204)) (node (node (lf 8117414157133615939732) (lf 139654889193596) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 17114325167) (lf 69825498701911) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3326269) (lf 1204359) (lf 1204359)) (lf 8191210140627843104918) (lf 1614019) (lf 123710025097375)) (node (node (lf 110511187435657) (lf 117657408552976) (lf 110511187435657) (lf 110511187435657)) (lf 95668720124038) (lf 745551) (lf 1007723)) (node (node (lf 29139004465171) (lf 13422362659) (lf 29139004465171) (lf 29139004465171)) (lf 16040452239) (lf 101553901350691461298487368) (lf 2056439)) (node (node (lf 88520954912905) (lf 139651399532616) (lf 88520954912905) (lf 88520954912905)) (lf 16845873339) (lf 136903762043081) (lf 2089209))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (lf 10625756950164884652048) (lf 1630279) (lf 6510329888)) (node (node (lf 113809185431687) (lf 117657945423896) (lf 113809185431687) (lf 113809185431687)) (lf 483363) (lf 7315529805) (lf 110016824868412175078228012)) (node (node (lf 99516339626131) (lf 16644333688) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 123709085524113) (lf 17114783975)) (node (node (lf 87421711769747) (lf 138553498501216) (lf 87421711769747) (lf 87421711769747)) (lf 11658900734477227884572) (lf 549490837693284378) (lf 3260675))) (node (node (node (lf 9597689991) (lf 3293535) (lf 9597689991) (lf 9597689991)) (lf 10805780625) (lf 118210990497927) (lf 59380406698020)) (node (node (lf 79724190736521) (lf 117658213859356) (lf 79724190736521) (lf 79724190736521)) (lf 7315267629) (lf 6376005711) (lf 110621361574202983892762670)) (node (node (lf 47830433718279) (lf 138550545711156) (lf 47830433718279) (lf 47830433718279)) (lf 32988905898004) (lf 14430134419) (lf 17114833147)) (node (node (lf 33537319477269) (lf 16108052592) (lf 33537319477269) (lf 33537319477269)) (lf 1564735) (lf 139103053652125) (lf 3277079))) (node (node (node (lf 4899020807) (lf 3309935) (lf 4899020807) (lf 4899020807)) (lf 6778429477) (lf 128107132035271) (lf 8781695141208057757862)) (node (node (lf 3422724115) (lf 117658348077086) (lf 3422724115) (lf 3422724115)) (lf 7449485359) (lf 8781650092566125265038) (lf 62129655382064)) (node (node (lf 711652314142883974) (lf 16107724912) (lf 711652314142883974) (lf 711652314142883974)) (lf 34088216215574) (lf 119311441748119) (lf 69827243663455)) (node (lf 1302559) (lf 1144019321196232862) (lf 69825498701855) (lf 3326245)))) (node (node (node (node (lf 1597587) (lf 3326271) (lf 1597587) (lf 1597587)) (lf 1318945) (lf 1613893) (lf 140202699579599)) (node (node (lf 86321394720901) (lf 15771762704) (lf 86321394720901) (lf 86321394720901)) (lf 2617548809) (lf 1695949) (lf 2056427)) (node (node (lf 29139004497941) (lf 15033172003) (lf 29139004497941) (lf 29139004497941)) (lf 3288702993) (lf 123709085573321) (lf 2056419)) (node (node (lf 6789122479188201341064) (lf 14362173526) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824091) (lf 123709622395033) (lf 16980517089))) (node (node (node (lf 11074183301) (lf 3260747) (lf 11074183301) (lf 11074183301)) (lf 10805829789) (lf 56630687899719) (lf 123709890961617)) (node (node (lf 113810124955783) (lf 10201423896) (lf 113810124955783) (lf 113810124955783)) (lf 1532077) (lf 14832771277) (lf 1957999)) (node (node (lf 99516339626117) (lf 17046986878) (lf 99516339626117) (lf 99516339626117)) (lf 483379) (lf 8265082710607389065360) (lf 16712114393)) (node (node (lf 120407060603027) (lf 1925220) (lf 120407060603027) (lf 120407060603027)) (lf 16980091067) (lf 14832853147) (lf 3178761))) (node (node (node (lf 10134610055) (lf 3228003) (lf 10134610055) (lf 10134610055)) (lf 319523) (lf 127008023044231) (lf 61029808365639)) (node (node (lf 114908697059465) (lf 10469859356) (lf 114908697059465) (lf 114908697059465)) (lf 4094009357) (lf 5302181903) (lf 140203773452463)) (node (node (lf 2080563207) (lf 14362001475) (lf 2080563207) (lf 2080563207)) (lf 9002857885867424759956) (lf 671812) (lf 17114816699)) (node (node (lf 270233571774644236) (lf 16913358972) (lf 270233571774644236) (lf 270233571774644236)) (lf 4228243487) (lf 9298167940976811278492) (lf 3293467))) (node (node (node (lf 4899020805) (lf 3219847) (lf 4899020805) (lf 4899020805)) (lf 99517413499013) (lf 128106595147913) (lf 136905372803303)) (node (node (lf 5570224147) (lf 10604077086) (lf 5570224147) (lf 5570224147)) (lf 4228243471) (lf 44535523123217) (lf 1007715)) (node (node (lf 18143619768329) (lf 16913031292) (lf 18143619768329) (lf 18143619768329)) (lf 16711622809) (lf 122609976631447) (lf 69827176546398)) (node (lf 34636831121423) (lf 1548473) (lf 69825364418639) (lf 3260715))))) (node (node (node (node (node (lf 155655) (lf 3244337) (lf 155655) (lf 155655)) (lf 122606352326811) (lf 1515681) (lf 105785658228184424664121374)) (node (node (lf 79791760533807327459983364) (lf 86871082516496) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 319495) (lf 7969930299079227113608) (lf 131957033582792)) (node (node (lf 10403111059) (lf 139648580960286) (lf 10403111059) (lf 10403111059)) (lf 11879702671) (lf 62127843418185) (lf 679987)) (node (node (lf 17593863929864) (lf 13422592072) (lf 17593863929864) (lf 17593863929864)) (lf 8254890043) (lf 9076798002144061571222) (lf 17114816735))) (node (node (node (lf 4630585349) (lf 3293509) (lf 4630585349) (lf 4630585349)) (lf 53328528793617) (lf 55530236715013) (lf 8265145767599913156766)) (node (node (lf 95118293049477) (lf 85772107743256) (lf 95118293049477) (lf 95118293049477)) (lf 3221536776) (lf 1794255) (lf 68727060930637)) (node (node (lf 29139004465157) (lf 15436374118) (lf 29139004465157) (lf 29139004465157)) (lf 16174686383) (lf 132505178595473) (lf 1728691)) (node (node (lf 7969822190145161560200) (lf 139652339056726) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723570860085) (lf 1117015867454570648) (lf 1974497))) (node (node (node (lf 1543577607) (lf 3244369) (lf 1543577607) (lf 1543577607)) (lf 10805829777) (lf 56630687883271) (lf 106993846205060452603936802)) (node (node (lf 44533509398541) (lf 139648178307096) (lf 44533509398541) (lf 44533509398541)) (lf 1532067) (lf 13758931085) (lf 69826572574767)) (node (node (lf 17044108140563) (lf 123157382692916) (lf 17044108140563) (lf 17044108140563)) (lf 837768498751226002) (lf 1728595) (lf 8523849851)) (node (node (lf 981886983952629915) (lf 15435915366) (lf 981886983952629915) (lf 981886983952629915)) (lf 12685058205) (lf 9224371956933029675162) (lf 3211535))) (node (node (node (lf 13356032135) (lf 3309933) (lf 13356032135) (lf 13356032135)) (lf 1466531) (lf 40136939708425) (lf 56631426072614)) (node (node (lf 7674638247921714299016) (lf 139648446742556) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11611185293) (lf 16040730831) (lf 62129856946225)) (node (node (lf 87421443301523) (lf 1597540) (lf 87421443301523) (lf 87421443301523)) (lf 4228276247) (lf 52232641372183) (lf 8389607532)) (node (node (lf 121506572181645) (lf 139654083887216) (lf 121506572181645) (lf 121506572181645)) (lf 12819325087) (lf 69825498701915) (lf 3293473)))) (node (node (node (node (lf 1204357) (lf 3244349) (lf 1204357) (lf 1204357)) (lf 122608365592727) (lf 581699) (lf 123710025162959)) (node (node (lf 84122371432581) (lf 9664225296) (lf 84122371432581) (lf 84122371432581)) (lf 56628003266567) (lf 647245) (lf 893035)) (node (node (lf 1220629) (lf 1597475) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 53331750363153) (lf 2007267)) (node (node (lf 101715631349911) (lf 131954818023496) (lf 101715631349911) (lf 101715631349911)) (lf 4501284810151336230938) (lf 123709622509769) (lf 17114833145))) (node (node (node (lf 2508919334607006007301) (lf 3227975) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 53328528744465) (lf 97926681079912863791333380) (lf 53332689952801)) (node (node (lf 9961593105864873598982) (lf 98966247473176) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 483373) (lf 1053962173398220994) (lf 68726792429613)) (node (node (lf 83417800140907063963435012) (lf 1925283) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132503030833297) (lf 132506252353741) (lf 16980549813)) (node (node (lf 10404368998033204142098) (lf 15772418144) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570810909) (lf 8255168603) (lf 3195139))) (node (node (node (lf 4764917767) (lf 3162463) (lf 4764917767) (lf 4764917767)) (lf 123705863938201) (lf 118211393167559) (lf 55531981545509)) (node (node (lf 2951623176328392572936) (lf 98966515908636) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 3288703013) (lf 8707854109071898083468) (lf 69826438094895)) (node (node (lf 2080579607) (lf 15772057652) (lf 2080579607) (lf 2080579607)) (lf 32988906012708) (lf 6107619411) (lf 8523833403)) (node (node (lf 18143888236565) (lf 138553901154406) (lf 18143888236565) (lf 18143888236565)) (lf 103915996946589) (lf 139103322218701) (lf 3277077))) (node (node (node (lf 1140924423) (lf 3244399) (lf 1140924423) (lf 1140924423)) (lf 3020201989) (lf 43985364631560) (lf 135805189808295)) (node (node (lf 1204243) (lf 10603749406) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 13893165199) (lf 62129789829168)) (node (node (lf 118207768879239) (lf 1597547) (lf 118207768879239) (lf 118207768879239)) (lf 4161159190) (lf 51682885550102) (lf 8389492796)) (node (lf 8117414157133615939724) (lf 17114325151) (lf 53332690001951) (lf 3227941)))) (node (node (node (node (lf 1335431) (lf 3162431) (lf 1335431) (lf 1335431)) (lf 8191210140627843104910) (lf 1630403) (lf 140202699612375)) (node (node (lf 900799099506311300) (lf 123154966773776) (lf 900799099506311300) (lf 900799099506311300)) (lf 126455515504802) (lf 876623) (lf 1941739)) (node (node (lf 1946329107) (lf 13423108168) (lf 1946329107) (lf 1946329107)) (lf 1450033) (lf 101553310987325458780586000) (lf 2023651)) (node (node (lf 119307817394325) (lf 123159664394326) (lf 119307817394325) (lf 119307817394325)) (lf 12819325107) (lf 119311441666201) (lf 2089201))) (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (lf 10625756950164884619280) (lf 47834058006599) (lf 53332622835744)) (node (node (lf 96217938927759) (lf 123155503644696) (lf 96217938927759) (lf 96217938927759)) (lf 876603) (lf 7315497029) (lf 1135039063399415980)) (node (node (lf 86321931657349) (lf 16912449571) (lf 86321931657349) (lf 86321931657349)) (lf 434227) (lf 132505178546321) (lf 17114783959)) (node (node (lf 102815008792731) (lf 139653010145376) (lf 102815008792731) (lf 102815008792731)) (lf 11658900734476825231388) (lf 14967087323) (lf 3293443))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (lf 15100813465) (lf 127007083520135) (lf 55531914428452)) (node (node (lf 97316511015053) (lf 123155772080156) (lf 97316511015053) (lf 97316511015053)) (lf 4094009381) (lf 7449747535) (lf 140203907735783)) (node (node (lf 5838675991) (lf 139650057355316) (lf 5838675991) (lf 5838675991)) (lf 101716973740181) (lf 14698569875) (lf 16980599003)) (node (node (lf 33537050976269) (lf 16643981419) (lf 33537050976269) (lf 33537050976269)) (lf 4228341791) (lf 1135030266232520908) (lf 3326231))) (node (node (node (lf 1140924421) (lf 3342703) (lf 1140924421) (lf 1140924421)) (lf 6778298373) (lf 114912455614601) (lf 9076843046387410583718)) (node (node (lf 5570207763) (lf 123155906297886) (lf 5570207763) (lf 5570207763)) (lf 4228243495) (lf 1712209) (lf 16175145169)) (node (node (lf 1253401) (lf 16643981379) (lf 1253401) (lf 1253401)) (lf 12416622745) (lf 122610110881991) (lf 69827243663423)) (node (lf 34636831121435) (lf 1564861) (lf 69825364451415) (lf 3162411)))) (node (node (node (node (lf 873787397950718084) (lf 3350935) (lf 873787397950718084) (lf 873787397950718084)) (lf 18144022470681) (lf 5167980613) (lf 122609976598687)) (node (node (lf 95117487743109) (lf 131951059927056) (lf 95117487743109) (lf 95117487743109)) (lf 3288653833) (lf 1679555) (lf 1941613)) (node (node (lf 1946361877) (lf 15033720928) (lf 1946361877) (lf 1946361877)) (lf 7583703085) (lf 132505178595529) (lf 2056403)) (node (node (lf 7969714099905612644488) (lf 15772336214) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16845856923) (lf 136904298930329) (lf 2072817))) (node (node (node (lf 13221666949) (lf 3293515) (lf 13221666949) (lf 13221666949)) (lf 123705863954589) (lf 47833655336967) (lf 15101305041)) (node (node (lf 927837190414786694) (lf 15771828248) (lf 927837190414786694) (lf 927837190414786694)) (lf 1925293) (lf 15906513101) (lf 69826572574823)) (node (node (lf 702645114753925252) (lf 12080144436) (lf 702645114753925252) (lf 702645114753925252)) (lf 417811) (lf 8855378520966094717072) (lf 16712114361)) (node (node (lf 102815008776339) (lf 16107044964) (lf 102815008776339) (lf 102815008776339)) (lf 103916399665309) (lf 14967070931) (lf 3211529))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (lf 417827) (lf 7896134315035445444742) (lf 61029808365607)) (node (node (lf 114910844559503) (lf 15771861020) (lf 114910844559503) (lf 114910844559503)) (lf 7315365933) (lf 7449862223) (lf 8855513644349823500462)) (node (node (lf 47830836371463) (lf 14362894422) (lf 47830836371463) (lf 47830836371463)) (lf 9002839869819446395028) (lf 671764) (lf 16846119099)) (node (node (lf 270231922305826828) (lf 17046683755) (lf 270231922305826828) (lf 270231922305826828)) (lf 8523341871) (lf 1135028616763637916) (lf 3326235))) (node (node (node (lf 1677860873) (lf 3309947) (lf 1677860873) (lf 1677860873)) (lf 94569074278532) (lf 128107668906181) (lf 132506789404873)) (node (node (lf 3025491222364862709779) (lf 15771877406) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7449600047) (lf 62128917192783) (lf 1007699)) (node (node (lf 18143619751945) (lf 17046683715) (lf 18143619751945) (lf 18143619751945)) (lf 136351858458776) (lf 118211661586583) (lf 69827176546366)) (node (lf 52231030448159) (lf 12685025441) (lf 52232641437727) (lf 3309867))))) (node (node (node (node (node (lf 286727) (lf 3309873) (lf 286727) (lf 286727)) (lf 87421577519247) (lf 855787295642878112) (lf 105785658223678075989245982)) (node (node (lf 84122371432583) (lf 9663963152) (lf 84122371432583) (lf 84122371432583)) (lf 843815) (lf 8560226109437932765320) (lf 136355080093896)) (node (node (lf 12013756563) (lf 12080021539) (lf 12013756563) (lf 12013756563)) (lf 16040468655) (lf 62128917192781) (lf 67076786634802)) (node (node (lf 88520954929301) (lf 126457259802696) (lf 88520954929301) (lf 88520954929301)) (lf 4228341787) (lf 9076770979996205891734) (lf 17114718399))) (node (node (node (lf 2483200005) (lf 3342661) (lf 2483200005) (lf 2483200005)) (lf 18143888220177) (lf 6778626117) (lf 9371954918371161129118)) (node (node (lf 112710479093893) (lf 86871619387416) (lf 112710479093893) (lf 112710479093893)) (lf 3221520392) (lf 1925327) (lf 68727060930605)) (node (node (lf 1946329093) (lf 876579) (lf 1946329093) (lf 1946329093)) (lf 132503030849681) (lf 123709085556937) (lf 9224480056518695862450)) (node (node (lf 1269787) (lf 15033204832) (lf 1269787) (lf 1269787)) (lf 68723570860061) (lf 1117015867454455960) (lf 1144052860462170336))) (node (node (node (lf 2617319431) (lf 3260753) (lf 2617319431) (lf 2617319431)) (lf 15100813471) (lf 98530627489893313900199942) (lf 1053968771877191842)) (node (node (lf 26940249612297) (lf 86871887822876) (lf 26940249612297) (lf 26940249612297)) (lf 1925307) (lf 15906611405) (lf 62129856700463)) (node (node (lf 1677910035) (lf 12080414772) (lf 1677910035) (lf 1677910035)) (lf 1482805) (lf 712787) (lf 8389615707)) (node (node (lf 981886983818403986) (lf 15772467302) (lf 981886983818403986) (lf 981886983818403986)) (lf 16980091061) (lf 139103322218715) (lf 3244303))) (node (node (node (lf 7305658333200028598407) (lf 3342701) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1859747) (lf 44535120437257) (lf 60480052314150)) (node (node (lf 7674638256168252850316) (lf 10603487262) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12684992653) (lf 14027448463) (lf 62129856716849)) (node (node (lf 118207768879251) (lf 15436636262) (lf 118207768879251) (lf 118207768879251)) (lf 3422871575) (lf 51682885648454) (lf 68727664902204)) (node (node (lf 6936696433977169445004) (lf 138555109113976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 17114325179) (lf 53332690034719) (lf 3326241)))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 1335429) (lf 1335429)) (lf 7010483411371519295630) (lf 680003) (lf 140202833862871)) (node (node (lf 110510650499205) (lf 13087408144) (lf 110510650499205) (lf 110510650499205)) (lf 6912532487) (lf 745549) (lf 909419)) (node (node (lf 29138736029715) (lf 1335363) (lf 29138736029715) (lf 29138736029715)) (lf 12819226767) (lf 62127843385361) (lf 2007251)) (node (node (lf 119307817394327) (lf 136352864600136) (lf 119307817394327) (lf 119307817394327)) (lf 12819341499) (lf 136904298930391) (lf 2089213))) (node (node (node (lf 9463472261) (lf 3260743) (lf 9463472261) (lf 9463472261)) (lf 10625473221738958618640) (lf 112713432342661) (lf 6510329936)) (node (node (lf 87420906365063) (lf 13087473688) (lf 87420906365063) (lf 87420906365063)) (lf 385059) (lf 1679437) (lf 110016382146554406048989228)) (node (node (lf 86321931657363) (lf 16107044899) (lf 86321931657363) (lf 86321931657363)) (lf 16174686353) (lf 132505178579089) (lf 16712130791)) (node (node (lf 10404369013426501156891) (lf 131956428636256) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 68723570745373) (lf 6376087579) (lf 3227907))) (node (node (node (lf 4765048839) (lf 3211615) (lf 4765048839) (lf 4765048839)) (lf 10805813393) (lf 127007486189767) (lf 59930162274341)) (node (node (lf 2951695233922430500872) (lf 13087506460) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 4094042157) (lf 1695823) (lf 110620845065368920025317422)) (node (node (lf 47830836387863) (lf 131953475846196) (lf 47830836387863) (lf 47830836387863)) (lf 32988906012692) (lf 5839151123) (lf 8255135803)) (node (node (lf 33537319477275) (lf 139653412798566) (lf 33537319477275) (lf 33537319477275)) (lf 139100905971869) (lf 123709890863261) (lf 3211543))) (node (node (node (lf 1677795335) (lf 3260783) (lf 1677795335) (lf 1677795335)) (lf 6778363941) (lf 43985364615176) (lf 9076870068535266394310)) (node (node (lf 1543675923) (lf 13087522846) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 16040845519) (lf 508967238280806448)) (node (node (lf 118208171532435) (lf 1925315) (lf 118208171532435) (lf 118208171532435)) (lf 3355754518) (lf 122610110882003) (lf 9335178535360133824700)) (node (lf 8117414155484147122316) (lf 140200551866527) (lf 69825498701903) (lf 3260709)))) (node (node (node (node (lf 1597575) (lf 3211583) (lf 1597575) (lf 1597575)) (lf 8191210140627843072142) (lf 1728707) (lf 122610245099679)) (node (node (lf 1155085) (lf 9664495632) (lf 1155085) (lf 1155085)) (lf 126455045701766) (lf 876635) (lf 1958123)) (node (node (lf 3556941843) (lf 14362001443) (lf 3556941843) (lf 3556941843)) (lf 3288719377) (lf 101553901283135817486237712) (lf 2023635)) (node (node (lf 119307280490633) (lf 14362116182) (lf 119307280490633) (lf 119307280490633)) (lf 12819325083) (lf 136903762043033) (lf 2089185))) (node (node (node (lf 11074117765) (lf 3195211) (lf 11074117765) (lf 11074117765)) (lf 88521357631641) (lf 56630151028807) (lf 53332622835744)) (node (node (lf 113810124972175) (lf 10201366552) (lf 113810124972175) (lf 113810124972175)) (lf 10994736881380318609442) (lf 5167947789) (lf 1080994218401956012)) (node (node (lf 99516339658901) (lf 16912769148) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 132506252353681) (lf 16577781975)) (node (node (lf 120407194837147) (lf 15435874404) (lf 120407194837147) (lf 120407194837147)) (lf 12685107381) (lf 14832853203) (lf 3326211))) (node (node (node (lf 11208302727) (lf 3342687) (lf 11208302727) (lf 11208302727)) (lf 1335331) (lf 127008023109831) (lf 59380406452260)) (node (node (lf 114908697059469) (lf 10469802012) (lf 114908697059469) (lf 114908697059469)) (lf 3020201997) (lf 6375989319) (lf 132507192058063)) (node (node (lf 2080563219) (lf 13422362691) (lf 2080563219) (lf 2080563219)) (lf 6936804533563976614036) (lf 981902380672499858) (lf 16980598971)) (node (node (lf 144131132739452940) (lf 16644923512) (lf 144131132739452940) (lf 144131132739452940)) (lf 8523341883) (lf 1008927827197264028) (lf 3244315))) (node (node (node (lf 1677795333) (lf 3252619) (lf 1677795333) (lf 1677795333)) (lf 55528894275589) (lf 128107668906183) (lf 9076870068535266164902)) (node (node (lf 1812127763) (lf 10604019742) (lf 1812127763) (lf 1812127763)) (lf 3154436111) (lf 53331750412361) (lf 16175145137)) (node (node (lf 18143619768341) (lf 16644595832) (lf 18143619768341) (lf 18143619768341)) (lf 16711622837) (lf 119311441649815) (lf 69827243532351)) (node (lf 34636831121431) (lf 1564857) (lf 52232909938719) (lf 3195179)))) (node (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (lf 53328528793629) (lf 55530505183301) (lf 140202699579551)) (node (node (lf 95118293082253) (lf 136349106503696) (lf 95118293082253) (lf 95118293082253)) (lf 3288637449) (lf 1794253) (lf 68727060930661)) (node (node (lf 29138736029701) (lf 819235) (lf 29138736029701) (lf 29138736029701)) (lf 7583703057) (lf 114912858284177) (lf 2056371)) (node (node (lf 7969822190145161576596) (lf 131955757547606) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9224227824150620029082) (lf 136903761928345) (lf 2072801))) (node (node (node (lf 13221798021) (lf 3342667) (lf 13221798021) (lf 13221798021)) (lf 88521357598865) (lf 56629748359175) (lf 8302034753247350751392)) (node (node (lf 927837191354318991) (lf 131951596797976) (lf 927837191354318991) (lf 927837191354318991)) (lf 1433763) (lf 14027432077) (lf 62129856897103)) (node (node (lf 810731505810817156) (lf 13087703092) (lf 810731505810817156) (lf 810731505810817156)) (lf 12550840499) (lf 8855446076609906966672) (lf 16712016089)) (node (node (lf 120407194820755) (lf 16643981412) (lf 120407194820755) (lf 120407194820755)) (lf 139100906021045) (lf 16846151899) (lf 3326217))) (node (node (node (lf 13355835527) (lf 3342691) (lf 13355835527) (lf 13355835527)) (lf 811043) (lf 8486430125394151096454) (lf 61029808136231)) (node (node (lf 114909770817673) (lf 131951865233436) (lf 114909770817673) (lf 114909770817673)) (lf 3984766962290204639244) (lf 6375989263) (lf 9372026984762365821102)) (node (node (lf 5838725143) (lf 15033172035) (lf 5838725143) (lf 5838725143)) (lf 9002857884217955877012) (lf 5503483924) (lf 9372081034554964132026)) (node (node (lf 88521223397525) (lf 17047576702) (lf 88521223397525) (lf 88521223397525)) (lf 8523341855) (lf 1135030266232406172) (lf 3178785))) (node (node (node (lf 40133852274697) (lf 3342715) (lf 40133852274697) (lf 40133852274697)) (lf 1368103) (lf 128107668971721) (lf 136904835915977)) (node (node (lf 10134659219) (lf 131951999451166) (lf 10134659219) (lf 10134659219)) (lf 4058562945784431820814) (lf 53331750412305) (lf 1007667)) (node (node (lf 17593863946260) (lf 17047249022) (lf 17593863946260) (lf 17593863946260)) (lf 1531963) (lf 122609976533143) (lf 69827176415294)) (node (lf 52228882915351) (lf 1548465) (lf 69825364418591) (lf 3326251))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159a3a8c6930ea1 0x1c441b049ed8876 0x9ec1e6835786ae 0x1d143bf49ef8276) (w 0x15a24f9c3df13e3 0xb940f349f58a8e 0x1bf42ad49f785c6 0x108432b49f98eca)) (q (w 0xfac16449fb8d3e 0x1bf43bf49fd87ce 0x2806091834e93ff 0xdd41ad4a03866a) (w 0x1c0c1b74a05878a 0x10ec2b64a078cca 0x282e2f989f29413 0xadc1ee828106d5))) (q (q (w 0x243d787b10ff2 0x1c643918670941b 0x284635e877c941f 0x4060ef81010385) (w 0x7a40f883910391 0x284e37f836c83bf 0x1c142b44a158efe 0x286619a836c942f)) (q (w 0x151c2ae4a1b82be 0x287e39a8584943b 0x1d143b44a2182d6 0x6cc09981e69447) (w 0x5940b4801c944b 0x151c0af856a944f 0x57c2ff85689453 0x1c5c2c44a2b8a8e)))) (q (q (q (w 0x183422685838b06 0x1cac39689e68b13 0x28b63d189b28e2f 0x91c4814a2f8f32) (w 0x90c0d14a319366 0xf941f482c89467 0x28de12081a2946b 0x260a51cc6430cc1)) (q (w 0x263a51dc59f0b3a 0x28f651d89b10b36 0x230445885991169 0x1e644f54599947a) (w 0x20da51fc793147b 0x90447a4a4190f6 0x16544ca4a4384aa 0x166c4c04a459306))) (q (q (w 0x19a522ca450b22 0x1e3c4f44a4788a6 0x1952524ca3f13ce 0xe2c0d84a4b8e02) (w 0x11442c3438b8b62 0x293630885848b63 0x160a527c6fd0ef5 0x92c4634a5188a6)) (q (w 0x295611b820e94a7 0x58a52bc71906b5 0xbdc1b54a598f9e 0x8dc10842f785f6) (w 0x297619a835094b7 0x12643fe88551079 0xd041ad4a5f856e 0x298e229801c94c3))))) (q (q (q (q (w 0x1ffe15b87b90ffd 0x1f42510c61f1441 0x12e424547d190ee 0x1ee43ea44b98912) (w 0x24cc4bb801c8fab 0x16542cf89a092ef 0x263c2cb898094cb 0x114c2c34a6594ca)) (q (w 0x29a62e0862694cf 0x298a535c69f116d 0x9544ca4a63882a 0x29be308858294db) (w 0xada538c74b0efd 0x6ec2e247fd8ffa 0x4dc0d245558aaa 0x23bc00e4a738496))) (q (q (w 0x5b40b388ef91d2 0x289c4794a7582d6 0x289e53a891912ba 0x29de14982c10689) (w 0x1da253cc26306ee 0x1a7c3b64a7b875a 0x29fe3cc89a294fb 0x1d02540c0930339)) (q (w 0x24c0d14a8386f6 0x2a1e19a834c950b 0x2a261848301080d 0x2a2e09a812f0039) (w 0x188a546c1350349 0x85c10784e90b82 0x2a461d6834c951f 0x2a4e24c8a4110d5)))) (q (q (q (w 0x21dc3d74a958d9e 0x2a6600487f9152f 0x20e254dc75f0e4d 0x2a5e24c8009152e) (w 0x194a54ec8771071 0x17ac2b34a9f8df6 0x2312551c5471543 0x10cc552caa30f26)) (q (w 0x6dc2e585c4954f 0x2aae19a836a9553 0xf061e083d10591 0x1eda1e8c2730ca9) (w 0xd0408547b78f72 0x2ab638086508f73 0x170c3af4aaf8ab6 0x15f43a08a790e4e))) (q (q (w 0x85410b81050aee 0x86c31c45c380ca 0x231450588a70b86 0xb0418583090f26) (w 0x22f433586690e5e 0x22fc28588c31166 0xa4c55387990f42 0x22fa53cc06504c6)) (q (w 0x22dc13989fb0f42 0x230c53c872b115a 0x4cc5304a798f32 0x2a9e13982a094c3) (w 0x22c42288aa51165 0x29e62198a79154b 0x2ac62ae80f10355 0x1d92559c27313f5)))))) (q (q (q (q (q (w 0x142c3174ab58e8a 0x17843d088bf156f 0x29e62198aa514f2 0x1572552c7010abd) (w 0x8ec2e14ab98252 0x2aee13986568b87 0xa4a55ec3010525 0xc240328abf84c6)) (q (w 0x2b0e2a385669583 0xb22562c50b0c71 0x144431b4ac78eb6 0x2b2e210855a9593) (w 0x22566c11d1199 0x270a3d7c7b10f5e 0x265a3d8c9930842 0x9cc4cb4acf8d3e))) (q (q (w 0x2b4e382855c95a3 0x1da256ac1b50425 0x1a7c4c64ad78742 0x1f40c14ad9930a) (w 0x2b76041846a95b7 0x250456fc421128d 0x2b8e3ff887495c3 0x2342572c4b50ec9)) (q (w 0xe643934ae78106 0x1a7c3d0894e8733 0x142c2364ae9928e 0x2972576c08315d7) (w 0x108c4c24aef8246 0x2a6415b4af18856 0x2ba657487649533 0x1d1457481230ac1)))) (q (q (q (w 0x2bd634f876495e7 0x2bcc21087a1131a 0x11b2579ca790e8a 0x2bb44de4af78106) (w 0x10cc57989850f42 0x1582579ca7908a2 0x264c4e18af98842 0x1fe415b4afb8f26)) (q (w 0x2bf6381836a8ff3 0x2bfe2ae86fd0ec9 0x1942580c6ff0ec9 0x114457d4b038df6) (w 0x108457589bc960b 0x20e424c4b078106 0x2c2656c87649073 0x2c1e3a28561160e))) (q (q (w 0x2c1a585c3b70591 0x29e42198b050f42 0x10842344b0588a2 0x2344586c50b160f) (w 0x23fa587c8d711be 0x282c4784b119416 0x27ec50588f69627 0xc242e18b111626)) (q (w 0xcfc14982c30616 0xf141b0835b04d2 0xddc3a08575161e 0x1d8403282630866) (w 0xb221b0c72b0ee2 0xd821dec3cd077a 0x19a43978af30f42 0x47408684510cd6))))) (q (q (q (q (w 0x1da21b0ca79160a 0x2bce2ad85c38dfa 0x2b72582c7a113c9 0x264c4e18b118842) (w 0xd8422884330f26 0x1c7c1af436194f2 0xb8e171835a9627 0x2b3258ac12306a1)) (q (w 0x41c1a24acd8246 0x142c2888890820f 0x2c660a68370962f 0x2258dc6ff0efd) (w 0x278a3d4c7ab0f52 0x6cc10947ab8f42 0x2c7e1ef8b18963b 0x11444c8843315d9))) (q (q (w 0x48c57c4b218f56 0x2702592c9c11647 0x1e645904b2784e6 0x238a1b0ca7906c2) (w 0x5542b54b21878a 0x2cae2a384331653 0x2cb61b089a314f2 0x2b1a597cb2715dd)) (q (w 0x97458a4ac78d36 0x2b445774b3184b2 0x2cd62f086329667 0x2b3e3a28acf0ec9) (w 0x1e4c3d089a5133e 0xd845968b2b166f 0x5440c1436194f2 0x2cb6122840694f3)))) (q (q (q (w 0x2af21b0c79906c1 0xf4c1b84abd84c6 0x2cee19a836e9673 0x61259ec3df11fd) (w 0x9cc1514b3f823e 0x2d0e0d981ea9683 0x1da25a2c09f01cd 0x2d261a78b478dfe)) (q (w 0x13a43c285bf0c45 0x1e160418b408b7f 0xd825a5c3ef0f15 0x2a8c51f4b4d86f6) (w 0x165c3cc89a30866 0x19a43978b4d0e82 0x4242ab4b4f86c2 0x2d4e04680e296a3))) (q (q (w 0x7aa5aac5971505 0x167c5414b57836e 0x2d6e0d9820e96b3 0x1eaa5aec15f1205) (w 0x27042198b070a16 0x2d3c22887291322 0x1e4c55189ea8f57 0x2d3c39487ab1346)) (q (w 0x8dc0cf47298866 0x4a41a747ab9516 0x1eac4724a8b875a 0x57c5458aa1120a) (w 0x10cc131856b0286 0x151c19a8065082a 0xdba5a7c73b0e7a 0x23cc3d58b5f8286))))))) (q (q (q (q (q (q (w 0x26945458a0b11a6 0x1054131827f169e 0x1cf4394836100ca 0x2c3a5a7c3350e76) (w 0x1eac21987a114f6 0x1054032873d0e76 0x4a457d4b0f84c6 0x1eac587874511ca)) (q (w 0x19420a826302d6 0x264a39dc73b0e7a 0x1eae4e1873d9596 0x264c3d08ab313c9) (w 0x2c3447f4ab39386 0x282c47b88f10f42 0x114439d84331566 0x1cee3948361169e))) (q (q (w 0x41c3af8b510e4d 0x10545478211072e 0x12942768241020f 0x165c2cf899d08ba) (w 0x18ac032841504c6 0x1d7e54183470ec2 0x1d7c2748b5908b9 0x19420a8b5511e6)) (q (w 0x19a4219872f1546 0x1ca439d83610cd6 0x2a0e1a28a9a8ebf 0xe6e1ce839b0e4d) (w 0xe6c10a83950731 0xe560b285571506 0x12942768aa311e6 0x165c2cf818f08ba)))) (q (q (q (w 0x1cbc131837b0e82 0x19a403284150866 0x1ca43b083610cd6 0x63e3af873b068e) (w 0x16f40b28a770e4d 0x13a42df86230c52 0xe6603282630afe 0xa4a1cec59f0e81)) (q (w 0x1d7c1cc818f0586 0x19ac032872f04c6 0x1cec1a383610c56 0x17cc4f98728831f) (w 0xeac3b3418f831e 0xe5408343998d4e 0x28a44828241082a 0x1d84315843304c6))) (q (q (w 0x13b44d289df068e 0x167c22e84a509d2 0x63c5a687410b2e 0x19420a872f0e76) (w 0x1ca41b0866b0cd2 0x1264520884e820f 0x2d4a1cac607031f 0x1d6c5a545bf8136)) (q (w 0xc2e18580bc8c53 0x41a393c70b0f15 0x1cac3a041078f26 0x1d14574473b86f2) (w 0x165c39d879312aa 0x1ca41b086690e5e 0x2a844aa475f820e 0x10cc4a185470f26))))) (q (q (q (q (w 0x2afa083c75f020e 0xe6c0e383c51512 0x85410b81650aae 0x24142abc2411582) (w 0x10cc56185eb0bda 0x13b427484a50e56 0x105439d859f08ba 0x155c4794a4180ca)) (q (w 0x1cac20a80651416 0x29de1e18b0a8aaf 0x19ac52085571349 0x13b427484a5169a) (w 0x41c39d859f08ba 0x10541b0872f0cd2 0x1e4c39480650ebe 0xd443818652820f))) (q (q (w 0x155e04182a486c3 0x1dea334c0b501d1 0x1b6c164466b8d7a 0x1d7e30685808e53) (w 0x29062a886090b01 0x29da541c25103e1 0xb22544c3c713b6 0x20821dcc3b90792)) (q (w 0x9f41ac482190f6 0xd5a547c2bb067e 0x13ac36f4a9b84d2 0x1b243658a5e89d7) (w 0x2ba638086649583 0x199a57dc67f0e81 0x2c3635e8b0b850e 0x2c3e32186bd0cc5)))) (q (q (q (w 0x1dea5a5c5ff13e5 0xa1c3324b4d8e8a 0x2a360488a8c969f 0x156a5a8c69f0ecd) (w 0x17fc4814b538e02 0x67a5aac9a313d6 0xd5a5acc1a30062 0x2ba42b54b61826e)) (q (w 0x2d960da839e96c7 0xd5a5b3c41b0909 0x2a6a018c0310066 0x1841494b69821a) (w 0x10ec2b542938612 0x2dae086855c8613 0x19a22eec5dd0c7d 0x1c8c1ac466987fe))) (q (q (w 0x143c2374b6d8e1a 0x1c34391835c96df 0x2dce39b867896e3 0x160a3dbc7b70011) (w 0x1cdc33a4b758c12 0x2de6040846e96ef 0x2dee4f2831f1145 0x3a25bec0b5042d)) (q (w 0x1af43784b7f815e 0x190c3314b818a1e 0xb8e171835c9707 0x2a6a5c2c60f143d) (w 0x1aec3c54a9b8742 0x2e263218664970f 0x2e2e34e87430edd 0x2e36440831f117d)))))) (q (q (q (q (q (w 0x278a279c0b709e5 0x122a5c7c8a1063e 0x3825c8c5310cfa 0x22425c9c05700ba) (w 0x2a5a5cac98d063e 0x19e25cbc42b084e 0x1d143be4b998d76 0x2e7622a8b909737)) (q (w 0x10b424c8a9d1045 0x2a7634f86a51047 0x2e7e4c884211381 0x2e8601b82e504f9) (w 0xa4a185c05d0615 0x9845d0429384c6 0xa5e13182969743 0xd1214ac2630529))) (q (q (w 0x1a5c36e434584ca 0x117e20a845e8dbb 0x1172323c4190c8d 0x104c218445d882a) (w 0x16262c685888863 0x1ada36fc6970dbd 0x1a5435a46b78d2a 0x1ae634a86b88d6b)) (q (w 0x13aa13ec26104f9 0x4dc50244eb8d2e 0x1ace34686b2940b 0x1aba358c68d0d61) (w 0x102c21646af8d1a 0x111e2068446885b 0x1122225c40d0895 0x1a3c3684449881a)))) (q (q (q (w 0x1b4e34786d28da3 0x1912367c68f0d9d 0x96413c46458d22 0x29ce1ba8a7284f3) (w 0x2a3a2dfc2490b7d 0x1a3454e42c5858a 0x2a763478ac0951f 0x22506c2591419)) (q (w 0x1eb400447b58f6a 0x263d980088f5b 0xada3d9c7f5056d 0x1fec15b47f58fee) (w 0x1fde41a8498856f 0x12623fdc8370931 0x20f424c48359076 0x126641f8498906f))) (q (q (w 0x191241dc85b0c89 0x2164322483d90be 0x191642e8644907f 0x1d4242cc87f0ea1) (w 0x21e440a475190fa 0x20a643c8828902b 0x21a2426c8791099 0x21e43d9485b90f2)) (q (w 0x1fde43c87f68f67 0x218a3f5c87b0fd5 0x21ec3d6485d90f6 0x1fd643d87f48f5b) (w 0x20fa3fdc87b0ff5 0x21dc3e5483f90f6 0x1fb643b87ec8f97 0x20ea416c8771059))))) (q (q (q (q (w 0x21c43f7483b90ee 0x217e438886e8fdf 0x211a417c871105d 0x21c4004484790e2) (w 0xade43882b68013 0x1f6a41ac8711069 0x21543f247db90aa 0x209642a88248fcb)) (q (w 0x2122418c8551061 0x2154429484990aa 0x1ed642a87b490a7 0x206a41bc855106d) (w 0x20743f9481b903a 0x1f7640e87dc8fe7 0x204a3dfc81d0f7d 0x20743f34813903a))) (q (q (w 0x202640e88088fcf 0x7240ec96f0039 0x105c00e44a38946 0x104e209801c882f) (w 0x7242ac90d0039 0x102400e486392da 0x105620a801c8813 0x7220cc4190039)) (q (w 0x12a400e449d893a 0x21a64b2801c8953 0x72437c9590039 0x25fc00e487192f6) (w 0x21e64b9801c90ef 0x7243dc95d0039 0x22bc00e487d92ce 0x22be4b0801c90ff)))) (q (q (q (w 0x72486c93f0039 0x233c00e488f911e 0x6e00d84ac803b 0x12b2467c9110959) (w 0x5c25640118022 0x12b649688ce802f 0x191a40ec92d1039 0x95c42a464784ce)) (q (w 0x218e495886290ab 0x1062204c90f0811 0x97c41e441984ce 0x191612f8644907b) (w 0x20ea41fc25f107d 0x2484434483b84be 0x21be48a886e90d3 0x21da438c93710e1))) (q (q (w 0x24c443c48779276 0x21ee48c887a90f3 0x21fa43ec92510f9 0x2474457487f9156) (w 0x233e484890c915f 0x72447c889111d 0x102c547401d9196 0xd861398360921b)) (q (w 0x9f2488c08b1739 0xd74171893f8066 0x5c00d897685c7 0x286a4acc9d70022) (w 0xcd41a7495d87be 0xb4c25a8a5e92c3 0x259632986550d1a 0x259e4a0843b1291)))))))) (q (q (q (q (q (q (q (w 0x25b62fe85f7106d 0x25be4a786bd1291 0xd324b9c50f0de5 0x14ac075497b84e6) (w 0x2d4437f897a92ff 0x2b06199836c951f 0xc0e181830f01c1 0xcfc01dc03b06b1)) (q (w 0x2e840f842c5858a 0x1bec3b24b9d86ae 0x152454b4ba38ca6 0x4742b04ba58a96) (w 0x2ea6285846e974f 0x2eae5cf89910106 0x234457384211751 0x2eb608e818495cf))) (q (q (w 0x19525d7c5070c71 0x434380835704d2 0x2e925d8c5610ab6 0x17842c54bb380de) (w 0xa0c1448a98976b 0xcfc162835a8507 0xca419182c8858b 0xa9c03480ea976f)) (q (w 0x1eba5dcc2691742 0xf4c2034bbb828e 0x2efe228858a977b 0x190c35e82870cc5) (w 0xa8413787fc9783 0x2f0e1ee836907ae 0x12625e2c5e514e1 0x12625e3c4fd0a0e)))) (q (q (q (w 0x18dc37985ef0d42 0x1ed45e18bc5178e 0x1dc03781470f6e 0x16ca5e1c18502fe) (w 0x18b45e38bc98e96 0x192c3ba87069797 0x3d45e586f30de2 0x1ffc3fe87b501e2)) (q (w 0xd7c199836d07ae 0x9bc13a82850502 0x5dc15382a504d2 0x602078c10d02fa) (w 0x18ba07ac2a506d2 0x3dc0d64bcb8ef2 0x2f1c3a5877a81ef 0x1dba5e6c62d0dce))) (q (q (w 0x2841af86b70e3e 0x1cb40f88ba1013e 0x2f4635086ea979f 0x17bc2f28779106e) (w 0x1ffc3fe8bcd0c5e 0x17bc4b24bcd87ae 0x1c0c19d82990efe 0x2f141b683710dfe)) (q (w 0xc7418c8177179a 0x2f5638e858697a7 0x2f5e31686e70f01 0x6045ecc29d06e1) (w 0x2f761438b8297b7 0x2d925efc5e70c65 0x2f8e3ab8be1867e 0x2f960c183690549))))) (q (q (q (q (w 0x2f9e1ef814d1429 0x18da5f4c33b1531 0x15725f5c6f10ef2 0x13f42838bed974a) (w 0x2fc65e586f097df 0x3d403b806f17de 0x2ac42d940f181e2 0x1f645e385490e96)) (q (w 0x2fba558c2b70ffe 0x2fce03b806f02fa 0x1ed43ba86450e0d 0xd8c08886ed174a) (w 0x9c16c8287050a 0x2fcc15382a501ea 0x18b427e85071562 0xf5c1ee82230452))) (q (q (w 0x1cb40788bf10eeb 0x1a3434786ec97e3 0x96c12c82a097eb 0x103c205855a97ef) (w 0x2fd45fb8bf117f3 0xa140888a9897e3 0xa9407a826f04ea 0x15445544bfb854e)) (q (w 0x42a554c7550c2e 0xd045fec55302de 0x2f225ffc1330366 0x1f5c41c81ab0bca) (w 0x4440378ba50f5e 0x2f0c5fd811d0242 0x2fdc1eb83df07ba 0x2fac28384fd17ea)))) (q (q (q (w 0x26c5ff88689787 0x300e08e855c9803 0x2e940578c0111ae 0x23dc44b80eb01d2) (w 0x2fd45fb83df1786 0x141c27e851109ea 0x1bc03b806917d6 0xb145db4c0597ca)) (q (w 0x26ec44b8c078806 0x2fe45e18c051242 0x30165f585110e5a 0x302647b8245112d) (w 0x2f0c47682451119 0x2fac2888c051812 0x2eca446cbf107be 0x4740c2855d00ee))) (q (q (w 0xe1c1c485b291db 0x2e943db8bfb178e 0x48408882850502 0x141c5f980f5054a) (w 0x19e25d9c62d09fa 0x1c8c4c98beb88a2 0xd7c23789cf0e32 0x9a4327827f050e)) (q (w 0x3d415382a5021a 0x2fb426e862e81eb 0x3d403b806f02fa 0x1bcc37886a10d76) (w 0x24e44e1872d1766 0x3d63c7897d13ba 0xd0416480b110ed 0x2fc64ef893b067e)))))) (q (q (q (q (q (w 0x21dc3aa80b3002d 0xd7c0f281330ede 0x28404f86b717e2 0x2ee407580e90136) (w 0x23920f2c9df0e5a 0x13f428381e511da 0x277449c86e109ea 0x1d5631c81e592fa)) (q (w 0x2fc60a6811d02fd 0x914127890511ca 0x1f44518c070eaa 0x1cb407a8be500d2) (w 0x22343c789df1276 0x1d560bb836c81eb 0x27fc37f888d8aba 0xd7a5f2c62d0efe))) (q (q (w 0x301608681771582 0x302613a86a1152d 0x1ace41b88650d65 0x1acc605c4b50ac1) (w 0x30140c081471812 0xa9413482d9050a 0x2fdc3968761054e 0x2b4e569836c9813)) (q (w 0x1b0c604817b02fa 0x2fd45f286f30de2 0x156a604cbf9178a 0x193c1428c0d974a) (w 0x303e15382a504ea 0x1dc037817d17d9 0x5443db4bed981e 0x6140c181210222)))) (q (q (q (w 0x51c088817e9823 0x1dc03787b69827 0x30466098c11182b 0x304460bcbc70c71) (w 0x2f145fa8bf91833 0x51c1b64c1b97ee 0xa043ff87b70676 0xa9413a826f050a)) (q (w 0xcf41b64c1d854e 0x3072610c147183f 0x306a60acc21182a 0x306e07a8c099812) (w 0x2ee42a48c050ab9 0x307610d84f5178e 0x1bf41da81ad0719 0x1ff43ec84930e0a))) (q (q (w 0x24369855f1022 0xa141408c050f6a 0x9a413a864f050e 0x1d841a382a7054a) (w 0x305443a8c210e5a 0xcec14087f89847 0x5ec3d7836d06e2 0x1a8c611807700de)) (q (w 0x301c60e86f30de2 0x8a4111822d1146 0x30544ef893b0e5a 0x30843c789c312fa) (w 0x2245ff8876983b 0x179c0f28905011e 0x301c4728633049e 0x2f1c4c988a311da))))) (q (q (q (q (w 0x142c28884fd0a0e 0x25f44ef893b0e5a 0x305460e86390f1e 0x306c3c7897d1386) (w 0x3d65fa8bf701ea 0x265c4ad80f11785 0x2fd407a89a51812 0x3c63c7872d17ee)) (q (w 0x158207ac5e50c65 0xa146028bef0056 0x2fcc15382a504d2 0x4440a2817e83cb) (w 0x2f0e30a8958828b 0x2f1a5f7c0f5182d 0xb8413e4c0581ea 0x306e3218b4e9813))) (q (q (w 0x30761ef85f30f01 0x2562611cc150931 0x18e2612c61d0c2e 0x309e5d788ed09fa) (w 0x2f5a078c3c701e1 0x2e2c3bd4c29979a 0xdaa615c6eb1717 0x5445cb4c2d8dfe)) (q (w 0x17bc5e98bdb0ac2 0x2f346108bc50c5e 0x2fe418e83191852 0xdbc0bd82a2972f) (w 0x2f3612d825d04b2 0x18b43bd4bd3972e 0x1a34349868f0dd6 0x20c210846e9853)))) (q (q (q (w 0x2f4e6148bd2985f 0x2f5c31683d71561 0x2f5e142836e9563 0x4440bb87050f5e) (w 0x12d42b0855b0242 0x17bc3bc88370dd6 0x1ff43fc862f0bca 0x30c66148bcd07ae)) (q (w 0x11c423c8c0101d5 0xa145f4447188a6 0x2f6c1b8836d0242 0x11c42d344799842) (w 0x1cdc238c5850b16 0x15141b58287136e 0x50c0bb855d0e0a 0x30c431785e108f2))) (q (q (w 0x235c44b88f71562 0x18ac0ba8c2917a6 0x8a418e8319062a 0x86c18f8bf90446) (w 0x5c43b4ab1979a 0x39a5e9c9df0022 0x174c05081ed0412 0x187c30e8b7b17a6)) (q (w 0x3aa5edcaa9062a 0x21dc5f4c09b011e 0x1e3c614c31516f6 0x2ffc5ed858b02e2) (w 0x30c63c7890497b7 0x2f6a619c78f139d 0x2f6e619873708a2 0x8a4619c78f11c9))))))) (q (q (q (q (q (q (w 0x1edc2d98bc6986b 0x79c14286fb034e 0x9a45d082a30ca6 0x10ac086811106be) (w 0x1c942a2855b0aba 0x1cb46188c3517b6 0x18b437484f50446 0x86c5fc8bcd17e6)) (q (w 0x2f6e3738bdd0dc2 0x2f6c61bc78f1325 0x14ac5e94bdb8a16 0x2dfa5e9cb7b0a3e) (w 0x2f4c6148b7f8112 0x1e3c5e9c31516f6 0x1b846188aa917fe 0x2240578a469853))) (q (q (w 0x30dc10d8c289873 0x30d41118bdb185e 0x30a63c789dc97b7 0x30a45ed878f1385) (w 0x1af43304ab19562 0x147c0754bdb8c86 0x30d604d808f0022 0x4ec61a85d3179d)) (q (w 0x30ee3c789a4986f 0x245c4cd8997172e 0x2ac61e380f11562 0xb21ecc3d90efd) (w 0x9d403b81210856 0x1bc0a58182805b 0x231c1278884972f 0x97c329891e987b)))) (q (q (q (w 0x15643834c3f84b2 0xa7c0c1818506ca 0x26e43be86530ca2 0x30fc60c86930d22) (w 0x3d431c86e70dd2 0x2ffc5e989928dcf 0x23b42d4878f11ca 0x142c3708c29178e)) (q (w 0x30c25e9c50709fa 0x30666088bc717be 0x30c60a6829f0305 0x1a444dc88fb0ca6) (w 0x30fc6088bd31832 0x2fe437386390dd2 0x23b411d8c3297a7 0x2f7c61e84fd0a0e))) (q (q (w 0x141c27e8bc711da 0x30c44b24c199822 0x125c34889b90c0e 0xc7c3198c19056a) (w 0x304442b84fd0632 0x1b9c31c86e9187e 0x2ac40788bd317f2 0x256c3738c3a856b)) (q (w 0x3c655880f1056a 0x60a15ac1511775 0x2f640c146e78106 0x93c11d88849563) (w 0x2f4e0a6836c9777 0x19425ecc17114a1 0x30c64bc8c198d3e 0x18ac37087710f4d))))) (q (q (q (q (w 0x104461889629867 0x1d9c4ec4c318816 0xec261dc68d0d26 0x31063d98c3d9016) (w 0x1ffc5e34c43870a 0x1d9431c8747070a 0x1a7c5d14c458eda 0x2e3c12788e2988f)) (q (w 0x247c62389349893 0x1d944ec4c4b84b2 0x313e3468693189b 0x26c070820703cd) (w 0x5c4438808f0276 0x14ac5f44c5197fe 0x2dc0db88710022 0x314410b8213015e))) (q (q (w 0x240c30f83ed17fe 0x2eac5c788e313d6 0x86c18a86e113b6 0x1572629c2230452) (w 0x1bfc37e836f02ee 0x311c34f82990eca 0x48408887ae98ab 0xdbc2ae87f9050a)) (q (w 0x315e37f86fd0e92 0x315c3b483811881 0x131c1754c5988f2 0x4ec0f8827b05d7) (w 0x21a460082c90022 0x2dc05a81b7036a 0x248410b8213015e 0x316262dcbff1376)))) (q (q (q (w 0xfb462d89b90286 0x23dc4e188d70c3e 0x88c6298c55112e 0x30c41a3821b0452) (w 0xc7418c831f062a 0x2bc4384c539896 0x2fa41f68bff042e 0x3124471890318a2)) (q (w 0x141c5e388ed17be 0x18e42f084f509fa 0x2e3c4ec83150c66 0x30c45d589eb0dc2) (w 0x1d1c5e34bab9896 0x18e437487650d26 0x30c46298c111756 0x315446b4bab9896))) (q (q (w 0x2f1a624c22911c6 0x76431986390b5e 0x29f446b41d9823a 0x312460881d911c6) (w 0x2eac1d083c51876 0x3c46198c311896 0x1de42f28c2283b3 0x2fdc378862f0d86)) (q (w 0x2ecc5f24bab97ea 0x1a845d54c2397ee 0x2eae5fa8c230de6 0x1bc431784dd17d9) (w 0x2fb63508bf517ee 0x2fdc27e8bf3181d 0x2fb65fa8bed0d42 0x2ecc35d872703c9)))))) (q (q (q (q (q (w 0x2fd45fb86f30dda 0x1cd430f83ed17da 0x240c1e28bab13d6 0x8a461889c111c6) (w 0x1fdc61e47278446 0x13f42838747070a 0x9bc379876d0eca 0x2eae5fa8c470d3e)) (q (w 0xdb42a2814308e1 0xdfc19d8bb70e0e 0x20dc39b87fd0c8a 0x17842f28779136e) (w 0x18bc35e86c50d86 0x24845fa862b0de2 0x1dd45f2437f9376 0x1d9435286a706fe))) (q (q (w 0x2fd45fb81750e8a 0x235c11688970436 0x8a45d5822311ee 0xcc070437f868e) (w 0x4ec0f3835f040e 0x316c0b888691802 0x1e2c5db870b0e3e 0x2ffc4dd89210c52)) (q (w 0xfb430f8735078a 0xf8c15b881888e3 0x43402047758702 0x12040c088691802) (w 0x16040a1817108fa 0x1c3438786750b16 0x1da2020c45117fe 0x7941b4877518ae)))) (q (q (q (w 0x1b843538ad90082 0x8a446b822d112e 0x142c4e1861f0e6a 0xa0413f82a704d2) (w 0x2fcc1528287136e 0x1bb411188f717ee 0x270c23886bb0de2 0x23dc46b83c506fe)) (q (w 0x8b43938bab112e 0xd1c10d82290446 0x1ff2020cbf51862 0xa8438382810676) (w 0x156c3da864f0c92 0x15242d6807700de 0x18e427e8bc7181e 0x1a8c5d78bf70c66))) (q (q (w 0x1bc426e863683cb 0xdfe5fa8bc70932 0x1c2c38f8bb906bd 0x1aec314878b176e) (w 0x43411d83ed1142 0x178427a85110dda 0x18e40f2855d1206 0xdfc2a48bdf0c66)) (q (w 0x30445f789eb0e6a 0x309c47183c51826 0x24dc4e089db175e 0x7965fa8bf71862) (w 0x15742ad81210859 0x3044413837f0a92 0x13f428388ed1756 0x1040f286390a16))))) (q (q (q (q (w 0x2fdc0788c31068e 0x310a020c1d917ea 0x7663b687650d26 0x31140f2c6930ec9) (w 0x1da43a3839486ff 0x1ba431c44719446 0x5c4533437f86fe 0x120630e858288fb)) (q (w 0xe9c314c7490ed1 0x9e43da87f08e4f 0x2b6639a878a94cf 0xc741bf822903b1) (w 0x1a7c48b83470632 0x4745d5437f932e 0xdfc3b286fd0aba 0x1044cb89a30d3e))) (q (q (w 0x10607883471862 0x1fd2078c3e717c1 0xc8423c880307ae 0x1df21bfc2d30d1a) (w 0xdfa23cc2f105e6 0x1fec213856102ee 0x1a3423c83211006 0x22321bfc22d05a6)) (q (w 0x18bc37f86fd0eee 0x17bc2f2837e9757 0x2f345fc862f1756 0xbc4179878086ff) (w 0x219c40483211757 0xdfc259862d0d62 0x27921bfc22d05a6 0xdfc5d9c78f0f3a)))) (q (q (q (w 0x2ee63ce88de86ff 0xa8c12d804b0f51 0x484088864f0306 0x145c2ae855b00fa) (w 0x21943fb88490a92 0x12cc26986b110c2 0x1a345fc86390c66 0x2fa45bf887097c3)) (q (w 0x278c5f2cbff0a6a 0xdfc47189031142 0x86c1148223045a 0x118418a82d317c2) (w 0x85c04f8a3486ff 0x2bc0b88a471726 0x227461b88790112 0x2ffc1e789d31262))) (q (q (w 0x1bf44464bed9552 0x1e745f6488d8dfe 0x1e7447f4bed8436 0x30dc5bf887897df) (w 0x13d43ce89d3113a 0x2aa45f685e10c5e 0x88c10d8bef17fe 0x8a45dc83cf045a)) (q (w 0x2fce608884a97db 0x304424c4c018a2e 0x3d43ce89d1181f 0xda432682a29847) (w 0xed419d838d0e0e 0x16bc2d6880f0ffa 0x5441ca80090f6a 0x72c1a381f31852))))))))) (q (q (q (q (q (q (q (q (w 0x52e0a58a968b5f 0x308c2d7814d17dd 0x6140c181110ab2 0x300403e831b062e) (w 0x16be269842b084e 0x1bc0c1804b0545 0x11845fc85ae97df 0x18cc1bf8aaf187e)) (q (w 0x10418a8bed0c72 0x309e07a8c0e9847 0x1f40c2811d1771 0x2fce2698bf30a2e) (w 0x2fb431c86331846 0x30fc2308bf9062a 0x1041bf8aaf084e 0x240c5f288a09847))) (q (q (w 0x8a4111822d11c6 0x27646134be58436 0x30c63ca89ea984f 0x18cc26989e3184e) (w 0x308c4f18be50c72 0xdfc61f8aaf084e 0xdfe5fc83150082 0x30bc611c79d1319)) (q (w 0x1ac442e8802984f 0x217616984b30642 0x217455784211845 0x30ce316822d1756) (w 0x1ec41b881770ac1 0x21743c782f105de 0x2abc3c787b090bb 0x8b46138c3310ba)))) (q (q (q (w 0x1c145eb8ba490bb 0x15842ad812102ee 0x2e7c617850309ee 0x21744ec89351322) (w 0x2184358485d97f2 0xb4c2598c278fee 0x10842d74c338d1a 0x18e45fc8c3f155e)) (q (w 0x3d43d545af8c66 0x2fe4619878f0a92 0x30de31c863309a6 0x16bc210842717e5) (w 0x2fe461b8c3f155e 0x2b2a2d7c6330c72 0x30cc5f08bf38a92 0x18cc2698bf905a6))) (q (q (w 0x16bc5cf4be18c72 0xdfc42e8be1155e 0x1a34613437f8082 0xbbc61684788b5f) (w 0x1ecc400485d85e2 0x1fdc4204be18642 0x27444b88517184f 0x30ce1eb836a985b)) (q (w 0x30de39b84510b01 0x30ca621c2d30d61 0xa741b74c338676 0x31263488652988b) (w 0x12620a5c14b0729 0x1a3435583211012 0x17bc3b28479059e 0x31463a28a230bca))))) (q (q (q (q (w 0x314e17882ef06e1 0xbbc1904c5598b2 0x193c3d682a31006 0x51c0a885610856) (w 0xb4c62a817b02ee 0xbc40ec4c5797f2 0x1db43b282cf111a 0x22343468c56911b)) (q (w 0x8b41148347179a 0x2f841c1870698af 0x103c48589690822 0x288c6288479059e) (w 0xbc41b549698e8a 0x79634681e498b3 0x964151807d12d1 0x2fe424c8c1104b6))) (q (q (w 0x179431c84d303ca 0x25a63a287650d56 0x316e12d82590545 0x145a4b4c04112d1) (w 0x181c35585491596 0x1d2442688490eca 0xc845f08801100e 0x1db2303c4d303ca)) (q (w 0x3176356884d859e 0x203c21088470a2d 0x23b42a483b10ab6 0x134c0f2839508e2) (w 0x2aba238cbf90c72 0x11c2423c6ab084e 0x18e462e86070562 0xec45794471908e)))) (q (q (q (w 0xc8428b82b10842 0x1fdc400880b1082 0x794476847117be 0x2fe431c84d318ba) (w 0x212428b4471908e 0x316c1908083100e 0x134c62e8471055e 0x1c1a238c8470c72)) (q (w 0x193c32482a306ce 0x7643a385490ab6 0xb408e81110296 0xc5c0c2818318b6) (w 0x211c238807d018a 0x134c62e81e517f2 0x2c0c3b2402d8c72 0xb2062c6ab0962))) (q (q (w 0x1041a38c5712d2 0x2f345f0402d86fe 0x288c4f88bab0702 0xb462b86328297) (w 0x1992016c04106fe 0xbbc5c1437f809a 0xf1c1af447185e6 0x1dc09081848c0f)) (q (w 0x21063218652900f 0x15742b084271749 0x44454b484997f2 0x135c26e866091db) (w 0x2c861e38b2092d3 0x240a1bfc04b06fd 0x12cc6214c578c3e 0x315e62b89ea9887)))))) (q (q (q (q (q (w 0x2dda62fc3d306d5 0x273c5bbc67d08a2 0xf8a630c9e51326 0x190c3284c638712) (w 0x319e04182a298cb 0x31a64bc879d12e1 0x31ae349868f0ef5 0x2ece5d98c3113c5)) (q (w 0x19f4618c4510cdd 0x13543bd4c6d8daa 0x3122637c5ef0c6e 0x2c0c3b34c498d1a) (w 0x31c601f84129607 0x29e2639c50d08dd 0x9c1514c7580de 0x44407d855c98ef))) (q (q (w 0x1fb413c8bee81f7 0x2fbe3fe87f90f6a 0x4400d801710d1 0x1d24357876498f3) (w 0x2fbe1908bef0a12 0x270a426c2d31099 0x2fba63dc85d0f2a 0x1e744e04bef909a)) (q (w 0xd1c63d8bef18fb 0x304443386391372 0x258c60987ad1006 0x201c4de8c75123e) (w 0x5dc605849897df 0x31542f785e51012 0x2134446814b0642 0x31f41168229068e)))) (q (q (q (w 0x2fbc3ca89c318f6 0x26e448f8963137a 0xa9a016c041005a 0x2a220a5c27500ee) (w 0x10c2446c3c7126e 0x93c5e74a89898a 0x26425e7c79d113a 0xcbc5f24bef9846)) (q (w 0x2f9611689e31142 0xcec19e83dd1531 0xa841b7837104de 0x5c40578a4704fe) (w 0x22744f2887911fe 0x1bc0bd879d13a2 0x2fbc0a58bf700d2 0x2c845e781330276))) (q (q (w 0x21e461c88fe9823 0x9fc0a1879d113a 0x4cc60882a50302 0x31a45e7810d0276) (w 0x1e3c5dc8b2117de 0x8b41148bef17ca 0x9846384bb98446 0x2fbe2f08582979f)) (q (w 0x12cc5574c118286 0x10cc5f74c138962 0x1f46004c238286 0x18cc60984d317f2) (w 0x2b40654c018c72 0x53414080990a2e 0x1ebc3e187c7108a 0x3ec137804b023a))))) (q (q (q (q (w 0x60c15382a5030a 0x134c6008bf9100e 0x2fdc31c86331826 0x2e92065c02d0082) (w 0x2fe42ad868d0096 0x13dc5578183054a 0x614090846f1826 0x20c21082a704b2)) (q (w 0x2b8a065c02d0196 0x2a5a07dc6cf0702 0x152c60984f7009e 0x156c617846b0a92) (w 0x2a5e2108083054a 0xdb2571c5ef0efd 0x20341d88c018702 0x1d943b487af05ba))) (q (q (w 0x157438286fd0a96 0xd1c037817d02f6 0x30e65fc814b0452 0x5dc1b6838117f5) (w 0x156c2b08af30e0a 0x2fe414081d90c9e 0xa9c13782a503ca 0x2fee11483471872)) (q (w 0x2a5a5dccbf71772 0x10845578bf90d1a 0xa9c12c8275152f 0x1040658bb90106) (w 0x1a443284bb9805a 0x1d343be4c398d1a 0x31a60a6836e98ab 0x32a638c6410ca9)))) (q (q (q (w 0x2ecc0168bf717f6 0x7840734c7b8082 0x5c30e85250422 0x39a63fc171015e) (w 0x26c00880b70a4a 0x31fe4c58c7f10de 0x32061d08a231641 0x2fb25fdcbcd17f5)) (q (w 0x23fc4788885065e 0x320e11682231206 0x174c2e58bff18fd 0x23444488991065e) (w 0x28d45f14c7f931a 0x220c44d88890592 0x2226195832f064a 0x274c4988c071139))) (q (q (w 0x2f943968bed1112 0x86c5fd8c8318fe 0x2a5c1148c81045a 0x32c63d8bcd0296) (w 0x32e01680411772 0x27e2444c01b0829 0x1aba54bc4b10966 0xb745dcc83710ca)) (q (w 0x288c3b28a97179b 0x31bc3a280f50c72 0x270c4b189b90e8a 0x1b3a5f1c9bd0f2a) (w 0x2f8c63e4be590ea 0x20b441c4be3937a 0x10745fdc44b17db 0x17bc2f2846f08da))))))) (q (q (q (q (q (q (w 0x135407d4c7b8c5a 0x31ec3bd877f0c5e 0xa941438281050a 0x2dfc43440fb8106) (w 0x3ea63dc53517d2 0xa9c3a28a2305aa 0x31ec4c28c7d0106 0x2ffc19787951386)) (q (w 0x8b446b88f7112e 0x2f8c10d82290446 0x26e448f8963137a 0xb6020802d0196) (w 0x6c008801710f5 0x1e544cf40cb933a 0x245c6098c0e81f7 0x18e4269899b12b6))) (q (q (w 0x26944cb86330bca 0x258e016804101f6 0x204460a83d70761 0x179462888370932) (w 0x1ab43558a230bde 0x31025f1c7450eca 0x2f8c4f883d707ba 0x1d1451187650d5a)) (q (w 0x266c4ad8917068e 0x8b41148795134a 0x268a5f1c997133e 0x267c4b18be30f3a) (w 0x1e2a016c041005a 0x7442d940418e36 0x258e2a4855a83a3 0x2f8e2e985cb12b1)))) (q (q (q (w 0x27a2607c42108d5 0x190c32a4c138f2a 0x310643986ce982b 0x1d92628c79d13cd) (w 0x1aac3b24c7b8966 0x544223866498fb 0x20b40c182870c86 0x13643324c7f9072)) (q (w 0x3206143864317ba 0x18c2641c4330b05 0x11442454c8589ea 0x14a44ac4c878cfa) (w 0xe4c1624c898a3a 0x322e26986328727 0x323648185f313d5 0x2e5c0a288070f5d))) (q (q (w 0x17bc2f28836972f 0x17bc2f28838991f 0x264c30f88f09923 0x81e10380e29927) (w 0x1bca64ac6d30dd9 0x142431c4c978d3e 0xcac19282c89933 0xcae2868636864b)) (q (w 0x326e132826106b1 0xb264ec71f06b9 0x1ec42374c9f8f42 0x27944c9850b0106) (w 0x20ac2254ca18f26 0x50c219858a9947 0x329e2108bb0994b 0x328664f8ca10059))))) (q (q (q (q (w 0x2c264c887451611 0x2c246538ac51379 0x2eb456288de9953 0x2c2465483c50106) (w 0x327c01683770f32 0x142c3184bad9942 0x2ec41d08af29943 0x32ae34f8aae9953)) (q (w 0x270c1e287b11761 0x32b63c9837711ca 0x1514657cb6b06b5 0x38402c858b0e4a) (w 0x27c4348171015e 0x301c2038a3513de 0x26ec47b889717fe 0x1cc41e28c9b194e))) (q (q (w 0x88c1168cad1612 0xddc3cc821b0452 0xb45d687a10e56 0x237c57388d69963) (w 0x329c55b89bc95cf 0x2b9c1e28cb10bc2 0x1e843cc8cad1612 0x2eb4114802d06ee)) (q (w 0x2c26197889a95cf 0x2eb646583c51935 0x222622684531111 0x274c00d801710f1) (w 0x32c61378c46995b 0x79a659c7470ec9 0x11442c14cb5836e 0x12e42188488996f)))) (q (q (q (w 0x19bc1868abe9973 0x1a643234cbb8cea 0x122c01a84828c8f 0x32fe2188482997b) (w 0xd6a660c3a10ed9 0x14ac242403b8076 0x105a661c08f085e 0x17cc3194cc58aa6)) (q (w 0x33262188484998f 0x12641ea83db0ffd 0x5346588bdf06e2 0x18e428384fd050e) (w 0x32c465983949963 0x1a7c31c84fd0a0e 0x270c4e789eb0c66 0x27944be89dd1272))) (q (q (w 0x31fc03e8c2c92fb 0x18e407a85ef18fa 0x27244f187450c66 0x30b64de897113a2) (w 0x273463ec74515e9 0x2d7c2c14c7f9782 0x1c0c21986330bc2 0x1af414386630cce)) (q (w 0x25f46168c7f136e 0x1e843cc87930cfe 0x1cc439583770e82 0xb4573859308c2) (w 0x101c1e9877c92fb 0xf1435e8745180e 0x23fc47c8903110a 0x2eb448288c711fa)))))) (q (q (q (q (q (w 0x2edc106840696bf 0x105440e85810b0e 0x14ac5db8be8841b 0x79c0db85d50942) (w 0xf1409d809b03e2 0x83623e820c980f 0x2e8413e82e101c1 0x105c1ac80af0112)) (q (w 0x2ffc603820d0e4a 0x2262106c3c5058a 0x11f644e88a31782 0x237c4728bc111b1) (w 0x86c315847d041a 0x11f61148bad045a 0x11f446b820d112d 0x1e643c9867f16be))) (q (q (w 0xddc3a08bad0f42 0x86c1148223045a 0x1cc4573859312fa 0x836016872b0c56) (w 0x39a23ec0a103e1 0x267a4bec327016a 0x8344cb8c9f18fa 0x2d7e27286de95cf)) (q (w 0xb43c98ae71349 0xb41068a7f041a 0x1fe03f8c72841b 0x29fe20f86ab0ca1) (w 0x111a4b4c9690c6d 0x20944324ae7809e 0x105a5d6c6af085a 0x322c31c4c0788a6)))) (q (q (q (w 0x31ce147836e985b 0x1ff43fc87b5056a 0x1354268866098ff 0xbc073496992d2) (w 0x18542c04c8b81d2 0x1b5433e866e993f 0x31b639a8c6c9963 0x332e21581210ac1)) (q (w 0x1bec3c586bb0cc5 0x722666c7690e86 0x127c2ec4ccf820a 0x8a431945d98bbe) (w 0x3346116832a8bbf 0x39c074802f0155 0x335635e86ea99a7 0x84c108830f0179))) (q (q (w 0x336634f86ec99af 0x336e04881390349 0x293266ec05908bd 0x19e2526c59102d6) (w 0x2e643c04cdf80ae 0x338604681a49733 0x14443794ce3826a 0x339e045841699cb)) (q (w 0x161c2c284e908bd 0x68a674c7310aa6 0x21c11f8ceb82d2 0x1afc21b866099db) (w 0x33c635e878099df 0x33ce043816d0345 0x69267ac15f13e9 0xd5a67bc19f00aa))))) (q (q (q (q (w 0xd401f81a50802 0xfe27a8486806b 0x33e63d4881f0859 0x1364362874d14bd) (w 0x33ee2b387810efe 0x18ba67ec74d0efd 0x2ba44f64cff8bda 0x340627a80e895d3)) (q (w 0x19c2681c5451769 0x27b2083c66f020e 0x10845d34d058a8e 0x3426091855c9a0f) (w 0x2bea685c6c30ef5 0x2edc2034afb8b26 0x9a45d14d0d848a 0x34462d5855c9a1f))) (q (q (w 0x344e12d825d06d5 0x8a468ac11b02fd 0x34661128ac89a2f 0x17b468dc21f0c65) (w 0x347e227866e9a3b 0x18fa690c0a703bd 0x30c2691c60d0a36 0xf140e34c318e6e)) (q (w 0x1cdc2c343918722 0x349e120819e9a4b 0x32fa2d8c7370b61 0xbc0ce4cbf997a) (w 0xea017c13503e2 0x13a42c34d2986ee 0x9540cf4d2b8b0a 0x34be11f8a809a5b)))) (q (q (q (w 0xd6a698c37906b5 0xcd45e94d3386ee 0x34a63958d289a6b 0x34de1bd824b033d) (w 0x12e269cc2230c65 0x34c269dc4510cfe 0xcd43834d318e56 0x34fe1ef8d349a7b)) (q (w 0x35062c080630b09 0x5a6a1c2bb04f9 0x161c2c184e30aa2 0x1cc42c9848b0972) (w 0x162a6a2c05700c2 0x1842c34d4782e2 0x34ce3958d329a93 0x6826a5c22d1591))) (q (q (w 0x101a6a6c19d080a 0x94c0744d4f946a 0x354e3088bd89aa3 0x68c0ce83750281) (w 0x3556293863e8283 0x4c41a085530215 0x4340ce4d5782ce 0x356e04884849ab3)) (q (w 0x8f62e7823d0c7d 0x19d26aec5530b61 0x11443988cbb1a8a 0xddc3a04d458cfe) (w 0x14bc05080ea9abf 0x22c27184849ac3 0x19c26b1c16d0b06 0x15442c24d65957e)))))))) (q (q (q (q (q (q (q (w 0x35a604581a29acf 0x35ae207840d0ad5 0x13aa6b6c2f90da1 0x127c3134d6f8f26) (w 0xb8e17181a09ae3 0xd7a6b9c1bd073d 0x285c1b74d75879e 0x161422d8cc49aef)) (q (w 0x1b7a662c7370b06 0x151c2b54d79860e 0x19cc39b845c9af7 0x1ccc33b4d7d8ce2) (w 0xf7452f4d7f8daa 0x147c2794d8187ae 0x45c09587b689e7 0x5c00d887e9b07))) (q (q (w 0x71a6c2c8bd0022 0x149c00b4d87872e 0xe3c1644d898a36 0x274c0088cac871f) (w 0x40c1aa8344995b 0x1cd42a88c9e8207 0xd566c38210868b 0x2f9264fc74514f5)) (q (w 0xf741eb84d50ffe 0x18da6c3c77f0ef6 0x24c2d04d8b844a 0x2f5a6c6c19b033e) (w 0x2f5e3fe87b502c2 0x1b726c7c2d90ed9 0xd3236ec31309e2 0x15aa6c7c3ab1b1e)))) (q (q (q (w 0x36460b0836f009e 0xc226c9c4d10891 0x10cc2b64d958a8e 0x3a40f180e49b2f) (w 0x78e210865481cb 0x319e12c825b18cd 0x366612f825903c5 0x42a6cdc31f17ed)) (q (w 0x4e442a4d9d8e1e 0x1e5c48d4d9f8262 0x293e52785689b43 0xd726d1c07d0309) (w 0x96c1b74da58e4a 0x83448d4da784ba 0x5546d34da98f3e 0x36a41ba88a91b57))) (q (q (w 0x11a26d4c3751152 0x8ac5644dad896a 0x221c18a8b2c9b5f 0xf7c4738d9b17ee) (w 0x24bc1e38d1307a6 0x1e3c49c8da90f3a 0x1e2c38e858a965b 0x36a638e858497ef)) (q (w 0x312e4978b2d1895 0x151c3834db18f42 0x36d612f825d1b67 0x36de3a285eb0ef5) (w 0x221a6dcc4211951 0x1a4040819b04a6 0x96c1b78c5b0286 0x367c443c37504ba))))) (q (q (q (q (w 0x36ee228845b1226 0x119c6dec62f1235 0x161c2b085e10b22 0x316c08681430b16) (w 0x97412d888706de 0x246a443cdbb0e6e 0x336c10d82550c66 0x5b40b385e110aa)) (q (w 0x244c2ca85b10b02 0xdd439b8dbb110e 0x12e4277801690ab 0x367c0b6808b0b06) (w 0x19d41868a7706b6 0x1cdc49482570cde 0x1c84392870f06ea 0x11442ca88550aa2))) (q (q (w 0x24bc623891e84af 0x24d412c82570cfa 0x36e448f4257965a 0x24d41ba82571226) (w 0x319c4544257965a 0x1a462d44b984ae 0x246c2c68b9110ab 0x244c2288c4b005a)) (q (w 0x158c12b88a90972 0x43450e402d9b62 0x904034819b04af 0x50c0af88e718b6) (w 0x36ac45483751b4e 0xb601684b9922e 0x18ba443c2411a9d 0x152438348e788c6)))) (q (q (q (w 0x111c41587fb0e8e 0x1c12e85630842 0x30fc35589271216 0x2cb449a82590caa) (w 0x97c332866309b2 0x96c0168923123e 0x8b431940078972 0x1e5c2b28dbc805b)) (q (w 0x96c37586d30cca 0x12e649c82af04be 0x2a5c25c8795125d 0x208442f842d091a) (w 0x156c32988171032 0x1d143b1893907c6 0xc12e8db5069a 0xacc157825f04b2))) (q (q (w 0x11842a38007120e 0x96c1b7815f1a26 0x17a46d0400384ba 0x107441a84350ace) (w 0x24e41f1855b1032 0x244c6da87450e8e 0x344c1b7815f0006 0xacc157825d04b6)) (q (w 0xe2a389271216 0x12e60038b31120d 0x1ada3b1c12914b9 0x20660f884cb05d2) (w 0x2086001879f1269 0x18da42fc315080d 0x24bc5e38d9b045e 0xf8c2f5874b0f3a)))))) (q (q (q (q (q (w 0x204440988150fca 0xdbc0af83b31016 0xabc155825b1a26 0x24d4493890b0566) (w 0xd3412f87070006 0x241c48d8ab904b2 0x12e44108547000e 0x21540ce400384ba)) (q (w 0x96c0a18da684b7 0x43409488c90496 0x241c12c825d06a2 0x59c6ae4007800e) (w 0x96e03482a284b3 0x16544898d99123d 0xe0018917000e 0xe00184b91151))) (q (q (w 0x1912003c5950b61 0x104441d425d8822 0xaae208883c84bf 0x310a157c411107d) (w 0x16346a942b38dd2 0x9662ca82588823 0x41a25cc59b1221 0x1cbc57d41078e5e)) (q (w 0x20562c98d3a8c8b 0x33a2410c58d1a45 0x1a34359483b8026 0xd601e80348d67) (w 0x15062a1849b0a81 0x150e33987150ced 0x297201ac3750069 0x1cc606467384e6)))) (q (q (q (w 0x11a4235850309ee 0xf4233bc0030256 0xeac5f043d18c86 0x2a6241ec003074a) (w 0xbc41c080ef06fe 0xdbc1508351069a 0xc14383351556 0xa84167834c907f)) (q (w 0x20fe1438335107e 0xcd441f802106a1 0xa1c151885597f2 0x1a3c454c2730c86) (w 0x1a3c42a48c997ba 0x190c14382a317ba 0x1edc155870690ab 0x10f421d815906ca))) (q (q (w 0x2fe42b3856913e2 0x151c21084230006 0xd42483c5470ab6 0x151c565427784ee) (w 0xa2403782a29217 0x244e0018cf89223 0xdaa48bc28706dd 0x198a48dc3810706)) (q (w 0x247e17982f115fa 0x31e2491cbdd1351 0x1c042ae49279376 0x5b40b388769253) (w 0x16142748a68925f 0x213c30244e98b0e 0x1a8432849358ff6 0x162a49cc701083e))))) (q (q (q (q (w 0x71a534c7350aa2 0x86610b8219046e 0x156a54cc6bd0dd9 0xcf41b74afb9226) (w 0x2b942ad4afd82b2 0x2cc617c86d2965b 0xc3d487c90259 0x2b0c269846c8f93)) (q (w 0xb3413c4b91886a 0x48c0888a66981b 0xa8c0c082cd0242 0x299e0018083054a) (w 0x67a61fc13919c1 0x35da621c1670262 0x143431c4c4b82aa 0x17cc2f689a498b7))) (q (q (w 0x23cc2f5890498cf 0x1b6c2a14c6798ce 0x338636d878a98f3 0x231a54fca9f16a1) (w 0x220a674c8850456 0x33a6674821f044a 0x1ca267cc5c30ad1 0x1ca639986790d2e)) (q (w 0x14444c58bb71121 0x14344c64d138a16 0x6c4474d238a22 0x34ee44d80170022) (w 0x5540ac81610f91 0x15842118ba49a9f 0x354e00186a50aba 0x1bc26aec5d10edd)))) (q (q (q (w 0x342a6ccc2ef05f2 0x48c1b04d0b8dfa 0x367e1398c469b37 0x1bac37882d30d65) (w 0xc3c173838e9b43 0x84c52d81e903d6 0xdac0258162871f 0x1642c14da786da)) (q (w 0x5bc6624dab80aa 0x36c600c800d0c22 0x194c25a86a314bd 0x29026dac0030caa) (w 0x3322520c73708a2 0x15a2664c00b0112 0x1df26ddc14f0bee 0x20cc2244dbd9426))) (q (q (w 0x12409087b71b7f 0xc0a2818302fe 0x484214855e9b83 0x112441587fb0f5a) (w 0x7f41b88c21009e 0x27d42fb8b291b82 0x53e001814f0a8e 0xc2fa85fb14bd)) (q (w 0x280619b8a009b83 0xa0a54ec0031539 0xc4b242838006 0x1ea600187a892cb) (w 0x1eb2004c0030011 0xc5d247ad8006 0x1ede00187b6974b 0x1ed23d7c0030f5d))))))) (q (q (q (q (q (q (w 0xc3fe47b58006 0x1ffe00187fe8ffb 0x1eca3fcc0030ff1 0xc3fa47b38006) (w 0xade00182b68feb 0x762424c0031091 0xc52f41d98006 0x2f860018be094bf)) (q (w 0x23b25cbc003172d 0xc3ba48ed8006 0xad600182b48eeb 0x33ea63fc00318fd) (w 0xc6c34cfb8006 0x36060018d809b0f 0x2f5a6c1c0031b05 0x4d44bb40038006))) (q (q (w 0x1ed43fe4bd7825e 0x264428688a09b87 0x371e6c184989b8b 0x1bc23ddc7a90f75) (w 0x5c4574dc98a16 0x372e4d6801b0022 0x36126e6c7b70931 0x198a6e7c5d30b96)) (q (w 0xa1c6e8c36f0e06 0xa2c1ee8aaa9ba7 0x7bc10281f09bab 0x816139835083df) (w 0x2345db809d01c1 0x37661ba8cda9baf 0x1b0c3bd84d30dd5 0xa3436586669bb7)))) (q (q (q (w 0x20e46c1825f087a 0x159a146ca5f0932 0xaaa6eec5fb086a 0x377e21d843d1b06) (w 0x1f22540c5951501 0x178c41c4de181de 0xbcc3674de38bd2 0x379e0948b489bcb)) (q (w 0x4546f4c41d1b99 0x151c50e855b024e 0x372a6f5c43d086a 0x10844dd4ded841a) (w 0x37c655f86789bdf 0x37ce44d832f13a5 0xa846fac2731375 0x29726fcc27f1bef))) (q (q (w 0x50c14d819b021a 0x1a419a836d1556 0x37f613982a69bf7 0x1a5c33880650cdd) (w 0x20b42244dff8d32 0x22c51b4e019072 0x381612b83569c07 0x66c0d285771be1)) (q (w 0x1a6416186970272 0x1c6401d45778062 0x36e44dd4df18e12 0x1d142f589069c0f) (w 0x382e14382a49c13 0x692706c273124d 0x2aaa707c1a301fe 0x1c3c2c54e11850e))))) (q (q (q (q (w 0x2c661438b189c27 0x2a72508c7451421 0x38563be89f10bf2 0x60270bc2210305) (w 0x5b440e4e198246 0x145270dce0f0346 0x1a9c52f4e1d984e 0xdd412b835c9c3f)) (q (w 0xa841348273129a 0xa1c6254e21862a 0x9cc702894c9c47 0x1a7c420826907fe) (w 0x274c4dd878f13b6 0x122a702c4030f2a 0x22f403484330b2a 0xa1c10682a50cca))) (q (q (w 0x344c4a68e050196 0x2104379827309ea 0x1a0c32182c7125a 0x1e3c4ed869f0cb2) (w 0x1e5c6e5879513a6 0x1e4c25584a1094e 0xdc2702c3151376 0x389e1438e2587be)) (q (w 0x38a60a1816b11fa 0x23f2715c0691c15 0x68c51b821b198e 0x277c71483151c56) (w 0x2045844e299c0a 0x262c5e08e0b13a6 0x26ec18a8e290b2a 0x20fa584ce0513be)))) (q (q (q (w 0x8344a682730296 0x1a2c18a8b091b0a 0x12ac065864312d6 0x20fe4dd84a1094e) (w 0x1a0c245843317b5 0x262c197853313a6 0x1a403e80831136 0x38144ef89bb0cb2)) (q (w 0x1ce4041898b0b1a 0x4e4339894c9613 0x9540d28e1b021a 0x1a458488bd0b22) (w 0x20fc4d68e0b1376 0x129c25580cb062a 0x2c24705483f8942 0x10cc01f4b09862a))) (q (q (w 0x1a0c35e8bdb0de2 0x226c4c5832f13a6 0xa9c034807d0106 0x253413983d10836) (w 0xc545848dcb041a 0x32c70289df0cb2 0x1ce425084a70956 0xa1c553403f9376)) (q (w 0x22f41ba894d1613 0x26ec18a883f007e 0x1e8458789d2807f 0x38144ef89bb050e) (w 0x36ca01fc03f13ae 0x1ebc3fc874d0676 0x2e0c33286cb088a 0xa8413a826f15fa)))))) (q (q (q (q (q (w 0x190c4b5868b050e 0x38144ef89bb062a 0x1e3c4ed403f807e 0x372c68986f2907f) (w 0x1e644ed869f0f46 0x274c163892d062a 0x128425589270cf6 0x275e01f89c7094e)) (q (w 0x275c3388dff1579 0x271c39786990d2e 0x1e8c4d649d7807e 0x1a5c4eb867f020e) (w 0x275e01f89c70d32 0x1cdc4ce85eb1895 0x1a5c2a1866f04fe 0x5542b64abd8d32))) (q (q (w 0x312e03e82a4961f 0x36fa6d9c20d1299 0x14346f94e058f6e 0x262c163892d1a26) (w 0x37ce0aa89f49a27 0x1e7c6e58a1d0419 0x38a625584a70942 0x276c715c69f15fd)) (q (w 0x128425589271c52 0xd5c0868e2d894e 0x249c1348273129a 0x38be25384a10956) (w 0x11442ac8b291339 0x37c433c8bb10866 0x38b4086835704fa 0xa8413f8aef129a)))) (q (q (q (w 0x1a5c18a89271c5e 0x274c20183ff0d32 0x12ac6c2803f138e 0x1bdc15e84a1094e) (w 0x37c64eb86f70d12 0x1c241ac8e0d1299 0x9fc1348671141e 0xc5404182a5054e)) (q (w 0x100c1ff86990d2e 0x128425384ab1b0a 0x38366f8803f138e 0x30c44ce8b2b0a85) (w 0x1a646f88e0d1316 0x361401f89c70d2e 0x2cae25084a70956 0xa846c2c2731299))) (q (q (w 0xc54493827d06b2 0x128425384ab057a 0x1c2413f840307fe 0xb0c55f800b0e32) (w 0x37fc55f4e0d9656 0xb0c5958e0d1bff 0x2cae01f89c71be2 0x276a6f8c5470ab5)) (q (w 0x2046fe4e0d98fa 0x128433e898b124e 0xa9a716c4ab094e 0xc540408e2f9bea) (w 0x129c255832f1a76 0x17ac2b64e318942 0x1e946fd8dcb06d2 0x12ac25384a10806))))) (q (q (w 0x262c618899d1656 0x271c34b86991c62 0x249c7108433007e 0x277c51588fd0482) (w 0x283c2a187090e66 0x262c618899d0ce2 0x1a645958e2f1c62 0x1a5c25084a70956)) (w 0x37e418a803f138e 0xc31862a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2150150839503328792265445863473156),(3,8523364151435908554902),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(22,53332622385169),(23,544758906216522944908151144581),(24,846777897163235461),(26,972885833555320965),(29,9002857885867424759941),(31,15772033127),(32,9408947493957323702462),(63,436889300592959505),(98,68726255394893),(101,981902380337037398),(114,62870636581021727692275848),(120,77078245219249011094184093),(122,69825498669088),(123,10404368998033204142103),(125,140202094755926),(128,837758051981418645),(129,102266997989525),(131,9187550532977523703905),(160,534838459760142148136948793476),(162,17594266624019),(165,55528558632965),(167,262474119146985580505814261785),(199,12950091770787864870978),(232,36875705896004697385574421),(236,4612172435777533607964),(239,544759509646406076895413289100),(241,55531914469412),(242,1024107),(247,67405731857672160349945996),(258,55528894382100),(259,515031419242265535929763594376),(262,99512312578073),(268,4503234731298638596562915014361230),(286,68010268680583500598075549),(299,1220695),(300,1040449724912705683),(301,9194225700),(302,222108194734179),(303,218259904036963),(315,454892702778163205),(316,10773348927599370608644),(318,11544076420),(321,262474420603587145679784525828),(326,95042366029323975284521066040317420530691537732206613),(329,12819161239),(330,15436464295),(331,15436406918),(341,224307217989731),(343,216060880781411),(345,1639378441399312433),(346,1787965337627713540),(347,1806001728584532012),(354,1098981675722277045),(369,604180027954741832650679566484),(373,66800715545551981398753420),(379,3355828239),(385,7047444454062500708488),(388,463918595878494230),(389,113260906021007),(402,1085496165540438178),(405,436900845800652817),(418,1148538315999994054),(426,4503234731599910820776388678795406),(427,846777897163456660),(432,59380406329364),(447,56631425687559),(453,1270082716897075218),(455,318541185977412686956187226029941211709588),(456,981888634763567250),(457,1130537659439448245),(458,2555846082063747991168796903096350),(460,563017031214342189),(461,9076897086833086128283),(462,75264709168100797142466713),(476,1053946228331790493),(478,8633927506343123763357),(480,9335106447525364908189),(488,56631627382837),(492,572024229194063903),(516,80273342496835),(520,1013428127148531847),(521,887298196832829572),(522,896305396087570564),(523,950348591616016516),(524,124804368744580),(534,11953940561512800755716),(536,13691822212),(547,12027664488512367419398),(548,12027736546106405347334),(549,12027736550504854511622),(558,963883583378350214),(559,1035941177416278150),(568,56631627227183),(572,69827176046639),(574,66498484090639526938181777),(576,7969961827575153287318),(588,15053020595190753755202),(590,923326993851793540),(593,932334193106534532),(596,986377388634980484),(598,119860593524899),(604,8892371098750474723463),(628,5152341173534668555026307715653782),(629,1144046262788087982),(633,71939277553794800009076881),(672,1080987069898621072),(673,1071984270166769830),(682,9224371956933029240979),(683,40135395950617),(699,334876899808348619438458483441477404901509),(705,999917878962077846),(708,1013428127551529110),(716,977347096280104984),(727,307042983687519092713074475052),(728,8523368657784919367830),(735,7674552683927042113669),(737,8389287996),(748,138553499295900),(750,5111724360241326109878350903509148),(751,53332622417945),(771,9335151479123860553876),(788,8389099579),(802,9187577554024458166456),(803,1884387),(820,62871116277438485686788232),(821,572024230469492830),(825,6778429460),(827,262472607473166197159436394517),(855,13429734148748914294828),(856,13429788193594314162220),(857,307042076661112988414421516332),(858,138554573168812),(859,131957301805228),(860,138554371571884),(871,13503521126143398363182),(872,13503584177088541343790),(873,13503584176538181550126),(878,131957436235919),(879,1144046262788145326),(883,40134322102294),(907,134702322122872),(915,8389091357),(916,631419243840446821342454792354),(925,9187586561773535666329),(926,1144024264971427922),(936,14905536733288342437946),(938,279250666902462485),(943,74357239914028594649227462),(945,3557064733),(954,38085074311364760144543774),(962,454903698095915033),(980,1751936540138848260),(981,139651399532626),(982,1769950938648330244),(983,1787965337157812228),(984,139651399532613),(985,1751958533056086060),(986,1823994134176776196),(987,1842008532686258180),(988,7748447747163028619411),(989,1193490186344906756),(991,3350793),(996,163423802254450952530827460612),(997,3252501),(1000,3252503),(1002,3350807),(1005,3318043),(1006,3350811),(1010,3318049),(1011,3350817),(1013,3219749),(1014,3252517),(1015,3285285),(1017,3350821),(1018,1769972931565568044),(1019,14352044320389790793794),(1020,1783483730447679532),(1021,14499618272979467206722),(1022,1819512527466643500),(1023,1842030525603495980),(1027,2147688453),(1028,3350833),(1033,3350845),(1034,9187518998432538239112),(1036,72544293924463971663061140),(1037,3350847),(1038,129202415255684),(1040,8302025743298712903840),(1041,2150183033198643116711202311913476),(1042,3318085),(1044,3187015),(1046,3252551),(1047,3285319),(1048,3318087),(1050,14794766178158820032578),(1051,14942340130748496445506),(1052,14610298737421724516418),(1053,75264118746180302954217619),(1054,309518863655278770685714219024),(1055,17114685564),(1056,59380540940324),(1059,8389435469),(1060,3911164650071085072388),(1062,8389009453),(1065,3318111),(1066,56631627259940),(1068,15053110685878018850874),(1069,3187055),(1070,8523227183),(1071,855787295642746929),(1073,80273342496875),(1076,80273342496868),(1079,900800198816596040),(1080,1134987379439861884),(1083,1143994578694602878),(1084,1080944183911415920),(1085,963850593599782998),(1086,1035908187637710950),(1087,684627416702812184),(1091,579412764688274403452406456473),(1092,579421832775745762476176982148),(1094,103915996954748),(1095,657604719426961424),(1108,58281029312565),(1111,1008886589873487968),(1124,6913040437),(1127,810728206269186100),(1139,436900845800972357),(1142,2150158270771006118223683948429316),(1143,711649014467035166),(1155,4686036011752165662793),(1157,6778708041),(1158,309519165997544756919897989124),(1160,56627264954375),(1161,247610980104290664207699984388),(1163,6912622614),(1165,4094124070),(1167,56628137549862),(1169,1035951066980327520),(1171,119860593524836),(1172,811028),(1175,9371914347487110922366),(1178,2555846082366163931527589801771038),(1180,508962288800735305),(1183,11544076425),(1196,1117012568181407864),(1198,69824827269151),(1200,4026966036),(1201,745540),(1202,2048766033420227578026672261546020),(1203,8486403092793753395252),(1204,463924644199129120),(1206,122407650373614628820762655),(1207,8855473082259450224692),(1209,508966136420106257),(1211,1116972980930379896),(1213,55529364168754),(1214,72845455265533977341075596),(1215,61964864639088881522802824),(1259,16712032433),(1270,463922444504809545),(1271,828761848849604741),(1272,69827377741886),(1273,69827377741855),(1274,6308945942),(1275,6383316631413488566420),(1276,8389492804),(1277,563012082606874660),(1278,1148546560659128482),(1279,69825297276990),(1280,32989308690457),(1281,4026966041),(1282,1098977826827378841),(1283,56629546762262),(1284,463922444504735766),(1285,69827377766431),(1286,21103644531929143014340069997037010948),(1287,1071984270166614182),(1288,572025879736934462),(1289,8254898198),(1290,69825297104918),(1291,51682885394454),(1292,4161183766),(1293,47832916992031),(1294,712724),(1295,9408839395470833500310),(1296,9408812373322977501337),(1297,8523849788),(1298,56826191963905616159858828),(1299,689133764974657566),(1300,5839044639),(1301,8523538463),(1302,138555176222816),(1303,16711123040),(1304,1134995625105686558),(1305,68010047175512486482985096),(1306,1053947327709200543),(1307,7969822189595405762696),(1308,60480052568134),(1309,1121515614495309896),(1310,139654687867004),(1311,16711139452),(1312,8523409192380991725769),(1313,88520954478622),(1314,977365238222078024),(1315,64987179143083960426365063),(1316,8456732792),(1317,55530907795492),(1318,9076811512392851906713),(1319,572017632124526614),(1320,8191327264457543041159),(1321,725166411693146140),(1322,57429843203460139597349006),(1323,9113790554088039424148),(1324,118477903297335521668382726),(1325,67101249760377172994998414),(1326,3557064724),(1327,262470492037476332793191841836),(1328,9002857885867424587923),(1329,7933005284632488460420),(1330,977365239832690760),(1331,30225839012258958767472646),(1332,9408839397120100843670),(1333,684615870421245976),(1334,963858841211764822),(1335,8302007728899599098006),(1336,69825297342526),(1337,972877035851686024),(1338,968358042658701342),(1339,1053946228801650850),(1340,17593863831559),(1341,68727664451613),(1342,68727060865084),(1343,563005485335814217),(1344,64987179116064012466552977),(1345,8302025728451950051468),(1346,65289410679057909309161617),(1347,4026966052),(1348,13221601412),(1349,68723033915421),(1350,65289410679057909577621637),(1351,563012082606768181),(1352,562979093835186205),(1353,13540387581146570522690),(1354,2271904730338006202848682145497134),(1355,8389271629),(1356,572019282331623472),(1357,828761847171096613),(1358,314470321470415540720478142508),(1359,4612194984565687156772),(1360,572010484829143110),(1361,69825498636358),(1362,6644334612),(1363,55528894365734),(1364,1139531116677685405),(1365,4161183782),(1366,59380406575172),(1367,7248584772),(1368,279250117079539734),(1369,9372067495711286992949),(1370,8523849836),(1371,62128917299273),(1372,5503361053),(1373,59380406452277),(1374,71032952232050039343292441),(1375,11678310534),(1376,12012994582),(1377,6308945990),(1378,62128917127200),(1379,1148555905367113890),(1380,508960090515308561),(1381,6778667081),(1382,98966515687445),(1383,963840147635183702),(1384,117653515968549),(1385,4160929812),(1386,67102393593621030745907350),(1387,12684599418),(1388,9408965508355497582782),(1389,17593863946257),(1390,40136872591385),(1391,98960946012212),(1392,109963242938420),(1393,572024229395554366),(1394,68727664648261),(1395,12027664488512367419431),(1396,3800452665382795788326),(1397,508960089106333704),(1398,508960089106333721),(1399,3557064729),(1400,13422338053),(1401,8389165116),(1402,68727664943205),(1403,43985364631577),(1404,6778593300),(1405,247612793640607549540020568068),(1406,5838782483),(1407,8389492756),(1408,8389492787),(1409,563009333827764284),(1410,139654687866992),(1411,55530706509894),(1412,56631627259952),(1413,7382818886),(1414,69826572509254),(1415,51682885550105),(1416,55530236723225),(1417,9261364506677514371220),(1418,29140413874201),(1419,900799097895395409),(1420,56629009834009),(1421,69825297104947),(1422,67102393472023290916814995),(1423,69821538754585),(1424,103915996545052),(1425,55530236583961),(1426,1134975280717668377),(1427,138546787033125),(1428,47834259308569),(1429,15772033176),(1430,68727664689229),(1431,138546787033113),(1432,13503584176538181550119),(1433,117653515968537),(1434,14966071328),(1435,136903559979094),(1436,12818104342),(1437,3557081110),(1438,1080950780511256639),(1439,238708374114467845),(1440,55528894283784),(1441,66497856775239681491239059),(1442,62870636653085369849487502),(1443,8389099571),(1444,68723503702036),(1445,69827377684511),(1446,69827377872990),(1447,6913015878),(1448,563017031214735420),(1449,811076),(1450,9372081014208897974367),(1451,66499000599473590939918484),(1452,7969822190145161576581),(1453,57429880105957135337283726),(1454,1134993975838171159),(1455,1144046262788169902),(1456,6936804533563037032601),(1457,463918595072901142),(1458,75564874335441879278280861),(1459,7969930299079226622021),(1460,846777897162416149),(1461,1220690),(1462,1022420481855627428),(1463,508946894630821896),(1464,1022418282630906004),(1465,8781690634858913120422),(1466,8302021240249378193558),(1467,8892371099301170454694),(1468,43985364615185),(1469,1144046256412147761),(1470,67102393539577835217404049),(1471,62871559003799854343397511),(1472,4685981958109867147281),(1473,60480052568102),(1474,9408852906269715611798),(1475,9408965512753543889007),(1476,56631627399206),(1477,626471412470813050467133530206),(1478,1080947483116707864),(1479,1135039057157390385),(1480,47834058006536),(1481,6494006103054195196039),(1482,1080973871395962929),(1483,1787965338097541145),(1484,609136323133309965396133789758),(1485,69827377872958),(1486,66497856883338167377436820),(1487,138551887888453),(1488,1351821),(1489,68726725320740),(1490,32039596730626465721270276),(1491,4563640345),(1492,508960089106317320),(1493,69825296998447),(1494,277331515718200808123054522372),(1495,62128917159968),(1496,846777897162940484),(1497,8456732784),(1498,9076766473646993752159),(1499,1053944579265675409),(1500,2271899778577775274351287710793772),(1501,88521222373392),(1502,846777896827879487),(1503,74357461301979076928020630),(1504,69826572509285),(1505,77078171589914098054824056),(1506,69825498669118),(1507,123314603042287727034376258),(1508,572008835830136858),(1509,572018182081609791),(1510,2271899778577775274351287710793789),(1511,108312969494662),(1512,508967237811044429),(1513,34088216158233),(1514,9261373529272213880982),(1515,9150292209824074612856),(1516,8191327264457543114887),(1517,572019281996062790),(1518,7382818917),(1519,53332421115935),(1520,33853833920188962826453008),(1521,9335169515514481582200),(1522,15053047628335000698926),(1523,69825296850969),(1524,62871559003799854209179781),(1525,74357719596934553157574822),(1526,12064648055249806393410),(1527,972895730300797023),(1528,17594266656793),(1529,6778740809),(1530,7584178224),(1531,631423777755100336306609701014),(1532,67),(1533,2150187984959095415146879673450502),(1534,7932901679850289528979),(1535,968373436358566035),(1536,33539064479766),(1537,5503164441),(1538,1010197459621084664344592531488),(1539,64987548235618360952504452),(1540,11879620740),(1541,7315496980),(1542,10773348927599706152964),(1543,55530236723208),(1544,972895730300346391),(1545,136355616112760),(1546,56631627382820),(1547,123314603042287727034253344),(1548,563012082607079492),(1549,6913040454),(1550,69826371133471),(1551,4160929811),(1552,4160954387),(1553,972895723387936791),(1554,9150589481488032718968),(1555,12433582936723997425730),(1556,16979574891),(1557,5132053810960900509428407213998160),(1558,6510207008),(1559,55530706509849),(1560,1085496718383259701),(1561,8523309094),(1562,4746623650774252489188737853563013),(1563,8523395679932775022793),(1564,7181475908),(1565,16912310332),(1566,14314948152665208881180),(1567,65288783476248604302254213),(1568,14905473675745324285998),(1569,65289927187903518518485139),(1570,27491079208969),(1571,68727060865060),(1572,7181475876),(1573,26390829408273),(1574,138546653266027),(1575,2064491),(1576,136355616096376),(1577,3288719382),(1578,69826370846779),(1579,9298163434072474353694),(1580,27491079413798),(1581,53331213156369),(1582,68726255132717),(1583,12818202662),(1584,628941852198629024707126280264),(1585,11732696752056516853790),(1586,59380540940356),(1587,1144031963700273247),(1588,27490341085209),(1589,8523702366),(1590,9408924972110828986569),(1591,572024229395554336),(1592,124801348304932),(1593,56628204453895),(1594,2147688455),(1595,20892130279429),(1596,9408884439712303276198),(1597,68727664681037),(1598,69827377897573),(1599,17614360195764927892965315670062546948),(1600,6913040463),(1601,999917878961684551),(1602,114905475432480),(1603,72846304000439192561197192),(1604,9150670547930928717944),(1605,7674638256168252850309),(1606,9372080983420290474079),(1607,122408425186410819356295234),(1608,119688342092277903713206338),(1609,8228216240753963761694),(1610,906210194089666827543604756526),(1611,563012082606932016),(1612,53331481591825),(1613,1098981675520925859),(1614,9261364504478491115668),(1615,69827377405981),(1616,508960090515644448),(1617,14462706768234515324934),(1618,9076798001593969074199),(1619,846777897162940489),(1620,828761845627920452),(1621,68727060865092),(1622,1080983771162443888),(1623,9002857885867424759890),(1624,77078097884011393944461510),(1625,8389492827),(1626,66195625320336024197562508),(1627,8523395679932774949014),(1628,8560262138234951237764),(1629,9076843046387410583686),(1630,8560262142083443769477),(1631,8560262142083645120710),(1632,12684599404),(1633,7969916788280344584325),(1634,69823657410009289765077124),(1635,69825498185759),(1636,65289669023569476798521479),(1637,6778200069),(1638,631423777164660361275428536358),(1639,981886983952621719),(1640,436900845800595473),(1641,515044718053547161499015979150),(1642,572019282331623504),(1643,549707643026093256057979797638),(1644,563012083211083824),(1645,65289410679069454651039877),(1646,1035941177416278153),(1647,74357719596934552016199815),(1648,77078245480481981489201327),(1649,65288783381671362860032133),(1650,508966138030718993),(1651,63778253305456582278062212),(1652,711654512695975969),(1653,65288783381672462371586183),(1654,7969822189595405721735),(1655,508963389319012425),(1656,572019281996005438),(1657,65289927187891973176565895),(1658,6308945951),(1659,7969822190145161560199),(1660,563001636306780182),(1661,172882219891445379294602827415091591757868),(1662,69825297104955),(1663,53332153073695),(1664,6493974569610265034833),(1665,9076766467046702309459),(1666,56631157776457),(1667,55530236387353),(1668,5503361049),(1669,572019281391935567),(1670,579413369298803205950013694097),(1671,90718098784357),(1672,6376087572),(1673,1058455875473907793),(1674,238708374383042582),(1675,436878302859436054),(1676,508960090515300369),(1677,53332622434333),(1678,53332152672285),(1679,74357719601440902302261449),(1680,4462669916623847844076646281920645),(1681,1080973868241920017),(1682,8523368657784919343254),(1683,7969822189595405762708),(1684,1121499673456427141),(1685,9076770979996205965462),(1686,8302007711854148894868),(1687,65289410566464070132859025),(1688,9187325324955051303060),(1689,1121499673456427156),(1690,34088417484825),(1691,9187451412548800397460),(1692,53332622434329),(1693,981897982155816976),(1694,67076786634805),(1695,69822545387545),(1696,9076798002144061571207),(1697,12550709380),(1698,9187532518028922773705),(1699,74357129229057803179778183),(1700,74356907868128918665224327),(1701,508960090515251217),(1702,972861642219094152),(1703,26296571781038489540403204),(1704,7674638252319962153096),(1705,2535581007852476944498712587173894),(1706,68010268698602297154412704),(1707,968373436022988947),(1708,7969714099905612546069),(1709,65289669010057028514816133),(1710,76473782561670216627486877),(1711,9187586568371679461557),(1712,72845344589573134576918664),(1713,534855084371945943980223701127),(1714,74357719601440902301991046),(1715,9076798003793396162710),(1716,65289410679057909309161607),(1717,5839020054),(1718,13503584177088541343783),(1719,1121528264651235502),(1720,9371954918370355814558),(1721,75564874335441879278280851),(1722,76473560916982665657426068),(1723,51682885287958),(1724,1144046262788145329),(1725,5839044630),(1726,589329584920792348176835461254),(1727,9408924972660920205478),(1728,314468809833471633322033012780),(1729,1842008535035191302),(1730,129204696686629),(1731,314473646348532946167048839212),(1732,8634089656273023344775),(1733,436900846270406673),(1734,5030592243527534587363922174705809),(1735,68723033915437),(1736,47834259144711),(1737,12027736547755672788998),(1738,56630687899670),(1739,109407715909654),(1740,62127776063527),(1741,59380406329369),(1742,9039706321523815121043),(1743,68727060865077),(1744,2515298598550835422096582739853378),(1745,17593863929873),(1746,9002961468658854166676),(1747,84023517582448072386084882),(1748,9261373532570816012438),(1749,999917878961578119),(1750,490936345016475718),(1751,508960090515283985),(1752,8523409190731656716435),(1753,1058399244517802009),(1754,18777495625973433720823837405930176548),(1755,572025879535558743),(1756,828761845627920457),(1757,409875400349704217),(1758,69826370846742),(1759,15053002574194771812358),(1760,2576128491667288936085707345477676),(1761,262463237744553761983627837444),(1762,9298059812248247607377),(1763,262470492037476332792856092678),(1764,508967237542551600),(1765,1008926177124515936),(1766,262470492037476332790507159556),(1767,9335047910074916995096),(1768,60480052051990),(1769,7382818838),(1770,69825901010991),(1771,4746544413241124204738575726657669),(1772,7969898762884168753285),(1773,572024230469533775),(1774,572004986935435337),(1775,247617931981173787687251255317),(1776,163423802254450953630540414980),(1777,119687567288493311217205314),(1778,13503521126143398363185),(1779,68723503702045),(1780,2150158270770895451292580360273924),(1781,32039855025574245369921565),(1782,67707889606689056719814681),(1783,15771181125),(1784,712772),(1785,6308945945),(1786,15771017253),(1787,129196173426726),(1788,129203823878192),(1789,6789122479182294982665),(1790,55528894365704),(1791,9076856557736383856807),(1792,2150187984958800258232302042628102),(1793,65289410679057359553347719),(1794,252563344724350999821138575364),(1795,1058447079649550409),(1796,572025878663061577),(1797,6912606216),(1798,1135036307237380197),(1799,7969822190145161552008),(1800,6912720949),(1801,9076901588234025877654),(1802,21104030036374498170841165133007650847),(1803,139625333820366856),(1804,29138736037896),(1805,581897108391316621175764877444),(1806,2150173129678439523142843855552528),(1807,20771479616327491572077834781940203566),(1808,604185770131006045108849795110),(1809,56631157776409),(1810,69821538754582),(1811,69825900830742),(1812,1139539910487908372),(1813,68727060865044),(1814,72846451650961761592803345),(1815,129196173426696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755172,get4 s2755172 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755172 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10cc6fd83691af5 0x19c439b899d0a86 0x388420186970d32 0x1c2439b899d124e) (w 0x38bc6fc8671141e 0xc54618833104a6 0x12841618697057a 0x271c34c84ab094e)) (q (w 0x1eb2507cb2b007e 0x1ef604287bd022e 0x34ea618c25f0e0d 0x128418a832f1c5a) (w 0xfc4e384ab094e 0x37e66fa834c9a77 0x283c69d84610d11 0xa6c52e80210f7a))) (q (q (w 0xa14061817512d6 0xb0c15e83311bee 0xc545958a0f1a76 0x17840d382128f7b) (w 0x153c2b488fd01fa 0x38ba507ca2b02b2 0x1ef64eb83150f7a 0x1ccc3c587970c49)) (q (w 0x1a6c0f98a2b13be 0x158c25584a70d2e 0x275e6ff86708c4b 0x1a6416186970e66) (w 0x1a6416189d69a77 0x275e01f89c70d2e 0x37de09881391039 0x4c031805f0431)))) (q (q (q (w 0x4c40b2819e9bff 0x166c6ec881d1c43 0x129c1638dff08ba 0x38b612083750956) (w 0x4c030805d0431 0x12ac16382c3157e 0x372a02ecb2b07f2 0x150c2198e2d1546)) (q (w 0x189447e856300ba 0x1a5c25084a70956 0x1ef44a68d3b13be 0xfe401f89c71656) (w 0x336c710841480bb 0x166c311805c9a77 0x1ccc39b899d1a76 0x24b434b86711afa))) (q (q (w 0x271c34c84ab094e 0x2cac1ba8241007e 0x17433689d680bb 0x71a02ec03f138e) (w 0x3640cd81370262 0xb0c1098217017a 0xfe425584a7058e 0x36659583750482)) (q (w 0x15d45ac8c430829 0x904496816b01b2 0x34ea06ccb2b06ea 0x17406c845d08ee) (w 0x904253892d06ea 0x1ef44a6405d9656 0x18944ce405d80ba 0x23f401f89c707f2))))) (q (q (q (q (w 0xffc2bb405d80ba 0x164412a8c43082a 0x271c02e8737125a 0x1ef44a68375007e) (w 0x37bc23440d99656 0x10cc06c89ad1a26 0x271c02e84511316 0x37fc47e405d807e)) (q (w 0xb1c5618a290bc2 0x10cc59583f90956 0x271c02e845b133a 0x18455f405d807e) (w 0xe84511888c81b3 0x26742a38caf038f 0x1c64399873713be 0x11de1ba82c30e12))) (q (q (w 0x1e7c39685d70edd 0x12ac250869b13b6 0x37bc4c545758d2a 0x26742b08545000e) (w 0x2afc03082570aba 0x271c23b86790586 0x17434c8697007e 0x2cac3de894d021a)) (q (w 0x66c1fe83568aef 0x15c15082690aee 0x19e413f8abf00c2 0x1ef44a6837508ee) (w 0xc5434c82c30d2e 0x17401f89c71656 0x15e22d8d64807f 0x67409a812f0829)))) (q (q (q (w 0x134c6e6405d8492 0x15de58d836a87fb 0xdc2312c61f0f15 0x194a336cb890aca) (w 0x66a3dec2d505ba 0x1edc41949d782d6 0xf4258dc4471453 0x10ec57443d18842)) (q (w 0x1eee3dd808495d3 0x2cae222816116c5 0x1fe25b1c12f1039 0x19b47114caf8fda) (w 0x50c6ac466d850e 0x344e2a389f50aba 0xd6269dc16b0b05 0xa9a6acc7090e32))) (q (q (w 0x26c0714d658106 0x1960328d489afb 0x21026a4c6c114bd 0x38b634f8e2184e6) (w 0x36da717c7450ecd 0x2bd44dd4e318d7a 0x274c3cc89db0e8a 0x38ce3c989df0f42)) (q (w 0x38d628585eb0c5d 0x30fc40e80871c35 0x237270dc2531886 0x323c3bf4e37878a) (w 0xe9420387fd07a6 0x1a8452f4e398742 0x2d646624e3b8d46 0x68a121c24302d6)))))) (q (q (q (q (q (w 0x17c22f4e3d810e 0x28260aa8a0880bf 0x2c3a71fc2b50ff1 0x1cdc02b4b0f8bd6) (w 0x2af42198b0f133a 0x277c34b86990586 0x17ac50440578f2a 0x1a2c648862e9413)) (q (w 0x51c0bf4abd92d6 0x390e11686389c83 0x1be427a85351136 0x391634a8697007e) (w 0xa8c4dd820d1b09 0x39144c58a090106 0x277c02b89c7050e 0x10cc23640578f2a))) (q (q (w 0x1e9402b89ac9413 0xe84511405793a6 0x118432c86869b0b 0xcdc1a646879c66) (w 0x20f641e8be11c8b 0x3244026882d0895 0x31bc0c1841f0bd6 0x8b403f8cd115ee)) (q (w 0x11e462e883d0a1a 0x1a1c4dd8273054e 0x1d144b5868b129a 0x1e544ef879d13b6) (w 0x15c04187a5135a 0x29fc549407f93a6 0x10d4380854d0d9e 0xbf40aa8b0f0ad2)))) (q (q (q (w 0x8342f58db713e2 0x1a2c03f86871376 0x1e744ed805712d6 0x1e944d6879513be) (w 0x1b243bd407f93a6 0x11e45f0441f8bde 0x1dc59f814b045a 0x2c5419b83390f5e)) (q (w 0x1e544ef896b0d16 0x145a343c27313a6 0x211455e8c91005a 0x244435586ad0d0e) (w 0x25ac34582731082 0x1e544ef8745083e 0x17ac711402d93a6 0x271c016894d041a))) (q (q (w 0x1fc4c5867d1376 0x1e744d689db00ae 0x22f43ca89df0f4a 0x1ecc430402d93a6) (w 0x1fe613851880af 0x195228cc1110301 0x2e22343c2750856 0x126241ec289088a)) (q (w 0x3e43d748458bf6 0x48c58a883902fe 0x25ac345880701ea 0x2a4e28186389223) (w 0x1eda55ec2b502fd 0x1e7c7064b15850a 0x2102613c02d135a 0xa9a668cb830532))))) (q (q (q (q (w 0x309c4dd4e0d82fa 0x388e3528764984f 0x276a723c083088d 0x1b0c3784e499446) (w 0x393634f89ba9c97 0x18ba727c08308dd 0x3832728c02d0dc6 0x1bf42ad855d0c9e)) (q (w 0x383645e8e510ef6 0x19ca728c2f50549 0x8344a68e538246 0x383645e8e0d0bd6) (w 0x9cc0c2806f1221 0x17ac106894d0246 0x1a8470686330bde 0x24464dd802d117a))) (q (q (w 0x2802706c62f184d 0x83462a894d0702 0x17942f785eb14be 0x22f4350896b0d16) (w 0xa143d74a01805a 0xf5c1b78e558ff2 0x48438286fd0efa 0x15842ad81770222)) (q (w 0x12d431c896b0d16 0x17942f78a011b42 0xc7437286e91c1a 0x309c4b589110632) (w 0x27d2488c02d117a 0x25341068e2902ee 0x18cc4dd89db1b36 0x366c4a64a01917a)))) (q (q (q (w 0x28042f589bb041a 0x24466138911117a 0x1d143b28e4d0059 0xa1c4e349119222) (w 0x1e5c4ef4a0186e2 0x2802613c9ad1222 0x2872500c73302aa 0x18926cdc9f502ee)) (q (w 0x23f46cd899d0e6a 0x1a5c34d86330446 0x244441f89de8c4b 0x5240a987b69b37) (w 0xfb469c88fc8293 0x22f448889df0c4a 0xb643fe4625984e 0x2f1c33186f305fa))) (q (q (w 0x1ed43db87030676 0x1bc1508afd06de 0x554705828700ee 0x1ccc4ce89c70bc6) (w 0x1a6c1e9878b0e6a 0x277c4b5868b0d2e 0xb461388bd1222 0x1e2a706c6250bc2)) (q (w 0x17b447e83ed1402 0x28062f086970d36 0xfb447e8d351b65 0x28044ce87350f16) (w 0x1a6c31285e11c1a 0x22f448889df0d2e 0xe943b34d35984e 0x2d1c1b74db38e92))))))) (q (q (q (q (q (q (w 0x1ccc4e38155050e 0x28043ba83d30f16 0x1a2c34b869b0bda 0x2ac2500c5e113be) (w 0xfb447e8223029a 0x267439a878b07a6 0x18942f08d9b1402 0x309c69a8319063a)) (q (w 0x1a5c34d891113be 0x1fe2016c02d117a 0x1d1433546258d8a 0x244616986ea917b) (w 0x1e7c4ed4a018de2 0x58401187ae9563 0xdc457e82a1054a 0x21ac3678de505f2))) (q (q (w 0x25ac34588390ff6 0x309e2a38b2c968f 0xfc1e98ad7080d 0xb41ba82550e8a) (w 0x117423b86789a6b 0x37dc55f819f0b36 0x1a6425382c30d2e 0x1176016837504aa)) (q (w 0x11dc0cd805919bd 0x95434c869704ae 0x158c22e802d06ea 0x56421187b688bb) (w 0x10ec184846b02c2 0x309c24c845d138e 0x166c034898b0a8e 0x25ac345819f0336)))) (q (q (q (w 0x95c016837504aa 0x11de1d0835688bb 0x1a2c6da8a9b16a1 0x1e944e94abf92d6) (w 0xcec17c89bb157e 0x50c1b683710e06 0x13742fa825708ba 0x1d1469a89f10efa)) (q (w 0x1176558802d06ea 0x178430889f311f9 0x2d646d5881c957f 0x17725a8c02d0346) (w 0x37643d283c50a7a 0x5b41f9881d080e 0x310c55f8b5102d6 0x11744ce85911c36))) (q (q (w 0x2ac43b0825506ea 0x129c25082c70586 0x1dc4016803f0956 0x14f619a8df888bb) (w 0x2ac622e85dd929a 0x2b2c48385f50519 0x309c3838ddd143a 0x1a2c2cd898b0a8e)) (q (w 0xcd43a2802d12d6 0x11744a683a50756 0x1ff442e82a6851b 0x4ac0ce87b500d2) (w 0x1a2c086834b022e 0xdba483c02d12d6 0x50c3fe836d05ea 0x45c09589070f6a))))) (q (q (q (q (w 0x1a2c2a38d91143a 0xe941d5833512d6 0xb412a8ab1051a 0x11744a6879f13b6) (w 0xdb41ef88fc851b 0x2ac6016814302d6 0x241c0ce828504b5 0x2974016810d0696)) (q (w 0x2ac401685911bea 0xe9422e894d066a 0xa344ce87690756 0x9543cf89db0e8a) (w 0x26b4016845d129a 0x277c3cb89ac84b7 0x286c47e425b84b6 0x364a146c3d307da))) (q (q (w 0x13f41428aa117da 0x27fc6788bc50a0e 0x101c1e9862f0aee 0xfc4b5868b078e) (w 0x23f412083750bd6 0x1176016825b1456 0x96c3158e330f4d 0x241c71a845c920f)) (q (w 0x117612d89df0dc2 0x241e4f88d851779 0x26b60168375007e 0x9044d6879d13b5) (w 0x11744e98a2b11fa 0x96c4ef85eb005a 0x26b637d866288bb 0xa50dc6bd0cd6)))) (q (q (q (w 0x74c52e8a0f04e2 0x1a2c3d9880b0766 0xf5c1e9833512d6 0xda44fa4a0f87ba) (w 0x2afe135831d0542 0x1ffc5078c050c6d 0x1a2c3d38761157e 0x96c2f5862b12d6)) (q (w 0xf5c22e894d1c66 0x283e37089df07ba 0x370a5a8c28715f9 0x2afc142854f003e) (w 0x5a41b78569103a 0x1a2c507814302ca 0x90412d85eb12d6 0x11744a68335005a))) (q (q (w 0x153e4ef83dd07ae 0x2f41858dff0a85 0x1a5c33e86f90a6a 0x12ac25382c70586) (w 0xc2e016803f0d2a 0x15b234ac8c91375 0xc2c26c82170286 0x188c34a89c70d9e)) (q (w 0x158c25584a70c56 0x21d412d8db70bd6 0x1e744ed83ab0ffe 0xb4120854f13a6) (w 0x11744a6853d07a6 0x277c1eb83dd0d16 0x1a56040846c8617 0x1b3c31b8435045e)))))) (q (q (q (q (q (w 0xb40ba868b1b0e 0x262c682825b0bd6 0x1ffc3f288750616 0x36dc64f83ab0ffa) (w 0x274c3ce89db0e8a 0xf5c1ee853d0a9e 0x96c4ef85eb0d16 0xc2e0f9845d129a)) (q (w 0x274c4dd82731b69 0x14f64b5868b0cfa 0x18ba2a7ce3504b5 0x262c2a78b470a06) (w 0x10cc26c85430a7a 0x2a8437d874d138e 0x1dfc708827f0502 0x2aac4ff8781178a))) (q (q (w 0x277c2f586970616 0xc2e22e894d04b6 0x277c185895d11f9 0x1ca2185c45d129a) (w 0xaf413f83691b2e 0x117634c82c7125a 0x142c0cd80931315 0x95c67c862f0286)) (q (w 0xfc1f684070742 0x20fc01683750482 0x14f612d894d0616 0xc641b582fd0de1) (w 0x17a43168a5f1b32 0x1a2c115889b0a7a 0x1a9c352872712d6 0x1da43a386ff0eda)))) (q (q (q (w 0xe8412d83c511ba 0x90401f83ed080e 0xc2c41f802d06ea 0x198c4e3453d929a) (w 0x1e2c52f87330502 0x18e42f085e90dc6 0x1bec3a3853d0c66 0x1c9c3b486a50d4e)) (q (w 0xe841e288dd0eda 0x1a6c1f68241080e 0xfc4b5868b0d2e 0xc2c41f802d06ea) (w 0x271a29ec25b129a 0xdb422ec28708ba 0x17b40af8d77142e 0x1e544e9454f84b6))) (q (q (w 0xc2c2a788fd0a7a 0x24b60b087ae8a7b 0x372437885110f75 0x96c016817512d6) (w 0x14f454789ba92bb 0xa84138895c941f 0xc6417e8161054a 0x11743ba8afd1aee)) (q (w 0x14f42a787710d16 0x1d4153445d8616 0x1ed41178271063e 0xa043fa87fd0fc2) (w 0xdb41b5816102b2 0xe941d583ad08ba 0x5d44b5868b141e 0x14f42a78335005a))))) (q (q (q (q (w 0x1dd43b440758616 0x199c37d82fd08bb 0xa1c1b785650cca 0x363c39989c71c22) (w 0x1a6c03a85e10f16 0xcd43b8868b0d2e 0x1d6185853d0a9e 0x11724aec63304b5)) (q (w 0x199c37d82fd0732 0xa1c1b785650cca 0x1e2c39989c71c22 0x276c03a895d0bc2) (w 0x1a6c4e9828d0f1e 0xcd43b8868b0d2e 0x1d6185853d0a9e 0x1d603a87950615))) (q (q (w 0xa3617a82fd0cc5 0x369c185c0090fa5 0x8ac71b840688bb 0xdd412d803f0436) (w 0x14f612d8633005a 0x1e2c30f821f11f9 0x23744ef86330e6a 0x101c44683c51b0a)) (q (w 0x1a6c29e889b04a6 0x96c01f82c30d2e 0xb41ba8075133a 0x23f45ad88dc8a7b) (w 0x89411580bd103a 0x67444d808b0122 0x129c16185951502 0x153e10d825b005a)))) (q (q (q (w 0x1e2c4e3857f0cf1 0xdbc4ef82870e6a 0x1a6c0a180d91562 0x36634c82c30d2e) (w 0x25761e9853d0bb9 0x92c40e81c51aad 0x67c04580910482 0xdd425582c70342)) (q (w 0x18ca507c02d0b2a 0x283c09b88dd0456 0x96c2ca8e1b1136 0x11aa507c02d06ea) (w 0x1cdc33c84331bde 0x1a5c13f8287138e 0x285e03a899d0d32 0x1bfc4ef8769107d))) (q (q (w 0x66a550c36b0aee 0x226c22d82531bee 0x1a404087370cf2 0x9fc1438a17138e) (w 0x257434c86971542 0x283c4c5802d06ea 0x1ff2507c075133a 0x1ed43b389bb0d5a)) (q (w 0xa04142883f003e 0xfcc40e833b067a 0x59c1b68a1306e2 0x283c0a1816b02da) (w 0x25ac34582c70586 0xb44ae8075133a 0x86c31947678a7a 0x1d9c2ee495d84b6)))))))) (q (q (q (q (q (q (q (w 0x271c39b8bea8bbb 0x1a6434b827f050e 0xfb468d88fc8ecf 0x23742ba89f113be) (w 0xe8412d802d026e 0x283e29e83d30bba 0xaf44ae893f0335 0xe84016837506ae)) (q (w 0xdc249fca0f0bba 0x20fc6dc898b0ece 0x26ec29e83d307e6 0xdd449f814302d6) (w 0x267401682c70586 0x37d41a842c780ea 0xb1c4a68335021a 0xf4c2a786328a7b))) (q (q (w 0x1d44ce87671556 0xb1c4a6825b0a7a 0xc7416e86f28a9f 0x1e7455b89d2907f) (w 0x16ca49fc25b13b6 0x277c3a28d810a92 0x13dc0d389d30f2a 0x18bc0f585030a16)) (q (w 0x2a2c1d585d511ba 0x12ac250893f0ec2 0xe84315896b0d16 0x257429e83350bba) (w 0x14f6163894d04b6 0x10cc33b84670c5d 0xa6c39b867914ba 0x384413f8a17138e)))) (q (q (q (w 0x153c4c5853d1556 0x25ac34c868b0d2e 0x253412d8075133a 0xf4c06c453d858e) (w 0xcd406cc14306da 0x253403a899d0a7a 0x19944e342c7858e 0xdac21984510e06)) (q (w 0xb42ca87670b06 0xb1c2f08075133a 0x153e2108a4a8a7b 0x207405e81351a5d) (w 0x129c161859517b2 0x178403a899d005a 0x4d45b145dd858e 0x1642c54677805a))) (q (q (w 0xd5c018827c8d33 0x92c1e281370336 0xaf60168375057a 0x267434b869b15b1) (w 0x1a5e16385e100ea 0x71c47e8241080d 0xb0c34b89df0be6 0xdd4163825b007e)) (q (w 0x87c52c469b805a 0x15d23b3c36d0f5a 0x262c01683751c0e 0xfd434d83d30a7a) (w 0x175215ec2bd0d36 0x3ac0f885390f3a 0x207405e809b011a 0x129c25082c30cee))))) (q (q (q (q (w 0x96c315803f0956 0x26ea01fc02d0496 0x226c0408a171682 0x17744c5803f015e) (w 0x23f410982170366 0x178434b89df0be6 0xaf44a6825b058e 0x37ea01fc02d0496)) (q (w 0x2aac4c58a1707ee 0x2f601683d30a7a 0x277c1d083cb1c91 0x92c05e8697007e) (w 0xfe15e894d005a 0x23740948df514b9 0xfe15e894d007e 0xcf43d786a51071))) (q (q (w 0x284c06c82850eca 0x50c4b5868b06e2 0x274c00f85f10bce 0x276c34b83d30f2a) (w 0x23f42f989df0f1e 0x2074163825b02d6 0xb401f816d02ce 0x1eba016c075133a)) (q (w 0x1364378403f8256 0x2f602782a480eb 0x1bc206cc4490092 0x378212dc4dd09a6) (w 0x151c4fa8567009a 0x364c03a42bd97f2 0x1343db883301b2 0x5642a389f50ace)))) (q (q (q (w 0x15aa03acbf913ea 0x5243db82c3888a 0x12642168962858f 0x1146bd44a1904e) (w 0x129e1448445054a 0x2d32255c4270ab5 0x14c42d2453d89b2 0x159a243c489090e)) (q (w 0x1bc05e45759b26 0x2f60a487b70ad6 0x11220a4c7470ed1 0x1776419849917e6) (w 0x1a3c6e646778f6e 0x1a2e1438bdd15fa 0x48426b890b1c09 0x1e5c4f546978222))) (q (q (w 0xa9a40ec9b30d37 0x1bc0c0489b80fa 0x23f602782a291bb 0x54e0a9806f0ad6) (w 0xcec40b8dbb07c5 0x1eb417e87790932 0x2f7416384ab06de 0x135c143883d0cda)) (q (w 0x5544fa85471652 0xb1e50e81110242 0x3704336c81707c5 0x53c17884ab0fea) (w 0xdc419d82a504de 0x36440378153087a 0x28741638697050a 0x27d42a38b2909ae)))))) (q (q (q (q (q (w 0x1cb462642c782aa 0x9a41e2833306be 0x1a4462488db0e0e 0x474163868d0d26) (w 0x151c5fc8a1d021a 0x197632e87068d2f 0x23d246dc6eb13a1 0x54a49fc23b04a2)) (q (w 0x1fcc05e87b7181a 0x1d463a88706817b 0xec416a82cf054d 0x303406c494d8e92) (w 0x1ea43f7844502a6 0x2f4419880b101e 0x382c60682a282a7 0x1ed470287f1050e))) (q (q (w 0x25ae3cf89c092bb 0x181455a898b934e 0x135c216848f096a 0x2f442b88270ad6) (w 0x151c2ad83471ad6 0x17d44dc8498933b 0xa9c16b80ce9377 0x1c1c19d87fd0636)) (q (w 0x26ec30284970b5a 0x1f841198281015a 0x1eb43da8a670f8a 0x118c21e81830556) (w 0x2674041843b083a 0x15ac26b811d0ab6 0x4446b580bd10ae 0x26762a383470242)))) (q (q (q (w 0x26ee1518c0d0549 0x1bcc18c884d03b1 0x198c368898b138f 0x2c641b783db0e06) (w 0x12c425a814f050e 0x21d4413842d1372 0x156c1a38d6b017a 0x1e5c4ee414f8a8e)) (q (w 0x53c20e84991356 0x26742ff8dbb0ab6 0x2f42b584d7023a 0xd1c09081111ad6) (w 0x1e3c4e0414f8a8e 0x5f44a6498b9386 0x262c31c87650eda 0x10b40a984b1096a))) (q (q (w 0x35ac05e88270ad6 0x1e544e84153868e 0x1a3c4ee81e51b42 0x54c20e84630932) (w 0x53c2f585e30ab6 0x35ac2b584d7017a 0x474090811102aa 0xd1c2a38df3143a)) (q (w 0x119448940bd8d2e 0xadc407414f804a 0xb1a34bc3b302a7 0xb1e091894b127a) (w 0x17ec3a28c270931 0xb1c4a3480f8bea 0x2f605e8a1d0246 0x230a163c67d090d))))) (q (q (q (q (w 0x253645a84878f3e 0x262e33e85310905 0xcec3fe499d8b36 0x276e045887093a7) (w 0x37640cf81a30262 0x9543cf8b9f0b36 0x1af449149df86ea 0xf5c67d49238cb2)) (q (w 0x2eac18e87fd0926 0x56403a87b51c0a 0x26d43ce89af1246 0x2fe44ef89b30f1e) (w 0x151c2b3804d0286 0x1d6210842b13ea 0x2514491c79f12a5 0x1d605e894d00ea))) (q (q (w 0xdd409b83c51739 0x277e13c82a0929b 0x244c507c02b0545 0x285e0a7843b050e) (w 0x292e21184351b99 0x1a6a52cc31f0a29 0x1e3c462469b8f3e 0x92c4a64a679186)) (q (w 0x2a2e0108c76929b 0x2a860108027054d 0x2ac634986910e0d 0x27c255fc67d1afd) (w 0x13643754b4786d2 0x107424c4b5b89a2 0x2e7617e87f896c7 0x2d344f88727075e)))) (q (q (q (w 0xc5c3fc4bab9446 0x2f43cf88b497d7 0x168404588ae97db 0x221c0cf819b04f6) (w 0x326c3cf88f50482 0xdd41ad834106ae 0x3016016872d078e 0x19e40cd82551351)) (q (w 0xc1c1808069050e 0x2edc19882a70542 0x301418a832505c2 0x9a438c8723067e) (w 0xdd464d835706b6 0x1cb41e38cf517da 0x287408685630e72 0x159c21989f50286))) (q (q (w 0x230a170c02d0a8e 0x2e72180c8bb1756 0x2d344f88727109a 0x2e765d589b28663) (w 0x26ec525836914e1 0x1ed43f88421083a 0x27d42a38567009a 0x2eac19889909757)) (q (w 0x159c02687af0ab6 0x2762198c9f50a8e 0xa925f6c68d156a 0x2eac1988991168e) (w 0x67c0cd859b00d2 0x156c4fa814304aa 0x2fb45ce8bed0a8e 0x1ebc170830106ea))))))) (q (q (q (q (q (q (w 0x159c014804d1bc2 0x151c4fa80ef0ab6 0x287408680bd17f2 0x1d341ec42e1868e) (w 0xcc63a584988603 0x1c1a1ecc2d3054d 0x10745258ddf0e96 0x2d1e08b85470842)) (q (w 0x2512159c2b3054d 0x11945d54b9d8f3e 0x2e725d5c5470ace 0x3443dd4bed85c2) (w 0xb6c626c2a7180b 0x1e0a16dcbf9059e 0xb6c1d983d70e9a 0x364c70284d909b6))) (q (q (w 0x31de5fc87af101a 0x9cc42a834d1596 0xd3266fc3350ec2 0x1fe4056826b05b6) (w 0x381470883dd07ae 0x2d1c216848d0962 0x1ebc3e38d83104e 0x2ac45fc81170256)) (q (w 0x33f25a3c547066a 0x9ac5064cf987ae 0x2d1c2ad4cfb866a 0x1f8c67a823119be) (w 0x45c6c187af1066 0x2fe450e81290256 0x151c2b3804d017a 0xaaa5f6cbed13ea)))) (q (q (q (w 0x196c54587b70cee 0x13641b483650e0e 0x1d144f88b4d165a 0x28744a5895301de) (w 0x159c02682e117f2 0xb865f689f50a8e 0xd963478b4d13b1 0x27c41d583dd0ff1)) (q (w 0x337e232855a8cef 0xa9c150828718ee 0x19dc11883b3059e 0x203467c8cfb069a) (w 0x360c3d788330fc6 0x56450e81290256 0xb841b28cf5066a 0x27d42b3804d17da))) (q (q (w 0xb8605e8bf90a8e 0x244c6c98bc10a2d 0x8ac5d584d10962 0x20cc425855b0c5e) (w 0x2fe46f087b70c66 0x151c2b3804d18d6 0x156a1b2c9f501de 0x28741b28bab8052)) (q (w 0xd961708547017a 0x2fb63a683810efd 0xecc63bc2cf0541 0x38d47024cfd86d2) (w 0x1e0414084d90d9e 0x19dc67e8e111556 0x203467c8cfb069a 0x4ac6c187af10ea))))) (q (q (q (q (w 0x2ae419a8159143a 0x1346358bf906ca 0xb844fa85470ace 0xd9641b825c85c3) (w 0x1d4233bc4350876 0x1d4621a8677106e 0x1fe2635c25d0e0d 0x2faa67ec31d0632)) (q (w 0x1eec1514beb8636 0x1ebc3fc8beb05de 0xe947224d0597f2 0x1d241d3876a9a6b) (w 0x2b844ce89489ad7 0x267620d8945129e 0x144c6bdc0cd0641 0x35fc52c86ea9aff))) (q (q (w 0x301660282a494b3 0x2fe41418d050541 0x30165fc8c048507 0x2bea6bfc2810ff1) (w 0x33f41504d87891a 0xa041504d979236 0x4ac1388a5c9b37 0x2aac17882a49b77)) (q (w 0x12643a780030502 0x9ac2ad8465083a 0x377621a83350a8e 0x156c1678465054d) (w 0x37741a683850766 0x377609483350a8e 0x37743a38b630ab5 0xcd45588ddf0e0e)))) (q (q (q (w 0x2b2c21a880d0a8e 0x36ec3d787b70a8e 0x2d8e0ac8161143a 0x2b252cc09914b1) (w 0x196c37542fb85f6 0x3341c483210e0e 0x301448f829f0006 0x244c25884b5096e)) (q (w 0x2ac413582310ab6 0xa1c40287e3066a 0x361c7028e1105f6 0x1ebc3e385470252) (w 0x246c682400397f2 0xa841a680cd859e 0x361c70282870006 0x151c19a8ab117f2))) (q (q (w 0xbee5fc8c4c8007 0x1bac17d829d1af5 0x196e1c287070c92 0x2641d982b11236) (w 0x109c26c84db05b6 0x156c7028d930462 0xc1398855069a 0x1edc4198547066a)) (q (w 0x203440287e30f86 0xe0948bf90f5e 0x2643a48d7f1809 0x97424684db0e0e) (w 0x1ed45588e051b26 0x1ebc3e187b71066 0x12d43b6480597f2 0x1fe2626cafb0ab6)))))) (q (q (q (q (q (w 0xd2c6264d7b85e2 0x20126c3cbf90a8e 0xe941d58d050506 0x2ac41188d87069a) (w 0x1ebc3f18547066a 0xbea402c12917f2 0xe9411884db1a0a 0x363c7028d930132)) (q (w 0x9cc42a8847069a 0x4a45b18003100a 0x20cc3e187e3143a 0x2ac46dd87b70f5e) (w 0x2f45fc8547066a 0xe0b0815f02b2 0x26aa26dccdf054d 0x166c4b3469b8d36))) (q (q (w 0x66c6898375128a 0x12c4602821b14ce 0xa1c034855b1226 0x38144ae80ad0cb2) (w 0x151c2b3815f0286 0x5643d787c7021a 0x1f0e5fc89f502c2 0x151c2b3800300e9)) (q (w 0x1b445ee407593ea 0x20163db88751c0a 0xdac4b3c3890e0d 0xcec14c864d16c7) (w 0xb8434d807499bf 0x193c0e8876a80eb 0xa1c34582a10e8e 0x1fe2689c5671c0a)))) (q (q (q (w 0x9bc32782811ad6 0x66a6c3c2a7054a 0x2676521899d06ea 0x22c445c82c7117d) (w 0x11046c38069133a 0x158c39c8d13092a 0x159c219815f0286 0x5840ac87af021a)) (q (w 0x106c4238bf913ea 0xb1e2a382bd0ab6 0x110670284711009 0x1c1c11a838b03b5) (w 0x118c4dd80cf06ce 0xaa4056855b08ca 0x136c13c82d505ae 0x1ebc3f187d70f8e))) (q (q (w 0xb5e5fc87b50fe2 0xb4424ac23503b5 0x1d3c3fc8beb059e 0xa041b387070716) (w 0x119420e8a4b1376 0x97416b869b0ab6 0xaf40af84350876 0x151c2b38003143a)) (q (w 0x1ebc3f187d705c2 0x2fe40ac87b50fe2 0xb464fa8161017a 0x1f0c14382a913bd) (w 0x244c24684b71c0a 0x1ed43f885470ace 0x27d40b08bf902b2 0x76a16bc5470ab6))))) (q (q (q (q (w 0xcec48d836b070e 0xa1c3dd80c717d6 0x123425b8e0512ba 0x31e5fc87af1226) (w 0xb4416b869b0ab6 0x2f415e816102b2 0x151c2b38003143a 0x742168c2e113ea)) (q (w 0x7462a381490e8e 0x313414383af13bd 0x244c063848d01b2 0x156c0f281d11bd6) (w 0xc50e82bd05a2 0x1edc41985470ace 0x2fe40ac87b50fe2 0xb464fa8161017a))) (q (q (w 0x1b943fc8cdf1081 0x2f74238831d0d1e 0xb5e3d78e050882 0x156c168842700e9) (w 0x1bc416340758a8e 0x126426c84d11216 0x2fe40b087b703ca 0xaf40e889f502b2)) (q (w 0x7462a38567108e 0x193c163cb0106d5 0x2f84682828105e2 0x7444268cfd17d6) (w 0x1d42ad81e50e4e 0xaf43d782d11216 0x5840ac80bd17f2 0x151c2b38003143a)))) (q (q (q (w 0x151c50e8bab13ea 0x5645588a4a8007 0x1345fc8547066a 0x1d3c6bf4075883a) (w 0x377c1a487af0e0e 0x1d424b855d01de 0x119415282a704d6 0x159c0268bf90846)) (q (w 0x151c2ad854713ea 0x74619a8ab080eb 0x1c1c117874f17d5 0x18c43f0833502be) (w 0x107452587ad0f5e 0x3bc0958ddf08c6 0x1d40e8855d0ab6 0x159c0268ab917f2))) (q (q (w 0x18ba03ac54713ea 0x13409589130962 0x157407780750ace 0x151c2ad8bf913ea) (w 0x1eea03ac0bd0006 0x12c44ae86310456 0x239c5fc8913091a 0x159c014804d057a)) (q (w 0x151c4fa80ef0ab6 0x1d450e8003017a 0x7461708bb280eb 0x364c3dd82b31081) (w 0x2b2c0e8862f0a22 0x20cc08b812b04e6 0x1d42ae8d8310ce 0x13405e8bf90006))))))))) (q (q (q (q (q (q (q (q (w 0x7464fa85470ace 0xa0c24c83a50291 0x18bc35684d11b26 0x7444238ba31596) (w 0x4ac6c181171066 0x31242b3804d0aba 0x2fe42a3827313ea 0x74603a8003017a)) (q (w 0xd5a141c37506ad 0x382a159c375111a 0x13446c987bb05ae 0x20cc319862f0456) (w 0x156c21582bd0f6e 0xb8405e8bf91596 0x287407780750006 0x151c2b3804d03a2))) (q (q (w 0x10f4525400393ea 0x5746c14075883a 0x107403a84990ad6 0x17f42fb81170a8e) (w 0x74602488fc82bb 0x12c15ec0450545 0x1bca0e8c1d10ad6 0xb465e38499096a)) (q (w 0x1e3c16bc79f1369 0x9ac1d4835285c3 0xdbc1438e048693 0x17f40ae856b070f) (w 0x45c19a854702be 0x199c17e86d082bb 0x377c12e82871c22 0x123c2d684a10e0e)))) (q (q (q (w 0x151c19a8ab10926 0xb8440e443590ea 0xf5c3a6838c8883 0xcd4135834b141a) (w 0x38443bc866688cb 0x2b416d4471850e 0x1c1c1c283b30552 0x11941a684710556)) (q (w 0x6b424c841d0962 0x11045a385f50bf6 0xcd4558815d0462 0x1f7c6c181290a8e) (w 0x243ec87a91016 0x2fe408b87ad0f8a 0x36ec0018a1d0ab6 0x2f42a383351b22))) (q (q (w 0xe1e2b2838688cb 0x2aac14c86ef1765 0xe141c486d3069a 0xaac38388590562) (w 0x8ba158c875066a 0x1b445d786f3063e 0xa1c708866705fa 0x12c425a83870562)) (q (w 0x178c6f1855b083a 0x11942f685e90bd6 0x1ea43d788750fbe 0x287409481171b06) (w 0x36ec00180bd17f2 0x151c19a8d911562 0xbec14e8a588563 0x1f0428982db0132))))) (q (q (q (q (w 0xe265fc87a91002 0x1bac28a831f0dd9 0xa0459880ad0712 0x1eb43e2827310aa) (w 0x1f7c1188421084e 0x2a9a1c4cbf90f52 0xe22066c273019a 0x12642d687070c92)) (q (w 0x109c43a884b17f2 0xcd45588421019a 0x196c1d943898a8e 0x137c26e82db0132) (w 0x334140838909a6 0x1084213815d0462 0x9cc2a383351562 0x1f7c3e08d830252))) (q (q (w 0x45c3d4880b1002 0x17d4422409997f2 0x2ac42ad84270132 0x2fe46c18547066a) (w 0x2642558de28133 0x29741a681170f5e 0x2ac46c882b104e6 0x2fe42a383351b76)) (q (w 0x1aba04cc003017a 0xd2c6cb40cd84b6 0x1c1c1558149050e 0x1ebc3da85ad086a) (w 0x360c4078dbb022e 0xcd45588d91143a 0x366c3fe42318a8e 0x8bc1a583a517d6)))) (q (q (q (w 0x12d431c8d8f0eda 0x2fe424c86050962 0x1db2158c857066a 0xd34135829f019a) (w 0xa82066c48d066a 0x1ff41408aab05e2 0x1d24066834b0756 0x11b458582ab0e0e)) (q (w 0x135c26984dd085a 0x57411882b1091a 0x219c40787df0ab6 0x1ea43da87af104e) (w 0x2fe450e81171b06 0x26455c8003017a 0xcd46c88ab11b76 0xbc455540cd8a8e))) (q (q (w 0x1ed43fe8281154e 0xd3408b83a50756 0x3644066827314ba 0x26419a8dbb1562) (w 0x31aa04ccbf90a8e 0x1fc2066c7730d7a 0x11b44dd842d104a 0x134c2b580450096)) (q (w 0x15aa0aec00109ae 0x10f403989bb0096 0x57441b88230fe2 0x17f46e680018002) (w 0x1ddc38342318bee 0xb6e0ac8c1e8563 0xa8a158c33d0562 0x2bf43db802b004a)))))) (q (q (q (q (q (w 0xa403a8e048713 0x27042ff82e0886b 0x11c602489ba88cb 0x11c42b544db850a) (w 0x1fac3d68161050a 0x20a4143844888e3 0x1fcc40f84db0712 0x123c24b84a1085a)) (q (w 0x125e20e8448885b 0x168444a823f0339 0x27f2250c8b511ea 0xb41644513805a) (w 0x14560168a348593 0xef21e0c02d0781 0xb453b43bd805a 0xee601683b88acf))) (q (q (w 0x2eda008c02d0021 0xb400b465b805a 0x6e016801a802f 0xc9234dc02d1869) (w 0xb44444325805a 0x1d3e0168d0c8ddf 0x36223b9c02d1a89 0xb41c747c1805a)) (q (w 0x1f0e0168886871f 0x26aa016c02d1bad 0xb345f047c78f3e 0xcec3f68c5317d6) (w 0x36440e884db01b2 0x11c4415843500ea 0x20da3f8c0290a8e 0xac412e8831092e)))) (q (q (q (w 0x151c3e387f1000a 0x15942fd85f517f2 0xcec3f68cfc892f 0x20ac6c884db01b2) (w 0x151c238843500ea 0x1aa437640758052 0x97c3fc8cfd106e 0xa043bc83d704ba)) (q (w 0x1d457e82db0562 0x2fe42a384970f8e 0x287417085fb0bea 0x136e19d8706892f) (w 0x1eec14e8c3317d5 0x125214ecbf90f5e 0xe2c6828beb059e 0x26ec1b387070e9a))) (q (q (w 0x1f643d78c0d053a 0x2fe43d487e90012 0xbec0e982de892b 0xa0414d80ad0ffa) (w 0x1c1c3a6877706d6 0x181a16fcbf90f6a 0xccc1b382a104d2 0x33c11a42fb8e5a)) (q (w 0xa0416a80ad03b6 0xe2c15382a5141a 0xbec38382df0e9a 0x107425a84b7092a) (w 0x4343e384990962 0x3bc00487d90f6e 0xaac4a38bf90052 0x11c43db87c50fc2))))) (q (q (q (q (w 0x15ac07781611a9e 0x151c6f88029092e 0x2642328a1d17f2 0x17ec2fa8761017a) (w 0x2c2a067c00305c2 0xccc1c3836b0ef2 0xa8413483c706be 0x1f1c24c841d053a)) (q (w 0x17ec2fa810d0e5a 0x1fa44dd838905c2 0x2bf45fc8b2b0f52 0x287401480cf050e) (w 0x2e7405e80030132 0x33e2a3855b0132 0x1c1a11ac33b16c5 0x8d442c8beb05f6))) (q (q (w 0x1edc3b089bb0f76 0x2fe43d487e90f5e 0x1eec19082a6853b 0xe1413c81db0456) (w 0x1c1c42c838b055a 0x1d8414e828106ce 0x1fa400487d90f6e 0x1b4a0edcbf90f52)) (q (w 0xa7637586f305e6 0x107425a84b703b6 0xaac24c856b0962 0x17b43e487b7086a) (w 0x33c2f185eb0bd2 0x21ac401810d0006 0x2fe404c802908e2 0x1fc20edc547017a)))) (q (q (q (w 0x76c0b0856b00ea 0x17a45fc80990a8e 0x26e400180cf0bc6 0xab63c7895483b7) (w 0x206c16fcc630e0d 0xbce4158833055e 0x107433b89670ea1 0x2ac414082f30892)) (q (w 0x3cc57e82db0ad6 0xab40ed800502b2 0x1d845fc80990a8e 0x178c2f585e90bda) (w 0xdaa0edc003019e 0x1994368870305fa 0x18e2179c2871616 0x10743dd82fb8456))) (q (q (w 0x178c2f484990962 0xe243e48003019e 0x2cac3d487e91376 0x26405e8bf915fa) (w 0x2c2a067c029050e 0x33c248868f142e 0x76c1438afd1656 0x15742a3855b17f2)) (q (w 0xb7c16d40cf8a8e 0xe243db828101e6 0x40edc81b0052 0x17b424c8de304be) (w 0xb7e2f185eb0bd2 0x353c0ed8dbf0ad5 0x1bfc37d81d31b22 0x2704613876d0c72))))))) (q (q (q (q (q (q (w 0x151c258841d096a 0x17b40678bf90132 0xa400185eb0bd2 0x264001854705be) (w 0xb7e0678c4f17f2 0x156a13cc2d904f1 0x26ea16fc54705be 0x3642b5804b008a)) (q (w 0x15aa1c3c1d1181a 0x10f421643898892 0x151c0b080010ad6 0xe2e5fc80990006) (w 0x1d940a482dd0d5d 0xdd4521819a886b 0xa7413c82a08893 0x26ec233843519fa))) (q (q (w 0xc2d6809906ce 0xb641ec429d8676 0xa043fe83af0ed6 0xa742b5814f1376) (w 0x1fa42d687070676 0x219c40782ab0932 0x1ebc3d487b51226 0x21ac001838b0f6e)) (q (w 0x151c5fc809908e2 0x10d63cb88c4853b 0x10d4224879712a9 0x2e4403480810942) (w 0x15ac489814308c2 0xa7426b85fb02ba 0x1ce42a38563022a 0xc05e8bf90132)))) (q (q (q (w 0x57601482df021a 0x206c1f183810ed1 0x24d42d687070556 0x2ad416e8d80853b) (w 0xa0414e85f51446 0x1f240798afd05b6 0x353c2b584d70716 0x264001854702ba)) (q (w 0xa416f80bd17f2 0x97c15840f383ca 0x424c88390f6e 0x1e5c4f585f50bf6) (w 0x151c07989d91366 0x33c0018bf90132 0x76a000c02905be 0x1fac157882f070e))) (q (q (w 0x1814427885110ae 0x59443840f38052 0x166c6ec8cf7033e 0x26cc518899106ea) (w 0x2ad45aa89531186 0x107425a80f30ee2 0x158c000848d091e 0x2fe404c80030a8e)) (q (w 0xb7c08680cf017a 0x3ce3cb89a68003 0x3cc4da87a513c9 0xf543fe8a0101e7) (w 0xb6c2318b310502 0x8c4411887315fa 0x17fc0148bf912da 0x26416f85f70bfa))))) (q (q (q (q (w 0x40af856b0006 0x17fc079415d8a8e 0x3ce16f80010006 0x2fe44e3811500e9) (w 0x57c2b585f70bfa 0x26e40ae84b50962 0xc16f800108ca 0x607985470132)) (q (w 0x156a03ac74909b5 0x1aba000c5470002 0x1bec3b28769075e 0x1cc430837f15d6) (w 0x1fdc3db83090876 0x1db2079c4991046 0x12d431c815d83a6 0x2fe408a80f30962))) (q (q (w 0xa400185e30bd2 0x3032079c5470ab6 0x1f340e884a70fde 0x2642a3812d0f92) (w 0xa8214ec0bd17f2 0xd5c2038269062a 0x3cc5a8829c855f 0x151c2ad89b90052)) (q (w 0xc7c06840f38002 0x2b43dd89e30456 0x12c420e84b70f2a 0x156c24c82ed1376) (w 0x1edc44687c50fd2 0xabc23887c90f52 0xfb457e8b2b1516 0x27ac14383750482)))) (q (q (q (w 0x27644a988c31206 0x17a42f585e301e6 0x26400185470bda 0x43406780bd17f2) (w 0x91c45340ad8002 0x2352068ca43116a 0xf8a079c24b04aa 0xbcc393836b0d82)) (q (w 0x2c2c33284dd0e06 0x10b4302429d850e 0x2b414e84d70876 0x11c4435884f102e) (w 0x156c00187b7101e 0x2f45fc8a8b0f92 0xa1c57e8b2b0132 0x301214ec5470002))) (q (q (w 0x12dc0fe8203018e 0xdc4184856b0962 0xc2a3815f0462 0x2f45fc8a8b0f92) (w 0xa1c57e8b2b0132 0x42a3855b053a 0xc244c840c79372 0x6940cd859b0286)) (q (w 0x1ea43f489bb00d2 0xdd457e8a8b1656 0x26cc2328a31050e 0x2b406389531186) (w 0xc2a3810d0002 0x33c05e8bf90132 0x2b600888ce8003 0x1db2000c0011439)))))) (q (q (q (q (q (w 0xa92063cba31536 0xbd45cd40cf808a 0x1ecc61e420385f2 0x19241c0876a8463) (w 0x17d440d81db07c6 0x38042ee85f70b5a 0x2bf416d8281050e 0x15744238bf9000a)) (q (w 0x151c000855b1596 0xa920edc00309ae 0xcec1b8826f1af6 0x364414281d10092) (w 0x76c09687c90f96 0x156c2158d4f0ad6 0x2fe404c85470aba 0x1fe2096c001017a))) (q (q (w 0x1d40edcd051b36 0x2fe43d786490d5a 0x2fe43d781da853b 0x1bec1d7876a83b7) (w 0xa746b5865303b6 0x32cc41c41db83a2 0x2fe43d788470c9e 0x157408a812703b6)) (q (w 0x2f40968acb0ab6 0xb1a14ec0010a8e 0x74c0ea8c0505e2 0xa7426984df0eda) (w 0x2fe43d787f90502 0x193403a826f0006 0x45409381db0c9e 0x156c05e8acb0aba)))) (q (q (q (w 0x756000812d0a8e 0x193c0ea8b011b21 0x156c08a812703b6 0x151c096855d1596) (w 0x11da096c001017a 0x9a42ae876b021a 0x22ec4a58c4906ea 0x151c096868d0d26)) (q (w 0x2660008099017a 0x140ac868b0711 0x36417887fc817b 0x15ac19d837104de) (w 0x364414281d1107a 0x20b405e87af02c2 0x17a42f18de3106e 0x38042fa8440817b))) (q (q (w 0x2bf42b5828709ae 0x2fe42a3800502b2 0x10ac05e844081b3 0x2b2c2ad842717f2) (w 0xc04c80010a8e 0x9bc1ee8dc0825b 0xa140e8833b06e2 0x20e43d781611b22)) (q (w 0x36409685f50bf6 0x156c2158427017a 0x2fe400185471596 0x28ca000c0990002) (w 0x21c205ec59b0126 0x30a44ec40d98036 0x1f1a096c0990002 0x44ec812d0bd6))))) (q (q (q (q (w 0x220a000c0030132 0x26ba001c2450476 0x4b63cb80998f2a 0x11a2063c69f018d) (w 0x231a0e8c4d709a6 0x75649f88d5048e 0x2b20edc7490461 0x294a056c01b002e)) (q (w 0xfc4164429d8482 0x2ec1aa8216855f 0x1c2452b40bb82d2 0x229c09188ea8563) (w 0xb6e08a87b6858f 0xaaa16fc6ff0699 0x5c06c42f38ffe 0x48c4a240d98022))) (q (q (w 0xb7c3b44309916a 0x22fc091894e85bf 0x229409488ac86ab 0x28435b4387959a) (w 0xe260f8876f013e 0xe2e39983f119c1 0x22ba1f1c69f0cad 0xb22216c12f026a)) (q (w 0x7c40f5809f036a 0x1c445b243c18782 0x1106097819e886b 0x72224c511045d) (w 0x1196008801b002e 0x16ca1c7c1b3071d 0x1b0437844678e8e 0xe3e0b2838e88e3)))) (q (q (q (w 0x1eda23bc4231bd1 0x1df2246c1110242 0x641c7448f8d8a 0x124636286ec871f) (w 0x1256472811d1189 0x125e46a811d1169 0x8c2250c42f0909 0x12de17e84a785ba)) (q (w 0x19d226dc5e1170d 0x1b7410a44df8c82 0x5940b489768acb 0xb2456380f08b5b) (w 0x57c2f689f481e3 0x6cc6ce835a8bbb 0x25622fbc3410266 0xf3c5b045fb8c32))) (q (q (w 0x17fe3d78de28bfb 0x1df2248c4790921 0xa2c33146058dfe 0x1a9470f46078d82) (w 0x19de0b288ce8c83 0x1a2e2e485cf0035 0x36d2349c5ed1a71 0xf2c46646b78df6)) (q (w 0x1c4617c877c8d83 0x1bb23a8c2f90d9d 0xdc23b5c6f309aa 0x942af47c5809e) (w 0x18842fd47c78302 0x171c2e680ac8bf7 0x173603881808b8f 0x1e2a3e5c6bb0a85)))))))) (q (q (q (q (q (w 0x21da36ec2170dba 0x13b424247cd82ca 0xdbc17a87748fd7 0x1fbe02b86ae8fdb) (w 0x18e23f8c72714bd 0x200e11687f38a22 0x18ba402c3ef15a9 0x1e8c4d345758aea)) (q (w 0x1f2e21987ca901f 0x26c240bc5110de1 0x1d84524879f0bd6 0xecc1ee81529037) (w 0xb5434b415385aa 0x239240fc381103b 0x48c50e48238252 0x209e1388cfa904b))) (q (q (w 0x15aa161c1610585 0x10cc2b5443d887a 0x14345bc456b8cde 0x194e13986529053) (w 0x368a417c22d15b5 0x102c23b483d845a 0x21165d08b1288ef 0x2b0a425c5eb13e9)) (q (w 0x213e2f58bf91c0a 0x213a428c12b04ed 0x213e4fa816102b2 0x174c4288959099e) (w 0xcd455c88e10b96 0x213a428c7990a8e 0x9cc19a83510256 0x2e605c82c8909f)))) (q (q (q (w 0x2a4053849d0432 0x6cc0db89590c46 0x24cc0f581f1036a 0x2a408683508153) (w 0x27d40a1884f099e 0x2404460856310a2 0x26c455c88e11456 0x42a38273066a)) (q (w 0xfec40d890b0f32 0x29243c783f7080a 0xdd44a887610f3e 0x26fc3cc80011182) (w 0x15a2054c7990002 0x1b0c35b43f782c2 0xc043c0877f0d8a 0x1ade288862e880b))) (q (q (w 0x3632427c08b0335 0x158c4fa814304ae 0x26c435b889f04a6 0x206c05488c10002) (w 0x1e643cf879d13c2 0x18433a40a98002 0x27845e089be8d6f 0x1e643b08a490f3a)) (q (w 0xdf2054c0010152 0x37cc0544851868e 0x212a054c7991036 0x5c437481b82aa) (w 0x2a2425c01b0022 0x1b5c68f40a98002 0x1f2e13f87ca8daf 0x38a157c3ef055d))))) (q (q (q (q (w 0x1f340cf43ef8a3e 0x2baa3e6ca8d19ee 0x1afc6a4485580e6 0x21ce03982a490b3) (w 0x29020b0c1610879 0x1854534443d8b1a 0x22260e5829c910f 0x2e9236bc67d0dad)) (q (w 0x2fe43e448e7881e 0x23f620589128f93 0x37823ddcbf90f75 0x10340a7491397f2) (w 0x3c61de80f0829f 0xb2206c5f31a31 0x1844121402d801e 0x2ee00980ba8487))) (q (q (w 0x38ea320c68d0c81 0x1a3c42c49358d1a 0x247e145891e90b3 0x36d2168c40b05a1) (w 0x239c57d495d9892 0x1cb41e78a6092cf 0x53e024814e92db 0x379a016c2530059)) (q (w 0x1644121499d875a 0x2ee25280ba8487 0xb421c7c12f071d 0x1a346a942d197ea) (w 0x277e210855e938f 0x27f620d84330905 0x285e1e781370561 0x28c6282807b1b99)))) (q (q (q (w 0x42376c2dd0dd9 0x11aa519c5270a36 0x13ca235c4691462 0xe7a279c6210db2) (w 0x6dc10941c18382 0x28d613883509463 0x232e455811d1195 0xefe39683bf0589)) (q (w 0x11aa1f7c0b707dd 0x4a446c446b88ee 0x292e09488d69483 0x20640f888451ab9) (w 0x1e6c1e785d10e5a 0x211625888fc8f37 0x61233bc1690ced 0xd844de4a538106))) (q (q (w 0x196c0734a57929e 0x298605b821694b3 0x29a616c82cd0de5 0x29de1d183a90ff9) (w 0x293a54dc337069d 0x5545878d770f96 0x155400d4ac38bd6 0x1bc435486248aab)) (q (w 0x20e467e85050de6 0xf0611c83c08c4b 0x1aa61ee82811555 0x116433c84f100cd) (w 0x2b3605780e288b3 0x1ed256dc7ff17c9 0x44e53b8113024a 0x92c33512f5))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991319),(1,88521356574736),(3,8523364151435908554902),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(22,6862968002277859770501),(23,544758906216522944908151144581),(24,846777897163235461),(26,972885833555320965),(29,9002857885867424759941),(31,14647012061239258005510),(32,9408947493957323702462),(43,1643872141999194156),(46,4381493223491685054086858595696774),(47,1035941177416278159),(50,9076770979996205637767),(58,68726054076475),(63,2271892347914856037619194541916176),(76,140202765844576),(84,2072663),(86,981897982156111924),(92,6862963503626974257287),(93,67103020661321796974485639),(94,68009493773190275196436625),(98,68726255394893),(99,6789217052029919043685),(101,981902380337037398),(102,1000293939306824141793743487026),(103,26390829391879),(104,88517128732696),(108,1135026966690889852),(114,62870636581021727692275848),(120,77075699505508196780597405),(121,88520954478620),(122,69825498669088),(123,10404368998033204142103),(125,140202094755926),(128,837758051981418645),(129,102266997989525),(131,9187550532977523703905),(137,262463237855265752723526688774),(146,6778486837),(150,17113677920),(160,534838459760142148136948793476),(162,17594266624019),(164,8389353532),(165,55528558632965),(167,3689691127350883926025),(169,314474250589888147270739992604),(174,563009329264042005),(176,47834259333127),(199,12950091770787864870978),(224,75565944255605904046964895),(227,103915996954751),(232,52232104517700),(234,88517128732700),(236,4612172435777533607964),(237,309522188201282710365987504156),(239,544759509646406076895413289100),(241,55531914469412),(242,1024107),(247,67405731857672160349945996),(257,69827377356839),(258,55528894382100),(259,515031419242265535929763594376),(262,99512312578073),(268,4503234731298638596562915014361230),(280,32038784983802034472189980),(282,53881573171238),(286,68010268680583500598075549),(289,69823768085953089964859545),(299,1220695),(300,1040449724912705683),(301,62128782958640),(302,222108194734179),(303,218259904036963),(315,454892702778163205),(316,10773389486384832880644),(318,11544076420),(321,846776246755074196),(326,56631426015279),(329,12819161239),(330,15436464295),(331,15436406918),(334,88520953937948),(341,224307217989731),(342,139100301541428),(343,1148522919883980959),(344,1112492474403037332),(345,6678505071188242497660),(346,1787965337627713540),(347,1806001728584532012),(350,20893137035271),(353,56630687973383),(354,1098981675722277045),(355,810734804546076693),(356,102266259734690),(360,123314603001751481291939888),(363,139654956302432),(365,15089733905814147612676),(367,68723503702052),(368,16979574880),(369,604180027954741832650679566484),(373,66800715545551981398753420),(377,32040297805993102333558828),(379,3355828239),(381,53331682893841),(384,69825297080351),(385,7047444454062500708488),(388,1008905282778824725),(389,1256540581128093700),(402,132503634845858),(405,436900845800652817),(408,123315119627687931564097602),(418,1148538315999994054),(420,29140078272532),(426,1080962876816883733),(427,846777897163456660),(432,59380406329364),(434,262474119626695511910847709250),(447,56631425687559),(451,98966516727829),(452,42041906573286160236045494129058283665),(453,9408965504507206557855),(455,67103500276667713489936531),(456,981888634763567250),(457,1130537659439448245),(458,2555846082063747991168796903096350),(460,563017031214342189),(461,9076897086833086128283),(462,75264709168100797142466713),(476,103915527094429),(478,851279847053607069),(479,139100771778741),(480,626464157218677831915835392145),(488,56631627423797),(492,59926403907592),(497,563012082606833700),(503,62569327476838052316414088),(507,51682885648391),(510,2150170653798360943369593620054020),(514,21103786607844569294944976898525265951),(516,80273342496835),(518,572019281592836113),(520,1013428127148531847),(521,887298196832829572),(522,896305396087570564),(523,950348591616016516),(524,124804368744580),(527,572024229798355023),(534,8264848494286016135264),(536,13691822212),(538,75566903486297736943493277),(542,1040455223679312073),(544,65288783381671362860073107),(547,12027664488512367419398),(548,713087618361816311629506379800),(549,12027736550504854511622),(556,609136323133350497794323972231),(558,1744450652739424340211057626759172),(559,1035941177416278150),(562,981897982155915292),(563,563001636575395866),(565,2292174755704676220730233264947206),(568,508963388110798895),(571,32039854985041848588976134),(572,69827176046639),(574,66498484090639526938181777),(576,7969961827575153287318),(579,123705259687960),(582,1842008533156143110),(583,572024230469156911),(584,572024230469533743),(586,1144000077460652053),(587,1008892088639291413),(588,15053020595190753755202),(590,923326993851793540),(592,65289669028073076425818245),(593,932334193106534532),(595,32947139568993738032529436),(596,986377388634980484),(597,6778667085),(598,119860593524899),(603,274855635860932423614562992156),(604,8892371098750474723463),(621,9408965512751395758175),(623,9076843046385531273315),(628,5152341173534668555026307715653782),(629,1144046262788087982),(633,77077544328550300773507217),(649,140200551743650),(650,105014904504479),(652,13745371897864),(670,572025878461669447),(672,1080987069898621072),(673,1071984270166769830),(679,55530907836452),(682,75566055071188231870718099),(683,40135395950617),(690,594283460661206683532781674650),(691,103915996954786),(693,609138438975003871652071751702),(698,807167736801559848777069166598),(699,69825297104934),(705,999917878962077846),(708,1013428127551529110),(716,977347096280104984),(726,9150301217023463555192),(727,307042983687519092713074475052),(728,8523368657784919367830),(735,7674552683927042113669),(737,8389287996),(739,9335065932723052249140),(742,328776518169952263),(748,138553499295900),(750,6510272543),(751,53332622417945),(763,56826302738945650591973523),(765,9408956492908697215096),(766,9334881263145278742681),(767,2150175607069896720337864199553028),(770,69826370846771),(771,62129319985199),(786,8032148673972105493696688813523002),(788,8389099579),(800,309519165997544756919495245870),(802,9187577554024458166456),(803,1884387),(809,59380406698037),(813,102266460979345),(814,4501505510174120886311),(820,62871116277438485686788232),(821,572024230469492830),(822,14462814841979846115358),(825,6778429460),(827,6641544022998964535348),(835,6778798085),(837,1013431426018943123),(841,53332152672281),(842,43985364631569),(843,37480611392548597035008028),(844,74357129229057799958372487),(845,539803519761609985081052635269),(852,8523259951),(855,13429734148748914294828),(856,13429788193594314162220),(857,307042076661112988414421516332),(858,138554573168812),(859,74357498236005667501695111),(860,138554371571884),(864,1139514621653581852),(871,13503521126143398363182),(872,13503584177088541343790),(873,13503584176538181550126),(875,9076883578784056991945),(878,42374213577184149730500987348122329238),(879,1144046262788145326),(883,40134322102294),(886,508967235126427693),(887,65894390187793823386845316),(904,572024227046481959),(907,134702322122872),(915,8389091357),(916,631419243840446821342454792354),(925,9187586561773535666329),(926,1144024264971427922),(935,57430913245237297223557265),(936,13503521126143398363175),(938,279250666902462485),(943,74357239914028594649227462),(945,3557064733),(947,132043848905071365188095059653344211550212),(949,62129655373872),(953,1121523315976626377),(954,38085074311364760144543774),(962,454903698095915033),(973,9335065910729732497556),(980,1751936540138848260),(981,139651399532626),(982,1769950938648330244),(983,1787965337157812228),(984,139651399532613),(985,1751958533056086060),(986,1823994134176776196),(987,1842008532686258180),(988,7748447747163028619411),(989,21761550277852453192908804),(990,55531914371117),(991,3350793),(992,1013429776953188487),(993,56826302716434799616319641),(994,39036823715847),(995,369308914816286725),(996,15717068780756244143063044),(997,1044962114592628775),(998,42207370364352980009606852471403217022),(1000,3252503),(1002,3350807),(1005,3318043),(1006,3350811),(1010,3318049),(1011,3350817),(1013,65289669037080275546398856),(1014,311992928758700117303125852182),(1015,277331515939669825596911108140),(1016,2535563670948496279326198797271069),(1017,62128916791313),(1018,1769972931565568044),(1019,14352044320389790793794),(1020,1783483730447679532),(1021,14499618272979467206722),(1022,1819512527466643500),(1023,1842030525603495980),(1025,62128916733969),(1026,77077212197062438848536726),(1027,2147688453),(1028,3350833),(1031,16710926432),(1033,3350845),(1034,9187518998432538239112),(1035,508967237542346769),(1036,72544293924463971663061140),(1037,69825498636313),(1038,37480611392548597034950684),(1039,37480611401557445557133340),(1040,8302025743298712903840),(1041,1144000075715223573),(1042,5838905369),(1043,314468808947937833145096880134),(1044,53331213451281),(1046,3252551),(1047,53327991848977),(1048,3318087),(1050,14794766178158820032578),(1051,14942340130748496445506),(1052,14610298737421724516418),(1053,75264118746180302954217619),(1054,53327991832593),(1055,62127776178221),(1056,59380540940324),(1058,30226134187202777844858884),(1059,8389435469),(1060,3911164650071085072388),(1061,981897982156275784),(1062,8389009453),(1063,60755311558114304230326407),(1064,136351858229301),(1065,3318111),(1066,508960089106333703),(1068,279808000370424893023302664236),(1069,3187055),(1070,8523227183),(1071,855787295642746929),(1073,80273342496875),(1076,80273342496868),(1079,900800198816596040),(1080,1134987379439861884),(1081,40135395950599),(1083,1143994578694602878),(1084,1080944183911415920),(1085,963850593599782998),(1086,1035908187637710950),(1087,684627416702812184),(1091,1148538315932745878),(1092,88521223381022),(1094,103915996954748),(1095,657604719426961424),(1101,26390695190545),(1108,58281029312565),(1111,1008886589873487968),(1118,572025879736934494),(1124,6913040437),(1125,89620667891733),(1127,810728206269186100),(1133,1080924390957080656),(1134,13745371906055),(1139,3911083585281550499844),(1142,2150158270771006118223683948429316),(1143,711649014467035166),(1150,30225949719762040749342724),(1155,6789194540628986273886),(1157,6778708041),(1158,309519165997544756919897989124),(1160,508967236401504301),(1161,15717068780757343856017412),(1163,6912622614),(1165,4094124070),(1167,6912614447),(1169,123707138736180),(1171,119860593524836),(1172,811028),(1174,14647106643978392584196),(1175,9371914347487110922366),(1178,279807395833728110513388732462),(1180,508962288800735305),(1183,88521222914078),(1190,120958427046041),(1196,1117012568181407864),(1198,2292162378722577750530310229311524),(1200,4026966036),(1201,745540),(1202,2048766033420227578026672261546020),(1203,2150183029571791852873319482179588),(1204,463924644199129120),(1205,15100510308),(1206,1139511872942481555),(1207,8855473082259450224692),(1209,508966136420106257),(1211,1116972980930379896),(1213,55529364168754),(1214,72845455265533977341075596),(1215,61964864639088881522802824),(1221,72846304040972138493558980),(1230,8389042205),(1238,67627347927078),(1245,10773348927598967717892),(1251,309519165997490710975187419142),(1257,1819512526996881452),(1259,64986551926768805078007944),(1261,76169742915970285777748092),(1263,55530840727572),(1270,463922444504809545),(1271,828761848849604741),(1272,69827377741886),(1273,69827377741855),(1274,6308945942),(1275,6383316631413488566420),(1276,8389492804),(1277,563012082606874660),(1278,8560262142083442729029),(1279,69825297276990),(1280,62129789599789),(1281,4026966041),(1282,1098977826827378841),(1283,56629546762262),(1284,109406776270856),(1285,69827377766431),(1286,21103644531929143014340069997037010948),(1287,37935701360645),(1288,572025879736934462),(1289,8254898198),(1290,69825297104918),(1291,9335164991572211376281),(1292,4161183766),(1293,572019281996005414),(1294,712724),(1295,9408839395470833500310),(1296,9408812373322977501337),(1297,8523849788),(1298,56826191963905616159858828),(1299,689133764974657566),(1300,1472713363241877508),(1301,8523538463),(1302,138555176222816),(1303,16711123040),(1304,67103463518288104782012566),(1305,1013429776953188485),(1306,29140413743109),(1307,7969822189595405762696),(1308,60480052568134),(1309,1121515614495309896),(1310,139654687867004),(1311,16711139452),(1312,1035913683047718933),(1313,88520954478622),(1314,977365238222078024),(1315,64987179143083960426365063),(1316,8456732792),(1317,85768618287125),(1318,9076811512392851906713),(1319,572017632124526614),(1320,8191327264457543041159),(1321,40134322102292),(1322,57429843203460139597349006),(1323,1080962874132496404),(1324,62871005538427247334113420),(1325,67101249760377172994998414),(1326,3557064724),(1327,262470492037476332793191841836),(1328,67103020796430335752716433),(1329,7933005284632488460420),(1330,977365239832690760),(1331,83571340443672),(1332,62127776047141),(1333,684615870421245976),(1334,963858841211764822),(1335,8302007728899599098006),(1336,69825297342526),(1337,972877035851686024),(1338,968358042658701342),(1340,17593863831559),(1341,68727664451613),(1342,68727060865084),(1343,563005485335814217),(1344,64987179116064012466552977),(1345,8302025728451950051468),(1346,65289410679057909309161617),(1347,4026966052),(1348,13221601412),(1349,2550308869),(1350,65289410679057909577621637),(1351,563012082606768181),(1352,562979093835186205),(1353,53331481927712),(1354,2271904730338006202848682145497134),(1355,8389271629),(1356,572019282331623472),(1357,32989308690452),(1358,314470321470415540720478142508),(1359,4612194984565687156772),(1360,3221397509),(1361,69825498636358),(1362,6644334612),(1363,55528894365734),(1364,1139531116677685405),(1365,4161183782),(1366,59380406575172),(1367,7248584772),(1368,7181320242),(1369,9372067495711286992949),(1370,8523849836),(1371,62128917299273),(1372,5503361053),(1373,59380406452277),(1374,14647012049694654365700),(1375,9408924972109151125670),(1376,12012994582),(1377,8560329651540653170713),(1378,62128917127200),(1379,1148555905367113890),(1380,508960090515308561),(1381,6778667081),(1382,62870046294216368882516103),(1383,963840147635183702),(1384,117653515968549),(1385,4160929812),(1386,67102393593621030745907350),(1387,12684599418),(1388,9408965508355497582782),(1389,277332120402588641210264829996),(1390,40136872591385),(1391,98960946012212),(1392,109963242938420),(1393,572024229395554366),(1394,68727664648261),(1395,12027664488512367419431),(1396,463922444504735782),(1397,508960089106333704),(1398,508960089106333721),(1399,3557064729),(1400,13422338053),(1401,8389165116),(1402,68727664943205),(1403,43985364631577),(1404,6778593300),(1406,5838782483),(1407,8389492756),(1408,8389492787),(1409,563009333827764284),(1410,139654687866992),(1411,55530706509894),(1412,56631627259952),(1413,7382818886),(1414,69826572509254),(1415,572010484829044761),(1416,55530236723225),(1418,1842008534095642628),(1419,900799097895395409),(1420,56629009834009),(1421,212949263467218831024366600196),(1422,67102393472023290916814995),(1423,69821538754585),(1424,103915996545052),(1425,55530236583961),(1426,1134975280717668377),(1427,138546787033125),(1428,47834259308569),(1430,68727664689229),(1431,138546787033113),(1433,117653515968537),(1434,14966071328),(1435,136903559979094),(1436,12818104342),(1437,3557081110),(1438,1080950780511256639),(1439,238708374114467845),(1440,55528894283784),(1441,66497856775239681491239059),(1442,62870636653085369849487502),(1444,68723503702036),(1445,69827377684511),(1446,69827377872990),(1447,6913015878),(1449,811076),(1451,66499000599473590939918484),(1452,7969822190145161576581),(1453,62129655373895),(1454,1134993975838171159),(1455,1144046262788169902),(1458,75564874335441879278280861),(1459,7969930299079226622021),(1460,846777897162416149),(1461,1220690),(1462,1022420481855627428),(1463,508946894630821896),(1464,1022418282630906004),(1465,8781690634858913120422),(1466,8302021240249378193558),(1467,8892371099301170454694),(1469,1144046256412147761),(1470,67102393539577835217404049),(1471,62871559003799854343397511),(1472,4685981958109867147281),(1473,60480052568102),(1474,9408852906269715611798),(1476,56631627399206),(1477,626471412470813050467133530206),(1478,1080947483116707864),(1479,1135039057157390385),(1481,6494006103054195196039),(1482,1080973871395962929),(1483,1787965338097541145),(1484,609136323133309965396133789758),(1485,69827377872958),(1486,139100301295668),(1487,138551887888453),(1488,1351821),(1489,68726725320740),(1491,4563640345),(1492,508960089106317320),(1494,277331515718200808123054522372),(1495,62128917159968),(1496,846777897162940484),(1497,8456732784),(1498,9076766473646993752159),(1500,2271899778577775274351287710793772),(1501,88521222373392),(1502,846777896827879487),(1503,74357461301979076928020630),(1504,69826572509285),(1505,77078171589914098054824056),(1506,69825498669118),(1507,123314603042287727034376258),(1508,572008835830136858),(1509,572018182081609791),(1510,2271899778577775274351287710793789),(1511,108312969494662),(1512,508967237811044429),(1513,34088216158233),(1514,9261373529272213880982),(1515,9150292209824074612856),(1516,8191327264457543114887),(1517,572019281996062790),(1518,7382818917),(1519,53332421115935),(1520,33853833920188962826453008),(1521,9335169515514481582200),(1523,69825296850969),(1524,62871559003799854209179781),(1525,1783483730447704081),(1526,69825297096763),(1527,972895730300797023),(1528,17594266656793),(1529,6778740809),(1530,7584178224),(1531,631423777755100336306609701014),(1532,67),(1533,2150187984959095415146879673450502),(1534,7932901679850289528979),(1535,968373436358566035),(1536,33539064479766),(1537,5503164441),(1539,64987548235618360952504452),(1540,11879620740),(1541,7315496980),(1543,55530236723208),(1544,972895730300346391),(1545,136355616112760),(1546,56631627382820),(1547,123314603042287727034253344),(1548,563012082607079492),(1549,6913040454),(1550,69826371133471),(1552,4160954387),(1553,972895723387936791),(1554,9150589481488032718968),(1557,5132053810960900509428407213998160),(1558,6510207008),(1559,55530706509849),(1560,14647264289761727758386),(1563,8523395679932775022793),(1564,7181475908),(1565,16912310332),(1567,65288783476248604302254213),(1568,14905473675745324285998),(1569,65289927187903518518485139),(1570,27491079208969),(1571,68727060865060),(1572,7181475876),(1573,26390829408273),(1575,2064491),(1576,136355616096376),(1577,3288719382),(1578,69826370846779),(1579,9298163434072474353694),(1580,27491079413798),(1581,53331213156369),(1582,68726255132717),(1583,12818202662),(1584,628941852198629024707126280264),(1586,59380540940356),(1587,1144031963700273247),(1588,27490341085209),(1590,9408924972110828986569),(1591,572024229395554336),(1592,124801348304932),(1593,56628204453895),(1594,2147688455),(1595,33538124857380),(1596,9408884439712303276198),(1597,68727664681037),(1598,69827377897573),(1599,17614360195764927892965315670062546948),(1600,6913040463),(1601,999917878961684551),(1602,114905475432480),(1603,72846304000439192561197192),(1604,9150670547930928717944),(1605,7674638256168252850309),(1606,9372080983420290474079),(1607,122408425186410819356295234),(1608,119688342092277903713206338),(1609,8228216240753963761694),(1610,906210194089666827543604756526),(1611,563012082606932016),(1612,53331481591825),(1613,1098981675520925859),(1614,9261364504478491115668),(1615,69827377405981),(1616,508960090515644448),(1617,14462706768234515324934),(1618,9076798001593969074199),(1619,846777897162940489),(1620,828761845627920452),(1621,68727060865092),(1622,1080983771162443888),(1623,1319612968828518444),(1624,77078097884011393944461510),(1625,8389492827),(1626,66195625320336024197562508),(1627,8523395679932774949014),(1628,8560262138234951237764),(1629,9076843046387410583686),(1630,8560262142083443769477),(1631,8560262142083645120710),(1632,12684599404),(1633,7969916788280344584325),(1634,69823657410009289765077124),(1635,69825498185759),(1636,65289669023569476798521479),(1637,6778200069),(1638,631423777164660361275428536358),(1639,981886983952621719),(1640,495455339551694897),(1641,515044718053547161499015979150),(1642,572019282331623504),(1643,549707643026093256057979797638),(1644,563012083211083824),(1645,65289410679069454651039877),(1646,1035941177416278153),(1649,65288783381671362860032133),(1650,508966138030718993),(1651,63778253305456582278062212),(1652,711654512695975969),(1653,65288783381672462371586183),(1654,7969822189595405721735),(1655,508963389319012425),(1656,572019281996005438),(1657,65289927187891973176565895),(1658,6308945951),(1659,7969822190145161560199),(1660,8523595835),(1662,1783487581959700529),(1663,53332153073695),(1664,6493974569610265034833),(1665,9076766467046702309459),(1667,55530236387353),(1668,5503361049),(1669,572019281391935567),(1671,90718098784357),(1672,6376087572),(1674,238708374383042582),(1675,436878302859436054),(1676,508960090515300369),(1677,53332622434333),(1678,53332152672285),(1680,4462669916623847844076646281920645),(1681,1080973868241920017),(1682,8523368657784919343254),(1683,7969822189595405762708),(1684,1121499673456427141),(1685,9076770979996205965462),(1686,8302007711854148894868),(1687,65289410566464070132859025),(1688,9187325324955051303060),(1689,1121499673456427156),(1690,68723436593188),(1691,9187451412548800397460),(1692,53332622434329),(1693,8191327264457341788313),(1694,67076786634805),(1695,69822545387545),(1696,9076798002144061571207),(1697,12550709380),(1699,74357129229057803179778183),(1701,508960090515251217),(1702,972861642219094152),(1704,7674638252319962153096),(1706,68010268698602297154412704),(1707,968373436022988947),(1708,1112492474403037348),(1709,65289669010057028514816133),(1711,9187586568371679461557),(1712,72845344589573134576918664),(1713,534855084371945943980223701127),(1714,40135395934233),(1715,9076798003793396162710),(1716,65289410679057909309161607),(1718,13503584177088541343783),(1719,1121528264651235502),(1720,9371954918370355814558),(1721,75564874335441879278280851),(1722,76473560916982665657426068),(1723,51682885287958),(1724,1144046262788145329),(1726,62870046285209169761992837),(1728,314468809833471633322033012780),(1729,1842008535035191302),(1730,12684615805),(1733,436900846270406673),(1734,5030592243527534587363922174705809),(1735,68723033915437),(1738,56630687899670),(1740,62127776063527),(1743,68727060865077),(1744,2515298598550835422096582739853378),(1746,9002961468658854166676),(1747,84023517582448072386084882),(1748,9261373532570816012438),(1749,999917878961578119),(1750,490936345016475718),(1751,508960090515283985),(1752,8523409190731656716435),(1753,68726724976693),(1755,572025879535558743),(1756,828761845627920457),(1757,434181),(1758,69826370846742),(1761,262463237744553761983627837444),(1762,9298059812248247607377),(1763,262470492037476332792856092678),(1764,508967237542551600),(1765,1008926177124515936),(1766,262470492037476332790507159556),(1767,9335047910074916995096),(1768,60480052051990),(1769,7382818838),(1770,69825901010991),(1772,7969898762884168753285),(1773,572024230469533775),(1777,119687567288493311217205314),(1782,67707889606689056719814681),(1784,712772),(1785,6308945945),(1790,55528894365704),(1793,65289410679057359553347719),(1796,572025878663061577),(1797,6912606216),(1799,7969822190145161552008),(1800,6912720949),(1801,9076901588234025877654),(1802,21104030036374498170841165133007650847),(1803,139625333820366856),(1804,29138736037896),(1806,2150173129678439523142843855552528),(1808,59380540940341),(1809,68727664943181),(1810,69821538754582),(1811,69825900830742),(1813,68727060865044),(1814,563012082741321781),(1815,69827377856572),(1816,4686036006804967399511),(1818,572019281593294921),(1820,137701224551912842146740819899555927683756802554839084),(1822,65288783381669163635449991),(1823,262463237744553761984097738756),(1824,17593863929875),(1825,53331682861073),(1827,98530627489892761056911366),(1829,572019280452378672),(1831,43985364615193),(1832,34637837885448),(1833,6778429465),(1834,262463237744553761985037221892)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755172 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x245a53bc37b1189 0x14344c34917866a 0x55448b4afb9132 0x20be0aa882e9627) (w 0x2cae15c82bb07e5 0xdba598c511112d 0x2ca60aa8b290e0a 0x10ec5944b47850e)) (q (w 0x20444a4b51850e 0x2d86256841696ab 0x297a5b1c3d70ff9 0x21c4674b7985f2) (w 0x39c1738cd2970f 0xc9e19382c885cf 0x1212360c3c70d81 0x1bf44f64b918126))) (q (q (w 0xa1c50d4ba58cd6 0x2ede64d89089757 0x1a6a5f2c6bd1ba5 0x21c0cd4c058a56) (w 0x1ec2128ba8981b 0x307e283862e884b 0x309e3bd82fd0d9d 0x30a61e9833f0e9d)) (q (w 0x24b259cc27f1671 0x1a3c46d415982b2 0x1c6c33c48db8d1a 0x14742948010925b) (w 0x226e18f889a9867 0x101261ac4af1071 0x1084655440594e2 0x18ec2dd85d494e3)))) (q (q (q (w 0x3ac0f881e70976 0x183c2c68580987b 0x194e32989b8989b 0x236e4e8850b11b5) (w 0x198a0f1c27303c5 0x30e2631c6910d1e 0x1c3c2c04c398842 0x326e65e841298d7)) (q (w 0x19ba669c12302fd 0xa0472a4cdf8cfe 0x6a60d4838c99c3 0x33ee67082b506dd) (w 0x341619a810f023e 0x2d9221ac70b0869 0x279a686c7130e32 0x344e48080a91696))) (q (q (w 0xa9a68fc0a91285 0x9cc0418b4105de 0x352603e8e169a8b 0x19e26a7c0a90195) (w 0x1cdc2c08d538e42 0x35ae33989be9abb 0x31aa6bdc7210b01 0x1cd46264c6b8e12)) (q (w 0x35fe0a18be4989b 0x16c42c0861102e5 0x2f526c3c58d0e6e 0x2c0b94bd58e26) (w 0x161c2de86269b13 0x1b0c3c045bd8b06 0x1d4c2ea4d918bde 0x111459447538eb2))))) (q (q (q (q (w 0x1144244445851e 0x1d66665817f030a 0x2ca644580931281 0xeee3ab83bb1ae5) (w 0x1146b9c02511cd 0x5fc0c285610aba 0x1c6439285809b27 0x105420b85809b2f)) (q (w 0x1db40ed87649b37 0x367630e821283b7 0x2e925e8c50717a1 0x1d1c3204ba58bd6) (w 0x277a6d1c7270ed2 0x19d20f1c1e30e02 0x1cdc228826304ce 0x19464d4db59232))) (q (q (w 0x1cdc12c85950906 0x1724256406588a2 0x20ac11a87f4895b 0x4f2223c44711ce) (w 0xd641af81cb06ea 0x24dc44681ab0e5a 0x1ff43ed87650b66 0xf7c3bc8d810c9e)) (q (w 0xa8c37f87050676 0xdfc024836f06e2 0x22a44848447000a 0x243c15f826104ca) (w 0x10ac21384611256 0x320400c800f0002 0xa1c33186cb1712 0xb4c15040058c86)))) (q (q (q (w 0x1409ec26f1082 0xcec3fa4005850e 0x1b441bf886b06de 0x2c6a368c001088e) (w 0xdc41b5804901f2 0xa1c48f828d1c16 0x1e3c57a893681f3 0x1b441bf836f0dfe)) (q (w 0x24ac48780f9088e 0x5400c88770002 0x2e246408643001e 0x1407ccbdd050e) (w 0x16215842708c2 0x111e133826316e5 0x180a256c5cf0959 0x1144223418f831e))) (q (q (w 0x247e2e78d548da3 0xcd408b812b08b9 0x13b42788bf688bb 0xfa58dc2170e6a) (w 0x10fc333403f822e 0x152c2ae4b73851e 0x15241468a5e97ef 0x326e495890f0e02)) (q (w 0x355649588a91241 0x160c66b84ed0421 0x18bc0fe863899af 0x370622f858a9b7f) (w 0x246222fc4e108bd 0x1e9443c4dd78002 0x282c508891d1bbb 0x22ac0008a2707be)))))) (q (q (q (q (q (w 0x377e00c8015001e 0x223c705831f1bb9 0x9540d180690126 0xdd4000887b0b2a) (w 0x22ac00a8019001e 0x158400288689bbb 0x67c55a810d05ba 0x282c4748a230482)) (q (w 0x377c2ca8ddd123a 0x3c1ba800110f6 0x24244558019002a 0x37766dc8920800b) (w 0xdd4002886f1212 0x5400788ab1212 0xe842e140058032 0xdd46ee4ddf8aba))) (q (q (w 0x377649b89091156 0x377a6f0c5c30ab9 0x9941ae8bb7021a 0x3e26efc90904c2) (w 0x2bcc3b6842b0d5a 0x6443488470742 0xdca07cc015001e 0xa3c0ad83af1936)) (q (w 0x239c38285c30e4e 0x4dc215855d003a 0x3e41ab8bb1021a 0x288443488ef108e) (w 0x16544958ddf0e1e 0x1443b8ddd122a 0xdd4000887b126e 0x3c1308d551212)))) (q (q (q (w 0x1645580150032 0x24241e3872d176d 0x1e4c0e3893a81f3 0x14499872b176e) (w 0x3554484837501f2 0x2482002c8ab057e 0x21a2002c0051902 0x1b2458541c79216)) (q (w 0x32065138582976f 0x315264dc3ad151d 0xf7449a4c5587ae 0x35563be86eb07ae) (w 0x152c49c80211b99 0x24ac4878acb15f2 0x12455b81d112c6 0x21a4210846f160e))) (q (q (w 0x142c00a800f0032 0x107435289f8921f 0x19d46b786709257 0x14492867f0e5e) (w 0x27e615f826704c6 0x35be49d8bc11241 0x48c4658d751211 0x5d41308265021a)) (q (w 0x198c57386609197 0x232c396890895cf 0x1e3c6b748cb8246 0x83433988ce9adf) (w 0x6405488691196 0x3e2465c015001e 0x32026bac90906ea 0x24ec36f8c1d09de))))) (q (q (q (q (w 0x232c45585950f1e 0x249422886d10d76 0x1b84054887b1ade 0x3c4878915057e) (w 0x233a15fc0150032 0x9841d082831b3e 0x21a408682bf126e 0x5400780191156)) (q (w 0x24241ba80c689df 0x22ac43484ef151e 0x24dc00a8019001e 0x832277c10d057e) (w 0x3c4bb84ef0002 0x48c48480150032 0x38ac49044ef89de 0xafe15f893709de))) (q (q (w 0x9943958cc106b1 0x3e2132c37704c2 0x21a207cc34706ee 0x3c00c89370d3e) (w 0xcd413b44ef802a 0x233c729892084ef 0x54007801901f2 0x19fc4128db481f3)) (q (w 0x9944678e21124a 0x3e449b84ef10d2 0x245400a800f0032 0x1b844fc82bf121e) (w 0x3e64878915057e 0x3782132c3df1c21 0x1e5c49d42bf823a 0x3e448e869f156a)))) (q (q (q (w 0x1b462288d8689df 0x21a2455c69f1601 0x54007801909de 0x13bc3cf893689df) (w 0x160207cc0f9123a 0x21f2277c7310b1e 0x1aec35e827f0cf2 0x162c0a18dbd06e2)) (q (w 0x3e420b84150832 0x16440b58a6e8b1f 0x12142f08c849197 0x2f7c60b490f8b02) (w 0x33c46088dbc923b 0x2adc43749f98d7a 0x128c2c885951b96 0x178407c849d0952))) (q (q (w 0x158c1ef8a2694df 0x1cdc5d5887c9823 0x105c20a8587182f 0x17845378c1101f2) (w 0x249e6aa892694df 0x2adc3bb85e50bde 0x21bc43e850b0d7a 0x16442ca87371b96)) (q (w 0x304453785830b16 0x128c20b84150812 0x29be07c849d0952 0x1024437850b124d) (w 0x3e424e84a30952 0x17bc2f2887d0d7a 0x12d45a98ae6924f 0xb4c3fe8d811062))))))) (q (q (q (q (q (q (w 0xf741eb86eb0de2 0xf1468648318d7a 0xb2c46784650592 0x364c52f8123023a) (w 0x2d441885070c5a 0x200c4478245042e 0x128c2b1840910c6 0xf4c07c849d0952)) (q (w 0x15e42f083df11de 0x11842f785e510fa 0xf5c1ee8777124e 0x1196537887f0e6e) (w 0x63c4b184631615 0x1024431850509f2 0x4843da44638ac6 0x33bc301462d8222))) (q (q (w 0x214c3168d111252 0x1bac37882d30ffa 0x16344378b7308c6 0x102443184651b96) (w 0x127425484a30ac6 0x21fc1ee83d701f2 0x1cdc43e86bd14de 0x35fc2c1446387be)) (q (w 0x118c2f080f9082a 0x118e60b873710fa 0x20c7278a0f0569 0xb4c3fc8be5050e) (w 0x1af42858dc90dd6 0x214e6bf858a88cb 0x19d4337830d0dbd 0x184427786888cdf)))) (q (q (q (w 0x2c8c43744ef9b0e 0x33f2493c4190ee6 0x19cc150831d1a0a 0x372c10688cf04e6) (w 0xf5c1ef88ef09de 0x1274254840910c6 0x29bc43f8563082e 0x1dc4231866f10d2)) (q (w 0x106407c84150946 0x101a204c27f0dc2 0x226c08d83a10006 0xdf4139867312f6) (w 0x102433c8d7907a6 0x1dc42318869068e 0x106407c84150946 0x29bc43f83350dc2))) (q (q (w 0x21fc49383df11de 0x37b2204c86914de 0x832277c5630f46 0x102446789278ac6) (w 0x1a22507ca6f10fe 0x13bc5078dcb0da2 0x1b843378409119e 0x128c20b84150832)) (q (w 0x1dc407c849d0952 0x10262318a6f10fe 0x2b9a277c5e11699 0x214a507c839105a) (w 0x3e42318417082a 0x2f92231c40910fa 0x118c2f08a1b06d2 0x38621b4c40910fa))))) (q (q (q (q (w 0x1cdc2c744098106 0x1df42f086bd10fa 0x21f2231c3690efe 0x163c39b836b050e) (w 0x118c37f83690bc2 0x19e413f857688c7 0x1e0443e86bb0e6e 0x105420c846319e2)) (q (w 0x334a1b4c0f906d2 0x16545c844638446 0x142c288884b111e 0x105420984a909ea) (w 0x163e07c849d0946 0x163c425c5e10c5d 0xda443b860f1b96 0x3e4254849d0946))) (q (q (w 0x60c034890e8b1f 0x21fa429c5870286 0x372c477858f1a72 0x128c2f0860f0c3e) (w 0x21dc07c849d0952 0x1084557458f86d2 0x1a7c3c78870921f 0x3134537c86f121e)) (q (w 0x21dc07c8417082a 0x8344674b5386d2 0x311c57f876d0696 0x372c3c788710d3e) (w 0x128c2b1887f16a6 0x21dc07c849d0952 0x29ba5a9c86906d2 0x16044348b530b2a)))) (q (q (q (w 0x3e420b84150b1e 0xda61b488770e6a 0x128c1b480010195 0x32e07c84a9093a) (w 0x1bca2c7cd4f10e1 0xd82537c511063e 0x109c42c43618d3e 0x32c3c9895896a7)) (q (w 0x3e424e84a30952 0x32c63e88768197 0x12a41b4858f10d2 0x32e07c849d0946) (w 0xda6098813910f5 0x128e046808710f5 0x32a2c7c10f0f59 0x6c5c8ccad0022))) (q (q (w 0x2b32293c5270f82 0x113c65f47c18112 0x153c2ad4acd8cfe 0x3ac27380e08a9f) (w 0x185c6b34c11849e 0x1ade35b8cba982f 0x1d7e39b84570ebd 0x70253cc07114f1)) (q (w 0x4140f341c18eba 0x16ec0e440ff81fe 0x1d761d28ce08393 0x2a1c6c7810f023e) (w 0x320619a836f14ba 0x1db20edc15d03b5 0xe3a642c3af0d4e 0x1fb41b6438f846e)))))) (q (q (q (q (q (w 0x316e1158c5a8fdb 0x1cea660c6091acd 0x11444c54cd38b2e 0x2a5e54b86389317) (w 0x14fa686c5eb0c65 0x11340084d3989c6 0x139456646ef8dde 0x19be66f866f0936)) (q (w 0x16d427184bb0159 0x127c2e78d208b6b 0x348609a819c959b 0x35560b68167119d) (w 0x24428f87eb0b7d 0x1fae0b588ea8b7f 0x19aa6b7c79912a5 0x20b43fd8c910e96))) (q (q (w 0x25a45074d799056 0x9bc4ae4969975e 0x5c40b78d9a941f 0x1cc2254d7f998a) (w 0x361e2858b071752 0x1486290852d0159 0x1a8c54c82cd1081 0x2a6657a89468a5b)) (q (w 0x10cc2288bdb1291 0x377619d8ce09b9b 0x251a6efc79312a1 0xc7c6254de58d3e) (w 0x2a663a28a989897 0x379e1eb83dd0461 0x253a6f4c7a112a1 0x35bc3a28de915ea)))) (q (q (q (w 0x251c6ef895512a2 0x41c38687409bbf 0x35e457341078e5e 0x35e60db821495cf) (w 0x1bca6f4c22d1115 0x1de43754deb863a 0x37be0008dde9bdb 0x221a6fac7971289)) (q (w 0x13fc3174df78866 0xd0e1a1810a9bf3 0x250a6fdc5f10931 0x11d422f4dff8002) (w 0x4c0068cc50b06 0x6fc0d985da9c03 0x21c46786770422 0x16d406d808d01be))) (q (q (w 0x28242c540db8976 0x17540dd810b0e32 0x154c70081970bb2 0x23ac67f89431aaa) (w 0x23404380db119e 0x12ec2da84f51212 0x36e4a2894100d2 0x15142ca8ae10ab5)) (q (w 0x16d40b5858b0b06 0x37e2f988eb09c2 0x11dc23687790f89 0x1074088817d1b42) (w 0x15142ad855d1596 0x169c2c185810286 0x1e7428f894f1282 0x37c456822d1116))))) (q (q (q (q (w 0x1ce42da894b127a 0x179427084cf0ec2 0x18bc31c878f12aa 0x18ba06fc94509ea) (w 0x165469d41bb8be6 0x8b411288ad11d6 0x19de44586390bb7 0x13d428d851f128a)) (q (w 0x1f162708d1f0b6a 0x1454070802d170d 0x175c1cb81b303c2 0x24240b58211042e) (w 0x129468f84bb0b6a 0x2174232402d89ce 0x1bc418a802d115a 0x253c2a0896f18aa))) (q (q (w 0x24f439b89490f3a 0x1f144a084f51296 0x37c10d8d1f0c56 0x13d431c878f12aa) (w 0x5fa016cd1f0c56 0x222c4568143044e 0x232c2c188cd070e 0x251431d85d10a46)) (q (w 0x347c27085b5005a 0x251427a81ba805b 0x23aa06fc2ad0f3e 0x14e2016c0df005a) (w 0x37e2c185950f3a 0x25040ddcadf08d1 0x2c2a0f0c43309ea 0x114429a894912de)))) (q (q (q (w 0x255406f843303c2 0x23ac445816b0f1e 0x13d431c821f0456 0x172c4668d1f0b6a) (w 0x171c4a284bb015a 0x8a431c40df805a 0x251446680df115a 0xb405685c70b96)) (q (w 0x18e2016c4bb09ea 0x10f405640df89ea 0xdf420341e18a36 0xe2c10a83b901ba) (w 0x376127890907da 0x1ce406e8a9912a9 0x16542dd85b912a6 0x16d422885b70b02))) (q (q (w 0x129429f85d90e6e 0x250c0f0802d0baa 0x23ac25d894f0002 0x165445686390446) (w 0x25142ea85b70b02 0x250c39b81e108a2 0x12ec2da84f50002 0x12942ea40dd805a)) (q (w 0xdba1bec53903c3 0xe5e382854b19c2 0x1cdc2c084330375 0x2b42db80011286) (w 0x250425d85b509ea 0x251a0ddc63b01ba 0xa9c5b786f30c9e 0x222c4a7831f0102)))))))) (q (q (q (q (q (q (q (w 0x250427a81bb0a46 0xb425d837d01ba 0x10cc34a40dd81ba 0x44a187370b02) (w 0x14844a0888b0b6e 0x13d431d85310a6e 0x25520ddc0dd0b6a 0x23ac50584658f2a)) (q (w 0x2bdc45644e182d6 0x359c2c0843309c2 0x12a2270c9410e6e 0x35c0f3812f026a) (w 0x5ac2c5821108b6 0xe8431785f311d6 0x16ec39b89091446 0x16dc27085a70492))) (q (q (w 0x16d44a980dd128a 0x129429d873909ea 0xb42ec84bb0baa 0x129606e84650376) (w 0x129429a84510ced 0x251406e85b509ea 0x335206ecdff0376 0x25241a289551bca)) (q (w 0x306c4a341bb929e 0x13861128638894b 0x14d4298888b128a 0x10cc25244e789ea) (w 0x148606e84a59292 0x13d428d81bb0159 0x5ac47584e70976 0x16d42ca85210b06)))) (q (q (q (w 0x6ee016895301ba 0x222c1a2851f0159 0x18e4505822512aa 0x5ac47581bb128a) (w 0x13d42ca85210b06 0xb44a984bb0b6a 0x28442f788308377 0xfb42b2878a89cf)) (q (w 0x139c4aa45218e6a 0x16a42dc85bb0a42 0x222c475851f015a 0x18bc401821b0446) (w 0x13d44a5893d0c72 0x11842b184bb0b6a 0x254c4a781bb115a 0x139e06e8949005a))) (q (q (w 0x2164330814f0309 0x152c3b28af50d4a 0x15742b086fd0e02 0xe1c3938c85044e) (w 0x222c2d485c9119a 0x251428d8533015a 0x12ec49e894f09ce 0x3744a4802d12a6)) (q (w 0x25120a7c1bb115a 0x14d4298888b1c86 0x13d40dd88ad029e 0x18c0578210829f) (w 0x434569406388be 0xe8416e81e71bce 0x12a45118ab50136 0x50c0b7817112aa))))) (q (q (q (q (w 0x169c0318583068a 0x23ac29280ad0b76 0x8b411188cd1116 0x24244a581750452) (w 0x53c39c84bb0b6a 0x37431c821b0c56 0x6ee27a802d12a6 0x1fec086841d0ac1)) (q (w 0x35c2f783b9187a 0x84c2c18955061e 0x18c3f0888714b6 0x24f4475822f02d6) (w 0x3742da89091296 0x36c061821b1282 0x53c456862b005a 0x18e0e585bb0b52))) (q (q (w 0x2b403185f308c9 0x18e19784bb0a4a 0x18c315802d0bb1 0x6ec27a86390c5e) (w 0x18c0f0853a80c7 0x53c01684bb0c56 0x18c31e894480c7 0x12ec31e837c80c7)) (q (w 0x37fc016814f00c6 0x165c0b58d66805b 0xb46ef40638e62 0x17cc3f5858281af) (w 0xa1c2bb40db8bc2 0x1ac4366805681bb 0x9bc52f40578b5e 0x1b0c49a8651084e)))) (q (q (q (w 0x252c49e84050d8a 0x1d2c37d878119f2 0x15da0a7c3df0efe 0x1fec43580dd0ea2) (w 0x18bc4a5893d09aa 0xf7c3bf874b0f02 0x262c06e89488377 0x2b840dd89450b1a)) (q (w 0x27cc4a98d1f07be 0x37620d814f129e 0x194432a82d900ad 0x33e44a5893d01ba) (w 0x1dfc3a586fb0f02 0x12ac0a789f307be 0x31ca02bc3df13fe 0x187405640dd86fe))) (q (q (w 0x2d4173414f8c2e 0x286a0ddc323048a 0xa1c6e8814317de 0x22c24242279a3e) (w 0xc3e5e7848885cf 0x339a1bec3870ab9 0x2dac0ce445f8122 0x1514484845f08cb)) (q (w 0x12a610d8d1f0aa6 0x14ac66187c1082d 0x37342c1814f0142 0x23ac445878f12aa) (w 0x8a4111822d119a 0x251c48484a9115a 0x12a610d8d1f0aa6 0x6d409f865b17d1)))))) (q (q (q (q (q (w 0x174c29581ed0712 0x196c5a2413f8142 0x84410b81b50a2a 0x4fc056851f016e) (w 0x222c46686c111d6 0x22b42ed82290446 0x12a42ca85710ade 0x1c3c38e86e11212)) (q (w 0x86c68f85510aa6 0x23c04d83ee8423 0x5c409f80cb015a 0x88c46686c111d6) (w 0x1b8448488ad0452 0x15442a9870f0e3a 0x15ec2ed888b0436 0x88e68f82110afa))) (q (q (w 0x23342df841b0ab5 0x23ac661821f015a 0x222c111816b1aaa 0x15cc2be857b0bb6) (w 0x347c2a885450422 0x1a6c2018a8c8423 0x92c28f84850862 0xfbe3f9888a8447)) (q (w 0x154405686ef0446 0x154c22f85950422 0x1212111c9091a3e 0x130c25e8135180e) (w 0x88c2e9876f1032 0x1c7437083cb0496 0x154c22f85950e1e 0x502111c9091a3e)))) (q (q (q (w 0x6920a0c5531aaa 0xe401e80eb0806 0x13d428884851116 0x504232857d0c72) (w 0x117c2ca82110a8a 0x347c11189090aa6 0xe412983ee8073 0x15141be40398422)) (q (w 0x1a46be80ca807b 0x1ebc05b81830086 0x17cc64888eb056a 0x2b4156894b127a) (w 0x43408883890ba6 0x15746658633049e 0x13d428885071116 0x151438e86e10c72))) (q (q (w 0xf2c45685510aa6 0x1c3c1088039007a 0xe65ce8d1f128e 0x25a201ec5f317cd) (w 0x17bc317414181ea 0x214a111c4fd0423 0xe262178cc31bd2 0x25542f98057128d)) (q (w 0x15e3cf89450f1e 0x25544a38dcd1a3d 0x25bc11343ef8f1e 0x347c0b585b11292) (w 0x1e3c4aa80390dc2 0x89e1f7805711d6 0x13f41e585d31855 0x190c37e8ae706fa))))) (q (q (q (q (w 0x25244b7866b095e 0x16c42f0814f0e12 0x252c49e85830b0e 0x1b842308d1f0ac6) (w 0xfbc02b88eb0072 0x251c3cf8945044e 0x3f21bec78f12aa 0x342c3ed862d035e)) (q (w 0x8a463f84930bde 0x13c1b18ae70ffa 0x2f4462a81410c0e 0x2f6c2968dd113f2) (w 0x24f44a4896f0c86 0x1b8423085631296 0x251c3cf894507de 0x22b40a1878f12aa))) (q (q (w 0x5bc065801f044e 0x15c475837d02e2 0xe240a740fd9a3e 0x32c07e87370b02) (w 0x347c1be817102de 0xfbc02b88eb0072 0x1e7c4a28227115a 0x2b9c2f78baa80af)) (q (w 0x1e3c4aa896f17a2 0x11842b1894b127a 0x25243218d1f0dc2 0x3f64a3879f128a) (w 0xab20a0c49b1ae1 0x22b43cf8945007a 0x6be68f80570b2a 0x7b410481b514b1)))) (q (q (q (w 0x2cd44a241ed8142 0x174c0f642278f3e 0x89c11488cd0d82 0x352c44582450a56) (w 0x22b448485e1029e 0x1e7c4a28d1f0b2a 0x2dc056414f80ae 0x6d421a8215027e)) (q (w 0xca432d85150eae 0x162c0b786e11212 0xe407e8737029e 0x8b444586c10436) (w 0x251411488cd1552 0x15c2ca88ad0f3e 0x2b60d788eb1a3e 0x2aa40568c0517d1))) (q (q (w 0x8a411688cd1116 0x22b43cf89450436 0x5bc06580570b2a 0x1cdc0a7858b02e2) (w 0x6bc475803901fa 0xb410340ad9a3e 0xb604d81f103ce 0x2b2403585ef11d9)) (q (w 0x1b0411d802d1116 0x1a4086811d070e 0x2ebc07a818302fe 0x5bc065801f015a) (w 0x53c2c5814302e2 0x6bc475878f12aa 0x251401c894b127a 0x15c2ca88ad0f3e))))))) (q (q (q (q (q (q (w 0x254468f80fd0e6e 0x3f422887611ade 0x152c6d3402d9a3e 0x165406d40398e0a) (w 0xb43ce894e80af 0x1ae20e855a805b 0x2b62f784f70c5d 0x112a06dcc270efd)) (q (w 0x3f6234846f0092 0xe043b284b71699 0x4fe3a289f11446 0x34920a7c4770ab5) (w 0xb5432b41af88b6 0x18cc114813e83db 0xdc419d8b78840f 0x17946c08b9b06da))) (q (q (w 0x32443194227840e 0x6fe0df8bfc855b 0x93400681351599 0x234409b88b086fb) (w 0x2ab44ef43899282 0x163a1f7c4210d3e 0x11441874435823e 0x28da187c59504b2)) (q (w 0x11ec66e446582d6 0x297223dcd2b0b0e 0x124e59f811f0046 0x21e2254c52b0f81) (w 0x3e449844ab8196 0x139e3ad8728896f 0x1486099813b0955 0x119a291cdff12a1)))) (q (q (q (w 0x19f4244452d8a92 0x14de20a84130956 0x188a253c381094d 0x303229dc49b093e) (w 0xcbc6a8453f82d2 0x1a404084f5111e 0x3042108c0f08d2 0x31b42198457122a)) (q (w 0x249449086d5088e 0x3c00c887f000a 0x3e44988267002a 0x24842198b108a83) (w 0x3e449886d5088e 0x159658c8924888f 0x31b42b24447888e 0xf4c2a0844710de))) (q (q (w 0x54007801907d6 0x24c41f688e904ce 0x3e62898dd701f2 0x99e5c48d6d1471) (w 0x111e55a84b31b59 0x27c42a0c2fd1699 0x15be0da82148acb 0x18a2b8c73119a5)) (q (w 0x1cbc66f40638c2e 0xeee1f283ba8ae7 0xe4a2bdc58d1315 0x188458d43938e16) (w 0x163e39b8d7e8afb 0x129a273c71b09cd 0x1a3c56d44a78d1a 0x19613180648b5f))))) (q (q (q (q (w 0x2872131c4210a9d 0x1cbc337454f823a 0x11765fc845c8b6b 0x10121cbc40f072d) (w 0xc1406044059892 0x254a060c0eb01c6 0x2e42182c8c30246 0x1c1a207c1b70366)) (q (w 0x36a1b2cab106ca 0xcc443a84990bea 0x38bc16c8a868663 0x2a44cb45b78756) (w 0x60c0a8848c8b73 0x123472045bf830a 0x16fc03c80710f6e 0x1e662c82a080e3))) (q (q (w 0xbf437184d50b5d 0x27c45a6862f153a 0x2a45a589b28b7f 0x3460ba80d104aa) (w 0x171e0b3816d115d 0xa0a1c1c3831801 0x28425445d18272 0x1dc09081808953)) (q (w 0x14f626b853c80ef 0x175e26a84d31699 0x176e17a82fd0ccd 0x18642fac2371461) (w 0x164400089a28c0f 0x18ee33989c08c47 0x3482207c40f03d5 0x18ac517463d8122)))) (q (q (q (w 0x120c2608cbe8ca3 0x199e1438a068983 0x1712335c91f0ddd 0x32da337c1b70b92) (w 0x44f346778b2a 0x21c234dc6510d2b 0x2642358c1390262 0x1a6c4d985eb156e)) (q (w 0xfdc6c182048d83 0x15d2366c3350a8e 0x20cc23085eb0a8e 0x25e44e086c10d9a) (w 0x1a6c4d985eb07ee 0x37cc46145758a8e 0x15d62ba89528d83 0x15d62ba8a3f0d29))) (q (q (w 0xa8c150831f0f75 0x2974091812b022e 0x254c2ba82c3050e 0x2e9452442c38a8e) (w 0x15d434a87390586 0x254c593869b1366 0x15d63d086948587 0x1d3a161c2c313c6)) (q (w 0x167c36042c5858a 0x2adc4c8867f0e82 0x278c4e6872f0e2e 0x17ac16183770aea) (w 0x26cc34a87391492 0x19fc1ce45758d36 0xa34336439d8e5e 0x8d457e83710f5a)))))) (q (q (q (q (q (w 0x17ac03b8643050e 0x151c22281550bda 0x25e40aa89c113ea 0xa362ba869b1366) (w 0xd04360c09113b5 0x21c2171c2e30342 0xde409c81311c06 0x26442cf82e30b3e)) (q (w 0x35dc574814316ba 0x230c1bc87390e2e 0xa1c1618695051a 0x17ac524428d8aea) (w 0x1ce434d89b3051a 0x9c43db428d8d2a 0xb8e3118d2c8587 0x44e543811314b9))) (q (q (w 0x15d6046808710e1 0x188e0b6816710e1 0x327229fc23f0a7d 0x1c3c6d246958e16) (w 0x17062e081c48d37 0x15742a4854b08ed 0x2e7c41444778ac2 0x15d436ac8a10d9b)) (q (w 0x2b423b810d0336 0x10c00989eb13b2 0x264414689a302da 0x1e0c26c846c8ea3) (w 0x11dc1ef86fd09f6 0x184445089030aba 0x36ac2ba810d0bc2 0x16440d1819f00d2)))) (q (q (q (w 0x27644c887511366 0x5b4021801313d6 0x35a227dc28d1346 0x26423a8c16d0b2a) (w 0x1d4427d46cd8d9a 0x13ee1ba828d1346 0x1d6e0348c0f1381 0xb8c0d280330c45)) (q (w 0xcc43847838b22 0x5ac5ff819b0f83 0xa0c3c189b3191a 0xa344d188e31642) (w 0x1e0e1ba84fb0d62 0x1f164508dc505f5 0xfd644683f516f9 0xa0c13482631381))) (q (q (w 0x16544c887c507ea 0x268c646816b033e 0xdd427d86b1051a 0x53a1fac7830bc2) (w 0xdc4382833d050a 0xf7c30085f906da 0x5ac36089031322 0xb8c0d28c430286)) (q (w 0x27641fa89b30b22 0x13ec358828d1346 0x28520a7c37513d6 0x5ac48183f587be) (w 0x13645fd47838286 0xa1c142806b0eb6 0x2f142bb89ff0eb7 0x25e44ec83df183a))))) (q (q (q (q (w 0x1d6c3c047e1851a 0x27645e2857713fe 0xa922bbc28d12f2 0x1ebc14282a3059a) (w 0x25f404b81dd024e 0x1f6416581b10592 0x6c641c883514be 0x6c40d385491791)) (q (w 0x6f4471874f0742 0x3b42a987b917fe 0x142c281857513c6 0x2b431784f51b8a) (w 0x240c2bb83d307ba 0x165403489910fc2 0xb8c0cf819b1366 0xdd40a78cf90f06))) (q (q (w 0x268c49b897913b2 0x13ec35889eb051a 0x1a45cf8ba8829f 0x1d9a0d8c9e308c2) (w 0x1c142a580430846 0x1ac431c856111c6 0x66c086813716d6 0x1e544f1850b0362)) (q (w 0x53c146817512f2 0x2adc4f141b186ea 0x20e20dec14f0f2a 0x1ac0de85e70be2) (w 0xa14382833d0f5e 0xdc41b68903003e 0x6c40a1816b0c46 0xa344d1897913b2)))) (q (q (q (w 0x37ac35189c08363 0x297c3ca89e30a16 0x7f42f385f11526 0x25e44ec83db07aa) (w 0x11a20dec1b1029e 0x140c20e80d91bee 0x77614689a3095e 0xb8e2308b9f03a1)) (q (w 0xb8c1ca8b9f12c5 0x240c0b5857d03ba 0x1dc44bc89d9037a 0x53c230828d1346) (w 0x6c64d981b107a6 0x1dc40d88ab71765 0x21c20d8c9b3029e 0xdd46ec87511886))) (q (q (w 0x264414689a30b2a 0x53e0a787970362 0x1b046d58dc51095 0x67c0d186b1010e) (w 0xde462186511366 0x268c0a789e70b2e 0x17cc31b41b1851a 0x279c32889b31492)) (q (w 0x30fc4508dc5044a 0x5ac311890319b6 0xde42cb89b30362 0x268c0a789e70ca2) (w 0x1f0434d414f851a 0x6c62c28dab0aa6 0x26cc0a782530da9 0x6f64f389910ca2))))))))) (q (q (q (q (q (q (q (q (w 0x94c35e8b8f0de1 0xe744e6814f1492 0x1a044f183790e2e 0xa344d18571037a) (w 0x94c45041dd93ce 0x1a044f181dd0a22 0x19444d9814f037a 0xa344d189e70ae2)) (q (w 0x114c6e28630837b 0x151450f85870bc2 0x94c10d86b116d6 0x26cc14689a30e6a) (w 0x6c20eec14f04aa 0x86c0ee81a1166a 0x53c12a89b306ea 0x6c614689a30e6a))) (q (q (w 0x36427a84a11b89 0x15fc30a861b0c62 0x11443e241dd8bc2 0x31ac2198667139a) (w 0x94c36688a085c7 0xde60a782551366 0x12866cb840106b5 0x10cc22886671399)) (q (w 0x77417183790942 0x50c31181870316 0x86c14689a30362 0x92c471825306ea) (w 0x61e0a782551366 0x268c0c385950d99 0x26cc12988a1051a 0x18ca0c3c14f04aa)))) (q (q (q (w 0x9044d98187191a 0x53e0a7821b04aa 0x239a0c3c3df17a5 0x22ac19041b18d0e) (w 0xdbc1668c530192 0x1c414282a50546 0x12643d782b51012 0x30bc56e84d11072)) (q (w 0x1e6c4d1884717e6 0x256c106899504a2 0x43404184211336 0x48c4a181110242) (w 0x6c20eec11d11a6 0x2be20d8c70114fe 0x1f546d341dd83ba 0x15242a584991b02))) (q (q (w 0x2f7c6fd42cd8e0a 0xba426586b885c7 0x1ab43de8e2e85d3 0x12862f5856486f3) (w 0x1bc2265c51109c1 0x377a26dc62f09b6 0x94c54244e18e72 0x195439b84de89f7)) (q (w 0x9fc143829b1292 0x8d442c8d8689bf 0x136441c88e7105a 0x98c14f864b1b92) (w 0x24f44a586a10d46 0x1cc21289630ac6 0x142c234843309be 0x108449189451752))))) (q (q (q (q (w 0xb43448d1f1282 0x2abc6b786e112a6 0x254c01689410842 0x76e0ed8afe805b) (w 0x1fdc66c84d50de5 0xec4118880b0632 0x2bfc1378749023a 0x32cc5d18af50eda)) (q (w 0x1a7c49e894b108e 0x2d9a11ac8ad005a 0x37d42888aaf1652 0x25044aa84510b2a) (w 0x252434f890f18fa 0x8d46f78943005a 0x1654242429f89ea 0x2504594841b08a2))) (q (q (w 0x13d453885111956 0x1a7c14f86f2884b 0x31f44aa429f805a 0x18e226fc02d0f2e) (w 0x137c4a2842503b6 0x252434f894b0a46 0x8d40168ddf0e72 0x76e14f831d0632)) (q (w 0x8d634f8cd119b1 0x2bd43a3874916a5 0x21041378c65127a 0xb40ed82350d3e) (w 0x1a7c6598bc6805b 0x8d6196832683b7 0x160c229809300b9 0x78624d81e080bb)))) (q (q (q (w 0x219c24c86af1965 0x1762ca805c853f 0x2dfa193cc7b0c5d 0xc92196c32f0a6a) (w 0x2b2a212c3f915aa 0x158226fcbb9059a 0x11bc024807b0f92 0x140c20e84470a96)) (q (w 0x282c49e84df00d6 0x252c6f38ae3178a 0x1d143b4876505ba 0x19f4252805680f7) (w 0x109437c807b1282 0x2e6c3bf86bb0bc2 0x35c2ec81cb1bce 0x158c370894b1212))) (q (q (w 0x1da43b282dd0d3a 0x23ac456816b0e8a 0x1e544aa89531416 0xe3c46740d7928a) (w 0x379c3bf85e117b2 0x5ac4a581cb0c7a 0x1c0459644258b2a 0x25241438a9d0cca)) (q (w 0x1dfc02b843308a2 0x1d1449e8bc51736 0x11445858948894b 0x15e02b87790866) (w 0x18bc11585d70a2d 0x210c02b83270c66 0x1c9c25283dd0fea 0x252c4a08425119a)))))) (q (q (q (q (q (w 0x1d143b4876505ba 0x119a02bca0b11d6 0x18cc26f82cd039e 0x1d9416e8a0b064e) (w 0x73e05687450ed2 0x2a5c20e81d30ac1 0x1ec0e785e509be 0x22b406b8057015a)) (q (w 0x158c370893d1296 0x1da43b282dd1416 0x25143ca89550e8a 0xad4113405792a6) (w 0x81c2f2893d1072 0x24f45dc8ccb1296 0x252c10385ef0bca 0x15846f3875480f7))) (q (q (w 0x2cb425a82290e0a 0xb743a2894b152e 0x1da43b282dd00f6 0x90402b407b8e8a) (w 0x282c475807b115a 0x2554370879d12a6 0x138429189450f2a 0xdbc652866480af)) (q (w 0x1ee38285450e02 0xa9a06bc41d1051 0x251a0e7c0250056 0x15e02b894f005a) (w 0x360454a82870279 0x81e2f28640827b 0x7a2113c2cd0cb9 0x5442e641e98366)))) (q (q (q (w 0x15e3d28056884b 0x253a233c58d0cd5 0xb64a38057005a 0x22fa02bc4ed00bd) (w 0x346a02fc8df023a 0x21ea252c8f318ce 0x27426fcd8d0262 0x3a4075820b015e)) (q (w 0x27648c83f90a2a 0x15742b080431ae5 0x434134887b054e 0xd6c01d83590776) (w 0x1d3c203833f062a 0x13f44c08093013a 0x1e744cf8c1f0a16 0x266c48c872d078e))) (q (q (w 0x18bc27a821b0e72 0x8ac44982291166 0x360201dc9950c66 0x27fc3bd83a909aa) (w 0x1bf42a484b112c2 0x18bc0948ab90ac2 0x13f40e788e68417 0xcb4074899f062a)) (q (w 0x21ec2588043015e 0x4c409c855d0ac2 0x24c27a899b021a 0xeee3348566865b) (w 0xcbc4cb80c7133d 0x24c19683bb080e 0x24641ba84f5132a 0x289c26f432d91e6))))) (q (q (q (q (w 0x137e4798c3f19da 0x1684049809d0659 0xdd401d814f09be 0x13d4459889311e6) (w 0x86c114822b043e 0x234c39c86330c5e 0xcfc0e0403b932a 0x31c4cb41c18e9e)) (q (w 0x53c07080ab0272 0xf0c1e383ff016a 0x24641ba82410ace 0x9ec513432d933e) (w 0xace1ba8d8d0566 0xe402184290615 0x158443d854b059a 0x43409881390aba))) (q (q (w 0xb2c3b08d910566 0x14541f489a50f4e 0xcb40e083d307da 0x5d40f9895b1336) (w 0x1ce4049891906ea 0x7064cf8241132a 0xace0f381b50e9d 0x33b470780cb133d)) (q (w 0x268453287a11bb2 0x24c230824106ea 0x166c6ec8a268617 0x9041ba81f3017a) (w 0xefc063814e817b 0xdd448c874f132e 0x14ac19643e98272 0x24c48c83c50776)))) (q (q (q (w 0x9ec28a432d8482 0x267c19685d107d2 0xeec203432d9232 0xdd41978535013a) (w 0x1ce412080931232 0xea1ddc0bd0616 0x353a1f4c2170bc2 0x384051851f0382)) (q (w 0xfe428a809d0f4e 0x21ec05783e907da 0x289c6c681370262 0x1ce405e83bb065a) (w 0x9040f980930616 0x2ea04ec91906ea 0x38425f853909c6 0x28e057808701d2))) (q (q (w 0x2ee1a081311a65 0xc0c07484bf0155 0x1e2055c2b90646 0x4a44b040798502) (w 0x7062b3802c817b 0xab2185c3c70059 0x1ebc31242ad9526 0xcec1eb838c865b)) (q (w 0xad437343bb8e9a 0x8a41568a530232 0xca428a856e8233 0x186c5e142ad8cb6) (w 0xf1e34f8aba8653 0x37721f4c16d035d 0x1e8447f43ff867a 0x137e3d0898c8853))))))) (q (q (q (q (q (q (w 0x1aac71c44e18b3e 0x4946ea831505a6 0x13b63a28b091c42 0x16d44cf84331545) (w 0x19fc1ce870d0ee6 0x237c12584ed1392 0x2fe41bd82731522 0x1e8c4d7833513a2)) (q (w 0x2c143d0879913c6 0x13b626f84e10f26 0x26f228bc08b19d5 0x12aa276c7a109da) (w 0x26ba0b2c51702ca 0x95c4cf45238f46 0x2ec255875119ee 0x36141bd8cdb0f42))) (q (q (w 0x278c3c98b05005a 0x1e8427084ed0f32 0x282c214425789be 0x95c12a8241135e) (w 0x2c143d0879913c6 0xa344d142578f26 0x27c46148d328853 0x23fc116810d113a)) (q (w 0x17ac3498633143a 0x834116c4b706ee 0x278c3c989e50a46 0x278c3a28ad70f32) (w 0xb43c9879913ca 0x197c58744df917e 0x95c3d084de89c3 0x13b603e8be089bf)))) (q (q (q (w 0xcd409182051379 0x95c291c8bf040b 0x48c5a444df89be 0x137e3d084de8a73) (w 0xb4c354891b09d9 0x2c2409282a30d1a 0xb4e14382731c42 0x57c4bd80790ee9)) (q (w 0x388470886ad06de 0x57e19a8273050e 0x16ba276c70d0ee5 0x8344ca4565953a) (w 0x187c03d8d088acf 0x1cd448b814d11fe 0x15be589899f050e 0x209c52e81790545))) (q (q (w 0x245c1eb814702a2 0x26f22bbc2871556 0x27242b789e505a6 0x15be20884aa85a7) (w 0xad22e6c60b0cdd 0x217417f44938926 0xf7417b86cb0516 0x188e1d286288517)) (q (w 0x27444de82731901 0x1572318c9e312e2 0x187c091858b0a8a 0x18c40a1814d11fe) (w 0x2634412899f08a2 0x18c6169878f0e66 0x267a31bc21d02fd 0x14f42b6464b8002))))) (q (q (q (q (w 0xf741eb87ff0662 0x5544f884af0b6e 0x184c305899f195a 0x278c69f88ff0c22) (w 0x17844b889d10f3e 0x15b62c6864a8663 0x11442c085451a11 0xcc4325856d0e6e)) (q (w 0x2072198c9e50cb2 0xe0c55c82f585ea 0x50c2a2836f06da 0x182e19a85830b02) (w 0xdbc1b6838305e9 0x184e1a5855c85eb 0x19460bf822905e9 0x33e4105815313fd))) (q (q (w 0x184c2a2858b0bc2 0x1cdc22886510286 0x2bbc501899f0696 0x25c44e887610152) (w 0xcc44d787a7066a 0x2634169863113ca 0x2eb20a9c4df13c2 0xb7c3b6864f096a)) (q (w 0x1bf4095855b1b1e 0x278c19a87691692 0xcc6496878a85a7 0x33843da82bd06dd) (w 0x1e408b812b0ffa 0x26f419a82730ce6 0xeac1d2897113a2 0x23f215ec9e305a6)))) (q (q (q (w 0x12d4015864f0086 0x2bfc2b084ab0a96 0x4bc09a8a5d0aba 0x193c5d642d3821a) (w 0x297457f85610056 0x114417384aa8c27 0x26f2173c59504b2 0x29c17389c91152)) (q (w 0x174c0f884c5097e 0x4a446f824b0796 0x89a318c9d1021a 0x2fb462a841f0be6) (w 0xa2c40e83851236 0x1a7452b422785aa 0x19463c789e4870b 0x1d844b889d1044e))) (q (q (w 0x89e0e584af0152 0x2f5438783850edd 0x89c4e484510b62 0x72c2e982f50286) (w 0x267c2ca876113a2 0x89e1d088bf0152 0x5ac2f08d1b11fd 0x1cdc22885b10c16)) (q (w 0x2ae42a2859513a2 0xa2c20f8a5e870b 0xe144e48651083f 0xe8c55c86fd0a92) (w 0x258416a822711be 0x2744257863114ba 0x1d8419a834712e2 0x89e45f80a9133e)))))) (q (q (q (q (q (w 0x279420f84271379 0xe8c1c289c90f1e 0x158437e854905aa 0x4a455c8a5d12c2) (w 0x1d8419a897113a2 0x38421c2c0a9133e 0xcd4145881d0702 0x1aa440e441f93a2)) (q (w 0x272466285e117da 0xbd40a1863d083e 0x165419a89d1096e 0x107e46f88bf133e) (w 0x18f40ce808b0955 0x5ac59e8a188c17 0x367465646318286 0xf7c47f8aa90366))) (q (q (w 0x9644e48e1107a6 0x2582328c5950c16 0x19440868a5d083e 0x2a44cf87610c62) (w 0x2ecc45f838511be 0x89c1c288df0496 0x359a113c761117e 0xaf21c2c7350c2a)) (q (w 0x89e0a9898d044e 0x237a15ec797135d 0x19462e4841f933a 0x353431e812f0955) (w 0x10cc1438a070286 0x18fc23a841f1392 0x166c12a86090ca2 0x1e7c4f1845308a2)))) (q (q (q (w 0x18444f988fe883f 0x267446f891f0bc2 0xaf44f2841f0dde 0x95425b879f13c6) (w 0xaf632589af0b36 0x160c20fc5e113e5 0x166c4f2863108eb 0x4b446588ff13c6)) (q (w 0xaf4000899f0f3e 0x54c11389af117e 0x54e4c684df13c2 0x336c62187510955) (w 0xaf667b84aa844f 0x9542cd82270c95 0x27822cdc02d06ea 0x194626f86318002))) (q (q (w 0x2ff40a1863711fd 0x16ec46f805f0216 0x154c1a088bf0b92 0x5bc71388fe8cab) (w 0x16244f289c90286 0x1bbc6568c4d0ebe 0x19562a984b70caa 0x1c142468b2d0931)) (q (w 0xdb4147860102fe 0xf7c58f89f30442 0x23fa147c745029a 0x14cc44e828f037e) (w 0x27944f189c90c7e 0x1e7c2d4843d0c12 0x19544108cad0f2e 0x22fc1a0897113a2))))) (q (q (q (q (w 0x247c02f855c837f 0xdb43bf87050bc2 0x1e5c4f283df0e8a 0xa3e4f188bf029a) (w 0x148446f821d17e1 0x22fc3cf828f037e 0x332c43386ae837f 0x1c141458c7f0ffe)) (q (w 0xe9c2b0855d15ca 0x1d1457f82bf05ba 0x2e1446f805f13ca 0x36c40b78bff1392) (w 0x3b42a981bf11fe 0x278c45f897113a2 0xa2c63f41bf8f3e 0x15142a586d11392))) (q (q (w 0xb741d3855d0e0a 0x25c44e88aff057e 0x17c45f84ab003e 0x4b44f2428b91be) (w 0xa2e4f1862b0516 0xd7c5e780330909 0x32b46358d970a36 0xafe25584b70dde)) (q (w 0x247c15f85c916ad 0x184414583c50a42 0x199a145c1bf0f3e 0x10f45ba89c90866) (w 0x53414785890022 0x12ac14588ff02e6 0x19444cf879f037e 0x54c2cd88bf005a)))) (q (q (q (w 0x6fe26f89e1131a 0x126424687c70f6d 0x1c1430085f9165a 0x1d14610836d13e6) (w 0x27443cb89e507be 0x5343cf89e312e2 0x166c20888ff117e 0x54c0df864b0086)) (q (w 0x6fe26f89e1131a 0x23fc0a6805f02fd 0x6fc10d8251048e 0x26340a9859b117e) (w 0x27842b684df13c2 0x278202fc98d09be 0x89a0dfc4df0c96 0x91e1ba85950482))) (q (q (w 0x6fc1238927117d 0x26bc4c68153005a 0x5441fe428b80be 0x152c2a480250962) (w 0x18cc0bf8639030a 0x8a408e855d174e 0xa3e6168758804b 0x89e1ba8595044d)) (q (w 0x2634113820d117d 0x17c4d78153005a 0xe7a15fc1bf0ac6 0xe7e16480f9158e) (w 0x5b41fecb350b05 0x4c4255859508a6 0x86c4d7802d0272 0x1ffc17186328adb)))))))) (q (q (q (q (q (q (w 0x1e45d186ad0d56 0xd6c1ab833304d2 0x278c393897113a2 0x1e3c20088df135e) (w 0x26f412583750436 0x114413389c885c7 0x1fec635886b0866 0x2f7c54b85e10be2)) (q (w 0xb8c39689e30c66 0x25c44e887710ada 0x165410d89af005a 0x331c4f24267937a) (w 0x86c49388bf04ce 0x6fc14588ff057e 0x54c016805f135e 0xeb4717405f931a))) (q (q (w 0x6fe00088b282a7 0x36d2133c0011349 0x15245dc428b8cfa 0x9cc2ae856115ca) (w 0x2bfc3b48a5d05ba 0x7d429642bf8e8a 0x2fb431983270b7e 0xb743a285f313e2)) (q (w 0x36cc52f42e3956a 0x38bc16c83528adb 0x179c24c459b8756 0x16fe0a788c28b53) (w 0x1b7a304c27b0ba1 0x2d1231fc7a10f26 0xae45af86df09e2 0x194630c8a3089e3)))) (q (q (q (w 0x16d2276c4ed0c89 0x2a7a275c67f09d6 0x7240f346458d3e 0x197639085b08cab) (w 0x197e2e785c90021 0x1d044e1867f0e79 0x1cac4d285470e5e 0x2b2c4e1466586ee)) (q (w 0x167c334c9930a8e 0x1452335c9a50cca 0x15ac32d874f09e2 0xf146998723067e) (w 0x24ec397810d092a 0x9140aa87a10a8e 0x1e8c4da8693120a 0x228c2ae8377118a))) (q (q (w 0x151c3d189b51006 0x23144d287a113ca 0x1e8c2d143778cd6 0x199433583770cfe) (w 0x13c63d189b486ef 0x17a2b5c6691349 0x118414687a1188e 0x2a42b589c304e6)) (q (w 0xdde1bb802d134a 0x28fa2b5cab31479 0x19ec4e189e514e2 0x15ac01683770ae2) (w 0x249c1bb45a39326 0x1e8c4da856b005a 0xb22b5c5a3118a 0x29dc4e1820d1ca6))))) (q (q (q (q (w 0x158c27687a3136a 0xb21bbc3770ad6 0x187c2c74035806a 0x15b61cc856c8ad7) (w 0x328a2d1c04b08b9 0x168c1b546658f5a 0x26ba2d1c33506da 0x10844d387a11956)) (q (w 0xdec27689a71306 0x19ae0b684aa8cd3 0x22d2334c7a30cd1 0x19a6334866f8f46) (w 0x1664334890b1329 0x269a2ccc9a70e72 0x59469b467b9596 0x29ec46a8a8d085a))) (q (q (w 0x19fc28b873b005a 0x2d2c47a867b1306 0x26542a3872f01a2 0xdec2cc87a10cd2) (w 0x1e4c1bb8745116a 0xdc22ccca2f0f46 0x19a65fc836d07fe 0x1a0634f84211605)) (q (w 0x331234eccf30955 0xeac3ae466b8cd6 0xd361a686b197f2 0x19ae33581671989) (w 0xe841d6829d080d 0x14c10746b9951e 0x119462183910956 0x83e120816b16b2)))) (q (q (q (w 0x2d6433585e113e1 0xe4625b824102d6 0x1b0647f8a7111e1 0x1e8427683d30722) (w 0x22721c8c37b0b2e 0x1434395820f058a 0x12dc0f1862f005a 0x5ac0cf810d00c6)) (q (w 0x137c2cb824106f6 0x2d6433585e118fa 0xe44360824102d6 0x165c3d084b709da) (w 0x1202031c59906f6 0x282c03141e382d6 0x212c33540638b32 0x23dc120816b16b2))) (q (q (w 0x261428584b71416 0x13b42cc8063137a 0x18e1bd85970f42 0xf1462180310579) (w 0x83e1258a73026e 0xdda15ec5f31a35 0x18e03182c58f26 0x270413982631321)) (q (w 0x13b403181bd005a 0x18e1bd87390f32 0x6f603187990851 0x1e844cf8a71132d) (w 0x3824162439180c6 0x6f41c8c3910b32 0x13b663e82c48903 0x1204360c4df130a)))))) (q (q (q (q (w 0x137a240c1bd0b3e 0x282c35c44ed89da 0xc442198aa3132e 0x13ac1bb85b5060e) (w 0x41c3868793005a 0x1b0433f839d0e76 0x18c2cc872f09be 0x12041c8837b0f42)) (q (w 0x29c445f4063837a 0x1e64461410780c6 0x18c45b8063020e 0x4ac35841078f42) (w 0x2bd445b41bd822e 0xddc3a2810709be 0x18c3cc88c30f26 0x41e22784f280c7))) (q (q (w 0x1dca183cd310059 0x852188c5930cba 0x3c210ac0b507e2 0xe4610a81e7013e) (w 0xe7632f868b0829 0x2d821f8ca331979 0x19fc6af444f8022 0x1206016872b0e5e)) (q (w 0x17ac71a85df11bd 0x13ac2ef88d089d7 0x5c5c844eb8bd6 0x13ae275806289e7) (w 0x173c34585c909e5 0x7760ee89968b33 0x160a279c01b09e5 0x31f44d745b58d6e)))) (q (w 0x249c51685c9934e 0x1e4c1bb879900c6 0x31f44c245cf8f46 0xf14704822d0bbf) (w 0x10a42b385c909d6 0x1e4c1bb87a30b9e 0x120401680630f32 0x45b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991319),(1,88521356574736),(2,10939588632),(3,8523364151435908554902),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(18,477434891244642329),(22,1474612),(23,544758906216522944908151144581),(24,846777897163235461),(26,972885831676108852),(28,10256777060184358109208),(29,67707741920120084053606486),(30,69825498177561),(31,1787965339506745350),(32,9408947493957323702462),(43,126457260597391),(46,549710364621833915466157047953),(47,16107044936),(49,16711999512),(50,574474001627545014367587459225),(53,5503557705),(56,1842012384198393881),(58,68726054076475),(59,1677901829),(60,3355828260),(61,9076798001586788524070),(63,2271892347914856037619194541916176),(76,140202765844576),(78,64684947755739246083842134),(81,39881383628527908515178591336019402887),(84,2072663),(85,472945991415284149890908749956),(86,69825498570825),(92,6862963503626974257287),(93,1121499673456222355),(94,4026966045),(96,515045321926098099812703469702),(98,68726255394893),(99,6789217052029919043685),(101,80273342496881),(102,1000293939306824141793743487026),(103,26390829391879),(104,725163661169786967),(107,53331481927697),(108,1135026966690889852),(109,110621398517234025747955790),(110,56631425908743),(111,14026547232),(114,62870636581021727692275848),(120,77075699505508196780597405),(121,88520954478620),(122,69825498669088),(123,10404368998033204142103),(124,140200551743609),(125,140202094755926),(126,98531217821736868141146180),(127,6936696433976968110220),(128,837758051981418645),(129,102266997989525),(131,9408879922918737567889),(137,32038969428721474224758790),(140,38387305919397403180638233),(146,6778486837),(150,17113677920),(158,172882053839387668083976582075816870404142),(159,4686036002956072353820),(160,1144037465621373086),(162,17594266624019),(164,8389353532),(165,55528558632965),(167,138550613057660),(169,572025879400980509),(172,1787976885251268612),(174,563009329264042005),(175,38085775481317438519959605),(176,47834259333127),(178,4868313155728683744143699696869508),(195,69822344060953),(199,2150173131189928875084353894891550),(212,36874525164759746403885085),(215,8523368657784918950023),(216,37782843027609985466572806),(221,62871669742819338093822097),(222,4612163433526550913045),(223,117657945710616),(224,103915527094324),(227,657599221734236233),(228,995397782834733202),(231,4630904837),(232,52232104517700),(234,88517128732700),(236,4612172435777533607964),(237,1010196855158174859230102298690),(238,117653516132377),(239,544759509646406076895413289100),(240,138553499295951),(241,7969961827575153287321),(242,1024107),(244,66496823753066854013362316),(246,486444289657118765),(247,67405731857672160349945996),(257,69827377356839),(258,131948911960089),(259,21104030014093391627327606410210394158),(261,38387305919408948052926493),(262,99512312578073),(263,72543519138692680111071385),(264,69825498579023),(266,77077212143019243320066193),(268,4503234731298638596562915014361230),(273,69826572460111),(275,8855405539813536039065),(278,1121528264114503732),(280,32038784983802034472189980),(282,1085469776657268881),(286,68010268680583500598075549),(289,69823768085953089964859545),(291,8855405539813536030873),(299,136899466231880),(300,1040449724912705683),(301,62128782958640),(302,222108194734179),(303,218259904036963),(305,6778593316),(306,69825901010975),(307,139652339056761),(315,55528894136325),(316,10773389486384832880644),(318,11544076420),(321,846776246755074196),(325,1085494517279514710),(326,16912449623),(327,3911164660517250998292),(329,12819161239),(330,15436464295),(331,15436406918),(334,88520953937948),(335,8275532637153536987395295413813292),(341,224307217989731),(342,549698878387692532640177594510),(343,1148522919883980959),(344,1112492474403037332),(345,31572978448508140351893715658757775500),(346,1787965337627713540),(347,1806001728584532012),(350,69825498177565),(351,314474553042897643942911057940),(353,15089733919009360986118),(354,16711999614),(355,810734804546076693),(356,102266259734690),(358,21103644581454301405289671685818269720),(360,123314603001751481291939888),(361,72541342143649560274731061),(363,139654956302432),(365,15089733905814147612676),(367,68723503702052),(368,16979574880),(369,4686035998006391054367),(371,594281042256102087718092349572),(372,16913375373),(373,66800715545551981398753420),(377,32040297805993102333558828),(378,37480611392544198384386070),(379,3355828239),(381,53331682893841),(384,69825297080351),(385,7047444454062500708488),(386,1135006072345427989),(387,9187325323304106098740),(388,1008905282778824725),(389,16980090932),(391,574474001627504458328219648134),(392,1121523315238314134),(402,132503634845858),(403,563017030140936269),(404,9408956492909435781240),(405,436900845800652817),(406,172882219891435472146994504627448142938116),(408,631423777755140872551546732710),(417,7748474768760792842387),(418,1148538315999994054),(420,29140078272532),(422,309517048311144929635384573956),(426,1080962876816883733),(427,846777897163456660),(432,563012082606710804),(434,2474706541639984282934696663859250),(436,7896021699202881994838),(443,139654688727166),(444,572025878931587117),(446,8301958157964865118341),(447,56631425687559),(449,4094124054),(450,1148538315999994006),(451,98966516727829),(452,7379368705414207340568),(453,9408965504507206557855),(455,8191345248066774179987),(456,347124904149781452896249896242654462771345),(457,138001260150965),(458,2555846082063747991168796903096350),(459,3911083574284286869508),(460,563017031214342189),(461,9076897086833086128283),(462,68010231742054406217244806),(463,631406246116890438914400272505),(476,103915527094429),(477,69823015378970),(478,851279847053607069),(479,139100771778741),(480,626464157218677831915835392145),(483,563012082606833717),(488,56631627423797),(492,59926403907592),(497,563012082606833700),(500,8523368657784918974599),(503,563012082606874644),(504,70125999554385140944257157),(506,69825296850966),(507,51682885648391),(510,7969961822624129228832),(511,3911007009242331013124),(514,314470925859556380640910016543),(516,40135731388438),(518,572019281592836113),(519,39881302513753237893680934626924855430),(520,1013428127148531847),(521,887298196832829572),(522,896305396087570564),(523,950348591616016516),(524,124804368744580),(527,122604070346783),(530,40133852299271),(532,16913186940),(534,8264848494286016135264),(536,13691822212),(538,14499438108649850052614),(542,1040455223679312073),(544,65288783381671362860073107),(546,56630687506439),(547,572025877320769606),(548,713087618361816311629506379800),(549,12027736550504854511622),(551,8043730788922128744582),(556,609136323133350497794323972231),(558,25994192756686941776420870),(559,7785431311701242953865),(561,436878302993653782),(562,7969961814928152273032),(563,4564091872093458728512109260570781),(565,2292174755704676220730233264947206),(568,508963388110798895),(570,65289927250936868656619551),(571,477424446353866758),(572,69827176046639),(573,609136927743874817037295599753),(574,66498484090639526938181777),(579,123705259687960),(582,1842008533156143110),(583,572024230469156911),(584,572024230469533743),(585,14647012061239996260375),(586,1144000077460652053),(587,1008892088639291413),(588,15053020595190753755202),(590,923326993851793540),(592,572025878663061551),(593,7895895594564756512854),(594,9371909846632638365725),(595,4021673968383801278492),(596,61964864567030738534408327),(597,131951194325124),(598,1013431426018992285),(603,1966243),(604,8892371098750474723463),(608,8560284664480096919750),(613,62128916783121),(621,631424986975923684845189464112),(623,16711024712),(624,38387490413872933589278745),(627,77078282306397989200248994),(628,5152341173534668555026307715653782),(630,1121523309197697096),(631,122604070346862),(632,139654687866976),(633,131956026753228),(637,7969898764532966408337),(649,140200551743650),(650,105014904504479),(651,65289410679057909711839367),(652,13745371897864),(656,1080963426908545158),(657,131951596798005),(659,8855450585157538005193),(662,68725785714714),(667,571993587560425658023180025988),(668,68723503702041),(669,1144037465621446861),(670,69827377619015),(671,6789117975588439728263),(672,572025878461538351),(673,1071984270166769830),(679,5838708761),(682,75566055071188231870718099),(683,40135395950617),(690,21103766337811040899765554716277588012),(693,77077544369090391585316996),(694,170161456479584663999728471862468642512942),(695,72543851180095351255351428),(696,1121523864993964185),(697,9187550532427432140998),(698,9297848144166682435708),(699,4685950432912005832729),(701,8892371098751414640836),(702,77076954032733892203765910),(705,999917878962077846),(708,1013428127551529110),(711,69823657410009289765150852),(716,1080987620459790493),(717,572025875709927444),(721,3173119232994011447317),(724,1010191112170186327141122588703),(726,9150301217023463555192),(727,33854018585804027250196524),(728,8523368657784919367830),(730,609136625549358441372388614342),(731,69827377405997),(732,16980295780),(734,5152341173534668555024111376777366),(735,138550612819992),(736,1004404982089482395),(737,8389287996),(739,8265109703064537825376),(742,9224385467181551575197),(744,846776246755074181),(747,69827377635407),(748,138553499295900),(749,56629546967087),(750,6510272543),(751,900789752851996744),(762,67103463518287554891948182),(763,56826302738945650591973523),(765,9408956492908697215096),(766,9334881263145278742681),(767,2150175607069896720337864199553028),(770,69826370846771),(771,77077101530108245583274134),(772,846776247359053957),(773,4868313155727798286914064020045970),(777,37783064275942830305017876),(785,8389091381),(786,8032148673972105493696688813523002),(788,8389099579),(790,1823994134646661126),(792,136355548889175),(795,139627533044989972),(797,138546787033108),(798,65289410570969868984828037),(799,136905238364334),(800,309519165997544756919495245870),(802,563012082606768164),(803,1884387),(805,131955757621360),(808,77077101530108795473338518),(809,59380809351221),(810,4482878044082744748514611005898892),(813,102266460979345),(815,1013431426018943109),(818,252565762797351157964002607108),(819,6912786454),(820,477415648314703876),(821,594281042514392541241344729220),(822,14462814841979846115358),(823,136899398991896),(825,6778429460),(827,8523395679382079217814),(829,123151745433673),(832,563012082606874684),(835,6778798085),(841,53332152672281),(842,1130504673687797908),(843,37480611392548597035008028),(844,74357129229057799958372487),(845,950360688592978068),(846,4868313159959924112791602803646596),(852,8523259951),(855,13429734148748914294828),(856,37782842847449505079640068),(857,307042076661112988414421516332),(858,138554573168812),(864,1121523314231058504),(871,13503521126143398363182),(873,13503584176538181550126),(875,9076883578784056991945),(878,42374213577184149730500987348122329238),(883,40134322102294),(886,508967235126427693),(887,8043748802220925706402),(904,572024227046481959),(915,8389091357),(916,631419243840446821342454792354),(935,57430913245237297223557265),(936,7933005276386017091719),(937,1148555908722958540),(945,3557064733),(949,62129655373872),(954,38085074311364760144543774),(962,454903698095915033),(980,1751936540138848260),(981,139651399532626),(982,1769950938648330244),(983,1787965337157812228),(984,139651399532613),(985,1751958533056086060),(986,1823994134176776196),(987,1842008532686258180),(989,21761550277852453192908804),(991,3350793),(993,56826302716434799616319641),(997,1044962114592628775),(998,42207370364352980009606852471403217022),(1000,3252503),(1002,3350807),(1005,3318043),(1006,3350811),(1010,3318049),(1011,3350817),(1014,38085074302351513441517590),(1015,277331515939669825596911108140),(1016,2535563670948496279326198797271069),(1017,62128916791313),(1018,1769972931565568044),(1020,1783483730447679532),(1021,14499618272979467206722),(1022,1819512527466643500),(1023,1842030525603495980),(1026,77077212197062438848536726),(1027,2147688453),(1031,16710926432),(1033,3350845),(1034,9187518998432538239112),(1035,508967237542346769),(1037,69825498636313),(1038,37480611392548597034950684),(1039,37480611401557445557133340),(1041,1144000075715223573),(1042,5838905369),(1043,314468808947937833145096880134),(1044,53331213451281),(1047,53332152623121),(1051,14942340130748496445506),(1052,14610298737421724516418),(1053,75264118746180302954217619),(1054,53327991832593),(1055,62127776178221),(1058,30226134187202777844858884),(1059,8389435469),(1060,3911164650071085072388),(1062,8389009453),(1063,60755311558114304230326407),(1064,136351858229301),(1066,508960089106333703),(1068,279808000370424893023302664236),(1069,3187055),(1070,8523227183),(1071,855787295642746929),(1073,80273342496875),(1076,80273342496868),(1079,900800198816596040),(1080,1134987379439861884),(1081,40135395950599),(1083,1143994578694602878),(1085,963850593599782998),(1086,1035908187637710950),(1087,684627416702812184),(1091,1148538315932745878),(1092,88521223381022),(1095,657604719426961424),(1101,62124823093265),(1108,58281029312565),(1111,1008886589873487968),(1118,572025879736934494),(1124,6913040437),(1125,1013428126947205273),(1133,131948576776265),(1134,13745371906055),(1139,3911083585281550499844),(1143,711649014467035166),(1150,30225949719762040749342724),(1155,6789194540628986273886),(1157,6778708041),(1158,309519165997544756919897989124),(1160,508967236401504301),(1161,15717068780757343856017412),(1163,6912647190),(1165,4094124070),(1166,123314603042287725423362079),(1167,68010268680581851062206621),(1172,811028),(1173,68727060668489),(1175,9371914347487110922366),(1178,279807395833728110513388732462),(1180,508962288800735305),(1183,88521222914078),(1190,120958427046041),(1196,1117012568181407864),(1198,2292162378722577750530310229311524),(1200,4026966036),(1201,745540),(1202,2048766033420227578026672261546020),(1203,2150183029571791852873319482179588),(1205,15100510308),(1206,1139511872942481555),(1209,508966136420106257),(1211,1116972980930379896),(1213,55529364168754),(1215,61964864639088881522802824),(1230,8389042205),(1238,67627347927078),(1245,10773348927598967717892),(1251,309519165997490710975187419142),(1257,1819512526996881452),(1259,64986551926768805078007944),(1270,463922444504809545),(1271,828761848849604741),(1272,69827377741886),(1273,69827377741855),(1274,6308945942),(1275,6383316631413488566420),(1277,563012082606874660),(1278,8560262142083442729029),(1280,62129789599789),(1281,4026966041),(1282,1098977826827378841),(1283,56629546762262),(1285,69827377766431),(1286,21103644531929143014340069997037010948),(1287,2292162378722577750530310229311533),(1288,572025879736934462),(1289,8254898198),(1291,9335164991572211376281),(1292,4161183766),(1293,572019281996005414),(1294,712724),(1295,9408839395470833500310),(1296,9408812373322977501337),(1297,8523849788),(1298,56826191963905616159858828),(1300,1472713363241877508),(1301,8523538463),(1302,138555176222816),(1303,16711123040),(1306,29140413743109),(1309,1121515614495309896),(1311,16711139452),(1312,1035913683047718933),(1313,88520954478622),(1314,977365238222078024),(1315,64987179143083960426365063),(1316,8456732792),(1317,85768618287125),(1318,9076811512392851906713),(1319,572017632124526614),(1320,8191327264457543041159),(1321,40134322102292),(1322,57429843203460139597349006),(1326,3557064724),(1327,262470492037476332793191841836),(1328,67103020796430335752716433),(1329,7933005284632488460420),(1330,977365239832690760),(1331,83571340443672),(1332,62127776047141),(1333,684615870421245976),(1334,963858841211764822),(1335,62129655521297),(1336,68727060865097),(1337,972877035851686024),(1338,968358042658701342),(1340,40134322102279),(1342,68727060865084),(1344,64987179116064012466552977),(1345,8302025728451950051468),(1347,4026966052),(1348,13221601412),(1349,2550308869),(1350,65289410679057909577621637),(1351,563012082606768181),(1353,53331481927712),(1354,2271904730338006202848682145497134),(1355,68725986926624),(1357,32989308690452),(1358,314470321470415540720478142508),(1360,3221397509),(1362,6644334612),(1363,55528894365734),(1364,1139531116677685405),(1365,4161183782),(1367,7248584772),(1368,7181320242),(1370,8523849836),(1371,62128917299273),(1372,5503361053),(1374,14647012049694654365700),(1375,9408924972109151125670),(1376,12012994582),(1377,8560329651540653170713),(1378,62128917127200),(1381,6778667081),(1383,963840147635183702),(1384,117653515968549),(1388,9408965508355497582782),(1390,40136872591385),(1394,68727664648261),(1397,508960089106333704),(1398,508960089106333721),(1399,3557064729),(1400,13422338053),(1401,8389165116),(1402,68727664943205),(1403,43985364631577),(1404,6778593300),(1405,8486403073003550941265),(1407,8389492756),(1408,8389492787),(1409,563009333827764284),(1410,139654687866992),(1411,55530706509894),(1412,56631627259952),(1413,7382818886),(1414,69826572509254),(1415,572010484829044761),(1418,1842008534095642628),(1419,900799097895395409),(1420,56629009834009),(1422,67102393472023290916814995),(1423,69821538754585),(1424,103915996545052),(1425,55530236583961),(1426,1134975280717668377),(1429,139650795937950),(1430,68727664689229),(1431,138546787033113),(1432,648580475460001873),(1433,117653515968537),(1434,14966071328),(1435,136903559979094),(1436,12819161110),(1437,3557081110),(1438,1080950780511256639),(1440,55528894283784),(1441,66497856775239681491239059),(1443,56630687875097),(1444,68723503702036),(1445,69827377684511),(1446,69827377872990),(1447,6913015878),(1448,56630687899673),(1450,1008885487811239945),(1452,7969822190145161576581),(1453,62129655373895),(1457,14905541226988338266156),(1458,75564874335441879278280861),(1460,846777897162416149),(1461,1220690),(1462,1022420481855627428),(1464,1022418282630906004),(1465,60480052338695),(1466,8302021240249378193558),(1467,8892371099301170454694),(1469,1144046256412147761),(1472,4685981958109867147281),(1473,60480052568102),(1477,626471412470813050467133530206),(1478,1080947483116707864),(1481,6494006103054195196039),(1482,1080973871395962929),(1483,1787965338097541145),(1484,609136323133309965396133789758),(1485,69827377872958),(1487,138551887888453),(1488,1351821),(1489,68726725320740),(1491,4563640345),(1492,508960089106317320),(1493,69826572509278),(1495,62128917159968),(1496,846777897162940484),(1498,9076766473646993752159),(1499,69825901224006),(1500,2271899778577775274351287710793772),(1501,88521222373392),(1502,846777896827879487),(1503,74357461301979076928020630),(1504,69826572509285),(1506,69825498669118),(1507,123314603042287727034376258),(1509,572018182081609791),(1510,2271899778577775274351287710793789),(1511,108312969494662),(1512,508967237811183693),(1513,34088216158233),(1514,1130522268155822230),(1515,9150292209824074612856),(1518,7382818917),(1519,53332421115935),(1520,33853833920188962826453008),(1521,9335169515514481582200),(1522,69826572509206),(1523,69825296850969),(1524,62871559003799854209179781),(1525,1783483730447704081),(1529,6778740809),(1530,7584178224),(1531,163859),(1532,67),(1535,968373436358566035),(1537,5503164441),(1540,11879620740),(1541,7315496980),(1543,55530236723208),(1544,7637744766371566289032),(1545,136355616112760),(1546,56631627382820),(1547,9076784491345179041942),(1548,563012082607079492),(1549,6913040454),(1550,69826371133471),(1552,4160954387),(1553,972895723387936791),(1554,9150589481488032718968),(1559,55530706509849),(1560,14647264289761727758386),(1561,1085487370991116421),(1562,14610744602581732540482),(1563,8523395679932775022793),(1564,7181475913),(1565,16912310332),(1567,65288783476248604302254213),(1568,14905473675745324285998),(1569,65289927187903518518485139),(1570,27491079208969),(1571,68727060865060),(1573,62124957310993),(1575,2064491),(1576,136355616096376),(1577,3288719382),(1578,8523726907),(1579,9298163434072474353694),(1581,53331213131793),(1582,68726255132717),(1583,12818202662),(1584,628941852198629024707126280264),(1585,7181492262),(1586,59380540940356),(1587,1144031963700273247),(1588,27490341085209),(1589,1103503968993730758),(1591,572024229395554336),(1592,124801348304932),(1594,2147688455),(1595,33538124857380),(1596,9408884439712303276198),(1598,69827377897573),(1601,999917878961684551),(1602,68727060406301),(1603,72846304000439192561197192),(1604,9150670547930928717944),(1605,7674638256168252850309),(1607,122408425186410819356295234),(1608,119688342092277903713206338),(1609,8228216240753963761694),(1610,906210194089666827543604756526),(1611,563012082606932016),(1612,53331481591825),(1613,563012082606710813),(1615,69827377405981),(1616,508960090515644448),(1617,14462706768234515324934),(1619,846777897162940489),(1620,828761845627920452),(1623,1319612968828518444),(1624,77078097884011393944461510),(1625,8389492827),(1626,66195625320336024197562508),(1628,8560262138234951237764),(1629,9076843046387410583686),(1630,8560262142083443769477),(1631,8560262142083645120710),(1632,9076811514592278274198),(1634,69823657410009289765077124),(1636,65289669023569476798521479),(1637,6778200069),(1638,631423777164660361275428536358),(1639,981886983952621719),(1642,572019282331623504),(1643,4503229787093308596941964618891398),(1644,563012083211083824),(1645,65289410679069454651039877),(1648,32038969451238373051219972),(1649,65288783381671362860032133),(1650,508966138030718993),(1652,711654512695975969),(1654,7969822189595405721735),(1655,508963389319012425),(1656,572019281996005438),(1658,6308945951),(1659,7969822190145161560199),(1660,8523595835),(1661,8052379075887457730083441367728132),(1662,1783487581959700529),(1664,6493974569610265034833),(1665,9076766467046702309459),(1666,982956430162043181591093780501),(1667,55530236387353),(1669,572019281391935567),(1670,69825498636320),(1671,90718098784357),(1672,6376087572),(1673,1116979577530286167),(1674,238708374383042582),(1675,436878302859436054),(1676,508960090515300369),(1678,53332152672285),(1681,1080973868241920017),(1683,7969822189595405762708),(1684,1121499673456427141),(1687,65289410566464070132859025),(1689,1121499673456427156),(1690,68723436593188),(1692,8855446084306689687696),(1693,8191327264457341788313),(1694,67076786634805),(1695,69822545387545),(1696,9076798002144061571207),(1697,12550709380),(1698,454903698095988761),(1699,74357129229057803179778183),(1700,17044108132369),(1705,9076870067984168173734),(1707,968373436022988947),(1708,1112492474403037348),(1709,65289669010057028514816133),(1710,71939609662750368669941926),(1712,72845344589573134576918664),(1713,534855084371945943980223701127),(1714,40135395934233),(1717,136347495342100),(1722,139099160911924),(1723,51682885287958),(1724,67103463518288104782012558),(1725,9076820523440800456902),(1728,314468809833471633322033012780),(1729,1842008535035191302),(1732,711652314142883973),(1733,436900846270406673),(1735,68723033915437),(1736,572019281593229374),(1737,3911061066180949385236),(1738,56630687899670),(1739,999917878962077875),(1740,62127776063527),(1741,609133602681357510002217107588),(1743,68727060865077),(1744,2515298598550835422096582739853378),(1745,309519165997490707126494281757),(1747,84023517582448072386084882),(1748,9261373532570816012438),(1749,999917878961578119),(1751,508960090515283985),(1755,572025879535558743),(1756,828761845627920457),(1757,434181),(1758,69826370846742),(1759,53331683172383),(1760,4990042282019698233650276585357446),(1761,262463237744553761983627837444),(1763,262470492037476332792856092678),(1764,508967237542551600),(1765,1008926177124515936),(1767,9335047910074916995096),(1769,7382818838),(1770,69825901010991),(1772,7969898762884168753285),(1773,572024230469533775),(1776,8389099540),(1777,119687567288493311217205314),(1779,38387305766268417840873500),(1782,4685981960860122873919),(1784,712772),(1788,53332622827537),(1790,55528894365704),(1796,572025878663061577),(1797,6912606216),(1799,7969822190145161552008),(1800,6912720949),(1801,9076901588234025877654),(1802,21104030036374498170841165133007650847),(1806,2150173129678439523142843855552528),(1809,68727664943181),(1810,69821538754582),(1813,68727060865044),(1814,563012082741321781),(1815,69827377856572),(1816,4686036006804967399511),(1822,65288783381669163635449991),(1823,262463237744553761984097738756),(1827,98530627489892761056911366),(1829,572019280452378672),(1831,43985364615193),(1832,34637837885448),(1833,6778429465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755172 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b2240cd7b0b69 0xe845b4422d8f42 0x108434083ef07c6 0x13ae57a89a687c7) (w 0x1e4c5178c7d06ed 0x8b22b3c7a1135e 0x159c4d3422d8e7e 0x18a2dac7a30acf)) (q (w 0x172601685b5041a 0x113a2e7cd231139 0x1a9c580444f802e 0xec232ec36d0cd2) (w 0x8b456146819026 0x8b603185b5058a 0x31d4403848d1579 0x8b42e442c597f2))) (q (q (w 0xa3e114828e845b 0x12362e585d309e5 0x1fe22dacb23134d 0x172619a8bf919f6) (w 0x1cbc33a830d0c7d 0x32fc27285730cfe 0x8b2186c67f0ae6 0x137a272c063104a)) (q (w 0x13944cb81231c56 0x8b418684510852 0xc36230879900c6 0x1e6421484ed132d) (w 0x23d2276c46109ca 0xd1430b83771a7e 0x18bc11680631b96 0x32fc2f084f509c6)))) (q (q (q (w 0x1cbc27684510b02 0xc3618687210cfe 0x9cc0318aef0459 0x1e644e084e3845a) (w 0x172e27a862e8ae7 0x189c0b7849d197a 0x12043c980550bc2 0x13b42288311102a)) (q (w 0x1cbc26f86e1096e 0x127c24d867f08c2 0xc363d18567061a 0xc342c984e3132d) (w 0xd341b7430d89ca 0x48c57f4311866a 0x18c591822c869b 0x127e18686c08903))) (q (q (w 0x138e0918af10ac1 0x10240a386a90b91 0xe9424089b909c6 0xddc24f85390756) (w 0x18c186822d0ae6 0x8ec65a40638f26 0x258468287f8845b 0xc3619a8bf91b1e)) (q (w 0xdde47b8611132d 0xb211ac2351915 0xf945b24481878a 0x366a1f2c3c5067e) (w 0x5ac04680931076 0x1cc40318ced08ca 0x13f42f4862e893f 0x13960b58d2689c7))))) (q (q (q (q (w 0xfb430f816f1639 0x280c01644ed8476 0x28621e2c3a1078a 0x298229ccdbf03f2) (w 0xb8c51145678c42 0x15ce22681e285c7 0x7d42eb852d14bd 0x18bc19382dd07c2)) (q (w 0x2ad44f887690c66 0xf862f983010e8a 0xec44f88c8f1021 0x175c10845939bce) (w 0x11362268d628423 0x111c3b48bcd1569 0x17262f785e50e8a 0xb22e9c1231b25))) (q (q (w 0xd040164137826e 0x1b1423c86f08683 0xdd61ba802c8c43 0x189e572850508dd) (w 0xb217bc2f705fd 0x9ec01642ff879a 0xf36502802c84f7 0xb21acc3590059)) (q (w 0x27bc016435d86ba 0xd6e1ad802c8c7f 0xb21dbc3b70059 0xd7c01643c38786) (w 0xd5e1ab802c86bf 0xb233fca250059 0x4cc016413b8276 0x4c6098802c8267)))) (q (q (q (w 0xb209cc1390059 0xcfc016468b8e5a 0xf3e1e7802c867f 0xb235bca730059) (w 0xc401643bd877a 0x1ae65b6802c8063 0xb2360cb710059 0x2ec401646cb97fe)) (q (w 0x1b46590802c8d9b 0xb2106c20d0059 0x34cc01646d599b6 0x1c5e694802c8dbf) (w 0xb2395cd570059 0x30fc016472d9886 0x1cee6dc802c8e5f 0xb239ecdd90059))) (q (q (w 0x2534016473f9ab2 0x31e063802c8e83 0xb1a184c3470611 0xd1c1c342c7868e) (w 0x3c6078802c870f 0xb21aac34706a9 0xac401645f78bee 0x17f62fe802c8563)) (q (w 0xb23a3ca170059 0xefc016475592da 0xa0e141802c877f 0xb22b8c5710059) (w 0xd1c18243938726 0xd1e290802c860b 0xb20a7c14f0059 0x1a6c01645218d2a)))))) (q (q (q (q (q (w 0x17462e8802c8d2b 0xb2113c2270059 0x16fc016403b8076 0x91e123802c8b7f) (w 0xb21b4c3690059 0x1824016409d813a 0x2ee05d802c8c13 0xb234dcca70059)) (q (w 0x32a4016420f841e 0xe461c8802c8eb3 0xb21f1c3e30059 0x344c4f4402d87ca) (w 0x54446e43e59342 0x32cc248856c8eb7 0x12463a2869f1bb6 0x13740c7456d908e))) (q (q (w 0x1d763a2877d13e2 0x10a456787a5133d 0x14f4236475f8f3e 0x6f415147678bae) (w 0xad40c0477394ba 0x1e6e0e7890c8f07 0x58c1ea83db0ff9 0x1ee600487b50fa6)) (q (w 0x99e3af879704cd 0xd4a3decd11031d 0x47431b435384d6 0xdbc3548e3e8c6f) (w 0x1c0433147c1866a 0xf5c41346638aba 0x1f1e08f8a348f8b 0x9ac55583d70f81)))) (q (q (q (w 0x146c29347c184e2 0x149e68783568a37 0x1a7c29383a10c89 0x15be365856e8a4f) (w 0xb9a0ddc1bb0381 0x2922173c4511ab6 0x187c69d46458ee2 0x3574149878a8f93)) (q (w 0x160438e85830db2 0xef2149c4510e6e 0x1ed210ac391042a 0x9e21c8cce110e6) (w 0x9e634f86a7195e 0x1cf20c0c10d0301 0x2dd400b43bd84aa 0x1e2e229858d0b12))) (q (q (w 0x2e6a3f0c7451c29 0x36045cd47eb87be 0x179416e8a9d0fef 0xa32401ca23156a) (w 0x6341ae428d8152 0x6366358d970b06 0xd76384871906b9 0x1d142b08ae50c25)) (q (w 0x2bfc60586128e13 0x20261158c988c27 0xdbc1b580dd0f71 0x7c206ec7050a96) (w 0xaec1e486558caa 0xa140ad836e902b 0xf6613583d886df 0xe6c2c5816b199d))))) (q (q (q (q (w 0x16540b6819c8737 0x12d416648198116 0x101a410c55d0ac2 0x81a191c32304a6) (w 0x1e744cf42078c42 0x20c63cc89a0905b 0xf3e1e7813706b5 0x20c44d18b371341)) (q (w 0x37638080dc9063 0x265c3c78c471345 0x1e54141899f04d2 0x2aac0de8a5c906b) (w 0x18a2420c99b05be 0x28640ab8ce10d62 0x266c42082711556 0xb2c1e988f312b6))) (q (q (w 0x20d441883ed01f2 0x18a63c789a28597 0x2b4452e42cb8596 0x21064698129106b) (w 0x20d6165810d1069 0x25c1b681ff03ad 0x128c32d80eb0e0a 0x13d428888930aba)) (q (w 0x267c10f86390c66 0x4dc3ca813111a6 0x4341338995106a 0x20c41e989190596) (w 0x25e1f688f307ce 0x25c0e083c91081 0x20c448c80f907d6 0xbe417e8aaa812f)))) (q (q (q (w 0x7fe18c86f103af 0x267c3148d9f132d 0x265a165c9a50f2a 0xf263c789a3018e) (w 0xb2c3ca899f021a 0xf244cf43e7934a 0x1da44d143c98f2a 0x259a1f5c3a10616)) (q (w 0x2bfc7118af5138e 0xc544d1825b039e 0x152c1f584070f1e 0xec2ae85610dfa) (w 0x4dc1b4804304ce 0x256c4cd83e70792 0xb2c3ca899f012e 0xd6a04bc831134a))) (q (q (w 0xc6423842cb8682 0x10638a80408793 0x15a21f3c5eb149d 0xfae54a854d02aa) (w 0x2f12238c0490f6d 0x2ee43d98c8f0a82 0x1abc056886110ca 0xc062f983008947)) (q (w 0x128a2a0cbc70dd5 0x2ad4193838105ba 0x128e3a289f10ed2 0x297a2a6c5450abd) (w 0x4ec0f845698292 0x142c37546298136 0x21c0b6819a8d5f 0x168e09185a28e2b))))))) (q (q (q (q (q (q (w 0x26b2415c82b01f9 0x188635e86211b32 0x20d620e850308d1 0x2106269891104b5) (w 0x11ce23984cd0ddd 0x12e555804b1431 0x152c024812b1451 0x20d42b08ba901fa)) (q (w 0x126285841d00d6 0xe207ec03f08ed 0x1fec3e780251b02 0x1d5c01640398a92) (w 0x1bbe3fd882a899b 0x7b213bc12b04ed 0x134460741ed85ba 0x346c444d188de))) (q (q (w 0x262461c89b88eaf 0x2fe41c887fc8ff7 0x11c0278c0e8723 0x263c5328a50808f) (w 0x2aaa027c16d0ac6 0xa32388c3dd0e22 0x84238482b9c12 0x205a234c46f08d2)) (q (w 0x11be45f8881171a 0x13b410986110f4d 0x1ea2238c1b30476 0x2d8a276c14702a2) (w 0xbea3d4c3dd0b6e 0x8fc53048178a22 0x94c3f988929087 0x269407d821b14da)))) (q (q (q (w 0xdd43b880968fe7 0x212e2f78df8812f 0xa8407a885d12c9 0x1c1c2c983ff0456) (w 0x224c42582cd00ea 0xb74324864f013a 0xb8c5118ab511e6 0x266c0ba8bf90e8a)) (q (w 0x10ac39d8981108e 0x164e1ba89970eb2 0x25e4d287f3012d 0x36bc44945938b26) (w 0x90412988d318ce 0x12923acc7710496 0x1012252c0970ee2 0x234c2fe826907be))) (q (q (w 0x25c5fc88f3094a 0x1e744cf8375132e 0x224a252c5931346 0x18bc4c08511013a) (w 0x265c2fe826904c6 0x268c3ce899f06ea 0x18ac01d84a50b26 0x98c4c0403b9062)) (q (w 0xec6338997013a 0x129613480970ee2 0x267c25288171125 0x12962c989a30f3a) (w 0x10c424842b0d99 0x12941ab810d06d2 0xc2c1ba89971336 0xec2f785931346))))) (q (q (q (q (w 0xed41dd4369812e 0xc7c67289350d46 0x323c04e88111126 0x1a6c0d384271302) (w 0x9a403c81e70d9a 0xf342fe83331742 0x319c1b488d3026e 0x1d6401d85e50bde)) (q (w 0x1a2c185879d133e 0x266c5fc85931346 0x25c3b88375132e 0xec3af89948077) (w 0x17e454a403b812e 0xa0434f86ab0c02 0x2ad44f98b9b050e 0xf7c4d389ab1c4a))) (q (q (w 0x2b041ad409d97f2 0x2740a7868b0616 0x50c27288f507be 0x27609c83750342) (w 0x9a44d38c470131 0x26420083568133 0x2744da878f029e 0x26609c8375034a)) (q (w 0x53c1d085c30cf5 0xc4048830b1306 0x269a04cc3750132 0x1a6c4d3409d8e76) (w 0xdd41b4c30b034f 0x53c1ba809c879b 0xec04c8a45079a 0xf3638287aa8133)))) (q (q (q (w 0x270c2ad84d10361 0xdbc0d8c9dd0f62 0xf365118905079a 0x1e5c01883a100d2) (w 0x12945118992894b 0x13943cb80310742 0x16441de81a5029e 0x4e404c82550f3e)) (q (w 0x12aa04cc03b06ea 0x164439683bd8f4a 0x269a252c37504aa 0x53a2c9c433181e) (w 0xdd43ce85c3813a 0x1a2c185835a8cf7 0x1dc433d87a68eb3 0xdd409883410eb2))) (q (q (w 0xf8c096467b8e72 0x53c4d3867b136a 0x1cb452283410eb2 0x26425288af0262) (w 0x13a21f1c3750076 0x154c3b8873b148a 0x90420089a70562 0x1cac3ac814f07c6)) (q (w 0x22bc09883410b8e 0xec04c84a506ea 0x19ee13e828289d3 0x7141c282631489) (w 0x13a44da867b0576 0x10041418269134e 0x171c1f1824b0482 0x129445781310e56)))))) (q (q (q (q (q (w 0x1cb21f1c0990076 0x26c42cb80bb0802 0x26425288af07c6 0x36aa04cc03b06ea) (w 0x5b40d183e389de 0x290c1ef8a10894b 0x26d44d786bd094a 0x28b43c989a90f42)) (q (w 0xdd403185970f32 0x18042fc8a5e894b 0x388c31083a7075e 0x1d142878a23169a) (w 0x178445e44e98d7a 0x13a44c184530b06 0x290c4d5816d17f2 0x13a60798253112a))) (q (q (w 0x13a44d4841f1989 0x290c0b6800b002a 0x1b5c04e8982883f 0x6bc22d85bd0e42) (w 0x113204ec7710e6e 0x13a6005844d8862 0x11d60b684751485 0xf7c1d383af0fc1)) (q (w 0x114c4c18a23088e 0x2744d484750866 0xdd45fc841f135e 0x3cc521824102da) (w 0x10cc58389a6813b 0x260a079c9830a1e 0x11342de436986d2 0x2c67889a90e6e)))) (q (q (q (w 0x114c2c181410bc2 0x26bc1ef877102da 0x2740a783690f3a 0x276521824106ea) (w 0xda626184bd0909 0x15142008b6b06b5 0xdd42c3870f0e4a 0x5b404e89b50e6a)) (q (w 0x114c079812c883f 0x26404e89b5083e 0x27612988950076 0x3ce13f80810545) (w 0xd5c13484211829 0x26a420089a706ea 0x1c34391835a883f 0x19e418980be888f))) (q (q (w 0x111c079806708b2 0xdd4200835704d2 0x116c12988950482 0x6540cc841f0e6e) (w 0x2640b6809d148a 0x1a2463c409d8076 0x53c51189b50f2a 0x3ce1d0830b0382)) (q (w 0x1c3c392826906b1 0x1a40cb81af054e 0x1bdc344419582da 0x1ae422d87370cea) (w 0x6be34585c28333 0xcfc152865b16a9 0x540cc835904fe 0x2c60483151306))))) (q (q (q (q (w 0x1d444c18407035e 0x3ca0ccc4a506ea 0x116c0cc81c10522 0xdd43a884a5002a) (w 0x1c9c64287fc81e7 0x378409381150f6a 0x288c4da8795135e 0x7040a788d505da)) (q (w 0x2fe41d0830b0902 0x6bc1ac41279356 0x9a444a865b067e 0xa1c70582a10102) (w 0x49c203831506ea 0x10c00a80f31352 0x2061ba87511306 0xdd43a881a71305))) (q (q (w 0x3ce01d8099013a 0x144c093ca231369 0xe8418583c3029e 0xec04e808101e6) (w 0x6c2040c099002a 0x264a04ec0691446 0xe8404e88f113e6 0x382c0ca89ce813b)) (q (w 0x273a079c06913e2 0x3cc70588f907be 0x2dea079c069032a 0x1e940798315120e) (w 0x1784308860f013a 0x33dc0d18dab010e 0x1e7c2c88751029e 0x10c0b6808104aa)))) (q (q (q (w 0x20601d83750132 0x18bc48380c91145 0xc541ba80870c66 0x21dc04688a28133) (w 0x18cc31789070192 0xdd43968099062a 0x172453a8c828133 0x32c431873b1416)) (q (w 0x17845fc886f10ee 0x288c1e68992813b 0x4e401884e50742 0x2642f08dab013a) (w 0x26603483750e5a 0x264c4518c5b11c9 0x1204079ca23013b 0xdd4018808d0742))) (q (q (w 0x264c39d89c2832b 0x216c367419986ea 0xa8c19082871002 0x1e9c134877d0dc2) (w 0xe84203835707a6 0x18ac4268a23015a 0x1d1418a87610e72 0x1c9c5f041a390ba)) (q (w 0x1b2c3d388d10dc2 0x21340d1886f11e2 0x66442e8a0b189e 0x18ac1ba80950186) (w 0x65c03487610e72 0xd6a0ccc099032a 0xac42c5870f0e4a 0x288c48383a10bc2)))))))) (q (q (q (q (q (q (q (w 0x6c44c941a386ea 0x66402180590346 0x1a404c81970322 0x316c4784099862a) (w 0x274505829d110a 0x264125824104a6 0x14343ca889c8133 0x16a20ccc639162e)) (q (w 0x202431c863309fe 0x68e18b87270ffe 0x23c444888d10636 0x90412981991312) (w 0x6665fc821b0496 0x4c40d3c0c71309 0x17c043808d0196 0x6be1ba8795172a))) (q (q (w 0x10cc0b385531769 0x142c57580cb0c5e 0x65c3878a1e8363 0x101c1ab83590f12) (w 0xccc37f87690742 0xa8c1b5814304d2 0xdd417782f118a6 0x237a148c31500d2)) (q (w 0x2f8439382ef8f2a 0x30c043808d0362 0x30e426873500d2 0xbbc3938c5b17c1) (w 0x6c64268761189e 0x24ac20383a10ad1 0x220c674872707da 0xc7c31c862f09ae)))) (q (q (q (w 0x30c0d88b1715d6 0x2fe4627884d0522 0xc54034876106ea 0x3702061c199035e) (w 0x9fc33881e10026 0x1a243a088150212 0x64417289f70546 0xfb43c4878704d2)) (q (w 0x101c1ab820f01f2 0x4dc2408795088e 0x26439a81990186 0x1d8439c862b06ea) (w 0x83a009c31500d2 0x249204cc3750f2a 0x1e541134005800a 0x22640d188f88187))) (q (q (w 0x21343b08c4f11b2 0x154c59a85848213 0x86c0c587950956 0x165404887350186) (w 0x22120c8c0130116 0x23920ccc8a31416 0x18e412584ff0fe2 0x21dc3968a9717be)) (q (w 0x2fe4505822513ba 0x1c9c40141a386ea 0xa740848a970c66 0x964425821b0496) (w 0x241447d88ef0e5a 0x66418d83170346 0x4262ca837517f2 0x1574404884b0071))))) (q (q (q (q (w 0x218c447801d109a 0x1cb4086813710ee 0x4240f9824109ca 0x165404580930322) (w 0xdd45fc80130122 0x21f2009c0810076 0x91c396841916ee 0x4262ca83750482)) (q (w 0x64643b8a0b11dd 0x9644e78a0b11f1 0x71439541a38322 0xa0c2d883b710fa) (w 0x62c0c983850d2a 0x4240d180990186 0xdd404885950116 0x33845508de08187))) (q (q (w 0x1da43b6874905b2 0x4c414183a11876 0x9a43b08bf901da 0x12ac3ca81908213) (w 0x134c25985688317 0x18cc31c874905b2 0x30ec67487690eda 0xc404683a10902)) (q (w 0x2363b0837517f2 0xa0404681090315 0x23603482a7054a 0x36ac2c581970d29) (w 0x18cc57d85e10e6e 0x164043816d0c72 0x4dc24082828323 0x21c67481908327)))) (q (q (q (w 0x9fc0618375011a 0x9a40c98e0b054a 0x1b72046c069054e 0x6543ca861f0716) (w 0x14841e181c10a2a 0x3c09c803106ba 0x6460b5824106ea 0x162c1d0861f01e5)) (q (w 0xdd41ae86950506 0x16ba079c16b0326 0x175c09f8b17075e 0x18bc5a68cf91446) (w 0x160c3e485e1013a 0x16462780f3032e 0x5ac0c98761012a 0x1cec43440598322))) (q (q (w 0x164043810910de 0xa04061808d0322 0xa94705826904fe 0xec1ba8013054e) (w 0x1822009c0690102 0x2f3c24240598786 0x5b40b38595031a 0x23e41f08c60811b)) (q (w 0x18e427a808c813b 0x2741438a070866 0x11845fc86e10f2a 0x191c0a1837508ca) (w 0x4e4627873d0436 0x18e2046c7610b2a 0x27602f80c71662 0x2740b682970119)))))) (q (q (q (q (q (w 0x165439e821b04a6 0x118401d80130272 0x86c59a83750102 0xec04085950e7a) (w 0x87c06f8484811b 0x29d400e84150826 0x1adc0ba8005011a 0x59c04080130b2a)) (q (w 0x12aa00ec03b02da 0x1b02046c5370516 0x114439b8cbb061e 0x30c33e809c8187) (w 0x4e439e821b04a6 0x59c0b6801d011a 0x4c2ca846106ea 0xff200ec03b0102))) (q (q (w 0xff2046c59508a2 0x4c4046800514c6 0x13ec0d08ce90272 0x165435b8465003a) (w 0x20401d837502ea 0x175c166401d8026 0x2fe41c4821f1926 0x2be427b8bb8811b)) (q (w 0x1524046809d956e 0x1a3425982dd0aba 0x18bc3198bf915fe 0x2360868de10bc2) (w 0x27631784b30139 0x7401d81750119 0x844166408d8102 0x261a061cbf905c6)))) (q (q (q (w 0x162c219845b169e 0xe5a06fc9930e6a 0x17c43e981630706 0x108c04e84770012) (w 0x2fe4021816d01be 0x15142b0868d02ea 0x15742a585490e02 0x1e54255400985ba)) (q (w 0x5d4061800910ee 0x158425a868d0076 0x157437e876905ba 0x4e4086808115fe) (w 0xfe410b40098262 0x22021c0af0146 0x136a004c01d011a 0x26f40e4850b0726))) (q (q (w 0xdc18a81e703e2 0x1e542408193080e 0x1641ba89210a26 0x26f410f8ac4811b) (w 0x1e5404688d711ee 0x270a046c3750e76 0x62c04688f707c2 0x313c1ba8bf90e76)) (q (w 0x69c02f408d8ec2 0x23c41f089930f2a 0x15e40b3816d011a 0x2fe40cd81a502d6) (w 0x2363b08c4f06ea 0x264a04ecb170b9d 0x66428688f107c2 0x2743ca8761189e))))) (q (q (q (q (w 0x86c12082530c72 0x275a046cbf9011a 0x2404640df8482 0x20401d8013003a) (w 0x234417d88908013 0x235c17d88968027 0x1e7404e80130d36 0x240a7830b06ea)) (q (w 0x1a6404a40138102 0x5ac06f861d0062 0x2e8424681e70392 0x1d1c3a0879d0e4a) (w 0x92c3aa83cf0bfa 0xdd41df8013026e 0x53c185868b0076 0xaf44f240138012))) (q (q (w 0x10a00ec8df11fe 0xd043ac404384a6 0x2aa046c3750262 0x21c05183f30162) (w 0xb22043c2530016 0x174401b80a38606 0x21c255803100b2 0x18ac1df865b080e)) (q (w 0x1e74046830b0102 0x53c6ba801304a6 0x101a043c3750012 0xc402c80370146) (w 0x1c5419f84ab0cb6 0x21c09b83cf0bfa 0xdd400982530f3a 0x35d4185868b0076)))) (q (q (q (w 0x4e004814f011a 0x241201bc79d044d 0x220a043c8a30996 0x94c125829d081a) (w 0xaf42888884811b 0x17c043808d0c72 0x86c12082530f3a 0x2040098461006e)) (q (w 0x1e3c01d8009029e 0x25da004c009029e 0x4e2ca87510e5a 0x26fa043c1310595) (w 0x282c480408d8012 0x1cec4c7859509ca 0x24040803b06ea 0xa1c1b940a38272))) (q (q (w 0x13fc2848511152a 0x227c60e8bc50c6a 0x68410d82530286 0x27545fc8595006e) (w 0xf7c2f987590666 0xde1ba80df1202 0x2ae12983030645 0x2ac44f82250655)) (q (w 0x24042f98037131e 0xb245d080df05da 0xc2c1df85d10062 0x4e402c80a3029e) (w 0x24cc040803b06ea 0x298c2c340378012 0x5b4499898f14ca 0x1c941ac40a392ee))))))) (q (q (q (q (q (q (w 0x4c457c80a30e1e 0xdd439f8357021a 0xa52055c0090076 0x2fc2de8a470e6e) (w 0x298c232814109d2 0x2be44c78a65009e 0x434098897702da 0x24cc040862b06ea)) (q (w 0xdc13e82b90076 0x2c6046800913d2 0x2fe0b3816d12ed 0x2c40d0869b14c9) (w 0x2ac01d80bf06ea 0x23400489e9006e 0x37e21088288163 0xac427285c10b09))) (q (q (w 0x90408040f386ea 0x25dc2a9872b01e6 0x2994009808b0496 0xaec05880df131e) (w 0x2fc1ba80ab04fa 0x23401d89e9006e 0x2ae004889f0102 0xe841858a23029d)) (q (w 0x244f480ab0163 0x108405886cc8157 0x2ac1298013131e 0xdd44f4808d006e) (w 0x1a72009c0090076 0xdd4129872d0e5e 0x1a1201bc7a10b2e 0x1c9423d408d844e)))) (q (q (q (w 0x18c1ba86df0342 0x2ae2b887310b2e 0x3ce2de81410899 0x5b43428a630b06) (w 0x90420080bb0956 0x1cc42cb862b011a 0x5d403180050ae2 0x34e424241018f42)) (q (w 0x11ca084c57f0282 0x70c0848d970b8a 0xcfc34286b51742 0xc4055871f0e4a) (w 0x142b887170ba2 0x3401b817500c6 0x176409c84e500b2 0x1e841078799006a))) (q (q (w 0x232006c3750b2e 0x1e84080800d0802 0xec00980630ae2 0x26fa006c0810c56) (w 0xc2c0a783a114fa 0x4e3c9879513c2 0x3201aca71137d 0x712009c0090026)) (q (w 0x29c432240379a86 0x227a046c9e1137e 0x87c11589010086 0x18ac55b86390bc2) (w 0x10e47089e10a16 0x29943ca87930119 0x227a046c009001a 0x23844c784fb1b5e))))) (q (q (q (q (w 0x23404c83750bc2 0x343c980090102 0x38f2055c03b02da 0xd4055410184a6) (w 0x343c9864513c2 0x9a462340358012 0x1274055c5d1137e 0x27844998329006a)) (q (w 0x2400687930c8a 0xdd400980870076 0x13c5318042806b 0x21c01a89770b06) (w 0x2fc04c893306ea 0x23432289e10156 0x343c980810026 0xa0a01ac03b0012))) (q (q (w 0x28c098872b006e 0x1c3c51089bf14e2 0x2ac05f8385006a 0x191404c873513c2) (w 0x340098793011a 0x343ca803b0012 0x1da2006ca1d0013 0x28743a28d0d03a6)) (q (w 0x16b410b401393d2 0x158c0dd82350a76 0x2d41db84810012 0x90449987a70382) (w 0x8ac68640358616 0x23844f48009006f 0x172c01a403b8902 0xf0c28a803b113e)))) (q (q (q (w 0x242f5862b1266 0xf4c3bf403593d2 0xcbc4f384070e8a 0x242f582410f3a) (w 0x2a43d3403b86ea 0x244f4862b0076 0x2a4004403b806a 0x67c04585a08087)) (q (w 0x9042d689770336 0x13e004856306ea 0x22040c169109d 0xe4c01640878002) (w 0x4c3d388e1064a 0x9841ba80590f86 0x10c0a780090506 0x2382009c0871362))) (q (q (w 0x13c2d685f7006e 0x26c401d889f0026 0xdd4004808713d2 0x278429389be8027) (w 0x53c141879504d2 0xb600983750f1e 0x26c401685dd1201 0xb600487970f26)) (q (w 0x26c44708d1d1201 0x79c0e48740806f 0xb6043802c8077 0x26ba021c28d0011) (w 0x2d2c47c401d803a 0x242f588bd00c6 0x23d2027c009006e 0x13e004804f1696)))))) (q (q (q (q (q (w 0x1664828d1d11c9 0x2400e804f136a 0x240008043005a 0xa0c5d0803a803b) (w 0x1b7c05d833f0496 0x2a400e802d0f4e 0x41f2401d8012 0x101a01dc0090ac6)) (q (w 0xcc604827d1656 0xb41418375034a 0xea021c01d04aa 0x7401680430b3a) (w 0x10e63e89be803b 0x44f0804f93d2 0x1d64183808d829e 0x266016800906ea))) (q (q (w 0xb4004879f0119 0x1b54255408d8f46 0x2612040c0810b3e 0x28e4d389c31056) (w 0x17ac4f289fb1325 0x26a46ca89828157 0x50c05189f50156 0x53c13480310336)) (q (w 0xd0404080630f32 0x4c1ba82410132 0xa0c016808d003a 0xc7c5c040318012) (w 0x26a44c188950177 0x18ba05fc9af136a 0x2fc04e80a30156 0x20401884ab0a7e)))) (q (q (q (w 0x4c0318799029e 0x90404c8341011a 0x9a41ba8009003a 0x4a00ec02d0506) (w 0x4e00e802d0f42 0x1e84009802d0075 0x44f44013803a 0x743d28012805b)) (q (w 0x288c3cb89e88027 0x53c1d080090002 0x763d180130616 0xc63b684e31b45) (w 0x49c01dca2300b1 0xd601a89b08103 0x53c24083a10101 0x4c00487710616))) (q (q (w 0x44d84081803a 0x2044da8793011b 0xda040c01d0012 0x12040048793010e) (w 0xea01bc013003a 0xc2c0a784810742 0x2404080370026 0xee0588012806f)) (q (w 0x1e544f08375018d 0x400e8037006a 0x24009830b029e 0xd60048001137e) (w 0x27940e082ed0061 0x1e4c3d0800511ca 0x2fe401d803500c6 0x12041d0800902ea))))) (q (q (q (q (w 0xc6009830b029e 0x53c1d08793024d 0x7400980310616 0x25cc34f89a68027) (w 0x4c0464035863e 0x26004801d0062 0x26004810d0019 0x245a006c2410a2d)) (q (w 0x1074211883902b2 0x27b42f185e91be2 0x27742a3800917f2 0x4343e688228027) (w 0x247188241143a 0x69404988a2803b 0x2874319810d044a 0x319c02c89050496))) (q (q (w 0x264c2cf801d0ac6 0x1e4c1bd8e310026 0x67c54681648027 0x23e40868a410b3e) (w 0x2d2c50e821b130e 0x4c4e78d0d1c12 0xdec03180090dc2 0x20ac58240138f26)) (q (w 0x4e3c9801304ae 0x18c4e7815f1385 0x763c9800913ba 0x2a342168165033d) (w 0x1e8451d8983001a 0x10ec586400d86f6 0x23543d089af001a 0x34403189a911ea)))) (q (q (q (w 0x2ae400e8a2b0026 0x363d180090a8e 0x4e4e78e2d1385 0x76716899d11ad) (w 0x7446c8c9b136d 0x243c98012803b 0xc612b801380c6 0x20ec5ac83e310dd)) (q (w 0x23c4120816b08ca 0x260c4c386bd1416 0x95c2cb837b00c6 0x12ac0b38440806f) (w 0x741258a8d0ea2 0x18c0048031006e 0x34418859706f6 0x1e8c12b86e10e72))) (q (q (w 0x7406f89c2803b 0x1e8444e40318f26 0x2c12009c0130062 0x40425540318f26) (w 0xdec031883b16b2 0x24ba01bc2530b2e 0x1e4c472803719c6 0x165c1bd80310dc2)) (q (w 0x118439c800d1062 0xc60098253003a 0x142c31c821f11ed 0x279201dc16b14e2) (w 0x118401b803b0f26 0x20c40098031003a 0x4e3d08739001a 0xc63d187931369))))))))) (q (q (q (q (q (q (q (q (w 0x29c44e440138026 0x74031800907a2 0x1e844de40598f42 0x22f44db408180b2) (w 0x204009805900c6 0x2d646d58094810f 0x221204ac24108ca 0x18c04a88f90176)) (q (w 0x256230859706f6 0x50c0b5891711f1 0x2560318009012a 0xec53a8ce3118d) (w 0x2541298037093e 0x141bd80870bc2 0x20c42cb817500c6 0x1e842308739001a))) (q (q (w 0x282c00e80130102 0x1602c880f0026 0x240c272810d0c75 0x1e642cb837b0012) (w 0x1439c828d1062 0x27341328008801b 0x143cc800d00c6 0x98a002c005147e)) (q (w 0x185c6e5400d84e6 0x12ec00840138c3a 0x79c60880eb0b76 0x26c1fd840303e2) (w 0x92c3a88bd6803b 0xf742474037800a 0x1663528cd48077 0x1952040c0631331)))) (q (q (q (w 0xaec17f809f01fe 0x6cc09981ea810f 0x11dc1bf8408812b 0x266091892919de) (w 0x28e438879d0955 0x146a055c01b089d 0x16542b940b18a62 0x4e30880128177)) (q (w 0xe7205fc2390951 0x186c14940c7895a 0x37e63e828c81a3 0xb9a080c4b70cd5) (w 0x1a343f741098b2a 0x4c611d82ac824f 0x85209cc68d04f1 0x8e4159413f8472))) (q (q (w 0x5665fc87b8829f 0x4da0afc12308b9 0x5bc238413785a6 0x59608e828e82c7) (w 0x2cec0fb82010c65 0x38ba0b4c2871c22 0x32c20c5c3ab07b2 0x22a4434418d8e66)) (q (w 0x63443e88630012 0x6462558419082a 0xc44555804502b1 0xb7c16e8773037a) (w 0x297409581171746 0x218c43482730002 0x28e00481750146 0x25da0c9c3df1431))))) (q (q (q (q (w 0x21fa051c0a3000a 0x65643480a31ca6 0x25dc06581c709bd 0x8343d188ae8197) (w 0x28c43f89770196 0x65410640cb832a 0x21fc1de88af0ac6 0x406540a38146)) (q (w 0xfaa051c0a310f6 0x36dc587832709b2 0x65e3a285eb0942 0x6663168bf70f69) (w 0x66e0b58a650b05 0x67e03180051171 0x1c6c38e80570735 0x1b7410b82130e16))) (q (q (w 0x5ac39a861f0ca2 0x196c5de41a1846e 0x68e199833f06da 0x14e075805301cd) (w 0x64a073c00104cd 0xce41a840eb8286 0x6e41a14193821e 0x69e38e86dc834b)) (q (w 0x1aec3818c5f15b1 0x6be1438b0b169e 0x6c61ef860517a5 0x210a075c0eb11e9) (w 0x15c10b41b98c3a 0x2e406540578b06 0x84c10b81b3036a 0x236002808c8173)))) (q (q (q (w 0xa6015802914b9 0x2a6a065c7f50cd9 0xb0c24c41bb874a 0x70e32086a51a6a) (w 0x716151806d17c1 0x270c0e3c2730ec5 0x26f400680088393 0x80659288c283ef)) (q (w 0x4400d80170329 0x5c00880a2841f 0x99448140118036 0x262200bc9eb139a) (w 0x2344ca401b91b6 0x8462858dbe811b 0x84450c81f90c5d 0x168a108cac50a16))) (q (q (w 0x14e431c421587a6 0x15f43288010844b 0x896112862e844f 0x13ca115c4430cc1) (w 0x14c07480a10166 0x2de05b80108167 0x2b6211ac3ed0341 0x8452e42378d76)) (q (w 0x860148ba90046 0x2a3470787510321 0x363c30940238b2a 0x50c36e4191866a) (w 0x2fe4249817e848f 0x181c2b3801084a7 0x54051423f847e 0x238a007c019001e)))))) (q (q (q (q (q (w 0x2fe44d989d9004a 0x23f435f822a802b 0x1da4352890d0df6 0x6657981490eda) (w 0x89a115c2d50ed9 0x93c04f80a101f2 0x95e0a68462849f 0x22da130c08d1169)) (q (w 0x98e45888bf14e2 0x324a13cc43f10a9 0x2882141c5e1156e 0x9ac52e41a7834e) (w 0x59c00e81948517 0x24c54088190046 0x261c44c824b026e 0x267410884cb11b2))) (q (q (w 0x95c0b489cd1172 0x238a011c78f001e 0x1e20b3c9030342 0x33342ae87750696) (w 0x2ae40b381959b1e 0xcd43b8828300f6 0xf4c1438c630e6a 0x9040d341679c22)) (q (w 0x1cd43b8890318ae 0x1c7421981ae8343 0x69e39a85850b06 0x144409b8a811109) (w 0x178430f862f118e 0x6844ce829d034e 0xf4c0b384610b2a 0x59e48b81431c22)))) (q (q (q (w 0xa0c0d0c5a7034d 0x15720d3c7710e72 0x1dc403d8195060a 0xa1c6318735066a) (w 0x15820cace1107a6 0x1f1c0a3815111fa 0x4445382c7095e 0x65430d861f0c2a)) (q (w 0x50c0b381a708c2 0xcd43c789171192 0x16546d441678046 0x1cd40b582350dba) (w 0x65611d861f07da 0x23f43fe86c71b91 0x1a940cc88e7062a 0x15742b08bf7080e))) (q (q (w 0x1f1c33981bb0eb6 0x214409183c5069a 0x236411d81951172 0x23e44ce8d8f07da) (w 0x8c0b389c5139a 0xcd45fc878f0e72 0x59e08b8bf68047 0x384413c802102b1)) (q (w 0x9c406e4199922e 0x363c5fc8a5d0aba 0x1dd20d3c287066a 0x56400c804d0bb6) (w 0x40cc81a70256 0x384419a8d8f1c5a 0x660b38169122e 0x5442b086a511f9))))) (q (q (q (q (w 0x48c1a680990f8e 0x38b448b81670032 0x8c21489991336 0x1e3c3b88001066a) (w 0x187c0ca81a08033 0x245c0b4814311fe 0x267400088df01f6 0x272402f89e308c2)) (q (w 0x6639c878f0032 0x644d488c9134d 0x1dac64a40198f2e 0x266124847c8047) (w 0x13e4039843908d9 0x9c428588fc81f7 0x15840b38225175e 0x4a410f81c714ba))) (q (q (w 0x77a095c33506de 0x4d405381090976 0x3440808011085e 0x11442ca8259068a) (w 0x238c12582111322 0x640f9812b0f1e 0xcd44bd89c0814f 0x12c0af863a81a3)) (q (w 0x34441f877482a3 0x264428581ff02a2 0x240c4ec816b0cee 0x643b880a70f1e) (w 0x76c4b340a78ac6 0x8943db84fd0a0e 0xcd45fc836f0422 0x3460b381e51b76)))) (q (q (q (w 0x32c0ac8319019d 0x33e6708aab1676 0x7940b380d10c46 0x158c3b880a71b1e) (w 0x36ec19a817517f2 0x5463b882e0814f 0x75c18c83db05ed 0x1fe20afc3350502)) (q (w 0x2fe40b387af0c46 0x36ec1b7815f02d3 0x269a0cac3351b1e 0x5ac33b898314e2) (w 0x5444d9819511ea 0x29e00c80a71356 0xfa420d810d0a99 0x165406084851032))) (q (q (w 0x24c29580a108a2 0x238c45089910496 0x4ac68c82110f1e 0x4430f85e10032) (w 0x306053861b0c2a 0x1dc4060878f18ad 0x50c30540c1814e 0x96444481371676)) (q (w 0x7940b38ce10b2a 0x188c55b8283118e 0x3044ce8d8f01a2 0xcd45fc80190ee2) (w 0x29c30f85e11b76 0x23d40ca89b28033 0x187c00c89ab02a2 0x1e3c4614019814e))))))) (q (q (q (q (q (q (w 0x29e00c825701a2 0x50c1f688050e9d 0xbd41d080031142 0x545018025107a) (w 0x315c4ec890314ba 0x1dc43c788c3060a 0x214419a8bf9001e 0xe05387390032)) (q (w 0x1143dd817b0ba5 0xa9427e85070a22 0x75c18c81ff1b92 0x33845558b3b0196) (w 0x188c6c781e502ce 0x2fe43b880a70006 0x1ac2001cdbb066a 0x562048557028e))) (q (q (w 0xc1848673134d 0x12343b740038032 0xc0fb805e8033 0xe3cb80030a46) (w 0x102400a82b519f9 0x363c067401597f2 0x188c19a80d11b76 0x5d43c7842902ce)) (q (w 0x26544cd895b0ee2 0x265a012c0010006 0x48c3c7842906c2 0xc00080251166) (w 0xc325800301ce 0x374c1e982368007 0x22012c28706e2 0x8340a840a78006)))) (q (q (q (w 0xc3b88a670ac6 0x91c01240c1814e 0x298c6a340258e6a 0x23c00e40cb8956) (w 0x30410689b2819f 0x29c3b88a670ac6 0x5f42ae40c18006 0x15145df40d19c16)) (q (w 0x2e4a0a8c1431306 0x2240578067049e 0x33c2558a6302e2 0x4fc0da865b0e9e) (w 0xdc2033c4810d96 0x5ee3178dbf03f2 0x2bfc2b086e90f35 0xb6c1d841a18a16))) (q (q (w 0x2c04137874906de 0x311c13a8af50eda 0x204c0d088b70d3e 0x22ec5fc85e7123a) (w 0x69e31c863309a6 0x69c1ca8a6b1965 0x18cc31c84d30a0e 0x158c3b88bf91176)) (q (w 0x83400180c1014e 0x6820d3c5630006 0x68627e855d0a92 0xdb419d86411601) (w 0x179c2f881f91b32 0x5ee317817b1b7e 0x1db413787490d01 0x1a7c6238af503b6))))) (q (q (q (q (w 0x2fe410f817b116e 0x74c118417b83ca 0x1db413787490632 0x311c57a8c9715fe) (w 0x29c0f288b70d3e 0x6be00180c1034e 0x22dc452869f02b9 0x22c4440810d00ce)) (q (w 0x6bc28585110342 0x3c0bd88a707da 0x69c05380c10436 0x158c001820d0006) (w 0x8340bd88a682bb 0x178430f80090c66 0x3042b1800302ba 0x20cc35f8e4682bb))) (q (q (w 0x1edc3338dd30306 0x201c63a8145029a 0x32c2d38d40828b 0x13aa065c00f0956) (w 0x961f680250e86 0x158c0a288f503aa 0xa1c03d8c0312be 0x26a400488b50e6a)) (q (w 0x5160ae80c10006 0x2162068c31d01a1 0x1bfc6e9852d165a 0x5340fe83d503ea) (w 0x3441438b1918d2 0x34401288f481a3 0xa1c03d81450436 0xc4d48009116a)))) (q (q (q (w 0x5744af80c10e6a 0x9fc0438728804b 0x1c9419f8c690b16 0x7cc39a83330e46) (w 0xf541ed87f880f7 0x1a9c01140d18cd2 0x21b406882a9063a 0x8e4038b97029a)) (q (w 0x7c420182eb09e5 0x29409d863f045a 0x2efa052c27b127e 0x294c0bf89830286) (w 0xb2436c80a5092e 0xe2c56c80cb0382 0x1c7c392833f0682 0x1cd4001800f0e72))) (q (q (w 0x32e47a83ed116a 0x1f411380bf1129 0x294c0c281711306 0x3c20a2c10d068e) (w 0x85c052c0a5016a 0x60c314814303c2 0x15ac01a8083112a 0x3c39c85a71306)) (q (w 0x23d41f688b50ec2 0xd7a078c93f0902 0x60c13481431c26 0x19c44a807d1136) (w 0x120439a800f08a2 0x24fc07883ed028a 0x1572078c8f5116a 0x125c529817f02a2)))))) (q (q (q (q (q (w 0x1dc401180cb01e2 0x257c06087350006 0x22d401286591356 0x287a011c15d014e) (w 0x114422d85a702e6 0xd040d1810300f6 0x7cc0078725067e 0x7203dc481029a)) (q (w 0x1c3c1ad835f0066 0x762408585198a 0x32e39a85930b01 0x3a427984bf01c1) (w 0x16c02a86d90806 0x154c20b8ad906b6 0x32c38e870f0aa2 0x743ab808701f2))) (q (q (w 0x20c0c084810e6a 0x3c39c85a71306 0x19e200ec003116a 0x1c7439a8ad91672) (w 0x14c20b40cb8e42 0x2dac1ad8403019e 0x1b6427980a10a56 0x1c3c2a285530196)) (q (w 0x120439a858b110e 0x13d4072405388a2 0x1a7c66c86eb062a 0x11fc1fc80e88197) (w 0x1aec33c85430082 0x18402a89a70196 0x114439a834700b6 0x100c68086ea8083)))) (q (q (q (w 0x2b6434f83570d76 0x15427389a704fa 0x156228805b00c2 0xe7c3a986db15b1) (w 0x3fc08280a103d6 0x21c07c80550146 0x2daa02ac481001e 0x10461b80618a8a)) (q (w 0x3c029875700aa 0x1ce4001807b003a 0x87446a8221112a 0x3040f988b5029a) (w 0x57405380230436 0x294645401d804a 0x7842ea84bb0cb6 0x4fc31481b7036a))) (q (q (w 0x15ac01a813b112a 0x3c39c85a71306 0xd624088f50ec2 0x269c66c86bb0661) (w 0xc7c03e82a504fe 0x89a020c4510e6a 0x19c1a38171017e 0x3c01a8041112a)) (q (w 0xfb410d88b50006 0x29c011801d11ea 0x76060815d004a 0x125c2ae86fd09d5) (w 0x57406080a7003a 0xe4409c822a803b 0x9bc0ec40239aca 0xf6c4d3869f188e))))) (q (q (q (q (w 0x53403b86370cba 0x187c47a8009116a 0x3040ae89ab003a 0x1f2a00ec7970006) (w 0x155c57b86f10d12 0x9639c831f0a1e 0x26bc004820d117d 0xd600e85630006)) (q (w 0x7401a862b0259 0x25c10688b2803b 0x744ca80030ee2 0x152c38340038002) (w 0x39c0014035867a 0x1e40894003803a 0x2a2c52e401d866a 0xa1c0ab815904e2))) (q (q (w 0xcd41b78e11122e 0x14e20d81088083 0x13b40bc87e91375 0x6dc09f40559516) (w 0x20c0c840678c32 0x36ec02281590246 0xa9419a8d8f02ce 0x59c6c78ce11676)) (q (w 0x2fe46dd83350c46 0xa03dc761189e 0xcd46c740878f2a 0x1da416e8764812f) (w 0x29e00488b6814b 0x79a060c7830ff1 0x25c02040cb8412 0x297440e896081c3)))) (q (q (q (w 0x358405b80e881cb 0x217c37840b78472 0x10842ac836481cf 0x360c2348b73083a) (w 0x12c6e340e9866a 0xb8c1ef80e5178a 0xf4c3bc80e681e3 0x158401487ac81cf)) (q (w 0x12c6d385a30f9e 0xa60b3833517f2 0x1bc207cc41d0071 0x3fe4c68b95013a) (w 0x1d142858207156d 0x4165c586ae8207 0xeca089c5f30809 0xa24151412d84d6))) (q (q (w 0x4b41a8413980e6 0x724472412d869e 0x1bcc26c86b2827f 0xa6c14c8aeb1b92) (w 0x2974072883f1236 0x51628581ff12c2 0x13cc0d9861d0431 0x22240b5809903d6)) (q (w 0x344420e81448133 0x142c317800d0ac2 0x54604389c2828b 0x6640244159801a) (w 0x168c3bc8a011b42 0x340b381450246 0x18bc2f28225015a 0x188c08140498a16)))))))) (q (q (q (q (q (q (w 0x1260568049156a 0xc04112850301e1 0xa1448d4103815a 0x5164b080e508ee) (w 0x1de43bb80e90931 0x3a6056862f0bca 0xf0416080b50131 0x123204cc00f1552)) (q (w 0x2660b580990372 0x27444e80d701d1 0x168c1aa83d30132 0x278c1e58145021a) (w 0x40c47f80ad02ce 0x56400d80490d52 0x35e2b18bf90396 0x5a4358804d1675))) (q (q (w 0x288c2db84a30b92 0x6c02480d702bb 0x59c0e58dbb0ac6 0x2fe40ac86a9001a) (w 0x143420e80e881af 0x15d405b40e99052 0x2da0b8c1b70366 0x185c1dc81e701a6)) (q (w 0x5c452a8213016a 0x2d6007832f02d6 0x18bc00885e10be9 0x2d427a85250a5e) (w 0xc144508bbb02d6 0xf4c074879d1206 0x158c0a2810d0b46 0x1aa408180ad02ce)))) (q (q (q (w 0x36ec0ae81cb02b2 0x564354800d02ce 0x2fe406b87fb0dc2 0xc0436180f0816b) (w 0x2de1128507183a 0x1ac425a87c10185 0x1574072859b15fe 0x1aa44b08a5d0ac2)) (q (w 0x3fa069cdbb02ce 0x26204ec09d1796 0x286c61840998796 0x1d1457a80c3191e) (w 0x1ea40de87f90d4a 0x264451185b7156a 0x48c458809d0132 0xf4c1eb80d3021a))) (q (q (w 0x2dc47883350ac6 0x21c4c986a9131a 0x2665fc81cb1312 0x29742b0829905a1) (w 0x168c5e28d910f6e 0x2dc04c804b1556 0x1aa40e58563131a 0x2624043899302ce)) (q (w 0x310204ccbf91b76 0x8943da8e1109aa 0xcd41b78c1d07be 0x7140b4409d8d52) (w 0x16dc03d81bd0696 0x34c3ce89911446 0x1aa40e5856307ae 0x264c04c86e11312))))) (q (q (q (q (w 0x1ee5fc8dbb010e 0x1ec2d186731309 0x59c04c86e1013a 0x21c2b180b51326) (w 0x40a03dcdbb17f2 0x12446f4099857a 0x2ae407c85608093 0x27605681290692)) (q (w 0x26404e800d11ad 0x158c09f87fb0d52 0x26603d8bf9010e 0x26446881c71309) (w 0xc646e4407b80f6 0x207c1a840998d8a 0xabc05c409d869e 0x26e007809b013e))) (q (q (w 0x173204fc0bf17ad 0x2b62a88cc10e26 0x270a05ac3ab06a5 0x2a3c4df40b79646) (w 0x62407981008173 0x1cdc01b813517ae 0xfec017403788a2 0x18440b582430202)) (q (w 0x3c3d282550b22 0xe941d587f8805f 0x23040918d6a81a7 0x51c4138aee81af) (w 0x2d241d28409084a 0x2b44ac40e98246 0x42078c58d0b12 0x3e62c685891982)))) (q (q (q (w 0xc9207fc00f0cb5 0x3c3a74101801e 0x4d60078cc48207 0x117a09fc00f0b1d) (w 0x3c2334145801e 0x53e007814e82b3 0x172098c00f0261 0x3c531405d801e)) (q (w 0x3e007806682bb 0x35c0b582651201 0x23840948d6a80cf 0x17cc0cd890082e3) (w 0x14a0b9c5630bc2 0xf444df405389ea 0x321a0bcc9cb131e 0x305c2d88c89028a))) (q (q (w 0x96439b859502d6 0x1c84644806482f7 0x1960c68abf068a 0x17840b9838f02b9) (w 0x279c5f18bab08c2 0x2ec12580670c7a 0x16540b882651202 0x164647417381ae)) (q (w 0x5fe35e8511169a 0x174697809f1849 0x363c3fe817f113e 0x24041eb83dd02e6) (w 0xcd403382651c22 0x16540b889d512ea 0x26c44f089e901ae 0x278471689be80bb)))))) (q (q (q (q (w 0x272c0bc805d0c8a 0xb3c1eb869680bb 0x2c24708812505e2 0x5c40e589d5137e) (w 0x27e0868d6a80cf 0x6740348b41137d 0x282c480816b013e 0x92c4d889e900ce)) (q (w 0x5e42ca8171050e 0x1743ca89cb01ae 0x56c0ab87ae80bb 0x5ac308805680cf) (w 0x38441e983df1202 0x9342c8879713d2 0x272c06b817100ba 0x184448f80f0813f))) (q (q (w 0x3c6126859102d6 0x272c3cb826513d1 0x17404f80f11202 0x26fa02ec0d702e2) (w 0x24ac52f409f801a 0x27c4c740f18c46 0x5ce0a1836c813f 0x10c4f383cb0031)) (q (w 0x27a4387814506d2 0x1f242d88bd512b2 0x1cdc0b580bb182e 0x17422882590b2a) (w 0x35c04f817113c2 0xf7c0b9860a8033 0x9642ca89e9006e 0x5c4125833500ba)))) (q (q (q (w 0x6448080d7013e 0x367c4df40198f1e 0x664f0801913ce 0x279a01bcaf5137d) (w 0x27843cf8797009e 0x147465f40198032 0x3142027c67d0936 0x5ec48089e91416)) (q (w 0x35c04f805d0032 0x165403241719362 0x25da032c67d08a2 0x5c421e84b907e2) (w 0x114400c867d00ca 0x17404f859504b2 0x274708401981ae 0x3a44e6405d866a))) (w 0x172032c063138a 0xf24562822913b2 0x176285812300ca 0x4ec0b71325))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,991319),(1,17114726521),(2,2039961),(3,8523364151435908554902),(4,1253428),(6,6778593333),(7,77077101390495557019115572),(8,14631420108),(9,1004420928095117408),(10,2535581006944565018109435000856580),(11,9372081023004990996533),(12,136353871233077),(13,131954817982561),(14,3911007010341305688070),(16,508960089106194437),(17,170159960956025868432547862443015859748868),(18,594281041702307903952457506833),(20,387343656371339288),(22,139654620758103),(23,69823768108488130330599577),(24,16711139424),(26,8188084243),(27,1116961435252883569),(28,172881056634387571903768183937965572210717),(29,69827176570927),(30,69825498177561),(31,1787965339506745350),(32,32040334636405565262389272),(33,1116962534965837937),(35,55530236469255),(36,39880004243914455939462425081329131548),(37,4161183751),(39,8892371093803075444934),(41,72544072541024235366785093),(42,30225580694791532050571285),(43,4665503919507254166315983365726358),(44,4686036006804967260237),(46,41875732501690410110701178552012152857),(47,16107044936),(48,1728661),(49,2040039),(50,623997040118035071236106002457),(51,1787965338030366724),(53,5503557705),(56,1842012384198393881),(58,68726054076475),(59,1677901829),(60,3355828260),(61,968383879168401461),(63,2271892347914856037619194541916176),(64,136903559790678),(67,2089081),(70,123159664861280),(74,66497856775239681491230772),(75,8389042221),(76,572019281593180207),(77,5172564142671518223296825515942008),(78,1144024264971034649),(81,9798992004),(82,8389607469),(83,6711312408),(84,2072663),(85,119860929085644),(86,68010158000122903544438934),(88,123709689569481),(89,4868318109604165922084120947654791),(90,68723033874452),(91,1143983579484037145),(92,9150148076491640373301),(93,968387732828315801),(94,4026966045),(95,7564070381167729320071),(96,2150098843603384418173728474595332),(97,2576175536713696764403201264156696),(98,68726255394893),(99,8302030241950000717958),(101,552178082938475752425625084044),(102,1000293939306824141793743487026),(103,60755348451604650538442885),(104,14610298712129802518532),(105,14610384314609596538926),(107,136349643374645),(108,1135026966690889852),(109,110621398517234025747955790),(110,2150190459630137431767568110256132),(111,69826572492887),(112,37782843036618832310689816),(114,37480611379035049373696020),(115,465521071262535379172622729279),(117,8264852996784655171637),(120,20771479608895015190342713350249889836),(121,23204081789217560466206122767340953598154540900484),(122,69825498669088),(123,10404368998033204142103),(124,9076811512392449597590),(125,62127709167623),(126,119989798657816479553462278),(127,12483698833),(128,16174760113),(129,7010609527006505984145),(130,42041784819391696973237511897274368073),(131,9408879922918737567889),(132,72544072541028086879649945),(137,314470925859569891439792128031),(140,38387305919397403180638233),(146,6778486837),(147,33853944789819433645621292),(149,508960087763836957),(150,95509714803323903571886100),(152,8191151593282797183118),(153,86321663205428),(154,8523395679932774531204),(155,8855144304644721713224),(156,56629748072455),(157,86321663090740),(158,172882053839387668083976582075816870404142),(159,8523395679932774604932),(160,1144037465621373086),(162,950370032562618505),(164,8389353532),(165,55528558632965),(167,470474041231084369820341379212),(168,8456708196),(169,572025879400980509),(172,557140121105158536195325821085),(174,968384434159108228),(175,62125964124191),(176,47834259333127),(177,623996742056053299322736058515),(178,477437092348272665),(179,434195),(180,37782842811416860105424900),(195,69822344060953),(197,572025875709927432),(199,2150173131189928875084353894891550),(201,29139474259987),(202,563012082942255135),(203,2576175538527417607283763155845145),(207,16710942744),(210,7748474770410060284051),(212,36874525164759746403885085),(216,69826370592793),(221,68723436593172),(223,117657945710616),(225,170159961016954810958461577490510242791430),(227,6778429469),(231,4630904837),(232,52232104517700),(234,88517128732700),(236,4612172435777533607964),(238,117653516132377),(241,7969961827575153287321),(242,1024107),(244,66496823753066854013362316),(246,55529901105197),(247,67405731857672160349945996),(256,1134990677303173173),(257,69827377356839),(258,131948911960089),(261,38387305919408948052926493),(262,53332085735449),(263,119860593524789),(266,860234811384774677),(273,69826572460111),(286,68010268680583500598075549),(287,631411082262823192958776557713),(297,1787958191271911444),(300,1040449724912705683),(301,62128782958640),(302,222108194734179),(303,218259904036963),(304,123159664394264),(305,1080973871933267992),(306,69825901010975),(307,123709420413014),(315,6778429445),(325,3557138452),(326,1015895),(335,8275532637153536987395295413813292),(341,224307217989731),(346,1787965337627713540),(347,1806001728584532012),(350,69825498177565),(351,314474553042897643942911057940),(354,224876770361369),(363,139654956302432),(372,16913375373),(377,32040297805993102333558828),(378,37480611392544198384386070),(384,69825498406943),(389,16980090932),(390,37782842842948655171092505),(392,37782842811411361070989316),(406,172882219891435472146994504627448142938116),(422,68726724927513),(431,9002857882567748780084),(439,3355697159),(443,1013432518416449566),(444,572025878931587117),(446,8301958157964865118341),(449,4094124054),(451,85772107948053),(460,563017031214342189),(477,69823015378970),(483,563012082606833717),(484,62129319837743),(488,56631627423797),(499,572017632325853206),(503,563012082606874644),(506,69825296850966),(507,51682885648391),(511,3911007009242331013124),(514,314470925859556380640910016543),(519,39881302513753237893680934626924855430),(520,1013428127148531847),(532,16913186940),(536,13691822212),(538,14499438108649850052614),(542,1040455223679312073),(546,56630687506439),(548,713087618361816311629506379800),(549,12027736550504854511622),(564,123615616863447787264712722),(565,2292174755704676220730233264947206),(567,8855121781696165060632),(572,69827176046639),(573,609136927743874817037295599753),(576,12684861492),(579,123705259687960),(582,1139542661952815261),(583,572024230469156911),(584,314474553079791144735385075765),(586,1144000077460652053),(587,1008892088639291413),(588,15053020595190753755202),(592,572025878663061551),(595,4021673968383801278492),(608,8560284664480096919750),(614,1139513520733528116),(616,454906997973221384),(623,16711024712),(624,38387490413872933589278745),(626,7969961814928152273044),(630,1751936540608749572),(632,139654687866976),(652,13745371897864),(662,68725785714714),(670,69827377619015),(672,1010193228270044560848354754626),(679,5838708761),(682,75566055071188231870718099),(683,40135395950617),(690,21103766337811040899765554716277588012),(692,2535563667321644988466722431680556),(694,38388006967747942472499253),(695,594279228867341117484577095732),(699,4685950432912005832729),(701,8892371098751414640836),(705,999917878962077846),(708,1013428127551529110),(716,1080987620459790493),(721,387343656371339285),(726,9150301217023463555192),(727,33854018585804027250196524),(730,1008859097988505625),(731,69827377405997),(732,16980295780),(734,5152341173534668555024111376777366),(735,138546787024920),(751,900789752851996744),(765,9408956492908697215096),(767,2150175607069896720337864199553028),(773,4868313155727798286914064020045970),(785,8389091381),(786,8032148673972105493696688813523002),(787,4612235519709502054408),(790,1823994134646661126),(792,136355548889175),(798,65289410570969868984828037),(800,309519165997544756919495245870),(809,59380809351221),(814,4612194983463557971972),(815,1013431426018943109),(817,60480052051988),(818,252565762797351157964002607108),(820,477415648314703876),(823,136899398991896),(825,6778429460),(827,8523395679382079217814),(831,56825417196149820548546612),(835,6778798085),(837,16980549684),(841,53332152672281),(843,37480611392548597035008028),(852,8523259951),(869,968361341596360756),(871,13503521126143398363182),(872,103912170749980),(873,13503584176538181550126),(883,40134322102294),(886,508967235126427693),(887,17614339972784909714679224528248799298),(900,38388006963225647926050836),(904,69827176079407),(915,8389091357),(941,1677885447),(942,21104029996758301810123584488713207838),(947,572025877454987272),(949,62129655373872),(953,4612163433526550888456),(962,454903698095915033),(965,8302003219252859027591),(980,14905541237436584550453),(982,1769950938648330244),(983,1787965337157812228),(984,139651399532613),(985,1751958533056086060),(986,1823994134176776196),(987,1842008532686258180),(989,21761550277852453192908804),(990,2150173131189781265101867016503316),(991,3350793),(992,38387305779774817736892441),(994,314468808947960351143233732614),(995,29140413784069),(1000,3252503),(1002,3350807),(1005,3318043),(1006,3350811),(1010,3318049),(1011,3350817),(1013,69827377872927),(1014,38085074302351513441517590),(1019,2576175537922954643422806941384748),(1020,1783483730447679532),(1022,1819512527466643500),(1023,1842030525603495980),(1026,77077212197062438848536726),(1033,3350845),(1035,62128916766737),(1036,7933005263191407755399),(1037,69825498636313),(1038,37480611392548597034950684),(1040,21103705478201620626035817403576942612),(1042,5838905369),(1043,314468808947937833145096880134),(1045,69825498636361),(1046,139102583128150),(1047,53332152623121),(1048,14362280022),(1050,53331481927750),(1051,14942340130748496445506),(1052,14610298737421724516418),(1055,62127776178221),(1056,508967237408383021),(1058,30226134187202777844858884),(1059,8389435469),(1060,3911164650071085072388),(1064,136351858229301),(1070,8523227183),(1101,62124823093265),(1108,58281029312565),(1124,6913040437),(1125,1013428126947205273),(1139,3911083585281550499844),(1157,6778708041),(1161,15717068780757343856017412),(1163,6912647190),(1167,68010268680581851062206621),(1173,68727060668489),(1178,279807395833728110513388732462),(1180,508962288800735305),(1198,2292162378722577750530310229311524),(1200,4026966036),(1201,745540),(1203,2150183029571791852873319482179588),(1205,15100510308),(1215,61964864639088881522802824),(1230,8389042205),(1251,309519165997490710975187419142),(1257,1819512526996881452),(1272,69827377741886),(1273,69827377741855),(1278,8560262142083442729029),(1281,4026966041),(1285,69827377766431),(1286,21103644531929143014340069997037010948),(1287,2292162378722577750530310229311533),(1288,572025879736934462),(1289,8254898198),(1292,4161183766),(1294,712724),(1297,8523849788),(1302,138555176222816),(1312,1035913683047718933),(1314,977365238222078024),(1317,85768618287125),(1318,9076811512392851906713),(1321,40134322102292),(1326,3557064724),(1327,262470492037476332793191841836),(1332,62127776047141),(1335,62129655521297),(1336,68727060865097),(1340,40134322102279),(1345,8302025728451950051468),(1347,4026966052),(1348,13221601412),(1353,53331481927712),(1362,6644334612),(1363,55528894365734),(1364,1139531116677685405),(1365,4161183782),(1367,7248584772),(1368,7181320242),(1370,8523849836),(1371,62128917299273),(1372,5503361053),(1381,6778667081),(1390,40136872591385),(1394,68727664648261),(1398,508960089106333721),(1399,3557064729),(1402,68727664943205),(1407,8389492756),(1409,563009333827764284),(1413,7382818886),(1418,1842008534095642628),(1423,69821538754585),(1425,55530236583961),(1430,68727664689229),(1431,138546787033113),(1433,117653515968537),(1437,3557081110),(1438,1080950780511256639),(1441,66497856775239681491239059),(1443,56630687875097),(1446,69827377872990),(1448,56630687899673),(1453,62129655373895),(1473,60480052568102),(1483,1787965338097541145),(1484,609136323133309965396133789758),(1485,69827377872958),(1487,138551887888453),(1491,4563640345),(1493,69826572509278),(1495,62128917159968),(1499,69825901224006),(1504,69826572509285),(1506,69825498669118),(1507,123314603042287727034376258),(1512,508967237811183693),(1513,34088216158233),(1515,9150292209824074612856),(1518,7382818917),(1520,33853833920188962826453008),(1522,69826572509206),(1523,69825296850969),(1524,62871559003799854209179781),(1525,1783483730447704081),(1529,6778740809),(1530,7584178224),(1531,163859),(1532,67),(1537,5503164441),(1545,136355616112760),(1547,9076784491345179041942),(1548,563012082607079492),(1549,6913040454),(1550,69826371133471),(1552,4160954387),(1553,972895723387936791),(1559,55530706509849),(1561,1085487370991116421),(1562,14610744602581732540482),(1563,8523395679932775022793),(1565,16912310332),(1570,27491079208969),(1573,62124957310993),(1578,8523726907),(1582,68726255132717),(1585,7181492262),(1586,59380540940356),(1587,1144031963700273247),(1589,1103503968993730758),(1591,572024229395554336),(1592,124801348304932),(1595,33538124857380),(1598,69827377897573),(1603,72846304000439192561197192),(1607,122408425186410819356295234),(1608,119688342092277903713206338),(1611,563012082606932016),(1615,69827377405981),(1616,508960090515644448),(1617,14462706768234515324934),(1625,8389492827),(1628,8560262138234951237764),(1630,8560262142083443769477),(1631,8560262142083645120710),(1632,9076811514592278274198),(1636,65289669023569476798521479),(1637,6778200069),(1643,4503229787093308596941964618891398),(1648,32038969451238373051219972),(1658,6308945951),(1660,8523595835),(1665,9076766467046702309459),(1667,55530236387353),(1669,572019281391935567),(1674,238708374383042582),(1675,436878302859436054),(1687,65289410566464070132859025),(1690,68723436593188),(1694,67076786634805),(1695,69822545387545),(1698,454903698095988761),(1700,17044108132369),(1705,9076870067984168173734),(1714,40135395934233),(1723,51682885287958),(1724,67103463518288104782012558),(1728,314468809833471633322033012780),(1729,1842008535035191302),(1733,436900846270406673),(1735,68723033915437),(1738,56630687899670),(1739,999917878962077875),(1747,84023517582448072386084882),(1755,572025879535558743),(1757,434181),(1758,69826370846742),(1761,262463237744553761983627837444),(1767,9335047910074916995096),(1770,69825901010991),(1777,119687567288493311217205314),(1779,38387305766268417840873500),(1782,4685981960860122873919),(1790,55528894365704),(1797,6912606216),(1800,6912720949),(1806,2150173129678439523142843855552528),(1814,563012082741321781),(1815,69827377856572),(1829,572019280452378672),(1831,43985364615193),(1832,34637837885448)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755172 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x273a04fc7710061 0x2bb2032c06300ca 0x15240f280f1086e 0x1574382835104d6) (w 0x1744f540e98246 0x102c03283c901d2 0x142c3cc81230ac2 0x230a02ec2050f26)) (q (w 0x6402e879904c6 0x255c2bb88b080bb 0x18c02e89871312 0x1e344c940658032) (w 0x19602e801900ca 0x26444c685df1325 0x6402e80650f26 0x26a42bb89b480bb))) (q (q (w 0x1e8c031895f1356 0x15a032c01900ba 0x19ba074c61107a6 0x19600c805d00ca) (w 0x19402e809f0031 0x15da02ec019000a 0x1e644f589cd13b2 0x22da032cbf900c6)) (q (w 0x22e446286bd17ba 0x17c00c806300ca 0x26da032c05d08c2 0x3c6031809f8ce6) (w 0x2fe419a87c106a1 0x270c0f28171850e 0x118402f80f11c5a 0x19402e80190246)))) (q (q (q (w 0x323c5e3805881e3 0x1ffc02ccbab0bca 0x363c6ea83d70ffa 0x22ec45c88c51c22) (w 0x17c00c806301e2 0x2fe419a805d08c2 0x48c04f40f180ca 0x15da0b9c063013f)) (q (w 0x270c3d18bf91356 0x118402f81731c5a 0x5e671688b682e7 0x19407881731172) (w 0x118402f801900c6 0x1400c879300ba 0x2c8c4db405d8032 0x270a032c063033e))) (q (q (w 0x2fe445b89b90aee 0x1b8426f806507a2 0x1743c8801900ba 0x6600c80050032) (w 0x6402ec28d1341 0x1d1401b89e080cb 0x26c201bc9e900ca 0x2e44f040f18f4a)) (q (w 0x20ac4f440b980ca 0x5ce00c89a1131e 0x19405c8a231825 0x5ee41f86968173) (w 0x156c20e80fd1bc5 0x25d42a381610bd2 0x644d0898f13aa 0x278455b898e82c3))))) (q (q (q (q (w 0x2f5c0a7416182c2 0x4c4402805b01aa 0x92c1f684070206 0x5cc3ca816080b7) (w 0x40e64b89be81ab 0x4c644f831f0a22 0x8fc04d840312fd 0x26e04983ed0482)) (q (w 0x26c0c480cf0b59 0x4c402dc24100b6 0x240402e83ad11c2 0x17842f585ed13d2) (w 0xe8406b80191342 0x1764f080d50172 0x151c50e83f7007d 0x27a425087f90137))) (q (q (w 0x644d089d512ea 0x1941d583a500ba 0x40c03240cf8172 0x40e4f08511063e) (w 0x2fc0718bd70195 0x16c2fd80a10a56 0x33c081889f0126 0x90403283ad11c2)) (q (w 0x35405c83a101ae 0x6467a89a080b7 0x16e02d890100ba 0x1fe42f589750135) (w 0x644d089e90942 0x1941d289d50756 0x16e02d87950172 0x26c201bc03701e2)))) (q (q (q (w 0xde01b805b0f2e 0x22fa02dcb511325 0x64418405d800a 0x1600288b680cb) (w 0x12032c28d00c9 0x42049c19f1c5a 0x16c4e7409b8a3e 0x1e4c0b889a480b7)) (q (w 0x644cd89990246 0x2e6412803700c6 0x2e401b809300c9 0xdc412805c80cb) (w 0x1960328019133e 0x17ac1f384e11aed 0xdc48580048127 0x137c00c80b91062))) (q (q (w 0x1601b80650dc2 0x28640d682b50fad 0x33e41eb838d0bca 0x9c01e8bf90e9a) (w 0xd3c087811b150e 0x2a4c6484019866a 0xb3c3764027856a 0x1b0c2f7877a806f)) (q (w 0x1b9c0138ca0807b 0x48c072402797f2 0x464024406599f2 0x4230801b17f2) (w 0x30843324049800a 0x1942f780e70096 0x142c57680490796 0x86c5fc81190132)))))) (q (q (q (q (q (w 0x118400d8021004e 0x1ce43d380050002 0x641864027800a 0x641d280148033) (w 0x118400d8021004e 0x1439c88510132 0x860918a528033 0x2694013c07b0009)) (q (w 0x1423080010093 0x9c4cf40198032 0x19623089e30152 0x19404cc7610f4d) (w 0x6600287390032 0x6c0248bf90aed 0x64576843b08c2 0x1242bb89e48093))) (q (q (w 0x11845fc801b0032 0x394424740198b6a 0x9c459401b8632 0x22d423088c30152) (w 0x1439c80990032 0x276200cc0050006 0x1e7c00c40498f3e 0x6ec06040658402)) (q (w 0xc4414287c48133 0x43c0bb8b3b06da 0x2e619a87c70132 0x6ec6dd80151405) (w 0x101a00ac0650246 0xc541e981d510a2 0x54c5cd8d3f0742 0x1a3c4ee8c3b17ea)))) (q (q (q (w 0x1943b080150d1a 0x1400c862b0e72 0x3063cf89a2802b 0xe00280030029) (w 0x2d400ac6a90171 0x27944e8897114a6 0x278c0418005010e 0xc00c81230f3e)) (q (w 0x141423488568007 0x7444b1818f0c06 0x152407d8d808033 0xd43838a0d1b4e) (w 0x6ec06987d104be 0xe645fc896114ba 0x24ac35483350e8a 0x2e66dd819514e2))) (q (q (w 0x3ec151834b0ad1 0xf5c3da8ce100e6 0x2e408b85a30f52 0x1aa449581951b76) (w 0x1d141cc88bb17f2 0x140328087118a 0x140008003117e 0x1cc0bc806480e7)) (q (w 0x27aa001c003117e 0x1a443294065810e 0x118403d40738d1a 0xb3c6e140cb800a) (w 0x64c08f81770706 0x35140928dfd050a 0x269c3c282730ce6 0x20c5fc80cb0042))))) (q (q (q (q (w 0x32e3cf81dd00e6 0x1184067c0271365 0xc3d280cb1346 0x1184043809c8197) (w 0x32e14680ca813b 0x36c36785e50fed 0x34e3a28a9318de 0x21ac436843504a5)) (q (w 0x1c442db80d314f2 0x1ab471740d38e8a 0x5406940d58756 0x794041818b17f2) (w 0x34e06580030dc2 0x34c4d580150041 0x32c041818b17f2 0x543d28002802b))) (q (q (w 0x1a3c6db89aa8007 0x860438904802b 0x140438003016d 0x2de04389b48007) (w 0x2fe41438c630aed 0xc002809d0197 0x276364829e8007 0x1d1423c8203154d)) (q (w 0x3400188b681a7 0xcdc1d1834e8007 0x3454022818481af 0x21c16b40db8236) (w 0xac422406580ca 0x36c52e863902ce 0x48c1148165174e 0x1e7c03d89828057)))) (q (q (q (w 0x283203dc003000a 0x35c68b814700e6 0x1d6c19a87c717f2 0x340c2ae40db94ba) (w 0xbd434b814319f2 0x29741a780db1372 0x1aa422887370ce6 0x269a06dc123066a)) (q (w 0x48c33980e38f3e 0x1ee03d809f01b6 0x14091867302a1 0xa2a03dc07b013f) (w 0x26a03dc07b0246 0x1ec597409b8a56 0x1ec0548b3280f7 0x36e04389a48153))) (q (q (w 0x1ee03d80a90851 0x280c40583810259 0x318c27681230056 0x384448b82870f8e) (w 0x1ec0018bf9066a 0x2a63cf89828057 0x192024c0491355 0x1ec01580050196)) (q (w 0x28c04480b28057 0x26c07f807b97d2 0x32e346834c8167 0x562073c08711c9) (w 0x1aac63240ad815a 0xa6c3e040f195ca 0x1c4457780cb0132 0x48c5fc80b51b76))))))) (q (q (q (q (q (q (w 0xae04f802b0e8a 0x159203dc09b00f5 0x2d34296822f09fe 0x2fe464786330c5e) (w 0x2663d987df0ffa 0x27e0d9816f19ad 0x1f6464781ab0a59 0xadc35287fd0c82)) (q (w 0x2ad4388803d02ce 0x2fe43a286230b6e 0x323a05ac02b1176 0x18ca065c77917a2) (w 0x1f7c065862f0892 0xf5c1ee87b30ffa 0x2fe42b640cb97f2 0x2a0a07fc02b1176))) (q (q (w 0xe8465f84c1098a 0x19f42bd810d070e 0x22e4339812508a2 0x163445d88b71152) (w 0xc01588b10a62 0xac07f84868207 0x245c6118b0a81ff 0x3fc45b410f9756)) (q (w 0x21c4628103117e 0x6fc01588b5000a 0x26207fc0050056 0x282c08b88470356) (w 0x327c3fe87db14ba 0x22ec0698d3501aa 0x231445b827301fe 0x34e002802b010e)))) (q (q (q (w 0x22fc069879d1185 0x282c05a40d38056 0x21c46280ff193e 0x2d600280d30056) (w 0xa8415382850f75 0x5ec18a80d58a22 0x8ec1e983d7080e 0x2d400188a70b46)) (q (w 0x9cc354873910a2 0x3fc0e381250742 0x22ec13b8673022e 0x140698087118a) (w 0xf7c08940038056 0x9cc33983870006 0x21c46280ff17f2 0x22dc015800501a6))) (q (q (w 0xe00280010056 0x3aa015c0c70aa9 0x238a05ac00302d6 0x6a2063c8d50f3e) (w 0x55c413874d0746 0xf7c1b7836d003a 0x28a00ecbf9066a 0x228a048c09104b2)) (q (w 0x34e04380211b16 0x2dc4d4826511e9 0x1bd424240eb800a 0x22c0058cb90862) (w 0x114c0b685830282 0x1404380030b2a 0x40e464815081ff 0x114c07f86831971))))) (q (q (q (q (w 0x165439c800b0116 0x23da045c0050006 0x3fe70888c907be 0x2a1a087c6bd021d) (w 0x104143826b18ee 0x5d407f89dd0042 0x1404385630006 0xb3c03482a68083)) (q (w 0x2a1c0978697033a 0x92c31e88270146 0x2364025814302ae 0x741ef86a907ea) (w 0x27142f983011416 0x22c02088f9139e 0xc2ca8bf901d6 0x4d2020c005010e))) (q (q (w 0x1654005816d01e6 0x31c2005c4510e6e 0x9fc47b867504e6 0x50c50c8b3b07be) (w 0x13c24485bd0836 0x24422887370cfa 0x1404385950016 0x354c003404b8006)) (q (w 0x2aac35d814304fe 0x17cc1ef8c1d07ea 0x13e22887370006 0x1a5c0bd805303d9) (w 0x31f40e385a307ae 0x13c47b81250ce6 0x118402f86a90ac6 0x1012027c00300e6)))) (q (q (q (w 0x9cc1ef86770bc2 0x13c4d388f5016a 0x11845fc804b00be 0x30da025c0410006) (w 0x30cc06985510bc2 0x13e64384f50a6a 0x5ec01b84d50da5 0x21b40a1838301a2)) (q (w 0x19cc125803f0c7a 0x6540a880e7024a 0x13c02f815f0256 0x26d4010833506de) (w 0x28c00f804b13ba 0x196412c800b0122 0x16542308bf90082 0x2e00280870006))) (q (q (w 0x1c4c01540378f4a 0x162407c878b02ba 0x50c48f85830c7a 0x27cc46c8a190bc2) (w 0x23e44e2801d07be 0x17c12a8595021e 0x140438017006e 0x1184001800b0f3e)) (q (w 0x8407089ce8057 0x5d400b802b13ba 0x1e7c00280870ac6 0x2e62015c0030016) (w 0x19dc00385e10e42 0x2aac50c827f0286 0xde22887370006 0xf7c47b83c71205)))))) (q (q (q (q (q (w 0x17c084841b006e 0xc3cf84610f4a 0x2c015843d0162 0x54420d83c6806f) (w 0x1943d2805f0212 0xac21e80b1006e 0x1184002800b0c56 0x23244e0400b8006)) (q (w 0xa2c06e402b939a 0x2324525855d1b76 0xc0ba8bf9050e 0x131c0f7403780e6) (w 0x14a437c83fb05d2 0x2d34107847b0d76 0x4042f086170e32 0x6cc0d2809f0216))) (q (q (w 0x2ec31e80a30aa6 0x67440c8d2f09ca 0x2c0b585950482 0xdc46c403f8006) (w 0x327c384810d007e 0x158c3ce802b0b6e 0x1502015c6e108c2 0xa43ff88210ef2)) (q (w 0xa2c06b85ef0bca 0x2fe446c8a410416 0x2714354800302ea 0x4345a1860a806f) (w 0xf2c24689b70ce6 0x2ec120816b0b2a 0x58a01fc0030016 0x4dc014860b07a6)))) (q (q (q (w 0x26a401b803f139a 0x158c0ba8739021e 0x9040b581f30b2a 0x17c00280030016) (w 0x273a015c02b08c2 0x21c01580378206 0x1840ce402b800a 0x5ac00381450482)) (q (w 0xc005859504b2 0x184405640078056 0x27344ce88d88057 0x1944ce80e6807f) (w 0x140018595021e 0x114402f802b007e 0x18ac3cf88cb0f4a 0x5ac2ca8461000e))) (q (q (w 0x1e001800b0482 0x1e7c075800b804e 0x5e0028087002e 0x27344d980e91c21) (w 0x9040b58007004e 0x2c4d3402b8006 0xac3cf803f9192 0x12e01389a88083)) (q (w 0x1c015879f0082 0x164400380ce8057 0xf444d340418006 0x16440058a451352) (w 0x158c00180170056 0x2c3d280ea802f 0x2ad425781268057 0x15c30e8617041e))))) (q (q (q (q (w 0x384446483d307ae 0x5ac3548097000e 0x272027c0030482 0x17840098b4d095e) (w 0xf4c1eb80570ffe 0xa1c70888c918c6 0x1aa404b800717f2 0x4e001824102d6)) (q (w 0x2c00987a51351 0x14f45db40138dc2 0x3f41a5813880a7 0x1fe43b48053057e) (w 0x26ac4d48e1107ae 0x4c2c8800b148a 0x2fe435487450056 0x25c37085630006))) (q (q (w 0x140438037002e 0x38440878b3c8027 0x232408789bc802f 0x27343cf804a8057) (w 0xae00980070056 0x17e40ab81c31569 0x27cc1b78a190c02 0x23e44e289c907be)) (q (w 0x4c19a8bf9002e 0x13a00bc02b0d52 0x85402b404f821e 0x9c4d486110172) (w 0x13c4c389c51392 0x5c0f9816b0482 0x158c00181750056 0xfa009c013000e)))) (q (q (q (w 0x12a00bc0030b22 0x5c0018591000e 0x1404380370026 0x5e22b81e28027) (w 0x9e4d987a513c5 0x1c054800d01c5 0x2c013800b0057 0x1d2c3618c34804f)) (q (w 0x18343bf878101b2 0x2aa01bcbf90bc2 0x160c2c2837d08ae 0x19c6608037026a) (w 0xf7c0638a190286 0x2fe44d98903003a 0x19400987370006 0x9c002800b1b76))) (q (q (w 0x1d2c3618624806f 0x2fe467c877f0f02 0x17e4225846a807f 0x1edc419803f0c02) (w 0xdbc50c815700ce 0x2a401fc8f507be 0x1c5fc80370f3e 0x19419a80130cb2)) (q (w 0x140058dbb0ac6 0xfc5224037804e 0x2fe401380370b22 0xcd400986590006) (w 0x2c0248dbb00ca 0xba01bc0050ac6 0x2e7c2af402f8b32 0x151401788e30252)))))))) (q (q (q (q (q (q (q (w 0x1044d98017149a 0x2c0098737000e 0x9c3708003006e 0x3600689a6804f) (w 0x9e005802b004d 0x1aa46dd836f02d1 0xcd44da89ab11ea 0x1aa40b4402b812e)) (q (w 0x23fc4f289d106de 0x1e946dd8097066a 0x21c00580270056 0x15246c0402b800a) (w 0x1ed412f80fb1a7a 0x45c1eb87a90ff2 0x23c449580b90b46 0x5d45fc856d032a))) (q (q (w 0x196400385630006 0x36ec01580970026 0xde01387450d52 0xdc34787eb11f5) (w 0x6540104037804e 0x21c015803713ba 0x1ef2015c027000a 0x27c45cd85a309ba)) (q (w 0x5c107403797f2 0xc0b58737182e 0x1c0068982807f 0xbc46f40078016) (w 0x1c2c880170f4a 0xac0138013133a 0xf5c179400d8006 0x1aa43a280371a7a)))) (q (q (q (w 0x12bc55880e70922 0x5c01f8545005e 0x26740038591149a 0xac0f9800d0dc2) (w 0xcd40058027012e 0x142b1800317f2 0x1e00987370cb2 0x4003882d0851)) (q (w 0x33d44d2400b800a 0x1c0f98a0b18ce 0x1c22006c005010e 0x1dcc04c834b106a) (w 0x2cec022804d0356 0x1ff467081690fb6 0x36ec3548a2302ce 0x266c4d2899d0c46))) (q (q (w 0x25c043817517f2 0xc046800b001a 0x140008005000e 0x4003800504ce) (w 0x20fc543400b800a 0x360c4138ce1178e 0x28645e280e501de 0xf7c00e83011556)) (q (w 0x2c19a8bf906de 0x36ec4cd8003011a 0x1c04389a50d52 0xb3c06a400d800a) (w 0x5d440e869702f6 0x10a2009c00b0006 0x37b200bc0070b72 0xa441080390962))))) (q (q (q (q (w 0x2ae42f783a90ac2 0x2fe410580bd0252 0xc046800b02ea 0x1404389a51336) (w 0x142c009401d800e 0x45c2d183d702f6 0x7400b81250ce6 0xc046800b001a)) (q (w 0x26943548dbb1336 0x360028007010e 0xaac35280c31a79 0x1ff43ff8ab500b2) (w 0x25c3a286230ada 0x266c4d286a9001a 0x2c043817517f2 0x140038003011a))) (q (q (w 0x1c13380050002 0xe0028001000a 0xdc41b6828113a5 0xf541ed87fe800b) (w 0x2fe424c8837000a 0x2fe40498196800f 0x73c727400b82aa 0xe9c37186e50046)) (q (w 0x2e6c3ae81491966 0x1d14313801b17f2 0x2a006c0030106 0x22ca005c62b002a) (w 0x1332009c0030012 0x2aa405980158006 0x5e001823b0d96 0x6e044808f0145)))) (q (q (q (w 0x19fa00ec00306bd 0xc1d840238006 0xa600183b4804f 0xc2a015c0030d15) (w 0xc365402f8006 0xfe00186d0806f 0x244a020c0030419 0xc0ec40458006)) (q (w 0x1360018de68097 0x16fa027c003094d 0xc09940538006 0x166001848080af) (w 0x15ba030c0030275 0xc00440678006 0x1a600180948013 0x152039c003014d))) (q (q (w 0xc00740558006 0x3e03080a28007 0x1865cd868f0eb9 0x1572044c79f1205) (w 0x72c37e8a13008a 0x23d400b8894808b 0x22e3708b1f1896 0x2f9402a86bd0cc5)) (q (w 0xcec196408d850e 0x1dc610828509ba 0x2f9c5e981b10bf2 0x23e0a683df163e) (w 0x24657f875b138d 0x2642049ca2d13cd 0x13e472540958152 0x294c53c862c812f)))))) (q (q (q (q (q (w 0x1ff204cc7e50466 0x60a04ec31d0632 0x1d2c119870706ce 0x1ebc47388390fc6) (w 0x1ff4534826d0a0a 0x35942ab82850502 0x264041809d012e 0x51c28c4097811e)) (q (w 0x27c436187bc813f 0xd9c02a40a39736 0x16ac04c865d019a 0x28c030800d0242) (w 0x27c4958b9b13e2 0x97404b400d8106 0x47404840558132 0x2cb44b3405580aa))) (q (q (w 0x180403b8705050a 0x5345e98b1f1842 0x1863a283df13e6 0x20c3b3809f00a9) (w 0x20604089a080ab 0x2682048c0b71361 0x21c46240a381b6 0x211c3ae40a79182)) (q (w 0x9a44ae40ab97e6 0x3e02b800e815b 0x1c0c423837914bd 0x17e43008bd30676) (w 0x5346de82f917ce 0x1eba02bcb1f07be 0x21745f08beb00da 0x1d467082a10546)))) (q (q (q (w 0x10ac3278649006a 0x2bd405280c30ab6 0x14c3a28847156a 0x1cc00488bb17f2) (w 0x1a1c02240358082 0xfd43bf815b0df6 0x11603985f307be 0x1401480f70775)) (q (w 0x126441b87dd1026 0x1a840658bc5126a 0x29bc36286c30d46 0x22fc059888108de) (w 0x1cc45d8bf90f3a 0x5411d81cb0ec2 0x160048045114e 0x41200ac93900d5))) (q (q (w 0x133c2f786c31b9e 0x2f0428580150dde 0x10844b1879d117e 0xdc55480051162) (w 0x22ec5fc8045114e 0xac02080730012 0x22fa002c035005e 0x2402080350f3a)) (q (w 0x109c3508aae802b 0x1a8c01e80388053 0xa42ad8aaf0dfa 0x7424780ac806f) (w 0xccc37f87030676 0x2fe408681151b4e 0x2fdc3828da68073 0x21201cc0390aba))))) (q (q (q (q (w 0x9bc15082a7050a 0xe41eb8d81013a 0x126441b87bf0faa 0xdc2158029102e) (w 0xe60208bf9057a 0x17942d981cd0ab9 0xf63a580f50a92 0x88c01e84210071)) (q (w 0x229415e8015006e 0xd4015802f000a 0x1cc00488bb17f2 0x1d401340058082) (w 0x258c15a8649101a 0x27c43ae86690b56 0x332c3b280a5009a 0x211c02b87451446))) (q (q (w 0x2445a89b30396 0x144d3895f1356 0x193c03c87fc802b 0x332c3b287050f6a) (w 0x1d6c5fb8561075e 0x125c5118c030e4e 0x26cc3a2801511aa 0x2445a89ab12be)) (q (w 0x26ba00ac005134e 0xcec50740278f3a 0x123c36185f90e06 0x2f4c03b86691426) (w 0x5341ef81b117ce 0xbe28086f08057 0x1f4625809f1629 0x20e43f382c50466)))) (q (q (q (w 0xc7c01740358932 0x20c21084d0805f 0xbc44a80171306 0x269c00488b50d86) (w 0xffc383402f8dc2 0x225444d826f0c9a 0x2b2c05480170116 0xd43a5854912c6)) (q (w 0x23d46658029005e 0x72c01386e10056 0x2445a89ab12be 0x2a943434017934e) (w 0x311404f40298856 0x1fe43da82b5067a 0x3154420825b0ffa 0x1bf468586c30076))) (q (q (w 0x9c014855d1092 0x5400b84970eb6 0x2445a89ab12be 0x2652002c005134e) (w 0x1600280130082 0x4e17e8bf90279 0x230200ac28d0009 0x5400580090002)) (q (w 0x20ac26f400b800a 0x1ca005c0050016 0x14005881b01be 0x5600080048017) (w 0x18c4d48d9509bd 0x9840aa80151362 0x56002800b0ac6 0x1c1c5c183631421))))))) (q (q (q (q (q (q (w 0x190c14687450a8e 0x26c403189a90d7a 0x2c4d380050002 0x1e944de4005802a) (w 0x1e94002400b800a 0x5e3d189be802b 0x22fa013c0f114bd 0xa600480050f4a)) (q (w 0xcec1bc80270b5d 0x18042fc82f90e06 0x27cc58f81870d1e 0x1d140058bf90362) (w 0xbe1338004804f 0xde00a846100bd 0x211c009818f1699 0x20c3b380ab17e6))) (q (q (w 0x27444b8862b004e 0x2c01b8029131a 0x54002879f13c6 0x4e3cf80928017) (w 0xa943d682871945 0x2a013cbf90296 0x172014c0150c62 0x18c4e4805f16a2)) (q (w 0x2e00580150052 0x5613786a30cad 0x25ac014cbc10015 0x1e7c0294037800a) (w 0x341c4b54039800a 0xcc00e403d800a 0x47420d803f090a 0x15142ae855b021a)))) (q (q (q (w 0x30dc635813f1b2e 0x163421e84510162 0x1bec01d401d8c22 0x20c04f80970ffa) (w 0x2c4b5802b0132 0x1ef2019c0050c56 0xf40198cf90032 0x54268809f0a0a)) (q (w 0x2e7c0418c2f004a 0xac044801d012a 0x1b8401c879f139a 0x2c0248bf90182) (w 0xdc002862b12d6 0x4e002862b0026 0x56039808d0015 0x2ad432e83dd009d))) (q (q (w 0x50c00f8c031446 0x30dc2c1813f0a8a 0x1144030837711ee 0x4c00584610b1a) (w 0x26dc00280731372 0xf5c0064019802a 0x2614012808f00aa 0x1cc00a89b70032)) (q (w 0x1b84002862b1372 0x31f40098bf90016 0x2a006c00b0026 0x34002801718fa) (w 0x4e017800d8026 0x265c00980290101 0x4e000800d801a 0x10a006c28d0019))))) (q (q (q (q (w 0x1e8c005800d0026 0x125457f4005800a 0x1c0c3f6400b800a 0x1a7c5818c1903da) (w 0x2d44020400d800a 0x1400488c48027 0x26d400989ce802b 0x1a0c4fe4013800a)) (q (w 0x1b8432c8c651836 0x140208090802f 0x1bcc0628e1c8033 0x1a200ec69f0ed6) (w 0x103a011c0230992 0x2a240f440258cbe 0x122c24184c10036 0x12a00dc239197a))) (q (q (w 0xa6705831d0632 0x26fa015c0bf1991 0xbe00289c3010e 0x29c00087a50031) (w 0x1423086e109be 0x1b8426f8c130012 0x228a019c00508c2 0xa1c00b8c4b0a66)) (q (w 0x1a7c00c80a30b1a 0x29c000804100ca 0xcc02f802f13d2 0x5e004800508c2) (w 0x1ebc670806f00a1 0x2d6c5cb83d503f6 0x1c068866901da 0x7418a831d00f6)))) (q (q (q (w 0x5346a480771146 0x32cc42389dd17f2 0xbc34f800b04a2 0x273c21e804100ca) (w 0x28c0538019002e 0xcc02f89e90002 0x76004800508c2 0x7c01284cf0069)) (q (w 0x1044033823d001e 0x2c400e80210c22 0x16400b89cf087a 0x2c65981cb04a2) (w 0x194423858d0d3e 0x405180410032 0x17c5fc89dd13d2 0x29c01784610066))) (q (q (w 0x26a005c009000a 0x2874086801b0006 0x158c2d286590d06 0x1a4c4808b470866) (w 0x26c4019882f113e 0x2c04380a70032 0x238200bc009000a 0x6400b801b8a9e)) (q (w 0x140058087014e 0x5e00587970012 0x3a00ec69f0051 0x17ec0018d79015e) (w 0xfb4043852b0136 0x4842ff401f848a 0x15745d786330222 0x6d405940218a8e)))))) (q (q (q (q (w 0x44050802303ce 0xe02c82450006 0xc00784550055 0x227c00d8107003e) (w 0x1a4c2d28901105e 0xcc4d880190ac6 0x21c00b89cb014e 0x1e5c00280090016)) (q (w 0x10427840038016 0x1e4c005c005002a 0x5f400e400f8006 0x2fe40108229143a) (w 0x11144e189dd051a 0x17c0018063139e 0x3c00a84610066 0x140018031000a))) (q (q (w 0x29a001c0030f26 0x1400480150f26 0x104031802c8013 0xc4c989b50026) (w 0x62007c0050012 0xc017898f1216 0x1e4c00780870012 0x11c013400f801e)) (q (w 0x27c0008add054a 0x20c01787b109a2 0xc4c989e90012 0x5340034001800a) (w 0x5dc00640078012 0x32403f83ef000e 0x1264038800118ba 0x211c5f98e4f09a2)))) (q (w 0x264c3d889eb0106 0x1e7c3158bf913ba 0xbc0018009001e 0x60078797000a) (w 0x24001805b0015 0x1e4c002800100c6 0x2 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h32 h42 h44 h46 h52 h58 h59 h64 h96 h106 h114 h128 h188
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R u1 Z3 1),(R u1 Z3 1)⟩,Z743,(R u128 (R u96 Z1648 96) 128),Z2402⟩,⟨⟨(R u20 Z160 20),Z3895,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u27 (R u20 Z941 20) 27),Z1864,Z2690⟩,⟨⟨(R u65 Z437 65),Z3978,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1156 85),Z2021,(R u57 Z2926 57)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4104,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R u21 Z1449 21),Z2217,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R u1 Z37 1),(R u1 Z37 1)⟩,Z782,(R u42 Z1726 42),Z2428⟩,⟨⟨Z288,Z3916,Z288,Z288⟩,(R (R (R (R u20 Z1011 20) u28 28) u52 52) u148 148),(R u101 Z1892 101),Z2765⟩,⟨⟨(R u42 Z474 42),(R Z4002 u114 114),(R u42 Z474 42),(R u42 Z474 42)⟩,(R Z1206 u32 32),Z2045,(R u121 Z2942 121)⟩,⟨⟨Z615,Z4130,Z615,Z615⟩,Z1500,(R Z2270 u106 106),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨⟨Z87,Z3689,Z87,Z87⟩,(R u96 Z809 96),Z1782,Z2488⟩,⟨⟨(R Z352 u69 69),Z3937,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1066 85),(R u101 Z1936 101),Z2813⟩,⟨⟨(R Z510 u106 106),Z4038,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u121 Z1271 121),Z2062,Z3102⟩,⟨⟨Z660,(R Z4146 u114 114),Z660,Z660⟩,Z1536,(R u101 Z2317 101),Z3372⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 (R u65 Z862 65) 85),Z1818,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z400,Z3958,Z400,Z400⟩,(R u85 Z1103 85),(R u101 Z1985 101),Z2859⟩,⟨⟨(R u27 Z532 27),Z4086,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1340,(R (R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58) u170 170),Z3158⟩,⟨⟨Z706,Z4162,Z706,Z706⟩,Z1573,Z2382,Z3470⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3551,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z765,Z1659,Z2409⟩,⟨⟨Z174,Z3899,Z174,Z174⟩,(R u20 Z946 20),Z1868,(R (R Z2699 u84 84) u114 114)⟩,⟨⟨(R u65 Z450 65),Z3984,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1166 85),Z2026,(R u121 Z2930 121)⟩,⟨⟨Z594,Z4108,Z594,Z594⟩,(R u21 Z1462 21),Z2221,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R u1 Z44 1),(R u1 Z44 1)⟩,Z790,(R u42 Z1730 42),Z2433⟩,⟨⟨Z293,Z3920,Z293,Z293⟩,(R u21 Z1044 21),(R u101 Z1898 101),Z2769⟩,⟨⟨(R u42 Z478 42),Z4006,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u96 Z1222 96),Z2049,(R u121 Z2973 121)⟩,⟨⟨Z621,Z4134,Z621,Z621⟩,Z1517,Z2276,Z3317⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3694,(R u1 Z92 1),(R u1 Z92 1)⟩,Z814,Z1788,Z2547⟩,⟨⟨Z373,Z3941,Z373,Z373⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1940 101),Z2823⟩,⟨⟨Z516,Z4043,Z516,Z516⟩,Z1296,(R u57 (R u42 Z2070 42) 57),(R u57 Z3112 57)⟩,⟨⟨(R Z670 u69 69),Z4150,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u96 Z1540 96),Z2359,Z3412⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,Z883,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2630⟩,⟨⟨Z404,Z3962,Z404,Z404⟩,(R u85 Z1112 85),(R u101 Z1995 101),Z2875⟩,⟨⟨Z543,Z4091,Z543,Z543⟩,(R u27 Z1358 27),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨⟨Z719,Z4166,Z719,Z719⟩,(R u96 Z1587 96),Z2387,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3603,(R u65 Z23 65),(R u65 Z23 65)⟩,Z772,(R u37 (R u1 Z1678 1) 37),Z2415⟩,⟨⟨Z182,Z3906,Z182,Z182⟩,Z981,(R u37 Z1876 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u42 Z463 42),Z3992,(R u42 Z463 42),(R u42 Z463 42)⟩,(R u85 Z1170 85),Z2031,(R u121 Z2934 121)⟩,⟨⟨Z600,Z4112,Z600,Z600⟩,(R u85 Z1481 85),Z2256,(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z800 u32 32),(R (R Z1763 u106 106) u114 114),(R (R (R Z2457 u44 44) u46 46) u176 176)⟩,⟨⟨Z332,Z3928,Z332,Z332⟩,(R u21 Z1050 21),(R u37 Z1906 37),Z2777⟩,⟨⟨Z488,Z4010,Z488,Z488⟩,(R Z1231 u84 84),Z2054,(R u121 Z3028 121)⟩,⟨⟨(R Z644 u5 5),Z4138,(R Z644 u5 5),(R Z644 u5 5)⟩,(R Z1521 u32 32),(R u37 Z2296 37),Z3322⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3754,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u96 Z819 96),Z1799,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z377 u136 136),Z3949,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u21 Z1079 21),(R u37 Z1959 37),Z2830⟩,⟨⟨(R u27 Z520 27),Z4047,(R u27 Z520 27),(R u27 Z520 27)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2102 121),Z3129⟩,⟨⟨Z677,Z4154,Z677,Z677⟩,Z1546,Z2371,Z3425⟩⟩,⟨⟨⟨Z150,Z3823,Z150,Z150⟩,(R u20 Z897 20),Z1849,Z2642⟩,⟨⟨(R u1 Z411 1),Z3969,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1131 21),(R u101 Z2000 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z556,Z4095,Z556,Z556⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2198,Z3211⟩,⟨Z723,Z1599,Z2391,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3610,(R u65 Z31 65),(R u65 Z31 65)⟩,Z776,(R u101 (R u65 Z1704 65) 101),Z2424⟩,⟨⟨(R Z272 u5 5),Z3911,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u20 Z990 20),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z470,Z3998,Z470,Z470⟩,(R u20 Z1189 20),Z2035,(R u121 Z2938 121)⟩,⟨⟨Z609,Z4126,Z609,Z609⟩,(R u85 Z1488 85),Z2266,(R u128 (R u96 Z3303 96) 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R u65 Z68 65),(R u65 Z68 65)⟩,Z805,Z1772,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z343,Z3933,Z343,Z343⟩,(R u85 Z1060 85),(R u101 Z1932 101),(R Z2804 u114 114)⟩,⟨⟨Z499,Z4015,Z499,Z499⟩,(R u57 Z1245 57),Z2058,Z3052⟩,⟨⟨Z650,(R Z4142 u114 114),Z650,Z650⟩,(R u96 Z1529 96),(R u101 Z2310 101),Z3328⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R u1 Z836 1) 21),Z1810,Z2594⟩,⟨⟨Z385,Z3954,Z385,Z385⟩,(R u21 Z1083 21),(R u37 Z1970 37),Z2849⟩,⟨⟨(R u27 Z528 27),Z4080,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1336,(R u42 Z2126 42),(R u121 Z3143 121)⟩,⟨⟨(R (R Z694 u46 46) u142 142),Z4158,(R (R Z694 u46 46) u142 142),(R (R Z694 u46 46) u142 142)⟩,Z1569,(R Z2378 u106 106),Z3446⟩⟩,⟨⟨⟨Z156,Z3866,Z156,Z156⟩,Z908,Z1853,Z2646⟩,⟨⟨(R u1 Z420 1),Z3974,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1142 21),Z2017,Z2908⟩,⟨⟨Z567,Z4099,Z567,Z567⟩,Z1436,Z2206,Z3231⟩,⟨Z731,(R u128 (R u96 Z1641 96) 128),Z2398,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,(R u1 Z6 1),(R u1 Z6 1)⟩,Z744,(R u128 (R u96 Z1650 96) 128),Z2404⟩,⟨⟨(R u20 Z161 20),Z3896,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u20 Z943 20),Z1865,(R (R Z2695 u84 84) u114 114)⟩,⟨⟨(R u65 Z440 65),Z3979,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1157 85),Z2022,(R u57 Z2927 57)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4105,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,(R u21 Z1452 21),Z2218,(R (R Z3237 u59 59) u191 191)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R u1 Z38 1),(R u1 Z38 1)⟩,Z784,(R u42 Z1727 42),Z2429⟩,⟨⟨Z289,Z3917,Z289,Z289⟩,(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148),(R u101 Z1894 101),Z2766⟩,⟨⟨(R u42 Z475 42),Z4003,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u96 Z1216 96),Z2046,(R u121 Z2943 121)⟩,⟨⟨Z616,Z4131,Z616,Z616⟩,Z1506,(R Z2271 u106 106),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨⟨Z88,Z3690,Z88,Z88⟩,Z810,Z1784,(R u57 Z2490 57)⟩,⟨⟨Z353,Z3938,Z353,Z353⟩,(R u85 Z1068 85),(R u101 Z1937 101),Z2814⟩,⟨⟨Z512,Z4040,Z512,Z512⟩,(R u121 Z1280 121),Z2063,Z3105⟩,⟨⟨(R Z665 u69 69),(R Z4147 u114 114),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u96 Z1537 96),(R u101 Z2322 101),Z3375⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 (R u65 Z868 65) 85),Z1819,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z401,Z3959,Z401,Z401⟩,(R u85 Z1107 85),(R u101 Z1986 101),Z2862⟩,⟨⟨Z534,(R Z4087 u114 114),Z534,Z534⟩,(R u27 Z1352 27),Z2170,Z3167⟩,⟨⟨Z708,Z4163,Z708,Z708⟩,(R Z1577 u32 32),Z2383,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3598,(R u65 Z19 65),(R u65 Z19 65)⟩,Z767,(R u37 (R u1 Z1666 1) 37),Z2412⟩,⟨⟨Z176,Z3901,Z176,Z176⟩,(R u27 Z954 27),Z1869,Z2700⟩,⟨⟨Z455,Z3989,Z455,Z455⟩,(R u85 Z1167 85),Z2028,(R u121 Z2931 121)⟩,⟨⟨Z596,Z4109,Z596,Z596⟩,(R u21 Z1467 21),Z2222,Z3263⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R u1 Z45 1),(R u1 Z45 1)⟩,Z792,(R u42 Z1732 42),Z2435⟩,⟨⟨(R Z298 u69 69),Z3921,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1045 21),(R u101 Z1901 101),Z2770⟩,⟨⟨(R u42 Z479 42),Z4007,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u96 Z1223 96),Z2050,(R u121 Z2976 121)⟩,⟨⟨(R Z639 u5 5),Z4135,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1518,(R u37 Z2287 37),Z3318⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3696,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u96 Z815 96),Z1791,Z2548⟩,⟨⟨(R Z374 u136 136),Z3942,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1076,(R u101 Z1941 101),Z2824⟩,⟨⟨Z517,Z4044,Z517,Z517⟩,Z1305,(R u57 (R u42 Z2074 42) 57),(R u57 Z3117 57)⟩,⟨⟨Z671,Z4151,Z671,Z671⟩,(R u96 Z1542 96),Z2365,Z3415⟩⟩,⟨⟨⟨Z146,Z3820,Z146,Z146⟩,(R u20 Z894 20),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2636⟩,⟨⟨Z405,Z3964,Z405,Z405⟩,Z1128,(R u101 Z1996 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z545,Z4092,Z545,Z545⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨⟨Z720,Z4167,Z720,Z720⟩,(R u96 Z1588 96),Z2388,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3604,(R u65 Z25 65),(R u65 Z25 65)⟩,Z773,(R u101 (R u65 Z1692 65) 101),Z2417⟩,⟨⟨Z185,Z3908,Z185,Z185⟩,(R (R Z983 u84 84) u91 91),(R u37 Z1879 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z465,Z3993,Z465,Z465⟩,(R u85 Z1171 85),Z2032,(R u121 Z2935 121)⟩,⟨⟨Z602,Z4113,Z602,Z602⟩,(R u85 Z1482 85),Z2257,(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z801 u32 32),Z1765,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z333,Z3930,Z333,Z333⟩,(R u21 Z1053 21),(R u37 Z1908 37),Z2778⟩,⟨⟨Z491,Z4012,Z491,Z491⟩,Z1235,Z2055,(R u121 Z3036 121)⟩,⟨⟨Z645,Z4139,Z645,Z645⟩,(R Z1524 u32 32),(R (R Z2299 u46 46) u173 173),Z3323⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3755,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u96 Z820 96),Z1800,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z380,Z3951,Z380,Z380⟩,(R u21 Z1080 21),(R u37 Z1960 37),Z2832⟩,⟨⟨Z521,Z4048,Z521,Z521⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2106 121),(R u121 Z3132 121)⟩,⟨⟨Z683,Z4155,Z683,Z683⟩,Z1553,Z2375,Z3427⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3824,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u20 Z898 20),Z1850,Z2643⟩,⟨⟨(R u1 Z414 1),Z3971,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1133 21),Z2009,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z559 u91 91),Z4096,(R Z559 u91 91),(R Z559 u91 91)⟩,(R (R (R u27 Z1367 27) u59 59) u155 155),Z2200,Z3225⟩,⟨Z724,(R Z1605 u91 91),Z2392,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3612,(R u65 Z32 65),(R u65 Z32 65)⟩,Z777,Z1712,Z2425⟩,⟨⟨Z284,Z3913,Z284,Z284⟩,(R u20 Z992 20),(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z471,Z3999,Z471,Z471⟩,(R u20 Z1194 20),Z2042,(R u121 Z2939 121)⟩,⟨⟨Z612,Z4127,Z612,Z612⟩,(R u85 Z1490 85),Z2267,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3666,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 Z806 96),Z1773,Z2472⟩,⟨⟨Z344,Z3934,Z344,Z344⟩,(R u85 Z1062 85),(R u101 Z1933 101),Z2806⟩,⟨⟨Z502,Z4016,Z502,Z502⟩,(R u57 (R u27 Z1248 27) 57),Z2059,(R u128 Z3090 128)⟩,⟨⟨Z651,(R Z4143 u114 114),Z651,Z651⟩,(R u96 Z1530 96),(R u101 Z2311 101),Z3351⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3769,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 (R u1 Z842 1) 21),Z1811,Z2606⟩,⟨⟨Z386,Z3955,Z386,Z386⟩,(R u21 Z1084 21),(R u37 Z1971 37),Z2850⟩,⟨⟨(R u27 Z529 27),Z4083,(R u27 Z529 27),(R u27 Z529 27)⟩,Z1337,(R (R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨⟨(R (R Z695 u46 46) u142 142),Z4159,(R (R Z695 u46 46) u142 142),(R (R Z695 u46 46) u142 142)⟩,(R u27 Z1570 27),Z2379,Z3447⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3868,(R u20 Z157 20),(R u20 Z157 20)⟩,Z926,Z1854,Z2678⟩,⟨⟨(R u1 Z421 1),Z3975,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1143 21),Z2018,(R u57 Z2923 57)⟩,⟨⟨Z570,Z4100,Z570,Z570⟩,(R u96 Z1439 96),Z2209,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z732,(R u128 (R u96 Z1645 96) 128),Z2399,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3547,(R u1 Z9 1),(R u1 Z9 1)⟩,Z754,(R u128 (R u96 Z1651 96) 128),Z2406⟩,⟨⟨Z163,Z3897,Z163,Z163⟩,(R u27 (R u20 Z944 20) 27),Z1866,(R (R Z2696 u84 84) u114 114)⟩,⟨⟨(R u65 Z443 65),Z3980,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1158 85),Z2023,(R u57 Z2928 57)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z4106 u114 114),(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R u21 Z1456 21),Z2219,(R u128 Z3240 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R u1 Z39 1),(R u1 Z39 1)⟩,Z786,Z1728,Z2430⟩,⟨⟨Z290,Z3918,Z290,Z290⟩,(R (R (R (R u20 Z1014 20) u28 28) u52 52) u148 148),(R u101 Z1895 101),Z2767⟩,⟨⟨Z476,Z4004,Z476,Z476⟩,(R u96 Z1217 96),Z2047,(R u121 Z2944 121)⟩,⟨⟨Z617,Z4132,Z617,Z617⟩,Z1507,(R Z2272 u106 106),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3691,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u96 Z811 96),Z1785,Z2511⟩,⟨⟨Z369,Z3939,Z369,Z369⟩,(R u85 Z1069 85),(R u101 Z1938 101),Z2815⟩,⟨⟨Z513,Z4041,Z513,Z513⟩,(R Z1282 u91 91),Z2064,(R u57 Z3106 57)⟩,⟨⟨(R Z668 u69 69),Z4148,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u96 Z1538 96),Z2325,Z3384⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 (R u65 Z873 65) 85),Z1822,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z402,Z3960,Z402,Z402⟩,(R u85 Z1108 85),(R u101 Z1987 101),Z2863⟩,⟨⟨Z539,(R Z4088 u114 114),Z539,Z539⟩,(R u27 Z1353 27),Z2188,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨⟨Z715,Z4164,Z715,Z715⟩,(R u96 Z1582 96),Z2385,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3601,(R u65 Z21 65),(R u65 Z21 65)⟩,Z769,(R u37 (R u1 Z1672 1) 37),Z2413⟩,⟨⟨Z178,Z3904,Z178,Z178⟩,Z955,(R u37 Z1873 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z459,Z3990,Z459,Z459⟩,(R u85 Z1168 85),Z2029,(R u121 Z2932 121)⟩,⟨⟨Z597,Z4110,Z597,Z597⟩,(R Z1470 u157 157),Z2254,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3645,(R Z61 u130 130),(R Z61 u130 130)⟩,Z795,Z1735,Z2444⟩,⟨⟨(R Z326 u5 5),Z3923,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1046 21),(R u101 (R Z1904 u69 69) 101),Z2771⟩,⟨⟨Z480,Z4008,Z480,Z480⟩,Z1224,Z2051,(R u121 Z2979 121)⟩,⟨⟨(R Z640 u5 5),Z4136,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1519,(R u37 Z2290 37),Z3319⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3750,(R u1 Z103 1),(R u1 Z103 1)⟩,Z816,Z1796,Z2551⟩,⟨⟨(R Z375 u136 136),Z3944,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1077 21),Z1957,Z2826⟩,⟨⟨(R u27 Z518 27),Z4045,(R u27 Z518 27),(R u27 Z518 27)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2076 57),(R u57 Z3118 57)⟩,⟨⟨Z672,Z4152,Z672,Z672⟩,Z1543,Z2369,Z3417⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3821,(R u20 Z147 20),(R u20 Z147 20)⟩,(R u20 Z895 20),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2640⟩,⟨⟨Z406,Z3967,Z406,Z406⟩,Z1129,(R u101 Z1997 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z547,Z4093,Z547,Z547⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z721,(R u96 Z1589 96),Z2389,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3606,(R u65 Z26 65),(R u65 Z26 65)⟩,Z774,(R u101 (R u65 Z1698 65) 101),Z2420⟩,⟨⟨(R Z190 u84 84),Z3909,(R Z190 u84 84),(R Z190 u84 84)⟩,(R (R Z984 u84 84) u91 91),(R u37 Z1880 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u42 Z466 42),Z3994,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1182,Z2033,(R u121 Z2936 121)⟩,⟨⟨Z604,Z4124,Z604,Z604⟩,(R u85 Z1484 85),Z2258,(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z802 u32 32),Z1770,(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨Z334,Z3931,Z334,Z334⟩,(R u21 Z1057 21),(R u37 Z1911 37),(R Z2801 u114 114)⟩,⟨⟨Z496,Z4013,Z496,Z496⟩,(R u57 (R u27 Z1239 27) 57),Z2056,(R u121 Z3037 121)⟩,⟨⟨Z647,Z4140,Z647,Z647⟩,(R Z1526 u32 32),(R u101 Z2304 101),Z3325⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z822 96),Z1801,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z382,Z3952,Z382,Z382⟩,(R u21 Z1081 21),(R u37 Z1961 37),Z2837⟩,⟨⟨(R u27 Z522 27),Z4049,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1317,(R u121 Z2109 121),(R u121 Z3137 121)⟩,⟨⟨Z688,Z4156,Z688,Z688⟩,(R u27 Z1565 27),(R Z2376 u106 106),Z3430⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3825,(R u20 Z153 20),(R u20 Z153 20)⟩,(R u20 Z899 20),Z1851,Z2644⟩,⟨⟨(R u1 Z415 1),Z3972,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1140 21),Z2011,(R u128 Z2902 128)⟩,⟨⟨Z565,Z4097,Z565,Z565⟩,(R u96 Z1432 96),Z2201,Z3226⟩,⟨Z727,(R u128 (R u96 Z1636 96) 128),Z2394,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3613,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z778,(R u42 Z1723 42),Z2426⟩,⟨⟨Z285,Z3914,Z285,Z285⟩,(R u20 Z995 20),(R u101 Z1890 101),Z2753⟩,⟨⟨(R u42 Z472 42),Z4000,(R u42 Z472 42),(R u42 Z472 42)⟩,(R u20 Z1195 20),Z2043,(R u121 Z2940 121)⟩,⟨⟨Z613,Z4128,Z613,Z613⟩,(R u85 Z1493 85),Z2268,(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,(R u65 Z70 65),(R u65 Z70 65)⟩,Z807,Z1774,(R u128 Z2475 128)⟩,⟨⟨(R Z349 u69 69),Z3935,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1064 85),(R u101 Z1934 101),Z2811⟩,⟨⟨(R Z507 u106 106),Z4036,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u57 (R u27 Z1251 27) 57),Z2060,(R u128 Z3091 128)⟩,⟨⟨Z656,(R Z4144 u114 114),Z656,Z656⟩,Z1532,(R u101 Z2313 101),Z3352⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 (R u1 Z847 1) 21),Z1813,Z2607⟩,⟨⟨Z389,Z3956,Z389,Z389⟩,(R u21 Z1085 21),(R u37 Z1972 37),Z2855⟩,⟨⟨Z530,Z4084,Z530,Z530⟩,Z1338,(R (R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨⟨(R (R Z696 u46 46) u142 142),Z4160,(R (R Z696 u46 46) u142 142),(R (R Z696 u46 46) u142 142)⟩,(R u27 Z1571 27),(R Z2380 u106 106),Z3449⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3871,(R u20 Z158 20),(R u20 Z158 20)⟩,(R (R Z932 u84 84) u114 114),Z1858,Z2679⟩,⟨⟨(R Z429 u137 137),Z3976,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u21 Z1144 21),Z2019,(R u57 Z2924 57)⟩,⟨⟨Z576,Z4101,Z576,Z576⟩,(R (R Z1444 u84 84) u91 91),Z2211,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z734,(R u96 Z1646 96),Z2400,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3550,(R u1 Z10 1),(R u1 Z10 1)⟩,Z761,(R u96 Z1653 96),Z2408⟩,⟨⟨Z172,Z3898,Z172,Z172⟩,(R u27 (R u20 Z945 20) 27),Z1867,(R (R Z2697 u84 84) u114 114)⟩,⟨⟨(R u65 Z449 65),Z3983,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1159 85),Z2025,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z592,Z4107,Z592,Z592⟩,(R u21 Z1461 21),Z2220,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R u1 Z43 1),(R u1 Z43 1)⟩,Z788,(R u42 Z1729 42),Z2432⟩,⟨⟨Z291,Z3919,Z291,Z291⟩,(R (R (R (R u20 Z1015 20) u28 28) u52 52) u148 148),(R u101 Z1896 101),Z2768⟩,⟨⟨(R u42 Z477 42),Z4005,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1218,Z2048,(R u121 Z2945 121)⟩,⟨⟨Z618,(R Z4133 u114 114),Z618,Z618⟩,Z1510,(R Z2275 u106 106),(R u128 Z3311 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3692,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 Z813 96),Z1787,(R Z2537 u114 114)⟩,⟨⟨Z370,Z3940,Z370,Z370⟩,(R u85 Z1073 85),(R u101 Z1939 101),Z2816⟩,⟨⟨(R u27 Z515 27),(R Z4042 u114 114),(R u27 Z515 27),(R u27 Z515 27)⟩,Z1288,(R u57 (R u42 Z2067 42) 57),(R u57 Z3111 57)⟩,⟨⟨(R Z669 u69 69),Z4149,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1539 96),Z2358,Z3385⟩⟩,⟨⟨⟨Z139,Z3817,Z139,Z139⟩,(R u85 (R u65 Z875 65) 85),Z1831,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z403,Z3961,Z403,Z403⟩,(R u85 Z1110 85),(R u101 Z1988 101),Z2869⟩,⟨⟨Z542,Z4090,Z542,Z542⟩,(R u27 Z1355 27),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z718,Z4165,Z718,Z718⟩,(R u96 Z1583 96),Z2386,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,(R u65 Z22 65),(R u65 Z22 65)⟩,Z771,(R u37 (R u1 Z1677 1) 37),Z2414⟩,⟨⟨Z180,Z3905,Z180,Z180⟩,(R u27 Z956 27),(R u37 Z1875 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z462,Z3991,Z462,Z462⟩,(R u85 Z1169 85),Z2030,(R u121 Z2933 121)⟩,⟨⟨Z598,Z4111,Z598,Z598⟩,(R u85 Z1475 85),Z2255,(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z798 u32 32),Z1751,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z331,Z3927,Z331,Z331⟩,(R u21 Z1049 21),Z1905,Z2776⟩,⟨⟨Z486,Z4009,Z486,Z486⟩,(R u96 Z1228 96),Z2053,(R u121 Z3027 121)⟩,⟨⟨(R Z642 u5 5),Z4137,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1520,(R u37 Z2291 37),Z3321⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3752,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z817 96),Z1797,Z2560⟩,⟨⟨(R Z376 u136 136),Z3948,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1078 21),Z1958,Z2829⟩,⟨⟨Z519,Z4046,Z519,Z519⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2080 57),(R u57 Z3124 57)⟩,⟨⟨Z674,Z4153,Z674,Z674⟩,Z1545,Z2370,Z3424⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3822,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u20 Z896 20),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2641⟩,⟨⟨(R u1 Z408 1),Z3968,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1130 21),(R u101 Z1998 101),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z551,Z4094,Z551,Z551⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2197,Z3209⟩,⟨Z722,Z1595,Z2390,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3608,(R u65 Z27 65),(R u65 Z27 65)⟩,Z775,(R u101 (R u65 Z1703 65) 101),Z2421⟩,⟨⟨Z247,(R Z3910 u114 114),Z247,Z247⟩,(R (R Z986 u84 84) u91 91),(R u37 Z1885 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u42 Z469 42),Z3997,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u20 Z1188 20),Z2034,(R u121 Z2937 121)⟩,⟨⟨Z606,(R Z4125 u114 114),Z606,Z606⟩,(R u85 Z1487 85),Z2259,(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,(R u65 Z67 65),(R u65 Z67 65)⟩,Z804,Z1771,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z335,(R Z3932 u114 114),Z335,Z335⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1912 37),(R Z2802 u114 114)⟩,⟨⟨Z497,Z4014,Z497,Z497⟩,(R u57 Z1242 57),Z2057,(R u121 Z3039 121)⟩,⟨⟨Z648,(R Z4141 u114 114),Z648,Z648⟩,(R u96 Z1527 96),(R u101 Z2307 101),Z3327⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3757,(R u65 Z117 65),(R u65 Z117 65)⟩,Z830,Z1808,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z383,(R Z3953 u114 114),Z383,Z383⟩,(R u21 Z1082 21),(R u37 Z1969 37),Z2838⟩,⟨⟨(R u27 Z524 27),Z4079,(R u27 Z524 27),(R u27 Z524 27)⟩,Z1335,(R Z2112 u106 106),(R u121 Z3138 121)⟩,⟨⟨(R (R Z693 u46 46) u142 142),Z4157,(R (R Z693 u46 46) u142 142),(R (R Z693 u46 46) u142 142)⟩,(R u27 Z1566 27),(R Z2377 u106 106),Z3445⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3854,(R u20 Z155 20),(R u20 Z155 20)⟩,Z903,Z1852,Z2645⟩,⟨⟨(R u1 Z417 1),(R Z3973 u114 114),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1141 21),Z2016,(R u128 Z2903 128)⟩,⟨⟨Z566,Z4098,Z566,Z566⟩,(R u96 Z1433 96),Z2205,Z3227⟩,⟨Z730,(R u128 (R u96 Z1639 96) 128),Z2395,Z3519⟩⟩⟩,⟨⟨⟨⟨Z35,Z3632,Z35,Z35⟩,Z781,Z1724,Z2427⟩,⟨⟨Z287,Z3915,Z287,Z287⟩,(R u20 Z1001 20),(R u101 Z1891 101),Z2764⟩,⟨⟨Z473,(R Z4001 u114 114),Z473,Z473⟩,(R u20 Z1201 20),Z2044,(R u121 Z2941 121)⟩,⟨⟨Z614,Z4129,Z614,Z614⟩,Z1496,Z2269,(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R u65 Z71 65),(R u65 Z71 65)⟩,Z808,Z1775,Z2483⟩,⟨⟨(R Z350 u69 69),Z3936,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1065 85),(R u101 Z1935 101),Z2812⟩,⟨⟨(R Z509 u106 106),Z4037,(R Z509 u106 106),(R Z509 u106 106)⟩,(R u121 Z1268 121),Z2061,(R u128 Z3095 128)⟩,⟨⟨Z657,(R Z4145 u114 114),Z657,Z657⟩,Z1533,(R u101 Z2316 101),Z3359⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R u1 Z849 1) 21),Z1814,Z2613⟩,⟨⟨Z397,Z3957,Z397,Z397⟩,(R Z1102 u150 150),(R u37 Z1973 37),Z2856⟩,⟨⟨(R u27 Z531 27),Z4085,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1339,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3155⟩,⟨⟨Z698,Z4161,Z698,Z698⟩,(R u27 Z1572 27),(R Z2381 u106 106),Z3469⟩⟩,⟨⟨⟨Z159,Z3872,Z159,Z159⟩,Z936,Z1861,Z2681⟩,⟨⟨(R u65 Z434 65),Z3977,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1154 u151 151),Z2020,(R u57 Z2925 57)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4102,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,Z1447,Z2214,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z737,(R u128 (R u96 Z1647 96) 128),Z2401,Z3525⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
