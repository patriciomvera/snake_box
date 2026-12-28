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
private def s2755172 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 9664495632) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 811043) (lf 1794243) (lf 2023669)) (node (node (lf 9887797121270329483268) (lf 2031651) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819243183) (lf 1728595) (lf 2089201)) (node (node (lf 17044108140563) (lf 16644833376) (lf 17044108140563) (lf 17044108140563)) (lf 8254873627) (lf 53332690034719) (lf 3326251)) (node (lf 1286173) (lf 581699) (lf 132506789404873) (lf 3375457))) (node (node (node (lf 2483200005) (lf 126454038577176) (lf 2483200005) (lf 2483200005)) (lf 385063) (lf 14832738445) (lf 16980582645)) (node (node (lf 927837191354318991) (lf 16644472884) (lf 927837191354318991) (lf 927837191354318991)) (lf 11879702673) (lf 1540282755446358086) (lf 3326211)) (node (node (lf 118207768879251) (lf 16107044971) (lf 118207768879251) (lf 118207768879251)) (lf 68723570810925) (lf 123710025162911) (lf 3391803)) (node (lf 52231030448159) (lf 112713432342661) (lf 1941613) (lf 3424615))) (node (node (node (lf 4764917767) (lf 10469859356) (lf 4764917767) (lf 4764917767)) (lf 162730942431240) (lf 16040714383) (lf 8389615675)) (node (node (lf 10134659219) (lf 16107044931) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 123709622509721) (lf 3375385)) (node (lf 1261025489527685140) (lf 16980091037) (lf 193520556818464) (lf 3342663)) (node (lf 8191210140627843072142) (lf 118210990497927) (lf 62129856897103) (lf 3457393))) (node (node (node (lf 1677795333) (lf 139648580960286) (lf 1677795333) (lf 1677795333)) (lf 7315365933) (lf 123709085573321) (lf 2089087)) (node (node (lf 3556974613) (lf 138551887888456) (lf 3556974613) (lf 3556974613)) (lf 4228177943) (lf 14967070931) (lf 3211553)) (node (lf 1269787) (lf 17114325167) (lf 1603336999258325028) (lf 3424597)) (node (lf 88521357598865) (lf 128106595147913) (lf 62129856946257) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 16644177936) (lf 1597573) (lf 1597573)) (lf 1859747) (lf 5436448837) (lf 2007219)) (node (node (lf 112710479093893) (lf 17046683683) (lf 112710479093893) (lf 112710479093893)) (lf 16040452263) (lf 6107619411) (lf 2072801)) (node (node (lf 2080579607) (lf 876644) (lf 2080579607) (lf 2080579607)) (lf 16845873339) (lf 69825498701903) (lf 3375413)) (node (lf 10477894764999764770828) (lf 1630403) (lf 131957033582792) (lf 3490145))) (node (node (node (lf 10000343173) (lf 16644243480) (lf 10000343173) (lf 10000343173)) (lf 6912532487) (lf 6376005711) (lf 16712130775)) (node (node (lf 97316511015049) (lf 13423370312) (lf 97316511015049) (lf 97316511015049)) (lf 16174686381) (lf 122610110881991) (lf 3482023)) (node (node (lf 118208171532435) (lf 16912449643) (lf 118208171532435) (lf 118208171532435)) (lf 11658900734477227884572) (lf 140202699612319) (lf 3277117)) (node (lf 86441664369572614550798358) (lf 56630151028807) (lf 68727060930637) (lf 3178861))) (node (node (node (lf 11208302727) (lf 139648446742556) (lf 11208302727) (lf 11208302727)) (lf 1532077) (lf 62128917192783) (lf 16980599003)) (node (node (lf 14161240211) (lf 16912449603) (lf 14161240211) (lf 14161240211)) (lf 1387137825643986964) (lf 136904298930377) (lf 3490073)) (node (lf 101715094462613) (lf 1564735) (lf 15101321437) (lf 3457353)) (node (lf 53328528793629) (lf 127008023044231) (lf 69826438291535) (lf 3391859))) (node (node (node (lf 4899151881) (lf 13423108168) (lf 4899151881) (lf 4899151881)) (lf 12684992653) (lf 123709085556937) (lf 1720444884832075838)) (node (node (lf 83417800140907063963435012) (lf 126458199326806) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 170428463366166) (lf 9224371956933029675162) (lf 3227941)) (node (lf 10404224882845128286226) (lf 1144019321196232862) (lf 1612349146651181094) (lf 3359063)) (node (lf 123705863954577) (lf 8560262138234951729288) (lf 1657386792662171728) (lf 3408255)))) (node (node (node (node (lf 1335443) (lf 10939990040) (lf 1335443) (lf 1335443)) (lf 3557072901) (lf 5167947789) (lf 2023603)) (node (node (lf 43432789811215) (lf 109963242962996) (lf 43432789811215) (lf 43432789811215)) (lf 8781505959783715618958) (lf 981902380672499858) (lf 1144052860462170336)) (node (node (lf 5838675991) (lf 16912449636) (lf 5838675991) (lf 5838675991)) (lf 12550824091) (lf 69825364418639) (lf 3506485)) (node (lf 121506572230805) (lf 5167980613) (lf 893035) (lf 3342691))) (node (node (node (lf 11074117765) (lf 10940022812) (lf 11074117765) (lf 11074117765)) (lf 126455515504802) (lf 7449862223) (lf 16712114393)) (node (node (lf 7674638256168252850312) (lf 15033983072) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 434227) (lf 9076798002144061571270) (lf 3178761)) (node (node (lf 963857191810515078) (lf 16644964464) (lf 963857191810515078) (lf 963857191810515078)) (lf 16980091067) (lf 140202699514015) (lf 3277119)) (node (lf 122606218076311) (lf 56630687948871) (lf 68726792429613) (lf 3162479))) (node (node (node (lf 13355835527) (lf 117658348077086) (lf 13355835527) (lf 13355835527)) (lf 1532067) (lf 62127843418185) (lf 2072701)) (node (node (lf 1677893651) (lf 117661166649416) (lf 1677893651) (lf 1677893651)) (lf 9002857885867424759972) (lf 1117015867454570696) (lf 3277083)) (node (lf 119309428007061) (lf 4228243487) (lf 6913040483) (lf 3195211)) (node (lf 53328528777241) (lf 40136939708425) (lf 110621361574202983892762670) (lf 3449251))) (node (node (node (lf 110511187370119) (lf 819235) (lf 110511187370119) (lf 110511187370119)) (lf 7449485359) (lf 132506252353737) (lf 17114816735)) (node (node (lf 86321931657349) (lf 16644751446) (lf 86321931657349) (lf 86321931657349)) (lf 136901614280857) (lf 139103053652125) (lf 3457321)) (node (lf 87421711769747) (lf 1548473) (lf 127008828350631) (lf 3490135)) (node (lf 123705863938201) (lf 12175328519692063703106) (lf 8892402629997261095088) (lf 3539327)))) (node (node (node (node (lf 872488965) (lf 109961363914776) (lf 872488965) (lf 872488965)) (lf 88255274414894044026257412) (lf 14027432077) (lf 1859795)) (node (node (lf 96217938927759) (lf 126455917625396) (lf 96217938927759) (lf 96217938927759)) (lf 3288702993) (lf 186922480205844) (lf 3227907)) (node (node (lf 5838725143) (lf 131956831289446) (lf 5838725143) (lf 5838725143)) (lf 33539064504349) (lf 123710025195735) (lf 3424567)) (node (lf 8117414157133615939724) (lf 55530236715013) (lf 1941739) (lf 3457381))) (node (node (node (lf 1105927) (lf 117658213859356) (lf 1105927) (lf 1105927)) (lf 3288637449) (lf 14027448463) (lf 9187586568371679461560)) (node (node (lf 1812111379) (lf 15436636262) (lf 1812111379) (lf 1812111379)) (lf 12550840499) (lf 9076798002144061472918) (lf 3522835)) (node (node (lf 18143619768329) (lf 17047683198) (lf 18143619768329) (lf 18143619768329)) (lf 12685058221) (lf 1843297) (lf 3342661)) (node (lf 7010483411371519295630) (lf 98531217821735768159698950) (lf 1135039063399415980) (lf 3342703))) (node (node (node (lf 1122313) (lf 15771877406) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 53331750363153) (lf 208915598884924)) (node (node (lf 29139004497941) (lf 13422649416) (lf 29139004497941) (lf 29139004497941)) (lf 9002857885867424645268) (lf 6376087579) (lf 3440925)) (node (lf 7969822190145161576596) (lf 11732696719070832476190) (lf 55531981545509) (lf 3359055)) (node (lf 10625756950164884652048) (lf 1477220814650114056) (lf 140203773452463) (lf 3391869))) (node (node (node (lf 110511187435657) (lf 1335403) (lf 110511187435657) (lf 110511187435657)) (lf 4228243471) (lf 8855378520966094717072) (lf 2089213)) (node (node (lf 702645114753925252) (lf 126458870415456) (lf 702645114753925252) (lf 702645114753925252)) (lf 4094124083) (lf 1135030266232406172) (lf 3195179)) (node (lf 837756402579759250) (lf 1515681) (lf 9076843046387410583718) (lf 3440987)) (node (lf 15100813465) (lf 1925325) (lf 811091) (lf 13087408144))))) (node (node (node (node (node (lf 1106053) (lf 126453501706256) (lf 1106053) (lf 1106053)) (lf 1351843) (lf 1925339) (lf 2056437)) (node (node (lf 86321394720901) (lf 2031779) (lf 86321394720901) (lf 86321394720901)) (lf 16040468655) (lf 712787) (lf 2089185)) (node (node (lf 1677910035) (lf 138553498501216) (lf 1677910035) (lf 1677910035)) (lf 94905178124558541550665754) (lf 53332690001999) (lf 3457327)) (node (lf 33537319477275) (lf 680003) (lf 136904835915977) (lf 3408225))) (node (node (node (lf 4630683653) (lf 10201423896) (lf 4630683653) (lf 4630683653)) (lf 6912598055) (lf 8707854109071898083468) (lf 16712114357)) (node (node (lf 1187857) (lf 138550545711156) (lf 1187857) (lf 1187857)) (lf 16174686383) (lf 1540282755446358038) (lf 3350935)) (node (node (lf 87421443301511) (lf 16108052592) (lf 87421443301511) (lf 87421443301511)) (lf 68723570810909) (lf 123710025097375) (lf 3522875)) (node (lf 34636696870935) (lf 112163408068740) (lf 68727060930661) (lf 3457383))) (node (node (node (lf 4765048839) (lf 131951865233436) (lf 4765048839) (lf 4765048839)) (lf 483373) (lf 8781650092566125265038) (lf 8523833435)) (node (node (lf 10403094675) (lf 16107724912) (lf 10403094675) (lf 10403094675)) (lf 33538661834773) (lf 136903762043081) (lf 3408153)) (node (lf 1261021641035644936) (lf 103915996946589) (lf 1585320401457250336) (lf 3375433)) (node (lf 8191210140077751713934) (lf 127007083520135) (lf 62129856897071) (lf 3482023))) (node (node (node (lf 40133852209157) (lf 12080930868) (lf 40133852209157) (lf 40133852209157)) (lf 11879686309) (lf 132505178595529) (lf 69827243663423)) (node (node (lf 1946329093) (lf 139651399532616) (lf 1946329093) (lf 1946329093)) (lf 170428463464486) (lf 16846151899) (lf 3244321)) (node (lf 17044376608787) (lf 17114325151) (lf 1603340847750348836) (lf 3473749)) (node (lf 10805829785) (lf 8560262142083443769540) (lf 62129856946225) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 138548129792016) (lf 1204359) (lf 1204359)) (lf 1351717) (lf 7315529805) (lf 2056439)) (node (node (lf 112711552966797) (lf 17046986878) (lf 112711552966797) (lf 112711552966797)) (lf 12819226767) (lf 5839151123) (lf 2040049)) (node (node (lf 47830836387863) (lf 1925220) (lf 47830836387863) (lf 47830836387863)) (lf 12819325107) (lf 53332689936415) (lf 3391797)) (node (lf 10478020867438799962132) (lf 1728707) (lf 136355080093896) (lf 3514795))) (node (node (node (lf 11074084997) (lf 138548666662936) (lf 11074084997) (lf 11074084997)) (lf 6912598055) (lf 7449747535) (lf 17114783975)) (node (node (lf 6493974569610265067656) (lf 14362001475) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833297) (lf 119311441649815) (lf 3514795)) (node (node (lf 118208171532423) (lf 16913358972) (lf 118208171532423) (lf 118208171532423)) (lf 11658900734476825231388) (lf 140202699579599) (lf 3309885)) (node (lf 86441664369572614550765582) (lf 56630687899719) (lf 68727060930605) (lf 3244397))) (node (node (node (lf 13355786375) (lf 10940039198) (lf 13355786375) (lf 13355786375)) (lf 1433763) (lf 53331750412305) (lf 16980598971)) (node (node (lf 7748434236364146507923) (lf 16913031292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11363464594523139899412) (lf 123709622395033) (lf 3522841)) (node (lf 119307817394327) (lf 4228341791) (lf 15101272273) (lf 3490121)) (node (lf 53328528793625) (lf 7896134315035445444742) (lf 69826438291503) (lf 3506547))) (node (node (node (lf 79791760533807327459983364) (lf 14362001443) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433647) (lf 132505178579145) (lf 1720444884831944766)) (node (node (lf 86321931657363) (lf 14362173526) (lf 86321931657363) (lf 86321931657363)) (lf 1396149972701069334) (lf 123709890977949) (lf 3375401)) (node (lf 10404368998033204142098) (lf 1564861) (lf 1612345298024710182) (lf 3408215)) (node (lf 15100813471) (lf 8560262142083443769480) (lf 1657386792662171696) (lf 3441023)))) (node (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (lf 6778429477) (lf 14027432133) (lf 2056419)) (node (node (lf 87420906365063) (lf 117659824472116) (lf 87420906365063) (lf 87420906365063)) (lf 1450033) (lf 5570600981) (lf 3162371)) (node (node (lf 2080563219) (lf 17046683748) (lf 2080563219) (lf 2080563219)) (lf 16845856923) (lf 69825364418591) (lf 3522869)) (node (lf 6936696433977169445004) (lf 55530505183301) (lf 909419) (lf 3375461))) (node (node (node (lf 11074183301) (lf 98966515908636) (lf 11074183301) (lf 11074183301)) (lf 3288653861) (lf 100949364644900102929432590) (lf 16712114361)) (node (node (lf 7674638256168252833928) (lf 819267) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959857203) (lf 8191327264458147414166) (lf 3178765)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (lf 103916399665309) (lf 9371954918371161194702) (lf 3350935)) (node (lf 105014032031887) (lf 56630687883271) (lf 110016382146554406048989228) (lf 3211631))) (node (node (node (lf 11208417415) (lf 123155906297886) (lf 11208417415) (lf 11208417415)) (lf 1053944579064430754) (lf 62128917192781) (lf 68727732019261)) (node (node (lf 1946329107) (lf 123158724870216) (lf 1946329107) (lf 1946329107)) (lf 9002857885867424759956) (lf 1008925627905540248) (lf 3293467)) (node (lf 119309428007049) (lf 8523341871) (lf 106993846205060452603936802) (lf 3244363)) (node (lf 53328528777233) (lf 44535120437257) (lf 140203907735783) (lf 3187075))) (node (node (node (lf 84122371432581) (lf 1335396) (lf 84122371432581) (lf 84122371432581)) (lf 4228243495) (lf 123709085524113) (lf 17114718431)) (node (node (lf 99516339658901) (lf 138552827412566) (lf 99516339658901) (lf 99516339658901)) (lf 16711622809) (lf 1135030266232520908) (lf 3506473)) (node (lf 102815008792731) (lf 1548465) (lf 9076870068535266394310) (lf 3539287)) (node (lf 10805813393) (lf 1695949) (lf 1007715) (lf 83572547584016)))) (node (node (node (node (lf 1409359877) (lf 117657945423896) (lf 1409359877) (lf 1409359877)) (lf 99517413499013) (lf 14832738501) (lf 1859763)) (node (node (lf 113810124972175) (lf 12080472116) (lf 113810124972175) (lf 113810124972175)) (lf 7583703085) (lf 186922480205844) (lf 3252619)) (node (node (lf 5838659591) (lf 16644882534) (lf 5838659591) (lf 5838659591)) (lf 68723570860085) (lf 123710025195679) (lf 3473719)) (node (lf 8117414155484147122316) (lf 6778626117) (lf 1958123) (lf 3539301))) (node (node (node (lf 1543577607) (lf 123155772080156) (lf 1543577607) (lf 1543577607)) (lf 162730942447652) (lf 14966972615) (lf 2056315)) (node (node (lf 5570207763) (lf 1925187) (lf 5570207763) (lf 5570207763)) (lf 12148170899) (lf 9076798001593970114710) (lf 3178773)) (node (node (lf 18143619751945) (lf 139654889193596) (lf 18143619751945) (lf 18143619751945)) (lf 12685058205) (lf 53332689952801) (lf 3211591)) (node (lf 8191075032088930599054) (lf 118211393167559) (lf 1080994218401956012) (lf 3375473))) (node (node (node (lf 1677795335) (lf 131951999451166) (lf 1677795335) (lf 1677795335)) (lf 7315267629) (lf 62127843385361) (lf 1711436586065690684)) (node (node (lf 1946361877) (lf 15772221512) (lf 1946361877) (lf 1946361877)) (lf 4228276263) (lf 8255135771) (lf 3490077)) (node (lf 7969822186296669536392) (lf 12819325087) (lf 59930162274341) (lf 3178833)) (node (lf 88521357631641) (lf 1477224663142154248) (lf 8855513644349823500462) (lf 3416479))) (node (node (node (lf 900799099506311300) (lf 1925283) (lf 900799099506311300) (lf 900799099506311300)) (lf 7449600047) (lf 8855446076609906966672) (lf 17114800369)) (node (node (lf 810731505810817156) (lf 15033262176) (lf 810731505810817156) (lf 810731505810817156)) (lf 8254890043) (lf 1826911) (lf 3244331)) (node (lf 981886983952629915) (lf 855787295642878112) (lf 9076870068535266164902) (lf 3490139)) (node (lf 15100813457) (lf 1695939) (lf 811059) (lf 109960827043856))))) (node (node (node (node (node (lf 1204357) (lf 15771762704) (lf 1204357) (lf 1204357)) (lf 1368227) (lf 1053962173398220994) (lf 2007267)) (node (node (lf 95118293082253) (lf 16912449571) (lf 95118293082253) (lf 95118293082253)) (lf 12819226791) (lf 745555) (lf 2072825)) (node (node (lf 47830433718291) (lf 139653010145376) (lf 47830433718291) (lf 47830433718291)) (lf 12819341499) (lf 69825498701911) (lf 3178801)) (node (lf 33537051025429) (lf 811075) (lf 136905372803273) (lf 3440993))) (node (node (node (lf 4630814725) (lf 15771828248) (lf 4630814725) (lf 4630814725)) (lf 319495) (lf 1695823) (lf 16980549813)) (node (node (lf 44531361882121) (lf 139650057355316) (lf 44531361882121) (lf 44531361882121)) (lf 132503030849681) (lf 1540278906820018198) (lf 3416479)) (node (node (lf 118208171548823) (lf 2031723) (lf 118208171548823) (lf 118208171548823)) (lf 68723570745373) (lf 140202699612375) (lf 3178813)) (node (lf 34636696838159) (lf 1630279) (lf 62129722662989) (lf 3506535))) (node (node (node (lf 9597689991) (lf 16644276252) (lf 9597689991) (lf 9597689991)) (lf 10994736881380318609442) (lf 1712209) (lf 8523833403)) (node (node (lf 10403111059) (lf 2031683) (lf 10403111059) (lf 10403111059)) (lf 1387141674136125476) (lf 119311441666201) (lf 3424537)) (node (lf 1261025489527685128) (lf 139100905971869) (lf 1585320401457250336) (lf 3408201)) (node (lf 1318945) (lf 127008023109831) (lf 69826572574799) (lf 3539313))) (node (node (node (lf 1677860873) (lf 1335363) (lf 1677860873) (lf 1677860873)) (lf 12684992677) (lf 114912858284177) (lf 69826438225983)) (node (node (lf 3557007381) (lf 123159664394326) (lf 3557007381) (lf 3557007381)) (lf 170428463464470) (lf 14967070875) (lf 3293473)) (node (lf 32437673631771) (lf 140200551866527) (lf 1892455) (lf 3490133)) (node (lf 123705863954585) (lf 7969930299079227113608) (lf 62129856716849) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 139647641436176) (lf 1335431) (lf 1335431)) (lf 3557138469) (lf 5436448781) (lf 2023651)) (node (node (lf 918828892453707908) (lf 12080144436) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040583343) (lf 14698602707) (lf 2040033)) (node (node (lf 1677910023) (lf 16107044964) (lf 1677910023) (lf 1677910023)) (lf 12819325083) (lf 69825498701855) (lf 3424565)) (node (lf 10478020867438799912972) (lf 1859779) (lf 136355549880520) (lf 3539297))) (node (node (node (lf 13221568645) (lf 139648178307096) (lf 13221568645) (lf 13221568645)) (lf 6912532487) (lf 6375989319) (lf 17114783959)) (node (node (lf 7674566190327676371080) (lf 14362894422) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16174686353) (lf 118211661586583) (lf 3547567)) (node (node (lf 711652314142883974) (lf 17046683755) (lf 711652314142883974) (lf 711652314142883974)) (lf 12685107381) (lf 122609976598687) (lf 3326269)) (node (lf 122606352326811) (lf 47833655336967) (lf 62129722466349) (lf 3309933))) (node (node (node (lf 10134610055) (lf 13087522846) (lf 10134610055) (lf 10134610055)) (lf 1532079) (lf 62127843434513) (lf 17114816699)) (node (node (lf 1220629) (lf 17046683715) (lf 1220629) (lf 1220629)) (lf 1387141674136010772) (lf 136904298930329) (lf 3195163)) (node (lf 101715094462601) (lf 8523341883) (lf 8302034753247350751392) (lf 3539273)) (node (lf 53328528793617) (lf 8486430125394151096454) (lf 69826438094895) (lf 3539315))) (node (node (node (lf 84122371432583) (lf 14362632278) (lf 84122371432583) (lf 84122371432583)) (lf 3288719399) (lf 114912724066449) (lf 1720444884026638398)) (node (node (lf 99516071190675) (lf 15772336214) (lf 99516071190675) (lf 99516071190675)) (lf 12416622745) (lf 139103053766813) (lf 3408169)) (node (lf 10404369013426501156891) (lf 1564857) (lf 1612349146650951718) (lf 3424599)) (node (lf 88521223381137) (lf 745549) (lf 1657386792661942320) (lf 3473791)))) (node (node (node (node (lf 873787397950718084) (lf 10201096216) (lf 873787397950718084) (lf 873787397950718084)) (lf 6778298373) (lf 14832771277) (lf 2056403)) (node (node (lf 96216999387271) (lf 123157382692916) (lf 96216999387271) (lf 96216999387271)) (lf 3288719377) (lf 22817685572) (lf 3187075)) (node (node (lf 5838659603) (lf 15435915366) (lf 5838659603) (lf 5838659603)) (lf 9224227824150620029082) (lf 105785658228184424664121374) (lf 3359031)) (node (lf 8117288054694580748428) (lf 6778593349) (lf 876643) (lf 3391845))) (node (node (node (lf 13221666949) (lf 10469531676) (lf 13221666949) (lf 13221666949)) (lf 2617548809) (lf 14966989007) (lf 16712016089)) (node (node (lf 1204243) (lf 1597540) (lf 1204243) (lf 1204243)) (lf 483379) (lf 9076798002144061571222) (lf 3244301)) (node (node (lf 18143619768341) (lf 139654083887216) (lf 18143619768341) (lf 18143619768341)) (lf 139100906021045) (lf 9371954918371161129118) (lf 3547567)) (node (lf 122606218076303) (lf 98530627489893313900199942) (lf 110016824881924623630434348) (lf 3285391))) (node (node (node (lf 13356032135) (lf 10604019742) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 53331750395921) (lf 208915598884972)) (node (node (lf 3556941843) (lf 13422592072) (lf 3556941843) (lf 3556941843)) (lf 9002839869819446395028) (lf 1117015867454570648) (lf 3326235)) (node (lf 6789122479188201341064) (lf 8523341855) (lf 59930162520133) (lf 3293515)) (node (lf 53328528744465) (lf 1477224663142154308) (lf 132507192058063) (lf 3219847))) (node (node (node (lf 110510650499205) (lf 15435874339) (lf 110510650499205) (lf 110510650499205)) (lf 3154436111) (lf 132505178546321) (lf 9408965512754617893054)) (node (node (lf 99516071190661) (lf 139652339056726) (lf 99516071190661) (lf 99516071190661)) (lf 136351858458776) (lf 1135030266232520860) (lf 3522857)) (node (lf 120407194837147) (lf 1548449) (lf 9076870068535266394278) (lf 3359067)) (node (lf 15100813469) (lf 1679555) (lf 1007699) (lf 86871082516496)))) (node (node (node (node (lf 2483101701) (lf 123155503644696) (lf 2483101701) (lf 2483101701)) (lf 94569074278532) (lf 15906480325) (lf 1728691)) (node (node (lf 96217938911367) (lf 15772057652) (lf 96217938911367) (lf 96217938911367)) (lf 7583703057) (lf 22817570836) (lf 3260675)) (node (node (lf 84023517438318590189256710) (lf 138553901154406) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723570860061) (lf 123710025162959) (lf 3506487)) (node (lf 8117414157133615890572) (lf 6778560517) (lf 1925347) (lf 3359079))) (node (node (node (lf 4764803079) (lf 10469802012) (lf 4764803079) (lf 4764803079)) (lf 162730271342600) (lf 16040714439) (lf 8523849851)) (node (node (lf 1812127763) (lf 1597547) (lf 1812127763) (lf 1812127763)) (lf 12550824083) (lf 123709622509769) (lf 3227925)) (node (lf 10330320810210796666888) (lf 16980091061) (lf 193520556818512) (lf 3227975)) (node (lf 8191210140627843104918) (lf 127007486189767) (lf 1957999) (lf 3408241))) (node (node (node (lf 40133852209159) (lf 16644292638) (lf 40133852209159) (lf 40133852209159)) (lf 4094009381) (lf 62128917192721) (lf 208915598770236)) (node (node (lf 29138736029701) (lf 131954818023496) (lf 29138736029701) (lf 29138736029701)) (lf 4228276247) (lf 12765696389844703002650) (lf 3522845)) (node (lf 7969822190145161576584) (lf 17114325179) (lf 1603340847750594628) (lf 3375445)) (node (lf 88521357631633) (lf 1477224663142137864) (lf 9372026984762365821102) (lf 3441021))) (node (node (node (lf 900803497552822404) (lf 16107044899) (lf 900803497552822404) (lf 900803497552822404)) (lf 91277957943850287122137102) (lf 8855446076609906933904) (lf 17114800353)) (node (node (lf 810733704834072708) (lf 15772418144) (lf 810733704834072708) (lf 810733704834072708)) (lf 4228341787) (lf 53332690034775) (lf 3260715)) (node (lf 981886983818403986) (lf 1597507) (lf 9076870067985174806694) (lf 3211615)) (node (lf 303139) (lf 1794255) (lf 679987) (lf 117657408552976))))) (node (node (node (node (node (lf 1335429) (lf 131951059927056) (lf 1335429) (lf 1335429)) (lf 1466531) (lf 1679437) (lf 2007251)) (node (node (lf 112710479126669) (lf 16912769148) (lf 112710479126669) (lf 112710479126669)) (lf 11745419407) (lf 679955) (lf 2072817)) (node (node (lf 17044108140551) (lf 15435874404) (lf 17044108140551) (lf 17044108140551)) (lf 12685107355) (lf 53332690001951) (lf 3326257)) (node (lf 33537319477269) (lf 1614019) (lf 136355549880550) (lf 3473761))) (node (node (node (lf 9463472261) (lf 131951596797976) (lf 9463472261) (lf 9463472261)) (lf 843815) (lf 5436465223) (lf 16712130791)) (node (node (lf 97316511015053) (lf 13422362691) (lf 97316511015053) (lf 97316511015053)) (lf 11879686289) (lf 1540282755446259734) (lf 3449251)) (node (node (lf 118207768879239) (lf 2031851) (lf 118207768879239) (lf 118207768879239)) (lf 11658617006051033448476) (lf 122610245099679) (lf 3244349)) (node (lf 52231030431767) (lf 47834058006599) (lf 62129722662957) (lf 3539303))) (node (node (node (lf 10134560903) (lf 138548935098396) (lf 10134560903) (lf 10134560903)) (lf 1433773) (lf 53331750412361) (lf 8255135803)) (node (node (lf 12013756563) (lf 2031811) (lf 12013756563) (lf 12013756563)) (lf 1387141674136125460) (lf 136903762043033) (lf 3473689)) (node (lf 1261025489527668744) (lf 139100905906333) (lf 193520556703776) (lf 3424585)) (node (lf 18144022470673) (lf 118211393151111) (lf 69826572574767) (lf 3359091))) (node (node (node (lf 4899086345) (lf 13422362659) (lf 4899086345) (lf 4899086345)) (lf 11611185293) (lf 132505178595473) (lf 1720444884832075870)) (node (node (lf 3556941829) (lf 14362116182) (lf 3556941829) (lf 3556941829)) (lf 170427658059798) (lf 16846119067) (lf 3326241)) (node (lf 50029859676187) (lf 140200551768223) (lf 1612349146651181126) (lf 3539285)) (node (lf 10805829777) (lf 8560226109437932765320) (lf 62129722499121) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 86871619387416) (lf 1597575) (lf 1597575)) (lf 6778363941) (lf 7315497029) (lf 2023635)) (node (node (lf 25840603766799) (lf 13087703092) (lf 25840603766799) (lf 25840603766799)) (lf 16040452239) (lf 14430134419) (lf 1974497)) (node (node (lf 47830433718279) (lf 2031716) (lf 47830433718279) (lf 47830433718279)) (lf 16845889723) (lf 69825364451415) (lf 3473717)) (node (lf 88521223397525) (lf 1613893) (lf 1925227) (lf 3228003))) (node (node (node (lf 10000375941) (lf 86871887822876) (lf 10000375941) (lf 10000375941)) (lf 95668720124038) (lf 7449731143) (lf 16577781975)) (node (node (lf 7674638256168252850316) (lf 15033172035) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466419) (lf 122609976533143) (lf 3383707)) (node (node (lf 963853893275631750) (lf 17047576702) (lf 963853893275631750) (lf 963853893275631750)) (lf 12685107357) (lf 140202699579551) (lf 3211583)) (node (lf 87421577519247) (lf 56629748359175) (lf 68726792429645) (lf 3342701))) (node (node (node (lf 11208351879) (lf 109961766567966) (lf 11208351879) (lf 11208351879)) (lf 1925295) (lf 53331750395977) (lf 9372081034554964132026)) (node (node (lf 15944596496403) (lf 17047249022) (lf 15944596496403) (lf 15944596496403)) (lf 6936804533563976614036) (lf 136903761928345) (lf 3244315)) (node (lf 119307280490633) (lf 69823216705567) (lf 1859683) (lf 3162443)) (node (lf 18143888220177) (lf 1646665) (lf 110620845065368920025317422) (lf 3252619))) (node (node (node (lf 110510650499207) (lf 15033720928) (lf 110510650499207) (lf 110510650499207)) (lf 4228259887) (lf 132505178579089) (lf 14093884496544365527102)) (node (node (lf 99516339626131) (lf 131955757547606) (lf 99516339626131) (lf 99516339626131)) (lf 16711622837) (lf 123709890863261) (lf 3424553)) (node (lf 10404369013426501148690) (lf 1564849) (lf 128108608413863) (lf 3473751)) (node (lf 10805813401) (lf 745551) (lf 1657386792527724592) (lf 3506559)))) (node (node (node (node (lf 1089541) (lf 13087473688) (lf 1089541) (lf 1089541)) (lf 55528894275589) (lf 15906513101) (lf 2056371)) (node (node (lf 113809185431687) (lf 12080414772) (lf 113809185431687) (lf 113809185431687)) (lf 7583703087) (lf 22817685524) (lf 3195139)) (node (node (lf 2080563207) (lf 15772467302) (lf 2080563207) (lf 2080563207)) (lf 1548349) (lf 105785658223678075989245982) (lf 3408183)) (node (lf 8117414157133615939732) (lf 4899512325) (lf 1007723) (lf 3424613))) (node (node (node (lf 13221798021) (lf 109961632350236) (lf 13221798021) (lf 13221798021)) (lf 3288653833) (lf 16040730831) (lf 16712016057)) (node (node (lf 1543675923) (lf 15435874371) (lf 1543675923) (lf 1543675923)) (lf 417811) (lf 9076770979996205891734) (lf 3326221)) (node (node (lf 13745439023113) (lf 16913465468) (lf 13745439023113) (lf 13745439023113)) (lf 139100906021021) (lf 9371954918370892693662) (lf 3178821)) (node (lf 122608365592727) (lf 98531217785703672605851654) (lf 110016824868412175078228012) (lf 3309935))) (node (node (node (lf 7305658333200028598407) (lf 126454441230366) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703013) (lf 62128917192777) (lf 1711436586065690684)) (node (node (lf 15944596496389) (lf 126457259802696) (lf 15944596496389) (lf 15944596496389)) (lf 9002857884217955877012) (lf 1117015867454455960) (lf 3375389)) (node (lf 7969714099905612644488) (lf 69823216607263) (lf 59930162520101) (lf 3342667)) (node (lf 10625473221738958618640) (lf 12101424440460528091144) (lf 140203773452495) (lf 3375485))) (node (node (node (lf 110511187370117) (lf 15436374118) (lf 110511187370117) (lf 110511187370117)) (lf 7449468967) (lf 8855446076609906966728) (lf 17114833145)) (node (node (lf 99516339626117) (lf 15033204832) (lf 99516339626117) (lf 99516339626117)) (lf 4228358203) (lf 1135028616763637916) (lf 3162411)) (node (lf 102815008776339) (lf 1515697) (lf 8781695141208057757862) (lf 3391835)) (node (lf 10805780625) (lf 1794253) (lf 1007667) (lf 10939924496)))) (node (node (node (node (lf 4630585349) (lf 10201366552) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 13758931085) (lf 9224480056518695862450)) (node (node (lf 113810124955783) (lf 131953475846196) (lf 113810124955783) (lf 113810124955783)) (lf 11216124826914795126800) (lf 1761367) (lf 3293443)) (node (node (lf 87421443301523) (lf 139653412798566) (lf 87421443301523) (lf 87421443301523)) (lf 33538661785629) (lf 140202833862871) (lf 3522871)) (node (lf 1302559) (lf 97926681079912863791333380) (lf 2056427) (lf 3408231))) (node (node (node (lf 2617434119) (lf 126454307012636) (lf 2617434119) (lf 2617434119)) (lf 162730942447624) (lf 13893165199) (lf 8389615707)) (node (node (lf 82814444134824463330082835) (lf 1925315) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 837768498751226002) (lf 136904298930391) (lf 3277079)) (node (lf 10330320810210796666888) (lf 12684992669) (lf 1585320401457250336) (lf 3293511)) (node (lf 8191210140627843104910) (lf 127008023060679) (lf 69826572574823) (lf 3441009))) (node (node (node (lf 4899020807) (lf 138549069316126) (lf 4899020807) (lf 4899020807)) (lf 7315234853) (lf 101553901283135817486237712) (lf 9335178535360133824700)) (node (node (lf 1677893637) (lf 16644636744) (lf 1677893637) (lf 1677893637)) (lf 3422871575) (lf 14832853147) (lf 3522847)) (node (lf 7969822190145161560200) (lf 12819226783) (lf 1603340847750594596) (lf 3391829)) (node (lf 10805829789) (lf 128107132035271) (lf 1974385) (lf 3473789))) (node (node (node (lf 1155085) (lf 16107462768) (lf 1155085) (lf 1155085)) (lf 11879702695) (lf 8855446076609772716176) (lf 2089209)) (node (node (lf 1237015) (lf 131956428636256) (lf 1237015) (lf 1237015)) (lf 8254906427) (lf 69825498701915) (lf 3309867)) (node (lf 981886983952621714) (lf 565315) (lf 136905372803303) (lf 3318163)) (node (lf 319523) (lf 1925327) (lf 1666398938913718322) (lf 123154966773776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1249ec3ab0941 0xb6249fc6c50fa2 0xd0c167c2cf0c12 0x19aa304c0f70436) (w 0x250e1aa89418c7a 0x12524a2c4830945 0x1d8c4a3c6550bea 0x1e6435386a90fba)) (q (w 0x168c1ca85630f2e 0xd741b082529293 0x252e2fa866a86c3 0xb1a4a6c7db0f29) (w 0x1da24a7c2b101c2 0x17ec17349518fce 0x1aac3d1871d0ad6 0x129c3b787710d52))) (q (q (w 0x1c52354c3ab044e 0x255636089538fce 0x1f624abc50d1285 0x256e3c189598fb6) (w 0x257e2a0895d8caa 0x18400049618b5e 0x884171496380b6 0x1a6c37d824506a6)) (q (w 0x15d24b2c0010d32 0x5024b3c6110c36 0x16fc33449698222 0x63c061817892d7) (w 0x674183817e831f 0x2544360496d832a 0x19ac2fb82e492df 0x1aac3f5871d12e3)))) (q (q (q (w 0x25ce3b687710d4e 0xb924bac5fd0945 0x125a4bbc1190562 0x18b425a49798906) (w 0xf324bec12512f7 0x25fe25984b50c5e 0x1f5c4c0c7e70fc9 0x261632c866b1307)) (q (w 0x64a4c3c63d0a26 0x524c4c17101de 0x12924c5c11f0246 0x128a4c6c4830232) (w 0x120c08c851312e6 0x12cc30784b8931f 0x12e628e83bb0967 0x1954307c9590f79))) (q (q (w 0x189449b49918bd2 0x1a3448149938c46 0x94a4cbc685132b 0x5724ccc35b06be) (w 0x1334469499b83c6 0x132c46f499d899e 0x20724cfc99d1202 0x267c41488190992)) (q (w 0x268e3f3875c9343 0x7ac42e49a58ed2 0x1f4436c49a79202 0x1a1449d49a98e1a) (w 0x1d424d6c67f1357 0x78c42949af8faa 0x1f9c3c049b183f2 0x17fa4dac7e51367))))) (q (q (q (q (w 0x1c324dbc6af0f8e 0xf0402b49b98fa2 0x26f633c89389377 0x1dba4dfc9ad126e) (w 0x15824e0c7a30f86 0x1f6c3af49c38bf2 0x1da24e3c783138b 0x272629f89b39366)) (q (w 0x272e0c689a90595 0x1e224e6c9b30941 0xc040b747898f16 0xefc25b430189b6) (w 0x273e3e8876089b7 0x27460c6849b0db2 0x1c924e9c5f50ccd 0xf0425949d58fa6))) (q (q (w 0x1b363ea86cc93af 0x1f5a4ecc1ef105d 0x136429f49db8fce 0x277e30882d293bb) (w 0x278644884cf1141 0x9d613c827505c5 0xb8a13cc1db0375 0xac416449e38e2a)) (q (w 0x279e3f387ba93cb 0x27a631186211145 0x1d5236dc6ab0db5 0x9141f886ff0efe) (w 0x189431088a093d7 0x27be15d82d293db 0x1c024f8c3c10029 0x25f2380c2450d46)))) (q (q (q (w 0x26d44a1497d8a5e 0x104c1f549f38a86 0x1f6c385441387d2 0x220c463801493eb) (w 0x1d943c58710918f 0x12644fcc2c913ef 0x131426788f093f7 0x237c26388d093fb)) (q (w 0x1f0c3b149fd93fa 0x158424c89ff8f32 0x280e4e385469403 0x207a502c3c1096d) (w 0x17f424d4a078b46 0x1272505c2cb1413 0x1e2c3b24a039406 0x27c61c489f0941b))) (q (q (w 0x1e72507c5210965 0x284e3c98a118fce 0x91250ac6430cd5 0x279c3f246ff8dfe) (w 0x57a50bc66913cf 0x5250cc1ef01e6 0x484425c84b109a 0x2142426c125024e)) (q (w 0x213443688ad1316 0xf141de88d09317 0x8bc12682be9437 0x287e10282ef143b) (w 0xb1c510c9b90fb9 0x288e06c83230cb2 0x1962512c7d10fb9 0x1a144794a279442)))))) (q (q (q (q (q (w 0x55a515c3231453 0xbcc31c4a2d80f2 0x71402c815e945f 0x28ce03c815c9463) (w 0xdea51ac2b10589 0x5213fc28504fe 0x1bb251bc0f101d6 0x28ee3858a398fb6)) (q (w 0x14ca51ec0f102bd 0x7040dc843b09ca 0xc8c51382c4947f 0x290e2fe82c69483) (w 0x173c1f889af0f65 0x29163e8876c8f67 0x29262508a478fd6 0x1e14525c7d10e8d))) (q (q (w 0x1514527c3db149b 0x1fac3e8871894a3 0x294e33582e30e33 0x19c353874707b5) (w 0x1a623f9c7f30f0a 0x437d8a558f9e 0x2966327861e94af 0x1efc377c7d10ddd)) (q (w 0x452a875294b7 0x1f5c32a4a5587e2 0x25764ae853c94bb 0x297e35287d90cb1) (w 0x151c530c95b0cb1 0x29962f9855e94c7 0x207a533c5050941 0x1abc3ae8495072a)))) (q (q (q (w 0x120c28284a10ed2 0x1d7c3ed874494d3 0x20b2536c3d514d7 0x29a61d28a690cfe) (w 0x29be0ba84ed09d1 0x94a538c2b105c5 0x158219bc337068e 0x26d433543478426)) (q (w 0x1a8635186a094e7 0x1e5424a85f90ab9 0x193a351c6a50ebe 0x18e450f861f09ce) (w 0x70406284ab095a 0x14f2255c055037e 0x1434256c7ef0f12 0x1fcc2a344e792ae))) (q (q (w 0x203c25581c503ce 0xa1433f882d09ce 0x189c1d2824d050e 0x206c41285710ade) (w 0x1a2c41384571056 0x8141178a690d0a 0x1a2c413479580aa 0x207c10989490fe7)) (q (w 0x20ac3ca86231026 0x25443eb47958d0a 0x19542f08666943f 0x1e043eb87eb0a7a) (w 0x1da43b686af0d4e 0x29a6282863d0942 0x19fc342882d1056 0x1e2c3b84a758906))))) (q (q (q (q (w 0x27ba53cc71d14ef 0x84c11d49ef81de 0x206c53a882694f7 0xe943ca8819077e) (w 0x84c4a447958d16 0x29fe31e865494fb 0x20ac33f8a07105a 0x14f43c186a50fb2)) (q (w 0x13ec345882708ae 0x206a3cac6850f2a 0x1e5440c83bf14ea 0x1e563458827074a) (w 0x1962503c0e5092d 0x77c2554a758c7a 0x14341aa8a529503 0x84c2b14a838c7a))) (q (q (w 0x256e4ad8546950b 0x154543c205045d 0x1502545c2851513 0x271c2a049cd939a) (w 0x2a3e24184a0951b 0x1502548c4570a8d 0x26cc2a04a9394c2 0x2a5e3268252952b)) (q (w 0x1b0a53cca7905cd 0x1ab43654a9992b2 0x151254dc1470d97 0xe5424a4a9d88ba) (w 0x20ce06d8832953f 0x1f72550c4450a8d 0x17d424b4aa3939e 0x1aac3ee87650cb2)))) (q (q (q (w 0x1c3638687110d4e 0x2a9634d86990001 0x125a4f1c6af13c5 0x1f742fe86a70ec2) (w 0x2a9e3868659058e 0x2aa647183951225 0xf5e24e8a6b07ad 0x239a555c5a311cd)) (q (w 0x26945334aad8426 0x1d7a557c483092e 0x125a51cc23d1472 0x1d7c1648ab18bfa) (w 0x29ac1ec4ab38e16 0x2ade0b981bc956b 0x237255cc3170cb1 0x51255dc8d50b46))) (q (q (w 0x1a41ec4abd80ca 0x22441ca8896957f 0x2b0e38087b89583 0x20da562c40f0ca9) (w 0xc3c30f4ac780d2 0x1bd635686f4861f 0x1ab438f4ac9847e 0x2b36345889e9597)) (q (w 0x19a2567c8970b46 0xa4c2f1837b0692 0x1bcc2a3823f038a 0x1a9c35587e50f0a) (w 0x1d0c3a3874b0d5e 0x2354034845707b6 0x2372568c63d0b46 0x2b46568890d072a))))))) (q (q (q (q (q (q (w 0x1a4569c45707b5 0x2b5e0b9819895ab 0x1c4a4f2c0e113c9 0xe142ff46ad8d5a) (w 0x115c1eb4ad98706 0x85c48688d5004a 0x1a6456c8001003a 0x7f412286fb0d36)) (q (w 0xd4c08681030b22 0xb8c173865513ca 0x1c543e387dd0e22 0x1d9435786a70d56) (w 0xc84158875d0ec2 0x38431e8aa70636 0xe741cb88d487af 0x1f1e13f822e8ecb))) (q (q (w 0x20dc4278ad983be 0x2a9c18b8055040a 0x215256dc0e10c7a 0x2b6c1ca883d15b2) (w 0xe9434583d7093a 0x2a0c5118055040a 0x2a9c18b821f0562 0x912511c0e10c7a)) (q (w 0x1d141ea4a5794ae 0x227c3ec84570d4a 0x2b3c560868b0caa 0xe945118adb9122) (w 0xf5a511c3bf0c7a 0x38410f849d0d16 0x27921ebc63d15b6 0x168c10986551442)))) (q (q (q (w 0xf5c1ca868b11ba 0x1e541d2863d15b6 0x13ec3c2853c87af 0x21543a38a810d4e) (w 0xa1c0348a8307b6 0xac441e8457049a 0xdb4191890d045e 0x23540708aa70d16)) (q (w 0xe941eb88971216 0x15410f82050c4e 0x198432885710ade 0x288c31983bf0c7a) (w 0x36c0a343d78f2a 0x2b7652685469447 0xb1a559c0e11565 0x29b424e470d8e1a))) (q (q (w 0x244c22b8a6d872a 0x1a2c33f88e3126a 0x1bee37d824495bf 0x125a570c5fb05c5) (w 0x2b9632a8ae39546 0x1f5c24b85f50ca9 0x17f45724ae78eba 0xe9456f4ae98bee)) (q (w 0xe544864aeb877e 0x2aec0348abf15a6 0x1a9c3a287dd0caa 0x1d863af87610d4a) (w 0x196432a831715a1 0x2b4c3a286a50fb2 0x18f40348395121a 0x7140a34ad185de))))) (q (q (q (q (w 0x2bb6102822f04fe 0xcec41b81d1028d 0x1d4c1f84aed95da 0x1a642e2869b0ea7) (w 0x2bb411c89630bd6 0x1b0c3de87970abe 0x1f643ee86a50d4e 0x237455d839b0caa)) (q (w 0x2b4446c886711aa 0x12741bf82ef043e 0x125c24384850bf2 0x94a3b0c63d0ec2) (w 0x1a2c3b04ad1865a 0x1541d28aeb07ae 0x1d123b0c3bf0f2a 0xe541ea865512b2))) (q (q (w 0x20dc575c4570b46 0x216a576c83d1086 0x2a0c4274aef9506 0x115c273885495e3) (w 0x2a045778af11292 0x8bc1278287050a 0xb4c10582af0572 0x12a4576833b05b2)) (q (w 0x8141d282ef0c72 0x19843288055043e 0x94a16cc6230c7a 0xb62199c3430666) (w 0x15bc31383d70d16 0x36c06683bf0ae2 0x196216cc7950ec2 0x1d7c3ec84950bea)))) (q (q (q (w 0x1f0c3e043438d4a 0x17bc3b0c78707af 0x1a2c49a47c18a8e 0x17d432a85a31503) (w 0x1a943af87d9092a 0xe5403483d90e8a 0xe9433f88e31226 0xb663ca82d9077e)) (q (w 0x115c577c39507a9 0x2bce4a6874495e3 0x1c2c3af8a090591 0x2bd64a686ec9413) (w 0xb22132c26505a5 0x1f0c3a44af781c2 0x20ce07088328e93 0x1fea063c0c7057d))) (q (q (w 0x67257cc45708ba 0x1d7c24e4afb8106 0x4241744afd8d4a 0x2c06108896495ff) (w 0x1b0a581c9550289 0x1a4c0004b05938a 0x79c25546938d2a 0x1a5634589328957)) (q (w 0x2bfa583c1710379 0x12ac42f8aff86aa 0x1bcc11f829d1016 0x1d2c35786ab0e2a) (w 0x93414382850e86 0x12a4117806915a6 0x81431383a50c72 0x15c42b78055043e)))))) (q (q (q (q (q (w 0xefc47089ad0cc2 0x2c02254c6951256 0xd34081810d04ba 0xb8c173894f13ca) (w 0x1abc35287150e16 0x2b4c15887430e8a 0x12a417788a300d2 0xefc470821f074a)) (q (w 0x1a5446488851252 0x2bf43a244a9935a 0x24440708a6c8957 0x115c1d284a913d2) (w 0x12a61df88e10d2a 0x27a4385c2131221 0xb6434284a894db 0xcec3e342d98f2a))) (q (q (w 0x8140e281d1108e 0x2bf619d88468953 0x50406680db05a6 0xb9c15782ef0952) (w 0x1abc35586c10e3a 0x44425287690ee2 0x120c02a821f074a 0x12a616c88f30f2a)) (q (w 0x1294580c9510e11 0x2c26241811113ca 0x1b1c378c7c30de1 0x1c2c1d28b089617) (w 0x12a445182d911e6 0x7442a044a98f2a 0x2c3653c84a49613 0x27a4587c1110562)))) (q (q (q (w 0xe9447984830952 0x12a616c8795043e 0x2142588c6ad15ed 0x23d441c8a8315b2) (w 0x1c3433f83171456 0x81444980e10562 0x18cc3118055043e 0x2c3e2418b0e95b3)) (q (w 0x17dc589cacf0ca9 0x1aac3eb871d05ce 0x12943b487710d5e 0x2b642418b0f0222) (w 0x2b6610f83a50c46 0x5022cfc59f152d 0x125a54bc497160a 0x2ae41694b15960a))) (q (q (w 0xb9c06682af0bee 0x1d743eb871d092e 0x1da43b886af0d56 0x22941778111094a) (w 0x120c56c821f0cfe 0x27543d846ab874a 0x10ac2f085cf064e 0x98417b859104f6)) (q (w 0x196432a89410cce 0x1e043eb87eb0a7a 0x1da43b686af0d4e 0x14145578a6701b6) (w 0x15941d286ab0c7a 0x87c1d28b0f0906 0x1a9438b82e68d4f 0x2ab451f8ab301fe))))) (q (q (q (q (w 0x8141178287050a 0x77c1588055043e 0x20e41588a8310a2 0x23d431e8aa71456) (w 0x87c29c80e10cfe 0x1aae3ca82d90d4e 0x79c0a380650ff9 0x1b0c07f8a3f038a)) (q (w 0x1c5442886a505ce 0x19543578a830fb2 0x18f45558ae715d2 0x19fc34588f511de) (w 0x14e41178287050a 0x1a9c02a821f040a 0x1ec63ca82d90952 0x23d40ef8a8310a1))) (q (q (w 0xb4c157867f04fe 0x5124eac33b043e 0x258c0008a2b821a 0x275234cc69b0d32) (w 0x36c41c8a8705de 0x1aac44987b1019a 0x1e5402a8ad90d4e 0xb6634284a905b2)) (q (w 0x299a254c7d10d89 0x299a34dc505152a 0xac417346a78906 0x1b1622b88908d57) (w 0x19523cac45711dd 0x8f2352c6a50fb2 0x1c5417347b18426 0x258e08486af8d5e)))) (q (q (q (w 0x19624eac085015d 0x286a555c2c70bee 0x129a3cac3c50f2a 0x138c29949c99392) (w 0x1e32271c43b0ce2 0x1c4455546719536 0xbcc16c4a1b8fc2 0x1d0c57789109537)) (q (w 0x26b435387690fce 0x1a541d288e108ae 0x131c267868511e6 0x15bc3138a9b0c72) (w 0x27a64f48ab385b2 0x28c2064c0c90921 0x28242a287b1019a 0x1e2c3ed87850de6))) (q (q (w 0x1d1c3a587450fa2 0x2b2504c39507aa 0x1f9c3754a3180e6 0x28ba56cc7151573) (w 0xd544c74ae9898e 0x2c3e2678a2e931f 0x211a58bc11910bd 0x1f9c3ae8a0703de)) (q (w 0x2c6624186a70ed2 0x14344bf812510bd 0x115c34a497f89f6 0xe9410f8a6d1412) (w 0x238431886331222 0x1541c4897f0c42 0x26b431086310c0e 0x27a416c83bf078a)))))))) (q (q (q (q (q (q (q (w 0x3fc17346959566 0x281c4238a3702b2 0x1f9c3c5875d0e3a 0x1a9c58c87690ee2) (w 0x23cc241867f1276 0xac431986310d2a 0x87c4f48ab30c42 0x1541c483a5040a)) (q (w 0x76c0ac462185b2 0x3943864695946e 0x1a54424497f8646 0x7140ac49e990c2) (w 0x27a4557869b019a 0x2c3407f811912fe 0xe241d28205043e 0x18cc24182b100aa))) (q (q (w 0x1bac3d849e98c62 0x16417387150fce 0x76c34a815f01fe 0x2a0c41c8851146e) (w 0x27a447a88e712fe 0x1541c48205043e 0x18c4319862105b2 0xa1c11747158562)) (q (w 0x1fa433583490372 0x543ec80c30fb6 0x394014865915be 0x266c57681590646) (w 0x1a541d2868b03c6 0xe2402a86330c62 0x39456f40c3840a 0x13ec061863d1092)))) (q (q (q (w 0x81409284b50d2a 0x181c02a8389074a 0x24d2061c6310c66 0x1f6c3a2868b15e2) (w 0x238c1ca84950ebe 0x18c62fa863d1226 0x238c3458a7d1269 0x87c54146339226)) (q (w 0x2bac42d46958562 0x1a5442a884f0d16 0x30c1d286310c66 0xb643138715077e) (w 0x168c32a40c38c42 0x193c064861e8c63 0x28fc0dd830d018e 0x10fc0f180c78712))) (q (q (w 0x133c47683cb07fa 0x1541c48205098e 0x28bc16086510a72 0x32457488508193) (w 0x15bc31384fb0a0a 0x188406182d90ae2 0x10ec58783ca8c67 0xe2457488510192)) (q (w 0x80456140c980aa 0x10ac13d85ff0b9e 0x9842f0831b0586 0x14f433389410b22) (w 0x1fac3e586550cb2 0x1f443c587d70f02 0x1da43b687710fce 0x18f424186a7155e))))) (q (q (q (q (w 0x159431980c90c9f 0x15c42b783a50c4e 0x32631080c305b2 0x187a15fc2bf14b1) (w 0xc3a188c3130622 0xafc18881bf0616 0x193a15fc11f0922 0xafc428430b8a0a)) (q (w 0xf2c1fe843f0616 0x18e426384cf0296 0x189c2b2820505e6 0x15bc02a8389074a) (w 0x188432882d90ae2 0x52e06480c30582 0x138408f8a1d0c3d 0x10ec27185330a6e))) (q (q (w 0xc3e02a8205095e 0x8ba189c4cf0c71 0x324187814b049e 0x15c402a8627040a) (w 0x30c16082d90a72 0x52e1588a828193 0x189c2b78b0f05b1 0x1a2c3ca84e6861f)) (q (w 0x1cd438f82eb0232 0xac44a183550fe2 0xe2410f830f0796 0x1434061862100aa) (w 0x15bc3138ae90192 0x31a064c0c305b2 0x14f2063c389057e 0x141c4c682bf9366)))) (q (q (q (w 0x21840f180c6861f 0x1a2c49a8457061e 0x194429c83a5040a 0x10fc47a892f0582) (w 0x238c1e583fd0876 0x2a6c31c84c7099e 0xe2431380c30192 0xb642b8856f00aa)) (q (w 0x26bc3be40c38c42 0x1214063c51707e2 0xc3e3b584a48193 0x18e2061c67f0185) (w 0x2b6a271c2f10c46 0xe9433f88a50c7a 0x189c1df84c709c6 0x30c31082d90ade))) (q (q (w 0x14de3f086308a2f 0x1a2c4528a69113d 0xe9444984830cfe 0x30e28b80c30c42) (w 0x115c4718abb14fd 0x177c3eb87810a7a 0x1f9c3b48a8e8c3f 0x9fc543461f8c3e)) (q (w 0x1244188817d0676 0x2a2c0df81c1023e 0x141c430849183c6 0x188c1d2861f0a0a) (w 0xf2c21f843b07fa 0x1541c484e3099e 0x196418b87c68c3f 0x1da40e287e70fae)))))) (q (q (q (q (q (w 0x2a0431e8a670d36 0x8141d284830c3e 0x1244428461f80aa 0x188c1c4805509ce) (w 0x18ce19c8ad08923 0x23d434587950921 0xff454d85710c3e 0x133c1e5843f0876)) (q (w 0x189c2b780c309c6 0x15428b838905b2 0x17aa061c67f0c42 0x153216cc66713ce) (w 0x2a8c24a43cb8a42 0x145e52d823e8923 0x1e4a2b7c6f50475 0x17ec2af45718fce))) (q (q (w 0x1e5c310c2c90c3f 0x1f7439a87d10e26 0x168c52e464f8fc6 0x1c4e034823e8d2b) (w 0x224a38aca170bd5 0x264058475f8962 0x1dc62df86668edb 0x5960b2816713d5)) (q (w 0x199c3cac9e70bd9 0x1f663e887ea8f8f 0x1e5a4c6ca6b07b9 0x147425849af944a) (w 0x123428c84b093d3 0x285e24784b69413 0x287619e892b0c65 0x94a512c78b0f49)))) (q (q (q (w 0x4fa197c32f067e 0x276c3ce413f962a 0x276e5718658867f 0x27042524a2f8c7a) (w 0x1d2e512874a946f 0x92415c821d05a1 0x28fe06d8844944b 0x177252cc20b059d)) (q (w 0x172c4f5443d887a 0x17e42b54a5d8b92 0x29b62c1863894d3 0x17ac545c7d10f7d) (w 0x143c4f54a9b8f42 0x102c2d5834d06a6 0x17ac33486670852 0x1f443dd87eb0bda))) (q (q (w 0x15b43ce87a10fce 0x2ace2df863d044e 0x57254dca9b0ad1 0x26942524ac38092) (w 0x2b4624183ab12f2 0x15442df85a31535 0x57c01582d495b7 0x144c4a14adf81ea)) (q (w 0x19bc2fb82ea95c7 0x1f443e187eb0e36 0x282a574c7a10f46 0xbaa505c0e50646) (w 0x15a439a85fb0e3e 0x144c5718ae90fe2 0x196a38fc3550232 0x1e5a574c49b1546))))) (q (q (q (q (w 0x26bc2af47978fa2 0x2bae2d8820f0cb6 0x1e824ffc9ff0ab9 0x268c3f247d98fb2) (w 0x1f1e31e87c68fcb 0x15aa3d1c7c30f45 0xc9457549a3844e 0x1e7655c879c95d7)) (q (w 0x59255cc0771479 0x168c32b408f811e 0x2bb61d2857c82cb 0x2bc62b189af0cb5) (w 0x282e3b1870f1415 0x5623ccc7c30f31 0xb3a587c15d0052 0x2a2c3a34b1581e6))) (q (q (w 0x2a2e1d2856a8e8f 0x251258cc1730629 0xac1674a47948e 0x2bc03d4b1b8052) (w 0x2c7e2d1890e963b 0x8be1428053045d 0x12942b085710ed1 0xa162a883ab072a)) (q (w 0x4642898a4715c5 0x2c8606684968ae3 0x17ba591c04b0af1 0x1db2307c6550c1e) (w 0x2a8c32a476d86e6 0x25e44d28944964b 0x181430d82d0934b 0x2ca61aa8986964f)))) (q (q (q (w 0x183a350c6a10001 0x19c1ee460f8c7a 0x1c7e2df871e9657 0x702596c11910b5) (w 0x24c0584b2f8132 0x1f9c3ae84949663 0x1d1c1ed47698ed2 0xf6e22d85bf0bda)) (q (w 0xb523a3c5510ad1 0xc5c52c426584ca 0x2cce2de867494b3 0x2cd61d585510ad5) (w 0x24ca59bc09b0885 0xfaa59cc80b053a 0x2aa59dc4710b02 0x1fea027c049009e))) (q (q (w 0x1e8259ec8dd053a 0x116c3e347a18fa2 0x1cd436f47d1853a 0x2cfe31e86688dbf) (w 0x244259dc3c31675 0x4c25a0c8e1072a 0x99c10e41318576 0x81411742678062)) (q (w 0x99e1018266845f 0x176a118c2050461 0xe241e645db8b36 0xe8e1c383a2879b) (w 0x177225cc4bd0971 0x16642dd45dd8b36 0x16662cc85b88b77 0x10f210ec2030439))))))) (q (q (q (q (q (q (w 0x16442db443d8b36 0x16d62c885b48b6f 0xe7a2d9c5910b65 0xe041da439f86fe) (w 0xee61c083b8876b 0x17421dbc381076d 0x164c2e745b98b26 0x154e2ca85528b9f)) (q (w 0x286210cc1fd0431 0x94451245d185da 0x28662c98a5c84a3 0x24b2c1fd12c9) (w 0x1a5c000469f8d3e 0x634e80008d2f 0x91205fc6b9017d 0x1be4122469d8dee))) (q (q (w 0x91637e82448d73 0xc0a13ec70304f9 0x1c8c18146f78e42 0x1be63a783f08607) (w 0xfc237ec75107e1 0x1d5c1f847038eaa 0x10ce3ac843287e3 0x1372390c77509b9)) (q (w 0x1dec26e47238eee 0x13763bc84dc8e9f 0x154a3a8c78f0aa5 0x1f242ff45538f22) (w 0x1d5e3e685fe8eab 0x10ca2ffc7cb0bfd 0x1f9c39044338fce 0x1bde3ed86f68e43)))) (q (q (q (w 0x1d52391c7db0e45 0x1f0c13e47558fb6 0x1b263c586c884fb 0x1b723a7c78b0e9d) (w 0x1cd405f46dd8e6a 0xc0e39a8302817f 0x1be234ec7d30d39 0x1f5434b46f98fa6)) (q (w 0x1ae63ea86b88d2f 0x1af237ec7d50df9 0x1f3c37446bd8f9e 0x1cd63e7873c8dd3) (w 0x239ec7cf0ea1 0x1ed412240018f6a 0x1b4e3bf86d2848b 0x1cfa372c77f0dc9))) (q (q (w 0x1dfc34f473f8efe 0x1c0e3bf87028d3f 0x1cb236ac7330da9 0x1ccc35b472d8e66) (w 0x1b9e39986e68d6f 0x52383c7330e0d 0xfec00a4733917e 0xe2e1c5801487f7)) (q (w 0x521c3c3870029 0xdf400a4751917a 0xe261c4801486fb 0x521c6c38d0029) (w 0x100400a43f587ea 0x1d6645a80148803 0x523bac8a90029 0x233c00a47779196))))) (q (q (q (q (w 0x1dee46180148ef3 0x523bfc8ad0029 0x205c00a478b9172 0x1e4645880148f1f) (w 0x523dac88f0029 0x4c20240158ff2 0x2600484048027 0x1cca007c00f0809)) (q (w 0x21e43a8440590f6 0xdf6432837c8e67 0x154a1c6c2090719 0x80439e45538402) (w 0x1d4643987588e7b 0x1dda3acc8690ee9 0x222c3bc4775910e 0x1de643f877a8eef))) (q (q (w 0x1e2a3bdc86d0efd 0x20443c7477f90ee 0x1e3e43787908f17 0x523c8c8630f69) (w 0x84c31040158fee 0x1ed60388b3a8c43 0xb54132802b0439 0x3c00988c68f87)) (q (w 0xb123e4c9270012 0x1f7435687970c3e 0x84c2d186570fc6 0x1f3656582e48f97) (w 0x1a943f447cf8fe2 0x168c31e8ae30d4b 0x96c20789ea8fa7 0x1f562af85610b22)))) (q (q (q (w 0x1f6e44f85bf1131 0x2440d4808f0355 0x25cc4a2408f8356 0x1fde52d85ee8fcf) (w 0x1c3c3fcc7990abd 0x1f2c16285f3102f 0x2ca432c5a30426 0x17dc432487988da)) (q (w 0xabc17247cb8f96 0x21ee22280b290cb 0xa06140828b0155 0xae4019c03305a1) (w 0x99c0ce425184a2 0x17cc32a488f859e 0x22a64a689590abe 0x22b6243848514a9))) (q (q (w 0xf72458c0db0939 0x36c50148b588ae 0x22f61ca88b49173 0x127245fc837158e) (w 0x36c461c147160a 0x233e56e83dc9197 0x28962d284530f81 0x17e4167820b0ac1)) (q (w 0x296e24e8495019a 0x22b252ec9c5129a 0x17dc3864ac780b6 0x8a452b470d954e) (w 0x94416942298446 0xa8412942518572 0x1640594add854e 0x2cee10582670482)))))) (q (q (q (q (q (w 0xdea5a1c1031549 0x21407c4b458692 0xa2c01782bb04a6 0x2cec05882cf05a2) (w 0x15a2017c2510166 0x2cee2a885bf044e 0x2d1e2be83bf0b19 0xd3411d820f0dfd)) (q (w 0x28525a4c35305c2 0x114c1f84b4b89fe 0x190c3904b4d8892 0x1d52390c53b169a) (w 0x17bc2f685570cc6 0x1a7c05c80bb0e42 0xb941a687010dfe 0x89411082d7055e))) (q (q (w 0x8fc105820f042a 0x33409d81350482 0x8fc17081428177 0x198e332853c8aaf) (w 0x1c8617280bd02d5 0x2d345a7c6430ccd 0x197a5a8c53b0bca 0x21c16b85bb0c2e)) (q (w 0x16ee0ce8267010a 0x16942f44b538c4a 0x13fc332870316ab 0x1bfc5a8853d0a12) (w 0x1f525a8c34d0e02 0xad4119866b0a12 0xb9417485f70bf6 0xa5c09a8b511696)))) (q (q (q (w 0x185425b4b518536 0x14ec2f2866c96af 0x50c11b82e896b3 0x2d3427f8b4e96b7) (w 0x19143804b4f8bca 0x2d2c2f28b4d0cd2 0x2d7606b81468bcb 0x15025afc2270e8d)) (q (w 0xae458c4b618a02 0x514170823e96c7 0x153c5a3857496cb 0x2d1e10f82330abe) (w 0x2d1a5b3c2b514ad 0x18bc2ef85bd0bc6 0x17b43328544968f 0x2dae456849696d3))) (q (q (w 0x17b25b6c44908a6 0x4ec5b646638cc6 0x8ea5b7c06100b6 0x12525b8c1ff03fa) (w 0x295a5b9c38306fe 0x83c10a822501a2 0x2dd6120823f0aae 0x17b42d285c516d5)) (q (w 0x16c0308b6f0bde 0x192418a4b778276 0x1f2412981710576 0x24c04d8099118e) (w 0x2c40418087010a 0x2de649388830166 0x1e0c5bc84450cc5 0x2dd402c8b77138a))))) (q (q (q (q (w 0xd341a981c50692 0x211446289251102 0x20240e5885d03a2 0x156c24c4b7b83aa) (w 0x2db455285ef090e 0x83c10a82250df6 0x2ec5bb8241047e 0x1b0c36089c512a6)) (q (w 0xd341a9862516f6 0x2ee46289251102 0x1924293848d14dd 0x119423687c88c93) (w 0x1a45bc88df14df 0x1b2c3e24b6d80b2 0xd4c05d8b7516ef 0x23144928881069a))) (q (q (w 0x123c09480ca8177 0x2dee07781710576 0x1d45bec06f118d 0x111422b8b7911be) (w 0x1efc5bd866316f3 0x2ec37986ef0f12 0x2174404864916da 0x7141a4890f108a)) (q (w 0xddc0ea81cb03a2 0x249c56e88088177 0x9441bd86639106 0x18940e281d50176) (w 0x1b2c5b240bb8692 0x94456e46f38dea 0x2dec5bc4b6586ee 0x40c34f8b4896f3)))) (q (q (q (w 0x1bcc0a0806100b6 0x1f142f54b498d96 0x19945a687010b4e 0x1e3424b8541090a) (w 0x1bd45a44b7f8ece 0x2de442280db16fe 0x22041a683530692 0xd5442e88c5124a)) (q (w 0x1e343e28b6896ff 0x2db63248b6c96d3 0x2db437a8a3f1691 0xd245bf8b690de6) (w 0x217446289251102 0x9443314a3f86aa 0x18940518a3f06ee 0x1bcc5b44a3f921e))) (q (q (w 0x28fa5a4c06508ba 0x21745a4880903ce 0x2b1a05dc0bb06aa 0x36c0a3849700c2) (w 0xbf417f874e947f 0x22b43508b75169a 0x37c06882250442 0x114c5b78557047e)) (q (w 0x24e217ec53b0892 0xb9205dc6790176 0x252c2fb8497026a 0xb5a2abc53b0cd6) (w 0x2196066813510ca 0x2b1e10a85a514a9 0x2d2638187ad0b6d 0x2664017860916f9))))))))) (q (q (q (q (q (q (q (q (w 0x115c5bc88df06da 0x220c4938b65088a 0x125a017cb7b0c4a 0x1914181816b090a) (w 0x1cac37f86d10656 0x40c16f869f0002 0x89411088650286 0x8fc105820f042a)) (q (w 0x189432882c10482 0x1b2c56581cb03a2 0x88412a8a5682d7 0xba44cc82b5056e) (w 0x16c09c8b6d05ca 0x220444181c500c2 0x4e64628927124a 0x17b408185c5158d))) (q (q (w 0xf5c0a18b4b0bde 0x1d743b188651302 0x8fc0b5820b044a 0x2b2c36581390482) (w 0x231449288810c4a 0x72c42e81d1108a 0x125209cc1d51012 0x8542ad8225115a)) (q (w 0x2daa0b5c241047e 0x5ac030805b0276 0x17bc2f685a50b8a 0xbc09c87670f8a) (w 0x249444081c50266 0x21740e88845118a 0x20244938b650396 0x243c312888303aa)))) (q (q (q (w 0xad439086f6805f 0x1cb4380832b0c8a 0x17142e383f10daa 0x17bc2f685a70b4a) (w 0x26043df8b4b0aae 0x1bac37789c512a6 0x2314487802f0dda 0x7440e58881124a)) (q (w 0x1a82017c6510582 0x51406f80d1021a 0x3440a04139828e 0x16c350416b8206) (w 0x5ac09c82df80c2 0xc0e5a685468273 0x26d42a0432b8272 0xfc22adc4ff1696))) (q (q (w 0x17bc2f685a50b8a 0xcac5a6878707ae 0x40c17245a58272 0x88438086a1056a) (w 0x8fc10a820f044a 0xadc17246d58482 0xb7c36a46ef8206 0xc0c37882df8dde)) (q (w 0x1b1c25489530f0a 0x243c2ad85a50d82 0xbc4408925118a 0x23c433c89390176) (w 0x2ee27f8540805f 0x125a080c1010281 0x1e044e289811296 0x1f22254c5410f06))))) (q (q (q (q (w 0x2ec18145a58a4a 0x1b56131821c8607 0x33e08180cf0281 0x19b237bc5511345) (w 0x1f22390c3550a1a 0x151a395c52d0a4e 0x21965128a3f0892 0xb8a017c33d005d)) (q (w 0xe541ee4ac78bee 0x8941734b6980d2 0x37c1128b6696d7 0x1bbc5ad82e905ca) (w 0x20c03a80b296b7 0x2cc60378b3096cf 0x2db62a885bf0acd 0x1d400484650165))) (q (q (w 0x13c45a94b6f8106 0x22f25a9c0f716de 0xe7445648bd80d2 0x43424b849d0736) (w 0x2de6229854696df 0x5125bec34f0cd5 0x21c2083c05b020e 0x2dfe0fe82010abe)) (q (w 0x5125a1c10d1685 0xefc41f4b8180d2 0xd343804b83906e 0xb922f2cb4f0bca) (w 0x29bc0584b4f8212 0x2d4c463806f0126 0x2d4424e4a6f924e 0x26043c387bf137e)))) (q (q (q (w 0x292c56589c5129a 0x1d343a287430e92 0x237c22b839516d2 0x21743248b7b14de) (w 0x7140e881cb108a 0x220414986510bbe 0x202448788c5124a 0x246a3dfc33d053a)) (q (w 0x2cec3348b47968e 0x254c508898105c6 0x191415a834d129a 0xcac38086c30d82) (w 0xa6c14b80bb0606 0x243c46289251102 0x19245bd8a6e96a3 0x4241aa8b5a94df))) (q (q (w 0xb8c1a686fa96a7 0x17f40868237154a 0x125c0a08147073a 0x8de0b580db1172) (w 0x8dc0f38a6f1089 0x2da446f8b5310ba 0x27144c08a4b0bca 0x1e043c28acb0d96)) (q (w 0x177c5a8878d0f06 0x220414d82970526 0x202448788c5124a 0x26fc3df833d053a) (w 0x4ac4eb42378ca2 0x2b2c4c089708f7f 0x23c245cc78d0f02 0x2dba017c02f046e)))))) (q (q (q (q (q (w 0x14f45ad8509026a 0x8de5ac829b052e 0x23244b8c5a30ab9 0x8dc1bf838514df) (w 0xe1453788b296a3 0x18f40b24a6f86fe 0x1c96392832696a7 0x2d325acc2fb0d3a)) (q (w 0x151c31f82fb0e02 0x22a25adc65d0caa 0x21c44428b6f8b46 0x19544944b8583fa) (w 0x155a5c3c5910b2e 0x1c9217ecb7105fa 0x9143984b718df2 0x2d62398c2f706b2))) (q (q (w 0x2d6632e86550b2e 0x2d6c5c4c5970ca9 0x2d6c2f3854696b7 0x28160958a048bcf) (w 0x19625adc52d0965 0x2e3618e8b8b8c82 0x179e2f381d116b1 0x2d1a11bc665046d)) (q (w 0x82c2af823d0aa2 0x243c066813b05ae 0x125c1cd80c8968f 0x19d430b8b47093a) (w 0x8dc49c862d06c6 0x17a427d85bd0862 0x217446289250a7a 0x211419d88f10396)))) (q (q (q (w 0x1f8c37a86cb1596 0x1e5c4e787d71302 0x1e243ef83d70fba 0x22040e88b590fc2) (w 0x243c2d1829b052e 0x326160802f126e 0x2d1e5b38b31118d 0x180c49c83630ce9)) (q (w 0x1cac2de82370c02 0x11b429e85e90192 0x23144928b47088a 0x71414e88090526) (w 0x21140e5885d16f6 0x1f8c3658acb11e2 0x1f744e787d71302 0x1f843c487df07ae))) (q (q (w 0xa5c44081d116b2 0x24dc48785a30536 0x237a064c2c1005e 0x1f7452580c9117a) (w 0x220416081d116b2 0xa6c14b890f0b46 0x2d1a064c02f126e 0x2d345b0885d16f6)) (q (w 0x28fc42281f30272 0x114c36589cf11be 0x1f7422284570892 0xb042f385470fc6) (w 0xa4c46289251102 0xa74404829b052e 0x8e45114237926e 0x1b2c4ac8b6f16b2))))) (q (q (q (q (w 0x32411b878d0f06 0x168c47888810582 0xa5c0178937121e 0x2d1c46f40c98536) (w 0x8fa11bc44508ae 0x83c09d8b590442 0x1bd44e28b6f092e 0x16f42f587c50f7a)) (q (w 0x18b41b1852f0cea 0x18ec2fa863d1272 0x7442d188810caa 0x2d8a2f3c1cb10ba) (w 0x24e4326835d86ba 0x8dc17e86630c9b 0x26044e783d70bde 0x1f8456586cb0dea))) (q (q (w 0x1f8c3eb87dd0fbe 0x202419d8b7b0bce 0x72c0ea884510ba 0x249416081c503a2) (w 0x4e211bc5a3118a 0x2d344408b6f0d86 0xbf646289250c7e 0x125c3b386cb0271)) (q (w 0xbf4107832701b6 0xbec2fa88810582 0x18fc5a6872d0cba 0x8dc3e089250caa) (w 0x24dc46285a311e2 0x198c181864c85f7 0x21745bd8b470272 0xcec46289251102)))) (q (q (q (w 0x2d3217ec80903e6 0xbf43658b610272 0x273c3c48865108a 0x1f8c3ee87e10d96) (w 0x115c22e88df05f6 0x220411b87c1088a 0x168c47888c5124a 0x4ac4634237926e)) (q (w 0x8dc48742fb8252 0x19a2017c0c9005e 0xfc2064c26f04e2 0x1ea42da42378272) (w 0x32217ec5910df2 0x326137826d158e 0xc0e14f869d0e09 0x117e22f86f90eb5))) (q (q (w 0x12c22f3c9211182 0x16d2326c62f077e 0xdfc55f45b584b6 0x16542af46f98702) (w 0x1cb62fd856a8e0b 0x1d6e137826d05d1 0xb8a432c2150479 0x16445c448bd84de)) (q (w 0x7fc0fe823c9447 0x16bc1cd86a283ff 0x2b1e020856a947f 0x9b6138826d0e8d) (w 0x2d8e03080df028d 0x125c24e839b1159 0x34452a4b8996e6 0x2bf619e8afc94ab))))))) (q (q (q (q (q (q (w 0x1572563c03f158d 0x164c3334b8f8aa2 0x4043504b918b2e 0x1c12080c3f114aa) (w 0x96432b47058b22 0xdc1c34b938b62 0x2e4e5328b92972b 0x8f2515c05b1455)) (q (w 0x3c3a840218042 0x9025cbc0090026 0xb9a5ccc21500c2 0x221c50e4b9b846a) (w 0x107c1d14a1d867a 0x2e561018b94883f 0x3fc1d284fb0965 0x2e7e17b82e4973b))) (q (q (w 0xb9a5d0c6450cd1 0xabc1694ba38212 0x17541e28442974b 0x119e296809b08ce) (w 0x4025d3c0130711 0x4065b18b61020e 0x41e38187ad0b65 0x1dea3d6c7b90b9d)) (q (w 0x23b40098009001e 0x293652683dc9753 0x7745a34bab8a8a 0x64a5d7cb7b175b) (w 0x21945524bb181ee 0xfc2432c2e10df6 0x293c2a34bb38b5e 0xe9455a8494949f)))) (q (q (q (w 0xe5425a84b30902 0x1a6255ac8df09ae 0x2b2c36587530dde 0x233c3c683990726) (w 0x19b234cc0690a8e 0x13b43e44bb59302 0x95c5c94bb789e2 0x95e4ac894d04b6)) (q (w 0x24c45c9c6811271 0x1c025ddc02f1773 0xd341a983f104ae 0x151c34c83930f06) (w 0xa7a5dec069119e 0x2b2c12b89810192 0x3263a687450e86 0x95c4a9875b053d))) (q (q (w 0xa7e0a286c30d82 0x89c2b08af50479 0xf641dc87438aa2 0x43455282150732) (w 0x1c1c064829f0206 0x113c3a983f10e6a 0x3260348bbd08b2 0x151c34c86f30f19)) (q (w 0xd4c380429f80d2 0x195416f85b1069a 0x1b1c4ac89530de2 0xb7e31e86c30d82) (w 0xa7c22783f10272 0x220428484ff0192 0x243c01788c5124a 0x2192064cbbb11be))))) (q (q (q (q (w 0x40c2d8827b069a 0x51432a86671282 0x1bd44ac89811456 0x1e343c187810d96) (w 0x220431e80c90a82 0x1a448788c5124a 0xee2064cbbb11be 0x28445af87351456)) (q (w 0x1e0433287530d96 0x151c34c83930f1a 0x14240348a4f119e 0x1e7411e429f89fe) (w 0x113e113823c8733 0x14fc3c28a4b16d1 0x1b1e1ca88ca8d33 0x324379c687126d))) (q (q (w 0xba2064c02f1262 0x16bc59247079606 0x4dc35083f11712 0x231449288810206) (w 0x19543508bb2826f 0x1e0c3658959019e 0x17ec5cd40cf8f1a 0x2b2c3cb855d0ac6)) (q (w 0x102432a87e30fba 0x33c2a3845f0816 0x2494440863d026e 0x16c03083cf118a) (w 0x26bc2ae413780ca 0x1bca3a6c4090caa 0x11d45d78845026e 0x243c0328809055a)))) (q (q (q (w 0x35c06741379262 0x1e3436581471456 0x117c20488ca819f 0x2ebc42280cf0a8e) (w 0x249444080a308ea 0x33e1e78931118a 0x256432a85af046d 0x22043c687830d96)) (q (w 0x230a11bc8c5124a 0x434552839d01be 0x117e46288810206 0x1bfc1a682b505c9) (w 0xb7c4a982570eb6 0x117c0a286c30d82 0x22043a983f10e06 0x33a22fc8c5124a))) (q (q (w 0x117c22a8809055a 0x18f449882370a8e 0x8de2d7874c819f 0xed410a83990ad5) (w 0x1544081810d0d42 0xd3437f4399844e 0x254c12b875b05d2 0x51436186c105be)) (q (w 0xfc438187350732 0x23c212bc2270ea6 0x13fc28486f3019e 0x2ee4286885d1262) (w 0x13fc286885d026e 0x23c44878bb90a12 0x15aa064c0c9005e 0x89c2a88b5f085e)))))) (q (q (q (q (q (w 0xadc1a88a56819f 0x4245d182e9056a 0xb7e12d855e826f 0x253409b820f0476) (w 0x1e9c3cf8acb0dea 0xe6652e8782826f 0xd3422fc3530dfd 0x1954335869f0b62)) (q (w 0x1b2c4ac898102d6 0x15043c687830f02 0x220434389370c7a 0xed20b5c8c5124a) (w 0x4e4067856b0e82 0x1e343c086cb1422 0x5aa3a6c2270aa2 0x1e343658a2b16c6))) (q (q (w 0x111429f416b8a82 0x1d343658a2a8eb7 0x1e162a0874d8f1a 0xbc487816b1261) (w 0xfaa064cbbb0192 0x1f220b5c581077e 0x2ba231c46308d6 0x137c0d784f3082a)) (q (w 0x3dc0418193033a 0x14e43288ab505f6 0x1bcc235c33b121e 0x2a2a3cec2ad0c5e) (w 0xbec3ae84b31422 0xb5c06680f7093a 0xcec23586010c22 0x237c1ca853909ae)))) (q (q (q (w 0x82c379890f0aa2 0x1e7448d82270e86 0x243c46f8395055a 0x6d45d8807c85f7) (w 0x11bc05780b30126 0x1a417d872b010e 0xab419d813311be 0x1f423a8b4680fb)) (q (w 0x21744048b7b055a 0x7440e581d5108a 0x23c449880c9038a 0xc24128402f805e) (w 0x3264aa86ee80fb 0x1d4c1f88aa50272 0xc26585823c85f7 0x1e9a235c63d1525))) (q (q (w 0x13fc38144d79596 0x13fc3a946ef8a12 0x3240a247438a12 0x1baa064cb43154a) (w 0x2bd42b0479d93c6 0x7f60fe820103fe 0x2d0c10c83090289 0x2ed43c041ff8dd2)) (q (w 0x111c5288545085e 0xe4406482fb0e86 0x2502064c55b0eca 0x2c2c0a242019302) (w 0x168c2f74219847e 0xaa4151825285f7 0xaa622c8baa8547 0xc26103820305a1))))) (q (q (q (q (w 0x4e415b89630d81 0xed439d87410d2e 0x16c09b80cf0ad6 0x4de113855100c2) (w 0xba2adc61705a9 0x2aa446746e98d16 0x24d4471845700d2 0xe9425d48658cfe)) (q (w 0x5141ec861d01fe 0x334361874505a6 0x230e1ca88c314ba 0x21963748865005d) (w 0x1b2c3c480bb0655 0x19543f187e112ab 0x238431e8abb12c7 0x237443388d9114e))) (q (q (w 0x293e49f854493c7 0xa7e31e829f12b9 0x26da461c0691185 0x124c2a980c905ba) (w 0x5140a381391456 0x151c3c687810d96 0x244422b863d119e 0x242443888b3121a)) (q (w 0x4e64f180691186 0x20d42d18457053d 0x7f457e88431082 0xcec03483951196) (w 0x115c31e8a62853f 0x199a249c90d1222 0x16ac0ff89810e86 0x26443b283910f02)))) (q (q (q (w 0x16fc31e88cf0a8e 0x22cc486891108ae 0x230c113890910e2 0x278c03482c10272) (w 0xc5c14f84928273 0x188c34289e30272 0x1ba401782ef0c52 0x1b1c421413990ca)) (q (w 0xe545d541ff921a 0x244c22b8698853f 0x13ec33f893511c6 0xcec1cc85408927) (w 0xa7a0ffc1ff072a 0x7fe17781ff08ae 0x1c9c193834d0191 0x2dc02080db154a))) (q (q (w 0x16ac3658145028e 0x257c54987650f1a 0x18f45d5854514a2 0x22cc486891108ae) (w 0x1a40ff890910e2 0x13ec160868513c6 0x1e0c29f40c98926 0x1ba4064813883ff)) (q (w 0x293429e40c9805e 0x16c412c8af08273 0xd4c5ba8303041e 0x1bb43f4866b069a) (w 0xd0a14fc63d0d86 0x1a8a181ca5d062e 0x1d145b443278b46 0xcec22b8aa914ba)))))))) (q (q (q (q (q (q (q (w 0x212449a88e31226 0xe6633f868b05de 0xd245a885570c1d 0x26044e787970f12) (w 0x1f841bd8acb0d96 0x2d943f187d70fba 0x2aec31e833b0caa 0x236c47088370ff6)) (q (w 0x237443388d910d2 0x7540e881c511aa 0x248414f89328927 0x2da437c84570a76) (w 0xe5452e81fd0e8a 0x28e20fec06903aa 0x82c4838497044e 0xb4c1688579019a))) (q (q (w 0x18d430e84810c32 0x2ac02584b30976 0x1d44027812b0126 0xdec4cc8609010a) (w 0x21544008b7b16ca 0xcec18481fd1216 0xe6424980690c52 0x7140e881cb03aa)) (q (w 0x1a2c31182ef0d0a 0x1d1214fc02f0192 0x211c45f8395064e 0x8022abc843107a) (w 0x14f41bd87810692 0x2444400845716ca 0x13ec0fe890b121a 0x155c19d829f0612)))) (q (q (q (w 0x1a2c34283990926 0x714017862305de 0x32606481d503a2 0xc220fec94d0ab9) (w 0x2e9a100c8310676 0x1de214fc3bb0782 0xe664918013001e 0x112436187830201)) (q (w 0x83c51287c116de 0x150a080c5a30536 0x1952249c5ef0ec2 0x5d40c945578c7e) (w 0x15cc1448a868d33 0x271c24e46a38af2 0xfac01683e28d8f 0x1c9e1d183e28df3))) (q (q (w 0x23344448785123d 0x1f0618b865c8f0b 0x1fee2a089c7092d 0xf92019c03305a5) (w 0xe8603a83a108da 0x18f459d833f0ca9 0x8cc2f5433f8b46 0x20d61eb855f0e8e)) (q (w 0x1fac3f6894d0f42 0x123c1c548418fd2 0x15044da866690cb 0x143431e85bf10cf) (w 0x22fe42a8911120e 0x199a461c3a307c9 0xd4438048cb8c7a 0x2d8438383f10696))))) (q (q (q (q (w 0x89c0848101026e 0x1d342a384530892 0x26dc19d8ba48203 0x33406d87d71092) (w 0x121431f8ae50caa 0x11242298101018e 0x15442d1874d0a8e 0x244c48f893b0f0a)) (q (w 0x24d4466892d1112 0x31e01782ef0c46 0x8dc12b80650bcd 0x15042a380bb0a12) (w 0x24cc2a8863d0e9a 0x2304490887d1232 0x168c4b14101921a 0x22dc48a88750c7a))) (q (q (w 0x17942f44137923a 0x29bc5c3832a846f 0x25643c48b850176 0x1e7c3d286cb129a) (w 0x4de09b8b3b0f4e 0x95e3d389550f49 0xcc38b831714bd 0x123c07f875105ce)) (q (w 0x1efc25884b30c3a 0x17ec1d2886709f6 0x89c12b85690ada 0x241c45f863d0b7e) (w 0x242443888b31222 0x160c0638101026e 0x18e434586850cfe 0xf3c314862305de)))) (q (q (q (w 0x31e01780c90986 0xdec1a488410cd1 0x154431e85a316ca 0x217c3fa833b0b7e) (w 0x20bc42c885b10ae 0x406100886110aa 0x12dc56e81b706f5 0x4de1c484050962)) (q (w 0xfe42368add16cd 0x6740c9817509e6 0x6de19d80f70106 0x2aa09bca05026d) (w 0x1bc133821d04c6 0x18741c582d10126 0x9445bd81b7026e 0xcfc40541378676))) (q (q (w 0x6de403880d1006 0x212441f833f108d 0x14e40db81371086 0x74410081d5038a) (w 0x20f409b8800836f 0x19fc2c18101036e 0x18e4100868b0d0a 0x7440e581d505de)) (q (w 0x32426180c7038a 0xbc31185390c52 0x326043819c818f 0x4061528099015d) (w 0x4de13382bb05ad 0x23ac455886b12c5 0x8da0dbc63d0b46 0xa5c14d87bb0fda)))))) (q (q (q (q (q (w 0x2cec56d8a110f46 0x8de2d182270b7e 0x239c37481b711dd 0x10dc2ee41b7818e) (w 0x2c9c105894884af 0x12c46882570afa 0x13c05780ab00de 0x2144c4877b0126)) (q (w 0xdec1af89990c12 0x21443fe833b16ca 0x7440e581d51072 0x23a431381b7038a) (w 0x188c33f88f5046e 0x22ac435886d11da 0xbc17788e711d6 0x28a406386e911de))) (q (q (w 0x1572017c02f018e 0xed2027c3930b5e 0xf5445340c78086 0x2ba0dbc38106fe) (w 0x12c211bc0b1004e 0x16042b9432b8a4a 0x37c24e43518ba6 0x3140bf4393873a)) (q (w 0x13e41fb84f4818b 0x13d60e8895e89e7 0x2bc05880270119 0x16fc31e899089f3) (w 0x16fc31e82d88bcb 0x168c31e871485b3 0x1dc07a815e8bcf 0x17cc2fc8ae88dd3)))) (q (q (q (w 0x1c56506849a8e0f 0xf323a6c3ab07b5 0x12459147858096 0x15044d984a28ffb) (w 0x200e039815e9003 0x11742f7483981e2 0x2166038838a9083 0x12dc25a843b0799)) (q (w 0x572435c629091e 0x1b40f088758246 0x17041d485669167 0x25562df866c917f) (w 0x1d862f687610a8d 0x258e036812702b9 0x278e0ac804702bd 0xdc0af8375059d))) (q (q (w 0x17d44004a05805a 0x1cdc1cf4a259526 0x256c32e47378d26 0xb54132821c92b7) (w 0x171c32289ea84cb 0x1284336866b085e 0x19aa514c9511302 0x29a449e4a398c8a)) (q (w 0x15cc0618574949b 0x19642f9856a8187 0x1dac3b789590f46 0x29461d58483127a) (w 0x29a6078807302a9 0x199a539ca730a81 0x27042b34a8b8b8a 0x25c62a889709553))))) (q (q (q (q (w 0x17a24e0c9c10ad5 0x130c53649e793ce 0x79c56e837a94db 0x2ba62d18990956b) (w 0x19a2578c20b1151 0xe5424e4b038fb2 0x2c8e2a8855e9617 0x2c9627e84891001)) (q (w 0x2dca5a3c1110949 0x1a344574b51938a 0xb4c15d8b9496c3 0x2d443b54b65859e) (w 0x2dd633f88cc96a3 0xb1a5bdc6851191 0x2e160728a0713ee 0x46428381c91001))) (q (q (w 0x25b6044896c970f 0xc1e183833b02f9 0x5625cac62f096d 0x18bc26d4b9b83c6) (w 0xe141c089a289b7 0x1c9e37c87269747 0x22da3e6c7cd0ee5 0x15bc3cd4ba58b06)) (q (w 0x67401381568adf 0xbbc0194ba781e2 0x2ec6356879a975f 0x10ee25a843b096d) (w 0xb4a516c1e11459 0xbbc1694bb385e2 0x2d3e1588b4e976b 0x5625d7c623175d)))) (q (q (q (w 0x15025dcc2f303de 0x160c2094bbb8396 0x188c5d94bbd877e 0x2efe34688c49767) (w 0x2d3a5e0c2b10ea9 0xac42ff4b4f86aa 0x2f0e31e83850706 0x23045378a131745)) (q (w 0x92410e4ba38b0a 0x4ac1e384b2978b 0x28345e18b74878f 0xe0c070849916eb) (w 0x3a5e1c88d06fe 0x12dc2598435091a 0x18a426183eb0826 0x12ea209c04900a6))) (q (q (w 0x14c25b4bc78256 0xe045a88a8e9793 0x19fc4668b610a0a 0xf545798a6e919b) (w 0x2ed2537c37f0702 0x26641bd4af38c46 0x1efe29087be96a3 0x3f25b0c2b1058d)) (q (w 0x3f60ae815705da 0x32a5dac4690a99 0x48407682bb091e 0x2f361aa82e49797) (w 0x2e925e7c07707c9 0x29bc4534ba39746 0x2dd44464a6f8ca2 0x18a431c862316e6))))))) (q (q (q (q (q (q (w 0x20525b9c8cd1156 0x2dcc17982ef1786 0x22ac53784c3102b 0x19445378ba3119a) (w 0x130c5d1881494df 0x19445378457114e 0x23344558bbf115e 0x233624784da902b)) (q (w 0x18a435184130af1 0x159a209c583077e 0xe042df81b70e96 0x20545bd41b7870a) (w 0x29be07f82e4902b 0x23025b9c2ef0c71 0x2ca40ac8150d16 0x2dee2378b75810e))) (q (q (w 0x12cc038843507c9 0x20544624ba3824e 0x2e9624684b4902b 0x10f25dfc07102b9) (w 0xfdc29a4bc38cfe 0x1f0e3e1815a97a3 0xb9a5e9c1770629 0xf244324bd592ea)) (q (w 0x2f5e31784b3096a 0x2cd41d5823507b1 0x174c315857a966b 0xd341a989ea8ba7) (w 0x257e31e895e97b3 0x219a59bc465166d 0x39c3504bdb8c7a 0xc340be4bdd81aa)))) (q (q (q (w 0x1184234800e861b 0xc16182825297bf 0xe6649180090731 0xcae316848d0655) (w 0x1962186c30d0375 0xc8432c4be18646 0x56403c84d097c7 0x46c5b54be582aa)) (q (w 0x19725b5c6ff0d3e 0x11042ed425f84be 0x97c162428f851e 0x97e4ac89f50642) (w 0xa122edc427076d 0x28dc2b542858906 0x2f9e1ca8560946f 0x168c5bf89af0ca9))) (q (q (w 0x181c065487190e2 0x274e4e984a296ff 0x2a725f4c065028d 0x1a144404beb83a6) (w 0x2fbe38c866897db 0x19fc444863d10e1 0x1a2c43e8bed110a 0x21f627d877090e3)) (q (w 0x199a442c9c512f1 0x2202444c63d0a0a 0x3344bc487190e2 0x2d460f18b509103) (w 0x125a5f6c6ad0f4d 0x4844664bf193ee 0x1cf61c2873c919b 0x1efa1c2c3850aa5))))) (q (q (q (q (w 0x13144664553897a 0x1ed626587b48f7f 0x29b2061c6270185 0x130c5de48cd8c4e) (w 0x21ae005886a94db 0x28125a4c5911691 0xfcc23e4035806a 0x18342bd447d88fe)) (q (w 0xbb401a447f8aee 0x15de0608a16806b 0x295a2bdc551068d 0x9bc17b80b7158e) (w 0xb9c11d82c9058a 0x2b2c37a86ad14e2 0x183643882270562 0x183411d82590589))) (q (q (w 0x89c15886f50d5a 0x9ec3ce823a8c1b 0x9b65af822704da 0x8c56380b70d3d) (w 0x254c164856105ce 0x1bb437589f5129a 0x84c2a888150562 0xb223cec871044e)) (q (w 0xac4356860d0036 0x121c3ab460d902a 0x178c2da869f0c7e 0x157c3ea801f081e) (w 0xf4306879b0ac2 0x1ea43ce823d0476 0x33c40a86ff0d3a 0x9b42a882270ad6)))) (q (q (q (w 0x2d7c2c982130562 0x22b43ab426d90e2 0x21c420782fd0c82 0x191c242875685fb) (w 0x178c12d826d05fa 0x18343cd85610abe 0x2d7c2c980cf102a 0x15ac11e803d0476)) (q (w 0x1cf2067c551044e 0x9ec17b86fb1432 0x19544a0866704c2 0x1d5439187ef1446) (w 0x25143b58a7712b2 0x205415b81150172 0x1bea05cc8710906 0x199c130827b05ee))) (q (q (w 0x1fbc51186551282 0x12943b58a7712b2 0x1af434983ad0236 0xbf643888150d76) (w 0x250413082f708bd 0x25643f78a230caa 0x117e438876b14ee 0x2e4432a82610df5)) (q (w 0x1d544db87e90fae 0x21c416e82f706a6 0x3a40c2874e8bc7 0x1d5451182c307e2) (w 0x19ac3f487ef12b2 0xe9c1d583850bc6 0x1a7c350845f0942 0x205408d8111154a)))))) (w 0x17ec87105fa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,657604719426961424),(16,1333086381831946245),(23,99512312578073),(25,9002857885867424759941),(26,972885833555320965),(39,13134644785966536564809),(62,1130537659439448245),(71,26125523834744210752942738446213621525698821931025),(92,21104030036373592140653824103627792403),(93,1585336894333083680),(95,130869245464505973024653331),(97,9187550532977523703905),(98,981886983952621719),(99,12027664488512367419431),(100,66498484090639526938181777),(103,886454532439467931273647128580),(126,534838459760142148136948793476),(128,72845455265533977341075596),(131,2271899778577775274351287710793772),(152,7896021713497137275014),(155,9002857884215942471821),(156,3579091732649990455304),(159,3025410157021814226952),(165,4686035998005518450719),(178,14020088513050473963580),(181,72846304000439192561197192),(199,837758051981418645),(219,7379269648765816537155),(254,1878060425020194884),(255,1873550777608962080),(256,1098979476296196124),(268,1771058585455820980232),(270,11544076420),(276,2150190453584585897408795909439492),(279,12819161239),(280,15436464295),(283,7674638256168252850309),(290,14794766160564486242338),(296,1098981675722277045),(299,1144046262788169902),(303,1878069767647412269),(306,9002839869819446263940),(307,1351821),(310,13208332683066888069164),(314,170427658133519),(316,67101249760377172994998414),(318,128452426897000134244352014),(319,846777896760828064),(320,7047444454062500708488),(322,3800484190580187103254),(327,131957436235919),(335,579421832775745762476176982148),(337,1085496165540438178),(340,29319919442340773223342088),(351,188572754493520),(359,846777897163456660),(364,38388006967749042118574128),(367,13134536697922923634724),(381,13577366650332836921392),(382,95044101807827864709654979022781276326747570385862660),(384,1270082716897075218),(385,15385413319319393968196),(386,8633936517940425097378),(387,981888634763567250),(388,1098981675520925859),(389,38388006918203397829607477),(390,4503234731599910820776388678795406),(391,1873545279245434902),(392,9076897086833086128283),(393,75264709168100797142466713),(403,1878069771674361924),(405,1148538315999994054),(407,1053946228331790493),(409,8633927506343123763357),(411,9335106447525364908189),(415,572025879736934501),(417,229256563556412),(419,1603336999258325045),(424,77078097884011393944461510),(430,77078245219249011094184093),(432,1148546560659128482),(446,80273342496835),(450,224307217989731),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(457,186923754921989),(460,1080983771162443888),(463,11953940561512800755716),(464,7969916788280344584325),(465,13691822212),(474,12027664488512367419398),(475,12027736546106405347334),(476,12027736550504854511622),(483,8191327264457945768071),(485,68010194893611054251901087),(486,1035941177416278150),(491,3481969),(493,314470925933248783541657018376),(504,15053020595190753755202),(506,923326993851793540),(509,932334193106534532),(512,986377388634980484),(514,129202415255684),(521,9187532518028922773705),(527,13221601412),(537,124825649582289029129879566),(541,9076770979996205965462),(542,1144046262788087982),(551,162734633418760),(559,122114162819537991738572861),(561,1117025213370474697),(563,8892371093253319286929),(565,4686035998008270094368),(574,1080987069898621072),(575,1071984270166769830),(584,25569148996),(585,34156139337734041719144480),(596,4685909895567288565780),(597,22079373332),(598,210562987049040),(601,999917878962077846),(604,1013428127551529110),(619,2941239),(621,8523368657784919367830),(622,15495814512753716641818),(625,9187586561773535666329),(627,572025878663004191),(633,138553499295900),(634,37783433354953239218593817),(636,515044718053547161499015979150),(651,202863116861448),(667,1927609368179515493),(681,1013428127148531847),(683,208915598770267),(685,9261364504478491115668),(695,196266047094820),(696,69827377684511),(699,9076770979995400183955),(701,1603338098971279413),(716,138554573168812),(719,1148555905367113890),(722,9408956492909435797708),(729,13429734148748914294828),(730,13429788193594314162225),(731,13429788191944442740780),(732,13503584176538181550126),(733,42041784868918972202018689185681146001),(743,13503521126143398363182),(744,972877035851686024),(745,9408924972660920205478),(749,12027736547755672788998),(750,1144046262788145326),(754,4686036006805302992976),(755,38388006967750141495722032),(767,1927607717301207090),(772,828761848849604741),(774,1072164276793168495641448710153),(775,4686036006805302804528),(783,1603340847750209572),(784,13135468948546837192724),(792,1711436586065731685),(793,1053946228801650850),(804,1139531116677685405),(806,8523395679932775022793),(807,14056905428455328612372),(817,136351925542928),(824,1589788262325714952),(841,14351864145614343290884),(842,1855551774141587557),(843,14499438098204019703812),(844,66195625320336024197562508),(845,4685909891720340357152),(846,14352044302795457003554),(847,14942159955973048942596),(848,15089733908562725355524),(849,9076843046387410583686),(850,210564866326636),(851,1540300898059345990),(852,463922444504735766),(853,170427859386390),(854,3547445),(855,227052506890262),(859,3350797),(860,14499618255385133416482),(866,7379508339545664528436),(867,23689986068),(868,3514649),(869,3547417),(870,3219739),(873,3318043),(874,11879620740),(877,3514653),(878,3547421),(879,3547423),(882,3318049),(883,3350817),(884,65289410679069454651039877),(887,122408425186410819356295234),(888,3481897),(889,16644972668),(890,3547433),(891,196819494412358),(892,8560262142083443769477),(893,14610298719827390726178),(894,14499618272979467206722),(895,14905446625006743552034),(896,15089914065743839068194),(897,14942340130748496445506),(898,195720251220004),(899,4612172461617533386772),(901,138546787033125),(902,68723503702036),(905,1333105625097617433),(906,235850747641876),(908,3137847),(911,38388006967746292265304095),(912,1720444884026662943),(913,15385134048311459332122),(914,14314948152665208881180),(915,8560262142083645120710),(917,1117015317564457119),(918,1612345296145506342),(920,311992928758700115104102629406),(921,80273342496875),(922,3252551),(923,2028429149014349121198275170451460),(926,218259904036963),(927,3318087),(929,119688342092277903713206338),(931,1612349146651205670),(932,3481929),(933,2941257),(934,314470925933311835585707646984),(936,80273342496868),(937,14610298737421724516418),(938,1878068121400131634),(939,1945622115810689074),(940,900800198816596040),(941,1585381974309847072),(943,609133602681335011797570863156),(944,4169459609949052469280),(946,13422338053),(948,23019012164),(950,62871116277438485686788232),(952,14093884496544566927454),(954,1134987379439861884),(955,1143994578694602878),(956,1080944183911415920),(957,963850593599782998),(959,1035908187637710950),(962,1035941177416278153),(964,3514721),(965,684627416702812184),(967,1008886589873487968),(968,810728206269186100),(970,1724940787072499760),(971,3449189),(972,3481957),(976,3449191),(977,3481959),(982,15053047628335000698926),(984,1333121018595950600),(985,2271904730338006202848682145497134),(986,8892371098750474723463),(991,1040449724912705683),(992,208919893876844),(993,604180027954741832650679566484),(995,38388006967750141026107440),(996,136354073264332),(997,563012082606768181),(998,188570405322774),(999,210560637878294),(1000,38388006967750141026050065),(1001,4686036006804833099807),(1004,3137895),(1005,8855473082259450224692),(1010,3137877),(1011,572008835561537558),(1017,136899399122968),(1019,1337631218984419376),(1020,1914089222039158820),(1021,436900846404632596),(1022,9076843046387410083975),(1024,3579091736498884837398),(1025,65288783381669163501232261),(1034,67),(1035,1391671665264181284),(1049,98966515687445),(1050,8620910554218655667772404028711010),(1052,65288783381671362860032133),(1056,13577312604388260708369),(1061,711649014467035166),(1062,968358042658701342),(1068,63778253305456582278062212),(1074,968389929234120836),(1075,4686022494356415168544),(1077,75264118746180302954217619),(1080,35),(1082,65288783381672462371586183),(1084,61964864639088881522802824),(1085,6493974569610130817105),(1086,14094316844858177626215),(1088,22818234455),(1090,27985109012),(1092,14093884498193632993367),(1095,66497856883338167377436820),(1108,1878069771338817572),(1110,262468376417292007190525165572),(1112,186921540362265),(1113,7969822189595405721735),(1114,12101573072442572177416),(1116,1589840493758890006),(1118,1396143375564267558),(1119,13208377720165357969481),(1121,65289669023569476798447748),(1123,136349240836228),(1125,1720444885033402462),(1126,9187577554024458166456),(1127,3579028678406580731912),(1182,12618036868861838114889),(1183,2892057),(1184,1720444885033271358),(1185,1720444885033271327),(1186,188022797295638),(1187,1711554783767003204),(1188,563012082606874660),(1189,1720444882952806462),(1190,3416421),(1191,169328817643545),(1192,3383639),(1193,3383607),(1194,14093884491596093440062),(1195,1720444885033295903),(1196,3416445),(1197,4612172460518827065376),(1198,4612235516962065334352),(1199,4686036004055785652256),(1200,37783433323428041827393568),(1201,65289927187891973176565895),(1202,421971238626495623837598853285389619216388),(1203,1071984270166614182),(1204,1261055726567235604),(1205,14093884496544566927422),(1206,4462669916623847844076646281920645),(1207,2810137),(1208,13134644792563942072388),(1209,1544804497485185046),(1210,1540282755446104086),(1211,1396163717401845791),(1212,22817726484),(1213,9408839395470833500310),(1214,9408812373322977501337),(1215,68723033915421),(1216,3383679),(1217,3137917),(1218,4686036011752165457980),(1219,4686035992508564471839),(1220,56826191963905616159858828),(1221,689133764974657566),(1222,1535771458297954312),(1223,8523538463),(1224,4612235519711716933712),(1225,16443154556),(1226,138555176222816),(1227,16711123040),(1228,1053947327709200543),(1229,7969822189595405762696),(1230,1121515614495309896),(1231,119307280056392),(1232,119303454654488),(1233,196819494387782),(1234,51682885156884),(1235,136350247157790),(1236,2531613),(1237,139654687867004),(1238,16711139452),(1239,3121509),(1240,88520954478622),(1241,2892119),(1242,3137889),(1243,1860053722890649650),(1244,3449141),(1245,64987179143083960426365063),(1246,16980574334),(1247,1032316),(1248,1544791303614152742),(1249,1603336998251692068),(1250,3416405),(1251,2892117),(1252,29319919505397767626555414),(1253,148568824826192081376132628492),(1254,3579091736498885148704),(1255,3449173),(1256,24785488329527494355091468),(1257,115465033918161135642271766),(1258,62870636653085369849487502),(1259,8191327264457543041159),(1260,725166411693146140),(1261,563017029134024724),(1262,12986944727088527310875),(1263,9113790554088039424148),(1264,977380085454143540),(1265,7969822190145161560199),(1266,169328347742233),(1267,1724940787072729168),(1268,74357239914028594649227462),(1269,2150158270771006118241827568320546),(1270,16980549684),(1271,9002857885867424587923),(1272,7933005284632488460420),(1273,38388006895683749955239967),(1274,3416373),(1275,2793781),(1276,1535756613347213332),(1277,3025572302003441532948),(1278,119307279974472),(1279,1535786853340037188),(1280,3726683700737352171540),(1281,436893148883714068),(1283,186922480082973),(1284,9076811514592278274246),(1285,15643401961846073491485),(1286,3514709),(1287,8302007728899599098006),(1288,3383655),(1289,2941285),(1290,1720444882952871998),(1292,2576140873485644109582156943425570),(1293,1927609364018274324),(1294,103915996954748),(1295,3121495),(1296,3121461),(1297,25502392427),(1298,37782510954693659118010390),(1299,169882936098876),(1300,37726427264749282296679796130851239875188439220258),(1301,153933775577095),(1302,65289410566464070132859025),(1303,572025877656207380),(1304,62870046267194771252543621),(1305,65289410679057909309161617),(1306,169328817643556),(1307,31133455808773400576704534),(1308,1720444882952634427),(1309,2531625),(1310,65288783381671362859958405),(1311,229256563826765),(1312,4612235486722340978717),(1313,1387154318989631508),(1314,3449175),(1315,210562785665046),(1316,1724930340168548422),(1317,3449161),(1318,886468435086361993005006110758),(1319,1265564827913945120),(1320,37782732315622544505274406),(1321,4686022485557972975654),(1322,17614096554156082120528953502209196036),(1324,828761847171096613),(1325,107606942578450016206889028),(1326,15385431335370928988228),(1327,229256563998780),(1328,194072191909948),(1329,4612235510913610252320),(1330,1603349094557589540),(1331,12618144956902162448454),(1332,55616491367525793297211525),(1333,2793801),(1334,9187518998432538239112),(1335,170434436251698),(1336,170428463489062),(1337,4686022487209387999264),(1338,208915733127228),(1339,3514711),(1340,188569599918102),(1341,1333121018596032550),(1342,563012082606874677),(1343,208915733127276),(1344,139654687866992),(1345,4686035998005317124127),(1346,1603340847750348853),(1347,11678310534),(1348,13356089511),(1349,14093884496544566853711),(1350,187473242865696),(1351,188022797295686),(1352,1585329197751541792),(1353,4612235510914549776416),(1354,188572754493472),(1355,369312763308326932),(1356,3121433),(1357,34156213174254881468710950),(1358,12987016787982039646225),(1359,186923755389001),(1360,193528073035808),(1361,3121493),(1362,14647012050793696116740),(1363,563017027657572372),(1364,1544795152240623686),(1365,14020912673427993042964),(1366,117653515968549),(1367,572010484829044756),(1368,22817431572),(1369,21104030014092485154287791127778426914),(1370,579413369298803205950013694097),(1371,67102393593621030745907350),(1372,65289410679057909577621637),(1373,1080973870121197640),(1374,1261025489527685137),(1375,1477220814650114073),(1376,109963242938420),(1377,65288783413198209519108231),(1378,1711436586065436741),(1380,238047488950280),(1381,3547447),(1382,136901278171188),(1383,1121495271651254324),(1384,463918595274096660),(1385,12101573072442572193800),(1386,12101573072442572193817),(1387,66497856896837421320347788),(1388,2548009),(1389,38388006967746293204910118),(1390,1053944579265675409),(1391,604180027954741832651149353093),(1392,170430946590758),(1393,1720444885033213983),(1394,563017030879035412),(1395,226507784814612),(1396,4612235519711716876368),(1397,4612235513113841344541),(1398,9076870067985174544455),(1399,1477236208484032582),(1400,1878091762712281189),(1401,1121499673456427156),(1402,2924841),(1403,1387137825643986969),(1404,900799097895395409),(1405,66497856775238581375606917),(1406,103915996545052),(1407,1396185706023608345),(1408,2810165),(1409,1616862093402554430),(1410,2793753),(1411,67102393472023290916814995),(1412,1585320401456832537),(1413,186923755315220),(1414,3210102802481169088534),(1415,7969822190145161576581),(1416,1950087779065298969),(1417,14020646991290910588980),(1418,6936804533563037032601),(1419,1134993975838171159),(1420,75564874335441879278280861),(1421,846777897163235461),(1422,4219236426773901261026380756336772),(1423,136347831378029),(1424,22818234450),(1425,1603340847884836900),(1426,436899197472735254),(1427,1022420481855627428),(1428,572025877991751711),(1429,1477224663142137873),(1430,1080950779504418839),(1431,67102393539577835217404049),(1432,62871559003799854343397511),(1433,9408965512753543889007),(1434,886464203846024867000286216229),(1435,71939277553794800009076881),(1436,1135039057157390385),(1437,1612358493171146853),(1438,1080973871395962929),(1439,1720444885033402430),(1440,138551887888453),(1441,14647012050794166018052),(1442,846777896827879487),(1443,1540278906820018201),(1444,307042076661112988414421516332),(1445,1720444883154198590),(1446,123314603042287727034376258),(1447,1396185707030241305),(1448,579412764688274403452406456473),(1449,14020097521898996146236),(1450,13577312605488041033805),(1451,9261373529272213880982),(1452,940872212773482898478650900508),(1453,7969961827575153287318),(1454,10330320812410021150725),(1455,196819964190821),(1456,169328817643540),(1457,153933775577093),(1458,73751743860435318383739014),(1459,62871559003799854209179781),(1460,1477236208484032537),(1461,421967749017640905964050751747907228155908),(1462,13208440776058035019846),(1463,1878069771674361892),(1464,17614096554156082120650568836170743836),(1465,9187586568371679461557),(1466,62871706577752443885592712),(1467,3023129),(1468,1585329197751574560),(1469,72845344589573134576918664),(1470,14093884496543291498527),(1471,9039706321523815121043),(1472,1261048029985841174),(1473,7932996253789706584092),(1474,369328158350393373),(1475,436896998113927197),(1476,841831266974871976957838409732),(1477,208915598377019),(1478,208915598368797),(1479,1603340847884836932),(1480,210015244607582),(1481,16644972670),(1482,8523368657784919343254),(1483,1053962173398220900),(1484,1333121018260299781),(1485,7969822189595405762708),(1486,972895723387936791),(1487,1396149423549333526),(1488,1720444884026376251),(1489,534855084371945943980223701127),(1490,9076798003793396162710),(1491,544758906216522944908151144581),(1492,981902380337037398),(1493,29319919473868721810046984),(1494,614081131044552415654418989201),(1495,1121499673456427141),(1496,2924853),(1497,9187325324955051303060),(1498,68010268698602297154412704),(1499,1139547059999326365),(1500,9187451412548800397460),(1501,1585320401456848921),(1503,65289410679057909309161607),(1504,1878068121400131637),(1505,1121528264651235502),(1506,12550709380),(1507,74357129229057803179778183),(1508,74356907868128918665224327),(1509,968373436022988947),(1510,1396185706828914710),(1511,65289669010057028514816133),(1512,9371954918370355814558),(1513,75564874335441879278280851),(1514,12618969113984703447062),(1515,69823657410009289765077124),(1516,2576128490155799620174094440693794),(1517,4686036005155297280032),(1518,15089733919009159684102),(1519,8634089656273023344775),(1520,1711436586065240093),(1521,1711436586065240109),(1522,5030592243527534587363922174705809),(1523,1603336999258365988),(1524,1261025489527668753),(1525,12987016787982039621649),(1526,2941237),(1527,1400689311288770622),(1528,20737310740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755172,get4 s2755172 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755172 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0c26e818502d1 0x1a743d485b30b8a 0x199c13082f706a6 0x1b4c51186551282) (w 0x291422f89590fde 0xbf44a2876b14ee 0x15c424188150172 0x21c41c88397072a)) (q (w 0x1a841c289b68173 0xeb41d5811505ba 0x260425084a31282 0x5a6438881512a2) (w 0x1d7432c80b9092d 0xe541cb81690fae 0x168c2e740b98906 0x17fc38087b9070a))) (q (q (w 0xb7417b835304c2 0x195432c83a70756 0x128c4a086671722 0x25444c087e10942) (w 0x2e424a875d141a 0xb2205cc8710906 0x263424a4169842e 0xbf6241839505bb)) (q (w 0xb9a1c2c8710e6d 0x2cd42b0445f844e 0x1d8c50887490f32 0x15442418a9f0eba) (w 0x254c4a88bd48bc7 0x122c08284a48bff 0xb245d88560820b 0x5044b789448c8f)))) (q (q (q (w 0x17dc2fe89da8d7b 0xbdc17c82e28da7 0x1d3e57085688e6f 0x159a138c27104de) (w 0x4440a1479d8756 0x25be4858b968fab 0x276e09381210eed 0x145637e877d0a29)) (q (w 0x5f23bec3ab0949 0x5f60e081c303b6 0x70e08a82b705cd 0x25644e28ac50929) (w 0x1a4c35d80e8940b 0x3d440140e990e2 0x48407681588d77 0x143428388f49007))) (q (q (w 0x21442828860942f 0x29940b24851942e 0x285e2d185e482cb 0x295e22e845911b9) (w 0x26ce29e89b31289 0x1882532c5f51515 0x96c5a44a8b929a 0xc12563c5e90bda)) (q (w 0x6540cb828b04d2 0x47213cc1bd04f2 0x47617282e3007e 0x12e023804b0965) (w 0x27aa145c7950cd9 0x15842af840f0b4e 0xefc504430590e2 0x1bc461440f8c5e))))) (q (q (q (q (w 0x143c33347958006 0x1d041db48c38c86 0x143c28889ea9413 0x21c45594ae190e2) (w 0x28664388a189567 0x1a4a114c8710451 0x21c4000469390e2 0x1a5e43886968003)) (q (w 0x1a82456c8711159 0x21c455246a190e2 0x1a7e438869e954b 0x23a37fc8710dfd) (w 0x21c4380408f90e2 0x1bee43886fa8e03 0x1ae234ec8710d39 0x21c412246b990e2))) (q (q (w 0x2cd64388b88848b 0x27aa5acc87116b1 0x21c452a49eb90e2 0x1cc6438873094ab) (w 0x28a25a1c8711685 0x21c45ec4a2990e2 0x2e464388bdc9713 0x231a438c87116d5)) (q (w 0x1bfa5b5c0eb01e2 0x11644054b978d3e 0x1a4c3584bbd91c2 0x2f56288866c8d63) (w 0x1e3a5ecc4570bd9 0x23f40098009001e 0x1d5416180e897bb 0x61c2aa80b70082)))) (q (q (q (w 0x195425089450046 0x291424b84950cb2 0x1fa43f589c512b2 0x205431e8bdb1112) (w 0xfc2074c5050906 0x17ec2b442c38d42 0x15565658a1105ce 0x172c1a98bef14e1)) (q (w 0x6b40ce47558456 0x84c164419b8336 0x1ba25f7c2b1035b 0x13f43a94bf385da) (w 0x3945554bf58a06 0xb0a555c95913ea 0x4441724bf78722 0x1542b94bf98562))) (q (q (w 0x2fee2ce859b0aea 0x2ff63a98735076d 0x2f1a5ffc0711335 0x141405c4bc78792) (w 0x3040af4c018c7a 0x2b6411f40c182ba 0x30161138a709807 0x25aa603ca190cd1)) (q (w 0x27d4545496b8c7a 0x302607081429517 0x3040ae81270809 0x302e2d589ea8183) (w 0x2db2606c12102b1 0x9841364c0f874a 0xac460282c5069a 0x1bac508895313ea)))))) (q (q (q (q (q (w 0x84c376894d0abe 0x15bc2af4c118aa2 0x89c608823a8adf 0xeac1ea4c138426) (w 0x305e34688fc982b 0x8fa60cc111094d 0x1a845044c1b80ca 0x2fee5fd8a869413)) (q (w 0x257260ec4830929 0x100c4b785a30c7a 0x15d21fcc3ff07f2 0x29d450e43ff97f6) (w 0x14c5614403862e 0x3c40758388943b 0x157a53ac1ed02ae 0x552561c25d04c2))) (q (q (w 0x9ec4f54bfb824a 0x131403c83ea983f 0x308e1ca857a9843 0x1aa526c3ab1499) (w 0x1cb4171406b8d62 0x1cb65658a110d63 0xb42612c1250965 0x2f22613c6010c22)) (q (w 0x2844526405580aa 0x1c043dc4a4d92a2 0x2f262e189ea8f73 0x9b21ffc62707fd) (w 0x284e1098b231426 0x1674127859b07fd 0xc8418d8a12849f 0x242c1ffc5a30f96)))) (q (q (q (w 0xbbc44e824f122e 0x4445238888849f 0x291e2df8a138a0a 0x30a64b5827313d5) (w 0x245c2df80e91215 0x248c2ce859b0186 0x23f433f892f0d16 0x3a6342892b0d1a)) (q (w 0x20145088c0f1841 0x115c22e87d711b6 0x264432a88ed088a 0x209448585a301d2) (w 0x16fc342892b0c7a 0x1a3447e80c3122e 0x1a2c491859d0b36 0x24aa074c67f125e))) (q (q (w 0x245c2df86851426 0x166c34688fd0186 0x24bc34589230b3a 0x242a509c0e90cfe) (w 0x18f446d845715d2 0x166c06189170b7e 0x24bc34589230b3a 0x24ac34688fd0cfe)) (q (w 0x30a42b44ae98d0a 0x2604190831b090a 0x11243868ae51422 0x264407087d708a6) (w 0x168c2a8889d0caa 0x130c31c890b0c46 0x284c476862915d2 0x18f445d858f01d2))))) (q (q (q (q (w 0x245c2df86851256 0x166c34688fd0186 0x24bc34589230b3a 0x93c49140e98cfe) (w 0x3a4342892b0d16 0x93e4a8877c81d3 0x134a2c7c48317e1 0x14141fc459b893e)) (q (w 0x3021fcc8db08ae 0x200c35d840500da 0xa7430740c183ee 0x2272060c0c1100a) (w 0x23b4060840594fa 0x1a1449585a307f2 0x2572060c8db08ae 0x18f422b85a30a0a))) (q (q (w 0xfe4017840487f3 0x19fc49780c1104a 0x15fc46d89230c6a 0x1a1449580e90b06) (w 0x2c8c11985688183 0x1fa43f5894d0f42 0x1e5c41a423385b2 0x1f5c3ee87df1422)) (q (w 0xcfc49142d98aa2 0x245c33f892f0d16 0x306342892b0182 0x305a202c3950bc5) (w 0x1bbc52940c18182 0xc6c1bd86ff0692 0x304485459d862e 0x178e282853c8183)))) (q (q (q (w 0x25d43e7480588ae 0x2a8c54f482592e6 0x1dc244ec655106b 0x2c3c5eb48bb9492) (w 0x1e720f2c1e5024a 0x22ec3f585f90f42 0x1e761d585bf0ee2 0x30246dc06d02b9)) (q (w 0xb12060c0e90c6e 0x30443d840e98426 0x23f63388a9091db 0x1bea028c0510799) (w 0x141460c43cd9686 0x245e15982c49217 0x248e28485c90ccd 0x1ea2060c0c1124d))) (q (q (w 0x3440a147a98d3a 0x8541ce8560924f 0x24ae5a181408ac3 0x1a821e5c4bd0795) (w 0x1a41ee492f844a 0x1bec1128aa492e7 0x284e2e386fa92eb 0x17a2524c63d0ee1)) (q (w 0x2a92551c5ed04b6 0x120c5024ae9807a 0x303e2f98568940b 0x2c260bc5bf0ee2) (w 0x46c5524c1980f2 0x30a60e185ff1843 0x15a2615c45d00d5 0x1afa616c27304f6))))))) (q (q (q (q (q (q (w 0x14f208ec11d0002 0x183411e46bf88ae 0x270a306c2130aa2 0x39c55249c3872a) (w 0x16c0878142985f 0x30c608d86a0821f 0x232a619c39b0929 0x30d628884a1085e)) (q (w 0x90261bc5db0941 0x1cbc1ac4c3980ca 0x77c0fa885286b3 0xca412287288e5f) (w 0xca615a86fe848b 0x223a394c0710ee9 0x7bc17680f30676 0x8600d8020911f))) (q (q (w 0x165e2cb8595136d 0x1bea2e9c5810ba5 0x19145be4295852a 0x10bc32183f08c8b) (w 0x28e25bec66d0cd6 0x8344b24a39869a 0xa5c37d4c3b8562 0xa6414a4c3d8536)) (q (w 0xa6618d8916852b 0xbfe17182ff136d 0x1eaa48bc2ed059d 0x89c2b647ab954a) (w 0x310611383b6987f 0x94a1b0c0c106c1 0x3044cc42538182 0xcde06083369333)))) (q (q (q (w 0x18ca199c0c10665 0x30419746338182 0x260608008865f 0x3a56ec0c115b9) (w 0x304009400f8182 0xa8e06082a28027 0x2ad214fc0c1053d 0x3042094ab58182)) (q (w 0x2f7e0608bde8827 0x2d4213cc0c104f1 0xad44db40c18182 0xbfe15a82fe96a3) (w 0x2d42621c1d30a8d 0x7ac4074b518c82 0x1972407c9b1103a 0x1a743924a5994b2))) (q (q (w 0x27ac1a585148d3b 0x7ac417434b9712 0x276228ac72f1076 0xd9c129472583c6) (w 0x27c18681c08e5f 0x18044ef430d8246 0x2074070889493b3 0x31162d1856293bf)) (q (w 0x311e07580f10f1d 0x65c042817304a5 0x14f219bc337033a 0x3ac0ac4c4988ba) (w 0x9e60b882789897 0xb0a391c63f0e45 0x170c2f64c4d88aa 0x141409a8540989f))))) (q (q (q (q (w 0x9e608f8278826b 0x1a825fbc39717ed 0x19a2628c0d101be 0x4413c4c538b8e) (w 0x31564e28c3284f3 0x315e42280db1051 0x316642480db1059 0x29dc3c481351289)) (q (w 0x316e0e4885c826b 0x305a62ec2610d39 0x1dbc53b87a30fde 0x48c4634c5f928a) (w 0x13ac3e44c61823e 0x94c2cf835c98c7 0x464283894486bb 0x27064e08b468b3f))) (q (q (w 0x3bc0b88b7f05a5 0x148c3e44b7f8576 0x319e29487c898cb 0x1c5a634c0b11011) (w 0xd1458a4885910a 0x20d641a8658868b 0x2a7a58acaa517e9 0x271c4024c6b938e)) (q (w 0x10c5044c6d953e 0x301e5c48c068087 0x2002637c67f123d 0x8ac2b44c718396) (w 0x16a46054c738b86 0x13ac27780129817 0x27fe4ff849498eb 0x27fc50685f30a6d)))) (q (q (q (w 0x31c229bc5a3092a 0x17cc1824c718a0e 0x31de13b8668860b 0x318a63cc7e10ca9) (w 0x14c46334c6389de 0x31ee1ca89fe98cf 0x50a02ec05d0285 0x31fe3648c7d80b2)) (q (w 0x19d2640c5bd08fd 0x231a147c1c1051e 0x47c3bb4c8382e2 0x10a643c123190b) (w 0x12944a282e7085a 0x287c4a240438906 0x322e3a28aee9913 0x1cc229bc3950a6d))) (q (q (w 0x1ea42d94c8d84e6 0x115c15f893c8b67 0x1ea62e28a08857f 0x18f444485e115c9) (w 0x26043c1853d0906 0x120c24b875d138a 0x24f42f98aa88bc3 0x1782554c79d0756)) (q (w 0x11742a345e18a0a 0x7445464c8f83aa 0xd9455b4a8d940e 0x30de61b853c956f) (w 0x271e24b89c70a79 0x23da648c3211919 0xec41614c938d1a 0xe9464042c38766)))))) (q (q (q (q (q (w 0x1f363e689449903 0x26fc34485051201 0x2c443b34c958ca2 0x8b41d98b0c9623) (w 0x14f42298a28992f 0x9741224a299696 0x16fc554425d85ee 0x120c3b4877c9553)) (q (w 0x3944244769872a 0x326e28289a49933 0x33a64ec0e11349 0x1c241ce8c9f9422) (w 0x154460882c90c8e 0x30ea650c2b10426 0x29e42514c3b8422 0x325e08d8c9694f3))) (q (q (w 0xeb611283ad1619 0x15cc10f83a51619 0x1043d44ca38aea 0x31ae635853c8f53) (w 0x2caa636c48318d9 0x1bd464f4b2b88b2 0x84c2af879b0f26 0xbfa64fc2b10aa2)) (q (w 0x89c17542ff92a6 0x299c46182c2994b 0x230e08a89448587 0x16fc24185050586) (w 0x3944fc8a068587 0x1fb42b082c293f3 0x1e8c4a68c5514ee 0x120c59d879f0f4a)))) (q (q (q (w 0x75455e42c38aa2 0x29de0888c9c8f4b 0x72c35e4abd8a0a 0x8d44f246bd8216) (w 0x1dcc36586ad0286 0x2fa211ac94514f2 0x2a7449f8be983aa 0x17ec5004a9d83aa)) (q (w 0x2fde1bf8bf6993b 0x1f3628983550f99 0x1d8c35687990c41 0x221417346218ece) (w 0x188424b48858562 0x16c2248a54994f 0x5142a28b790176 0x1e043b986cb01be))) (q (q (w 0x16e282894512a2 0xf9a0a2c5d508fd 0x30ec16443e78746 0x32a62c782c894ab) (w 0x25440eb87811891 0x1a5c54789cd0dc2 0x141440a84831412 0x39c5f881689893)) (q (w 0x3541128c4897e3 0xac42418a79134a 0x46c08a8c489957 0x1f242128c499956) (w 0x211427684f117e2 0x120c10982b113f2 0x30ac1204bf18d0a 0x1bfc61e85a70bde))))) (q (q (q (q (w 0x39c06a869f154a 0x1bd435683d70592 0xd4c3b9876f044a 0x1f9c2518a79069a) (w 0x84c15888150906 0x30ae0738c488483 0x299c24c839d1411 0x1c243888951141a)) (q (w 0x27e440a8c2b0592 0x30ae24182130562 0x5f404ec09d04a5 0x14cc045808907ea) (w 0x5cc0b881750f92 0x2264418197033a 0xa6c1ce8c290df5 0x1264170834d06a6))) (q (q (w 0xf5c5068bd50bda 0x1c3c38889531302 0x22406682c90e12 0x30ac21285c50892) (w 0x90407f811b022a 0x20a440a849f17e2 0x27e4422898f10ba 0x120c10982b11202)) (q (w 0x240463680898d0a 0xde41b88c951262 0x1a244df867906da 0xbb445086510d0e) (w 0x1f32045c6851052 0x22c48744258232 0x89453c408b8d0a 0xac421247cd8236)))) (q (q (q (w 0xb240668be497e3 0x1fc414e86ad1012 0x2241a48bd50516 0x21142e284490682) (w 0x3fc08a89f91856 0x22c24f82410426 0x240434389310cf2 0x325415887cd0d12)) (q (w 0x2fc442e81e30906 0x1a144148651137e 0xc12044c685121e 0x19b433585c70b8a) (w 0x1e0c51442418c8a 0x12543ae89c51302 0x2dc3d443058906 0xe7453384a30bda))) (q (q (w 0x29744a883d7092e 0x1e0c3c08787138a 0x2de22e84830a7a 0x552336c2930cc6) (w 0x231c63087a980e2 0x27e607989ef0c12 0x14f403c826710f5 0x3343c08809059e)) (q (w 0x20044d2895103a6 0x2da43dc483128a 0x1f945be40b7853a 0x1a840668aaf092e) (w 0x3fc08d811517ca 0x21141cd839d10f6 0x30412a89f9060a 0x24044418483093e)))))))) (q (q (q (q (q (q (q (w 0xd12182c37b0692 0x2e1c140884504ce 0xdec182885d06d2 0x240419e82510906) (w 0x2dc40481f700f2 0x237c48082510cda 0x27b4450890f067a 0x22c41488150112)) (q (w 0x325433c8651137e 0x1a1434486871262 0x24c4636890e8113 0x19444df89010d0e) (w 0x22634286890112 0x231a045cbe51011 0x14c2bc40b780e2 0xc163c1853c80a7))) (q (q (w 0x22604486851249 0x1bc43d18561019d 0x154438b871b129a 0x2e1a1a2c2b10426) (w 0xb0c487466d8906 0x1a244808925102a 0x305a161c6871262 0x26fa3f2ca111302)) (q (w 0x22434286510586 0x120c2828a8c8113 0x21ee16082f48587 0xbd24fcc5050fcd) (w 0x2ba17ac6850266 0x111404d8bad026e 0x13b4278853d0f92 0x33462b86250b76)))) (q (q (q (w 0x20244a887810266 0x128c3b986cb0f4a 0x263c42e89a50906 0xddc1bc82f50222) (w 0x1a1c64a88df0112 0x26fc34286891202 0x2af445041378ca2 0x1a1434489010112)) (q (w 0x202217ac651137e 0x21741a481d5156a 0x4444c787e700b6 0x249406682d30572) (w 0x16e3128883118a 0x2ad41a4811113f1 0x3e21bcc8091106 0xcc169817302ee))) (q (q (w 0x192c1ad82b9062a 0x1af454e885d06f2 0xbd402d86250266 0x1a1c4988c95026e) (w 0x1a1404486891202 0x2282019c651137e 0xd0419e88450586 0x1a244df89010066)) (q (w 0xce34280890ca2 0x1d6202dc22718bd 0x3e60098009001e 0x240422b81111365) (w 0x1a1c3448c951262 0xce01980890d0a 0x2da044c3bd0289 0xd1460240b780ee))))) (q (q (q (q (w 0x51610f8c80826f 0x562161c3650e5d 0xbd655c89e3190a 0xd96602871912a9) (w 0x2f221bcc05f15a5 0x83416245bb8b82 0x1cbe0788afa8d7b 0xeb2045c0ff0115)) (q (w 0x12f420743ad8236 0x25560c08724881f 0x22b2044c5810111 0xdfc1c248ad8706) (w 0x1ae40a806a870b 0xd724d9c3811411 0x14840f2435d8666 0x27e61c08bfc83cb))) (q (q (w 0x302a005c00b0619 0x164c2dd430d8b22 0x2e631e80b88b77 0x33a138c22b04e1) (w 0x71c04740cf8426 0x10e40a8042811f 0x7920e3c3231555 0xff400541e58982)) (q (w 0x9e607582788017 0x1f52085c10b18e1 0xe5424c43fd80d2 0x284437880ce8933) (w 0x28265088c3e8fab 0x31924bbc71912ed 0x16fc4d94a298a36 0x11840044a678b8a)))) (q (q (q (w 0x1cb43ae4a8d88d2 0x135c2b5472d8ece 0x14c42eb8b368ad7 0x2aae35786c0953b) (w 0x6f22dcc7b90b71 0x84416447b982ea 0x27042fd8b0c957b 0xcd412849c18222)) (q (w 0x1cc0ab43358c4a 0x2bee64c88a495a7 0x20f259bc0e5107d 0x1e8c3584b7d81ca) (w 0x1ac63b9876f1596 0x64a5e4c3d70e35 0x1a43384bd582e2 0x2ff62178c1e8ce3))) (q (q (w 0x148c605c09b0381 0x122432184dc983f 0x1b340b64c298a1e 0xace15982c682db) (w 0x242c2ff814513a5 0x141408889511302 0xac41068870828b 0x122425146cd902a)) (q (w 0x284a438c50f0913 0x11442f785ed0b5a 0xcda228c753187a 0x884538433783ba) (w 0x24c05645ad86a6 0x1eb638087ac9217 0x20b2509c2b101d1 0x4443d24c2b85e6)))))) (q (q (q (q (q (w 0x91c12483689893 0x1ab401081ac98bf 0x327c591879b0dea 0x8611382b10426) (w 0x2c3417385f90ad5 0x4444e085fd0ad7 0x2c32591c227161b 0x1832632c2270756)) (q (w 0x13e2306c6f5044e 0x94a134c0af04d2 0x7444b442a5854a 0xe041c184a089f3) (w 0x25a604d81be8703 0x1e763ce85f51551 0x218a3f2c2270fc9 0x1b40aa43098612))) (q (q (w 0xe044618c309553 0x2d760308b5c8703 0x1284251804113f1 0xd2415c8ab48943) (w 0x75c55286e293f3 0x308608a8c208dc7 0x30c637f83b30d3d 0x90261cc29d1871)) (q (w 0xe541934241942a 0x191c2fe8a00942b 0x12c2636c213072a 0x69c0a04c718c0e) (w 0x1be41c34c818342 0x32165218496870f 0x15ca64ac0e10281 0x8844ba4c9f8b06)))) (q (q (q (w 0x17ae2d185ea92eb 0x2a262ba8a890ae5 0x3941638a210cb5 0x15c449b465b8646) (w 0x27ea655c85d0066 0x1a72656c211072e 0x125c32a81850b56 0x18f42418c290cb2)) (q (w 0x1a7601988f0830b 0x6b25c7c395171d 0xcc5d44c29902e 0x32c630c857c995f) (w 0x243a659c62f0962 0x18642584cb59942 0x31c63008c70996f 0x4b265cc5bd1965))) (q (q (w 0x18bc26d84b10a42 0x182c5ab412d897a 0x12dc270853496af 0x7c24e44e18966) (w 0x1e3436580df028e 0x2c3265dc783138a 0x2cd2116c22d0766 0xe4c0a081470076)) (q (w 0x7ee0fd80b0961b 0x154452485bf0465 0x47c00a42338b46 0x5603c80770fea) (w 0xcc6325833117a5 0x22b2325c3210d79 0x127424b803b003e 0x12c235ec141028e))))) (q (q (q (q (w 0x12c25e9c6110c3a 0x16da65ec3890716 0x2d522dbc7010f5e 0x14143ce4b5588a6) (w 0x330631f830c997f 0x3302661cb8d0cb2 0x120c54b4cc18c82 0x2b044b98890998b)) (q (w 0x31b42fc8498998f 0x81410485788933 0x21b6436862f077e 0x13141f18055070d) (w 0x1561df862f0f7e 0xe1e1da87350df5 0x4725dac4ef1769 0x47615880d501ce))) (q (q (w 0x125a617c0d5185d 0x1a2c3bc4cc9890e 0x221c3a880210b46 0x3400380110d0a) (w 0x340088007118e 0xcf431283089997 0x19fc3bb462590c6 0x284459d8750999b)) (q (w 0x21fc44584030fae 0x188c184868b0cfe 0x332c43182ed1106 0x92c00680070022) (w 0x142c29e43099022 0x142e20287508807 0x1f2a408c68d10dd 0x2854182486f8646)))) (q (q (q (w 0x1b1c29e430588ae 0x1a1418288868d8f 0x1c00888830ea2 0xd345d04ccb801a) (w 0x126607084989743 0x2bbc2de8aed10ed 0x18f43a289910bca 0x1a144438a150b46)) (q (w 0x814282877b0c52 0x1d4466584570412 0x2bb600680070022 0x1ef42f7823907b9) (w 0x28544a485a30e8a 0x221a11cc39508ae 0x2bb444582390cee 0x3400380110ea2))) (q (q (w 0x340038011118e 0x2bb61a9830c8473 0x251e1c885a9128d 0x189c2bc8bc30ae9) (w 0x81418488770b06 0x159a125c24b0412 0x231a063c569018e 0x2bbe0068011000e)) (q (w 0x218c418833b15e5 0x81c06680dd01ae 0x188c3e082d081af 0x1dea3e0c203040e) (w 0x9b408888770826 0x1e7c190831b0286 0x82454587cb0d86 0x8e44348aef0ea2))))))) (q (q (q (q (q (q (w 0x9b6008800d000e 0x1f8c0e886cb16b9 0xbbc31187c10402 0x18406b826d10c6) (w 0x17cc3fc40d795de 0x253430f816884db 0x1dfa30fc21713ea 0x4443bd84131676)) (q (w 0x1840a186771116 0x4430f86c30f3e 0x21a4104800d000e 0x35c4438aef0472) (w 0x1892104c87301ba 0x824431861f85de 0x35e57780d7110e 0x2bbc104c2c10c3d))) (q (q (w 0x187c2d188868c3f 0x3400380110ea2 0x168c3a840d781ae 0x340038011110e) (w 0x44443688768c3f 0x1b2411e8143044e 0x5a438787110de2 0x18410b80dd0562)) (q (w 0x5a451d823c8c4b 0x160c3bf82b1044e 0x1d4410b80610c4a 0x4406b879101ba) (w 0x8e4434800d000e 0x1f5438740d795de 0x21b210bc2b10e12 0x2792312c5830066)))) (q (q (q (w 0x1dfc4398213042e 0x4410487910c4a 0x329a104c00d000e 0x160c43680e10906) (w 0x13e2312c02110ee 0x8043e080cd1532 0x188c177802f05aa 0x1e42100c203040e)) (q (w 0x187c3a882010c4a 0x1c0088209110e 0x2bbc11c8869001a 0x2bbc2ef824b01ae) (w 0x35e408823910d2 0x84c24c89f713c9 0x81e1aa83648403 0x1c00880d7118d))) (q (q (w 0x12fc25840d7801a 0x49450742098c52 0x131c46342398982 0x127c1aa898a8497) (w 0x126631488c686cb 0x35c1c58389096e 0x1a7a125c24b06ca 0x25ba1b2c0d101be)) (q (w 0xc3432a44f98c62 0x15cc14485dc8c3f 0x8242c645738af2 0x1d62096c12d0a42) (w 0x231c1c684130402 0x4b45ee802f0f22 0xfd420083551096 0x92c3c5849f0716))))) (q (q (q (q (w 0x198424c85730ea2 0xe3406b838907f6 0x127c017412d8bbe 0xfec34687c88413) (w 0x189606b83f50802 0x2f7412582090f15 0x10041fa83fb0c4a 0x1a143ba462581ae)) (q (w 0x1dfc27d8a490ef7 0x10041fd87c9025a 0x1f064c080d707ea 0x1f0425d80ff08bd) (w 0x12641c5838912a6 0xac406b812d0efe 0x305a22fc6250f22 0x1c6c56587a30fe2))) (q (q (w 0x40c61d8af68f83 0xdf439982e7021a 0x1a4604437d8562 0x3fc26187590e67) (w 0xe2c1c484bb197a 0xe2c27d87c08717 0x1b04384822706fa 0x92c3c5834d08be)) (q (w 0x1e44096877f0932 0x10041fd87c90c4a 0x1dea096c0d707ea 0x18f427c424b9282) (w 0x1fa44ac86850eea 0xfd41fd812d0496 0x1d42096c0d70802 0x177c2b9877f142e)))) (q (q (q (w 0x35c1fd8389071a 0x1a1431a87750cc2 0xfd41fd8bdd08ae 0x130c3ac80d70802) (w 0x1a3409684fb197a 0x4b646380d70c52 0x3332125c1cb1929 0x1a8a096c8c7025a)) (q (w 0x32bc3ba437d8b06 0x2b9413687628717 0xa742f7426d892e 0x19fc3e4445f88ba) (w 0x35c1fa83fb0802 0x1dfc313837c8933 0x18c43eb8a111676 0xe2424c87770c7a))) (q (q (w 0x100407c87c90ea2 0xe3406b83f507f6 0xfec200812d0716 0x25ba07cc0d707ea) (w 0x8841a5437d8b46 0x1d44241889c8713 0x2ea4657877506fa 0x10041fa83fb025a)) (q (w 0x27fa1c5c0f901ae 0x1d441ca838b0be6 0x3e45d4848306fa 0x10040968caf0eea) (w 0x3e606b83fb07ea 0x4b622b8a151915 0x120c24a8a6b1829 0x17d42f98c7a86fb)))))) (q (q (q (q (q (w 0xe362d18a7e8717 0x3e21c5c38b0ca9 0x4c1ccc3990012 0x242a1fdc46917be) (w 0xef4393440180de 0xc8c5c244698b06 0x25344e184948933 0x15442b744f9938a)) (q (w 0x89c355456f844e 0x2cc21c80aa8c4b 0x149c5d2443983e6 0x89c1d5856a8d57) (w 0x140c22389c88ad7 0x113e034844e8ef7 0x27a2029c0530d45 0x191a351c62f078a))) (q (q (w 0x26641bd47918aa2 0x5fe26f817e8fab 0x19723fcc31b12e9 0x9e2408c3250b56) (w 0x84c3c8427983b6 0x146628c8ba48f23 0x11aa418c4c709c5 0x10d423d446b8a0a)) (q (w 0xa7c1dd800888f7 0xfcc21b8468853f 0x2e02234cc9f0ae6 0x22722a2c545127e) (w 0x13bc4b648638b46 0x3c40ab486987ee 0x21ce5818b5e90db 0x18f44a189830c61)))) (q (q (q (w 0x25b616c86309217 0x1e5c2ae85f91139 0x270e31e86310fba 0x26443de85f303f9) (w 0x242a0fec5a30bd2 0x1a1445149c98a1a 0x1d0c321877093d3 0x190e39d87350dfa)) (q (w 0x2f5c09581291979 0x2b2c3d0874e93ef 0x27fe5258cc68e9f 0x25b631e85a312d9) (w 0x283e4f48305112d 0x256450bc631112d 0x30845fa4a3b8f06 0x2b543a5856c94d7))) (q (q (w 0x29fe11988968e97 0x28ee4f4863d1475 0x2262545c4830ff5 0x2a661d283bf16da) (w 0x233444c87db05b1 0x1f5c5088a9918e2 0x225c44f85a30986 0x120c08542d993d2)) (q (w 0x2986530853c95df 0x7543d2845d149d 0x1f8c2aa87d68f4b 0x293e15a89748aab) (w 0x2a42581c67f1141 0x89455546718ce2 0x2a462fe8a2b021a 0x285a555c29d1835))))) (q (q (q (q (w 0x1f5c50bc9e90c7a 0x227c02d8899028a 0x2294282868b0c6e 0xbcc40981111606) (w 0x153c209405b9142 0x115c3cb88910aba 0x8cc4ae87dd1132 0x27a431e85a30c62)) (q (w 0x2d7634588a08c6f 0x224454c858307c5 0x226422284571422 0x8cc4ae87d7071e) (w 0x227c2d186310c6e 0x22844f4863d16ba 0x16c4498b03114a 0x2c4c4f44637912e))) (q (q (w 0x22445608abe9533 0x2242589c3a5077e 0x120430c8a9f0826 0x273c5258b130962) (w 0x13ec44b8a990fba 0x16c44986370c52 0x27a458188a50c7a 0x16e45082f31026)) (q (w 0x16c42d78737180d 0x25643f686550cb2 0x1e9c3cf87a31596 0x2cec56647378c7a) (w 0x27a444d888d0e6e 0x142402d8899044e 0x2c0c452863709fe 0x1d3c3f5405b9142)))) (q (q (q (w 0x225a31bc6690fe2 0xb64362405b80b6 0xc3432a85e505b3 0x223427d84ff0a12) (w 0x18f431b8353069a 0x27a453f889f13d2 0x29fa362c89f044e 0x227c36288930a0a)) (q (w 0x229402d88a113d2 0x1b16450868b1606 0x1594362868b0fb5 0x1b1658188a51142) (w 0x173c2d18ac10ab9 0x226c44687030f6e 0x224444b89e9009e 0x1e643ef86308b9f))) (q (q (w 0x27a444b863d0b9e 0x19944ae45cf8b8a 0x285438b47378c7a 0x173c2fd873705c6) (w 0x168c44884570b8e 0x25722e7c9e9112e 0x168c31e85cf09fe 0x224422b89e9112e)) (q (w 0x1a2c44f8b03114a 0x18e22e7c8a10d8a 0x30e31380c30c0a 0x22444f4812d112d) (w 0x1a2c44f80c30b06 0x16c36288990b7a 0x1d7a39bc3a51142 0x186418284fb0a0a))))))))) (q (q (q (q (q (q (q (q (w 0x173c10f87370afa 0x227c06185831122 0x2c0c45285bd0d16 0x1b1444c88970c4e) (w 0x173e45089e900b6 0x1a92362cacf13d1 0x27a458188a50c7a 0x2642352c8a10d8a)) (q (w 0x1a2c44f863105b2 0x2224465889309f6 0x225c2e786c50d4a 0x27a458188a50c7a) (w 0x31a02dc05b1142 0x31e50889810c86 0x6fa16cc8251281 0x27fc3ee45cf82ea))) (q (q (w 0x190e22b83cf142e 0x2642352c29b0bdd 0x18f422b8a0f0cca 0x2d7444f888d061a) (w 0xd3445089e906a6 0x3222362cb03114a 0x224c32a85050222 0x22444f084c31026)) (q (w 0x18f4446830d0d8a 0x227c02d88a113d2 0x22941a9834d16ba 0x27140c246c59606) (w 0x4d43b58a450fc2 0x224c08889a5128a 0x22444f084c31026 0x13fc51d853d08ae)))) (q (q (q (w 0xd3445089e91136 0x12b4465418586a6 0x27a42e284490a12 0x61436247379142) (w 0x16c5ae889f0e6e 0xb620c2cb03114a 0x204c362c5050222 0x190c40947379126)) (q (w 0x16c6008893098e 0x22945ae889f13d2 0x1cda321c8a11606 0x190c44889e10986) (w 0x27a458188a5030a 0x218a02dc05b1142 0x1a3445041858906 0x25e202dc05b112a))) (q (q (w 0xb9a1fec3fd160a 0x190e2fe848712ea 0x2e9239bc50d13e5 0x1d3e31484c7024a) (w 0xa840f3809904d1 0x12c41d2856684d3 0xf922b3c4810bf2 0x1dc42c475f80e2)) (q (w 0x1f6e1f98bd08f6f 0x14f2409c3910929 0xf52412c509088e 0x14242238667085e) (w 0x21662fc8a9e8ccf 0xf541ee803d0771 0xf561e48b94807b 0x2b5a431c50d1775))))) (q (q (q (q (w 0x22361508add065e 0x394448ca43140d 0x1e0c4e2878d0d5a 0x225e14685dc912b) (w 0x7c400280f110d1 0x2266092899a90d3 0x10ec25b83e10f09 0x10ee236840087c3)) (q (w 0x21fa3bcc0f90ef1 0x39436940d781ae 0x121439146d392fe 0x1e1617b8c5c8e47) (w 0x14ce1f983f70a65 0x21fe0f182ed06f5 0x232a44dc1231551 0x6fa44fc94104f6))) (q (q (w 0x223405948a182e6 0x20c63148830914b 0x1cba3a7c5270e9d 0x7a460f472f83da) (w 0x56023801483d3 0xcc24bfc627193d 0x180c03e433186b6 0x16de2c885b680fb)) (q (w 0x1b4a4f0c62f13ed 0x16443c246d38646 0x1eb62c987ac8f0b 0x152067c2b1019d) (w 0xe9c3bd4055840a 0x13e61ca84f8840b 0x32b23bdc1f31119 0x36c662488d81ce)))) (q (q (q (w 0x11a6313846893d3 0x190a08ec8150239 0x1c1412043838706 0x20ac07088a28483) (w 0x1c1631f86588c87 0x8ea4f9c7d3120d 0x15c448148bd917a 0x4cc40781f90066)) (q (w 0xbe617c8b9e901f 0x10ea4fbc0f5122d 0x2140cc443b810e 0x6661af8999065e) (w 0x85c00f801b0c8d 0x89c6088a35047a 0x6e10985510562 0xb9c251842d0711))) (q (q (w 0x254c4a88b4717f2 0x50a1c4c1110562 0x17a2030c06101be 0xbdc3d645b78b6e) (w 0x9842d48b708c8f 0xbe632c865505f2 0x9ce139827b0ad9 0x14a42b6c1db0f71)) (q (w 0xeac358893c93ff 0x32a2358c483044e 0x328448e493d8562 0x17e438a4a0f9222) (w 0x21b603b886c8e2b 0x1c9a50ac539132d 0x244220dc3e30836 0x1b243994a178402)))))) (q (q (q (q (q (w 0x27ea51dc2e70e3a 0x13ac2744a43993a 0x285449b4a4582ea 0x3d4076877494ff) (w 0x44411388849533 0x2aa658081ac910b 0x2384560c45718d5 0x29fc48185050906)) (q (w 0x308461e4acd9222 0xe044a245ed8bda 0x27ec384839d12a2 0x120c3e68b91035a) (w 0x17b21c0c2130562 0x25341eb854f0ac2 0x1e0c3c384690b8a 0x28e41d283b70bb6))) (q (q (w 0x26043538945186e 0x19842ef848312a2 0x176e2c183cf0a0a 0x39c06a845d0dc5) (w 0x6b450385e30a82 0x176c384875d0f02 0x2b3426783810e82 0x232449481331222)) (q (w 0x1f345f8891d126e 0x120c53f89030a0a 0x44411a43818562 0x14141c0882b0c86) (w 0xac453f89030906 0x26b449b42359146 0xe7410b4235846a 0x133c07f8bb88703)))) (q (q (q (w 0xa7403545db926e 0xb9a035c23d0476 0x1ac37589530bb6 0x39407380d5108e) (w 0x24f4066864301c2 0x8d464b822711c2 0x8f624188a30562 0x8d411e8cbf137d)) (q (w 0x228c3858a7f1206 0x8f63458936846b 0x2ad211ac2351266 0x36c57e85db84a2) (w 0x2694405885f0692 0x4443d2810b0fce 0x160c31c84cf1056 0x120c4438ac111c2))) (q (q (w 0x24cc48e86271326 0x8d41778911047a 0x240c49b89bf0a0a 0x160c189410b94fe) (w 0x70c350423d8c4e 0x31544a9856107e2 0x120c36186c1129a 0xd62189c551044e)) (q (w 0x70c1748697185a 0x89c4a98a1105fe 0x314424b42ff8aa2 0xbfc3ae8c3307e2) (w 0x141427e831300c2 0xec411681110a0e 0xbfe11384831382 0x157c11d85a70b69))))) (q (q (q (q (w 0x30b43d786ff041e 0x18417486a10d3e 0x1e4c5658c550f46 0xadc15a86c10dd6) (w 0x17fc3b9876b0ede 0x154417f894514f2 0x24a4088822d1222 0x29fc48184831192)) (q (w 0x16d217fc10b044e 0x83c2af823b00d6 0x1a7c1748c2d0dfe 0xadc15a8acb0f46) (w 0x251453c87730ede 0x89c46489290d52 0x1d7461986eb05fe 0x15443c985610906))) (q (q (w 0x83c16f406b8216 0x1bec1a689be8477 0x8ee494826f0476 0x266c20284cf11c1) (w 0x89c11d823f00b2 0x24dc17f882b05e2 0x42c4888551046a 0x1ca211dc7930dd6)) (q (w 0x56c15d82b580ee 0x238426782df8f86 0x2c5c610823b0d62 0xbc44c988c901fe) (w 0x15443c98561126e 0x24443ae8b210216 0x120c11a82ff1056 0x1ac15b87aa8477)))) (q (q (q (w 0x120c464823b14f2 0x15443c98561044e 0x28da035c10b1222 0x1dd208dc3b30236) (w 0xbc407a80ed17fe 0x238426782df099e 0x17fc52680ff162e 0x20ac178899300d6)) (q (w 0x46c11a893705fe 0x42c11389110aa2 0x14144df406b8906 0x1ae53f890300d6) (w 0x42e09381210ee9 0x156a08dc1e11135 0x13940bd42358c06 0x12142438bf68477))) (q (q (w 0x2efa16fc49d092e 0x1b1a17fc127098a 0x12c5de84fb1682 0x33454c806d056a) (w 0x2854481815902ba 0x24dc26382f11006 0x2eaa15ac06b11e6 0x240c4df850d1682)) (q (w 0x7344708937142a 0x57c4058bbd00b2 0x217c54c86e90d76 0xad409281270216) (w 0x285417884c71206 0x42e03588f3126e 0x233a15ac2bb04c9 0x202c5de80671682))))))) (q (q (q (q (q (q (w 0x240c08581c503ee 0xc4e49b88e1142a 0x7dc2df8b390ec1 0x240c08581c5137e) (w 0x264c11e891d142a 0xc4c2c2893305e2 0x24dc03588f31062 0x11740fb880a85e3)) (q (w 0xc4c2c2893305e2 0x20c450a89030216 0x42e03588f3126e 0x23c2178c5611159) (w 0xbc47283138d1a 0x23921acc0e11126 0x804449802f0d12 0x13c17843b191e6))) (q (q (w 0x40c34b42f18bf2 0x2e3c10a83b90e76 0x1a3c47785a30ac6 0x2da455f84270082) (w 0x1b2c3a487990286 0x22ac58587670ec6 0x23941d88069072a 0xd641008893005e)) (q (w 0xe7e318839e86b3 0x28ca1d8c505113d 0xaac152442783ee 0xe2c4d78b8e854b) (w 0x13ec1d28c708557 0x29d2272c305025a 0xf0625983c100f2 0xf022adc5c70619)))) (q (q (q (w 0x3c456943c1898a 0x14f420586548ac3 0xab423a8b308817 0x16d62d586a48b0b) (w 0xf720cac1710329 0x43402e406380c6 0xb86170856880bb 0x209a028c43f00a1)) (q (w 0x18ca21fc84301b6 0x5cc55a45e38eda 0x10d400545ed8326 0x2c4055841908ee) (w 0x2bca005c09300da 0x23223bc2bb01da 0xa8414080b10832 0x1bd445e408d848e))) (q (q (w 0x2d8220cc2211596 0x16a321c0e50646 0xcf402d46978c66 0x14b4293896e867b) (w 0x27ac62981068d43 0x1a964a086690862 0x2e22358c35f065d 0x2282371c94b14ca)) (q (w 0x1c2e56e82a71332 0x293a2d2c52b0b49 0x17d453142b7856e 0x1e0c4e28323140e) (w 0x1a2c42d47298a8e 0x1d8634588dc8e83 0x16bc2ce476d899e 0x6c3aa829304b6))))) (q (q (q (q (w 0xac460982270042 0xe94185425b8c7a 0x1814209846911de 0x96c48c8583047a) (w 0x84c520884303de 0xac4490881505e6 0x24cc31e868d11fe 0x19fc540868b0d0a)) (q (w 0x21d212dc7610eda 0x96c486459d80e2 0x47c3bc425b8d16 0x3b415a476f8b3a) (w 0x23ba15ac62305e6 0xad43bc82ff130e 0xbcc02d86e90d16 0x1a3447f42b586aa))) (q (q (w 0x23bc0668c9b0ee7 0x11dc3bc82ff13c6 0x1dd617986e90d16 0x16c3ba83170569) (w 0x57415ac74101fe 0x19fc54080710b3a 0x1db412d86851266 0x1dd63b0868b05e6)) (q (w 0x3b40ac876f0569 0x2a0437487750ef2 0x16c34289330cfe 0x1a2c179876d04b6) (w 0xc9432c42b58ec2 0x143431e8815011e 0x1b7c39b845506aa 0x255c3f489590fe2)))) (q (q (q (w 0x2bac1c389a28edb 0x2d7c2a885cb171a 0x1db45968117121a 0x1fac22589590f42) (w 0x210c4ab87370fd2 0x7bc47f88070e82 0x7140fc81f703c6 0x1a14499863d056a)) (q (w 0x16c311823d1232 0x1a2c49082f304b6 0x96e33f8a810ec2 0x23ca15ac63d14e5) (w 0x27e4579438780d6 0x754066880705b2 0x2bbc40089a510b6 0x44406b82ef0a0a))) (q (q (w 0x1dcc01787378906 0x1a14499867f126a 0x273c586890c8e83 0x1f8c3ee84290d96) (w 0x74432c8a631526 0x210c21f868d11fe 0x18f43a083170676 0x19fc34289351266)) (q (w 0x1a2c413892100b6 0xe043c8442984b6 0x24321c0c2b1035a 0x10fe15880e1035a) (w 0x1bbc465842b0a79 0x2b1424286ff13d6 0x12745f184970636 0x1f8c2d680e10e1a)))))) (q (q (q (q (q (w 0x254c4c08a0d0f12 0x10fc38487110d5a 0x24d431e88c11242 0x23fc34289330cfe) (w 0x10a412d88270d1a 0x10ae070870c8853 0x128c2cb8c811919 0x2fe41908c9b05ce)) (q (w 0x120c1588b610222 0x1d9c35686cb1596 0x3844bc875d12a2 0x10a63458428887f) (w 0xe022cbc64f0ca9 0x28845f1474181c2 0x10643ab47618c96 0x46407487310ca6))) (q (q (w 0x16c407382e7042e 0x841c08345026e 0x120c10982270aa2 0x181420942178562) (w 0x194e2828a8a868b 0xc6c13d8041172d 0x3540738a730642 0x18f42358bdb1002)) (q (w 0x120c28286530d36 0x1cc601788e48d37 0x9f228dc51b1489 0x9d42e5822b04e2) (w 0x1c644a1422b86a6 0x1d7c3bc4271969e 0x9d626287bf077e 0x21b40ab80710ef1)))) (q (q (q (w 0x18b42928ba484fb 0x190c1918a268b97 0xbfc3bc46438c7a 0x1de23abc6e91006) (w 0xac1f2475f93c6 0xbb426287568edb 0x1dce21489308eaf 0x1dd62c083bf0df1)) (q (w 0x110e1dd851d0885 0x27da3c8c10b1055 0xcc474421b8436 0x1e9601988e48f43) (w 0x1eae345867f0bb9 0x95c2ee844113a9 0x14a43dc4441848e 0x1ebe54a84a68bbb))) (q (q (w 0xe9427d84810961 0xa743fb8c388f73 0xd161a288cc8f87 0xc1409687b90a6d) (w 0xf5609583d4825b 0x1c3c3cc885917cd 0x9b23dcc711141a 0x28c2136c5970bea)) (q (w 0x10453347e783ee 0x14143538889128a 0x57c0f6880a8d4f 0x290a3f5c05900ce) (w 0x183a3fbcc6d0bf2 0x10f4234480b8b46 0x25640b2443d8b06 0x136a0b2c5a3129a))))) (q (q (q (q (w 0x80440d48598c32 0x1daa43ac8e711a2 0x13ac004488794be 0x1c541a3489389de) (w 0x282c16687990e22 0xb36109832301ca 0x244c47182011059 0x120c2828c6a868f)) (q (w 0xf7402f82f08e2b 0xbc61ca87490f32 0xf761ca82130fed 0x11fe2ea83c508fd) (w 0x222444f86470cb1 0x28344c087e11282 0x227454f85b10eba 0x141438a8483088e))) (q (q (w 0x10fc03545b18c7a 0x191e41685d58066 0x160c49a853711c5 0x189c31c89130afe) (w 0x23d4241803300d6 0x244a31cc2ef0c46 0xcc03589350a6e 0x18e426788e30906)) (q (w 0x10a38ac68b11ea 0x10b427e82f90bee 0x2d1c4a280db01a2 0x25644a8806112f2) (w 0x1e0456586cb138a 0x120c40a878d0f06 0x10e088803300d6 0x2b7455a84411331)))) (q (q (q (w 0xabc30d82b91946 0x33462c833b15e6 0x1a2c241888b0c4e 0x2bbc43081e70222) (w 0xbbc416868d120a 0x2fc0b6873a8883 0x17dc32089b3076e 0xbe4030810f168e)) (q (w 0x2b2c36589510fc2 0x28340e884fd0a06 0x2a5c4d287670eba 0x323c4068441092e) (w 0x134c57783cf0086 0x20542b2868d120a 0xcc0358483125a 0x1a2c49a86390582))) (q (q (w 0x1c5441688f50222 0x160c34684d28087 0x10e31c87150086 0x2412030c0e107f9) (w 0x23d432380bf8d1a 0x244a087c04300b6 0x23d42c782b1035a 0x1bea0b6c04300b6)) (q (w 0xa643b3864b0832 0xac41098a9f0f72 0x238c1d68c2f1226 0xcc035892d102a) (w 0x10c02d82b10906 0xc3a17cc8f502da 0x11a45b780ff074a 0x1ac34587731772)))))))) (q (q (q (q (q (q (q (w 0x133c2c183cf0906 0x2bec17c89130426 0xcc087816d019a 0x10e021805b11ea) (w 0x4cc3028c2b0479 0x10e021810f05f2 0x1646228af50f61 0x1a2c0f7815f126a)) (q (w 0x35407389751856 0x6b43258299019a 0xb3426388490f72 0xe541098201068e) (w 0x238c021892d102a 0x43e4d589130562 0x244c49a812d1359 0x189c26388310afe))) (q (q (w 0x2414087805b0086 0x10a0b6c8e30d1a 0x2414087805b0412 0x43e0b6882d0d1a) (w 0x27944df85a3102d 0x16c109868b0ee6 0x24146158913005e 0xd14209854f0d1a)) (q (w 0x10c08783cf093e 0x43e27e84888087 0x84c0d68bb11889 0xd601a805a82db) (w 0x2fe41738c91058d 0xac4088871d0e22 0x125401186a6859b 0x25444c089cf1186)))) (q (q (q (w 0x178424187d70fba 0x1c1a17ccc010a0a 0x1ab44db82cb0ab2 0xc8c32c87e30fae) (w 0xfc08e42cb81ca 0xfe15882e505c6 0x3fc0928bcd10a5 0x33448b837502b2)) (q (w 0x16c2fd85f90936 0x158c542855d0416 0xe343ee89cf0f2e 0x19fc19380430e2e) (w 0x23dc34588ff0b46 0x23dc469839505e6 0x25d208ec2f3068a 0x192c14c811301ce))) (q (q (w 0x1ab453882e5035a 0x84c15888151596 0xede0938778861f 0x30f208ec68d0239) (w 0x1ec453d805f185e 0x1ab4325829912ea 0x354073879b0dea 0x20542d1816d0ac6)) (q (w 0x17e10983950562 0x4740b6c68d1039 0x131c25f881c823b 0x14dc47f411d823a) (w 0x47447284830d16 0x23da14cc8f71342 0x1dbc5dc43fd8a6e 0xb2c41d8ab9188e))))) (q (q (q (q (w 0x1674271805b0562 0x214c1fe88d30b06 0x120c313880f0ae2 0x23fc2d1811d11ca) (w 0xbcc14c88f70d16 0x19fc021863d103a 0xba208ec9970d1a 0xa6640a82e5056e)) (q (w 0x2f5a15bc9630ef1 0xc843fc42cb876e 0xb1616283b7902a 0xb2e165812117ad) (w 0xff659584f90e89 0x243446a845709cd 0xc8c392837a8833 0x202a220c7cb062e))) (q (q (w 0x12260fb87f5053a 0x262c42583c909c1 0x202c14e87f50d76 0x110402d84891006) (w 0x14e442d884f08ae 0x6e2244c661093e 0x200c1838779008a 0x78c0928b0f1132)) (q (w 0xc1c553805a860f 0xdec0ac8317019a 0x12240f1874f024a 0x131c34583450c4e) (w 0x122631e811d05e6 0x25043f886ad17dd 0xf540248cb08ab3 0x16c40187790792)))) (q (q (q (w 0xb2c06684fb0ab2 0x49444c8b0f02b2 0x213a024c0d703c6 0x1241eac85b025a) (w 0xd143138349112e 0x198417984c70d16 0x189c1ea4049823a 0x5dc0dc43d5898e)) (q (w 0x22cc56e80a901f2 0xa4c2d1860f15f2 0x201a054c1e3161e 0x116431183070bb6) (w 0xe541ee813900b6 0x226402c874f01ae 0xbcc0928159019a 0x2a421484c703c6))) (q (q (w 0x226458782cb09f6 0x12241ea81e3024a 0x1a2c06b83450092 0x12608e82f3098e) (w 0xf54054c12516b5 0xd1408e8049078a 0x12617984c70d16 0xc3c09cca5b00b5)) (q (w 0x19642148317072a 0x25344ac890b1446 0xd543f887e9138a 0xbcc02489570a1a) (w 0x1b8a024c63d023a 0x12142d587811302 0x271c4ae853d080e 0xb2c06684fb0d42)))))) (q (q (q (q (q (w 0x78c0928b0f02b2 0x35c40a841910aa 0x235422b89090c7a 0xd1408e8049121a) (w 0x12617984c70d16 0xcec4018b1b0ebd 0x6e60f785d101e6 0x14341aa81c914e5)) (q (w 0xc3e33f8042860f 0x1fac42340498092 0x1d1406680e5116a 0x23845a084f907ba) (w 0x24cc02d89110426 0xd1434580490216 0xbcc08e8685098e 0x12434283868093))) (q (q (w 0x10c417887de87ab 0xc1429b81fd0716 0x7f622b85a3072a 0x23ac34588ef11ce) (w 0xc3a178c11d0092 0xbc6178811d1802 0x120c29b441987aa 0x122617c838c8863)) (q (w 0x27f446a8559861e 0x47426784190852 0x156408e441987aa 0x12446888d50852) (w 0x239c4e484408ab3 0xa0c14683a50616 0x16c21e804308d2 0x138c06186050cfe)))) (q (q (q (w 0x10a42ac8583047a 0x12408e86270aca 0x106417882f30d16 0x208c0fe404987aa) (w 0x30e0248827023a 0x12406186851055 0x30e3458049103e 0x8f606a80e7076d)) (q (w 0x16c10985a30b2d 0x20641a282ef103e 0x10c31e80c30852 0x124342882b0cfe) (w 0xa342f0881a851b 0x30c21486851056 0x12433f8043023a 0x10a4244881e851b))) (q (q (w 0x20ac33f80430186 0x47608e80490d0a 0xac434a823d0d5d 0x12dc02d87cb01fe) (w 0xefc177881f0c32 0x206c26183450826 0x208c313828d023a 0x18f406184291032)) (q (w 0x1a14415867f0086 0xef454e40498092 0x4765d9805a8187 0x168c4ac8a5916dd) (w 0x130c42c8412851b 0x2641b381be85e3 0x64c042835c8617 0x2a3437c435d8616))))) (q (q (q (q (w 0x36e06d8ae486cf 0x188c313858316e5 0xfe441e43bd80b6 0x141422b854503a2) (w 0x8143d9886687ab 0x210c0e88b2512c2 0x18f41ea8921121a 0x13d441b42058a0a)) (q (w 0xd4c10243d59576 0x81628283d505b2 0x8121ccc00f0731 0x44431e88150aca) (w 0x13ac1cc42058092 0x239a1eac4ef18ea 0x4c1cc435986b2 0xfe62d189c28733))) (q (q (w 0xfe2029c0530965 0x23dc47f8419872a 0x8244698995087b 0x19fc02186850092) (w 0x10f446942098d1a 0x1cdc24488d4887b 0x10f4102833b1802 0x1a3410483870e62)) (q (w 0x124342867f0086 0x14a102c3bd00b6 0x1a2c1024053996e 0xe6c2488630840b) (w 0x15d413f8a888413 0x2c9c5d7821c877b 0x9fc141857512ce 0x20ec28a833b06f6)))) (q (q (q (w 0x23fc17785a301b6 0x91c31e84830d16 0x10c2b8885306be 0x160c3d2806b0cfe) (w 0x814024813309a6 0x23dc02d8627093e 0x95c1f983e684ff 0xf0c1de87fd0ae6)) (q (w 0xd24565829884af 0x157c1bd839d0f36 0x82c13180cd1402 0x186c2a78b2704ca) (w 0x954304877904ae 0x27bc47d825104a6 0x20ec28a80d70c66 0x9fc47b85a301b6))) (q (q (w 0x19fc021863d0ae2 0x1e9403584830b06 0x189c24f811109a6 0x81431180490266) (w 0x16c34588ff05de 0x265c1fc804284a3 0x130c46983950cfe 0x23fc102825111ca)) (q (w 0x18d410242518d16 0x1a3412888f684af 0x944017804884a3 0x4cc2cd826380b6) (w 0x94429c82050092 0x295c4034265879e 0xe1c26188e084ff 0x19643c286548507))))))) (q (q (q (q (q (w 0x5143eb87811612 0x18f4362835304ae 0x124128830f0a0a 0x19545768668828b) (w 0x18f440a87e10fde 0x2d8c628892a84a3 0x94212bc8151456 0x1d744c08a0d1742)) (q (w 0x5160a2826284a3 0x514141803304c5 0xe620a2c20504ca 0x23da102c4ed09e2) (w 0x80448642638402 0x1c74364814284cb 0x25d45a18a3a8287 0xbbe15888150df6))) (q (q (w 0x234a187c26511b9 0xe221afc8f70402 0x205424186950412 0x1eaa1c4c7cb0642) (w 0x160c31385790512 0x25fc393843712fe 0x2aa425242898b06 0x23dc08880e10906)) (q (w 0xe1c21f82b111ca 0x5141d283bf0d0a 0x2ab4136439d8092 0x239c07084290b46) (w 0xa241df8387073a 0xf3c3428049028a 0xe76327838c8513 0x19fc55685a30086)))) (q (q (q (w 0x51447380e10852 0xef634283870092 0x23dc1c4850f14ed 0x10c31e843f11f6) (w 0x1240a284290cfe 0xef43428387079e 0x9c44294389879e 0x2f7419585270086)) (q (w 0x1a140a28049132a 0x31f41f4427189f6 0x1b1c3c6838f0d96 0x9c407083bd8a7a) (w 0x3fc27d8445086a 0xefc26d84b10e4e 0x1240a286270712 0x9c614486190b06))) (q (q (w 0x29b438880ff18fd 0xe1c07089e505e2 0x84c3428049028a 0x9c43428911028a) (w 0x153c20983888513 0x279438787990abe 0x23dc10984290b46 0x51414483cf0092)) (q (w 0x66c41983bc8513 0xa40138445082a 0x14d409483f50df2 0xdc407f804709f6) (w 0xd1453680530cfe 0x35c1c483bf05e2 0xb0431384290bbe 0x160c1e78049028a))))) (q (q (q (w 0xa2413883f707e6 0x18c421440298d1a 0x28343f184970bea 0x3844f287110d5a) (w 0x1a1401482830092 0x11e0a28213079e 0x14e01484c311ce 0x1240a2843f11ed)) (q (w 0x1a1401482830992 0xa60298047079e 0x2b2c35682c505cd 0x168c32d40478562) (w 0xa450b88e080a7 0x4a60a286850092 0x3840cdc21304d9 0x8040a2426d8b46))) (w 0xc6c1c142718092 0x254c4a7864b092e 0x1b0c36089f5138a 0xa0e07082b10e66))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(5,39881383628527908515178591336019402887),(7,119860593524871),(9,119860593524883),(10,7416280251396549492752),(13,572013784303370293),(16,59380540940341),(20,16711999689),(23,99512312578073),(25,2072663),(26,972885831676108852),(30,812187196989031197201966637124),(31,93694924139366755051175957),(33,139654688727166),(35,1072093856863950729423712567300),(36,16711999512),(37,999917878961578119),(39,13134644785966536564809),(40,126457260597391),(41,37783433377473433627410461),(42,574474001627545014367587459225),(45,1474612),(46,1261048029516038151),(47,4612194983466175635509),(48,47833655189529),(49,12101424440460393521157),(53,16912449623),(62,138001260150965),(68,1085494517682479270),(69,5030592243527534587363922039463952),(70,472945991415284149890908749956),(71,389300641935232441916208542080267184160785),(78,6862963503626974257287),(84,7969961827575153287321),(91,1117003218775326857),(92,572025878461734985),(93,1585336894333083680),(95,139654687866976),(96,56826302716434799616319641),(97,9408879922918737567889),(98,981886983952621719),(99,37726427264749947154098793598728608058268772270146),(100,66498484090639526938181777),(103,13209201878897367883780),(107,1966243),(109,4612235516961058168857),(116,1387164214594281522),(124,80273342496881),(126,534838459760142148136948793476),(128,72845455265533977341075596),(130,1540278906014343187),(131,2271899778577775274351287710793772),(133,138550613057660),(135,1540284404982276118),(141,6789117975588439728263),(142,9187325323304106098740),(148,16711999612),(150,609131789255329249003517517897),(152,7896021713497137275014),(154,129661980063564547953467413),(155,56631627333685),(156,107606942578450010837909556),(159,3025410157021814226952),(161,1400633229484130312),(162,16711999540),(165,4686035998005518450719),(178,15385147569556372815908),(180,11363649242107861958661),(181,72846304000439192561197192),(182,136899398991896),(190,4503234731298638596562915014361230),(191,995397782834733202),(194,4612235519711112781897),(199,837758051981418645),(202,66496823753066854013362316),(204,544751349470919662742692642961),(205,563009333827641364),(214,1387164214124494868),(219,7379269648765816537155),(220,72543519138692680111071385),(225,170430141087763),(227,229256563433501),(242,69823768085953089964859545),(244,8301967182756440096913),(253,8301971678658546483336),(254,4612194983466175832137),(255,1873550777608962080),(256,55530236583961),(258,1139542661952815261),(259,4685981958111276474399),(260,4612235519711112740941),(267,38085775481317438519959605),(268,1771058585455820980232),(269,846776247359053957),(270,11544076420),(276,262474420603587145679784525828),(277,128461577598996836237328431),(278,56630687506439),(279,12819161239),(280,15436464295),(281,4686036006804967432286),(282,1130504673687797908),(283,7674638256168252850309),(284,1013428126947205273),(285,1004404982089482395),(286,4612163433526550913045),(288,63477857651019558785384092990754291743),(290,37480611392548597035008028),(293,10330613559580342558742),(295,15237474523479968129046),(296,103065612158153942580805710),(297,102266259734690),(299,1842190519443390489),(301,136899466231880),(302,37480611401557445557133340),(303,1878069767647412269),(305,1008859097988505625),(306,1080925488119455769),(307,1351821),(308,62871669742819338093822097),(310,563012082606710809),(312,136904700633161),(313,1612345296145604655),(314,594281042256102087718092349572),(316,8191345248066774179987),(318,4868313155727798286914064020045970),(319,8855337954478413062225),(320,7047444454062500708488),(321,37782842901492699668594692),(322,3800484190580187103254),(325,38387564232372776082063408),(326,126037305911877121382162533),(327,42374213577184149730500987348122329238),(330,1783483730447704081),(332,11437458741348236705796),(335,8043748802220925706402),(337,132503634845858),(338,1085469776657268881),(340,29319919442340773223342088),(341,563009333962252361),(345,1387141674538803220),(346,4686035998008270110752),(347,4868313159959924112791602803646596),(351,34155954870293305093668937),(353,1148522919883980959),(357,594281042514392541241344729220),(358,8681183309035657821821792917069844),(359,846777897163456660),(364,4686035996358532907030),(366,369339154808995848),(367,12544263394568848965638),(368,13208364209366475726871),(375,2150116174764192676932253946888196),(378,42207370364352980009606852471403217022),(380,14056991010046415216727),(381,13577366650332836921392),(382,454911396489535496),(383,7933005276386017091719),(384,1270082716897075218),(385,15385413319319393968196),(386,4612194980717128302665),(387,572024229395161117),(388,10939588632),(389,77077212143019243320066193),(390,309519165997544756919495245870),(391,1080973869248323609),(392,9076897086833086128283),(393,15101247574),(403,1878069771674361924),(404,1819512526996881452),(405,1148538315999994054),(407,103915527094429),(408,1139513522008613011),(409,851279847053607069),(410,139100771778741),(411,626464157218677831915835392145),(414,16980090932),(415,572025879736934501),(417,229256563556412),(419,1144024266716463157),(421,17614218290707897049534109230584676396),(424,77078097884011393944461510),(428,117653516132377),(430,347124904149781452896249896242654462771345),(431,1008916274136653849),(432,140200551743650),(434,1823994134646661126),(435,70125999554385140944257157),(444,12101573072442572193799),(446,463918595744276548),(448,56631627259924),(450,30225949719762040749342724),(453,1711436585126109257),(454,1711437685778686053),(457,186923754921989),(460,131956026753228),(462,314474553079800151933096067092),(463,7708117872316525064977781128470532),(464,7969916788280344584325),(465,13691822212),(470,391858252457328647),(472,14093884498192760496175),(474,12027664488512367419398),(475,37782842847449505079640068),(476,12027736550504854511622),(480,549710364621833915466157047953),(483,8191327264457945768071),(485,68010194889103605864071327),(486,262463237744553761984097738756),(490,1080987620459790493),(491,3481969),(493,314470925933248783541657018376),(494,55530236583956),(496,609136927743874817037295599753),(504,15053020595190753755202),(506,923326993851793540),(509,8855450585157538005193),(510,3726679192189922476049),(511,563012082741321781),(512,62871558931741709610090631),(513,1585320400517718047),(514,56631627538505),(517,114860939934234693262360653),(519,1040455223679312073),(524,572025879736918089),(525,8560284664480096919750),(527,13221601412),(530,69824827244575),(531,7969898764532966408337),(532,16711024712),(533,68723503702041),(536,563012082606989385),(537,124825649582289029129879566),(540,7637744766371566289032),(541,61964864567030738534408327),(545,71939388270291888180371598),(551,1333122119449739289),(552,65804250032558405567460275649654571066),(559,1657386792527863825),(561,1117025213370474697),(563,8892371093253319286929),(565,4686035998007800332320),(571,1121499673456222355),(573,8855446084306689687696),(574,1080987069898621072),(575,8892375605649576943782),(580,4686036006804833181783),(585,34156139337734041719144480),(588,562995036955230237),(592,56826647007791321735487001621160362056),(596,4685909895567288565780),(597,22079373332),(598,210562987049040),(601,999917878962077846),(604,1013428127551529110),(619,2941239),(621,8523368657784919367830),(622,15495814512753716641818),(624,5152341173534668555024111376777366),(626,606655909176758488453719269449),(627,572025878663004191),(633,138553499295900),(636,229254952984612),(645,5387052824447937077321),(651,202863116861448),(652,9076811514592278274198),(653,9224385467181551575197),(665,1144037465621446861),(667,563012082606948425),(681,1013428127148531847),(682,1715931938080210966),(683,208915598770267),(685,2576175538829833561149506041954362),(688,65287897924442826694860933),(691,886439425257565840973453123667),(693,463918595274326038),(694,67103463518287554891948182),(695,486445391383232548),(696,69827377684511),(699,9076770979995400183955),(701,1603338098971279413),(706,8892235955024707068039),(716,138554573168812),(718,65289410679057909711839367),(719,188022998622239),(722,1148554259388358860),(726,170432825565231),(728,314474553042879642190865948745),(729,277331515939669825596911108140),(730,1657393389933035565),(731,61147003104704680988952183158996320300),(732,311994441502579288907440308268),(733,279808000370424893023302664236),(741,1148538315999994006),(743,67103463518288104782012558),(744,972877035851686024),(745,9408924972109151125670),(746,53332152852505),(750,77077101530108795473338518),(752,4686036006804564664340),(753,515040184766146011380633968776),(754,4686036006805302992976),(755,38388006967750141495722032),(757,13577366650333441073200),(758,31572978448508140351893715658757775500),(767,1860038328989302806),(774,15976492714780099649589),(783,7707625171273862973942380303433774),(784,1535786853339668500),(786,170431214952470),(792,1711436586065731685),(795,4686022494356817559590),(801,69827377405981),(802,1720444882952609823),(804,1139531116677685405),(805,1387177408264028205),(806,8523395679932775022793),(809,572010484828733460),(817,136351925542928),(819,945885326617261416823638270020),(822,53332152672285),(824,4169401049956535705620),(841,1751936540138848260),(843,103915527094324),(844,66195625320336024197562508),(845,314474552821496187609552429088),(846,16980574422),(847,1823994134176776196),(849,8523409190731657134287),(850,34894767858756870265132534910787480476180216758316),(852,463922444504735766),(853,9076784491345179041942),(854,3547445),(856,860291443549528221),(859,3350797),(860,1769972931565568044),(861,65288783476248604302254213),(862,841883855432492677154583289876),(863,1585329197751713865),(866,4686035998007800348697),(868,3514649),(869,3547417),(870,6287809446716622969688732872097796),(873,8389042205),(874,11879620740),(877,3514653),(878,3547421),(879,3547423),(882,3318049),(883,3350817),(884,65289410679069454651039877),(887,122408425186410819356295234),(888,3481897),(889,16644972668),(890,3547433),(891,196819494412358),(892,8560262142083443769477),(893,1783483730447679532),(894,14499618272979467206722),(895,1819512527466643500),(896,1842030525603495980),(897,14942340130748496445506),(898,208915598630972),(901,549698878387692532640177594510),(902,68723503702036),(905,1333105625097617433),(908,3137847),(911,38388006967746292265304095),(912,1720444884026662943),(913,1878069770399211546),(916,4612122911575264985117),(917,1117015317564457119),(918,1535784102480298022),(919,8117414155484079988869),(921,1261048031395127318),(922,3252551),(926,218259904036963),(927,3318087),(928,56631627259929),(929,119688342092277903713206338),(931,1612349146651205670),(932,3481929),(933,279807698139001512914401411097),(934,314470925933311835585707646984),(935,1121516718168203417),(936,80273342496868),(937,14610298737421724516418),(938,572024229797994543),(939,8855405539813536039065),(940,900800198816596040),(941,1585381974309847072),(944,563017027187785773),(946,13422338053),(948,463926292795432982),(950,65289669010057028514914437),(951,4868313155728683744143699696869508),(952,14093884496544566927454),(953,16107044936),(954,72846304000439192561197189),(955,1143994578694602878),(956,131951194325124),(957,66497450955877259135819916),(958,12618036865013211799574),(959,1035908187637710950),(962,4021673968383801278492),(964,3514721),(965,684627416702812184),(967,1008886589873487968),(968,138550612819992),(970,65289669023569476798521479),(971,3449189),(972,3481957),(974,4685981958111276752969),(976,139103657705574),(977,3481959),(980,60755311558114304230326407),(982,33854018585804027250196524),(983,3579091736498079531030),(985,2271904730338006202848682145497134),(986,8892371098750474723463),(987,7785431311701242953865),(991,1040449724912705683),(992,11474446833129337110566),(993,4169450593400995913745),(995,38388006967750141026107440),(996,136354073264332),(997,563012082606768181),(998,423386199231971335),(999,210560637878294),(1000,38388006967750141026050065),(1001,4686036006804833099807),(1002,56826302716434799616327839),(1004,3137895),(1005,1144037465621373086),(1010,1860056472676524126),(1011,7674534665130284777605),(1017,136899399122968),(1021,436900846404632596),(1022,9076843046387410083975),(1024,3579091736498884837398),(1025,65289927187903518518485139),(1026,12987079847173117632585),(1031,725163661169786967),(1032,1711436585461194781),(1033,186922480279625),(1034,67),(1042,1585336894332985417),(1048,1121523864993964185),(1050,4612235513112767832124),(1052,65288783381671362860032133),(1056,13577312604388260708369),(1062,968358042658701342),(1064,1144031963700273247),(1073,1585336894332592153),(1074,968389929234120836),(1075,4686022494356415168544),(1076,8301958157964865118341),(1077,75264118746180302954217619),(1078,65289410570969868984828037),(1079,563012082606710813),(1080,1540300897656692758),(1081,4686022494356817879102),(1082,963880281621315637),(1084,61964864639088881522802824),(1085,136351858229301),(1086,14094316844858177626215),(1087,7010609524257190043801),(1088,22818234455),(1090,463918593931943956),(1091,188574633771068),(1094,369335305175973893),(1095,120958427046041),(1096,12545173111796631052308),(1097,1013431426018943109),(1098,194067829268509),(1100,7969961814928152273032),(1106,4462645144827109580117484097339528),(1108,1878069771338817572),(1110,3911083585281550499844),(1112,186921540362265),(1113,7969822189595405721735),(1116,1589840493758890006),(1117,314473646385412919117069566022),(1119,13208377720165357969481),(1121,188022797295635),(1123,136349240836228),(1125,1720444885033402462),(1133,65288783381669163635449991),(1142,4685936921012739555336),(1150,34155733401243940500439048),(1157,4686036006804833157151),(1163,846776246755074196),(1169,14093884496543895789647),(1171,1261021641035636744),(1175,1842008534095642628),(1183,2892057),(1184,1720444885033271358),(1185,1720444885033271327),(1186,188022797295638),(1187,14021056788619625865289),(1188,563012082606874660),(1189,1720444882952806462),(1190,3416421),(1191,169328817643545),(1192,3383639),(1193,3383607),(1194,88521223381022),(1195,1720444885033295903),(1196,3416445),(1197,4612172460518827065376),(1199,4686036004055785652256),(1200,37783433323428041827393568),(1202,421971238626495623837598853285389619216388),(1204,67103020796430335752749201),(1205,14093884498193834369086),(1206,4686036006805437210725),(1208,13134644792563942072388),(1209,1477224663142137881),(1210,32038969451238373051219972),(1211,1724926490199891999),(1212,22817726484),(1213,9408839395470833500310),(1214,9408812373322977501337),(1216,3383679),(1217,3137917),(1218,4686036011752165457980),(1220,56826191963905616159858828),(1222,1535771458297954312),(1223,8523538463),(1224,4612235519711716933712),(1225,16443154556),(1226,138555176222816),(1228,105014904504479),(1230,1121515614495309896),(1231,119307280056392),(1233,196819494387782),(1234,51682885156884),(1235,136350247157790),(1236,2531613),(1238,16711139452),(1239,3121509),(1240,88520954478622),(1241,30830486416546749686530052),(1242,3137889),(1243,1860053722890649650),(1244,3449141),(1245,64987179143083960426365063),(1246,16980574334),(1247,1032316),(1250,3416405),(1251,436900846405025812),(1253,148568824826192081376132628492),(1254,3579091736498885148704),(1255,3449173),(1256,24785488329527494355091468),(1257,115465033918161135642271766),(1258,62870636653085369849487502),(1259,8191327264457543041159),(1260,1112492474403037332),(1261,9371914347487110922366),(1262,12986944727088527310875),(1263,1008905282778824725),(1264,69823657410009289765150852),(1266,169328347742233),(1267,1724940787072729168),(1268,391830761713639446),(1269,262470492037476332793191841836),(1270,16980549684),(1272,7933005284632488460420),(1273,69517920663847982445813791),(1274,3416373),(1275,846776246755074181),(1278,119307279974472),(1279,77077101530108245583274134),(1281,436893148883714068),(1282,1878069772278227021),(1283,186922480082973),(1284,227056533954630),(1286,3514709),(1287,9298194910891219525652),(1288,3383655),(1289,169331569164341),(1292,314470321470415540720478142508),(1293,1927609364018274324),(1294,7969822193993922060423),(1295,3121495),(1297,25502392427),(1298,37782510954693659118010390),(1300,1117016417612955807),(1302,65289410566464070132859025),(1303,572025877656207380),(1306,169328817643556),(1308,210015244501051),(1310,65288783381671362859958405),(1311,229256563826765),(1315,38388006967746292936794137),(1316,14093884498193834369118),(1317,3449161),(1320,37782732315622544505274406),(1321,4686022485557972975654),(1322,422001312835929896857198038918993977425926),(1326,15385431335370928988228),(1327,229256563998780),(1328,4612235510914549940284),(1329,4612235510913610252320),(1332,55616491367525793297211525),(1333,262472608284899501994368229380),(1335,170434436251698),(1336,170428463489062),(1337,4686022487209387999264),(1340,3468379744108309430294),(1341,1333121018596032550),(1342,563012082606874677),(1344,139654687866992),(1345,4686035998005317124127),(1347,11678310534),(1349,436900846740176916),(1351,188022797295686),(1352,45631880241159),(1355,369312763308326932),(1357,34156213174254881468710950),(1360,193528073035808),(1361,1657386792661942317),(1362,1787965337157812228),(1363,563017027657572372),(1365,1333127614658977809),(1367,572010484829044756),(1368,22817431572),(1369,2576175538829649066685521377902640),(1370,57430913245237297223557265),(1371,77077212197062438848536726),(1372,65289410679057909577621637),(1374,1387137825643855877),(1377,1603336999258267693),(1379,61147003104704680988997221355635703874),(1380,238047488950280),(1381,3547447),(1384,463918595274096660),(1386,12101573072442572193817),(1388,2548009),(1389,38388006967746293204910118),(1390,102266460979345),(1391,604180027954741832651149353093),(1392,2576128491667288936085707345477676),(1393,1720444885033213983),(1394,563017030879035412),(1395,226507784814612),(1396,14647034586384019038212),(1397,4612235513113841344541),(1399,53332152672281),(1400,1878091762712281189),(1401,1121499673456427156),(1403,1387137825643986969),(1404,900799097895395409),(1407,1396185706023608345),(1411,67102393472023290916814995),(1415,7969822190145161576581),(1416,1535756613347213337),(1418,2150175607069896720337864199553028),(1420,75564874335441879278280861),(1421,846777897163235461),(1422,4219236426773901261026380756336772),(1423,136347831378029),(1424,22818234450),(1425,56630687875097),(1426,436899197472735254),(1428,572025877991751711),(1429,1477234008990973969),(1431,67102393539577835217404049),(1433,9408965512753543889007),(1434,102762605831893550935097348),(1435,1035913683047718933),(1437,1612358493171146853),(1438,1080973871395962929),(1439,1720444885033402430),(1440,138551887888453),(1441,1787965337627713540),(1442,846777896827879487),(1443,1540278906820018201),(1444,307042076661112988414421516332),(1445,1720444883154198590),(1446,123314603042287727034376258),(1448,1860055372158091323),(1449,14020097521898996146236),(1450,13577312605488041173069),(1451,1130522268155822230),(1452,114852565035825549130694684),(1455,196819964190821),(1458,73751743860435318383739014),(1459,62871559003799854209179781),(1461,1116979029519540358),(1463,1878069771674361892),(1466,62871706577752443885592712),(1467,3023129),(1468,1585329197751574560),(1469,72845344589573134576918664),(1470,85768618287125),(1471,56826302738945650591973523),(1473,7932996253789706584092),(1475,436896998113927197),(1477,208915598377019),(1478,208915598368797),(1480,1842008535035191302),(1481,16644972670),(1484,1333121018260299781),(1485,7969822189595405762708),(1486,972895723387936791),(1488,210015244632123),(1489,534855084371945943980223701127),(1491,544758906216522944908151144581),(1494,614081131044552415654418989201),(1495,1121499673456427141),(1498,68010268680581851062206621),(1499,1139547059999326365),(1504,1878068121400131637),(1506,12550709380),(1507,74357461301979076927676551),(1508,3023159),(1509,968373436022988947),(1511,65289669010057028514816133),(1513,999917878962077875),(1514,56825417196149820615712908),(1515,69823657410009289765077124),(1516,13577312605487772540976),(1520,1711436586065240093),(1522,5030592243527534587363922174705809),(1524,1261061223655571473),(1525,12987016787982039621649),(1526,2941237),(1527,169331569106964),(1529,7969898762884168753285),(1530,119687567288493311217205314),(1532,1396163717401845785),(1533,64986551926768805078007944),(1534,2251609936497299083896645445173292),(1536,572025878663061577),(1537,170977279655944),(1538,170431215026229),(1541,67103020796430335752716433),(1542,65289927187891973176590483),(1543,1612356293946564646),(1544,1337638915230441525),(1545,572013784303312944),(1548,62871559003799853940744334),(1550,22817726532),(1552,1787976885251268612),(1553,1603338098971320373),(1554,8191327264457341788313),(1555,1112492474403037348),(1556,32644723813279780942675988),(1559,1787965339506745350),(1560,17614360247762339142214889415664353284),(1562,115465033918169381509677135),(1565,6287861445940965769256792995545094),(1566,1783487581959700529),(1567,196819964190790),(1568,12027628456416746201094),(1569,1585320400517308433),(1570,13134644792563807584292),(1571,8264848494286016135264),(1572,1261061227816362001),(1573,65288783381671362860073107),(1574,17614238560735380225211535125561524228),(1575,13577312601638340788271),(1576,1842008533156143110),(1577,14093884496544566591535),(1579,136349912072213),(1581,1116979575516307485),(1583,139650795937950),(1584,1116980129031184516),(1585,1117016417478754461),(1586,56630687899673),(1587,1148554259388268703),(1588,74961075454363176883257360),(1591,136904633729126),(1592,1103503968993730758),(1593,1612350795918622767),(1594,1013431426018943123),(1595,14093884496541143916583),(1596,235303877951596),(1600,10330604557878645956628),(1601,9150301219222755262596),(1602,1531393202123612180),(1603,9371662145907978174590),(1606,38085074311364760010285086),(1607,1585329197751148561),(1609,16710926432),(1610,1261037034869563414),(1612,1144000075715223573),(1613,572010484828651540),(1616,572013784303312916),(1618,1396172513494843414),(1621,136350046085207),(1625,71939609662750368669941926),(1626,1116962533488893972),(1628,69823657410009292181127279),(1629,194065949990917),(1630,609133602681357510002217107588),(1631,4685981958111478079561),(1632,37783470270965980770877486),(1633,7707625168553632251807081982967837),(1636,22817177619)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755172 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x323a136c26d0851 0x2352144cbe9127e 0xa4024814504da 0x844588849c84db) (w 0xb7a162c0e10eca 0x1c5c52989c50a12 0xbbc4ba85ad06a6 0xb141418103021a)) (q (w 0xc8418d82711212 0x18f413680e10856 0x4a415888150086 0x19fc0248029028a) (w 0xa4346835e8087 0x1a62014c1450092 0x10c014404983be 0x1f5c22980c68053))) (q (q (w 0x16fc2d186311322 0x18f4491863d0aa2 0x31e15282368087 0x2922094c33b00b5) (w 0xd6c58c4145895a 0x32f211bc33b0572 0x494039807910d6 0x18a401488b31132)) (q (w 0x10c4c1838c84db 0x1124281853c8087 0xa0e0928b9a84e3 0x2dd2152c3a90865) (w 0x302a162c1f3055a 0xeec05442f18a62 0xcee39189ea8153 0x2e8a1a2c3931685)))) (q (q (q (w 0x38435e435b8776 0x3ce079805a86bf 0x29aa15dc2bb00b5 0x25e4409877d0046) (w 0x1e044e28951183a 0x16a011c4830f06 0x6cc0cc42ed85da 0x6664cc82a713aa)) (q (w 0x16a168c2d100b5 0xb4c02d42d585aa 0xcb6196805a85a7 0x16a19cc33900b5) (w 0xb3c02d42d785ae 0xe0e4c4805a859f 0x16a07dc2c101f5 0x3bc02d40f781ee))) (q (q (w 0x3b6076805a81df 0x16a07ac0f500b5 0x264c02d42b98572 0xe262e8805a870f) (w 0x16a199c33300b5 0x2b7c02d43939636 0xef652e805a8777 0x16a098c13100b5)) (q (w 0x1ba402d402f805e 0xfa6579805a87cf 0x16a1f9cbaf00b5 0x2f2c02d43f796ca) (w 0x104e401805a87f3 0x16a219c6bb00b5 0x309c02d443597e6 0x10f6447805a886f))))) (q (q (q (q (w 0x16a160c2c113bd 0x276402d443f96fe 0xcd619a805a8883 0x16a234c91700b5) (w 0x1f402d44919062 0x12b643f805a80fb 0x16a085c10b00b5 0x27dc02d4235846a)) (q (w 0x134e3ab805a8993 0x16a271c79100b5 0x86c02d44eb8bc6 0x11de23b805a8437) (w 0x16a0dcc1b900b5 0xc0c02d428d851a 0xd761ae805a8607 0x24e202dc23700b5))) (q (q (w 0x13b647882379956 0xac417385ad0799 0x125c2fc8568879b 0x50e0a182e689eb) (w 0xf3206ec0dd1579 0x8441068a71069a 0x254c378844f079b 0xfea227c7090e1e)) (q (w 0x2bc416743fb88c2 0x145418b81648a2b 0xe6c19341658b46 0x168c4ac855713d6) (w 0x25645a9890e864f 0xb9a1cdc9410fd2 0x9a434b45159806 0x111422e8c6884d3)))) (q (q (q (w 0x3cc0b2890e8a4f 0xefc5e782748a63 0x14d633089be84eb 0x73414e84930b46) (w 0x15162978c248927 0x124c27d84c90595 0xbc414854510ba 0x19741058213062e)) (q (w 0x17bc3de89591152 0x127c44185350b46 0x124e1df829d0bbe 0x175c659822f0ce9) (w 0x18bc25886150966 0xc2c199422f877e 0x1f943c0430b86ba 0xd760fc84348667))) (q (q (w 0xb52035c03300d5 0xd2a16ac6010c22 0xa6c14b8637140a 0x30fc55982270f3e) (w 0x143c28885bf0c7a 0x27d44e28c848963 0xb9c0d18a708a9f 0x49406242e78562)) (q (w 0x55a062c3110976 0xc4603884c5024e 0x3ae07880eb07e9 0xa8615081f706f5) (w 0x1c6c31b87a3181d 0xaae2d182aa8ab3 0x26d4390455d8086 0x1a14478455f8a7a)))))) (q (q (q (q (q (w 0x23ac2ae88e68ac7 0x239401488e91156 0x23d434588ef0626 0x158c47988f10cfe) (w 0x89c2ac8c048627 0x157615d82d28ab3 0x2aca1acc3590851 0x246c4048937053a)) (q (w 0x313a2b1c92511e2 0x14144e94569852e 0x19122b9c98112a2 0x3dc0ce45758a1a) (w 0xe443245798106 0x127c1d283b90976 0x55201cc62f0aca 0xfa1dcc06d024e))) (q (q (w 0x108c14f403f81c2 0x30bc16f429f87be 0x17d443e856687bf 0xf344f244bb8b7e) (w 0x15fe01489068acf 0x160e46f8201121d 0x30622c7c4bb092d 0x27f44eb459783ee)) (q (w 0x166e093849f11be 0x254c4c08c7714e1 0x300403545ab86a6 0x175e22e8c428ba3) (w 0x19a22edc79d133d 0x78460545e393ce 0x18061aa82408bef 0x1a2c43985bf11fd)))) (q (q (q (w 0x18f4480802911f2 0x2402304c35511ee 0x214c304810b0d0a 0x182607a82ed0506) (w 0x183e482867f1201 0x131c48046098c12 0x243a304c3130c12 0xb9414c85fb15d6)) (q (w 0x1c5a14cc925002e 0x18f41aa829914be 0x1a3449c885d108a 0x1a0c1c98129062e) (w 0x57c085828301fe 0x7e434484c102b2 0xc4c17680f50c12 0x104c34787788533))) (q (q (w 0x17ee17681f90982 0x18264f6833d05a5 0x131c23b83750825 0xa642fd878f1202) (w 0x1f4214cc31305da 0x1b402587ff09f6 0x49c17f815d11a6 0x25641c688f68bf7)) (q (w 0x26c41aa896b0fd2 0x241447f85bf0bf6 0x265433f88f90d16 0xbb401484c70d0a) (w 0xd6e1d1835a8bf7 0x105c1f243a38006 0xdd41684417883a 0x107630e860705da))))) (q (q (q (q (w 0x1816302861b05a5 0x1864302814f096d 0x18bc1e4857d00ae 0x17ec48043c9824e) (w 0x24c22bec2990626 0xd541cd85fb8d1e 0x1a3418b885d1272 0x16fc1e4891a8737)) (q (w 0xa7422d828b0b7a 0xd5434788df1262 0x1a34404885d1272 0xe6c022806d143a) (w 0x12c27d85210a3e 0xbfc085812702ba 0xbb40fc86890982 0xa2e18982990afa))) (q (q (w 0xa6617686810371 0x11a2184c30910ed 0x86a1cdc0f30252 0xdbc0e0421b8672) (w 0x9fa1b7c0930016 0x78c5fd427f95f2 0x216c18389348793 0x7dc1b7445b9086)) (q (w 0x3b415d860886df 0x254046451f85da 0xc036800b06d2 0x1a1c269400b83ee) (w 0xe541de81fe811b 0x135c4d1409588b2 0x104c46341ff85d6 0x15721b4c4c505fe)))) (q (q (q (w 0x116453144d781da 0xf24039880903a6 0x15f64ab885c8abb 0x15f2308c4c50506) (w 0x260430888df0aba 0x4a442286590fae 0x18f407a82ed062e 0xc0c3f489568afb)) (q (w 0xc940474303872a 0x202432c845506aa 0x1b7c4ac87890a86 0x7140fb884501fe) (w 0x56c3f887e90fde 0x27f430884350712 0x2174286830311be 0x18f42be83930792))) (q (q (w 0xa2c18982ed102a 0x3132047c0f5124a 0x8940b181670122 0xbac0d481ab0a86) (w 0x1fbc56586df0f12 0x89c0ff40918fe2 0x11741f287b3074a 0x58e222844b08aa)) (q (w 0x17cc0b188b90a85 0x244390866b1696 0x7dc42280ff1012 0x2341c4815b038a) (w 0xabc4928815098a 0x21741aa850d0c12 0xa82046c2ed0792 0xaa2048c1f70502))))))) (q (q (q (q (q (q (w 0x24440481cd00ce 0x143404688df072a 0x99c1e4826b10ba 0xfdc264839304a6) (w 0x42c1c3833d066a 0x5c07a821b011e 0xa2c18982ed0006 0x27c425b408d9106)) (q (w 0x49c44188df13fa 0x1164501408f918e 0x18741684091872a 0x74c048808f0c0e) (w 0xb3c42280cd01da 0xa2c176839b086e 0x18bc11841638626 0xe8c05084e11376))) (q (q (w 0x166c4f888990fb6 0x49c04888df13fa 0x3b442288c703a6 0x14e417680cd01e6) (w 0x202418988830516 0x24e4046821d048e 0x49c4634091921e 0x2544fe41678242)) (q (w 0x217428681cd02b6 0xa2c17680910792 0x20240b1831302ce 0x2464878939011a) (w 0x12d204ac39507f9 0xbb422082830476 0x6a40f1818e8353 0x7bc463848f07f2)))) (q (q (q (w 0x237c4fe836900e2 0x8741248091012a 0x59c17681630416 0x243c1898939011a) (w 0x2caa048c8090516 0x78c1b488df072a 0x2604525895710ba 0x18f432c87d70fba)) (q (w 0x24418b833d0216 0x24e404682ed1012 0x246145890f0626 0x7044f584fb1471) (w 0x2643338aeb009e 0x17e424287971332 0x1f7442e87450fd2 0x19641818343106a))) (q (q (w 0x42c422826b0c7a 0xcf409483390d2e 0x24941768815062e 0x13e1ca81f71106) (w 0x2ad415683350d21 0x58e17689990182 0x4e64e787970271 0x2c40768093118d)) (q (w 0x11141ec80590792 0x220c48d803d0072 0x7dc1b488df02ce 0x2a8201cc31305da) (w 0x162c5c685f103ae 0x1cec01c85651432 0x16bc1f886fd0dce 0x13ec2de838b0b42))))) (q (q (q (q (w 0x1a4431e89410cd2 0x249409988150216 0x1e0c41287450146 0xa9c12a81390fba) (w 0x92455a83491696 0x67c441853902c6 0x59c02783bd0fd2 0x7dc1b488df072a)) (q (w 0x23414582ed0122 0xe61898939121e 0x231c00580f30771 0x2ad401c851f0d0e) (w 0x14e40b18249054e 0xda446f804f1106 0x59c04882ed03ee 0xa2c49c890f011a))) (q (q (w 0x1a1c498400b8626 0xc0c29e810b08ae 0x1e0c005885d0a1a 0x237c1ca804f077a) (w 0x59c04881f706d2 0xbb449c890f011a 0xada005c28b0626 0xbb40fb84130866)) (q (w 0x162201cc68b098e 0xae418a403d89a6 0x56c30e83e0809f 0x131c01482ed07d2) (w 0xd6a046c4910c52 0x12cc048c4e10fb6 0x1de4093858913e2 0xf40f1837508ee)))) (q (q (q (w 0x124431484c70a72 0x1a2c09980290612 0x1f6c23d83e48147 0x13a414f418f895e) (w 0x99c0bc818f17a6 0x187415c85890b32 0x13241c9808d0c2e 0xa4184849107e6)) (q (w 0x86c00280390266 0xd427980f50506 0x131c34581b90d0a 0xdd401e400585da) (w 0x124434580a3000a 0x14e4189800b0052 0x134c46f40058516 0x1e5c4b8839506ea))) (q (q (w 0x243c2d1865d0fba 0x246c19e810b062e 0x2e33f86811262 0x57450e80450521) (w 0xfd41b983750ce6 0xdd40af403582ce 0x108a01cc0f505da 0x116423e895b0b42)) (q (w 0x202427988df0d02 0x1cc03b802d004e 0x42c18b85390072 0x21740e485a5067a) (w 0x19fc09488450a5e 0x16940bd83f9006a 0x4a4176852f0a4a 0x1a5c19c8361065a)))))) (q (q (q (q (q (w 0xeea013c67f1106 0x19d4301861706ea 0x176401386810596 0x1a5c31682ed0016) (w 0x19fc441833906c2 0x298c2ae8c5a8017 0x14dc487402788ae 0xbb407a80270bea)) (q (w 0x9e33f8931108a 0x1e046608a11117d 0x298c2a3895b0be6 0x246c147885d0392) (w 0xc5c33a83750bb2 0xb6498845704d6 0x74c42e8b2f1011 0x18ec53181c50392))) (q (q (w 0x115c0138167005a 0x18b440a86811262 0xce41b08697062e 0x19fc09488451106) (w 0x243a013c33d0216 0x1a04498402d860a 0x9c27d802d006b 0xcf4085800b13fa)) (q (w 0xc4c002867f0516 0x9e5e2817a8017 0x1f7429a85a30715 0xbb448783950272) (w 0xdbc404402d9262 0x13ec0e481d310ba 0x115c29c86bf0a8e 0xb201cc8451262)))) (q (q (q (w 0x2c4fe86810cfe 0x4b4487402d800a 0x243a03bc931007b 0x117402b82310926) (w 0x109c4f888090142 0x14ac03b88df00e2 0x231c03b859a80af 0x1de17684d70436)) (q (w 0x231c03b852f00ad 0x18b4123821b02ce 0xb429a89311106 0xa2c18980050cfe) (w 0x15e176800b09ae 0x2fac3c18b6f121d 0x109c20e88090416 0x18b446f808f06d2))) (q (q (w 0x135c27d8535108a 0x2c016829905da 0xc002867f0516 0x236a001c313024e) (w 0xf4001407783ee 0xb429a89310c5a 0xc4c002867f0516 0x108c3c1875a8007)) (q (w 0x243c2cc820b16de 0xfd42648031006e 0x169442e81c90006 0x211444184fb0a5e) (w 0x24c414c865109e6 0x1433f802d0a6a 0x135c14583130a72 0xe02b82ed0016))))) (q (q (q (q (w 0x7dc3de845f1011 0x82c0af85a316de 0x3d42648393121e 0x2714590403d85da) (w 0x27c401c815b0f06 0x12cc2cd804b0902 0x135c00188c712f6 0x59c14c888305da)) (q (w 0xb429a8931007a 0x1433f828b0016 0x9c23440038626 0x139404780ed07f2) (w 0xc303897d121e 0x24c401e81670b96 0xb429a82990c5a 0xa2c002800b0cfe))) (q (q (w 0xe00286810626 0x114c3f088110b75 0x284431f8641181e 0x2b9c57289c7141a) (w 0x231a002c48312f2 0x1fc0408401002e 0x115c35b818911be 0x11142298b4d0a76)) (q (w 0x13c0b081770bde 0xc5c25682930cc6 0x2494572865d0c76 0xd8c27e8483118a) (w 0x1b74283885d03c6 0x20443b183d70ece 0x175c4048a0d0fc2 0xc4bc89c50f06)))) (q (q (q (w 0x211449c800b963e 0x33407989c70bc2 0x22a013c0030906 0x194c64d81c503a6) (w 0xcea016c49f0a72 0xd3c0d1842f04f6 0x258442e878304c2 0x219c40089cd08d6)) (q (w 0x78c2a0895f14e6 0x120c4628925038a 0xf649c85050c7a 0x10bc13d8c310f59) (w 0x11ac2d1826105ee 0x257c5398867139a 0x13e282863d0906 0x58c5f2801509d5))) (q (q (w 0x298441a844511be 0x74c0c3885d1012 0x249401e804f0392 0x127c29c88c51106) (w 0x38c282863d0906 0xbb449c802d01a6 0x14cc63081c0802b 0xc24f8269018e)) (q (w 0x1a5c04c832d0252 0xcf40f188830d22 0xc0e9846a807b 0x4a44228939062e) (w 0x298202bc33d126e 0x15c404803d088a 0xce449b89990c7a 0x14e44418317067a)))))))) (q (q (q (q (q (q (q (w 0xf649c80030a0a 0x27144408c6117c9 0x86c1a4866b0fd2 0x24dc060837b0c7a) (w 0x78c29c8687055a 0xbb40018505093e 0xcc34840579106 0xc49c853900ae)) (q (w 0xcc0014057807a 0x56403884d080ff 0x78c63088c702aa 0x1c6001849f05da) (w 0x16a045c1230f51 0x1a4442282a300fa 0x86c060890f002a 0xc234820305da))) (q (q (w 0x56480807f0216 0x74c01680e3009d 0x2d421f8845121e 0x42c00a807118c2) (w 0x240402b807f1012 0xc40a89251272 0x1b541bd401585da 0x78c00a82ed06c6)) (q (w 0x6bc3f3402d88d2 0x111415c807d062a 0x175c2f788090cc6 0xa4c45487830f7a) (w 0x168c0f182ed06f6 0x2104404404f921e 0x21140b285ed0f7a 0x243c0aa85a3009e)))) (q (q (q (w 0x24c401683930062 0x80c340820b1202 0x42c1bd829308d2 0x78c17683630cf2) (w 0x14c43b5402d802a 0x19b4422820b0b3e 0xb442e806b05da 0xc23486831202)) (q (w 0x1342cb404f823a 0x2f9446f84450262 0x202433186bf0a7a 0x20044a881cd0f02) (w 0x217408c859f0a0e 0xbb433f8901005a 0xc2418683093e 0x2172016c04f0572))) (q (q (w 0x120c4808845170e 0x78c02bc67f009f 0x1a0c001802d03de 0x64c0bf843c805b) (w 0x19fc016803480b7 0x1c60358002805b 0x24d447f863d08b5 0x1fe4f9885680fb)) (q (w 0x89c38f408d8052 0x2341198855011f 0xc02780030a0a 0x1fc45658ca4809f) (w 0x250c1aa88f9055e 0xa41f481190a26 0xc027890110a6 0x21843368848809f))))) (q (q (q (q (w 0x1f4027808d920a 0x13e038802d0006 0x7bc234826700b5 0x1a441f484770572) (w 0xc019804f005a 0x13e11b80028067 0x1b5410e8c5f06f5 0x11a4176815f0056)) (q (w 0xae01981f9005a 0xb401584cd009d 0x152c58e402b8066 0x5540ac81b30996) (w 0xce3bc811f0196 0x243c46f82ab1235 0x5542c687fd1262 0xdec01981230116))) (q (q (w 0x78c30284410daa 0x5430386090216 0x99c015802d023a 0xce23482ed05a6) (w 0x243c02dc41911bd 0x57c26589311272 0x42c00a80330726 0xb41768609023a)) (q (w 0x612019c02b03c6 0x24e448788df0c7a 0x1c608580031262 0x286346802d0d12) (w 0x22c265835d0ef1 0xac0f182ed0142 0x1de2050c0330576 0x22e04584cf07ce)))) (q (q (q (w 0x23dc48985d111a9 0x23fc2e887728147 0x1dac0518b6f126a 0x252447140b5928a) (w 0x234a060c505126a 0x2d406088f9050a 0xe4c0aa80ff0146 0xa4342810b0416)) (q (w 0x78c01982bb0116 0x284015801505da 0x2d60018469005a 0x234c3ff829d0e99) (w 0x31e47f890511f2 0x14f412d8b6f0f05 0x9fc05180c105fa 0x46c0aa8059018e))) (q (q (w 0x22c05a87790246 0x5401486850216 0x78c01982bb0142 0x82c17680030056) (w 0x52015c02d08d2 0x56015802d0d16 0x1a2c00a802d009d 0xc1c42240158056)) (q (w 0x52016c63d10ba 0x24e200ac02b0d1e 0xc42e8b290d06 0x1dbc19e810b062e) (w 0xd7400a81590d1e 0x1a3426582ed03f2 0x5419e80708057 0xac346868f0d06)))))) (q (q (q (q (q (w 0x19741388cc28057 0x13e17c86588067 0x2e1c43040718c7a 0x18f44c2408b9092) (w 0x120c24f88510116 0x241459488528143 0xf448040a18142 0x24d42e888fe807b)) (q (w 0x282051c4290d16 0xcf40858129062e 0xc42983550cc2 0xac307802b002a) (w 0x4a402b80028143 0x22a02bc0150056 0x4a418b848300e2 0x15c00a833d0216))) (q (q (w 0x24e2038c0030142 0x1c403e868b005a 0x5419e810b0252 0x15e02b80a10056) (w 0x18f418b804f0145 0xf419e810b0006 0x54015866100ae 0xb5411a8b32809f)) (q (w 0x11b401885e918ce 0x13ac63080ab0a4e 0x202404c8be500f2 0x237c3c187bd0bae) (w 0xbb421885a3051a 0xdd41b58373093e 0x24c44418697108a 0xac02b803d0d02)))) (q (q (q (w 0x54094833d0216 0x1dba018c90f0006 0xf6267815907ce 0x2fd43eb8c21049d) (w 0x8c1c883970066 0x238c22b8a5106fa 0x89c241826b007a 0x24b442489350d2e)) (q (w 0x19fc345830918de 0x205402780310052 0xc5c17680030266 0xdd419e810b0252) (w 0x1f5a011c057002a 0x234c1d586591412 0x23fc01e85bf0c7a 0x19fc34588f9120a))) (q (q (w 0xc5c17680030052 0x15c1ba833d0216 0x240401580150046 0x1d9a00ac02b0046) (w 0x1a3449c40239592 0x1994396402b8d06 0x28441138a8f187e 0xeac4bc875d12a2)) (q (w 0x5406680030852 0x243a018c5fb0056 0xac01ec85d0fa6 0x127c34e810b0062) (w 0xeac2b1404f8006 0x20542ce88b311be 0x94202bc565093e 0x176c590850f0a22))))) (q (q (q (q (w 0x14e4176804f00ae 0x3d407680f903f2 0x1a7408584830b7e 0xc4001849f002a) (w 0x214a015c68d0056 0x78c2ce40318bc2 0x3340478030809f 0x1a14085804f011a)) (q (w 0xbb4001867f099e 0x3b407c802b01e6 0x12018c01501ea 0x2114113800b163e) (w 0x33400188151202 0x54018802b01e6 0x2402002c00300d6 0x24e402bc06b0bc2))) (q (q (w 0x540668031000a 0x194a002c02b0006 0x1a04404893903a6 0x167c42e81e30b0a) (w 0x231c4bc875d12a2 0x3d40668901108a 0x96c00a80ed01e6 0xc01583cf0ee6)) (q (w 0x9cc3524005800a 0x16a45708a111302 0xc9418e875d0a1e 0xeac3ce82ab15ca) (w 0x20ec4698a2f12f2 0x120c31e85e111f6 0x2e34380403180d6 0xe441f885b50ad2)))) (q (q (q (w 0x13f428183d70fc2 0xafc3b18a0d06fa 0x2124471897908ae 0x19fc0188905125a) (w 0x33440a806b0906 0x14015801501e6 0x2abc49a40318006 0xeac345867f11fe)) (q (w 0x54066803104b6 0x237a018c0030056 0x237a038caaf0756 0xe203ec031000a) (w 0x3fc46380398d02 0x1e0c038893915a2 0x3d40668979138a 0x1400a80ed01e6))) (q (q (w 0x240403e80310006 0xe2002c02b0062 0x231c2cf885d18c2 0x1d744a880ed01ea) (w 0x237c4bc89c50f06 0xc00a80f3019a 0x2e3419285b28057 0x16c457286590816)) (q (w 0x18f428283b1100a 0x120c002802b1272 0x1e0c3ae8981124a 0x25e450687e1138a) (w 0x211403580cd11be 0xae001801501e6 0x2e4287855b04a1 0x120c5c68c3515ca))))))) (q (q (q (q (q (q (w 0x1f843ae898112a2 0x1ac31e8979141a 0x24e434789310063 0x3cc42280cd102a) (w 0xac48088df002a 0xac48086830006 0x1c140c184dc8057 0x112454584a10c7e)) (q (w 0x2c4a887e108a6 0x1d7450689cf004e 0x334341890112f2 0x3cc42289250906) (w 0xc00a800500d6 0x1dca005c02b079e 0xac1e7800b0d02 0x74c2c288088017))) (q (q (w 0x2404329802d038a 0x211403580cd0f6a 0x231c002891b01e6 0xac00a80ed01ea) (w 0x9e001800b1272 0x7e4265859d0079 0x24e4013893100ae 0x1ac463802b0016)) (q (w 0x3d406682ed0006 0x1fa005c01501da 0x133c214891f009e 0x1dfc17683cf0cfe) (w 0x1e8408580f501da 0x2c0148003093e 0x2462013c005002a 0x19f448f868f0062)))) (q (q (q (w 0x33401388d7102a 0x3cc0058029107e 0x560018005002a 0x42c0138c0111ad) (w 0x23e4001849f0f42 0x2c0148005002a 0x14005802918de 0x16158856a8007)) (q (w 0x256439c839f1839 0x1fa42298b91138a 0x22ec3b881450766 0x141431e8483197e) (w 0x12005c5e101ce 0xe441cb87531842 0x115c27e850306fa 0x120c0018815057e))) (q (q (w 0xbd464c4005925a 0x321c6254015819a 0x31ca013cab90eee 0xc8c5f080330be6) (w 0x1e0c3f080271092 0x1d744e28a0d1422 0x78c027801512f2 0x5640a80030016)) (q (w 0x7340af80791019 0x4644d28801019a 0x2144045886103de 0x133c00a8483093e) (w 0x2054005800511c6 0x1633f82f30006 0x133c0ac8ab90edd 0x235c42b80cd166e))))) (q (q (q (q (w 0x30042b885e1038a 0x1448a891f0d36 0xa400188150bbe 0x2a02002c67f05e6) (w 0x19fc002825b0ba2 0x247c10b8912800b 0x19fc001892d0052 0x311c3b781588017)) (q (w 0x2674469804f1572 0x1e7200ac2f30d16 0x23fc00a83ab0962 0x23ec429883b0d16) (w 0x203c014881511f2 0x12640058425000a 0x1a3400182b10906 0x247c1ff8912800b))) (q (q (w 0x1de40758c0c8017 0xbcc0f78ab905fe 0x131c09980290612 0x1b6c173818a802b) (w 0x7240e38a1b0e2e 0x215441e8b7d0646 0x9e11383ff11ee 0x9c41f886f120d)) (q (w 0xc33f800a804f 0x1f1a005c25b0052 0x12c13f8b3d09f6 0x21ac587875900ee) (w 0x213c0f181251132 0x235c2df82270296 0xbcc014800311a6 0xae12d85df098e)))) (q (q (q (w 0x16fc52487d9187d 0x2e0c0298906805b 0x12d41d284fb005a 0x1de400a848f0aee) (w 0xa0c0548b0f0732 0x78c02781250e9e 0x177c31484c70052 0x18f400182b104b6)) (q (w 0xc4c179800b0056 0x4846254015800a 0x7bc55c82ff0ef2 0x2c0158015004e) (w 0x131c17980290006 0x96c2ef80050626 0x4b4489400b8d1a 0x19fc1898629098e))) (q (q (w 0x25200ac00b000a 0xc48980278426 0x201a015c67f0016 0x5600a802b0d16) (w 0x1de2015c67f1501 0xa44358b0f00ee 0xc60fb84c705e6 0x2124018883913b5)) (q (w 0xbcc01585df0cfe 0xf3c0028313098e 0xae00a81f70016 0x115c39481c910a9) (w 0x49431484c7025a 0xcc33f89348067 0xac00583cf0062 0xc0028313002a)))))) (q (q (q (q (q (w 0x19fc48240158d16 0x5600a802b8d1a 0x1e4c0738a11019d 0xe66118ca11822) (w 0x245447c81fd1231 0xa4001868d0072 0xf634580150016 0x14e01e868b1219)) (q (w 0xf40148145120d 0x2c0298457002a 0x2c3c025807a80af 0xf6a025c1e31132) (w 0x215c3fa829d00ce 0xa425983a50096 0x12e1e784c705e6 0x89c14e80670a29))) (q (q (w 0x49442b87f50562 0xa4001804b01fe 0x213441c882e8097 0x7dc018826d0066) (w 0xc02b84fb0096 0x4cc014830905e6 0xf3c0028313098e 0x2c00a80530d16)) (q (w 0x54005845709ce 0x1601e8c9300a6 0xa0c0668029141d 0x131c179800310be) (w 0x1403583130d0a 0x247410380028017 0x2654005850d0052 0x144d680050d0a)))) (q (q (q (w 0x1e4c508860c8017 0x2d04488857b0f36 0x24a4005825b079e 0xc0028685123a) (w 0x84c27c40058052 0x5608c85fe8017 0x22018c0931905 0x10e405984df082a)) (q (w 0xdc41bb819d0326 0x44c52a40338106 0xbfc5b5403d847a 0x1792025c00503de) (w 0xa447440538b52 0x5c4077819680af 0x1de22483b480e3 0xcc203dc47107f5))) (q (q (w 0x1314054407d857a 0x22e29683c680ff 0x29a2046c1ed0ac1 0x77421d408f83da) (w 0x2862308442812b 0x8ba051c46f0589 0x122403540a98a56 0x2d606b82ca8157)) (q (w 0x9d205cc5930b71 0x16442d940c1898a 0x32e2c88106818f 0x4d2067c1df0e15) (w 0x79c45240d38a0a 0x38e34d806a81af 0x1b32073c1dd0615 0x7742f640eb8422))))) (q (q (q (q (w 0x3ce315835081db 0x1e2a07ac005118d 0x41e3a880f50e82 0x41c3bf8029118d) (w 0xa4285877e820f 0x3e646380f90852 0x3e4017868d0f1d 0x41c07a878b118e)) (q (w 0xd94664869e81eb 0x2cd41e9838481f3 0x1b440b783ef13ba 0x605e803b0002) (w 0x90c29f844b0101 0x104445680010e86 0x1c4450688b1140e 0x1a4c552894f0d66))) (q (q (w 0x153c36181470076 0x605e80e1112a 0x40c689a9129d 0x17f44e8400181c2) (w 0x7400f80191396 0x273c4dc88908033 0x64000818b0db2 0x3842a786c3028e)) (q (w 0x1b5c4a985ac8003 0x1d0c2e6866e8033 0x1fc4458841106be 0x16b438b8acb138a) (w 0xc6418f86fb06a6 0x29c413b866e803b 0x1d9c3ae8acb1302 0xfbc1f684d906be)))) (q (q (q (w 0x6400e818902de 0x1bec1a986cf01c2 0x14fa00cc319063e 0x1ad43a18081014a) (w 0x742068546803b 0x271436e87830312 0x17d418084970ece 0xc7c07081470032)) (q (w 0x259416440198d9e 0x1b0c36089f512a6 0x4341588b430032 0xc7c18c80e10206) (w 0x608481d10002 0x6609289fd0965 0x125c2fe85f91851 0x208200ec2130c42))) (q (q (w 0x31200fc029000a 0x180c309861500a2 0x177414781c1037a 0x76c092862d0a5e) (w 0x2cc02280ae8077 0xc5c0f78196808b 0x260425d89b68103 0x14b42fb40a59422)) (q (w 0x12cc02881c0817b 0x5cc04e80f480a3 0x2760de81c102e2 0xaca062c0051201) (w 0x10b425141078636 0x2e42f4410b894a 0x9943b940b98b6a 0x3c00480f48227))))))))) (q (q (q (q (q (q (q (q (w 0x170415240098026 0x47622384028027 0xe6208fc5010e45 0x1140588087012e) (w 0xee1b1803a808b 0x2204bc1ef1479 0x2c60f089ff05e2 0x44003800d01e9)) (q (w 0x36084824a800f 0x207a008c0c51039 0x31640c8827025a 0x16da084c3af06f1) (w 0xf7c3a941218b76 0x251c084811d0a02 0x322084c8150d7e 0x40c1db40c983da))) (q (q (w 0x197a08ec7330e26 0x2d0c61e4123840a 0x47640a8733023a 0x39a093c0750065) (w 0x207a073c52902ea 0xc6c5c5412d8006 0x4d60da81928263 0x5f209cc1ed16f5)) (q (w 0x65c1cc81710a5a 0x2644aa81250192 0x1c3248337049a 0x26405e82048133) (w 0x2f61a08099824a 0x32632580e9018d 0x3a62e3829717b1 0x52e163825d0591)))) (q (q (q (w 0x2720aac1b7116d 0x1c04180850586 0x486551812082b7 0x243a0aec09516d5) (w 0x182c28d41618702 0x20720b1c48d0a32 0x89c227416584c6 0x235c65088d482cf)) (q (w 0x5de2df85e282df 0x207c01480211041 0x5ee356814a82f3 0xf5c1158ba10241) (w 0x1c3c4a98a111302 0x272090c5bf0e12 0x27604289990e56 0x1dec19b808301f5))) (q (q (w 0x2ad41bd824d00fa 0x1f600381df0682 0x2f1a006c6c30019 0xe5c03140838c5e) (w 0x3ee3e5890e80c7 0x24c4422817d8646 0x1434103417f926e 0x52404880b48307)) (q (w 0x18bc02580f116d6 0xdc45d3404b877e 0x148409281e5016a 0x1c34781f90982) (w 0x1b2c00081408123 0x3640e8878d1976 0x26040a5894a8003 0x1e343c085ab0d5a))))) (q (q (q (q (w 0xac44e3853d0bea 0xc6c19086fa81b3 0x9420488ac8283 0x279424b849d0a8e) (w 0x1b2c4fa89c50f1a 0x237a012c0e10d86 0x2a4424b41858ce2 0x95c3618025138a)) (q (w 0x151c2848743169a 0x45bc80bb0a82 0x249446281d101c2 0x271455881ac8003) (w 0x44de402593ea 0x240449886d3126e 0x33c4ea87d48003 0x1cac43d809b08ca))) (q (q (w 0x19241a081f30f92 0x21ec03e4187800e 0x61c278846d0332 0x1f6003880903e6) (w 0x1e341ab85fd02f5 0x143443184a90ff6 0x24940c2807d10ba 0x240449880e10512)) (q (w 0x19444148001108a 0x2b545ce853c82f7 0x1b0c3a287830e66 0x1f42c1418588ae) (w 0xa240bd81cb10ba 0x2114480893101c2 0x72000c8290002 0x1f6487801d8b46)))) (q (q (q (w 0x24e4000817b926e 0x6414893101c2 0x384000867902f5 0xb92000c9311052) (w 0x5ee43d82b1168a 0xac4086810314a9 0x20a4462892502f6 0x436986f2830f)) (q (w 0x243c012800c8313 0x62e2c18828801b 0x2ec20485090195 0x127432a85410a8e) (w 0x1b2c4e289590f1a 0x27205dc63d0d86 0xab405180b316ce 0x3fc404805908ea))) (q (q (w 0x38464a8be9028e 0x2ea04ec00703be 0x231404e86c3004a 0x1a0449c80e10bbe) (w 0xd1204ec42b0642 0x16b438886fb141a 0x2314492817b030e 0x20a407080250e2e)) (q (w 0x75440482ad121e 0xc6c1908317013a 0x24e434389370856 0x2404000868103be) (w 0x62c0c488451052 0x2174070800c8003 0x641489010002 0x361cb84ab00c5)))))) (q (q (q (q (q (w 0x1bfc24e839701f1 0x1c2438885ab141a 0x168c1ce402581c2 0x121c17740638426) (w 0x27142d580dd092e 0x38436186c113ea 0x2b6408e409d8562 0x944f280dd1876)) (q (w 0x274399805d0206 0x1c34190831b0562 0x24c2012c63d01c2 0x24dc41480e100fa) (w 0x1f2202ec0010d12 0x1f625e84b902c6 0xcba04ec0071331 0x1c56e40a3800e))) (q (q (w 0x2ee0038ab48167 0x2782065c00717ad 0x1c06b40f9800e 0x47600387b681af) (w 0x33a076c00701d9 0x1c35840cf800e 0x58e00383c0828f 0x39a0bdc00713e1)) (q (w 0x18c4874007800e 0x4347805c80c7 0x89c28b8bd88003 0xccc29e405d8b7e) (w 0x16b45e480e881cf 0x3941ee890e81d3 0x6b20c3c8df108a 0xccc2a1418997da)))) (q (q (q (w 0x6360c1885c8317 0x246a0c7c001024a 0x58642280e502c2 0x13ec286801910b9) (w 0xe843e44019893e 0x49403f86ab01fa 0x3f603c81f7098a 0x202407e860110b9)) (q (w 0x26043cc878917d6 0x6b4384870f0e22 0x84c42288c50562 0x243c00083cf0032) (w 0x211448080e51262 0x5843df83bf0c5e 0x19444df8001030e 0x5f449b40fd82fe))) (q (q (w 0x3f442289310d12 0x237c01c890e81fb 0x4740b5417d9236 0x49435584db08c6) (w 0x5ae3df862f098a 0x87c07f847f09c1 0x1c244a982e305ca 0xd54072890f17de)) (q (w 0x160426288450562 0x24e40b5885d0c5e 0x3f40c38161077e 0x118c02a417f8002) (w 0x3cc2e9832b0c32 0x16041df817f00ab 0x61c26280fd02c2 0x1dd446340f38002))))) (q (q (q (q (w 0x11c40b087bf0f6a 0x3f40c384c501e6 0x14342af40f38002 0x19c14e805c81fb) (w 0x2ec0a8809880bb 0x2024348819f0682 0x13ec0de817300ba 0x115c2ac80e70692)) (q (w 0x407981ef0b7e 0x24c44808939031e 0x48204cc91b11be 0x22c00784ff080e) (w 0x2dac01c80d90296 0x194432480bd019a 0x115c0c08925118a 0xd2407482b1033e))) (q (q (w 0x17440485bf0ab2 0x24c449c800101e6 0x1bbc0eb818a801f 0x1d8435c86ff0dc2) (w 0x3c49b863d00a6 0x1564074805d069a 0x23140cf80990562 0x6040008133124a)) (q (w 0x240446f845701e6 0x246c49889390b7e 0x24c4480891b031a 0x1d24084400f9272) (w 0x1c5c38d89c512b2 0x1afc2a381a1180a 0x4c4f5405d88ae 0x15a40d281a7023e)))) (q (q (q (w 0x189417389470262 0x256412f83d7180a 0x1e043c38acb138a 0x115c02e878d0f06) (w 0x217429a82b1044e 0x449288c50076 0x246c498890101e6 0x2daa007c00f11be)) (q (w 0x26d441240139166 0x15b43e4403b9246 0x5f45c9405d8e56 0x46c04788c68117) (w 0x3e045800e811f 0x13ec00c827902f5 0x21c06b408b879e 0x111422e880900f2))) (q (q (w 0x22c3f287810a7a 0x24dc3248bb70f92 0x1fc0f7818f10da 0x1314079818310ba) (w 0x14c377408b8002 0x16fc14e845d0f8e 0x28b40ae872a8133 0x1bfc04c880902c6)) (q (w 0xd4c045863d0ec2 0x60c2ac885d069a 0x249446282b1031e 0x16fc00084c501e6) (w 0x22e48089311272 0x14d449883ff121d 0x22e48d800f0116 0x9bc12c834d0489))))))) (q (q (q (q (q (q (w 0x243c60981370036 0x35e0798181124a 0x246c49c80cd1969 0x164476890e81cf) (w 0x217409280e702ae 0x240449c80d71506 0x3cc11382b103de 0x246c000800f098a)) (q (w 0x142007c08b0d02 0xd5442e81250a42 0x24c42df85590692 0x1304341868f1272) (w 0x4079800f03e2 0x2ed403e40519236 0x7c426081250a42 0x16fc1aa855880fb))) (q (q (w 0x1a0c34789391262 0x14403e885d1236 0x3e00080f3001e 0x2c1ee8717007d) (w 0x2f2005c49f121e 0x9c1ee8809019a 0x3cc0058349121e 0x27aa005c19f0002)) (q (w 0x27144ac8131128e 0x24dc20c890e807f 0x240449c89310016 0x15d45a584508017) (w 0x45c4c083d7185e 0x22e406c87810f0e 0x143427385c50a7a 0x2494462835501fa)))) (q (q (q (w 0x2c42e405188ae 0x3cc0c0893900a2 0x243a005c9311202 0x19e4028c93714fa) (w 0x2e46f800b1262 0x17203ec31b0619 0x9c487405d824a 0x22e48088df004f)) (q (w 0x20c0428b6b0091 0x1742468147013a 0x2f52024c72b0f92 0x54c080808f0146) (w 0x4e42378087029e 0x76c23382ad0092 0x9c404405d824a 0x3c000805d004f))) (q (q (w 0x2c079890111be 0x2dac051813480bb 0x21c0368101015e 0x124065813908de) (w 0x76c23382ad011a 0x22c4044049824a 0x3c079805d0092 0x1962024c0010016)) (q (w 0x27144ac82df047a 0x18f411284470fd2 0xac454184e712ae 0x1a1c49b89251726) (w 0x2404005804910ba 0xf14631400b91be 0x502024c2390122 0x1fc432c873d18a6))))) (q (q (q (q (w 0x1c5c56589591782 0x120425980ff05ca 0x159435183c50a3a 0x196202ec2b10c7a) (w 0x25641728131007a 0x1fa41128acb0d5a 0x18f44a18a530fe2 0x25a01ec3550562)) (q (w 0x11e4397807306e2 0x13ec05a854d10d2 0x17c02e8c63007a 0x24dc49c885d06aa) (w 0x231434486830092 0x130446f800f124a 0x4079800b03e2 0x2e005868f1262))) (q (q (w 0x18c49b83410245 0x181c08e80cd082e 0x2d5c13e87c91272 0x1fc355854509b6) (w 0x1efc262862f024a 0x7bc498800f077e 0xf6000800b01e6 0x2b2c4a687f10481)) (q (w 0x84c07f82e50e2e 0x641aa890f04fa 0xf3c46289390096 0x3c1df87bf098a) (w 0x7bc15889011262 0x2174000800b01e6 0xf633c8019807a 0x231c14e83a11011)))) (q (q (q (w 0x33411e831114f6 0x1f2c5b786ed0336 0x1f2448782130b46 0x24dc00c80a90656) (w 0x3cc49281ef007a 0xefc00087bf098a 0x66498800f0016 0x18c410989af1889)) (q (w 0x24dc49c863d121e 0xe3c49886890d06 0x64207807b0182 0x660058001001e) (w 0x2245658a6f09c1 0x2a0c4ab821f0fe2 0x1bcc1aa83bf0c5e 0x217426289390562))) (q (q (w 0x2c007801902d6 0x15201ec9010002 0x1262c083bf098a 0x103c3da8367118d) (w 0x642c08049007a 0x2c26287bf077e 0x145a000c001001e 0x2e2b482970446)) (q (w 0xac40b3814b0ab1 0xe4427f8b48801f 0x209429e8aa30bd2 0x1d143c187bd12e6) (w 0xb84399401988ae 0x1eec0bb86cb1422 0x2b1c1068b490f8a 0x17e42428af70076)))))) (q (q (q (q (q (w 0x125c1c885fd0bea 0x644fa89c5093a 0x554328857f0b7e 0x384014820108ae) (w 0x2454012891c8033 0x24a400740258052 0x2c2df88fd03a2 0x1a422b80e1004a)) (q (w 0xec27f807c801f 0x18f40a285e50e1a 0x64012800b001e 0x115c0aa80e100d2) (w 0xe440f40198052 0x6600c80291042 0x2064070802902dd 0xc3c41340198032))) (q (q (w 0x263424e40198032 0x12fc0b288d28077 0x89c2b340198032 0xd1a01ec6ad1596) (w 0xaa00cc0010032 0x19fc00c40498cc2 0x323417240198002 0x15608682de8097)) (q (w 0x960148025123d 0x8a42dd83a90e95 0x25645118107007e 0xb241068487090a) (w 0x27d44e284970bfa 0x3c49d403f81c2 0xe44012800b007e 0x384006803b06fe)))) (q (q (q (w 0x115c3428069030a 0x20aa005c1130cfe 0x18a40058685018a 0x163a005c0190002) (w 0xf43b387a70fe2 0x206400c862901c2 0x237446b88d9114e 0x3600080290016)) (q (w 0x4006867711c5 0x10c46a400d8016 0x2364453849f11c6 0x238446e802911ae) (w 0x4005800d0cfe 0x1d9c3d384f48017 0xb04006c03d044e 0x23e447f89050b7e))) (q (q (w 0x1a3401488af11f6 0x2c0b680010016 0x124000400f8002 0x4002800f0016) (w 0x3e05287d68017 0x3200cc18916bd 0x62012c8151212 0x38400640198562)) (q (w 0x24ec48e89290b7e 0xf3c3b980290d0a 0x394122403b902a 0x5e400d85a70032) (w 0x156440f834d06a6 0x208c410882d0b7e 0x1dcc00080290076 0x241a00cc00b079e))))) (q (q (q (q (w 0x76014801b803a 0x155428484ff0c3d 0x3741e68b430f82 0x89c40a82b10592) (w 0x5042df8559069a 0xee31e8755154e 0x30fc491810d0769 0x254c50889810c4a)) (q (w 0x50439a803b0e12 0x18f455387550b7e 0x16540078a228077 0xac424f863d0076) (w 0x18a41e784c31226 0xf3c3b9801d07fe 0x64005800101c2 0x1bbc5a68052801f))) (q (q (w 0x10403b401d89fe 0x1f043c086250a86 0x75c00e87e5005a 0x1b9439f80990c86) (w 0x1d541a686ff0e02 0x16fc31e85590ec2 0x208441682270306 0xa424f800f1046)) (q (w 0x2c1e787730002 0x3e00c88150562 0x6e01480e10035 0x38440a88fb0019) (w 0xffc48985bf0d1a 0x361e787730036 0x3441083ff103d 0x40148019001e)))) (q (q (q (w 0x19fc00583cf0ee6 0x2e00080050002 0xa400f8201120d 0x1d9c2e48054801b) (w 0x38401e80250286 0x207c484891300d2 0x3e11388150562 0x3c10080391059)) (q (w 0x2c2ef8429001a 0x4005867b0002 0x23c2000c001000a 0x36000800b80d6) (w 0x2b92007c1cf0279 0x20a40708483163e 0x18f4498800111e2 0x2fe200cc939001a))) (q (q (w 0x2b2c36582cd1902 0x125c4d28767141a 0x44400680e10906 0x643308829124a) (w 0x20a200cc00111e2 0x6e00088f10baa 0x6c00ec68f1201 0x28e44ba40198032)) (q (w 0x25444c085ff1186 0x9644389448037 0x92016c0fb1261 0x9649c85050c7a) (w 0x2e4a016c02d0019 0x102c06440398a0a 0x1f5c38487810cae 0x10bc3b087ac807b)))))))) (q (q (q (q (q (w 0xf44a88573094e 0x18f416c8353069a 0x284c487403d8562 0x246c312871713ea) (w 0x401c88f0807f 0x159401e8b928073 0x177c00088f1007e 0xe6006802d0072)) (q (w 0x23c446f85d11271 0x28e4075403d8002 0x1ab44c085ab146a 0x19643f187d71596) (w 0x23c449285050c7a 0x23c408a8b930002 0xe4006802d0002 0xec438c85ac805b))) (q (q (w 0xf7c11080228073 0xb741c88bf513d6 0x13f422b8067053a 0xac424183ad0a06) (w 0x6f404680308047 0xcc63040318382 0x20240188149029a 0x249446284d10046)) (q (w 0x7bc190831b0a72 0xb40068323108a 0xd8c00c88df1262 0x447884fb007a) (w 0x2b2c02585fe8047 0x249435f878d0f02 0xc8401e866111be 0x23c4498802d001a)))) (q (q (q (w 0x8c0cf82b10002 0xf4461e823e8063 0x2a3c24a8c2112ea 0x27144a88483111a) (w 0x1e343c187810dea 0x8c01881150d7e 0xc8418d8925118a 0x4478802d001a)) (q (w 0x8e158893111be 0x8841d3830d0171 0x541eb810f094e 0x1afc3c0878712a2) (w 0x141c00ac1190d52 0x1984462802310ba 0xb4006831b007a 0x237c22b800111e2))) (q (q (w 0x9c46f40239262 0x29c5b580ec804f 0x2ec0678ab7009a 0xc60f7836306f6) (w 0x23c4283885d004e 0x211401184fb0002 0xc5c01e800d0646 0x4a019c019005a)) (q (w 0x319c04380ed09a2 0x41b180270062 0x211401e83170a72 0x64016800d0646) (w 0x5442e40138046 0xf433088c50026 0x23c4016800d0636 0x24c446f84570002))))) (q (q (q (q (w 0x4e01e86810066 0x84c17d8b6f0f79 0xa7422e8015921e 0xddc43c40239012) (w 0xd8c0f180b102b6 0x49c630402780f2 0x78c01880270292 0xc8c4228023004f)) (q (w 0x141c49c885d0016 0x447884fb0a0a 0x4c01683170032 0x1f3461740239262) (w 0x1bec15884830bc2 0x249446289390072 0x8c00088f11262 0xb400683210636))) (q (q (w 0xa7400a800c8063 0x4d200ac93108ba 0x11b404a80ad16d6 0x1e40138c67010e) (w 0x211401880151012 0x640f1800d0646 0x4e009802d062e 0x46457183550f9d)) (q (w 0x8f453c40158562 0xac408c8483134a 0xb400088f1124a 0x34009885d0046) (w 0x31c35681688027 0x2b94610876708aa 0x30bc64d8979138e 0x120c07187cd03ae)))) (q (w 0x6409988c5033e 0x141419180130bbe 0x1b9437d82b10c7a 0x23c449c80390dfe) (w 0xc6c49283210002 0x11c02d001a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(1,1253428),(2,2039961),(3,77077101390495557019115572),(4,14631420108),(5,16644751484),(6,16644014133),(7,84625877396782404037910536),(8,15033171992),(9,136355548766261),(10,572025877991694367),(12,16644243509),(13,8376949635118120971203024102014980),(14,16644972640),(15,16710942744),(16,59380540940341),(17,1144050655465054261),(18,76775939693592798105665558),(20,2040039),(21,16711139424),(23,53332085735449),(26,17114792048),(29,172884213875445638384294591861127972593684),(34,4868318109604165922084120947654791),(35,1072093856863950729423712567300),(39,7969898764533369086087),(40,1135043453123108917),(43,136903559790678),(45,9150485850312789598309),(48,47833655189529),(49,9150157086439674126356),(53,1015895),(56,66497856775239681491230772),(61,123709689569481),(64,8117274542246364086333),(74,7564070381167729320071),(78,12819202207),(80,8781663607213298098318),(85,572019281861812311),(89,12483698833),(91,1117003218775326857),(95,139654687866976),(97,9408879922918737567889),(103,8191151593282797183118),(105,15827878425727623962645),(109,4612235516961058168857),(119,86321663205428),(122,9798992004),(123,86321663090740),(124,8523395679932774604932),(130,1540278906014343187),(133,1540278906820091926),(148,12684861492),(150,6711312408),(159,3025410157021814226952),(202,66496823753066854013362316),(225,170430141087763),(244,8301967182756440096913),(253,8301971678658546483336),(260,4612235519711112740941),(268,1771058585455820980232),(278,56630687506439),(281,4686036006804967432286),(299,1842190519443390489),(316,8191345248066774179987),(318,4868313155727798286914064020045970),(330,1783483730447704081),(346,4686035998008270110752),(352,1008889885857587221),(363,9002857882567748780084),(364,4686035996358532907030),(393,1753174),(403,69288544861295685473223286171896234028),(404,1819512526996881452),(415,572025879736934501),(421,17614218290707897049534109230584676396),(428,1121513962476322841),(434,1823994134646661126),(449,56825417196149820548546612),(454,1711437685778686053),(464,7969916788280344584325),(485,68010194889103605864071327),(490,1080987620459790493),(504,15053020595190753755202),(511,563012082741321781),(514,56631627538505),(519,1040455223679312073),(525,8560284664480096919750),(527,13221601412),(532,16711024712),(536,563012082606989385),(559,1657386792527863825),(601,999917878962077846),(625,138546787024920),(630,139654621479070),(667,563012082606948425),(681,1013428127148531847),(683,208915598770267),(694,67103463518287554891948182),(695,486445391383232548),(700,66497856775238581174181940),(703,16710942820),(743,67103463518288104782012558),(744,69825498636361),(746,53332152852505),(755,38388006967750141495722032),(757,13577366650333441073200),(767,1860038328989302806),(801,69827377405981),(806,8523395679932775022793),(866,4686035998007800348697),(868,3514649),(869,3547417),(883,3350817),(887,122408425186410819356295234),(888,3481897),(890,3547433),(891,196819494412358),(892,8560262142083443769477),(893,1783483730447679532),(895,1819512527466643500),(897,14942340130748496445506),(922,3252551),(931,1612349146651205670),(937,14610298737421724516418),(948,463926292795432982),(950,65289669010057028514914437),(953,16107044936),(962,4021673968383801278492),(970,65289669023569476798521479),(972,3481957),(977,3481959),(983,3579091736498079531030),(993,4169450593400995913745),(997,563012082606768181),(1017,136899399122968),(1024,3579091736498884837398),(1034,67),(1075,4686022494356415168544),(1080,1540300897656692758),(1082,963880281621315637),(1090,463918593931943956),(1097,1013431426018943109),(1125,1720444885033402462),(1157,4686036006804833157151),(1171,1261021641035636744),(1175,1842008534095642628),(1192,3383639),(1193,3383607),(1195,1720444885033295903),(1200,37783433323428041827393568),(1204,67103020796430335752749201),(1205,14093884498193834369086),(1206,4686036006805437210725),(1211,1724926490199891999),(1212,22817726484),(1216,3383679),(1223,8523538463),(1226,138555176222816),(1235,136350247157790),(1241,30830486416546749686530052),(1243,1860053722890649650),(1255,3449173),(1268,391830761713639446),(1286,3514709),(1288,3383655),(1295,3121495),(1298,37782510954693659118010390),(1300,1117016417612955807),(1311,229256563826765),(1315,38388006967746292936794137),(1347,11678310534),(1355,369312763308326932),(1357,34156213174254881468710950),(1362,1787965337157812228),(1365,1333127614658977809),(1377,1603336999258267693),(1381,3547447),(1389,38388006967746293204910118),(1394,563017030879035412),(1395,226507784814612),(1396,14647034586384019038212),(1399,53332152672281),(1407,1396185706023608345),(1411,67102393472023290916814995),(1418,2150175607069896720337864199553028),(1425,56630687875097),(1426,436899197472735254),(1437,1612358493171146853),(1439,1720444885033402430),(1443,1540278906820018201),(1448,1860055372158091323),(1450,13577312605488041173069),(1452,114852565035825549130694684),(1459,62871559003799854209179781),(1461,1116979029519540358),(1467,3023129),(1468,1585329197751574560),(1481,16644972670),(1484,1333121018260299781),(1488,210015244632123),(1494,614081131044552415654418989201),(1513,999917878962077875),(1534,2251609936497299083896645445173292),(1568,12027628456416746201094),(1572,1261061227816362001),(1576,1842008533156143110),(1579,136349912072213),(1584,1116980129031184516),(1586,56630687899673),(1587,1148554259388268703),(1592,1103503968993730758),(1593,1612350795918622767),(1594,1013431426018943123),(1596,235303877951596),(1613,572010484828651540),(1625,71939609662750368669941926),(1628,69823657410009292181127279),(1631,4685981958111478079561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755172 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x21741aa897712ad 0x3400088f10046 0x4e00986811272 0x8e0c8809f0375) (w 0x4c480868900a1 0x240434788df1262 0x8c5b540278026 0x4321800a8047)) (q (w 0x15b2005c8451272 0x2dac630804f06da 0xdc40cb402d81e2 0x2dc0ba802d02be) (w 0x132c2a6827900f6 0x3184011402d83e2 0xdb4583402381e2 0x1f8a018c15904fa))) (q (q (w 0x84c1c680d5008e 0x318400b890f00c6 0xf54011803101fe 0x24943448937005a) (w 0x24c449c80270996 0x64009890103e2 0x8e0668062802f 0x2040b881b104f9)) (q (w 0x13bc011890f0f96 0x5442e80171452 0x24e401384cb001a 0x7c4498800111e2) (w 0x2c00c80131202 0x2c009801c8017 0x4c34189008017 0x3194471400b8016)))) (q (q (q (w 0x4e0028826801b 0x208a00ac0010625 0x144164017800a 0x76002881e8033) (w 0x2a00ac06b0029 0xffc00e40238d1a 0x11940044027803e 0x160028818805b)) (q (w 0x235a006c00d123d 0x4cc43a40318862 0x319446a40338002 0x8401840398afe) (w 0xa401980390b46 0x62010c0150016 0x1400f8cbf0cfe 0x401080110626))) (q (q (w 0xec47a40058016 0x23ac47480e10cfe 0x2c014800111ca 0x1600283cf002a) (w 0xb0444240198baa 0x4cc002801911f2 0x52002c00b0052 0x16002800b004e)) (q (w 0x23bc00585d50025 0x8c00288ff0002 0x142ef8358800b 0x10a403080010016) (w 0x4e00285df0016 0x2c00f84050039 0x10a400080130626 0x600580050bbe))))) (q (q (q (q (w 0x112002c46d0059 0x2cc5b380f500de 0x884194400b800a 0x3102009c2e905ca) (w 0x122c0e181050216 0x44440a8735154a 0x1c0c1a58012802b 0x34c63c4013902a)) (q (w 0x9464d83530f0a 0x18f433081110d8a 0x1d407a40198002 0x416b401d80de) (w 0x8e00083828043 0x2d62012c001005d 0x427140278002 0xbe00080ee805b))) (q (q (w 0x3da018c0010251 0x42bc40338002 0xe00080028073 0x4b201dc00100e1) (w 0x4003403d8002 0x1e01980f48003 0x1bfa019c995126d 0x249a01fc29b052e)) (q (w 0x1a3448d40418206 0x11602b88f08087 0x1a023caab1011 0x1044974007805e) (w 0x95c0ec80651556 0xbe1f887530dce 0x20a4020c0251201 0xc3f940498006)))) (q (q (q (w 0x82025c0250092 0x12cc5e9812b000e 0x12c34588fe8043 0x1bbc01f404b8092) (w 0x1a14016823315b6 0x1eec3f68b551742 0x16fc1138a110f46 0xf400f80171676)) (q (w 0x12c0248025102a 0x1a144b68994802f 0x5c47b88f90b7e 0x5e02480290096) (w 0x1ebc17b832517f9 0x28944b082b510ce 0x18f428281d1164a 0xb60358016803f))) (q (q (w 0x62024c0031051 0x2054492890f003e 0x5c01680490222 0x642e884288033) (w 0x2ac01e401f802e 0x2ac5238906807b 0xb401e80190052 0x10a200cc017003e)) (q (w 0x240401488f90ed2 0x6447b80110222 0xb6c4b54011802e 0x28444c089b70e8e) (w 0x1544035863d0906 0x240401488f90b7e 0x4400c88f7002e 0x7c3eb838c803f)))))) (q (q (q (q (q (w 0x6447b801700d6 0x5e34780118022 0xca00cc68d121d 0xdc3b6401f8d12) (w 0x443468930805b 0x144400d4017802e 0x6e4a888710ea6 0x7e0088539003d)) (q (w 0x282019c33f002d 0x32cc4498a87050e 0x148407c83cb0aa6 0x242c465885d0b7a) (w 0x103c03d83bf097a 0xe343eb89810022 0x87c65c4037802e 0xf61aa8aff167e))) (q (q (w 0x217407c802d0041 0xdc27d8c71007a 0x12f4346803103ea 0x44207807b077e) (w 0x1f5c4c087e31596 0x11a010c017071a 0x32cc27b821f0742 0x16f429080f90796)) (q (w 0x242c465885d134e 0x12f402486510a72 0x1bd4207807b077e 0xe343eb89810fc6) (w 0xb600b80110032 0xe8402c800f1011 0xf2c1c784f707ca 0x21744d3849b01f2)))) (q (q (q (w 0x12cc01e848101fe 0x315c01684fb0c9a 0x26044e78021108a 0x1f5c3ee8acb0d96) (w 0xefc03d838d0fc6 0x5c29c84bd081e 0xcc02180030ca2 0x4400c868d0092)) (q (w 0x1a3400c801700b6 0x112007c01f0022 0x7c00788e70066 0x24c03781fa801f) (w 0x2740df401988e6 0x31d404285230136 0x2eb401d81710046 0xa4c14e880908e6))) (q (q (w 0xc400881eb002e 0x1b245cc802e8043 0x4c38d871d0de2 0x9542e385c50a1e) (w 0xd2404e85e705b2 0x249400888150a72 0x127c27682090222 0x12406d898f0cc2)) (q (w 0x168c31e800f0906 0x4e00b801f121e 0x6c56589510029 0x83c10a87c50f76) (w 0x249440a87c30bde 0x841e782090222 0x18f424180db108a 0x124276890f0b46))))) (q (q (q (q (w 0x5c00f800f093e 0x18f4572401b8cc2 0x155a016c00f0906 0x26cc1f88b47143e) (w 0xb406f80d118a2 0x2494019801b089a 0x120c1e78209102a 0x3c48785a30c7a)) (q (w 0x6e0248017003e 0x1f1417486650bd5 0x1bac37a89530bfe 0x44400d82251556) (w 0x120c06d88450042 0x13b448785a30c7a 0x7c007849f0092 0x33a00dc661002e))) (q (q (w 0x24c04a80191452 0x15244b440198022 0xb601d817118ea 0x4bc01c81e91125) (w 0x202400c802d01ea 0x4cc01080130036 0xc433084ed03d6 0x120c02480db108a)) (q (w 0x7c48785a30c7a 0x3c24f8011002e 0x4c29b88de8027 0x7c007890f0906) (w 0x3e008868d002e 0x465bc8a3f0f05 0x1f840138ac30cb9 0x1d8c5068c730f32)))) (q (q (q (w 0x154457389791422 0x319401240138b46 0x3c001882c802f 0x241400b891e8033) (w 0x2ddc22f4017801e 0x108401d401b9892 0x2ba437b401f8046 0x1bb43cf81c3047e)) (q (w 0x85419386fb0e2e 0x170c2e0856f041e 0x168c2a882271536 0x8e5a887d68043) (w 0x2d4414a80df0029 0x86409f895312a2 0x312403281d50d82 0x65200ac1110906))) (q (q (w 0xf8c20d801d083e 0x760ee86f907d6 0x8411f8b510dd5 0x8611384830aa2) (w 0xa5c01f8023004d 0x1e52010c0210536 0x10a45c94023812a 0x9e00783cf0bbe)) (q (w 0x12016c00f1271 0x4c066801d0002 0x13542b285870302 0x217459183a5093e) (w 0x8b400a880915de 0x9c3b9890f0aa2 0x24944808227079e 0xb4414804100d6))))))) (q (q (q (q (w 0x7444f440158006 0x44400a801d908a 0xc41489010082 0x8200ac02d0d06) (w 0x120c2d18551102a 0x24c003402186ca 0x1463380010b9e 0x160f3836308da)) (q (w 0x200406880df1629 0x1ac2418a970022 0x64c0b9800a8023 0x40048087003e) (w 0x8a000c03103ce 0x1400080070786 0x6c404801d0186 0x2bbc26a85a310ba))) (q (q (w 0x10424f806b0222 0xf3c01387731202 0x5448d890f1052 0xb43418003005a) (w 0x6401280be8003 0x433f8005801e 0x4c09d8020800f 0x1ac40a801103a2)) (q (w 0x8b40888913125a 0x1dcc0008029123e 0x1c00c83cf004e 0x3c000802b001e) (w 0x20a2000c0010cfe 0xe00180190cfe 0x238c00b80291271 0x1e00780030002)))) (q (q (w 0x10403584310069 0xc000890f11be 0x1e003867f000e 0x1e00386830059) (w 0xc000800d0009 0x19fc00780070052 0xe 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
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
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755172 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3910 u114 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z849 1) 21),(R u101 Z1898 101),(R u121 Z2930 121)⟩,⟨⟨(R Z270 u5 5),(R Z4011 u60 60),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1157 85),Z2064,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨Z513,(R Z4138 u60 60),Z513,Z513⟩,(R u21 Z1467 21),Z2386,Z3525⟩,⟨Z671,(R u37 (R u1 Z1672 1) 37),Z2679,Z3758⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3933,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 (R u20 Z941 20) 27),(R u101 Z1940 101),(R u121 Z2973 121)⟩,⟨⟨(R Z350 u69 69),(R Z4047 u60 60),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u96 Z1216 96),(R (R Z2191 u44 44) u59 59),Z3327⟩,⟨⟨Z542,Z4154,Z542,Z542⟩,Z1518,Z2415,Z3591⟩,⟨Z734,Z1751,Z2753,Z3787⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3955,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R u20 Z1015 20) u28 28) u52 52),(R u101 Z2000 101),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z434 65),Z4095,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,Z2256,Z3432⟩,⟨(R (R Z588 u28 28) u44 44),(R u96 Z1542 96),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3651⟩,⟨Z775,Z1800,Z2812,Z3829⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3980,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u21 Z1085 21),Z2042,Z3211⟩,⟨⟨(R u42 Z475 42),Z4112,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u27 Z1358 27),(R u101 Z2313 101),Z3470⟩,⟨Z618,(R u96 Z1588 96),(R (R Z2565 u52 52) u58 58),Z3710⟩,⟨Z808,Z1854,Z2862,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3915 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R u65 Z875 65) 85),(R u37 Z1906 37),(R u121 Z2934 121)⟩,⟨⟨Z291,Z4015,Z291,Z291⟩,(R u85 Z1168 85),(R u57 Z2076 57),(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R u27 Z518 27),(R Z4142 u114 114),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u85 Z1482 85),Z2390,Z3563⟩,⟨(R Z693 u46 46),(R u101 (R u65 Z1698 65) 101),(R (R Z2696 u84 84) u114 114),Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3937 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u20 Z946 20),(R u37 Z1960 37),(R u121 Z3028 121)⟩,⟨⟨Z385,Z4080,Z385,Z385⟩,(R u96 Z1223 96),Z2201,Z3335⟩,⟨⟨Z551,Z4158,Z551,Z551⟩,(R Z1524 u32 32),Z2424,Z3602⟩,⟨Z747,Z1771,Z2767,Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3960,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1062 85),Z2019,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z450 65),Z4099,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1312 u28 28) u58 58),Z2266,Z3437⟩,⟨Z594,Z1553,(R u128 Z2464 128),Z3656⟩,⟨Z781,Z1811,Z2823,Z3835⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3994,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u85 Z1110 85),Z2048,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z480,Z4126,Z480,Z480⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2325,Z3491⟩,⟨(R Z639 u5 5),(R Z1605 u91 91),(R (R Z2616 u52 52) u59 59),Z3716⟩,⟨Z812,Z1868,(R (R Z2880 u52 52) u64 64),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3921,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u20 Z897 20),(R u37 Z1912 37),(R u121 Z2938 121)⟩,⟨⟨Z309,Z4038,Z309,Z309⟩,Z1180,(R Z2112 u106 106),(R u128 Z3311 128)⟩,⟨⟨(R u27 Z522 27),(R Z4146 u114 114),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u85 Z1490 85),Z2399,Z3569⟩,⟨Z704,(R u42 Z1723 42),(R u37 (R u21 Z2710 21) 37),Z3774⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3942,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z984 u84 84) u91 91),(R u37 Z1972 37),(R u128 Z3090 128)⟩,⟨⟨Z404,Z4086,Z404,Z404⟩,(R u57 (R u27 Z1239 27) 57),Z2217,Z3351⟩,⟨⟨(R Z564 u91 91),(R Z4162 u60 60),(R Z564 u91 91),(R Z564 u91 91)⟩,(R u96 Z1530 96),Z2428,Z3610⟩,⟨Z763,Z1782,Z2771,Z3818⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3971,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1069 85),Z2023,Z3158⟩,⟨⟨(R u42 Z463 42),Z4104,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1336,(R Z2270 u106 106),Z3446⟩,⟨Z607,(R u27 Z1570 27),(R u57 Z2490 57),Z3663⟩,⟨Z790,Z1822,Z2832,Z3861⟩⟩,⟨⟨⟨Z176,(R Z4001 u114 114),Z176,Z176⟩,(R u21 Z1133 21),Z2054,(R u128 Z3240 128)⟩,⟨⟨Z496,(R Z4130 u60 60),Z496,Z496⟩,Z1436,Z2375,Z3512⟩,⟨Z645,(R u128 (R u96 Z1645 96) 128),Z2636,Z3722⟩,⟨Z816,(R u37 (R Z1888 u5 5) 37),Z2908,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3928,(R u1 Z36 1),(R u1 Z36 1)⟩,Z908,(R u101 Z1935 101),(R u121 Z2942 121)⟩,⟨⟨Z334,Z4043,Z334,Z334⟩,(R u20 Z1194 20),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3321⟩,⟨⟨(R u27 Z531 27),Z4150,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1506,Z2409,Z3575⟩,⟨Z721,Z1728,(R u101 (R u85 Z2736 85) 101),Z3780⟩⟩,⟨⟨⟨Z88,Z3951,Z88,Z88⟩,(R u20 Z1001 20),(R u101 Z1988 101),Z3102⟩,⟨⟨(R u1 Z411 1),Z4090,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1268 121),Z2221,Z3410⟩,⟨⟨Z570,(R Z4166 u60 60),Z570,Z570⟩,(R u96 Z1537 96),Z2435,Z3641⟩,⟨Z771,Z1791,(R Z2801 u114 114),Z3825⟩⟩,⟨⟨⟨Z141,Z3976,Z141,Z141⟩,(R u21 Z1078 21),Z2029,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z471,Z4108,Z471,Z471⟩,Z1340,(R u37 Z2291 37),Z3454⟩,⟨Z614,(R Z1577 u32 32),Z2551,Z3680⟩,⟨(R Z801 u32 32),(R (R Z1842 u44 44) u52 52),Z2850,Z3874⟩⟩,⟨⟨⟨Z185,Z4007,Z185,Z185⟩,(R u21 Z1143 21),Z2060,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R Z507 u106 106),Z4134,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u21 Z1452 21),(R Z2381 u106 106),Z3519⟩,⟨(R Z665 u69 69),(R u128 (R u96 Z1651 96) 128),Z2644,Z3737⟩,⟨(R u96 Z822 96),(R u101 Z1892 101),(R u57 Z2926 57),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3911,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z862 65) 85),(R u101 Z1901 101),(R u121 Z2931 121)⟩,⟨⟨Z284,(R Z4012 u60 60),Z284,Z284⟩,(R u85 Z1159 85),(R u57 (R u42 Z2067 42) 57),(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u27 Z515 27),Z4139,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1470,Z2387,Z3540⟩,⟨Z674,(R u37 (R u1 Z1677 1) 37),Z2681,Z3759⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3934,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u20 Z943 20),Z1957,(R u121 Z2976 121)⟩,⟨⟨Z353,Z4048,Z353,Z353⟩,(R u96 Z1217 96),(R (R Z2193 u44 44) u59 59),Z3328⟩,⟨⟨Z543,Z4155,Z543,Z543⟩,Z1519,Z2417,Z3596⟩,⟨Z736,(R (R Z1763 u106 106) u114 114),Z2764,Z3789⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3957,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1046 21),Z2009,(R u57 Z3117 57)⟩,⟨⟨(R u65 Z437 65),Z4096,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1294,Z2257,Z3433⟩,⟨(R (R Z589 u28 28) u44 44),Z1543,(R (R Z2459 u46 46) u64 64),Z3652⟩,⟨Z776,Z1801,Z2813,Z3830⟩⟩,⟨⟨⟨Z156,Z3984,Z156,Z156⟩,(R u85 Z1103 85),Z2043,Z3226⟩,⟨⟨(R u42 Z477 42),Z4113,(R u42 Z477 42),(R u42 Z477 42)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u101 Z2316 101),Z3471⟩,⟨Z619,(R u96 Z1589 96),(R (R Z2567 u52 52) u58 58),Z3712⟩,⟨(R u96 Z809 96),Z1865,Z2863,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,Z883,(R u37 Z1908 37),(R u121 Z2935 121)⟩,⟨⟨Z293,Z4016,Z293,Z293⟩,(R u85 Z1169 85),(R u57 Z2080 57),(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨Z519,(R Z4143 u114 114),Z519,Z519⟩,(R u85 Z1484 85),Z2391,Z3564⟩,⟨(R Z694 u46 46),(R u101 (R u65 Z1703 65) 101),(R (R Z2697 u84 84) u114 114),Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3938,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u27 Z954 27),(R u37 Z1961 37),(R u121 Z3036 121)⟩,⟨⟨Z400,Z4083,Z400,Z400⟩,Z1224,Z2205,Z3337⟩,⟨⟨Z556,Z4159,Z556,Z556⟩,(R Z1526 u32 32),Z2425,Z3603⟩,⟨Z749,Z1773,Z2768,Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3962,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1065 85),Z2020,(R u121 Z3138 121)⟩,⟨⟨Z455,Z4100,Z455,Z455⟩,(R Z1313 u58 58),Z2267,Z3439⟩,⟨Z598,(R u27 Z1565 27),(R u128 Z2478 128),Z3658⟩,⟨Z784,Z1813,Z2824,Z3840⟩⟩,⟨⟨⟨Z163,Z3997,Z163,Z163⟩,Z1129,Z2049,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z486,Z4127,Z486,Z486⟩,(R (R u27 Z1367 27) u59 59),Z2359,Z3508⟩,⟨(R Z640 u5 5),(R u128 (R u96 Z1636 96) 128),(R (R Z2618 u52 52) u59 59),Z3718⟩,⟨(R u96 Z813 96),Z1869,(R (R Z2881 u52 52) u64 64),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3923,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u20 Z898 20),(R u101 Z1932 101),(R u121 Z2939 121)⟩,⟨⟨Z331,Z4040,Z331,Z331⟩,Z1182,(R u42 Z2126 42),Z3317⟩,⟨⟨(R u27 Z524 27),(R Z4147 u114 114),(R u27 Z524 27),(R u27 Z524 27)⟩,(R u85 Z1493 85),Z2401,Z3570⟩,⟨Z718,Z1724,(R u37 (R u21 Z2716 21) 37),Z3775⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3944,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u20 Z990 20),Z1983,(R u128 Z3091 128)⟩,⟨⟨Z405,(R Z4087 u114 114),Z405,Z405⟩,(R u57 Z1242 57),Z2218,Z3372⟩,⟨⟨Z565,Z4163,Z565,Z565⟩,Z1532,Z2429,Z3613⟩,⟨Z764,Z1785,Z2776,Z3820⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3972,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2025,Z3167⟩,⟨⟨(R u42 Z466 42),Z4105,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1337,(R Z2271 u106 106),Z3447⟩,⟨Z611,(R u27 Z1571 27),Z2511,Z3665⟩,⟨Z792,Z1831,Z2837,Z3866⟩⟩,⟨⟨⟨Z178,(R Z4002 u114 114),Z178,Z178⟩,(R u21 Z1140 21),Z2055,(R u128 Z3245 128)⟩,⟨⟨Z497,Z4131,Z497,Z497⟩,(R u96 Z1439 96),(R Z2376 u106 106),Z3514⟩,⟨Z647,(R u128 (R u96 Z1647 96) 128),Z2641,Z3724⟩,⟨(R u96 Z817 96),(R u101 Z1889 101),(R u57 Z2923 57),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3930,(R u1 Z37 1),(R u1 Z37 1)⟩,Z926,(R u101 Z1936 101),(R u121 Z2943 121)⟩,⟨⟨Z335,Z4044,Z335,Z335⟩,(R u20 Z1195 20),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3322⟩,⟨⟨(R u27 Z532 27),(R Z4151 u60 60),(R u27 Z532 27),(R u27 Z532 27)⟩,Z1507,Z2412,Z3577⟩,⟨Z722,(R u42 Z1729 42),(R u101 (R u85 Z2742 85) 101),Z3783⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3952,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z1995 101),Z3105⟩,⟨⟨(R u1 Z415 1),Z4092,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 Z1271 121),Z2222,Z3412⟩,⟨⟨Z576,Z4167,Z576,Z576⟩,(R u96 Z1538 96),Z2444,Z3644⟩,⟨Z772,Z1796,(R Z2802 u114 114),Z3826⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3977,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u21 Z1080 21),Z2030,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u42 Z472 42),Z4109,(R u42 Z472 42),(R u42 Z472 42)⟩,(R u27 Z1352 27),(R u37 Z2296 37),Z3456⟩,⟨Z615,(R u96 Z1582 96),Z2560,Z3689⟩,⟨Z804,(R (R Z1843 u44 44) u52 52),Z2855,Z3875⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4008,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u21 Z1144 21),Z2061,(R u128 Z3295 128)⟩,⟨⟨(R Z509 u106 106),Z4135,(R Z509 u106 106),(R Z509 u106 106)⟩,(R u21 Z1456 21),Z2382,Z3521⟩,⟨(R Z668 u69 69),(R u96 Z1653 96),Z2645,Z3739⟩,⟨(R u96 Z823 96),(R u101 Z1894 101),(R u57 Z2927 57),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3913,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z868 65) 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2932 121)⟩,⟨⟨Z287,Z4013,Z287,Z287⟩,(R u85 Z1166 85),(R u57 (R u42 Z2070 42) 57),(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨Z516,Z4140,Z516,Z516⟩,(R u85 Z1475 85),Z2388,Z3545⟩,⟨Z677,(R u37 (R u1 Z1678 1) 37),Z2690,Z3760⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3935,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 (R u20 Z944 20) 27),Z1958,(R u121 Z2979 121)⟩,⟨⟨Z366,Z4049,Z366,Z366⟩,Z1218,(R (R Z2194 u44 44) u59 59),Z3331⟩,⟨⟨Z545,(R Z4156 u60 60),Z545,Z545⟩,Z1520,Z2420,Z3598⟩,⟨Z741,Z1765,Z2765,Z3791⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3958 u60 60),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2011,(R u57 Z3118 57)⟩,⟨⟨(R u65 Z443 65),(R Z4097 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1310 u28 28) u58 58),Z2258,Z3434⟩,⟨(R (R Z590 u28 28) u44 44),Z1545,(R (R Z2460 u44 44) u64 64),Z3653⟩,⟨Z777,Z1808,Z2814,Z3832⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3991,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u85 Z1107 85),Z2044,Z3231⟩,⟨⟨(R u42 Z478 42),Z4124,(R u42 Z478 42),(R u42 Z478 42)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u101 Z2317 101),Z3473⟩,⟨Z621,Z1595,Z2594,Z3713⟩,⟨Z810,Z1866,Z2869,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3917,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u20 Z894 20),(R u37 Z1909 37),(R u121 Z2936 121)⟩,⟨⟨(R Z298 u69 69),Z4036,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1170 85),(R u121 Z2102 121),(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R u27 Z520 27),(R Z4144 u114 114),(R u27 Z520 27),(R u27 Z520 27)⟩,(R u85 Z1487 85),Z2392,Z3566⟩,⟨(R Z697 u46 46),(R u101 (R u65 Z1704 65) 101),(R (R Z2699 u84 84) u114 114),Z3764⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3939,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z956 27),(R u37 Z1969 37),(R u121 Z3037 121)⟩,⟨⟨Z401,Z4084,Z401,Z401⟩,(R u96 Z1228 96),Z2211,Z3339⟩,⟨⟨(R Z559 u91 91),Z4160,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u96 Z1527 96),Z2426,Z3604⟩,⟨Z754,Z1774,Z2769,Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3968,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1066 85),Z2021,(R u121 Z3144 121)⟩,⟨⟨Z459,Z4101,Z459,Z459⟩,(R (R Z1314 u28 28) u58 58),Z2268,Z3443⟩,⟨Z599,(R u27 Z1566 27),Z2483,Z3660⟩,⟨Z786,Z1814,Z2826,Z3841⟩⟩,⟨⟨⟨Z172,Z3998,Z172,Z172⟩,(R u21 Z1130 21),Z2050,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z488,Z4128,Z488,Z488⟩,(R u96 Z1432 96),Z2365,Z3509⟩,⟨(R Z642 u5 5),(R u128 (R u96 Z1639 96) 128),(R (R Z2619 u52 52) u59 59),Z3719⟩,⟨Z814,(R u37 Z1875 37),(R (R Z2884 u52 52) u64 64),Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3926,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u20 Z899 20),(R u101 Z1933 101),(R u121 Z2940 121)⟩,⟨⟨Z332,Z4041,Z332,Z332⟩,(R u20 Z1188 20),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3318⟩,⟨⟨(R u27 Z528 27),Z4148,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1496,Z2406,Z3572⟩,⟨Z719,(R u42 Z1726 42),(R u37 (R u21 Z2719 21) 37),Z3776⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3947,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u20 Z992 20),(R u101 Z1986 101),(R u128 Z3095 128)⟩,⟨⟨Z406,(R Z4088 u114 114),Z406,Z406⟩,(R u57 (R u27 Z1248 27) 57),Z2219,Z3375⟩,⟨⟨Z566,Z4164,Z566,Z566⟩,Z1533,Z2432,Z3620⟩,⟨Z765,Z1787,Z2777,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3973 u114 114),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,Z2026,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u42 Z469 42),(R Z4106 u114 114),(R u42 Z469 42),(R u42 Z469 42)⟩,Z1338,(R Z2272 u106 106),Z3449⟩,⟨Z612,(R u27 Z1572 27),Z2547,Z3668⟩,⟨Z795,(R (R Z1839 u44 44) u52 52),Z2838,Z3868⟩⟩,⟨⟨⟨Z180,Z4003,Z180,Z180⟩,(R u21 Z1141 21),Z2056,Z3263⟩,⟨⟨Z499,Z4132,Z499,Z499⟩,(R (R Z1444 u84 84) u91 91),(R Z2378 u106 106),Z3515⟩,⟨Z648,(R u128 (R u96 Z1648 96) 128),Z2642,Z3733⟩,⟨(R u96 Z819 96),(R u101 Z1890 101),(R u57 Z2924 57),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3931,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z932 u84 84) u114 114),(R u101 Z1937 101),(R u121 Z2944 121)⟩,⟨⟨Z343,Z4045,Z343,Z343⟩,(R u20 Z1201 20),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3323⟩,⟨⟨Z534,Z4152,Z534,Z534⟩,Z1510,Z2413,Z3578⟩,⟨Z723,(R u42 Z1732 42),(R u101 (R u85 Z2745 85) 101),Z3784⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3953 u114 114),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),(R u101 Z1996 101),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z417 1),Z4093,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1280 121),Z2254,Z3415⟩,⟨(R Z586 u28 28),(R u96 Z1539 96),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3645⟩,⟨Z773,Z1797,Z2806,Z3827⟩⟩,⟨⟨⟨Z150,(R Z3978 u60 60),Z150,Z150⟩,(R u21 Z1081 21),Z2031,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z473,Z4110,Z473,Z473⟩,(R u27 Z1353 27),(R Z2299 u46 46),Z3458⟩,⟨Z616,(R u96 Z1583 96),(R (R Z2562 u52 52) u58 58),Z3707⟩,⟨Z805,(R (R Z1844 u44 44) u52 52),Z2856,Z3876⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4009,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1154,Z2062,(R u128 Z3296 128)⟩,⟨⟨(R Z510 u106 106),Z4136,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u21 Z1461 21),Z2383,Z3522⟩,⟨(R Z669 u69 69),Z1659,Z2646,Z3752⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1895 101),(R u57 Z2928 57),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3914,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R u65 Z873 65) 85),Z1905,(R u121 Z2933 121)⟩,⟨⟨Z288,Z4014,Z288,Z288⟩,(R u85 Z1167 85),(R u57 (R u42 Z2074 42) 57),(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨Z517,(R Z4141 u114 114),Z517,Z517⟩,(R u85 Z1481 85),Z2389,Z3551⟩,⟨Z683,(R u101 (R u65 Z1692 65) 101),(R (R Z2695 u84 84) u114 114),Z3761⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3936,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u27 (R u20 Z945 20) 27),(R u37 Z1959 37),(R u121 Z3027 121)⟩,⟨⟨Z382,Z4079,Z382,Z382⟩,(R u96 Z1222 96),(R (R Z2195 u44 44) u59 59),Z3333⟩,⟨⟨Z547,(R Z4157 u60 60),Z547,Z547⟩,(R Z1521 u32 32),Z2421,Z3601⟩,⟨Z743,Z1770,Z2766,Z3792⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3959,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1060 85),Z2016,(R u57 Z3124 57)⟩,⟨⟨(R u65 Z449 65),(R Z4098 u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1311 u28 28) u58 58),Z2259,Z3436⟩,⟨(R (R Z591 u28 28) u44 44),Z1546,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3654⟩,⟨Z779,Z1809,Z2815,Z3833⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3993,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u85 Z1108 85),Z2047,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u42 Z479 42),(R Z4125 u114 114),(R u42 Z479 42),(R u42 Z479 42)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u101 Z2322 101),Z3475⟩,⟨Z622,Z1599,(R (R Z2615 u52 52) u59 59),Z3715⟩,⟨(R u96 Z811 96),Z1867,Z2875,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3919,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u20 Z896 20),(R u37 Z1911 37),(R u121 Z2937 121)⟩,⟨⟨Z308,Z4037,Z308,Z308⟩,(R u85 Z1171 85),(R u121 Z2106 121),(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨Z521,(R (R Z4145 u60 60) u114 114),Z521,Z521⟩,(R u85 Z1488 85),Z2394,Z3568⟩,⟨Z698,Z1712,Z2700,Z3769⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3940,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z983 u84 84) u91 91),(R u37 Z1970 37),(R u121 Z3039 121)⟩,⟨⟨Z403,Z4085,Z403,Z403⟩,Z1235,Z2214,Z3341⟩,⟨⟨(R Z562 u91 91),Z4161,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u96 Z1529 96),Z2427,Z3608⟩,⟨Z761,Z1775,Z2770,Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3969,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1068 85),Z2022,Z3155⟩,⟨⟨Z460,Z4102,Z460,Z460⟩,Z1335,Z2269,Z3445⟩,⟨Z606,Z1569,Z2488,Z3661⟩,⟨Z788,Z1818,Z2829,Z3854⟩⟩,⟨⟨⟨Z174,Z4000,Z174,Z174⟩,(R u21 Z1131 21),Z2053,(R Z3237 u59 59)⟩,⟨⟨Z491,Z4129,Z491,Z491⟩,(R u96 Z1433 96),Z2370,Z3510⟩,⟨(R Z644 u5 5),(R u128 (R u96 Z1641 96) 128),Z2630,Z3721⟩,⟨(R u96 Z815 96),(R u37 Z1879 37),(R (R Z2885 u52 52) u64 64),Z3885⟩⟩⟩,⟨⟨⟨⟨Z35,Z3927,Z35,Z35⟩,Z903,(R u101 Z1934 101),(R u121 Z2941 121)⟩,⟨⟨Z333,(R Z4042 u114 114),Z333,Z333⟩,(R u20 Z1189 20),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3319⟩,⟨⟨(R u27 Z529 27),Z4149,(R u27 Z529 27),(R u27 Z529 27)⟩,Z1500,Z2408,Z3574⟩,⟨Z720,(R u42 Z1727 42),(R u37 (R u21 Z2720 21) 37),Z3778⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3949,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u20 Z995 20),(R u101 Z1987 101),(R u128 Z3096 128)⟩,⟨⟨(R u1 Z408 1),Z4089,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 (R u27 Z1251 27) 57),Z2220,Z3380⟩,⟨⟨Z567,(R Z4165 u60 60),Z567,Z567⟩,Z1536,Z2433,Z3632⟩,⟨Z769,Z1788,Z2778,Z3824⟩⟩,⟨⟨⟨Z139,Z3974,Z139,Z139⟩,(R u21 Z1077 21),Z2028,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z470,Z4107,Z470,Z470⟩,Z1339,(R Z2275 u106 106),Z3451⟩,⟨Z613,Z1573,Z2548,Z3670⟩,⟨(R Z798 u32 32),(R Z1840 u44 44),Z2849,Z3873⟩⟩,⟨⟨⟨Z182,Z4004,Z182,Z182⟩,(R u21 Z1142 21),Z2058,(R u128 Z3291 128)⟩,⟨⟨Z502,(R Z4133 u114 114),Z502,Z502⟩,(R u21 Z1449 21),(R Z2380 u106 106),Z3517⟩,⟨Z656,(R u128 (R u96 Z1650 96) 128),Z2643,Z3735⟩,⟨(R u96 Z820 96),(R u101 Z1891 101),(R u57 Z2925 57),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3932 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,Z936,(R u101 Z1938 101),(R u121 Z2945 121)⟩,⟨⟨Z344,Z4046,Z344,Z344⟩,(R Z1206 u32 32),Z2170,Z3325⟩,⟨⟨Z539,Z4153,Z539,Z539⟩,Z1517,Z2414,Z3579⟩,⟨Z724,Z1735,(R u101 (R u85 Z2746 85) 101),Z3786⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3954,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R u20 Z1014 20) u28 28) u52 52),(R u101 Z1997 101),(R u57 Z3111 57)⟩,⟨⟨Z429,Z4094,Z429,Z429⟩,(R Z1282 u91 91),Z2255,Z3427⟩,⟨(R Z587 u44 44),(R u96 Z1540 96),(R (R Z2457 u44 44) u46 46),Z3649⟩,⟨Z774,Z1799,Z2811,Z3828⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3979,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u21 Z1083 21),Z2034,Z3209⟩,⟨⟨(R u42 Z474 42),(R Z4111 u60 60),(R u42 Z474 42),(R u42 Z474 42)⟩,(R u27 Z1355 27),(R u101 Z2311 101),Z3467⟩,⟨Z617,(R u96 Z1587 96),(R (R Z2563 u52 52) u58 58),Z3708⟩,⟨(R u96 Z806 96),Z1850,Z2859,Z3877⟩⟩,⟨⟨⟨Z247,Z4010,Z247,Z247⟩,(R u85 Z1156 85),Z2063,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨Z512,Z4137,Z512,Z512⟩,(R u21 Z1462 21),Z2385,Z3524⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1666 1) 37),Z2678,Z3756⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1896 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3909⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
