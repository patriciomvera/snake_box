import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2755178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83572547584016) (lf 57349) (lf 57349)) (lf 15906250925) (lf 101553310987325458780586000) (lf 16712114357)) (node (node (lf 43432789811215) (lf 15771877406) (lf 43432789811215) (lf 43432789811215)) (lf 170428463464486) (lf 745555) (lf 3195139)) (node (node (lf 87421443301523) (lf 17047249022) (lf 87421443301523) (lf 87421443301523)) (lf 1144019321196232862) (lf 6913040483) (lf 3408183)) (node (lf 1843345) (lf 7969930299079227113608) (lf 62129856897103) (lf 3539297))) (node (node (node (lf 2483101701) (lf 138548129792016) (lf 2483101701) (lf 2483101701)) (lf 11879702695) (lf 132506252353681) (lf 1121531563521802424)) (node (node (lf 10134659219) (lf 819235) (lf 10134659219) (lf 10134659219)) (lf 12685107355) (lf 8389402701) (lf 3244301)) (node (node (lf 14563877001) (lf 131955757547606) (lf 14563877001) (lf 14563877001)) (lf 1859779) (lf 1612349146650951718) (lf 3178821)) (node (lf 6778298373) (lf 1925327) (lf 140203773452463) (lf 3539303))) (node (node (node (lf 4764803079) (lf 131951596797976) (lf 4764803079) (lf 4764803079)) (lf 16174686383) (lf 186922480205844) (lf 17114816699)) (node (node (lf 29138736029701) (lf 12080144436) (lf 29138736029701) (lf 29138736029701)) (lf 11658900734476825231388) (lf 69825498701855) (lf 3326235)) (node (node (lf 1286173) (lf 16643981412) (lf 1286173) (lf 1286173)) (lf 56630687899719) (lf 131957033582792) (lf 3195211)) (node (lf 3288653861) (lf 1695823) (lf 132507192074449) (lf 3539313))) (node (node (node (lf 4899020807) (lf 15771861020) (lf 4899020807) (lf 4899020807)) (lf 33538661720085) (lf 9076798001593970114710) (lf 69827243532351)) (node (node (lf 1677910035) (lf 14362894422) (lf 1677910035) (lf 1677910035)) (lf 139100905906333) (lf 140202833862863) (lf 3260715)) (node (node (lf 10671595673) (lf 17047576702) (lf 10671595673) (lf 10671595673)) (lf 127008023044231) (lf 62129722662957) (lf 3473751)) (node (lf 1433763) (lf 16040845519) (lf 2056437) (lf 3277179)))) (node (node (node (node (lf 9518817198302440767492) (lf 10939924496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906349229) (lf 132506252353743) (lf 16712130775)) (node (node (lf 113811198828687) (lf 139648580960286) (lf 113811198828687) (lf 113811198828687)) (lf 1396149972701069334) (lf 14698569883) (lf 3293443)) (node (node (lf 118207768879239) (lf 126457259802696) (lf 118207768879239) (lf 118207768879239)) (lf 1548473) (lf 59930162274341) (lf 3522871)) (node (lf 417827) (lf 647245) (lf 69826438291503) (lf 3342691))) (node (node (node (lf 4630683653) (lf 10200834072) (lf 4630683653) (lf 4630683653)) (lf 16040452263) (lf 712787) (lf 2056315)) (node (node (lf 14161240211) (lf 876579) (lf 14161240211) (lf 14161240211)) (lf 9224227824150620029082) (lf 630813) (lf 3522833)) (node (node (lf 32437673631771) (lf 15033204832) (lf 32437673631771) (lf 32437673631771)) (lf 4899512325) (lf 131407143297191) (lf 3342661)) (node (lf 94569074278532) (lf 1679437) (lf 1974385) (lf 3309933))) (node (node (node (lf 10134560903) (lf 86871887822876) (lf 10134560903) (lf 10134560903)) (lf 1080961229026328720) (lf 1540282755446358038) (lf 68727732019261)) (node (node (lf 1946329093) (lf 123157382692916) (lf 1946329093) (lf 1946329093)) (lf 103916399665309) (lf 69825364418639) (lf 3227941)) (node (node (lf 12684861595) (lf 15772467302) (lf 12684861595) (lf 12684861595)) (lf 56630687883271) (lf 1925227) (lf 3342667)) (node (lf 162730942447652) (lf 6375989319) (lf 1085498367919587504) (lf 3506547))) (node (node (node (lf 1677860873) (lf 139648446742556) (lf 1677860873) (lf 1677860873)) (lf 11363464594523139899412) (lf 136903762043081) (lf 1720444884831944766)) (node (node (lf 47830836387863) (lf 1597540) (lf 47830836387863) (lf 47830836387863)) (lf 8523341883) (lf 140202699579599) (lf 3457327)) (node (node (lf 10671562897) (lf 138555109113976) (lf 10671562897) (lf 10671562897)) (lf 40136939708425) (lf 68726792429613) (lf 3244381)) (node (lf 1925307) (lf 53331750412361) (lf 2056439) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 109960827043856) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 132505178579145) (lf 2039929)) (node (node (lf 10035389073414974177288) (lf 1335363) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 16711622809) (lf 8389402715) (lf 3449251)) (node (node (lf 1253401) (lf 136352864600136) (lf 1253401) (lf 1253401)) (lf 1597507) (lf 13134568224772871192612) (lf 3244349)) (node (lf 1466531) (lf 876635) (lf 110621361574202983892762670) (lf 3457381))) (node (node (node (lf 13221568645) (lf 13087473688) (lf 13221568645) (lf 13221568645)) (lf 1450033) (lf 5839151123) (lf 8523833435)) (node (node (lf 29138736029715) (lf 16107044899) (lf 29138736029715) (lf 29138736029715)) (lf 68723570860061) (lf 1826911) (lf 3375385)) (node (node (lf 102815008792731) (lf 131956428636256) (lf 102815008792731) (lf 102815008792731)) (lf 97926681079912863791333380) (lf 9076843046387410583718) (lf 3342663)) (node (lf 319495) (lf 630853) (lf 62129722499121) (lf 3285391))) (node (node (node (lf 11208417415) (lf 10469531676) (lf 11208417415) (lf 11208417415)) (lf 3557187603) (lf 119311441748167) (lf 139105000128748)) (node (node (lf 99516071190675) (lf 15772057652) (lf 99516071190675) (lf 99516071190675)) (lf 12685058205) (lf 105784551419033653416149022) (lf 3408169)) (node (node (lf 10551960982613777399830) (lf 139653412798566) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 118211393167559) (lf 1007723) (lf 3375445)) (node (lf 385069) (lf 6375989263) (lf 1007715) (lf 3408249))) (node (node (node (lf 79791760533807327459983364) (lf 10603749406) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 9002857885867424759956) (lf 123709622395033) (lf 1148555360443678942)) (node (node (lf 2080563219) (lf 1597547) (lf 2080563219) (lf 2080563219)) (lf 8523341855) (lf 9371954918371161129118) (lf 3244337)) (node (lf 1843359) (lf 12101424440460528091144) (lf 139104396091597) (lf 3318163)) (node (lf 4094042157) (lf 53331750395977) (lf 2056419) (lf 3539325)))) (node (node (node (node (lf 1335443) (lf 126453501706256) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 132505178579089) (lf 3080313)) (node (node (lf 3422724115) (lf 14362001443) (lf 3422724115) (lf 3422724115)) (lf 8254890043) (lf 8389353501) (lf 3383707)) (node (node (lf 1261021641035644936) (lf 14362116182) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 811075) (lf 61029808136231) (lf 3277119)) (node (lf 3020201989) (lf 1794253) (lf 140203907735759) (lf 3408231))) (node (node (node (lf 13221798021) (lf 10201366552) (lf 13221798021) (lf 13221798021)) (lf 7583703085) (lf 680005) (lf 17114833147)) (node (node (lf 3556941843) (lf 16912449571) (lf 3556941843) (lf 3556941843)) (lf 68723570745373) (lf 69825498701911) (lf 3490073)) (node (node (lf 981871590655615122) (lf 15435874404) (lf 981871590655615122) (lf 981871590655615122)) (lf 1630279) (lf 132506789404873) (lf 3457353)) (node (lf 6912532487) (lf 14027432133) (lf 1657386792661942320) (lf 3408241))) (node (node (node (lf 1122313) (lf 123155772080156) (lf 1122313) (lf 1122313)) (lf 12148170899) (lf 8191327264458147414166) (lf 1139548161054703804)) (node (node (lf 99516339626117) (lf 139650057355316) (lf 99516339626117) (lf 99516339626117)) (lf 16980091037) (lf 123710025195679) (lf 3522857)) (node (node (lf 10671546511) (lf 16644923512) (lf 10671546511) (lf 10671546511)) (lf 118210990497927) (lf 2056427) (lf 3539285)) (node (lf 10994736881380318609442) (lf 14966989007) (lf 811059) (lf 3506553))) (node (node (node (lf 684626317392527492) (lf 123155906297886) (lf 684626317392527492) (lf 684626317392527492)) (lf 4228276263) (lf 1117012018962432152) (lf 1148553160883421374)) (node (node (lf 47830836371463) (lf 16644595832) (lf 47830836371463) (lf 47830836371463)) (lf 12819226783) (lf 193520556818512) (lf 3473717)) (node (lf 15100780689) (lf 114912455614661) (lf 1080994218401956012) (lf 3440993)) (node (lf 4094009357) (lf 53331750363153) (lf 1859763) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 85771570872336) (lf 155653) (lf 155653)) (lf 12684992677) (lf 123709085573321) (lf 16980549813)) (node (node (lf 9961593105864873598982) (lf 131951999451166) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 170428463464470) (lf 1007707) (lf 3227907)) (node (node (lf 118207768879251) (lf 117661166649416) (lf 118207768879251) (lf 118207768879251)) (lf 1564857) (lf 106993846205060452603936802) (lf 3424567)) (node (lf 1335331) (lf 8560262138234951729288) (lf 69826572574799) (lf 3162467))) (node (node (node (lf 4630585349) (lf 139647641436176) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 8265082710607389065360) (lf 9187586568371679461560)) (node (node (lf 10403094675) (lf 1335396) (lf 10403094675) (lf 10403094675)) (lf 12819325083) (lf 6510190621) (lf 3211535)) (node (node (lf 7969822186296669536392) (lf 136353804124246) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1613893) (lf 131407277777095) (lf 3227973)) (node (lf 55528894275589) (lf 1794243) (lf 9372026984762366017742) (lf 3178861))) (node (node (node (lf 2617434119) (lf 136349643374616) (lf 2617434119) (lf 2617434119)) (lf 11879686289) (lf 1761367) (lf 9372081034554964132026)) (node (node (lf 1677893637) (lf 13087703092) (lf 1677893637) (lf 1677893637)) (lf 12685107381) (lf 69825364451415) (lf 3490079)) (node (node (lf 4093878299) (lf 16912449636) (lf 4093878299) (lf 4093878299)) (lf 47833655336967) (lf 136355080093896) (lf 3244363)) (node (lf 2617548809) (lf 5436465223) (lf 132507192074417) (lf 3359091))) (node (node (node (lf 13745036271621) (lf 131951865233436) (lf 13745036271621) (lf 13745036271621)) (lf 1387141674136125476) (lf 123709622509769) (lf 69826438225983)) (node (node (lf 47830433718291) (lf 15033172035) (lf 47830433718291) (lf 47830433718291)) (lf 9298010295745849426076) (lf 140202833862815) (lf 3309867)) (node (node (lf 10671595665) (lf 136355548954736) (lf 10671595665) (lf 10671595665)) (lf 7896134315035445444742) (lf 68727060930637) (lf 3490135)) (node (lf 1532079) (lf 16040714383) (lf 2007267) (lf 3309947)))) (node (node (node (node (lf 1106053) (lf 98965710602256) (lf 1106053) (lf 1106053)) (lf 15906218125) (lf 123709085573265) (lf 17114783975)) (node (node (lf 927828394321764486) (lf 12080021539) (lf 927828394321764486) (lf 927828394321764486)) (lf 12416622745) (lf 16846119067) (lf 3326211)) (node (node (lf 118208171532435) (lf 13422649416) (lf 118208171532435) (lf 118208171532435)) (lf 1548465) (lf 1603340847750594628) (lf 3359035)) (node (lf 811043) (lf 745549) (lf 69826438094895) (lf 3375461))) (node (node (node (lf 4630814725) (lf 10939990040) (lf 4630814725) (lf 4630814725)) (lf 16040583343) (lf 745555) (lf 8523849851)) (node (node (lf 7748434236364146507923) (lf 1925155) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1548349) (lf 1024029) (lf 3490067)) (node (node (lf 50029859676187) (lf 126458870415456) (lf 50029859676187) (lf 50029859676187)) (lf 55530236715013) (lf 9076870068535266394310) (lf 3211591)) (node (lf 1368103) (lf 5436448837) (lf 62129856946257) (lf 3342701))) (node (node (node (lf 11208302727) (lf 10469269532) (lf 11208302727) (lf 11208302727)) (lf 1466419) (lf 1540278906820018198) (lf 8389615677)) (node (node (lf 3557007381) (lf 12080414772) (lf 3557007381) (lf 3557007381)) (lf 139100906021045) (lf 52232641437727) (lf 3309861)) (node (node (lf 846763051944411276) (lf 131956831289446) (lf 846763051944411276) (lf 846763051944411276)) (lf 98530627489893313900199942) (lf 893035) (lf 3359055)) (node (lf 162730271342600) (lf 7449731143) (lf 1085498367919390896) (lf 3539315))) (node (node (node (lf 40133852274697) (lf 10603487262) (lf 40133852274697) (lf 40133852274697)) (lf 1387141674136010772) (lf 119311441666201) (lf 1720444884026638398)) (node (node (lf 1677910023) (lf 15435874371) (lf 1677910023) (lf 1677910023)) (lf 69823216705567) (lf 122609976598687) (lf 3522863)) (node (node (lf 1302681) (lf 139654620758136) (lf 1302681) (lf 1302681)) (lf 44535120453641) (lf 110016382146554406048989228) (lf 3277149)) (node (lf 1053944579064430754) (lf 62127843434569) (lf 2023651) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 117657408552976) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 114912724066449) (lf 3080313)) (node (node (lf 10035389090457605750796) (lf 1597603) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 136351858458776) (lf 6510305309) (lf 3482023)) (node (node (lf 13745439023113) (lf 138551887888456) (lf 13745439023113) (lf 13745439023113)) (lf 565315) (lf 1603340847750348836) (lf 3277117)) (node (lf 1859747) (lf 12175328519692063703106) (lf 140203907735783) (lf 3506533))) (node (node (node (lf 10000375941) (lf 109961363914776) (lf 10000375941) (lf 10000375941)) (lf 3288719377) (lf 14698602707) (lf 8523833403)) (node (node (lf 1677893651) (lf 16107462768) (lf 1677893651) (lf 1677893651)) (lf 33538661785629) (lf 53332690034775) (lf 3408153)) (node (node (lf 120407194837147) (lf 136354475212896) (lf 120407194837147) (lf 120407194837147)) (lf 112713432342661) (lf 9076870068535266164902) (lf 3375433)) (node (lf 843815) (lf 7315497029) (lf 1657386792662171728) (lf 3309935))) (node (node (node (lf 13355901063) (lf 13087506460) (lf 13355901063) (lf 13355901063)) (lf 483379) (lf 122610110881991) (lf 1139548161054703804)) (node (node (lf 99516339626131) (lf 131953475846196) (lf 99516339626131) (lf 99516339626131)) (lf 16980091061) (lf 105785658228184424664121374) (lf 3424553)) (node (node (lf 10551960982613777367054) (lf 16107044971) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 127007486189767) (lf 1941739) (lf 3391829)) (node (lf 483373) (lf 7449731087) (lf 1007699) (lf 3424633))) (node (node (node (lf 110511187370119) (lf 13087522846) (lf 110511187370119) (lf 110511187370119)) (lf 9002839869819446395028) (lf 136904298930329) (lf 1148555360443678910)) (node (node (lf 47830836371475) (lf 16107044931) (lf 47830836371475) (lf 47830836371475)) (lf 11732696719070832476190) (lf 9371950412022486253726) (lf 3260721)) (node (lf 1286297) (lf 1477220814650114056) (lf 139104396091565) (lf 3342687)) (node (lf 7315267629) (lf 62127843418185) (lf 2056403) (lf 3359103)))) (node (node (node (node (lf 1597587) (lf 15771762704) (lf 1597587) (lf 1597587)) (lf 4228243471) (lf 132506252353737) (lf 3080313)) (node (node (lf 1812127763) (lf 14362632278) (lf 1812127763) (lf 1812127763)) (lf 8254906427) (lf 794701) (lf 3178761)) (node (node (lf 153933305790472) (lf 126458199326806) (lf 153933305790472) (lf 153933305790472)) (lf 1614019) (lf 1612349146651181126) (lf 3326271)) (node (lf 6778363941) (lf 1925325) (lf 140203907735727) (lf 3424615))) (node (node (node (lf 7231862348606289805445) (lf 126454038577176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7583703057) (lf 679957) (lf 16980599003)) (node (node (lf 15944596496389) (lf 16912769148) (lf 15944596496389) (lf 15944596496389)) (lf 11658617006051033448476) (lf 53332690001951) (lf 3522841)) (node (node (lf 981886983952629915) (lf 876644) (lf 981886983952629915) (lf 981886983952629915)) (lf 47834058006599) (lf 136904835915977) (lf 3490121)) (node (lf 95668720124038) (lf 15906513101) (lf 1657386792527724592) (lf 3441009))) (node (node (node (lf 1140924423) (lf 10469802012) (lf 1140924423) (lf 1140924423)) (lf 837768498751226002) (lf 9076798002144061571222) (lf 139104597409980)) (node (node (lf 702645114753925252) (lf 13422362691) (lf 702645114753925252) (lf 702645114753925252)) (lf 103915996946589) (lf 123710025162959) (lf 3162411)) (node (node (lf 12819095703) (lf 16912449643) (lf 12819095703) (lf 12819095703)) (lf 127007083520135) (lf 1941613) (lf 3359063)) (node (lf 1433773) (lf 16040730831) (lf 679987) (lf 3539321))) (node (node (node (lf 9887797121271134789636) (lf 10604019742) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4228276247) (lf 9150593986187843141784) (lf 9408965512754617893054)) (node (node (lf 5838725143) (lf 16912449603) (lf 5838725143) (lf 5838725143)) (lf 17114325167) (lf 15101321433) (lf 3506485)) (node (lf 1843357) (lf 114912455614601) (lf 1135037413930401964) (lf 3473761)) (node (lf 7315365933) (lf 62127843385361) (lf 1728691) (lf 3473791))))) (node (node (node (node (node (lf 155655) (lf 86871082516496) (lf 155655) (lf 155655)) (lf 11611185293) (lf 132505178595529) (lf 17114800375)) (node (node (lf 113810124972175) (lf 136350046027806) (lf 113810124972175) (lf 113810124972175)) (lf 170427658059798) (lf 14967070931) (lf 3252619)) (node (node (lf 87421443301511) (lf 123158724870216) (lf 87421443301511) (lf 87421443301511)) (lf 1564849) (lf 59930162520133) (lf 3473719)) (node (lf 303139) (lf 8560262142083443769480) (lf 69826572574767) (lf 3228003))) (node (node (node (lf 1409392645) (lf 85772107743256) (lf 1409392645) (lf 1409392645)) (lf 12819226791) (lf 8855378520966094717072) (lf 1121531562716496056)) (node (node (lf 10403111059) (lf 15435874339) (lf 10403111059) (lf 10403111059)) (lf 12550824091) (lf 8389402653) (lf 3244303)) (node (node (lf 1269787) (lf 138552827412566) (lf 1269787) (lf 1269787)) (lf 5167980613) (lf 128108608413863) (lf 3260741)) (node (lf 88255274414894044026257412) (lf 1925339) (lf 8855513644349823500462) (lf 3195245))) (node (node (node (lf 4764917767) (lf 138548666662936) (lf 4764917767) (lf 4764917767)) (lf 16174686381) (lf 52232641372183) (lf 2072701)) (node (node (lf 3556974613) (lf 109963242962996) (lf 3556974613) (lf 3556974613)) (lf 12685107357) (lf 52232909938719) (lf 3522847)) (node (node (lf 1946329101) (lf 17046683748) (lf 1946329101) (lf 1946329101)) (lf 56629748359175) (lf 1117024664621465800) (lf 3260747)) (node (lf 3288653833) (lf 6376005711) (lf 132507057856721) (lf 3391859))) (node (node (node (lf 1677795333) (lf 136349911810076) (lf 1677795333) (lf 1677795333)) (lf 1387141674136125460) (lf 136904298930391) (lf 1720444884832075870)) (node (node (lf 17044108140551) (lf 15033983072) (lf 17044108140551) (lf 17044108140551)) (lf 1564735) (lf 140202699612375) (lf 3326251)) (node (node (lf 1302685) (lf 138554572243056) (lf 1302685) (lf 1302685)) (lf 8486430125394151096454) (lf 68727060930605) (lf 3539287)) (node (lf 1925295) (lf 8781650092566125265038) (lf 2007251) (lf 3342715)))) (node (node (node (node (lf 1204357) (lf 9664225296) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 132505178595473) (lf 17114783959)) (node (node (lf 927837191354318991) (lf 12080930868) (lf 927837191354318991) (lf 927837191354318991)) (lf 16711622837) (lf 1126021967331868826) (lf 3350935)) (node (node (lf 118208171532423) (lf 15772221512) (lf 118208171532423) (lf 118208171532423)) (lf 1515697) (lf 1603340847750594596) (lf 3391803)) (node (lf 1351843) (lf 745551) (lf 110620845065368920025317422) (lf 3391845))) (node (node (node (lf 10000343173) (lf 98966247473176) (lf 10000343173) (lf 10000343173)) (lf 16040452239) (lf 679955) (lf 8389615707)) (node (node (lf 1220629) (lf 1335403) (lf 1220629) (lf 1220629)) (lf 33539064504349) (lf 8389238813) (lf 3178773)) (node (node (lf 10404368998033204142098) (lf 15033262176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 6778626117) (lf 9076870068535266394278) (lf 3227975)) (node (lf 385063) (lf 663629) (lf 62129856946225) (lf 3211631))) (node (node (node (lf 13355786375) (lf 10940022812) (lf 13355786375) (lf 13355786375)) (lf 434227) (lf 1540282755446259734) (lf 8389500989)) (node (node (lf 3556941829) (lf 126455917625396) (lf 3556941829) (lf 3556941829)) (lf 139100906021021) (lf 69825364418591) (lf 3326245)) (node (node (lf 1302559) (lf 136354877866086) (lf 1302559) (lf 1302559)) (lf 98531217785703672605851654) (lf 909419) (lf 3178833)) (node (lf 162730942447624) (lf 5302181903) (lf 1085498367650955440) (lf 3252619))) (node (node (node (lf 4899086345) (lf 10940039198) (lf 4899086345) (lf 4899086345)) (lf 6936804533563976614036) (lf 136903762043033) (lf 14093884496544365527102)) (node (node (lf 47830433718279) (lf 15436636262) (lf 47830433718279) (lf 47830433718279)) (lf 4228243487) (lf 140202699579551) (lf 3178801)) (node (node (lf 15100797081) (lf 139654889193596) (lf 15100797081) (lf 15100797081)) (lf 1477224663142154308) (lf 110016824881924623630434348) (lf 3342685)) (node (lf 1417261) (lf 62128917192783) (lf 2023635) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 123154966773776) (lf 1335431) (lf 1335431)) (lf 4228243495) (lf 132506252353741) (lf 3080313)) (node (node (lf 7674638247921714299016) (lf 13422362659) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228358203) (lf 1024091) (lf 3514795)) (node (node (lf 1261021641035644936) (lf 139651399532616) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 581699) (lf 1892455) (lf 3326269)) (node (lf 1351717) (lf 1695949) (lf 132507192058063) (lf 3539301))) (node (node (node (lf 11074117765) (lf 117657945423896) (lf 11074117765) (lf 11074117765)) (lf 7583703087) (lf 14430134419) (lf 8255135803)) (node (node (lf 29139004465171) (lf 16643981347) (lf 29139004465171) (lf 29139004465171)) (lf 68723570810925) (lf 69825498701915) (lf 3424537)) (node (node (lf 120407060603027) (lf 138553498501216) (lf 120407060603027) (lf 120407060603027)) (lf 109964384813188) (lf 9076870067985174806694) (lf 3408201)) (node (lf 6912532487) (lf 893005) (lf 1657386792662171696) (lf 3342703))) (node (node (node (lf 13356032135) (lf 109961632350236) (lf 13356032135) (lf 13356032135)) (lf 417811) (lf 119311441649815) (lf 139105000128700)) (node (node (lf 99516339658901) (lf 136351522422836) (lf 99516339658901) (lf 99516339658901)) (lf 12684992669) (lf 123710025195735) (lf 3457321)) (node (node (lf 10671579287) (lf 16108052592) (lf 10671579287) (lf 10671579287)) (lf 113812943986823) (lf 1958123) (lf 3473749)) (node (lf 385059) (lf 100949364644900102929432590) (lf 1007667) (lf 3449251))) (node (node (node (lf 110511187370117) (lf 109961766567966) (lf 110511187370117) (lf 110511187370117)) (lf 9002857884217955877012) (lf 136903761928345) (lf 1148555360443547838)) (node (node (lf 5838659603) (lf 16107724912) (lf 5838659603) (lf 5838659603)) (lf 12819325087) (lf 1843297) (lf 3375413)) (node (lf 15100780697) (lf 1477224663142154248) (lf 132507057627309) (lf 3375457)) (node (lf 4094009381) (lf 62128917192781) (lf 2056371) (lf 3383707)))) (node (node (node (node (lf 873787397950718084) (lf 131951059927056) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449600047) (lf 123709085524113) (lf 1121531563521933528)) (node (node (lf 3422740499) (lf 15033172003) (lf 3422740499) (lf 3422740499)) (lf 94905178124558541550665754) (lf 1024097) (lf 3211529)) (node (node (lf 153933305774088) (lf 14362173526) (lf 153933305774088) (lf 153933305774088)) (lf 1630403) (lf 1612349146651181094) (lf 3350935)) (node (lf 3557072901) (lf 1695939) (lf 132507191861423) (lf 3457383))) (node (node (node (lf 1543577607) (lf 10201423896) (lf 1543577607) (lf 1543577607)) (lf 11216124826914795126800) (lf 5570600981) (lf 16980598971)) (node (node (lf 29139004497941) (lf 17046683683) (lf 29139004497941) (lf 29139004497941)) (lf 11658900734477227950108) (lf 69825498701903) (lf 3162395)) (node (node (lf 981886983818403986) (lf 1925220) (lf 981886983818403986) (lf 981886983818403986)) (lf 56630151028807) (lf 136905372803273) (lf 3539273)) (node (lf 126455515504802) (lf 15906480325) (lf 132507192107241) (lf 3457393))) (node (node (node (lf 1677795335) (lf 126454307012636) (lf 1677795335) (lf 1677795335)) (lf 1482805) (lf 9076770979996205891734) (lf 2089087)) (node (node (lf 1237015) (lf 13423370312) (lf 1237015) (lf 1237015)) (lf 139100905971885) (lf 140202833862871) (lf 3195179)) (node (node (lf 105014032031887) (lf 16913358972) (lf 105014032031887) (lf 105014032031887)) (lf 127008023109831) (lf 68727060930661) (lf 3408215)) (node (lf 1532077) (lf 14966972615) (lf 1666398938913718322) (lf 3187075))) (node (node (node (lf 918828892453707908) (lf 126454441230366) (lf 918828892453707908) (lf 918828892453707908)) (lf 3422871575) (lf 1117015867454455960) (lf 3162371)) (node (node (lf 5838659591) (lf 16913031292) (lf 5838659591) (lf 5838659591)) (lf 17114325151) (lf 123709958062288) (lf 3522869)) (node (lf 1253521) (lf 128107668906183) (lf 1957999) (lf 3490145)) (node (lf 90673421238059478307602444) (lf 62128917192721) (lf 9224480056518695862450) (lf 3506559))))) (node (node (node (node (node (lf 286727) (lf 9663963152) (lf 286727) (lf 286727)) (lf 15906218149) (lf 114912858284177) (lf 16712130791)) (node (node (lf 113811198713999) (lf 138549069316126) (lf 113811198713999) (lf 113811198713999)) (lf 170428463366166) (lf 14967070875) (lf 3260675)) (node (node (lf 118208171548823) (lf 13422592072) (lf 118208171548823) (lf 118208171548823)) (lf 12685090993) (lf 55531981545509) (lf 3506487)) (node (lf 319523) (lf 8560262142083443753096) (lf 69826438291535) (lf 3309923))) (node (node (node (lf 2483200005) (lf 86871619387416) (lf 2483200005) (lf 2483200005)) (lf 11745419407) (lf 1728595) (lf 1121530463204868280)) (node (node (lf 12013756563) (lf 15436374118) (lf 12013756563) (lf 12013756563)) (lf 16845856923) (lf 1024077) (lf 3326223)) (node (node (lf 17044376608787) (lf 139652339056726) (lf 17044376608787) (lf 17044376608787)) (lf 6778593349) (lf 127008828350631) (lf 3293509)) (node (lf 99517413499013) (lf 1053962173398220994) (lf 9372026984762365821102) (lf 3244397))) (node (node (node (lf 4765048839) (lf 139648178307096) (lf 4765048839) (lf 4765048839)) (lf 16174686353) (lf 1540282755446358086) (lf 8389615725)) (node (node (lf 29139004465157) (lf 117659824472116) (lf 29139004465157) (lf 29139004465157)) (lf 16980091067) (lf 69825364451359) (lf 3195173)) (node (node (lf 10537361557) (lf 15435915366) (lf 10537361557) (lf 10537361557)) (lf 56630687948871) (lf 136355549880520) (lf 3293515)) (node (lf 3288637449) (lf 7449747535) (lf 1085498367919587536) (lf 3424627))) (node (node (node (lf 40133852209157) (lf 138548935098396) (lf 40133852209157) (lf 40133852209157)) (lf 1387137825643986964) (lf 123709622509721) (lf 1720444884832075838)) (node (node (lf 2080579607) (lf 819267) (lf 2080579607) (lf 2080579607)) (lf 4228341791) (lf 122610245099679) (lf 3457325)) (node (node (lf 15100797085) (lf 139654083887216) (lf 15100797085) (lf 15100797085)) (lf 1646665) (lf 68726792429645) (lf 3178845)) (node (lf 1532067) (lf 1712209) (lf 2007219) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 13087408144) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 123709085556937) (lf 16577781975)) (node (node (lf 1187857) (lf 548899) (lf 1187857) (lf 1187857)) (lf 136901614280857) (lf 794715) (lf 3416479)) (node (node (lf 711652314142883974) (lf 131954818023496) (lf 711652314142883974) (lf 711652314142883974)) (lf 104466222612656) (lf 1603336999258325028) (lf 3178813)) (node (lf 1368227) (lf 876623) (lf 110621361578709332567638062) (lf 3424613))) (node (node (node (lf 11074084997) (lf 10201096216) (lf 11074084997) (lf 11074084997)) (lf 8781505959783715618958) (lf 6107619411) (lf 8389615675)) (node (node (lf 15944596496403) (lf 1925283) (lf 15944596496403) (lf 15944596496403)) (lf 68723570860085) (lf 12839492374438240419868) (lf 3277079)) (node (node (lf 87421711769747) (lf 15772418144) (lf 87421711769747) (lf 87421711769747)) (lf 6778560517) (lf 8781695141208057757862) (lf 3293511)) (node (lf 6912598055) (lf 7315529805) (lf 62129856716849) (lf 3244399))) (node (node (node (lf 10134610055) (lf 98966515908636) (lf 10134610055) (lf 10134610055)) (lf 3959857203) (lf 12617996332616565440534) (lf 1711436586065690684)) (node (node (lf 83417800140907063963435012) (lf 12080472116) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12685058221) (lf 69825364353055) (lf 3375401)) (node (node (lf 52231030431767) (lf 138553901154406) (lf 52231030431767) (lf 52231030431767)) (lf 98531217821735768159698950) (lf 876643) (lf 3342673)) (node (lf 162730942431240) (lf 7449862223) (lf 1085497268139327664) (lf 3375481))) (node (node (node (lf 4899151881) (lf 98966650126366) (lf 4899151881) (lf 4899151881)) (lf 9002857885867424759972) (lf 136904298930377) (lf 140203773386943)) (node (node (lf 5838675991) (lf 1925187) (lf 5838675991) (lf 5838675991)) (lf 8523341871) (lf 8265145767599913156766) (lf 3211569)) (node (lf 1302673) (lf 12101424440460528091144) (lf 110016824868412175078228012) (lf 3211615)) (node (lf 3288703013) (lf 53331750412305) (lf 2023603) (lf 3473789)))) (node (node (node (node (lf 1597575) (lf 9664495632) (lf 1597575) (lf 1597575)) (lf 3154436111) (lf 123709085556881) (lf 3080313)) (node (node (lf 1543675923) (lf 13423108168) (lf 1543675923) (lf 1543675923)) (lf 4094124083) (lf 745501) (lf 3547567)) (node (node (lf 153933305790484) (lf 123159664394326) (lf 153933305790484) (lf 153933305790484)) (lf 680003) (lf 61029808365639) (lf 3211583)) (node (lf 3557138469) (lf 1679555) (lf 132507192058031) (lf 3359079))) (node (node (node (lf 11074183301) (lf 123155503644696) (lf 11074183301) (lf 11074183301)) (lf 3288702993) (lf 14698569875) (lf 114248139091603012690067514)) (node (node (lf 1946329107) (lf 16644333688) (lf 1946329107) (lf 1946329107)) (lf 68723570810909) (lf 53332690001999) (lf 3473689)) (node (node (lf 837756402579759250) (lf 139653010145376) (lf 837756402579759250) (lf 837756402579759250)) (lf 112163408068740) (lf 136905372803303) (lf 3424585)) (node (lf 6912598055) (lf 630797) (lf 13577312605488510795824) (lf 3375473))) (node (node (node (lf 7305658333200028598407) (lf 117658213859356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12550840499) (lf 9076798002144061571270) (lf 139105000063164)) (node (node (lf 99516071190661) (lf 138550545711156) (lf 99516071190661) (lf 99516071190661)) (lf 16980091053) (lf 140202833862875) (lf 3506473)) (node (node (lf 12819095707) (lf 16643981419) (lf 12819095707) (lf 12819095707)) (lf 127008023060679) (lf 1925347) (lf 3490133)) (node (lf 483375) (lf 14027448519) (lf 811091) (lf 3473785))) (node (node (node (lf 110511187435657) (lf 117658348077086) (lf 110511187435657) (lf 110511187435657)) (lf 9002857885867424645268) (lf 1008925627905540248) (lf 1148555359906676926)) (node (node (lf 2080563207) (lf 16643981379) (lf 2080563207) (lf 2080563207)) (lf 17114325179) (lf 6510338129) (lf 3391797)) (node (lf 1286289) (lf 1477224663142137864) (lf 139104127393965) (lf 3408225)) (node (lf 7315234853) (lf 62128917192777) (lf 1859795) (lf 3408255)))) (node (node (node (node (lf 1409359877) (lf 136349106503696) (lf 1409359877) (lf 1409359877)) (lf 91277957943850287122137102) (lf 132505178546321) (lf 1121531563521933496)) (node (node (lf 82814444134824463330082835) (lf 15033720928) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819341499) (lf 794653) (lf 3178765)) (node (node (lf 14563877013) (lf 15772336214) (lf 14563877013) (lf 14563877013)) (lf 1728707) (lf 1612345298024710182) (lf 3547567)) (node (lf 6778429477) (lf 1794255) (lf 140203773452495) (lf 3506535))) (node (node (node (lf 2617319431) (lf 15771828248) (lf 2617319431) (lf 2617319431)) (lf 11879702673) (lf 565269) (lf 17114816731)) (node (node (lf 1946361877) (lf 17046986878) (lf 1946361877) (lf 1946361877)) (lf 11658900734477227884572) (lf 53332689936415) (lf 3277083)) (node (node (lf 981886983952621714) (lf 16107044964) (lf 981886983952621714) (lf 981886983952621714)) (lf 43435608825863) (lf 136355549880550) (lf 3162443)) (node (lf 126455045701766) (lf 1062963875027648652) (lf 132507192107185) (lf 3482023))) (node (node (node (lf 40133852209159) (lf 10469859356) (lf 40133852209159) (lf 40133852209159)) (lf 29140480991253) (lf 9076798002144061472918) (lf 69827243663423)) (node (node (lf 17044108140563) (lf 14362001475) (lf 17044108140563) (lf 17044108140563)) (lf 139100905971869) (lf 123710025162911) (lf 3244331)) (node (node (lf 8191210140077751713934) (lf 17046683755) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 127007486173319) (lf 62129722662989) (lf 3424599)) (node (lf 1925293) (lf 16040714439) (lf 2023669) (lf 3219847))) (node (node (node (lf 25840603766799) (lf 10604077086) (lf 25840603766799) (lf 25840603766799)) (lf 4228177943) (lf 778331) (lf 3187075)) (node (node (lf 84023517438318590189256710) (lf 17046683715) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 140200551768223) (lf 1859683) (lf 3359031)) (node (lf 1843353) (lf 8560262142083443769540) (lf 69826572574823) (lf 3514795)) (node (lf 11879686309) (lf 101553901350691461298487368) (lf 16980582645) (lf 3539327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111a31bc5510c6d 0x12dc223496f8682 0x1f543bc4971868e 0x179c13b49738d6a) (w 0x18ac334426d84da 0x11224bbc2f112eb 0xbec0f549798852 0x174c33442f785ee)) (q (w 0x1e363f5878c92f7 0x1d6c22647b98f72 0x25f608d86b10d32 0x195e32d85e10cad) (w 0x196e12680c504c9 0x25fe168828b04e1 0x260630684e908ad 0x1ccc4c1c7f50eb5))) (q (q (w 0x147c2ec8284930b 0x1a543ce8707130f 0x11343b087630d26 0x1bfa4c4c3410366) (w 0x2636358898b8fea 0x31412681170506 0x26462608976931f 0xa023f4c7eb0fd1)) (q (w 0x1b7c0ec82ef035a 0x264e00486830d0a 0x26562f785f90a59 0x199a4cbc0ef022d) (w 0x17cc33849998afe 0x28c09b499b8bda 0xa8409f4147828e 0x267e4c186b0933b)))) (q (q (q (w 0x268633485d50505 0x1a4434a87f90e0e 0x1122348c75f0ec6 0x93414149a38bb6) (w 0x116a4d3c0fb134b 0x1fd43f949a98c1a 0x404082801c9357 0x26b607d844a8203)) (q (w 0x17b422f49af8852 0x136c1a8845988b2 0x26c605e826488bf 0x26ce300860312d1) (w 0x221a4dac5e90ca1 0x26e649a89b782e2 0xbd617a82f903d5 0x241217cc5010a35))) (q (q (w 0x24424ddc47508e6 0x26ee4dd893308e2 0x210c419846f106d 0x1fd43e749bd9376) (w 0x19524dfc6170fe6 0x1fd43a849c18c72 0x5c444249c38eb6 0x14f44b349c59266)) (q (w 0x18843138605122a 0x189c2ef8624938f 0x27263ef87408c4f 0x272e0bf816b10f1) (w 0xb4c4e6c6031381 0x270e4e18440939f 0x1f0e34c87c30bb9 0x245a4e8c5ff0c39))))) (q (q (q (q (w 0x240a4e9c90508d6 0x11c64e9846708e2 0x274e3ce87bf0ec1 0x1d4a4eac98b0de9) (w 0x1dfc3be49d78fd6 0x27661ab845c8efb 0x116a4edc5ff0c41 0x174c33249dd89be)) (q (w 0x194a4f0c44713bf 0x5cc42449e38c72 0x279e3fa87e693cb 0x9c24f4c53d0c4d) (w 0x11d446a49eb8bde 0x85c14049ed918a 0x1bfc14042178436 0x27be12682668437))) (q (q (w 0x249a4f8c55b0cb1 0x1eda4f9c6050c12 0x27de3cb89f58fea 0x27e630085ff11ad) (w 0xe4c37187710e8d 0x182431049fb83b2 0x27fe488890313fb 0x280648886011189)) (q (w 0xf4e1e683d313c1 0x180c4f0c2d30ca9 0x76434686e49407 0x28162f2845c8dcb) (w 0x281e37b87eb0fa1 0x282e4f78a098c2e 0x1952506c5d90a1d 0xe12507c2df0c06)))) (q (q (q (w 0x1bda1dcc3830772 0x23e400e4a118fd6 0x15c432b48f9916e 0x1d5c3bf86fa9427) (w 0x285e2208267142b 0x286623584751245 0x2864488846d1205 0x1e443df87549437)) (q (w 0x287e2878441143b 0x1d5a510c35908b9 0x181430f47578efe 0x289624e88449447) (w 0x245a513c17f1191 0x156c32b4a2982fe 0x28b63ea87d29457 0x185c22089d70fa1))) (q (q (w 0x28c626f8458945f 0x1e2c519c7f50f2d 0x28de3188668946b 0x110251cc63b0919) (w 0x1b8c0ec4a3b8bb6 0x28f630286208dc7 0x12323f9c9f50fe5 0x112221bc437026a)) (q (w 0x1a3c38049f592f6 0x28fe12686f70506 0x21cc00e4a4193de 0x424081887390da) (w 0x40443b4a43820e 0x406521889b11c2 0x290e1ae83531205 0xa340dd81e304b5)))))) (q (q (q (q (q (w 0x1f543f64a45831e 0x29261268262948f 0x292e37b87eb0da1 0x29361c989c90f59) (w 0x1f543af4a4f8b1a 0x2946223875f8ff2 0x294e3bc87d50e6d 0x1c0a52ac6390ce1)) (q (w 0xa04381c7f90faa 0x1b44004a578cd2 0x296e3e6868294b3 0x7aa52ec0090dbe) (w 0x1f543694a5f85ba 0xb2c52f46d38f76 0x2452d87428597 0x1f343a14a5b8726))) (q (q (w 0x298625c844694bf 0x1cd2531c3271071 0x1232532c7530fd6 0x9341404a678266) (w 0xb3417081ea94d3 0xb860cf850e859b 0x142a345c68d0d15 0x1dfc3b1468d8bae)) (q (w 0x722536c70714d7 0x5944134a6f833e 0xa04539c2f114e3 0x1a5438381ab049a) (w 0x111c24f88250ec6 0x29d621483390972 0x187a53bc5ff1449 0x29ee3008a79851a)))) (q (q (q (w 0x14943038a75105a 0x187c146882c94eb 0x295a53ec5250c0e 0x295e31584c105e2) (w 0x59453fc49f1049 0x2a0e0cf85129503 0x17242ad8839064e 0x21041fb84f8950b)) (q (w 0x1a643ba878b150a 0x130417882810dfe 0x6ec1108a81104e 0x1540d5818f049a) (w 0x20d41ab88330a52 0x211c53e852514ea 0x29f611081ba94eb 0x6ea53aca7714e9))) (q (q (w 0x2a063398a77844a 0x2a1602a818f0bc2 0x18742298a770cf1 0x63c0dd4a85950a) (w 0x2a0631c8a80950f 0x29d45128055031e 0x111a53ac5290c0e 0x8042e34a898852)) (q (w 0x114c3384a8b8b9a 0x187c31385e1151b 0x114c2f0861c951f 0x15ea548c6790ce6) (w 0x7aa545c5c71516 0x29b414246418c82 0x3bc126844d1527 0x2a5e3bf873a952b))))) (q (q (q (q (w 0x1a5c35d4a998dae 0x2a6e1fe84f88d77 0x2254ec0bf109d 0x86a341c6850d06) (w 0xc9c4a2421b8d32 0x67c48c4685922a 0x17341dd857a953f 0x29ec46c457b8b92)) (q (w 0x2a8e14688d89543 0xdca552c0690235 0xc9c4654aa780de 0x1b943da4aa9918a) (w 0xe601c83349557 0x1c2236cc6970db1 0xfdc1ba4aad8d2e 0x27ba558c06f155f))) (q (q (w 0x1a5c37e4ab3818a 0xcbc19489068d2f 0x297652e81d88dfb 0x76255ac3f706d9) (w 0x176414046df8dbe 0x2ae62e8850a956f 0x7aa3a1c7430725 0xb240f54abb8586)) (q (w 0x1efc3de42c985b6 0x2af6193836c8f7b 0x17fc31c8a8d0c39 0x9d2546c9151226) (w 0xb7c5078abf8bea 0x2b4062819511b2 0x1adc36b811d0396 0x1ce439d86930d2a)))) (q (q (q (w 0x17fc193806f06e6 0xce44b6894510d2 0x2a34542849f0356 0x149402a818f0c0e) (w 0x17f2542c3570a52 0x1fac3594a45948a 0x1e3439a4a8d8dee 0x2b0e05f88549583)) (q (w 0x9c2562c78d0da1 0x31413342038406 0x39c178898e958f 0x2b2e3df87389593) (w 0x31454e4acd8d6e 0x2b3e053825a953b 0x1102568cacd0239 0x5dc54e4a6594ca))) (q (q (w 0x73411d880b023a 0x1a4c34a86b70dae 0x1bc55787390e76 0x2b4455746938356) (w 0xa3434980c500de 0x149430383390c3e 0x2152349c5ff14ea 0x21d40b28739893e)) (q (w 0xa344628ac915a7 0xa1a56ac5ff0c3e 0x1a4c56a4ad781ce 0x2a141ab85250c0e) (w 0x21d2349ca75093a 0x23145678ac902be 0xe9c31d85fd051a 0x89411085c90ae2))))))) (q (q (q (q (q (q (w 0x63c0dd81e3044e 0x114448685ff0c3e 0x243c30e845308aa 0x149402a8607063a) (w 0xd741ab85270a52 0x181c30f415f8bfe 0x264a22ac5ff044f 0x3840758197033a)) (q (w 0xa145638265055a 0x59437f86f710c6 0x1ac435986990d1e 0x23cc564811d1106) (w 0x93406288b112a6 0x1a3e037828d11a6 0x78c1468acf0919 0x18ec02a818f0376))) (q (q (w 0x15c41d3863b0bfa 0xc74229868f0b92 0xd7429481ab0c0e 0x6ec11081e50bfe) (w 0x57c22a8055031e 0x29d424e8a850d26 0x19a20afc5250a4e 0x263408d44538baa)) (q (w 0x181c0af861c88ab 0x18720afc5ff0a4a 0x181c2ff815f08a2 0x275c359415f8a4a) (w 0x19fc33e800888a3 0x76c110857a8a4f 0x149402a818f0376 0x8864b2895d0a52)))) (q (q (q (w 0x221c2bdc2f115ad 0x73411d882102de 0x1a6434a86ff0dae 0x1bc55787330e76) (w 0x244c54281ab0672 0x250a110c22106ae 0x19fe4fc867d833e 0x29d424e815f0441)) (q (w 0x886168886682bf 0x45c05680bf04e2 0x1c1c142824b051a 0x1d8c34c86950d62) (w 0xce4077844b0eb6 0x249453a84290356 0x260c37a468f82be 0x3bc559844b0d27))) (q (q (w 0x1efc36a46d78852 0x1b5a37bc6b70dab 0x267c22546d78672 0x1cee21480ef132e) (w 0x57c492867d0dad 0x1a3e53a868f11ae 0x9343adca930895 0x1a3c4fc8a8581de)) (q (w 0x6ac19c89250852 0x1902347c15f14ea 0x62456346418ab2 0x1a44094aaf830a) (w 0x1a3e24e868e959f 0x1ad256ac0eb0235 0x18e433946b58faa 0x29f60c78a7c95b3))))) (q (q (q (q (w 0x2a8a56dc42914c1 0x1c1c14382e515b2 0x2a1422587630d2a 0x249a34ac42901de) (w 0x6ac0c786951502 0x213a34ac5ff0c3e 0x21bc0b28a81893e 0x12e454a869105e2)) (q (w 0x2a8e0d580ef15b6 0x215c0b28ac910ed 0xa3455188c7093e 0x1a3c34a85ff0c3e) (w 0x154303833902be 0x57e53a85290a4a 0xa12347ca8d04cd 0xb441384695849a))) (q (q (w 0x2a8e060811c94eb 0xa1256ec19f0395 0x1a6607386990dfe 0x46a35ec7dd0d79) (w 0x1bc43a46ff959a 0x2a9c54c8adc959b 0xa4430f4a9980de 0x57c292860715bf)) (q (w 0x2b8e3fa86ce95c3 0x219a572c0fb110d 0x2ba624f8ae782e6 0x57e57085ff02be) (w 0xd8a570c2910c4d 0xad43274aeb88ea 0x27243b74aed8aca 0x29b422549c98726)))) (q (q (q (w 0xb3c55d4a6d8512 0x57e24e815e9577 0x1fce33287f30b69 0x17841ee8aeb0c39) (w 0xc7454886730cf2 0x2bbe2398ae095d7 0x29dc5754af1926e 0x29de02a818f15e2)) (q (w 0x2322575c0691029 0x20dc48b8a95051a 0xf7430e836308de 0x19cc33c85e10962) (w 0x6ac0dd82251522 0x15418e8339031e 0x57c29485250c0e 0x245c54a88c89523))) (q (q (w 0xd8c1b3846f137a 0x180433884b107ba 0x187c3128a8f0bc2 0x181c30881ab1522) (w 0x149402a831d0672 0x23621b1c15f0a52 0x18743008429150a 0x181c1ab846f124e)) (q (w 0xc9c54c43dd8672 0xf7448a8339128a 0x6ac42389371542 0x14a40af8a7706c6) (w 0x7221b1c6070a4a 0x176428643dd8db2 0x29b2294c2670a4b 0x1722312c2f101f6)))))) (q (q (q (q (q (w 0x73253bc5cd0776 0x11944fe4a8f80de 0x7fe0ff826e93fb 0x80610086530bea) (w 0x27ea548c57f0cc9 0x1fe2095c1290256 0x1d7c3364a958faa 0x14dc30f4a9992f2)) (q (w 0x18044fe4aa18c0e 0x2bd626d845695e7 0x2bde21984d508ad 0x13ee23084fb08b9) (w 0x2be603780691021 0x2bee169895d1575 0xb1616282d503d5 0x1e5a16ac4e30ce9))) (q (q (w 0x157428e864f13ce 0x274c22549e78a02 0x6a41374afd8a42 0x1e6257fc1dd04ae) (w 0x2b041b94b018fd6 0x161c2c489fa9607 0x2c1e2eb851e960b 0x1eea584c98506e5)) (q (w 0x1e6c2da87bb8faa 0x15fc4f34b0b8a3a 0x157458549e78c56 0x25da586c5010afe) (w 0x176c2274b0f899a 0x2c4638287610512 0x1c1433685d50511 0x1e743ea87bf0ff2)))) (q (q (q (w 0x1e7c28f4b138f36 0x29b43b185d90efe 0x133458847638896 0xa22536c2f101f6) (w 0x147438f85d90e12 0x13345878b130ffe 0x1472384c2f101f6 0x1f543c74b119626)) (q (w 0x243429e89548f1f 0xdae1b585b89627 0x1e6a58aca1d0a15 0x1d842234a95952a) (w 0x1e763df879c962f 0x11023a9cb010ea5 0x2c061b384291552 0x1e5a58cc1b30a3d))) (q (q (w 0x1fc095479795c6 0x4ae2ae864e80ff 0x1e42571c57d0ce1 0x14dc31347918f7e) (w 0x16ec3dd87369637 0x1cde03683fb06ee 0x2c7632a85f504e1 0x144a58fc441015a)) (q (w 0x6542fa89f193e2 0x1f4a13bc27704e2 0x2c1c2254a47948e 0x2c8e4c187ce9643) (w 0x10a4592c6130892 0x4c609882a8964f 0x25d2154c75f12f1 0xbc1364b29937e))))) (q (q (q (q (w 0xc9c4a0402d805a 0x89402881ba805f 0x13341548b0e8377 0x134298422581f6) (w 0x2cae2f886728553 0x14d2596c3fb06ed 0x88c3394b2f8c1e 0x1a2e34580089663)) (q (w 0xdda599c4dd08b1 0x8ec4114b3580da 0x15fc3844b3792ce 0x1d8e1a087628e13) (w 0x9ca59cc5010a39 0x1eec3e942038406 0x1f4e26e89a88f77 0x188459dc5e90ca9))) (q (q (w 0x140428f4b3d8c02 0x19625a0c341167f 0x195a5a1c55b0c52 0x8ec4204b45840e) (w 0x2141f24b479002 0x2d2e32086729693 0x2d36410823b12c9 0x2d3e20d85390709)) (q (w 0x2d46009800b01b5 0x20023cdc7d50f35 0xb1c0f54b5387f6 0x78c1714b5585ae) (w 0x1c7c36241e383b6 0x1b1623789e885c7 0x19e433a859b0c81 0xe4c52f872296af)))) (q (q (q (w 0x17a433c47238662 0xc9c4a146778cee 0x8140d446799226 0xbec33a4035806a) (w 0x6ea52fc5e10bbe 0x63401a41bb831e 0x6fe0c781be806b 0x96a0dec18f0379)) (q (w 0x1564321425b8322 0x168e2aa85a28c87 0xd922d2c5550b49 0xc6c19b4365863a) (w 0xcd618d8334866f 0x169a22fc46308bd 0x154c2bc45a78aaa 0x6a60c681a88af3))) (q (q (w 0x19fa01cc31b0071 0x3544bf467f8bfe 0x15be2a5856e92ff 0x15aa2b6c54b0ad9) (w 0xc4c198456b8a96 0xd2e18a834a8663 0xd321a7c315069d 0x15342c7434d862a)) (q (w 0x16462a685908b1f 0x140a2c6c54d0b19 0x6140d245038a9e 0x80616e8200834b) (w 0xf4a57fc1e715fd 0x8ec39b43d38992 0x2c162a68b048e6f 0x9da58fc603163d)))))))) (q (q (q (q (q (q (q (w 0x6144c942778c06 0x1a2634480089327 0x22340c6810011 0x1aac04f40098d0e) (w 0x1a1e36d81d8813f 0x762355c6dd03b1 0x1b9c0fe41d98dc2 0x1b6e374821e83fb)) (q (w 0xa7210fc6eb043d 0x1c3414e46dd8e16 0x1b8639f8392853b 0xe4a373c7410725) (w 0x1d1c1c946e98e8a 0xe4e3a483928dd7 0x140a1eac74b07a9 0x1e24281470b8f0a))) (q (q (w 0x1cfe3c385028e1b 0x1772281c7830a05 0x1f1c2ee47418f8a 0x1d1e3e585dc8e8b) (w 0x18da2eec7c90bb9 0x1f9431b47498fc2 0x18de3f186368e97 0xf5236ec7f50db9)) (q (w 0x1fac14e43d58fea 0x1d063f58740853b 0x1b6a0fec7bf03f9 0x1f543a246db8f7e) (w 0x1ae63bf86b88e8b 0x27a361c77f0d85 0x1c7c354409f8efe 0x87e38f821e8d53)))) (q (q (q (w 0x1b82343c7dd0d0d 0x1f7428146e18fba 0x1b1e3ef86c68a07 0x1a0238fc7df0f49) (w 0x1f7c35546818fbe 0x1b9e3ef86e68d57 0x1cb2364c7cd0d91 0x1f34385472d8f9a)) (q (w 0x1c963d887248e17 0x22379c7b10de5 0x1ec40ec40098f62 0x1ba63d886e883b3) (w 0x1cba393c7710e4d 0x1dc4344472f8ee2 0x1bae3b886ea8d13 0x1a9a38dc71d0e35))) (q (q (w 0x1c7436646a78e3a 0x1b0638e86c08d9b 0x7238ac71d0e29 0xc7c00e439d873a) (w 0xc6e18d801c863f 0x7238ec8f10039 0xc7400e43118622 0xc86190801c863b)) (q (w 0x721cbc3970039 0x23a400e43a38746 0x1dfe46e801c8ee3 0x723c1c8fd0039) (w 0x23d400e47859202 0x1e26470801c8f0f 0x723d2c8ed0039 0x239400e47b19062))))) (q (q (q (q (w 0x1f16461801c8f7f 0x723e3c80f0039 0x6c1d3401d90a6 0x1f2644983a68037) (w 0xe9a008c011074d 0x22bc3e44017802e 0x1c76456871c874f 0xc82188c8910621)) (q (w 0x62c38643218326 0x1cfe0c5873e8e1b 0x1c2a281c18b0a05 0x228c3b8470b8316) (w 0x1dfe44b877e8ee3 0x1e123c1c8bb0f05 0x22cc3c34785917e 0x1e2644d87888f0f))) (q (q (w 0x1ec23d2c8a70f49 0x227c3df47b19056 0x1f1644687c48f7f 0x723e3c8090f8d) (w 0x180c100401d909a 0x14a60cf85288403 0x1f260cf8a0d04c5 0x1f2e128824f14b9)) (q (w 0x1f26508878d0f91 0x4400b801b11f1 0x149413147cd92b2 0x1fc43f686970f1e) (w 0x1f560cf855d0c9e 0xa0a3eec0fb0505 0x1f863ff87df955a 0x1f8e2bc82090ca9)))) (q (q (q (w 0x1fa40a881430255 0x2c3c3ff87f705c6 0x1f9631584cd05e2 0x1fae30a8a0704c9) (w 0xecc4fd47f1849a 0x1434287854b03e6 0x10c41a186828feb 0x2332404c449089a)) (q (w 0x1942407c8d30afe 0x1fc0a947e38fc6 0x1fe0a9808102a2 0xff40e786d30b75) (w 0x1432040c23b00d2 0x98c2e886f90f22 0x17542ae819f0faa 0x15f433341538faa))) (q (q (w 0x1b4e2f886290a6a 0x95c3eac03704dd 0x10ac52d483195fe 0xfdc1bb4853885a) (w 0x19e4489806f1127 0x237656883769187 0x16ea470c4b108c1 0x28ec13248e59456)) (q (w 0x2972474ca1113ae 0x19d2476c1af036a 0x81c0d448f18c72 0x17d41378271006e) (w 0x9c201bc6570caa 0x7aa418c2571062 0x1a0a11fc243047e 0x6cc28e424381c2)))))) (q (q (q (q (q (w 0x151a47ac5010afe 0x28da47ec53506ae 0xfd41c94901896a 0x26c0964a0787da) (w 0x28362af85b28137 0xa1a51dc5f308b9 0x2bfe08c8ad1838a 0x732587c1b31671)) (q (w 0x296a5acc11b04fe 0x39c4d04b5b81c2 0x18a432a4b5d85e2 0x13fc47e852c96bf) (w 0x23f60d581c10a1a 0x6845b0c25314b9 0x23f25b1c1cb0502 0x183c2d4857d0b5a))) (q (q (w 0x16e433184f891fb 0x152c2a685b496cb 0x61c0c281c896cf 0x2dae247839296d3) (w 0x18ec273843314cd 0x2db635d87c094cf 0x96421a810b0155 0x2d62055c0d3025e)) (q (w 0x216a069c6d90d76 0x5bc4064b59893e 0x1e043e08b6496df 0x2d9603483fd01a6) (w 0x15ba5b8c49f10d1 0x1a2a3d4c6eb0f52 0x30c0598b7381d6 0x45a5bac11d0236)))) (q (q (q (w 0x1a2a5bbc0e10166 0x2dd45bcc06500ba 0x12f41c94b7596ee 0x2dee50384f90936) (w 0x2afc32c4b7d96ea 0x11040ca855b015a 0xc64473850f0a16 0x2d9c5be83170626)) (q (w 0x1df43de8b691202 0x1b644eb878d1356 0x1f3c3ec87d70d76 0x180c30d87db0fa2) (w 0x157c2c18392957f 0x1dec3de85bb0b72 0x1dee5ba8b7d140e 0x1a2c12980e10505))) (q (q (w 0x66c0d881ad0dca 0x2dfe0e781cd0342 0x3845c0c2550505 0x2e0c5bc8b7e9707) (w 0x262c3bc8b7b0daa 0x1dec35886b70d6a 0x1b543eb46b5891e 0x2da43bdc61b0ef3)) (q (w 0x1eec30d4b79916a 0x11023ddc95716ce 0x123c5034b7f815a 0x1aec2478b7c970b) (w 0x2e1e3ec877d0fb6 0x2d945c38b6f10e1 0x2de455f861b05e2 0x13b44784abf8f76))))) (q (q (q (q (w 0x18344784b6f8c1a 0x2e165ba8b84970f 0x23fc285855b13c5 0x2e26189831911ce) (w 0x1f6c35d8b8511c9 0x1e345c487d70f7a 0x2396301861b0fa2 0x37e05980df022d)) (q (w 0x2de43dd8abf11c9 0x22140b7881e8f77 0x22d435a82f116ca 0x1ad64a088f712ae) (w 0x1ad4472c9c112d5 0x1f0a35ac6030f76 0x18f432a47bb8a0a 0x2d962478b7a957f))) (q (q (w 0x2de627682fd170d 0x2dee31484b10cd1 0x2be07080af022d 0x19aa5c2c5011631) (w 0x26025c4c2f10982 0x139c3e64b8b86a2 0xb4c35a4b8d89d6 0x16cc5a186648d6b)) (q (w 0x2e3e2ea82809687 0x1bc5c8c32706ed 0x2e560d882849727 0xa0c06181b116c1) (w 0x2bfe5c18aff050e 0x146a5b0c55b0b65 0x2e662808b978afe 0x46a175c2eb0cd1)))) (q (q (q (w 0x2cda5cdc05d01ca 0x127c4e0886902ee 0x198421c8740966f 0x62c45082810a1e) (w 0x2ab40c38189030a 0x2e763e8878d0fb6 0x2df42a5854d0b65 0x1f6c35d84f9173a)) (q (w 0x1df424787d70f7a 0x22825cec61b0fb2 0x2e7e0c2818b0a1a 0x47413d843d0e81) (w 0x143428581c70236 0x15442a7893b0cce 0x16bc2d88b9f16fa 0x1f6c35d848f173a))) (q (q (w 0x1f3c4d587d10f1a 0x10f630d87d90efa 0x239c5ceca2b0a15 0x2cda5d0c3130632) (w 0x2e84301843d0b52 0x1ad430d87d10f1a 0x2cde24f8856887b 0x90a21ec2d30879)) (q (w 0x1bc08d424381d6 0x2b46568811a9743 0x2e8e0bb81651009 0x25325d2c0e70505) (w 0xa0447a866711fa 0x1e344c58a331356 0x1ac4319825305d2 0x2d945be86e50d66))))))) (q (q (q (q (q (q (w 0x22d411c8235091e 0x23f64a088f712ae 0x2bfe07382f115fd 0x1aec57f816f1109) (w 0x8d447e8781155a 0x23dc4ab88b50472 0x180c472823b103e 0x2ec5b9478185a6)) (q (w 0x2be08e80af0236 0x239633489ab0d61 0x248a47ec2e302a1 0x10f635a843d0f02) (w 0x1ad647d855d0a15 0x239a3c0c49d1285 0x1ad618983190d6a 0x219a57fc62b0255))) (q (q (w 0x1c3c15d4b65893a 0x2d340bb886696e7 0x2df624e88b8969b 0x12742d4849f1699) (w 0x2d9624f8b64969b 0x1c625a6c43d1699 0x2e9e14a82f303b2 0xe4c2dc83cf09f1)) (q (w 0x2dd42478b67140e 0x1f643be86bb0936 0x2da43e8878d0d6a 0x1f5c3de87db0db2) (w 0x2d365a6843d0c36 0x19ea510c10d1441 0x12744924ba98c1a 0x2eb624e89689757)))) (q (q (q (w 0x199a21ec43d169a 0x19aa5a6c2110426 0xe4a5d7c2110426 0x10c0e54bb196ea) (w 0x1b6435d805d0236 0x15b438f86ee9767 0x1c7e0f983af047a 0x2ed637087a30ad9)) (q (w 0x2ed25dbc0650395 0x2ee60f98bb58a96 0x8441078b8f1699 0x14042c686649777) (w 0x1a1c3764bbd8ba2 0xa428946ed847a 0x1d36370874c977f 0x15b25e0c2e90501))) (q (q (w 0x94c5e04bc383e6 0x46c0e282849783 0x4725e2c6bb155a 0xc4c5534bc78052) (w 0x153c2864bc9862a 0x2f362ec851e9797 0x2f3e108820f050d 0x72a5e8c2110501)) (q (w 0x147a5e9c187030a 0x83c59c4bd5808a 0x3ac5e24bd78426 0x1bb437782530d02) (w 0x164c4a74bd9847a 0x194061811c97b7 0x2f7e3c887d697bb 0x2f8628086190a1a))))) (q (q (q (q (w 0x146a52dc0b314b5 0x2f1a5f1c3c9079e 0x25c3454bc780ca 0x71c0d0811d0236) (w 0x886169822097cb 0x1f6a5eac04317a9 0x186408d8be78d76 0x176438f850c97d3)) (q (w 0x46c5e28bcf038e 0x221a5f5c6bb155a 0xebc5e14bed89da 0x2fb65f6896c875f) (w 0x2fbe0ea871f173d 0x142a5f8c2e50501 0x1bc0e54bf38a02 0x2efe0d08bbe97eb))) (q (q (w 0x1eac2938be5176d 0xfa43a14bb78f46 0xec41da851297ef 0x3ac070868097f3) (w 0x68411e811b0dde 0x2fee0c281ef038e 0x153c5e38b5b1789 0x2e7c28685130bb2)) (q (w 0x1aec5d98bf91772 0xedc0a2807a96b7 0x1a8c34f80830122 0x3ac07086810a4e) (w 0x6845fd811b023a 0x2d6c0c281ef038e 0x13dc23f84c1097a 0x16320a2c6a90d76)))) (q (q (q (w 0x1a0c33287af078e 0x2ecc07085d1178e 0x2fac5f0850d0a26 0x1aec38f8bef17f6) (w 0x26ac5dd87d10f1a 0x186c3ed8aad0f9e 0x2ef421f850a8e3f 0x2f945db87b5075e)) (q (w 0x1f6c36c86bb0382 0x1f3c4d587d10f1a 0x9fc4804bb98c36 0x3845dc81cb16b6) (w 0x46c08e8bd301d6 0x13e438f806907de 0x2ab45dd81448e3f 0x26ac3e8878d0fb6))) (q (q (w 0x19520a2c61b0f9e 0xb4c5adc2750bea 0x2ebc38f4bb98c06 0x1b6435d843d028a) (w 0x26ac3e8878d0fb6 0x186c3ec877d0f9e 0x142c1698a2a828b 0x1c7e189831911f6)) (q (w 0x186c3e8878d028a 0x2f0c37287aa828b 0x15343324bbd8a96 0x273c4af4bc78aa2) (w 0xed42854be592b6 0x123c24d839297d7 0x384075868b17df 0x18643ed86bb0236)))))) (q (q (q (q (q (w 0x2f9e5f3861a97f7 0x19da5adc60316b5 0x253c5f68bfd8b26 0x2c3a5ffc96512da) (w 0xbf45ff86770afa 0x2ee44b6888717da 0x46c08e80e7015a 0x1f6c3e786bb1466)) (q (w 0x2ffe0ca81c70c32 0x45c2ec843f0a1d 0x144a5e2c6bb178a 0x1a0c3d38bc3087e) (w 0x2f140708bf91766 0x1aec5ee86bb023a 0x18643ed87d10f1a 0xbcc0e98bd89803))) (q (q (w 0x14342ec82810422 0x245db87191786 0x30040328069038a 0x2fe45e280e101ce) (w 0x1aec36c8bb30f1a 0x18643ed87d1155a 0x10f40a28be517fe 0x22e44e788bc8e33)) (q (w 0x23ec4e788fe9767 0x5160a28bb30e32 0x14e438cc3570a55 0x14045ea4bb78b26) (w 0x2f662ad8650978b 0x144a5ffc06f06e9 0xf1c3324c018ad2 0x2f2a601c4bd09f2)))) (q (q (q (w 0x7c43274bcb8a96 0x2ae43274c058ad2 0x301e32685129573 0x6a20a2c49d0289) (w 0x17456a4c098ae6 0x25143148c0295ab 0x2dd41c989c1141e 0x1f6435d89ab0efa)) (q (w 0xb7c30c87db0f9e 0x126c24f848f10b6 0x180c47388a11276 0x514605c49d1286) (w 0x303601381ca828b 0x4400d80170ee1 0x68403281ce981f 0x304e0e182849823))) (q (q (w 0x2bea60aca970fb1 0x14ca57dc2d31176 0x300a60bc60d0b26 0x73a60cc74316be) (w 0x5dc4104c1b8ef6 0x307e0348c1d90ce 0x34610c165027d 0x18ec01a81a90296)) (q (w 0x283c5dc85730c7a 0x5dc40e414b8cae 0x39c5d1414b8296 0x1a40a580ad022e) (w 0x18643ed86bb183e 0x3064434414b8442 0x307c4e0814b10be 0x1f643be87cf1356))))) (q (q (q (q (w 0x2ddc56a86830442 0x1b645b486bb17ba 0x30720a5c6190fb6 0x52e034814b0c06) (w 0x17442a786dd0dbd 0x4b4160856d0a16 0x10fc0cd81ad04fa 0x4740e781cd01ce)) (q (w 0x1e9c0a580d30236 0x2434186bf0e26 0x2f745bb8b690e3e 0x1aec36c878d15aa) (w 0x18643ed87d10f9e 0x127424d849f091e 0x34e0a2843d04ba 0x144a0a2c4b108b1))) (q (q (w 0x270448a414b832a 0xce40a2471f9226 0xa54141414581ba 0x152c2a7850a96ef) (w 0x307631986669833 0x143a60fc0e70509 0x1e743eb4c2389fe 0x278a613c619184b)) (q (w 0xb7630182dd0ae6 0xf92614c83103d5 0x214206859506ba 0x6c18e408589d6) (w 0x30ae3968742881b 0x34c6054c2d869e 0x29542cd82ca81a7 0xb7c4e64c0b939a)))) (q (q (q (w 0x127424f892510ae 0x4400b8788939b 0x2fea617c91f0036 0x2ee25fdc11d177e) (w 0x5dc01a807d0066 0x204c2028087012a 0x16403780691206 0x7ac601824117f6)) (q (w 0x18a431e863b185e 0x19542ad85710ae6 0x226444d891f0cae 0x1f6c35d891d11be) (w 0x1f3c4d587d10f1a 0x246430d87d90efa 0x248449282d30c06 0x10f424e89cd124e))) (q (q (w 0x15cc32b403381a6 0x13e45298376806b 0x11842fb852a80fb 0x21e29c83570b26) (w 0x14ac0dd85f10cf5 0x183c2c98c17010e 0xb2c614409586ae 0x6ee07386fe81a7)) (q (w 0xbdc5ab46ff86ee 0x1e5e3cb81cc939b 0x294e35b8acb06ed 0x91412082f71695) (w 0x2fee19383729697 0x25a44d982d31381 0x305e019896b093a 0x1a0c19c832b06e5))))))))) (q (q (q (q (q (q (q (q (w 0x37407080eb08c2 0x143c56281ca8657 0x27ea614c5010366 0xcac11b828504a6) (w 0x262c36a8acb039a 0xe4c05786b10d6e 0x219440f84a30e86 0x8bc0b2816f0356)) (q (w 0x83412080890b3a 0x18ec17a81eb0f9a 0x15cc2f485f30c7a 0x22dc32b86550ae2) (w 0x23dc4ac8957116a 0x130444280af80de 0x248c25884bd096a 0x26cc60b89411222))) (q (q (w 0x258c24e896905a6 0x2192195c43d0066 0x2e34057849302ca 0x18ec2b887cd0782) (w 0x19a2057c6550cae 0x239408d44a39356 0x2bc44282f101ce 0x1bc49186550c52)) (q (w 0x23960d981ca815f 0x26cc169832b015d 0x244460b849d12d2 0x10f401989631282) (w 0x25629c8094815f 0xa1a195c99b08ad 0xba4371445588aa 0xd4420283e49863)))) (q (q (q (w 0x7ac3e6859d0112 0x15c42b9863d0c76 0x256445b86570caa 0xa1c3318b0e9867) (w 0x26cc1698c32986b 0x147a619c49d12d2 0x6cc2808b0f0796 0x9541768a5c986f)) (q (w 0x39c60f828704a6 0x14e42c98a769873 0x7240f9850c94ef 0x1b643c68c390336) (w 0x30e63d08799155a 0x30ee2c98b4b14ed 0xbb42c7819b1555 0xa1c58781cb04a6))) (q (q (w 0x262c51986d5183e 0x6cc07386b10d6e 0x30f62be86649557 0x207c24f817710c9) (w 0x15ea61fc03300d2 0x7aa620c11b131a 0x18f4298852b0452 0x195c32a85730be2)) (q (w 0x183c29c83571887 0x31161698959116e 0x2212620c0e71881 0x25340d98c411866) (w 0x12744b489b3188a 0xcc61f89631246 0x30ce60b80af087a 0x311620284110f99))))) (q (q (q (q (w 0x25a44d982d31885 0x183c29c8357093a 0x284a4d9c959116e 0x2e3424e896905a6) (w 0x25340d98c41110a 0x2bc6198c3f1366 0xcc491843d12c6 0x1c0c4c84033982e)) (q (w 0x1a2461840af8af6 0x72c11981a116c6 0x10f655686d9039a 0x43a4c6c98d1705) (w 0x1a0a4d9c45700a6 0x2d8e5cd80df17ba 0x164c33885f10a59 0x17c42954b8d8a6e))) (q (q (w 0x2e342c9815f0ce2 0x2ab43d04b8d8a6e 0x12f425a87429737 0x1a0c4c6811a982f) (w 0x290c299498d8486 0xebc5c94a438b2a 0x1c143c68acb0a16 0x1b7c12982810e02)) (q (w 0x30a40d0898d0f4e 0x115407583270a02 0x86e10d86ce9863 0x30c436f81cd04a6) (w 0x30a40d0898d0336 0x263622a80eb064e 0x62c5e98ac50a1d 0x229c6054ac5830a)))) (q (q (q (w 0x18245c6894f1292 0x30c607384549817 0x30ce48a84ed10e9 0x2aae5198c371555) (w 0x14040d987970a3d 0x30fe35c81148f2f 0x1bdc08d4c478e0e 0x312e2c885b49893)) (q (w 0xb74626c49d1225 0x313e4868897139a 0xd2c35c8b750e61 0x15ec61b851f0e0e) (w 0x24540b78acd1872 0x17457c81b3189e 0x236c485889500ca 0x187c29b89090a02))) (q (q (w 0x313e3048601051a 0xbf422a80e710e9 0xb3c122830f05ca 0x31464868897139a) (w 0x2454569cc4115a5 0x242462781b318a2 0xa3430f8537120e 0x313e01986090c02)) (q (w 0x906122824103d5 0x314617e816510d1 0x314e2ac867112c1 0x31560c8818d04dd) (w 0x302a62bc49d110d 0x39c22a81b3093a 0x18244e682dd18ae 0x302e300828d18aa)))))) (q (q (q (q (q (w 0x254444481b31861 0xb946288c0b1863 0x14dc24f8241061e 0xa3462a86090c3e) (w 0x15546294c0b8c02 0x18044188c0a98a7 0x302e3048c53051a 0xb3c42689cd10d1)) (q (w 0x1bc24f8c0b05a2 0x2632605c60918a6 0x21f4322820d0366 0x315c180887110fe) (w 0xb940378327158a 0x384075843c841b 0x6cc5c984550e7a 0x217c42881ed07f2))) (q (q (w 0x59417a880310ba 0xc9c562849f02de 0x2062180c2e500de 0x2b2c0bb8b9307f2) (w 0x46c0d986b710ba 0xc0410680e71882 0x19742d48241061e 0x2572106c06f093e)) (q (w 0x154c3298301893a 0x83662a820d0ab2 0x10f643d816516b1 0x83449c81b31882) (w 0x882106c06f1062 0x2d6624f898d893a 0x313c605820d841a 0x1804146861f0a6e)))) (q (q (q (w 0x1ac2605c0330c12 0x1a045ba82550d32 0x147c1a5872b0e62 0x19402e8c39186e) (w 0x1ac234cc1b30a02 0x39c34c811b1556 0x242c46d89091866 0x14dc2d48907112a)) (q (w 0x2dd624e894e9557 0x315c07384550366 0xb7616e82f688ab 0xb9462884551862) (w 0x30c624f8241061e 0x194c27682e508a9 0x15542a989610ce6 0x20c462a8c310ab2))) (q (q (w 0x2aac037849f131a 0x1804146861f0a6e 0x115660580330c12 0x2be434c816f1599) (w 0x2b4c46d890b112a 0x14dc48389090366 0x14dc22a820d0066 0xa3430486010c3e)) (q (w 0x168433b420d8066 0xb3e1678abb05ee 0x2454167849d0e3d 0x187c6298541112e) (w 0x1156300828d0c12 0x16842fa81ff03d5 0xb3c33b8675061e 0x25940dd88c283ff))))) (q (q (q (q (w 0x6ee24e89cf110e 0x37434cc33908c1 0x7fc17e81ba8e3f 0x1154037883118aa) (w 0x180430f854118a6 0xcc304820d051a 0x63406d82728377 0xb3c00c8191001e)) (q (w 0x314c08881bb05a2 0x1804146861f0a82 0x6ee10680330c12 0x1274056827712d9) (w 0xb4435d878d023a 0xddc434873d0e6a 0x251434283f7093e 0x115403781bb12ce))) (q (q (w 0x6ee1068033051a 0x7fe08e897309f1 0x1cf425e86bb1761 0x25941fb88c300fa) (w 0x127424d895b11f6 0x1bc1938ac5091e 0x202167cc4d0f02 0x5dc1378811032a)) (q (w 0x195c42a85f50ab6 0x3134169849f0caa 0x206300828d121e 0x6ec5ac8037059d) (w 0x834019828d0c02 0x1f6193807c8377 0x1f2167c49d12c9 0x1f63c082cf07ee)))) (q (q (q (w 0x1f422ac2d3006d 0x6ec258808100de 0xcc300828d041a 0x206168826c80fb) (w 0x21d40ddc16f1021 0x21341688c54841b 0xd441ac840c9063 0x230e1ab8458881b)) (q (w 0x25ce1a884eb08ad 0x26361dc83370705 0x14c42958229150d 0xe14018837e9557) (w 0x2b3619b837e8063 0x9c2569c49d12d9 0x8ac2d247d58faa 0x2d665c38a550457))) (q (q (w 0xa1a4d4c9b31351 0xa1a4d9c45901ba 0x7042da4bb19736 0x302e3de850d1672) (w 0xe02618c435063d 0x18ac3324c33866e 0x313614686209873 0x1f423486090c02)) (q (w 0x181430e407d8066 0x31460738876989f 0x9ba629c53d08ed 0x17bc32987d51812) (w 0x314c31047d58bd2 0xb4c3ea861f1813 0x13d4088849d124a 0xcc146807d0c02))))))) (q (q (q (q (q (q (w 0x127422a89248fab 0xcc300807d051a 0xdb41e484f888ab 0xce422b4c5387d2) (w 0x2f8e5f184f898af 0xa1262cc0470695 0x1a241218c5b8372 0x146a62ec6e30dbe)) (q (w 0x2f8c62fc3c70786 0xc4c1b688da97c7 0x12fc27c4c61862a 0x3196272845698c7) (w 0x14b25dbc60d176d 0x181432e852b06c6 0x319e1ef836486c7 0x11b43104c698a46))) (q (q (w 0xfe427c4c6b8c12 0x31be3a087f698db 0x1fce2bf862b0fe5 0x2d2a3f2c0fb0fc9) (w 0xaa2638c60b0b26 0x16fc4f142a98096 0x2b642cd8b55061e 0xf7c29185a48b7f)) (q (w 0x178422b8a5f0ce2 0xff42dd4a5f8bca 0x160419e851a98e7 0x31de2bf866a98eb) (w 0xcc263cc0fb12f1 0x6a263dc5270e42 0x19a263ec2730406 0x2c1c4b74c7f8c66)))) (q (q (q (w 0x238621388e0960f 0x3206295815f0a59 0x16fa641c2ff0ce9 0x160c3324c8585ba) (w 0x38c076868a990f 0x20263a183931012 0x160c19d83d307a9 0x146a1e9c9ab1306)) (q (w 0x274c28f43d593a6 0x322e30288f09913 0x2cb2646c327143d 0x106c2e74c8f80d6) (w 0x2a5654a86669923 0x110258acb150881 0x14042864c938d1a 0x18ac4df8666992b))) (q (q (w 0x61c0c48280937f 0x3266077844a992f 0x5e408d806b1019 0x326459186169937) (w 0x184a64ec317062a 0x3145174c9f97be 0x239a650c313062e 0x195c0ca855b0a22)) (q (w 0x328e18c831316b6 0x23ec24e817b11c5 0x2fc42882d11946 0x275c3c68441015a) (w 0xc4c18b86170fa2 0x23ea651cca11182 0x262c3e74ca58c56 0x32a624f88e2994f))))) (q (q (q (q (w 0x294428845b08ca 0x121c244848b086e 0x2b2c5e444378c12 0x1104656c7551957) (w 0xc5c23488db018a 0x5540874caf8626 0x10dc657845b1963 0x121c2448291105e)) (q (w 0xa3446044378c12 0x2a9a21bc437195f 0x39c08d86b71596 0xc4c18a813310e2) (w 0x20bc23488db00de 0x127c4284cb388da 0x11944718cb3196b 0x2940888cb09967))) (q (q (w 0x1224304848708b6 0xb8c17881509963 0x5464c884c10ffe 0x19c452f853d18d1) (w 0xb8e3048a3d0c4e 0x23ec171815111fd 0x21c40bf88e313b6 0x374658882f020e)) (q (w 0x494659845b08ae 0x182424384890916 0x196c4604151886e 0x195414682e38556) (w 0x45a21bc5ff13b6 0xc541b94991817a 0x32ac3b04a5f8626 0xc5418b8cab9932)))) (q (q (q (w 0x32ce06284409963 0x1a462668691089d 0x5ec42880bf0e75 0x283c1714cb7862a) (w 0x23ec42885ff0caa 0x1d9434b849d093e 0xc5465b88e31932 0xb8e46f848b062e)) (q (w 0x11d430e853d0fc5 0x2c644754cb98bfe 0xdb41fb88f30a6e 0x2b2c18c8313062a) (w 0xa4430f8cbb8f3a 0x32e446d85ff0ec2 0x21c265cc3990916 0x298407d88ff1906))) (q (q (w 0x7ac65c8c838896 0x194432a82090542 0x23bc44883150bfe 0x32e6243848b062e) (w 0x320e18b83151905 0x32e465ec49d11f5 0x544171882f11be 0x33060bf88e2997f)) (q (w 0x544171882f197e 0xc5c18a8c9885c7 0xc5c05f8440997f 0x36453a4cc38626) (w 0xbc44d388c1051a 0x4cc09a88710622 0x2ab44eb8cc310a2 0x4ce65f87650eba)))))) (q (q (q (q (q (w 0x4d632a82d91969 0x5fc471849d11f6 0x181447f8133105e 0x237c17185df0bde) (w 0x992099c48b02a2 0x122c09a4151942a 0xc5c517413591f6 0x67c28842e38626)) (q (w 0x185c2ad87d10f1a 0x239c18c83130cae 0xb8c065885105b2 0x23ec09a86031182) (w 0x4cc47b8cc1093a 0x106c23184fc826b 0x14463e8861885c7 0x4cc4d3cca311ed))) (q (q (w 0x2ad2099c135105e 0x20ba09ac313062a 0x142c4734a759942 0x328618c83130ab6) (w 0x26b618b83151359 0x19c21a9c3530a55 0x1d92660c60b0b26 0x5b409c48fd91fa)) (q (w 0x183c38c4cc382ea 0xc5c18a86908e33 0x23f4227469181f6 0xdca47ec317062a) (w 0x138433b4cc5982a 0x441884cc78b32 0x332e2048cc98036 0x33360b9816b0271)))) (q (q (q (w 0xb8260acc150c31 0x195a667c3190626 0x21446508cd185b2 0x328624e849f11f6) (w 0x5fc0b98cb511c5 0x276630789d899a7 0x335618c83151631 0x297a665c4151995)) (q (w 0x4f252fc06f182a 0x17d412b8259141e 0xb4c301813304ea 0xc4c64f850e99af) (w 0x335c47381950632 0xd5c20d803099af 0x236c29c88e308c6 0x23cc46f845511d6))) (q (q (w 0x1ad464c8cd51792 0x1e344c18a33152e 0x18643e887cf0fb2 0x336618b83150622) (w 0x1f3c66dca3319a9 0x12744714cdd8c32 0x23ac4ec846319bf 0x237a66ec8fb19ba)) (q (w 0x297c46d8cdd193a 0x335c66c80a9014a 0x28ba52fccd3105e 0xc4c18b8a5f015a) (w 0x297e0188acc945f 0x28bc4608cd314e9 0x1f7e3ef8764945f 0x29d607d84bb11f9))))) (q (q (q (q (w 0x1f0a566c53b11d5 0x327618c83170c52 0x17fc32a863d1841 0x1d442204c2185b2) (w 0xc4c18b80c5193a 0x4cc6104cd3849a 0x1e52610ca2f11ee 0x33661338cd78d2e)) (q (w 0x4f415082a70ca9 0x23dc2ff81331842 0xc542254c21945e 0x17fc32a4cdd862e) (w 0x338e147827099c3 0x992672c53d189d 0x9c2673c7c30dea 0x334c4174ce9851a))) (q (q (w 0x230424f88e302fe 0x2772675c5ff19d2 0x33ac42849dd88ca 0x2e92675c0a3014e) (w 0xa446354ced849a 0x33c63a0870099df 0xc5c677882f19da 0x33ce12685ff0632)) (q (w 0x133422787410eb9 0xbc467988df01f6 0x934675812f10e2 0x18e447f8ce91182) (w 0xc5c18a8ce10c52 0x29c05185ff0632 0xb640b5813a8147 0x181c30e40a78542)))) (q (q (q (w 0x73a675c53b025f 0x29c0514cf38da2 0x32fc474875c814f 0x32a267ac0bd0626) (w 0x33d446f860913ba 0xb4c428813b1182 0xa84053882f05b2 0x2a405280a30556)) (q (w 0x28bc47b81331842 0x29e12687c28147 0x2302054ccd511d5 0x4fa09dc741049a) (w 0x337c47d49dd85fa 0x1ad44794c218146 0x338e3008ce29953 0x19d2665c8ef1995))) (q (q (w 0x1e2a153c2a70546 0x29e35a88c1014e 0x33d618c83170c02 0x2a9a67bc17f1841) (w 0x335467cc79f152e 0xc5429e8cfb91b6 0x9343a04cfd8626 0x1e64146813a99ff)) (q (w 0x33543158319062e 0x1d843ce8cd48277 0x119446f84471a03 0xc5467e813b0c4e) (w 0x2e8209dc4b1062e 0x111c07787650d76 0x119423788df11b6 0x333a67ec317062a)))))))) (q (q (q (q (q (q (q (w 0x239c12687c30f16 0x33f430e86011182 0x4ec47586070a6e 0x18ac18c83170962) (w 0x12ac64d88508277 0x3bc64c87650d76 0xc5c18a846511be 0x181c29b861c9937)) (q (w 0x11bc64d88da99fb 0x326e665813b09fa 0x32643ae878d0d69 0xc5c18a846511be) (w 0xbc426688fc9a07 0x15fc1ea8cdc91fb 0x181c46f88eb01de 0xc6418a862113fa))) (q (q (w 0x340c47d862b19ea 0x33763c586b487ab 0xa340534d038f86 0x23ec3158319062e) (w 0x326c47983d5014f 0x4cc6108cf7105e 0x28bc47b80a311f6 0xc54077844e8267)) (q (w 0xbc467643d5862e 0x237c26f88711937 0x1d1c5358aad07aa 0xc6418b824d0bba) (w 0x1772682c4b10c56 0x18ac18c8317049a 0x34265358caf1a0f 0x237c65f80c51385)))) (q (q (q (w 0x270e189831708ca 0x146c47585931951 0x18a417286730afa 0x1e343a0879d0506) (w 0x1d943ae8761155a 0x181418c8317062a 0x1ad451a8cd49953 0x3bc6548c989a17)) (q (w 0x2b8a654c317062a 0x28cc3e1851b0c52 0x2b8e18c8317062a 0x237c26e860519ba) (w 0x20bc460824d1952 0x333c0cf8cd89953 0x337606288e719b3 0x20bc686c8c1049a))) (q (q (w 0x1bc5814d0f99ee 0x14ec47988db0d6a 0x2c0e18983150a6e 0x14f4553caa711b5) (w 0x1e3454b86b511e6 0x23ac66a87990f3e 0x344618983151606 0x11bc46f8cab11b5)) (q (w 0xc54688861d08ca 0x343c3008605062e 0x33dc417813311fe 0x28bc47b80a31842) (w 0x10cc4ee86748147 0x26a2099c2a70be6 0x137409987d3021a 0x44430480a30026))))) (q (q (q (q (w 0x14c22d413388ca 0x102400b405388ae 0x26a647784fd082a 0x27f44d480a711e5) (w 0x182402985e50866 0x33d44fe49a988ca 0x26a409d88f3014e 0x4cc47f88fb0c56)) (q (w 0x29e47d8cdf0146 0x10cc24e8cc311c5 0x11b4304801300a6 0x121c0098cc28267) (w 0x14f468588f28277 0x4cc09d8cde9353 0x28c053882f11f6 0x2b413a88c0814f))) (q (q (w 0x1aec3c68119199e 0x4ce1b9873d0e6a 0x374084882f00de 0x4ca09dc313062a) (w 0xc4c18a806f01ce 0x27760b9882e8267 0xa9415081a90266 0x21c409f813903ba)) (q (w 0x17fc051800b0026 0x239c29d88db014e 0x65416f8b5a8267 0x333c28788511182) (w 0x11043c680ad093e 0x32ec55e87550e6a 0x4cc26f88e307ee 0xc641898317062a)))) (q (q (q (w 0x236c29b88f3014e 0x20ba099c8e70a76 0x119423688e300fa 0x7740d442a58886) (w 0x17ec086813b027e 0x2c009805308b2 0x31466c413b91ce 0xa9441788c1049a)) (q (w 0x267209fc8e708da 0x4cc22c813b021a 0x29c2ff86090026 0x14ec46d80a306c2) (w 0x121c0294133827e 0x28c09f81330912 0xa4441741338c12 0xa9614889da8277))) (q (q (w 0x334c46044898c12 0x276c3048437051a 0x10de3048489105e 0x11b42348aa7105d) (w 0x1e7c34b8a97086e 0xc4c18a8cd50f42 0x29e053813311d6 0x11b42348cfb105d)) (q (w 0xc4c18a85ff0c3a 0x337a21bc6090267 0x179430e448988ca 0x12243048053133b) (w 0x333221bc43711f6 0xa346864a2f8026 0x28bc41784890c4e 0x23ea21bc437090e)))))) (q (q (q (q (q (w 0x182405184370266 0x10cc00b4133814e 0xee422e845907b2 0x1443048469070a) (w 0x4fc30e404b8096 0x10de2f183b98c12 0x14409f899d08b9 0x23ac1b084370a62)) (q (w 0x182405180a70266 0x4ce028845c814f 0xa9c00981670279 0x55c33a44378c0e) (w 0x55e30384370916 0x55c21bc17b026d 0x181c0518013054e 0x4e60bd813882af))) (q (q (w 0x55c009848709c6 0x1ee42d941578146 0x15741fb84898a16 0x187429d88e711b6) (w 0x19dc47d85e10afa 0xc641898c8b0cea 0x1ee63038b8d11e6 0x29d4438499d85fa)) (q (w 0x4943dc899d05ca 0x55c47180a711be 0x236c65d8b168f73 0x267618b83150a76) (w 0x1874517c5ff1979 0x1ee4258899d14eb 0x29c46f815711c6 0x261464c41578c0e)))) (q (q (q (w 0x20bc03787b986e6 0xc4c18b8315051e 0x17fc6528cf4930b 0x18ac6814b178c42) (w 0x93418c831711f6 0x98c1558654971b 0x1e543c58697193a 0x17fc473819f05c2)) (q (w 0x2e3412683190626 0x181c58b89851182 0x178c154898c962f 0x2c29d835b0c3a) (w 0x59c43842a98c0e 0x29ac25589af10a2 0x23ec24e8d0711c6 0x187430085ff1182))) (q (q (w 0x236c58b88f30a6e 0xc540ab88ff0552 0x181c05388df0146 0x11cc4e1882e82af) (w 0x23ec0b3c49d11c6 0xd6e30085ff1182 0x92c056828d18f9 0x1d744eb87410882)) (q (w 0xc5c239882f197e 0x18ac1ad83190626 0x237c66f81671182 0x11dc4ce8ade82cf) (w 0xd6c30384f50972 0x17d4674498d91be 0x2fc4288a0f05be 0x270c4608441015a))))) (q (q (q (q (w 0x275c47d8313062e 0x11cc4178cbf0eba 0xd6c0b3898d11c6 0xc5c659416791be) (w 0x26be657898d8626 0x20bc65f875d13ae 0x59c29d84750c3e 0x181c46f800b06b6)) (q (w 0x11dc29d8a7882cf 0x444300860709ea 0xc4c2378aa686b7 0xc5c64c87611596) (w 0xd6c47149c3862a 0x4f21adc8df1386 0xa9c6418b1f0592 0x1d543b086391972))) (q (q (w 0x267465d88fb0962 0x236c471861f093a 0x20bc23a8473051e 0x23bc448860106b6) (w 0x237c0098313062e 0x4f60b388ff0c0e 0x239c09a8ac105c1 0xc64189853711e6)) (q (w 0x2a2427b836c82cf 0x1e2c3c98983152e 0xc64189831505c2 0x59c5178ade8593) (w 0x11d423988db11c6 0x275c4c6435b8c0e 0xd6c4178c990eba 0xc5c18a813d1182)))) (q (q (q (w 0x2b0435a413d91be 0x28c09e81568eab 0x340465f413d814e 0x55e4718473105e) (w 0xf9c4e1c4b109f9 0x2a5c535836d1512 0xc4c18a8cd50f3e 0x29e647588e302ae)) (q (w 0x237a09cc4870271 0x8ac33a448794f2 0x29e6302822b8ce2 0x122c53c88fd11fd) (w 0x103c201841b002e 0x494477813909fa 0x23ac0ab88e30026 0x21c407d848711b6))) (q (q (w 0x1804674412591be 0x55e1698b3c8273 0x5c40924487851a 0x28c053813d11c6) (w 0xc546848c98824b 0x29d2245c13b062e 0x189c24588ff0c0a 0x2a12245c8fb1352)) (q (w 0xa44460882f0366 0x189c18b8315051a 0x6f41aa805691fb 0x18e417f815d14f2) (w 0x298425888ff1916 0x4f418b8315088e 0x32fc417810500e6 0x28c05388df024a))))))) (q (q (q (q (q (q (w 0x14f466a879f14d6 0x29c46f848b11fa 0x28e092813d11d6 0xc5c25d8d01089d) (w 0x28c43880fb062a 0x4f447580a711be 0x340464c40a3824a 0xc540518475105e)) (q (w 0x23ac05388df062e 0x5a440640a3827a 0x32fc1fc8871105e 0x2a5c535836d135a) (w 0xc4c18a8cd50f3e 0x29c46f80a311b6 0x28e092813d11d6 0xa0c053cca70c2d))) (q (q (w 0x3282092c5d5020b 0x23dc30b87d10f1a 0x5fc417413d8146 0x17a42f9805282bb) (w 0x6f6126826482d3 0x20ba17fc2f11651 0x238c1aac17f1946 0x28e05188f7027a)) (q (w 0x110405f817b10a1 0x332a09ec313062e 0x275c09e444f802e 0x20bc0b68870827b) (w 0xc5c18a8c99135a 0x23f600b8cc88917 0x113e20488ef089d 0x28e247ec8ef11f9)))) (q (q (q (w 0x54422049ad89aa 0x135426d88fc82a3 0x135c31f848c9473 0x2a1603a838094eb) (w 0x2a9e30783570a65 0x311a560c16d09e5 0x2b7e0738ced00d2 0x28f458bc3091381)) (q (w 0x2f456f82f111fe 0x5ec406887110a2 0x20bc2ff818102e2 0x2b7e1aa88f702fe) (w 0x237c1ea813d0eb9 0x12c468288ff09ba 0x20bc56f84fd11f6 0x28f427943d582fe))) (q (q (w 0x1804146817113fa 0x2a2279c399072a 0x13cc27e4adf8a6e 0xd5447b83d51182) (w 0x214405e813a87ab 0x23041268cd902f6 0xd5447b88e7051a 0xd5447b86210277)) (q (w 0x28e454488de89e7 0x2e6447f8ae30962 0x239c5198983062a 0x20bc0ba885095c7) (w 0x23ac66c8b030196 0x2304473824d15c6 0x23dc27986010bfe 0x23aa279c3d506aa))))) (q (q (q (q (w 0x181430388ff172e 0xc6418a84f315c7 0x13ce519835511ee 0x2b8e18c831515c5) (w 0xd8c2cf8a7511f9 0x23fc31587c29607 0x93466d88eb1606 0x18042ff88c111f6)) (q (w 0x2b8c30e85e30bca 0xc6418b8a3309e6 0xf541aa88f70146 0x2c0e2ff86b489e7) (w 0xd5447b86070c3a 0x2c0c571861c967b 0xd5447b84f30f16 0xa44077882e971b))) (q (q (w 0x1e8455681b3050a 0x237c313824d171a 0x23dc581861d0c12 0x1e2c59e88eb06aa) (w 0x23dc3138caf09e6 0xb544384b3d86aa 0x20bc6548c1f0c72 0x2ab453482e50522)) (q (w 0x18140d98cd50f42 0x28f414688c1049a 0x23dc279878b1606 0x21c25c6c8ff06aa) (w 0x29a41788b9782e2 0x146c3d08aad0366 0xc6418a8b8d0afe 0x30861aa88f7195e)))) (q (q (q (w 0xc540d98a6d172d 0x1e7461089fd11be 0x2c0c5c6857f0a36 0xd5447b8319062a) (w 0x20ba536c4f30f16 0x1804310828f1792 0x236c47382e11182 0x29b447586070a76)) (q (w 0x13cc399878b167a 0xd5447b83190626 0x19b4178887089e7 0x1fe427e84b109b2) (w 0x23f447f862b0e8a 0x9342be85950b26 0x17fc46088fb1516 0x181c29b861d0c02))) (q (q (w 0x1d1618c831711de 0x18044fe848b11bd 0x1e3453582e11182 0x239c66a87990f3e) (w 0x23cc3a288eb0276 0x23dc18c831309e6 0x1cd209dc3d506aa 0x4ec1f3836f027a)) (q (w 0x57403783150626 0x26a4566413d91b6 0x23dc09e861d02bb 0xdc209ec64506aa) (w 0x236c406806d0eaa 0x113c201840b11e6 0xf9c189831511fa 0x17b4246436f8c8a)))))) (q (q (q (w 0x12321eac0a30bd2 0xf5409e85e10bca 0x4f609d80a306de 0x23ac29a85f10fc5) (w 0x28cc0e68cd50356 0xdc439e87330db2 0x236c406823b00da 0x102c1ed83d711e6)) (q (w 0xc5447e844f0806 0xdbe2ff83e70626 0x18ec1eac3090ca9 0x17fc09d89db06de) (w 0xd5447b813d11f6 0x33544fb85b686df 0x23cc406823b0afe 0x156c47e844f0816))) (q (q (w 0xf9c0518651091a 0x23ac1aa88f70bfe 0x17b4302860711fe 0x4f447d836f0bd2) (w 0x28e09d835511ee 0x23fc43882f10d21 0x237c47e84d709b2 0x4ec0518a3907b2)) (q (w 0x239c1708cae8147 0x1ad44ed83190626 0x28cc66a88eb0c0e 0xdc439a87330f1a) (w 0x23dc189831500da 0x103c46d83e706aa 0x105c406841511e6 0x51c13b0146))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372529668),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(22,846777897163235461),(23,136347495505989),(24,8560262142083443769477),(25,1116992219900461081),(26,139104395690157),(27,1139544858761298101),(28,13423386789),(37,616564870284824467341808296071),(41,9076798002144061571207),(62,968373432197234713),(63,3189150858733424164177580376735060671508693009),(64,828761848245624980),(66,8892371093253319286929),(67,631423777865821336994944983190),(74,9408924972110560551113),(77,10404368998033204142103),(79,129660319644891343849947155),(81,15101263939),(83,2547833),(84,24026857539),(85,968373436358566035),(87,4686035998004511760409),(105,626471412987303899823600926882),(111,153933708468243),(128,689133764974657566),(130,66524614639638),(146,67628085788694),(149,14020088513050473963580),(151,1121530463204991192),(152,75564874335441879278280861),(153,74356907868128918665224327),(154,1477242806694649923),(156,1121499673456427156),(159,136903762042947),(162,972895723387936791),(163,102265185853589),(165,1603372184301772868),(168,3025572305851933671444),(169,563012082606768181),(171,1139547609419415733),(174,1135044010933035075),(175,1121523314164293729),(179,75264229494133859912540213),(180,1130525566757953671),(210,10773348927599370608644),(212,11544076420),(221,109961833676816),(222,169328817643540),(223,15436406918),(236,14794766160564486242338),(241,1135011022027219100),(254,128452353101016640017170444),(255,3579091732646768836616),(256,1139511872942645421),(257,9002839869819446468756),(262,109955994861584),(267,170427658133519),(269,163281637883942),(271,130870278536229392593764366),(272,103915996545052),(274,69827377684511),(275,1121530463204991160),(277,77078245480486929828659406),(287,1053944579265675409),(288,1085496165540438178),(289,14647012050794166018052),(301,102266662445202),(310,846777897163456660),(315,881489779466085914585439445060),(334,126035017979635242799349786),(338,1139547611432943769),(339,1148553159809392795),(340,1121523315305422983),(354,1053946228331790493),(356,3726679199886839668789),(357,9335106447525834768546),(358,9335106447525364908189),(359,138554572144737),(362,9408965512753745215647),(366,77078356138430072796651682),(368,1603336999258325045),(369,1085491220154343625),(373,14093884496543291498527),(378,1053947327709200543),(379,1148546560659128482),(380,1612349146651205702),(383,572025880273731615),(384,16913358945),(392,80273342496835),(397,887298196832829572),(398,896305396087570564),(399,950348591616016516),(400,124804368744580),(405,77078097870495646589051078),(408,11953940561512800755716),(410,13423386756),(411,13691822212),(421,12027664488512367419398),(422,12027736546106405347334),(423,12027736550504854511622),(425,74357719601440902302261449),(426,15100485699),(429,9187518999528559108149),(433,9408961004756541432034),(434,1035941177416278150),(437,111225344864142638381924361),(457,15053020595190753755202),(459,923326993851793540),(462,932334193106534532),(465,986377388634980484),(467,119860593524899),(471,13429788193594314203185),(476,1121530463204859971),(489,1022576860013884418400430186569),(490,139105000128697),(494,238047488950308),(518,579421832775745762476176982148),(539,1013412181344215186),(542,6711681054),(552,2793753),(553,1720444882952634419),(554,99512312578073),(556,999917878962077846),(559,1013428127551529110),(568,977365238222078024),(579,139104932790453),(580,34156213174253781957345348),(593,1860056473280430142),(637,9076811512392852226198),(641,1751956336851836994),(648,3407993),(658,1603340847750209572),(659,14351864145614343290884),(660,13135468948546837192724),(693,13429734148748914294828),(694,13429788193594314162220),(695,13429788191944442740780),(700,131957301805228),(701,1396185706023608345),(710,13503521126143398363182),(711,13503584177088541343790),(712,13503584176538181550126),(721,1144046262788341966),(722,1080995317645164718),(723,1144046262788145326),(735,5172640920948995363429478349340834),(750,1927607717301207090),(786,38386604875566957466009631),(787,136904768684216),(795,14905536733288342437946),(800,1148555905367113890),(801,1144052860663316666),(811,16980476092),(813,169328817643545),(827,140203706269886),(828,138551887888453),(830,138546787033125),(831,136905640345637),(832,14499438098204019703812),(833,14647012050793696116740),(834,139651399532613),(835,14352044302795457003554),(836,14942159955973048942596),(837,15089733908562725355524),(838,1603340847750471748),(839,1265540635704983572),(841,2810165),(842,170427859386390),(843,3547445),(844,9076798001593969721415),(851,3350799),(852,3547409),(853,14499618255385133416482),(858,195729982103619),(860,3514649),(861,3547417),(862,3186971),(864,3350811),(865,3514655),(866,1121528813467541688),(867,3219749),(868,3252517),(870,3350821),(873,945862059186049872645457961022),(874,3481897),(875,896264158159601689),(876,3547433),(877,128452426897000134244352014),(878,124826092160020613624643610),(879,14610298719827390726178),(880,14352044320389790793794),(881,14905446625006743552034),(882,15089914065743839068194),(883,14499618272979467206722),(884,14794766178158820032578),(885,14942340130748496445506),(886,277330607474187983474303189008),(889,3285297),(891,2433305),(894,13422338053),(895,2951807851951802228744),(897,3137847),(900,38388006967746292265304095),(901,1787985133870800962),(902,1837524729771876418),(906,3350845),(908,8781695141208057897161),(909,3350847),(910,80273342496875),(911,9076798001593969074199),(913,2150183033198643116711202311913476),(914,3285317),(915,3318085),(918,3252551),(919,3318087),(923,508966136420270097),(924,109961632555080),(925,47833453633556),(927,1819510331262394434),(928,1878068121400131634),(929,14610298737421724516418),(931,1945622115810689074),(932,14757962780698666025018),(933,15053110685878018850874),(934,12433582936723997425730),(937,2941269),(939,3514709),(941,3210102802481169088534),(943,3137879),(945,31133049957880832490520598),(952,80273342496868),(956,3088681),(957,2433145),(958,3514721),(959,900800198816596040),(960,16912253025),(961,1134987379439861884),(962,1143994578694602878),(963,1080944183911415920),(964,963850593599782998),(966,3416421),(967,3449189),(968,3481957),(971,463926291654377480),(973,3449191),(974,3481959),(978,1035908187637710950),(980,2515288693821595319438654726225964),(984,684627416702812184),(988,26297162171447533184950280),(989,124826092371712337643085874),(990,3481969),(991,1008886589873487968),(993,1860053722890649650),(994,810728206269186100),(995,657604719426961424),(996,1878056574514593845),(997,2150098842092411620113824656441348),(998,1117012568181407864),(1001,9408852906269715611798),(1002,1085467022508867609),(1006,1396163717401821215),(1007,188570405322774),(1008,210560637878294),(1009,1139548161054736588),(1010,38388006967745192753618973),(1012,3416445),(1013,544968543817842708),(1016,66524480446484),(1017,38388006967749042118574128),(1018,484578873986762150476164635482004518109218),(1028,3813571724292565617873350145786860462323998724),(1031,8855473082259450224692),(1048,1098979476296196124),(1065,262468376417292007190525165572),(1081,711649014467035166),(1097,12101573072442572177416),(1121,8523395679932774949014),(1134,2951807851951399534600),(1136,9076766467046702309459),(1138,162734633418760),(1140,1878038432035807252),(1142,2150190453584585897408795909439492),(1144,1148557009710989502),(1146,1612358493171146853),(1148,1116972980930379896),(1152,1720444883154198590),(1207,12618036868861838114889),(1208,12618036870511105556559),(1209,74356907868128919269482655),(1210,1720444885033271358),(1211,1720444885033271327),(1212,188022797295638),(1213,1720444882952806462),(1214,3468379737509561810952),(1215,1098977826827378841),(1216,9408812373322977894598),(1217,3383639),(1218,9187311814150061629507),(1219,13209264929290070573078),(1220,463922444504735766),(1221,3383607),(1222,186921473450009),(1223,34088417435670),(1224,1261037034668236822),(1225,421971238626495623837598853285389619216388),(1226,1071984270166614182),(1227,153937466564628),(1228,14093884496544566927422),(1229,140203706269907),(1230,75264229494133861321990211),(1231,2810137),(1232,14094708658023879393302),(1233,1540282755446104086),(1234,170428463489046),(1235,16643547161),(1237,3383679),(1238,9335065931624144847002),(1239,1531360774919315481),(1240,11363464594523139842073),(1241,93699942347398218380722214),(1242,139104798802156),(1243,138553565610014),(1244,138546787385374),(1245,977365239832772680),(1246,977347096280104984),(1247,572025880273862718),(1248,140204713083068),(1249,123709555343455),(1250,136347495694366),(1251,75264635254997319425065032),(1252,12950091770787864870978),(1253,10268442654),(1254,77078097884013042943230114),(1255,17114833077),(1256,1139547611433074904),(1257,2941271),(1258,2548021),(1259,3416405),(1260,8523368657784919367830),(1261,1139547611432943800),(1262,10536640536),(1263,1720444884026638419),(1264,139105000128693),(1265,1148557009576886460),(1266,86871686496284),(1267,38388006967746293205008422),(1268,1121528812863561912),(1269,9113790554088039424148),(1270,8006697660043565269044),(1271,169328347742228),(1272,881489781753752399548202385444),(1273,136905774579798),(1274,115465033918152339079282710),(1276,136905640345652),(1277,2150158270771006118241827568320546),(1278,1121530462735098040),(1279,73752444890753310780997704),(1280,1103491867922202676),(1281,16980590773),(1282,9076901584935490994326),(1283,123314603042287727034376258),(1284,2531449),(1285,66524010545172),(1286,13577312605488041033805),(1287,139104999612573),(1288,3416373),(1289,139104395829436),(1290,2793781),(1291,3025572302003441532948),(1292,977391630326628438),(1293,977365239832690760),(1294,2924885),(1295,3726683700737352171540),(1296,74356907868128918866485383),(1297,1148554810553598136),(1298,138548666441752),(1299,98966314942516),(1300,117658012614742),(1301,16980082797),(1302,3449209),(1303,136905640124483),(1304,8302007728899599098006),(1305,3383655),(1306,2941285),(1307,1720444882952871998),(1309,9261373529272213880982),(1310,1148554810553467064),(1311,169878707675158),(1312,279252316371206164),(1313,609139345669368572183893950536),(1314,41543425797410182436457300083856261254),(1315,3121529),(1316,169328817643556),(1317,2531625),(1318,13540387581146570522690),(1319,2271904730338006202848682145497134),(1320,1724930340168548422),(1321,1265555480655724552),(1322,1148557009711120606),(1323,4686035998005317124127),(1324,684626313096658953),(1325,17614096554156082120528953502209196036),(1326,2150098843603384418178676142686212),(1327,8560262142083645120710),(1328,12618144956902162448454),(1329,83567783223320),(1330,180875166253076),(1331,1139531116677685405),(1332,170428463489062),(1333,3514711),(1335,1333121018596032550),(1336,86321863573528),(1337,707148712904220696),(1338,1148541614736162970),(1339,9408924972109419585712),(1340,77078245493997728710770894),(1341,136905708339381),(1342,11879637126),(1343,85772108308504),(1344,98966516277300),(1345,1603340847750348853),(1346,65289669010057028514816133),(1347,11678310534),(1348,188022797295686),(1350,2531609),(1351,1333105625097617433),(1352,14093884496544566927454),(1353,188569599918102),(1354,1616862093402554430),(1355,3514697),(1356,38387896273766103323754518),(1357,1585329197751713809),(1358,98966515687445),(1359,117653515968549),(1360,1121530463808970936),(1361,1261037034399662085),(1362,153933305790481),(1363,8781695141207319584934),(1364,109963242938420),(1365,9076843046387410583686),(1366,3547447),(1367,169328347734041),(1368,12101573072442572193817),(1369,169328347742233),(1370,12101573072442572193860),(1371,170430946590758),(1372,114861087508179586625601596),(1373,1053946228801650850),(1374,1477236208484032582),(1375,139104597016763),(1376,76775091584784699926102169),(1377,900805692213108757),(1378,55529900892168),(1379,1387137825643986969),(1380,69822545387545),(1381,3481929),(1383,963849490866053129),(1384,11438242367683734741014),(1385,139654889193569),(1386,18790686727),(1387,1396149971895705625),(1388,1148557009711120574),(1389,1540300898059345990),(1390,1333121018595950600),(1391,1612425571971440707),(1392,136904768684185),(1393,1612425572373110851),(1394,1134993975838171159),(1395,138548733771804),(1396,138548733771873),(1397,1008885487810846729),(1398,14020088513050473570349),(1399,136904768757913),(1400,9372067513305284984928),(1401,1121520016703291573),(1402,74357239914028594649227462),(1403,9076811514592278274246),(1404,109960826658825),(1405,103915996954748),(1406,33249260460539738727956502),(1407,14020097521898996146236),(1408,12544596665889076969492),(1410,2576140873485644109582156943425570),(1411,886468435086361993005006110758),(1412,1544774809060671496),(1413,34156213174254881468710950),(1414,38388006967746293204910118),(1415,196819964190821),(1416,314470019238996675755539480598),(1417,1121525515468800072),(1418,3984951637365200814100),(1419,140204713083065),(1420,196819494387782),(1421,1121528813870317752),(1422,9335151482972554043540),(1423,102768029566522674045927492),(1424,108211478892374323542409238),(1425,3088727),(1426,544987237797478422),(1427,66526762426390),(1428,572025880273731646),(1429,1148553160883462334),(1430,12101573059248096681992),(1431,8781690634858913120422),(1432,9408965512751396298927),(1433,9408852906269715513494),(1434,1477224663142137873),(1435,117658213949526),(1436,1612349146651205670),(1437,139104798802108),(1439,1612345298226036774),(1440,13208332683068834390054),(1441,63478101351935288035819502192730816592),(1442,139100838797477),(1443,1080947483116707864),(1444,71939277558301698171330705),(1445,77078097884015242771832994),(1446,1720444884831576111),(1447,72846304040972138493558920),(1448,85772108734599),(1449,5608458778881888428056),(1450,1139539361270186146),(1451,77078097884006443725979810),(1452,631425893670513640128258957518),(1453,1139514071965794452),(1454,14094708658023879139353),(1455,139104597016699),(1456,1657454962584436816),(1457,14647975838707213393945),(1458,16912711777),(1459,202317723689008),(1460,19864616995),(1461,15053020599039044452418),(1462,3023129),(1463,1148557007630352543),(1464,139648446742625),(1465,14314948152665208881180),(1466,138553900974177),(1467,1396149423549333526),(1468,140204712845471),(1469,1720513061331132478),(1470,16912228387),(1471,186926976614468),(1472,170428463235091),(1473,170428463259667),(1474,196819494412358),(1475,1148557008100319422),(1476,1720444884026662943),(1477,9408812373322977894601),(1479,170432557203494),(1480,1477236208484032520),(1481,1477236208484032537),(1482,170427657928711),(1484,13208440776058035019846),(1485,2941239),(1486,13135221294547797295172),(1487,23891640355),(1488,153936527040534),(1489,10536337424),(1490,1396149972701011993),(1491,311992928758700115104102629406),(1492,9408965508355497582782),(1493,138552827191382),(1494,138555109081185),(1495,1720444882952527919),(1496,197366498246678),(1497,99514259046435),(1498,307042983687519092713074475052),(1499,9408924972110828986569),(1500,139100368961684),(1501,1720545490481061935),(1502,2515296122367639808584604935618594),(1503,1603340847749963781),(1504,170432825614374),(1505,13429788193594314162225),(1506,1612345298225651719),(1507,210015244607582),(1509,195720251220004),(1510,1612345296145506342),(1511,170427591024662),(1512,1396143375564267558),(1513,19864510472),(1514,1612345298024325127),(1515,1612345298225864751),(1516,139105000128621),(1517,9408974517205159870566),(1518,18790686725),(1519,3088741),(1520,544994935452770340),(1521,13209454080476299665487),(1522,99514259046507),(1523,2302073),(1524,66522131382280),(1525,1603336999258398788),(1526,9298163434072474353694),(1527,1837526928593633346),(1528,170437120507942),(1529,1603340847884836932),(1530,1333105624426512409),(1531,980480551227314684194674253890),(1532,195719848370212),(1533,1477236208014245896),(1534,1148550411634589886),(1535,1477224663142154265),(1536,13134644785964523036708),(1537,14094897809210108289103),(1538,14020088513049668231213),(1539,13134644785964523167780),(1540,5050929131561961719255896442732696),(1541,8620910554218655667772404028711010),(1542,1333086381831946245),(1543,1053962173398220900),(1544,1333121018260299781),(1545,1396143374758756361),(1546,2695289),(1547,119688342092277903713206338),(1548,195720251220036),(1549,66523675000840),(1550,1720444884026376251),(1551,1396143374825938969),(1553,1603406268692201508),(1554,3088743),(1555,2941049),(1556,463926291520061448),(1557,12064648055249806393410),(1558,2150187984959095415146879673450502),(1559,981902380337037398),(1560,968389929234120836),(1561,65289669023569476798447748),(1562,886458764565289331604370800662),(1563,196819494412367),(1564,1720444885033402462),(1565,631423777865834852740958331042),(1566,1720506457818873950),(1567,1932057985513848840),(1568,571978045477560328),(1569,42041825443648048377525733480233140386),(1570,9150670547930928717944),(1571,1400633229484130312),(1572,163279154626568),(1573,7464832944337904382840132078010414),(1574,1121531563521802421),(1575,1148554810553598168),(1576,963857187447447575),(1577,12987985061900918005828),(1578,1098981675520925859),(1579,9076798002144061571143),(1580,12027664488512367419431),(1581,1396172512689307655),(1582,3456759802610970293227335504126470134083764228),(1583,1612345298024800335),(1584,180333329383491),(1585,1585320400517718047),(1586,77078097784923955066978502),(1587,1076486768202145926),(1588,1076488417469587590),(1589,1121530462063755417),(1590,1585320401457192977),(1591,1724945734069534770),(1592,9408924973760431661218),(1593,13577312604388260708369),(1594,13208377720165357969481),(1595,14093884491596093440062),(1596,188022797295647),(1597,2028429149014349121198275170451460),(1599,1720444882952634427),(1600,75264709141079201391853665),(1602,5172640920948995363429477946663074),(1603,14093884496544566853711),(1604,1544791303614152742),(1606,3726683700737687715860),(1607,12101573059248096747537),(1608,8892393620598513279152),(1609,13135613063734913171476),(1610,1603340847884836900),(1611,20804255779),(1612,1540278906820018201),(1613,1396185707030241305),(1615,2924665),(1619,3088695),(1622,187471632031769),(1624,47833655304217),(1626,10469777475),(1627,123700897144857),(1629,15680853987059948920899),(1631,188022327369753),(1632,1148555360108077278),(1634,1697897196391268360),(1635,1148550411231813822),(1639,195719848288309),(1640,16980476061),(1642,24025817155),(1643,2924853),(1646,36837196709913),(1647,15033409603),(1648,139105000169660),(1649,9187325324955051303060),(1650,9408961008055680172233),(1651,36875853429412795251048468),(1653,1121530463137759433),(1654,1396149972902338585),(1655,136905573982361),(1656,1400686560898859058),(1657,228701640097800),(1660,1616832403098599449),(1662,1121530463808970968),(1663,1878068121400131637),(1664,23019184195)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755178,get4 s2755178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20bc2328cb711bd 0xd5447b80a308e6 0x28c09a88e28147 0x14ec054413b9596) (w 0x2a63ce813b11b6 0xa3c4178cbf08a9 0x188209dc0a311c6 0x2cea09ec60908d2)) (q (w 0x20bc23a862105a6 0x4ec09e88df197e 0x1e643c68ccf1182 0x23ac4738cd502ba) (w 0x57605487610a76 0x29542d082cb1381 0x1e3425888ff0d6a 0x237c39a899d14c2))) (q (q (w 0x181c310813f18c2 0x224418a85410276 0x1d842d4831711de 0x57446d83f70152) (w 0x4d2054c0a311c6 0x236c66a879f152e 0x4d605188e302ba 0x230409a816711d5)) (q (w 0x238c0ae88db0152 0x11d457040a98146 0x26bc571861e826b 0x1d743b089d70f3a) (w 0x2a409a882f197e 0x26141ad88c08277 0x20bc475861f0c3a 0x28cc65f8cd515c6)))) (q (q (q (w 0xfdc63087331306 0x28c471813b11b6 0xee446f413b8152 0x238a054c0a90276) (w 0x2a605480a3145e 0x276209dc0a319bd 0x12c298413f886a 0x14ec1ab86091556)) (q (w 0x180414686228097 0x182405488f30a7a 0x3374417415d88d2 0x23cc29e86270522) (w 0x230412684690152 0x26bc30f415d82ba 0x2a4479853d0bfe 0x237c65f875d13ae))) (q (q (w 0x2784460416782ba 0x23ec0b385e9131a 0x1d744eb8a2f0276 0x237c05188e3197e) (w 0x4d4417413b82ba 0x2a4479853d0276 0x23fc25c896e826b 0x18046778a3d11be)) (q (w 0x1e3453582e11182 0x239c56f87990f3e 0xa44313853711d6 0x238c18c8313062e) (w 0x236c05488f30146 0xb24473413b826a 0x238c300815d9182 0x237c09a88db0146))))) (q (q (q (q (w 0x5720b3c13b08da 0x4d446d861f051e 0x28c471846d11be 0x31820aec1670276) (w 0x1e7c4b78a9709ee 0x32ec56f88eb0ec2 0x238c18b815d0a6e 0x236c05488f30146)) (q (w 0x4ec23688df026a 0x23ac6808a6082bb 0x574302860711fe 0xc5409d846d11be) (w 0x4ee05188e3062e 0x236c09d8cb1105d 0x114408c415d826a 0xb26656898c82cf))) (q (q (w 0x23cc16487d51181 0x28c471815d0152 0x4d446d813b105e 0x10142e640a9934e) (w 0x1cc1ec8380826b 0x115a09dc10908b2 0x2a44ee415d86ca 0x28e05188e3196a)) (q (w 0x112a054c43308b5 0xc54164c6191646 0x2f642854355862e 0xdbe1cc84f086b7) (w 0x9d21b8c4dd0ce1 0xef419b43b985be 0x265a205c37f0062 0x268c1424417818a)))) (q (q (q (w 0x116c1b08c30889f 0xb22245c60f08b2 0x70c1b942c98852 0xe4a26ccb410682) (w 0x182c29944f388fe 0xbbc4fd46238b26 0x101c5a4469185d2 0x4f6300813c880f)) (q (w 0x1ad605c80cd0d15 0x4400b801b0f61 0x10cc4d64745907e 0x100c20780168eab) (w 0x3bc4d182828fab 0x7aa406c9831316 0x19543288209053e 0x1f2e3e58264853f))) (q (q (w 0x20be306843318c9 0x1a24438c0fd1729 0x11c22548eb8dc6 0x1f3c5568983050a) (w 0xd3247ec0fd0fb6 0x29ac4bc49858786 0x2f9c08b498d8e0e 0x268e2378a3c933b)) (q (w 0x62c0c383410a3d 0x26a62ae850c934f 0x143a4d6c4731479 0x6143c689af864e) (w 0x15fc28e49dd8316 0x6140c38bf493ef 0x26ba51cc77b145f 0x2da2536c18b030a)))))) (q (q (q (q (q (w 0x309428e4a8b8476 0x277c2244acd8c2a 0x2b7e034811c93bf 0x1472570c60f1555) (w 0x14f44584ae38f3a 0x14744d3857f112a 0x21aa581c18b030e 0xa12591c0fb02da)) (q (w 0x61c59ec619194e 0x15e43294b498312 0xd5c28f88a4971b 0x118c26f84590672) (w 0x39c519889910d6 0x2d243e780dd01de 0x20a40c581870c32 0x28e444a4b4982fe))) (q (q (w 0x2d260bf88291692 0x2d2445a846f090d 0x2e5e0778284972b 0x262c14689fd1132) (w 0x225403781cb0d9e 0x6140c48187172a 0x22d40bf88290c06 0x29ac56d4b959692)) (q (w 0x1e7e1a089a70f3e 0x20a40778a9312f1 0x12e43cf889508ea 0x181c45e8899114a) (w 0x189c30f86050c12 0x180c1468189030e 0x2eca3cfcb95113a 0x225429d88a51606)))) (q (q (q (w 0x1b543ce81cb00de 0x61c07782850e0a 0x1e7c32281850312 0x19cc11180d28f3f) (w 0x22f410086390c0a 0x60c17282f1061e 0x21ac16986031156 0x1e7c414828f02d6)) (q (w 0x34c4c6828881a7 0x5ac43580fb0976 0x6240c3879f1052 0x20a2069cb95113a) (w 0x22743018c6b08aa 0xa340698899172a 0x2e5403e889c81a7 0x2cf203ec8991052))) (q (q (w 0x22d4414807d01de 0x1f60c4818701a6 0x164c100c60b15b1 0x1f6145807c8f3f) (w 0x34c4c6c6191169 0x8c4169830e81a7 0xb9436c807d16d2 0x34c3ed8aad192e)) (q (w 0x18041478c6a80fb 0x2b6e381866681a7 0x19ec5cac5f308c1 0x2f262f9845a9767) (w 0x2df25ecc4651479 0x27f444e4b7d80fa 0x2fd6300828d16fa 0x62c0c484290f85))))) (q (q (q (q (w 0x30843c5850c9843 0x30860c581850aba 0x22541fd806b1721 0x11cc23788071052) (w 0x22f454b8a3d0302 0x3084286862b0f26 0x62c0c288a10aba 0x2264300807d1172)) (q (w 0x5fc4144b9197ea 0x1e8436c8bd300de 0x2a8444a88a5134e 0x18045c888b10d8a) (w 0x1d024d3cbf51132 0x62c0c48b918852 0x269e14689a697a7 0x269e4d38b7d1139))) (q (q (w 0x27da4eec9dd0f31 0x29ea4fbc18b030e 0x182c33a4b7d8c0a 0x30863bc81ca97eb) (w 0x2632403c17d100d 0x127c44e498d934e 0x30960b9817f1096 0x22d46128a391051)) (q (w 0x2f7c5cf4a39934e 0x22e4450855d0c2a 0x22c44d388b500fa 0xc8c02c8ac497bf) (w 0x118c20d837f169e 0x14e44508033113a 0x28e444a835717be 0x269c2218c251052)))) (q (q (q (w 0x21ac0b588288067 0x2ab414280fb01de 0x22640c481870fb6 0x2e7a019c98d0066) (w 0x1d024d3c8a10aba 0x1cac373862d0856 0x62422183270696 0x159c454888f000e)) (q (w 0x1f443c6850f173e 0xf2c03e88b9030a 0x1f3c519851f0a3a 0x2294450818b131a) (w 0x163a003c1870066 0x754315862d149a 0x15742b388a9111e 0x22e43e8878d173e))) (q (q (w 0x147c28e83cb00fa 0x62c4c687cf1466 0x61c01988a51142 0x1f44003889917a6) (w 0x166409a4007931a 0x22f44fb88a48067 0x2e5a03ec6050c0e 0x227209ac189030e)) (q (w 0x164c1b141d5893a 0x22944ee8b40911f 0x14f429b88951142 0x2c8c14248a9830e) (w 0x7560ea8189030e 0x2e7a4c6c64b04c5 0x6140c482630c92 0x1e3450880071116))))))) (q (q (q (q (q (q (w 0x7543808bd30e02 0x2acc4ea813483ab 0x4d6003888b030a 0x18720eac1d51052) (w 0x2824557464988de 0x28e6003888b13bb 0x212a526c2ab1455 0x2d2444e849f02e6)) (q (w 0x227645a8a391052 0x228251cc2ab061d 0x14ec591c89514da 0x1e643c589f7114a) (w 0x18e43a087c3117a 0x27de0c581890c52 0x32c32a82d91095 0xc9c3c987570882))) (q (q (w 0x2284003888b14da 0x22a445889f70bfe 0x75445c8429113a 0xb941188a389097) (w 0x1a5c64b8b6904c6 0x6140c48aad0db2 0x2d5251cc0071116 0x15f43298ad905f6)) (q (w 0x147403e855b117a 0x1e543d08b9f1606 0x225429d88a51472 0x22a445889f71096) (w 0x62c4558183030e 0x22e444e85ff0852 0x5ac435407d83aa 0x11d444a83410c4a)))) (q (q (q (w 0x181430388bd114a 0x61c03e861f0c4e 0x22742ff84290312 0x4d441481d51172) (w 0x227409a88290522 0x4d62cd8b5480fb 0x164c30f85e306c5 0x14dc44741838a6e)) (q (w 0xc9c0378ac48313 0x11a44508829112a 0x1f444c862708da 0x22642348b2283ab) (w 0xd8e37c879100fa 0xa4441481851566 0xe0a425c0071116 0x147c19180590672))) (q (q (w 0x12c452850f0396 0x178c4508a6d112a 0x1b543c8884b0c3a 0x2acc37a86f91466) (w 0x61c0ea82911052 0x18240c581851156 0x1c445807d1132 0xa44517882883ab)) (q (w 0x225453687950db2 0x212e0ea88a10a7a 0x21ae0038aaf1115 0x29b43ca884b1471) (w 0x75429e88a1112a 0x17fc4d388b883ab 0x1be43c881d51162 0x2264304861c9097))))) (q (q (q (q (w 0xd8e425836300fa 0x2e7c45285ad0a39 0x28bc0e488950a76 0x6140c38cef1052) (w 0x22c403e88990316 0x1b5437a8a3303aa 0xd8c42586f90f22 0x1b645458806830b)) (q (w 0xa9445c89a70f2a 0x1f444c860908da 0x20a203ec1d51162 0x1f60c2807d10d6) (w 0x22d2081c103027d 0x1c445807d13ba 0x2762003cc251052 0xb64509407d88d6))) (q (q (w 0x61618c873e827f 0x1c320c3c3190e15 0xc64281418b8632 0xc662ff89e283ab) (w 0x276a1b1c5b1075d 0x182c0c143af8c0a 0x40e23581028307 0x19d2281c6071901)) (q (w 0x18044f0470b8c0a 0x21e30680868e1b 0x1ea239fc5df1675 0x182c61d47a98a96) (w 0x20a63068b58900f 0x1b4a01bc603006d 0x13241e946d38bd2 0x14bc2f5853287a7)))) (q (q (q (w 0x14ce1cd88068a5f 0x32121e9c3eb07a5 0x67c50545eb8c06 0x18435a8b6a900f) (w 0xdb41b983f107d2 0x1404170484b800e 0x2be452c883290d7 0x1f245268a829117)) (q (w 0x223e30c87d10f1a 0x225630c88e90fa1 0xa5404b8bd514b9 0x72413382630422) (w 0x1b6434b8a69050a 0x1c0d9824d155a 0x7240f882629133 0x93436c86971132))) (q (q (w 0x86c0e448998366 0x2c3c0d98bd7043a 0x2f5404b86888437 0x99c28782850052) (w 0x1b3c508878d1316 0x1404051824d0da2 0x227600381b3033e 0x1a5c44c801f04cd)) (q (w 0x1d1a450c0a3049a 0x2f0c344862d085a 0x1fd401183b30b5a 0x22843ca850f0a1a) (w 0x22740e581c90082 0x28c37186870f46 0x14040d9851f186e 0x15340cf824d0436)))))) (q (q (q (q (q (w 0x1d1a316c007161e 0xecc5da862f10a6 0x10ac3a347f5800e 0x7cc31687f50c6a) (w 0x1e54287850d0b5a 0x153461b80a31142 0x72c02081c9161e 0x18d628081b30a3e)) (q (w 0x99a3a3c18b0f85 0x1c63d47f58346 0x22a60d98284914b 0x143a3a9c7531681) (w 0xef432b44d989b2 0x262c4c1844e9157 0x110435a8bee9163 0x335c28748b5800e))) (q (q (w 0x267c4bc48b984ce 0xa02474c117117b 0x14724cfc295052e 0x84c10889a7956e) (w 0x14041a0851a93bb 0x27de077811893c3 0x303a517c63917e9 0x1dbc2694a39927a)) (q (w 0xd042254a598dce 0x29b62bf85b494bb 0x2a2e07a82550509 0x1c29386ad019d) (w 0x6960f781a4955f 0x3bc30c88b10f9d 0x133417889f4956f 0x8fc40849f581f6)))) (q (q (q (w 0x8fe1fb83fd121a 0x19c08c802906ed 0x3bc226833b1012 0x1f3c4c187db0d76) (w 0x202600387d9152e 0x5c008801b0f8d 0x3f45574ac59036 0x118257cc0ef01ea)) (q (w 0x321a581c60d09ba 0xbf416a4b238ba6 0x2cee3c6852885ab 0x18643ed87d10d2e) (w 0x2a0a5a7c0c51693 0x1a5c3c68529087e 0x157430c87db0fa2 0x16e40f987a896b3))) (q (q (w 0x10c07f47a98b66 0x11625b4c2830502 0x11625b5c05100aa 0x27ea026c049009a) (w 0x143c28683b30ac2 0xd5c57b43b3800e 0x3ec1434b978c1e 0x13142244b9f85e2)) (q (w 0x4943334bd381d2 0x2f7e398834c97af 0x1040618bf58d16 0x1c06f811b022e) (w 0x1f3c35d89831932 0x3a421486190fb6 0x1f6c35d8ad4981f 0x326406180b317ea))))) (q (q (q (q (w 0x1c21487cf1306 0x130c26489fa97eb 0xeb427c4c25800e 0x274630489d09863) (w 0x23b2582c0071609 0x1c29348ed800e 0x2600380088a4f 0x214a340c0070d01)) (q (w 0x1c3454853800e 0x1a0e00386828d17 0x1b8a344c0070d11 0x1c03f46e3800e) (w 0x1b9600386e480ff 0x1a1a36fc0070dbd 0x1c3554687800e 0x76600381d88d57))) (q (q (w 0x1bb24fdc00713f5 0x1c5b146ed800e 0x296e0038a5a96c7 0x2e9a5dec0071779) (w 0x1c1214ba7800e 0x30ee0038c5c8487 0x1f2a348c0070d21 0x1c35a47cb800e)) (q (w 0x1e00388ea8d6b 0x1eba475c3e913f5 0xe4a62ec58d0d06 0x149c34d4c618d6a) (w 0x3196264866a8d37 0x16e2635c46513b5 0x14046464c7b87ee 0x1814303895098fb)))) (q (q (q (w 0x320e07788e89903 0x5c3df4c85817e 0x321e497801b0022 0xdb2645c68b0725) (w 0x1472646c3e90676 0x2ab451982850bb2 0x18640d987db0f9e 0xbbc56d8a68992f)) (q (w 0x99a56dc1b70b12 0x32861268c9d833e 0x20ca09ac13515b1 0x16ca5a9c84116a6) (w 0x160c3328ca3878a 0x1f5c3de87cf1356 0xd0c35a818a994b 0x25c5574ca98682))) (q (q (w 0x12dc25987429957 0x32be109858c995b 0x2182658c3251915 0x321a659c0d50956) (w 0x11546434cb5893a 0x119465cc745196f 0xe841cd844308da 0x3bc1414cbb874a)) (q (w 0x112265fc24d197b 0x24f2661c4cd01d2 0x154c32b4cc9864e 0x333654385349997) (w 0x154c2aa841b0b8d 0x333e0d5852c8b8f 0x334e40d824712a9 0x72466ac19f1279)))))))) (q (q (q (q (q (q (q (w 0x67c0e74cd98356 0x14b402a852a99b7 0xd3266ec5570aaa 0x1f6a66fc7430e5a) (w 0x194a1eec61907ba 0x154c2ac8ce98c06 0x18643bc81cc99eb 0x194a67bc1b30ef3)) (q (w 0x6cc5344cfb8bfe 0x18643ed8aad1a03 0x2b5e0d98ad69a07 0x18ac4cc4d059102) (w 0x1f6c5568ad69333 0x284459d4d078c32 0x154c2ac8cfa9677 0x3426062811899f7))) (q (q (w 0x19ca3a6c74d0801 0x32cc57d4d0b8c0a 0x2344145826f04e6 0x8c41ee8195033e) (w 0x2adc41f8cb383ca 0x1834258891f0366 0x19cc33b85df0bde 0x15541828d0b12b2)) (q (w 0x2ada686c93d0ab2 0x6cc0e64ab78366 0x5cc24f88609a1f 0x67c60888989a23) (w 0x1f3c46886d91466 0x1d1430a84550fb6 0x23bc2a482311a22 0xe6c1d083a50a02)))) (q (q (q (w 0xce45cc4899927a 0x10744aa853f070a 0x1bc40d890d048e 0x24f428a805900d2) (w 0x118c6138d0d12c2 0xe16308806f121a 0x33dc1c2817f107d 0x30bc1188899125e)) (q (w 0xe161cd83a1074a 0x86c0fd82af0dc5 0x28cc131850d113a 0x1b443678a110f1a) (w 0x9344ae819f0392 0xa3467d88d10366 0x14042a48231060e 0x7ec316421b927a))) (q (q (w 0x934680826305d2 0x1b3c519898b1422 0x67c368878d0a1a 0x34344b0841d8a02) (w 0x6cc0e44899927a 0x24f4118819f1132 0x34c4fe8cb89133 0xe841d28c2f0c02)) (q (w 0x2264468489d8736 0xe144ac821b113a 0xe6c24f8c868437 0x5fc43083a50742) (w 0x180431085ef12fe 0x257457d8cfa870b 0x1bc3cb489d83ca 0xe143a28b130682))))) (q (q (q (q (w 0xe941d0839b0c4e 0x258444e8b0d0436 0x24f411881b31a1a 0x28cc61a88b0870b) (w 0x1a40e686cf1316 0x32d23cbc1b301de 0xe143cb883f08e6 0x2c344aa8247158a)) (q (w 0xe6c11881b3113a 0x258449e83a50742 0x2e421c2c21b1a1a 0x1b7c3198b1384a6) (w 0x147c2c483490d06 0x2ab45198a8b1672 0x1f443e781a10336 0x6cc30c83dd0fb6))) (q (q (w 0x8c428088ef0a92 0x86c6868961127a 0x7221c2c38512b2 0xf760cf81b3083a) (w 0x24f4118838511a2 0x334a1c2cd0d12c2 0x25743cb81b3161a 0x23441458cf50e8a)) (q (w 0x86c1c283071132 0x8c449e8d0d12c2 0x86e1d283a10736 0xc1e3f580bd10c1) (w 0x7944ae8afb19e9 0x14ec53e852c870b 0x181c2ab85550552 0x2aca3cbc21b1292)))) (q (q (q (w 0x73c44cc6d11422 0xa345c8c8d1033e 0x18045c84c358462 0x181c1188c350c42) (w 0xe841cd83a51472 0x243410d894900de 0x8fc0c0892e9723 0x22bc118855d0b76)) (q (w 0x1f0636c87c103d2 0x9340e78a4b04c5 0x33ec46882ab033e 0x321a44ec95d113a) (w 0x3bc0c0897d0972 0x234419c8cbb123e 0x73c0d5819f0a6a 0x2e4444e87c1039a))) (q (q (w 0x255451c824900de 0x7940ef82310a6e 0x155c1d283a10736 0x258410d89490c0e) (w 0x15642aa83051a16 0x337453e47c1921a 0x155c2aa87c10a5a 0x1f0610d89490c0e)) (q (w 0x140c497846f0f2d 0x155c2aa87c10a76 0xb223cbc21b1292 0x182c33942c981de) (w 0x22760b888808f83 0x247c25c80ef1161 0x14bc29581ab0c1e 0x28e24bec5570aaa)))))) (q (q (q (q (q (w 0x29f60378373064e 0x243430c87d9152e 0xe941d0839b1723 0x30d619c879712b2) (w 0x1c6465ac2c9123d 0x15542ab8339186a 0x1e5c4ac821b1292 0x2e7c44e892e986b)) (q (w 0x1f6c3e78aad12fa 0x6ac307891f0c32 0x155c61a852f0a56 0x86c4a487c112c2) (w 0x25642ac8555060a 0xe841d287450f2e 0x1a40e6452f8736 0x2584266889c92fb))) (q (q (w 0xc1410d89490f82 0x256244ec5590aaa 0x22740778797164e 0xe6c1d083a50e8a) (w 0x30d629c8248913b 0x14d448681ab151d 0x2274617860f08c6 0x1f6c36c85570462)) (q (w 0x155410d89490c32 0xe943a2879712b2 0x234244ec39b0742 0x5bc40d4cb988aa) (w 0x15ec44081cd00d2 0x2f7a65dc2310356 0x2c8c6088bdf8d16 0x11c4aa8a390862)))) (q (q (q (w 0xd9c29c88b1164a 0x11ec07784b90592 0x32ec29a860f123e 0x155c118889d190e) (w 0x1f6c36c8aad11de 0x258430c87cf1356 0xc1410d89490f82 0x256429785590aaa)) (q (w 0xe841d287450f2e 0xfe466942c98736 0x24340f488af047e 0xe841cd8a7c83d3) (w 0xce41be890d074a 0x18643ec8a970592 0x1d143cb89590a5e 0x8fe1cd83a1074a))) (q (q (w 0x1d143cb8b9112b1 0xb261cd83a1074a 0xce416483571969 0xe943a2879712b2) (w 0x86c4a4839b0742 0x22040d5857a8593 0x155430784df0a6a 0x3bc593437d8aae)) (q (w 0x77c0c08c3488f7 0x227610d894903ca 0x60408d806b1589 0x3bc1d283a10736) (w 0x256430c87db0d76 0x227644e890d0f2e 0xdf429a8b6b150d 0xb2444e8c2f0c1e))))) (q (q (q (q (w 0x1f6c556855703ca 0x25243e089610c32 0x15642aa83050436 0x1d143cb89590a5e) (w 0x8fc1cd83a1074a 0x24340f48bfe847f 0x183c29a833906ae 0x86c4a485570aaa)) (q (w 0x1284328895c8593 0x152448681e91012 0x10bc30c88ef0aa6 0x258425c80ef164a) (w 0xc1410d89490f82 0x1e5c4ac85590aaa 0x1cac608868086fb 0xdf41b3834d1472))) (q (q (w 0x11c1e585350bbe 0x22c44ef84310672 0x3bc25c8b25089a 0x321c65d82c9123e) (w 0x260c4d58a97047e 0x1f3c3ec8aad0db2 0x155c11886190fb6 0x25243e0896111de)) (q (w 0x15642aa83050436 0xe943a2879712b2 0x1d3211fc39b0742 0x23bc2a48495093a) (w 0xa142ed8c988593 0x2bbc2818c8686fb 0x15642ff8650885f 0x11cc4ed444d8aa6)))) (q (q (q (w 0x1136226895c8a5f 0x5f4124474d893a 0x256421785370493 0x7942aa81df0c32) (w 0x155c1d283a10736 0x1e5e11f821b1292 0x243451c806d19b5 0xe941d0839b0a72)) (q (w 0x227666a81ce9013 0x91c562823100da 0x22be1cd83a1074a 0x171c3298301190d) (w 0x15640e182630556 0xe841d286970aa6 0x1b64457890d0736 0x28e4659824d0fb6))) (q (q (w 0x227429689950bbe 0x155c11f842f12b2 0x15541cd83a1074a 0x25243cb87db0db2) (w 0x8c466c82310436 0xc063cb87db0db2 0xaac3298b5912b9 0x28e4126819f04c6)) (q (w 0x255466c852d0bbe 0x8c421789590602 0xe841cd85550ab2 0x25242ab8553074a) (w 0x1a5c36c823f0436 0x2b12180c7970fb6 0xe6c11882471012 0x86c4a483a50742))))))) (q (q (q (q (q (q (w 0x8fc0f281df0492 0xc043cb87db0db2 0x27d43e0896083bf 0x8fa124c5550ab2) (w 0x14ec577430182d6 0x260c4d58248874b 0xc1448f87970f9e 0xc04440821b1292)) (q (w 0xc060bf823e8493 0x24bc0f48cc906d9 0x1f6454b83390602 0x9241ab890d0f2e) (w 0x2a1a0f4c21b1292 0x12ac57d424980a2 0x12ac32c895c8603 0x17bc4bf88610602))) (q (q (w 0x154c0f285590bbe 0x1564674895c860b 0x35443084ab0aa6 0xc0411f81df11a2) (w 0x23440f280d510c2 0x9b20f2c23f03be 0x7240ca81e50616 0x1b6418285350356)) (q (w 0x1e5c46887db0516 0x8c42ab855503be 0x7a410d8949047e 0x26ac229828083bf) (w 0x7963ed87cf155a 0x7a659f8445050d 0x86e0fa81fb0a19 0x15542ac860d06e1)))) (q (q (q (w 0x576029815c847f 0xc061a5868b0e61 0x2c1a182c32710d5 0x1a6c03843718682) (w 0xd2407e8b20885f 0x247c0d9837088a7 0x19cc33b860d0962 0xa021b8c5550ab2)) (q (w 0x155e5568a33179a 0x2ab40d981e9156d 0x171e3e78a330fb6 0x4ca32cc06f039d) (w 0x28d4316405580aa 0xabc0cf8c950267 0x1a6e2ae8153056a 0x193a3cbca33161d))) (q (q (w 0x5ec43048098c56 0x11343a6892f0956 0x1d362218476889b 0x70428e489d88aa) (w 0x1fe43c6879b192a 0x302a3f9c7f30fee 0x1fb43f78a330f1e 0x27ea3c7c5010fce)) (q (w 0x157c4fd47ed852a 0x294454847ef8ac2 0x25fe0cf8262915f 0x2656280819f1351) (w 0x18643ec8a971725 0x26a629c893d121a 0xf9c2e4844d12b2 0x77c2a985550b96))))) (q (q (q (q (w 0xaac16c830693bf 0x247a183c44d12b2 0x1ac11f83750682 0xe841cd881b0846) (w 0x32e24fac90d07ce 0x72c08d819f01de 0x107c49e881b00d2 0xb9417e8d0494a3)) (q (w 0x28cc528890d06e2 0x2ab435d86d91306 0x172c30c87db0f9e 0x25642a9855503be) (w 0x277c4a481b3089a 0x108460a89f486e3 0x25241b8892f0836 0x154c2aa85cb13be))) (q (q (w 0xdc6226895903be 0x11344ac89a9107d 0x15542e583e70b92 0x17260ef855312aa) (w 0x1a024d4c1b314a1 0x1bb437782e91706 0x7bc4ee823d0056 0x7340e58377068a)) (q (w 0x23c0d9806f17fe 0xe6c4d4890d0846 0xf9c47785490742 0x1aec55689490b96) (w 0x1f3c51987db0db2 0x77c30987d9152e 0xdc44b085530aaa 0x11344ac892f12aa)))) (q (q (q (w 0xdc612186de811f 0x1f6454b8cc906ed 0x11344ac83e70c32 0x2434210881b00d6) (w 0x154c2aa85cb0836 0x25542e4808f03be 0x38408b408f907e 0xe8607089928737)) (q (w 0x93c131455381d6 0x12f42c386648b93 0x243634387a28ddf 0x143a4aac0b30231) (w 0x2cfa4d4c1a1065e 0x1a0a4efc1b50692 0x2b1c3a18117013a 0x15245ee848f018a))) (q (q (w 0x1f6c34b86bb11de 0xfc41d8837693eb 0x2946121811687e3 0x9aa44ac0c51129) (w 0xb6443080bd19aa 0xe144688ccb0556 0x70464a4a7d8c8a 0x12543484ab79672)) (q (w 0x160c562c8ef0a92 0x1a41644aef811e 0x27ec0fa81cf00de 0xeb44778549092a) (w 0x125425387ec8593 0x19942c185ad0c9e 0x256447785491652 0xd2a2d6c62b089a)))))) (q (q (q (q (q (w 0x2bbc59447ed80de 0x29f44ae862b0cca 0x1f3c4d587db0d2e 0x11344ac883f0c36) (w 0x1a5c53e895d0aca 0x256441f861b0fb6 0xb22577c08f089a 0x20fc32785bb052a)) (q (w 0x158c5774b07811e 0x19942c28583160e 0x26ac3f486d91652 0x18ac3eb87bd0f9e) (w 0x1a5c3e88a7d12ba 0x11344ac861b0fb6 0x13422b1c83f011e 0x6145b1876f1626))) (q (q (w 0x1bac3a186e713f6 0x18ac477854908fe 0x27ea577ca7d12ba 0x2c1e477854908fe) (w 0x1dbc3e1842909a1 0x1d0c373818516c6 0x2c1c14b847f0dd6 0x2c1e31588ef0a92)) (q (w 0x15942bf858515dd 0x1aec2dd85b90aba 0x29f44ae87d70f7a 0x186c3ed86970fa2) (w 0x11344ac883f011e 0x15945624aef8ac6 0x29f44ae85ab137e 0x23c30d87db0d2e)))) (q (q (q (w 0x2c4e2268959107e 0x1dbc14b8cbd09a1 0x1d0c37382c916c6 0x16d423f85850cc6) (w 0x15245778b130c9e 0x1fa436c8aad11de 0x257431587d70f7a 0x1aec34b87d114fa)) (q (w 0x20fc047861b0fb6 0xb262b1844d12b2 0xf14577c5830b71 0x2c4c25382c89627) (w 0x25743eb87bd0ac6 0x186c3ed869714fa 0x20fc047844d12b2 0x25742ae893c8593))) (q (q (w 0x186c3ed869714fa 0x23c2268959107e 0x2e4c5fa89968ac7 0x26fc2688b070b5e) (w 0x2b145b1876f1332 0x11fc25387430dce 0x16b42b18ca50c9e 0x1fa435d88ef0a92)) (q (w 0x1f6454b87cf1356 0x1f4453e895d0c56 0x256430d87db0d2e 0x8e411a883f089a) (w 0x1bc1bb4563811e 0xb262b182c88b5b 0x127c40d817710c1 0x186c3ec877d1536))))) (q (q (q (q (w 0x158e047844d12b2 0x67c08e805d13e9 0x12e422a88d1018a 0x1aec2af8563097a) (w 0x23c41f861b0fb6 0x27d649e844d12b2 0x29f636f81b10d05 0x22024fac9f50591)) (q (w 0x1d0c4308b6302c6 0x23bc2a4848f093e 0x16d42c187db0d76 0x16ec1fe881b07ea) (w 0x20fc30d87d70f7a 0x206e047844d12b2 0x218622a8b4f11a1 0x1994318863313f5))) (q (q (w 0x15241fa83ed0b5e 0x1f3c4d584f911de 0x256430d87d90efa 0x206c11c8235089a) (w 0x21844ac481b811e 0x206c25c893d089a 0xb2616489f5107e 0xb940d987c11291)) (q (w 0x15542ac880d089e 0x2522227c0ef1306 0x247a406c2870366 0x1f3c556823f089e) (w 0x258441f861b0fb6 0x11344ac892f0592 0x206e1728676889f 0x12c416489610aaa)))) (q (q (q (w 0x3bc4064861889e 0x19c448f880d8c16 0x15542ac8861047e 0x113c25882c912c2) (w 0x20fc30d87db155a 0x8fe2268959125e 0xc1c44082fd061d 0x2344149824d19da)) (q (w 0x25840ef895d070a 0x186c3ed8aad0592 0x77e2268959107e 0xc1e07180ed0d15) (w 0x1b8a1c2c563047d 0x14742dd821d03ee 0x1a2c2ec8253140e 0x72454582850d12))) (q (q (w 0x343c0d9806500ba 0x247c4a484b301de 0xb9433d860d0c16 0x23bc2a485550ab2) (w 0x1b6455682c912c2 0x1ef43e78a330fb6 0x8fc41f861b0fae 0x12c4047844d12b2)) (q (w 0x203433d444f870a 0x156425d888105fa 0x32e22b1c4b10aaa 0x19ec17e888119da) (w 0x113c2b1891f0c1a 0x15542ac83850962 0x1f6c55682c912c2 0x256411f883f0c36))))))))) (q (q (q (q (q (q (q (q (w 0x206c0ef444f889a 0x12c416489610aaa 0x12844fd41df870a 0x3bc0d9828504a6) (w 0xb9433d860b1292 0x156425b84b30ac6 0x258447785490aaa 0x39c56845498962)) (q (w 0x19ec17282fd1102 0x77c2a4891f0c1a 0x8d411c83850962 0x1f6c55686bb089e) (w 0xb244b0823f0c36 0x11344ac85550ab2 0x2a42047c08f107e 0xfc1be41df8c56))) (q (q (w 0x23a11fc0ef0082 0x98a164c92f02fe 0xc9c3e4437d83de 0x11362e8851c870b) (w 0x194a227c57f1522 0x87428e45498bbe 0x7041314555842a 0x24357455994d2)) (q (w 0x3444047456396d2 0x7ec2dd408f8592 0x10fc42542c98472 0x140445081ca8ca7) (w 0x334341467b833e 0x1740768118901b 0x20fe02381cc9037 0x32aa425c34d0082)))) (q (q (q (w 0x10a45938447008a 0x28c30c87cf1306 0x7c0d081ce90c3 0x1a2c1a4844a9103) (w 0xcb45f548a1860e 0x23be24187c291a3 0x12ba48fc3cb1871 0x12ba374c6e90ed6)) (q (w 0x17441f492f871a 0xc1e183868b0896 0x32bc46885d10ccd 0x1f443c687b50726) (w 0x1b9a41fc7cf1356 0xa743d685d911a2 0x4b460e86330b1a 0x1e3441f86c10dca))) (q (q (w 0x29643e789ab0fa2 0x306423f8a5a8d83 0x2e4c1938343075a 0x1f6454b87d10f1a) (w 0x193a41fc3c90186 0x1534645493d8ad2 0x25260d98b0f1516 0x1cac0e18bcb0dcd)) (q (w 0x25245ef834d1516 0xec4193832f047e 0x2ab422089f708fe 0x1e344eb87db0d76) (w 0xf240518a330fa2 0x3bc4bc84291932 0x8fe30c87cf1306 0x30c1e4883f17bd))))) (q (q (q (q (w 0x1a40e7483f8166 0x25761e486e092b3 0x72a4b0c05d0231 0x17422589f5808e) (w 0x2f4c17940ed81da 0x198c1c982530e2e 0x23441428681043a 0x277c2e38b0f1142)) (q (w 0x1f6c55685010366 0xf2451987d10f1a 0x3bc4bc84291932 0x30c30c87cf1306) (w 0xbca2e3c23f0166 0x1aac61287178e2e 0x66c607821111a2 0xa1c2ec8253039a))) (q (q (w 0x23f402e80ed0686 0x2ab42e3883f0362 0x1f443c687db0db2 0x10a464c83c9047e) (w 0x1f3c4c180ef12f2 0x10fc60c45c78c32 0x1e34051823f0b8e 0xda41fc6190fa2)) (q (w 0xbf451748a185a6 0x1a4410d893c93bf 0x16cc4a9493d8986 0x19449d8722940f) (w 0x112c08c83c900de 0x11fc18983b101de 0x1aec41f84290882 0x260c3e889d70fb6)))) (q (q (q (w 0x28be23d86190f9e 0x2b160b2817b10f1 0xc1c34581a501d9 0x18dc3e140ed8d9a) (w 0x216c0bd8928860f 0x6940e64637817e 0x12745f241a58396 0x59443d46cd97de)) (q (w 0x8741794ad190b6 0x18dc25c86cc85e7 0xd5422583c901da 0x28bc06180b301de) (w 0x1f3c36c898308f6 0x97421486190fb6 0xda445240ed907e 0xda439143558046))) (q (q (w 0x112c08c83c90046 0xec44bc847f06d3 0x9aa31bc4290882 0x76438946cd8c9a) (w 0xda2389c2bf03b3 0xc4c4c188cf01de 0x153c12887c286d3 0x46431b83550aa2)) (q (w 0x1bc08e483f8896 0xc4c40d80e3114a 0x206c4c18369107e 0x11041d8831308fe) (w 0x1f6c35d823f0852 0x18643e787d113ae 0x171a071c47b01da 0x232c06288cf1182)))))) (q (q (q (q (q (w 0x38e07680e3018a 0x38c061806513ed 0x38e30c87db0d76 0x3b629c841b06fd) (w 0x162411fc2530dc5 0x2f8458787c30336 0x21021b4ca330a02 0xf2c2d987450ae2)) (q (w 0xda45ef89850782 0x3d434086890e56 0x195c314863b0ab6 0x273c1698a03108e) (w 0x114051882d108a 0x5fc450893486d3 0x38c1b48a270516 0x111c3eb87bd164e))) (q (q (w 0x10a430c87cf1306 0x209a1b4c327065e 0x20dc63c847b82e2 0x206e0b988588b8f) (w 0x171e2e3883f82fe 0x260c07183690956 0x1f444eb84410f9e 0x2f7a1b4c4290c32)) (q (w 0x153c3e1809d1292 0xda42a8838f0722 0x2ab4051832f064e 0x11041d88a330fb6) (w 0x111c02287d113ae 0x10a430c87cf1306 0x9f40d24369964e 0x62c36584830f86)))) (q (q (q (w 0x1f0c3978184871f 0xe461c68483069a 0x2294517c02b0395 0x2c1e1aa83410366) (w 0x2c4e194833b1915 0x3192200c23b0801 0x9f41c88cdf0796 0x229401581cb04fe)) (q (w 0x3d458383551356 0xe3a1c8c3b1008a 0xca4589868b0d12 0x3d458383550852) (w 0xe441c7c3b1008a 0x260c22387db0db2 0x2c9c21486190f9e 0x24d44e789368723))) (q (q (w 0x28c1c88a2702fe 0x2c860b8886e8723 0xe44592c4ab107d 0x275c22080e31072) (w 0xda421486190fa2 0x1f0a1b4c3691276 0x9fc63243918532 0x337c01583cb0396)) (q (w 0x3d45838355114a 0xf0c27c4b4f808a 0x3d43458b6997de 0x1143ec877d0146) (w 0x18643e78983088e 0x211a5b5cb270852 0x2e464168845139e 0x5cc43389cf10d1))))) (q (q (q (q (w 0x2f4e0b9884e979b 0x2d3a5b5c32f16d5 0x260c22389ab0146 0x127c24e8bcc969f) (w 0xe3c5a78b911196 0x2c9c07180a316d6 0x260c22387db0db2 0xec421486190f9e)) (q (w 0x72a1c7c49d091e 0x9f40ca8bcb06aa 0xb7c125809d04ea 0x217c3e1860301aa) (w 0x153c41e88cf12b6 0x127424f838f0aa2 0x111c1d8804506d2 0x275c3c689830882))) (q (q (w 0x1f6c3e887cf0db2 0x28c2148619164e 0x2f345c8435581c6 0xe3e0b9885a86d3) (w 0x195c5ad855b0295 0x125c2548c8a8297 0x7c6064b4f8192 0x7c01381ce96b7)) (q (w 0x15442a787c296d7 0x188e29c8622979b 0x2f86169814b1071 0xb4c5f0828b163d) (w 0x2ca25fac42917c3 0x302e0e5884504fe 0x302c13f8b2915cd 0x7c01381cb17ea)))) (q (q (q (w 0x10fc05680e310c2 0x1b6412e8b2706aa 0x1f443c689d70fb6 0xf2c2d94bf58c32) (w 0x2b45f04c0b8786 0x21125f0c429087e 0x2f8449a8c0d82fe 0x275c3c68bf50956)) (q (w 0xd5407186190fa2 0x8cc36f4be184ba 0xbae31982ea8467 0x19a41e586310725) (w 0xba451b4bf58cd6 0x65c45289931626 0x93407a89ef033e 0x26ac3ed8697155a))) (q (q (w 0x1f3c4c18447008a 0x10a422083b1164e 0x303e30c87d113ae 0x144c3e481fb057d) (w 0x18c43e14c158f1a 0xc9c1928b131952 0x20b261ac0b90852 0x2f840718c65944e)) (q (w 0x27bc0ce8c0e97c3 0x1f6c34b80a3181f 0x32ce41e8c798c32 0x32cc065817b1049) (w 0x24c2174cb381c6 0x7e465cc1cf196b 0x223a0fcc0a303e2 0x7e4131488f864e))))))) (q (q (q (q (q (q (w 0xba436f8083032e 0xeac5ef8d0105de 0x1ca461a83310712 0x33434186a50d6a) (w 0x9345e680a30172 0xba463f4c358852 0x9340cb899298ff 0x2f840bf8cb29977)) (q (w 0x31e64968c789967 0x20dc63c80cb1035 0x2f860718be11966 0x18643ed8697181d) (w 0xad417786de981f 0x127c6554c799652 0x260c22380450146 0x2c9c21486130f9e))) (q (q (w 0x8e43d98cae9957 0xf2c31986e50dd6 0x126c335866917ea 0x123c5d7827f0366) (w 0x7c0138b6b0396 0x38c05183551956 0x111c3ed86d9164e 0x26ac5e384291306)) (q (w 0x1ece5f086130f9e 0x25be4b8896f0e45 0xafc5b5c1f10391 0x126c5fa4baf84fe) (w 0x32ec1318c79175e 0x1ad4341871118fe 0x93407a8c0f019a 0x2ab405187b3093e)))) (q (q (q (w 0x2f1c3ed86970db2 0x260c22380451356 0x2c9c21486130f9e 0xcec19847b397c2) (w 0x1d9c3b586e10e4a 0x612370c3b1095e 0xcec1a087258dd6 0x1c841a381d48ed7)) (q (w 0x1f0c3b583310e46 0x7561d886e10c96 0x16d403883ff0125 0x1bac1834071839a) (w 0x216a049c33b0ed6 0x5d6494883902ea 0xc1e11c82350dbd 0x1d0a390c3b50add))) (q (q (w 0x8ca5d7c4a7092a 0x10bc0e54233846e 0x1a0c36f8233041e 0xabc2e442378146) (w 0x24be1c4892e8b93 0xffc5f0c0910479 0xffc20085b287ff 0x100665a81cc87ff)) (q (w 0x28c47682370391 0x2f7c326892e91db 0x10fc541886b0f92 0x1db406680cb0f1a) (w 0x28c2004bf58d6a 0x2442d9823c8803 0x2c4c0c288ee847b 0x27bc220819f0762))))) (q (q (q (q (w 0xd04214824d179a 0x29a40e18376981f 0x32ae0d686de98f3 0x32be22083b11149) (w 0x32ce24182990e95 0x32d6066819d13dd 0x10a44038c0f195d 0x31e265eccb50d12)) (q (w 0x12bc3a583ad0536 0x32c3b6843f0906 0x31e4659826298f3 0x32a43e18baf049a) (w 0xcec214824d179a 0xdae1b581ce98f3 0xdac0e2836306ed 0x15b40eb899f0b22))) (q (q (w 0x2ebc5fc81fb182a 0x67c19383851506 0x2ab419d834118f2 0x1f6454b878d0db2) (w 0x9345e687d70f7a 0x1a2c3da87ab0852 0x32c65a86830e22 0x1a5c3e889d7197a)) (q (w 0x1f3c07a80fd0fb6 0x1db449743638c32 0x1ec038436b8d16 0xedc1d6840080e3) (w 0x85c10e8071070b 0x1a0c350868b0e9e 0x164605186810d3a 0xe143e1851700e1)))) (q (q (q (w 0x164400380830536 0x1a84345874f179a 0x1a0434e86830d4a 0x1c60518bdf0366) (w 0x8f21c2c07b07fd 0x145c1c283b7075a 0x1c041829b0f86 0x1c8403889dd038e)) (q (w 0x1eac3a78bcd1466 0x1bc435286a10d16 0x28c3418bdf0366 0x2f7c680824d032e) (w 0x28c21480cb06d6 0x7c44cf823680e3 0x6cc03881c904c6 0x2f34051836b17be))) (q (q (w 0x1c60658429049a 0x2f820e3c0a31971 0x1c20e3c1c7038a 0x1002038c0a317ea) (w 0x1f0c03d862f1956 0x26140c28389079a 0x1cc43448bcd17be 0x28c34186a10d16)) (q (w 0xe163418bae847b 0x18bc53482110dbd 0x61411e87c30382 0x2f340cb8385068e) (w 0x1a243418429049a 0x8f21c4c0cb0146 0xabc15a823711da 0x9345e6838904c6)))))) (q (q (q (q (q (w 0x1c45fa80cb0852 0x28c65a8cbd06c6 0x3f407d80f501c6 0x1aa434b86d9155a) (w 0x1f3c3e889d70fb6 0x1c630c87d70f7a 0x9ec13e821f0dbd 0x273c49a421f84a6)) (q (w 0x1f0a11ec9371192 0x20da13dc2810536 0x2f9446743639396 0xf360bf8b908713) (w 0x1c407180fb06c6 0x18643e78983088e 0x12ac3d98b270852 0x111c038835510c2))) (q (q (w 0x10a430c87cf1306 0xd8e59380e30f66 0xd8c06480e30b8d 0x260c223807106aa) (w 0x18643d98b270f9e 0xb0436e40718852 0x3d45e68b128583 0x1140518429049a)) (q (w 0x2c9c223848f064a 0x10a430c87cf1306 0x1ad449d8bee86c7 0x275c05183630882) (w 0xcec59380450fa2 0x18643e78983088e 0xe4413243638852 0x1dac58982510126)))) (q (q (q (w 0x25bc0c240938852 0xafc14c8bcd0f86 0x1ca439381970e2a 0x944198826504ce) (w 0x22921ffc9830006 0x28c21f83ff196a 0x11424f87db0d2e 0x18643e78983088e)) (q (w 0x123c1b18b270852 0x188c49c43ff8936 0x16dc4a2893f120e 0x74c53487210356) (w 0x9343e1874b0536 0x25c41e183cb030a 0x1eac3448339155a 0x260c2238045012e))) (q (q (w 0xa6c2ac41d38146 0x9343e1874b1966 0x2fbc4b881d3030a 0x33435a86891276) (w 0x123c1ff8441012e 0x1f6c34b8aad0146 0x1f444eb87d70f7a 0x1f3c4c18447008a)) (q (w 0xd8c59384290c32 0x1c424e87b300e2 0xa2c58f8ae683a7 0x10a446582211722) (w 0x38c30c87d113ae 0x12740e98355087e 0x74e3d98071093e 0xafa110ca031195))))) (q (q (q (q (w 0x94412786830e22 0x9ac24e832f03f6 0x28c220852904ce 0x2da2128c19f093e) (w 0x28c35a87d90efa 0x111c593804504a2 0x1a5c4eb87cf1306 0x1e345e584290fb6)) (q (w 0x74c0cf86190fa2 0x26c160425180e2 0x1af438a80fb04fe 0x2f0c5de87a30f56) (w 0x13e2160c1f3041e 0x17642e882c10b62 0x22044d48bbf0396 0x127c430801f004e))) (q (q (w 0x1c4071848f0936 0x2c9c128835503a6 0x1f443c687db0db2 0x18643e787d90efa) (w 0x946145826c83a7 0x1c6038849d03a5 0x2c4a049c3430125 0x1ad20e9c3250686)) (q (w 0x74c1c9844b01f2 0x131405c8429064a 0x1044fa40f98996 0x10c01e81ca8583) (w 0x9aa160c2c10896 0x149a1aac1970566 0x1b843b3844b01ea 0x27a1b1c3b1095e)))) (q (q (q (w 0x14840c243c381ea 0xe4c0d687c3079e 0x32ec0038749181e 0x243448caf0d16) (w 0x1f6415681430786 0x2f3465a8a33155a 0x99423f88fd0f9e 0x10a422083b1049a)) (q (w 0x27bc0cb87d113ae 0x50e30c87db0d2e 0x24c1e1c0f50895 0x12e465687230d06) (w 0xec40a18363096e 0x1f444eb844108fe 0x1f6c34b8cb51306 0x93447e87cf179a))) (q (q (w 0x2f7a049c4290c32 0x112c14281438366 0x10a407d84cb01f2 0x134a07cc0b9049a) (w 0x13ca1b1c77306d6 0x32c1b1838d0716 0x2f3407c80b90d6a 0xdae4c18429049a)) (q (w 0x264c17486330db9 0xe2e126819704c2 0x6cc68086630a41 0x74404181f8871b) (w 0x62c3e18299057e 0xe2c1318299871a 0x4b41c983250756 0xdac61a84c30992)))))))) (q (q (q (q (q (q (w 0x2f34519898301f2 0x1ad40658429049a 0x2435f85270e1e 0x28c05c86810d46) (w 0xa1463c814281f3 0x10a41b180fb0896 0x1ad4065824d1306 0x1d1a0a1c0b90d06)) (q (w 0xa1414181b30cc2 0x11141b6829886c7 0x4b41c5826306c6 0x24bc1d68143099a) (w 0x2ab407c847f095e 0x2a5c51986a90db2 0x32c3e78bcd0fb2 0x149c38786b50eda))) (q (q (w 0x1a0435180090d7e 0x32d403880930172 0x93447e87db0d2e 0x38c05184290c32) (w 0x4b625b8bee81f3 0x28c04986b501f2 0x23f43e78bcd00e2 0x24e2148619049a)) (q (w 0x67c5fc847f095d 0x28c35a876d0196 0x67c4f786b5025a 0x9345e688fd0126) (w 0x1f3c03880a30852 0x1f443c687db0d2e 0x2c1429040938c32 0x1dbc07981af09a6)))) (q (q (q (w 0x1b9c4fd868b030e 0xdd207cc3930e86 0x62c19885210386 0x2a5c3e78a330e52) (w 0x1841b9412d8fb2 0x1a2c09641438686 0x3e407a83c5079e 0x192c0ea87c30896)) (q (w 0x12742538197055e 0x11044f7847f04ca 0x275c2558a331306 0x1f6c34b8cb50fa2) (w 0x93447e87cf179a 0x148207cc4290c32 0x844200412d8366 0x1ec00381ad14d2))) (q (q (w 0x149c34f824d032e 0x1f0c317898d0146 0xf3c1b6812d0316 0x2ebc1e483c507a2) (w 0x1b64556843f094e 0x1f6454b8a330d52 0x1ad43e78bcd0956 0x23f407c80b90d06)) (q (w 0x32d40518429049a 0x38c30c87db0d2e 0x29a2003c09300e2 0x1b8c0d68a6f0422) (w 0x2e415782b50d12 0x1c0cf89ef04c6 0x93465a8bcd11fa 0x2ab436c86970126))))) (q (q (q (q (w 0x10a430c87db0f9e 0x3cc04f40078146 0x1c9c3654093824e 0x10c1ba81a50662) (w 0xf241e2844b007a 0x10c225409f8002 0x1b2c1a18061034a 0x404f86eb0e46)) (q (w 0x13142658c8b0003 0x3ce05b8b4e813f 0x2a5c04f82550125 0x27e33087c28127) (w 0xc1948b070699 0x1ba437380930e56 0x132c22583890002 0x1f6c36c80fb099a))) (q (q (w 0x1f6454b87cf1306 0x10a422083b108fe 0x24e30c87d113ae 0x251207cc0f51701) (w 0x27c07c4127939e 0x9f4225409f84aa 0xca401181cb069a 0x27c3e1868b0056)) (q (w 0x13244c18429030a 0xac01181ca83ab 0x280a14cca8b0d16 0xa640d981d50c52) (w 0x1bac37383930e56 0x260c05184290002 0x5b443f40018992 0x40eac83d125a)))) (q (q (q (w 0x1b645568c65024e 0x1f6454b87cf0fb6 0x10a422083b108fe 0x24c30c87d113ae) (w 0x5b444340018146 0x24c0008845126a 0x7c1bb40018146 0x211c0bf89368127)) (q (w 0x13341e68928824f 0x69602081a48533 0x69422543318362 0x1b1c34080fd0362) (w 0xbde04782f6834b 0xbd20f5c08f03d5 0x23c16642f5811e 0xdae0478aba859b))) (q (q (w 0x2d52162c08f0589 0x23c165438b811e 0x4604780108597 0x6a00bc08f002d) (w 0x23c621401b811e 0xffe0478b4a8757 0x17aa269c08f1399 0x23c2df44f3811e)) (q (w 0x90604782408a2f 0x31c216ec08f05b9 0x23c2064521811e 0xa7e047829e881b) (w 0x1f52025c08f0095 0x23c09a4559811e 0x49c31c8220811f 0x24a093c0e3000e)))))) (q (q (q (w 0x2d3c0ba4093875a 0x112c04b80fd03aa 0xa643e789830146 0x132407180070002) (w 0x191430c8071024e 0x94c3e140978852 0x1ba40498aae826b 0x24e051814301e6)) (q (w 0x1b7a064c0c902e9 0x94c3648bcf03de 0x23f416083311096 0x3240d28bdf0e56) (w 0x1b6455680a30126 0x2a5c3e789830fb6 0x49c26484c30fb2 0x25c22284290c32))) (q (q (w 0x1914000829903aa 0x24e0718071000e 0xddc0e281c303f9 0x1b9439782bd069a) (w 0xedc1da83ad0e2a 0xd8c0d682e9030a 0x2a2c07c809f0dd2 0x24c00280b70132)) (q (w 0x1f5c3e780a303aa 0x1f6454b87db155a 0x38c00380010532 0x186409384c90986) (w 0x25c22284290c8a 0x9380e2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2515318402569001887713663194955796),(3,8120885301),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(22,846777897163235461),(23,136347495505989),(24,8560262142083443769477),(25,9408924972659309617328),(26,139104395690157),(27,139100838887605),(28,13423386789),(37,1121523315976626377),(38,999917878961578119),(41,9076798002144061571207),(42,9076770979996205637767),(56,8120942679),(62,8523364151435908554902),(63,389300641935232441916208542080267184160785),(64,828761848245624980),(66,8892371093253319286929),(67,77077913371529712034717846),(71,77078356160951919157158050),(73,76469022662113277027999812),(74,9408924972110560551113),(77,10404368998033204142103),(81,67),(83,2547833),(84,9076798003793396162710),(85,968373436358566035),(87,4686035998004511760409),(105,136903627546777),(111,153933708468243),(113,8120885273),(118,72846304040972138493558980),(121,3911061060683189886982),(124,170430141284371),(128,689133764974657566),(129,1040449724912705683),(130,66524614639638),(146,67628085788694),(147,9334620021377246953559),(149,14020088513050473963580),(150,196819964190790),(151,1121530463204991192),(152,75564874335441879278280861),(153,13171439194919468965932),(154,1860053722890649659),(156,1121499673456427156),(157,534855084371945943980223701127),(158,1121514518205628597),(159,139104395829405),(162,972895723387936791),(163,102265185853589),(165,107603732844979539262873668),(168,3025572305851933671444),(169,563012082606768181),(171,1139547609419415733),(174,609136020754362200886062203080),(175,1121523314164293729),(179,1535741218305245192),(180,1130525566757953671),(193,1148554810352263352),(195,218259904036963),(196,1148554810352263394),(197,224307217989731),(212,11544076420),(221,109961833676816),(222,169328817643540),(223,15436406918),(227,15267726098725588254896933388118235322201193107958797107773444),(233,262470492369504218070599090194),(234,58830314782744),(236,1427699359885410348),(239,14093884498193834369118),(241,1135011022027219100),(242,1697926884815781926),(244,886458763679836605567986024486),(245,102266259734690),(252,3300880529891482648378442641794165782192635908),(255,3579091732646768836616),(256,1148557009174192318),(257,9002839869819446468756),(262,109955994861584),(267,170427658133519),(269,1603336999258267693),(271,8783263840141658293602780870533134),(274,69827377684511),(275,1121530463204991160),(277,77078245480486929828659406),(281,1783483730447704081),(283,402911936165812398194393651179328431505412),(286,1008875594085826612),(287,1819512526996881452),(288,132503634845858),(289,1787965337627713540),(292,11678310551),(296,846776246755074196),(301,102266662445202),(310,846777897163456660),(315,881489779466085914585439445060),(317,124833028297934009629294630),(332,307039356430467425853430292504),(334,126035017979635242799349786),(335,9335178535357113548962),(338,1139547611432943769),(339,1148553159809392795),(340,1121523315305422983),(352,12618906059741294002183),(354,103915527094429),(356,1657386790648520749),(357,1139514621721690274),(358,1139514621251829917),(359,138554572144737),(362,1148555360443572383),(366,9408979020801566482594),(368,1603336999258325045),(369,1085491220154343625),(373,1720444882952609823),(377,11732696745459447185438),(378,105014904504479),(379,140200551743650),(380,1612349146651205702),(383,572025880273731615),(384,212949263467218831024366600196),(386,1603338098971320373),(387,1783487581959700529),(392,80273342496835),(396,1148557009912430780),(397,887298196832829572),(398,896305396087570564),(399,950348591616016516),(400,124804368744580),(405,77078097870495646589051078),(410,13423386756),(411,13691822212),(421,12027664488512367419398),(423,12027736550504854511622),(425,74357719601440902302261449),(426,1387137825308385300),(429,107603733124237347621978180),(433,8377645419076633698935210775035926),(434,1035941177416278150),(436,6678288876409117179928),(437,103915996954786),(439,9371954918370355814558),(440,262463237744553761984097738756),(446,11363464594523140005933),(450,37782842924017844161134596),(452,69277554925620),(453,139100905914530),(454,108210298408848794959003701),(455,10268475420),(456,15237452002731642806322),(457,15053020595190753755202),(459,923326993851793540),(461,153933305774099),(462,932334193106534532),(464,3456788386828252150477609806113915610052214788),(465,986377388634980484),(466,1121523315909402777),(467,119860593524899),(469,5132058769976568396451933037494434),(471,1148557009912266936),(473,484580867991042345405566264820243863289892),(476,76473560916982665657426068),(481,1540278906820018195),(486,1013379193712836632),(489,15237582624165011775561),(490,139105000128697),(494,572013784303312944),(504,1477234009259450376),(511,9408947495607328972962),(512,3300880529891482616189885557441071467808735236),(515,71939277553794800009076881),(517,8744801644813093511366),(518,65894390187793823386845316),(523,153937466794009),(526,1337638915230441525),(535,178283313818643190094904737796),(539,1013412181344215186),(542,6711681054),(550,1612356293946564646),(551,115465624213973144219402278),(552,2793753),(553,13209409044479287279623),(554,99512312578073),(556,999917878962077846),(559,1013428127551529110),(568,977365238222078024),(573,123705258917912),(579,139104932790453),(580,34156213174253781957345348),(581,69823657410009289765077124),(593,1860056473280430142),(617,9408947495606255190178),(620,7261984150550986895125064903630916),(633,77078356160951918754439330),(637,9076811512392852226198),(641,9187550532977523703905),(648,3407993),(651,631425893670531660571934654626),(656,1148550411634221218),(658,1603340847750209572),(659,1751936540138848260),(660,13135468948546837192724),(663,9335174032859279589529),(665,9408924972109419585698),(676,1139548161256030396),(681,421971238626495623837598853285390089117700),(682,1612345298024652847),(683,15976740411108122673190),(684,1013429776953188487),(689,51509329287318229499362734643490111492),(693,13429734148748914294828),(694,13429788193594314162220),(695,13429788191944442740780),(700,131957301805228),(701,1396185706023608345),(710,13503521126143398363182),(711,13503584177088541343790),(721,1144046262788341966),(722,1080995317645164718),(723,1144046262788145326),(726,1477224663142137881),(740,1387177408666705956),(750,1927607717301207090),(786,38386604875566957466009631),(787,136904768684216),(790,13208332683066888069164),(794,886454532439467931273647128580),(795,56831393532348857358355299704114429972),(800,1148555905367113890),(801,1144052860663316666),(804,9187586568371679535305),(809,812120705884426399566742855701),(811,16980476092),(812,1333105625097601049),(813,169328817643545),(827,140203706269886),(828,138551887888453),(829,1072164283802944757201960869926),(830,138546787033125),(831,136905640345637),(832,1769950938648330244),(833,1787965337157812228),(834,139651399532613),(835,1751958533056086060),(836,1823994134176776196),(837,1842008532686258180),(838,1603340847750471748),(839,1265540635704983572),(840,314468809833471633322033012780),(841,2810165),(842,170427859386390),(843,3547445),(844,9076798001593969721415),(845,563012082741321781),(851,3350799),(852,3547409),(853,1769972931565568044),(858,1842008535035191302),(860,3514649),(861,3547417),(864,10408210973824503803636815744101744682970014534577123897065859070036246546),(865,3514655),(866,1121528813467541688),(870,11363757359285445885972),(873,115461677079162465094197310),(874,3481897),(875,896264158159601689),(876,3547433),(877,128452426897000134244352014),(878,124826092160020613624643610),(879,1783483730447679532),(881,1819512527466643500),(882,1842030525603495980),(883,14499618272979467206722),(884,307041169819174324852864073756),(885,14942340130748496445506),(886,33853833920188962826453008),(887,14093884496543895789647),(889,3285297),(891,2433305),(894,13422338053),(895,2951807851951802228744),(897,3137847),(900,38388006967746292265304095),(901,1148555360644874430),(902,139105000169653),(905,37480611392548597035008028),(906,3350845),(907,14462814841979846115358),(908,8781695141208057897161),(909,3350847),(910,80273342496875),(911,9076798001593969074199),(913,2150183033198643116711202311913476),(914,262474119626695511910847709250),(918,3252551),(923,508966136420270097),(924,109961632555080),(925,47833453633556),(927,16980566204),(928,1878068121400131634),(929,14610298737421724516418),(930,981897982155882520),(934,1008925626965622871),(937,12581143384562709635110),(938,1139534415481462938),(939,3514709),(941,3210102802481169088534),(943,3137879),(945,31133049957880832490520598),(952,80273342496868),(956,66523675017224),(957,2433145),(958,3514721),(959,900800198816596040),(960,16912253025),(961,1134987379439861884),(962,1143994578694602878),(963,1080944183911415920),(964,963850593599782998),(966,3416421),(967,14056927951404959326309),(968,3481957),(971,227056533954661),(973,3449191),(974,3481959),(975,1148557009375518910),(978,1035908187637710950),(980,61147003104704680988997221355635703874),(984,684627416702812184),(988,26297162171447533184950280),(989,124826092371712337643085874),(990,3481969),(991,1008886589873487968),(992,1148555359906750654),(993,1860053722890649650),(994,810728206269186100),(995,657604719426961424),(996,1878056574514593845),(997,51177427936563469212387987540404125700),(998,1117012568181407864),(1001,9408852906269715611798),(1006,1396163717401821215),(1007,188570405322774),(1008,210560637878294),(1009,1139548161054736588),(1010,38388006967745192753618973),(1012,3416445),(1013,544968543817842708),(1014,98530627489892761056911366),(1015,2292182188181463838263381710028846),(1016,66524480446484),(1017,63639366473741677211932927918286323806),(1018,11363649242107861958661),(1027,66527231909908),(1028,1711437685778645052),(1030,14647012061239258005510),(1031,8855473082259450224692),(1037,123155570753564),(1044,77078356133924276226678990),(1047,1148538315999994054),(1048,1098979476296196124),(1055,10268442652),(1065,32039596730626465721270276),(1077,1603338098971279413),(1080,170430141186055),(1081,711649014467035166),(1088,1333121018260267013),(1093,109961364504585),(1095,1139477232956809269),(1097,12101573072442572177416),(1098,544972942334140441),(1100,163281033789465),(1102,67707852686166665206702105),(1104,16980050101),(1106,247610980104290664207699984388),(1108,170431214927894),(1109,139101979844796),(1111,314473646385412919117069566022),(1112,1860038328989302806),(1114,6896281737849373187761348664532998),(1116,30528992813381748808515604),(1118,154487692648470),(1121,8523395679932774949014),(1128,195719848542285),(1134,2951807851951399534600),(1136,9076766467046702309459),(1138,162734633418760),(1140,423386195406536724),(1141,17614238560735380151456110419145769004),(1143,1860040528281354290),(1144,1148557009710989502),(1146,1612358493171146853),(1148,1116972980930379896),(1150,1697904893777821703),(1152,1720444883154198590),(1158,1643872141999194156),(1167,14093884498192559104071),(1182,284382278386798565918671112991522021566932500561281087),(1188,487335859104958825437726186968513146568708),(1194,1261021641035636744),(1196,1333091880396857361),(1198,117571947095157761389420610),(1200,1261021641035644935),(1209,74356907868128919269482655),(1210,1720444885033271358),(1211,1720444885033271327),(1212,188022797295638),(1213,1720444882952806462),(1214,1333091880531075089),(1215,1387164214594281522),(1216,9408812373322977894598),(1217,3383639),(1219,13209264929290070573078),(1220,463922444504735766),(1221,3383607),(1223,34088417435670),(1224,1261037034668236822),(1225,421971238626495623837598853285389619216388),(1226,13134644792563942072373),(1227,153937466564628),(1228,14093884498193834369086),(1229,140203706269907),(1230,66522131382292),(1231,170428396429350),(1232,14094708658023879393302),(1233,9408961008054606307512),(1234,170428463489046),(1235,13209264933140576059430),(1236,195719848542213),(1237,3383679),(1238,9408961008054606168217),(1239,1603336999258365988),(1240,11363464594523139842073),(1241,93699942347398218380722214),(1242,139104798802156),(1243,138553565610014),(1244,138546787385374),(1245,977365239832772680),(1246,977347096280104984),(1247,572025880273862718),(1248,140204713083068),(1249,123709555343455),(1250,136347495694366),(1251,75264635254997319425065032),(1252,12950091770787864870978),(1253,10268442654),(1255,17114833077),(1256,1139547610493419735),(1257,2941271),(1258,2548021),(1259,3416405),(1260,8523368657784919367830),(1261,1139547611432943800),(1262,13209264929288661360678),(1263,1148557008704356511),(1264,13208364209366677250121),(1265,1148557009576886460),(1266,86871686496284),(1267,38388006967746293205008422),(1268,1121528812863561912),(1269,9113790554088039424148),(1270,8006697660043565269044),(1271,169328347742228),(1272,881489781753752399548202385444),(1273,136905774579798),(1275,1261055726097432584),(1276,136905640345652),(1277,262470492037476332793191841836),(1278,1121530462735098040),(1279,73752444890753310780997704),(1280,1103491867922202676),(1281,16980590773),(1282,9076901584935490994326),(1283,13577884562641187070032),(1284,2531449),(1285,66524010545172),(1286,13577312605488041033805),(1287,139104999612573),(1288,3416373),(1289,139104395829436),(1290,2793781),(1291,3025572302003441532948),(1292,977391630326628438),(1293,977365239832690760),(1294,2924885),(1295,3726683700737352171540),(1296,74356907868128918866485383),(1297,1148554810553598136),(1298,138548666441752),(1299,98966314942516),(1300,117658012614742),(1301,16980082797),(1302,3449209),(1303,1333103425403027461),(1304,8302007728899599098006),(1305,3383655),(1306,2941285),(1307,1720444882952871998),(1308,119860593524836),(1309,9261373529272213880982),(1310,1148554810553467064),(1311,169878707675158),(1312,279252316371206164),(1313,609139345669368572183893950536),(1314,41543425797410182436457300083856261254),(1315,3121529),(1316,169328817643556),(1317,2531625),(1318,16979435581),(1319,2271904730338006202848682145497134),(1320,14647975838706609324036),(1321,1265555480655724552),(1322,1148557009711120606),(1323,4686035998005317124127),(1324,2555846082366163931527589801771038),(1325,2150158270771006118223683948429316),(1326,12618036865013211799574),(1327,8560262142083645120710),(1328,12618144956902162448454),(1329,83567783223320),(1330,180875166253076),(1331,1139531116677685405),(1332,170428463489062),(1333,3514711),(1334,13577375657532561612848),(1335,1333121018596032550),(1336,86321863573528),(1337,707148712904220696),(1338,1148541614736162970),(1339,9408924972109419585712),(1340,77078245493997728710770894),(1341,136905708339381),(1342,262463237744553761985037221892),(1343,85772108308504),(1344,98966516277300),(1345,1603340847750348853),(1346,65289669010057028514816133),(1347,11678310534),(1348,188022797295686),(1349,170430141087763),(1350,2531609),(1351,1333105625097617433),(1352,14093884496544566927454),(1353,188569599918102),(1354,1616862093402554430),(1355,3514697),(1356,38387896273766103323754518),(1357,1585329197751713809),(1358,98966515687445),(1359,117653515968549),(1360,1121530463808970936),(1361,1261037034399662085),(1362,153933305790481),(1363,8781695141207319584934),(1364,109963242938420),(1365,9076843046387410583686),(1366,3547447),(1367,163423802254450952530827460612),(1368,12101573072442572193817),(1369,169328347742233),(1370,12101573072442572193860),(1371,108211995432745131888648241),(1372,114861087508179586625601596),(1374,1477236208484032582),(1375,139104597016763),(1376,76775091584784699926102169),(1377,900805692213108757),(1378,10536878110),(1379,1387137825643986969),(1380,69822545387545),(1381,3481929),(1382,544996034964373542),(1383,963849490866053129),(1384,6711132188),(1385,139654889193569),(1386,18790686727),(1387,1396172513494687769),(1388,1148557009711120574),(1389,572024229797994543),(1390,1333121018595950600),(1391,153933305774097),(1392,8560329705974398500998),(1393,1914090321685004326),(1394,1134993975838171159),(1395,138548733771804),(1396,138548733771873),(1397,1008885487810846729),(1398,14020088513050473570349),(1399,13577375657530682368048),(1400,9372067513305284984928),(1401,1121520016703291573),(1402,74357239914028594649227462),(1403,9076811514592278274246),(1404,26296571781038489540403204),(1405,103915996954748),(1406,33249260460539738727956502),(1407,14020097521898996146236),(1408,12544596665889076969492),(1409,9408852905719624155286),(1410,314470321470415540720478142508),(1411,49183525179845368217372093676605554694),(1412,1544774809060671496),(1413,34156213174254881468710950),(1414,38388006967746293204910118),(1415,196819964190821),(1416,314470019238996675755539480598),(1417,17614096576439003086086872860815671302),(1418,3984951637365200814100),(1419,140204713083065),(1420,196819494387782),(1421,1121528813870317752),(1422,9335151482972554043540),(1423,102768029566522674045927492),(1424,123707138146334),(1425,14093884491595489370191),(1426,10268680288),(1428,572025880273731646),(1429,1148553160883462334),(1430,12101573059248096681992),(1431,8781690634858913120422),(1432,9408965512751396298927),(1433,9408852906269715513494),(1434,1477224663142137873),(1435,117658213949526),(1436,1612349146651205670),(1437,1878060425019826196),(1438,66523809234966),(1439,1612345298226036774),(1440,13208332683068834390054),(1441,63478101351935288035819502192730816592),(1442,139100838797477),(1443,1080947483116707864),(1444,544994935318159380),(1446,1720444884831576111),(1448,85772108734599),(1449,8855337958878606925848),(1451,77078097884006443725979810),(1452,563016481458921525),(1453,162730271219717),(1454,14094708658023879139353),(1455,139104597016699),(1456,1657454962584436816),(1457,1788082988123414553),(1458,16912711777),(1459,202317723689008),(1461,1333099027826524196),(1462,3023129),(1463,1148557007630352543),(1464,139648446742625),(1465,14314948152665208881180),(1466,138553900974177),(1467,1396149423549333526),(1468,140204712845471),(1469,1720513061331132478),(1470,140204444549301),(1471,186926976614468),(1473,170428463259667),(1474,196819494412358),(1475,1148557008100319422),(1476,1720444884026662943),(1477,9408812373322977894601),(1478,76473782561672414241456300),(1479,170432557203494),(1480,684616420914790424),(1481,1477236208484032537),(1482,9261373532570748764310),(1483,8523409192380991725769),(1484,13208440776058035019846),(1485,2941239),(1486,13135221294547797295172),(1487,1396185709312000031),(1488,153936527040534),(1489,10536337424),(1490,1396149972701011993),(1491,38085074311364760144543774),(1492,9408965508355497582782),(1493,138552827191382),(1494,138555109081185),(1495,1783494179029631042),(1496,197366498246678),(1497,631423777755100336306609701014),(1498,307042983687519092713074475052),(1499,9408924972110828986569),(1500,139100368961684),(1501,1720545490481061935),(1504,170432825614374),(1505,13429788193594314162225),(1506,1612345298225651719),(1507,210015244607582),(1508,9261373532570816012438),(1509,195720251220004),(1510,227056332455986),(1512,1396143375564267558),(1513,98966314582044),(1514,1612345298024325127),(1515,14093884495994609451030),(1516,9408961008054606422200),(1517,9408974517205159870566),(1518,18790686725),(1520,50516180932561745549005565100491374600),(1521,13209454080476299665487),(1523,2302073),(1524,66522131382280),(1525,1603336999258398788),(1526,9298163434072474353694),(1527,1837526928593633346),(1528,170437120507942),(1529,1603340847884836932),(1531,980480551227314684194674253890),(1532,195719848370212),(1533,1477236208014245896),(1534,1148550411634589886),(1535,1477224663142154265),(1536,13134644785964523036708),(1537,14094897809210108289103),(1538,14020088513049668231213),(1539,13134644785964523167780),(1540,5050929131561961719255896442732696),(1541,1657386792527716423),(1542,138553565610008),(1544,1333121018260299781),(1545,1396143374758756361),(1547,119688342092277903713206338),(1548,195720251220036),(1549,66523675000840),(1550,1720444884026376251),(1551,1396143374825938969),(1552,207260492267528),(1553,1603406268692201508),(1554,2576128491667288936085707345477676),(1555,2941049),(1556,463926291520061448),(1557,12064648055249806393410),(1558,2150187984959095415146879673450502),(1559,981902380337037398),(1560,193520556818509),(1561,65289669023569476798447748),(1563,196819494412367),(1564,1720444885033402462),(1565,421967749342159459622477478531062644752388),(1566,1720506457818873950),(1567,1932057985513848840),(1568,571978045477560328),(1570,9150670547930928717944),(1571,1400633229484130312),(1572,163279154626568),(1573,7464832944337904382840132078010414),(1574,1121531563521802421),(1575,1148554810553598168),(1576,963857187447447575),(1577,12987985061900918005828),(1578,1098981675520925859),(1579,9076798002144061571143),(1580,12027664488512367419431),(1581,1396172512689307655),(1582,2271904729128194831414527776571396),(1583,1612345298024800335),(1584,262470492037476332792856092678),(1585,1585320400517718047),(1587,1076486768202145926),(1588,1076488417469587590),(1589,9335174032859279843512),(1590,1585320401457192977),(1591,1724945734069534770),(1593,13577312604388260708369),(1594,13208377720165357969481),(1595,14093884491596093440062),(1597,13577312605487772540976),(1598,3800484187831408033812),(1599,210015244501051),(1600,136905774579814),(1601,51682885181460),(1602,51682885214233),(1603,1008926177124515936),(1604,1544791303614152742),(1605,262470492037476332790507159556),(1606,12101501009351378804804),(1607,12101573059248096747537),(1608,8892393620598513279152),(1609,13135613063734913171476),(1610,1603340847884836900),(1611,66527836299286),(1612,1540278906820018201),(1613,1396185707030241305),(1614,1387164214124494868),(1615,2924665),(1616,169331569106964),(1617,13577312605488510918735),(1618,13909417055807471452239),(1619,3088695),(1623,6896266878035060950692129249738756),(1624,2150158270770895451292580360273924),(1627,67707889606689056719814681),(1629,51510160965148391581751648219505410052),(1631,1396163717401845785),(1632,1148555360108077278),(1633,12618144951404268347417),(1634,1697897196391268360),(1635,1148550411231813822),(1638,74357719596934552016502918),(1639,9076870068535266394151),(1640,16980476061),(1643,2924853),(1645,1333121018596032520),(1647,2150187984958800258232302042628102),(1648,139105000169660),(1649,9187325324955051303060),(1650,9408961008055680172233),(1651,36875853429412795251048468),(1653,1121530463137759433),(1654,1396149972902338585),(1655,136905573982361),(1656,1400686560898859058),(1657,228701640097800),(1660,1616832403098599449),(1662,1121530463808970968),(1663,1878068121400131637),(1664,170431215026229),(1665,66527366201397),(1667,544992183921664025),(1668,1261037034399776776),(1669,1148555360645005502),(1671,162734633517064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10bc0e28bc10465 0x24a04bc0a30d06 0x38c0038001087e 0x3ca049c0710c8a) (w 0x114c5ad8aaf03aa 0x132404981b31516 0x1c40008299024e 0x2ab407180a3000e)) (q (w 0x28cc4c187db0db2 0x632286190f9e 0x2332049c25304f5 0x26643788d913be) (w 0x1c400084bb0879 0x27e12983908003 0x20ea000c0010f01 0x5fc49440b782fe))) (q (q (w 0x38c079c8390193 0x18bc09a40018002 0x272c23d8836824f 0x50e00887c4826b) (w 0x20da0bac21b0575 0x191c3dd41859036 0x7163438b72834b 0x9b40ca8c9f1795)) (q (w 0x29620eac0d505a2 0x7f634889fb05ce 0xc9c0fe819b1801 0x6b40d983c919be) (w 0x3d454580f90896 0x2ab40518429000a 0x1f44253878d0fb6 0x430c87cf1306)))) (q (q (q (w 0x16038847f093a 0x6940938237043d 0x1a0c36c85050ad2 0x71c4cf40f98146) (w 0x7e415d807b03ae 0x1bc435085b30c9e 0x174405186830e22 0xf3c22580f90a1a)) (q (w 0x2ebc1e483c507a2 0x28c21482c10d06 0x1aa436c8aad00e2 0x129c3f4878d0fb6) (w 0x1ef43e789830fa2 0x38c00386190fae 0x4193832f000a 0x6962ea864e81f3))) (q (q (w 0x6b420082110502 0x1ec0ba83c507a2 0x1a843888baf0dbe 0x2ab403880a30d06) (w 0x1e343ed86a90db2 0x1c3e884a70fd2 0xc9c197800501c6 0x141c09385090336)) (q (w 0x430c87cf01f2 0xbb452c407b8852 0xa1c1e4893d03fa 0x23f40d8844b0baa) (w 0x66c283807b01fa 0x2ab4051842901f2 0x129c3f4878d0fb6 0x18643e789830fa2))))) (q (q (q (q (w 0x1c423f849d0002 0x7f43ee86c080f7 0x1f6c55680a300e2 0x3e60008619094e) (w 0x2f820bac0910dd9 0x1b7404d86bf0de6 0x132c225827f02ea 0x3e41e483c507a2)) (q (w 0x944408b5b035a 0x17642808aaf003e 0x191c2b4855d0c9a 0x1c289850f0582) (w 0x1aa436c80e30146 0x1f3c4c1878d0fb6 0x14038847f093a 0x275c214807b0882))) (q (q (w 0x26e00086190fa2 0x33c225895d0d59 0x110404d802715f2 0x10a423f800500f6) (w 0x38c051800700e2 0x260c3e884a713ae 0x1625586190f9e 0xa2c0ea84ab10bd)) (q (w 0x38c002883d119e 0x235a002c001000e 0xbcc0f440278132 0x140458781b30126) (w 0xda4013407b9466 0x127c5f7871b00f6 0x10a425d84b70972 0x12c407180a3000e)))) (q (q (q (w 0x2ab43e78071000a 0x600086190fb6 0x411e80e30799 0x4d2002c007000a) (w 0x14266800101c6 0x6c3c1400180e2 0x100c2ac8011000b 0x5c3d24007881e)) (q (w 0x24b2013c0110036 0x5ac0bf887f0976 0x4071883d00e2 0x1c60b288628003) (w 0x1ee0b781651005 0xdb204cc57d0b99 0x212204dc3c9078a 0x33e562885902e2))) (q (q (w 0x38e00d80170285 0x289c07cc0cb107d 0x5d60b589e48287 0x21ba0e3c5df13d5) (w 0x120eac827018a 0x2322002c011002e 0x112a0ebc837018a 0x140428741e98686)) (q (w 0x210406288d283f3 0x2094065882c8423 0x15f433b421f953a 0x7a607e81e88443) (w 0x72119c55d0a25 0x8de008801b002e 0x8f630182d31639 0x1a2a13dc3291961)))))) (q (q (q (q (q (w 0x199a14cc0b30186 0x140446842bb8b0a 0x16142da42bd8f1a 0xcc61f384f885e7) (w 0x210a1a6c1f106f9 0x29721b4c865017e 0x2fc423437d93a6 0x2fc41b439190d2)) (q (w 0x2fc41343b790b2 0xec437443cd9092 0x232c3a98b0087a3 0x10f62cb852c8803) (w 0x265a222c1670881 0x114e214844108a2 0x18da282cc891931 0x1c1c4eb86b914d6))) (q (q (w 0x2b0427e45918e02 0x19441ca83990776 0x287458f45b78fc6 0x15f4296427784ee) (w 0xbce5a682f28a5b 0x30722dfc1ef0b69 0x171e319825318de 0x32622f5c5d50ccd)) (q (w 0xbf438546239306 0x191e2e883b28c5f 0xf4e1e987331919 0x288a327c57d16c1) (w 0xb6442746878bfe 0x1a7e10c86668d3b 0x16d2350c2190b19 0x1102351c5bb078e)))) (q (q (q (w 0xd0c58446a58046 0x294c08d46ad83d2 0x167c3058a548d7b 0x1afe25588588b3f) (w 0x1d04220825f0a1d 0x337a12fc9d70f1a 0x25e422584c90082 0x10a4359875d0232)) (q (w 0x1b060568b148993 0x18da363c05f0231 0x1bec4c186b90eae 0x2a5459c46378dea) (w 0x129c24a89fa8d93 0x141e28384408d97 0x15aa36ec215174d 0x1ddc27c456b921a))) (q (q (w 0x2c4c35a844113ae 0x10a424d848f17de 0x1b8619d83f70146 0x173a374c2ab0cb5) (w 0x12ac41244118822 0xd241a38c8a8de3 0x1c2e53288928de7 0x110238dc3fd0b71)) (q (w 0x275c1338caf0056 0x123c0e947219422 0x1ca63ef89788e4f 0x7d415f82ef03b1) (w 0x287c2ec826883b3 0x1d6a397c441142a 0x2fba399c1b90692 0x7d438947478d6a))))) (q (q (q (q (w 0xdb23a5c2950e93 0x1b84544474f8686 0x22d2370c7511306 0x1d844eb8acb0e9e) (w 0x1d3e19384290eba 0xc9c3a9c68b0315 0x1d9e0a88ce70652 0x1e3412f862906b5)) (q (w 0x12c42be8a5484bf 0x1d743cc8a8913c2 0x10a4280832704be 0x97e1a086050bfe) (w 0x1d9432a86970dd1 0x263a1adc4290892 0xd6c258867505ca 0xd6e2ff86390c0a))) (q (q (w 0x18d2374cc3d0a05 0x1bd4197876b9466 0x140420e82671172 0x2c1a3b7c24d033e) (w 0x93421481510936 0x1dde0ce8cba8ee7 0xaac18782310392 0x298417282e90ee6)) (q (w 0x1c04368875d1a02 0x10a407a80fd0e42 0x1dce3b781b3049a 0x25a3c0ca930891) (w 0x10740e586351736 0x6cc126819f07ba 0x1ece0ba821e8f47 0x1e8c3d981731071)))) (q (q (q (w 0x3f43b980cb019a 0x6cc3c080f501f6 0x97405184290972 0x3ec4e54773849a) (w 0xc1d887228f67 0x130c4eb87210882 0x1d6c3c08701068e 0x20e43d98733050a)) (q (w 0x93405184290ede 0x3f439940038366 0x1e8c0a188388e47 0xc06680b90e46) (w 0x93412e84290ee6 0x1ddc32982668007 0x3404545872305d2 0x2ab434b8acb0366))) (q (q (w 0x10a453087650ec2 0x111a0a1c341049a 0x262c4c18a33071a 0x6cc3128134871b) (w 0x10a400183410286 0x285a001c24d0146 0x20e20a1c19f064e 0x50c079462582fe)) (q (w 0x1952079c24d0852 0x5ec10f465385b2 0x97407980f903ae 0x260c0e98a6081e7) (w 0x5443b386f50c62 0x11020a8c42904ca 0x260c3ab8a610e4e 0x1c9e21486f50df6))))))) (q (q (q (q (q (q (w 0x1d44556809f0eed 0x29ac223409f8eb2 0x123c31981d30bba 0x27c24f8441057e) (w 0x1a2c293818b0e1e 0x1c9c13381f5033a 0x12e407a80fd02a2 0x546214824d0286)) (q (w 0x1a5c132874904cd 0x127c17482ef0eca 0x9340a8872912f2 0x32c0ba41518972) (w 0x181c31041d381f6 0x177623b883b088f 0x17fc1b384f503a6 0xbc40ba41d38886))) (q (q (w 0x17740e987290e4f 0x13d425c81510196 0x1914221836701e6 0xc12680a30bfe) (w 0x20ec0bf892a81e7 0x18444de86210c0e 0x1d4c04f41518bfe 0x1a5c1328267033a)) (q (w 0x5d204fc24d0eb2 0x74e07d8175893e 0x20cc41d853b044d 0x1ca424f87268bbb) (w 0x177425c824d03a6 0x17fc00180f302a2 0x156c60588408007 0xb6432b8cdf0756)))) (q (q (q (w 0xce4412848f0936 0x260c3de8a61093e 0x28c21486f50df2 0x32ba079c83b1056) (w 0x3284133809f033a 0x10a407a80fd01e6 0x18744de824d0146 0x181c2ff88330a76)) (q (w 0x184400182911076 0x1a5c6508838813f 0x12e404f89790eca 0x20cc29d861d137a) (w 0xa4441d86070bfe 0x29c204fc6110006 0x3ce12e821f01f6 0x87c0798a730e51))) (q (q (w 0x18744de84b9013e 0x9742ff88330a76 0x20ec3038611049a 0x22d204fc0030522) (w 0xf4c3a781e90dc2 0x20e4420832707ee 0x12e423b861d0a6e 0x28c214844309ea)) (q (w 0x75a079c3670c0e 0x2e410f80f302f6 0xa4441d825d0bfe 0x1d6a079c09f0006) (w 0x20e20a8c1b10686 0x27c07981d38286 0xc148824d0852 0x3343d18838813f))))) (q (q (q (q (w 0x2e4214824d0e46 0x25c3ab86a481e7 0x99c0e481cb0df6 0x1b4468082e90eee) (w 0x93405187210e02 0x4d204bc76f0366 0x3d43c084b9099a 0x93439180f3012e)) (q (w 0x20e204bc1b30852 0xd041c6878b060a 0xc148809f012e 0x67c63e40038852) (w 0x27e0368b2c812f 0x1daa079c3f91669 0x14343ca878b0db2 0x3d61268501033e))) (q (q (w 0x87c0f4c2d91381 0x20921c6c25d0bfe 0x2c5a1fcc49f03d2 0xfe44de45dd8bfe) (w 0x17fc30885dd147a 0x10a412681d28d4b 0xc423838d0d4a 0xe362e183fe83a7)) (q (w 0x11d42e1c17310a9 0x194c43446a5854a 0x17fc35285e90c0a 0x1b860b988688d4b) (w 0x168433947218196 0x2134393c38b05ee 0x18e416b82d910ba 0x1d3e2ff89c08e67)))) (q (q (q (w 0x97c1c747338e66 0x32c35287210e66 0x97c30286e084bf 0x127c4dd425f8196) (w 0xe3e3528611054a 0x1944197855b01e9 0x2514280819f143e 0xe3c2f486051902)) (q (w 0x50a1c7c5ff0852 0x67c352ca1f0bb2 0x1c861b389450d0a 0x1c8204bc0971289) (w 0x1cba390c38f0852 0x1c9a397c327033e 0xb5c31c89391146 0x10a43a782ab0e5e))) (q (q (w 0x228c17b85168e4f 0x187c214872f0a82 0xb5c15582910bfe 0x1c9c1b385150e9e) (w 0x187e12f838f0e42 0x187c30280971901 0x10a40e9825f071e 0x262c04940038006)) (q (w 0x20b4146823c8127 0x74e0d98288812f 0x1844152823d13d9 0x16dc464425f8522) (w 0xb4c14680368513 0x97a1c7c82d006f 0x338212fc2a5023e 0x1cfc12f45b78bd2)))))) (q (q (q (q (q (w 0x14f424f82888c3f 0x213c46289ed0c4e 0x17a430f82d905a6 0x110c1c7829104be) (w 0x97e00185ff0c22 0x2324144c49f17a5 0x1c86148823d0c3f 0x136213bc32704ed)) (q (w 0x1d843c68acb0f3a 0x298426cc5010eba 0x10a446488cb1552 0x1c82393c34106ce) (w 0x2322297c2910a5e 0xb64169884f093e 0x1cbe2db852e8e43 0x2364466817f0e4d))) (q (q (w 0x14bc303872f05a6 0x47c1524097812e 0x10022dbc5b70a5f 0x16dc16988cd0366) (w 0x2b41c7852f0c0e 0x25e001825f012e 0xa9423987210e9d 0x25c32e86051722)) (q (w 0x23a2001c0030c8a 0x2a94405409781d2 0x213c3b281770d76 0x97e0778c8512f2) (w 0x97c1c7c0c51905 0x12e4001853b14f6 0x1c2c14c8bee84bf 0x2aa403783d30d5a)))) (q (q (q (w 0x28c1c788d3118a 0x276c30e828d0a6e 0x10a4221825f08ee 0x13d400181110bfe) (w 0x12e4641425f8972 0x29ea1e9c003018a 0x262200c28d1812 0x202c28e8247083e)) (q (w 0x17644628aa50a7a 0x22c43c089890d62 0x1d843ce80ef0366 0x233404cc0ef12f2) (w 0x44421484430802 0x2b8c3b0440189ea 0x3bc3c089790bb2 0x10a4466880f0366))) (q (q (w 0x12e42008037083f 0xc12f83d30bfe 0x10062ec8a1e84bf 0x1d5c264832d0881) (w 0x132655986fb1422 0x1644508819f1565 0x3bc65f852f8e02 0x50c26445b7818a)) (q (w 0x3bc0628429033e 0xd8c3584143849a 0x65c0e186e50232 0xba417782851566) (w 0x9342db85910c6e 0xd8e062842901de 0x1a92264c53b0c91 0x50a31bc19f064e))))) (q (q (q (q (w 0xe3c26183630ede 0x9ea0a1c0a3018a 0x29ec464427b8626 0x23221b1c53b0992) (w 0x26a43794649806e 0x2ab43c682bd1516 0x130c28087a10f32 0x6cc0778b0f15fa)) (q (w 0x2334407841f1196 0x276c30e828d0a7a 0x10a41b1864908de 0x130e05181430bfe) (w 0x232423b828d13b5 0xa340bd8a9c8c93 0x5ec4508a9c8d4b 0x59c58046a58d4a))) (q (q (w 0xdc46280ef00de 0x130c32486a502cf 0x97c0a181110886 0x26420f425f8006) (w 0x26625c8429119a 0x26420fc2d30e7d 0xf4c12f80030c0e 0xf4e26688e88133)) (q (w 0x50c00140e981d2 0x2a740748b208287 0x107c4648ce105b2 0xbc439444c38bd2) (w 0x130c0014649899a 0x2660a1809904be 0x2acc37d86b9082d 0x3bc1ad8945033e)))) (q (q (q (w 0x25e25d80968287 0x50e00180990285 0x4e212fc0ef06b5 0x17d431c88d905a6) (w 0x2640a180ad19c2 0xb641698a9c86b7 0x2dc21adc00306b6 0x2a02261c88902ca)) (q (w 0x130c3a782d905a6 0x50c04c835b012e 0x107c46c41438006 0x262c454895086b7) (w 0x2acc48a86f50992 0x24dc4a2819f0c6e 0x10a41c784b111e2 0x93407780c50bfe))) (q (q (w 0x26405185b705ca 0x236220fc0030286 0x17fc32944c3806e 0x28cc1a489488b6f) (w 0xcb419788cd1316 0xd8c35883c9098a 0x265c39d8c8308a6 0x21bc2db8a9d02ce)) (q (w 0x17fc46488cb05aa 0x130c01b86390146 0x107c0a180990006 0x93429782848287) (w 0x2fc1ad816781de 0x23fc0d985b710d2 0x50c2f486051902 0x14a2001c0990006)))))))) (q (q (q (q (q (q (q (w 0x296a04cc26b149a 0x126c247805d07da 0x1aec061811b09f2 0x25e44c187750eca) (w 0x3140b3405d8972 0x29ac3fe8bc68287 0x217a0b3c4b912f2 0xd6e0018173093e)) (q (w 0x59c4af825f1079 0x59c1c4800306b6 0x217a0b3c0030c8a 0x2c5212fc0cb02e6) (w 0x97c1adc93b064e 0x10a415284751216 0x20f212fc54f0a96 0xc12f836381de))) (q (q (w 0xc9c360425f82ce 0x152c214893b04ee 0x11d41b142778a9e 0xb4c4ed82771216) (w 0xc12f88cf051a 0x11cc152416782ce 0x4646098ab284bf 0x1d0435886f50e02)) (q (w 0x153c2a8824d179a 0x97c41e8429018a 0xd8e12f836284ef 0x242c1ad80ad0479) (w 0x10a414689db08de 0x8f6496854f0a96 0xd8c11e8277119d 0x59e0018167125a)))) (q (q (q (w 0x112428e827f0cd9 0x8f63ae87990fee 0x8f467f8a03119d 0x15342a884290972) (w 0x18144af85e90a9e 0x21fa11ec607128e 0xbc454c427782e2 0x3bc0b8887f099a)) (q (w 0x8f4496817f107a 0x15340b3860512be 0xbda001c0030aa2 0x4c40f541678ae6) (w 0x8f654681188263 0x59e3cf816713c5 0x311412085950b99 0x22dc31d863d0f9a))) (q (q (w 0xd8e0bf893286b7 0xe2624f817310c9 0xc000884306c6 0xd8c0008388883f) (w 0x114e07d864886c7 0x19a42c285830c8d 0x802261c2eb0cd6 0x26a431a42018b42)) (q (w 0x1c143c686d50f3a 0x9340cf85010e02 0x88e11185a48a5f 0x16de51989ab089d) (w 0x59449980971109 0x28ac294409782f6 0x2712294ca110f1a 0x25c43280e9093e))))) (q (q (q (q (w 0xa4a323c0c5012f 0x1acc20b464984ba 0x107c4a080c50a52 0xd6c50744178006) (w 0x24ca1adc539027e 0x23dc4ab817b00ba 0xd6c4b1811106d2 0x25c077811106d2)) (q (w 0x105c46a894d1222 0x25aa02ec41f0006 0x235402e835b939e 0x235202ec003082e) (w 0xc02e82d30c8e 0xbdc1004417883e 0x25aa100c38b05ae 0x22dc02e8201082e))) (q (q (w 0x50a02ec003129a 0x255c20f88d50366 0xda20a1c00311ee 0x221404b811102ca) (w 0x25e43b28aad173e 0x6cc20f80ef0006 0x12e426689c4812f 0x50c1ad8003012e)) (q (w 0x1dfa02ec05d0006 0x25e00d8011002e 0x1720a1ccff119d 0x1e340a5405d8002) (w 0x1acc08d414b864e 0xc9c22280ad0296 0x2504077806f0852 0x18dc4a0414b85a6)))) (q (q (q (w 0x52c46a80c50852 0x402e841f0006 0x1762b981ea8007 0x34020a5c59506a5) (w 0x18a437443538a5e 0x181c264435b8be2 0x1b443ae82c0882f 0x19441dd87e28583)) (q (w 0x11162bb8656883f 0x542131c19704c5 0x118c5cb40fd81fa 0x13263048c6a82a3) (w 0x214a0a5c5390295 0xc4c4524317862e 0x10be051842e8a53 0xf4218ac31519bd))) (q (q (w 0x152c3f743138626 0x18de0db89dc87a3 0x18d22e3c2e90b8d 0x2f2c1d94635833e) (w 0x3a605f80e88767 0x27da323c5ff082d 0xc9c220465380de 0x1a9623a86268cdb)) (q (w 0x195432b863d00b9 0x18d2356c2cd00bb 0x147a360ca330daa 0x1eac2b646e99736) (w 0x1c2e0ce82668de7 0x3bc28285d90eb5 0x6cc5d888f48a0b 0x20ac05f884c8e43)))))) (q (q (q (q (q (w 0x1ca656188328e4f 0x2312397c1b30ec5 0x313a399c8550196 0x2fc42e473b8bfe) (w 0x2afc0f5473f9076 0x19523a8c6030596 0x2623a9c5f10bc6 0x2660cf8a110f1a)) (q (w 0x7fa3acc2011381 0x4720ffc06f07ee 0x1d9e037876397ce 0x1dae0fb81ef0b75) (w 0x1b8a3b9c0691009 0x9923bac2ad0566 0x13d409a47a3849e 0xe541cc84ee8f67))) (q (q (w 0x13e42498bf689df 0x6b453444939862 0xf8c02b47bb85de 0x14321afc35f0a6a) (w 0x31c34443e3833e 0x25fa3bac775016a 0x284464e47d5849a 0x1f7e14888468fbb)) (q (w 0x18d23f7c0c70fe9 0x1b543ce8c9d018e 0x93438087051422 0x59e1008166818f) (w 0x1fde12681b31679 0x3bc55247fd81de 0xb5c17b808e9037 0xbdc2b983189097)))) (q (q (q (w 0x327218cc6051096 0x1e5436c869716b6 0x9340cf80f5192a 0x175c37440f58366) (w 0x229a374c75b050a 0x1ba23adc1930312 0x3302429c5050bb6 0x6cc5a0486189ae)) (q (w 0x1761c5805c9103 0x214a1c5c0bd0379 0x6cc1a0885381de 0x22d620184fc914b) (w 0x18144e0884b0fc5 0x1a3c32948e98c72 0x1c8617887208d1f 0x19ea2cfc4e10b3d))) (q (q (w 0x2f2c33dc6d90366 0xb4c34e48ed833e 0x23de0d985b68d3b 0x325a47ecc551119) (w 0x6840e448ff8afe 0x24f60328aa2925f 0x2526332821d0b19 0x255e2a5854d140d)) (q (w 0x18524aec02b0a15 0x2f44ce496f83ca 0xdf61be851e92e3 0x1d424acc23b12b1) (w 0x1f3a165c2cb168a 0xc6428b44a38946 0x130e51b84c28633 0x145e26e846308ad))))) (q (q (q (q (w 0x255a1f1c3e31275 0x287a4abc95307ee 0x67c19388b90bb6 0x26162328c4e92ff) (w 0x2b324c4ca470c29 0x30624c6c54f0a9a 0x179422b49cb864e 0xc6018831a939b)) (q (w 0x29f24e9c0c5022d 0x28c1c249dd835a 0x4a6094829c93bf 0x1b2214ec55d0b69) (w 0x25a20dbc2ef036e 0x1b264428003044a 0x2941508149026d 0x51c01d414982aa))) (q (q (w 0xc740ee820b040e 0x14c2bc837906f6 0x195432b85df08ae 0xee05281550292) (w 0x29401d81e7026d 0x79e073899c828f 0x280c0bd8a9d10ee 0xc0b8863b106a)) (q (w 0x116c2ef841e8417 0x5ec27e841b028e 0x5fc10584330eaa 0x51e0b8863b0732) (w 0x4dc22c801306c9 0x5720a4c2a10292 0x5260a486550bbe 0x2a402980a5021d)))) (q (q (q (w 0x10cc3aa81490c1e 0x5c41cf88350293 0x5ec31d81470006 0xe7c0a4415d82fe) (w 0x5260bd81710c76 0x240c035832711b9 0x5740a488131232 0x1084501817b043e)) (q (w 0xc27e83e70c76 0x10920aec14702fe 0xe7c0a3815d0302 0x189a0a3c4fd0732) (w 0x194432a85c50612 0x8242bc863b0bfe 0x248c2ff86550ca2 0x13f431d83990292))) (q (q (w 0x107a0a4c1470006 0x196a0aec41b0bfe 0x280c46a8c9b13aa 0x25ac2ef86550556) (w 0x54401d882908b6 0x221449184330eaa 0x106c0ae88b71086 0x18ec1cc839f0292)) (q (w 0x51c001817109fa 0x183416a403b82fe 0x2aa464988ca828f 0x15cc16b86568293) (w 0x82600188c682bb 0x115a105c0031245 0xc2432b42a186a2 0xde626d88b485ab))))))) (q (q (q (q (q (q (w 0xa821bdc32717e5 0x1a32150c4db08c6 0x1e3432b84410ab6 0x222c3b1441f93ae) (w 0x1716001889a884b 0x14d245ac003185d 0x329c53449e18bee 0x27962fb845693c7)) (q (w 0x30a24f5c60d14a9 0x5c1b249ed833e 0x29c14349f587ae 0x17fc67749f785e2) (w 0x26d62ef89b4940f 0x2732507c4d50075 0x183428b49cd8bbe 0x287606e88fe8a2f))) (q (q (w 0x115c50fc4df021d 0x288e231860f13b2 0x137c43982f115ad 0x43a51bc17f0f62) (w 0x28dc22c8a4782e2 0x5fc51187a508c6 0x287c22e4a37814e 0x1f343048457143f)) (q (w 0x5fc3c2839d146e 0x29362318a0f081a 0x5c26d804d1865 0x1034526804d8ab2) (w 0x117a526c463141e 0x291e00a83a7148e 0x25ac423889511b1 0x2934026831e912b)))) (q (q (q (w 0x283c0bf8a47081a 0x67c520404d88c6 0x1ecc416883905e2 0x29060bd821f133a) (w 0x291e64d80990e01 0x210c44288d51282 0x225410f8a41149b 0xaac18482d30992)) (q (w 0x1241c083231156 0x5c4207817f01ba 0x22561ac846302f6 0x27f422e85f307a9) (w 0x5fc52685ff0c12 0x5fc10f846302e2 0x28ea1eac35902f6 0x280c1ea4a3b8bd2))) (q (q (w 0xf5623183591476 0x28ec4da8a050ca1 0x1d8c3f8882c936b 0x87c2f286550556) (w 0xf54308853f13b2 0x28ec501817b02fe 0xe0402c840b0ae2 0x103c23189b5077a)) (q (w 0x67c67943d586b2 0x251454e823b1676 0x259c42388d91046 0x15c41c0805907aa) (w 0x280c4da855b077a 0x5fc1ac88951476 0x118c0bd8181081e 0x196c0fa807e87ab))))) (q (q (q (q (w 0x1c1c50886c3158e 0x1f141268c9b0e02 0x63407382f11772 0x1e1443987c7003a) (w 0xf541cb87b10e3a 0x6040bd84b101b6 0xea420784fd02e2 0x118c0bf80a3009a)) (q (w 0xf5600d8011009b 0x134411c00b021d 0x117424284f0912b 0x160c335448588b2) (w 0xadc1c54a05897a 0x46c00f81168717 0x6e41a488529483 0x183426e88f08373))) (q (q (w 0x77c2bf87f290a7 0x98a3f9c55d0a02 0x10428f4263856a 0x29365e2811b007e) (w 0x294e2f785fb08ad 0x296618e831f08ad 0x19b21fac3f51419 0x14c2506c97f0bae)) (q (w 0xd5c530c18f0326 0x38a532c89b0c1e 0x254535c4e909ca 0xdfc02a8030812b) (w 0xd5c307810308d6 0x15626485c48063 0x1b7a2e2c53d0d49 0x302c0f7834b0e5a)))) (q (q (q (w 0x1aaa352cc9514da 0xd2c18b872b0126 0x32540f981c894db 0x1e343ed86d90336) (w 0x94c3554a738fa2 0x163c5ea87ad050a 0x2ab43e7800114da 0x27418046ab8fb6)) (q (w 0x343c14382810082 0x2ab40d986370aaa 0x63c597409d8db2 0x272426843018326) (w 0x272626e89ea89a3 0x29b662f833d06d9 0x93405c80cd0ac5 0x29f61e489fa8ac7))) (q (q (w 0xafa406c0b91019 0x127c24e8bef0e2a 0x6f4133829503ea 0x1a5c12688ad1122) (w 0x228a546c6190fb6 0x1f6c3e78a330cf6 0x22ea549c8ad0c32 0x5ac4364a99893a)) (q (w 0x14bc4514aaf9056 0x2aee0d9824d050a 0x20aa55fc0031531 0x3ec55d4ac182fe) (w 0xc1417381329577 0x171444b413386a6 0x15742b487870266 0x276c45d877101ea)))))) (q (q (q (q (q (w 0x2aec3c4860908da 0x2abc00a800f0032 0x315a099c82b0522 0x2a4c47c4aaf8962) (w 0x5400c800f0266 0x2a4e000889a8267 0x227a55dc2910b89 0x12ac00e4ac382fe)) (q (w 0x20ac24e8ac2959b 0x180c47e4ac39176 0x2b0c47ec88d05a6 0x20ac099888d0516) (w 0x2b0e00088f88267 0x15fc2be8301114d 0x27064e088bf1686 0x1ad428c8a8d14d1))) (q (q (w 0xf2c29a83930f4a 0x5400780190afa 0x22b44488193031e 0x1744170418f8672) (w 0x2b8e2ad8cd0951b 0x180c3e2818f0b66 0x10416c89c10bbe 0x224c45d8339109a)) (q (w 0x2af424d849f091e 0x2afc3c48327093a 0x1f3c4d587db155a 0x1f643eb87bd152e) (w 0x3c00c87710c36 0x22ea0c7c3f7002a 0xa3447e8831094a 0x63c45b888d0c02)))) (q (q (q (w 0x270616c8a988bbf 0x22fc0b28ac910e5 0x270424e88bb0e9e 0x63c45b849f109a) (w 0x177c00a800f0032 0x11b41528a988bbf 0x22dc30485df1056 0x6455f8789031e)) (q (w 0xf420c7c015001e 0x199c2d982e905de 0x27060628a0c8bbf 0x115439a87c513ae) (w 0x3c00c87711726 0x1e2450387b1002a 0x2a6400a8019001e 0x2afe0c783f70972))) (q (q (w 0x1d3c16c849f0039 0x2afc45f849d1176 0x7600a800f0032 0x4cc0338a5b14a1) (w 0x126c3a1872d069e 0x2af404d83770082 0x1f6435d8a97091e 0x23e4000861b0fb6)) (q (w 0x643b88327003a 0x22b44488015001e 0x189a00ec18f07ee 0xa44453818f8a76) (w 0x223252dc82b0266 0x2b406287270772 0xee6088818d0322 0x22441a5cc2b0695))))) (q (q (q (q (w 0x316428d4727915a 0x180c446451b8a3a 0x1f121dcc0c50772 0x1dc41dc8455100e) (w 0x5400780190006 0x223414588fc8a3b 0x32c0b9884c9123 0x14744158891100e)) (q (w 0x6400788f90ee2 0x4e228eca99002a 0x2ec446884d05a2 0x22b60c880ad0182) (w 0x20c630084a51061 0x3bc453804b0f11 0xad415781190c5a 0x2cec0a986b30f32))) (q (q (w 0x225c28e87710326 0x6400a800f003a 0x223414688308c5b 0x147403288ad0c5a) (w 0x1e3429287f48c5b 0x24f2292c1a31422 0x228c06085250d66 0x20c614688fc8a4b)) (q (w 0x22ec29288ad911a 0x20c2292c51d0c5a 0x20c628e862d84ba 0x1dc4418855d1175) (w 0x149400a800f0032 0x3bc53288a68a4b 0x1ae40e581190366 0x1fd437c86fb0daa)))) (q (q (q (w 0x1940d180c1049a 0x23f652581ca9063 0x1e9412681b30fea 0x68c03288310a76) (w 0x14943e280c10ee2 0x225c00a800f0032 0x1be2292c51d003a 0x1b0612686f50d82)) (q (w 0x1fd629d800314c9 0x228c0cf86c11565 0x18b43e287f50f4a 0x18b600a800f0032) (w 0x147400e88971532 0x11d452d45258a4a 0x147429287f59056 0x2aaa00ec01d112e))) (q (q (w 0x64c3038a650dae 0x10740e5451d802a 0x18b439d8065117e 0x1e9434d81b31176) (w 0x67c23787f50a3a 0x7444f828d0f8a 0x147600c8015001e 0x18b4559806511f9)) (q (w 0x1e9434d81b31176 0x1f140cf851d0a76 0x5400787f5051a 0x1a6c45d451d8032) (w 0x189c29d87a500aa 0x7444f846f0a3a 0x149600a800f0032 0xaac45f81b313cd))))))))) (q (q (q (q (q (q (q (q (w 0x2234300826f1346 0x22ec29d87a50a4a 0x11bc28e80550c4e 0x5400781910032) (w 0x147600e889f031a 0x22ec255817b1099 0x15600e889f00aa 0x67c4e08a151565)) (q (w 0x1f14316c7b10a4b 0x1dfc02a828d0522 0x3c00c87710a3a 0x36c13a4055802a) (w 0x6340c88afb1122 0x180c322825d03c2 0x22ea0c8c019001e 0x640078191159a))) (q (q (w 0x1545614191802a 0x78600a8019001e 0x227a28ec3571445 0x6460c8801d02f6) (w 0x15447c8b590ee1 0x6400781910f8a 0x1cee45d86d7802a 0x93430c8ca71749)) (q (w 0x2de43d882e510e6 0x1e2439d817f10a6 0x23e40c887c503c2 0x5400e889f00aa) (w 0x21ca39dc019001e 0x1fd625884df05fe 0x20c600e8ac1113d 0xaac426c5d71739)))) (q (q (q (w 0x31419388918cda 0x3c3bf87c50cb6 0x1344518019002a 0x7444f86d71176) (w 0x1e344eb87db0d2e 0x1cec41886150fa2 0x23e40f087890322 0x5400c800f00aa)) (q (w 0x18242328456803b 0x6ac29a87a480ab 0x2f5c143857d0afe 0xc74190846101ba) (w 0x28c20c8c01d063e 0xcc20f0c467020e 0x115c1c086d78962 0x119c2608c868e77))) (q (q (w 0xe8c2308a590202 0xc7c1cb839d063a 0x5ac27848318886 0x741d1839d08ce) (w 0xbc408048bb8cba 0x23dc3e741018886 0x183c47c87a50c36 0xc7c18e845d0c12)) (q (w 0x12c445d8101003a 0x174463a8bee9177 0x177c51c48bf9522 0x22fc33084b5097a) (w 0x31ec2d981f30dca 0x1f5c51989ab0f7a 0xba4177857f0f9e 0x1dfc3d2861307ee))))) (q (q (q (q (w 0x11ac3078c8711f2 0x1164230846708da 0xc4438e81011176 0xe8c1ce831f063a) (w 0x27ea080c01d072e 0x126c2d985b903e6 0x1c7425a84bd09ee 0x15fc17782e90622)) (q (w 0x1e9430d87d70f7a 0x177e30488f90c1e 0x7cc0fe83c917fd 0xbbc2d985b9076a) (w 0x1ef43ec8a970afe 0x198623f861b0fae 0x19841f983eb09a1 0x1a22330c2f108fe))) (q (q (w 0x1dfa45dc0b30186 0x177c64384630cc2 0xe7422183110e3a 0x1ec400e83970746) (w 0x1e9430488f90202 0x287422c45df8c1e 0x177c258801d063a 0x183c3d2860911f2)) (q (w 0x183c47b87a48bbf 0x23e430a87cf0bbe 0x28bc12145df8c12 0x23fc0d9806f0b5a) (w 0x31ec2d981f30dbe 0x2a5c3ed86d907ee 0x184c3eb87bd0fb2 0x287423045ad8afe)))) (q (q (q (w 0x16b464384df0cc3 0xc7c18e83110e3a 0x741cb83a3073a 0xba408087b10bbe) (w 0x16b6178887305de 0x14c429582290b4d 0x12c292877e8453 0x2f403d452b8642)) (q (w 0x1b640cf880712b2 0x1dc447c86150fb6 0xbc443981010f62 0x1dc408087b10a56) (w 0xa344fe8cb68a57 0x11522d3c4430c02 0x14ac3e288bf8886 0x151a47ec1010f62))) (q (q (w 0x169c47e8c870a3a 0x16a4114852b0f8a 0xe7418f831d0642 0x197400e83970746) (w 0x8a62ef81010f62 0x27f2295c6010a7d 0x28dc2a245a7851a 0x16a429585a711f2)) (q (w 0x8a400e831f063a 0x28dc2d6877e8a57 0x7418f831d0a8b 0x1f322d3c2290f4a) (w 0xe7429585a714f6 0x177c00e83970746 0x169e45f87b08a57 0xe742958c870202)))))) (q (q (q (q (q (w 0x14ae00e83a3072e 0x1cb423e83670a35 0x1bbc2588c1714b2 0xc4438e801d1522) (w 0x15fc2ef81010886 0x16b627a82290f4a 0x110433685090d49 0x17542e9829b04ce)) (q (w 0x3142aa80470b5a 0x140459c8b9907ea 0x28cc4d587bd0ee2 0x1f5c34b89d70f1a) (w 0x184c3ed87d10f9e 0x1ec4221871d0c22 0x8a43d2857f0202 0x146a023c52b0f8a))) (q (q (w 0x1e0a14dc7430e5a 0x16b62ff8509893a 0xe741d180470f9a 0x287a023c01d072e) (w 0xc7c18e805508ca 0x11c64385df0202 0x741d18397073a 0x174c2a288f88ba7)) (q (w 0xc7c18e8047190e 0x741cb83a3073a 0x1982023c2290f4a 0x742ef831f063a) (w 0x23fa2a2c2290f4a 0x151425885b704fe 0x8a43d286150f9e 0x7741638b8c8a8b)))) (q (q (q (w 0x2a4431485fd04b6 0x16a425881df0f06 0x1e942ef831f0642 0xe5c023852b0452) (w 0x22a2023c9ab003a 0x262c023846101ba 0x1e942ef831f063a 0x1f14126801d0452)) (q (w 0x1ffc22740478a56 0x7763828aad0f3a 0x3ac0708777158d 0x934188871d050a) (w 0xb1e0378d0884b7 0x296406e84690efe 0x113e18f831d08c2 0x96c22784b103b9))) (q (q (w 0x11c35886f50366 0x177c08087b105d2 0x14ac3e282290f4a 0xe8c1ce85450f9a) (w 0x1f82023c01d072e 0x1e0c3e28975049a 0x3740878a0701a6 0x119425884df08ba)) (q (w 0x7418f831d00aa 0x276a080c609008e 0x18a429a85ff148a 0x19a43d2857d0f06) (w 0xc8463b866b12ea 0x8a600e831f063a 0xa34141824d0f89 0x96c4ed850884b7))))) (q (q (q (q (w 0x37411487ff155a 0x11c18f831d08ba 0xe740808c870c12 0x8a600e83a3072e) (w 0x321c114846d0b4d 0xe8c1cb839d0202 0x59411b4229803a 0xe741d18397093e)) (q (w 0x321c32e84f1003a 0xe8c1cb839d0202 0x1ae4227425b803a 0x8a43e289a50e0e) (w 0x296406e846d0f62 0xc7c18e825b08c2 0x8a600e8609008e 0x96e16982c30c85))) (q (q (w 0x96c09c816501b5 0x182418f83210bfa 0x36e00e83a30c02 0xe74643870d0a11) (w 0x17d400e83a3072e 0x1ec44c787c501b6 0x1184418887301ba 0x321c11484b10982)) (q (w 0xc7c18e86090202 0x741cb83a3073a 0x64206dc0470cba 0x15fc3d2860f014e) (w 0x11c33486670962 0x1e92080c0db11f2 0x64430782810366 0x2ab42ea80470962)))) (q (q (q (w 0x23e408086170fb6 0x6ac0f2410181b6 0x1e942be860f0a6a 0x185c0808c770cd6) (w 0x23e4023831d0642 0x23e2023c01d01b6 0x28b406d81018c26 0x1e12023c0470ff2)) (q (w 0x741cb804711d2 0x15206dc5ad0a12 0x36c643405589ba 0xe7418f831d00aa) (w 0x1e1400e83970746 0x16439d40db808e 0x37435d877d0236 0x64622e87db0fb2))) (q (q (w 0x1f1a080c0db0201 0x127c1fe823702ee 0x4043ec877d09f2 0xe7425884dd190e) (w 0x1e1400e83970746 0x2de40874101808e 0x323c0c087c68453 0xc7428b877f064e)) (q (w 0x11c3c2801d063e 0x8a4284425b8f62 0xe8c1ce825b190e 0xc740808461072e) (w 0x1e14306801d063e 0x1dc43ec8a97008e 0x20a42a38aaa8453 0x11ac643849d0f06))))))) (q (q (q (q (q (q (w 0xc842d4822908ce 0x36c1cb83a3073a 0xc7c18e810108ae 0x11c3c2860d003a) (w 0x11e06d88f90c32 0x8da06dc53b1555 0x1dc40a982b702f6 0x741d18397073a)) (q (w 0x8a645a87828203 0xe5c1ce80470202 0x1422080c01d0746 0x4046438047116a) (w 0x741d18397073a 0xff411d85ba8203 0x36e30380da84b7 0x11bc0808c4d0f89))) (q (q (w 0xe7404b849d190e 0xb0e00e83a3072e 0x8d411c85c70389 0x6cc58689e70afe) (w 0x18143d287850a02 0x40438e82c30c0e 0x11c61784290ee2 0xe5c1ce83a30956)) (q (w 0x11c6178ac3003a 0x741cb839d0746 0xe741d180470452 0x2b0a114c01d072e) (w 0x11c61782290c02 0x741d18397073a 0x28e2080c1010f8a 0x114433642298aba)))) (q (q (q (w 0x7f2161c4290ca6 0x26c544444f835a 0x5e411b409b8676 0x1f1c24e84ab190e) (w 0x8a43b883270e6e 0xe7402388b50f06 0x40400e83a3072e 0x144c1308ab8808f)) (q (w 0x275c3c687e90cda 0xbcc4fd4101864e 0x12b424c82b10572 0x8de26d80528453) (w 0x4aa029c4d500a5 0x15743158ca50452 0x1f3c4d587d10fd2 0x30b2095c7d70f7a))) (q (q (w 0x2af44498c0b0082 0xc9c24d848f07ee 0xac60018ad28453 0x1a520e7cc49039d) (w 0x93434742b98366 0x6cc1a086e885e7 0xf7c1f0845888a3 0x126603788e487bf)) (q (w 0x137e307835d15e9 0x2fa2284c5011171 0xc52295c05f01d6 0x67c28445458792) (w 0x169e26a80a88a13 0x3b22d6c40909f9 0x14f44e840ed86ae 0x17fc4a045b788d2))))) (q (q (q (q (w 0x10341a880108ba7 0x177e54a8b0e881b 0x289a2fec7371015 0x10c4678462989ea) (w 0x21ba218c2551516 0xbec14f4643820e 0x235c31c89f9111a 0x45c3cb86b0853f)) (q (w 0x20b4466821f01ce 0x2234503820105b2 0x181456c857d1196 0xa7c3a78b6f10de) (w 0x233214fc8d70412 0x14ec07388cb0e42 0x27e4677861d105a 0x11a4304829f11b2))) (q (q (w 0x194e46b85b711a6 0xa6e24d8be30535 0x2ab40d98b8f0bbd 0x2c2a2efcb0f0f42) (w 0x90c61d83070ac2 0x6cc280828501c2 0x198658787a1155a 0x27ec1d9c19b0765)) (q (w 0x17543778a91096a 0x177c17782e90cc2 0x1edc3fd89a907ea 0x1e64519879d0f1a) (w 0x23344078501161e 0x1874416853b1196 0x27e446788c119de 0x11a4304829f11b2)))) (q (q (q (w 0x235c10485b711a6 0x194c59043f5918a 0x235c10483f51192 0x165c35643f5918a) (w 0x1d4c2814597911a 0x50434e85370b2e 0x165e4fc88d71502 0x1cdc2efc1771015)) (q (w 0x50434e8a2b11a6 0x235c1fa8a810b2e 0x165e1fa83671552 0x194e556879b134d) (w 0x1cd43c68a2b06f5 0x1a740bb880b01e6 0x165c4668a810282 0xfd41b38aa911ae))) (q (q (w 0x33e428f45979196 0x310443746618a02 0xa7c46c882d02e2 0xfd40bf882d00de) (w 0xa7e0d985971192 0x195c2ad81790bf9 0xfec37f417991a6 0x6040b8880b10de)) (q (w 0xd9c67e8aa911a6 0xfd44fc846500de 0xa7c4668003118e 0x165c464817f105a) (w 0xfd6255829f91ae 0x165e67e85e30311 0x19d21fdc3fb0d79 0x2b5c43745fd8606)))))) (q (q (q (q (q (w 0xdca347c2e505fa 0x1a43b14345868a 0x5ec416880b043e 0x343a1b9c17f0302) (w 0x127414f46a580d2 0xd5c5cc88cc8d7b 0x88c18746e98672 0x5ec46442238ce6)) (q (w 0x232235ec6bd0ce7 0x1af446a46ef893a 0x181459585028d7b 0x1bfe12989dc8a07) (w 0x2352386c46919c9 0xfd635e884f07ea 0x71235ec23b12f9 0x1fe20e2c2e905de))) (q (q (w 0x194e33387ff0ca6 0xfd20c7c46f031d 0x29dc04a47218002 0x1aaa04ac88d0a42) (w 0x2c3c28f8c37013a 0x29cc3c68a331352 0x18643ed87d10f9e 0x23041d488cb0a02)) (q (w 0x6cc1b385a9119e 0x231c46c8095119a 0xcaa355c3f50e42 0x2c3c59f857d0672) (w 0x28cc46581b30c1a 0x25446686190f9e 0x1c844638a6b07ea 0x231c46c846b0d56)))) (q (q (q (w 0x5f4405432b8e42 0x1cee24e88d68d57 0x232c19380f30d55 0x18643ec8a97144e) (w 0xcae19588c507ea 0xdcc355c6ef11ad 0xa4c347830f011e 0x231c46c860d111a)) (q (w 0x18643ed8aad0e42 0x2334308832b105a 0x1a94405408f87ea 0x1b640478231048e) (w 0x20b446686190fb6 0x1cea047c3f50656 0x232424f884f027e 0x231c46c84dd14d6))) (q (q (w 0x39c5f442938e42 0x19dc17e886f06e7 0x254462806f0526 0xcac416808f0b26) (w 0x1c8446383f511b2 0x19c02f8682811f 0x28cc5c288ca812b 0x233419c86130f9e)) (q (w 0xf5c4cd89808527 0x9408e432b87b6 0x1162012c0630122 0x18e25884c10c86) (w 0x128a048c1b312dd 0xbc40738617024a 0x15b42c5890c87af 0x66c4fd44a3976a))))) (q (q (q (q (w 0x160c1e8850b065a 0x233c46084c30b0a 0x18c42e8866b18fe 0x1f443c682f10cd2) (w 0x25dc14f88d50c26 0x24435081e487a3 0x23041e386e70f5a 0x19ac27c88d5119e)) (q (w 0x1df417886690c62 0xa7c46a86130fb2 0x244466458592ee 0x232423180ed0123) (w 0x8241788aa90b0a 0x25dc14f88d511ae 0x161619183d111a6 0x142c28781f70945))) (q (q (w 0x31fc46788c10b0a 0x19a431885d10cd6 0x184c3e8878d05e2 0xf444bb829f11aa) (w 0xbc433485d111a2 0x235430987d10f1a 0x316a1e8c977053e 0x13ac07144a397aa)) (q (w 0x1cc1c044e789ce 0x2a6c1eb8ba280e7 0x186c3ec877d105a 0xa2454081e911b2) (w 0x1794322829f11aa 0x13040b2886e8513 0x2a040f488d90512 0x1a7432a42898bca)))) (q (q (q (w 0x21bc073899d017e 0x23240bf882d02e2 0x23542f985e50512 0x21ba144c645053e) (w 0x5c410f850f83ce 0xa7c46a817f105a 0xf5a2c2c17b0c8a 0x17a43f143d78982)) (q (w 0x21bc2738973139a 0x161446485a907ae 0x2e2c46c888d081a 0x2354144820901c6) (w 0x101a2c5c645053e 0x202c08384e707be 0x1df41e88a9b10de 0x186c3e787d91356))) (q (q (w 0x2e2c46c80631196 0x2234206828901c6 0x235410485851192 0x162c4168645053e) (w 0x1834535822a87bf 0x16a41ab86e911b2 0x187e2c2861e8b17 0x236430f83d71059)) (q (w 0x23241ef8209105e 0x191414f88d50b0a 0x87c06e899c8c87 0x21bc2738a6708b2) (w 0xa7c46a82090c86 0x187c41683df0c8a 0x139c613858a89cf 0x8241ef839f0c76)))))))) (q (q (q (q (q (q (w 0x232c322829f11aa 0xb5e16b844487bf 0x15f43068ad905ee 0x28cc37482f911b2) (w 0xd5c466861b0f9e 0x824465888d0672 0x1116322829f11aa 0x195c1dd853f06fd)) (q (w 0x16a424f869d1156 0x161446483df088a 0x6421bfc645053e 0x42c41680470666) (w 0x186c2228a21020e 0x183c2c288c907be 0x824144837f13b2 0x42e322829f11aa))) (q (q (w 0x15f42d983fd0bbd 0x156c2bb82f715b2 0x127c100884f0cae 0x183c22b810b09e2) (w 0x186c3eb87bd06fe 0xe641ca8289111a 0x23542c288c90412 0xf7c2228645053e)) (q (w 0xbdc16b8a6a8217 0x23643068ad914aa 0x123c14d857d101e 0x1f3c3ec8a330efa) (w 0x230446685010c36 0xd9c221888d119e 0x161446485a91196 0x191414f88d50412)))) (q (q (q (w 0xfb45b187428323 0x1aec46788c109f2 0x1df4247849b0fb6 0x11ac416861b0fb2) (w 0x82408585851192 0xa6e322829f11aa 0x2674143803f0531 0xe4c07382e517d2)) (q (w 0xa6c25884bf11e2 0x1f6c556849b091e 0x183c46788c10c36 0x42c235882d0322) (w 0x191414f88d50412 0xfe46c85851192 0xfa14dc39506dd 0x20b42c288c907ae))) (q (q (w 0x2354104810b08d6 0x202a01fc645053e 0x1df42588a9b02de 0x1614464861b0fb2) (w 0xcce322829f11aa 0x26741b7c165043d 0x21bc199846101ba 0x11ac4168289007e)) (q (w 0x8240c8860f0216 0xd5c322829f11aa 0xa4a01fc2090322 0xa7c46a820906ae) (w 0x23c469410b8c8a 0x28cc5c24191807e 0x161446442898f9e 0x18e23580628527))))) (q (q (q (q (w 0x2a02199ca671501 0x21ba1bfc0e3027e 0x4fc0718a6707a2 0x232c104849f109e) (w 0x1f3c4d5803f11a6 0x23540c882930c26 0x822071c645053e 0x38c260886f0666)) (q (w 0x234c1bf82930322 0x146a071c293007e 0x2142be88cd0a02 0xf041b38443080e) (w 0x20c0128682810b 0x293433185891706 0x9639685010a36 0x1654230815907c9))) (q (q (w 0x202c01288cd0c1e 0x1a9c60b872d010a 0x21bc27b8bef0936 0x110c46788c10982) (w 0x42c46583670412 0x234c07184050782 0x1aa435d8aad007e 0x18643e78a330fb6)) (q (w 0x191414f88d50526 0x20e2cc89ea804b 0x42c03180251059 0x38c04188d90526) (w 0x96104803f11a6 0x17842f382f50261 0xb34668805d0ae6 0x2a0401f88d3111a)))) (q (q (q (w 0x101408583e50112 0xa4c01f88d301c6 0x165458788cc80bb 0x1f3c519805d0afa) (w 0x234c07188cb0c26 0x191414f88d5007e 0x115c307809080bb 0xf5c178882d08d6)) (q (w 0x38c04188d90216 0x2354104803f11a6 0x941498645053e 0x242012c05d10de) (w 0x13a446c82f10962 0x38c01284eb10de 0x191414f88d50412 0x14e40188a4280bb))) (q (q (w 0xf5c416805d0c1e 0x13a427588d910de 0x824221888d004a 0x191414f88d506ce) (w 0x234c07184050526 0x123c4fd4025807e 0x29cc0498b3f013a 0x233c46081b31352)) (q (w 0x1e3428083670886 0x1f3c5198427057a 0x233430c87db0fa2 0xfc46985f70296) (w 0x235410480250bda 0x38c1e08645053e 0x27aa012c8cb0526 0x213a018c59909d2)))))) (q (q (q (q (q (w 0xfe2ad849f19a2 0xdb202ec9490cd1 0xfa433280638796 0x1041a74083897a) (w 0x134a042c36d06ee 0x7d428940898c1a 0x38e60b84928123 0x318a085c63f0455)) (q (w 0x1a34336413187d2 0x275c193855d0297 0x10d408741598f1a 0x183426e84571666) (w 0x3040108a0a8323 0x6ac29642939546 0x215a166c1cd0b6a 0x231c17ac835017a))) (q (q (w 0x11041d885288667 0x176c2eb88b8869f 0x11c3c3437f8882 0x1bc662861887a3) (w 0xff600e88b287bf 0x215a203c0031069 0x5f43e344458956 0x1f6454b8bfb00da)) (q (w 0x2edc19c88970c32 0x229c45185930602 0x3c00c87b10266 0x744598193002a) (w 0xce419383de8927 0x22cc2c983011146 0x341c4534301803a 0xf7a180c30107bf)))) (q (q (q (w 0x124c180877f176e 0x54007801905ca 0x22cc17e886d0326 0x7617b8a93003a) (w 0x30c427c849111d5 0xc063ad83fc8327 0x33f21efc5ff0415 0xa3457944938bfe)) (q (w 0xee26b803a897f 0xde2165c18d0595 0x10cc029437988c6 0x3b623180ec80a7) (w 0x18d2195c4e90655 0x17fc18c44e7849a 0xeae53083aa8633 0x158a1fdc06b07f5))) (q (q (w 0x44421244eb8146 0x130e5e584c2884b 0x50e2a8854f0285 0x13c642280c511ad) (w 0x146e12685910509 0x1d12294c63f10c1 0xf42019c8470066 0x1c943a0452d8022)) (q (w 0xc48c4551979a 0x46c07582988ac7 0xa641cd4577823a 0x15dc033805f0d16) (w 0xe6e3f2893880bf 0x24d22bbcbd10391 0x4d40bf8003044a 0xadc4d845858222))))) (q (q (w 0xa5e14b8b768b17 0x1b04011801f1171 0x6cc20e8a490396 0x16460cf8501049a) (w 0x26a428f83490709 0x1c142c3878d0f3a 0x13345cf8b110e02 0x10c443a82f101f6)) (q (w 0xc489862b02da 0x27fc48381b30a02 0x11cc30888db1216 0xa3c30089ad122a) (w 0xa3c31086071212 0x5b6462860108e6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991319),(1,2072663),(2,1135026966690889852),(3,9298172442926567202940),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,140200551743609),(18,139101711269940),(19,1035947774888738918),(22,846777897163235461),(23,136347495505989),(24,1148557009375387855),(25,4888635184552265334518496598409240),(26,139104395690157),(27,16980582581),(28,13423386789),(29,1148557008301678808),(31,1139509669086896180),(35,80273342496881),(37,1121523315976626377),(38,76776124611458376775385220),(41,9076811514592278274183),(42,9408960997608574828742),(46,945896811412547764048678862926),(47,1842126184121909273),(49,12101564055897871294532),(56,131952066560028),(57,65289669010057028514816135),(61,10670538768),(62,8523364151435908554902),(63,389300641935232441916208542080267184160785),(64,828761848245624980),(65,945885326617261416823638270020),(66,812187196989031197201966637124),(67,77077913371529712034717846),(68,9408924967162288111778),(71,132503231774772),(72,13134568224770857869357),(73,1860040527677186086),(74,14647043593583743614985),(75,981897982156275784),(76,1878140139612839956),(77,12619050174929168834628),(78,589428544549207645122482391726453407735812),(79,1477242805083996177),(81,67),(83,2547833),(84,9076798003793396162710),(85,968373436358566035),(87,4686035998004511760409),(91,126458937524248),(99,1400676115739484189),(100,10268475488),(103,6442696732),(105,136903627546777),(109,9187519004479583731846),(111,153933708468243),(113,8032705751221024314995693410861085),(116,572004983512473625),(118,8892371098751414640836),(121,1477234008990973969),(122,59380540940341),(124,84119082410005),(126,391858252457328647),(128,126035128867287809447764021),(129,1040449724912705683),(130,66524614639638),(133,77078097879507244292989134),(146,67628085788694),(147,1860055372158091323),(148,1032478867289171909012273487901),(149,933445177628144475216412164125),(150,196819964190790),(151,1121530463204991192),(152,1585320400450560031),(153,10939588632),(154,6442696728),(156,1121499673456427156),(157,534855084371945943980223701127),(158,1121514518205628597),(159,139104395829405),(161,229260254863442),(162,972895723387936791),(163,1148555359034204319),(164,107606942632491007812730900),(165,107606942218116409036668948),(168,1040455223679312073),(169,563012082606768181),(171,1139547609419415733),(172,15385147569556372922388),(174,16980517037),(175,1121523314164293729),(179,9408979022454189777058),(180,1130525566757953671),(182,9187491968584946090036),(186,10268450846),(188,5132043908951743739619461512593460),(193,1148554810352263352),(194,123151744991256),(195,218259904036963),(196,1148554810352263394),(197,224307217989731),(199,1121523315909402808),(200,631417430082859085714297127046),(201,58488567378209363114513462012817031212),(210,1711436585125773363),(212,11544076420),(219,4686022494356817879087),(220,56630687506439),(221,109961833676816),(222,169328817643540),(223,15436406918),(226,38387305766268417840873500),(227,1112492474403037332),(231,216192575000985608),(233,1396172513494843414),(234,810734804546076693),(235,1008905282778824725),(236,314474250589888147270739992604),(238,11474446833129337110566),(239,14093884498193834369118),(240,1013428126947205273),(241,1135011022027219100),(242,1697926884815781926),(243,66522534060052),(244,140204713083037),(245,102266259734690),(252,1603338098971279396),(254,17614218290707897049534109230584676396),(255,4169401061504159260692),(256,1148557008704086178),(257,9002839869819446468756),(260,139102583685172),(261,139104865665144),(262,109955994861584),(264,1080962876816883733),(267,170427658133519),(269,1603336999258267693),(271,98966516727829),(272,140202632265839),(273,5172633493308612027640250214351032),(274,69827377684511),(275,1121530463204991160),(276,500950144747628312070298688770056236113986),(277,77078245480486929828659406),(281,13134644792563807584292),(283,74357239914028594649227399),(286,1391626030229389320),(287,1819512526996881452),(288,132503634845858),(289,1787965337627713540),(292,11678310551),(296,846776246755074196),(301,1657386792527863825),(303,1139547611433017497),(305,1387177408264028205),(310,846777897163456660),(315,15100370974),(317,32039854985041848588976134),(324,207264854876230),(329,1261074419674193925),(331,170428396429334),(332,1842008533156143110),(333,1144037465621373086),(334,13577366650333441073200),(335,136901278269492),(336,9076811512392852299977),(338,1139547611432943769),(339,1148553159809392795),(340,1121523315305422983),(344,139646433239127),(348,170431214952470),(349,14093884496544566591535),(350,229255087431757),(352,1873545279245156359),(353,454911396019380244),(354,103915527094429),(355,1261048031395127318),(356,1657386790648520749),(357,139100369043621),(358,61150492008485436597378994601032286216),(359,138554572144737),(362,16980476089),(363,16980222125),(366,9408979020801566482594),(368,1603336999258325045),(369,1085491220154343625),(373,1720444882952609823),(377,3210062260737734287380),(378,7895909108658213396501),(379,140200551743650),(380,1612349146651205702),(383,572025880273731615),(384,140204443983974),(386,1603338098971320373),(387,1783487581959700529),(392,80273342496835),(393,37480611550192178326708252),(394,262474119257666047147497807878),(395,3911083585281550499844),(396,77078356174465470240850082),(397,887298196832829572),(398,896305396087570564),(399,950348591616016516),(400,124804368744580),(405,1148536666665394383),(408,193528073035870),(409,7896017197252722999317),(410,13423386756),(411,13691822212),(418,12101528023251822903303),(421,2150158273188931589491075288940550),(422,1387137825644093485),(423,841829452885139250918633553924),(425,56631627333685),(426,1387137825308385300),(429,945862059296734858826667008094),(431,609136323133350497794323972231),(433,136349710483543),(434,1035941177416278150),(436,1116978479696379925),(437,103915996954786),(439,98966718054421),(440,262463237744553761984097738756),(441,66522534060040),(444,123709488226505),(445,1603340847884836937),(446,255045269985471699175778598934),(447,12544240871071811928084),(450,37782842924017844161134596),(452,136349710483553),(453,1387177408263856153),(454,9408947495606993428642),(455,51682885410841),(456,1144000077460652053),(457,15053020595190753755202),(459,923326993851793540),(461,569490806078242672196106575901),(462,932334193106534532),(464,3456788386828252150477609806113915610052214788),(465,986377388634980484),(466,1121523315909402777),(467,119860593524899),(469,626472017819405321832511357116),(471,1148557009912266936),(473,59152937974807478921969944492704645165),(475,1008892088639291413),(476,139099159863317),(481,1540278906820018195),(486,711654513232298005),(488,131951194325124),(489,4685864824933915475988),(490,628950012817080541043446350025),(491,572023679639347225),(494,572013784303312944),(495,139104664338552),(497,1603340848153247797),(504,1477234009259450376),(506,12080578612),(508,9408979022448215990296),(509,4169292960816229957649),(510,1966243),(511,9408947495607328972962),(512,3726611635445591998484),(515,139102583455768),(517,8744801644813093511366),(518,8043748802220925706402),(520,8892393620597171101872),(523,1121530463137833161),(526,1337638915230441525),(527,15385724071540362346516),(530,900799098431676436),(535,21761550277852453192908804),(539,1013412181344215186),(542,74357830281905344559308966),(546,117658214178902),(547,1121530463137759416),(550,1612356293946564646),(551,17614218290707897049534109230584660007),(552,463918595274326038),(553,69824827244575),(554,99512312578073),(556,999917878962077846),(559,1013428127551529110),(568,977365238222078024),(573,123705258917912),(578,5152341173534668555024111376777366),(579,139104932790453),(580,34156213174253781957345348),(581,69823657410009289765077124),(585,1139547611097522392),(588,1333122119449739289),(593,13209264929291949719559),(607,136904298913973),(609,63477857651019558785384092990754291743),(612,1139547610023649464),(616,2150173131189928875084353894891550),(617,9408947495606255190178),(620,12654930360857547841604),(623,8523409190731657134287),(627,13209201878897367883780),(629,767548818549692457379233439750),(631,1008928926440464542),(632,1135006072345427989),(633,77078356160951918754439330),(637,9076811512392852226198),(641,77078208550965587410927713),(642,3800421137436423536665),(643,12544240888116188323860),(644,3800484180133484576788),(647,6641539501800506466324),(648,3407993),(651,9408852905719624179910),(653,2150183032291505926540975321301012),(654,571996308160244828022447947910),(656,1148550411634221218),(658,55530236583961),(659,1751936540138848260),(660,1148550411634614491),(661,66525352632327),(662,8855419053362740609158),(663,170980971159605),(665,9408924972109419585698),(674,262474119442187531080121769990),(676,1139548161256030396),(680,567659611894114294978831787170373013356594),(681,421971238626495623837598853285390089117700),(682,1612345298024652847),(683,15976740411108122673190),(684,1013429776953188487),(689,16980295780),(693,277331515939669825596911108140),(694,13429788193594314162220),(695,13429788191944442740780),(699,11438314418680568791076),(700,131957301805228),(701,1396185706023608345),(706,84121163137111),(709,11363757328498918924313),(710,13503521126143398363182),(711,13503584177088541343790),(712,572013784303370293),(715,1148554810352263384),(719,1148557008704381135),(721,1144046262788341966),(722,1080995317645164718),(723,9076811514592278274198),(726,1085491220154351823),(731,1139547611097391305),(735,13577312605488510509093),(737,109961431023644),(738,1121528811856789657),(739,572017632392921147),(740,1387177408666705956),(745,139104663568484),(750,140204713124025),(757,1720444884026376243),(766,1148555360443547833),(785,1860034480363323417),(786,15100313624),(787,136904768684216),(788,123707138973748),(790,45944568198180356441579573),(791,1148555360644874399),(795,1612459097813557295),(800,1148555905367113890),(803,1139547610426384585),(804,136351858229301),(807,1657456070417588304),(809,4686022494356817559590),(811,16980476092),(812,1333105625097601049),(813,169328817643545),(816,31133566426180850846842905),(822,1531279404146696212),(825,98966583377972),(827,140203706269886),(828,138551887888453),(829,15976492714780099649589),(830,138546787033125),(831,136905640345637),(832,1769950938648330244),(833,1787965337157812228),(834,139651399532613),(835,1148557009912398008),(836,1823994134176776196),(837,1842008532686258180),(840,314468809833471633322033012780),(841,2810165),(842,170427859386390),(843,3547445),(844,9076798001593969721415),(845,563012082741321781),(846,139100904914972),(847,14093884496541143916583),(849,1657386792527716400),(853,138553498959924),(854,9335151512108940935325),(858,1842008535035191302),(860,3514649),(861,3547417),(862,1333127614658977809),(863,123155772317792),(864,1391668916484743172),(865,3514655),(866,1121528813467541688),(867,10330505457795518857223),(868,1116979577530286167),(869,37782842924017846845816876),(870,11363757359285445885972),(873,115461677079162465094197310),(874,3481897),(875,193529013477473),(876,3547433),(877,128452426897000134244352014),(878,38085074311364760010285086),(879,1783483730447679532),(880,139648245415964),(881,1819512527466643500),(882,1842030525603495980),(883,14499618272979467206722),(885,14942340130748496445506),(886,33853833920188962826453008),(888,85772108537880),(889,15053101672080754704428),(891,2433305),(894,13422338053),(895,32038969419713175659626500),(897,3137847),(900,38388006967746292265304095),(901,1387137825643855877),(902,9408961008055680164041),(905,37480611392548597035008028),(906,3350845),(907,14462814841979846115358),(908,8781695141208057897161),(909,13577312605487772336145),(910,80273342496875),(911,9076798001593969074199),(913,463918595878305799),(915,403595656811166602008797437958),(916,900805697582202901),(919,3800421137436625059862),(921,900818891990171669),(923,508966136420270097),(924,109961632555080),(927,1035913686403563541),(928,1878068121400131634),(929,14610298737421724516418),(930,981897982155882520),(931,32040113239455031158284294),(932,37480611392548597034950684),(933,37480611401557445557133340),(934,1008925626965622871),(936,1139510223205400738),(937,16980402364),(938,1139534415481462938),(939,3514709),(940,1148557009576845474),(943,3137879),(945,66522131365896),(947,66525352632340),(949,1657386790648389669),(951,572013784303312916),(952,80273342496868),(953,711647907975208969),(954,262463237855265752723526688774),(955,6287861445940965769256792995545094),(956,66523675017224),(957,2433145),(958,3514721),(959,900800198816596040),(960,3468379744108309430294),(961,1134987379439861884),(962,1143994578694602878),(964,963850593599782998),(966,3416421),(967,14056927951404959326309),(968,3481957),(974,3481959),(975,1148557009375518910),(977,1387141674538803220),(978,1035908187637710950),(980,61147003104704680988997221355635703874),(984,684627416702812184),(985,15099740184),(988,26297162171447533184950280),(989,170432825565231),(990,3481969),(991,1008886589873487968),(992,1148555359906750654),(993,1860053722890649650),(996,1878056574514593845),(997,51177427936563469212387987540404125700),(998,1117012568181407864),(1001,9408852906269715611798),(1002,169331569164341),(1006,1878056573507878932),(1007,1144051206965936152),(1012,3416445),(1013,544968543817842708),(1014,98530627489892761056911366),(1015,11363649242107862032389),(1016,66524480446484),(1017,4686036006804967432286),(1018,4564094347064296982101504237215865),(1019,66527366127638),(1022,544992185599565849),(1027,66527231909908),(1028,1711437685778645052),(1030,1787965339506745350),(1037,153937466564625),(1041,711652314142883973),(1044,77078356133924276226678990),(1055,10268442652),(1061,9408979023553701060770),(1062,13135221294547797172292),(1065,1148557008301646014),(1077,1603338098971279413),(1080,170430141186055),(1081,711649014467035166),(1088,1612345298226176073),(1093,109961364504585),(1095,1139477232956809269),(1096,881516076000365404204162326548),(1097,12101573072442572177416),(1098,5152358504997413048686683689771154),(1100,163281033789465),(1102,67707852686166665206702105),(1104,16980050101),(1106,56630687899673),(1109,139101979844796),(1110,139104932356148),(1111,314473646385412919117069566022),(1112,1860038328989302806),(1114,1139530566855147724),(1117,1823994134646661126),(1118,154487692648470),(1119,118209647484953),(1121,8523395679932774949014),(1128,195719848542285),(1134,2951807851951399534600),(1136,9076766467046702309459),(1142,15976492852219053121589),(1143,1860040528281354290),(1144,1148557009710989502),(1146,1612358493171146853),(1147,1860056472676524126),(1148,1116972980930379896),(1152,1720444883154198590),(1167,14093884498192559104071),(1175,1333121018260406277),(1182,153935184863237),(1194,1261021641035636744),(1195,1657456611449118793),(1196,1333127614524760081),(1198,13134568224772870938629),(1200,1261021641035644935),(1208,544964693916327958),(1210,1720444885033271358),(1211,1720444885033271327),(1212,188022797295638),(1213,1720444882952806462),(1215,454917443333562388),(1217,3383639),(1218,9408961008055076266199),(1219,13209264929290070573078),(1220,3121273),(1221,3383607),(1222,66527634972710),(1224,1261037034668236822),(1225,421971238626495623837598853285389619216388),(1226,13134644792563942072373),(1227,153937466564628),(1228,14093884498193834369086),(1229,140203706269907),(1230,66522131382292),(1231,170428396429350),(1232,14094708658023879393302),(1233,9408961008054606307512),(1234,170428463489046),(1235,13209264933140576059430),(1236,195719848542213),(1237,3383679),(1239,1603336999258365988),(1241,93699942347398218380722214),(1242,9335115469570778382486),(1243,138553565610014),(1244,138546787385374),(1245,977365239832772680),(1246,977347096280104984),(1247,572025880273862718),(1249,123709555343455),(1250,136347495694366),(1251,75264635254997319425065032),(1252,1148557009174143191),(1253,195720251220041),(1254,1103503968993730758),(1255,17114833077),(1257,153935184863254),(1258,2548021),(1259,3416405),(1262,32038969451238373051219972),(1263,4612163442870050668548),(1264,9076870067984168173734),(1265,207262103019558),(1266,9076820523440800456902),(1268,1121528812863561912),(1270,463926291520200712),(1271,169328347742228),(1272,881489781753752399548202385444),(1273,136905774579798),(1274,8486484173537817460935),(1275,572023675679924246),(1276,136905640345652),(1277,262470492037476332793191841836),(1279,73752444890753310780997704),(1280,1103491867922202676),(1281,16980590773),(1282,14093884491595690663998),(1283,139104932782233),(1284,2531449),(1285,66524010545172),(1286,1531279403542552596),(1287,1139534415481471191),(1288,3416373),(1289,139104395829436),(1291,3025572302003441532948),(1292,977391630326628438),(1293,977365239832690760),(1298,138548666441752),(1300,117658012614742),(1305,3383655),(1306,2941285),(1308,119860593524836),(1309,1130522268155822230),(1310,1148554810553467064),(1311,169878707675158),(1312,153933305790469),(1315,76469244018512719029411860),(1316,169328817643556),(1317,2531625),(1319,2271904730338006202848682145497134),(1320,14647975838706609324036),(1321,999917878962077875),(1322,1148557009711120606),(1323,4686035998005317124127),(1324,609133602681357510002217107588),(1326,12618036865013211799574),(1327,8560262142083645120710),(1329,83567783223320),(1330,1044962120633180246),(1332,170428463489062),(1334,108210962383546307593183300),(1335,1333121018596032550),(1336,86321863573528),(1337,1697913691145871398),(1338,1148541614736162970),(1340,77078245493997728710770894),(1341,136905708339381),(1342,2150170653798176453410861072367660),(1343,85772108308504),(1345,1603340847750348853),(1346,65289669010057028514816133),(1347,11678310534),(1349,170430141087763),(1350,1603349094087557173),(1351,1333105625097617433),(1355,3514697),(1357,1585329197751713809),(1358,98966515687445),(1359,117653515968549),(1360,1121530463808970936),(1362,153933305790481),(1363,8781695141207319584934),(1365,9076843046387410583686),(1366,3547447),(1367,9076770979996205047879),(1368,12101573072442572193817),(1369,169328347742233),(1370,12101573072442572193860),(1371,108211995432745131888648241),(1373,136905372541081),(1378,10536878110),(1379,1387137825643986969),(1380,69822545387545),(1381,3481929),(1383,963849490866053129),(1384,6711132188),(1386,18790686727),(1387,1396172513494687769),(1388,1148557009711120574),(1389,572024229797994543),(1390,1333121018595950600),(1391,153933305774097),(1392,8560329705974398500998),(1393,16979828845),(1394,1134993975838171159),(1395,138548733771804),(1396,138548733771873),(1397,1008885487810846729),(1398,14020088513050473570349),(1399,13577375657530682368048),(1400,9372067513305284984928),(1403,9076811514592278274246),(1404,26296571781038489540403204),(1407,14020097521898996146236),(1409,9408852905719624155286),(1410,314470321470415540720478142508),(1414,38388006967746293204910118),(1415,196819964190821),(1420,196819494387782),(1421,1121528813870317752),(1423,102768029566522674045927492),(1425,14093884491595489370191),(1426,10268680288),(1428,572025880273731646),(1432,9408965512751396298927),(1433,9408852906269715513494),(1435,117658213949526),(1436,1612349146651205670),(1437,1878060425019826196),(1439,1612345298226036774),(1440,13208332683068834390054),(1443,1080947483116707864),(1444,544994935318159380),(1446,1720444884831576111),(1448,85772108734599),(1449,8855337958878606925848),(1451,77078097884006443725979810),(1453,162730271219717),(1454,14094708658023879139353),(1455,139104597016699),(1457,1788082988123414553),(1458,16912711777),(1459,202317723689008),(1461,1333099027826524196),(1462,3023129),(1463,1148557007630352543),(1464,139648446742625),(1466,138553900974177),(1468,140204712845471),(1469,1720513061331132478),(1470,140204444549301),(1471,186926976614468),(1473,170428463259667),(1475,1148557008100319422),(1476,1720444884026662943),(1480,684616420914790424),(1481,1477236208484032537),(1482,9261373532570748764310),(1487,1396185709312000031),(1488,153936527040534),(1489,10536337424),(1490,1396149972701011993),(1491,38085074311364760144543774),(1492,9408965508355497582782),(1493,138552827191382),(1494,138555109081185),(1495,1783494179029631042),(1497,631423777755100336306609701014),(1498,307042983687519092713074475052),(1499,9408924972110828986569),(1500,139100368961684),(1501,1720545490481061935),(1505,13429788193594314162225),(1508,9261373532570816012438),(1509,195720251220004),(1515,14093884495994609451030),(1516,9408961008054606422200),(1517,9408974517205159870566),(1518,18790686725),(1523,2302073),(1524,66522131382280),(1525,1603336999258398788),(1526,9298163434072474353694),(1527,1837526928593633346),(1528,170437120507942),(1529,1603340847884836932),(1532,195719848370212),(1533,1477236208014245896),(1534,1148550411634589886),(1537,14094897809210108289103),(1538,14020088513049668231213),(1539,13134644785964523167780),(1541,1657386792527716423),(1542,138553565610008),(1544,1333121018260299781),(1547,119688342092277903713206338),(1548,195720251220036),(1549,66523675000840),(1551,1396143374825938969),(1552,207260492267528),(1553,1603406268692201508),(1554,2576128491667288936085707345477676),(1556,463926291520061448),(1559,981902380337037398),(1560,193520556818509),(1563,196819494412367),(1564,1720444885033402462),(1567,1932057985513848840),(1568,571978045477560328),(1571,1400633229484130312),(1573,7464832944337904382840132078010414),(1574,1121531563521802421),(1576,963857187447447575),(1577,12987985061900918005828),(1582,2271904729128194831414527776571396),(1584,262470492037476332792856092678),(1585,1585320400517718047),(1587,1076486768202145926),(1588,1076488417469587590),(1590,1585320401457192977),(1593,13577312604388260708369),(1595,14093884491596093440062),(1599,210015244501051),(1603,1008926177124515936),(1608,8892393620598513279152),(1611,66527836299286),(1612,1540278906820018201),(1613,1396185707030241305),(1614,1387164214124494868),(1615,2924665),(1616,169331569106964),(1617,13577312605488510918735),(1618,13909417055807471452239),(1631,1396163717401845785),(1632,1148555360108077278),(1633,12618144951404268347417),(1635,1148550411231813822),(1638,74357719596934552016502918),(1639,9076870068535266394151),(1640,16980476061),(1643,2924853),(1645,1333121018596032520),(1649,9187325324955051303060),(1653,1121530463137759433),(1654,1396149972902338585),(1662,1121530463808970968),(1663,1878068121400131637),(1664,170431215026229),(1665,66527366201397),(1667,544992183921664025),(1669,1148555360645005502),(1671,162734633517064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1422483c9089d 0x262c4c18c99197e 0x1512147c0ef049a 0x112425384950366) (w 0x260c43882851932 0x3bc21486b11316 0x15142244349849a 0x2412218c0ef1932)) (q (w 0x2152224c913093a 0x244c227c17b0956 0x24fc1a9894a8a8b 0x115c20783648b0f) (w 0x17a41ca84fd02d2 0xf2448f45b58be6 0xf1c1e28c388bbf 0x3274034823c878f))) (q (q (w 0x93407388211286 0xa7a11ec181018a 0x29421b45ed897e 0x10cc53a8155054e) (w 0xcac30480050152 0x29623284dd09fa 0x1545ec85f30bf9 0x13742328609139a)) (q (w 0x29e42e084fc80ab 0xe5423289850a46 0x2a626e86090ce2 0x1f4c0ad823d110d) (w 0x119405485e513f2 0x1374304867500aa 0x8f42f640a9981a 0x1c27e4155981a)))) (q (q (q (w 0x1e23284dd0732 0x19dc0ad8155110d 0x26143e9800718d2 0x2a42f085f302d2) (w 0x29426e846500aa 0xc5c04a8344800f 0x10ac2168a6d0e86 0x296214866c80ab)) (q (w 0x1902054c0c50cd9 0x14944a141558b42 0x6cc2bf865282b7 0xa9e07389b8847b) (w 0x1ae4163434589ea 0x10ce14283998e0e 0x12fc46b824d068a 0x5fc42288a5124a))) (q (q (w 0x1e7427344378366 0xa140e5870500ca 0x250c126819f083a 0x1c25f896d11ae) (w 0x1e0d9817f108a 0x284464e80c109cd 0x1c143ce86d50e02 0xa7c4fc8c4c8a47)) (q (w 0x179629182848b43 0x21144a185a1049a 0x244c23781b302fe 0x2e7c4dc45ed886e) (w 0x1c49281b309ea 0x1e2f6860512da 0x1b144b288f51285 0x18144b684371226))))) (q (q (q (q (w 0x1c382879d0bda 0x9342918942886f 0x1c21b828d11ae 0x21141a2817f108a) (w 0x10a4311400782fe 0x2acc19c89250dea 0x178c33f80db0096 0x11bc20b82a90b42)) (q (w 0x253c303817f108a 0x56c2d040db800e 0x244c003894f0c0e 0x1e0bf884501b6) (w 0xb0c05f817b10cd 0x1c23289251286 0x5fc42280db1226 0x36e2008a16800f))) (q (q (w 0x1f3c5568a33130d 0xd160d986190fb6 0x25a2200c46b1185 0x17b600384378002) (w 0x146e07781b30a35 0x21122fbc6931939 0x17b449a838f15d2 0x5860b088668c3f)) (q (w 0x3274311c8450196 0x12ec443824d1566 0x250c0cf85ed126a 0x1d1c50646358c3e) (w 0x1a2c18a83c28c83 0x1ad450b832f065a 0x19045f7824d0852 0x28444c187570582)))) (q (q (q (w 0x67c31a86f50df6 0x187c25b84b31286 0x24d421488fb12b6 0x1b02160c8d70bda) (w 0x285c1338315865e 0xa140778ae50c46 0x10a412681b30a5e 0x72c011834e8787)) (q (w 0x262c36a87571516 0x99c37a86f90df6 0x93439181b3142e 0x8ec21744b78852) (w 0x2b9a217c1cb0392 0xf0c25b84f10196 0x2b921e1c8d70582 0x2294228884502d6))) (q (q (w 0x235c12682c10786 0x11da160c8d70cfa 0x29ec2d0853b15d2 0x9742f689350886) (w 0x10dc4a786070582 0xe4c545868a8583 0x1e3415e898b1352 0x14040d986b30d62)) (q (w 0x1a042aa87168787 0x28cc0498a8b050e 0x24e28081b31316 0x23441c98299132d) (w 0xf0c52080930f16 0x3bc25d84b90966 0x10a428283470372 0x2f0a049c5010366)))))) (q (q (q (q (q (w 0x66c28681c90ac2 0x1a242aa87ab0dc6 0x1e7452082870d16 0x1b3c3c58aad057a) (w 0x1d8412a82530d62 0x1e0445887650eba 0x250c280809312f2 0x23ec4ad80ef0372)) (q (w 0x6cc2f689350852 0x2ba449a40938582 0x24c42285ed0373 0xaf62c985028127) (w 0xb06524877513dd 0xf0e433849f1269 0x6e221bc2f11341 0x5fc0dc44b3800e))) (q (q (w 0x32c12685088373 0x19b41da8316896f 0x4440bd84768a07 0x2284463450586ce) (w 0x231c492828d0a4a 0xd9c08884790a4a 0x11e4282844488f3 0x11540bd891688f3)) (q (w 0x2fc42b80c5118e 0x121c3b189228a0b 0x11e429288c700de 0x215a23cc9250a0a) (w 0x245c23c84ab02f6 0x11e629288c708aa 0x1e342b4821b1011 0x18441fa421b8fd2)))) (q (q (q (w 0x2a7434e817887eb 0xc9c2d48149017e 0x18643e8878d13ae 0x5fc4168025118a) (w 0x52646b829f11aa 0x2a3c10f81b10a05 0x156c2d88cd11822 0x20b45c983eb0292)) (q (w 0x1f6c36c88cf02fe 0x1f6454b87d113ae 0x235c01288c50c32 0x23220a4c29f11aa) (w 0xfe46b8149007e 0x232401f837b0451 0x110c46088cf0292 0x2a5c3e8878d0412))) (q (q (w 0x18643eb87bd0fb2 0x235446b8025118a 0x19cc427403f853e 0xfe01f84ab093a) (w 0x526255849d107d 0xa62047c65d011d 0x25408e811b01ca 0x4c406f83930e86)) (q (w 0x31b204ac48f0936 0x5f4437880b0982 0xdbc43740e582d6 0x39441683d70ece) (w 0x235430b87d90efa 0x236401288c507ea 0x9646486ab011e 0x175c142871f0a3d))))) (q (q (q (q (w 0x232a047c5db084e 0x9601288d3007e 0x143a01fc9e50e31 0x940bd8a9d02e2) (w 0x1b1a072c3f511aa 0x18a4012417981d6 0x2fa2012c0e5105a 0xe7c085406b80d6)) (q (w 0x42e1d3840c81cb 0x82643180bf1081 0x15da114c28b1141 0xa7e0d68aad0db2) (w 0xb9417e8ba510ed 0xe9e06581bc86df 0xfd606582b70379 0x8c41238acf1a1d))) (q (q (w 0x14164f18618848f 0x215c287c0bf1339 0x5c443b80e702f6 0x240a28fc17f106a) (w 0x922b4c91908f2 0xccc0de457785a6 0x226c1b582c5004a 0x30ba162c2ab0222)) (q (w 0x5a199c4d709c2 0x38a11bc053046e 0x1f6454b877d07e2 0x90c5d040e38c36) (w 0x1d9c3ed80bb0d76 0x2ee03780e30c32 0x183c1ab8463007d 0x38e504865a807f)))) (q (q (q (w 0xdae4bd8b230d21 0x24521f8c2550dfd 0x138614889670b8a 0x1686001849d0125) (w 0x16c630889bb1436 0x5cc53480c710a9 0x1644155830f05ca 0x17160d983dd0462)) (q (w 0x171401284870891 0x241c58d890902fe 0x1bf436044498522 0x1ccc15b84b704d2) (w 0x244c126819f10aa 0xebc3008a0102e6 0x241c22484e1138e 0x18444878b1b1212))) (q (q (w 0x78a134c5b10522 0xf8411185a502e6 0x161c1728d0b0cea 0x1784300853b004a) (w 0x18141d78a3d0c4e 0x9a455d85b10522 0x218c0638a688447 0x8c4187817305ca)) (q (w 0x6cc2c883dd0556 0x189c29d893f1296 0x88c2708abb0522 0x218a111c2690b62) (w 0x5cc1d7c931094a 0x940ab896502fe 0x2aec2d882910446 0x2274482415784d2))))))) (q (q (q (q (q (q (w 0x24c49242239066 0x24da1f0c49d04d3 0x168449044498562 0xd5c2f18aaa896f) (w 0x14ec154841709c3 0x39220bc60908de 0xc54284458789ca 0x18ba18ac24d193a)) (q (w 0x220c06e84ed1792 0x6cc2918c1f050a 0x1bb2284c609049a 0x72c3dd85a580d2) (w 0xf74291899f03f6 0x6cc07a8591083a 0x254c2848967049a 0x13846754509833e))) (q (q (w 0x14244a5853b0552 0xb3a270c609127e 0xc5448c45098006 0x171654f8ab28b63) (w 0x2b7c43b816f1025 0x1bec4c586b91936 0x31454f8ab30dea 0x6cc2f245ed8006)) (q (w 0x1eec4cf85a48bcb 0x16440e5854b03e6 0x3d41ee841d0a46 0x7ce0d9824d033e) (w 0x25141eec0c50629 0x1696276862e8b23 0x3bc45886b11035 0x101c1f0461f8972)))) (q (q (q (w 0x1acc3ee89068c47 0x204405e8adf0c4f 0x9340b2816f10aa 0x31431389d28c53) (w 0x18a443a80e7049a 0x274c04c86b28c4f 0x17b44934629818a 0x246418a891b02ce)) (q (w 0x16dc06280031136 0x50c1a441678bfe 0x31421481170d66 0x245a0a1c0ef04ba) (w 0x5940b88857094a 0x342a1a4cc9b10ee 0x6242c983030be2 0x246c1a489270306))) (q (q (w 0x31437a83151316 0x2a7c48c824d158e 0x189c0b382690286 0x39c0348c3e8307) (w 0x327443e88190df6 0x24ac06281710302 0x21e20c4c24d1272 0x164460f8c910b4a)) (q (w 0x3d40f985230ab6 0x14f4304861d0bc2 0xd260d9824d08d2 0x21ec2c589d5183d) (w 0x24a40bd817110b6 0x12740c481b30692 0x178c02589e9061a 0x11a429e86090c3a))))) (q (q (q (q (w 0xf744a74189849a 0x178c02581891286 0x60c30484690c3a 0x59e31381670a7a) (w 0x11a40c1c6231379 0x626419861113d2 0x12ec41d81b30f01 0x20dc41382bd01f6)) (q (w 0x12ac412817b02ca 0xaf629e8429049a 0x13942ad84110065 0x20e441d867501ea) (w 0x11a438685970bc2 0xce29e88470c0a 0x20d420382bd0125 0x20da019c8470066))) (q (q (w 0x5ec37842bd893a 0x55c0b382bd0693 0xaf42038844857b 0xaf60ab81670886) (w 0x6cc4128a5714e1 0x12c41b883b094a 0x187442285e30692 0x20d430484690b6e)) (q (w 0xc0c1268033057a 0x20cc29e8189061a 0x27a2019c15702ce 0x1844419813d0306) (w 0xf4c0674167851a 0x60e13880ad0956 0x3bc0c182d10d7d 0x18043628167093a)))) (q (q (q (w 0x9a429e8a7b0bde 0x24da0c1c443051a 0x110c1348183093a 0x14f41468b7d0d8a) (w 0x24120c1c0250006 0x21d410681710c3e 0x24140c0888a8313 0x244c0c480af1882)) (q (w 0x24240b384870366 0x2be14686011542 0x11dc001844f0125 0x11da057c443015e) (w 0x225c30284f30a8a 0x2bc4e38443122a 0xa3430081570306 0x88a057c033004a))) (q (q (w 0x184448189ff097e 0x245a0c1c28d0c02 0x4f4362818988aa 0xa340b380af0306) (w 0xce0ab8033004a 0x271c43180e91105 0x24c4237817b02e2 0xcc420890f0a12)) (q (w 0x2be300828d02ae 0x248425f88bf1261 0x55c0198841015e 0xc0a18964815f) (w 0x55c42080af004a 0x9342f240e98066 0x60e2f18cea82cf 0x1382025c4690096)))))) (q (q (q (q (q (w 0x94074892108d2 0xcc4878841015e 0xadc3f540af82ae 0x2de40388965017a) (w 0x148c4b38c1f1106 0x24840d9824d03e6 0x72a038c93f0ffa 0x1a5c3bb89ef0226)) (q (w 0x3840758aad0db2 0x14143fb87db05d2 0x258a05ec1b30c32 0x45a038c94b00e2) (w 0x93415682930aa6 0x185c3ed86bb155a 0x1c2074c26103ea 0x79c4414071815e))) (q (q (w 0xc4908b79018a 0x44e0578963059e 0x2ccc43180dd12e1 0x55e1ab817b08c6) (w 0x55c0f9c0011241 0x2bc4b181131262 0x326a089c071121e 0x5c444180a7814e)) (q (w 0x1c0c4bb415792ce 0x8543a4420d9936 0x8561428283052e 0x1c4460b8c7f057d) (w 0xec401582150486 0x984126849f0882 0x7644bd402b83ea 0x11842588c7f093e)))) (q (q (q (w 0x45c06e802b084e 0x2484130860f06ae 0x19140018ab30cb6 0x1aec55688f312a6) (w 0x1f444eb87db0d2e 0xb3c30b87cf1356 0x259c0ab893112c6 0x258c48780710226)) (q (w 0x1cc1e84071815e 0x1ce235810306ae 0x161a089c17310c5 0x201c49f41578c1a) (w 0x210424f811283b3 0x24c2111c0710227 0x12c417f426182fe 0x88c13088408527))) (q (q (w 0x6cc4fb407180e2 0x39c104899c8447 0x21040bd81711106 0x826057896302fe) (w 0x7ce05781f312c5 0x24c40f988bf0225 0x1c603880250412 0xf92089c9891011)) (q (w 0x215a0f9c35109b6 0x135417142098002 0xa5e29c8a6484c3 0x21120fbc1f704d5) (w 0xc48b426b8372 0xaf62328a0e856f 0x1aca1e9c0071269 0x20021f2c11d083e))))) (q (q (q (q (w 0xc42b44118e6e 0x101c2928902883f 0x149442d444f9232 0x175c06d44bb90aa) (w 0x12ec41240db92fe 0x2454292884689ab 0x149443a44e1928a 0xc9c0cf80da8a13)) (q (w 0x244c001890281b7 0xa3430084468a8b 0x111c2398448888f 0x14dc53d4553924e) (w 0x180411345878c0e 0x5ec1c84227851a 0x245423b89450586 0x154c42382270a76))) (q (q (w 0xa3a113c927088e 0x1ac40cb84a7092a 0x10a405182c705e6 0x31407780030126) (w 0x211c2d08143051f 0x249c001809312be 0x2bc2179c227004a 0xbcc493853b0b42)) (q (w 0x245406d89448aa7 0x154e11380250aa6 0x259a2c8c2b1124d 0xa7c58d87950466) (w 0x98c2e486df0fbe 0x165e0cf824d12be 0x129c24a809b0e85 0x1bd437c89831596)))) (q (q (q (w 0x2514342880d0b2e 0x11cc1d2891501fa 0x4442a98591126e 0x89c012824d05e6) (w 0x249c00180930852 0x1b8204dc95f0146 0x138207ec4e10956 0x26c07e896d140e)) (q (w 0x9425f809a81fb 0x34c04d422781fa 0x26a179c0fd004a 0x24dc07e8025117e) (w 0x12c1798847044e 0xa34040404b8136 0x327466b82328103 0x10c275409b833e))) (q (q (w 0x3f612682830502 0x15740ac843b0201 0x18440683068203 0x17244ee8add14de) (w 0x1e5436c869704c6 0x26c28980b9019a 0xc9c12680a30aba 0x12ac0c2409b833e)) (q (w 0x20f404d8832830b 0x1884300802502fe 0x26e0c28607031e 0x26c0c7c2910691) (w 0x5fc420409b830a 0x61404d818f1636 0x26c23983488137 0x18940c2409b830a)))))))) (q (q (q (q (q (q (q (w 0x281c15b409b8136 0x292c650418f84be 0x222c5a3821f19b6 0x20e4012818102f6) (w 0x101c25f846519fa 0x63c41b86470bfe 0x26e303809b07a6 0x28c14183f1050d)) (q (w 0x89e24e809a831f 0x26c1138a0715d1 0x5cc24f841e84bf 0x97c04d826905e7) (w 0x5dc208425f844e 0x87c16c86570ab6 0x211401b802501b6 0x97c4208227064e))) (q (q (w 0x10f2113c25f1072 0xeac356875302be 0x14dc30385ff05b2 0x20e406d821f144a) (w 0x181c53d80251056 0x26c12f82270a6e 0x4bc234883482bf 0x20cc29d85ff0006)) (q (w 0x97c512825f02be 0x338c012409b8136 0x57e0778c50825f 0x2462113c0170a59) (w 0x6c113425f88f2 0xc1e2238024844f 0x8941a4c4ab019d 0xadc0498b7d0096)))) (q (q (q (w 0x26c08884770a76 0x8960128443060e 0x2041e980ad02b1 0x1b644ac8195006e) (w 0x205404f873d0e6a 0x2414193809b02ee 0xc1c112891708d2 0xde01285871262)) (q (w 0xb4c1f240818d7e 0xedc037808107a6 0x26c0888327006e 0x245c2348905004a) (w 0xde4948307044a 0x206255817b10b5 0x5ec341885f175d 0x30c059833b0686))) (q (q (w 0x28c03782c30f72 0x20419384290136 0xdc14688a107a6 0x5ec42a4081804a) (w 0xdc183846f0102 0xa3445083d30956 0x12fc2378569004a 0xc1c012809b006e)) (q (w 0xdc22a809a806f 0x4443a68081804a 0xdc27a83070136 0x11a4489409f86ce) (w 0x2df401240b384d2 0xde24e80368187 0x56648e84691215 0x2b545ee829914a1))))) (q (q (q (q (w 0xc04042258146 0xc1c04f80370166 0x14240738628806f 0x27e2ff87588103) (w 0x12c14cc5150602 0x15142378916856f 0xca169c0030c8a 0x25640dd43018b52)) (q (w 0x67c04086f90daa 0x3141268907193a 0xc0448780370136 0xc2e2408188d2) (w 0x19520ddc09b006e 0xcb41218c1706b6 0x107c1bf82d9065e 0x17fc0518a9f093e))) (q (q (w 0x19142a2853b018a 0x1d5c37a89ab1232 0x20416981bb0df6 0xdc0018159056e) (w 0x1bec35c89d30136 0x26c01b80810376 0x2041b3844e8103 0xdc04d81110006)) (q (w 0x2b242928ad082b3 0xdc04d8081093e 0xb4e29289288377 0x20404d80370376) (w 0x2372040c15908ca 0x5661fb806f018a 0x21ea0ddc525127d 0x20415b430196f2)))) (q (q (q (w 0x17fc675844e8103 0x26c08880370006 0x127c03d42b78102 0x327437c86d512b2) (w 0x9344838875033e 0x26c01b8ac9018a 0x27741218432860f 0xcb612680a30dbe)) (q (w 0x8e40cb88990cb1 0x24045028742865f 0x72c163827f0486 0x1bec4d586d50d72) (w 0x28c55986f50df2 0x305c63f427f80de 0x1eec163832d0486 0x1bec4c589ab0d72))) (q (q (w 0x472196c0a30dea 0xdaa19dc06f018a 0x2ac4213842b155e 0x262c4d58acb0056) (w 0x1acc35886b713ae 0x9fc19780a30676 0xae0ac8329064a 0xcb435c80e1058d)) (q (w 0xcbc015865b0df6 0x24ec0ac8329064a 0xdc30383070a4a 0xadc04d80810c8a) (w 0x2042ff8cea8057 0x9fe0dd890e82b3 0xdc02581590056 0x27c04084930136)))))) (q (q (q (q (q (w 0xae040849307fa 0x27e49485251209 0x5660628a470a11 0xade07383991935) (w 0x5c40ac887b120e 0xac04d8037013e 0x20467582990096 0xaa4555402b8bfe)) (q (w 0x112a025c53b0c0e 0x3bc06284290bee 0x127412689171252 0x12c19c835704d2) (w 0x12e015809b006e 0x12a040c49d122d 0x129442b404b8306 0x5ec0a1844482b3))) (q (q (w 0x60e20782268287 0x1c04d8143006d 0x12c1b384170056 0x285c1d884308097) (w 0x10a4438847f125a 0x314126838f093a 0x2acc37a89831316 0x11bc04d85150102)) (q (w 0xac02580b308d2 0x50e01b819f06ce 0x2cc237849d1251 0x50c1b3802b0096) (w 0x127c25583d28097 0x56c48940b38056 0xdc015809b0096 0x5ec25d402b893a)))) (q (q (q (w 0xdc04d804b013e 0x1342015c0b30056 0x1ffc4cc40378792 0x12e64d82f1155a) (w 0x26e00184ab0125 0x9204fc60915ed 0xa3401240b385a2 0xa3602881be8287)) (q (w 0xac30284d701c9 0x1ae073806a81cb 0x4ea14cc539154d 0x141c563413b86a2) (w 0x1f6c34b85d90bae 0xaa606287d113ae 0xb1e2b085bf0a19 0x13dc37387ad00b9))) (q (q (w 0x156427e405d87d2 0x35401242d180a6 0x96612c802481ab 0x1b6a145c28b0049) (w 0xb6c0124217842e 0x69e0d3802485b7 0x92137c26f0049 0x9c4012427384e6)) (q (w 0x9d613a802484e3 0x92136c26d0049 0x34401240d981b2 0x35e06b802481a3) (w 0x92183c6010049 0x95c01243258c06 0xb7e16f802484af 0x92016c02d0049))))) (q (q (q (q (w 0x80c0124329963e 0x78e12e81e28407 0x92055c0ab0049 0x2ee4012432d939e) (w 0xcee22a8024865f 0x921a1c4f30049 0x4e401242dd85ba 0xd6e50180248273)) (q (w 0x92069c0d30049 0x2284012413d827a 0x75e12e81d686d7 0x87a0eac25d03a9) (w 0x974108421f84ba 0x71e0e380248423 0x921bfc4870049 0xb2c012438f8ea2))) (q (q (w 0x94612880248597 0x13c21ccc4bf0049 0x8a4012425d84ba 0x6260c480248453) (w 0x2b1a012ca7b0049 0x8c01084410bb6 0x248c0af899c8047 0x248c364896a874b)) (q (w 0xf2607589608757 0x185c3ed86970b89 0x25d41e784d087e3 0xdd2208c62b0cce) (w 0x4621bac3c70bbe 0xbb437142438486 0x1a2435780ff05ce 0x67450540098012)))) (q (q (q (w 0xbd41d240ff819a 0x1844088817b02e2 0xa143dd8370874b 0x17140a14371849a) (w 0x8e40328370878f 0x249a032c1c90396 0x148c48c44178bba 0xac48d8143049a)) (q (w 0x126403280ae8857 0x1ddc1e386f90daa 0xa1417480e101d6 0x247420b842b14d2) (w 0x6cc0a1824d11be 0x2462032c02b1236 0x249424c80af132a 0x1be43c886d500ca))) (q (q (w 0x2a7c015891b0286 0x311c14240658286 0x105e060870a878f 0x2a7c0328ab30285) (w 0xba41b840658286 0xdc60ce819714d2 0xaac16c82f504c9 0x1b541b884988857)) (q (w 0x171437a86f91316 0x246c46f891d0366 0xbd42d844318056 0xac48d811102f6) (w 0x60e20181828867 0x1ca21ec17b10c9 0x1172039c357150a 0x8dc08785a70216))))))) (q (q (q (q (q (q (w 0x1f3a085c4630542 0x225211bc7db0aae 0x167c26f845f086a 0x19c2150c46302fe) (w 0x10d6306863f09ca 0x17bc2fd82590215 0x1a0c61887428217 0xc04940c18182)) (q (w 0xce428c89b28127 0x8de0d98236888b 0x28cc17282210259 0x2192110c7cf046e) (w 0x3dc14242098412 0x1e3460344478362 0xa4441a444b864e 0x564514406580ca))) (q (q (w 0x13d4514415982e6 0x194c3ce844c8523 0x31c48c444f8e0a 0xac48d82291a02) (w 0xbc40b988571246 0x1a1c50c8540818f 0x27cc0158065054a 0x24940638923124e)) (q (w 0xa940328318854b 0x2494063892713e6 0x31e0ac89231136 0x31e063816b10ed) (w 0x3274435802909cd 0x5644924029849a 0x113c68041598452 0x87428242a58366)))) (q (q (q (w 0x2a7c160444f8432 0x24741728281035a 0x249222ac24d11be 0x11543cf8473894a) (w 0x1f6c5568697088e 0x21dc0ac824d0c2a 0x215c51480c702d6 0x8a4239415982e6)) (q (w 0x65c0ce800888ab 0x111c17680f10582 0x2ab434b8d010d2a 0x115412686150fb6) (w 0x24740ac891b0366 0x5ac43b811111be 0x31c0b988571452 0xc5c05441599242))) (q (q (w 0x78c16288348153 0x192418781770856 0x13d40c441e38c22 0x2c424880c0858b) (w 0x10ac56f83ef124a 0x237c48e81e31026 0x1844324830f106a 0x12c427c82c5049a)) (q (w 0x1f643be86970cee 0x186c3ed86bb15aa 0x93419d40b1906a 0x1f6c55680b106de) (w 0x204a058c8350c36 0x138c0af8aa50302 0x186c3ed86bb0cee 0x2c60588917106a))))) (q (q (q (q (w 0x63c48c895d0a19 0xbf40f685d902be 0x2c4172801d06de 0x1f6c3e88aad0f1a) (w 0x156c41a891d0c36 0x1df436b40b18b96 0xcca060c6190fb2 0x19dc0608917082a)) (q (w 0x108467681888183 0x2a943ed8813155a 0x21dc0af8be70c36 0x20d406082e505fa) (w 0x246c3bd82468183 0x2c20f1c89b0a42 0x2c641a81e30182 0x1f3c5198b0f1231))) (q (q (w 0x15f42c9891b0c36 0x2c60ac89210162 0x248c060c25f0065 0x24840ac88350162) (w 0x215c0b288768163 0xe9448b80bb07ae 0x237c48e84311246 0x6f407489ee8177)) (q (w 0x21dc0b2885705ea 0x245c3ed83d70d2e 0x237c48e83a50c2e 0x2ec05789230222) (w 0x30606089208177 0x3040c4851f1245 0x1a2a05dc9270176 0x69c13a40418082)))) (q (q (q (w 0x130417540e985b6 0x6260c184fc82b3 0x1f6c34b80c50d99 0x3f606280fc834f) (w 0x119404f805306c9 0x16d44fa40538c12 0x27e2f9845709fa 0x78e5a6820f0899)) (q (w 0x14e015839f00a5 0x10e53480431349 0x212048c1fb0121 0x142c39585d100ba) (w 0x126c5da86e706f6 0x15b440687a680bb 0xdb4285833f010b 0x17404183e90ba2))) (q (q (w 0xec0c4405d8936 0xd6a01dc46309ba 0x60c40384fd16f6 0xbc441c8463141e) (w 0x185c3e789ab03ce 0x79425884448313 0x6cc11b88391672 0x2ab4231883b05e2)) (q (w 0x7ee3e78a330fb6 0x3b40fd80e70a1d 0x62619186170312 0x79c0fdca631065) (w 0x6263b387b30312 0x1aec0bd8391022d 0x222407386190fb6 0x5c42db811112d6)))))) (q (q (q (q (q (w 0x45c26e84fc822f 0x251208bc4630836 0x79c4b5839902ce 0x4440bd839101ce) (w 0xac0f3896a82cf 0x5ec1c8816712a2 0x45c01d81711112 0xc49341178222)) (q (w 0xc0324167822e 0x1961ef820b1346 0x194107c0030a3d 0x13f2032c11702ce) (w 0x118c26e803b0836 0x59e0bf8406822f 0x5fc4234117822e 0x20e2032c065022e))) (q (q (w 0x5fc0bd821f062a 0x26ac4e18c76822f 0x210c23186150f9e 0x209c17881170732) (w 0xd9c038818302e2 0x5fc2318a0f00ca 0x284c206411782ce 0x9d2123c463141e)) (q (w 0x43c00680a10352 0x16f422f81f3009e 0x15c420587450216 0xc9412386570ae6) (w 0x106c41c83530aee 0x118c507882b022e 0x5fc09a82f102e2 0x13e03284f502ce)))) (q (q (q (w 0x15c4648830b1155 0xe9a050c53901da 0xaac2bb80dd147e 0xd6a085c657136a) (w 0x67c4d581ab0da6 0x185460d87cf03ca 0x20e41c08059168e 0x12c4050810b077a)) (q (w 0x210c3a2840f09fa 0x20ec01583570542 0x4d40b882f1009e 0x283c0bd8181104a) (w 0x13d40b3817f08c6 0x3403c404f80ca 0x17cc51d80490a3a 0x1c02050c35708c6))) (q (q (w 0x27144a08c9b1676 0x2841ad80c50ec6 0xac1ab838100b2 0x13c088806509ea) (w 0x6041de840f0ab6 0x22c11740a188c6 0x28ec0f5828d0092 0xc3418186550c7a)) (q (w 0x14fc26485ff0612 0x102c1c083fd0302 0x103c1de82d702e2 0x19741ca85a308c6) (w 0x126050857100ca 0x216c40b835500fd 0x284404c86c31276 0xbc45d287010e0e))))) (q (q (q (q (w 0x1fe12680a301ce 0x1fc43e80f510f5 0xc0c117407f818a 0x1fc1c7836b061a) (w 0x1241ac808b037e 0xff425880a10b46 0x15c427e817b0302 0xea4207817105ae)) (q (w 0x13c032865d072a 0xf52024c55b08c6 0xe0203fc463141e 0x13419b801300f2) (w 0x1fc20183510302 0x34411401388c6 0x1fc22f81710026 0x444032865d0092))) (q (q (w 0x27545d24013809e 0x9344e2865b05e2 0x15dc18484c901c6 0x19427a86570556) (w 0x83c009c013009e 0x13c00184328093 0xdfc00980490416 0x4c024820b08de)) (q (w 0x326c4ac88048027 0x67c04c87010da2 0x13617881348093 0x209410f81890881) (w 0x1182027c42702f6 0x340441d860f06ba 0x1344d280dd009e 0x136c009883309ea)))) (q (q (q (w 0x275c3ed8aad080e 0x20e2026c17f0fa2 0x211c2cf883b0052 0x1a5c36c817f009a) (w 0x28cc3e8878d0fb6 0x22441d340298f9e 0x1361938825043e 0x27b2014c0290c31)) (q (w 0x6044458839064e 0x20cc421802b1076 0xa60bf80290026 0xc443d82b709c1) (w 0x119430e854102e2 0x158c4a089070c12 0xa408880130a2a 0xac49c404f8ba6))) (q (q (w 0x1494027c04f1282 0x19601480131222 0x149401583dd1211 0xa4009804f00ca) (w 0x142c0bc8502809f 0x68c35d89d70f1a 0x282c3ed87d10552 0x21fc43d83270c32)) (q (w 0x2fac0544065818a 0xc9c15481a31832 0x1e63e8878d13ae 0xf04014817100c9) (w 0xa406281e7009e 0x120c67f4065809e 0xaa428584390626 0x2154668855b120e))))))))) (q (q (q (q (q (q (q (q (w 0x1f443c683c109ea 0xa4027890b0c32 0x1fe00980650c8a 0x25c401e80230741) (w 0x245403f82ad0ec6 0x2ab434b89d716f2 0x1f6c3e8887503ea 0x18640f387eb1416)) (q (w 0x83c485824d0146 0x4c03280c5009e 0x2c405d40238052 0x16a40018291106a) (w 0x5fc56488428053 0x137417b8b86807b 0x13d401e89c4809f 0x22dc0ae804f12d6))) (q (q (w 0x149451c403d8052 0xb52032c0230e8a 0x132415e80650ae2 0xa40bf803d015e) (w 0xaa428540298b52 0x1e3443a887b064e 0x272c49d403d8fa2 0x79c01e40659216)) (q (w 0x31400986570ab6 0x1f6c34b865b0556 0xf60b880290c32 0x13641c817b0099) (w 0x1a5c009803d1066 0x1f443c689d70fb6 0xa60bf80290c32 0x187201ecac912d5)))) (q (q (q (w 0xac2ff86090a82 0xf601e89c480ff 0xf403fc46500fd 0x4c27a82d7009e) (w 0xfea01ec02907fa 0x207c4e280e7005e 0x89c029891112c6 0x4c27a8181007a)) (q (w 0x210a011c0290046 0xa4009802300fe 0x1e344eb804c8047 0x1f6c34b88330fa2) (w 0x21ea014c0130c32 0x3140f3802f82e2 0x31464e80230052 0x18643ed8697049a))) (q (q (w 0x248a011c0230052 0x101c001820f0866 0xf92011c17f0046 0x25044218911064e) (w 0xf605f87628053 0x20cc5a98a6306ed 0x39c1e6404d9116 0x2a5c0268be90ec6)) (q (w 0x13644586190fb2 0x15dc0bd83690051 0xe64488884300de 0xa6011801302fe) (w 0x13e41987290849 0x142c19785d716fd 0x28e400883270352 0xd6c31d815d0ae2))))) (q (q (q (q (w 0x1fe2bb86570ab6 0x5ec0c081710099 0x8c009817f00fe 0x18643e8878d13ae) (w 0xd7427d404d8052 0x5c42e6810f0a86 0x9042ce800d0016 0xe542bc81a90812)) (q (w 0xcbc1658207031a 0xe640bf8013015a 0x17cc2f485770cae 0x134011835b0c7a) (w 0x20e40fd814a801b 0x1e340068181084a 0x5fc30c87d113ae 0x195c2ad80290026))) (q (q (w 0x13a006c0230aee 0xa4006817b0302 0x101a006c17f0026 0x5fc001800d0ad2) (w 0x2134194400d8026 0x4e3c689d7064e 0x19b403384a900a9 0x28cc54b8757023a)) (q (w 0x1e543c587930d76 0x8e05f83270a02 0xc9c5598a6d00f1 0x128c3ec8a970d2e) (w 0x93428087db155a 0x29a2014c7cf1466 0xbbc4c589ab0d3e 0x13e22587c8809b)))) (q (q (q (w 0x10201fc539007d 0x7e1bb836d003e 0x21044008b470e35 0x38407585268083) (w 0x19e1ab851680ab 0x31ca03cc6c11491 0x1fe11d8adf16da 0x1ae449e86c11231)) (q (w 0xac48d85c50df6 0xcec30880c7106a 0x18440638835122e 0x201c2b1408b801a) (w 0x215c0b984068143 0x28605080cb018a 0x2a65148173166d 0x15dc05dc4ab0371))) (q (q (w 0x24cc12581048197 0xc942bb8a0704e2 0x21e417884ab0372 0x48c06e883f02d6) (w 0x2ea082c0d70516 0x20fc0828937065a 0x2cc35f81b88177 0xa2c05d802d0aee)) (q (w 0x1f443c689f0805b 0x65449483270c32 0x15dc13882510bea 0x2ee06b828b064a) (w 0x2ec0dc81110309 0xb4238846d1266 0x9c2016c17f0152 0x6e205dc3250aee)))))) (q (q (q (q (q (w 0x34412c80bb164a 0xa2c016817f0f7e 0x2ee19b813a805b 0x4e49480130a21) (w 0x4a068ca3b06b5 0x4e49989050aee 0x6e4009835901a1 0x34c084828b164a)) (q (w 0x346065883e8027 0x4e05480130059 0x6ac0368c210c31 0xc9c64f81f880db) (w 0x24a4145826d032a 0x24cc41f892b0196 0x17e413840cb81a6 0x8b404640d78bc6))) (q (q (w 0x1b402b835f0a6a 0x344136819501ae 0x5f440a816b0516 0x484065860f06c2) (w 0x4240098471023e 0x2a401680d31266 0x4cc453401382fe 0x4e24e8012805b)) (q (w 0x4c02bc2290371 0x121414d80ba8027 0x236000801280db 0x2ee2f085f504e1) (w 0x4a065c5a11265 0x35e09780d386c6 0xbdc0f58b31061d 0x28f423a8540820b)))) (q (q (q (w 0x179c145802b0186 0x13bc1ec84228217 0x321a087c6710b96 0x170424683bf16ca) (w 0x4dc087866f0b32 0x5cc1878207040a 0xd0c0be803902d6 0x42c29e838d020a)) (q (w 0x95c12c80d30186 0x4c22180d70bf6 0x5fc14580bb038e 0xe60468251031a) (w 0xac43e839b10b9 0x21ec0d98708811b 0x4c25c808d0fe6 0x74a046c0130196))) (q (q (w 0x24ac12587ff155a 0x3ec266897705e2 0x24cc43c802b0272 0xebc2248013011a) (w 0x402b80390026 0xeaa02bc1730026 0x23600984430002 0x82202bc17f00ad)) (q (w 0x168449440bb8956 0x15e0b5805681a7 0x2360b580390119 0x3ec214872f12a1) (w 0x2d942c240d79112 0xc3c172800301ae 0x4e401982570482 0x5cc0b5808d0056))))) (q (q (q (q (w 0x9440c6828b0026 0xce02b85a90072 0xca01cc00112d5 0x15dc0dc849d01a2) (w 0x127435f40338066 0x236000893280af 0x2162068c4ab10d1 0x35406bc5a10136)) (q (w 0xce019817f0026 0x1e2c0668a3309cd 0x356182876f083a 0x24c0638a070965) (w 0x19ea07dc1490c22 0x67c22541059466 0x57400e410b8faa 0xac499860d15b2))) (q (q (w 0x1a5c085410f8b26 0x24cc30c87db0fa2 0x92429a410b8056 0x266c17d85f108c2) (w 0x13a41ae8bfd1982 0x20da08bc60b0b26 0x1064009881500d6 0x15d443c85cb0216)) (q (w 0x182c5fe84d305fa 0x24a408789350886 0x241401589330a42 0x10d408b8c870a66) (w 0xdca08fc89f0b26 0x4c41b812180de 0x110c01589330216 0x2414494810f126a)))) (q (q (q (w 0x10d408b8c870a66 0x13b443c889f0b26 0x448b4013823e 0x42e01589330026) (w 0x2b82087c02b1235 0x223c3bf41178a72 0xc3c4846b023f 0xaac2a441238ee2)) (q (w 0x37403c845d1476 0xc5434a855b019a 0x9c0d9852f01ea 0x48c4478097022e) (w 0xc3c4832107a2 0xe8c1ce831f063a 0x9e3b8819f072e 0xf442db88f90066))) (q (q (w 0x67c0628a0a80f3 0x343df41178676 0x1ec422181170247 0xf442db88f90ee2) (w 0x1b9412984a2822f 0x26a41c9809d0e4e 0x14045398c37167e 0x28cc24a8771094e)) (q (w 0x1f443e78aad0f1a 0xc4438e86190fb6 0xa5c3d281b306ce 0x27618d844307a2) (w 0xd9c04e80af116d 0x1e0c19a831b008e 0xa5c0168111022e 0xcd418d844307a2))))))) (q (q (q (q (q (q (w 0x4be1b380ae813b 0x1e2400088b7066a 0x27618d8047013a 0xb447c8297023d) (w 0x1dc4088803301f6 0x201c19d411f87a2 0x149445641338772 0x1ec409988b7015e)) (q (w 0x1dc40238093023e 0x47e3c1800d0f7e 0xe5c1d180791169 0x1e63c1811f073a) (w 0xe5c1d181171169 0x1e43c1811f073a 0xe8c1cb839d012e 0x8540714079823e))) (q (q (w 0x3744b8824d1416 0x1f6c38e8aad018a 0xa43b840978c36 0x25c22e860f0f4a) (w 0x22d418f831d0c36 0xe741cb87830746 0xd9c088847d023e 0xa630884f500f2)) (q (w 0xa43a280270f05 0x47c1ce83970746 0x18b2013c7830246 0x9c3e68771140e) (w 0x1e0c1d188b500f2 0x9e08f839d072e 0x47a014c41b0305 0xcc5c840798032)))) (q (q (q (w 0x3e607c8032812f 0xc6208bc02b14f1 0x11ac039411f8c0a 0x4ce2a5856a80e7) (w 0x293a09ac589036d 0x84c0f141378a9a 0x52623182d08277 0x27a004c0a30011)) (q (w 0x1fd4013409f8bd2 0x10a426c8a5c8297 0x9c0194167864e 0x1e0c001833a82f3) (w 0x48c01381790f62 0xbb40c940278f06 0x1a5413182e7029e 0x48e0d9824d1a02))) (q (q (w 0x1ac60f82530dd9 0x53e30c87db155a 0x14045a08a35135d 0x1f6c34b8a4882f3) (w 0x186402787d082fb 0xb4076877f064e 0x44404e83d1004e 0x43c48033033e)) (q (w 0x13743c2402d8ee2 0x88c3d2414b8296 0x183430780dd0f0a 0x21cc0a58a5908b2) (w 0x119c016831d03c2 0xb600087890066 0x9c016849d0f7d 0x52e17889a4805b))))) (q (q (q (q (w 0xb601680fb11f1 0x1dc401683dd0f61 0x2d240d3861a8307 0x23e40628027033e) (w 0x1ec40c187a50056 0x1ec2013c771005a 0xac3d2802d114a 0x11e47c8047015e)) (q (w 0x1e2419d83990f7d 0xb43d888f9008e 0x2fa43d84047804e 0x21ca0c1c047005a) (w 0x1ec40c180e702e2 0x1bc3d84183805a 0x1dc20c2c183005a 0x1e9419c86170512))) (q (q (w 0x3b420d84630702 0x2741e881850efe 0x1660c18059008e 0x1efc22180270675) (w 0x9e01687b100b2 0x9c3c48001008d 0x302c11c856e804f 0x3332016c3cb0b72)) (q (w 0x11e66085930be2 0x17d42f080d901d1 0xac07d883a813b 0x19dc0aa867481b3) (w 0x3b6000851e81d3 0x2ea20a5c0dd0295 0x2c642be85d917e2 0x6cc4c58a33025a)))) (q (q (q (w 0x60e0a18a3c82ab 0x61601583151255 0x28cc47b80370259 0xde2bf892d11c6) (w 0xdc42d983c503b9 0x196c56386cb0c9a 0x1f9c37a87b715da 0x238c2538495006e)) (q (w 0x12c12681b3125a 0xa94174862b15b6 0x61449440378afe 0x26ac2f58ba48097) (w 0xbc43ed87cf155a 0x52c43c41858c2a 0x2a5c53689de8297 0x3ec04641899466))) (q (q (w 0xa7410c8a6e811b 0xabc3d1418d846a 0x4ce1da81328327 0xbe461c855514f9) (w 0x18ac2808b050cce 0x24dc009892a8347 0x3e40eb40139262 0x1a5c1268929193a)) (q (w 0x3e619686190fb6 0x29bc0e5805b0dd9 0xab416080b513ba 0x67c64e829f0566) (w 0x1a5c3f786d90faa 0x1834425405b849a 0x69e0b28878816b 0x162c42c87f701ce)))))) (q (q (q (q (q (w 0x1a5c126810b1256 0x282a0dbc6190fb6 0x98c004819d16b6 0x2ab412681b31a02) (w 0x18643ed86970db2 0x59443c80f101ee 0x110c085892b125a 0x6fc1fa8858837f)) (q (w 0xae430c87db0d2e 0x18643ed8aad036e 0x1a020dbc10b1256 0x163c3d68a4115aa) (w 0xa1c1e5821d04aa 0x16a41a28c97050a 0x18643ed86bb155a 0x17cc34c41bf8366))) (q (q (w 0x13b417e86750442 0x6fc06e80e710f2 0x6dc01988370c32 0x1834085892b11c6) (w 0x15c432841b7926a 0x1e20e3c3250c72 0x24e203cc00f002a 0x4143e741d39a06)) (q (w 0xcec13541058fb6 0x14cc21a800483bb 0x2ff203cc0790b26 0x7864438bed05fa) (w 0x1f2404884470109 0x1e340cf80db0a26 0x1f444a18679155a 0x244c1d486190fb6)))) (q (q (q (w 0x17c42748bb7000a 0x93447d87c117fa 0x161348593086a 0x1a2c28983b50de5) (w 0x33405c81b10f1a 0x186406d85050fa2 0x250c33c8913033e 0xbec0f68a870532)) (q (w 0x78400282e5003a 0x9a404b88fb0b26 0x18640828942810b 0x256c04b8085129e) (w 0x5f60be8618810b 0xca0ddc1bb00e1 0x269a0f1c93f111e 0x28cc3ed8aad0366))) (q (q (w 0x8dc22281f38f9e 0x7e63ed8aad05e2 0x7ee26d8595007d 0x253c4228d07110d) (w 0x56e0ad8844840b 0x253c41d838b10b9 0x3744cd8b02840f 0x7cc14383390afa)) (q (w 0x2ab426e81b30442 0x4401342098fb6 0x2c0a008c01b002e 0x182c023853500a2) (w 0x33042f885931336 0x15d42e5401789ba 0x5c1ae8011082a 0x1d8c0f38772802f))))) (q (q (q (q (w 0x183426e81488037 0x1464ab890a808f 0x221a046c08d122d 0x23ec489826b012a) (w 0x2e421f801e812b 0x9ec0108892803f 0x85407b80f10d16 0x2fbc00f87f11416)) (q (w 0x28c2478131093e 0x2a5c3ed8aad049a 0xfdc30c87d90efa 0xb9c17687128263) (w 0x5a463384568293 0x183433a86770be6 0x82e24088ee82d3 0x440f582a30ea9))) (q (q (w 0xc450980350b36 0x16201ac8531392 0x16600c800f002a 0x7ae424806b1005) (w 0xd602c80b50069 0x115a02cc57d1751 0xfb463140b58be6 0x84e2168cfe841f)) (q (w 0x9a10ec4dd05c5 0x3e00c800f002a 0x134a00ac4e50021 0x4fc008815d09ca) (w 0x39c4e940198c1a 0x88e046883682bb 0x2592113c4150021 0x2e5433a41e383c6)))) (q (q (q (w 0x88417280dd0672 0x1f6c5568d010572 0x14fc1c342298c1a 0x1de45580770826) (w 0x4c4107848f0695 0xea409680450602 0x13a456c80110afa 0x23b4114898d05ca)) (q (w 0x19140d98d010572 0x1e343ed8aad0c1a 0x1f643be87cf1466 0x55c30d87d10146) (w 0x24e2022c0030142 0x297a096c045111e 0x14fc1ca835107b6 0x8b6306882914aa))) (q (q (w 0x217440c82d900ed 0x13a424f8a9b0022 0x2424235822d0962 0x21f40ae883b025a) (w 0x1df45bc8157008a 0x186c3ed87d90d76 0x11600180a10c22 0x1f443c68305127d)) (q (w 0x1144a580710c32 0x1de24e8bec808b 0x1ad4096c1971415 0x126c2478bef13f6) (w 0x263417382ed041e 0x1f643be81b31a02 0x1f6c55684470146 0x1145ba824d0c36)))))))) (q (q (q (q (q (q (w 0x12740b0888682af 0xce40aa4161893e 0x183422d84590be6 0x184403b847d02ab) (w 0x3ac1a7420f8cba 0x211412e841701c2 0x1a5c047849d049a 0x23b415c860d13ae)) (q (w 0x1f3c51987d10f1a 0x186c3ed8aad0366 0x584107836700ee 0x11432e82b901ba) (w 0x186c3e787db155a 0xf840228b7502ae 0x5944414077808a 0x1a5c3be8123011f))) (q (q (w 0x1f6c3ec8863155a 0x1c44b286190956 0x1dc479894b12a6 0x23b44944045808a) (w 0x1f443e7878d1466 0x11449586190fb6 0x11426e8228808b 0x3740aa40778c32)) (q (w 0x340bd820681d7 0x186c3ed869702fe 0x114076804500ee 0x2e9c11a81c8808b) (w 0x1a8c62540778dba 0x55e40687ca8247 0x182c668864f14a9 0x584447885a82c3)))) (q (q (q (w 0x1f5c3de804507ee 0xb9447841618c36 0x170c20080dd134a 0x2ab4022860b02c2) (w 0x127c573861b0fb6 0x726403894282c3 0x49a0b0c49d02c1 0x1ad421d86df0316)) (q (w 0x1a0a093c1bd02ae 0x192c36f81870426 0x85a093c127055e 0x6b4227823505da) (w 0x186c3ed8aad0fae 0x10fc1194187849a 0x61c0938807033e 0x1e3455687cf088e))) (q (q (w 0x98c07f87d10146 0x93430d87db0d2e 0x24140808928824f 0x49c43c81070802) (w 0x58449680f9126a 0x186c3e880450a2a 0x1ef44ab81308203 0x200a0b0c61b0fae)) (q (w 0x1cc20983bb19a2 0x3c10085c31156 0x127c54d816115ce 0x186c3ec877d008a) (w 0x13a427280110962 0x58624e81750202 0x3e443c81271269 0x4042768161125a))))) (q (q (q (q (w 0x10207cc0450a2a 0xd5c0bb85350afa 0x10bc41987530356 0x201c0cf888f0172) (w 0x211441282011072 0x574223849f093a 0x2ab4022860b001e 0x1ef43ed86d90d76)) (q (w 0x93407c861b0fae 0x201c43d404181fe 0x1045bc80f903aa 0x127c56f807a8203) (w 0x404422825d110e 0x3e430d87db0d76 0x24a2020c49d0082 0x3e402081d7100e))) (q (q (w 0x1040f180708083 0x1ec10881d880f7 0x104498849d0082 0x1ee25588488083) (w 0x10207cc17f0081 0x9740f34101801a 0x58607c8101108a 0x2d9c60f81c1158d)) (q (w 0x1ef4093824d107a 0x1f6c3eb8aad0d2e 0x11428a81610c32 0x4044db404581f2) (w 0x1141a480450082 0x9fa022c04109ea 0xee0bf88410076 0x2594255817b10c5)))) (q (q (q (w 0xee02080450076 0x245c1f080010142 0xec07680010076 0x325c17280588077) (w 0x186c3ed8aad050e 0xec01940418366 0x16601d832c808b 0x110c02c833b1269)) (q (w 0xec022865d1722 0x1fb2050c49d00b3 0x325c08d87310b02 0x37c073868b068a) (w 0x1f6c35d8bdd15aa 0x238c22180cf0c26 0x24ac01988370956 0x33e05080590076))) (q (q (w 0x63c17382ed0dbd 0x8e42b2812281bf 0x39c3d780df03a2 0x1afa06fcbdd16c6) (w 0x16432e80df158a 0x33c28a892d11c6 0x1ef43ed86bb155a 0x11441b86130fae)) (q (w 0x17cc28b40598142 0xd1402080a18672 0x1840e540cf89ba 0x55406e80ce80c3) (w 0x33e30a87cf09ba 0x2c0a06fc01d01d1 0x2741e88361021a 0x27605581470be6)))))) (q (q (q (q (w 0x1ca2055c6f1012d 0x2ac08e80bf03d6 0x5ec0b881811116 0x197430d87db0d76) (w 0x2ae02280590076 0x20ec11580a10441 0x642050c4dd0c1a 0x284023c357008e)) (q (w 0x118c02283790c2a 0x28602c81710156 0x1cfa023c463008d 0x284023801b019e) (w 0x118c0bd81710302 0x6e02c80450156 0x2d2020c0eb0081 0x183411080410672))) (q (q (w 0xcec42040418f9e 0x110c01d89310066 0x23c43140458036 0x18dc0f784ab029e) (w 0x254c0d984991a1e 0x2ab4019884100de 0x1f3c51987db0db2 0x2072023c0710c32)) (q (w 0xcc420806b0302 0xf4431405980e2 0x37c02c8883013a 0x1bc4b280471296) (w 0xcc038800d1082 0x183400d804509ba 0x20d200dc03b001e 0x245c01d80a90676)))) (q (q (w 0x6c07680010036 0x93414f82c08037 0xee30a87db0d2e 0x240ce8b5b13dd) (w 0x340415c81b301e2 0x93422386970db2 0xc8c0394009955a 0x24d43cf892a808b)) (q (w 0x253c5b7887c808f 0x1ae05c89dc80b3 0x2e1c01881c70029 0x111c0ab86de802b) (w 0x93405182ed05ce 0x1a5c55683a715a2 0x24ec07f86170fb6 0xe7)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,991319),(1,2072663),(2,42374254129621235081712982981370880031),(3,138555177050236),(4,1072088114355775723627903967256),(6,2072801),(7,163),(8,14631420108),(9,8265109688218513358944),(10,9408979020803177168948),(11,42374031015687955969321513118195892397),(12,77078356138419628442665117),(13,17114726521),(14,140200551743609),(15,123624766480036293373239317),(17,883921228384465486834240299033),(18,136905708339252),(19,9798992004),(20,123709689569481),(21,2040039),(22,7464827991973284295470826314629191),(23,15100313630),(24,1148557009375387855),(25,1253428),(26,1148557009375469783),(27,4543574225771053952595372682944537),(28,139654620758103),(29,36573917050352873840549894),(30,66522399842312),(31,72846562322415717403254985),(32,113950667338074270548828263),(33,170428463489031),(34,72544072541028086879297605),(35,77077913339986916349362272),(36,5131840862302302285509182001192980),(37,1121519458960449556),(38,1860056473280094255),(39,126035128835747217953693732),(40,1657456617690325089),(41,1121520016971981000),(42,1751936540608749572),(43,15033663613),(44,77077507471084898092892190),(45,130870352521393209369600029),(46,157163564420646751919013623402131221199335808193926574682388398101),(47,1842126184121909273),(48,1333105624426512391),(49,12101564055897871294532),(50,23892394091),(51,9408879932815282159817),(53,262463237744585287182428839940),(54,23204081789217560466206122767340953598154540900484),(56,16107044936),(57,4464562460439091781676),(59,6003905237726859758934876152430622),(60,631425591254550755089812365436),(61,86871888601118),(62,8523364151435908554902),(63,4169450602746106511377),(64,123159664631894),(65,945885326617261416823638270020),(66,5172638443553700716479991063117848),(67,77077913371529712034717846),(68,9408924967162288111778),(69,139104932773974),(70,123159664861280),(72,1603336997245001773),(73,1015895),(74,871594421762340557516041961569),(75,69277554475032),(76,1878140139612839956),(77,712733),(79,621515421257923491324745146568),(81,67),(82,1531279404482240532),(83,572023676686557209),(87,16711024712),(88,140202094755926),(89,12684861492),(91,126458937524248),(93,136353804419197),(94,38387859362268503788134425),(96,1121513962476322841),(97,140204444549172),(99,117658012811350),(100,10268475488),(101,136354475212887),(104,139648446742653),(105,15033204823),(106,572013784303476789),(107,15033663575),(108,16710942744),(109,55530236583956),(113,66524480446489),(114,1148554810285105371),(121,1477234008990973969),(122,59380540940341),(125,2039961),(126,11437368669356293341205),(127,8120606725),(129,1040449724912705683),(130,1697915340547989557),(133,1148550411634606176),(135,136903559790678),(137,572025880273846332),(139,9408965514404019552462),(143,9408979025202968461474),(144,66525352681497),(146,67628085788694),(148,1032478867289171909012273487901),(149,933445177628144475216412164125),(150,66524010618900),(151,16711753840),(152,307045703918259246257590935583),(153,4132561619849797025836),(154,572024229798387759),(155,277332120254960645426268094510),(156,1121499673254854708),(157,14094924830806597050415),(158,1121514518205628468),(159,139104395829405),(161,16711622708),(162,972895723387936791),(164,37480611401557445422866460),(165,93700015873130545694900277),(168,1040455223679312073),(169,563012082606768181),(172,1720444883153936415),(173,1134990677303173173),(174,153935184912409),(175,117658347577367),(179,463926292795432982),(180,77077507502624395243356350),(182,9187491968584946090036),(188,3800484190580187119652),(190,66524480446500),(193,1148554810553466932),(194,572023680511762457),(196,583993165567176474463332534719391970934788),(198,111232096440049602734235695),(199,11437458741348236705796),(200,631417430082859085714297127046),(201,1387177408666705940),(209,4259929638372809800673419578667973449609592876),(210,1711436585125773363),(211,123155839189022),(212,11544076420),(219,631425591254519229887051407456),(220,16912687228),(221,131948911960089),(222,169328817643540),(223,72842429756280166773104662),(226,38387305766268417840873500),(228,1134975283938893844),(231,216192575000985608),(233,1035894441460088885),(235,1008889885857587221),(238,1134975282328551476),(239,14093884498193834369118),(240,631425591254550755084443025438),(242,1697926884815781926),(244,140204713083037),(249,207265324654654),(251,11363685274753373151252),(252,113949449825943252292657183),(253,8892371098751414689993),(254,17614218290707897049534109230584676396),(255,4169401061504159260692),(257,9002839868169843277876),(258,76170812849647856730972222),(259,93096586305253282469953589),(260,13909993573191468769342),(261,227055728549938),(262,4686035996356250951705),(266,767560304968328314635841404950),(269,15385156583352697634861),(270,1148550411231879369),(271,85772107948053),(273,123159664394264),(274,224876772392985),(275,1085491219885859022),(283,207264854622270),(286,572024230469492798),(287,1819512526996881452),(289,119996218070684543582535684),(301,1657386792527863825),(304,1085491219953017033),(308,16913186940),(309,16912449560),(310,846777896022474804),(311,9002857885867223318580),(313,9002839868169239298100),(315,15100370974),(327,3911142137024307699737),(329,1004372544281583647),(338,572017632728301621),(339,1134975282260942871),(344,139646433239127),(347,571997288407490585),(348,170431214952470),(349,14093884496544566591535),(353,454911396019380244),(355,111234309995293603084910637),(356,1657386790648520749),(358,61150492008485436597378994601032286216),(359,138554572144737),(361,1008859097988505625),(366,9408979020801566326836),(367,139100905775156),(368,1603336999258325045),(369,1085491220154343625),(377,139102583464033),(383,572025880273731615),(386,1603338098971320373),(387,16712114228),(394,56631627259924),(395,3911083585281550499844),(402,16980549684),(405,1148536666665394383),(406,17114832948),(408,193528073035870),(413,53332085735449),(420,8389394462),(422,1387137825644093485),(423,841829452885139250918633553924),(436,1116978479696379925),(440,767561211662715545255193911321),(442,115464517409335317105287176),(445,1603340847884836937),(446,255045269985471699175778598934),(450,37782842924017844161134596),(452,136349710483553),(457,15053020595190753755202),(460,136904298913844),(469,1144050659156541560),(473,59152937974807478921969944492704645165),(475,1008892088639291413),(481,138553498763388),(483,1844845557902167146504),(484,153933305774087),(489,138555176222816),(497,1603340848153247797),(504,963836846482563097),(508,9408979022448215990296),(511,9408947495607328972962),(512,8523395679382079217814),(520,519972560685190730473846523740230540312606),(523,1387137825643896837),(527,139102583488540),(539,14094708658023879139350),(542,136354542321692),(547,170427658002439),(550,1612356293946564646),(552,463918595274326038),(553,69824827244575),(573,123705258917912),(578,5152341173534668555024111376777366),(580,34156213174253781957345348),(581,69823657410009289765077124),(588,1333122119449739289),(603,131955757547617),(605,900805690938064921),(609,63477857651019558785384092990754291743),(616,2150173131189928875084353894891550),(618,900805697582047260),(647,66522399842326),(653,262474421858096359176795267092),(655,123709420413014),(656,1148550411634221218),(658,55530236583961),(660,1148550411634614491),(661,66525352632327),(680,567659611894114294978831787170373013356594),(701,1396185706023608345),(709,11363757328498918924313),(710,13503521126143398363182),(720,794711),(726,1085491220154351823),(731,1139547611097391305),(739,572017632392921147),(745,139104663568484),(766,1148555360443547833),(811,16980476092),(812,1333105625097601049),(816,31133566426180850846842905),(827,140203706269886),(833,1787965337157812228),(837,1842008532686258180),(840,314468809833471633322033012780),(842,170427859386390),(843,3547445),(845,563012082741321781),(861,3547417),(862,1333127614658977809),(863,123155772317792),(868,1116979577530286167),(869,37782842924017846845816876),(876,3547433),(879,1783483730447679532),(881,1819512527466643500),(882,1842030525603495980),(885,14942340130748496445506),(888,85772108537880),(891,2433305),(905,37480611392548597035008028),(906,3350845),(924,109961632555080),(927,1035913686403563541),(928,1878068121400131634),(929,14610298737421724516418),(932,37480611392548597034950684),(933,37480611401557445557133340),(937,16980402364),(943,3137879),(945,66522131365896),(947,66525352632340),(949,1657386790648389669),(951,572013784303312916),(955,6287861445940965769256792995545094),(956,66523675017224),(958,3514721),(966,3416421),(967,14056927951404959326309),(975,1148557009375518910),(980,61147003104704680988997221355635703874),(989,170432825565231),(990,3481969),(992,1148555359906750654),(993,1860053722890649650),(996,1878056574514593845),(1002,169331569164341),(1012,3416445),(1016,66524480446484),(1017,4686036006804967432286),(1019,66527366127638),(1027,66527231909908),(1037,153937466564625),(1088,1612345298226176073),(1095,1139477232956809269),(1106,56630687899673),(1111,314473646385412919117069566022),(1117,1823994134646661126),(1118,154487692648470),(1136,9076766467046702309459),(1142,15976492852219053121589),(1146,1612358493171146853),(1147,1860056472676524126),(1152,1720444883154198590),(1175,1333121018260406277),(1194,1261021641035636744),(1221,3383607),(1222,66527634972710),(1224,1261037034668236822),(1225,421971238626495623837598853285389619216388),(1228,14093884498193834369086),(1229,140203706269907),(1233,9408961008054606307512),(1234,170428463489046),(1237,3383679),(1239,1603336999258365988),(1244,138546787385374),(1247,572025880273862718),(1250,136347495694366),(1254,1103503968993730758),(1258,2548021),(1259,3416405),(1264,9076870067984168173734),(1277,262470492037476332793191841836),(1285,66524010545172),(1288,3416373),(1289,139104395829436),(1298,138548666441752),(1305,3383655),(1312,153933305790469),(1316,169328817643556),(1321,999917878962077875),(1322,1148557009711120606),(1327,8560262142083645120710),(1332,170428463489062),(1335,1333121018596032550),(1336,86321863573528),(1343,85772108308504),(1345,1603340847750348853),(1350,1603349094087557173),(1351,1333105625097617433),(1355,3514697),(1362,153933305790481),(1366,3547447),(1369,169328347742233),(1370,12101573072442572193860),(1371,108211995432745131888648241),(1378,10536878110),(1380,69822545387545),(1387,1396172513494687769),(1393,16979828845),(1397,1008885487810846729),(1398,14020088513050473570349),(1399,13577375657530682368048),(1404,26296571781038489540403204),(1407,14020097521898996146236),(1414,38388006967746293204910118),(1428,572025880273731646),(1436,1612349146651205670),(1446,1720444884831576111),(1448,85772108734599),(1451,77078097884006443725979810),(1454,14094708658023879139353),(1455,139104597016699),(1458,16912711777),(1461,1333099027826524196),(1462,3023129),(1463,1148557007630352543),(1464,139648446742625),(1466,138553900974177),(1468,140204712845471),(1473,170428463259667),(1475,1148557008100319422),(1476,1720444884026662943),(1481,1477236208484032537),(1489,10536337424),(1490,1396149972701011993),(1493,138552827191382),(1494,138555109081185),(1495,1783494179029631042),(1497,631423777755100336306609701014),(1498,307042983687519092713074475052),(1499,9408924972110828986569),(1501,1720545490481061935),(1509,195720251220004),(1515,14093884495994609451030),(1517,9408974517205159870566),(1524,66522131382280),(1526,9298163434072474353694),(1527,1837526928593633346),(1529,1603340847884836932),(1532,195719848370212),(1533,1477236208014245896),(1537,14094897809210108289103),(1538,14020088513049668231213),(1553,1603406268692201508),(1554,2576128491667288936085707345477676),(1556,463926291520061448),(1564,1720444885033402462),(1568,571978045477560328),(1577,12987985061900918005828),(1582,2271904729128194831414527776571396),(1584,262470492037476332792856092678),(1599,210015244501051),(1613,1396185707030241305),(1616,169331569106964),(1617,13577312605488510918735),(1618,13909417055807471452239),(1633,12618144951404268347417),(1635,1148550411231813822),(1639,9076870068535266394151),(1640,16980476061),(1654,1396149972902338585),(1664,170431215026229),(1671,162734633517064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755178 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xf0a047c49f0291 0x23c43d8b6f02ca 0x24c058893b00e6 0x1ce172801b0b52) (w 0x29bc14a8bcb00d5 0x1cc3ea819f100e 0x1f6c34b86d90146 0x3fc30b87d10f1a)) (q (w 0x6c509894280d7 0x23c21f8090811f 0x13a427282ab0022 0x65c5ab8a0b02fa) (w 0x1e34007806b03da 0x2c430686170fa2 0xb9400d85a90126 0x23e00a81dc80d7))) (q (q (w 0x16a404980b100d6 0x1ae24e82e50036 0x245c00a81051251 0x6c0498935008e) (w 0x6da023c92d0c2e 0x28648b809d8cba 0x1ac02386450002 0x173a035c2e50036)) (q (w 0x10541718543048a 0x3c5ab86110aea 0x18fc00886770b26 0x2c426e860d0cea) (w 0x6c66380010b52 0x1ae172806b0153 0x15f419c80dd1765 0x6cc0f98237050e)))) (q (q (q (w 0x2ae3ed8aad0c1a 0x2e1c0558bdb0ced 0x4fc24f885c8157 0x145f640b5929e) (w 0x197468080b50f3e 0x13a4008801b0b52 0x1e404a400589ca 0x540dc895b040a)) (q (w 0x2ac27684e9000a 0x1aec556801b008e 0x184c3ec877d0fb6 0xcc073883a800b) (w 0x127404e401590fa 0x1ac00d80050c8a 0x16c00c885c80f3 0x253c4a3803103a6))) (q (q (w 0x6c2d480a3001e 0x184c3ed8aad1a02 0x4841b080848033 0x266c489846103c2) (w 0x642c9808714aa 0x2ab430689a501ba 0x16a432e86130fb6 0x197404b40198036)) (q (w 0x6600080190676 0xffc2ba83310b95 0x1df4306800f003a 0x4400d86130fb2) (w 0x12c427484e50cde 0xbf400a40198032 0x1ac24e8018802b 0x340416e403180f2))))) (q (q (q (q (w 0xc400981b700b7 0x1e430987db155a 0x6c2d4800f0cba 0x6c2d480b100d6) (w 0x6400240318002 0x400d85a90162 0x6667680b6800b 0xcc0c78a411075)) (q (w 0x7b443e8019002a 0x664a3801d05fa 0x7429082fb002d 0x2a400c85930a52) (w 0x1f6c1048aad0d76 0x401880b10c2a 0x1ac00d85a9001e 0xc60198838803b))) (q (q (w 0x153449d8ab7128d 0xd34039406b8a96 0x185c3ed8697003a 0x1640f8814880e7) (w 0x1cc08287d5093e 0x1f6c34b801d049a 0x1ac04782e50c2e 0x1e3400e800505ca)) (q (w 0x185c3e78a330fa2 0x400d85a90162 0x24d4172805a80b3 0x3c02c892b008e) (w 0x185c3ed8aad0036 0x191424e80a0808f 0x11e00d8001008e 0x17c42768bb70129)))) (q (q (q (w 0x1e7c3e0867712b6 0x16a400280b105ca 0x400d80470b26 0x1f643be87db0d76) (w 0x11c00d810b0c2e 0x90c36f4005893a 0x14009891680b3 0x14542d4865d0002)) (q (w 0x6fa002c01b008e 0x13d432e826b054e 0x16a405880350146 0x4e00280010036) (w 0x76c2c98529002d 0x5c009894e802f 0x2c426e80350112 0x8c400d85a9001e))) (q (q (w 0x4e0028001003a 0x1040b482e50031 0x6c2d480b109ba 0x1aec55680050002) (w 0x5ec00240198fb6 0x119c3788012806b 0x2c430d83670032 0x14000801b0b52)) (q (w 0xb940544041806a 0x16a405880478412 0x1430d80010036 0x46400a80a880b7) (w 0x1bc02d873f040e 0x6423380350082 0x2c4009864506ce 0x1aec000801b0b52)))))) (q (q (q (q (q (w 0x1430d87db0d2e 0x2c402389088027 0x186c000801b0b52 0x2c410e8013000a) (w 0x14000801b0b52 0x137400b80888027 0x2c400e8231001e 0x14000801b0b52)) (q (w 0x4c444440058026 0x282c3a487f08027 0x282c0fa82be802b 0x5e38a801f0fe2) (w 0x54480804318c1 0x79200cc49d05e2 0x2e24178857d199e 0x6e3e789ab0982))) (q (q (w 0xafa00ec4c10985 0x7e1328267032e 0x36c02e80910f91 0x123c24e878d064e) (w 0x1440a68012806b 0x259c30d87d70f7a 0x158403b4013800a 0x201c54187d501fa)) (q (w 0x1b64556819f064e 0x1f443c687db0d2e 0x259c00989450c36 0x14424e80050886) (w 0x4e30d87d70f7a 0x6421f83e900c5 0x12745c48159002a 0xc5c2a840198936)))) (q (q (q (w 0xba46018d010086 0x26ac3e880150c66 0x9343ec877d0f9e 0x126c247849d01fe) (w 0x186c3ed8aad0f76 0x1eac0168bee802b 0x2a5c1fb8ab5002e 0x186c3eb87bd0fb2)) (q (w 0x207200bc49b093a 0x3cc00b888302c6 0x5407e843f05d2 0x5043dd80190886) (w 0x1f3c4d587d9152e 0xb630d87db155a 0x17442b080830d21 0xd41708a8301fa))) (q (q (w 0x640168327100e 0x110c02880130f76 0x1e343ed8aad0146 0x2a5c3e789ab0fa2) (w 0x186c3eb87bd0fb2 0x4e24d848f0282 0xb64b6888f1289 0x65c34581b100c1)) (q (w 0x126c247869117de 0x3f421f8c530083 0xd400c80150172 0x1f3c4d586d90fa2) (w 0x3fc3ec877d152e 0x186c3ed8aad0f76 0x16a40168065006b 0x14221849d0026))))) (q (q (q (q (w 0x186c3e8878d0146 0x144a240138282 0x564038014805b 0x33442ad8a83120d) (w 0x12744898015087e 0x186c3e8878d0146 0x1448a890b0282 0x2a3404140138026)) (q (w 0x3f41748041002e 0xd400c80b9087e 0x127c3dd885f002a 0x28c002844316e2) (w 0x1e343ed86d9155a 0x2a5c3e789ab0fa2 0x4c07f861b0fb2 0x99a009c0130e72))) (q (q (w 0x14a00ac2650e96 0x45a00bc22704c2 0x13f4014832b013e 0x119401580e509ba) (w 0x13f42d680168033 0x5e23284dd0032 0x6641c82b710f5 0xac29280d51075)) (q (w 0x127416988368053 0x135201ac0af02b6 0x640b28929093e 0x16a42db80af0052) (w 0x7fa00cc5a9006a 0x1dbc42e40298982 0x12440b403590b6 0x2bc0b2807f02ee)))) (q (q (q (w 0x182430e854106ce 0xb6432b855b0bfe 0x10601580c5006a 0x10e484876f120d) (w 0x1fc02180291745 0x156c02084690376 0x31401a82d90cae 0xa600c802b093e)) (q (w 0x20e401580f51075 0x209416c86570ab6 0x24a2014c029093e 0x75c015892b0ede) (w 0x31400a40298052 0x1bd424e801592b6 0x9345b2814111ee 0xd62bf82a505de))) (q (q (w 0x1be43de876f0f51 0x127400a849b018a 0xd425a84f7097a 0x28c12682a505de) (w 0x2dd42bf8b650282 0xad44fd40158056 0x289201ac1bd0326 0xda00ac2cf002a)) (q (w 0x24c4015892b0886 0xa400a883707a6 0x7a442d40158032 0x7a442e4019928a) (w 0x31400c831512a2 0x662ff802b093e 0x17fc00c83f9108d 0x127418a89428033))))))) (q (q (q (q (q (q (w 0x28940158b75018a 0x12a00ac0150032 0x5600a8837018a 0x210c56481651109) (w 0x54499849f10ca 0x264359815c8033 0x7a45bc85d3110a 0x314432801912d6)) (q (w 0x544218933093e 0x5600a8933175a 0x28443ff82bb0069 0xbc42678701155a) (w 0x66315820d1936 0x25a4014c4ab0879 0x5401bc00d006b 0x21a442f80188083))) (q (q (w 0x12ac24a84a710c6 0x5c403d80a3018a 0x3400386f1002e 0x540bd80150082) (w 0x1bc425584ba802f 0x5ec1b3800d000e 0x10400b85a9015e 0x24cc1c48007802a)) (q (w 0x1c07d800702fe 0x56007848a800f 0x452007c00f023d 0x275415c401780d2) (w 0x1061f380448033 0x10e07b80f10d05 0x14e41ca840514bd 0x6bc09d81cc808b)))) (q (q (q (w 0xec41d68488808f 0x330c3af81de8093 0x122025c429099a 0xc01a4049876a) (w 0x2eb449980071246 0xd600389230006 0x25a2028c2c90e25 0x229448a4053801a)) (q (w 0x1c0458baa80b7 0x3ec41e405d806a 0x18e07d883880c3 0x176255809300b9) (w 0x17400385a110ad 0x24c00c858a80bb 0xac495824d01de 0x174111891710b2))) (q (q (w 0xf4a00cc035000e 0x17627a8035001a 0x172032c0c71069 0x18a00cc0190956) (w 0x146a02ec0d90d36 0x219c10f806b8d36 0x215c07d8825083e 0xd4015885d000e)) (q (w 0x64431885f10a2 0x24c04589248033 0x2542039c035000e 0x1c040405b80b6) (w 0x1e62d0807780e6 0x1b2c6128347115d 0x1ee3158429094e 0x238c49681d700d5))))) (q (q (q (q (w 0x44403b80791256 0x1ae03980350056 0x1ac01a805d00e5 0x24c400384b680bb) (w 0x5ec00c405d80ba 0x16a4060401980ba 0x17600380350032 0x172035c947051d)) (q (w 0xac02e806b0b42 0x2bc02e88a5006a 0x17600c85a9006a 0x1e2c3c981b50311) (w 0x140405c80cd02f2 0x36c193819f060a 0xd403080d900c6 0x1c02e80650126))) (q (q (w 0xd400c85a9015e 0x124465286ea800f 0xabc2ae86e30942 0x3143b340198c56) (w 0x4c0034035800e 0x186006895a80bb 0x1a5c35d819300b1 0x18e006892480b3)) (q (w 0x2112032c1a504c9 0x144b6406b801a 0x152c2a783e280e7 0x21740b2887c80ef) (w 0x1fe002888880f3 0x192040c005126d 0x2f2032c2b503ee 0x28c00381b3131a)))) (q (q (q (w 0x21609680068107 0xd9c035805d106d 0xd441c4087806a 0x67c193804e8113) (w 0x1c30a87d10112 0x401a8835010e 0xab41324035800e 0x3449b404f849e)) (q (w 0x24e2039c073000a 0x21e00380c5100e 0x1c00680131209 0x1dc4c94013806a) (w 0x28c027899101c2 0x105c3e8878d155a 0x1aec1e4824d0d2e 0x1c50586170fb6))) (q (q (w 0x31fc470834e809f 0x85438980dd01c2 0xf24132804f1276 0x183c01a88071416) (w 0x1f444eb86bb06ae 0x2ab43dd87cf1356 0x185c3ed8697082e 0x21c062824d000e)) (q (w 0x201c01640138026 0x4c016c007018a 0x4c06280848027 0x1c06281c88027) (w 0xc1f840138026 0x4c13480070026 0x1c3c14a801e8027 0x154062849f01c6)))))) (q (q (q (q (q (w 0x93468087f7082e 0x28c3ed8697155a 0x7e00980070c2e 0x24b2027c00d1209) (w 0x20c039405580c2 0x4e009801f000e 0x19200fc00510d1 0x1f443f487db0d2e)) (q (w 0xec42b38bf280c3 0x1640e1837080cb 0x2acc13b8059955a 0x1f3c34b80ff009a) (w 0x185c05180610fb6 0x4c3158007018a 0x2aca026c007014e 0x18407f87bb00b2))) (q (q (w 0x1f6c34b8aad018a 0x6202cc0070c2e 0x1f6c36c8153031a 0x1fa457687d70f7a) (w 0x16200cc62b0fa2 0x13424e80a3125a 0x87a009c02d0026 0x1f6c34b8ca102f6)) (q (w 0x4c00388390c2a 0x2892016c013106e 0x136009802d0c8a 0x59441387530035) (w 0x20ec155860f0a72 0x127c41281051492 0x1f6c34b804d108a 0x20f441c819f0c2a)))) (q (q (q (w 0x210401680351066 0x4c41a8005108e 0x6e0038001000e 0x7201ac01314e1) (w 0x328410f803505e2 0x1a5c01680a3033e 0x26ac3e8878d0fb6 0x1442386150f9e)) (q (w 0x20e400980070036 0x41c0a540138026 0x86409b401b8026 0x18cc1568128803b) (w 0xa0c01d80f10eee 0x28c12682f1088e 0x18543ed8aad0fa2 0x40c013402d800e))) (q (q (w 0xbc443d402780ea 0x1f6c5568d0111da 0x1f3c51987d10f1a 0x292201ac0070c2a) (w 0x240d9819716d6 0x44401a895f00fe 0x1a5c36c84430026 0x1c00286150fb6)) (q (w 0xb40b9885c8013 0x2443e8951128e 0x2600380050026 0x2c084806d0029) (w 0x561ab860f08d6 0x21ec298819f1845 0x269434a82f10356 0xe0c242832301ba))))) (q (q (q (q (w 0x1f6c5568539008a 0xd5c30787d10f1a 0x142358015004e 0x1f200ac013000e) (w 0x15f406e81ab13c2 0xbc45c4843714d2 0xd5c30780130982 0x1440208090804f)) (q (w 0x127c07e82e90e26 0x21ec3ea8ca10032 0x1a5c22180a3004e 0x1f5c3de87cf1356) (w 0x1c43ed8aad0f76 0x1e34009807706ce 0x6600386150fa2 0xbc420084b10985))) (q (q (w 0x24a443c801b033e 0x28c00a80710032 0x1e343ed8aad06ce 0x18543e789ab0fa2) (w 0x260048013000e 0x24dc24f8173003d 0x1c00280130012 0x4c0b5801302fe)) (q (w 0x24d200ac05d0013 0x32200cc01302fe 0x24009804f111e 0x5400c8015000e) (w 0x133c0218bae8013 0x3fc17882ff134a 0x28c49b892d10f2 0x1c30a87db155a)))) (q (q (q (w 0x1400a800902fe 0xdd2004c013000e 0x1f6454b87cf1356 0x4c0b58008802b) (w 0x9a417980128013 0x24009808d0012 0x24009808d093a 0x400480070a3e)) (q (w 0x6b411f4007800e 0x1b92004c2870506 0x1bac00482e705da 0x44a004c0a30726) (w 0x176c1be40138266 0xd040d984510bb2 0x113432f82808033 0xcc41a401b8baa))) (q (q (w 0x1c1374027800e 0xd60038272805b 0x9b201dc0070285 0x1c1834041800e) (w 0x1360038324808b 0x80a027c00705bd 0x1c19d4051800e 0x176003813880b3)) (q (w 0x2be2030c0070279 0x1c061406d800e 0x1de003832c80eb 0x71203ec007012d) (w 0x1c1cc4083800e 0x21e003816c810b 0x2ca012c0070049 0x1c0194089800e)))))))) (q (q (q (q (q (q (q (w 0x22e00381828067 0x7e2003c0070061 0x10c0c740318526 0xba40418012811b) (w 0xa0412986ca8027 0x26fc2a68410811f 0xf3c00e857a8123 0x18ac33489bf0122)) (q (w 0xa1c0a28236803b 0x6cc00d89ab0cd2 0x1f3c51987db155a 0x24600688868037) (w 0x6c40d684cf18b9 0x2d745208bd71706 0x2ab407382f10af6 0x1f3c4d587db0d76))) (q (q (w 0x4c04740958c2e 0x54687804703de 0x2ab40378499007a 0x26ac51987db0db2) (w 0x6cc4c686170f9e 0x163402f87b48027 0x7bc047403d835a 0xf43bc81cb1776)) (q (w 0x1b6435d8aad137e 0x543e789ab0fb6 0x26fc2a6861700de 0x134409b8c38807b) (w 0x2d7a023c4a7092a 0x15ec0d3404f809e 0x20cc043891080bf 0x23e1e98968810f)))) (q (q (q (w 0x22ea04bc3eb15dd 0x1b8a04cc7670a56 0x2fa204ec239046a 0x1d0c318874104fa) (w 0x6641f98683062e 0x6c40d686e30ed6 0x27404b8659151e 0x1ef43ed86d90fa2)) (q (w 0x26403786150fae 0x2660708954812f 0x133c52081b10709 0xbfc073857b1706) (w 0x214421409d85e2 0x2860878922813f 0x211a040c0811265 0x5a053c843000a))) (q (q (w 0xda440f86bd0dee 0x39c088817b0302 0x7e287801e802f 0x1f44253821b13f5) (w 0x133c5d282530bb2 0x2f5c10c8b5d098e 0xbc43e789ab01ce 0x185c3ed8aad0af6)) (q (w 0x1640198a248153 0xbc402786688157 0x18643e789ab0982 0x1640198a71009a) (w 0x1640198a7f0156 0x24d40548ac4809b 0x238c4968033106e 0x24d402b804d1252))))) (q (q (q (q (w 0x2b5c04a404f809a 0x238c562805785e2 0x1f6c5568033106e 0x94c1d940ab8c32) (w 0xaec2c184c70bb2 0x2e94520818f024a 0x39c178818516ba 0x1e343ed86bb155a)) (q (w 0x18643e789ab0fa2 0x16ec0e0805e8167 0x24a41d6855f17f2 0x2d63c68033106e) (w 0x12bc3b682250ed1 0x14d427f820a816f 0xd5c02f81ab04f2 0x24ac3078033106e))) (q (q (w 0x17e519892911ea 0x16ac04b84ff0599 0x1bc5c980990b5e 0x15f402f89050a8e) (w 0x11fc63f86690cca 0x1f4405a80b70c62 0x1f6c36c86bb155a 0x1ef43ec8a971356)) (q (w 0x16a40a086450fae 0x28cc47a892b0c1e 0x20dc05586190f9e 0x24a4471892d0066) (w 0xe4c112874280bf 0x5bc5758762812f 0x26643c8033106e 0x1f6c55688e300ae)))) (q (q (q (w 0xcc41b83b70c32 0x2ac05980988157 0x238c027805f076e 0x24a40198837125a) (w 0x16448b404d809a 0x136026804f804e 0x13442180591265 0x2b8c512404d8066)) (q (w 0x3cc39a878d06f6 0x20ec0bb83271002 0xcc057802b1072 0xcc53f405f80b2) (w 0x17e02c804d00be 0x125c254833d1769 0x30a4330837b0336 0x238c49483270046))) (q (q (w 0x1bc0d98859125a 0x6cc6204023906e 0xac495816510f2 0xcc41b80af00de) (w 0x8a04cc05f009a 0x26401988590956 0xac02f892b015e 0x1842a04023809a)) (q (w 0x96304802b004a 0x8e4041405f8076 0x18ac0d9823d161a 0x15fc2ae878f15fe) (w 0x8c2d4805e80c3 0x16441a4023809a 0x184401180c7122e 0x1440d44023809a)))))) (q (q (q (q (q (w 0x12740498022809b 0x20e000802280a3 0xac4958167015d 0x88c07780831266) (w 0x8c02889290886 0x2ce413c89988107 0x10a451989ab0f86 0x15fc28080930c56)) (q (w 0x4499802b1256 0x20c02889290046 0x1edc163807a8133 0x171c09a80990f16) (w 0x18ac214892d11c6 0x24ac2bf85010126 0x8c00089330056 0x8e04180511252))) (q (q (w 0x21ea028c943001a 0x185c23181710062 0xc602880231232 0x239c0188013120d) (w 0x72009c00700a2 0x21ec1d4849505e2 0x5440fd81710022 0x4c49c88e709ea)) (q (w 0x1f6c55687cf1356 0x1c02880230c2e 0x252008c93f1232 0xbbc023401d91ce) (w 0x740378015007a 0x26ac0098011120e 0x8c27a86170f9e 0x1c028893b11ce)))) (q (q (q (w 0x4404289408023 0x4008c9190046 0x1c45280ae8027 0x250401589390022) (w 0x844d740118026 0xa0c28c804317f6 0x68c3a182530502 0x26fc28080650436)) (q (w 0xbc459484c7099e 0x1f443c687db155a 0x2a5c3e789ab1466 0x20ea009c6150fb2) (w 0x8c231803f0036 0x2d34497808c802b 0x4dc3a181d1035a 0x20ca00dc2f10022))) (q (q (w 0x15f400d80150026 0x26fc25884cf098e 0x20f405182f105fe 0x1f6c36c8aad0c56) (w 0x129c30a87cf1356 0xcc011806b1082 0x8c23d8011004e 0xcc04f40138066)) (q (w 0x4e01180270026 0x1f6c55680a300ad 0x5c404840158c2a 0x560118013002a) (w 0x28c0c2854d0151 0x8c27a83488037 0x4400980150036 0x4c006808e8027))))) (q (q (q (q (w 0x8a00ac02309ea 0x21400980150052 0x5ec01140138046 0x215c25580148037) (w 0x2092009c0130036 0xcc41e40158066 0x860008012803b 0x5c401086c90025)) (q (w 0x13401a40218046 0xd645e811a8063 0x6844eb806d0149 0x59c0bc87990956) (w 0x4bc043803d9102 0x8c06c81b30126 0x8430880130022 0x92c02e403f8146))) (q (q (w 0x1cfc03c808908a6 0x2294161809b015a 0x2bc00881110056 0x4601f80130042) (w 0x9aa009c00d1285 0x26e2010c023001a 0x28c010800d0166 0x13d4009801100aa)) (q (w 0x17c029400d8046 0x4403185a9001a 0x274017400d8046 0x18643ed86bb155a) (w 0x8c003893b001a 0x6c00a40138146 0x4c051801d0256 0x56008800d0c32)))) (q (q (q (w 0x1aec2538495012d 0x18ac2ae8ca50fb6 0x54008800d0c32 0x9da009c0130146) (w 0x54009854d030a 0x328c0fe40138046 0x28cc60287b7095a 0x1843c78b0d08fe)) (q (w 0x6cc3f988f5026a 0x8c27a857f047a 0x56008855d0c56 0x4c01180850051) (w 0x540504021801a 0x237c48c891d0026 0x4006c00d0042 0x56049800c8027))) (q (q (w 0x8c32e81710755 0x4e009800d0886 0xba460280491849 0x140409a878f161a) (w 0x15fc0d987f3047a 0x1c00e80d90aba 0x5431580a3001a 0x212200ec0130022)) (q (w 0x34008885d0096 0xac00e801b0956 0x8c0b880150026 0x162008c0d1001b) (w 0xcc4234013914a 0x4c4a84015801a 0x20ca009c00d126e 0x164040401b8066))))))) (q (q (q (q (q (w 0x2db412d401d801a 0x28c01e40219036 0x39c00f40238366 0x740b8807f02f6) (w 0x16a405780a70002 0x7e019800d06ce 0x29c491821d0039 0x16a4057801f12d6)) (q (w 0xa6006803306ce 0x5ec499402f8b42 0x16a4057801f005e 0x110c04980bb06ce) (w 0xd9c2d480af0052 0x1cc0bd8010803f 0x4053801d00b2 0x6019800d12d6))) (q (q (w 0x1405380cb0039 0x46019800d0002 0x7c03880171389 0x13d40d980a706ce) (w 0x3400080050022 0x5ec00840178066 0x2d442fe8030803b 0x273452985f30016)) (q (w 0x5ec1ab81710322 0x182c23184dd00ce 0x262c004400b8066 0x132c262819b094e) (w 0x2a9401a81cf0d62 0x2607780690476 0x14c005801d0175 0x1400b894d0022)))) (q (q (q (w 0x21449b400b8002 0x3400a892700b2 0x268c012804e802f 0xec022801f002e) (w 0x34158801d8016 0x24dc0bd80d0804b 0x3400e8093004a 0x110c5128222804b)) (q (w 0x944d1801d0006 0xcc005803b008a 0x268c069801c8007 0x2c01d8045004a) (w 0x24b400488148053 0x7c03880290b42 0x268c00e809306ce 0x2c01d8045004a))) (q (q (w 0x8403840098006 0xc00e8367003e 0xa42ae8ac51746 0x7c03881770012) (w 0x35c00e809306ce 0xec02280251346 0x20da001c01d0016 0xcc00a8077144a)) (q (w 0x16401580388013 0xc48a89370026 0xf1a005c00d0012 0xb407380ad0496) (w 0xec0448ac50082 0xc9c61481950366 0x16a4057806f1256 0x24a401580750a82))))) (q (q (q (w 0x22c23b844300b2 0xc0058011008a 0x23c35f80330012 0x11dc007844300b2) (w 0xec03a808b0a82 0x14008802b008a 0xcc00180090016 0x21401180268013)) (q (w 0x1f4053801b01b2 0xcc0048003000e 0xdc0044007801a 0x5a000c001000a) (w 0xac003800300b6 0x2172002c00d0002 0x2c40bd80190136 0x57c2a085a9015e))) (q (w 0x214002817100ea 0x2400380010056 0x6 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  intro h20 h27 h28 h32 h42 h44 h46 h52 h58 h59 h64 h80 h96 h106 h114 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3895,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1106 85),Z2033,(R u121 Z2976 121)⟩,⟨⟨Z309,Z3976,Z309,Z309⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u46 (R u37 Z2281 37) 46),Z3319⟩,⟨⟨Z539,Z4102,Z539,Z539⟩,(R Z1605 u91 91),(R u57 Z2490 57),Z3574⟩,⟨(R u96 (R u80 Z823 80) 96),Z1866,Z2812,Z3764⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3916,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1156 85),Z2057,(R Z3101 u128 128)⟩,⟨⟨(R u65 Z434 65),(R Z4001 u114 114),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1481 85),(R u46 Z2343 46),Z3375⟩,⟨⟨(R u80 Z609 80),Z4129,(R u80 Z609 80),(R u80 Z609 80)⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2619 u52 52) u59 59),Z3632⟩,⟨(R u20 Z899 20),(R u101 Z1896 101),Z2850,Z3792⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3936,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u96 Z1217 96),(R (R (R u42 Z2141 42) u44 44) u58 58),(R u121 Z3144 121)⟩,⟨⟨Z473,Z4036,Z473,Z473⟩,(R Z1526 u32 32),Z2392,Z3449⟩,⟨⟨Z671,(R Z4145 u114 114),Z671,Z671⟩,Z1773,(R (R Z2696 u84 84) u114 114),Z3663⟩,⟨(R u20 Z990 20),Z1958,Z2891,Z3832⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3956,(R u20 Z151 20),(R u20 Z151 20)⟩,Z1305,Z2222,Z3227⟩,⟨⟨(R u27 Z515 27),Z4084,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1546,Z2416,Z3522⟩,⟨⟨(R u80 Z804 80),Z4161,(R u80 Z804 80),(R u80 Z804 80)⟩,Z1811,Z2766,Z3721⟩,⟨(R u85 Z1065 85),(R u101 Z1998 101),(R u121 Z2931 121),Z3870⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3899,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1111 85),Z2045,(R u121 Z3028 121)⟩,⟨⟨Z346,Z3980,Z346,Z346⟩,(R (R u27 Z1367 27) u59 59),(R u101 Z2320 101),Z3325⟩,⟨⟨Z547,Z4107,Z547,Z547⟩,(R u96 (R u80 Z1644 80) 96),Z2560,Z3579⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1873 37),Z2824,Z3774⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3920,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1168 85),(R u57 (R u42 Z2067 42) 57),Z3105⟩,⟨⟨(R u65 Z450 65),Z4005,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1496,(R u46 (R u42 Z2347 42) 46),Z3399⟩,⟨⟨Z621,(R Z4133 u114 114),Z621,Z621⟩,(R u42 Z1727 42),Z2639,Z3641⟩,⟨(R (R Z932 u84 84) u114 114),Z1905,Z2859,Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3940,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1231 u84 84),(R (R Z2193 u44 44) u59 59),Z3167⟩,⟨⟨(R u42 Z477 42),Z4041,(R u42 Z477 42),(R u42 Z477 42)⟩,Z1532,Z2399,Z3491⟩,⟨⟨(R u80 Z700 80),Z4149,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1785,Z2700,Z3670⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u37 Z1969 37),(R Z2907 u128 128),Z3840⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3960,(R u20 Z158 20),(R u20 Z158 20)⟩,(R Z1313 u58 58),Z2257,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z519,(R Z4088 u114 114),Z519,Z519⟩,(R u27 Z1566 27),Z2425,Z3540⟩,⟨⟨(R u80 Z808 80),Z4165,(R u80 Z808 80),(R u80 Z808 80)⟩,Z1822,Z2771,Z3745⟩,⟨(R u85 Z1073 85),Z2016,(R u121 Z2935 121),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3906,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1131 21),Z2049,Z3052⟩,⟨⟨(R Z375 u16 16),Z3991,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u96 Z1439 96),(R u46 Z2332 46),Z3333⟩,⟨⟨Z565,Z4111,Z565,Z565⟩,Z1659,(R Z2566 u58 58),Z3601⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1885 37),Z2832,Z3780⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3927,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1182,(R u57 Z2080 57),(R u57 Z3117 57)⟩,⟨⟨Z462,Z4009,Z462,Z462⟩,Z1510,Z2382,Z3432⟩,⟨⟨Z647,Z4137,Z647,Z647⟩,Z1735,Z2644,Z3651⟩,⟨(R u27 (R u20 Z944 20) 27),(R u46 (R u37 Z1910 37) 46),Z2875,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3947,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1245 57),Z2198,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z488,Z4045,Z488,Z488⟩,(R u96 Z1538 96),Z2404,Z3509⟩,⟨⟨(R Z747 u16 16),Z4153,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1796,(R u37 (R u21 Z2720 21) 37),Z3707⟩,⟨(R u21 Z1044 21),(R u37 Z1973 37),(R u57 Z2923 57),Z3859⟩⟩,⟨⟨⟨Z163,Z3967,Z163,Z163⟩,Z1337,Z2267,(R Z3258 u128 128)⟩,⟨⟨(R u27 Z524 27),Z4093,(R u27 Z524 27),(R u27 Z524 27)⟩,(R u27 Z1572 27),Z2432,Z3547⟩,⟨(R u96 (R u80 Z813 80) 96),(R Z1841 u52 52),Z2793,Z3756⟩,⟨(R u21 Z1078 21),Z2022,(R u121 Z2939 121),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3911,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1142 21),Z2053,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u1 Z414 1),Z3997,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1456 21),(R u46 Z2339 46),Z3341⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4125 u114 114),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u37 (R u1 Z1678 1) 37),Z2613,Z3610⟩,⟨(R u20 Z895 20),(R u101 Z1891 101),Z2840,Z3786⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3932 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u20 Z1195 20),(R u46 (R u42 Z2122 42) 46),(R u121 Z3132 121)⟩,⟨⟨(R u42 Z469 42),Z4013,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1520,Z2388,Z3437⟩,⟨⟨(R Z666 u69 69),(R Z4141 u114 114),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1765,Z2679,Z3656⟩,⟨(R u27 Z956 27),(R u101 Z1932 101),(R (R Z2884 u52 52) u64 64),Z3827⟩⟩,⟨⟨⟨Z141,Z3952,Z141,Z141⟩,(R u121 Z1271 121),Z2218,(R Z3209 u110 110)⟩,⟨⟨Z502,Z4049,Z502,Z502⟩,(R u96 Z1542 96),Z2412,Z3515⟩,⟨⟨(R u80 Z755 80),Z4157,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1800,(R u101 (R u85 Z2746 85) 101),Z3715⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1986 101),(R u57 Z2927 57),Z3863⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3972,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u27 Z1352 27),(R Z2273 u106 106),(R Z3262 u128 128)⟩,⟨⟨Z530,Z4098,Z530,Z530⟩,(R u96 Z1587 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3568⟩,⟨(R u80 Z818 80),Z1845,(R Z2802 u114 114),Z3760⟩,⟨(R u21 Z1084 21),Z2029,(R u121 Z2943 121),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3896,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1107 85),Z2042,(R u121 Z2979 121)⟩,⟨⟨(R Z326 u5 5),Z3977,(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u46 (R u37 Z2284 37) 46),Z3321⟩,⟨⟨Z542,Z4104,Z542,Z542⟩,(R u96 (R u80 Z1638 80) 96),Z2511,Z3575⟩,⟨Z830,Z1868,Z2814,Z3765⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3917,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1159 85),Z2059,Z3102⟩,⟨⟨(R u65 Z437 65),(R Z4002 u114 114),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1487 85),(R u46 Z2344 46),Z3384⟩,⟨⟨Z615,Z4130,Z615,Z615⟩,Z1712,Z2626,Z3635⟩,⟨Z903,(R u101 Z1898 101),Z2853,Z3810⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3937,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u96 Z1222 96),Z2170,Z3155⟩,⟨⟨(R u42 Z474 42),Z4037,(R u42 Z474 42),(R u42 Z474 42)⟩,(R u96 Z1527 96),Z2394,Z3465⟩,⟨⟨(R u46 Z681 46),(R Z4146 u114 114),(R u46 Z681 46),(R u46 Z681 46)⟩,Z1774,(R (R Z2697 u84 84) u114 114),Z3665⟩,⟨(R u20 Z992 20),(R u37 Z1959 37),Z2892,Z3833⟩⟩,⟨⟨⟨Z152,Z3957,Z152,Z152⟩,(R (R Z1310 u28 28) u58 58),Z2254,Z3231⟩,⟨⟨Z516,Z4085,Z516,Z516⟩,Z1551,Z2418,Z3524⟩,⟨⟨(R u80 Z805 80),Z4162,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1813,Z2767,Z3722⟩,⟨(R u85 Z1066 85),(R u101 Z2000 101),(R u121 Z2932 121),Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3901,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1112 85),Z2046,(R u121 Z3036 121)⟩,⟨⟨(R Z348 u69 69),Z3983,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u96 Z1432 96),(R u101 Z2322 101),Z3327⟩,⟨⟨Z551,Z4108,Z551,Z551⟩,(R u96 (R u80 Z1646 80) 96),(R (R Z2562 u52 52) u58 58),Z3589⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1875 37),Z2826,Z3775⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3921,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1170 85),(R u57 (R u42 Z2070 42) 57),(R u57 Z3106 57)⟩,⟨⟨Z455,Z4006,Z455,Z455⟩,Z1500,(R u46 (R u42 Z2348 42) 46),Z3408⟩,⟨⟨Z622,Z4134,Z622,Z622⟩,Z1728,Z2641,Z3644⟩,⟨Z936,(R u37 Z1906 37),Z2862,Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3941,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1235,(R (R Z2194 u44 44) u59 59),(R u46 Z3168 46)⟩,⟨⟨(R u42 Z478 42),(R Z4042 u114 114),(R u42 Z478 42),(R u42 Z478 42)⟩,Z1533,Z2400,Z3495⟩,⟨⟨(R Z722 u110 110),Z4150,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1787,(R u37 (R u21 Z2710 21) 37),Z3680⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u37 Z1970 37),(R Z2909 u128 128),Z3841⟩⟩,⟨⟨⟨Z159,Z3961,Z159,Z159⟩,(R (R Z1314 u28 28) u58 58),Z2258,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u27 Z520 27),Z4089,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1569,Z2426,Z3543⟩,⟨⟨(R u96 (R u80 Z809 80) 96),Z4166,(R u96 (R u80 Z809 80) 96),(R u96 (R u80 Z809 80) 96)⟩,Z1825,Z2776,Z3746⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2017,(R u121 Z2936 121),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1133 21),Z2050,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z377 u16 16),Z3992,(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R Z1444 u84 84) u91 91),(R u46 Z2333 46),Z3335⟩,⟨⟨Z567,Z4112,Z567,Z567⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2567 u52 52) u58 58),Z3602⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R Z1888 u5 5) 37),Z2837,Z3782⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3928,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u20 Z1188 20),(R u121 Z2102 121),(R u57 Z3118 57)⟩,⟨⟨(R u42 Z463 42),Z4010,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1517,Z2383,Z3433⟩,⟨⟨Z648,Z4138,Z648,Z648⟩,Z1751,Z2645,Z3652⟩,⟨(R u27 (R u20 Z945 20) 27),(R u37 Z1911 37),(R (R Z2880 u52 52) u64 64),Z3824⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3948,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2201,(R Z3206 u128 128)⟩,⟨⟨Z491,Z4046,Z491,Z491⟩,(R u96 Z1539 96),Z2406,Z3510⟩,⟨⟨(R Z749 u16 16),Z4154,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1797,(R u101 (R u85 Z2736 85) 101),Z3708⟩,⟨(R u21 Z1046 21),(R u37 Z1974 37),(R u57 Z2924 57),Z3860⟩⟩,⟨⟨⟨Z176,Z3968,Z176,Z176⟩,Z1338,Z2268,(R Z3259 u128 128)⟩,⟨⟨Z525,Z4095,Z525,Z525⟩,(R Z1577 u32 32),Z2434,Z3548⟩,⟨(R u96 (R u80 Z815 80) 96),(R (R Z1842 u44 44) u52 52),Z2794,Z3757⟩,⟨(R u21 Z1080 21),Z2023,(R u121 Z2940 121),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3913,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1143 21),Z2054,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z417 1),Z3998,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1462 21),(R u46 (R u42 Z2340 42) 46),Z3351⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4126,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2615 u52 52) u59 59),Z3612⟩,⟨(R u20 Z896 20),(R u101 Z1892 101),Z2841,Z3787⟩⟩,⟨⟨⟨Z87,Z3933,Z87,Z87⟩,(R u20 Z1201 20),(R u46 (R u42 Z2124 42) 46),(R u121 Z3137 121)⟩,⟨⟨Z470,Z4014,Z470,Z470⟩,(R Z1521 u32 32),Z2389,Z3439⟩,⟨⟨(R Z668 u69 69),(R Z4142 u114 114),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1770,Z2681,Z3658⟩,⟨(R (R Z983 u84 84) u91 91),(R u101 Z1934 101),(R (R Z2885 u52 52) u64 64),Z3828⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z3953 u114 114),(R u20 Z147 20),(R u20 Z147 20)⟩,(R Z1282 u91 91),Z2219,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R Z507 u106 106),Z4079,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1543,Z2413,Z3517⟩,⟨⟨(R u80 Z756 80),Z4158,(R u80 Z756 80),(R u80 Z756 80)⟩,Z1801,Z2753,Z3716⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),(R u57 Z2928 57),Z3864⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z3973 u114 114),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u27 Z1353 27),Z2274,Z3263⟩,⟨⟨(R u27 Z531 27),Z4099,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u96 Z1588 96),(R u80 Z2468 80),Z3569⟩,⟨(R u96 (R u80 Z819 80) 96),Z1851,(R Z2804 u114 114),Z3761⟩,⟨(R u21 Z1085 21),Z2030,(R u121 Z2944 121),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3897,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1108 85),Z2043,(R u121 Z3026 121)⟩,⟨⟨Z335,Z3978,Z335,Z335⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u101 Z2313 101),Z3322⟩,⟨⟨Z543,Z4105,Z543,Z543⟩,(R u96 (R u80 Z1640 80) 96),Z2547,Z3577⟩,⟨(R u21 (R u1 Z836 1) 21),Z1869,Z2815,Z3769⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3918,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1166 85),Z2060,(R Z3103 u128 128)⟩,⟨⟨(R u65 Z443 65),Z4003,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1490 85),(R u46 Z2345 46),Z3385⟩,⟨⟨Z618,Z4131,Z618,Z618⟩,(R u42 Z1723 42),Z2630,Z3637⟩,⟨Z908,(R u101 Z1901 101),Z2855,Z3811⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3938,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1223 96),Z2188,Z3158⟩,⟨⟨(R u42 Z475 42),Z4038,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u96 Z1529 96),Z2395,Z3467⟩,⟨⟨(R u46 Z689 46),(R Z4147 u114 114),(R u46 Z689 46),(R u46 Z689 46)⟩,Z1775,(R Z2698 u84 84),Z3666⟩,⟨(R u20 Z995 20),(R u37 Z1960 37),Z2897,Z3835⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3958,(R u20 Z155 20),(R u20 Z155 20)⟩,(R (R Z1311 u28 28) u58 58),Z2255,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z517,Z4086,Z517,Z517⟩,Z1553,Z2420,Z3525⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z4163,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,Z1814,Z2768,Z3724⟩,⟨(R u85 Z1068 85),Z2009,(R u121 Z2933 121),Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3904,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1129,Z2047,(R u121 Z3037 121)⟩,⟨⟨(R Z350 u69 69),Z3984,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u96 Z1433 96),(R Z2325 u110 110),Z3328⟩,⟨⟨Z556,Z4109,Z556,Z556⟩,(R u96 (R u80 Z1649 80) 96),(R (R Z2563 u52 52) u58 58),Z3591⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1879 37),Z2829,Z3776⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3923,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1171 85),(R u57 (R u42 Z2074 42) 57),(R u57 Z3111 57)⟩,⟨⟨Z459,Z4007,Z459,Z459⟩,Z1506,(R u46 Z2349 46),Z3412⟩,⟨⟨(R Z640 u5 5),Z4135,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u42 Z1729 42),Z2642,Z3645⟩,⟨(R u27 (R u20 Z941 20) 27),(R u46 (R u37 Z1907 37) 46),Z2863,Z3820⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3942,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 (R u27 Z1239 27) 57),(R (R Z2195 u44 44) u59 59),(R u46 Z3178 46)⟩,⟨⟨(R u42 Z479 42),Z4043,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1536,Z2401,Z3496⟩,⟨⟨Z724,Z4151,Z724,Z724⟩,Z1788,(R u37 (R u21 Z2716 21) 37),Z3689⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R u37 Z1971 37),(R Z2910 u128 128),Z3854⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3962,(R u20 Z160 20),(R u20 Z160 20)⟩,Z1335,Z2259,(R Z3237 u59 59)⟩,⟨⟨Z521,Z4090,Z521,Z521⟩,(R u27 Z1570 27),Z2427,Z3545⟩,⟨⟨(R u80 Z810 80),Z4167,(R u80 Z810 80),(R u80 Z810 80)⟩,(R (R Z1839 u44 44) u52 52),Z2777,Z3749⟩,⟨Z1076,Z2019,(R u121 Z2937 121),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3909,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1140 21),Z2051,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z402,Z3993,Z402,Z402⟩,(R u21 Z1449 21),(R u46 (R u42 Z2335 42) 46),Z3337⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4113,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u37 (R u1 Z1672 1) 37),Z2594,Z3604⟩,⟨Z883,(R u101 Z1889 101),Z2838,Z3783⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3930,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u20 Z1189 20),(R u121 Z2106 121),(R u57 Z3124 57)⟩,⟨⟨Z465,Z4011,Z465,Z465⟩,Z1518,Z2385,Z3434⟩,⟨⟨Z651,Z4139,Z651,Z651⟩,(R (R Z1762 u106 106) u114 114),Z2646,Z3653⟩,⟨(R u20 Z946 20),(R u46 (R u37 Z1913 37) 46),(R (R Z2881 u52 52) u64 64),Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3949,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2205,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z497,Z4047,Z497,Z497⟩,(R u96 Z1540 96),Z2409,Z3512⟩,⟨⟨(R u80 Z751 80),Z4155,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1798,(R u101 (R u85 Z2742 85) 101),Z3712⟩,⟨(R u21 Z1049 21),Z1983,(R u57 Z2925 57),Z3861⟩⟩,⟨⟨⟨Z182,Z3969,Z182,Z182⟩,Z1339,Z2269,(R Z3260 u128 128)⟩,⟨⟨(R u27 Z528 27),Z4096,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u96 Z1582 96),Z2435,Z3563⟩,⟨(R u80 Z816 80),(R (R Z1843 u44 44) u52 52),Z2795,Z3758⟩,⟨(R u21 Z1081 21),Z2025,(R u121 Z2941 121),Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3914,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1144 21),Z2055,(R Z3099 u128 128)⟩,⟨⟨(R u1 Z420 1),Z3999,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1470,(R u46 (R u42 Z2341 42) 46),Z3352⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4127,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2616 u52 52) u59 59),Z3613⟩,⟨(R u20 Z897 20),(R u101 Z1894 101),Z2842,Z3789⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3934,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1206 u32 32),(R u42 Z2126 42),(R u121 Z3138 121)⟩,⟨⟨Z471,Z4015,Z471,Z471⟩,(R Z1523 u32 32),Z2390,Z3441⟩,⟨⟨(R Z669 u69 69),(R Z4143 u114 114),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1771,Z2690,Z3660⟩,⟨(R (R Z984 u84 84) u91 91),(R u101 Z1937 101),Z2886,Z3829⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3954,(R u20 Z149 20),(R u20 Z149 20)⟩,Z1288,Z2220,Z3211⟩,⟨⟨Z512,Z4080,Z512,Z512⟩,Z1544,Z2414,Z3519⟩,⟨⟨Z764,Z4159,Z764,Z764⟩,Z1808,Z2764,Z3718⟩,⟨(R u85 Z1062 85),(R u101 Z1995 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3866⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3974,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u27 Z1355 27),(R Z2275 u106 106),Z3317⟩,⟨⟨(R u27 Z532 27),Z4100,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u96 Z1589 96),(R (R Z2482 u110 110) u128 128),Z3570⟩,⟨(R u96 (R u80 Z820 80) 96),Z1852,Z2806,Z3762⟩,⟨Z1102,Z2031,(R u121 Z2945 121),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3898,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1109 85),Z2044,(R u121 Z3027 121)⟩,⟨⟨Z336,Z3979,Z336,Z336⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u101 Z2317 101),Z3323⟩,⟨⟨Z545,(R Z4106 u114 114),Z545,Z545⟩,(R u96 Z1643 96),Z2551,Z3578⟩,⟨(R u21 (R u1 Z842 1) 21),Z1870,Z2823,Z3773⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3919,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1167 85),Z2064,(R Z3104 u128 128)⟩,⟨⟨(R u65 Z449 65),Z4004,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1493 85),(R u46 (R u42 Z2346 42) 46),Z3390⟩,⟨⟨Z619,Z4132,Z619,Z619⟩,(R u42 Z1726 42),Z2636,Z3639⟩,⟨Z926,(R u101 (R Z1904 u69 69) 101),Z2856,Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3939,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1228 96),(R (R Z2191 u44 44) u59 59),(R u46 Z3166 46)⟩,⟨⟨Z476,Z4040,Z476,Z476⟩,(R u96 Z1530 96),Z2398,Z3489⟩,⟨⟨(R u80 Z698 80),Z4148,(R u80 Z698 80),(R u80 Z698 80)⟩,Z1782,(R (R Z2699 u84 84) u114 114),Z3668⟩,⟨(R u20 Z1001 20),(R u37 Z1961 37),(R Z2906 u128 128),Z3837⟩⟩,⟨⟨⟨Z156,Z3959,Z156,Z156⟩,(R (R Z1312 u28 28) u58 58),Z2256,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u27 Z518 27),(R Z4087 u114 114),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u27 Z1565 27),Z2421,Z3531⟩,⟨⟨(R u80 Z807 80),Z4164,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1818,Z2770,Z3742⟩,⟨(R u85 Z1069 85),Z2011,(R u121 Z2934 121),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3905,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1130 21),Z2048,(R u121 Z3039 121)⟩,⟨⟨Z353,Z3989,Z353,Z353⟩,Z1436,(R u46 (R u42 Z2330 42) 46),Z3331⟩,⟨⟨(R Z559 u91 91),Z4110,(R Z559 u91 91),(R Z559 u91 91)⟩,(R (R u96 Z1654 96) u128 128),(R (R Z2565 u52 52) u58 58),Z3598⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1880 37),Z2830,Z3778⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3926,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1180,(R u57 Z2076 57),(R u57 Z3112 57)⟩,⟨⟨Z460,Z4008,Z460,Z460⟩,Z1507,(R u46 Z2353 46),Z3427⟩,⟨⟨Z645,Z4136,Z645,Z645⟩,(R u42 Z1732 42),Z2643,Z3649⟩,⟨(R u20 Z943 20),(R u37 Z1908 37),Z2869,Z3821⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3944,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u57 Z1242 57),(R Z2196 u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z480,Z4044,Z480,Z480⟩,(R u96 Z1537 96),Z2402,Z3508⟩,⟨⟨Z743,Z4152,Z743,Z743⟩,Z1791,(R u37 (R u21 Z2719 21) 37),Z3696⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R u37 Z1972 37),(R Z2911 u128 128),Z3858⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3964,(R u20 Z161 20),(R u20 Z161 20)⟩,Z1336,Z2266,Z3257⟩,⟨⟨(R u27 Z522 27),Z4092,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u27 Z1571 27),Z2430,Z3546⟩,⟨(R u96 (R u80 Z811 80) 96),(R Z1840 u44 44),Z2778,Z3752⟩,⟨(R u21 Z1077 21),Z2020,(R u121 Z2938 121),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3910 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1141 21),Z2052,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z408 1),Z3994,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1452 21),(R u46 (R u42 Z2336 42) 46),Z3339⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4124,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R u37 (R u1 Z1677 1) 37),Z2606,Z3608⟩,⟨(R u20 Z894 20),(R u101 Z1890 101),Z2839,Z3784⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3931,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u20 Z1194 20),(R u121 Z2109 121),Z3129⟩,⟨⟨(R u42 Z466 42),Z4012,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1519,Z2387,Z3436⟩,⟨⟨(R Z665 u69 69),Z4140,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1763 u106 106) u114 114),Z2678,Z3654⟩,⟨(R u27 Z954 27),(R u46 (R u37 Z1914 37) 46),(R Z2882 u52 52),Z3826⟩⟩,⟨⟨⟨Z139,Z3951,Z139,Z139⟩,(R u121 Z1268 121),Z2217,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z499,Z4048,Z499,Z499⟩,(R u96 Z1541 96),Z2411,Z3514⟩,⟨⟨(R u80 Z753 80),Z4156,(R u80 Z753 80),(R u80 Z753 80)⟩,Z1799,(R u101 (R u85 Z2745 85) 101),Z3713⟩,⟨(R u21 Z1050 21),(R u101 Z1985 101),(R u57 Z2926 57),Z3862⟩⟩,⟨⟨⟨Z185,Z3971,Z185,Z185⟩,Z1340,(R Z2271 u106 106),(R Z3261 u128 128)⟩,⟨⟨(R u27 Z529 27),Z4097,(R u27 Z529 27),(R u27 Z529 27)⟩,(R u96 Z1583 96),(R u46 Z2437 46),Z3564⟩,⟨(R u96 (R u80 Z817 80) 96),(R (R Z1844 u44 44) u52 52),Z2799,Z3759⟩,⟨(R u21 Z1083 21),Z2028,(R u121 Z2942 121),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3915,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1154,Z2056,(R Z3100 u128 128)⟩,⟨⟨Z429,Z4000,Z429,Z429⟩,(R u85 Z1475 85),(R u46 (R u42 Z2342 42) 46),Z3372⟩,⟨⟨(R u80 Z604 80),Z4128,(R u80 Z604 80),(R u80 Z604 80)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2618 u52 52) u59 59),Z3620⟩,⟨(R u20 Z898 20),(R u101 Z1895 101),Z2849,Z3791⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3935,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 Z1216 96),(R u46 (R u42 Z2135 42) 46),(R u121 Z3143 121)⟩,⟨⟨(R u42 Z472 42),Z4016,(R u42 Z472 42),(R u42 Z472 42)⟩,(R Z1524 u32 32),Z2391,Z3446⟩,⟨⟨(R Z670 u69 69),(R Z4144 u114 114),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1772,(R (R Z2695 u84 84) u114 114),Z3661⟩,⟨(R (R Z986 u84 84) u91 91),(R Z1957 u110 110),Z2889,Z3830⟩⟩,⟨⟨⟨Z150,Z3955,Z150,Z150⟩,Z1296,Z2221,Z3226⟩,⟨⟨Z513,Z4083,Z513,Z513⟩,Z1545,Z2415,Z3521⟩,⟨⟨Z776,Z4160,Z776,Z776⟩,Z1810,Z2765,Z3719⟩,⟨(R u85 Z1064 85),(R u101 Z1996 101),(R u121 Z2930 121),Z3868⟩⟩,⟨⟨⟨Z308,Z3975,Z308,Z308⟩,(R u27 Z1358 27),(R u46 (R u37 Z2278 37) 46),Z3318⟩,⟨⟨Z534,Z4101,Z534,Z534⟩,Z1599,Z2488,Z3572⟩,⟨(R u96 (R u80 Z822 80) 96),Z1865,Z2811,Z3763⟩,⟨(R u85 Z1103 85),Z2032,(R u121 Z2973 121),Z3886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
