import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (lf 7315234829) (lf 1925339) (lf 139104127590573)) (node (node (lf 1155085) (lf 16912769148) (lf 1155085) (lf 1155085)) (lf 12550840499) (lf 14295916691) (lf 114248139091603012690067514)) (node (node (lf 12282159239) (lf 14362894422) (lf 12282159239) (lf 12282159239)) (lf 103915996946589) (lf 68725987057741) (lf 3391773)) (node (node (lf 99517145063557) (lf 16913465468) (lf 99517145063557) (lf 99517145063557)) (lf 55530236715013) (lf 1013431976714764496) (lf 3178833))) (node (node (node (lf 9592613182895642705925) (lf 125353990062096) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 4228243495) (lf 13758931085) (lf 140203773452495)) (node (node (lf 13892722831) (lf 16644374568) (lf 13892722831) (lf 13892722831)) (lf 1396149973036711974) (lf 188022327394326) (lf 139105067049149)) (node (node (lf 14698111123) (lf 125357748158536) (lf 14698111123) (lf 14698111123)) (lf 69823216672815) (lf 139103322218653) (lf 3457321)) (node (lf 56628540137479) (lf 1630279) (lf 13134550210374361710628) (lf 3211615))) (node (node (node (lf 9597689991) (lf 126454307012636) (lf 9597689991) (lf 9597689991)) (lf 26941189333009) (lf 16040714439) (lf 2023651)) (node (node (lf 1269907) (lf 139650057355316) (lf 1269907) (lf 1269907)) (lf 12685107355) (lf 14564384969) (lf 1148555360443547838)) (node (node (lf 122056126677134) (lf 123159664394326) (lf 122056126677134) (lf 122056126677134)) (lf 140200551833775) (lf 69825364418639) (lf 3359031)) (node (lf 26940786663461) (lf 127008023044231) (lf 1108016365720846534) (lf 3539301))) (node (node (node (lf 9740205138888510980100) (lf 14227767331) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879686313) (lf 14027448521) (lf 17114783927)) (node (node (lf 47832446984211) (lf 109964048269376) (lf 47832446984211) (lf 47832446984211)) (lf 68723839311901) (lf 12765696389844770185242) (lf 3522821)) (node (node (lf 1368227) (lf 15301697636) (lf 1368227) (lf 1368227)) (lf 12953567420) (lf 17114587351) (lf 3178821)) (node (lf 10994736881380318609442) (lf 972891882211819716) (lf 1941739) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (lf 15906250925) (lf 6241787981) (lf 1957999)) (node (node (lf 86321394720901) (lf 100066832859176) (lf 86321394720901) (lf 86321394720901)) (lf 1482805) (lf 1744981) (lf 17114816731)) (node (node (lf 1237129) (lf 15302418532) (lf 1237129) (lf 1237129)) (lf 7084401006900703232156) (lf 51132995575837) (lf 3211553)) (node (lf 125906229436549) (lf 117111747322053) (lf 123709823844560) (lf 3473749))) (node (node (node (lf 13221568645) (lf 10469269532) (lf 13221568645) (lf 13221568645)) (lf 12819243183) (lf 8707854109071898083468) (lf 16040960209)) (node (node (lf 927837190414786694) (lf 105565196386356) (lf 927837190414786694) (lf 927837190414786694)) (lf 855784546461073558) (lf 8191327264458147414166) (lf 139104999932092)) (node (node (lf 51131384569883) (lf 16644636744) (lf 51131384569883) (lf 51131384569883)) (lf 12953575611) (lf 8265136760400524181660) (lf 3195179)) (node (lf 100617059377319) (lf 47833655336967) (lf 125909249589412) (lf 3440993))) (node (node (node (lf 11208351879) (lf 11274616867) (lf 11208351879) (lf 11208351879)) (lf 35737416605713) (lf 16040714383) (lf 2056403)) (node (node (lf 1286291) (lf 109963377180726) (lf 1286291) (lf 1286291)) (lf 9224227824150620029082) (lf 14564368585) (lf 3162371)) (node (node (lf 999903581216882830) (lf 15772336214) (lf 999903581216882830) (lf 999903581216882830)) (lf 1581121) (lf 15101321435) (lf 3506487)) (node (lf 10920940888539839889416) (lf 8486466157489704943750) (lf 1108016365720617126) (lf 3457383))) (node (node (node (lf 11342520455) (lf 15033172003) (lf 11342520455) (lf 11342520455)) (lf 106114751733905) (lf 123709085556937) (lf 16712122584)) (node (node (lf 1252047979033059334) (lf 125357211287616) (lf 1252047979033059334) (lf 1252047979033059334)) (lf 95509714830349899919622172) (lf 14967070875) (lf 3326217)) (node (node (lf 29140078370853) (lf 139653278580836) (lf 29140078370853) (lf 29140078370853)) (lf 565315) (lf 53332690051105) (lf 3342663)) (node (lf 1925293) (lf 972891882211819656) (lf 1941613) (lf 3539315)))) (node (node (node (node (lf 1597575) (lf 85771570872336) (lf 1597575) (lf 1597575)) (lf 12684992653) (lf 7315497029) (lf 13503516619794991923246)) (node (node (lf 112710479126669) (lf 109962437656616) (lf 112710479126669) (lf 112710479126669)) (lf 1387141674136125476) (lf 22817710148) (lf 68727732019293)) (node (node (lf 1269787) (lf 2031811) (lf 1269787) (lf 1269787)) (lf 9298023808193998979228) (lf 139103322218715) (lf 3309861)) (node (lf 1368103) (lf 117111478853765) (lf 15504023779) (lf 3408215))) (node (node (node (lf 1351813) (lf 100066027552796) (lf 1351813) (lf 1351813)) (lf 11745419407) (lf 6375989319) (lf 130857723101360)) (node (node (lf 936828446616682632) (lf 117659824472116) (lf 936828446616682632) (lf 936828446616682632)) (lf 1107989974220062870) (lf 9076798001593970114710) (lf 69826438225983)) (node (node (lf 10537361549) (lf 123159530176596) (lf 10537361549) (lf 10537361549)) (lf 140200686117047) (lf 9298167940976408625308) (lf 3326251)) (node (lf 127005875314855) (lf 98531217785703672605851654) (lf 57731273252903) (lf 3195235))) (node (node (node (lf 13356032135) (lf 12214255651) (lf 13356032135) (lf 13356032135)) (lf 106114751783081) (lf 53331750412305) (lf 1728691)) (node (node (lf 1286277) (lf 125356540198966) (lf 1286277) (lf 1286277)) (lf 68723839311931) (lf 16711950553) (lf 3252619)) (node (node (lf 53330676293649) (lf 125359358771296) (lf 53330676293649) (lf 53330676293649)) (lf 1441187619047702576) (lf 140202833862863) (lf 3277119)) (node (lf 792726454291169416) (lf 44535120453641) (lf 57731273269289) (lf 3342697))) (node (node (node (lf 92918464454789) (lf 15435874339) (lf 92918464454789) (lf 92918464454789)) (lf 7084346957107568115856) (lf 14027432081) (lf 2040024)) (node (node (lf 1237127) (lf 16644571200) (lf 1237127) (lf 1237127)) (lf 103916399665309) (lf 53332555817045) (lf 3490067)) (node (node (lf 55528088969221) (lf 138553901154406) (lf 55528088969221) (lf 55528088969221)) (lf 1630403) (lf 1585320401457348640) (lf 3457353)) (node (lf 1053944579064430754) (lf 1695949) (lf 13429788191944845393964) (lf 3219847)))) (node (node (node (node (lf 2483101701) (lf 109960827043856) (lf 2483101701) (lf 2483101701)) (lf 1433647) (lf 14832771277) (lf 16040911023)) (node (node (lf 918828891648401540) (lf 125355600674856) (lf 918828891648401540) (lf 918828891648401540)) (lf 1499191) (lf 1761367) (lf 1711436586065559612)) (node (node (lf 12550643867) (lf 17047249022) (lf 12550643867) (lf 12550643867)) (lf 35738356211759) (lf 123709890928845) (lf 3309863)) (node (lf 56628540153895) (lf 125908377182341) (lf 55531981545509) (lf 3539287))) (node (node (node (lf 1543577607) (lf 116558702215196) (lf 1543577607) (lf 1543577607)) (lf 16040452239) (lf 14966989007) (lf 1007667)) (node (node (lf 936845489248239752) (lf 12080472116) (lf 936845489248239752) (lf 936845489248239752)) (lf 8254890043) (lf 123709622509769) (lf 1720444884026638398)) (node (node (lf 990895282651873420) (lf 15772319828) (lf 990895282651873420) (lf 990895282651873420)) (lf 12819325111) (lf 53332690001999) (lf 3424565)) (node (lf 6715398561535624495238) (lf 118210990497927) (lf 13208364209916567371814) (lf 3391845))) (node (node (node (lf 22541129293829) (lf 1335363) (lf 22541129293829) (lf 22541129293829)) (lf 12953460911) (lf 53331750363153) (lf 16712130775)) (node (node (lf 1745029) (lf 16644489270) (lf 1745029) (lf 1745029)) (lf 35738221977629) (lf 6376104027) (lf 3416479)) (node (node (lf 319523) (lf 16644833376) (lf 319523) (lf 319523)) (lf 1441187618913386528) (lf 14967070935) (lf 3440961)) (node (lf 96768366002312) (lf 12101532530700077023240) (lf 893035) (lf 3342701))) (node (node (node (lf 13490069641) (lf 1925283) (lf 13490069641) (lf 13490069641)) (lf 3557187603) (lf 15101206673) (lf 8389615675)) (node (node (lf 14429642887) (lf 13423370312) (lf 14429642887) (lf 14429642887)) (lf 139101174472885) (lf 51133398294557) (lf 3326231)) (node (node (lf 88255274378863047984037892) (lf 16912449643) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 46734412161093) (lf 123710025212121) (lf 3244363)) (node (lf 4094009381) (lf 1695939) (lf 16980484301) (lf 3375485))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539325) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686309) (lf 1053962173398220994) (lf 130307497500845)) (node (node (lf 15944059559941) (lf 17046683683) (lf 15944059559941) (lf 15944059559941)) (lf 12550856883) (lf 14698602707) (lf 17114833147)) (node (node (lf 14429642887) (lf 15033172035) (lf 14429642887) (lf 14429642887)) (lf 139100905971885) (lf 53332555702301) (lf 3440925)) (node (node (lf 125906229469349) (lf 17047683198) (lf 125906229469349) (lf 125906229469349)) (lf 55531042086981) (lf 123709958095064) (lf 3375445))) (node (node (node (lf 9463472261) (lf 16644177936) (lf 9463472261) (lf 9463472261)) (lf 7449468967) (lf 15906611405) (lf 140203773452463)) (node (node (lf 11745222791) (lf 138549740404776) (lf 11745222791) (lf 11745222791)) (lf 1396149973036711958) (lf 1540282755446259734) (lf 139104127525053)) (node (node (lf 14698373275) (lf 126457259802696) (lf 14698373275) (lf 14698373275)) (lf 11732696719620923932718) (lf 139103053717709) (lf 3506473)) (node (lf 88858040197222780681601030) (lf 47834058006599) (lf 13134568226422339960868) (lf 3318163))) (node (node (node (lf 10134560903) (lf 16644276252) (lf 10134560903) (lf 10134560903)) (lf 35737416622097) (lf 13893165199) (lf 2023635)) (node (node (lf 1466515) (lf 105565330604086) (lf 1466515) (lf 1466515)) (lf 16845873339) (lf 16711885015) (lf 1148555359906676926)) (node (node (lf 122058542629014) (lf 125358687682646) (lf 122058542629014) (lf 122058542629014)) (lf 17114325175) (lf 12913288357932669026382) (lf 3408183)) (node (lf 22542605918217) (lf 8486466157489772093634) (lf 1108016365720846502) (lf 3359079))) (node (node (node (lf 9731907719) (lf 14228414548) (lf 9731907719) (lf 9731907719)) (lf 106114751766673) (lf 15101206735) (lf 16577781975)) (node (node (lf 47832446984199) (lf 116561118134336) (lf 47832446984199) (lf 47832446984199)) (lf 68723570810925) (lf 14967087323) (lf 3547567)) (node (node (lf 1466531) (lf 15772450916) (lf 1466531) (lf 1466531)) (lf 106115624304816) (lf 17114587343) (lf 3260741)) (node (lf 1433773) (lf 7969930299079227113608) (lf 1958123) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (lf 12684992677) (lf 7315529805) (lf 69826438291535)) (node (node (lf 95117487743109) (lf 105564391079976) (lf 95117487743109) (lf 95117487743109)) (lf 1387141674136125476) (lf 186923151433796) (lf 17114816699)) (node (node (lf 14563860617) (lf 15435874371) (lf 14563860617) (lf 14563860617)) (lf 9298023808194401697948) (lf 68725718556701) (lf 3293473)) (node (lf 6641602578041397330052) (lf 125907840344261) (lf 1859683) (lf 3490133))) (node (node (node (lf 1155205) (lf 10940022812) (lf 1155205) (lf 1155205)) (lf 11879702671) (lf 1695823) (lf 15973843152)) (node (node (lf 114908697043081) (lf 13087703092) (lf 114908697043081) (lf 114908697043081)) (lf 1107989974220161190) (lf 9076798002144061571222) (lf 1139548160517701820)) (node (node (lf 10478164998020239958042) (lf 138551887888456) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 140200686117051) (lf 9298167940976811344028) (lf 3244331)) (node (lf 96218610196615) (lf 56629748359175) (lf 1062975421309026468) (lf 3490145))) (node (node (node (lf 13355835527) (lf 11275624488) (lf 13355835527) (lf 13355835527)) (lf 35737416572945) (lf 8781650092566125265038) (lf 2056371)) (node (node (lf 1482899) (lf 116560447045686) (lf 1482899) (lf 1482899)) (lf 1548349) (lf 16711885013) (lf 3187075)) (node (node (lf 35736342732817) (lf 16644751446) (lf 35736342732817) (lf 35736342732817)) (lf 35738356260913) (lf 123710025162959) (lf 3522871)) (node (lf 10920940892388331929608) (lf 1646665) (lf 9076870067985174806694) (lf 3506535))) (node (node (node (lf 13490004103) (lf 15033720928) (lf 13490004103) (lf 13490004103)) (lf 12953460905) (lf 14027432137) (lf 2040054)) (node (node (lf 1237139) (lf 126456722931776) (lf 1237139) (lf 1237139)) (lf 106115557187765) (lf 14698569883) (lf 3178765)) (node (node (lf 55528357437477) (lf 15435915366) (lf 55528357437477) (lf 55528357437477)) (lf 581699) (lf 53332689952801) (lf 3375433)) (node (lf 1532079) (lf 972891882211803272) (lf 68726792429645) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 98965710602256) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 7315628109) (lf 13503584176538449985582)) (node (node (lf 112711552868493) (lf 116559507521576) (lf 112711552868493) (lf 112711552868493)) (lf 169328817643556) (lf 186923151433796) (lf 68727732019261)) (node (node (lf 1270064576834273307) (lf 16912449603) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 1564735) (lf 123709890977949) (lf 3326245)) (node (lf 30239724216359) (lf 125907571875973) (lf 1876069) (lf 3424599))) (node (node (node (lf 1613957) (lf 105563585773596) (lf 1613957) (lf 1613957)) (lf 16040452263) (lf 7449731143) (lf 15973613744)) (node (node (lf 7674638247921714299016) (lf 123157382692916) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 9076653868811560468630) (lf 123709622509781) (lf 1720444884832075870)) (node (node (lf 14832345229) (lf 125358553464916) (lf 14832345229) (lf 14832345229)) (lf 12953575599) (lf 1826911) (lf 3178801)) (node (lf 127004935774343) (lf 118211393167559) (lf 61029808365607) (lf 3228003))) (node (node (node (lf 7305658333200028598407) (lf 12215148598) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524493969) (lf 53331750395977) (lf 1126035161941164210)) (node (node (lf 1482909) (lf 126456051843126) (lf 1482909) (lf 1482909)) (lf 68723570860085) (lf 16711885001) (lf 3293443)) (node (node (lf 1297071879269613584) (lf 126458870415456) (lf 1297071879269613584) (lf 1297071879269613584)) (lf 1441187619047702560) (lf 15101321423) (lf 3350935)) (node (lf 96768366002340) (lf 57729796874309) (lf 57731139051561) (lf 3178861))) (node (node (node (lf 11342520453) (lf 15436374118) (lf 11342520453) (lf 11342520453)) (lf 1466419) (lf 15101206729) (lf 2056315)) (node (node (lf 1499287) (lf 138551351017536) (lf 1499287) (lf 1499287)) (lf 139100906021045) (lf 68725987057755) (lf 3522835)) (node (node (lf 55528894341157) (lf 139653412798566) (lf 55528894341157) (lf 55528894341157)) (lf 1728707) (lf 12986944728738600452128) (lf 3490121)) (node (lf 1417261) (lf 1679555) (lf 16980484325) (lf 3277179)))) (node (node (node (node (lf 4630585349) (lf 116557896908816) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 15906513101) (lf 17114718415)) (node (node (lf 918828892453707908) (lf 126455112319016) (lf 918828892453707908) (lf 918828892453707908)) (lf 34638307680279) (lf 52232641372183) (lf 14020088513050138345532)) (node (node (lf 14698127515) (lf 116561655005256) (lf 14698127515) (lf 14698127515)) (lf 69823350956087) (lf 139103322218709) (lf 3375401)) (node (lf 56627600613383) (lf 7822338331541218279556) (lf 57731139018789) (lf 3490139))) (node (node (node (lf 2617434119) (lf 117658213859356) (lf 2617434119) (lf 2617434119)) (lf 8781505959783715618958) (lf 16040730831) (lf 811059)) (node (node (lf 1204243) (lf 15772057652) (lf 1204243) (lf 1204243)) (lf 4228341787) (lf 136904298930391) (lf 14093884496544365527102)) (node (node (lf 10403111055) (lf 16644735060) (lf 10403111055) (lf 10403111055)) (lf 140200551866551) (lf 69825498701911) (lf 3473717)) (node (lf 8486285992611741450374) (lf 127007083520135) (lf 13208337187768711561254) (lf 3424613))) (node (node (node (lf 40134925950981) (lf 1597603) (lf 40134925950981) (lf 40134925950981)) (lf 11879702673) (lf 12396576851988690042896) (lf 16712130743)) (node (node (lf 1745077) (lf 138550679928886) (lf 1745077) (lf 1745077)) (lf 68723839311925) (lf 8255152219) (lf 3449251)) (node (node (lf 417827) (lf 138553498501216) (lf 417827) (lf 417827)) (lf 106115691421873) (lf 17114587355) (lf 3506497)) (node (lf 96768365985928) (lf 12101532530700077006856) (lf 909419) (lf 3211631))) (node (node (node (lf 110512261177481) (lf 2031651) (lf 110512261177481) (lf 110512261177481)) (lf 3959873587) (lf 8265082710607389065360) (lf 8523833435)) (node (node (lf 14429905047) (lf 14227767363) (lf 14429905047) (lf 14429905047)) (lf 106115557073053) (lf 53332555767885) (lf 3162395)) (node (node (lf 99517413531813) (lf 16913358972) (lf 99517413531813) (lf 99517413531813)) (lf 55530505183301) (lf 123710025212113) (lf 3260747)) (node (lf 3020201997) (lf 1794255) (lf 16980484269) (lf 3391869))))) (node (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (lf 12685025453) (lf 1679437) (lf 139104127393965)) (node (node (lf 24740957921293) (lf 17046986878) (lf 24740957921293) (lf 24740957921293)) (lf 12282388627) (lf 14430134419) (lf 16980599003)) (node (node (lf 14429905047) (lf 15033983072) (lf 14429905047) (lf 14429905047)) (lf 139100905971869) (lf 68725987057693) (lf 3490077)) (node (node (lf 125905424130181) (lf 139654889193596) (lf 125905424130181) (lf 125905424130181)) (lf 55531042021381) (lf 123709958095056) (lf 3391829))) (node (node (node (lf 1122437) (lf 138548129792016) (lf 1122437) (lf 1122437)) (lf 7449600047) (lf 14832738445) (lf 140203773255855)) (node (node (lf 13892706439) (lf 139649252048936) (lf 13892706439) (lf 13892706439)) (lf 1396146124410372118) (lf 1540282755446259734) (lf 139105000063196)) (node (node (lf 981886983818403986) (lf 13422649416) (lf 981886983818403986) (lf 981886983818403986)) (lf 11732696719070832541742) (lf 139103053717661) (lf 3522857)) (node (lf 88859811084653856798556166) (lf 56630151028807) (lf 129757741859012) (lf 3375457))) (node (node (node (lf 11208302727) (lf 138548935098396) (lf 11208302727) (lf 11208302727)) (lf 35737416605737) (lf 16040845519) (lf 2023603)) (node (node (lf 1728659) (lf 12214362166) (lf 1728659) (lf 1728659)) (lf 12819325083) (lf 136904298930389) (lf 1148553160883421374)) (node (node (lf 122058542629006) (lf 126458199326806) (lf 122058542629006) (lf 122058542629006)) (lf 17114325167) (lf 123710025195735) (lf 3424567)) (node (lf 26940786663433) (lf 7896134315035445444742) (lf 1071983720075411622) (lf 3408231))) (node (node (node (lf 92918464454791) (lf 14362001443) (lf 92918464454791) (lf 92918464454791)) (lf 12953460909) (lf 123709085573265) (lf 16577781943)) (node (node (lf 1252030384766599174) (lf 117660629778496) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 68723570810909) (lf 14832853147) (lf 3383707)) (node (node (lf 1859747) (lf 16644866148) (lf 1859747) (lf 1859747)) (lf 12953567408) (lf 9371954918371161194702) (lf 3211591)) (node (lf 1417379) (lf 936859236700815496) (lf 1925347) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (lf 11611185293) (lf 5436448781) (lf 69826438291503)) (node (node (lf 112709673787525) (lf 11274838056) (lf 112709673787525) (lf 112709673787525)) (lf 169328817643570) (lf 186923151433796) (lf 16846119099)) (node (node (lf 1777801) (lf 15436636262) (lf 1777801) (lf 1777801)) (lf 9298023808194401632412) (lf 105181121531399715726917660) (lf 3178789)) (node (lf 8412490009117514285188) (lf 112713432342661) (lf 6913040483) (lf 3539285))) (node (node (node (lf 11074117765) (lf 92369446043676) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 5436465223) (lf 15973843120)) (node (node (lf 114910844559501) (lf 109963242962996) (lf 114910844559501) (lf 114910844559501)) (lf 1107989974220161174) (lf 9076770979996205891734) (lf 139104060407996)) (node (node (lf 85837127663781805736280076) (lf 139651399532616) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115691372719) (lf 9298167940976811278492) (lf 3260715)) (node (lf 127005338443943) (lf 56630687948871) (lf 129757741613220) (lf 3514795))) (node (node (node (lf 11208417415) (lf 12080021539) (lf 11208417415) (lf 11208417415)) (lf 11215841098488869093392) (lf 1712209) (lf 1859795)) (node (node (lf 1745043) (lf 117659958689846) (lf 1745043) (lf 1745043)) (lf 35738222026805) (lf 136904298930377) (lf 3195139)) (node (node (lf 53328528777233) (lf 138552827412566) (lf 53328528777233) (lf 53328528777233)) (lf 35738356260897) (lf 140202833862871) (lf 3178813)) (node (lf 10920940892388331913224) (lf 44535120453701) (lf 57731273498697) (lf 3539303))) (node (node (node (lf 110512261111943) (lf 15301640227) (lf 110512261111943) (lf 110512261111943)) (lf 11879653521) (lf 15101206733) (lf 16712122584)) (node (node (lf 12282159251) (lf 12885778496) (lf 12282159251) (lf 12282159251)) (lf 106115557187741) (lf 9224371956933029675162) (lf 3358995)) (node (node (lf 29139809902597) (lf 15772467302) (lf 29139809902597) (lf 29139809902597)) (lf 811075) (lf 1585320401457348688) (lf 3408201)) (node (lf 1925295) (lf 647245) (lf 68726792429613) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 100065222246416) (lf 1597587) (lf 1597587)) (lf 15906218125) (lf 7315496973) (lf 17114718439)) (node (node (lf 112710479093893) (lf 117659019165736) (lf 112710479093893) (lf 112710479093893)) (lf 12685058213) (lf 186923151433796) (lf 1711436586065690716)) (node (node (lf 1270064576834265106) (lf 16913031292) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 35738356244535) (lf 139103053766869) (lf 3211559)) (node (lf 56628003282983) (lf 125908377247941) (lf 59930162520133) (lf 3473751))) (node (node (node (lf 13221798021) (lf 13087506460) (lf 13221798021) (lf 13221798021)) (lf 12819226767) (lf 7449862223) (lf 15839396016)) (node (node (lf 936845489248256140) (lf 125356405981236) (lf 936845489248256140) (lf 936845489248256140)) (lf 4228358203) (lf 136903762043093) (lf 1720444884832075838)) (node (node (lf 14832607389) (lf 126458065109076) (lf 14832607389) (lf 14832607389)) (lf 140200686117039) (lf 53332690034775) (lf 3375413)) (node (lf 127005875364007) (lf 127007486189767) (lf 61029808136231) (lf 3342691))) (node (node (node (lf 1122313) (lf 12885426211) (lf 1122313) (lf 1122313)) (lf 11879702697) (lf 44535388905489) (lf 17114800375)) (node (node (lf 1745053) (lf 12214689846) (lf 1745053) (lf 1745053)) (lf 68723570860061) (lf 9150593986187843240136) (lf 3326211)) (node (node (lf 1335331) (lf 15033262176) (lf 1335331) (lf 1335331)) (lf 11806208975238779502624) (lf 17114603743) (lf 3375425)) (node (lf 792726454291169416) (lf 12101532530700077023300) (lf 1621353597059760168) (lf 3195245))) (node (node (node (lf 13490004101) (lf 1925155) (lf 13490004101) (lf 13490004101)) (lf 3691421747) (lf 123709085524113) (lf 8523849851)) (node (node (lf 1761431) (lf 139650862661696) (lf 1761431) (lf 1761431)) (lf 139100906021021) (lf 53332555816989) (lf 3211543)) (node (node (lf 55528894275589) (lf 2031723) (lf 55528894275589) (lf 55528894275589)) (lf 1859779) (lf 1585320401457250336) (lf 3162443)) (node (lf 4094042157) (lf 1794253) (lf 15906676941) (lf 3309947)))) (node (node (node (node (lf 2483134469) (lf 117657408552976) (lf 2483134469) (lf 2483134469)) (lf 4228259887) (lf 14832738501) (lf 17114718383)) (node (node (lf 9731956871) (lf 11275165736) (lf 9731956871) (lf 9731956871)) (lf 30239992635415) (lf 188022797295686) (lf 1711436585126035516)) (node (node (lf 120407060603027) (lf 117661166649416) (lf 120407060603027) (lf 120407060603027)) (lf 69823350956079) (lf 139103322218701) (lf 3408169)) (node (lf 30239724199943) (lf 8412634141899923931268) (lf 13134568226422340206660) (lf 3178845))) (node (node (node (lf 4764917767) (lf 123155772080156) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 14027448463) (lf 203417839222834)) (node (node (lf 1234013787435221011) (lf 16644472884) (lf 1234013787435221011) (lf 1234013787435221011)) (lf 8254873627) (lf 15101272279) (lf 1148555360443678942)) (node (node (lf 12819062927) (lf 138552693194836) (lf 12819062927) (lf 12819062927)) (lf 17114325179) (lf 69825498701903) (lf 3506485)) (node (lf 8486322024707295297670) (lf 127008023109831) (lf 13208364209916567142438) (lf 3457381))) (node (node (node (lf 40134926016521) (lf 13422362659) (lf 40134926016521) (lf 40134926016521)) (lf 106114751766697) (lf 12396644407632502292496) (lf 17114783975)) (node (node (lf 954862087519223940) (lf 139650191573046) (lf 954862087519223940) (lf 954862087519223940)) (lf 35738221912093) (lf 8255168603) (lf 3482023)) (node (node (lf 811043) (lf 139653010145376) (lf 811043) (lf 811043)) (lf 106115624304816) (lf 140202699579599) (lf 3522881)) (node (lf 385069) (lf 114912455614661) (lf 876643) (lf 3285391))) (node (node (node (lf 13490266249) (lf 2031779) (lf 13490266249) (lf 13490266249)) (lf 3691405331) (lf 14430150867) (lf 8523833403)) (node (node (lf 14429642899) (lf 14228676692) (lf 14429642899) (lf 14429642899)) (lf 139101174472877) (lf 68725987057749) (lf 3277083)) (node (node (lf 95119098552453) (lf 17046683755) (lf 95119098552453) (lf 95119098552453)) (lf 55531042054213) (lf 123709890961617) (lf 3293515)) (node (lf 7315234853) (lf 1925327) (lf 15906480301) (lf 3416479))))) (node (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (lf 11879686285) (lf 5436448837) (lf 9298226494919463764140)) (node (node (lf 9887797121270329483268) (lf 98967321215016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12550824083) (lf 14698569875) (lf 16980598971)) (node (node (lf 118209782145159) (lf 15301640259) (lf 118209782145159) (lf 118209782145159)) (lf 139100905906333) (lf 68725718556749) (lf 3522845)) (node (lf 125906229502117) (lf 97926681079912863791333380) (lf 123709958062288) (lf 3424597))) (node (node (node (lf 11074084997) (lf 139647641436176) (lf 11074084997) (lf 11074084997)) (lf 11879702695) (lf 15906480269) (lf 9372022478413690945710)) (node (node (lf 13892968591) (lf 100067638165556) (lf 13892968591) (lf 13892968591)) (lf 11437260579116744491030) (lf 9076798002144061571270) (lf 139105000063164)) (node (node (lf 1286173) (lf 15772221512) (lf 1286173) (lf 1286173)) (lf 106115691405495) (lf 139103053652125) (lf 3162411)) (node (lf 88859811120685952352403462) (lf 56630687899719) (lf 129757741858980) (lf 3408225))) (node (node (node (lf 13355786375) (lf 139648446742556) (lf 13355786375) (lf 13355786375)) (lf 26941055115281) (lf 14966972559) (lf 2056419)) (node (node (lf 14161240211) (lf 13087719478) (lf 14161240211) (lf 14161240211)) (lf 16845889723) (lf 15101272277) (lf 9408965512754617893054)) (node (node (lf 122058542596238) (lf 14362173526) (lf 122058542596238) (lf 122058542596238)) (lf 9371810785588751548590) (lf 140202833862875) (lf 3473719)) (node (lf 10920940892388331929636) (lf 8486430125394151096454) (lf 1108012517094375590) (lf 3424615))) (node (node (node (lf 110510650499207) (lf 14362632278) (lf 110510650499207) (lf 110510650499207)) (lf 11879686289) (lf 14027448465) (lf 16577650871)) (node (node (lf 1252047976952643590) (lf 123158187999296) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 68723570745373) (lf 16846151899) (lf 3178761)) (node (node (lf 1351717) (lf 138553766936676) (lf 1351717) (lf 1351717)) (lf 12953551024) (lf 1843297) (lf 3227975)) (node (lf 1532077) (lf 972888033719779464) (lf 2056427) (lf 3506547)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (lf 15906218149) (lf 6241755205) (lf 69826438094895)) (node (node (lf 95118293082253) (lf 13087604776) (lf 95118293082253) (lf 95118293082253)) (lf 169328347856932) (lf 22817767509) (lf 2072701)) (node (node (lf 14496743560) (lf 2031683) (lf 14496743560) (lf 14496743560)) (lf 9298010295745849426076) (lf 123709890978005) (lf 3227941)) (node (lf 8412526040113556504708) (lf 125908377215173) (lf 106993846205060452603936802) (lf 3359063))) (node (node (node (lf 13221601413) (lf 98966515908636) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 7449747535) (lf 130857723101360)) (node (node (lf 792713258540826760) (lf 116560312827956) (lf 792713258540826760) (lf 792713258540826760)) (lf 1107986125593821334) (lf 9076798002144061472918) (lf 2089087)) (node (node (lf 10478164998020239958028) (lf 117661971955796) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 12953575607) (lf 9298154428528259072156) (lf 3309867)) (node (lf 100616656707719) (lf 56630687883271) (lf 1892455) (lf 3539297))) (node (node (node (lf 13355901063) (lf 12080930868) (lf 13355901063) (lf 13355901063)) (lf 11215908654132681342992) (lf 53331750412361) (lf 1859763)) (node (node (lf 12147990675) (lf 123157516910646) (lf 12147990675) (lf 12147990675)) (lf 35738222026781) (lf 15101272265) (lf 3227907)) (node (node (lf 53330676293661) (lf 139652339056726) (lf 53330676293661) (lf 53330676293661)) (lf 11806208975238779502624) (lf 15101321431) (lf 3277117)) (node (lf 97318121824421) (lf 40136939708425) (lf 57731273498665) (lf 3309929))) (node (node (node (lf 9731907717) (lf 15302156388) (lf 9731907717) (lf 9731907717)) (lf 12953460881) (lf 123709085556881) (lf 16712122584)) (node (node (lf 14429642899) (lf 15772155968) (lf 14429642899) (lf 14429642899)) (lf 139101174472891) (lf 1810525) (lf 3391763)) (node (node (lf 55528894308389) (lf 16644882534) (lf 55528894308389) (lf 55528894308389)) (lf 1614019) (lf 12986944728738600452128) (lf 3424585)) (node (lf 1532067) (lf 12175328519692063703106) (lf 13429720636300764741676) (lf 3187075)))) (node (node (node (node (lf 873787397950718084) (lf 9664225296) (lf 873787397950718084) (lf 873787397950718084)) (lf 8707709976289488437388) (lf 14027432133) (lf 16040911055)) (node (node (lf 112711552966797) (lf 123156577386536) (lf 112711552966797) (lf 112711552966797)) (lf 103366241173668) (lf 990910679573217476) (lf 1711436586065690684)) (node (node (lf 10537361555) (lf 17046683715) (lf 10537361555) (lf 10537361555)) (lf 69823350956091) (lf 139103053766813) (lf 3227943)) (node (lf 30239321546759) (lf 125907840311429) (lf 59930162520101) (lf 3490135))) (node (node (node (lf 1105927) (lf 109961632350236) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 14027448519) (lf 1007715)) (node (node (lf 936845489248256136) (lf 126455917625396) (lf 936845489248256136) (lf 936845489248256136)) (lf 4094124059) (lf 14564384981) (lf 1720444884831944766)) (node (node (lf 121508719730829) (lf 14227955796) (lf 121508719730829) (lf 121508719730829)) (lf 17114341567) (lf 69825498701915) (lf 3391797)) (node (lf 127005875298439) (lf 127008023060679) (lf 13208364209916567371846) (lf 3375461))) (node (node (node (lf 40134925950983) (lf 12886237248) (lf 40134925950983) (lf 40134925950983)) (lf 106114751783057) (lf 53331750395921) (lf 16712130791)) (node (node (lf 1482885) (lf 15772074038) (lf 1482885) (lf 1482885)) (lf 35738221977645) (lf 1794139) (lf 3350935)) (node (node (lf 303139) (lf 15772418144) (lf 303139) (lf 303139)) (lf 1441187619047604256) (lf 140202699612375) (lf 3408193)) (node (lf 92919873962120) (lf 12101532526851584983048) (lf 1621353597059530792) (lf 3309933))) (node (node (node (lf 11342585993) (lf 1335403) (lf 11342585993) (lf 11342585993)) (lf 3959857203) (lf 14027399313) (lf 8389615707)) (node (node (lf 12282159239) (lf 13422362691) (lf 12282159239) (lf 12282159239)) (lf 106115557138605) (lf 68725718605909) (lf 3227927)) (node (node (lf 88253503491431971867082756) (lf 2031851) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1613893) (lf 1585320401323032608) (lf 3195211)) (node (lf 7315267629) (lf 1925325) (lf 15906676909) (lf 3342715)))) (node (node (node (node (lf 4630814725) (lf 123154966773776) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 15906480325) (lf 16040714415)) (node (node (lf 11745239183) (lf 15771959336) (lf 11745239183) (lf 11745239183)) (lf 34638307581975) (lf 188022797295638) (lf 139105067180253)) (node (node (lf 12550627475) (lf 123158724870216) (lf 12550627475) (lf 12550627475)) (lf 69823216705591) (lf 123709890863261) (lf 3424553)) (node (lf 56628540203047) (lf 8412670172895966150788) (lf 13134568226422340206628) (lf 3277149))) (node (node (node (lf 4765048839) (lf 125354795368476) (lf 4765048839) (lf 4765048839)) (lf 35737416622121) (lf 14966972615) (lf 2056439)) (node (node (lf 1237139) (lf 138550545711156) (lf 1237139) (lf 1237139)) (lf 12819341499) (lf 136903762043081) (lf 1148555360443678910)) (node (node (lf 104463940632718) (lf 139652204838996) (lf 104463940632718) (lf 104463940632718)) (lf 12819292335) (lf 69825364451415) (lf 3522869)) (node (lf 1384489) (lf 118211393151111) (lf 131407143297191) (lf 3506533))) (node (node (node (lf 9740061023700435124228) (lf 13423108168) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 97318390276241) (lf 123709085573321) (lf 17114783959)) (node (node (lf 1237015) (lf 13087801408) (lf 1237015) (lf 1237015)) (lf 68723839311917) (lf 8255135771) (lf 3514795)) (node (node (lf 1351843) (lf 126459138850916) (lf 1351843) (lf 1351843)) (lf 106115624304816) (lf 14967038159) (lf 3547567)) (node (lf 876591) (lf 119311039013061) (lf 1007723) (lf 3342703))) (node (node (node (lf 7379454313395251101828) (lf 16912449571) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12282405043) (lf 14698586323) (lf 8255135803)) (node (node (lf 118209782145171) (lf 14362001475) (lf 118209782145171) (lf 118209782145171)) (lf 139101174472861) (lf 53332555767837) (lf 3326235)) (node (node (lf 125905692598437) (lf 17047576702) (lf 125905692598437) (lf 125905692598437)) (lf 46734143692805) (lf 1013431976714764496) (lf 3342667)) (node (lf 7315365933) (lf 1794243) (lf 139104127590605) (lf 3441021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1272340c5df0d01 0x14e424e4987874e 0x19141584989875a 0x1fb43d442a98552) (w 0x262e13f82ac8563 0x7c24c6c6750d6d 0x112a195c32b066a 0x8b42a98147009e)) (q (w 0x1ff43dc498f8452 0x197c2ae84a68f73 0x264e403878e9323 0x18ec15249958ed6) (w 0x1b7c3e487490b76 0x128c3ca87970dba 0x1b761d385d10332 0x1fea4cbc8070e81))) (q (q (w 0x266e3d389998ffa 0x267e2b8899d8d2a 0x78419081930541 0x1b44386872b02f2) (w 0xc36486cf0d96 0x191432785c29343 0x190c32486bc9347 0x17cc019839c934b)) (q (w 0x11fc34286a5092e 0x1adc31c82a2873b 0x1b7c4058749134f 0x26a63c987970db6) (w 0x12aa4d5c6830d49 0x20124d6c0f50cbe 0x190c25749af900e 0x152c1d984a98952)))) (q (q (q (w 0xa1414181249363 0x22fc2f988b49367 0x26de31f86a4936b 0x26e6194833303e1) (w 0x16da4ddc6730d75 0x134c48d49bd8b1a 0x132449d49bf8996 0x247a4e0c9bf1252)) (q (w 0x24a24e1c4d309a2 0x27164e18959099e 0x271e3d387fd0e01 0x1e0a4e4c6830d51) (w 0x12344e5c78f100e 0x1ff43ab49cd893a 0x1dda380c701139f 0xcdc09f49d18fe2))) (q (q (w 0x275640387a493a7 0x27662ba89d7900a 0x18f24edc9cb0921 0x7c23f1c6e50fc6) (w 0x195c33449dd868a 0x1ce63f6873893bf 0x27863e487e10f29 0xfbc37e87dd0ef5)) (q (w 0x27964cb873493c7 0xab24f3c3430551 0x1e124f4c6610686 0x27b63d389eb8ffa) (w 0x1e3a246c56f091a 0x27be24e89d593aa 0x1d6c3d5c7ad0f55 0x27ce4e7873693e3))))) (q (q (q (q (w 0xaf408a49f5869e 0x199c156411589be 0x137e1db84ac857b 0x1c0c4fbc7ed0f0d) (w 0x2032381c12f0926 0x1a0c35349f98dbe 0x15841dc84ae93f7 0xee425444af8cbe)) (q (w 0x27fe18d86b693fb 0xfa2500c8070ea9 0x1bd40724a0388e6 0x28164cb87548deb) (w 0x281e41780db1071 0x22f2504c25d03e1 0x19aa505c8ad09a6 0x9ac1b34a0d8caa))) (q (q (w 0x1d063a082a0941f 0x253a508c4730b11 0x19ba509c6550cb2 0x36c49d4a158cb6) (w 0x17cc3564a17917a 0x1c1636f87049433 0xfbc39787a30ef9 0x19643364a1b83c2)) (q (w 0x287e1dc8016943b 0x1aa2510c3130559 0xcdc1b24a2385f2 0x289e16586a8944b) (w 0x1b5c3984a2989de 0x1984156473183c2 0x28b60d782a89457 0x1aa2517c63b0b41)))) (q (q (q (w 0x1a1c0f84a31860a 0x26b62b089ac9467 0x22ba37bc7eb0ded 0x281e50380d301aa) (w 0x28d61f3841707d1 0x7c237cc6d70df1 0x1ff439b4a378406 0x21f448880169473)) (q (w 0x28ee2fc86ac9223 0x1eb439e4a3d8a4e 0x29061478a3f8f16 0x291613a8a438922) (w 0x291e26084d31295 0x291c49484c31239 0x1ef43f087889493 0x29362d084911497))) (q (q (w 0xaa2527c9ed0aed 0xcec0f84a518352 0x2016500880494a7 0x1e2a500ca4f0929) (w 0xdc450f4a4f8f5a 0x295613581da943f 0x75a52bc6510959 0x1ab252cc15f02c2)) (q (w 0x15144fe4a5b8bd2 0xca410481f094bb 0x153c25443298666 0x298640387c294bf) (w 0x19ec35b4a638f6e 0x190c32882ae94cb 0x29a634284ec94cf 0x15fa060c0c1027d)))))) (q (q (q (q (q (w 0x1cbc0f04a6b8a3a 0x29b632a866c8e5f 0x28c2537c5550b0d 0x10742014a718a42) (w 0x161c2c4843f09c6 0x121c08e84ec94e7 0x29d613081da823b 0x18d253bc26b06c9)) (q (w 0x4ba53cc5fb04c2 0x199c1574a7b8a0a 0x76c107862c94fb 0x2a0617f836694ff) (w 0x1ffa502ca0506a5 0x1fb43ff47398e72 0x2a1639c86989507 0x141434c4a878526))) (q (q (w 0x2a2e03c810e9513 0x1a6415089970ff1 0xa82546c6750636 0x28141504a8f8636) (w 0x273c3fd4a918636 0x1d62549c353139f 0x159254ac71f0fda 0x4fc21f8a9789d2)) (q (w 0xe3c2d44a99828e 0x2a7623583ea9537 0x2a1414543898712 0x2a861728505153f) (w 0x27461f789d10fb5 0x1e5c24e4aa38c22 0xa843a48aa58dbe 0x1e4a553c31b0a76)))) (q (q (q (w 0x12744058aa98fda 0x2a9c31c89ff1557 0x1fb43b74aa78a76 0xf643d4c7a90edf) (w 0x1a0c35e4aad8aea 0x202c3f68744955f 0x2ac635b82a10e8b 0xc39587eb0d9d)) (q (w 0x2ad610781da9567 0x2ade179830303e1 0x15b255cc01f0391 0x1fec34c499d933a) (w 0x266c34c4abb8db2 0xa2a55fc577157b 0x18dc2cf4ac184ea 0x2b1629d849c9587))) (q (q (w 0x2b1e3c287fd0ed9 0x13b2564c07103b5 0x169a565c11b0a2e 0x9d41504acd8bfe) (w 0xbd418381f0959f 0x2b4e0b785a095a3 0xd1a56ac9d70d6d 0x2b5e0a38141058a)) (q (w 0x122a36ac6d70da9 0x1fe236bc6d90f0a 0x1eb43cb4ad99326 0x71a56ec74915b7) (w 0xa0c0f84adf82de 0x1a641a6898c95c3 0x1e943fc880b0ae2 0x1e3c3c986e50db6))))) (q (q (q (q (w 0xd3627e8675093a 0x123a3c9c31b159d 0x19d434c4ae389fe 0x266e4cd857695cb) (w 0xd4a573c32706c1 0x15c2574c57113e2 0x2a4c34c49ef93de 0x2bb64f9835295d7)) (q (w 0x17f42014aef851a 0xdc4319862d086e 0x2bce55e857095e3 0x2bd631982090c55) (w 0x181a57bc9d50ae1 0x7c257cc62b15ea 0x2b741524afb8d16 0x1dce3d6877295fb))) (q (q (w 0x1c8e0e583d90e46 0x26e257fc5590955 0x2c061b3836505f6 0x1ffa581c37d0915) (w 0x2c1e24a8b0593ee 0x16a42f483770d2a 0x1e2c2474b098b4e 0xa36fc73d0dbe)) (q (w 0x1d02367c6d10d9e 0x1e1c24746d18dca 0x1a6436dc7ff0db6 0x1d064e58ac48dcb) (w 0x11ec3154787891e 0x1e2e226862a88f7 0x18b4319841b0c0d 0x2c3608c81429617)))) (q (q (q (w 0x2c3e456837d1169 0x2322588c7310fbd 0x1a52589c8d106fa 0x11343174b158822) (w 0x6d457082ac962f 0x9fc14b4b1982c2 0xac6158871e9637 0x1d2a38fc6e30e49)) (q (w 0x6b40f847258dc6 0x1b8e371873e8e97 0x15da39fcab303c1 0x1b7c1464ab38f52) (w 0x78258fc639163b 0x18ec150472b8e56 0x1b6e36d86949643 0xfba591c6370b39))) (q (q (w 0xbac0f847798ef2 0xc0417881f0964b 0x15dc3d483d485e3 0x156c08d84ec8603) (w 0x13fc5004b278d12 0x2cae2f985a69653 0x1c72596c7850921 0x1ff45964b2f8f72)) (q (w 0x1dc63f08770965b 0x169a598cac70921 0xddc2484b338c02 0x2cde32b866a966b) (w 0x122a59cc6390d6d 0x1b240014b3b89f6 0x2b8c42246c98d96 0x2cf64c987348d97))))))) (q (q (q (q (q (q (w 0x15c2390c7e10e41 0x2bf42504b3f89fe 0xd3629d834c9683 0x1b1a57dc5e715f5) (w 0x2b125a1c6890ab6 0x1afa57bc53b15ee 0xc5c5884b458d06 0x1acc35b82250c22)) (q (w 0x2d1e13a82a49623 0x2d2633a831b15d5 0x2d2e0b785d30391 0x1a62502ca05159d) (w 0x2d3e1468b4d8c72 0x1b6636c87370ff6 0x15d237dc7ef0df5 0x1fee251873793aa))) (q (q (w 0x194a5a8c2670169 0x1b1a240c481050a 0x1cf45a74b53867a 0x27c42bb4b4f9002) (w 0x2d5e27f878696ab 0x19ba5acc06f0161 0x134c3374b5b8996 0x2d7e403871a96bb)) (q (w 0x2da5b0c4c30cd1 0x10fc0a34b6380ee 0x2c761728b1c96cb 0xa2a5b3c05507b1) (w 0x11f42554aed95da 0x2d660448b5896d3 0x2a2345c68b16a5 0x92c1ac4b538462)))) (q (q (q (w 0xa9c56e84a096d7 0x2c9617b8b24854f 0xc425b1c26d16c5 0x19a2185c30b03ce) (w 0x10dc2c0431189a2 0xdf4583869c96db 0x2c762858b1c96df 0xab25b8c8070f6d)) (q (w 0x142c3724b7381e6 0xa3c31d859e96eb 0x2de61728b7496ef 0x2dee319841b0c59) (w 0x2df62db86370d75 0xd941b082571649 0x2e06285848e96ff 0xa5a25dc4bb1439))) (q (q (w 0x824353864b0406 0x2e1612c83649707 0x202a5c3c09f016d 0x27e44c64b898fda) (w 0x2b1e56383da93f3 0x1a5c541ca830f75 0x127c4e5848e9717 0xbe44bd8b24971b)) (q (w 0xbb417d81f0971f 0x2e462aa86c085db 0xd9a5c9c26503e1 0x63414b4b9584ca) (w 0x1f125cbc1e70502 0x1441574b998ffa 0x183450d4b9b809e 0x11cc1f54b9d8c16))))) (q (q (q (q (w 0x2e862668670973f 0x16ea4cac99507ad 0x1e5c31d87ad0f96 0xd9c19682ec9747) (w 0xbb45734ba586ca 0x2e94132825903e2 0x12845d182a695cf 0x2e5617b8b949747)) (q (w 0x2e9e28e84690b11 0x124c5d4cb050d35 0x1eee3f687ba9757 0x1a9a5d6ca4b0b39) (w 0x2e243e34baf8bd2 0xd9c13289b89713 0x1f843e44bb186c2 0x1e165cc87848f93))) (q (q (w 0x2e66247858d0b76 0x2ece1e58b0f0921 0x161a5dac4630b0d 0x152c2c34bb78a9e) (w 0x147c2c44bb988c6 0x151428985829777 0x1f0e5af87c2977b 0x2d7e30483a10b95)) (q (w 0x43a3dec7e10f79 0x134433847e1804a 0x2f061138364977f 0x2f0e17b8b251372) (w 0xd841b382631371 0x2f1e04f823a978b 0x2c945e189b904ae 0x2e4a5e1cbc505ee)))) (q (q (q (w 0xd841b38327065a 0x2f2608c82c89727 0x1a9a5e5c4b316d1 0x2dc43c74bcd8be6) (w 0xe9c1be84a10b42 0x8a451b478f8b1a 0x34c5c08842946f 0x2f3e02385c696e3)) (q (w 0x2e125e8c533028d 0x193c14b4bd38656 0x1af25ebc5a717ab 0x106c2c44bd98c2a) (w 0x1b5636a800297b7 0x171a5eec5450951 0xf6a5efc5910cc6 0x6dc1574be180ba))) (q (q (w 0x2f961d38ba297c7 0x2da5f3c09f028d 0xd045294be9813a 0x2fae285869894a7) (w 0x9fc4c5822f055d 0x18fc34381f117db 0x2fc62c685b897df 0xf5a5f9c6651315)) (q (w 0x1d7c3ae4b319662 0x51a5fac3550ebb 0x2fde19f82a90462 0x262a5fcc2270551) (w 0x11e405c4bfb94a6 0xe9c2c685ba97fb 0x2fee3308bfa97ff 0x1e5a600cafb0d7d)))))) (q (q (q (q (q (w 0x124057479793f2 0x26e41b249f9808a 0x301602682aa9807 0x2e123e3c7ed0f8d) (w 0xbf417781f1065a 0x17d41c585a48fdb 0x30262998582980f 0x302e17e82ef03e1)) (q (w 0x30360f181eb061d 0x3022607c5910b81 0x19d435a4c1189de 0xeee1dd8a029827) (w 0x1b14360861d15f5 0x9fc07989e8982b 0x1a2c4ee8c14982f 0x16aa4eec65d0c2a))) (q (q (w 0x1b0260cc6a50c8e 0x306e57d81f1067a 0x1b0e361863f0d89 0xb6016820d0319) (w 0xb2362c04916a5 0x178c313402d82be 0xf261b883c88c4f 0xf1a1e1c3710785)) (q (w 0xdc41e243c786e2 0xe7e1b7839e878b 0x26c21cdc36f0735 0x5840dc44b98972) (w 0x6f60b081bc8373 0x181a0ddc1610375 0x57c0c646078bc2 0x62e0af818a831b)))) (q (q (q (w 0x262a0c7c15f031d 0x196c33549b18cb6 0x28de0af8a3696a7 0x17ba2f8c5d90be1) (w 0x5640d145ef8bb2 0x69e0ac81a68347 0xe1a0d2c1590349 0xdac1d8438786d2)) (q (w 0x5de0ab81768763 0x1842309c5db0c25 0x17742c746118bb6 0x5e60ab81788b1f) (w 0x2dca257c103095d 0x17345ff4b738cb6 0x2e0e1818b8297ff 0x29ca53fc26114fd))) (q (q (w 0x199458c4a7386de 0x2bc60f48af09633 0xe725cbc1ef172d 0x176c5ce439d87fe) (w 0x263e115898e973b 0xa0abc1571341 0x1b3400146d38da6 0x8637080208007)) (q (w 0x2f2366c6ed0179 0x1bc405e46e18dde 0x2f637980bc8ddb 0x782377c72703c1) (w 0x1cb40f046f18e52 0x1bce3ba83ee83c3 0xfba393c77707dd 0x1df41f747298ef6))))) (q (q (q (q (w 0xfbe3bf83ee8e5b 0x163a270c79b09c1 0x1ed42c747758f66 0x163e3d8858e8eef) (w 0x18f23bdc7e50c79 0x1f9c31e477d8fd2 0x1dfe3f986808c7b 0x1a023cdc7f70d01)) (q (w 0x201c36646818fea 0x1b863fe86e08d9b 0x1bb23bdc7fd0ef5 0x1eb427046ed8f5a) (w 0x1c1e3af870689c3 0x2f2010c75f0041 0x1fbc37740bd8ebe 0x1bce3f786f28ddf))) (q (q (w 0xa3afc7f10fa9 0x1fc437840038fe2 0x1c9e3f887268de3 0x1c3a2c7c7f10b1d) (w 0x1fac38b470f8fd6 0x1d9e3f587668e2f 0x1d8a3bac7eb0ee9 0x1f740f047638fba)) (q (w 0x1ca63ee872883c3 0x1b4a385c7a30e15 0x1e8c39646d38f46 0x1c4e3a987128e5b) (w 0x1ba237fc7530dfd 0xfe400b46e98ea6 0xdce1b9801687f3 0x5a1b7c36f002d)))) (q (q (q (w 0xdd400b437186e2 0xfce1f9801686eb 0x5a1ffc3ff002d 0x242400b4753911e) (w 0x1eb647c80168f47 0x5a3d8c8fd002d 0x245400b47b391be 0x1f5648c80168f6b)) (q (w 0x5a3eec901002d 0x243400b47e5918e 0x1fa648280168fcf 0x5a3f5c8ab002d) (w 0x542014017906a 0x1fbe42d8402802b 0x100a005c00b0805 0x21e43f740118022))) (q (q (w 0xdd60b283748807 0x163a3bbc15d0eed 0x5743ba458f82ba 0x1d4e42587528eeb) (w 0x1eb23d1c86f0f45 0x218c3d847ad90be 0x1ece42b87b28f63 0x1f523dac8810f69)) (q (w 0x219c3ee47d5910a 0x1f9642987e48fbb 0x1fa23f3c8730fcd 0x213c3f547e990d6) (w 0x5e41580168fd7 0xe723f7cb190551 0x17343c7439d87ea 0x1fc60b78b768f1f)))))))) (q (q (q (q (q (q (q (w 0x1fce0b78a2f0515 0x1cfa1ddc06b0775 0x1fca3fac27904ee 0x24423f9ca390f72) (w 0x25dc0058011002a 0x11cc1c983ea8fef 0x3dc07689108ffb 0x20ae33285c6900f)) (q (w 0x1c9415148358362 0x17d4236862a90af 0x21e610986a890b7 0x286a447ca531455) (w 0x16842ec81f70822 0xe9c45b48ab8b3e 0xdf449648c7915a 0x118c2bf48df92d2))) (q (q (w 0x1c0a47ec55111f3 0x28da041c3850106 0x7640eb82ab0676 0x6c433086151346) (w 0x24164d4849e9203 0xa5a484c33506c9 0x2e5c140890d8062 0x246655983da922b)) (q (w 0x1ab435482091465 0x28ae58f86e49343 0x6560ca819b0e7d 0x6320cdc6830d81) (w 0x192c14b8031041e 0x7c239fc6ad0d52 0xd7212bc26304ae 0x14dc53242638626)))) (q (q (q (w 0x28ce0cc8bf0945f 0x2b2a532c2811791 0x2ace34285590906 0x14dc51789d70ae1) (w 0x9f415149d789e2 0x2c6629b85709597 0x197c0cd4b1f89e2 0x2e5e2778a5a96ef)) (q (w 0x123a2ccc5990ef5 0x307e3d38c1d93d6 0x155c3fb4c218ae2 0x2c6627a8b189847) (w 0x1fda612c1990b75 0x27ec35484230a2a 0x15643fb44238d06 0x543d94c278abe))) (q (q (w 0xa82614c00b0022 0x65c1524c2b8c72 0x2c00887d4985b 0xcdc1b14c2f92fe) (w 0x1c944d789a69863 0x25e24d3c7af0f4a 0x30ce2ec85df0d2e 0xad419181e10ea1)) (q (w 0x30d62ef86948647 0x1a6261bc55f0951 0xb5616a8c398cf2 0x30ee07e81031221) (w 0x30f610e821f0d69 0x2dda61fc3690915 0x1f4c2f84c418686 0x7dc621c5d90de6))))) (q (q (q (q (w 0x86c6158c3c988b 0x1bbc3994c2b843a 0x1bcc3c0424f849e 0xa8222dc45b0f03) (w 0x7dc2f84c3d863e 0x30f613d8c3c988f 0x66a5e3c33f178d 0x8cc55b4c498686)) (q (w 0x16ea625c1610bc6 0x8741504c4d8c76 0x30d62ec8c34989f 0x1b5a0fac1f50d39) (w 0xb4461c4c518706 0x315630a862e98a7 0x2fc262bc03d0b75 0x16da62cc21f0436))) (q (q (w 0xec62b4c5b886a 0x317630a863298af 0x1de262fc58d0b39 0x4141594c61889e) (w 0x104c6224c638cce 0x311c39887d898cb 0x176c35947d98bb2 0x19f435b4c678bbe)) (q (w 0x104c2ce4c69862e 0x31b630a86c298d7 0xdba591cb230d2d 0x17ec0c64c6f806a) (w 0x5400887a298e3 0x7dc0fa4c738016 0x31d630a86c683eb 0x2e3e17c8881171d)))) (q (q (q (w 0x30a2637c15f18dd 0x17742ce4c2991de 0x19f435a4c778bb2 0x31ee30d8aae98f3) (w 0xc0c63ec5fb13f5 0x28423380b498ff 0x185c1de844a9903 0x320e2af80a108ce)) (q (w 0x3054642c26506c5 0x1f5c2f74c87866e 0x1f7c3084c898e5a 0x8fc122872e9917) (w 0x18640da85c2991b 0x2c00887dc991f 0xf6a648c949002a 0x1d4419247a98f52))) (q (q (w 0x1d4632386c6864b 0x199c1dc81070959 0x31a66348a1a9927 0x32561ab88050d71) (w 0x325e29385170fed 0x1ae264cc6870d55 0x309c2544c9b9712 0xcac6004c9d9876)) (q (w 0x722600c26504b2 0x16340cc85a1165e 0x327e34287f6965f 0x173c51984330b75) (w 0x2dea650c1990b1a 0x328e30a8c010c2a 0x171c2e0823303e1 0x1aa42fd86470d0e)))))) (q (q (q (q (q (w 0x185c3fb4ca58d5a 0x32a61db83e8994f 0x32ae230846b0fed 0x1a9a549ca9315c9) (w 0x8dc60d4cad8d0e 0x2dde63f8b77155e 0x7c455b85fb0d4d 0x32c60088c6e995f)) (q (w 0x32ce35e86470b81 0x305265ac7250f99 0xb845754cb7868a 0x14dc3964aeb8a0a) (w 0x1b4438d4cb98a7a 0x72c54a834e9977 0x25fc00a8c2e952b 0x32f640786b8985f))) (q (q (w 0x27a265fc9f10ae1 0x8dc5924cc1820a 0x2dfe5e28bc316fe 0x15c25e1c4fd0ae1) (w 0x9640f84cc38a0a 0x19643354cc584ca 0x332627e88da998f 0xa8a3d4c7a90ad9)) (q (w 0xfaa665c755132e 0xe7c1f34ccd871a 0x11dc1f44a35946a 0xa41f0406780ce) (w 0xac40e54ccf87d2 0x2ebe1658bae99a3 0xdca50ec4bf1439 0x19d43594cd3890a)))) (q (q (q (w 0x2be630d8af899ab 0x26aa66bc61d0d7d 0x2d266cc5f90a46 0x1afa66dc25b013e) (w 0x2ba66ec61d068a 0x31c414b4cdf813a 0x18fc32286a7121a 0xf54218857498e3)) (q (w 0x5dc2d04ce1889e 0x339662c835699c7 0x167262dc3a518b5 0x7c2673c37b0bd6) (w 0x18bc345826104aa 0x293c2454ce98c2a 0xa82676c7bf19d7 0x16da677c319033e))) (q (q (w 0x184a678c42f085a 0x8c05a4cf38fb6 0x155c2534cf5816e 0x33e616d869699ef) (w 0x14aa67dc441078d 0x26a295c53107ea 0x8e05a80b70046 0x161a298c14f167d)) (q (w 0x2a222fc55308be 0x8d60a18141046a 0x2d1259fc3fb0a92 0x134450a4cfd8cc2) (w 0x34062f986a499ff 0x340e06e800d00fd 0x2f8a3f6c7ed1725 0x13bc2c14b938cca))))) (q (q (q (q (w 0x2eae31b8baa97c7 0x300632e86151801 0x16b25e7c045179d 0x17d431a4d058bea) (w 0x34262688a6c9a0f 0x27562b889d5093d 0x2022685c0fb0955 0xb944c686751576)) (q (w 0x17ec3564abb8a0a 0x343e4f58b809a1b 0x344627e85710f4e 0x344e07d8a670959) (w 0xbfc1b083290d4d 0x1ac1b943299602 0x12ac21f83c69a2b 0x345e32c8485095a))) (q (q (w 0x18c68cc0f1021d 0x2e5419583609a37 0x1b243b083869a3b 0x266e4cd869c8ec3) (w 0x1aaa68fc08f0171 0x61c2d34d218c02 0x264c24f4d238bee 0x349e59b889a9a4b)) (q (w 0x2c0a694c33f16e5 0x169a695c9871396 0xf4c2dd4d2d8b22 0x1e9434c856d0c6e) (w 0x264c4cc86d70f92 0x13f44c387910f2a 0x192c3604d2f874e 0x34ce2c885a49a63)))) (q (q (q (w 0x26c269ac47d0959 0x26c613f865b180a 0x2c5a602ca6117fd 0x2b542b84b178bd2) (w 0x128c4f085b695ab 0x17cc4db866a9a6f 0x12fe25f866e9a73 0x293269dc6550335)) (q (w 0x16342e68d3d86fa 0x35064c984a09a7f 0x12426a1c76b07b1 0x14d44ea4d45975a) (w 0x7d41ac4d4789e6 0x11cc2c341f585be 0x352e26c848e9a93 0x30fa6a6c2750519))) (q (q (w 0xc6c4d44c3f89fa 0x53c57b49a98a76 0x2c1c5724d4f89fe 0x14c2583c50b05c2) (w 0x28fc14645318a76 0x354e30e86c29aa3 0x35563618239028d 0x16126abc9931589)) (q (w 0x1d43fe4d5988f2 0xb842858a928ffb 0x21e37580869527 0x1702375c65d18e9) (w 0x31d632e8621076a 0x2f626adc0a7028d 0x12dc4d64bd98cba 0x152c5b64d5d88fa))))))) (q (q (q (q (q (q (w 0x33a632e8ce896db 0x357e30d85510d85 0x62a6b0c6630959 0x9ac5404d63841e) (w 0x359e1358a249acb 0x309226fc66309bd 0x356a6b4c36d06d6 0x11cc6674d5b8aa6)) (q (w 0x15543614d6b876e 0x186c2b186c29adb 0x35c618982a29adf 0x23fa42bc8570f31) (w 0xdac261848b0e82 0x1a0c66e474186d2 0x35d637187c09ae7 0x35de255843f0959))) (q (q (w 0x35e632c84b50955 0x35ee3f187350519 0x7626bec75d06b1 0x17446b44d7f84da) (w 0x360630d86c29ad3 0xd5a665cccb06a5 0x19d44ff4d838496 0x361e3b883d69b0b)) (q (w 0x1dea6c4cbbf121d 0x1b8c1474d8b84ea 0x129c02784aa9b1b 0x40c1df84a89b1f) (w 0x11f425a8d8e877f 0x9b40ea4d918cb2 0x365651e839a9b27 0x16a26cbc1030961)))) (q (q (q (w 0x12b2566cacd0736 0x11b42c44d99809a 0x36760cc8aa69b37 0x18ca6cfc4d30ce1) (w 0x1164304881704da 0xdac1ea85b7089a 0x361240bc36d06d2 0x26e41ae4da18a76)) (q (w 0x3696172828c9b47 0x363a6d3c44d0ad9 0x1ab26d4c63f0c92 0x9d46d24bdb97b6) (w 0x11a41c583e29b4b 0x11a617c8a0e87c7 0x76c0eb82550379 0x12e452e80109b57))) (q (q (w 0x15fe2a6857e8973 0x9540e9822f06c9 0x32b62f98cac94bb 0x12e26d6c2290c61) (w 0x1ac07c83b907c6 0x12e62c885a887c7 0xa8a6a8cd510921 0x120c6c74daf8636)) (q (w 0x36c633a8b789b1f 0x137a65ec7251979 0x276435c4db3890a 0x36d63418bcc93b3) (w 0x241c69c84ef0e81 0x244c44688170b9a 0x1dc43e48c3f1ad2 0x2b143c8879513d6))))) (q (q (q (q (w 0x195432b89171216 0x132c47f88fb0cd6 0x23141b586710986 0x367c47b8d891206) (w 0x11c404880b886d7 0x205e1828a188e83 0x18b2462c4610c65 0x243a47bc6350876)) (q (w 0x187c316436b86d6 0x242e0a78352920f 0x12aa48bc48315fd 0x358c2d24aff8906) (w 0x1ac0874c3f8b52 0x16b26b4c0f71ac7 0x199c1594d898bee 0x36e63418d009b6f))) (q (q (w 0x34c61a18d3113d1 0x243c6ddcb5306d5 0x36fe32882ac9b7b 0xaba6e0c51b092d) (w 0x11c6894dc38362 0x2d6a6e2c667008a 0x8f41a84dc78cb6 0x199c5b44dc98626)) (q (w 0xab4139828c96d3 0x31263308c489b97 0x133c6e6c07d021d 0x31ee2a88c7a9b9f) (w 0xd4a6e8c5f70b4d 0x107c1cf4dd385b6 0x2be21f0c3e1199e 0x1ec257cc3f108c6)))) (q (q (q (w 0x24e4008800b002a 0x299619e8a64999f 0x96c0f88afb05e2 0x35c3d84dd584ce) (w 0xf046694dd78196 0x334e33184a90956 0x2ac25b0c66716c1 0x19d45488a8d0ad2)) (q (w 0xa0414b4dd98636 0x9445044ddb8306 0x6b412a81d89413 0x377e33282aa9bbb) (w 0x17026f0c65716b9 0x70c1eb4de38cba 0x19a26f2cbff074e 0x19d44cf4de7898a))) (q (q (w 0xd40c5499f89fa 0x37ae2d2820b1bd3 0x89c0eb4ded8b4e 0x88c0d14def83b6) (w 0x20d20d1c5b70b76 0x2b4464c4df18b22 0x13f436b4df383e2 0x37de16281249beb)) (q (w 0x7c267eca5319f9 0x1aa43528213057e 0x37ee07982a89bf3 0x940e84dfd8d8a) (w 0x1fd414640258062 0x197c2418cf68feb 0x37de6fb814099ef 0x2a2633a82e51511)))))) (q (q (q (q (q (w 0x1a626ffc7311915 0x12f42544e0185c6 0x30b40bc4e0381f6 0x1cac369870f01c6) (w 0x7f434e4c2d8e5e 0x266451c82e30516 0x381e21683b09c0b 0x220c43883a7154d)) (q (w 0x2a9e0ac86550cae 0x2a9e55384d110d1 0xd42704c72d0d01 0xb845794e0b8eaa) (w 0x8140e84e0d8a0a 0x38461d385ba9c1f 0x21ea709c15d02b2 0x15347014e1596a6))) (q (q (w 0x38661be85a09c2f 0x2da5efc3b717bd 0x37140874e1b88f2 0x38762fc89fa9b8b) (w 0x21ea70fc5f31a59 0x134443d4e218ce2 0x2a9c42e4e219c42 0x388e3208b2a954f)) (q (w 0x2caa57ecafd093d 0x1f245ff886d0306 0x14ec1d3849d0f2a 0x134c441887110ba) (w 0x19c432086550cae 0x56466388650cd6 0x2b12436ce2110d2 0xe9c70987cb15b6)))) (q (q (q (w 0x134c42e4e138ba2 0x220c43288711c26 0x19ac32a86590cae 0x212471088690ce2) (w 0x19745a2484990da 0x21ea709c61510db 0x60c5eb48499092 0x326e64d85b897af)) (q (w 0xe6a710c7450d69 0x56c3bd4e25883e 0x14ec3594e2782ba 0x1e4424e4e298cea) (w 0x19d429d83a71c4e 0x195432b888310e2 0x2174424887f0cd6 0x21945df88691b3e))) (q (q (w 0x13f42474849998e 0x16a42fa839a9c57 0x11642bb4e2d8b4e 0x38c61758dda9c5f) (w 0x34745ca8bd31649 0x27464e8861297a7 0x19c2424c84910f5 0x38ce43d8d1d8996)) (q (w 0x29b2462c61b1189 0x195c5ad4e358996 0x38ce71988609c6f 0x1fe434c82cb1761) (w 0x19d43c987e310aa 0x13f433586551106 0x21d40aa815b02b2 0x38cc424884d02ba))))) (q (q (q (q (w 0x5645df886882b3 0x2834441415990f6 0x1d0c713887b0cea 0x3854428415982b2) (w 0x133c508415982b2 0x5761658a5a82b7 0xe9c5ab83291051 0x1344269886910ba)) (q (w 0x195432b888310e2 0x55433586710c7e 0x56443f887b10ea 0x19c42698aa682ab) (w 0x55442a887b0cd6 0x5545a9885082ab 0x1484354415590f6 0x55468e886082b3))) (q (q (w 0xca630e8c0a82ab 0x1622129c253170d 0x19ec3bd48298872 0x5560aa887a9093) (w 0x2192216c42d1589 0x196433481550986 0x36ca0aac15510ca 0x10ec313484d81de)) (q (w 0xe6a428c62d0c6a 0x11b431a4855806a 0x14745ed485d8bf2 0x219617f8bcc90c3) (w 0x28f2434c4790b0d 0x55443d487185fe 0x1dd61b6877482ab 0x163a3bbc36d0eed)))) (q (q (q (w 0x11f46bc436d86da 0x21d606d8dd68b1f 0xeea426c4c11099 0x9bc61843bb899e) (w 0x1ff626787fc90f7 0x31421cec5150739 0x199c689487f8a0e 0x28460068d169107)) (q (w 0x2be21f1c4c107c5 0x53c5754a5b87fa 0x2bae32e8ca2954f 0x172257cc5cf165d) (w 0x28ca2e2c5c50c82 0xfdc57545c98b9e 0x2bae32f8b769467 0x28d61f380331469))) (q (q (w 0x1ee450807b1045 0x2cbe27884fb07dd 0x205a569c58d15a5 0x5465848178a42) (w 0x2f6e13a8d8c96ef 0x31641128cbb038d 0x31462e481990b9e 0x9d438e8a39051d)) (q (w 0x19dc3be4ca382de 0x167c4558411188e 0x71c5ed87c10b42 0xdac37787d31946) (w 0x6642e78ca10532 0x5bc13a8c510b1a 0x22ae0aa85c90bb6 0x1df2623c67f0ef9))))))))) (q (q (q (q (q (q (q (q (w 0x311c2088c430cf2 0x16842cf81f71156 0xa641b58bdb0f82 0x6642e781c71942) (w 0x1ddc3f14c478b1a 0xe9c070829b0daa 0x127424f898d0752 0xa641b58993135e)) (q (w 0x1e0c247429b82aa 0xa6e1be837f0536 0xad419081ff1bfd 0x1a5434c83a3074e) (w 0x12744c686b318ce 0x293c4c989af1002 0x55414d848b0f06 0x31460ba828e8537))) (q (q (w 0x1d82563cac70915 0x28fc149476182aa 0x1a9c27782cb091e 0x191c2d34ca18d4a) (w 0x2ffa651c5f3179a 0x37942d04cb18f0a 0x1e2453087710f7a 0x32ee2c68b030f06)) (q (w 0x2152689c41f0d59 0x16942d38d17883a 0x23a46bcc5f31a72 0x2b143c889eb1606) (w 0x238c47083a709fe 0x134c47588f511ce 0x195c32a84d10996 0x19ac33888e50c82)))) (q (q (q (w 0x36ce0698833198e 0x375e1478d750b41 0x16da590cb210b71 0x37fe2c68de5874e) (w 0x1474639c96318e5 0x37e460a4e158a22 0x151c557861d0426 0x272435285f918e6)) (q (w 0x21bc4b18c7b1c2a 0x12f44344e158d06 0x1406e4e278a9a 0x1e842a14e33801a) (w 0xe9c25045438e4e 0x2ffc65a82a48f43 0x197c24184b09c73 0x38413e82a49c77))) (q (q (w 0x141c58a848a84fb 0x74258ac99913d6 0x3ac3f44e3d8356 0xb6c6ec4e3f81e2) (w 0x20a42c14dd984ea 0x11b428f85849053 0x11bc232800a9c83 0x15d4204857088df)) (q (w 0x2c460aa8b109c87 0x6525cec1551739 0x554364419582aa 0xe0aa80028d93) (w 0x1b3a36ac1550da9 0x55436946cf82aa 0x1cbe0aa872e8da7 0x1caa398c1550e61))))) (q (q (q (q (w 0x554377472b82aa 0x1bc60aa86f08ddf 0x31a20f0c15503c1 0x55450d4c6982aa) (w 0x32360aa8c8c9437 0x1f62127c155049d 0x55419147d982aa 0x1fd60aa87f48647)) (q (w 0x252a0aac1551859 0x762616c4cb096e 0x24ba722c069035e 0x3444884e478986) (w 0x1c640d24e498192 0x1b4c39747198da6 0x116c1248a1a9c97 0x391e6168e469c9b))) (q (q (w 0x18ba727c9a3055d 0x6a40f84e518c4e 0x18fc3258687055e 0x83c101862e9ca7) (w 0x395e36486e69cab 0x2d4c335865511b9 0x123c26d8e089cb3 0x3082704c9eb0ef6)) (q (w 0x34f272dc53509e2 0x195c4b94d3d8b1a 0x443f44e5d8caa 0x397e4ab80150016) (w 0x39862fc846b0c55 0x2022731c6d507dd 0xc546464e65983a 0xf52646c35306b2)))) (q (q (q (w 0x330a733c44f0746 0x165c5d54cc3829e 0x1e0c37187e30522 0x16e25d5c4930f1a) (w 0x1c9453082a50c76 0xc847108ace9cd3 0x12aa710c19f0c1a 0x39ae242866701fe)) (q (w 0x344a736c5f30c69 0x1a142944d13883a 0xa3a737c6a70d5a 0xca45a24e7182de) (w 0x39ce25e85888653 0x39d65bc86391639 0x17143a5c1610e95 0x31c27581249cef))) (q (q (w 0x190c07d82ac818f 0x3ec5b444eb8ca2 0x334c1e384a896d3 0x84c10483629cf3) (w 0x1bd600186f48413 0x1de2192c1e10649 0x2b8273dc5390a6a 0xaa41568ae18352)) (q (w 0x2b844474e7d8cb6 0x294c363488f8552 0x39fe16c828c95c3 0x370a740c3791cc5) (w 0x193c1644dc38cca 0x6e42e54e838c8e 0x17842f386a68b97 0x169442a85a69d0b)))))) (q (q (q (q (q (w 0x3a1e2f285e107ee 0xec2744c16f0399 0x365a1d8c7790ece 0xcdc4bf47678782) (w 0x3a2e59b89769b2f 0x25da746c0fb055d 0x14ec14d4e8f8986 0x1e5c5624e918cea)) (q (w 0x397c1d38d970a76 0x25dc26984d1124e 0xc4c20083fd07ee 0x25241ad8e8512f6) (w 0x19c4745896d1d1e 0x2fc087435b92ee 0x365e0cc8ace8f2f 0x3a3e07080e31cc5))) (q (q (w 0xfdc2f1826f08f5 0x3a1a749c5e107fa 0x19c41ef8e93098a 0x17842f185a50c56) (w 0xf7e4b189770bca 0xd6c4bb86550d7d 0xaaa262c5e70bc6 0x7fc45542ab8376)) (q (w 0x9d46cb828b063e 0x1c6c53089971472 0x5bc38e87b90b3e 0xaa22f2c5cf0b1a) (w 0x331c64848ab81f6 0x25dc1fb83fd0802 0x26c413f82aa92c7 0x2e3c74242ab8cb6)))) (q (q (q (w 0xa6a5c7c1ed12f6 0x24e4493853b09fa 0x134426584d31cbe 0x235c5c786750ce2) (w 0xff41fb81ed0556 0x25fc2d7835b0802 0xa6e4bb8963098a 0x71a155cb5312ed)) (q (w 0x235c0cc835b8bca 0xa6c45d816f0556 0x227c1ef85cf047a 0xa6e13584c512fe) (w 0xa6e14d8b3712d9 0x322a155c65d0d7d 0x59c2d343df8e62 0xa6e14d89768803))) (q (q (w 0x13162f085e70d49 0x227e2d38de90b49 0x160a45dc0e1093d 0x11e431548d78a5e) (w 0x43a5c7c95712c7 0x26a42514c8b81f6 0x299c2554de98a76 0x397e079810e94cf)) (q (w 0x286a742c07d099e 0x13444bb4e878632 0x134c136847a9d27 0x17841fe83f70bc6) (w 0xb3416b873087ef 0x3a4c1fb897687fb 0x11ee4c9898687ef 0x25ea749c9f306a1))))) (q (q (q (q (w 0x28e41464e95898a 0x9d41a887571d2f 0xc3274cc2db0636 0x19c2186c29701a6) (w 0xd6a1fbc97707ee 0xd6e2e7819902de 0x131431584ef1b4d 0xd344c9897b0f4a)) (q (w 0x249c29d83a7130e 0x130c26989391292 0x25b42f085e30996 0x19c414d88ef1d16) (w 0x9c42f085e3171e 0x7b414d81e907ee 0x23be1be8ad2898b 0x258a262c4c512ed))) (q (q (w 0x25224b1c5e10bc6 0x1824a4c9870ac2 0x38c250497b9cae 0x13f474a4b8f875e) (w 0x14cc4a44da789de 0x1e944c98e8b12da 0x195435e85330ada 0x24e46d385e30bce)) (q (w 0x18ac226865516b6 0x11dc49385e30bc2 0x258c4ab89770c56 0xfdc13884c512fe) (w 0x17840f685e303d2 0x313415041e98536 0xa6e3928a6103db 0xa5a1fbc0f50951)))) (q (q (q (w 0x1446cc44c58c8a 0x249e02883c68bcf 0x2fc249cc5d11975 0x18b24a4cadf0f86) (w 0x7a60f485e10bc6 0xa4a2f0c4f31739 0x2aa44c345e382ce 0x14ec71489579016)) (q (w 0x25b629d856c92c7 0x14b624b80d50a59 0x2c0a4bbccbf06b1 0x5bc145497f960a) (w 0x2c1602583c69553 0xd92626c37d0921 0x14fc24e4cbf865e 0x1bbc3e94d99874e))) (q (q (w 0x395e0ca85ba9b4f 0x3a2e0b582450399 0x168222ec78108b9 0x31e23c0c171070a) (w 0x65c3674c79862e 0xdec1ea4e958e56 0x3a7627d85769d37 0xd4a74fc6f10e29)) (q (w 0x3a7c0d24ea18626 0xc7418b872e9d3f 0x38460c88e109d47 0x310a752c07d1405) (w 0x18dc2dc4b1f963e 0x3aa607186ce9d4f 0x7061a881c1159d 0x88611082250b71))))))) (q (q (q (q (q (q (w 0x742014c0290735 0x360a755c19102ce 0x5ac3974d8382a2 0x3abe2aa8c489d5b) (w 0x31ae1c18c6b0915 0x3ac6394879f0a19 0x2dc221809d0791 0x15546ac4eb387ca)) (q (w 0x73410d81a69d6b 0xf3c3b041a78392 0xb6414943cf8036 0x7843a74eb782de) (w 0x16d435c41e185d2 0xa4c0ff85f08e9f 0x321c17d8c149d73 0xb5c0b98292990f))) (q (q (w 0x188c1a28b449d77 0x1ac3da4ebd8cba 0x1bdc0724ebf8196 0x2ae43b040e58ef2) (w 0xf3e1e783a70332 0x1bde1bf83a31cc5 0x1f8a55cc2f906cd 0xcc41564ec18572)) (q (w 0x2fbe0f48bee9d87 0x1f8a762c1b70b8d 0x1caa763c5df0bba 0xb5c14942418482) (w 0x19ec1f74ec982d2 0x3b2e35c86b70866 0x3ae60b78eb90fe1 0x5bc13a816902ad)))) (q (q (q (w 0x3b3e04e80529d9b 0xad633e82b50d6d 0x3b4630a85911bc5 0xe1a761c6611d85) (w 0x1e7c37987630746 0xe1e207850d0f3a 0x230a3b1c6610565 0x1de23cfc83105fe)) (q (w 0x902769c50709ee 0x148441f4241848e 0x17cc2d6424792a2 0x3b5e2908db89dab) (w 0x90410d897b0391 0x71c6de86cf0e56 0x1f8a0cacdbd032a 0x1d8233fc72b0cfe))) (q (q (w 0x3b662478491081e 0xae626d82b90f35 0x15b226dc2ff06c1 0x178c60c479b9c0e) (w 0x178e2f98a190596 0x1bde1bc83a90ded 0x56a60cc4cf1a91 0x3843644d498a42)) (q (w 0x14341c3879d0942 0x384376450d881e 0x365c35885bc8ddb 0x185415546b18332) (w 0x210429089528557 0x1a0c360865d0d52 0x104620885ee8f3b 0x19742c886150b85))))) (q (q (q (q (w 0x3b6e32385a49c0f 0xcaa565c0e11595 0x7a40f8432b83d2 0x29ce0f48a7283e3) (w 0x1fba4dcc1e91371 0x7a458047ef83d2 0x2c2e0f48b0a9603 0xbc2568c1e915a1)) (q (w 0x7a459242f183d2 0xbb60f482ec964b 0x2ec25d2c1e91749 0x7a44ee4bb183d2) (w 0x28de0f48a3693bb 0x2f12529c1e914a5 0x7a46014bc583d2 0x302e0f48c0a9807))) (q (q (w 0x306a55bc1e9156d 0x7a45fd4c1b83d2 0x24060f4890097f7 0x2682005c1e90015) (w 0x7a412b49a183d2 0x460f4801084af 0x2baa00ac1e90029 0x7a46524aeb83d2)) (q (w 0x32be0f48cae994b 0x2dfa674c1e919d1 0x7a46624b7f83d2 0x2f4e0f48bd2998b) (w 0x1fb2600c1e91801 0x7a457347ed83d2 0xf8e0f483e295cf 0x33f26fcc1e91bf1)))) (q (q (q (w 0x7a45044cfd83d2 0x37560f48dd49413 0x11ba6f9c1e91be5 0x7a46d1446f83d2) (w 0x2dde0f48b769b47 0x2b8273ec1e91cf9 0x7a473b4ae183d2 0x1d2e0f4874a9cef)) (q (w 0x223a194c1e90651 0x7a4729488f83d2 0x394e13d87e283d3 0x25ec0e28c3d0481) (w 0x3b020e2cdbd0d9e 0x3ac3da424184f6 0x30f633c8e5292f7 0x1cba729c00b0fd5))) (q (q (w 0x32c3d94ec18632 0x2c00a87e49dbb 0x96c30c8bc69dbf 0x14242a14ee1836a) (w 0x3ab63698eac8a13 0xd941b082eb1411 0x27ac5814ee3866e 0x9ac5ca8c029dcb)) (q (w 0x3ba64e587a09dcf 0x394a775c07d173d 0xcaa729c0150022 0x3bb61b0836704ba) (w 0x6f26e8c17f1ba1 0x5fc6c44eef80d2 0x60c52e8b249b13 0x223e1a1888e9de3)))))) (q (q (q (q (q (w 0x3cc6984ef381e6 0x316c2a14d318cc2 0x1d4a26ec63709ba 0xd9277ac00b002a) (w 0xbf4177832b1412 0xc9c5044eed9dda 0x306a77bc36706c2 0xd146a94ef999ba)) (q (w 0x167a77dcab71aa7 0xd140f84efd8b1a 0x2946fb81469dff 0x315c0d14f0181e2) (w 0x3c0e31c828a8347 0x3c1616682d70e5d 0x3a92781cf030d31 0x187455b4ea5899e))) (q (q (w 0x3c261d484a09e0f 0x1682775c4cf1dd5 0xd146aa4f0b8b1a 0x3c3677d8bcc9aab) (w 0x2b425b3c44d16cd 0x19040b286c7068a 0x38c7844f0f8d06 0x3c4656886ac9e13)) (q (w 0x3a9277dcefb1391 0x2b444e44f138742 0x28b607b8a2c9e2b 0x3c5e12a826103e1) (w 0x4640f841d583aa 0x3c6e0c18b1a9e33 0x3c7619f833903e1 0x1af21a7c23d069d)))) (q (q (q (w 0x10fe1e4843f0882 0x3c4278fc5171851 0x2ada314c6290c3a 0x39843538635045a) (w 0x18c2788c5f908d6 0xbcc55b8f170c3a 0x17e435286a70832 0xcf41644f218d06)) (q (w 0x6ac05180529e47 0x76c10586ac9e4b 0x223c793c2610bf6 0x316662c83549e53) (w 0xa2a795c3771dd5 0x1cba796c2d702e6 0x355478a4f2f859a 0x18b2798c5550a42))) (q (q (w 0x3bd2799c61504c2 0x4476f4ef58022 0xc9e19381f09dbf 0x20d66e1864f1069) (w 0x127279ac27f1b85 0x292c2cf4f139e26 0x2adc78e8a509e6f 0x3c5c0ec4a518606)) (q (w 0xd9c12e89b89e73 0x28246014f3b86c2 0x3cf679d82fd05de 0x692193c32d064d) (w 0x19945f641a58446 0x35a62678d68865b 0x37ea740c37f1d01 0x8a40e84dfb9e3a))))) (q (q (q (q (w 0x6cc0eb4f3f956e 0x3d0e11286109e83 0x31aa7a2c7771091 0x31ae3dc89eb0b1a) (w 0x16120fec1fd0515 0x2c340f84f4788c6 0x9ac5804f499e3a 0xe9c4ca849c9e97)) (q (w 0x34042f98eda9e9b 0x3d3e38b87789db7 0x1ae27a8c4610c4d 0x3d127a9cacf034a) (w 0xdfc1be8e810daa 0x1cac1908eca9e8b 0x7c0fc86d50d9e 0xa3c146840f056a))) (q (q (w 0xa641b582750922 0x2b3c0d286ba856b 0x3d566628362834b 0x3bdc5d2825105d9) (w 0x142c1728ba8974b 0x27845ff4ba99702 0x2e844564ef78f42 0x3d665a988bc9eaf)) (q (w 0x1e827adca0d1181 0xddc1f24f5d93c2 0x3d8627f8c1e9ebf 0x383c26245318a62) (w 0xa5479f4e0f82f6 0xabc7078f1c9e7f 0x24440348a2d035e 0x9fc07980d70196)))) (q (q (q (w 0xb845ba4e0f90fa 0x2d4c7074b758cea 0x32c45d94e0f9eb2 0x134c6e64bb3916a) (w 0x18dc2c58b089b9b 0x2e327b1c5bb1eb3 0x5fc5994f6589fe 0x142c4bf8ae49ecf)) (q (w 0x2dd44214f6985c2 0x3ac07889109ed7 0x3dbe77388f09edb 0x3dc629d84fd1719) (w 0x21f47b780d31ed5 0x3dce30c85c29edf 0x3b9a7bac5130fed 0x9ac1314ee790fa))) (q (q (w 0x3b9e77388f084c7 0x29960f88afb14c9 0x762717c1511c5d 0x3db27bbc2550356) (w 0x137424e4f7981ae 0x19cc5ec896f074e 0x1e443e288010d32 0x2dbc36b8a4f0bd6)) (q (w 0x15542b3837d1606 0x373c4944f7b9306 0xb842858f791ef6 0x3b8c4784f7b9086) (w 0x383c43e836b1ef6 0x3b8e0698f6f1306 0x33a418c8c5912dd 0x14cc29a844d1436)))))))) (q (q (q (q (q (q (q (w 0x399c661857705aa 0x1db43d387c51002 0x17a42f685eb0eae 0x2c0c5b786d7149e) (w 0x53c285887d06fa 0xe847af4c5985c2 0x264c4fb84a10916 0x266c3fc87ff089a)) (q (w 0x53c28582e10d3a 0x20c31b8ce29ebf 0x1ef4400845b0d32 0x1e9c3c48a4f0aee) (w 0x53c28586d70916 0x90c1aa408385c2 0x30f450d831919c7 0x208c3d787a50eba))) (q (q (w 0x3dee22684770aee 0xb542dd819f1435 0x1e443ca89990f92 0xf944b783a10942) (w 0xddc2ca8f7b19d2 0x17ac73d870f0106 0x14e47af85e90bda 0x6fc4ea8d470a66)) (q (w 0xb840a7850b10fa 0x256462c892900fa 0x3dbc4c188431dc6 0x383c46c80d306d6) (w 0x1b3c1c2808299d3 0x17b42f58e7b0e1e 0x2e02041c5390a6a 0x20c34e87ff13ee)))) (q (q (q (w 0x2dc2041c2e10a16 0x20c5e187a713d6 0x256462c814f037e 0x3dbc4c188431dc6) (w 0x38c07080d306d6 0x20e70788d919d2 0x20c478887d17a5 0x1622041cf6f1306)) (q (w 0x2adc51d470f88f2 0x154c2a4809f0fee 0x21f46ac847916c6 0x24a47bc8dce9477) (w 0x2f4e2a987f696c7 0x3bda62cc3831d61 0x37744b7878f1d56 0x32c4884ce984aa))) (q (q (w 0x33a46eec07300d2 0x33a6494887d156e 0x1fdc755c5531e8d 0x1aa435686850bf2) (w 0x13bc758c15b19d2 0x2442771c98112b2 0x32c06b82951c7a 0x2cfe0908b3e9c7b)) (q (w 0x244459f885d0fed 0x95471e807300d2 0x21764c0887d156e 0x1ab434285f90fed) (w 0x2604755885d0d52 0x3b8c06f885d9476 0x28ee4ac898109de 0x33a414081cf052d))))) (q (q (q (q (w 0x29e473b86330b8a 0x1e841d0896f0c2e 0x2c0c3c189930942 0x154c2318c191252) (w 0x3ac4288851d0fee 0x217642e8980839f 0x32c06b8f011221 0x14743fb8553167f)) (q (w 0x33a6069885d0a22 0x26040e780df1302 0x38f251dca3b12b2 0x156c3fb4ddd9bba) (w 0x2adc12a8ddc9c7b 0x163479b4ddd90fa 0x13144b78167091e 0x17a42ad8ef917b2))) (q (q (w 0x37744e489fb0a52 0x13fc43e8c7f1e42 0x210c29889830d06 0x3776244856701a6) (w 0x26a629d89a9093d 0x13bc27f8a311085 0x26046ee8a3a9463 0x37767748b029477)) (q (w 0x28ec47882f91e75 0x20e43e80831302 0x25bc1d38ea51251 0x75c7a084a100a2) (w 0x24443c180691326 0x32c0c180d716e2 0xf5251dc95912ca 0x10d426e8e810816)))) (q (q (q (w 0x1a7431b86771bca 0x127417083a70d32 0x20047a0896f074e 0x1a44c98a610ee2) (w 0x1e24527850b16ea 0x2dc442189110f06 0x2d8c06580d301ae 0x256451d80e101c6)) (q (w 0x25940c188d906d6 0x76c18c834e89bb 0x1a7420a82011436 0x1c1c4008a7b05aa) (w 0x1e3452780690eba 0x14e406b8b711222 0xb840a78d4713aa 0x60c06580d31086))) (q (q (w 0xddc36b420189fa 0x45429c89e2869f 0x330c34c869d082a 0x1e9c4008a7b0256) (w 0x1e344f58a4f0e0e 0xb840a78b711cb6 0x80407080d31086 0x23641b584dd09fa)) (q (w 0x3b9c04189651c1e 0x35c7b6885c822b 0x1e844b7420189de 0x1a44c98f4116c6) (w 0x35c24789110f06 0x259406581830402 0x376c30081f08403 0xe847928ab717ae)))))) (q (q (q (q (q (w 0x1e0c03489930942 0x35c24789111eda 0x210c27f80cb10fa 0x2594100895901a6) (w 0x2d941e142019302 0x6ac0518f251e7e 0x8a40a343c3956e 0x15e459f87f689bb)) (q (w 0x192c35485110a3a 0x3d0408783c3052e 0x373c06b891100d2 0x60c06980cb10fa) (w 0x15e659981f08787 0x16ec55b858b1bb6 0x126c0eb81910356 0x1e9c7a0857112de))) (q (q (w 0x1e0c4f5806914c2 0x53c06b848f1222 0x256427f80cb10fa 0x210c24c80df0786) (w 0xe6a1e1c18301a6 0x2ccc6d1441d883a 0xbe47188a0917aa 0x260410083c311e2)) (q (w 0x20c4b28183022a 0x264c252408390fa 0x376c5ea8578822b 0x75c0ed8227156e) (w 0xf0e0708e808403 0x1a62252c0eb0fc9 0x26e41b0457992fe 0x21765df80828b17)))) (q (q (q (w 0x263446182cb04c5 0x19d429d8f690af2 0x34c4188e5909fa 0x233c27e86d71012) (w 0x383c46d88c91626 0x98e42e85930106 0x25724bfc4fd1d21 0x397433549e3941a)) (q (w 0x28ee2d0858d1413 0x3cea53dca0d1259 0x3da42bc88e70596 0x25fc435883d0a16) (w 0x1a452a4b338cea 0x295606580d70f5a 0x29540af82951e75 0x20dc48f853111c2))) (q (q (w 0x13143354a559666 0x2822599c5790596 0x5dc00c83d7074e 0x16841f785ed0e26) (w 0x18dc33b859d19ce 0x383c1b581bf1666 0x2c0c3c487bd0106 0x13f436b876d1cce)) (q (w 0x59c51d459d86fa 0x2c0c3c487bd0b3a 0x20c1be89e309fa 0xfbc5c786d48b3b) (w 0x167453d4a3b9312 0x217404180d314aa 0x1a43da426384c6 0x2cdc4b8459d80e6))))) (q (q (q (q (w 0x29ee506898494ab 0x14ec52ac98714a9 0x2c0c3c1899314f6 0x256c069884509fe) (w 0x20c42e82631256 0x217607587a284c7 0x3d8a599ca0d12d1 0x75c4698191074e)) (q (w 0x1e0c0348a611e82 0x142c06b8b810fca 0x234441881830196 0x1a468c4b639192) (w 0x19047164b658f46 0x12242688b650622 0x25444bf8b32971f 0x3bc45ea4b339242))) (q (q (w 0x142c5ba8b0911ce 0x2f5e33a886b107a 0x1a47928b2511c1 0xe840b28bd516ea) (w 0x2c2441b87ad01be 0x13f44bf8f710f0e 0x25ca584c67517ae 0x1a47a081d71c22)) (q (w 0x3d64506892d0faa 0x13f4247878314c2 0x2e3c5998b0913c6 0x34c5b180cb01ae) (w 0x2c26707808304c6 0x2ccc26880cb16c9 0x2d8c58481830302 0x98c0418e0f01a6)))) (q (q (q (w 0x13fc3c38a7a8303 0x25c41d38bbf12b6 0x211406b87b51e82 0x60c065859d01a6) (w 0x98c0c0892b12ce 0x1b3c73d41818106 0x20c6cf818084c7 0x29646f78ab68303)) (q (w 0x19ac2628671021a 0xf5429a83c28b3b 0xe9c4c389890f42 0x33b42d043c39e12) (w 0x2c9630485c29613 0x19c2599c9ed1605 0x162c47049c39386 0x24b441b891f0a62))) (q (q (w 0x1adc189836096c7 0x14c429d89af11d6 0x21044a986370f06 0x34f452684911cba) (w 0x19545b1865706fa 0x34c14a8bbf0cd6 0x16740bd816702be 0x20825b1c0830302)) (q (w 0x53c0a688e916fe 0x254429d84ff13de 0xe9c069883f177e 0x195432b896912be) (w 0x57c5b189210cd6 0x16760c080830b3a 0x8060c18a590401 0x1cc03483751599))))))) (q (q (q (q (q (q (w 0x16740c180cb0402 0x20c6cf81810912 0x6063928d708107 0x1e2a2cec9e11bfd) (w 0xe9c6ff83d50c12 0x20863a182a28f17 0x16a42d380331c49 0x2784320866a93c3)) (q (w 0x19044f04a598306 0xebc0d08ba2959b 0x28ee4c98a3a96c7 0x254a3fdc3ad0ff5) (w 0x2efc4594b65966e 0x3d6a5c7c8bd16ff 0x1e825c7cb8f12fe 0x22b445b88c7132a))) (q (q (w 0x265659b88b6918f 0x22fc7078b8f114d 0x2e3e04188bd115a 0x2f5e33786551181) (w 0x33b67b880df021d 0x22f25d6cbad0915 0x2e844598ced17ae 0x22fc45e8a0b00fa)) (q (w 0x2e3e5c783cb0106 0x59c0c8805503ad 0x2c3c3c78ef7118e 0x1e3e45b88ad116a) (w 0x231e0418bbf1179 0x20c45e8b370f1d 0x2c0c7338b2e8f1f 0x1e5436a89eb0ee2)))) (q (q (q (w 0x261c7a680190f22 0x38407189951a7a 0x229c1b5853b0f1e 0x231c45988bd1c1e) (w 0x20c58788ad116a 0x367c04188bd1eb6 0x10723c7c083117a 0x190459585a5030a)) (q (w 0x1a3c4da8d390cd6 0x367c24488bd0b26 0x20c5c788bd0f1e 0x107608d87f68107) (w 0x1e3e58189cb1e11 0x364a463cb270fed 0x272e0df882300f6 0x37e2593c01b0921))) (q (q (w 0x160a5c7caaf046e 0x32dc60d4bd78a42 0x33b65688c7c996f 0x2df26b8cd7315a1) (w 0x1e5456d87c9101a 0xeb42a0860b093a 0x2d4c5df88ce96fb 0x1e2c2f48bac9b27)) (q (w 0x1e0c530837d0b1a 0x376e58187890ee2 0x3bac752847314e5 0x3ac427781ce9bdf) (w 0x1cc0348374839f 0x60c06582011656 0x383e5ec896e8403 0x147c7ba4e118a66))))) (q (q (q (q (w 0x17d41c585ac9c4b 0x38c62998bd89c5b 0x264c6ee8e11093d 0x38f26eecb030f06) (w 0xcf478b4e118ac6 0x39de27185289c7b 0x18ca5d6c37d1759 0x14747294b6796ce)) (q (w 0x18044dc4e918a22 0x1e82758c6a706c2 0x2442771c37d13b6 0x9841428e45004a) (w 0x21f40798dfb1b86 0x2cb43a14dc38362 0x37ee13a831b0546 0x1b3c722c1751489))) (q (q (w 0x2aac6c24ee79da6 0x3b9c555c5410746 0x3b9e1be80e101c6 0x344774cf6d021d) (w 0x24a42b389c500fa 0x25ee078897a9de3 0xf9c1f584370791 0x3bde30485c48793)) (q (w 0x34de2a083ad1a6d 0x2b6c3bc87a10ee9 0xde42a0853f0ef6 0x37ec48287430e92) (w 0xc6c33a82750546 0x37ee1d48e628ef3 0x3a02792c6e30519 0x200c2488ae509ee)))) (q (q (q (w 0x3845558f250f1a 0x9d416d877901c6 0xa8c74b87428ef3 0x3a5e13a82db0636) (w 0x127273ecf1d1cf9 0x3c42524bd197a2 0x6c45ff896e894b 0x1e6c24e4f378322)) (q (w 0x2b6656c849e8f37 0xb6c5154f3b95ca 0x3cea7a0c4fd1e7f 0x3b9c2bc4f3b8a76) (w 0x16762ce89869dcf 0x2b127accb9b06e1 0xc547434f5b9d96 0x1c943b882a31cce))) (q (q (w 0x29143c6878902e6 0xdf427d84f10922 0x28fc73f4e8784ea 0x3d8e13a8ae31ebf) (w 0x3da61be89db130d 0x203a7b7c2270379 0xb5c5ce4f719e4a 0x3a04597848a9eeb)) (q (w 0xb346778a2f0e62 0x1c944f5880d05ae 0x1e643c88adb1e4a 0x2b145be80e101c6) (w 0x20c13a831b1bd2 0x1dc41e14de9874e 0xf0e3c187891326 0x3ce26d3cda70bdd)))))) (q (q (q (q (q (w 0x244451681af0672 0x3ce6068887d0192 0x3ce403480c91221 0x2de44218f3981a2) (w 0x3de604189810cea 0x19d416d8ee70ef1 0x2c744218e971de2 0x243c7bc88d904ea)) (q (w 0x3a5e4ac80831302 0x3b9e4c185551a61 0x3bc64ac88f11d2e 0x296c32383c50b81) (w 0x25bc32e8bd90c2a 0xf2c24c85931dc6 0x76c13089dc9ef3 0x3de44b281851b56))) (q (q (w 0x15547b680f100e6 0x260c4ac80df10fa 0x2e026d5c8f11d2e 0x24a27afc2751ebe) (w 0x36ac6f7c9c51bde 0x2c326d5c9591de2 0xdf46a84b0d867a 0x3441cd8d8912ca)) (q (w 0x256472083cb0912 0x3de623187f69b13 0x35545868d8903e1 0xb6c43e89590aaa) (w 0x210c13a8e971306 0x23c477888d91ebe 0x37bc6d580831302 0x3cfc0414d8992b2)))) (q (q (q (w 0x36244c08dab89fa 0x11b43fb4d8991e2 0x160c41485491bdf 0x20d44b74e978b12) (w 0x20d624e83a1074e 0x9d458e8b011085 0x9ac43e8cbf11b2 0x123c4f6856c9de3)) (q (w 0x2604778808293db 0x182458b4d899b12 0x14ec71486950ada 0x11ac31a4b178cea) (w 0x3bc607988d89c53 0x36227bdcb531b11 0x34943c14f7d977e 0x68c6738f4e9eff))) (q (q (w 0x35420d1c5390a6a 0x247c467837d04ea 0x20c7a0808305b6 0x25727a7cd891b3e) (w 0x19ac48f86550ef2 0x36ac1b588cf1b3e 0x3df40418d891e9e 0x5d436747799ef6)) (q (w 0x339c58480e11cf6 0xdf42c68ee31a56 0x2c0c3c487bd0f1e 0x25fc47a478f89fa) (w 0x367c470866b0caa 0x239c7bd88c31b12 0x26123bccf7d0ef2 0x19ac4b886551bd2))))) (q (q (q (q (w 0x24ac7bd88db166e 0x3df44ad8d891b3e 0x1de63bc88f31226 0x376a584cbbf12a5) (w 0x2e9441e4dab8a16 0x2e9667f8dab10d6 0x2e94584cb371611 0xb945d54ba59386)) (q (w 0x8dc5854bab8a16 0xd941b382fb05da 0x36ac5d5883c9b57 0x2eae435859304d6) (w 0x134408780551661 0x3b8c06f83a706fa 0xdf46a24dab9612 0x376c3488baa9e9f))) (q (q (w 0x36ac46782751e9e 0x2c242c68ba506fa 0x27143388d888d23 0x36243bc80830d22) (w 0x2e9617683668d23 0x20041358b171411 0x26bc4f587a7149e 0x1de427e8b030f06)) (q (w 0x34aa5d5c6911b12 0x1e3c1d38ee30346 0x298404181bf0b1a 0x2c0c3c487bd0f06) (w 0x1a446de8bab09fa 0x367c59b89228347 0x2eae1358cbe8f1f 0x1fe43d28809162d)))) (q (q (q (w 0x32fe33a87e30ef6 0x9d465f8a251259 0x13f41358bab1192 0x1a446cf878f0b1a) (w 0x36243bc81a30106 0x1a4659b88408347 0x2eae0af816103a5 0x3d2a65fcbbf12a1)) (q (w 0x376e1358dab9756 0x1b8c2d381670521 0xb945d4878d0bd2 0x9d46d5883d1702) (w 0x2d4c1358bbf119e 0x25726d5c66b0c82 0x36ac33a8f7b977e 0x2c5a6d5ccbf141a))) (q (q (w 0x2b6c4cc87a5101a 0x234a58bc7911326 0x3df629d897f130e 0x9d458e8b01106d) (w 0x2c5c7be8d9f1192 0x2eac5a984fd166e 0x1dc0ed4b1784d6 0x1164148882702ce)) (q (w 0xb943c683c30dc6 0x9d46ed884715c6 0x20c5068e5912e6 0xf0e6c4877904d6) (w 0x28346edcd9f1259 0x2c5c59b83c31efb 0x36243bc80831b56 0x7620d1cdbd0346)))))))))) (q (q (q (q (q (q (w 0xd94117823716ce 0x1e544228771174a 0x25c41d3898716ae 0x256c29d826b166e) (w 0x1de46cf892b177e 0x29ec0d188811b12 0x398a0d1c1a31b12 0x25ba1e1c3af075a)) (q (w 0x641eb47799b86 0xb34392877102ae 0x35443c6878905ae 0x2c5e13a8a450922) (w 0x265c4d787151ea5 0xa3c1bf87350006 0x2d9e18d8275148a 0xa3c76c801f0921))) (q (q (w 0xa326c4ca3913d6 0x1dec394877f059a 0x68c3478a3918d6 0x20842c6808304ea) (w 0xa9a3bfc08304ea 0xeb40708319033e 0xae470486d50e62 0xa34628848f059a)) (q (w 0x27ac3bd8c6b1e5a 0x9d40d1868f1472 0x1c32153c58d0106 0x5e427881130df6) (w 0x38437082d7059a 0xa34147848f0002 0x9d451c89eb1b12 0x3bdc4b746fb9ec6)))) (q (q (q (w 0xa3c16b817898d7 0x13c437b4179851a 0x124462c848e9b57 0x316651c89eb1cfe) (w 0x123c250801f070d 0x2b6c73f828f0922 0x1d0c3a48a3913d6 0x20221c3c2750546)) (q (w 0xe1472248499092 0x2b12704c6d51b87 0x2df47658f5315ba 0x20c0df83ef1cca) (w 0x215e42b849e95bb 0x1e6c2c6819f0cfd 0x264c3d382a11e5a 0x1e0c4f587250dc6))) (q (q (w 0x3d4a33fc2750f1a 0x26bc56286b90b6a 0x1e4c38a85b59326 0x1e0c0ba87250006) (w 0xc6c2488a450f1a 0x1e6e4d480e101c6 0x32540b381511395 0x1cd4307821b051e)) (q (w 0x1e4c0c885b50e32 0x1c5418d8275037e 0x2b122dac90f0006 0x27ac56d880f056a) (w 0x1d0c3a487251472 0xfbc56e8b7d0b6a 0x1c5436a83830636 0x20c3cd83850006))))) (q (q (q (q (w 0x38448780e3037e 0x19fc24742b59352 0x1da415a84f10b6b 0x1e6c1c286d50d9e) (w 0xf2c4878083037e 0x26a407080e30636 0xb5c0ba8e4a856b 0x19fe13a8d51148a)) (q (w 0x1e841d08df112dd 0x10740a147198942 0x264c3d08778883b 0x24a41be84910f06) (w 0x18ec14847699d0a 0x1da44ac49cb949a 0xc6c62c88208ed3 0x208613a85410a7e))) (q (q (w 0xa8c3d083130f39 0x1e0c16587251326 0xdf42488d510f1a 0x49c2908583138a) (w 0x2f8c247479d84ea 0x1cf41be8a4f138a 0x210c16c8e7f1aa2 0x20844c1879d0f43)) (q (w 0x20c3b488d904ea 0x14cc48781a30d1e 0x14743fb476992b2 0x3cf4478479d8a22) (w 0x75a5f1c87d15bb 0x210c16c89cb02ce 0x113402a85850a42 0x1dc479b83d507ae)))) (q (q (q (w 0x1e0c3c486e314c2 0x24a41be84910f1a 0x126c06f85331b9e 0xf524e5c95917c6) (w 0x2f5c2c289c5089a 0xb643b888430a42 0x25642488d510f12 0x117c28887f69be3)) (q (w 0x24a44e28ba70b06 0x9d46f8837d1c8b 0x1da424d89cb11b2 0x68c041895917c6) (w 0x3a1c6ee47698a66 0xebc5a049cb921e 0x44416441a18342 0x19fc32280bd03aa))) (q (q (w 0xc640c8803f0336 0xa8c15284a10626 0xb2c16687251326 0x35443c6878302ce) (w 0x21f44878491148a 0x14cc62488d904ea 0x14ec4c181a30d06 0x2f43be403f8106)) (q (w 0xc5436786810226 0x1a3c2c6877f0342 0x383c04182750346 0x39ec39687290dfa) (w 0x1f401f8383070a 0x243c7b189cb1252 0x236434185350a72 0x68c29d89831892)))))) (q (q (q (q (w 0x23c201fc0830a66 0x184a05ec87d1dda 0x2f644b789bd19de 0x1e0c3928a611306) (w 0xfbc1c1848b0f1a 0x9d448787df165e 0x126c07180e11c12 0x312446c80bd007e)) (q (w 0x14e429a89830d06 0x20c29987690a76 0x36ba01fc90f0346 0x3bac49440bd84ea) (w 0x12440eac37706fa 0x256424f879113d6 0x27145d343af807e 0x124233fc9591252))) (q (q (w 0x210a340c37d1efe 0x21f479846fd9aca 0x264c41a472981be 0x1da61be84910f06) (w 0x12443c189931e25 0x37c3b489291e56 0x351431b81a48ed3 0x1cbc38a85e919de)) (q (w 0x26bc00186d30d5a 0x5d416582cd0e4a 0x35443c6878302e6 0xc6c13a8491148a) (w 0x117c2a487f6834b 0x271433f8bd70e2b 0x14840d2837d1252 0x35420d2c959121e)))) (q (q (q (w 0x69442182d903aa 0x236413a80e301c2 0x20c0df89830ed2 0xebc4ac803f0346) (w 0x147463d87f6834b 0x3abc4ac41d58a22 0x1dfe0d181a50ed3 0x1e8241ac5fb03e1)) (q (w 0x236413a85550e52 0x68c04181a50efe 0x68c56e83af12b2 0x3ce446c41a590fa) (w 0x210c39280bd075f 0x260c24f85310f32 0x18a41f247298106 0x2404793843f19fa))) (q (w 0x1a0c43e849901ee 0x1f4794807d0cc2 0x1a04248892906ee 0x2e343c884ef13d6) (w 0x68c394887d093e 0x87f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(16,15975186632399147565061),(17,62871669684270893469147278),(18,96768366002309),(20,954875284611965065),(22,125355601207437),(31,614069340512605507951981682773),(51,972888033719361671),(61,1117003217700716560),(65,6235476935654773530676),(67,14315015698960621871108),(94,11437553318590417379350),(96,104463672172686),(99,116010960257179),(114,2150158270771006118239627001348102),(138,1860038328989564950),(142,9224371956933029240979),(170,28317776298909169624835092882556359134184931999748),(171,28318010464902690997973752619012672195767316824068),(172,1139548159779242141),(173,15101296841),(174,139102985756733),(187,10773132750418941878276),(188,762659319474267695125717385220),(192,1950163645703274518),(197,810742502202318980),(198,1026915284316102788),(199,1026919682631049348),(202,3300654586388159914529773949965984495220867076),(205,1148557009710989502),(208,3800421122591674253319),(209,9297920179767735935061),(210,614069340512605507952048791637),(211,6004321182859828938078344638955526),(220,819750800968704134),(221,1035923583082487942),(222,1035927981531652230),(224,6491138615640223706682639711019045),(226,421971238626510478211339006128324262019076),(231,5132063715992114001716446677868566),(234,9408979024653548527837),(240,307041168638452088749129302044),(244,76473819180403598646591638),(246,886458763716739087169086742566),(248,102266259734690),(250,114859759342597481028755488),(254,11363685274753373192237),(256,139103590326441),(260,130305081458861),(272,13208337187768711503919),(282,8191282194922742087814),(288,1860040526267899959),(291,9335079443514820132892),(295,32038895664264827462058000),(297,936844941103079560),(299,869296994543485073),(305,2150175607069896720337864199553028),(318,1396163716931960851),(333,1072180899449401205105204060198),(339,38092271007425860452061776398172516583101939769350),(340,104465886920854),(341,140204511649982),(344,2892073),(346,22655516833573431242963266131716831567428968783927),(348,15053110685878018875453),(350,968378385771675798),(362,1711436584052023325),(374,869298643609600157),(376,851279847053607069),(384,257520848017045989606124191776),(389,1135012671898681500),(390,76169411023214990914322596),(392,16712122593),(401,38085074315869460290191404),(402,38085074311363111413989420),(403,869299743725289634),(404,77078356160925530878091426),(405,1148524020670759074),(406,1040432131384664214),(422,38388006895679902000398401),(423,229261395591253),(429,38387195256937462955900969),(437,1491011),(438,216060880781411),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(451,11327819764938919069062154810039256542672960528406),(452,972894631259349128),(461,954875284611965060),(462,1139531116745236680),(463,1026937276964839556),(471,136350784528438),(472,2150187984958800258232302042628102),(477,127008694149255),(479,999917878962151559),(481,2150190460839210870385628521054212),(482,963883583378350214),(483,1035941177416278150),(484,69521204585161854402232454),(487,27038940069584979865303311522569000223425096204294),(495,33551602663459632861003820),(496,71637267500358471861739718),(497,1031448024156020871),(503,15053020595190753755202),(505,923326993851793540),(507,122060287959238),(508,932334193106534532),(510,15089914069593136472110),(511,986377388634980484),(512,129757741858853),(513,119860593524899),(520,1639370194458026028),(526,74961592098329422049026198),(529,9408979024651333779644),(534,12618144956902162440271),(543,22655316126871629072339185744775767008651466252310),(557,262470492148165809933201719312),(558,262472305868950137102397882384),(559,123709555335369),(564,139101174407337),(567,1013429776952729733),(573,1860043277261791305),(576,9224480046622218576019),(582,29319919527918515213860896),(594,100065692647478),(596,999917878962077846),(599,1148536666665328775),(604,127008962543780),(605,16711950551),(607,136905708200137),(610,135802303979684),(621,139101174481053),(622,999896435800588430),(623,8523368657784919367830),(624,15827855906080555753498),(629,118211661512887),(644,20937491106743615037808528242502025245),(646,255926110522955363508267945759817825448700082483412996),(661,1135030266232471708),(662,623989487689483388551901577412),(664,4685909891720541642781),(673,311992929976338370547801489474),(700,37783433323425292444311612),(703,9408852908468806017232),(709,106115489956002),(711,1121518367436087446),(716,15385134052158273372197),(718,33249297426095927156465737),(730,19887856751218137450925598265332196665540905888299389695729670),(738,130857387475110),(740,13208364209366676987945),(741,4990062091780815668180820811907206),(752,21104030009139818081447655068085469228),(753,11364333886019655467061),(754,89767428043307229095829545),(755,9076770979996205637767),(759,1639370194458083372),(760,1639378441399271468),(771,1135037413527748780),(776,1648378493358686254),(777,1648386740299874350),(787,1144045712428351662),(798,235303676428338),(831,1139547058924683336),(837,1148553160883421371),(840,136899667476508),(856,59489240672820323180530519413730222121),(865,140203706269886),(866,113260906021007),(868,1751936540138848260),(869,12544920962998821724245),(870,1860014135639719955),(871,1787965337157812228),(872,1860020734655873062),(873,1823994134176776196),(874,1842008532686258180),(875,229254349103172),(876,1878069770264739893),(877,563017030879117397),(878,31133308234815862091358230),(879,20737392725),(880,1878028534149201939),(881,3547445),(882,563017029805318204),(884,3350793),(885,1148555359436914878),(886,15827698258650301939731),(887,1751958533056086060),(888,1769972931565568044),(889,14352044320389790793794),(890,2435213424755130548228),(891,2150158273491421285300415744196626),(892,3350807),(893,4649841502959057529394775042506392101605146630),(894,1139547058119974940),(895,3350811),(896,2629917),(897,27808430103906763799765004),(898,3514653),(899,3547421),(901,3318049),(903,123709823844497),(905,3350821),(906,9150598493086139646153),(907,3252519),(908,846825948721449252445187809302),(911,3547433),(912,3481897),(913,257515709381291302889053274120),(914,3547447),(915,14499618272979467206722),(916,345768094287532509011959823151766903988246),(917,1783483730447679532),(918,14942340130748496445506),(919,1819512527466643500),(920,1842030525603495980),(923,1544788004810915872),(924,3121461),(927,9335079442970970595496),(928,923334691171475592),(930,3137847),(933,1040433780048076967),(935,115457101710114251841454119),(936,9408947493957323702462),(937,756685010740740136),(942,3547457),(943,3219821),(944,247610980104290664207699984388),(945,9408695262138332397718),(947,9076838537839242788999),(948,1148557009844887648),(951,3449161),(952,3481929),(953,3514697),(954,218259904036963),(955,224307217989731),(956,136351724150886),(957,229256362475570),(958,237502699683890),(960,107598235323386772274356229),(962,2941269),(963,4685909894469455093830),(965,7261914798103529965190195475718212),(967,16710942792),(969,11437553318590417379366),(971,14496718984),(973,1416234810301726839448864548010531077642166312),(974,1139547060267884750),(975,9334903781686459678748),(977,1026900988382969956),(980,257520848090887012944982867976),(981,3514721),(982,900800198816596040),(984,954843394345042004),(985,864771401797632064),(986,1134987379439861884),(988,3416421),(989,3449189),(990,3481957),(993,2941225),(995,3449191),(996,3481959),(1002,1143994578694602878),(1004,37480722140567033904218156),(1006,963850593599782998),(1008,14496743557),(1009,227057339220018),(1010,819735405523927094),(1011,1035908187637710950),(1012,1008886589873487968),(1013,810728206269186100),(1014,139101174423714),(1015,1040435979809554582),(1016,107605761626497342771732521),(1017,126034354072493372836585513),(1018,6247244621162532862840330510188548),(1019,136354073264332),(1021,255044968012293734397450125334),(1022,125909182521477),(1026,3137857),(1027,136351724003460),(1035,1139536614907093149),(1040,11602052036812857837147773500882048117333452824598),(1044,123709823844559),(1045,1040455772025577638),(1050,1139541010336301218),(1060,1724948482848677938),(1062,127008023060627),(1064,1144044063160664238),(1066,954875284611965093),(1067,3468379733113528795158),(1069,130857253478605),(1070,1026903737162039396),(1072,1139534415280054460),(1074,1139548160047718557),(1076,123709958062225),(1078,1148557009174192318),(1080,139101979811997),(1082,12147802196),(1084,1139548160584810669),(1085,140200686092433),(1087,1878069770868924493),(1089,972895730301067430),(1095,9408663730893022838934),(1103,8707894651362471149736),(1109,118210252169382),(1117,1540282755446136851),(1122,140201625723056),(1123,77078171576400550393643165),(1131,623989790068521253647528067228),(1135,9371972920119111884869),(1143,881444743842984925567394422825),(1147,15839387824),(1148,1013431976714764495),(1150,1148541614803321039),(1154,4685896380920115945494),(1155,129756265054383),(1156,140200685994159),(1157,11806353092076257116189),(1158,103366241173637),(1160,136349240836228),(1162,1026924081684324520),(1163,1108005919353659542),(1164,257520848017045989605989679112),(1171,1035941177416278183),(1180,255046176864326375480163336233),(1188,272378244514577812723161440294),(1195,1724935288440676425),(1201,38388006954235494054682697),(1206,12987079838376689066064),(1211,29319919527907518755242016),(1213,138548599619708),(1215,38388006895679902000422967),(1219,1540287703718486089),(1220,1540287703919812687),(1221,1107989974220185750),(1222,1720444885033271358),(1223,8301971695703124467847),(1224,9408812373322977894598),(1225,3383639),(1226,136901278089268),(1227,3383607),(1228,3416445),(1229,37782916796576829731733536),(1230,37783433354953239219109968),(1231,38388006945224996063715360),(1232,9335043396581027332258),(1233,130857387319462),(1234,140203706269907),(1235,13023973324872827199510),(1236,4685909891719199383574),(1237,140204713017564),(1238,140202229817554),(1239,3383679),(1240,1121500773102297223),(1241,981885336094474395),(1242,1067452076055625780),(1243,139104798736604),(1244,106115691282594),(1245,14094442945646938538046),(1247,136903760969800),(1248,14563311688),(1249,16710893640),(1250,14563409992),(1251,2892061),(1252,140204712886460),(1254,3468402264857574424644),(1255,3121473),(1256,311994441502525245713119985710),(1257,1148524018187550862),(1258,3579091739247999451158),(1259,4685909893919564873760),(1260,38387453493361538668937248),(1261,23019036740),(1262,1148544913472061602),(1263,16711999704),(1264,1031448573710500004),(1265,136904231075936),(1266,2548021),(1267,140200014823574),(1268,140200014921878),(1269,3416405),(1270,436900847076155472),(1271,3579091739247999762464),(1272,2892097),(1273,2629941),(1274,11400380605617169367072),(1275,3449173),(1276,792725353370058887),(1277,140204713017532),(1278,8191327264457543041159),(1279,14093884496543291547703),(1280,3579082728199984545824),(1281,1013428676904665224),(1282,19647332235249081842450464),(1283,5637570588),(1284,16711139430),(1285,119309091799092),(1286,2089209),(1287,12953551017),(1288,75264118746180302954217619),(1289,136905774579798),(1290,16711876791),(1291,16643686452),(1292,139103590645948),(1293,262470492037476332793191841836),(1294,16711868617),(1295,7933005284632488460420),(1296,1107986125593690175),(1297,1139548159443738805),(1298,17114341552),(1299,139104999931965),(1300,139104998891581),(1301,563000536660934709),(1302,104465886945415),(1303,1720444883154198590),(1304,76473782579654369976492117),(1305,1148544912331382946),(1306,8412688191692790612104),(1307,105015844151461),(1308,3416373),(1309,562164084513662868524595261468568260329476),(1310,139101979771037),(1311,2793781),(1312,187470289715236),(1313,382843355279015972),(1314,382843355413258276),(1315,14564270166),(1316,14563328072),(1317,2924885),(1318,3837377684775725727780),(1319,3514709),(1320,76471531784143406464516246),(1321,1148522920622260386),(1322,103372455857528427296514121),(1323,9076770979995400429718),(1324,9187509989583680348329),(1325,1148556458747240655),(1326,106114617516196),(1327,1013428677844189334),(1328,3383655),(1329,2941285),(1330,77075957791451526288654493),(1331,74357129233564150579642518),(1332,9335052421375286984858),(1333,9335065933273479381197),(1334,17114800344),(1335,140202833805520),(1336,1139548159779184797),(1337,1013428677374435525),(1338,95119098544264),(1339,12953567401),(1340,139102180974761),(1341,138555176239228),(1342,968374537145335958),(1343,130853494923400),(1344,139101174366365),(1345,3121509),(1346,1391681012522254396),(1347,4612235508163488948260),(1348,14020097521897922011165),(1349,118760745910417),(1350,314474552304843223513463930918),(1351,11437553318590417354790),(1352,38385793119740276106379296),(1353,38388006841624610300231709),(1354,2109531549725444853037173026586632),(1355,9371954918370892693659),(1356,76775054650753708889129102),(1357,1031448573777617060),(1358,972890232944361608),(1359,37783433282875301464260644),(1360,37783433305389451108974621),(1361,274854729019115366590001463342),(1362,235851553103942),(1363,4612235510912603635741),(1364,11363649245956354228265),(1365,38388006850639506874834999),(1366,257520848090832965900962103304),(1367,1148557009711120606),(1368,38387896201690914952200230),(1369,139102919516317),(1370,1067449880321269896),(1371,1139514621721690274),(1372,139101174407344),(1373,38388006895683748747452445),(1374,1589839396126556220),(1375,37783433305410893599178784),(1376,1387141674270367780),(1377,13134635782615975370788),(1378,1540300898059345990),(1379,31435465893739874790965256),(1380,792726454156796037),(1381,1396163717401862163),(1382,1112515016270610596),(1383,1396149973036736550),(1384,1139514621251829917),(1385,107598235332395619655786537),(1386,38387896215219308503482400),(1387,76774980764688875326193806),(1388,209463274037270),(1389,3514711),(1390,1139547056509304896),(1391,89464348029142593159110694),(1392,631424986976139917556459077794),(1393,186923486978077),(1394,1711437685778513980),(1395,106115154329757),(1396,29319919527907518889558048),(1397,9408979010357816631458),(1398,19647332235247982129479712),(1399,2398355985748044693536),(1400,1071976571437711533),(1401,37783433305411993916112928),(1402,15973613741),(1403,4685909894469454970912),(1404,31133566403654604560826376),(1405,1148555905367113890),(1406,3468379729264902455318),(1407,9076798003793396162710),(1408,106114684567709),(1409,1531279404817883209),(1410,1035941177416278159),(1411,4686035991409455538205),(1412,16710942816),(1413,1135037963283333292),(1414,1148539963320803478),(1415,8412616116498780954676),(1416,7748194942241065255946334895611948),(1417,8412616117598292582454),(1418,1878069772278210637),(1419,95042366073926825979998525167760428159367376059645958),(1420,12987079838376621506589),(1421,103366375415972),(1422,562996686222671901),(1423,479138676634403133196872564140243677446176),(1424,886458763938104537795170590758),(1425,940942028867007175288410374204),(1426,1108012517094113391),(1427,186922681049093),(1428,3579051200253008281629),(1429,139103590695076),(1430,27985092676),(1431,123314344747336099095494722),(1432,3837305613436785819656),(1433,1589826199973699657),(1434,22818627669),(1435,2040039),(1436,1720444882952634419),(1437,1531277205324800068),(1438,2810165),(1439,9150584979537874296988),(1440,3210048751039303434262),(1441,1148553160883396798),(1442,1148557009711120574),(1443,1396146124611698710),(1444,38388006873149807557795872),(1445,89464237222577360865640456),(1446,1711436584052031539),(1447,1927609366165815349),(1448,936843839980814476),(1449,2039991),(1450,1445708812874547232),(1451,4685909891720541683741),(1452,936835043887792261),(1453,16712122581),(1454,16712122569),(1455,9076838540034976899143),(1456,16711868599),(1457,31435871731106798842855431),(1458,136904230879328),(1459,11601806712279461465529372473527417322357162917894),(1460,999917878962200759),(1461,11806208974137992675345),(1462,8302025743849005637831),(1463,37782916814591228576866364),(1464,1531360224895541333),(1465,136901949841586),(1466,572025877857574941),(1467,981897982156251301),(1468,563017029335293981),(1469,15973589168),(1470,4685941425714160590910),(1471,136901278040116),(1472,186925366026269),(1473,139100369068205),(1474,12953567407),(1475,936845491261546632),(1476,3137895),(1477,1607853794636169276),(1478,423388948346871830),(1479,631425893818114609917518667938),(1480,1148555360443572414),(1481,1040432131183132807),(1482,12953493677),(1483,139100838273117),(1484,31435871794173688314118182),(1485,1107994922022486151),(1486,314470321470415540720478142508),(1487,1013428676904648840),(1488,16711950537),(1489,257522661221262928768196198422),(1490,869291496784019613),(1491,1139534415280054473),(1492,4612235516961259692061),(1493,11812544675),(1494,32644834507279763912695881),(1495,139104999022653),(1496,12953551010),(1497,564555063376437202752754843686),(1498,123709958062287),(1499,123709555400912),(1500,123709555400911),(1501,1013428677374484637),(1502,1013430327178879133),(1503,2040033),(1504,106115624198311),(1505,12987070831177568526368),(1506,106115489874065),(1507,8781474434586324025489),(1508,9224227824150620029085),(1509,9076811516241478590614),(1510,139105000005820),(1511,1108012517093875847),(1512,12618428712819435954246),(1513,1117016417613070540),(1514,124807187701924),(1516,140204511650014),(1517,238047958835236),(1518,8302021240249378193558),(1519,1040457422434017446),(1520,99135754491495030840434705),(1522,257522661221276439567078309910),(1523,999903582626168977),(1524,936845489248206983),(1525,14020088513048594579485),(1526,1107986125795221654),(1527,76473819180408546650243222),(1528,13208364209916567396390),(1529,1040435979809628310),(1530,15975173135897138167840),(1531,122058073038998),(1532,855784546394038422),(1533,9408663735841026490518),(1534,1013406682913538184),(1535,13208332683068834390054),(1536,1148544911525945506),(1537,106114684649634),(1538,15237474531176885067814),(1539,125909249663177),(1540,123709823844447),(1541,1139516821281816738),(1542,1135011022027219100),(1543,1108016365720871110),(1544,123709554417757),(1545,1720444885033402430),(1546,9408947485158747242658),(1547,17114259637),(1548,15101313225),(1549,9408947485157673500834),(1550,27985150037),(1551,23690182741),(1552,436900847076155424),(1553,9408956492909435797708),(1554,108202698242201285109932073),(1555,136354408882380),(1556,981897982156210240),(1557,14094708658021262041135),(1558,14564368470),(1559,1144034165945630846),(1560,140200686092464),(1561,208924121587772),(1562,208915598762076),(1563,972895730905170070),(1564,1711436584052031547),(1565,136353871487108),(1566,1860055372157902903),(1567,8449626707038980866180),(1568,1148557008100319415),(1569,37480722203628425615786028),(1570,37480722203628425615786033),(1571,7261835529744121302002566739337252),(1572,140204712902839),(1573,1139542110049312935),(1574,186923755413577),(1575,11437229051170506792998),(1576,1387164214124494853),(1577,1711436584052072507),(1578,1148547662855405744),(1579,13208337187768711176199),(1580,4649874171561947415719870738372883278991892530),(1581,108202698242201286787850313),(1582,140203236393136),(1583,13134568226422474448964),(1584,980480551227314684194674253890),(1585,968378385771675814),(1586,37480722217145821701881905),(1587,210015244607582),(1588,519972560299795235629690440237428496515116),(1589,1117001570380013670),(1590,140203236507838),(1591,108312969494662),(1592,9335165015761937146024),(1593,1026940575633997924),(1594,1148544913740783817),(1595,1603340298196131908),(1596,1720444884026400827),(1597,1148557009711014095),(1598,140204712624301),(1599,140204712566957),(1600,113811265822860),(1601,127008023109777),(1602,106115624304813),(1603,77078097798422107887255709),(1604,269902968788186869195566759980),(1605,118761685704840),(1606,1000352269719158943043713048608),(1607,1108012517094252719),(1608,981902380337037398),(1609,7969961829224622252167),(1610,38387453479834795660148768),(1611,1139547059999326365),(1612,1139540462862303419),(1613,314470019275912684102266372134),(1614,9150557956290641444996),(1615,1139548711078707404),(1616,9335178530951952506916),(1617,139103590383780),(1618,76473634929162033890295970),(1619,1117024114731335884),(1620,8523368657784785150088),(1621,136354073288905),(1622,139103590383803),(1623,9335178503470605254818),(1624,12581143384562709635110),(1625,9408947493957592137926),(1626,2941239),(1627,1148553159809269922),(1628,122408425186410819356295234),(1629,2109625644956638050465994297081897),(1630,1400689310483333182),(1631,136904499298400),(1632,140202162446514),(1633,12987070831177568362525),(1634,106115355779234),(1635,2040023),(1636,9297978721614351212598),(1637,19647332235249081641074710),(1638,7969930301278451204229),(1639,981901280825409620),(1640,13023869716791220813832),(1641,69823657410009289765077124),(1642,1720444885033402462),(1643,1148555360443285679),(1644,140204712829133),(1645,114360954527884),(1646,140204511772847),(1647,792713258406576263),(1648,871608923411475773052359835680),(1649,96716463925156081618386961),(1650,7261894951168312449307894763348000),(1651,107599010100150317097787465),(1652,76473708689095288541069436),(1653,235851418869828),(1654,9408978983966718836893),(1655,11437445232199360462895),(1656,13208337187768711651407),(1657,1765480330611507246),(1658,936845489248256133),(1659,1148538315999994054),(1660,14020088513050138124341),(1661,1076486768202145926),(1662,9408979019151762096290),(1663,16711950519),(1664,139105000005852),(1665,524947029589566525060372570244),(1666,125907840303268),(1667,125908041703600),(1668,17114800353),(1669,9076798002144061571255),(1670,139102986404013),(1671,229256563695645),(1672,4612122919273993863197),(1673,139101979844796),(1674,7785431311700773118084),(1675,995412079304810661),(1676,14496628871),(1677,14496702599),(1678,2040021),(1679,7674638263315883761800),(1680,9335178527112722612397),(1681,125909249466541),(1682,227055460081686),(1683,136900472782888),(1684,136901480038575),(1685,31133566520768538924982345),(1686,129757876101284),(1687,2535556245424471096730552237522982),(1688,17114579127),(1689,129757876101316),(1690,9076770979996407218326),(1691,314470019275912684101796749334),(1692,139104932896988),(1693,1148557009912316094),(1694,3837386693624247951396),(1695,463926292661215268),(1696,227054990180374),(1697,15200585535083281694728),(1698,3984965149814424248388),(1699,4612122917624860639254),(1700,139103322054813),(1701,186923352809557),(1702,169328817659957),(1703,38386973832974677473501213),(1704,382843355748802610),(1705,17114579119),(1706,140202632142998),(1707,1860056471602651206),(1708,123709958094993),(1709,1013423728363954326),(1710,17114521813),(1711,140202833731774),(1712,8523368657784919343254),(1713,118760745910407),(1714,139101174309021),(1715,17114341545),(1716,123708548505735),(1717,8523409190731657060485),(1718,140203706294462),(1719,17114456254),(1720,9408979023550211178653),(1721,140204713099439),(1722,2924853),(1723,9076770979996205965462),(1724,9335174023513498091720),(1725,549493034635927602),(1726,1950094376806252576),(1727,92919873806472),(1728,140202632405182),(1729,11806353092076256960529),(1730,14093884498192558989367),(1731,15680200877151237996552),(1732,8458012418422933938065183569231878),(1733,1878068121399910453),(1734,238047824592932),(1735,9076798003793396162695),(1736,1121518367436087431),(1737,16710893622),(1738,76472380410940788137238660),(1739,11437445230550093045801),(1740,12618144960200965808201),(1741,123709823844557),(1742,314467903397401868480129982505),(1743,2040009),(1744,115457101809195093984813111),(1745,869298093988085922),(1746,1387177408398270493),(1747,32947139744644019507281964),(1748,1130525566757953671),(1749,17614238568164834107939210088591933458),(1750,1071986467646464175),(1752,572025877857476637),(1753,1139547607808778304),(1754,140204712960188),(1755,7932955736241568268438),(1756,140204712960220),(1757,2039875),(1758,67),(1759,1108001519562055830),(1760,9335065929974743187652),(1761,454910295300022277),(1762,972895729294164103),(1763,16711852215),(1764,1441256895997812796),(1765,93096364764195256132927541),(1766,136902687924374),(1767,123708548391062),(1768,125909249401001),(1769,11806479192865823432736),(1770,9408654726442077364369),(1771,31435797993673398306619428),(1772,38388006895667805359087654),(1773,139654687866952),(1775,1040435979809603750),(1776,16711999689),(1777,1148548762367180998),(1778,108202919607636519910301769),(1779,136905708282069),(1780,1884585850332614061993090432069202265453895735),(1781,71335072983966311997833381),(1782,8707894651363075195048),(1783,1117016417277452494),(1784,344406965894811509973193246486279414521906),(1785,76473265944715673285705885),(1786,1878069770600489028),(1787,67103426629301357362954382),(1788,9335178522162974015650),(1789,17614096576439607659686152916426702852),(1790,927845989125062799),(1791,108202919607636520111628361),(1792,14020088513049064284205),(1793,1013431976379072695),(1794,15385147558008279416877),(1795,140203236565158),(1797,1855518784765788208),(1798,37783433305411992103944221),(1799,1148555360577765478),(1800,140204377366732),(1801,140204712976574),(1802,9408979023552828940388),(1803,1148541614467629239),(1804,107598235323386772274618404),(1805,1013406682913554568),(1806,140204712763580),(1807,139103724937380),(1808,4686022490505305563183),(1809,139104798679204),(1810,1117016417478754461),(1811,140202833797265),(1812,129756131041456),(1813,186925366124629),(1814,125907840344228),(1815,12986944727637813633041),(1816,140204511649887),(1817,116560313417863),(1818,17114800341),(1819,16711999701),(1820,255046176679795867854066466838),(1821,9408839397120100843670),(1822,1148522920219582626),(1823,123155436830816),(1824,123709957972125),(1825,1585320401457225760),(1826,9335169517714578079816),(1827,136903760986196),(1828,16644284550),(1830,144294679032498808326202026140991415001134),(1831,9076870067982288863382),(1832,76775497444674020832575662),(1833,981897982156111924),(1834,130855843766437),(1835,3991977687542609296293890848450006720660520964),(1836,16711139382),(1837,436899197473169440),(1838,136905774579814),(1839,14497013896),(1840,139104194502857),(1842,25703448661),(1843,99135754568063921825587268),(1844,1072180899670766655730818007062),(1845,999917878961954963),(1846,139103590547632),(1847,76473265962750964663812252),(1848,1387164214124494889),(1849,123709823836368),(1850,68725181423645),(1851,8265145769249046364316),(1852,4503229787095005882048728666259588),(1853,119687567288493311217205314),(1854,9187302802008508219542),(1855,1387144422915194909),(1856,2150158272886700121074969509773318),(1857,1022421581635739802),(1858,123708548505769),(1860,89464348029142593159110664),(1861,89464348029149190027550728),(1862,1108003718115508390),(1863,2150158273491163044391432973639684),(1864,9335065932723052249140),(1865,1391648023146627120),(1866,17613609726801645310645872814238875652),(1867,136354543141080),(1868,4686035980413466746928),(1869,99135754586074471910154310),(1870,12986944723789992796192),(1871,262474118076930293647676858374),(1872,1441256888481579040),(1873,14905541226988472623148),(1874,123708548628649),(1875,13208422760010325221414),(1876,119989097627488584571437060),(1877,15101296847),(1878,17614319630945720442027993338986151940),(1880,9335178527110910673058),(1881,569517103277375175066670735496),(1882,140202833838225),(1883,11363649248705133223965),(1884,7383678602129042596359145750175785),(1885,1387164214929825837),(1886,140204712976559),(1887,9298064336189712793724),(1888,122105418783589787358388268),(1889,1148524020133937302),(1890,9076838540037124972679),(1891,27716837426),(1892,1387144422915153961),(1894,3456788386828252150479121295447848218536230916),(1895,7305658333200229924999),(1896,140203236565190),(1897,119688268305299409180672066),(1898,139103590449316),(1899,1148557008570163357),(1900,841829452995819740649658302468),(1901,139103590645956),(1902,864790643251118144),(1903,981897982156128310),(1904,127005875363985),(1905,3800484190580992712726),(1906,1878056576125411401),(1907,136354542837886),(1908,136353938473092),(1911,8486322024707429556361),(1912,16644235318),(1913,1148518521837527202),(1914,981897982156013608),(1916,9408965512753543741602),(1917,9408979010358152175778),(1918,13134568226422474448932),(1919,1148522920823586978),(1920,8191336267255731339399),(1921,114859316620739711664037924),(1922,14905446628856040955950),(1923,9408979019701920637090),(1924,1540278906215915527),(1925,13134550211474074664996),(1926,77078356178959722744291490),(1927,77078356124915427704283293),(1928,9335178513917307953314),(1930,9408979009255553384605),(1931,102266461036706),(1932,783720904035377307),(1933,1031427681043259561),(1934,105015642783906),(1935,76472712479359561232523328),(1936,9408979001009685995682),(1937,9408965480865357775002),(1938,238048294379570),(1939,1139531663615008904),(1942,11363649248705133297709),(1943,122105418783588687511142444),(1945,1148547662855119017),(1946,1040432131384615062),(1948,136351724150941),(1949,38388006895682650913603606),(1950,139101174309026),(1951,563000536660975669),(1952,563003285440045109),(1953,1648378493358686271),(1954,4649878254950370722152727866038996305474371590),(1955,123709958095055),(1956,67102135280663800927461526),(1957,106114214805661),(1958,31435871762645741338132488),(1959,3984965149814424248393),(1960,9372022476213258363054),(1962,869299194305134754),(1963,1121520014353563700),(1964,74356280534697629862477956),(1965,555404300388668855364121599219730037096510),(1966,1616848896913907734),(1967,4612068860133533720605),(1968,194070312558621),(1969,3579051192005798830109),(1970,3579091736499086139414),(1971,1139536614974136489),(1972,3800484194429417726025),(1973,9150287691929185067073),(1974,16644235396),(1975,1035927981732978822),(1976,210560503685170),(1977,1108012517094187174),(1978,21103746035594396545697033529974014005),(1979,96218609942663),(1980,1117016417277452492),(1981,139654687866976),(1982,16711139400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fe21f8f651085 0xa3c24882b90b31 0x3cb43988b8d051a 0xc5418c86e313d6) (w 0x127c42b87990f22 0x1abc21f88d904ea 0x68c34780830e52 0x27ac57186fc8573)) (q (w 0xae4478849f0f22 0xae60d2803f0346 0x135479c82b511b1 0x3244888069021e) (w 0x260c298884301a2 0x37c24484990ace 0x18547308e10856b 0x3b0221fc68317b2))) (q (q (w 0x28f47084599862a 0x35444b782cb17b2 0x18a6341837d1ed2 0x644247878517e1) (w 0x29fc0ec84ef0c12 0x3da4494807d1e4e 0x17ec1308f3312de 0x1a0643e88d9111e)) (q (w 0x1b8c1468ebb1e5d 0x2624597848f0f1a 0xa9c3a1879119de 0x18a4494843f12de) (w 0x370c42186d30daa 0x9d47b180e301c2 0x243c0d180830d02 0x2b7415a86af01be)))) (q (q (q (w 0x68c01f81a50572 0xc6c1c3403f90fa 0x10c428441a58a7e 0x293c2508d4b091e) (w 0x39fc39a873d1326 0x243c76b82a79086 0x260c778827512b2 0x243c3478ef1034a)) (q (w 0x13bc76d42b592ca 0x123c1c3c3770573 0x1c643c889eb0922 0x259446c8dcf1252) (w 0x3c52218c1a3007e 0x260c6aa82a70a42 0xad42188275034a 0x21f4487868f0106))) (q (q (w 0x14cc4ac81a3007e 0x34042368c9e854f 0x25942c282b59d56 0x3c7422481468863) (w 0x17cc2318a790c56 0x144428e84498fee 0x14cc4b2887d0862 0x2562218c0df11b2)) (q (w 0xae424744a19c8a 0x1c440bc873d149e 0xddc250837f0da6 0x9d407180e11be2) (w 0x14cc153849b0862 0x25944878083037e 0xa9e4ac81a3007e 0xae668086471655))))) (q (q (q (q (w 0x27ac5c683870921 0x7a21c3c49f0f22 0x17cc35282b902fe 0x12741d389288573) (w 0x185c4c98ea512de 0x123c31587830882 0x144428e87f708c6 0x21f42f982b909de)) (q (w 0x256446c838701be 0x18d43438f168573 0x21f42f982b51a02 0x128433f8714856b) (w 0xe1e4ac8929138a 0x148442186df1cfd 0x9d415a843189de 0x259404182a70572))) (q (q (w 0x2b744ac81a3007e 0x231a153c87d0346 0x1b0436186430c4a 0x1aa42ff8ad1068a) (w 0xae6341887d0d4a 0x186c5e68f0f1655 0x12867b681850d06 0x2b440f8860113f5)) (q (w 0x1fdc2508d55161a 0x210c15c85270a2e 0x260c62488d91ec6 0x68c04185330a76) (w 0xa9c01f896510fa 0x14c41d788428943 0x193c59543af854e 0x3cc77989e902fe)))) (q (q (q (w 0x68c46c83af1306 0xebe01f896510fa 0x19cc1658f7113fd 0x68c13a8d011432) (w 0x20c250803f12ca 0x3c5c48344a1875e 0x23da284c2f515a2 0x17cc2848cad1e2e)) (q (w 0x149c28b87f70a13 0x21f40d184a10cff 0x3d8c421803f12ca 0x128604182a7075e) (w 0xae435285ff1c21 0x19fe33f82b98d06 0x3d8c42184a11306 0x21f40d18083075e))) (q (q (w 0x2b74153803f12ca 0x1cc201fc87d0346 0x3dcc0f842a799c6 0x3c74159864f0506) (w 0x31244c143af8cca 0x782250c5330a76 0x20840d241e183f2 0x1e5c07887d4834b)) (q (w 0x134c03e80d11b9a 0x3ac07887b28d03 0xb34677872e8dfb 0x13442c3471185ae) (w 0x1c665a988d28e2b 0xf5c1ea845500bd 0x1b543b686e707de 0x2c5c6e18c590d92)))))) (q (q (q (q (q (w 0x17e13a8dbd1d02 0x69407180e10936 0x20c0df85410a7e 0x6966de81a30d1e) (w 0x1dec35d85b30f25 0x2b6c33d8725101a 0x127402f87990f22 0x38458483a716fa)) (q (w 0x270c0d2885701c6 0x6fc6c982750636 0x68c01f868f0106 0x69636a877680bf) (w 0x35446bd837f06fa 0x23442778d0088ab 0x18fc1d38f690f0e 0x14ec59b866b0e32))) (q (q (w 0x17c0d1803f16a6 0x14ec1be879a8b67 0x257c711866a8dcf 0x37a45b38167166e) (w 0x26a407180e10dce 0x36ec04181bf0b66 0x17c29d81a3007e 0x2d4c6cf88c88b67)) (q (w 0x1ca601f85b30e33 0x1d9459785b507dd 0xc36a86cf0706 0xc6c29d8dc30f36) (w 0x16d64d480e101c6 0x20243c9874f0939 0x16d437d87430f22 0xfc6dd81bf16fa)))) (q (q (q (w 0x38c18d85b30a76 0x1ca4041805f1352 0x17e01f85b30f1e 0x16ce02f8e59007d) (w 0x37fc2998609155d 0x2cb43c887c5093a 0x1ca61d3865506fa 0x3dea3a7c9c50cd1)) (q (w 0x2cdc4b94765941a 0xfc02f8a088ef7 0x145c2938c2e8eff 0x25a44428d010a12) (w 0x1f142f4878a8f0b 0xdf45968d450eda 0x19ac31f87850b1a 0x3d8c4238d9f125a))) (q (q (w 0x68c01f805f0eca 0x28343bf80830b66 0xdf4596405f807e 0x23a46b2883e8347) (w 0x14242938f1e8b67 0x2caa284cf3d1a72 0x1904284876582be 0x1e440d185b30cd6)) (q (w 0x14261d38b57158a 0x1d942848f3d1065 0x68c2d9866b0c82 0xe9c5ab8ac50f22) (w 0x23d44428f3c8a13 0x1426284866b0caa 0x142447588731e79 0x217c79e4509966e))))) (q (q (q (q (w 0x14243bfcd9f11c2 0x2efc4358f3c8a13 0x1e145df88e68f0b 0x283442345098a12) (w 0x1e2e50688f48f0b 0xe6a3c7cb53119d 0x367c44847a1800a 0x20ce5308c469043)) (q (w 0x5bc2f2828f0e6a 0x13ec247488f84ea 0x354439e83cf149e 0x3b321e7c275051a) (w 0x8f40e388c782da 0xc7c1e782cb06be 0x1e446cb8ac50626 0x38c6c487430e3a))) (q (q (w 0x223c0cc827501c2 0x19ac31f886486bf 0x6641af8afc879f 0x9d46de853b1042) (w 0x68607181a086bf 0xd7e284835f1385 0xf3e41683cf1131 0x68418f88c7051d)) (q (w 0xf3c0cc8d9704fa 0x1e4439286e30346 0x9d45ab8ac50f32 0x95c68143cf874e) (w 0xbf417782ff1806 0x23de5df889690cb 0x264c53086b10939 0x134443546b1932e)))) (q (q (q (w 0x8a431f89a10cda 0x13bc1b383610d52 0x2406146848f0596 0x23dc35887350f06) (w 0x14241af83a7079e 0x340a1afc2751b7a 0x21cc4328159178a 0x18fc32b810f0fc2)) (q (w 0x56606f831109a2 0xc460b7837d1485 0x293c24f8c11091d 0xf3e39a873d1326) (w 0xb2c3c6818106c1 0x5641e7828d1202 0x9d4144848909a2 0x2b120acc3cb16ca))) (q (q (w 0x1cd433d89930dee 0x6061468d5108aa 0x2b142478dab0921 0x1cd439e8993149e) (w 0x1c9412088c6879f 0x18f2120c78d0f06 0x13c433e86f7154a 0x2b8c247849105d2)) (q (w 0x1b243bb874d0482 0xa3c0fc816d0daa 0x3840718181079e 0x60613a83110a76) (w 0x1b8c14681e1051d 0x13fc18f83210f32 0x6045c68857093e 0x564693853b04ea))))))) (q (q (q (q (q (q (w 0xd7c6de85090d1e 0x606520848e82b3 0x195c4a98ba11245 0x22420f0c9c50cda) (w 0x2b8a0fcc89b1bc2 0x115639e82e9949e 0xb2c17f828d0d22 0x5b40d282408c7b)) (q (w 0x1e34371828d051e 0x8f40e641a584ea 0x124400d801f06ce 0x1c7431e81a51db2) (w 0x21020d2c2751b12 0x26ea120c8371bc2 0xbfc1b086a90626 0x13ec1d884330482))) (q (q (w 0x2b8c24784ef09e2 0x264c4d78a4f158a 0x5bc14787350e7a 0x38429d8275034a) (w 0x136c12041a581c6 0x2e3442b84ff0626 0x69629d8275034a 0x7e2120c2b10399)) (q (w 0xd7c0ac81e1034a 0x2c9a0accdbd0a12 0x72439e81c5149e 0xc7c463828f038e) (w 0x36243a1871d1b2e 0x223c0cc82751b7a 0x71602583c4834b 0x28620f0cb3711d5)))) (q (q (q (w 0xa343c382cb09de 0x3840d283cf074e 0x6846de853b15fa 0x223c474819904ea) (w 0x1244094850c83f3 0x1b8456d828d091e 0x1d2429f8a3913d6 0x38413e8afd0e86)) (q (w 0x30a21afc2750002 0x21842c188290a92 0xa3424782cb09de 0xe9c35887350f06) (w 0x239c268835f034a 0x6840cc888f03f2 0x9d40ac888b03c2 0x5666de85090d1e))) (q (q (w 0x234a0d2c16f1a79 0x7863358b370cb6 0x7820fcc45917c1 0x2f34468435f82b2) (w 0x19ac31f865b0f3e 0x1c641d38f6916ae 0x364c1af81590a76 0x1c7c419415982b2)) (q (w 0x5bc2cf87c10f6e 0x2f421afc2750b1a 0x1cd41b289930456 0xbf4605828d1372) (w 0x2d0406f8eb10596 0x69413a819912d2 0x229444288dd074e 0x18fc32a865b1cba))))) (q (q (q (q (w 0x5642848f7d0cd6 0x1afc222819a834b 0x19545ae419b8d06 0x5640d2878a8457) (w 0x696505867082b3 0x31c40d243b185f2 0xec4335863f179a 0x227a1d8c1590a12)) (q (w 0x26e226dc593136a 0x143655c83611706 0x2c3c4438cbb116d 0x2f341e58c71116a) (w 0x195c31f86a909de 0x136c5d9463d8cd6 0x221c45b88a70332 0x196c31e82fd05f2))) (q (q (w 0xec433586410cae 0xec60ac85090d1e 0xec426dcdb31151 0x1ac76e415982b2) (w 0xec606b86fd021e 0x142651c87b91d71 0xdf4188863b1499 0x144477a431182de)) (q (w 0x1a461b48e808c7b 0x1e2437187bd0fe1 0x8cc15446e18f1a 0xa4c0ae87f08def) (w 0x16e414f86ba8dfb 0x1e443e28809093e 0x288c2778c1c8e9b 0x196c46a8d8b1172)))) (q (q (q (w 0x1d3431f85df0bba 0x17742ed85df0a76 0x195c4b5865512fa 0x160a3bbc65b11aa) (w 0x123c49284ef099a 0x1d343c18de50a66 0x9d46c58ec70f8a 0x177e2ee85db0bbe)) (q (w 0x1314353820f0b15 0x25542ef88b905f2 0x25f44b588d50eee 0x18fc32a86570cb6) (w 0x56443b88ed0cd6 0x131630b85c482b3 0xeba2c5c4550525 0x166c24843af836a))) (q (q (w 0x174c79e889a8bbf 0x21cc33884d31246 0x134c448474d8cae 0x173c338877f0eef) (w 0x19ac0ac874d0b9a 0x1dfe6cf8d788e9b 0x195c320848912be 0x134c6bc89208f3f)) (q (w 0x20ce33886410ba2 0x215e44c84d31af1 0x25a42d983a716ad 0x19c426986551242) (w 0x20cc42b84d31af2 0x564244879f0ce2 0x16ce3a6866b0c82 0x19c44e283cb1af1)))))) (q (q (q (q (q (w 0x12243a685b3197e 0x22ca2d9c66b0c82 0x367c470474d9eae 0x1dfc474479f8b9a) (w 0x19040ac84890f3e 0x19ac2d9865711d6 0x32ac30b862a82b3 0x28c0f845b38fee)) (q (w 0x138e27187f68eff 0x65e071819715f9 0x1fb23cfc87d1761 0x6dc488483390fa) (w 0x218627f884290af 0x16a217cc2f90a19 0x26e2286c3930312 0x118431a486585fa))) (q (q (w 0x1a14662838b16ee 0x32b432385a70b4a 0x21b2454c5f3179a 0x4a437646238c46) (w 0x9d42478d89051a 0x1f24623412993d6 0x9d40b787470e42 0x21b643e8f3c8ddb)) (q (w 0x286473784190c69 0x21f44dc48b98be6 0x1e7e0ac879e9203 0xbf460589011709) (w 0x1e7e0ac887d0f3e 0x302c17e832b0c45 0x1e3473487828c47 0x11cc7364901891e)))) (q (q (q (w 0x26d64dc8f54920f 0x302a4ddc5d30621 0x33124dec62d0c32 0xed426249cb995a) (w 0x2cb42cd8292898b 0x28263cc87910dc6 0x23c20a4c0df0291 0x7a20acc79f02b2)) (q (w 0x32920f4c6471ece 0x1a1434f87f7076a 0x145c2d9469f90fa 0x145c35445b38d5a) (w 0x185c0f887f70d0e 0x1e7e51e887d0c32 0x2d6234fc63f0d3d 0x1e41f2839f0142))) (q (q (w 0x13141da822704e2 0x145c65587f70c66 0x17ec3cf869f0d52 0x16cc51e83490912) (w 0x5642988843147a 0x260a1cfcde1070e 0xe7c6f083b5887e 0x131619e81f0873f)) (q (w 0x27ec7098ebd0bf6 0x9d40b781808b67 0x1e7e59b89288d3f 0x37844b2439f873e) (w 0xc1c07983ae9447 0x564298884315a2 0x96c5c343af90fa 0x29e603c84771483))))) (q (q (q (q (w 0xc6c57681511046 0x210c46c8ad104ea 0x260c1c38531075e 0x21f445e816f087e) (w 0x288c16581591bc2 0x393a1cfc79f073e 0x26bc7ad43af8cca 0xa3c36a87351326)) (q (w 0x241407082751b86 0x18b23cfc53b0636 0x17a41af4905844e 0x134c334863f0d4e) (w 0x25a44b988dd0b9e 0x173c1af4a23925a 0x248449188c906bf 0x29b44fd85e909a6))) (q (q (w 0x2572511cb531446 0x288a53fc92d099a 0x282c5364a23873e 0x288e51188c1154b) (w 0xc6c55cc6ed1b2d 0x9d42e788d295bb 0x5bc24781810dc2 0x1a7e34f88d28dc3)) (q (w 0x31cc1d0846107c1 0x234426985171b3a 0x13bc370895f107e 0x1a9c35485e90bf2) (w 0x2c3e0ac85310912 0x2c3e587863f16b9 0x24844918add1191 0x17a427786e095bb)))) (q (q (q (w 0x365a370c6a70d52 0x9d418d8e7f13ca 0x257c468824713cb 0x1d3c31f86a90dc2) (w 0x5645a98add161e 0x394a370ca23073e 0x1aa41f0851708c2 0x3984417863f0d4e)) (q (w 0x282c30485310cd2 0x14ec6ce8c9b0742 0xc6c2c685cf0912 0x2d4c453819902b2) (w 0x22dc3a688ad116a 0xf861cf8a230dc2 0x2b44183861d19f9 0x1d362e78efc8dc3))) (q (q (w 0x328439d85e90f7a 0x18aa511c16f0526 0x8cc4824b0f8c3e 0x248c1158972920b) (w 0x19a431f8a22962f 0x3d8c6b88836964f 0x217c49688c90caa 0x5641658b2709a6)) (q (w 0x2484115896896af 0x2c9a115cb1716ae 0x1d3c32a896914fe 0x8ae165822b162e) (w 0x9d427d81970f3d 0xdac4b588d30d3e 0x288a0cbc16f0a76 0x19a431f81970596)))))))) (q (q (q (q (q (q (q (w 0x1d0a0cbc15909a6 0x6846cb80e11b12 0x234413a831b1352 0x2b741b5819712be) (w 0x13bc247419782b2 0xa2c39e8a4f02b6 0x5bc469895304ea 0x28e4094469f9446)) (q (w 0x35243a18749107e 0x9d418d81a11b2e 0x1a7c4af88d112a2 0x2b740cb874f0c7e) (w 0x5645a9836b0456 0x4a61f082cb073e 0xd4c0cbc8051671 0x204a115c31b1522))) (q (q (w 0x2b44115815114f2 0x56429d8531105e 0x229c456884f0596 0x56c22f8e908457) (w 0x230411588b3099a 0x2d4c4538199154a 0xf8409488ad116e 0x138c3604129873e)) (q (w 0x17e467e8a530c36 0x21f44fd86a90bf6 0x3122115c6610d06 0x210c51e83e19c22) (w 0x2e5c24744e385b2 0x1cf43de8a4f0e9a 0x56427182930e76 0xe7c4b788bd02de)))) (q (q (q (w 0x210a271c12912ca 0x138c16586e10b16 0x22f44b2816f10fa 0x4a44c187690252) (w 0x1ef4621874c89c7 0xa3c0c0873b09e2 0xb5c166819504f2 0x5bc5268383070a)) (q (w 0x310a0cac5cf0b1a 0x1ee43f8848f09e2 0x65438e8a3913d6 0x1a3c5628989007a) (w 0x16340b78a4d0706 0x6560ac82d70b9e 0x1f4c62b82790d91 0x1b8c28487c9051e))) (q (q (w 0x5bc3cc87910f2a 0x182284c58d0b9e 0x1ba4745835902a2 0x19ec5978c4318ca) (w 0x1d5c6bd81810e9a 0x28e413c87210f7a 0xf414986f50e76 0x14245628989032a)) (q (w 0x29341c183850d1e 0x5642e7858d02de 0x2e7469b8c4280c3 0xa4c76487f1059a) (w 0x1e4427886e30f72 0x18424f8b8d0f32 0x5643478a4d0706 0x14ec2c685cf02de))))) (q (q (q (q (w 0x138c1c3890f12ea 0x25941cf896f0532 0x28ea030c129117a 0x6041c1873509e2) (w 0x9d46e18a45051e 0x664376827d070e 0x25bc0b7806111b2 0x25d448788bd12ca)) (q (w 0x18d2030c39f0252 0x37b45e641298406 0x6562f9863f0c82 0xe7e03083838cd6) (w 0x33bc13e831502a9 0x5a40b687251b2e 0x9d424781810f1a 0x10341e144e38332))) (q (q (w 0x273424684d704f2 0xddc2948d510e06 0x25bc0a785ad1c5a 0x10fc421816702da) (w 0x1b8465084ef0596 0x12243418db913f6 0x21f448789750be6 0xf0e250856702b2)) (q (w 0x32ac44f81290b4d 0x1ab435385170c8e 0x3cc15941298be6 0x2414320864f1e3a) (w 0x4a41838ad1113e 0xf0c4c185311086 0x22f443e85f302b2 0x36e433081d48787)))) (q (q (q (w 0x227c10185a683ab 0x9c44e28868881b 0x2f343138205088a 0x75420686470b22) (w 0x241c239862b045a 0xf0c49485f312b2 0xe7c49481590692 0x2c3c3fb41d580c2)) (q (w 0x340429385171956 0xc1c568889f0c8e 0x4a643e85f30252 0x4a44218f63070d) (w 0x1840ac81d511b2 0x1861cf88bd1252 0x4a61468b3d1311 0x196c0eac7770cd1))) (q (q (w 0x3bd421585b4845b 0x223451e86a90a2e 0x3d8c416889d1132 0x4a42da427182b2) (w 0x229413882cb04ea 0x1ddc3348a6d0c7e 0x8b44448de11136 0x223444e888702b2)) (q (w 0x18f2094c8991122 0x13340ad845f174e 0x4a40ca81d4845b 0x2284448822d112e) (w 0xc5c5ce406180c2 0x257a094c6b70d66 0x1aa42d984ef09c6 0x3d8c41f8cdd15a2)))))) (q (q (q (q (q (w 0x25a446886830caa 0xdac4dd896110de 0xcf477f41d582b2 0x9c61d38d9c845b) (w 0x9c41cfcb3712bd 0x5640ea89bb11a2 0x18240c885c483ab 0x2ce435c83a1151e)) (q (w 0x1c944c989af158a 0xc6c29d878d0f06 0x22dc0cc8bb28787 0x75459b88a7088b) (w 0x1820eac06116a6 0x195470a445f9376 0x12741238c08891b 0x1d2439a8adb1cfe))) (q (q (w 0x17441d38d970d62 0xc6c26889df12be 0x254413a848d12d2 0x5645a9845f11a2) (w 0x22ca123c1d500c2 0x13444ef445f99fe 0x117c4538445091b 0x1840ea82471166)) (q (w 0x169c689885483ab 0x17cc5e686470b4a 0x111678e8146848f 0x12420eac38303a9) (w 0x212c2d988a50786 0x2d4c444815906fa 0x117c1658d5088bf 0x2d4c444827506fa)))) (q (q (q (w 0x1e4456288a488bf 0x17341d381a30e52 0x133422f889a899b 0x1134299871488bf) (w 0x1db43c883d5093a 0x226c2e683a70346 0xdf422f8897091a 0xe0c44c445f910e)) (q (w 0x75603081d508be 0x82c01a8d951171 0x227c2d285a7081a 0x260a1c1c5f30b22) (w 0x28644fd84ef0f0e 0x25644dd89650be6 0x208a22fc96f074e 0x15b40a8844d19b6))) (q (q (w 0x1236277813713de 0x276c1bb85e31179 0x2b8c4218ad1091a 0x264c37189eb0f4a) (w 0x12844c387990f22 0xe9c4ac815910fa 0x25941c1845f12de 0x228424483cb1376)) (q (w 0x123603081d5117a 0x260c42181350571 0x123446c8d9d1ec6 0xe0c4b783a708be) (w 0x22844dd896502b2 0x7542448959117a 0xa4a09ac0610796 0x123c3c686e30802))))) (q (q (q (q (w 0x13bc290884305b2 0x5645e68a190c8e 0xae64dd89650be6 0xc1c6808647113d) (w 0x26ec4b285f30a42 0x22f445081350572 0x395a1c1c06103aa 0x34b44b785d1074e)) (q (w 0x59c0b4816d14c2 0x9e413b8ca10f06 0x10c4350848f0c76 0x564487897509de) (w 0xae44dd89650be6 0xc2410585a68803 0x100468086470d0e 0x25942f981590692))) (q (q (w 0xe0c45e82b91376 0x1840ea88a1026a 0x4d678e87ee80c3 0x7562ff85270d49) (w 0x2b440f886050d59 0xc2613a8e7e8573 0x2dca1c1c6730d49 0x100678e81f10506)) (q (w 0x2ce222fc1690515 0x65c577448d935e 0x15e02b81ca832f 0x38ea0e5c0631221) (w 0x12dc5b444cd8aae 0x129607984a489c7 0x1d92284c5cf15a5 0x1994647452982ca)))) (q (q (q (w 0x16ce2b08aea8b17 0x1d822f1c1f70fb1 0x198457045ff86d2 0x18f62e988ee8c0b) (w 0x299234fc66714cd 0x3478042f185e2 0x1b260718b628d63 0x321a374c5cf1291)) (q (w 0x5bc62346f5866e 0x1c561fd8b3e8e07 0x3d12394cc671621 0x17346ff436986d2) (w 0x1d861be89388e9f 0x1c52358c3fb0d61 0x70c602471581a6 0x313469f8b310f06))) (q (q (w 0xe9c1e5896911be 0x19046bc47658ba2 0xf2c3b287698cd6 0x12244b988a51bb6) (w 0xcf619e8cae8ecb 0x1d9659b8a0d0ec9 0x20da3bbccb11899 0x148439f47d98a62)) (q (w 0x34c4184521860a 0x233a3f8c1590a62 0x1fc646487f11742 0x204e4a985311081) (w 0x5643ecc0d30fb1 0x52c1258a94905f 0x346c087881900aa 0x35c06587ad01e2))))))) (q (q (q (q (q (q (w 0x148463888370596 0x20bc4e2891f0cda 0x248c49081990b9e 0xc6c2448b370ed2) (w 0x2d4c6cf81590fe2 0x148641080610eca 0x1fc669f81c30eed 0x20664a88d4f107d)) (q (w 0x14ec2e987f11e99 0x233c4688b1311a6 0x12243b48b3716a6 0x20623f8cbbf0796) (w 0x204c0cc83a70eee 0x12243b48b3701a6 0x1fc63f883cb02b2 0x1e0452681931d59))) (q (q (w 0x18e431b867d151e 0x18ec0e18a8e9043 0xfbc2058f4f0b46 0x2cc41ea805b0daa) (w 0x1e3439285d306fa 0x31343c487bd0ee2 0x20be0cc87768387 0x22623f8cbbf0fe1)) (q (w 0x1e444f58769189a 0xf2c244853b130e 0x23dc3f88b371136 0x1843b285210fe2) (w 0x1e14340892c8a43 0x24b45d0895d1ec6 0x148472c8a0d1182 0x1a1c41a468182b2)))) (q (q (q (w 0x1d9656886a90d5a 0x1e6c2cd83ed0f3d 0x14ec14c836b0b6a 0x24821f6c9a901c6) (w 0x249402f83ed0ed2 0x5640df84891b3e 0x36242ef828e8b6b 0x1e643c886e313d6)) (q (w 0x1c642da89c28bbf 0x6960d285210d02 0x270c0ac8d9f0fb1 0x17a0d2c1a51efa) (w 0x173402f45b598ee 0x2834340c97d0ef6 0x1c6629081a502b2 0x1224506876912d1))) (q (q (w 0x1c6638c81a50796 0x1dee5a9876911a1 0x7823c2cb5311a9 0x12243bd41e18b9a) (w 0x17a0f0c1e10796 0x7860ac81e10f0a 0x17344ca86e71611 0x5640df81e11b7a)) (q (w 0x31343c487bd0b6a 0x257a3bdc15906fa 0xf2c2448b370ed2 0x1e1c5148f248f0b) (w 0x18fc56282750f32 0x1da43358cbf116a 0xf2c3c283a70912 0x12e20f0c77b03c2))))) (q (q (q (q (w 0x1c621e1c3c3166a 0x78629081a503c2 0x12e64b4868102b1 0x17340698b371025) (w 0xf2c52c84b902b2 0x1ef42da8a0d0912 0x5641be8c4d0f12 0xe9c06988188b6b)) (q (w 0x296425c85b5073e 0x56450684890796 0x14840d281e1177e 0x29843908702834b) (w 0xe7e2a48bd283c3 0x24440b3807314e9 0x28b413982850522 0xd0c77989e90dc6))) (q (q (w 0x2b8c16c89830f1a 0x256479c88430a62 0x6940ac88bd10fa 0x1de225cc0f300c2) (w 0xe7c22445218b9a 0x7a468085110a3a 0x3a14494852112ca 0xfc43e80f30972)) (q (w 0x7a60d2897500c2 0x6fc1e583ed0769 0xfc0f488d9117a 0x6944ac897500c2) (w 0x38c431443b582b2 0x24a437389830d06 0x1840df890f076a 0x25647b1884304ea)))) (q (q (q (w 0x22f40ac81e911b2 0x1c446a843b5834a 0x6043c6859b0e4a 0x177c4c48b2f091e) (w 0x17346e186d50da6 0x28220c0c2750342 0x2e3424f84ef144e 0x355467681f08893)) (q (w 0x38f436144b9961a 0x1d92290c61b118a 0x148464b859b9aa6 0xfc43e84490a66) (w 0x38434181a512ea 0x24a41f689830302 0x243c1da896f0b9a 0x25d4030803f037e))) (q (q (w 0x23644ac8f631086 0x69445e815903d2 0x6442d88c6a8303 0x2b143c986b90742) (w 0x1bec2ef87431012 0x14ec18d8275121e 0xed64d480e101c6 0x2cac27786470d55)) (q (w 0x25bc1d387870be6 0xa3c16581670786 0x3841da83cf051a 0xfc0df890f1352) (w 0x25940ac827512ea 0x21f433f43b5834a 0x6044b283b51306 0x22f44ac8f631086)))))) (q (q (q (q (q (w 0x7a446c815900c2 0x10c40ad4181834a 0x56445e82750302 0xed60d281e911b2) (w 0x46c06880990271 0xe7c3fb85fb1ab2 0x3aac4218a3d0d5a 0xdf46a882cb05b2)) (q (w 0x60421883b51252 0x7a446c827502b2 0x259204cc1a5117a 0x6042188099056a) (w 0x22f40f488d904ea 0x1860d2815900c2 0x18406985311085 0x25640ac81a51306))) (q (q (w 0x944034099834a 0x2adc52881a904aa 0x6941c3413990fa 0x2641e585670303) (w 0x201c09c890c83d3 0xfc2e6896f1e6a 0x18413f81a512ea 0x243406588568273)) (q (w 0xcb43328ab7055e 0x127c4c380df12de 0x1e7215ac27f10fa 0x2fdc55b873f0e2a) (w 0x4e415a853301e6 0x164c62687831326 0x26446c806110fa 0x4e60d281e91252)))) (q (q (q (w 0x2f3414b818717dd 0x28dc5fc42b584fe 0x16ac231861f0c62 0x1474288839b0fee) (w 0x2fb45f786411a02 0xad455b82f30606 0x25942f980d7100e 0x21f424481e90272)) (q (w 0x2640d288d900c2 0x3c745f38f488273 0x18ac30c8ab6856b 0x6241cd846d1a26) (w 0x17cc2c88d2d0b4a 0x1e3414d87828607 0x11e45f088228537 0x1c543fb432d889a))) (q (q (w 0x26842028511073e 0x1f5c10c85f1156e 0x1b4c367872b0c62 0x3d3c3c0816b0bd2) (w 0x1a3c31d827b0b42 0x1ef443e890f12ea 0x1e243b885d3065a 0x17c20b5c37d189a)) (q (w 0x8474585a3082a 0x1d7c001805b02e2 0xa82001c5d30e3e 0x1824308822302d6) (w 0x18424e86bb0746 0x174c41089af0132 0x3c2400187db12ea 0x1c9456587831326))))) (q (q (q (q (w 0x1ef409c89830636 0xdf4626878d0f12 0x243c0ac81e91252 0x5aa001c68f034a) (w 0xa8c28e8511194e 0x14fc0e1849b0b0a 0x25bc00185330a82 0x2b2c030890f12ea)) (q (w 0x56418d878d0e4a 0x1e0c4c98f091306 0x1dc42e9832d0272 0x2641be8c4d0f12) (w 0x20bc0d281e91252 0x6940f489290272 0x73c06f8ce88007 0x18434780031142))) (q (q (w 0x1a42001c1a50132 0x384248848f09f2 0x1b245be8ba30536 0x25bc1d385d10332) (w 0x205c18188a11086 0x122400189650402 0xc6c030887d12ea 0x24a44c181590272)) (q (w 0xe0d2809903d2 0x33f2010c2b70225 0x31fc43e822b1e0e 0x2f3414a85a68133) (w 0x19042e789650be6 0x384421f8ef912de 0x1a0c43e8f1118fe 0x69449480610006)))) (q (q (q (w 0x28f470884b88227 0x21f40a78843060a 0x2adc7918cae8273 0x1a0c5188c2082d7) (w 0x18400180df0272 0x354a09cc1a502b2 0x2f347888ab71c22 0x2e320acc68310fa)) (q (w 0xc3418a310272 0x4e60c081a500c2 0x28c40ac8b9912c9 0x24a403083870936) (w 0x1a0c2998bd912de 0x1b0a0acc1a50006 0x28c44808609045a 0x26446c8c7f10fa))) (q (q (w 0x14cc5ec896f00c2 0xe1c0d280030d06 0x2f644b7819902b2 0x1a0c08981390a66) (w 0x184001809911b2 0xcf47094113834a 0x36e209cc6831d7a 0x27ac4b2848f09de)) (q (w 0x1e443ca87c917fe 0x4e44b78199130e 0xc04c88d910fa 0x25920acc1a500c2) (w 0x25bc0cc87771e1a 0x44c0ac853317b2 0x26446c868310fa 0x2660d280610006))))))))) (q (q (q (q (q (q (q (q (w 0x24442728f7702d5 0x32c06b87f70c8a 0x1f42908efb1df2 0x3c8463f86831c22) (w 0x264494887d1142 0x44e0d280610006 0x8044b785cd12c9 0xfc089887d0272)) (q (w 0xc04c88a112ea 0x2442001c1a500c2 0x46c0a14037806e 0x1860cb8352807f) (w 0x245204cc7f30e39 0x17445f2411385e6 0x137456b41398332 0x5ae1cf8bb482b3))) (q (q (w 0x60674b851d0f3a 0x1e5439287c903d9 0x32f467741978f32 0xe6a0d2c31b0c1a) (w 0xab20e1c3dd082e 0x34b20e7c6410c9e 0x13b20f4c5911bd6 0x5bc6c641ed8246)) (q (w 0x8ae12d8bc68403 0xa562928ee10ec9 0x5bc51c87b90df9 0xa4c0ba87f4856f) (w 0x148c77a43039d76 0x1a1424043058a2a 0x1a0c43c89aa865b 0x1d9412c8362867b)))) (q (q (q (w 0x584157438785fe 0x199409a83b582c6 0xf0e0508146826b 0x26cc09f43cf8aa6) (w 0x51c21c80b687bb 0x83c0c743ed8142 0x1fda20ac1d3004a 0x7c2218c5150a46)) (q (w 0x195c6f3443f8452 0xb3c16e872e8893 0x66e19b819a8903 0x10e411d8f190289) (w 0xbbc66244b98876 0x13e612581cc89bb 0x100c008801506dd 0x1d921cac399072a))) (q (q (w 0x37ea290c161036a 0xf6e1ed83d906f6 0x9d40b7816902a9 0x28f20aac29906d6) (w 0x2c6463045318dc2 0x2b3a2d1ce430aea 0x12722d5c3210326 0x2c22d8c6b916be)) (q (w 0xdbc6e045b5813a 0x2c00a840306e6 0x20a41ce846d0022 0x131c28d815b0b12) (w 0xc9e19387ee873b 0x1ab434385fb1369 0x3a4c554451b8d52 0x188c0cd84228bbf))))) (q (q (q (q (w 0x2f620cdc87d0cba 0x17c666c86831c22 0x29c3188439028d 0x187e21886a30c3e) (w 0x51c09f84e90249 0x364066836f0146 0xd6c4b240a3892e 0x188e43e823d1396)) (q (w 0x3ac21c81250289 0x1a8c30f80a70c62 0x28a053c5150862 0x18cc7b68cab08fe) (w 0x3ae30c887d01b2 0xf6a0f4c5f303d1 0x15bc1c083a309ea 0x17422c81f907b2))) (q (q (w 0x31c09f43db8ba6 0x64415280df0146 0x5341ed40a38476 0x22ec051809f1046) (w 0x265c4c987710f56 0x2aa439a873b0e7a 0x3ac49481e912ca 0x1fb446c8275014e)) (q (w 0x18644dc886d1142 0xbbc6058843198a 0xa2416582ff05fa 0x14ec43e8975121e) (w 0x149428d40a39306 0x10dc35885ca814f 0x18c431f86470872 0x26e419985fb0d4e)))) (q (q (q (w 0x31e30b87ed06c6 0x3ae0e682b10add 0x1d2c31685f30829 0x7a62298e9a839b) (w 0xfb409f8a97028d 0x33141b242a5813e 0x21f417e82ef1372 0xc4c0cb89868563)) (q (w 0x1744311819906c6 0x3aa177c53b074e 0x116402e816f0ba6 0x272c4118965029a) (w 0x25bc063823d04de 0x210c277843105de 0x236415880a70a36 0x3cf44e087ed1142))) (q (q (w 0x260c29d887d0006 0xbf4195832881d7 0x230c16c88308563 0xca66ab87b685df) (w 0x9d41af8baf1551 0x2ffc3e18b4a8657 0xd8e6ba82928667 0x2ffa1edc54717b1)) (q (w 0x158c6a943ed8332 0x60626381808873 0x35ba053c2ff014d 0x371c461447f866e) (w 0x35bc21c84c48a8f 0x131622987268873 0x15da240c4811919 0xd5a281c4530a06)))))) (q (q (q (q (q (w 0x187e18c85cb847e 0x17427c44818902 0x188e050802289f3 0x8a2e5c31d0b95) (w 0x7c2011c0b50422 0x1e41f540b584b6 0x16457c425b8992 0x10b42ba405982e2)) (q (w 0x9141ac41719326 0x3d0c35943eb85ba 0x94e03b8252885b 0x18a633d8ebb0e51) (w 0x25aa315c0e11d51 0x33ca33dc5db0e9e 0x1d3c5ff87270446 0x105c2d242238cf6))) (q (q (w 0x102c621441b8836 0x16f233dcc5f07aa 0xa7e5308d41053e 0x37922decf5d0b75) (w 0x1441e2467f9712 0x2282340c5c10b86 0x347449446879a3a 0x9d410087cc8d47)) (q (w 0x25bc45e86ad87da 0x1a8c68e89651142 0x23c441988d88d47 0xcaa351c6a31a3a) (w 0x1f344c186e30d06 0x25bc45e83ed04e2 0x256449489651142 0xf8235dc6a31a3a)))) (q (q (q (w 0xe9c19443e199b2 0xadc3c889868653 0xc742f146cf8b9e 0x53c5748977062e) (w 0x13bc292884305b2 0x16843a6837b0d9e 0x12841f089830652 0x5bc2c688d90d1e)) (q (w 0x1286450896f0b9e 0x1e643058c451af9 0x2bdc562859d09ea 0x13d60a7853b074e) (w 0x24a44b284a11179 0x13d441844a192b2 0xdec367852505de 0x14ec19485a10e9a))) (q (q (w 0x23742e8858d02de 0x229c44488c911a2 0x371c71a88cf11a6 0x36f434786bb0942) (w 0x28ba177c6a30692 0x2b0c4ff43299092 0x1cd439d89af0f7a 0x93437787328943)) (q (w 0x36c1ce82ee849b 0x13d618b8a1a85df 0x53402e82410ae9 0x8f4137882308b2) (w 0x146c4218431018e 0x260c051853b014e 0x174c43e819b01d6 0x28e45088bd02de))))) (q (q (q (q (w 0xb64053c0d51085 0x27fc2928382818f 0x53c4d785e91086 0xa2c57687350942) (w 0x259413a831b018e 0xadc3d340c78a76 0xf3404c81a681d7 0x66e0b785d30752)) (q (w 0x66a0d3c2b70f21 0x1c5c0d38ac507a2 0x174c07585750b46 0x31a20cdc2d90a76) (w 0x1fcc4d7837b0c52 0x1ebc3d387a50dc6 0x15c4215823f048a 0x66c277843112ee))) (q (q (w 0x174c4ba890f05b2 0x8ac411419b8a76 0x1864075857508b2 0x210c29285210eca) (w 0x14ec43e85af0336 0x22f40b780c711b2 0x3ae49489650ba6 0x54442182951045)) (q (w 0x31c46c80eb029e 0x28c47885f11306 0xbbc49485d310fa 0x22844b288bd02de) (w 0xbbc71b895901b6 0x53c0a888108147 0xd644f98aa8818f 0xbba075c14f05b2)))) (q (q (q (w 0x28c0c080a30892 0x19f418f86b68147 0x2e741bd867a8303 0xe9c0c086b916fa) (w 0x11ec3db876b0b9a 0xdec1c08e8e8337 0x1f1c3a7860b0cf6 0x1edc796819b1016)) (q (w 0xca423d87350ed6 0x9d429d831b1352 0x66e2e6858d074e 0xdf45818a4b18bd) (w 0x8ae6df84aa834f 0x2f2a120c617181d 0xb945794295820a 0x189c72a42b78a0a))) (q (q (w 0xbbe0f183f108d6 0xa2a194c1931d29 0x9d439286e302aa 0xb1413381f082ab) (w 0xf3c05081411c36 0x15d2162c4631482 0x157c1e3437b82a2 0x1040544381895a)) (q (w 0x42c0a1813f088e 0x170402881b88083 0x19145e443838b86 0x1ce434d43a98c7e) (w 0xf36172850b051a 0x2f02175c2eb1989 0x14442c143cf845e 0xd1e11b834687a3))))))) (q (q (q (q (q (q (w 0x3432224c0510565 0xc45842fd85fa 0xdf462f44a1915e 0x110622086308a37) (w 0x14866488003199d 0x167621b8011078d 0x1fc2d0c0f5021d 0x147425e80110016)) (q (w 0x1fe25e8bb90a22 0x20a47398cc71bdd 0x168e25e85830a8a 0x3d473c407f80fe) (w 0x15ec23780110806 0x144428e84bd08ca 0x15ee25e8bb688df 0x15ec2d1846f00fd))) (q (q (w 0xf1c5ee801480ff 0x73471980dd0212 0x11a425e839d03b2 0x2a041e781eb03c6) (w 0x1fc1288365046e 0x7362368e728213 0x9408484698a3a 0x9603f8251079e)) (q (w 0x283a084c54507a1 0x9423484031816 0x2ee425e807f0212 0x153c60c4025897a) (w 0x378a012c02500ff 0xaf21e7c621077a 0x14470342bd865e 0xb8c22f43d19da2)))) (q (q (q (w 0x116e121845a8807 0x117e1b88373094d 0x11a646680031195 0x11be1f884171ca1) (w 0xedc0b081650b8d 0xc322bdc8670cc6 0x7bc0af816303ca 0x7966ba8e1882c7)) (q (w 0x7be6cb8cb507d9 0x66c23d82db1c15 0x2eac435823d0a76 0xc6c0f7884b177e) (w 0xed20cdc87710b2 0x4c3f2865b094a 0x217a186c00f0012 0x21d20cdc19b1b3e))) (q (q (w 0x219c00781630006 0x34743d84163998e 0x3c00480130006 0x22140cd830c876b) (w 0x1fac66388670f66 0x4c004800f02c6 0x88c62d89868337 0x141c27b87910f8a)) (q (w 0x17c3a987610fe6 0x1eb443185cd06fa 0x220416d8d9f16b6 0x1fac43b8859076a) (w 0x16bc0098009001e 0x66c32a86af0b1a 0x58c66388670f66 0x66e0098009001e))))) (q (q (q (q (w 0x134c43989df10f9 0x171c2e18617078a 0x5840cd88730cae 0x3c43e8cc702ca) (w 0x2d745ad839a8337 0x16a42d3841f0012 0x200a1dac16502be 0x9d434b85a39e4a)) (q (w 0x1954442830d0cea 0x17cc44082db076a 0x66c43785a70bd2 0x1fac3d9816502be) (w 0x24007887d02c6 0x12f42c341638026 0x3ec1c084e28337 0xc3625b847d0cce))) (q (q (w 0xe0667883a507a9 0x5021dac4531435 0x8d625482350886 0x4c3ee8cc710f9) (w 0x5022e3c009001e 0x57c54d45f1824a 0x347443e416582ca 0x19ee50687d48c53)) (q (w 0x19c426987ad12fe 0x240098bbf10d6 0x218c0018881001e 0x171e43e85c70c52) (w 0x1f9419784a50551 0x3c00480130b8e 0x66a004c16302c2 0x78439d400f8a9a)))) (q (q (q (w 0x160a0b0c2750e6a 0x143c2c1419b8832 0x12f407a8a5e83c3 0x171e2b084b0894b) (w 0x14b2314c4f70d31 0x154c358452d8996 0x1a8e31b8bac8d37 0x1ac606580d70fb9)) (q (w 0x1aee07680f70fb9 0x8862c6822119c9 0x1b3e3ab89990d39 0x1b92373c9991e05) (w 0x1b7e36f82910c72 0x28e44cc8b4d1551 0x1bf60a88b6a8df7 0x2612373ca390dcd))) (q (q (w 0x24fa388c00309fa 0x15da38ac9831a3a 0x90238bc4530a02 0x83c4284719877a) (w 0x2d1a101c1e30406 0x2d4c46e420f8332 0x1ca616d8aec8e3b 0x1cce22c8b550df9)) (q (w 0x1cfe0cc83a71681 0x260a3a5c2490b31 0x82c4dc474f9a3a 0x1d4e5e2826906ca) (w 0x366a3afc5f31be5 0x164441547658a32 0xb840a583588eef 0x15162a28afe8ef3)))))) (q (q (q (q (q (w 0x2aa23bdc5590729 0x3b3a3c0c27502c2 0x27454c82a5044e 0xc6c13a8aee854b) (w 0x39e23cdc2e10f0b 0x1e45cf479f8a9e 0x17f471447c3899e 0x1f663048d6c8fab)) (q (w 0x7c23f5c6cf0ef1 0x1eac3df47ef846e 0xe8452b82b28fe3 0x16de2dc85b70322) (w 0x22fc24c8d1d0941 0x40c07e845e8943 0x1f1c590445f99a6 0x130c45845b98e4a))) (q (q (w 0x22c432c866d0942 0x84c3f744a18942 0x19b615f86350c66 0x2b2214ac6670529) (w 0x59c70c47c784d2 0x1fce29d8b8c8fdf 0x22f23fac4fd1841 0x2af42b64811941a)) (q (w 0x158437a481389fa 0x20664848ba4902f 0x1ad440785b91015 0x202e33888bc8b73) (w 0x8ae19781050455 0x202a410ccc71161 0xbb2414c8bd0996 0x20be5808bb104b2)))) (q (q (q (w 0x2304250897f1041 0x20a445788bd1022 0x20445a988a69023 0x2dfc4058a0b117a) (w 0x11ac683480b917a 0x96460589ca9023 0x12ac27386529043 0x198c23e80bf0186)) (q (w 0x198c38c44e78b22 0xe542fa8d328e33 0x33dc6c783c69053 0x41433384b0906b) (w 0x213e3338d0a9093 0xf441e248518982 0x26944c843c59da2 0x129a42bc43b086e))) (q (q (w 0x216632c84b508fa 0x10a2431c0751a29 0x21b61c68095812a 0x1574439c65f155d) (w 0xde459d48758c36 0x10b621686b690ef 0x15b235bc0630b69 0x358243cc53d089e)) (q (w 0x3fc157487d8782 0x2e2442c667050a 0x2fc1b8488784de 0x163e42c8d910b1e) (w 0x205a2dac4710b69 0x2e3c36048178cbe 0x3642c748598d06 0x224618d8d828b1f))))) (q (q (q (q (w 0x2c8a15bc675056d 0xe6a3dcc7b91332 0x20da210c02f0842 0x5c244ec8ad01a6) (w 0x81421f41718a76 0x6445924205857e 0x229e362813e887f 0xace14181190566)) (q (w 0x3832111c5af0445 0x14ec4ab48ad829e 0x27ac71589c0915f 0x35fa457c8af1012) (w 0x103c2ff48b180ee 0x2fca207c491091e 0x31432982c7017e 0x31613f85910cca))) (q (q (w 0x16440da8d2303e1 0xaba009c0c50026 0x1994009827f017e 0x6dc5cd882a8027) (w 0x2fe13f85910cca 0x4c05f8b531221 0xf04762401381ae 0xc44a40bf8cca)) (q (w 0x2c7442140c59126 0x6d649d88bd1302 0x6de49d80031295 0x1de21e0c283146d) (w 0x36448845ff8496 0xdbc1f34653819a 0x102c50d482b86e2 0xd641a9869d043a)))) (q (q (q (w 0x15920fac1f518a6 0x387a1fac3f107ea 0x15962f98d331a2e 0xb7c1a881f70d2d) (w 0x26341128cd483ef 0x22ce2688e5e844b 0x146628785190fed 0xd4445ac9cf15c9)) (q (w 0x51245bc31b05c2 0x3ec35d48b98232 0xa562a782948d77 0x215a15ec1050579) (w 0x149c15c48578aba 0x57e0af87528573 0x19b222fc66308bd 0x3dc6e24527840a))) (q (q (w 0xf7e2ed83de81ef 0x11ba336c2750e05 0x154c162446f883e 0x77e0ef845a858b) (w 0x12e222dc2e10fd5 0x544399443d887a 0x77e0ef8e4c8973 0x7d22dbc6670b6d)) (q (w 0x133c1f441f5986a 0x170c11383828e07 0x1a241ed43838c5e 0x19845298c1487b7) (w 0x2bec11385c28e67 0x3a72113c65d0c8e 0x17f421445c388a6 0x313c0e34753812e)))))))) (q (q (q (q (q (q (w 0x60c0e18382838f 0x164433185c10312 0x2eda0e1cd331a5a 0x1e7a1c1c54f0336) (w 0x12f43f0810f008e 0x23e22e0c0f5094a 0x15240f0479f8a96 0x1fae2e98e8883c3)) (q (w 0x1a4245eca6d1309 0x2e7a29fc53f0a82 0x144c27648c194e6 0x1d740e045138236) (w 0x66437441c18e4a 0x23565df8980918b 0x2602477cb011089 0x367c49548f7966e))) (q (q (w 0x2cdc2e8897091f3 0x228c4c08d9f1256 0x72400d840e9203 0x265c3908a4f04fa) (w 0xa3c39a873b0e7a 0x9d40d081991486 0x14ec26988bc8037 0x256c39f8afd1256)) (q (w 0x103e0cc898111aa 0x55a45ec8f91301 0x365c5068985063e 0x5bc0b4827512f2) (w 0x261a0abc91302da 0x27ac56d88771cf6 0x22f40ab87430e92 0x25e420780e10c56)))) (q (q (q (w 0x256c13a81a11226 0x228c4c0816d11aa 0x98c23d4157917e 0x6a131c37f06f2) (w 0x298439082630cda 0x290c14787350e76 0x228c480891312f2 0x256c45f82750342)) (q (w 0x6a0d0c15711aa 0x38413e873f0dda 0x228c0cc81570342 0x6e45f82751202) (w 0x6c0abc8f712e1 0x1e0c06986ca8037 0x23544ad801b0343 0x1ed40358a3484c7))) (q (q (w 0x134c24480d70196 0x11ec24e892b0742 0x6c4c082631326 0x3afc087426382ae) (w 0x134c33786410a1a 0x37c131801b1302 0x24ac23d81a084c7 0x55c46a895b04c6)) (q (w 0x1b74495401b8036 0x367c0ab801b1146 0x28344c0401b9302 0x256c00d853b130a) (w 0x2d4c46d401b91aa 0x1b0200dc9810036 0x2ba0abc6890ab6 0x124133808f008a))))) (q (q (q (q (w 0xabc6948f1d0376 0x196c3278591039e 0x31bc5e7846e8343 0x169c5fb80c90172) (w 0x107c1fa8417081a 0x68461f84210736 0x26020d0c0d10cb6 0x13fc477426396a6)) (q (w 0x17c479826b1102 0x6c46a895b12f2 0x22ec1d1836884fb 0x122c5628f09130e) (w 0x1e9c3d289eb1326 0x149c226827d0ade 0x23cc1358a7706ce 0x24ac440897900be))) (q (q (w 0x14ec4c0801b1b3e 0x124213ec8d512b6 0x9d413e873707a6 0x24ac29d826311b6) (w 0x23544ad89811b3e 0x14ec52a879113d6 0x367c49588d512b6 0x98e4c08a7b1302)) (q (w 0x209213ec0d112f5 0x53401888f30f8e 0x9f442280dd029e 0x1f42698dcd0f2e) (w 0x9a40af81da8063 0x534479882500ee 0x256c00d8263029e 0x3443da415f91aa)))) (q (q (q (w 0x211400d80c90366 0x1e4c46d426982be 0x5fc392897b1cfa 0x261c4b38799030a) (w 0x14ec13489710b9a 0xa24018892b1102 0x6c02f84891302 0x23544ad826312f2)) (q (w 0x9b40ed8a7b0322 0x54441280771162 0x23544ad89810036 0x3d2c479403184c6) (w 0x211400d88810062 0x17344b3403182be 0x25c46cf892b14b2 0x1284244866b0cae))) (q (q (w 0x6c01880831302 0x34744c0401b92f2 0x17e2b182a48063 0x9fc06b80cb1eb1) (w 0x3e42608d628107 0x98e13f8a7c82bf 0x6c4a68cc71301 0x253a018c031127a)) (q (w 0x141c22e4269941a 0x174c48c427d89ee 0x292422c837d00ba 0xd62152c1511286) (w 0x91416f85ed0d9e 0xe8e2398a6e86d3 0x85610a84270c0d 0x31b21e9c53b0449)))))) (q (q (q (q (q (w 0x9ec665440d866e 0x99c05a427b85a2 0x103e28588b6816b 0x170a20bc4fd0915) (w 0xc0220fc87f0f4e 0x27ba180c44f074a 0x2a0c62f44278a6a 0x12860478b5088bb)) (q (w 0x14361de854b1c05 0x149e25885bf0d8d 0x15da2dfc44f0ae9 0x7d628282e103ea) (w 0x14042b6840b0d29 0xf1623f83c48817 0x53c661853503e9 0x170e0a781f48adb))) (q (q (w 0xd92303c4431609 0xbe2175c36105d6 0x1aec4c542f990ce 0x19d4550465781ae) (w 0x1c9438f81c68d97 0x15445da41c78326 0x1b762a88f468d9f 0x9d416c89f50519)) (q (w 0x1d262c88d228e6f 0x1e8a3cbc0f110b9 0x45c0f88c7300be 0x4fc0a381190236) (w 0x244047879710de 0x23446d0896880bf 0x26e478e822d11d2 0x154c63947c790de)))) (q (q (q (w 0x156463948258a92 0x1e5c0a048458abe 0x2ae055844a90bb 0x1196232898f016d) (w 0x189411d80ad0895 0x11c05540ad92d2 0x13421e80b6808f 0x1e8a055c7a30086)) (q (w 0x4fc02f811700c6 0x1e5c0488845104a 0x3243d1405f8112 0x1f1a11dc089013a) (w 0x23c11d805f1cca 0x2544001896709fa 0x250c06a8933104a 0x31ca02fc091108a))) (q (q (w 0x46c08b82570156 0x2440a288b9028e 0x23c4dc805f0112 0xa1c5e440ab90de) (w 0x7c417687a30d1a 0x28404f809d18e6 0x23c43789b90156 0x2f22055c0890122)) (q (w 0x1a3408e8287026e 0x27463981f10f46 0x23c43780a1013e 0x47602f80890122) (w 0x11944a889a90159 0x13c02688d11286 0x1e8c08081030086 0x45c0f880df18e6))))) (q (q (q (w 0x51445c81470236 0x244047886f023a 0x2ac474805f0112 0x10dc3cb8052809b) (w 0x8bc1148047016e 0x8b478e81f1068e 0x1e5c56b404790de 0x8b478e804703d6)) (q (w 0x46c42e404790de 0x224048804718e6 0x23c02680ab00be 0x1e8c08b885c808f) (w 0x11e02f8089008e 0x121c163813309d9 0x4f463981f10f46 0x11c050809f013a))) (w 0x244044805f009a 0x23c86f011e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(4,163),(5,119860593524869),(7,140202833797328),(8,119860593524871),(9,127008962437301),(10,119860593524883),(11,702641815212294172),(13,138546787311701),(16,1270064577035599899),(17,62871669742819887648219278),(18,139103322169537),(20,954875284611965065),(22,125355601207437),(24,2064508),(27,136349240819719),(31,999919526551462038),(32,8006742707586993356937),(35,1026907036435193956),(43,89464347903039054343880711),(44,31133566403654604560670725),(48,38386863053418398359134240),(51,972888033719361671),(61,1117003217700716560),(63,15101255881),(65,1107994922022510754),(67,14315015698960621871108),(74,71334740861516989099909253),(76,89766579484054497595400233),(81,9335079439123485098071),(83,16644743196),(90,102266460979345),(94,11437553318590417379350),(95,1040455773166428295),(96,104463672172686),(98,1139528367697362984),(99,702640713217089569),(114,2150158270771006118239627001348102),(117,250093206785087918140614320157),(123,118761685704839),(132,1139534415481471191),(137,1139536062601142440),(138,1860038328989564950),(148,63473212966837899587181743815665393708),(154,127005875339414),(156,31133049917342388060495894),(164,999903581216817175),(170,589386673542727774707744133008072867201028),(171,140204243116222),(172,76774980764688875527520398),(173,15101296841),(174,139102985756733),(175,14430052487),(176,11400551763843150684201),(177,1573027),(178,125908377215139),(181,1117016417143218380),(184,124834577955048838641868832),(187,10773132750418941878276),(188,762659319474267695125717385220),(192,1720444882952609847),(197,810742502202318980),(198,1026915284316102788),(199,1026919682631049348),(202,1139546510780170408),(203,103669226418631032005124134),(205,1013431976446271693),(208,190088112104580478676884113853203713451959635531710609),(209,229254953082953),(210,38387195225417763256680495),(211,32644834516288612434878537),(218,9298276022417515315250),(219,139104865665236),(220,819750800968704134),(221,1035923583082487942),(222,1035927981531652230),(224,1072075721353374567144484053029),(225,589330793846625478553500041397),(226,963883583378350223),(227,130870057143776410199203876),(229,1116972981668618372),(230,123709823836365),(231,124807321936022),(234,1139548160047816861),(239,17614096561584327188257083269163991089),(240,123709756735701),(242,93393356942914879471820836),(244,99135754586083817758990406),(246,9224371956933029675195),(247,255046176679795871702692831273),(248,102266259734690),(250,517287690242321588260864942443869596024861),(251,114859759342613973703311405),(252,99135754568056224505733137),(254,11363685274753373192237),(256,1950114167545806889),(257,139653413183653),(258,105016045478050),(260,130305081458861),(263,11437445226701668032534),(266,138554371768461),(272,886461786031288140784654999584),(273,59485508650031222213458178638443257922),(274,1720444885033271343),(275,77078282337941328869294242),(277,9076798002144061431991),(278,140200551743650),(282,67103352950410354069995654),(288,1108012517295775942),(291,1139536614034833596),(294,32038674262801896899411984),(295,32038895664264827462058000),(297,114360954724497),(299,869296994543485073),(301,959381083329691793),(305,968374537346662550),(308,136903559987286),(312,314467903397401870129397424169),(317,37781330218942360132517910),(318,2535563672762438451610998977085456),(330,123709488275639),(333,103064763508823717417771046),(335,1022571721747150195295640870967),(338,37887399692621751450097176049948631057),(339,67963271918039928197478668086364340241),(340,104465886920854),(341,140204511649982),(344,9408979023550479835298),(345,609128766018722270408665645200),(346,67102135271651103778979985),(347,38388006895683748143300637),(348,9334975841486903722141),(350,118210453495986),(354,8301967167362673287304),(362,1711436584052023325),(372,235851754414109),(373,106115624247458),(374,869298643609600157),(375,9371981930072179581093),(376,9408654724793481052317),(380,1139528366422401110),(382,139102986444973),(384,257522661590296898781246423072),(385,6247244631740855199448113017634822),(386,9335047913926496157736),(388,1387144423049437213),(389,1135012671898681500),(390,8486470664937690030214),(392,3837377677628094717993),(401,38085074315869460290191404),(402,38085074311363111413989420),(403,8523265057398753345686),(404,2150098843603716459575852614696964),(405,762647537981720837778584281129),(406,76473634906643487004221587),(409,255046176679795866753950859272),(414,140204712886445),(422,38388006895679902000398401),(423,229261395591253),(429,38387195256937462955900969),(431,3984960646211910934569),(433,196266852524068),(436,37782658519626953905217568),(437,1491011),(438,216060880781411),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(445,12986944728737795022865),(448,886464203882927368394676707396),(449,123709555400909),(451,9335043399330678718621),(452,972894631259349128),(458,1031444175731146949),(461,954875284611965060),(462,16980386005),(463,136354543165644),(465,140202833805513),(468,1112493574183149725),(471,1071983717189468310),(472,972888033317003328),(474,17614238560735380225243086713983975468),(477,127008694149255),(479,999917878962151559),(480,860288146155643045),(481,999912929481638033),(482,9408879935014238224577),(483,1035941177416278150),(484,69521204585161854402232454),(486,37783433354946639397535773),(487,1148544913740849359),(488,140203236565127),(489,14093884498192760496175),(493,140203236532443),(494,65893467756002448220799118),(495,4095636594410358423596),(496,1148557009845133495),(497,1031448024156020871),(501,11806208965891655467037),(502,108202661339699891323461673),(503,15053020595190753755202),(505,923326993851793540),(506,1144037465621446861),(507,122060287959238),(508,932334193106534532),(510,15089914069593136472110),(511,986377388634980484),(512,1121496924207546530),(513,11363757328498919055401),(517,114860939934234693262360653),(518,140203236507841),(519,38388006841624609830600733),(520,1639370194458026028),(522,8744783610621226983590),(523,1531292599292960836),(525,125909249695949),(526,74961592098329422049026198),(527,37782658542155949306093600),(528,116561655931021),(529,9408979024651333779644),(531,3579082731498989207584),(534,115465919361883271307444302),(536,1139547059999383758),(540,140201625485474),(543,1108012517093662759),(544,1062963875161890992),(546,8191178622027722571918),(548,74356280566225577106915463),(554,169881056747549),(557,37782916774043986040168465),(558,14056905430107952029764),(559,8523395679932774629508),(564,1139528367697477686),(567,9371981930071911170222),(573,1860043277261791305),(575,17114456257),(576,1000352269719158940293994381341),(582,1860056471401119795),(592,936843840786145422),(594,15101255878),(596,999917878962077846),(599,1148536666665328775),(604,29319845655362830996938769),(605,16711950551),(607,136905708200137),(610,973052910991602402545413726274),(614,1148538315932745878),(621,1139547607807819828),(622,1139516821281841314),(623,8523368657784919367830),(624,15827855906080555753498),(625,122060220833975),(627,69823915677937673894011027),(629,118211661512887),(634,21103644591356310488466182758950354988),(636,89464347903048400192700433),(641,12986944719391476154397),(644,13134545706772720951337),(646,1040455223410811063),(649,9224385468831423414429),(652,1117016417478811854),(653,107598382910852910686052425),(656,9335034403677772824780),(659,42374213577181429352227435052864430230),(660,16980418723),(661,1135030266232471708),(662,623997043697225916068012851396),(664,9408979001009820156061),(671,2576128491667288976621953020477446),(673,311992929976338370547801489474),(674,9076811514592278274198),(675,1121513418089037878),(690,9335092958719869878472),(694,63145470000283397004486604245535563805),(700,37783433323425292444311612),(701,127007083225174),(703,9408852908468806017232),(709,127008761110703),(711,1121518367436087458),(716,14905446628856175190060),(717,9408979010358152020125),(718,8486484173537817460935),(720,14497276040),(721,209460992057394),(725,11437553313092724973609),(728,63477573991950504935607605853692813374),(729,1148557007630278818),(730,923317647600320647),(731,59487334344221021694586083048166318178),(732,314473646274736963220564008998),(734,257522661627167865631792218134),(735,12986944728737727979552),(736,1013428127484412066),(737,63145470000283397004500115044417675293),(738,130857387475110),(739,9408947481311798935702),(740,13208364209366676987945),(741,11806488200064071442464),(751,250083535267882063511752671273),(752,21104030009139818081447655068085469228),(753,4575283464424686755886),(754,89767428043307229095829545),(755,9076770979996205637767),(759,1639370194458083372),(760,67103426606783359226101902),(767,11806479192864413949969),(770,77078245444448234050519202),(771,126457260597391),(776,1648378493358686254),(777,1648386740299874350),(783,11806208971389616332832),(785,62871780490838325389918353),(787,1144045712428351662),(788,14020088513048997437500),(789,14647106643980540108804),(798,107598198429891477224464425),(809,16644743302),(811,1107989974220185686),(822,108209781791927237838544937),(829,1121476580557750398),(831,115758705980227952252215369),(832,74357719596934553090506952),(835,14295564328),(837,1148553160883421371),(840,262470492295739760873408970758),(845,123708950937735),(847,8191327264456335212694),(849,37178453918299661143810121),(854,31133566489232894025179177),(856,117659891974230),(859,114358941220999),(861,100615448461398),(865,140203706269886),(866,113260906021007),(868,3837386685926122905607),(869,38388006895661207953637405),(870,1860014135639719955),(871,140202833805519),(872,1860020734655873062),(873,1823994134176776196),(874,1842008532686258180),(875,229254349103172),(876,1878069770264739893),(877,563017030879117397),(878,140202833838287),(879,4612100396326377136164),(880,9408978992213727133853),(881,3547445),(882,563017029805318204),(883,15385147558008749203492),(884,33249260523574189116170278),(885,1148555359436914878),(886,11474338740137988890665),(887,1751958533056086060),(888,1769972931565568044),(889,14352044320389790793794),(890,9408947485158948487325),(891,1076464776828543126),(892,3350807),(893,126035128835757662777286697),(894,11806353092076122742801),(895,3350811),(896,2629917),(897,1013424278858154120),(898,3514653),(899,3547421),(901,3318049),(903,123709823844497),(904,9371513496330056687701),(905,3350821),(906,17046683732),(907,12987070831176427577376),(908,127008962699471),(910,139654687866934),(911,3547433),(912,3481897),(913,257515709381291302889053274120),(914,3547447),(915,14499618272979467206722),(916,37781330218939061262123040),(917,1783483730447679532),(918,14942340130748496445506),(919,1819512527466643500),(920,1842030525603495980),(921,1148539963052490914),(923,19647332212729983858376733),(924,3121461),(927,31133049917338539434254358),(928,923334691171475592),(930,3137847),(932,127008962420909),(933,122105418783589787157012497),(934,13134568225872583925796),(935,17047396478),(936,9408947493957323702462),(937,8117504253867792375965),(942,3547457),(943,76473007690298641351983261),(944,31133566511758590756855849),(945,9408695262138332397718),(946,123709555384525),(947,9076838537839242788999),(948,1139547610292060360),(951,3449161),(952,3481929),(953,3514697),(954,218259904036963),(955,1040457421293019302),(956,11806479192864883712017),(957,8449613206687674122437),(958,237502699683890),(959,837764099563708551),(960,3800484175735572308009),(962,4685765761687045447712),(963,4685909894469455093830),(965,136902083592256),(967,136904230830134),(969,11437553318590417379366),(973,38388006751547119590703133),(974,1139547060267884750),(975,1013430876934693071),(976,954875284611965063),(980,257520848090887012944982867976),(981,3514721),(982,900800198816596040),(984,954843394345042004),(985,864771401797632064),(986,1134987379439861884),(988,126035128867289459990233148),(989,3449189),(990,3481957),(993,123708548612241),(996,3481959),(1002,112713432170669),(1004,140202833592431),(1006,963850593599782998),(1008,14496743557),(1009,227057339220018),(1010,819735405523927094),(1011,1035908187637710950),(1012,1008886589873487968),(1013,89464237222577361335427080),(1014,139101174423714),(1015,107600485839676213861982281),(1016,2924897),(1017,4685909894469455093782),(1018,563003286044188704),(1019,136354073264332),(1021,255044968012293734397450125334),(1022,125909182521477),(1026,3137857),(1027,136351724003460),(1029,1474612),(1032,125907840344240),(1033,37783433305411993446514748),(1035,1148536115432800413),(1036,1148524019664044189),(1040,1139536612759576738),(1044,8523427206229543993549),(1045,65289410579971019784634500),(1047,12953338013),(1049,139104865493175),(1050,5172623584951930333818784113606856),(1060,999917328870719671),(1062,127008023060627),(1063,999917878962176183),(1064,999917328870744247),(1066,954875284611965093),(1067,1148536666665394383),(1068,9408979023552426246306),(1069,130857253478605),(1072,1116978476005171285),(1073,950370033166598281),(1074,1139516821416157346),(1076,123709958062225),(1078,71334740861516989435453573),(1080,139101979811997),(1081,1148557009174118615),(1082,140204712845519),(1084,12987079838376689000521),(1085,140200686092433),(1086,8523368657784918950023),(1087,1878069770868924493),(1089,972895730301067430),(1090,118209782268051),(1091,936854835097075848),(1095,4685936921012873895977),(1096,96718751479049957876768785),(1102,109955995041820),(1103,8707894651362471149736),(1107,7600914334117092573328),(1108,9335083936125573103778),(1109,118210252169382),(1110,4612235510914549817373),(1111,115762653687054612489314391),(1113,136904298651784),(1114,1445725307763654716),(1120,8302007725051510055048),(1122,33249260523575288963399721),(1123,421971238626495623837783361260723659489286),(1131,623989790068521253647528067228),(1135,9371972920119111884869),(1150,1148541614803321039),(1157,11806353092076257116189),(1160,136349240836228),(1163,1108005919353659542),(1171,1035941177416278183),(1201,38388006954235494054682697),(1206,12987079838376689066064),(1211,29319919527907518755242016),(1215,38388006895679902000422967),(1219,1540287703718486089),(1220,1540287703919812687),(1221,1107989974220185750),(1222,1720444885033271358),(1225,3383639),(1227,3383607),(1228,3416445),(1229,37782916796576829731733536),(1230,37783433354953239219109968),(1231,38388006945224996063715360),(1233,130857387319462),(1235,13023973324872827199510),(1238,140202229817554),(1239,3383679),(1240,1121500773102297223),(1243,139104798736604),(1244,106115691282594),(1245,454910296507981865),(1246,76473265994265715688210594),(1247,136903760969800),(1248,14563311688),(1250,14563409992),(1251,2892061),(1252,140204712886460),(1256,311994441502525245713119985710),(1257,1148524018187550862),(1258,3579091739247999451158),(1259,4685909893919564873760),(1260,38387453493361538668937248),(1262,1148544913472061602),(1264,1031448573710500004),(1265,136904231075936),(1266,38387195094807876370505757),(1267,140200014823574),(1268,140200014921878),(1269,3416405),(1270,436900847076155472),(1271,3579091739247999762464),(1272,2892097),(1273,2629941),(1275,3449173),(1276,792725353370058887),(1278,8191327264457543041159),(1279,14093884496543291547703),(1280,3579082728199984545824),(1281,1013428676904665224),(1282,19647332235249081842450464),(1283,5637570588),(1286,2089209),(1288,75264118746180302954217619),(1289,136905774579798),(1290,16711876791),(1291,16643686452),(1292,139103590645948),(1293,262470492037476332793191841836),(1294,16711868617),(1295,7933005284632488460420),(1296,1107986125593690175),(1298,17114341552),(1301,563000536660934709),(1303,1720444883154198590),(1305,1148544912331382946),(1306,8412688191692790612104),(1308,3416373),(1310,139101979771037),(1311,2793781),(1312,114360954527880),(1315,14564270166),(1316,14563328072),(1319,3514709),(1324,9187509989583680348329),(1325,1148556458747240655),(1326,106114617516196),(1328,3383655),(1329,2941285),(1332,9335052421375286984858),(1333,9335065933273479381197),(1334,17114800344),(1335,140202833805520),(1336,1139548159779184797),(1339,12953567401),(1344,139101174366365),(1346,1391681012522254396),(1347,4612235508163488948260),(1348,14020097521897922011165),(1349,118760745910417),(1350,314474552304843223513463930918),(1351,11437553318590417354790),(1352,38385793119740276106379296),(1353,38388006841624610300231709),(1356,76775054650753708889129102),(1358,972890232944361608),(1359,37783433282875301464260644),(1360,37783433305389451108974621),(1361,274854729019115366590001463342),(1363,4612235510912603635741),(1364,11363649245956354228265),(1365,38388006850639506874834999),(1366,257520848090832965900962103304),(1368,38387896201690914952200230),(1369,139102919516317),(1370,1067449880321269896),(1371,1139514621721690274),(1372,3800484176835083935785),(1373,38388006895683748747452445),(1375,37783433305410893599178784),(1376,1387141674270367780),(1377,13134635782615975370788),(1378,1540300898059345990),(1379,31435465893739874790965256),(1382,1112515016270610596),(1383,1396149973036736550),(1384,1139514621251829917),(1386,38387896215219308503482400),(1388,209463274037270),(1389,3514711),(1391,89464348029142593159110694),(1393,186923486978077),(1394,1711437685778513980),(1395,106115154329757),(1396,29319919527907518889558048),(1399,2398355985748044693536),(1400,1071976571437711533),(1401,37783433305411993916112928),(1402,15973613741),(1405,1148555905367113890),(1407,9076798003793396162710),(1408,106114684567709),(1409,1531279404817883209),(1411,4686035991409455538205),(1413,1135037963283333292),(1414,1148539963320803478),(1418,1878069772278210637),(1420,12987079838376621506589),(1421,103366375415972),(1422,562996686222671901),(1423,479138676634403133196872564140243677446176),(1428,3579051200253008281629),(1429,139103590695076),(1430,27985092676),(1431,123314344747336099095494722),(1432,3837305613436785819656),(1433,1589826199973699657),(1435,2040039),(1436,1720444882952634419),(1440,3210048751039303434262),(1441,1148553160883396798),(1442,1148557009711120574),(1444,38388006873149807557795872),(1447,1927609366165815349),(1449,2039991),(1453,16712122581),(1456,16711868599),(1462,8302025743849005637831),(1463,37782916814591228576866364),(1464,1531360224895541333),(1466,572025877857574941),(1468,563017029335293981),(1469,15973589168),(1472,186925366026269),(1477,1607853794636169276),(1480,1148555360443572414),(1481,1040432131183132807),(1482,12953493677),(1486,314470321470415540720478142508),(1487,1013428676904648840),(1492,4612235516961259692061),(1496,12953551010),(1498,123709958062287),(1499,123709555400912),(1500,123709555400911),(1501,1013428677374484637),(1502,1013430327178879133),(1503,2040033),(1505,12987070831177568526368),(1510,139105000005820),(1514,124807187701924),(1516,140204511650014),(1517,238047958835236),(1519,1040457422434017446),(1524,936845489248206983),(1525,14020088513048594579485),(1526,1107986125795221654),(1530,15975173135897138167840),(1533,9408663735841026490518),(1534,1013406682913538184),(1535,13208332683068834390054),(1536,1148544911525945506),(1537,106114684649634),(1539,125909249663177),(1542,1135011022027219100),(1545,1720444885033402430),(1546,9408947485158747242658),(1547,17114259637),(1548,15101313225),(1549,9408947485157673500834),(1550,27985150037),(1551,23690182741),(1552,436900847076155424),(1553,9408956492909435797708),(1554,108202698242201285109932073),(1555,136354408882380),(1557,14094708658021262041135),(1558,14564368470),(1560,140200686092464),(1561,208924121587772),(1563,972895730905170070),(1564,1711436584052031547),(1565,136353871487108),(1566,1860055372157902903),(1567,8449626707038980866180),(1568,1148557008100319415),(1569,37480722203628425615786028),(1573,1139542110049312935),(1574,186923755413577),(1576,1387164214124494853),(1578,1148547662855405744),(1579,13208337187768711176199),(1582,140203236393136),(1583,13134568226422474448964),(1585,968378385771675814),(1587,210015244607582),(1588,519972560299795235629690440237428496515116),(1590,140203236507838),(1592,9335165015761937146024),(1594,1148544913740783817),(1596,1720444884026400827),(1597,1148557009711014095),(1598,140204712624301),(1599,140204712566957),(1600,113811265822860),(1601,127008023109777),(1602,106115624304813),(1604,269902968788186869195566759980),(1605,118761685704840),(1608,981902380337037398),(1609,7969961829224622252167),(1610,38387453479834795660148768),(1612,1139540462862303419),(1614,9150557956290641444996),(1617,139103590383780),(1620,8523368657784785150088),(1621,136354073288905),(1622,139103590383803),(1623,9335178503470605254818),(1625,9408947493957592137926),(1626,2941239),(1627,1148553159809269922),(1628,122408425186410819356295234),(1632,140202162446514),(1633,12987070831177568362525),(1634,106115355779234),(1635,2040023),(1636,9297978721614351212598),(1637,19647332235249081641074710),(1638,7969930301278451204229),(1640,13023869716791220813832),(1642,1720444885033402462),(1643,1148555360443285679),(1644,140204712829133),(1646,140204511772847),(1647,792713258406576263),(1648,871608923411475773052359835680),(1651,107599010100150317097787465),(1653,235851418869828),(1655,11437445232199360462895),(1658,936845489248256133),(1660,14020088513050138124341),(1661,1076486768202145926),(1663,16711950519),(1664,139105000005852),(1666,125907840303268),(1667,125908041703600),(1668,17114800353),(1670,139102986404013),(1671,229256563695645),(1672,4612122919273993863197),(1676,14496628871),(1677,14496702599),(1678,2040021),(1679,7674638263315883761800),(1680,9335178527112722612397),(1682,227055460081686),(1685,31133566520768538924982345),(1686,129757876101284),(1687,2535556245424471096730552237522982),(1688,17114579127),(1689,129757876101316),(1690,9076770979996407218326),(1692,139104932896988),(1693,1148557009912316094),(1695,463926292661215268),(1697,15200585535083281694728),(1699,4612122917624860639254),(1702,169328817659957),(1705,17114579119),(1709,1013423728363954326),(1710,17114521813),(1711,140202833731774),(1715,17114341545),(1716,123708548505735),(1717,8523409190731657060485),(1719,17114456254),(1721,140204713099439),(1723,9076770979996205965462),(1725,549493034635927602),(1728,140202632405182),(1730,14093884498192558989367),(1731,15680200877151237996552),(1739,11437445230550093045801),(1740,12618144960200965808201),(1743,2040009),(1744,115457101809195093984813111),(1745,869298093988085922),(1746,1387177408398270493),(1747,32947139744644019507281964),(1748,1130525566757953671),(1750,1071986467646464175),(1752,572025877857476637),(1754,140204712960188),(1755,7932955736241568268438),(1756,140204712960220),(1758,67),(1763,16711852215),(1764,1441256895997812796),(1765,93096364764195256132927541),(1768,125909249401001),(1769,11806479192865823432736),(1770,9408654726442077364369),(1771,31435797993673398306619428),(1772,38388006895667805359087654),(1773,139654687866952),(1775,1040435979809603750),(1785,76473265944715673285705885),(1786,1878069770600489028),(1787,67103426629301357362954382),(1788,9335178522162974015650),(1790,927845989125062799),(1792,14020088513049064284205),(1793,1013431976379072695),(1794,15385147558008279416877),(1795,140203236565158),(1799,1148555360577765478),(1800,140204377366732),(1801,140204712976574),(1803,1148541614467629239),(1804,107598235323386772274618404),(1805,1013406682913554568),(1806,140204712763580),(1807,139103724937380),(1808,4686022490505305563183),(1810,1117016417478754461),(1811,140202833797265),(1813,186925366124629),(1814,125907840344228),(1815,12986944727637813633041),(1817,116560313417863),(1820,255046176679795867854066466838),(1823,123155436830816),(1824,123709957972125),(1825,1585320401457225760),(1827,136903760986196),(1828,16644284550),(1837,436899197473169440),(1839,14497013896),(1843,99135754568063921825587268),(1845,999917878961954963),(1848,1387164214124494889),(1850,68725181423645),(1851,8265145769249046364316),(1853,119687567288493311217205314),(1857,1022421581635739802),(1862,1108003718115508390),(1867,136354543141080),(1868,4686035980413466746928),(1871,262474118076930293647676858374),(1872,1441256888481579040),(1873,14905541226988472623148),(1875,13208422760010325221414),(1881,569517103277375175066670735496),(1882,140202833838225),(1883,11363649248705133223965),(1885,1387164214929825837),(1889,1148524020133937302),(1892,1387144422915153961),(1897,119688268305299409180672066),(1898,139103590449316),(1903,981897982156128310),(1905,3800484190580992712726),(1906,1878056576125411401),(1907,136354542837886),(1908,136353938473092),(1911,8486322024707429556361),(1912,16644235318),(1917,9408979010358152175778),(1922,14905446628856040955950),(1925,13134550211474074664996),(1931,102266461036706),(1933,1031427681043259561),(1934,105015642783906),(1938,238048294379570),(1949,38388006895682650913603606),(1950,139101174309026),(1951,563000536660975669),(1952,563003285440045109),(1956,67102135280663800927461526),(1960,9372022476213258363054),(1964,74356280534697629862477956),(1967,4612068860133533720605),(1968,194070312558621),(1973,9150287691929185067073),(1974,16644235396),(1975,1035927981732978822),(1978,21103746035594396545697033529974014005),(1980,1117016417277452492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13637181c11581 0x21f2029c55d1845 0xb2c372405f81f2 0x376c33a8bb10113) (w 0x134c42f866b0caa 0x2924001801b09fa 0x2ae33889bf138a 0x24f2056c06b1a31)) (q (w 0x39c2080c94d0036 0x3802081c27502c2 0x1df208dc4030e72 0x2aa41918693038e) (w 0xd7c55c85ed02c2 0x9d40b7858d0b9e 0x4ce29d87f4823b 0x4f631a8f510c59))) (q (q (w 0x2bfa0e0c5490a25 0x2a120f5c65f0aae 0x4fa114c2e50a16 0x1f5211dc143088e) (w 0x1d45cf428784ca 0xaa2163c38d099e 0x4d2021c0450086 0x4d619780f3190a)) (q (w 0x202a06dc0db1015 0x141441c4323995e 0x14042f0434789fa 0x10f60278146871b) (w 0x111e2b886e70f4d 0x25021cbc3970015 0xb7c398444b8006 0x20e4001883a85bf)))) (q (q (q (w 0xb3418b85de88cb 0x53415b448784ee 0xa4c675873c89db 0xa4e285816f05ca) (w 0x1712280c4731181 0x2852289c617077a 0x2c7442345499492 0xc715801a8b8b)) (q (w 0x9d40b78dd68bc3 0x1896202872c8c2f 0x12d623e84b5092d 0x9ea349c2db1a99) (w 0x9d4792427b862a 0x5e662681788dcb 0x202439cc9eb1c55 0x112c498477d9b42))) (q (q (w 0x8fc2ef85ee8897 0x1cb455187d703ba 0x1ad426c8413086a 0x2b9461986971b0a) (w 0x19d40268803101e 0xb6c13a829906d6 0x7e4772876c809b 0x104e07a8c3683bb)) (q (w 0x33e2026c31b0099 0x1a3c02644d99586 0x177e0a78b28809b 0x51604f83450289) (w 0xd1647282e11075 0x2dc05882070135 0x2c633a8aa68137 0x34ea103c75d1d41))))) (q (q (q (q (w 0x2bba3cbc5330626 0x3a7c3c947a3859a 0x1f5605588e08f8f 0x1b8c3de880309b1) (w 0x136616d828b0e76 0x7f617181fd0d2d 0x3f624280fd0955 0x12ae0018b810035)) (q (w 0x7b21c8c3910791 0x202a0f6c4830ab2 0x80c2d343c98b66 0x2cdc3358641113e) (w 0x19644bf88948ab3 0x2ac5a9866b1112 0x22522d9ca0d114a 0x228c1e580a3198e))) (q (q (w 0x3123ebc0ab0b26 0x31645187d7198e 0x18b421d83050ed1 0x34e42f988210c6a) (w 0x212c45180c51132 0x225a062c0ab0796 0x224a062c0c50b66 0x3165df80c51a3a)) (q (w 0x30c2182c725159d 0x158c1e1443b998a 0xecc26084128b67 0xd9426e83608827) (w 0x1f5e23880b889bb 0x1afa412c46d14d5 0x32da422c61d1b5a 0x13cc213484b8ac2)))) (q (q (q (w 0x217629c85be884f 0x13f40628f3f1115 0x21be069880a90bf 0x396c0fa882d10be) (w 0x20043c6875d111a 0x1e0c4c98989149e 0x27ac3d38b371136 0x2254062888b0bc2)) (q (w 0x34c79f880a83eb 0x13f40fa814f105a 0x228c6638d1d1126 0x20d2062c0c51116) (w 0x2bca069c3fb0aae 0x266a0fac67709e6 0x35ba1fdc5eb08ae 0x18e4577482d8626))) (q (q (w 0x20d616c8aa7029e 0x3a42fc34302ad 0x1e34247485790ae 0x21dc383812e90ef) (w 0x5ec405487d8a16 0xa5e14b880a82f7 0x202a440c98b1015 0x33c40542f785ee)) (q (w 0x37614480dc819f 0x202a065c0cb1015 0x9fc40540d781ae 0xc3e144830e84ff) (w 0x202a140c2811015 0x60c40542f385e6 0x61e0c3880a8307 0x62a0c4c1891015)))))) (q (q (q (q (q (w 0xa240c7418b8512 0xc2e144830a831f 0x202a444cb1b1015 0x305c405488b972a) (w 0x226655b880a911b 0x202a44dcb711015 0x2f54405489f97f6 0x22961448c0c9147)) (q (w 0x202a458cc7f1015 0x29c440548b79896 0x22ee4d8880a9173 0x202a45ecc711015) (w 0xa2471948bf9baa 0x23565f6880a9183 0x202a470cefb1015 0x3c6c40542f185e2))) (q (q (w 0x23de52c880a91df 0x202a1d8c3b11015 0xa240ca41138226 0x10561448414832b) (w 0x202a47cc289187d 0xa240da40138026 0x70e0e1880a836b 0x682131c2631015)) (q (w 0x20c40541a18512 0x195e32b880a8107 0x202a175c2eb1015 0x1ac440542f985f2) (w 0x1d263a4880a8d63 0x24d2144c2890ab1 0x34a2acc93b166e 0x10544db480b897a)))) (q (q (q (w 0x1de63ab8778882b 0xfda16fc2d105bd 0x15c36943f78ac2 0x2efc49d40578652) (w 0xa8431d8c248da7 0x155c35e42a194c2 0x24fa35ec65f0d12 0x6a480c93b141a)) (q (w 0xb945f5401b8006 0x76c77781d2920b 0x15340cd800e920f 0x34406483f2801f) (w 0x9d416c8cca8337 0x24360cc8dd89213 0x6843dd863d1285 0x12e434c881d0ffe))) (q (q (w 0x134c73a84fd1076 0x15247238c2d01e6 0xb6c35788670cd2 0x233432d85670cea) (w 0x6864a58895121a 0x6844a28b371295 0x13744328bb08343 0xa4e1be82928a93)) (q (w 0x3a9a3ddcbbf1295 0x1d1c2dc88658f92 0xd1445a83548b73 0x9b440e886f02a2) (w 0x24ba45ac8e5047a 0x252c7a089139a3a 0x2c2a48ac7bb1282 0x182403b862d156a))))) (q (q (q (q (w 0x202471786b5103a 0xdf46fa88b50f4e 0x24bc47b84fd1286 0x367c48e89151a3a) (w 0x1a3c4a5831b0cea 0x22d63dd894111ca 0x253c47bca0d1295 0x28fc58148b5916a)) (q (w 0x1e4a48ac275051a 0x10543e081910e4a 0xbd42f48f170a36 0x13fc35486a51076) (w 0x284c31f886709de 0x2cdc4a289430b9a 0x1a9c2f481a685eb 0xbd448a82cb034f))) (q (q (w 0x19ac3dd89410c7e 0x250c59b89450b9a 0x29242448a470ed2 0x69a17ac94b0ce2) (w 0x94a0d3c5cd0c7e 0x38bc2bb881d089a 0x53c0d388991666 0xbd4437883b09fe)) (q (w 0x292452387691286 0x2514433866b0ce2 0x252c3dd8941166e 0x22d44a688e50912) (w 0x252a0d3c94b1226 0x69c466825396a6 0xbd63de8f0a834f 0x1fbc20aca5d120d)))) (q (q (q (w 0x9ac24a87890f7a 0x292427e837d0b9a 0x69c3dd89411c8e 0x2cdc4a289430b1a) (w 0x19ac4a546a79296 0x69c4338f3c8f83 0x1a9c0bf89b88fdf 0x9ac3388a77082a)) (q (w 0x196c0d38b3710ce 0x1fbc4a6894b0f82 0x250c2f98288834f 0x251417c8d970dda) (w 0x252c0d38895166e 0x1da4616867085f3 0x1a9e16d8a04882b 0x252c72384ff0549))) (q (q (w 0x2d14102862c854b 0x15c43cb8aee8ddb 0x2b4441d814f1ec2 0x13bc72386ed0c3a) (w 0x34e42f982cb14da 0x1e5e3418867179a 0x1e5c4a181610655 0x25144a78a130d06)) (q (w 0x1eec4a0894b166e 0x233413a81a7112a 0x3204648416184a6 0x75428b8137047a) (w 0xb2c350883b06a2 0x391c523824715c6 0x34e40ca866916b6 0x224440e866d1286))))))) (q (q (q (q (q (q (w 0x27ac39087c90eaa 0x1e4c3a18747132e 0x23340cc81610636 0x252c59b894504a6) (w 0x69c44a87bb1282 0x25340d08268826f 0x69c3dd8941026e 0x3b943ab41379296)) (q (w 0xb2c0b0c4ff1216 0x21bc45e831b1076 0x24bc50a866f119a 0x250c48e81a71a3a) (w 0x4dc4a68d9f082a 0x6563dd89411296 0x13d20b0c31b02c1 0x53c48585cb07d6))) (q (q (w 0xb444c88888343 0x15dc22680b91482 0x23340868ee50f4e 0xa9440e80b502c2) (w 0x24bc433814f09fe 0x44c4a188951a3a 0x253c3dd8941034e 0x4dc6cf891d082a)) (q (w 0x4dc437402d9296 0x3a8c35186b482c3 0x2c643968b9d1886 0x1b5c3d388090a06) (w 0xb418082dd059e 0x58441d814f09fe 0x23fc4a3894f032a 0x22542e887bb1282)))) (q (q (q (w 0x250c1be8b37128a 0x69c68e892f082a 0x252c4a68d9f123a 0x1a0c66e8322805b) (w 0x1054089802d0caa 0x69c433894d1b3e 0x281a016c94b026e 0x1eec4a0850509fa)) (q (w 0x66454882688227 0x4dc139827f119a 0x2cdc4a281a7112a 0xb41a483451296) (w 0x25040b0883b029e 0x2bc40e41958f76 0x2045fa823d0496 0x391c43b887d0092))) (q (q (w 0x19bc157810d0d62 0x35c32b86bb0626 0x252c0d388950cb6 0xd241a281370226) (w 0x58441d814f005a 0x6560ca87bb1282 0x253c0ca8b491199 0x20ec1a2814f11ee)) (q (w 0xd243dd894102c2 0xb609b802d0226 0xb447288671761 0xbac43389b88227) (w 0x239408982f710ce 0x252a09bc02d0227 0x21943a341619226 0x6642dc8d96832b))))) (q (q (q (q (w 0x13fc1728a2a834f 0x233418982f883ab 0x7544a687ed09ba 0x4dc0b082690d5e) (w 0x23943dd894110ce 0x20ba09bc94b005a 0x20ec01688e510ce 0x3c74154402d826e)) (q (w 0x58610a80b8826f 0xdd41f3807d11f1 0x36c066816506e2 0x59626480d9071e) (w 0x1ac1f3804f021d 0x1ae1c784c902ca 0x1d42027c04f0891 0xd620b2c5630c82))) (q (q (w 0x14ec24f41d583be 0x31445041df9326 0x85622c837a818b 0xf52009c0130385) (w 0x31e2123c37908a6 0x94e6448da7086a 0x6a134ccc71141 0xb643c242a59cea)) (q (w 0xb765df88a0859f 0x199c24280ff0961 0xc840ce8ace81ff 0x225c34780c4833b) (w 0x9a444a40c585ba 0x31434388930036 0x9a63be801a818b 0x17e451e884515a1)))) (q (q (q (w 0x33ac5a742dd88d6 0xbe61ce81b685ef 0x1cba191c025177e 0x15e14c836b00ae) (w 0x28e03b80790145 0x1e22195c65f1095 0x2c0c1be85cd05ea 0x24a452489fc85eb)) (q (w 0x6a07cc0f90932 0x23bc062434592fe 0xdd633b862886e3 0x232a1bdc5cd0a35) (w 0x13f42ac438f9992 0xfae2d78b371302 0xe5e00583971a09 0x124467c81f70821))) (q (q (w 0x1d5c40187d3189a 0x28e437186f3149e 0x353427b85070e7a 0xb6c33a8aab1e7e) (w 0x8ee11d88a683ef 0x105640d80031039 0x3121d1c4cf0745 0x130c4ac41db83b6)) (q (w 0x11266638958886b 0x31224fc26b0189 0x15ec41541838306 0x13d626085a089bb) (w 0x244227bccb51849 0x23520afc15f0196 0xdf40ee451b81f6 0x27448841dd8ba6)))))) (q (q (q (q (q (w 0x15ee23387f68ac7 0xbc220bc4170035 0xbc652088bf1a3e 0x25922dcc05310e5) (w 0x2d4c49d462980d6 0x6c1a387868cab 0xbac44589b8868f 0x1a406242eb8012)) (q (w 0x195e6b380c480d3 0x20ba337c82f1079 0x2d4c41846878012 0x33fc46e46a18d0e) (w 0xbac5068db112ba 0x2a2438e46a38d42 0x2b8c5068a4f1002 0x1a8635182eb0d42))) (q (q (w 0x2ac1a2882f0b89 0x1a8413a8a0d0012 0x66439145c585d6 0x1714004866e8d47) (w 0xbac3508275163a 0x331c01645c5977e 0x19b22e2c5c50cdf 0x18f42f287b714c2)) (q (w 0x73628f81cc8bcb 0x130c59b80ef1421 0x171400d866e81df 0x331c68e81008b8b) (w 0x3cf435680c48c7b 0x2ac1e587691266 0x34742ac8b531196 0xbac663802d0c7a)))) (q (q (q (w 0x82231ec5c50012 0x26343168b0b0626 0x258c457853b0c12 0x2efc1358e471262) (w 0x18f434789010ce2 0x82605585c50ab2 0x1c7c0e3824f00ad 0x38402d805d05a6)) (q (w 0x38e419987810f9a 0x6642e6827507da 0x3141af85ed02de 0xbac1a485930412) (w 0x232c2ac89370c7a 0x171433780ab16a6 0x7f41c6869480af 0x1fe439a85e9063e))) (q (q (w 0x11ec14489631562 0x283413a81bf0332 0x300a0e3c53b0cea 0x3146e8826b0012) (w 0x24fc5df8931038e 0x24cc3358a0d0c82 0x36f4055866f00ae 0x232c2ac863d05d6)) (q (w 0x15e68e85c516a6 0x2ae17285050d39 0x420e3c1d70189 0x13720ebc5230a2a) (w 0x7f62608499109a 0x15741e7864717b1 0x9ae59b89588413 0x1cc2144c0fb113d))))) (q (q (q (q (w 0xd4c1ac8317048a 0x85a199c5cb07fa 0x12f442b44dd84ca 0x1fa40a780168b8b) (w 0x210c0a58822802f 0x18c02282af0cb6 0x26022e5c0f304fe 0x285c4c181b716ea)) (q (w 0x172c45980db1086 0x223434d8d690b82 0x1fda2e0c34902c6 0xfcc1fc83ff19fe) (w 0x17040b180d70196 0xc22e0c86f0692 0x112e498844b16ea 0x32c00b8d1b086a))) (q (q (w 0x20f40a5881f01b6 0x1704446895d10de 0xe9c1a3443581ae 0x130c269883b113a) (w 0x2e4c68d88411086 0x281c0638847002e 0x9fc43780db0196 0x35c07985c1111a)) (q (w 0x2ba00bc435029e 0x5040988119016a 0x3443f28063013a 0x31e07a88530192) (w 0x3b7c03180910b69 0x214c0cd8ab30abe 0x31c559855f1dbe 0xdba063c0d508d2)))) (q (q (q (w 0x15c48841318012 0x34743fb416382c6 0x58c1f983ff07f2 0x197c07a85c6868f) (w 0x148466387f686df 0xfcc3da83ff068e 0x7b20b1c16307f2 0x198442f41ed8d1a)) (q (w 0xd361a6801a868f 0x6a1fcc5291151 0xfc441441338266 0x34e32f80d287e3) (w 0x335a007c4bd001d 0x2de400d4335866a 0x11a65e1801a886b 0x6a290cb150035))) (q (q (w 0x197c40545298fea 0x17062ec8da68b6b 0x2a8a1d8c2eb0761 0x176464445c78bb6) (w 0x1766555801a8b97 0x6a31ec89b142d 0xce4159465b9a5e 0xce632e85268567)) (q (w 0xbda13ec4fd04f9 0xba440042f785ca 0xba600d8675120a 0x31212ec25d0189) (w 0x984062425f84be 0x5f60be80c484c3 0x3120bdc17b0189 0x9b4062425184a2)))))))) (q (q (q (q (q (q (q (w 0x95612a80c484db 0x31203bc0770189 0x1cc062407d80fa 0x1c603880c480e7) (w 0x312032c0650189 0x6a4062406d80da 0x6ae0d580c48353 0x3120d6c1ad0189)) (q (w 0x6c406241b38366 0x5fe0bf80c48363 0x3120c2c1850189 0x74c06241af835e) (w 0x7460e880c483a7 0x6e2062c1d90189 0x6fc0dd41b9837e 0x6360df818c8377))) (q (q (w 0x16a20c5c1bf0315 0x1f41f341bf8306 0x298c70c41d98982 0x6e21f3c58d17fe) (w 0x19c448841b9845e 0x91e1238222845f 0x1eb41d3834d0cf5 0x8bc26184d30fba)) (q (w 0x2efc3f4852d0f62 0x1f9c0b1868f0262 0xfcc1b980570f66 0x244459b800907fe) (w 0x9840bf81d08263 0x8be3338e8c82c7 0x22c12f80710171 0x97e0d7813080e3)))) (q (q (q (w 0x2cba1b9c26d0fad 0xfce2bb85750a7a 0xffe07a8a490951 0x149e59b805711d5) (w 0x7c2296c26103b5 0x220a2d4c26104aa 0x130472483b9035e 0x1426483908773)) (q (w 0xfa603e83e88723 0x54008800b0261 0x17d424f86348017 0x10c098401188da) (w 0x193c2d840159cbe 0x37c15482af0626 0x264c33281b11a4a 0x1a409845b1935e))) (q (q (w 0x3dc06481308c9f 0x1682336c0fb0fc2 0x41c154466f80d2 0x1dc087467b835e) (w 0x1a6e06681308d1b 0x3102350c64d180d 0x181c0a346ad8ac2 0x13dc6cb46b18952)) (q (w 0xbbe177818a89ef 0x8bc06282830b51 0x1c761c58a9c8d6b 0x1c860c8816703a1) (w 0x744059820d031d 0x19c136804b00a2 0x20f2033c00508ee 0x71a106c86f0896))))) (q (q (q (q (w 0x614225c1db1ede 0x254407980f11c7e 0x254c06f810b1dc6 0x132c498891f166e) (w 0xf04062410b8ce2 0x97a1e0c2a9055e 0x97e4f489e7050a 0x1c8e338810d0a59)) (q (w 0x1cc602b820d11cd 0x10020fbc1f70035 0xc6c0fb44018352 0x255448187310ea3) (w 0x247c02b88e70932 0x233c33884cb1262 0x278c43587230802 0x4c403481c68e63))) (q (q (w 0x25723bec7310196 0x95474c8041045a 0x1fa408b81d3047a 0x20f40e3806900ee) (w 0x15c473886b1ebe 0x19c426589310036 0x1063be87310e46 0x1cc40208137119d)) (q (w 0x106085886b0e46 0x5fc09bcd3f12a1 0x233c1548f1d0e47 0x59c59b895310d6) (w 0x16342e681e48e63 0xb6c13a89510516 0x7960b3817b02fe 0x45c08c877f0261)))) (q (q (q (w 0x257208bc143028e 0x45c189822d03ee 0x1cd44c9849d0a66 0x9d47af828b107a) (w 0x2554435890305b6 0x254c1d3805711ce 0x150a0fbc01b166e 0xf541c08b030812)) (q (w 0x293c24e86750cee 0x264c53087e30ee6 0xf9c3db87bf053a 0x1734771837d1c32) (w 0x7dc0c189510b1a 0x239c4aa890303ca 0x254c48f83a700ae 0x132c498801b166e))) (q (q (w 0x1040b3810b0ce2 0x1cc4391840083cb 0x1040b381e5119e 0x247c59b895310d6) (w 0x42c33884cb1262 0x59c0c281368083 0x24c459b8953123e 0x42e02086710996)) (q (w 0x21ac2968401038d 0x112c085804100e6 0x10400280730216 0x2b7a020cd9f166e) (w 0x1e041a587cd0e3e 0x17440cc81ef07da 0x126406d820c8217 0x28344ae805711ce)))))) (q (q (q (q (q (w 0xb2c0b38ca2826f 0x1a4c146828f12b6 0x25443a18a3904ea 0x254c0cc810b0f26) (w 0x257409b878f166e 0x1046cf891f141a 0x71a020c05711ce 0x1044ac410b830a)) (q (w 0x4de0d880c48083 0x71a032c06519bd 0x6bc03681858782 0xc743068c1280db) (w 0x17b40b9859e83cb 0x7de17185ed1716 0x2a02106c4370881 0x197c158428b893e))) (q (q (w 0x226420c8844853b 0x1a0c2fc8e1d0d4a 0xd2e228856e8563 0x1140f8817b03b5) (w 0x18540dd41ab8356 0x3b0c32583350d7e 0x197c19888ab01f6 0x28641fc8564866b)) (q (w 0x13d21c0c5f3137a 0x20841c043c180fa 0x1474288800a8703 0x10061de84a487cf) (w 0x4a204cd0d0e65 0x60c2d640138be6 0x1ff41f181308833 0x317457a822687c7)))) (q (q (q (w 0x16d400542278c2a 0x74a007c00f0b8a 0x118c00541ab8356 0x11062638586886f) (w 0x160c231850f0015 0x110626384410eca 0xe0c0f08bb90015 0x73400544b38966)) (q (w 0x169a0e6cbb9177a 0x4c227ac60102fe 0xa14287c06900e6 0x6bc08382628a23) (w 0x14760208940820f 0x19246d48cfb094d 0x129e32f86c10d86 0xcae51e83070655))) (q (q (w 0xf9a2a1c3771be9 0x2a1f3c85918f6 0x2a0abcd5f02ae 0x120c0e0456f8142) (w 0x15341f345838d12 0x1f6414f43e78cbe 0xb7400545878626 0x197c34188751566)) (q (w 0x3d40f5800a85bb 0x10222cfc4c10826 0x1b8400585570a2e 0x14b2204c8750a62) (w 0x20c70b417b82f6 0x22e228bc0090cbe 0x144225452d8d06 0x14045014531838e))))) (q (q (q (q (w 0x1a7a280c07d099e 0x7f22e2c4bd01f6 0xedc03e81d90726 0x36e20eccbdf0366) (w 0x268c11746018aca 0x16a409b469f8362 0x377c076833b0a1e 0x18540d889a3075e)) (q (w 0xcee236800a81db 0x2f643238227079e 0x2a1d7c3db0a9a 0x82630a86bd0412) (w 0x21d415886bd0015 0x16440c189e08563 0x191e32e8cb2879f 0x6b612a81ad0189))) (q (q (w 0x822352c5330d15 0x82624f861516f6 0x2bc22e2c54d0b89 0x1a2c4ee86470b52) (w 0xf6c30a865d0aaa 0xd0437b86048c8f 0x8cc0dd41e383c6 0x13e02786c70ec6)) (q (w 0x13a118c2310375 0x194419c404f8ca2 0x3304082864b13ce 0x214402784a88467) (w 0x4c2027c0fb0cbe 0x244068825713f2 0x563f0801484af 0xd92118c0490461)))) (q (q (q (w 0x1a844d643398662 0x230a1a0c4c10b3e 0x3ec44044a985d6 0x1a5c28385c08c0b) (w 0xf440dc45078d32 0x9d420141b99c0e 0x1a2e1698c3887a3 0x2262350c5c10d29)) (q (w 0x197c6da82b10c3a 0x1a242ab86ea8563 0x6e40e185f50016 0x2a7a0dcc6150e32) (w 0x216c005455785b6 0x62a30ec61507b6 0x13ac64946bd90da 0x2a363c331066a))) (q (q (w 0x10f41e345158a2a 0x241d743c78c0e 0x78c11981ba875f 0x33044f3864b00a2) (w 0x1461a181051092 0xe220f1c0d90261 0xe8407f423380fa 0x15602a850f07b2)) (q (w 0x6c435a88850a1d 0x1d042b780b681ff 0x10f603b826d0713 0x2a2a4c0090a91) (w 0x9b43a0838908ce 0x2052370cab30adf 0x4c2063c8db018e 0xab414286f781a2))))))) (q (q (q (q (q (q (w 0x1b8233dc6670cf6 0x3c746e546e180ee 0x1c8e00481f305ae 0x16b209bc26d026d) (w 0x17dc0bf84dd0842 0x137627a8df28843 0x111211dc1190475 0x119c05084a10abe)) (q (w 0x2cba082c009020a 0x14f42b484458666 0x13c47648b9c8e63 0xccc1f7476389f6) (w 0x15ae29b84530ad6 0x11c43bec6b70335 0x2fc0cd477f8122 0x34ca05fc0090b22))) (q (q (w 0x387c2f980bf10aa 0x11c3be800a817f 0x2405f81051566 0x1b34010828c808f) (w 0xeac36a80e904f2 0x1740fc83d906fe 0x116437c86ff09e2 0x4143bf800a8043)) (q (w 0x1702074c0091566 0x1e8a082c4031552 0x199c25f419b84ee 0x143c2d041f98772) (w 0x114412640ef81de 0x14f44ec81a5192a 0x86c18241a58636 0x183c35c8c95101e)))) (q (q (q (w 0x1f1a10dc31b0a7a 0x269c55687250072 0xfcc5ce84330f5e 0x286c65c844f13b2) (w 0xc6c0cd83fd1e0a 0x3882126c78505ae 0x2e74677819f032a 0x27ac0bc419584ea)) (q (w 0x90c1ab87571472 0x4287856f1046 0x613a80e70176 0x242f9859109b9) (w 0xf46c387468177 0x201cc19d0072 0xc6c24c80391566 0x68c3a1400186fa))) (q (q (w 0xc6c13a80010546 0x405d89648003 0x1c4c37c819512de 0x93410c821b165e) (w 0x25d43c2819b05ae 0x13c427d8cc7121e 0x208a000c31b09de 0x69201cc1510dc2)) (q (w 0x76451a403d973a 0xa3a05dc07d076e 0x1c9437187930e42 0x1ae464a880f047a) (w 0x2e740ca8f051972 0x66c16b80bb12de 0x9d448789750f0a 0x2924494807d0636))))) (q (q (q (q (w 0x122424c80390002 0x627884fb198e 0x21d4559832b0fed 0x331c46c80011306) (w 0xc4c33d40018012 0x1c8c50d40bb81f6 0x1843ab853d1472 0x66c487897506a6)) (q (w 0x2e7434f896e81cf 0x32e422789d90c12 0x39c16b8f051436 0x3ec333890f12ea) (w 0x6bc35a40e78336 0x15d429980551c92 0x1d643ad876f0f56 0x208c22c824306ae))) (q (q (w 0x15600480bb01d2 0x39a07fc00901fd 0x10244c180bb00aa 0x13c427d8cc70002) (w 0x182c4ec40558012 0x1aaa05dc53d089e 0x6bc72440e78c96 0x2b442fd80e7045e)) (q (w 0x3ec33d833f1e3a 0x15449440e78012 0xe244114055998e 0x7e402a407b80f6) (w 0x60008cc70072 0x32ac11e824300f5 0x18644b740559566 0x28f42e68ad10dda)))) (q (q (q (w 0x2acc4b287f70bf2 0x2432f8db910ea 0x17540d187a680f7 0x32e4227803d0aea) (w 0xff47828a1b0fa2 0x25d43c2819b05ae 0x5e618d8275121e 0x19cc4b28d210ebd)) (q (w 0x8645688e210b9a 0x10f441141958012 0x1d5a0cec44d08b2 0x208c12183570346) (w 0x1754064850f0ade 0x1cb43e78ab3032a 0x13ec27881790436 0xc6c01c890f12ea))) (q (q (w 0x13bc000807b1306 0x13bc073407b91b2 0xf42eb407b80f6 0x13c41fe8a1b0fa2) (w 0x9d4487897509f6 0xf63c282cd05ae 0x265c3aa805506ad 0x1cb43e785d719de)) (q (w 0x260c18d803d0436 0x13c446c82dd04ea 0xe4487897509f6 0x2403d89290002) (w 0x331c03d892903f2 0x216466c80528003 0xf7a01ec0090cbe 0x35449d4053843e)))))) (q (q (q (q (q (w 0x19a203dc00100ab 0x196400084991c8e 0x1264616400180f6 0x1e1464588d880f7) (w 0x53c16c80cd0a1e 0xf44c1807b01cf 0x4c203dc93b1086 0x5e623e80cd00be)) (q (w 0x13bc42184ff00f5 0x29a000ccc70002 0x13f449d807b8a0a 0x60008981032b) (w 0xab2077c4c301dd 0x2478e81f10506 0x450e80ee8347 0x242b080508003))) (q (q (w 0x1c641f887f680a3 0x696053893a81df 0x7660b783630a11 0x21020fcc7530d79) (w 0x35441f421981aa 0x87e2af877a8437 0xddc10c81d90436 0x2cdc16d858f096a)) (q (w 0x29b449f421b8012 0x156432a838f121a 0x14140d28e470436 0x13bc24c868f09fa) (w 0x2416e421b8002 0xe2c0fc8e2c845f 0x9d40cc8a9083f3 0x260c10f884f11b2)))) (q (q (q (w 0x25940a7847d007a 0x210c16c837703b2 0x5e44b7898101aa 0x11f461680d9092e) (w 0x427784991276 0x11c46c42438436 0x854339882313fe 0x106c1838d210e62)) (q (w 0x62c3ab87a71012 0xddc01a8b2d0736 0x36e42f98d331306 0x26ec4b285911c3e) (w 0x25d400084ef1252 0x122410d8981121e 0xd612184ff1086 0x32ac26f88631951))) (q (q (w 0x21342608ab301ea 0x210c10d8981006a 0x244b7824309fe 0xe943ae8444806b) (w 0x174410a8aad0f5e 0x82023c45900ba 0x1d645978a390ede 0x1cc429e87550eae)) (q (w 0xa640748823008e 0x210c48789750932 0x260c01a85d109fe 0x90c4dd89651b72) (w 0x86c4c084ef0002 0x1e140cd8f748043 0x8446c831b034e 0x174427d84f1121e))))) (q (q (q (q (w 0x25946dc8983006a 0x13bc00082431376 0x1d8a010c21b1302 0x2ac43a1867d1472) (w 0x66418d8acf034e 0x208c07488d904ea 0x260c01081510ad2 0x17444dd89651b72)) (q (w 0x2604487800109de 0x90c27f88430436 0x9cc1004021806a 0x6442db8c630f9a) (w 0x173c64a86e90626 0x27cc19940478b1a 0x182c5ce8b2f1d76 0x4c20cdc4fb09e2))) (q (q (w 0x11c29980c901f2 0x54412584870336 0x40c46c80e91046 0x3442fc81f912ca) (w 0x3d42098cab0016 0x292411789831566 0x13bc24c80211252 0x260448789750002)) (q (w 0x90c27f88430436 0x68a000ccc7006a 0x73c15484f50352 0x1b74720800a8043) (w 0x151431f81c0806b 0x16045b6833b0906 0x12f42a784a501ea 0x13bc0008959008f)))) (q (q (q (w 0x1e7c00540f9998e 0x1cda0cdc8250212 0x153c0cd41a7847a 0x2564277819b897a) (w 0x25620e0c001198e 0x73e66380010a9e 0x52c2c084791045 0x73c27188d90f36)) (q (w 0x44ac84bd09de 0x7044c0850b1276 0x3e666380f91086 0x11b400583db01a5) (w 0x34e2bf88fd08e6 0x256425e80f91306 0x62778001198e 0x238c47384fd11e5))) (q (q (w 0xbf44dc838681f3 0x5743c041c18012 0x834258415d86be 0x7e63318766839f) (w 0x1a6a100c009102d 0x83661680d90cde 0xa2c43084991276 0xe5461d8d768437)) (q (w 0x24ec61680d9092e 0x1924342884309fe 0x17cc68082ff136e 0x23c427784991432) (w 0x173c30b88d8845f 0xddc4b780f70b1a 0x125c06681790262 0x24ec23e8c2d01b2))))))))) (q (q (q (q (q (q (q (q (w 0x210a121c4ef0932 0x259412184ff0382 0x13bc4c0821b045e 0x6544ac800111e2) (w 0x12cc49d41c192b2 0x23c401289810a16 0x732000c1c10002 0x7040008843097a)) (q (w 0x341c4b24001998e 0x1bcc043812e8383 0x14f4383845308b2 0xadc4018abf0a6e) (w 0x21e1728a890cea 0xf643a84310079 0x200c227875d0ad5 0x19d45728abf15e6))) (q (q (w 0x15746c0412f85b6 0x19441188db6839b 0x8aa10dc6071092 0x7c2115c6670a9e) (w 0x244dc41f18012 0x8c60048b00845f 0xbb2121c00915f5 0x245d8424d8012)) (q (w 0xab600488988547 0x305216ec0091835 0x241e442ed8012 0xc1e0048a32860b) (w 0x3002195c0091989 0x246fc433b8012 0xdfe0048da286c7 0x23821c3c0090de9)))) (q (q (q (w 0x2478e43898012 0xe3e0048f488717 0xae21d2c0090fd9 0x2415a42b98012) (w 0xc9e0048326856b 0xb121d5c00915cd 0x2422f42c58012 0x8b6004822c876f)) (q (w 0x21621dcc00910c5 0x2441043c98012 0x816004820487b3 0x3d621efc0090e65) (w 0x2405a43f18012 0x20e0048082816b 0x287a1f9c0090875 0x242cd43fd8012))) (q (q (w 0xbc600482f08807 0xa22204c0090871 0x2408b42898012 0x3b600480ec822f) (w 0x20621f3c00907cd 0x2435a441b8012 0x10ee00485a88873 0x89a0d5c0090355)) (q (w 0x2414e42278012 0xe060048380853b 0x95a21ec0090c8d 0x2415842578012) (w 0xac610089828013 0xa62d6802903b5 0x5e2222c4e70261 0x86c0a3417981b2))))) (q (q (q (q (w 0x113e066850e8437 0x14cc1ff445f821e 0x1f8409843ff8932 0x121e26080f5015a) (w 0x13a25acf610aed 0x15841a189ad0c92 0x37dc10d404f8982 0x39ac33380fb0a8a)) (q (w 0x12fe7018607097a 0x832261c54911e1 0x1b94401420d8932 0x13764c082e51512) (w 0x23644ac88430986 0x115622a8d4c89cf 0x139c278cd5d1305 0x13ee32b88f089eb))) (q (q (w 0xb2c1728db51301 0x13ec081896508aa 0x139c4c184f51276 0x23644ac884312de) (w 0x834715893a89cf 0x260454487ff13ee 0x210c10489830986 0x5e2104c95911e2)) (q (w 0x5e649d8499185a 0xe04106c9bb12c9 0x23c449481790912 0x3bc06c84448703) (w 0x11f424c8c2d00be 0x5bc36584f080bf 0x2564421805f12ca 0x24ea077c98104ea)))) (q (q (q (w 0x260407784459cea 0x236427382090702 0x127c1b240ef9086 0x8444fc4209865e) (w 0x229418788230376 0x14cc4c1835d09da 0x86c028832b1302 0x22ac1418209074a)) (q (w 0x210c19782bd09d6 0x10c417e405181f6 0x9cc5108b388377 0x1fe437189af0522) (w 0x25644c18a891006 0x138c29980fb0cce 0x6ec4c0833505ca 0x17c6bb896502de))) (q (q (w 0x126423e8c2d01ee 0xc9c07f86671086 0x17e07d895900a2 0x34b44b2816f0dbd) (w 0x260416582130416 0x17c49d83a5026a 0x3ec02880ff064e 0x23c4000895901de)) (q (w 0x23641148d4c80a3 0x12cc49d884305ca 0x260400789830cea 0x17e4788051004a) (w 0x235a077c4bd0455 0x153c07a8383122e 0x17c3318025097a 0x23c402884b301de)))))) (q (q (q (q (q (w 0x1460a782ce804b 0x17e421803d1306 0x53c077c79b09e1 0x3dc02f898081ef) (w 0x9d40da405f9086 0x17c22a893a81ef 0x17e012884305b2 0x200c0dac6e30d25)) (q (w 0x1e720ddc2d915ca 0x82625e819b1772 0x124c11e837d0381 0xc4c0a5846d0e6e) (w 0x34c25388230a5e 0x260c2a68e270b6a 0x293c10489810376 0x12cc49d83090e7a))) (q (q (w 0x9449488430002 0x17e02f8959097a 0x39c10f81d912c9 0x75c4c1849706ee) (w 0x210c01282d9007a 0x34e24c8c2d08fa 0x245c18983dd18c5 0x12c2f388431576)) (q (w 0x34c4c085331a6a 0x11f424c8c2d1aee 0xc34271866701f6 0x13c44b7805f11b2) (w 0x2c7c62f404b92b2 0xc043de87a708a6 0x5cc3c489eb1402 0xbd4581837d0b9a)))) (q (q (q (w 0x1cc237839a81a7 0x9840bf81db0b5a 0x17cc010833f0716 0x21e43ab856a8043) (w 0x3d8460e84b50ae2 0x34c4b240e7829e 0x24a4487868f0042 0x864c1893b12de)) (q (w 0x1b7c0fd801d010d 0x39c010898110fa 0xb6448789751306 0x1ab4494893b029e) (w 0x17c46c866701f6 0x12c01289590002 0x39d44c0401d9086 0x210c025893b003a))) (q (q (w 0x8d2010c209003b 0x4ac088854f1182 0x457288030e0e 0x208c0a584bd05b2) (w 0x2ed4493404b9086 0x260c2a68e170b8a 0x844c082950096 0x236407d80250d1a)) (q (w 0x12e00e84bd00be 0x2dea043c7851305 0x384c2dc8313034e 0x7416c80870c2a) (w 0x944218959029e 0x53c077898081a7 0x34c07b884312b2 0x3fc46c40d3804a))))) (q (q (q (q (w 0x5e2069c01d01a6 0x243c000898301ce 0x210c012892912ea 0x39e069801d12b2) (w 0xf449d86010419 0x34c00e892901ce 0x243c000812e803b 0x210c0a7892912ea)) (q (w 0x26044ac802501a6 0x260422284f1003a 0x66a00ec843003a 0x6444c085130f3a) (w 0x265c4018a8f15ca 0x9d418487350dc6 0x3fc1d788d91306 0x9416c80010096))) (q (q (w 0x7201ec01d1086 0x153425f404b852a 0x844c08db11306 0x17c46c804b1276) (w 0x8601e801d1086 0x740cd84010f39 0x59c682405f8042 0xbdc543896506ee)) (q (w 0x151449d87f70526 0x236407d804b0a1a 0x24a4000804d0cea 0x7425e884305b2) (w 0x198c2d78025007a 0x9602f89810042 0x8401283af1305 0x861e0801d803a)))) (q (q (q (w 0x25940ae84130861 0x9646c801d00d6 0x139473b8149041d 0x1a1439a8d01132e) (w 0x32ac11c82371a9a 0x18b409e88110596 0xf642f983f90c6a 0x74012888f12ca)) (q (w 0x23644b7898311e2 0x210c46c84dd0042 0x121a012c98312b2 0x7401282bd0186) (w 0xa741fc402591e2 0x1c74013818a807b 0x7ac3fb82871c5a 0x83c18980df039a))) (q (q (w 0x369439a89971b2e 0x40c4b2803d1302 0x8401286c711b2 0x74260884311e2) (w 0x144421402192de 0x98431740259306 0x6a40d186270bfa 0x104c07a807d0872)) (q (w 0x1d417740278cce 0x178a01ec71d1c5a 0x242c1ac82bb15ca 0x200c110874d0256) (w 0x29843de87050eae 0x1cec39e8a390dc6 0x5bc2e78eb70e6a 0x1014013803d12ca))))))) (q (q (q (q (q (q (w 0x199c48b8cab0fee 0x3d4209802511b2 0x7426080011306 0x210c0a782d912de) (w 0x11ac6668910804b 0x1584257859f01fa 0x7403e865f0982 0x9e4ac8021004a)) (q (w 0x167c07e83b90e39 0x40c4b28561135a 0x12e32f801d0982 0x9c025804f11b1) (w 0x744b78021004a 0xee4654402192b2 0x3d448b84df1956 0x9642686630982))) (q (q (w 0x7403f801d0042 0x861178360803b 0x43c013c0c90a1d 0x12c0688c3a8097) (w 0xdfc2108964809f 0x38045ce82cb0bd6 0x28bc34c868b0d2a 0x293c4d788011826)) (q (w 0x19d424f890f0f06 0x260425b893b091e 0x44b7801d0516 0x1fe22c881280bf) (w 0x17c189808906b9 0x19d425b893b093e 0x400e828b1302 0x13e027801c80bf)))) (q (q (q (w 0x13c02f841b1305 0x17e478801d093e 0x1fdc31f8649039d 0xf642f98bcd184e) (w 0x22617f88711566 0x2b1a061cc1d0e85 0x1742e88cb906f2 0x10444ce40d388b2)) (q (w 0x17422c80d30f52 0x1072069c6750ba2 0x14cc08b40e7984e 0xd7416582fb15e6) (w 0x208c0a9826f01a2 0x1bbc38487d301a6 0xc4c18f86f10e5e 0x46c71080c31b2e))) (q (q (w 0x25d448782750bca 0x15244c08675024e 0xb2c03f40ef91e2 0xcac12b835d1046) (w 0xa0c1428533184e 0xcbc15e88ab0436 0x260433a80ef11b2 0x25bc00080f50a92)) (q (w 0x17c00e88f11252 0x17ba03fc4b71276 0x14cc613899f080a 0x1f4c06981530d62) (w 0x1bc439786ef0e12 0x30c6cb8313063e 0x260433a811b1c42 0x243c00080f50112))))) (q (q (q (q (w 0x17944b2812712ea 0x25bc13a80d51276 0x1fc33688d900be 0xac449488f1003a) (w 0x15da02fc01d11e2 0xe4559819d183e 0x9d40618a8e80ff 0x30e00089830332)) (q (w 0x2362069cc1f1c5d 0x208c00e80c301d2 0x2602061c00101a6 0x30e06180d39e7e) (w 0x2602074c0d50039 0x3a449d8f4100fe 0x1fe494801d0002 0x1fc07480c31275))) (q (q (w 0x17c494896f0002 0x35cc15c87f680ff 0x30e32f88751566 0x38bc077c7390f4d) (w 0x30c06940f79046 0x15846ae8b0d1276 0x30e00e800101ea 0x17e4ac807f00be)) (q (w 0x223c64e803d12c9 0x260c06880c907fa 0x25bc027866d11b2 0xf602f84c1003a) (w 0x130423083b307d1 0x742578e4880ff 0xf601e805f0982 0x38942a583bf1c91)))) (q (q (q (w 0x7401e84bd008e 0x39240d980c4807b 0x13c478849f021a 0x3a7a027c01d007a) (w 0x2f45478c2b0076 0x1d7439289af06ae 0x6742bb87af0f4a 0x2acc01dc2d7059a)) (q (w 0x3d044c08039010e 0x25d400089830636 0x13c13a85af003a 0xf407f88d91252) (w 0x34a02fc4b71276 0x17c30a856110e6 0xf44ac804f0002 0x21a02fc4b71276))) (q (q (w 0x260448b80390076 0xc6c074893b1e82 0x744ba80011306 0x13c13a86630b5e) (w 0xf407f88d91252 0x2564027805f0186 0x774411403981ea 0x2243fb89651906)) (q (w 0x7400088711566 0xa3a01dc0f5007a 0x1a542f485ad02ce 0x9d451c89990a86) (w 0x10fc609404f8cea 0x13c3a18809159e 0x3d4073404f8b22 0x170465c899c80bf)))))) (q (q (q (q (q (w 0xc7c397805f080a 0x1c6402783130642 0x243c22c81dd12ca 0x24a401e866312ea) (w 0x46c49d801d12b2 0x260433a803904ea 0x7e4724404f8002 0x17e61387f70906)) (q (w 0x9bc02f810d0e81 0x162c12640879906 0x2362044c591026a 0x7744b28089009e) (w 0x24ec01d80871046 0x24a401e8001096e 0x8044c1803912b2 0xec49d4087803a))) (q (q (w 0x392201dc01d01aa 0x9bc02f874100c6 0x13c411405f9906 0x236401d80d500be) (w 0x8044c180870cda 0x2564494803d003a 0x1e3424a403b8072 0x59c6998bdb06ee)) (q (w 0x2fc70f85f311b2 0x24ec01e800112ca 0xe2027c01d01aa 0x24ec02789291376) (w 0x24ea01cc01d01aa 0xe44c080d51e7e 0x74000803b11e2 0x12941de8e248003)))) (q (q (q (w 0x401e801d008e 0x4012803c8003 0x8c412e80208003 0x865a988ca803b) (w 0x12945db83830b39 0x13dc31b8ab08073 0x666380008077 0xf604b86030851)) (q (w 0x1072023c24d06b9 0x3844201404f9c82 0xcfc6ad405f99b2 0xd0c7208156810f) (w 0x2c640ea40898cc2 0x1d5c2ba8e4302e2 0x1cd439e8a390f56 0x18418e83170606))) (q (q (w 0x149402f406185b2 0x2a6422181c480bf 0x43c06c8f6c812f 0x2fe101818e817b) (w 0x30e13a81991681 0x932069c4c31301 0x76118801d04a2 0x260c54481df0ff1)) (q (w 0x1a62073c0011296 0x39c05340e995b2 0x12a07fc49f144a 0x24ec26a83451de2) (w 0x260c073884301fe 0x159c000894b144a 0x106a025c929093e 0x270405e40ff893e))))) (q (q (q (q (w 0x13f407441039276 0x260c29d86750206 0x12c1e5807d144a 0x23c4000894b093e) (w 0x30c46c404b81a6 0x13f479d89828187 0x14ec27681a481d3 0x44a5898301d2)) (q (w 0x14ec2068982821b 0x102c082412b8a66 0x1fe439a87a50d2e 0xe9c69880c2820b) (w 0x14ec095898312de 0x30e000894b0a66 0x252c07380e90349 0x5344ea40e78002))) (q (q (w 0x9bc42188230a0a 0x39c097ca250d0e 0x24a4000894b0186 0x39e13783388187) (w 0xe9c2e8847b1a85 0x2314314893a826b 0x210c46c823d1cea 0x30c3438d31144a)) (q (w 0x1b0c304812b12de 0x14ec4c18533066e 0x31b2095c0011296 0x4f619b83071c22) (w 0x40c03c810d1045 0xf2c000894b01d2 0x30c000894b025e 0x33448840c38256)))) (q (q (q (w 0x2f4056807501d3 0x34c061804a817b 0x168c34c404b91e2 0x127c51289830cea) (w 0x23c4069819504ea 0xba4329893a8187 0x289402389831086 0xaa40d781a9093e)) (q (w 0x23c406188d9065e 0x44a5804b01be 0x17440cc803a808f 0x4d201dc275074e) (w 0x231a061c45900ba 0x1b8c4d78ac10302 0x1a6440187f90e4a 0x152403d89808207))) (q (q (w 0x24a44c183451276 0x19d408180011296 0x25d448789830a76 0x15244c080e301c2) (w 0x30a03dc0011296 0xb044b781430a66 0x9bc195833b1046 0x1ec51283370546)) (q (w 0x44a5892901be 0xe9c2e88aac80f7 0x23c441989808207 0x1ec46c8195021b) (w 0x4ae025804711e2 0x1f6c0f982bb0de1 0x171c308832709c2 0x21e4229847b12de)))))))) (q (q (q (q (q (q (w 0x263466a822512da 0x1fe440089af0f56 0x43433a812b0d32 0x25d448789830a76) (w 0x44a5892901be 0x12c023807b11b2 0x30c4b7412b91e2 0xaac4118533025f)) (q (w 0xcc4073864b0d82 0x23640958ec30cc2 0x44a5892900f6 0x11c02580df11e2) (w 0x6dc4e080bc808f 0x252c1e589810036 0x132405e407b8002 0x2f42f0893a817b))) (q (q (w 0x65434c87ff13ee 0x252c4c1807b0cea 0x37203dc0470002 0x3400280ad0992) (w 0x96416089d30152 0x1a1c151826f0656 0x11c03d8a2508fe 0x16478804b01be)) (q (w 0x3649d82e5014d 0x11e1e987450b55 0x130c4c0800d0009 0x252c4c18929068a) (w 0x8ec195400d8002 0x3cc154835d04de 0xb94421804b865e 0x23c400688d9021a)))) (q (q (q (w 0x108a006c0050596 0x44c081b708fe 0x3400282cb11e2 0xfcc1d4838680f7) (w 0x208a054c533066e 0x30c443d833b025e 0xb9442180ff0152 0x252c494800d00f6)) (q (w 0x1416588f10002 0x33406c8562801b 0x644558407b828e 0x1f41ae80c50626) (w 0x1400682cb093e 0x44a5853b11e2 0x2a613a80d30cea 0x115c2e086e318a1))) (q (q (w 0x27b436d862b0f1a 0x4cc0a987f30bc2 0x243c05e893b09fa 0x19d429d82e5001a) (w 0x1cbc385872b04ea 0x252c4c180a9008e 0xb4c4ba82e30002 0x2362054c00501a6)) (q (w 0x210c16580a90096 0x23c400280d305ca 0x384460389648097 0x3a0c4b782dd023a) (w 0x99412c83a90232 0x30c41f98337027a 0x236407f86af12ea 0x210c02588f10756))))) (q (q (q (q (w 0xb2c00680d305ca 0x3540db4005800a 0x402888431302 0x203a006c983000a) (w 0x140068da1036a 0x36000894b1306 0x6c415785110309 0x3340f1404b8cca)) (q (w 0x2dc05ec09d0153 0x208c226807701a7 0xd5410a8575047a 0x14ec23d87550f4a) (w 0x194a06ec9291306 0x37418982a9035e 0x24ec079804b12de 0x140a782d905d2))) (q (q (w 0x2364000894b1306 0xd3402a40dd801a 0x260c00280e7874e 0x210c000894b1252) (w 0x4dc41140dd81ba 0x1e94403821500e6 0x3744b785b10096 0x23644c1853b000a)) (q (w 0x44a58929001a 0x17422c810281bb 0x13a42bd809a81ff 0x2740a3813f07ea) (w 0x26e06680d91222 0x252c494853b08f5 0xfba081c9830002 0xccc2818b1910ba)))) (q (q (q (w 0x4360a787550f4a 0x46610a89f10df9 0x10b451c86390519 0x1c9c0d087db0eae) (w 0x14ec2818b1910ba 0x4344d782d9029e 0x24ec093809a823b 0x1d74485831305d2)) (q (w 0x434081811d0f5e 0x2364079890f12ea 0xb6408c8823001a 0x252c29d892901ba) (w 0x42b38983000a 0xe5419681308137 0x17cc69985910482 0x26c051806f00c6))) (q (q (w 0x1d744858313012e 0x464411811d0f5e 0x434081896f0cca 0xadc49d898101e6) (w 0x243c0a782d905d2 0x23644c1853b12ea 0x44a58929001a 0x3600280dd0ace)) (q (w 0x3cfa031c06f0395 0x24ec0db801b07d6 0x35400280011296 0x25ba037c00d1086) (w 0x24a44c1806f01ce 0x210c00280011296 0x54407f400d801a 0x36401b806080df)))))) (q (q (q (q (q (w 0x24ec0358965019a 0x25d4487814f05d2 0x44a589830a76 0x36002800d0796) (w 0x15401bcf410035 0x44a5800d1086 0xb04534400d800a 0x190c6b781f10fee)) (q (w 0x27241e48363067a 0x1866a98cd90d06 0x38bc6b782070f5d 0x25e03084ef0862) (w 0x1416c814f001a 0x1e9a04dc9290a66 0x141471780a38db2 0x1416c809b1302))) (q (q (w 0x8c63e409b9252 0x102423380a10047 0x9b466c80610862 0x208c2998127001a) (w 0x252c152893b0136 0x2341b940cd8002 0x85c2f4899a811b 0x1c4045817d089a)) (q (w 0x27c09181f080e3 0xf0c0a381430fee 0x37623386228117 0x2042bb89c70259) (w 0x4ec67a80af089a 0x191417640af8222 0x2bc0a281f10592 0x22c06e87f70d12)))) (q (q (q (w 0x49c0468071045a 0x9b44c0850500ee 0x4b4380835280e3 0x50404083130222) (w 0x19604e8065028e 0x7c43fb809306e5 0x50c04f811f0242 0x20603b83c3028e)) (q (w 0xc4c39487210d4d 0x3db403281310102 0xc2c282826d00e2 0x208c03b80cd1302) (w 0x341a485330136 0x9d416c814f024e 0x1446c82a51276 0x2ba2032c0011296))) (q (q (w 0x1842778431105a 0x1eba040ccd91c22 0x2044c08cc31e4a 0xb640a7800d00ca) (w 0x2364152893b04ea 0x196000894b000a 0x119c05082670045 0x18441184310812)) (q (w 0x8e49d8cd9012e 0x19cc55f811b0769 0x25bc18983190dd6 0x243c39f890904f6) (w 0x252c494800d12ea 0x9d416c814f0002 0x22e4c08505000a 0x37c29980bd028d))))) (q (q (q (q (w 0x19e40b68328811b 0x2a9c39486a703e6 0x3840468313045a 0x141425c88230116) (w 0x14d429c80231302 0x344ba890f0a66 0x9d416c814f024e 0x24a446c82a51276)) (q (w 0x1403280011296 0xc640b681548117 0x111c33c87af01c2 0x22b466189d515d2) (w 0x22c04089810a0a 0x2364152893b00ca 0x44a5800d12ea 0x19600282d9029e))) (q (q (w 0x14cc32d80d91275 0x6440d8896f1a62 0x22e07989e704be 0xf7c0f383470249) (w 0xd0c0798143000e 0x4c414289e8800f 0x208c0a3809d000e 0x8c4c085050972)) (q (w 0x3cc1a1814f024e 0xb64032808b054a 0x252c4948005001a 0x91419240078002) (w 0x2ba44bb8679043a 0x2044c08505115a 0xa9449d80070a66 0x25d403282990116)))) (q (q (q (w 0x252c494800d0d5e 0x1416c814f0002 0x53c28289ee800f 0x17e02f81b68047) (w 0xb6c6e9874b06b1 0x2067a0893a80cb 0x26040408007014d 0x1c421800d00be)) (q (w 0x24ea003c0050002 0x1adc724405f806e 0x22e57a84088103 0x184218861b08c2) (w 0x166433c8aa680c3 0x2422046c72d1436 0x381462885990c56 0x1cb403287571472))) (w 0xb6413a83fb1cf6 0x19629c85350a0a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(1,16979255381),(2,136345951928373),(3,136352864411701),(4,1148557008570081332),(5,14631420108),(6,139654620520501),(7,1148544363917926600),(8,1031448023484866600),(9,76473339781261803480842292),(10,972881985398816914),(11,100609676443681),(13,8322211925),(14,12953296936),(16,136903425425462),(17,37782510954693659789369373),(18,136354945753289),(19,10537213992),(20,584376917368210758812447309864),(22,1753174),(24,2064508),(26,9408852909568586104989),(27,436896998315532341),(28,8486515703683816808648),(29,2576121063724821755387402550419497),(30,69219120677191388044304541),(31,999919526551462038),(32,15033172055),(33,104465886683271),(35,314474552489409740693448286249),(37,127005875159080),(38,38388006918185803495940137),(39,74961702850852557855891606),(40,4685909879623900373021),(41,4095636594410358448172),(42,16644284500),(43,2040001),(44,31133566403654604560670725),(47,9150539877013093097525),(48,9408979024651937816777),(49,136349240926345),(50,11419163618633396224045154356245406058165701943313),(51,564565947324636809682494070824),(52,9195020328),(53,15369674953),(54,9076703408405582241832),(55,255044968012293730548219977745),(56,2843688058649081786290661131753911901128753181),(57,9195003944),(59,9731907624),(61,9150584976787954122897),(62,13490004008),(63,118211393167400),(64,1117007067334451340),(65,135253286379572),(67,1013423727894192278),(68,1148541614937268381),(69,140203706155215),(70,1393940870750453483152542626525872306040176669),(74,71334740861516989099909253),(76,89766579484054497595400233),(81,1589839394113028149),(83,16644743196),(84,1745030),(85,14020088505352818434077),(86,14497161351),(88,4686035998006323953693),(90,12483698833),(93,38387195238936259928244256),(94,14295376015),(95,9371981942714147045429),(96,104463672172686),(97,31133418946813199529615377),(98,96768164429864),(99,819741452166152208),(101,1204276),(103,10537295924),(105,959381081651552392),(107,1089588),(109,1744948),(114,2150158270771006118239627001348102),(116,136353737130116),(117,250093206785087918140614320157),(118,140203236188200),(119,194072191705173),(123,614061785427177661174737608769),(124,9298167936027263213632),(126,1108007568621101203),(128,138552828133500),(130,560806112347834887523251261998315533090857),(131,968374534258720808),(132,1139534415481471191),(133,1031415583260844072),(134,560806444330315277978652228222634265223197),(137,117653516058676),(138,1860038328989564950),(139,8191210147224778621060),(148,63473212966837899587181743815665393708),(152,9798992004),(153,572010484829167648),(156,31133049917342388060495894),(172,76774980764688875527520398),(173,15101296841),(175,1117010918577831988),(176,76171071419347652396064904),(177,1031419433564831784),(178,1148548762098589886),(181,1117016417143218380),(187,10773132750418941878276),(189,95116883034152),(191,125905692565544),(193,125905154768936),(195,125905692565556),(196,125905155432500),(197,774709854475821097),(198,1026915284114505769),(203,103669226418631032005124134),(209,1107986125325435030),(213,6862981519123384008744),(214,127005338173480),(215,100616522227752),(219,139104865665236),(220,631419243951203861272698716201),(222,1035927981531652230),(223,1031448572635545640),(225,589330793846625478553500041268),(226,963883583378350223),(227,91270472073256),(232,792724804889280552),(233,96768164659240),(237,96768030212136),(240,123709756735701),(242,14093884498193162969135),(244,99135754586083817758990406),(246,120960977658043),(247,255046176679795871702692831273),(248,12483674284),(250,4612122919274396745760),(251,37783433336941040000999469),(254,8523364146483743998084),(257,139653413183653),(258,12819341489),(260,139104865755351),(262,9150611928009121636393),(266,12986944728737325260817),(268,126458132217884),(273,59485508650031222213458178638443257922),(275,140204578758864),(278,17114325164),(281,972894631259349032),(289,140204578291884),(291,267917366304858986892813368242517855957049888458981442),(295,32038895664264827462058000),(297,4259615214474626482376950595803867541219426348),(298,11879702568),(301,959381083329691793),(304,11879686184),(305,968374536339898420),(308,4685909891720541642807),(309,15503982688),(310,11879456808),(312,314467903397401870129397424169),(318,309517049787042104611669819408),(319,12282388532),(320,12550823988),(323,112713432309933),(324,1148536114761793588),(331,103366039732276),(333,103064763508823717417771046),(335,1022571721747150195295640870967),(336,8377402720568368475406257415856166),(338,47834460495901),(339,67963271918039928197478668086364340241),(340,104465886920854),(342,139100905914420),(345,74356538807131808749240464),(346,8191178622027387027601),(354,1013423725679353992),(355,123708817088645),(362,1711436584052023325),(367,15089999660526313381934),(373,1581108),(376,9408776312635759067188),(377,139100906020916),(379,4612100396326914007069),(380,139104865755350),(386,140204712845364),(389,1135012671898484789),(391,9298010295745312423989),(392,3837377677628094717993),(401,16980385985),(416,140203102232777),(418,4685909891720541708343),(421,106389051217826614836723729),(422,4685909891720541683777),(423,229261395591253),(429,38387195256937462955900969),(431,3984960646211910934569),(436,37782658519626953905217568),(437,1491011),(438,216060880781411),(439,140202162667718),(440,1031427681042202664),(442,1711436583985127484),(445,13134568225872584286281),(452,1148557008100360244),(453,12819292332),(454,2576175538225075449395465035399212),(455,8191178623127905345686),(456,8486466161338129383557),(459,1031444175261040773),(462,16980386005),(463,136354543165644),(465,17114603721),(469,12953510045),(472,118760745205812),(475,1040453574210543748),(477,127008694149255),(480,14430052392),(482,9408879935014238224577),(483,8486502186286791057598),(486,37783433354946639397535773),(487,8523427202930135433256),(488,11363757329598632009769),(489,14093884498192760496175),(493,140203236532443),(496,1148557009845133495),(497,1031448024156020882),(499,140204712927447),(500,972891882211819560),(502,108202661339699891323461673),(503,15053020595190753755202),(504,9076694401208206639236),(507,140202229817542),(509,309515538777373061912037949457),(510,968384434159108228),(511,118210788319304),(516,17114456236),(517,114860939934234693262360653),(519,38388006841624609830600733),(522,1139528367697166352),(523,1531277205459083332),(524,1062975419294580776),(527,37782658542155949306093600),(531,4612122917624860950560),(538,549486988999696413),(539,123709689569484),(541,12483698728),(542,140203236532264),(544,15101313237),(548,15034146912),(549,8486322019207656554536),(551,14295310376),(557,37782916774043986040168465),(558,14056905430107952029764),(559,118761551216680),(562,1139528367697264668),(564,12986944728738264948768),(573,1860043277261791305),(575,17114456257),(576,1000352269719158940293994381341),(582,1860056471401119795),(591,12953460776),(592,936843840786145422),(594,15101255878),(596,100059853537332),(597,186922815889437),(605,16711950551),(610,973052910991602402545413726274),(614,1148538315932745878),(620,309517654655852330344134361124),(621,1139547607807819828),(636,89464347903048400192700433),(640,15101141032),(641,12986944719391476154397),(643,7707625171273383336068569576620076),(650,1139532216055480524),(651,1148541614467506228),(652,1117016417478811854),(653,1108003718115483700),(654,15034138720),(656,1878068120661958733),(659,16710942784),(660,436900846740611104),(661,1135030266232471708),(662,1148557008301170740),(664,8486398590298805567528),(671,2576128491667288976621953020477446),(675,1121513418089037878),(683,37783433282878050243330084),(684,14227914836),(690,9335092958719869878472),(694,63145470000283397004486604245535563805),(700,37783433323425292444311612),(705,1148541614736203933),(707,8377266583734090169039231071543351),(709,127008761110703),(716,14905446628856175190060),(721,209460992057394),(729,1148531717184864401),(734,257522661627167865631792218134),(735,12986944728737727979552),(736,4021840609816753848364),(737,63145470000283397004500115044417675293),(740,13208364209366676987945),(741,32946918338680239438708780),(748,38386604889082705694171191),(751,3579051200253008551965),(752,186923486994517),(760,67103426606783359226101902),(767,11806479192864413949969),(770,1108003718585311284),(776,1648378493358686254),(777,1648386740299874350),(782,1148544913942257870),(783,11806208971389616332832),(786,14942785995908504469570),(789,14647106643980540108804),(798,186933620744244),(807,80273543823400),(810,14228578388),(813,255044968012293737145826770982),(831,115758705980227952252215369),(832,74357719596934553090506952),(835,1581213),(837,1711436584052023349),(840,262470492295739760873408970758),(841,1387177409069375541),(848,7707625171273383367602563061235756),(849,2109625638609076444636702149255176),(850,1148553160883134559),(861,100615448461398),(866,113260906021007),(868,3837386685926122905607),(871,140202833805519),(872,1860020734655873062),(873,15101231188),(875,229254349103172),(881,3547445),(883,15385147558008749203492),(885,1148555359436914878),(887,1751958533056086060),(891,10537287814),(893,126035128835757662777286697),(894,11806353092076122742801),(897,1013424278858154120),(903,123709823844497),(904,9371513496330056687701),(906,17046683732),(907,12987070831176427577376),(908,127008962699471),(911,3547433),(917,1783483730447679532),(918,14942340130748496445506),(924,229256563794005),(927,31133049917338539434254358),(932,127008962355252),(935,17047396478),(936,2576128489249363496369355745583157),(942,3547457),(944,31133566511758590756855849),(946,123709555384525),(948,1139547610292060360),(952,3481929),(953,3514697),(954,218259904036963),(955,1040457421293019302),(956,15348254055017117622289),(960,3800484175735572308009),(965,136902083592256),(973,38388006751547119590703133),(976,954875284611965063),(981,3514721),(988,126035128867289459990233148),(990,3481957),(993,123708548612241),(996,3481959),(1002,136902620020800),(1008,14496743557),(1009,227057339220018),(1013,89464237222577361335427080),(1016,2924897),(1019,136354073264332),(1021,255044968012293734397450125334),(1026,3137857),(1027,136351724003460),(1050,4612122903329531928605),(1062,127008023060627),(1076,123709958062225),(1079,1286196),(1083,28991782997),(1086,4612068857383210950668),(1087,1878069770868924493),(1091,936854835097075848),(1092,103366375276596),(1094,17114259508),(1096,96718751479049957876768785),(1105,124807187562548),(1110,4612235510914549817373),(1112,140204712501300),(1115,1139542110049198132),(1117,1121500773101920308),(1135,9371972920119111884869),(1163,1108005919353659542),(1201,38388006954235494054682697),(1211,29319919527907518755242016),(1219,1540287703718486089),(1222,1720444885033271358),(1225,3383639),(1227,3383607),(1228,3416445),(1229,37782916796576829731733536),(1239,3383679),(1248,14563311688),(1250,14563409992),(1256,311994441502525245713119985710),(1259,4685909893919564873760),(1266,38387195094807876370505757),(1267,140200014823574),(1269,3416405),(1271,3579091739247999762464),(1275,3449173),(1286,2089209),(1290,16711876791),(1291,16643686452),(1293,262470492037476332793191841836),(1298,17114341552),(1306,8412688191692790612104),(1308,3416373),(1311,2793781),(1316,14563328072),(1319,3514709),(1325,1148556458747240655),(1328,3383655),(1334,17114800344),(1335,140202833805520),(1349,118760745910417),(1350,314474552304843223513463930918),(1351,11437553318590417354790),(1353,38388006841624610300231709),(1360,37783433305389451108974621),(1363,4612235510912603635741),(1364,11363649245956354228265),(1375,37783433305410893599178784),(1378,1540300898059345990),(1382,1112515016270610596),(1386,38387896215219308503482400),(1389,3514711),(1394,1711437685778513980),(1409,1531279404817883209),(1411,4686035991409455538205),(1414,1148539963320803478),(1418,1878069772278210637),(1420,12987079838376621506589),(1422,562996686222671901),(1429,139103590695076),(1432,3837305613436785819656),(1433,1589826199973699657),(1435,2040039),(1441,1148553160883396798),(1449,2039991),(1453,16712122581),(1456,16711868599),(1463,37782916814591228576866364),(1466,572025877857574941),(1472,186925366026269),(1480,1148555360443572414),(1481,1040432131183132807),(1492,4612235516961259692061),(1501,1013428677374484637),(1503,2040033),(1516,140204511650014),(1524,936845489248206983),(1534,1013406682913538184),(1535,13208332683068834390054),(1545,1720444885033402430),(1548,15101313225),(1550,27985150037),(1552,436900847076155424),(1554,108202698242201285109932073),(1565,136353871487108),(1566,1860055372157902903),(1574,186923755413577),(1578,1148547662855405744),(1579,13208337187768711176199),(1587,210015244607582),(1588,519972560299795235629690440237428496515116),(1594,1148544913740783817),(1612,1139540462862303419),(1621,136354073288905),(1622,139103590383803),(1628,122408425186410819356295234),(1635,2040023),(1640,13023869716791220813832),(1642,1720444885033402462),(1644,140204712829133),(1648,871608923411475773052359835680),(1651,107599010100150317097787465),(1655,11437445232199360462895),(1660,14020088513050138124341),(1668,17114800353),(1671,229256563695645),(1672,4612122919273993863197),(1677,14496702599),(1678,2040021),(1685,31133566520768538924982345),(1695,463926292661215268),(1699,4612122917624860639254),(1702,169328817659957),(1705,17114579119),(1717,8523409190731657060485),(1725,549493034635927602),(1740,12618144960200965808201),(1743,2040009),(1746,1387177408398270493),(1758,67),(1763,16711852215),(1764,1441256895997812796),(1773,139654687866952),(1786,1878069770600489028),(1790,927845989125062799),(1792,14020088513049064284205),(1794,15385147558008279416877),(1799,1148555360577765478),(1800,140204377366732),(1804,107598235323386772274618404),(1805,1013406682913554568),(1810,1117016417478754461),(1811,140202833797265),(1814,125907840344228),(1815,12986944727637813633041),(1824,123709957972125),(1827,136903760986196),(1828,16644284550),(1839,14497013896),(1843,99135754568063921825587268),(1853,119687567288493311217205314),(1867,136354543141080),(1875,13208422760010325221414),(1881,569517103277375175066670735496),(1882,140202833838225),(1883,11363649248705133223965),(1892,1387144422915153961),(1897,119688268305299409180672066),(1898,139103590449316),(1905,3800484190580992712726),(1906,1878056576125411401),(1907,136354542837886),(1908,136353938473092),(1951,563000536660975669),(1973,9150287691929185067073),(1974,16644235396),(1980,1117016417277452492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x208c038806701d1 0x252c4ba890f00ca 0x1ac4b2800111b2 0x260403e800505b2) (w 0x13241198e1100c2 0x2aa032c00d000e 0x9d404685eb0b46 0x1de2033c31905b2)) (q (w 0x19c038ce050492 0x3db2033c50504ea 0x1ec05c825b005e 0xbe411826d08ee) (w 0x260400288351085 0x13241198e1100c2 0x45203dc00d000e 0x5d43fc83a10c56))) (q (q (w 0x32ac550869907d2 0x252c48784d70cee 0x132446c82750002 0xb64003806b12ca) (w 0x15ca049c505000a 0x24c03384510146 0x25944ba890f0e56 0x141400382d900d6)) (q (w 0x236418a83191302 0x236413a8071000a 0xbc4c08505000a 0xc2c032807b0626) (w 0x1f41198e1100c2 0x132400680050692 0x2a2017c843000e 0x3ac12588231a36)))) (q (q (q (w 0x9d40028843005e 0x1ac4b284c911b2 0x29a017c0d5000e 0x17c002802f029e) (w 0xbe000894b000a 0x2a2030c14f1a21 0x3b41c8880700da 0xbc330800100fa)) (q (w 0x34a032c007001a 0x208c11e807908ee 0x1b9c3ab85ff06b2 0x210c0a782d90a0a) (w 0x2594032816f000a 0xf844c0800700d6 0x122402a800d005e 0x44a5800500be))) (q (q (w 0x131c7b6845e800b 0xa2003c95901b2 0xa442cb89650022 0x1e343c186e30fc6) (w 0x1c49d8ba91702 0x236413a89830cea 0x210c16585011302 0xafc187820b0426)) (q (w 0x127c1b3832306ca 0x2894478800512b2 0x23c400e88f1093e 0x25401e8116801b) (w 0x1dc05e8e1a8023 0x7847bc401d84da 0xa62638a6f0eca 0x1e6c0a5801d1045))))) (q (q (q (q (w 0xe744c080291306 0x144ac800d11b2 0x1e842d6401d814e 0x58c0bf85f7037a) (w 0x1a4c51f8c4c8053 0x7c401489650036 0x39046a9843d161a 0x243c3a889830aaa)) (q (w 0x210c002895912ea 0x9d40068929163a 0x7449d801b11b2 0x2592014c0011296) (w 0x3c477181bd0216 0x25bc01480df1eda 0x260c2aa8d53087a 0x144ac890f0ea2))) (q (q (w 0x24a4000894b12ea 0x7449d88d9001a 0x9d458e8843004e 0x7449d88d90036) (w 0xbda006c0011296 0x1404006401d8a16 0x397a006c00512b2 0x144ac84c7089e)) (q (w 0x34fc4b24027801a 0x9840e8816702fe 0x39240d782a90716 0x6c33a84351086) (w 0x12c4b780271276 0x24a4000894b001a 0x3400289591dce 0x210a014c00d01e6)))) (q (q (q (w 0x6c33a84351c92 0xa403480271276 0x256477380011296 0x397a013c00d000a) (w 0x3401384cf00fa 0x1a8a006c00512b2 0xe7c2204027874e 0x256426380298eca)) (q (w 0x3664348402f800a 0xe9c14d81970916 0x147c0b58e24807b 0x1a1c478404b9d2e) (w 0x25d448789830ea2 0x9d44948b1d1086 0xbc49d801b11b2 0x13a02ac0011296))) (q (q (w 0x13e2aa833708fe 0x1cfc4b783c50419 0x24ec46c82751252 0x34000894b005e) (w 0x37c027405f80aa 0x9d458e884300be 0xbc49d801b11b2 0x144ac80011296)) (q (w 0x1744013404f80aa 0x174125896f004f 0x161441183db089a 0xd62aa8eb5006a) (w 0x38942be861b0115 0x13c478804b006a 0x6c58e884300aa 0x236413a802f1276)))))) (q (q (q (q (q (w 0x256400680011296 0x35ea01ac929000a 0x2e4c76982730eea 0x25d44878e491e7e) (w 0x44a5801b05b6 0xa9449d404b92de 0x2564000894b098e 0xa9449d8029000a)) (q (w 0x256442180011296 0x2947244029800a 0xa40798553028e 0x13e01a800512b2) (w 0x14846cc85cb19f1 0x1d543ab89931332 0x7cc027831306a2 0x10ac2a98087071e))) (q (q (w 0x19d448783110496 0x44a5801b05b6 0x256401483ab11e2 0xbc49d80f3000a) (w 0x24a4006896f0ba2 0x2cc2027c0351306 0x11b42fa801106ee 0x17441d3803f0fee)) (q (w 0x44a58929001a 0xd4079800512b2 0x94c67c40118052 0x26642908d9903ca) (w 0x1d5c4c989af08f6 0xe2c1a881f30eaa 0x6c16d86750626 0xdd40b48128807f)))) (q (q (q (w 0x1c7c4cc880d09f2 0x10143cc879115b6 0x243c299839f130e 0x24ec00d82db0cea) (w 0x24a400685d1005e 0xeac47880011296 0xd400289590052 0x174027801080ab)) (q (w 0x92c188803f12ca 0xd401483ab11e2 0x243c4ba80011296 0x1744017893b00aa) (w 0x260c4b78929001a 0x442778f3e8023 0x252c017893b0036 0xa41d588f10002))) (q (q (w 0x99c5fe4011806a 0x32415a8063011e 0x10bc13e403f81e6 0xddc24583d50d66) (w 0x10a44f58771101a 0x17d43c8879515b6 0x14cc1cf89870122 0x24ec1888965007e)) (q (w 0x19d44ba890f005e 0xa44c182f91302 0x44a583a7006a 0x24a4006896f0ba2) (w 0x2564008882308f2 0x128415a404f800a 0x3894079839f0142 0x208c23c804f0a3e))))) (q (q (q (q (w 0x144ac80290022 0x164c0254011806a 0x260c17c89810cea 0x16bc01483ab11e2) (w 0x10ac000803501e6 0x12e008800512b2 0x174c3f5837d0131 0xbc025893a809f)) (q (w 0xd444028c128097 0x714362877680ab 0x182402a8313028e 0x25942c8804b0d02) (w 0xb6c017893b009e 0x24a402e80110cca 0x260441180f30496 0xeac478800105f2))) (q (q (w 0x144ac800d0052 0x141a025c0351306 0xc7418b88091332 0x18240f9805519aa) (w 0x16442c5868103e2 0xbc49d804f12ca 0xb6c29985530566 0x17400886650cea)) (q (w 0x208c079824b1252 0x23c400082f91302 0x256400680290756 0x12c01a8983000a) (w 0xe7c04880808023 0x11e40148035007e 0x4600289590022 0x4401a85550111)))) (q (q (q (w 0x4600289590052 0xcbc6fe80c10029 0x3adc4b2401581e6 0xd60a5879a8053) (w 0x259471682870315 0x1cf452784930b2a 0x13bc6d283cd1af6 0xe7c0ad893b058e)) (q (w 0xd44788c19005e 0x208c008800d04ea 0x260433a884305ca 0x4002895905f2) (w 0x1ac014402f9306 0x1d5c51c8d0f1276 0x23c4125814b06b2 0x236460c8553002a))) (q (q (w 0xbe44c082e5005e 0x44267800d0002 0x210c411800512b2 0x1460c8958802b) (w 0x2eec1cf40298022 0x5423984cf0052 0x56008800512b2 0x1c3c4438425073d)) (q (w 0x1e423a84cf1832 0x23c44f2804c8053 0x444c1800d0052 0x256400a82f91302) (w 0x210c46c8001000a 0x741bb87c2801b 0x3cc16285191276 0x442182f91302))))))) (q (q (q (q (q (q (w 0x540088079001a 0x133c2c4800512b2 0x256400a801108ea 0x346c724400d800a) (w 0x256400a8011099e 0x441d1800d000a 0x23b2002c00512b2 0x15c47a400d80ae)) (q (w 0x5602b88f28023 0x238a00ec05711d1 0x2cdc10c402980ae 0x19fc633402f824e) (w 0x2a01ac5db0bba 0x14d40fa403f88e2 0x234c02888408097 0x24d4017cdc7005e))) (q (q (w 0x1459b852712e6 0x1468e8028809b 0x15668e8004809f 0xb6c23d87351a99) (w 0x17e000802d0a76 0x34413680bf03b5 0x1da410a881b00ee 0x11ec41c893d0f4a)) (q (w 0x8429d805100be 0x1340278055127e 0xf2c000802d166e 0xc84127404d800a) (w 0x7bc1ad81ff063e 0x343c080c306be 0xb429d80050a4e 0x1402b85470002)))) (q (q (q (w 0x80c1cc818a801b 0x17cc32085a70b4a 0x1459b801516b6 0xc7c1c686a0802b) (w 0xf4401d80470816 0x1e9400a867512c6 0x230c23d87f90e6a 0x132c006801d142a)) (q (w 0x14ec2938dbd00ae 0x401680050022 0x3602680050052 0x1cd427989af18d1) (w 0x136455485570bd6 0x4016853b1b7a 0x560b7867505b6 0x2b141c686fb0f21))) (q (q (w 0x16340fb801504ee 0xb6c000802d1b7a 0x56305860d0cea 0x102c2798ec90b95) (w 0x26643d286990d2e 0x1e643c889930dc6 0xb6c29d8dbd0946 0x258c00a860b0cea)) (q (w 0x1744000802d074e 0xb41d38ac4802b 0xc5c4c6403b8002 0x264c56d8105101a) (w 0x19d416d853b0076 0x401689630c1a 0x2cdc017800c8077 0x11ec086402f800a))))) (q (q (q (q (w 0x9c46de80c71062 0x14ec2e8803500de 0x146e38001005a 0x315c27980e4808f) (w 0x1f243d28ae50816 0x1e443ca89931332 0x18ec13c860b158a 0x19d400a803b12c6)) (q (w 0x9c401a804705b6 0x36f401785d1074e 0xb429d800d009a 0x9c401040158002) (w 0x54017cb37126a 0xb4006804d000a 0x12006c7150002 0x12006c00d141a))) (q (q (w 0x3600689c10ce2 0x3400acbbf0a39 0x91a006c001000a 0x14d429c8a610ee2) (w 0x2c0c69587830f12 0x149c00e83a70b9a 0x7600d84fd1b7a 0x380434a83d30b81)) (q (w 0x266458a880d0d16 0x2b1433a879115b6 0x13f40028a0d0022 0x34000802d0036) (w 0x34ac29d801c806b 0x149c1d380350b26 0xb400d84fd000a 0xb200ec00d0002)))) (q (q (q (w 0x3400e8001006e 0x560028001002a 0x1400a8d9f0fa9 0xb40068041006e) (w 0x60028bbf0002 0x1600581ed0875 0x1cb2006c46d086d 0x140c58c8cb90b7e)) (q (w 0x148c28a4015829e 0x31d43108164803b 0x247400d891a806b 0xee1138bd8806f) (w 0xea01cc1090071 0xee30e84630aa2 0x11e73d849b03d1 0x7843b286cf0015))) (q (q (w 0x2134098404d898e 0x35ac0fe404f80ea 0x36a027c3bb009e 0xbcc65640518002) (w 0x92c01340558002 0x265c150402780ba 0x1f6c2628abe80af 0xa7c61286130c6e)) (q (w 0x174414c836b14c2 0x10a02fc3a7084e 0x6bc0e981c7040a 0x18e1d08c248087) (w 0x66439f863b0b79 0x7c1eb4065874e 0x1dac38d805b0392 0x6ac0658130803f)))))) (q (q (q (q (q (w 0xab4179803304aa 0x17cc59584191146 0x76a019c0010306 0x1fc03e8e2d000a) (w 0x112a002c0010306 0x3da02dc13100e6 0x16c03481db04da 0x14ac0028929079e)) (q (w 0x24ec27e886f0196 0x159c02880330062 0x16000802d0306 0x1202019c00110dd) (w 0x7c200ac14f002a 0x32c1fe40679932 0x19341c98c3b095a 0x13045958ed50c82))) (q (q (w 0xde436b406b8002 0x120400a872d0f4e 0xc6c0a789d709fe 0x1b460e875680db) (w 0x210c0a780bb09fe 0x24ec18d89750066 0x38ba036c92900a2 0x17602e824b19a2)) (q (w 0xd4c3aa86390da1 0x1be0a782e1154e 0x19e30c82ad00cd 0x2a9c038c0331085) (w 0x260c039c31b0cea 0x6240af40758682 0x403a803100d6 0x1d6437884280d7)))) (q (q (q (w 0x27424280d70261 0x16cc1e3814706de 0x1bc189856101ea 0x17441180331086) (w 0x6e44b781990ba2 0xc427e80731306 0x24ec46c806b1252 0x1760008051000a)) (q (w 0x4004806d1305 0x4c3a480668013 0x17cc004896f0aca 0x14446c806b00ba) (w 0x252c000800506d6 0x260008112800b 0x14009c2eb11e1 0x20042e140058002))) (q (q (w 0x1e34527875d00bb 0x6c170804b0bc2 0x18429c80ef029e 0x14449d80750036) (w 0x1e0c20b40618002 0x38429c869100be 0x13f4032865b01c6 0x18202fc01b0096)) (q (w 0x4009800506d6 0x4e00082f0800b 0x367c01880510ed1 0x367c0024061800a) (w 0x134c13483b080cf 0x8c41c406b8002 0x24fc1d3853b10de 0x1442ac80291236))))) (q (q (q (q (w 0x45068cc7005a 0xd1413487d48053 0x71c024815880db 0x1a4078853303b6) (w 0x32c423805b0046 0xe9c175818310de 0x25cc663802d125a 0x40028b37141a)) (q (w 0x1bc18c805e80e7 0xcc423814f05c2 0x24b403981990ba2 0x1b4008897d12e6) (w 0x19c59b8029141a 0x14663802d00c2 0x23741d3834c8023 0x4425488d31192))) (q (q (w 0x331c0168a0d0052 0x140338061166e 0x6c01640058002 0x14436989308023) (w 0x414b4029800a 0x18600080ce80bf 0x35a033c0010195 0x40bb40738002)) (q (w 0x1ee000827e80eb 0x61a03fc0010501 0x40c440818002 0x2260008a16810f) (w 0x2232045c0011111 0x4156408f8002 0x24e000863c8123 0xc1204ac0011161)))) (q (q (q (w 0x445b40978002 0x26e00088ba8133 0xe2204fc00109b5 0x40e140a18002) (w 0x29600082628147 0x1d22041c0010105 0x40c140a78002 0x2ae00082ea8153)) (q (w 0xa2200bc001002d 0x428d40af8002 0x2f600083708177 0x6fa05fc00102f5) (w 0x408340c18002 0x31e00085168187 0x1812064c0010a59 0x19c1f140018002))) (q (q (w 0x33666389590197 0x3344ac84bd0071 0x6c0168cc70b5e 0xe601880050052) (w 0x1c0a066c4490a39 0x2b345c840cf88e6 0x23c45ba8983019e 0xb0c0668bbf1086)) (q (w 0x10ec03f805f057e 0x16c03481db0a62 0x144055803300ce 0xa405485af000a) (w 0x14066405b8072 0x298403184a480bf 0x2a34572863b0ff2 0xcc421850b05c2)))))))) (q (q (q (q (q (q (q (w 0x174405588f10332 0x18e66380cb1252 0x32c031800f1305 0x3daa007c5af198e) (w 0x133c33880638066 0x127429f849080d3 0x38c07081970536 0x4e44ba85d1074e)) (q (w 0x1fe0cc84d1138a 0x19436480e10079 0x210c2e885d90a16 0x19c401989751252) (w 0x66418d806900fe 0xe8c4c1403d805a 0x208a034c4cf0ce2 0x29bc434844d004e))) (q (q (w 0x19c449489830aaa 0x15e0cc8056804f 0xe9c0cc829b0955 0x1e0c049407f8ba2) (w 0x17441d3807f0b0e 0x13444e289831086 0xf40348033004e 0x17c007802d000a)) (q (w 0x3e014803900b6 0x17c0078bbf11e1 0x19c098400f8156 0x2b401cc073004f) (w 0x141358952807b 0x18640f8405b801e 0x25bc02880a70146 0x17cc01680550976)))) (q (q (q (w 0xe5a02ac0310036 0x153c48b83b7010e 0x198c38c84bd01ea 0x2c1a02fc4bb12de) (w 0xcc060884306ee 0x2efc01d89830b22 0x1f6c1b68c3c80d3 0x304c2a0861100a6)) (q (w 0x9143fc89af131a 0xb842078ae5047e 0x1a401988430a16 0x17c01685930636) (w 0xec4c1802900aa 0x16c5df800f12de 0x16c0558bbf11e2 0x16ec21989d0801f))) (q (q (w 0x2362014c6371d4e 0x1400788cf177e 0x3e5df8928800b 0xe201dc073076d) (w 0x1405e80a90086 0x22c04081a28087 0x1cc35d80bb0122 0x14e00286670932)) (q (w 0x14333866b1275 0x14c4c0405580a2 0xcc549884280a7 0x5c000831300b7) (w 0x1402980550cce 0x2cc233803e80bf 0xd5439c8756807f 0x84401f88230496))))) (q (q (q (q (w 0x210c04582e1040a 0x2042668049008a 0xfc44f381310066 0x201c0008067015e) (w 0x5c021807b00e6 0x260c02a80050cce 0xfe029895900be 0xfc021c3130001)) (q (w 0x1406380050cce 0x145b0805f1306 0xfe0028b531296 0x11600280510ca9) (w 0x260a029c0630035 0x1140298055811e 0x145a9803f000a 0x11605588f0807f))) (q (q (w 0x160028b53007e 0x19c03983fd1469 0xfe00284c100fa 0x208a029c0731875) (w 0x130446c88911516 0xffc246405f81ea 0x265c02b8a8f0742 0x25bc0cc805f0eaa)) (q (w 0x256446c831b004a 0x17e244803f0796 0x17c2e7802512dd 0x144b28489007e) (w 0x2740158026804b 0x9b403b80b70172 0x15dc717844d1046 0xcc42184ff1666)))) (q (q (q (w 0x1c2013c00512ca 0x3b92013c027029e 0x1e9c00a402b89fe 0xcc421802b0eae) (w 0x259446c897506d6 0x944948005004e 0x2fa200ac9590112 0x1cc2ef8131089a)) (q (w 0x96136807700ce 0xe200ac01511e1 0x120c2f840278186 0x634258804903ce) (w 0x1cc041808b0262 0x2ec05280670122 0x3082015c0050cce 0x3ec018802b0a66))) (q (q (w 0xcc42184ff0162 0x199c0008313004e 0x10a000c8f1002e 0x44ac40278cce) (w 0x64a58089002a 0x56173808510f9 0x1c5a015c0610ded 0x201ccce70fe2)) (q (w 0x26c01540018156 0xae33a8ad50626 0x20dc3d3837d1be9 0xfe45685711072) (w 0x60168cc70001 0x222021c00512c9 0x222024c0010036 0x17e00088f104d2)))))) (q (q (q (q (q (w 0x5c02881331275 0x17c00088f111b2 0x1aa2030cd1d00bf 0x113431980c50132) (w 0x15d4136807709de 0x8540a784150ae2 0x11ec01987a508ca 0x19ac338863f1382)) (q (w 0x184080855911c6 0x126402f80110a76 0x9a441c40698002 0x19d429d88ad0066) (w 0x238c035806c80f7 0x17c030800100f6 0xe9c011406d80d2 0x144af883f1242))) (q (q (w 0x234c69588c880ff 0x1fa040c00511a2 0x20400b802b007e 0x19d459b853b1b3e) (w 0x1f52015c02109fa 0x230c50a8d2b09a6 0x13f401588e90a4e 0xfe002853b0042)) (q (w 0x1a403680610002 0x1224044405f80be 0x23c4031893a80c3 0x3474024c04900c2) (w 0x367c017803680c7 0xaa017c4990022 0x124031802f00f6 0xfa015c00100be)))) (q (q (q (w 0x34ac3ea88e300d6 0x238c07c88eb11e6 0x18c01588e9013e 0x429d8049166e) (w 0x2015c0ab000a 0x13a000c02b0082 0x2efc000402b897a 0xde0028965005f)) (q (w 0xfe08787e10c9d 0x425e80f500ce 0x3c015896e8083 0x822007c5d30b9e) (w 0xae00080310976 0x25ba007ccc7001d 0x2b943fc80570076 0x210c17080890a16))) (q (q (w 0x153c25283a10066 0x425e8cc7001e 0xc6c02080370056 0x9c02d893a801f) (w 0x331c46c801700a2 0x3e016802b001e 0x240558cc711e1 0x271401e4009801e)) (q (w 0x1ffc4fb8b031252 0x210c28582e115ca 0x23c400085670066 0x14449d801b0156) (w 0x601780370012 0x260338053007d 0x3e377870d00e9 0x28200bc0971305))))) (q (q (q (q (w 0x102400e800b0ab6 0x260200eccd9012a 0x5e000894b002e 0x12640db801d1305) (w 0x5e4c080170002 0x210a00ec3c11295 0x38bc4118033004a 0x13f41be8df50f4e)) (q (w 0x7449480511276 0x2200ec043002e 0x252c00e8959097a 0xb4418a83528013) (w 0x14e43d3805c803b 0x308439c8a4f0eba 0x12c27e809310ee 0x8a013c2e1029e))) (q (q (w 0x210a015c539075a 0xdac4ac8033004e 0x24030893b002e 0x9e00089830746) (w 0x1d744cc87ab0b85 0x88c3e687c50f96 0x53c01585350072 0xe9c2e6858d0046)) (q (w 0xcc42180070002 0x5c00480271252 0x3a003c36b0086 0xdec0cf80190bda) (w 0x1ef45ff83d71c32 0x1e245308c3d0ee2 0xdf4285848b0f06 0xcc42180071276)))) (q (q (q (w 0x9c49485cd074e 0x2402180170b1a 0xa9a003c8d912ea 0x1e0c2cc875d187a) (w 0x1cb42f0801510ee 0x12c27e83fb07de 0x3aca007c14f05c2 0x94136847706ee)) (q (w 0x11443fd401580fa 0x101c22e40178a72 0x662f5899b0d3a 0x1e0008055000d) (w 0xe843d3834f07c9 0x14cc65589ef08d2 0x210c3758b43029e 0x2fc0198243045a))) (q (q (w 0x13f432e807d035a 0x1442ac84990022 0x1c4b786150012 0x3ba2011c0011306) (w 0x38bc411807700e6 0x135458189eb0f4e 0x4427e89651252 0x1442ac85670932)) (q (w 0x8c0028009000e 0x1c21e896e8013 0x400489591306 0x26000874e800f) (w 0x209c00a88df0049 0xcc423802b001e 0x2cdc4b9858d12fa 0x2449f89690022))))))) (q (q (q (q (q (w 0x1c5df895d198e 0x331c01680050002 0x400388dd06d6 0x1c5a98007141a) (w 0x260008982800f 0x1c3c580070089 0x1c52003c0ab0002 0x367c48d400f8002)) (q (w 0xa200ac0511276 0x431c819919de 0x64c0374023800e 0xd2a012c0070632) (w 0x1a6433b8a1b0a72 0x26643d585eb05aa 0x92c3ab875b08b6 0x53c1b482e10bfe))) (q (q (w 0x1a013c0070a0a 0x11c4c340298c3e 0x1dcc56d801f0c56 0xfb41d387cb14c2) (w 0x24ec5368e4700ca 0x173447d8937127e 0x1c2ac81991266 0x24c401080050002)) (q (w 0x5600a80511276 0x3c0268d091275 0x1cc1fe400f802a 0x24a42b083f701fa) (w 0x252c52480090cbe 0x172443f87c4802b 0x351c00b86131436 0x4003800f0036)))) (q (q (q (w 0x18ac1c28058802f 0xb7c39587df002e 0x1bf41b48029003a 0x1c00d84fd02a2) (w 0x11dc0094017801e 0x27ac2f0401380f2 0x3c00b801d8eae 0x7e294800e802f)) (q (w 0x2d0c01a86250015 0x8632e83130b32 0x14e4010801d06ad 0x25bc30a801f0a6a) (w 0x92c0a88369002e 0x25944ba80131046 0x1c00d84fd121e 0x232009c005001e))) (q (q (w 0xda4012802b0032 0x6c170804b09fa 0x5e003800f029e 0x1423b816118a9) (w 0x2d435289768033 0x185400cc019047a 0x1e400b896f0cba 0xb8401280271046)) (q (w 0x25d40098843029e 0x13f40018965121e 0x24a4002800f0036 0x23644ac801511e2) (w 0x1e400c40138012 0xb8401280271046 0x18540198843029e 0x4c2e7896f0cba))))) (q (q (q (q (w 0x24a44b2890f12ea 0x6c27e88f10006 0x2446c8959002a 0xe002800f000e) (w 0x338439686770af1 0x1d5c3b687a70902 0x2604170841f0dae 0x210c27f814f012e)) (q (w 0x243c4ba88f10066 0x25942e9837d11b2 0x14003800f0012 0x4e00189591296) (w 0x1c4007856d0035 0x1dc43d388011cce 0x1e244f58a4f0eba 0x174c00984170f1a))) (q (q (w 0x243c478800306fa 0x3c003895912ca 0xe004808f000a 0x4e00489290746) (w 0x160c7208a5b0015 0x24001854d0192 0xf9c4c0400b800a 0x19cc0118e0e802b)) (q (w 0x1ee41ba86990bd6 0x1d5c4cb8a611332 0x259448789750eaa 0x208a00bc005001e) (w 0x142c00b85ff1c4e 0x2364005884305c2 0x4c2e9837d11e2 0xc00a854d12ca)))) (q (q (q (w 0x1400780070012 0x2e0048003018e 0x343188dc90d7d 0x1d5c32e83db0c2a) (w 0x1b5c33985e912de 0x142c2bc8b6f0ec2 0x44019884305c2 0x4c1be800b1296)) (q (w 0xc004896511e2 0xe0028007001e 0x1d846ed4009998e 0x2cdc4b989690e22) (w 0x4004894f0006 0x2574002800f000e 0x60018a0d0002 0x2ac0008bbf0005))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h41 h44 h58 h59 h64 h74 h76 h79 h80 h92 h116 h120 h122 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1086 21),(R u101 Z1901 101),Z2797⟩,⟨⟨Z247,Z4014,Z247,Z247⟩,(R u121 Z1268 121),(R u121 Z2100 121),Z3129⟩,⟨⟨(R u79 Z555 79),Z4084,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1543,Z2343,Z3452⟩,⟨⟨Z923,(R Z4165 u60 60),Z923,Z923⟩,Z1728,(R Z2483 u80 80),Z3689⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3910,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u21 Z1140 21),(R u101 Z1938 101),Z2849⟩,⟨⟨(R u79 Z335 79),(R Z4031 u60 60),(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1363 u28 28) u59 59),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3194⟩,⟨⟨(R u79 Z657 79),Z4106,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1571,Z2371,Z3512⟩,⟨Z956,Z1765,(R Z2565 u58 58),Z3752⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3954,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1188,(R u101 Z1996 101),(R u121 Z2936 121)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4049,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R u85 Z1481 85),(R u76 Z2258 76),(R Z3260 u128 128)⟩,⟨⟨(R (R u79 Z772 79) u80 80),Z4124,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,Z1597,Z2399,Z3572⟩,⟨Z990,Z1811,(R Z2641 u116 116),Z3783⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3995,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u120 Z1221 120),(R u120 Z2043 120),(R u121 Z3038 121)⟩,⟨⟨Z528,Z4067,Z528,Z528⟩,Z1516,(R Z2299 u41 41),Z3338⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4142,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R (R (R Z1655 u80 80) u92 92) u128 128),(R u79 Z2427 79),Z3632⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z1865 u116 116),(R u101 (R u85 Z2736 85) 101),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1106 85),(R u37 Z1907 37),Z2806⟩,⟨⟨Z284,Z4018,Z284,Z284⟩,Z1288,Z2117,(R u121 Z3143 121)⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4088,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,Z1547,Z2347,Z3470⟩,⟨Z929,Z1749,(R (R Z2487 u80 80) u128 128),Z3712⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3941,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1157 85),Z1957,(R u120 Z2888 120)⟩,⟨⟨(R Z349 u69 69),Z4035,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1388 u92 92),Z2218,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z681,(R Z4111 u60 60),Z681,Z681⟩,(R u79 Z1582 79),Z2377,Z3519⟩,⟨Z967,Z1774,(R (R Z2591 u116 116) u122 122),Z3760⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3981,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1196,(R u101 Z2000 101),(R u121 Z2940 121)⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z4053,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,Z1496,(R u76 Z2264 76),Z3317⟩,⟨⟨(R u79 Z776 79),Z4128,(R u79 Z776 79),(R u79 Z776 79)⟩,Z1606,(R u79 Z2412 79),Z3578⟩,⟨(R Z1013 u28 28),Z1817,(R Z2645 u116 116),Z3789⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3999,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1225,Z2048,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4071,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,Z1524,(R u101 Z2317 101),Z3359⟩,⟨⟨Z894,Z4147,Z894,Z894⟩,(R u37 (R u1 Z1666 1) 37),Z2439,Z3651⟩,⟨(R u85 Z1064 85),(R Z1869 u116 116),Z2753,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3896,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1110 85),(R u37 Z1911 37),(R Z2829 u56 56)⟩,⟨⟨Z288,Z4022,Z288,Z288⟩,(R (R Z1313 u10 10) u58 58),(R (R (R (R Z2141 u10 10) u41 41) u44 44) u58 58),Z3166⟩,⟨⟨Z618,(R Z4098 u60 60),Z618,Z618⟩,Z1552,Z2358,Z3495⟩,⟨Z936,Z1753,(R u121 Z2516 121),Z3718⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3945,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u85 Z1167 85),(R u37 Z1969 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z401 u80 80),Z4040,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1392 u92 92),Z2222,Z3231⟩,⟨⟨(R u74 Z702 74),Z4115,(R u74 Z702 74),(R u74 Z702 74)⟩,Z1586,Z2381,Z3525⟩,⟨Z971,Z1788,Z2604,Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3985,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1213,Z2020,(R u121 Z2944 121)⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z4057,(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,Z1504,(R u76 Z2268 76),Z3322⟩,⟨⟨Z797,Z4133,Z797,Z797⟩,(R (R Z1628 u28 28) u64 64),Z2416,Z3610⟩,⟨(R Z1036 u92 92),Z1825,Z2657,Z3800⟩⟩,⟨⟨⟨Z179,Z4003,Z179,Z179⟩,Z1229,(R u120 Z2053 120),(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4076 u60 60),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1532,Z2330,Z3408⟩,⟨⟨Z899,Z4152,Z899,Z899⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2458 u44 44) u64 64),Z3656⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1889 101),(R Z2777 u56 56),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3906,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1129,(R u101 Z1933 101),(R u120 Z2839 120)⟩,⟨⟨(R Z296 u69 69),Z4026,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1341,Z2170,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 Z647 79),Z4102,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1558,Z2366,Z3505⟩,⟨Z945,Z1758,Z2551,Z3724⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3950,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1171 85),(R u101 Z1986 101),(R u57 Z2925 57)⟩,⟨⟨(R Z405 u80 80),Z4044,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u21 Z1456 21),Z2254,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z721 u80 80),Z4119,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u79 Z1591 79),Z2387,Z3566⟩,⟨Z983,Z1800,(R Z2616 u59 59),Z3776⟩⟩,⟨⟨⟨Z153,Z3991,Z153,Z153⟩,(R u120 Z1217 120),Z2029,(R u121 Z3028 121)⟩,⟨⟨(R u76 (R u74 Z500 74) 76),(R Z4062 u60 60),(R u76 (R u74 Z500 74) 76),(R u76 (R u74 Z500 74) 76)⟩,Z1512,(R u37 Z2278 37),Z3331⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4138 u60 60),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R (R Z1632 u28 28) u64 64),(R u79 Z2421 79),Z3616⟩,⟨(R (R Z1040 u92 92) u116 116),(R Z1843 u44 44),(R u37 (R u21 Z2710 21) 37),Z3817⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4008,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u57 Z1245 57),(R u120 Z2057 120),(R u57 Z3112 57)⟩,⟨⟨(R u76 Z547 76),Z4080,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1539,Z2336,Z3430⟩,⟨⟨Z906,Z4158,Z906,Z906⟩,Z1723,Z2462,Z3665⟩,⟨(R u21 Z1081 21),(R u101 Z1894 101),(R u120 Z2793 120),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3879,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),Z2798⟩,⟨⟨Z258,Z4015,Z258,Z258⟩,(R u121 Z1274 121),(R u121 Z2102 121),(R u121 Z3132 121)⟩,⟨⟨(R u79 Z556 79),Z4085,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1544,Z2344,Z3454⟩,⟨⟨Z924,(R Z4166 u60 60),Z924,Z924⟩,Z1729,(R (R Z2484 u80 80) u128 128),Z3707⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3915 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1142 21),(R u101 Z1939 101),Z2850⟩,⟨⟨(R u79 Z343 79),Z4032,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z3204⟩,⟨⟨(R u79 Z660 79),Z4107,(R u79 Z660 79),(R u79 Z660 79)⟩,(R Z1577 u15 15),Z2372,Z3514⟩,⟨Z957,Z1770,(R Z2567 u58 58),Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3958 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1190,(R u101 Z1997 101),(R u121 Z2937 121)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4050,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R u85 Z1482 85),(R u76 Z2259 76),(R Z3261 u128 128)⟩,⟨⟨(R (R u79 Z773 79) u80 80),Z4125,(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,(R u79 Z1598 79),(R Z2406 u15 15),Z3574⟩,⟨Z992,Z1812,(R Z2642 u116 116),Z3784⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3996,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1222,(R u120 Z2045 120),(R u121 Z3039 121)⟩,⟨⟨Z532,Z4068,Z532,Z532⟩,Z1518,(R u101 Z2304 101),Z3339⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4143,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R (R Z1656 u80 80) u128 128),(R u79 Z2428 79),Z3637⟩,⟨(R u85 Z1060 85),Z1866,(R u101 (R u85 Z2742 85) 101),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1107 85),(R u37 Z1908 37),Z2823⟩,⟨⟨Z285,Z4019,Z285,Z285⟩,(R (R Z1310 u28 28) u58 58),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u121 Z3144 121)⟩,⟨⟨(R u76 Z600 76),Z4089,(R u76 Z600 76),(R u76 Z600 76)⟩,Z1549,Z2348,Z3473⟩,⟨Z930,Z1750,Z2488,Z3713⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3942,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u85 Z1158 85),Z1958,(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z392,Z4037,Z392,Z392⟩,(R Z1389 u92 92),Z2219,(R Z3209 u122 122)⟩,⟨⟨(R Z694 u10 10),Z4112,(R Z694 u10 10),(R Z694 u10 10)⟩,Z1583,Z2378,Z3521⟩,⟨Z968,Z1775,(R Z2592 u122 122),Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3982,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1199,Z2009,(R u121 Z2941 121)⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z4054,(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,Z1500,(R u76 Z2265 76),Z3318⟩,⟨⟨Z791,(R Z4130 u60 60),Z791,Z791⟩,Z1608,Z2413,Z3579⟩,⟨(R Z1014 u28 28),Z1818,Z2646,Z3791⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4000,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u120 Z1226 120),(R u120 Z2049 120),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4072,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1527,(R u101 Z2320 101),Z3372⟩,⟨⟨Z896,Z4148,Z896,Z896⟩,(R u37 (R u1 Z1672 1) 37),Z2444,Z3652⟩,⟨(R u85 Z1066 85),(R Z1870 u116 116),Z2770,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3901,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1111 85),(R u37 Z1913 37),(R Z2830 u56 56)⟩,⟨⟨Z289,Z4023,Z289,Z289⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R (R (R Z2142 u10 10) u41 41) u58 58),Z3167⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4099,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1553,Z2359,Z3496⟩,⟨Z941,Z1754,Z2541,Z3719⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3946,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u85 Z1168 85),(R u37 Z1970 37),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z402,Z4041,Z402,Z402⟩,Z1393,Z2250,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u74 Z715 74),Z4116,(R u74 Z715 74),(R u74 Z715 74)⟩,(R u79 Z1587 79),Z2382,Z3545⟩,⟨Z972,Z1796,Z2607,Z3769⟩⟩,⟨⟨⟨Z139,Z3986,Z139,Z139⟩,Z1214,Z2022,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z4058,(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,Z1507,(R u76 Z2269 76),Z3325⟩,⟨⟨(R (R Z798 u12 12) u15 15),Z4134,(R (R Z798 u12 12) u15 15),(R (R Z798 u12 12) u15 15)⟩,(R (R Z1629 u28 28) u64 64),(R u79 Z2417 79),Z3613⟩,⟨(R (R Z1037 u92 92) u116 116),Z1830,Z2663,Z3810⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4004,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1235,(R u120 Z2054 120),Z3105⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4077,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1533,Z2332,Z3410⟩,⟨⟨Z901,Z4153,Z901,Z901⟩,(R u101 (R u65 Z1703 65) 101),(R Z2459 u64 64),Z3658⟩,⟨Z1076,(R u101 Z1890 101),(R u120 Z2790 120),Z3870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3907,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1130 21),(R u101 Z1934 101),(R u120 Z2840 120)⟩,⟨⟨(R Z298 u69 69),Z4027,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1353,Z2188,(R Z3183 u58 58)⟩,⟨⟨(R u79 Z648 79),Z4103,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1560,Z2367,Z3508⟩,⟨Z946,Z1760,Z2557,Z3739⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3951,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1180,(R u101 Z1987 101),(R u57 Z2927 57)⟩,⟨⟨Z406,Z4045,Z406,Z406⟩,(R u21 Z1461 21),Z2255,(R Z3237 u59 59)⟩,⟨⟨(R u79 Z761 79),(R Z4121 u60 60),(R u79 Z761 79),(R u79 Z761 79)⟩,Z1592,Z2388,Z3568⟩,⟨Z985,Z1801,(R Z2618 u59 59),Z3778⟩⟩,⟨⟨⟨Z157,Z3992,Z157,Z157⟩,(R u120 Z1218 120),(R Z2034 u56 56),(R u121 Z3029 121)⟩,⟨⟨(R u76 (R u74 Z501 74) 76),Z4063,(R u76 (R u74 Z501 74) 76),(R u76 (R u74 Z501 74) 76)⟩,Z1513,(R u37 Z2284 37),Z3333⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4139,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1634,(R u79 Z2424 79),Z3618⟩,⟨(R (R Z1041 u92 92) u116 116),(R Z1844 u44 44),(R u37 (R u21 Z2716 21) 37),Z3820⟩⟩,⟨⟨⟨Z186,(R Z4011 u60 60),Z186,Z186⟩,(R u57 Z1248 57),Z2059,(R u57 Z3117 57)⟩,⟨⟨(R u76 Z548 76),Z4081,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1540,Z2340,Z3441⟩,⟨⟨Z920,Z4159,Z920,Z920⟩,Z1724,Z2463,Z3666⟩,⟨(R u21 Z1082 21),(R u101 Z1895 101),(R u120 Z2794 120),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1104 85),Z1905,Z2799⟩,⟨⟨Z261,Z4016,Z261,Z261⟩,(R u121 Z1277 121),(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z557 79),Z4086,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1545,Z2345,Z3456⟩,⟨⟨Z925,Z4167,Z925,Z925⟩,Z1732,(R (R Z2485 u80 80) u128 128),Z3708⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3916,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u21 Z1144 21),(R u101 Z1940 101),Z2852⟩,⟨⟨(R u79 Z344 79),Z4033,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2196 u41 41) u59 59),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z669 u69 69),Z4108,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1579 u15 15),Z2374,Z3515⟩,⟨Z959,Z1771,(R (R Z2588 u116 116) u122 122),Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3959,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1193,(R u101 Z1998 101),(R u121 Z2938 121)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4051,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u85 Z1487 85),Z2261,(R Z3262 u128 128)⟩,⟨⟨(R (R u79 Z774 79) u80 80),Z4126,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,(R u79 Z1599 79),Z2409,Z3575⟩,⟨Z995,Z1813,(R Z2643 u116 116),Z3786⟩⟩,⟨⟨⟨Z173,Z3997,Z173,Z173⟩,(R u120 Z1223 120),Z2046,(R u121 Z3040 121)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4069,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,Z1519,(R u101 Z2311 101),Z3341⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4145 u60 60),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R (R Z1657 u80 80) u92 92) u128 128),Z2429,Z3644⟩,⟨(R u85 Z1061 85),(R Z1867 u116 116),(R u101 (R u85 Z2745 85) 101),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1108 85),(R u37 Z1909 37),Z2824⟩,⟨⟨Z286,Z4020,Z286,Z286⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R (R (R Z2139 u10 10) u41 41) u44 44),(R u121 Z3150 121)⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z4090,(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,Z1550,Z2353,Z3488⟩,⟨Z932,Z1751,(R u57 Z2490 57),Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3943,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),(R u37 Z1959 37),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z395,Z4038,Z395,Z395⟩,(R Z1390 u92 92),Z2220,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z695,Z4113,Z695,Z695⟩,Z1584,Z2379,Z3522⟩,⟨Z969,Z1782,(R (R Z2593 u116 116) u122 122),Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3983,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1205 u56 56),Z2011,(R u121 Z2942 121)⟩,⟨⟨(R u76 (R u74 Z489 74) 76),Z4055,(R u76 (R u74 Z489 74) 76),(R u76 (R u74 Z489 74) 76)⟩,Z1501,Z2266,Z3319⟩,⟨⟨Z792,Z4131,Z792,Z792⟩,Z1609,Z2414,Z3598⟩,⟨(R Z1015 u28 28),Z1819,Z2650,Z3792⟩⟩,⟨⟨⟨Z177,Z4001,Z177,Z177⟩,(R u120 Z1227 120),(R u120 Z2051 120),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨(R u76 Z541 76),Z4073,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1529,Z2325,Z3401⟩,⟨⟨Z897,Z4149,Z897,Z897⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2456 u44 44) u64 64),Z3653⟩,⟨(R u85 Z1068 85),(R u37 Z1873 37),Z2771,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3902,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1112 85),(R u37 Z1915 37),(R u120 Z2837 120)⟩,⟨⟨Z291,Z4024,Z291,Z291⟩,(R u74 Z1331 74),(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4100,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1554,Z2361,Z3500⟩,⟨Z943,Z1755,Z2547,Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3948,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1169 85),(R u37 Z1972 37),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨(R Z403 u80 80),Z4042,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u21 Z1449 21),Z2252,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u74 Z716 74),Z4117,(R u74 Z716 74),(R u74 Z716 74)⟩,Z1588,Z2383,Z3563⟩,⟨Z980,Z1797,Z2613,Z3774⟩⟩,⟨⟨⟨Z141,Z3987,Z141,Z141⟩,(R u120 Z1215 120),Z2024,(R u121 Z3026 121)⟩,⟨⟨(R u76 (R u74 Z498 74) 76),Z4059,(R u76 (R u74 Z498 74) 76),(R u76 (R u74 Z498 74) 76)⟩,Z1510,Z2270,Z3327⟩,⟨⟨Z830,Z4135,Z830,Z830⟩,(R Z1630 u64 64),(R u79 Z2418 79),Z3614⟩,⟨(R Z1038 u116 116),(R Z1839 u44 44),(R (R Z2669 u56 56) u60 60),Z3811⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4006,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u57 Z1239 57),Z2055,(R u57 Z3106 57)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4078,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z1536,Z2333,Z3424⟩,⟨⟨Z903,(R Z4156 u60 60),Z903,Z903⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2460 u44 44) u64 64),Z3661⟩,⟨(R u21 Z1078 21),(R u101 Z1891 101),(R u120 Z2791 120),Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3908,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1131 21),(R u101 Z1936 101),(R u120 Z2841 120)⟩,⟨⟨(R u79 Z331 79),Z4028,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1355,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z651,Z4104,Z651,Z651⟩,Z1562,Z2369,Z3509⟩,⟨Z953,Z1761,(R Z2562 u58 58),Z3742⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3952,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,(R u101 Z1988 101),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R (R Z429 u10 10) u41 41),(R Z4047 u60 60),(R (R Z429 u10 10) u41 41),(R (R Z429 u10 10) u41 41)⟩,(R u21 Z1467 21),(R u76 Z2256 76),(R Z3258 u128 128)⟩,⟨⟨(R u79 Z764 79),Z4122,(R u79 Z764 79),(R u79 Z764 79)⟩,(R u79 Z1595 79),Z2390,Z3569⟩,⟨Z988,Z1808,(R Z2619 u59 59),Z3780⟩⟩,⟨⟨⟨Z160,Z3993,Z160,Z160⟩,Z1219,(R Z2035 u56 56),(R u121 Z3036 121)⟩,⟨⟨(R u74 Z510 74),Z4064,(R u74 Z510 74),(R u74 Z510 74)⟩,Z1514,(R u37 Z2290 37),Z3335⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4140,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R (R Z1653 u80 80) u92 92),Z2425,Z3619⟩,⟨(R u21 Z1044 21),Z1845,(R u37 (R u21 Z2719 21) 37),Z3823⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z4012 u60 60),(R u76 Z187 76),(R u76 Z187 76)⟩,(R u57 Z1251 57),(R u121 Z2093 121),(R u57 Z3118 57)⟩,⟨⟨(R u79 Z551 79),Z4082,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1541,Z2341,Z3446⟩,⟨⟨Z921,Z4160,Z921,Z921⟩,Z1726,Z2472,Z3668⟩,⟨(R u21 Z1083 21),(R u101 Z1896 101),(R u120 Z2795 120),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1105 85),(R u37 Z1906 37),Z2804⟩,⟨⟨(R Z270 u5 5),Z4017,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1280 121),(R u121 Z2109 121),(R u121 Z3138 121)⟩,⟨⟨Z558,Z4087,Z558,Z558⟩,Z1546,Z2346,Z3458⟩,⟨Z927,Z1735,(R (R Z2486 u80 80) u128 128),Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3917,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1156 85),(R u101 Z1941 101),Z2858⟩,⟨⟨(R u79 Z346 79),Z4034,(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1367 u59 59),Z2217,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z671,Z4109,Z671,Z671⟩,Z1580,Z2375,Z3517⟩,⟨Z962,Z1773,(R (R Z2589 u116 116) u122 122),Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3960,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1194,(R u101 Z1999 101),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z450 65),Z4052,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1488 85),(R u76 Z2262 76),Z3263⟩,⟨⟨(R (R u79 Z775 79) u80 80),Z4127,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,Z1601,Z2411,Z3577⟩,⟨(R Z1011 u28 28),Z1814,(R Z2644 u116 116),Z3787⟩⟩,⟨⟨⟨Z174,Z3998,Z174,Z174⟩,(R u120 Z1224 120),(R u120 Z2047 120),(R u121 Z3041 121)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4070,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,Z1520,(R u101 Z2316 101),Z3351⟩,⟨⟨Z883,Z4146,Z883,Z883⟩,(R (R (R Z1658 u80 80) u92 92) u128 128),Z2435,Z3645⟩,⟨(R u85 Z1062 85),(R Z1868 u116 116),(R u101 (R u85 Z2746 85) 101),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1109 85),(R u37 Z1910 37),Z2826⟩,⟨⟨Z287,Z4021,Z287,Z287⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R (R Z2140 u10 10) u41 41) u44 44) u58 58),Z3158⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R Z4097 u60 60),(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,Z1551,Z2356,Z3491⟩,⟨Z934,Z1752,Z2511,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3944,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1166 85),(R u37 Z1961 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R Z400 u80 80),Z4039,(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1391 u92 92),Z2221,Z3211⟩,⟨⟨(R Z697 u10 10),Z4114,(R Z697 u10 10),(R Z697 u10 10)⟩,(R u79 Z1585 79),Z2380,Z3524⟩,⟨Z970,Z1785,Z2594,Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3984,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1206 u56 56),Z2016,(R u121 Z2943 121)⟩,⟨⟨(R u74 Z491 74),Z4056,(R u74 Z491 74),(R u74 Z491 74)⟩,Z1503,(R u76 Z2267 76),Z3321⟩,⟨⟨Z793,Z4132,Z793,Z793⟩,(R Z1627 u28 28),(R u79 Z2415 79),Z3602⟩,⟨Z1016,Z1822,Z2651,Z3799⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4002,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u120 Z1228 120),Z2052,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨(R u76 Z542 76),Z4074,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1530,Z2329,Z3403⟩,⟨⟨Z898,(R Z4151 u60 60),Z898,Z898⟩,(R u101 (R u65 Z1692 65) 101),(R Z2457 u44 44),Z3654⟩,⟨(R u85 Z1069 85),(R u37 (R Z1888 u5 5) 37),(R Z2776 u56 56),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3904,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1128,(R u101 Z1932 101),(R u120 Z2838 120)⟩,⟨⟨Z293,Z4025,Z293,Z293⟩,(R (R Z1336 u92 92) u122 122),(R Z2164 u122 122),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z645 79),Z4101,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1557,Z2365,Z3501⟩,⟨Z944,Z1757,Z2548,Z3722⟩⟩,⟨⟨⟨Z88,Z3949,Z88,Z88⟩,(R u85 Z1170 85),(R u101 Z1985 101),(R u57 Z2923 57)⟩,⟨⟨(R Z404 u80 80),Z4043,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u21 Z1455 21),(R u76 Z2253 76),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z717,Z4118,Z717,Z717⟩,(R u79 Z1589 79),Z2385,Z3564⟩,⟨Z982,Z1799,(R Z2615 u59 59),Z3775⟩⟩,⟨⟨⟨Z151,Z3988,Z151,Z151⟩,Z1216,Z2026,(R u121 Z3027 121)⟩,⟨⟨(R u76 (R u74 Z499 74) 76),Z4060,(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,Z1511,Z2276,Z3328⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4136,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R Z1631 u28 28) u64 64),Z2420,Z3615⟩,⟨(R (R Z1039 u92 92) u116 116),(R Z1842 u44 44),(R (R Z2672 u56 56) u60 60),Z3816⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4007,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u57 Z1242 57),(R u120 Z2056 120),(R u57 Z3111 57)⟩,⟨⟨(R u76 Z546 76),Z4079,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1537,Z2335,Z3425⟩,⟨⟨Z904,(R Z4157 u60 60),Z904,Z904⟩,Z1712,(R (R Z2461 u44 44) u64 64),Z3663⟩,⟨(R u21 Z1080 21),(R u101 Z1892 101),(R u120 Z2792 120),Z3872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3909,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1133 21),(R u101 Z1937 101),(R u120 Z2842 120)⟩,⟨⟨(R u79 Z334 79),Z4029,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1358,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3192⟩,⟨⟨(R u79 Z656 79),Z4105,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1566,Z2370,Z3510⟩,⟨Z954,Z1763,(R Z2563 u58 58),Z3746⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3953,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1187,(R u101 Z1995 101),(R u121 Z2935 121)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4048,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R u85 Z1475 85),Z2257,(R Z3259 u128 128)⟩,⟨⟨(R (R u79 Z771 79) u80 80),Z4123,(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,(R u79 Z1596 79),Z2394,Z3570⟩,⟨Z989,Z1809,Z2639,Z3782⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3994,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1220,Z2042,(R u121 Z3037 121)⟩,⟨⟨Z512,Z4066,Z512,Z512⟩,Z1515,(R u37 Z2296 37),Z3337⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4141,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R (R Z1654 u92 92) u128 128),(R u79 Z2426 79),Z3620⟩,⟨(R u21 Z1052 21),Z1855,(R u37 (R u21 Z2720 21) 37),Z3825⟩⟩,⟨⟨⟨Z190,Z4013,Z190,Z190⟩,(R u121 Z1265 121),(R u121 Z2096 121),(R u57 Z3124 57)⟩,⟨⟨Z554,Z4083,Z554,Z554⟩,Z1542,Z2342,Z3449⟩,⟨⟨Z922,Z4161,Z922,Z922⟩,Z1727,(R Z2482 u128 128),Z3670⟩,⟨(R u21 Z1085 21),(R u101 Z1898 101),Z2796,Z3876⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
