import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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

def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
private abbrev n4 := ReplayFast.Store4.node
private abbrev l := ReplayFast.lf
set_option maxRecDepth 524288 in
private def sShared : Store4 := (n4 (n4 (n4 (n4 (n4 (n4 (l 16913170556) (l 0x7c83c41d20e7) (l 1220629) (l 1220629)) (n4 (l 16779165918) (l 15034122336) (l 1220629) (l 1220629)) (n4 (l 303139) (l 1859747) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 16912449636) (l 14161240211) (l 1220629) (l 1220629)) (n4 (l 0x1e80dc06c03541a4094) (l 0x7883841a20cd) (l 1220629) (l 1220629)) (n4 (l 13758931085) (l 0x1e80dc06c0354188094) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 3260675) (l 811091) (l 1220629) (l 1220629)) (n4 (l 3375433) (l 12214255651) (l 1220629) (l 1220629)) (n4 (l 14362001443) (l 819235) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x7e82f417609d) (l 0xb805b82c814c096) (l 1220629) (l 1220629)) (n4 (l 14832771277) (l 1966315) (l 1220629) (l 1220629)) (n4 (l 0x7c03001720b6) (l 0x6782bc13e08f) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 0x7c03800f0060) (l 2056379) (l 1220629) (l 1220629)) (n4 (l 0x6082f416a0ad) (l 16980549813) (l 1220629) (l 1220629)) (n4 (l 0x5c02dc164096) (l 3309933) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 4765048839) (l 0x6c835c18e097) (l 1220629) (l 1220629)) (n4 (l 5838725143) (l 3557187603) (l 1220629) (l 1220629)) (n4 (l 3326251) (l 1007733) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 3244363) (l 0x6682b413a08d) (l 1220629) (l 1220629)) (n4 (l 3342667) (l 0x6b827c12e093) (l 1220629) (l 1220629)) (n4 (l 1736867) (l 6912663591) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0xf006002c415c090) (l 12885721152) (l 1220629) (l 1220629)) (n4 (l 3260715) (l 909419) (l 1220629) (l 1220629)) (n4 (l 0x7882c415e091) (l 0x7c83a01b00b8) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 1466419) (l 14362632278) (l 1220629) (l 1220629)) (n4 (l 15906218125) (l 3457381) (l 1220629) (l 1220629)) (n4 (l 3227943) (l 0x148034014008c044) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 14966972575) (l 0x4480a403200d0058028013) (l 1220629) (l 1220629)) (n4 (l 0x7c83a41b20b9) (l 3539321) (l 1220629) (l 1220629)) (n4 (l 0xde06c035c1a4096) (l 1925332) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 68726792429645) (l 0x5e82d415a09d) (l 1220629) (l 1220629)) (n4 (l 1335443) (l 0x5c02dc14c096) (l 1220629) (l 1220629)) (n4 (l 12080472116) (l 3557138469) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x6f83641ae0c7) (l 0x2f807d03d01d00d805c) (l 1220629) (l 1220629)) (n4 (l 10939924496) (l 52232909938719) (l 1220629) (l 1220629)) (n4 (l 0x5900e806c0340194088024) (l 15435915366) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 958563) (l 0x7c03980f0066) (l 1220629) (l 1220629)) (n4 (l 0x7e837419a09d) (l 1966115) (l 1220629) (l 1220629)) (n4 (l 0x6002d0080034) (l 3539325) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 14027432077) (l 0xe6057029c144086) (l 1220629) (l 1220629)) (n4 (l 8389599349) (l 15772418144) (l 1220629) (l 1220629)) (n4 (l 1695949) (l 5838921751) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 3416479) (l 0x73835c19e0c7) (l 1220629) (l 1220629)) (n4 (l 0xee05802bc14c08e) (l 1597573) (l 1220629) (l 1220629)) (n4 (l 16107601972) (l 15906513101) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 13087506460) (l 0xe106f03701b00d0) (l 1220629) (l 1220629)) (n4 (l 0x73835c18e087) (l 12148170899) (l 1220629) (l 1220629)) (n4 (l 5839151123) (l 0x78834419a091) (l 1220629) (l 1220629)) (l 1220629)))) (n4 (n4 (n4 (n4 (l 14295916691) (l 958547) (l 1220629) (l 1220629)) (n4 (l 0x2cc06e034019c0c4046) (l 0x7002d00c0034) (l 1220629) (l 1220629)) (n4 (l 15772155968) (l 0xfd07a03b01b80bc) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 1736899) (l 1499191) (l 1220629) (l 1220629)) (n4 (l 0x7e83741aa09d) (l 14967038111) (l 1220629) (l 1220629)) (n4 (l 0x13601f00dc04c016) (l 0xfd07d03d01d80dc) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x6002e416c0b4) (l 3691241495) (l 1220629) (l 1220629)) (n4 (l 98966650126366) (l 16040714439) (l 1220629) (l 1220629)) (n4 (l 14967070879) (l 16644333688) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 1597540) (l 0x6a82d412a085) (l 1220629) (l 1220629)) (n4 (l 0x26807401a80c8048014) (l 0x7e82f415a09d) (l 1220629) (l 1220629)) (n4 (l 14430134419) (l 1466531) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 0x660314184084) (l 8389615707) (l 1220629) (l 1220629)) (n4 (l 14228357148) (l 3359079) (l 1220629) (l 1220629)) (n4 (l 0xbc01e40e8068) (l 3187075) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 15906250925) (l 0x6a827412a085) (l 1220629) (l 1220629)) (n4 (l 16107700288) (l 1007723) (l 1220629) (l 1220629)) (n4 (l 3449251) (l 1949918) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 8389615675) (l 52232641470535) (l 1220629) (l 1220629)) (n4 (l 2056315) (l 3691307015) (l 1220629) (l 1220629)) (n4 (l 0x70834419e091) (l 8121032807) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 68725987057693) (l 3383707) (l 1220629) (l 1220629)) (n4 (l 14832738501) (l 1728691) (l 1220629) (l 1220629)) (n4 (l 6913040483) (l 3162443) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 12013756563) (l 3293443) (l 1220629) (l 1220629)) (n4 (l 5839052807) (l 16912449643) (l 1220629) (l 1220629)) (n4 (l 1958123) (l 11074183301) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 3482023) (l 3285391) (l 1220629) (l 1220629)) (n4 (l 1941613) (l 3522881) (l 1220629) (l 1220629)) (n4 (l 4094042157) (l 0xf00688338198090) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 12080414772) (l 3490121) (l 1220629) (l 1220629)) (n4 (l 6912532487) (l 3375481) (l 1220629) (l 1220629)) (n4 (l 0x7303580cc056) (l 0x6082f417609d) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 6107619411) (l 1597547) (l 1220629) (l 1220629)) (n4 (l 1220629) (l 3326211) (l 1220629) (l 1220629)) (n4 (l 0xd604f025c124086) (l 0xf107703b01d00b0) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 15101321423) (l 47832446984211) (l 1220629) (l 1220629)) (n4 (l 1597587) (l 3375385) (l 1220629) (l 1220629)) (n4 (l 0x7e82f416a0ad) (l 876643) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 6778363941) (l 3556941829) (l 1220629) (l 1220629)) (n4 (l 0x7c02d00f0034) (l 860263) (l 1220629) (l 1220629)) (n4 (l 5436465223) (l 10469269532) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 56628540203047) (l 8389566517) (l 1220629) (l 1220629)) (n4 (l 53332690001999) (l 3506535) (l 1220629) (l 1220629)) (n4 (l 1966147) (l 1007667) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x7e02780f801e) (l 16107421726) (l 1220629) (l 1220629)) (n4 (l 16040845519) (l 0x1d80dc068033418808c) (l 1220629) (l 1220629)) (n4 (l 0x27c04001f80e805c01e) (l 3318163) (l 1220629) (l 1220629)) (l 1220629)))) (n4 (n4 (n4 (n4 (l 3539301) (l 2617434119) (l 1220629) (l 1220629)) (n4 (l 0x7783a41ce0c7) (l 0x6b02700ac01c) (l 1220629) (l 1220629)) (n4 (l 1630279) (l 14967087323) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x15602f015c08c016) (l 16980582645) (l 1220629) (l 1220629)) (n4 (l 0x7c02400f0010) (l 0x7c83041720b7) (l 1220629) (l 1220629)) (n4 (l 68725987057741) (l 3557007381) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x70837c19e09f) (l 0x6082f01700b0) (l 1220629) (l 1220629)) (n4 (l 0x5b82c814c096) (l 14228373534) (l 1220629) (l 1220629)) (n4 (l 12885778496) (l 0xde06b834818c096) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 6778560517) (l 565315) (l 1220629) (l 1220629)) (n4 (l 1908841) (l 0x7e02d80f8036) (l 1220629) (l 1220629)) (n4 (l 0x6f83641ae097) (l 0x6e83641aa095) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 0x6f835c19e09f) (l 6376087579) (l 1220629) (l 1220629)) (n4 (l 16913031292) (l 7315628109) (l 1220629) (l 1220629)) (n4 (l 1237015) (l 417827) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x15602f015c0a4046) (l 6510223437) (l 1220629) (l 1220629)) (n4 (l 3219847) (l 0x7c03580f0056) (l 1220629) (l 1220629)) (n4 (l 15033720928) (l 2072827) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 1794253) (l 0x7783a41ce0a7) (l 1220629) (l 1220629)) (n4 (l 3473785) (l 1532077) (l 1220629) (l 1220629)) (n4 (l 68723570810925) (l 0xf107703a01a00b0) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 991337) (l 0x2cc06e034019c08c026) (l 1220629) (l 1220629)) (n4 (l 3288703013) (l 0x6e835419a09d) (l 1220629) (l 1220629)) (n4 (l 1204357) (l 7449747535) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 0x2f807d03d01d00b803c) (l 4362477585) (l 1220629) (l 1220629)) (n4 (l 12215148598) (l 3408153) (l 1220629) (l 1220629)) (n4 (l 47832447049751) (l 0x1f40de06e036c1a409a) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x26803c01a80c8048014) (l 3211583) (l 1220629) (l 1220629)) (n4 (l 15906480269) (l 13221666949) (l 1220629) (l 1220629)) (n4 (l 0xda05d0270136092) (l 3309867) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x7382dc14e087) (l 0x5180cc056027011c084006) (l 1220629) (l 1220629)) (n4 (l 11074117765) (l 0x7883b419a0ad) (l 1220629) (l 1220629)) (n4 (l 1794243) (l 1368227) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 55528894275589) (l 14228258832) (l 1220629) (l 1220629)) (n4 (l 1581121) (l 15906611405) (l 1220629) (l 1220629)) (n4 (l 35738356211743) (l 3490145) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 12684992677) (l 0xfd07d03b01b80bc) (l 1220629) (l 1220629)) (n4 (l 15435874404) (l 16107618358) (l 1220629) (l 1220629)) (n4 (l 0x7e83c41da0cd) (l 6778626117) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x6d827c13a09b) (l 3408249) (l 1220629) (l 1220629)) (n4 (l 35738221977645) (l 2056403) (l 1220629) (l 1220629)) (n4 (l 13087522846) (l 0xf007683a81980ac) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 16912769148) (l 3178801) (l 1220629) (l 1220629)) (n4 (l 13087801408) (l 0xa401a008c044) (l 1220629) (l 1220629)) (n4 (l 0x6a833418a085) (l 15772336214) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x70834419a091) (l 1335396) (l 1220629) (l 1220629)) (n4 (l 0xfa05e02ec16409a) (l 99517413499013) (l 1220629) (l 1220629)) (n4 (l 12080144436) (l 99516339626131) (l 1220629) (l 1220629)) (l 1220629)))) (n4 (n4 (n4 (n4 (l 0x13601b80c804c016) (l 13087408144) (l 1220629) (l 1220629)) (n4 (l 14967038159) (l 2056437) (l 1220629) (l 1220629)) (n4 (l 0x2880640260114084004) (l 16108036326) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 1532079) (l 3408169) (l 1220629) (l 1220629)) (n4 (l 0x9401a004c024) (l 3288653861) (l 1220629) (l 1220629)) (n4 (l 1679555) (l 1925347) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x7883041620ad) (l 0x7e82f416a09d) (l 1220629) (l 1220629)) (n4 (l 1204359) (l 1859779) (l 1220629) (l 1220629)) (n4 (l 0x6b02780ac01e) (l 16107405340) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0xde06c035c1a40c6) (l 0x7c03000f0040) (l 1220629) (l 1220629)) (n4 (l 0x7e83841ba0cd) (l 0xea05d02b81580a2) (l 1220629) (l 1220629)) (n4 (l 52231030431771) (l 56630687883271) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 0x13601f00dc064026) (l 11745419407) (l 1220629) (l 1220629)) (n4 (l 1736739) (l 13087703092) (l 1220629) (l 1220629)) (n4 (l 10940022812) (l 0x7002700c001c) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 958515) (l 0x2cc06e034019c0c4026) (l 1220629) (l 1220629)) (n4 (l 0x6b827c12e087) (l 1433773) (l 1220629) (l 1220629)) (n4 (l 1335363) (l 0x6f835c18e097) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 7315497029) (l 0x1e80d806a8348188094) (l 1220629) (l 1220629)) (n4 (l 3506553) (l 12885426211) (l 1220629) (l 1220629)) (n4 (l 2048222) (l 16712114357) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 16040452263) (l 15435874371) (l 1220629) (l 1220629)) (n4 (l 0x6082f41760b5) (l 3244399) (l 1220629) (l 1220629)) (n4 (l 12685025453) (l 16644923512) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 3293509) (l 2056411) (l 1220629) (l 1220629)) (n4 (l 33538661785629) (l 0x7002780c001e) (l 1220629) (l 1220629)) (n4 (l 3514795) (l 3506487) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x7083741b60d5) (l 12886237248) (l 1220629) (l 1220629)) (n4 (l 14430150867) (l 1728707) (l 1220629) (l 1220629)) (n4 (l 6376005711) (l 0x7c82e416e0b5) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x6002d8080036) (l 4764917767) (l 1220629) (l 1220629)) (n4 (l 0x7302700cc01c) (l 1810525) (l 1220629) (l 1220629)) (n4 (l 16175194287) (l 0x7382bc14e087) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x5d827c13a09b) (l 0x5900e80680328188088024) (l 1220629) (l 1220629)) (n4 (l 8121032807) (l 0x26807401e00d4064014) (l 1220629) (l 1220629)) (n4 (l 68723570860085) (l 0x7c02d80f0036) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 0xea073038c1840a2) (l 1736804) (l 1220629) (l 1220629)) (n4 (l 0x14002080f8078030) (l 5436448837) (l 1220629) (l 1220629)) (n4 (l 0x7e83c41da0ad) (l 0x5900e806c03401940c4044) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x1e80bc05c02d4164094) (l 1859683) (l 1220629) (l 1220629)) (n4 (l 0x6b82dc12e093) (l 0x1c00df06d035819c09e) (l 1220629) (l 1220629)) (n4 (l 3473689) (l 16644907238) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x7c03801b20d6) (l 0x1e80b805a82c8148094) (l 1220629) (l 1220629)) (n4 (l 876644) (l 3288719399) (l 1220629) (l 1220629)) (n4 (l 3293515) (l 12214632502) (l 1220629) (l 1220629)) (l 1220629)) (n4 (l 0x7e83741b60d5) (l 14362894422) (l 0x70837c1b609f) (l 15906218149))))) (l 1220629) (n4 (n4 (n4 (n4 (n4 (l 1966275) (l 3556941843) (l 1220629) (l 1220629)) (n4 (l 0x1a40b204d0258128093) (l 14698602707) (l 1220629) (l 1220629)) (n4 (l 16643981412) (l 0x7c83d01d00d8) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 13356032135) (l 0x1e80bc05a82c8148094) (l 1220629) (l 1220629)) (n4 (l 0x5b027806c01e) (l 0x6a82d412a093) (l 1220629) (l 1220629)) (n4 (l 0x77839c18e0a7) (l 3457321) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 99516339626117) (l 0x7002d80c0036) (l 1220629) (l 1220629)) (n4 (l 14228570166) (l 0x7382dc15e0a7) (l 1220629) (l 1220629)) (n4 (l 6778429477) (l 0x2f807d03d01d00d803c) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0xfd07d03d01b80bc) (l 0x5c02dc1640a6) (l 1220629) (l 1220629)) (n4 (l 0x1780b805a82c8148094) (l 16779165918) (l 1220629) (l 1220629)) (n4 (l 3358995) (l 1728595) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 10603487262) (l 3277119) (l 1220629) (l 1220629)) (n4 (l 0x2e407a03a01880a4032) (l 0x6b03000ac040) (l 1220629) (l 1220629)) (n4 (l 7449600047) (l 0xe6067031c184086) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 16040911055) (l 3424633) (l 1220629) (l 1220629)) (n4 (l 0x16e03781a809c02e) (l 1613893) (l 1220629) (l 1220629)) (n4 (l 3375401) (l 11879702695) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x7e03000f8040) (l 0x1f80c005e82e815809c) (l 1220629) (l 1220629)) (n4 (l 1351843) (l 7852564533) (l 1220629) (l 1220629)) (n4 (l 11208417415) (l 0x70837c1b60d7) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 16107880534) (l 12550824091) (l 1220629) (l 1220629)) (n4 (l 2039929) (l 15772074038) (l 1220629) (l 1220629)) (n4 (l 13221798021) (l 0x7883bc1d20d1) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 0x7e03980f8066) (l 2007251) (l 1220629) (l 1220629)) (n4 (l 0x6082f416a09d) (l 3227973) (l 1220629) (l 1220629)) (n4 (l 0x9401a0060024) (l 3473717) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0xf006002c4158090) (l 0x1e80dc06a8348188094) (l 1220629) (l 1220629)) (n4 (l 0x7c83d01b00b8) (l 3309935) (l 1220629) (l 1220629)) (n4 (l 0x7303800cc060) (l 1966180) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x7e830417a09d) (l 0x1e80bc05c02d41640a4) (l 1220629) (l 1220629)) (n4 (l 0x1e80dc06c03541a40c4) (l 0x7e03e00f8078) (l 1220629) (l 1220629)) (n4 (l 3359031) (l 0xb604f025c124086) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0xbc01e40e8068) (l 16040452239) (l 1220629) (l 1220629)) (n4 (l 87421711769747) (l 1859795) (l 1220629) (l 1220629)) (n4 (l 66527500755045) (l 0x6a0314184084) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 0x6082c415a091) (l 0x74839c18e0a7) (l 1220629) (l 1220629)) (n4 (l 16040714383) (l 0x9401a0060026) (l 1220629) (l 1220629)) (n4 (l 13221601413) (l 0x7c02e416c0b4) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x2d806d035019009802c) (l 13355901063) (l 1220629) (l 1220629)) (n4 (l 0xe606b031c184086) (l 0x7003000c0040) (l 1220629) (l 1220629)) (n4 (l 6510223377) (l 14967070935) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x7c83041720b5) (l 3557072901) (l 1220629) (l 1220629)) (n4 (l 581699) (l 8121131109) (l 1220629) (l 1220629)) (n4 (l 860261) (l 12685107379) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 15436636262) (l 0x7883041620af) (l 1220629) (l 1220629)) (n4 (l 0x5c82d414a095) (l 3195139) (l 1220629) (l 1220629)) (n4 (l 4362477613) (l 14027448519) (l 1220629) (l 1220629)) (l 1220629)))) (n4 (n4 (n4 (n4 (l 3195211) (l 16644595832) (l 1220629) (l 1220629)) (n4 (l 10469802012) (l 4228259887) (l 1220629) (l 1220629)) (n4 (l 0x7083741aa0cd) (l 0xbc01e40e8068) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x60027808001e) (l 0x204042011004800c004) (l 1220629) (l 1220629)) (n4 (l 3391797) (l 0x6b82dc13e097) (l 1220629) (l 1220629)) (n4 (l 0x7302d80cc036) (l 1794255) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x26807401e00d4064024) (l 1368103) (l 1220629) (l 1220629)) (n4 (l 12282405043) (l 0x6b82dc12e087) (l 1220629) (l 1220629)) (n4 (l 0x70837c1ae0cf) (l 0xf107703b01d00d0) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x4980cc036017009c044006) (l 0x5e82ec16a09d) (l 1220629) (l 1220629)) (n4 (l 56628540137479) (l 0xde06c035c18c096) (l 1220629) (l 1220629)) (n4 (l 1826911) (l 3195179) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 53332690001951) (l 0x1f80c005e82e81680ac) (l 1220629) (l 1220629)) (n4 (l 1335431) (l 15101321435) (l 1220629) (l 1220629)) (n4 (l 0x6a827412a093) (l 0x5b827c12e093) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 1482805) (l 0x25406a01d00b8058022) (l 1220629) (l 1220629)) (n4 (l 14362116182) (l 1941739) (l 1220629) (l 1220629)) (n4 (l 6375989319) (l 6912925767) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x26807401e00d4048014) (l 0x2f807d03d01b00b803c) (l 1220629) (l 1220629)) (n4 (l 1695939) (l 0xa401a00a0044) (l 1220629) (l 1220629)) (n4 (l 1543675923) (l 8121131061) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x5b827c12e087) (l 12550840499) (l 1220629) (l 1220629)) (n4 (l 3350935) (l 3457353) (l 1220629) (l 1220629)) (n4 (l 0xbc01e40e8068) (l 15101321375) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 0x7883bc1da0b1) (l 15101321431) (l 1220629) (l 1220629)) (n4 (l 0x7e830417a0ad) (l 16980598971) (l 1220629) (l 1220629)) (n4 (l 1532067) (l 25233924212) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x7e83841ba09d) (l 16443416757) (l 1220629) (l 1220629)) (n4 (l 3539303) (l 1630403) (l 1220629) (l 1220629)) (n4 (l 0x2f807d03a01b00b803c) (l 0x7302780cc01e) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 6510223439) (l 3473719) (l 1220629) (l 1220629)) (n4 (l 12282388627) (l 0x6a82d413a095) (l 1220629) (l 1220629)) (n4 (l 0xea06d03381980c2) (l 0x7003641ac0d4) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 11611185293) (l 6778298373) (l 1220629) (l 1220629)) (n4 (l 2056371) (l 1966243) (l 1220629) (l 1220629)) (n4 (l 15033983072) (l 3359063) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 680003) (l 96217938911367) (l 1220629) (l 1220629)) (n4 (l 0x2cc068033818808c026) (l 14362001475) (l 1220629) (l 1220629)) (n4 (l 7449485359) (l 11208351879) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 8389566565) (l 6912598055) (l 1220629) (l 1220629)) (n4 (l 3691405331) (l 0x7e83841ba0d5) (l 1220629) (l 1220629)) (n4 (l 0xa401a00a0046) (l 15436775526) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 3691421747) (l 0x5980dc068033818808c026) (l 1220629) (l 1220629)) (n4 (l 811075) (l 15033204832) (l 1220629) (l 1220629)) (n4 (l 1450033) (l 3490073) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 7047274597) (l 0x6e836c1aa09d) (l 1220629) (l 1220629)) (n4 (l 0x7083741b609d) (l 3408231) (l 1220629) (l 1220629)) (n4 (l 3547567) (l 0x15602f015c0a4016) (l 1220629) (l 1220629)) (l 1220629)))) (n4 (n4 (n4 (n4 (l 876603) (l 3244331) (l 1220629) (l 1220629)) (n4 (l 3522871) (l 1761367) (l 1220629) (l 1220629)) (n4 (l 0x6b02d80ac036) (l 1925220) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 16040911023) (l 7449862223) (l 1220629) (l 1220629)) (n4 (l 0xc2051024810c084) (l 10134659219) (l 1220629) (l 1220629)) (n4 (l 0x1d80bc05802b414808c) (l 13087719478) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 3522869) (l 53332690034775) (l 1220629) (l 1220629)) (n4 (l 1966292) (l 16913399932) (l 1220629) (l 1220629)) (n4 (l 16175194343) (l 1007715) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x7302d00cc034) (l 18790662164) (l 1220629) (l 1220629)) (n4 (l 14698569883) (l 2007219) (l 1220629) (l 1220629)) (n4 (l 0x7e830417a0b5) (l 0x7e02d00f8034) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 0xcc056024011a084) (l 7047274597) (l 1220629) (l 1220629)) (n4 (l 0x23405a01d007803801b) (l 3522857) (l 1220629) (l 1220629)) (n4 (l 0x6b02d00ac034) (l 0x7e83ec1da0bd) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 4630683653) (l 1843297) (l 1220629) (l 1220629)) (n4 (l 3342701) (l 0x6082f41720b1) (l 1220629) (l 1220629)) (n4 (l 3457383) (l 14966972615) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x5900e806c03401940c4024) (l 876591) (l 1220629) (l 1220629)) (n4 (l 3162411) (l 0x7083641ae0d5) (l 1220629) (l 1220629)) (n4 (l 0xb6057029c144086) (l 3959857203) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 16175194319) (l 0x2bc05f02d015809c01e) (l 1220629) (l 1220629)) (n4 (l 0x5b02d006c034) (l 3441021) (l 1220629) (l 1220629)) (n4 (l 811059) (l 0x26004001880b8058010) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 10940039198) (l 0x1f80bd05d02d015809c) (l 1220629) (l 1220629)) (n4 (l 68726792429613) (l 3211631) (l 1220629) (l 1220629)) (n4 (l 12080930868) (l 25233924200) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 3391859) (l 10604019742) (l 1220629) (l 1220629)) (n4 (l 0x7c83841b20d5) (l 4630814725) (l 1220629) (l 1220629)) (n4 (l 0x7882c415a091) (l 679987) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 1614019) (l 1597603) (l 1220629) (l 1220629)) (n4 (l 3227907) (l 0x12803400c004c024) (l 1220629) (l 1220629)) (n4 (l 16644964472) (l 6376104027) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x7c02780f001e) (l 59930162274341) (l 1220629) (l 1220629)) (n4 (l 12080021539) (l 12685107355) (l 1220629) (l 1220629)) (n4 (l 3375461) (l 3178821) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 3211559) (l 0xce057024011e086) (l 1220629) (l 1220629)) (n4 (l 3211615) (l 3408201) (l 1220629) (l 1220629)) (n4 (l 16643981347) (l 0x7c03001720b4) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 1712209) (l 0x7e03580f8056) (l 1220629) (l 1220629)) (n4 (l 1548349) (l 0xee074039c1c40c6) (l 1220629) (l 1220629)) (n4 (l 3375413) (l 0xda05d0278136092) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x7083741aa09d) (l 5839118407) (l 1220629) (l 1220629)) (n4 (l 6241755205) (l 1351717) (l 1220629) (l 1220629)) (n4 (l 16643981379) (l 7449468967) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 1335403) (l 35738221977629) (l 1220629) (l 1220629)) (n4 (l 4228358203) (l 8121032805) (l 1220629) (l 1220629)) (n4 (l 1597575) (l 94569074278532) (l 1220629) (l 1220629)) (l 1220629)))) (n4 (n4 (n4 (n4 (l 0x7e83841ba0db) (l 0x1800bd05d02d015809c) (l 1220629) (l 1220629)) (n4 (l 16913358972) (l 1736771) (l 1220629) (l 1220629)) (n4 (l 12214362166) (l 14698586323) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0xde04f826812c08e) (l 5838659591) (l 1220629) (l 1220629)) (n4 (l 1892455) (l 3293467) (l 1220629) (l 1220629)) (n4 (l 0x7e83741aa0cd) (l 0x6e82f413a09b) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x13601f00dc064016) (l 16980599003) (l 1220629) (l 1220629)) (n4 (l 3691175943) (l 96217938927759) (l 1220629) (l 1220629)) (n4 (l 16644735096) (l 0x29406a02d0138098042) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 13893165199) (l 0x5e82e416a095) (l 1220629) (l 1220629)) (n4 (l 47832446984199) (l 68723839311925) (l 1220629) (l 1220629)) (n4 (l 14228553780) (l 319523) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 0xf107603a01a00b0) (l 1597507) (l 1220629) (l 1220629)) (n4 (l 0x6082f415a09d) (l 3473751) (l 1220629) (l 1220629)) (n4 (l 7315234853) (l 0x1b80d806a8348188094) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x7c83841b20d7) (l 893035) (l 1220629) (l 1220629)) (n4 (l 0xfd07d03d01d80bc) (l 14363033686) (l 1220629) (l 1220629)) (n4 (l 3691175955) (l 3522841) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0x6082c415e091) (l 0x7e82f41760b5) (l 1220629) (l 1220629)) (n4 (l 14228652096) (l 0x5b027006c01c) (l 1220629) (l 1220629)) (n4 (l 0x1e80bc05c02d4148094) (l 3244397) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 3252619) (l 0x7883bc1d20b1) (l 1220629) (l 1220629)) (n4 (l 0x6082e416e0b5) (l 68723570810909) (l 1220629) (l 1220629)) (n4 (l 0x15602b814808c016) (l 0x1e00ef075039819c0ae) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 0x7c83641ae0d5) (l 16107962464) (l 1220629) (l 1220629)) (n4 (l 2048238) (l 819267) (l 1220629) (l 1220629)) (n4 (l 2007267) (l 14027432133) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 0xee073838818c0a6) (l 0xd806b834818c096) (l 1220629) (l 1220629)) (n4 (l 1957999) (l 1925283) (l 1220629) (l 1220629)) (n4 (l 16712114389) (l 0x7303000cc040) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 12550856883) (l 2056419) (l 1220629) (l 1220629)) (n4 (l 8121032805) (l 0x1740b605a02cc144092) (l 1220629) (l 1220629)) (n4 (l 0x7e830417a0bb) (l 0x7883bc1da0e9) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 5838659603) (l 15436374118) (l 1220629) (l 1220629)) (n4 (l 0xb404e0254124084) (l 0xf107703b01a00b0) (l 1220629) (l 1220629)) (n4 (l 86871887822876) (l 0xee074039c1c40a6) (l 1220629) (l 1220629)) (l 1220629))) (n4 (n4 (n4 (l 0x7003580c0056) (l 0xe8073838818c0a6) (l 1220629) (l 1220629)) (n4 (l 15906349229) (l 3490135) (l 1220629) (l 1220629)) (n4 (l 16108011622) (l 811043) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 2056427) (l 1106053) (l 1220629) (l 1220629)) (n4 (l 13355835527) (l 3359091) (l 1220629) (l 1220629)) (n4 (l 0xfa07a03881a40b2) (l 0x7e83741b609d) (l 1220629) (l 1220629)) (l 1220629)) (n4 (n4 (l 3391845) (l 15906480325) (l 1220629) (l 1220629)) (n4 (l 0x1f80e006e836819809c) (l 483373) (l 1220629) (l 1220629)) (n4 (l 13355786375) (l 15435874339) (l 1220629) (l 1220629)) (l 1220629)) (n4 (l 0xd6067031c184086) (l 16980549845) (l 0x7c83d01d00b8) (l 3391869))))) (l 1220629))
set_option maxRecDepth 524288 in
private def pShared : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f4e42087d28f972f343e547c382e21f0a3ddc8d90f751ece29087b28f5727c43d5436b9a720daa3c9cc010f251e0e25c87828ef707d43bd43839b120e0a331cc010cc5204e56e8812904717d42a6481b96c21532409c9550a99202e134854c9007078414a47fb90320a523f9ca3905291fae2e682948fc7079414a47db992a0a523e9c3f905291f2e00282948f8708c414a47bb86e20a523d9c08905291eae0c482948f47154414a479b89320a523c9cb1905291e2e56682948f0720f414a477b93920a523b9c15505291dae56c82948ec70cb414a47239bd21c8a36dcde90db51d6e6f480588ea737a454e470b91921c2a375c8c90dd51d2e0de8a448e8706f4220471b85621c6a381c2b10e051b8e15886e28e2730a438946fb98521bea39dc4591ad91cce0b087328de726a4379473381aa0892395c3211a391c8e2bc8d1c8e37003468e47139b523472385c3a111591c0e6c688ac8df70cd445646f38b0a2302375c10111191b8e5f2888c8db72124446407b8aa201ea27dc44d09f51b4e22883ba85372c9414d45f3906a17ca1b5ccd906d51b2e69681428d872e8415246bb86ca2542359c99108311aae6ce818c8d4722f4072469b877a006a1c1c9a50705096e69c825a871734e41c54693864a37d2345caad19e11a0e56682e48cf73544470467382aa3712335c1550051198e58c80788cb72b346124653889236f2325c3250c9510ee636843a80571194015464b86a207346fa4643999a1144246463b859614e2319cca90a721564165462b879a0972311cab90132215230dc24d0aba2e62309caed0501182e29289848c070b2c12e45fb861a170c11d45f3995a17ae2d4826c8bc717b456445db85ba08022e9c84d09810dce1b989788b9716a445c45c3996209742ddc1b9130916ce04c89248b572fd466245a3943209722cdc9e50675164e4268b8c84e709cc446458b81ba257412e4583995a06922bdc2e1000115ce55289d888472cd4211456b83b20fc22b1ccad038a02442adc0431691154e02882131149152e58289848a872c741b0453b81922902299c801062914ae12e89311309148e20880dc8837106c514451b819212d2289c2c90579142e480826c8a072394042898089f72cc44d68df5128913ce6d6853889d7352411e8b9889c713742ce44db8b2a087419d44d3909a14e21b5c30d06d60e2a265c50d0331130e69c849a897702545cc44b38b6223f42e444ab89ba128e16a82c4893702f41624493827a0cea245c5bd12020822241c341045a172223dc4dd1a721672239cd311ac23722235c38908c716d409a445b85b224e2229caa50125112e69c8cd90bf9110e6a885348677088419d443b907221d2219cbd5105910ae4da8d1d01b609d2211c2d90981106e4d484a4882710b41e282048817058414687fd17b2100e6b4805087f714142b2829887e705b400c43eb992234621f1c35b07110f6e56681fc87a70a8414243cb944a2a4420a43c3996209721ddc5d109110ece42c850904010b2e07e82ca875710c4048428b851616f21d1c4f907370324642439399b2006a1c5ccd905f50e0e0248b5c86f703245d6437380e203e21b5cc4901f10d8e011889886b70a340b08a5086a72164284834b81e231421a1c941131a2e6219dc3b917310cce0908d1c8657345463c43238b6a00e218dc8151159096e66c825a846708cc45643138bda0452185c5ed04290c0e2f68a3485f70c344a242f381ea34c2175c56516e10b8e6528910827726a409d42db837a0d5444642d38bda32f2155c45912910a2e14580188577121443280851aa22b3415d82ab1ae206940fe8de5196a34c41518b85194a0b2e4108b988577121415d42c38bfa368426e8d4c857728540428acd195232d40fe42b389ba017460242ab995209740e08a1918090a8e69880a91a190a6e282856513b10a4e2828b5485173164141c45914f909ee0ae84fc84e70eb45e4426b83022e245cc426382da00e212dc30d12f1094e68a8134849705b408642438592341211dc93d08d22e62119c88d102a08ae0de8354844732c45c2421b851a058444c421389522ed2105c05509e20a52101c3fd15da034a0fdccd1115907ce13681eb8baa078e4d48a2883b70b2401941d39a5a31320d5c289196206aa0e5c26108e200ca0e1cd09101a0a520ddc161051906ce5268b98835724645108184834716d44ec419b85b20a020c9cc4d03170a340b088f0830722b41d684a082f72d946264173950a2f8407c416b8aba09340b1c4490ab22e620adca2107fa16720a9c89107fa14720a5c12d017203420a1c16d071104ee2a28038826732c415e412b91220b12091c4591ba1046e65881138a2a0972085c4b5019228f2081c4dd180903ee4488c0481e726a457e822481d71654071ca2101a5036e158800c81a732c40c240cb8b520822059c8910165030e6488bd881770ff4059ccb1191102ae228816d0239028e1fe8c8901372bc414040939902211461e408b99aa37b2041cbd519e901ee60e83fd068a0a04568802880e72bc45c2406b82c21ff2031c9a90a89016e6568ae91a42024451e8a7d0192116425a8c5904da16d400c40538122012e18080439352373201dc219033100ce6048a1910e100ae2408034804705840be401b861a1082009c10517e22504005c385172a14f2001ccad0161) (ReplayFast.packedGroup 6 0x362a775c84d13c13b4e0b68bd89d772bc47214df39be6396c2ba4ea382da25a45ec4df39be626e420e8ea314da3aec5b4828300da0d946e14df3883a3a8c536806d06ca370c51e8df31da63b8e12e895d19f53b2e05e8c049ba70ae46884ea39d46374c7654edb85b201747214ea3872210744c8836516e20c040f18ea29c87066447284c09d473a8c72189b89da714542b44ecb980a137450e4ec39002301275dcae91c853ace056810896f72dec1404eab85020ea449c461391220b543094ea3900215a274dc89908893a4e02e84c09d170174741c4c1196a237273dc313002139ce1fe86129cd706d40608ca89cc736b46544e5b8362384e7098e5396963152725c1450309390e1b68365129538ee0a280329c67008c715c8f11819382e696836d132214147054e1393220d947094e23836a386e0348ca89c2706c45b84e0b97ea2762701ccb107fa06126fdc559195137ce28d836d06ca0e442b48801129626e26f5c00b01f22f845814de389ba376e1a28ad10501374e02e8a1c9b97018c5a44dc399c216f26ddcb0d1ac536ce57680329b57329433d448b8086078c245419b966a066a6d1caa50689366e085826c9b270ccc395888b03ba22741394d8b828a360e14480d29af7149433d462b960a025431589849ae734e465885fb030935ae186860b0725358e16c88dc8a17142c0014d5b92f20dcc3494d538786156430d8911009a04ca6a5cd131709350e28a8bd29a772bb40494d339a520712695c4dd1271348e48684311681346e4728cb519720f6a689c2111a172c2432d4d03973a341267dcaf5057637721ddc909077533ce672819899d729543614ce39b6213a41044cdb83f60c6c36d88eb071a0062669c75b1841332e4be866a998703b4638814118f132ee2ca8c6b89f631aa659c9090a3132ae0b28d390bf9302e66c8d39196217ec60582bd0ff20e2a651cb4d068603e2605ccd90bf6302a60dc939079a306a64dc471093a02ea289c2f50a25324e4ad8132917722ec07c4c8b9932198a221c87d15ea06e42214c7b950a31ea641cb811016208c3e54c7b969a26244014c7388622d8a635cc531221318e6c483251289316e08c891098a704644f28b9898970b6402e828098872a245884363880231f44b9836313b130ee09d84a498670c2c1664c2b836a32a2611c28112720ea46094c1b850222141d489429827206c3354c0b99b234e417d836b0d25300e2d88a8517f70a0449c83a90cd52fce690829897d723341228b4d13a52f8e2d48d2113b20d8c14c4bdb83222dc25e9c11913ca180a5e5ccf908e52f0e2ac825c977725741004bb39ae2202c40d88230fa52eae4fd81190c652e8e3918c210d452e6e3b989389727146c1984b8b84322e0e0da822296f724e41d4837c96e7242400c4b6b865208025b1c4111a2125ae204896a96070c945814b5b85b22d344624b53925611125a5c2ab06712d0e1d18444967726243e14acb94422b2a599c9cd08892cae28a82009647206c40588230f552c6e5828310962733e401e4ae384aa094c5714b0b89ca2cb2581c5a50ee52bee0a684ec95e7100463e823919d22764575c8cd05b22d344594ae384aa132468249e3917a278a56dca8905092b4e16c88c4959723340004ac394e62aec65482dd11e527ae51589ea95772c540228ab394e62aae28a8ca8954728845494a9b82363372549c885079a0612545c37514621702541cb9102b22e94510859501a604cc4418c1117a2086440d882310161f6a53dc559078529ce54481e894d7046c6664a63951214e251dc8111475296e25688950411294e5b285a90b5a04d4525c53b066127ae4f58124948711b45bc85ca947725641364a3396ea26ea515ca8901190cae0a08a7906562702511cb4903c623c4011836513220db42b4896d18f226e4164851517b9286e12a8a13899213324d5c8bd1355282e4e6829894072a3468849fb877a2444110863293e7064437149eb8552088c16e851511e633724f1cc690269276e1b2899105d5274e18683bd01f1272e6da86fb12e1270e40882989377002c442830d0b0126ce094805093572aa44e049a3918a1204232866a93370fd42f4870b1049264e45e8aa91a0a29224c5ca8d011923ae18e88ea93072ca400c497b860625ce6ce8401053125ae40d882310161eea4b1c9890501256e5e8818492a72d34140494b9a4209b24a1c5a50cd524ee526818492672a24441492b8852248e1cd833092372a342104913897a0bb408e490b9be20f145f0858916420812481cd9d08022d5247dc9ad0ad523ce69085ca91d712f416d48e380ca04f45cc44fb935a13ec07c48db806606141e6894501f23124469c7f90d25232e47683490465230e26e805d058906ce0198185015206ca27dc4fb135a22ee624894491672a9446248ab86ba0202451c35d0291226e5b28d2d0291224e1708b650101214e4298c88911737b404885e104920b6a441ccb10a7121ee656819490e72d9443c486b981a062c5ec486395da216e05183fd0502024c4be8af110a71a2c425c27d0309210e6dc881b1046202c0e14833964a06ec01188329077052c5ec8965154234d411948338a0a068c086482b8a0a1702235c50508d5158e694856280f704c403d48038872200a3fdc3c10ff51fce22a87f28fd712c43f547e393ba1f8a3edc2510fb5)) (q (ReplayFast.packedGroup 6 0x1012a8dd4ab2765544e5fa89f0aa172fd45b655039822210a845c14b211611aaa7dcd53183153ce0b28a91076953ae0dc8b4085c72614171925aa9c72d0c4ca54db996209741f48882a9a732c40a2835908724ecc04a825ca99726f45e954c38b52141409a80110606446aa5dcb2904920a2aa59d3930309502e28480c1281552ae04a83c2a9470f6c06e45038a061e2aa4dc0f11085524e649868b2165522e08888429b37366c6e148fba7160b2c47d505ba0b621f2a41c1ad185a070aa3dc2c90269502e9ed940aa8e7142406091f2a8d74f2c9f193db1005518e2ac8bdca8b71424060896aa8a7220c1e183e915f150aea1580e2a8870e74a21544b85ba32a2a21c2490b7950ee2ac93baa8274f2c9ed941282c70f344d68163040150ce2d48134a85737ec9dd5423a7c64f6ca01541ba7964f8c9ed87e2a8274f8c3e1540ba7964f8c3ed5403a7961fca855d24b2155478e92591e29f07492c7c14d73a49635ca605d24b18154fee9258c529aa7492c6a950f3a49643ca651d24b19454fce9258c12a7d7492c61153e3a496202a9edd24b10454f4e92588e28367492c0d953cba496206a9e1d24b0bf54eee925823aa767492c30d53aba49613aa9d1d24b06754e6e9258342a727492c135538ba4962e629c1cd2113614dee1248b70a6e7350412c814aa6d736246a88984a6474c8c4e185bca6c71764955535b96da404c46a53539a820bc40a5534b80ea4c6a9a1c23d0c654cee1848d9520262822999c59511b54cae46885e8a647028414c531b853211145bc86aaa6271454731530b907219ea981cd990b794bee44e8994a5e7141414c52eb99720372971c5e306160c4c13c82631532043296dc90d13614b4e0668e3aa59704a42ec8d04a58720a46aa89c0a5770d246cc85ea882700241a68c2d08254ace07485e508894aae69a810ca5472d2c276529b85fa196a949c505164a0432945c0850cb5142e02181e30a154a0e5b28c0c8a1732b4285527b972a26122b9c573118949ce57683fd05b2376a8e5c2d9239549ae4348dec8757037418884110755498e670914a9af70c3434d8d7b1309496e4c28d7b0841494e6908a64a49703f4224825c924716b44918a649ba70f846e952438a0a111291dc90d01b948ce2da829aa45705b4670811c8a472434291522386d22454199521b91020e542685213992208a2905c505071144ee1d4913aa4072b045a4830b03c600642da88b8a3f72d240f185f2a3e72b84405881b10461faa8f5c5050559478e0f885291035476e1508bc11bd9154e2a98c4ca3a7008c23551cb966a3d4a8e1c84d1a2112ee06e8449097546ee0bd91b3a2962d228d5ccad0b79468e65889f11706468c0698c8908e22c8c516827d0c65468e00e83991645466e23c84690065464e65884fc96473054591518b99c226528c1c5a922f732b410451739d56250a8b5c46d141a0c8e19188b8a2c72c941c48e7b13b1456e65691538bc207742de42f385ba0bca8a5c06300863dca8a1cae50c263d4c5768989133a19ac89dc97d006544ce64584fca25707441c4512397721b0a88dcd2103da0a62889cd2103da14142d488891be605b45928899094a06ec01180630712276400c80b5147614b436d4c3ba1d634840f68a43084a30ec5aa486b9a5a21aa719c5c51c66442a4c5c98b02b1442e2d48505164a2762881c873189943ee1ec8bf504e143ce5108cbaa1b703b486d50cb8012432a875c1ed11e5438e0d08ab90189436e1d88ae2a1a707b45f1446b964a11aa46dca2111b535ce66c8d72994723346514c939962324a865c8cd1805430e2e28a5290572c94415407b83f201ea4b1c8cd12c53bce1c08ef29d170b6474545eb8b8a17aa749c2d91d2535ae66c8d6aa177137462550b3912204ca831c4751a5a418a855ca7b0c350d8e0a281caa1470f542008c3104720b6402e82b30722340459290a306c60e2455283c91a55428e2008d9d20563112841c8012105114e1e48452a1372bc4462509385a20904345508b85ea076a841c51519f541ee44c8fd312e541ce548906b88ea418e0d88fe29e373c6c1ea505b9bba2c241ed505385c216b2825c2e11899410e4618238a0772bc4688503385ba164e2c68ca89f972c042008d9d017a3f2c6be8c050722164c25282988b2731f46188d9d00c6078c00c826d086210442c94fcb9a7202f47e58c04a0570e6c14c449b9672059424d85012047338400c501b960210046ce8fd30532129403183bb004a404e6d688829fb706c47ed4dcb9b960062805cba912f1400e4a6851b11713fee7ed84749fe72fd46804feb9aba0f0a7edcfdb18a93f8e49589729fb725ec5604fd38aca34027e5c80114c13bee66c8efa9f8732b42f9810b01213c6e4b4840118623c6a7ddc9c504ca194a7d9c1fb0db6260e1ce898299e728146794fab976227b4641cb811036320a7d1c08b02393e6e69685ac9f2713741868cd9169a25e27c5c2d502053e0e26a85a117320b2c1a188fa9ef73304411881b10161eca7b9c08b00313dae6948208970701a45c14f6385ba0f0a7adcaed01753d4e57683fd06893d2e44885fc9e8735d43614e539ca62dc279dccb109a53cce32d81989e5706c462a4f23836a0f0a78dcb9d02193c4e5028e429e1734e4781c16505893bee69c82c49de70ff462e8d61068a2bc46444d8b87fa) (ReplayFast.packedGroup 6 0x332c5788f52b11736cc0c2847131072bc4b81582395220b12c29d4db30a50f8e1f1918a9ae712c46b99822b0f72a541ee4d9b9a4232b46cd58739a42366a231c463198961ae57680eb0ac22bb41fe8f5b05922f34662961b0a0a430c23e4d9b99c2366ab81caed07fa376cb81586380f60ff405184712cf5616e6488ed2b0a707e424e91f2aa774ecca9d584b8aca610e4e6819113b115ce4048572aff7326c6588aed23360ff45c1920314f624eaa1dd43b19365fec071543b896250eac1dcd210be560ce59281bb2dd5606e5168882a3473d6c44d847123462e0c5918bf53035468e61a91a321f660ae5168b2aa347226c1fe981b2345608e50a8c9b096251cca2952a3a54616b2c0dd8130b5939ee73d814ab0272b0447883132dd551ee5788344b01710c4ad142f3ab160bcc276580380f62a04b3d93cb30055bae0118aed07fa422c1e496eb05ea36ccc058184add714140118aed07fa5bac9498af10b6a51ec644580b95e20b244628aa51055600e9f183dcaff707e479191f285170ff4ad555cb909652ac49d549382ca1654075812b2166524c6c895ca9b37366c66a828aab5705942ca8c6321e50a2e1458019120256aa725c3fd0512392abf9c5f308360fea289c16d2986144c94957eb94d2010c0454fc3930a108448684311f855f8e5488f4b26d6586c60c51fb9a423384106914b23f55e6e0da96c2af975f6c0fc8289193632c41fe811b1cd60f0cbc1881327c64f2c9ed965328361dac3c989f509fa010459182dd0b5207b494984f503c645eabedcc9b19620ff4425818514f632c4441811b1cd61424645881327c64f2c9ed938b0ed65f6ab91ccb1116a0ff450a9722a8a732c41fe9453078607e42ac818529665f2aa95d4db196222d41fe8a152a565e6c0c257db9aca13f2a95c3fd1962326c90188b5142a550cbe5c3fd02365f2ca2951fb89ea4a4abb9cc9b19620ff490190ab2166034c23c81f915f218ca901cd891802204c60e84fcab6756cc17457d3afa61584ba180eaa007400c90185acafa70ff464d811b1cd65f4c069977303f24f6ca0d942327c64f2c8fd952b0fb547ee69091fb02f55f4e7358595049a157422a9423271614246fd57a387fa285445a97a30b2a11548554a9b8552326c65883fd153606140fc8f2312d55f2e0fc8c1d1096322c40e8d6523252a6e69695330b5a2d24560831305522a6c02182f5011a00b40018cd5252626822b9cd85120215cabe1c1f92f77127464157b3916a28540bc57ab97522612b8dc22d1aa2300406e8cb507b55cce66e88b5142a514cb9989a1154a38ca5cdce6b17363624600971b10252e6e7358d8b19360ff485580d303f24f6c9e593e30ed60f745cd5793942a5e4c45a83fd142a42acbd1c0d32f3707e4a2957939b123544128848306215e2e66e91b3011a5e0e6588c9b28b614e20b5c07b10255dee7358c9b07fa5deca0d81f902d55dee69683d91a4216b45a481e3195a5ceabb9cc9b07fa034c0fc8b2282d71424069816b19515d6e1ac975b0bb95dae9058270aec74a4c46a51b3805a06c42288d2d2365372e0b683d91a42372c7cd575b805a11441ec91b39a4246cc2d6575380f6514aa81cd092156540aba5d11b12995d0e0fc849d29b6320ab9dd3832066142ab99c3fd03f25cae60e8344ae47220cb65945303f2214ab8dcc1d23255c4e0b69292ae17086c0a557038cd63d4a229c83308a6052ab7dc3c901255bce2828134add70ff48458833079222ca231c50508c64a4ab71c2f5106549ae2f0926aadb707246f656d382360c52b65c4e102622be2b61c0c104455aee08d83eb179a5aca1e9cce107a55ace65894ab29655aae80985dcad47224416a8ec32d370b54431569394f22dc2b45cdd50d655a0e1b2806d016159ee40993db27964fcc9f1876b118959ce66491e30cd552ce1fe8289296559ae08d8560a4172c9490556639a6a2f62b2dcc5d0cd5068e0e8912b0322068ab29c1f9093a51aab25c1f9093a210ab21c01d07323deab1dc965263558ce020831090970ff4658884b017558ae09e81b2ac473124049561baa36034ab05c2891c7557ceaf988012c15584e2ce83b508c2580c504560b90ba0c5453882a92c072a4425555f3abe617f47c5890515222b92afdc1532bf617f4548811b14e157ee08d82a8abe70c1419e8a910bf957ae2aa95e3862a3e2c42e51d38376474a845c5050376008c84555db8aca0522ae9cd51180214546ee493b94424eec49d938aab971fe40054d9b99c2366c2da828aab8725941c455bb9b5a50aaad9ca211a12540ca1dd43b078556ae619826ca91717e4a4555a3879a0c4288dc39b2235566e9c9953b830a00cc526953aab272ba423e54c3964a530a0b1cd8902c5562e41a9182a237141488d54c383da530a8b5c16922d5154e1708552a94720e4a515473a02651caa49c8912925340e4b48d0291f74e6c47d525387b2494a895cb252255476e0e491da9c672d947194ed39a5a3b4aac1c1ed221549ce59a9272aaf7224464954a39b0221b44e294a2a9770e74a5d5573814a01caab5cd410219558e4188234aab7358442955538a12506aa39d4731105552e6a68c04aa0732c4099818508e20f0c0da95030a7150ce0f69432aa8729ec9c9553b88f24e2aa99cbf5134154ae1de830d0b8635ea801c0b900c2400c00c55238a0a))) (q (q (ReplayFast.packedGroup 6 0x273447c923b05312bee4ba8afaa5b70b7428a958b03295a4e3618a550e365a4c2764ceb8006142c48081c909da0824cad88b119d563eec7d8a550e3622c42765c2bb856080436192db2b4570ce6ca82e11a662d240f182dd2b1605222c9cd29195a164c16e88ed136170ae48a83690b1a17c42a08a550e3612444588c4102722dac4e058fb920263eae11cb511625706e42c85090a71704e07883ed18a1702ec118124b5876b0ce01c2d500016feeba58018b5876b0c47a8b1535c6634c0225bf3812a0b2adf5c56524856b0e426800136563b6cd618f8ab54713b4d518b70b7c72c341885bdb909a390ade9c969177a030ad11c31905f2688ade5c92116a22fa22d9cab90b656f0e9e587cab0572164c1550b3917a42ca979c1ed25e5100e076840283472c940d15a8b83da6a2adddcae917e56ece4488d52b7572ba4c815ba392d255aaab9c0692ae5692e16a9a4aa59725a4965598390b2660a0b9c8cd02e5130e0b284c2b3a72394ce95b9b95da590adc9c8911d856e2e06c840d10856e0e3e99a1b0a41510e66a9442b6f737c408287ca9ca706c47295b73853a63ca669cad5087a27547f58cd335456dae6488a10b2b713a4cad5b63b6563b6cd6182b2b6a70364da945eb85b201746f19b4b21753d0e27c837b05d5032e0658f430bd56d6e42c8538b6a71034a115b4bb6563b6c7498a950f156d0e16c857d11b96cee1f088dcb66708641115b2b80ba0b640cc5b2399e63c4c32d5b1ba0a63652d89dae3032a6c4cc6994f2b627138c1625b0b886a53cc16098d3032a6c0e28a8ee2b5f767ac4885af3a9e61584c8d9aeb8a2a20047714d1389c60ba2951cd9505c2065407a887b254568ce2719adb817a6b6c4268c050a72213405e8af11d76344cd195ae39d8611748415adb909a32a2d69cbbb01b95cae26e972a89a76b2c7658a1909a56b2e42680bd09a62bc475d9a333587344c6545abb91221012d59c8cd00122a1414041f383da16a4ac18d2103e56aae4f68280b5171414d455aa394f21acad4dc1b108896a4e6488bbd02956a2e2d49162b50719acd2144cb92c2132ad3dcbb113da4f2ad1dc2d90b4a3124d1d5a7385b268eab11c5a52c450f8e0b683e2b4d73384d31cd2107e545ce8b98938b4b733849118dec880706ec03584032525182e18683bd0c161a6ad29cd690aa5692e26e8175068968ce4269a32b48723341a25a3b80ba34aad19c0bd0331066e0ba819ab45714e46548af1036a688e32d8d10a54734a49515a1b9962686a82dcc011aa208b482d55d3aba62f32d0dc2d907fa65cad05ca9124f6608a299cced142a14ccaa5845d3415684ed098cecb3f72a542e45a13b42667ec12e5a1392ba682e8418314b40732a4cfdc515062967ce21882a1162213ccad18393121a5fcc2ce59eb82ba4feacf1c5b927160b2c6b2852a833723345a6819aaad714c4ab5585b977a616acedcb0d05f21dcace9c8a10d050d4e4f68352b39724b465084ccb38723f46a259639a4a658acddd96b156166ce28283fb16f21112cd5d08b11e23e6acd1c2d9166a49cc1ee8e72b3373cec55e5993869a0be4210598bac063422cc1ca2d0a7165ee0428310b2e7362460084fcb2d70d741565963923a14e2cadcce309b224040584feb82721a8a0f5cba1164a07b428280cb03d6278a7b5cc6917423daa859c5411a0614421c5c2d9166a06629e1c44b27860e2c859957b0ff23fac34559539a1632a2b79d6f306f1572e29c8ca915e2568c68881b9090a2c243295493a9260aa2c29c4b130a6572aca5c44b30e629c2ca1c4b118162412c9dc2e91f163d6c60c5933888a562cacd81d50ada0b742a1592b87fa34242028cf9133260cca9d8a7517da2794179592385aa301274dc40505221414c1988511d3535ce61c82891ae621726cdc3d1111204247a58391183254ac6cd84c4aa570f44be5952aa9f70ba422a846129e653eabb9c4b100422b944828a9129f753ec1615203993632c41fe8a150a72536c90197731aa62a44a05550387fa2664a818554b237634c0ca451387fa101443082e930760b341898cb10a25644e0a89912a4070ff46588c9b2405644e0d6831086a730741a9590b958a1b0ac35d86b0551640e6568b70b1f763ec7a1826cb1f724044948208b1e763ccac585f319d71c6c6ba8ceab1e72e84ac58dc09b47000c6568d851b462dc2c75cd21200551ee1fe947b0309118e23198e38b2a0aa2231c0bb1136158416485ab18aa23c40118ac106260bd423158db82f201eca6d8b229ec705ec5a481e31ec529ae535811b193627740ca945b285607e4735941aa8b70304aa9575399362854441817928b65d4a791c11b04e12a6e08d8c9b19620ff46458a9b0082464c60e8f2328352a6e1fe929305ea27d40c2828906b1514ea29888301821424591545393e22854a29573b9692078c6568d212e755f4e64d8cb115ca5f4c66e8b2b28b62a6abe9c1d31692078c7b189a0af4750ecbe997a2a87750ec5045123ab1617cc0018d7514b6448a979c3031a424bcac69cae91b35632ec0d8f7ab1772244c5d58c399aa46aa7b1cf632b1562ee5c19643196214840c28c8908e209f47bd8a2d0c6562ce08d8cecb157204c3b558a39de6620ac49caed07fa624ac4dcdb319120bd4578814b068a3114552853b2b053d6e7f58f5ab12726744c48db3030a) (ReplayFast.packedGroup 6 0x31345a4804324c6148c048601b9bc22743009d73b1579802e6908ac1061605b481d8b7318854b8e5ce92e2c00732b455e5ffb9a422b0418585d10da67eac55e5ff39cd66e6a979d2f310f17fae4268aaabfc717644d95fdb82da6e8ae35c91b151a0f345a08ba938d540ee560830b34c678cc2188411207614e2a75d4eb04017f4e5448d0b8a7232a45788ebb1a160662ae5ca89151a572afe5d3fb3f8715645e55fbbb846736afd9ca8116a22f72fd5cac1061621346909e330646122420882dd086201cc8e1585b808a616c1ac5f9b9c367e6afd1c04531a62e42fcdd98319056f6e4269bdb1e650c8e5a481e315820c2c6908322bb370ff4d999d9abf2733942c88b7abf170bd4b895f83805a7a8a979d2f3158163ae67698eb06097dee6728882bee747cc64d8a00b9d773ac4c25f6bb0b630e411e9dc314b224246e55f6389627d8c6488c39275627945e185591bf6216410c8bcb23e57d8ef49814aacc71764b315f5b9bb6778a2edc1e30bb64e0ae91cbfb338639ac42e59db898a12c410c91f33dd63aac5d883c9068a2a94ced8b6d120a20d42d49d2283e70d145528b6d351607cc0209be3120938ae5fa8b65173a740c7155f5394b22424dfd5f4b900a2a841c454839152520adf9cca937e614e2fa1c9393b561dacb8d8200b5b71fac23d9adabe77634c3f15f33bbc60df4e615f2b88061eaaf91c56d03622d4af6ddedb1f35490e2b69242be3714140a55e13973a784c0e95f13bb9676ac29c5f0b89e6082aae9c7930f961454ae9878b15e95a4e5d09692b9d73544e755f038b8a032ae79cb9d39e52e8e45e8ba2b4471624d115efb8aca66caf79c96926c57bae4549c4aa1672aa48595ee3909a726af6dc35d0f557b4e1c887ab2ba620d43f15ecbb43605c2dc1c773370605c2339c6730cd6596c59a840d1dd57b0e076850521a57aee1449d0abd6702546545eab920a05ec560817905a6720a1edc3db03a6162c560890d06060feaf51c45122954baee318b0525d60c42f4dc21915557a4e2828b6cae171414b859beabd177a2c7ad8abcbd173e2c55e5e8398323012f3dd8d310c121aea6d816d23960b6459a8e7332c60f24641913b05ea21aaf39cd2d0b5a2b04189839908e20d8c01982f524263b4af35d8d33bd56aee0d883910aca6aec7658404b38716c4ce15e6398aa2d2c585597b91ca65eac55c009183a62aaf2dc3d319661052f29c549160a037468d95a284870bd41219462bc9721049d993ab11ea062c508596b85ba14542a4996b18aa2d240f190eb0559724e20a88411a8665ac2a49c9307360cc494182acbc7723c40358ac106262df49b192cb0a0a78eaf21c00917f578ee51886a2bc672d240f1944b270578ae20680d912d5788e6948c54bc3721646728b84bc27102c4785cf392d206ec0359cf2ab8723a4ae151338a9231141cd9bbaa4375d2c15643838706486c8995e0ba756518c00485591996168c4625e038ada47ac2225463a7562ad4a315dfb9a82052aef9c51d19da0f64170884d1a662d240f18e230a7232a457883cd05ba470c208928b27060c441825debb4261472859c0ad2165778e056987a870702b41c15ddb815a3192ee9c0ad18e9772e05683dcb64732346729b22881725a42055dc3951218caeddca19213576ce4748994bb5728645788938abc76bacaf156739f5603040528ca8aae755cc62e9672aac76bac58a568b8e265a2a379c5e10de61664ab15a039886680aed1c7cb08626cea129cb9d12d2043462283130a7631841295d13911216c447e9d131d066cac6a25d9baf86586a42ddb93028a216cb05947b1152332aec9c88902120b12ec5c0b3110633947bd8471062962ae9ed98aa80a70da44ba805315f5760ee8d8314baf7746c42e5d7385aa6bac42e5b33814a6cca871d39b04ba2bc460d56239a723b0a805c40d01b234e476190cb1c366f0e9ed9bc292c7258c4c496232015732e4b18989183a024ce6593f2ae5705945e689e12cb60d14b95809300e64f6c1f2899d012a07c40708d6121c6125431d5d6b9a723b0c1545a839a721384ab98ddb3505758e03e8b6d1e86462aeadcaf13ab6084412e5d5b9a723012e99c22d273625044c69d328887200442e5d53baa61e4c3e588010885754e4b1898915e2307404985712796752e052825cba87258c5788bc505b20f6c65a8b091a9633eac55d3cb315532ce6708cb2ba776e4c18a5d339ab212ea129c0ed04a6340ae95daeb03496aae60e9aaab65725840189b2aa5c705b49714e1b814a386ae25d3cb34f6712ab6dc9152db5748e0b6850522c5746e4008caaa4672e749199292ba2769ec6ed5d0b99fa09847bd5d0388a62d6420144538a0a06ec2295cfb89ba608ae79cbd91ad2340ae75c9111a8636aae71dafb05c5736e4268632b4a7412c58a418b83a6062cde98bbd0352694ae09c5f938256fee0b68d2137f5734e454842d0f95732e2069c4ab987137433588c4a887510c4c15cbb966a6f6ae59c8930b592cee5428b3ab9572e4418683bd1309728e5c8830d077a05c446693a302e622ec30587c2b93728b40348bb2b92715b4929529b833a4a6ae45c2e916ca0522e41d18b07924faae3dc2a1012171ce699855b235571ae68884850401718e9c582cb04f5716e0d884ecb8a716ec92d5c4b8ae2024ae21c58d25b632a2e1dc5653096)) (q (ReplayFast.packedGroup 4 0x71eb079dfe3056a78eb075cd2d3b6671cc0e4968ac1c735d41365f5b9cd62bc4ad19e2b3eb5836e4d0960316d95b8eb718a5c80a707ac1bc580bab160b74361825d3016014b069c4310082295402992930d86122c27a60cb964a5fcc69198c2c18726441b69bab14ea008c14d8a5cc0e7634d0398304c17713142558cecc1673374b01848cc15730647c560a38552580c18a609bb1a61313049cce10919822edf584531131630e4ca8a5114d206ec02198c317b1812f0258b44afd75fac4ca6083b1a62ac303dcc5d3b75734e1e68c5d3226734cedd606bc0d62803039ceb309562413035c0bd109a342afa9c905098a7d4c5b66063b7f621e2531ca6316622bc442c929b1a217a0e26e9e82c0b7017418a6053843230ab025d523352571ae56a86b2bbf714c4efd5f5bbeb60a03015ca8d1cd614e4d158af14056568a73dc5051cf6560aa75ca8d1406246c5a083cd010a53ace35867ac08771ac046603b811a262c501891b16820f3404294eb0cf5572eae589e8c06734f4f1d9fe28bb70b646588a7108fa698c63985daa5374a6cce9865b35a7027418c84d087e70b6405289611a2210c41f9890d35a580ae94585251a2163ae2c6895d079a7ecc1d58b050595498e55e8ce124c640ccc7560238a2a0c14670811b155609742bd858d12ba) (q (ReplayFast.packedGroup 3 0x21830bdc285307633330b9ddeb060a134d091616b9b4a10344f06163a62621830add3130919854efd9856d1245852e0ac98d319b9850e59e98d323160d641e4811338362bc45bd613b9cd67bab099cd81193a0272b9dd0fb1af25cec138612b97522fea2d9c5b30cf5848ec698abcb8e7788c5a48cad06720aac0f18d291a5a158ce39848b1202072444aa0e32d25840e98988d49c570e940bc8a011c562db308dc51542364c4c55588d54206044b08dce6305094cae00a89352655844e98981793a060ab3085cf2b1692010c56083031556044c040a1038b1a25741e683fb121a0eaab79cd2d117a31a4b7960fb92ea) (ReplayFast.packedGroup 0 0x10c1cdd94106)))))
set_option maxRecDepth 524288 in
private def commonOut : List (Nat × Nat) := [(369,0x1cc0c105e02e016e0b2),(2889,0xa401bc0d005a027011808402e),(3765,0x1f20e706c030016a040),(401,0x2f206e034019c07c037),(3877,0x6b030417a0ae03c81840ac035),(3029,0x6982e016e0a6),(1749,0x7302c414e086),(1593,0xde06b834808e017),(1557,16175055055),(4073,0x7303601ae09f),(3337,16711843942),(3949,0x2f009204302100f2035),(3721,0x1f20f407383601ae0d5069027410a037),(1301,0xdf06b830008001e),(2829,0x1fa0f407383701820a2),(4065,0x1f00f107303341600af),(1173,0x9481e40e8068),(1369,0x1f80f1073835c0f801e),(1961,0x1fa0e106c03541a40c4),(1713,0xd806b835418c096),(3733,0x7c839c1ac056),(2301,0x9c03381780ae03c01b80d406401c),(1681,0x5c02dc04e017),(3445,16712081639),(1805,15503990991),(1117,0x1e80bc05c02d4164085),(1905,0x7c83b81d00e7),(1393,0x17c0b201f40e806803280c405a024),(1877,0x1e80d806a834819a094),(1489,0x1b40c805a027013008402c),(1049,0x3420680328110078035),(3905,0xf907803981b00d5),(721,2007278),(1269,0x16606b83000f8068032810006e01e),(3477,0x1f20e706b835419e09f),(1453,0x3d01b80d706a831016a09d),(1149,0x16a0ae056028813e09d),(333,0x1640328188088035),(497,0xe805701b80d4048014),(825,0x70835c18a084),(1953,0x8c819408c044),(437,0xf905e02dc16a085),(3705,0x34207d036010406a014),(1009,0xe60490218108066),(89,0x7e83e41d80dc),(2757,0x166037019c0ca057),(2821,0xfd076035418209d),(3825,0x9c04b8254108035),(2925,0x156030816c0ae016),(3365,0x1f20e106a834818809d),(2109,3407907),(3241,0x73037818e086),(4089,0xfd07883841ba09f),(1721,0xfd07c83801aa0c005b81800ae01c),(3645,0x15602f015c08c01f),(217,0x3f41e80dc05e02c415c0a2),(285,0x1fa0ea05e82d415c0a2),(2409,0xfd076038418209d),(961,80273342496835),(4225,0xf107383840c801e),(2405,0x17c03e81b0076035),(321,3514711),(429,2531609),(3893,0x6a01e00ae037),(4137,16174997711),(645,0x33a06803381780ae026),(3317,0x1e20c105b82cc1620a2),(2385,0x3f01cc0d105a01e40ae034),(909,0x31206a02d0138098042),(2321,0x6300d406102f815c098042),(893,0x30a06a01d00b8058022),(3461,0x7c83c41b20d606082e4168034),(4277,0x7883bc1d20e106f03601aa0cd),(221,3416373),(4005,0x13403a00d4048013),(1589,0x7a03c41d40c105e02e016a0a2),(2569,0xfc06d033819807c),(1689,0xbc01e40e8067),(3673,0xbc03f00f2068),(3357,0xf906b835414a085),(3005,0x3f41e20e606a830414409f03c815c06e035),(4113,0x1e20e706a02d80f2057),(249,0x1e80e006e03601ae0d5069029810e067030011806a014),(3481,0x7e839c1ae0cf),(2469,0x62025006803300d8048006),(2425,0x17906a019c06e035),(3453,0x3c41820bc05c02dc1660a2),(1333,0x1fa0f106a819806801e),(4181,0xf907803981c20d5),(1865,0xf906f035c1aa096),(2421,0x3d01dc0e7071037c1ae0d205b82c81580a2),(469,0x156077039c1c40b705902980bc057),(25,0x7e83b01b80bc),(3213,0xe605a015c06e034),(1585,0xf405e02e016a0a3),(213,0x7e835416a09d),(313,0x332042011004800c004),(2981,0x137033819406e035),(1533,0x1e80d806a8348128084),(4081,0x2f807d03a0170076035),(2669,2072783),(3421,0x7e83841ae069),(4173,0xe607001800ae037),(3373,0x18c0ab01a80c20570290130084037),(3789,0x3f41e00e706b83541820a2),(925,3514649),(561,0x3f41e00dc06a82f40f2040),(2485,12349530275),(2717,0x3f41e80f106e030415c0a2),(1053,0x4d00e806a02100f006a02e0160088028006),(633,16779059359),(4281,0xf9070835016c078),(3941,0x6b835414607c),(1773,0x1e80dc06c03541a4085),(3409,0x290144034019008c004),(1233,0x1e80dc06a834812808d),(2193,0x18c0b305580d006703281880ae052),(325,0x1fa0f907883541820b5),(613,0x1ce0e106c035c1a40cf),(3505,0x7c83781ae0d5),(1209,19865075747),(145,3514721),(2585,0x2c8074036019c0ca024),(1261,22012534851),(2541,0x6d0338198087),(2381,0xe606f03681b20ce06382e813e09c),(1501,15973769438),(2769,0x7d82dc14c096),(41,58830784872501),(3701,0x3c41820bc05c02dc164086),(929,3252519),(3749,16779108559),(3525,0x1f00e106e835419c078),(265,3432829),(1321,0xf206c034019c0ca024),(4253,0x3c41b40d806a827c13a085),(2117,0x6841fa0dc034019406a014),(105,0x7e83d01b80bc),(4165,0x6e03601aa06803280f006a030),(789,0x7382e016e0af),(2549,0x3d01b40d806a834819c094),(3869,0x5e42d807d03a0174076035),(581,0x6740dc068033815c08c016),(3349,0x1e20e606f035c12c086),(2657,0x6c033819406e035),(1469,0xfc07a03801b40d806a8348138094),(969,0x71824810c084),(2893,0x1fa0f907803841aa094),(3565,0x1cc0e106c035c1a40ce),(1941,3080313),(2877,0x3d01b80da06a8338198094),(3037,0x1fa0f006e83681aa0ce),(405,0x17c0b201f40e806803281700a204d),(4009,0x1cc0e005b02780c0035),(1973,0x16603c81ac0ce046),(2993,0x26809e01e00d406401e),(2001,0x55826c05e02b80f806e016),(2845,0x9404980d006601b00d400c005),(1013,0xe00490218108060),(201,20737630324),(3073,0x3f41e80f107083701b00d5068833816809c),(3509,0xd604e015806a015),(2601,0xfd07883801aa0cc06002d00c8057),(2369,0xbc01e40d0065),(3149,0x7e83d01d80e106e03601aa06703280d4048014),(345,0x7c83a01ae0d5),(2521,0xfd06082f415c0a2),(1029,0xea06d0338198093),(1705,0x1fa0f407883041700a2),(1901,0xf906f035c1aa087),(5,0xbc05c02d4148094),(517,0x34207d02e00f006a014),(2497,0x2cc06e034019c08c037),(1977,0x55826c05e02b80dc04c016),(2465,0x1e20de06082f414409d),(245,0x6b033819408c035),(3925,0xf807a03801b40d606a834819c0b603c81940c0057),(4001,0x3d01dc0e706c03581aa0c404a024810c084),(2853,0x1fa0f806e835419c078),(53,3416445),(3781,0x1fa0f906e035c1a80ce),(2685,0x1fa0f407303801ac0b403c010006c034),(3345,0x1cc0de06b833816e093),(3613,0xb204a01dc0e706301d00ca005),(1297,0x17906802c00e806e0340194086026),(121,0x33a07a03a01880a4032),(3981,0x13403280f006a014),(1701,0xfa074837818e086),(2505,0xfd05e82b814409d),(3573,0x94019406a030),(1201,0x3d01b80d806a82e016a085),(3589,0x3f01f20f406c02dc0f8040),(1697,0xf107383041620a2),(1821,0xfd076037018209d),(997,0x78024810c084),(2021,0x3e41e80e106b82d816a023),(3105,0x2c807403401940c4005),(2197,0x26806501a80c8028005),(2081,0x7c835c170023),(3109,0x16403a01940c4005),(1633,0x2c807d03401940c404d),(2973,0x2f20e605b01e40c8057),(2121,16108069005),(3017,0x7e83c41aa0c104f01840ae036),(3237,0x7c83c01d00b5034019c0ae046),(4213,0x8c01e40d4067032015c09c04c022810806a016),(3641,0xf206702b810806a016),(1205,0xda0670330180040),(1517,0x148034019408c005),(1597,0xd505a825410c01c),(2773,0x1fa0f907a03c41820b5),(1653,0xce85982ac14803501a00ce06102f015c08c042),(2653,0x5702900dc064007),(2365,0x7a82e016e0a6),(4197,0x5c02dc0ce06502b80f006a014),(3809,0xf106b82b014409f),(3829,14228062310),(1189,0x2cc068033818808c037),(3389,0xdd06a833813a085),(2153,0xe8067032811006e024),(2493,0x148034015c088007),(3581,0x6703280dc06a016),(2809,0x1f20f40738180080036),(2609,0x7883b01a00c105e82e414409d),(2941,0xdc06c0354188015),(2017,0x2e016e0b203381940bc057),(3257,0x7d03d01a40a3),(841,11544076420),(881,0x312042011004800c004),(297,0x3e81b00d006502080d4064024),(1629,0x7e83d01e20ea06082e016a0a2),(3161,0x7e83c41a8066),(2781,0x3f41e20e106e02d414409f),(361,3547417),(2785,0x13403a00d4064005),(229,0xfd078833417809d),(153,0x7e83d01d80bc),(117,0x7e83701820b5),(2281,0x34206c034019406a014),(2797,12080455732),(3269,0x1c20d506082dc146078),(2661,0xf107483041620a2),(165,0x13401e00d4048014),(2217,0xab015c08c013),(2957,0xee073837c1ac0a3),(1325,0x2cc06803381880be04f),(1937,0x7e83c40cc064),(1237,0x17c03e81d00d605c),(1177,16980304031),(4157,0x1f60dc06a834419a094),(2917,0xe006f835819a09e),(329,0x25006803280d4060026),(1769,0x1ce0de06b834813e087),(1737,0x2ac06a02f01680ae04e0260108044004),(3677,0xe106b83541a4087),(3993,0x3f01f20e006d03541a40cc04e025c108035),(877,0x32a042011004800c004),(3013,0x3f41e20e606a83000f206102b810006e035),(2345,0x12803c819c06e030),(1657,0x6d83601ae0c6),(2049,0x1e40dc06803380dc04c016),(3153,0x1fa0fb07083601aa0d1),(341,3514697),(1661,0xf907703a01ce0e2),(1765,0x7903380dc06a016),(2361,0xfd070835c1aa085),(3933,0x7e837419c09d),(3145,0x3f41c20d806a82e416a095),(2245,0x8c015c06e014),(3465,0x3e41e20d806082d00ae034),(2357,0x15602f015c06e013),(553,0xd083701b00d50340194078035),(1837,991299),(1337,0xfc06f835c0f801e),(3917,0x78839c1ae0cf),(1781,0x3d018a0bc05c02d4128086),(3093,0x78839c1c20db),(1609,0x7e83d019a0bc),(2529,0x1fa0f905c02dc16a0a2),(1005,0xb60490218108036),(873,0x26c05702080dc04c01f),(2337,0x12805881a00ca035),(3429,0x7c83a41c20d7),(2677,0x1bc0d706902e016e09f),(185,0xd505e02e016a093),(869,0x26807901b80d4048014),(4201,0xc402cc12e06803381940c205702300f006a02e),(2513,0xc105e82d415c0a2),(773,0x6082dc16a087),(2273,0xe106b834818c096),(3385,0xf906b8354188094),(1753,0xfd07603841aa0bc),(3661,0xe106f8358198056),(1109,0x7e01f00f2069),(2461,0xb403e018006801e),(1409,0x628294124086),(3997,0x1cc09204302100ae037),(945,0xcf051024810c084),(2473,0x13402080d405a014),(3665,0x3f01aa0c105a82b80f8036),(1621,0x7c83a01820b5),(137,16779190503),(3369,0xbc03f01e0079),(1637,15906414724),(3637,0x144032013008a025),(2841,0x5b829812c033),(4037,0x13405e819406e035),(3873,0x1e80d806a8250126084),(3141,0x7e83d01e20e106e03601aa0bc),(189,25233924197),(865,0xb701bc09c02e),(4133,0x2680fc07c01e006a01d),(3205,0xca01bc09c02e),(1989,0x7c83a01c20d5),(4053,0x5e41c20d7034019c07c037),(965,0xc7051024810c084),(3053,0xfd07883701aa09f),(2553,0x6d03381980c5),(349,0x7c839c18e0a7),(2265,0x1e40ce06102b80dc06a01f),(2649,0x1fa0fa06a82b814409d),(3485,0x1ce0d806b834812c087),(981,80273342496868),(1541,0xfd07c82dc16a0a2),(3857,25233924199),(3717,0xfd06e835019c09d),(521,0xd505b827c13a093),(1121,0x7c835c1aa0b8),(2593,0x15609b015c06e007),(205,0xe106b835416a09d),(697,0x16407a03701aa09403401940a6024),(2777,0xfd07c03c40f0034),(1281,0x1bc0d7069031816e09f),(3545,0x1fa0f907883041700a2),(1285,0x128034019404c005),(3629,0xa401e40a0046),(2129,0x7c835c168023),(3669,0x1f80c105a82980f8036),(777,0x1fa0f907083541a4094),(97,0x26807401e00d406401d),(149,0x7e83e41b00b8),(2189,0x1a9033819406e035),(4189,0xf907302e00cc060),(2177,25234669689),(4209,0x5980de068033818808c02f),(3057,0x3f41f20f407803701820b7),(1105,98964167532596),(3713,0xd083601aa07d0340194078035),(833,0x73035818e086),(3817,0x7c0300172035),(2377,0x13403280f006a032),(861,0x28c06602b013808e006),(1309,0x2cc068033818802e007),(845,0x6082dc16a096),(2965,0x1f20f4078039c1c20de06e03601aa0ce05c82d410e084),(161,0x26807401b80d4048014),(357,0x7d82b81580a2),(2325,0x13602b80f806e035),(3405,0x9401e4060024),(4141,0x7c83c01b20d7),(2293,0x6b015806a025),(2885,0x3501900b404e0260114084004),(2733,0x3f41f40f407803b41b80d1),(1797,0x16403c8194086035),(2617,0x7e833013e060),(2977,0x7e83c01ba0d5),(1345,0x1ae0b605a81f0080036),(2009,0x9b01a80ae04201d00dc06402e0160088024004),(3001,0xfd07a03981c00d603c0180080036),(4129,0x7383781ae0c005c02dc08001e),(3293,0x7c03580d2056),(2085,25233956985),(2673,0x68018009002c014),(2985,0x7e83e01e20e006a83000ae040),(2257,0x7e83c41c20d505e82d00f2035),(2681,0xf906082e406c034),(1025,0x9c049021810801c),(3125,0x1fa0f007083540f2040),(3541,0xa4019c0ae044),(173,16980549684),(2581,0x1fa0f106f037016a0a2),(3761,0x3801ac060023011006e014),(2477,0x7e81900c001e),(1733,0x7e835418209d),(665,0xf907003500cc057),(3865,0x2f20de034019c08c037),(3261,0x6382dc164087),(1565,0x5980ce06501b80c805e024),(37,2810185),(277,3252483),(1845,16174932127),(717,0x3c41d40c105e82d41620a2),(2753,0x1640338194088035),(2353,0x19d07303581a80b603c81a006e026),(257,0x7e83841aa0bc),(1513,0xf107703041620a2),(3449,0x1f20c105c82d00ae034),(1169,0x7903a01a0060026),(3885,0x6b02d813c017),(2277,0xfd070835c1aa0c4),(473,15973703839),(1101,12080586869),(61,0x7e836c1b00d5),(93,0x7e83b01b80d5),(441,0x1e80b805a82c815a094),(1293,0x5f00fa074032817006202d),(1569,0x6f835c1a801e),(1981,0x6d035019c0cc),(1001,0xd60490218108056),(2389,0x26807401e00ec06a024),(3845,0x7883701aa0d006082f41720a204e8250126084),(1405,0x14803401840ae04f),(2761,16108011625),(3569,0xd705b82c814c087),(57,15973728467),(1509,0x1f00f1077039819a0b0),(413,0x1d40c105e82d415c0a2),(4029,16980336855),(1693,0x1fa0e106c0354188094),(917,0x33006a02d0138098042),(729,0x3f01cc0c005e829c138086),(1949,16980386007),(2289,0xe106d0344122085),(2737,0x7e03e41ce07c),(3397,0xce06502200d4064014),(2125,0x1f60f406e0354188094),(509,0x94019406a026),(1881,0x6002e416c035),(3193,0x166073019c0ca05a02b8138098042),(1241,0x2f807d03a017007803b),(601,0x6b027812e085),(3425,0xfc07c83840f8037),(1993,0x1f20d505b82d414809d),(45,0x6702f015c06e016),(1057,0xf806d0338198078),(977,0xdb051024810c084),(2185,0xca859825206703280dc06a022),(609,0xf9070835c1820b5),(1217,0x13602b80dc064007),(3329,0x73835c1a801e),(3305,0x73036418e097),(4125,0x1cc0de06b83481800b805b810006c01e),(1969,0xfd03c819c0ca057),(1157,0xd705a827c13a093),(889,0x67423405f02b80fc07403200e0058028013),(1549,0x7d83d01b00d506902f016a094),(4257,0x8c03f01e80f107003601aa0b604f82700ae01c),(1425,0x6d0338198064),(1573,0x1f20f406e035c1aa094),(3361,0x1b80d806a83481880b5),(2213,0x33a05e02b80dc04c016),(3985,97314900181028),(2589,0x1fa0f107003540c0034),(1545,0xea06d03381980c5),(3957,0x1b40d806a833813a085),(3353,0xf9070835c168034),(3101,0x16603381940ae037),(941,3318085),(1673,0x7a82d00f0034),(2313,0x6a027006a015),(2261,0x156033815c0a4016),(2045,16643850275),(2113,0x7c83c41ce0e2),(3633,0x3d01c40d205b82b81580a2),(537,0x1f80c005e82d015809b),(3277,0x7e83841a8056),(2133,0xfd078830417a0a2),(3033,0x7c03640c2057),(2501,0x5d02b81580a2),(1833,8120746052),(1041,0xea06d0338198087),(4077,0x13403e80dc06a02d),(2173,15436030057),(1717,0x7c82dc16a087),(1341,16980517039),(3621,0x3681b00d50670274128085),(2249,0xfd07a03881a40b2),(3009,0x1fa0f106a830013e040),(1221,0x1ae0c004b810006c01e),(3953,0x70837c198056),(2509,0xbd05a82b814409d),(2061,0xfd07082d8082023),(4149,0xf9073035c1a8060),(2237,0x2cc06e034019c0c4057),(1389,0xdf06b82d806c01e),(2161,0xf407703601aa0b5057028813a094),(4221,0x15602f015c09e01f),(4097,0x6b03500ce047),(3209,0xe705b82c813e087),(3793,0x78039c1b00d70690248108017),(3513,0xb3019c0ca05a02b8138098042),(1709,0x1e80b805a82c8128084),(2181,0x2c80680338194088035),(1853,0xce06502200f006a014),(3833,0x7c03c41cc0e106b835012c07d),(1841,15973752991),(4041,0x1f80f4070037c1ae0d5069027012e094),(1317,3088741),(69,0x15602f015c066016),(425,0x6d835413e09d),(3921,0x33a05e02b80dc04c01f),(3801,0x8c00d402c005),(2813,0x3f41f20e807381e0080036),(3725,0xf9078839c1820b5),(4105,0x2f20d606a01a00ce037),(3553,0xf006d0338198092),(3321,0x7c83841a80b703381940ae017),(4049,0xfc07302d80f8057),(1761,0x15602b814808c037),(1421,0xe705b82c815e096),(3709,0xf906c03541820b7),(2429,0x8c015c028007),(2041,8121032739),(3045,0x3f41e20d5060027c0ae035),(801,0x1cc0b604f01980ae017),(1161,0x9b00f806e013),(1457,0xde06b834812c047),(4021,0x13407883801ae0c105e82880fa079033818006e035),(4261,0xe606002d80ae040),(1429,0x7d03c41ce0de),(4101,0x5e41ae0d4034019c06e035),(2705,0x7c01e006a025),(821,13691822212),(1829,0xfd07d035418209d),(1361,0x1fa0dc05e02d4148094),(1601,0x78036819c0cc),(3777,0xf907383501820b5),(1061,0x7e83701aa0ad),(2417,0x6c40fa07402080f806e035),(237,0x7e837017806d),(2577,0xda0670330168034),(1917,0x7c836016e0b5),(1129,15906152580),(4109,0xf106a034419a010),(465,2433305),(2533,0x6d0338198085),(3757,0x1f20e706c034c18e0b5),(949,0xd3051024810c084),(4289,0xf8073035816c078),(2349,0xe605c02dc1640ae),(1521,0x1d00d0067032811006e024),(1133,0xfd06e02f01700b5),(289,0x5f01e20d006082f41720a204e81f40f4074),(533,0x35017c0b4056027013008401e),(3689,0x1f60f007383701aa0d106682dc13e09d),(2457,0xfd06e03041700b5),(1021,0x920480218108010),(1081,14228070517),(3853,15973703895),(4025,0x1fa0f1070036819c060),(2065,0x13602b80dc064026),(1809,16175079631),(3313,0x74839c17a0b805b82c415c0a2),(445,3481929),(4045,0x78039c1c20cc),(1461,15973728379),(1577,0x1e20ea06082e81620a2),(1437,0x1f80d505a825410c07c),(3961,0x13403e80ec06a024),(2953,0x13403280f006e035),(3157,0x6a834c19c0cc),(1289,0x5f00fa074036017006202d),(2901,0xfd070827003c01c),(785,0xfc05e82d015e09c),(2489,0x13401a80b403a014),(1141,0x31a04201b808802e004),(4217,0x6602f817903e81d0076035),(2077,0x5e41bc0d7034019c06e035),(745,0xe106c035c1a4096),(1153,0x9401a0060023),(2101,16643948579),(501,0x78027006a015),(1485,0xfd07a03c41b00d5066030416809f),(705,0x7803580ce047),(2837,0x7e83d01b80c105e02c4144091),(1677,14966907031),(453,0xe106f035c1aa0c6),(1077,0xfd07803841ae0d503c81a006e035),(565,0x59026806c034019406a014),(3381,0x136033815c06e035),(301,0xf905b82d4148094),(3773,0x1f20e7070030416a060),(1613,0x7e83c41aa0cd),(1349,0x5900e8068032817409a024),(4169,0xe605b01980ae017),(269,2531625),(1617,0x3541700b505902b814409d),(2961,0x1fa0f006a82780c2057),(1813,0x3801ac07d03c8180082035),(1669,0x7303781b00d7),(2209,0x1fa0f906c03541a40c005c82d40c0040),(1893,0xf907a03a01c20d7),(957,80273342496875),(2137,0x17c06001f40d6035),(393,3547445),(1777,0x1f20dc06c03541a4085),(765,0x3f41d40bd05c02dc16a0a2),(4241,0x6b03500ce037),(1449,0x7903a01a0060024),(2413,0x5981e20ef05a01940ae034),(737,0xfd05c02dc1640af),(3221,0x1fa0f807883981c20dc06a81e00d006702b8118080035),(2057,16980385951),(933,3252549),(513,0x34207d0328170078035),(593,0xf907a03841aa0b8),(2297,0xe006d0338198060),(2689,0xfd07c03540f0040),(3945,0xa30490218108069),(2517,0xc105e82b814409d),(1869,0xfd07c03841aa09003c01a0082035),(549,0x7c83a016e0b5),(849,0x16c036819009802c),(2341,235),(337,0xf107703a01a00ad),(629,0x1d40c105e82b814409d),(2629,0x1f00e106f833013e078),(113,0x7e83701780b5),(2989,0xe604f02700f2074030815c06e01c),(793,0x7883781580a2),(1085,0xe605a015c08e034),(1329,0xe606f03641ae0ce056827c138096),(3117,0x9a03f01cc09c03c819806e035),(3201,0x148034019c0ae044),(649,0x7e83e01cc0d505a01e00ae037),(1477,0x7e83c41ae0cf),(3653,0x7c02d00ea034),(3897,0x1fa0f1070835019a0c103c81a006e035),(389,3547447),(2441,0x78839c1c209f),(2713,0x6001e40d2040),(525,2941225),(1165,0xd705c02dc16409f),(1017,0xb40490218108034),(2253,0xfd078837016a0ad),(713,0x2cc079033817c0ae02f),(2625,0x7c035416e09f04e825c12a078),(905,0x30a06a02d0138098042),(3245,0x5982ac068033815c0a204f),(2013,0x7803bc1cc08f),(2645,16980435119),(493,0x77039c1ac0ce04301e40ca035),(2401,0x2f807d03a01b00be05b),(3561,0x13403e80d406401d),(385,3547433),(109,3219787),(3297,0x5b027812e085),(589,0x26c0f907a038416a04001b80c804c023),(3913,0x70018006a025),(2285,0xab016c0ae01f),(661,0x1f40e907382e016e0b2),(1561,2941239),(253,0x32806a01d00b8058022),(3065,0x67032815c06a026),(1985,0x3c416a0b1051027c13a091),(2597,1818735),(1373,0xfc06b81f00cc01e),(1465,0x13601b80c804c01f),(2801,0x7c83a01ce060),(2701,0xfd073830417a0a2),(4117,0x1e20e606f035c16e09f),(2745,0x3c01ce0e106d034c1a20c5),(4093,0xbc83841a8068033810406e01f),(481,2072814),(2729,0x1cc0df067033013e066),(4061,0xf807883981c20d706803341600a2),(2921,16980435156),(897,0x31206a01d00b8058022),(1553,0x7a03a81b40d806a834819c094),(2861,14027366532),(241,3383655),(1089,2072798),(853,0x24c06601b00b804e006),(3617,0x5981e20b4032817c0ae034),(461,3481897),(3517,0xf005a827412a086),(677,0xe705c02dc1640af),(1473,0x7e83c41c20cf),(373,0xa4019408c044),(973,0xcd051024810c084),(3457,0x7c83c41d00e7),(65,0xda05e8278136092),(3737,0x39c1c40c605e82d413a087),(101,0xb705980f2068033819409c046),(3549,0x94019c06e024),(1097,16912425077),(3681,0x3e41b80d50690330128084),(4185,0x3e41cc0e106a8198080036),(1125,0x6a033810807402c0138088024004),(193,0x33206a01d00b8058022),(3585,0xfc07c83841b207c),(3089,0xf907a03601820b7),(485,0x1f20d605c8158080036),(3173,0xfd070835019c0cc),(2949,0x6501e00d4060014),(3497,0x1c20dd06a8338168034),(3165,0xfd07c83c41c20d4),(2433,0x2ac06702b814802c007),(2145,0x79036019c0ca024),(1265,0x2c807403581a00ca024),(1397,0x1b80d706a82d413a045),(2869,0x7e839c168034),(3181,0x3f41f00e006b0354198064),(2165,0x166037019c0ca037),(1441,0x8c81a0060024),(2269,0x1e40ca05e02b80dc04c016),(3697,0x3c41cc0c105e02e016e0a2),(2093,0x74039c1ac0a3),(2665,0xfd06082f40cc01c),(305,0x13601f00dc06a026),(261,0x9e049021810801e),(685,3088727),(857,0x144032013008a004),(1433,0x1280340194060005),(557,0x1e80d806b8354188094),(689,0xf207403381780ae016),(2929,0x3420bd0340110086035),(3493,0x3e41bc0d706a828812a084),(4033,0x33a06102b80dc04c01f),(733,0xef05c02dc1640af),(3657,0x3c41ac0c105b02c40f2056),(989,0xc00490218108040),(1445,3088713),(2225,0x3401940c404401a80c8048014),(3593,0x1f40e106d834813e09d),(1493,0x1e20de06082dc16a0a2),(3805,0xfb06e0354188094),(141,16980517095),(2765,0x3f41e80f106e02b814409d),(1801,8121024579),(621,0x1820bd05a82b814407c),(1145,0x2cc06e034019c0ca037),(293,0x26807401e00dc06a024),(3521,0x18a09204302100f8056),(2881,0xab01780ae043),(1849,0x1fa0e106c03541a4094),(1665,0x2f807d03d01b0082035),(417,0x1d40bd05a82b814409d),(85,0x26c05701f00dc06a01f),(3969,0x5b82cc079033819409c046),(4233,0xd083e01e20e706b035413e07d0340158078035),(2397,0x2cc07903381940ae007),(2205,0x7e833418a0bc),(209,0x59026806803280d4028005),(2897,0x1fa0f907383841aa094),(3177,6912925751),(4193,56630687850549),(3861,0x1c20dd06a8338180040),(3273,0x6b82e016e093),(1885,0xfb06f03601ae087),(1525,0xd506082dc16a09d),(2069,0xd481a004c024),(3377,0x13603380dc06a016),(1817,0x790338194088035),(397,0x31806a01d00b8058022),(2037,0x16c036819008a02c),(2157,0x5f02c807d034019406202d),(1785,1491011),(753,3547457),(1745,0x2ac14807a03701b00d5034019c0bc057),(1,0x15603381780ae052),(3025,0x7e83c41c00d506081e40ae034),(3309,0xf407303801be0da06c035c1aa0d204e825c0c0035),(4265,0xf1077038419a0ad03c81d00d0026),(353,0xf907403801ac0b8),(2613,0xda067033013801c),(1641,59928820097061),(805,1351821),(3433,0x6f036817409f04e025811c087),(2329,0x59026807d0328110082035),(3769,0xf907383641aa060),(2333,0xee073838818c027),(1945,0x3981bc0d806b834819c086),(3097,0x6841fa0e106a81a00ca035),(817,15705358563),(2637,0x3e019c0cc04f8274136078),(937,3318043),(3341,0x7e835c1aa0a3),(1181,0x1fa0dc05a82b81580a2),(3197,0x1660a401a80d0067030817c0b4057029813808c042),(1929,0xde06d83601ae087),(901,0x32206a01d00b8058022),(3881,0xfb07703881be0d605b82bc0cc056),(3333,0xf906c030416e0a6),(577,0x6b028c13c097),(2709,0x7e83c41aa0b4030815c082035),(1193,0x3d01b80d806a834816a09d),(1385,0x1e80dc06b8354188094),(3265,1843419),(377,0x2cc14807883a016006803381940ae046),(33,3383639),(3537,0x13403e80d406402d),(1789,16175055023),(2793,0xe8073824810c084),(3889,0x790340184088011),(1197,0x1fa0fa07a03b419a0bc),(1757,0x1b00d706a831816e087),(133,2941271),(1957,0x7e83e41d00b8),(197,0x7d03c818406a01d),(1505,16779190447),(1741,0x1fa0f907303801aa0b402b810406e035),(4153,0x3e41800b603381800ae035),(657,0xee073838808e027),(749,0x67426c0fd07803981bc0d706a82d80d0035),(3785,0x1f20f406c0300168037),(4145,0xd403380dc06a016),(4205,0x1f20d505b81900c0040),(3129,0x68033815c08c037),(529,0xe106f035c1aa096),(3169,0x1d00ce05701e00d402c014),(1065,0x1fa0fa07a03c01b80cc),(3469,0x2f00fc05a01e40d0034),(2693,0x7001e40d2060),(4017,0x4d01f00f107303801ae0c105e8180078035),(1997,0xbc01e40d0035),(457,0x7c82dc16a096),(2969,0x3f41cc0d806a830013c079030815c080035),(4085,0x78839c1c20d7),(21,0x6282b012008d),(81,0x1fa0ec06e03601aa094),(1113,0x1e80dc06a8348128045),(1253,0x35010007403101700b0044010),(49,3383607),(4057,0x1e20ee07083341600ad),(2573,0xe606d0338198066),(3233,0x1fa0f907002d40c0036),(681,0x7d03d01e40b803c),(2749,0x7e83e419a0bc),(309,0x1fa0ea05e82b814409d),(3685,0x3841b80d806a833816a085),(545,0xf9074839c1c0060),(1909,0xe106e03601ae0d0),(1581,0xf106082f01700ad),(2005,0xf006e835419c09d),(3501,1818843),(1913,0xfd06c03541a20cd),(1229,0x35010007e03d01700b004401e),(709,0x77039c18c0a6),(1897,0x26807901e00dc06a014),(2997,0x2680e603300d4064014),(4121,0x6302f817903e81d0076035),(1649,0x2cc06803381880a204f),(3473,0x73036c1b00d7),(3249,0x7e83841b60d7),(3625,0xef07302e016e0b2),(1353,0x3f41e80dc05e02d4148094),(4249,0x6f037419e0bd057827c13a096),(769,0x7702b81580a2),(3081,0xbc83f41c20d503a01a00ca035),(2449,0x55825006802b8148048007),(3849,0xfa07902e010406a014),(169,16980549752),(3605,0x5f02cc148077037816e0b404b01f40e806803381840be057027011806802e),(2561,0x36819c0cc05a024810c034),(2141,0xf906e035c1aa094),(3401,0x13403e80d404801d),(3609,0x3f01de0b403c819c0ae034),(3837,0x13403e80d405a014),(3413,0x1e80db06c035413a094),(1305,0x3e01e80c005e02d4128025),(1965,0xfd07883a41c20d5),(273,16980492510),(2033,66528238960675),(3745,0xf907383701b00d506382d410c085),(2817,0xf907083541820b7),(2169,0x1fa0f106082e016a0a2),(2545,0x6d0338198093),(1933,0x13405a01f4082023),(477,0x13602080dc04c01f),(2437,0x73029c11e086),(4237,0x15609403c41ce0e102b80d806a01e),(1529,0x128034019c06e024),(3069,0xfd07883841aa0b5),(233,25233924149),(3417,0xdc06c035416a093),(913,0x32a06a02d0138098042),(605,0x39c1c40c605d02b014c0a2),(3393,0x7c839c1c20dc06c035419e0b5),(2229,0x59826c06803380dc06202f),(1793,0x7e83701aa0bc),(993,0xfc049021810807c),(2073,909407),(2089,0xbc01f40f2068),(2537,0xc105d02c4144091),(2621,0x1fa0dc06c03541880bc),(281,0x6a02100e805c02c011004800c004),(2201,0x26a0e606b015806e024),(2721,0xfd07882f414409d),(3753,0x1f20e706e03601aa0c605b02d4124086),(2525,0xfd05e82d415c0a2),(569,0xf107703a019a0b0),(741,0x2cc06e034019c0ca026),(3973,0x1f40e1049021810801e),(77,0x1f60f406e03601aa094),(4069,0x7c03c41cc0cd06082e815e0a2),(2241,0x2cc06e034019c0ca057),(17,3416421),(4177,0xf9078038416e040),(225,0xf80490218108078),(1033,0x6d03381980a3),(1857,0xd806b834819e096),(1245,0x3e01e80c005e02d4148094),(409,0x31806a02d0138098042),(1497,0xda06b0338198056),(3729,0x1e80e006c03541a40cf05b025c128060),(3909,0x1fa0f907883841ac056),(3229,0x3f41cc0e106a82d00f0034),(3965,0x94019406a02f),(3693,0xf1070835c1580a2),(809,0xf0077839819c0ae),(2029,991267),(3441,0x7c83c41ce0d8),(2309,0x13403280d4064014),(2481,0x26807d03a00ec06a024),(4161,0xf806b01e00ce037),(3841,0x2500d605881a00ac035),(2453,0x188035810007e01e),(2945,0x1fa0e106c03541a40cc),(3989,0xd0824810c08403e8170078035),(2641,0x1ce0e206b02bc13e08f),(3797,0xfb06c0354188094),(181,0x1fa0d806a83381980a3),(1825,0xde06c035c1a4087),(1185,13691822245),(2873,0x1e00e706e835413e09d),(2833,0xf9078839c1b00b5),(813,0x73033818e086),(673,0x1dc0b0057829813e091),(1417,0x1f00f107603981a00b0),(125,0x7e83e41d00d8),(1257,0x1e80c105e02dc16a094),(505,0x9b039c1bc0d706a833c06e035),(1093,0xc685580bc057021008802c004),(625,0x7c83d4168034),(3061,0x5e02b80cc02c014),(3253,0x1e20ef06b01e40ac037),(1605,1884387),(381,0x1e80bc05c02dc16a0a4),(617,16711950551),(3557,0x3c41b80d0066831015a09d),(3901,0xf807301e00ae037),(1481,3088743),(1037,0xea06d0338198085),(2825,0x1f20b4030010006c034),(953,0xc5051024810c084),(3021,0x7e83c419e09f),(3301,0x17c03e81b00b803c),(781,0x1fa0ea06082f415c0a2),(421,0x3e81bc0dc06d834813e09d),(1069,0x7e83e41ce0dc06c035418209d),(693,0x1f40bc05d82c813e09d),(4285,0x5981cc0b604f01940ae01e),(1401,0x16406e035c16a074034019404601c),(13,0x5c02dc16a096),(797,0x6f02b81580a2),(3601,0x3e01e20e606803341600ad),(669,3481957),(829,0x7302b814e086),(3085,16980386011),(317,0x1f40f407103481760b7),(2149,0x6c035416a093),(2633,0x1fa0f9078035416a040),(1249,0x128034009002e007),(129,0x7c83a01b00d5),(449,0x7d03d01cc0ba05b0270136035),(4013,0xfb07a03c41c20d806a830016e0a604f8270080035),(29,0xd806b834819e0c6),(1413,0x1480340184088011),(433,0xfd078833418209d),(2805,0x7803a00f0060),(489,0x5b02780ae017),(3489,0x1b00d706a8258112087),(2221,0xab019c0ae013),(2905,0xfd073835414409d),(4273,0x1f00f1070827c0f0066),(3185,0xfd07802f416a040),(3577,0x7383781580a2),(541,0x67029c12008f),(2865,0x26807d03a00ec06a014),(3041,0xfd07803741aa0ce),(3113,0x1fa0e7070035416a060),(2933,0x1a109a03f41c20d503a01a00ca035),(985,0x6a024810c084),(1045,0x2c806c0340194088035),(573,16712114228),(3325,0xd604f025c12a086),(3937,0xfa067032811006e035),(2565,0xdf06602d813e036),(3121,0x3f41e20dc06c035419c094),(3049,0xfd07883801aa0c003c815c080035),(2725,0x1f20f407403801ac0d4),(1357,0x9a03f41e20d50330194082035),(3225,0x2cc12807e83e01e80f106e029814409d04881e00d0067032815c04801e),(1889,0xf907a03c41ce0d8),(3137,0x1fa0fb07083601aa0cc),(9,0xb805a82b413a085),(3741,0xfd07c839c1b00d4),(365,0x31a042011004800c004),(2909,0xfd073835406a015),(73,0xdc06c0354188094),(177,0xf106f02d41660ac),(885,0x322042011004800c004),(1073,0x1fa0f007083601aa094),(1277,0x3c41bc0c105b82d41600a2),(1137,0x1d40c105d02c4144091),(3821,0x7c02e416c035),(3189,0xab03ec1e20ee07383841be0cd05b82c0144057),(2053,0x3e41ce0e106e83601aa0b5),(3649,0x11807a03681b00d506903380ae037),(641,0x31c1700b70590288124084),(2857,0x1fa0dd06a833813801c),(1861,0xf906b835419e096),(1225,0x17c07e01d00d603c),(3285,0x3f41b8079034019406a014),(1537,0x1e80d806a834816a093),(2697,10939736169),(725,16107118697),(1273,0x6240ca0450210088024006),(2373,0x73033818e0a7),(761,0x16603381940ae026),(3289,0x128034019406a02f),(3597,1794207),(585,0x3a81820bd05a82c4144091),(597,0x7c83841aa0b8),(2605,0xe606f833013e066),(1685,0x1f20d806a8348188094),(2557,0xf106082e81620a2),(1365,16175128798),(4269,0x1e20e105b027c0cc036),(2025,860195),(757,0x1f20de06e035c1aa0a2),(3929,15503966383),(1725,0x1cc0c105c02dc16a0ae),(2789,0x78035c16e01e),(3077,0x2dc16605b82980d006703281840ae02e),(1645,0x9b01a80ce04201d00dc06402e0160088024004),(2849,0xfd07083741a80ce),(2317,0x26e0d6033815806e035),(921,0x34207a03a01880a4032),(2305,0x7e83e41e20e006a83040ae036),(1921,0xf907a03601820b5),(3533,0x7e83841ba0ce),(1377,0xb303f01ae07c034019406e01e),(4229,0xfc07883b81ce0b703e01e40ae035),(1313,0x2cc068033819406202f),(157,0x19d01f00dc064026),(3813,0x9c04a8248108035),(1729,0xfd07a035417809d),(3281,0x3f41c20d706a82d0138092),(2233,0x1e80d806a834814a094),(1381,16443154556),(837,0x7803b41980ac),(1873,0x26807d01e00dc06a014),(3133,0xb404e025c12a084),(2105,0xc105c82dc0e8023),(3529,0xfd07c83c41ce0d8),(2445,0x4a024c06803300d8048006),(1925,0x7c83601820b5),(2937,0x16403c81ac0d0035),(701,0x7e03500f2075),(3977,0x6f03601aa0c404e0248108035),(1625,0x6b027806e017),(3437,0x3e41ae09204302100c0034),(2741,0x26807d03a00d406402d),(637,0xf405e02ec1700b5),(653,3481959),(4245,0x1e80d806a82cc128084),(2913,0x7e83b819e09f),(2393,0x128034019408202d),(2097,16643432483),(1213,29058990115),(3217,0xf907a03a01c20d5)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem commonOk : (fits4 (runProg 7 (evenMask 217) (sShared,get4 sShared 0) pShared).1 commonOut) = true := by rfl
set_option maxRecDepth 524288 in
private def sNeg : Store4 := (n4 (n4 (n4 (n4 (n4 (n4 (l 0x1cc0c105e02e016e0b2) (l 0xa401bc0d005a027011808402e) (l 0x1f20e706c030016a040) (l 0x2f206e034019c07c037)) (n4 (l 0x6b030417a0ae03c81840ac035) (l 0x6982e016e0a6) (l 0xde06b834808e017) (l 16175055055)) (n4 (l 0x7303601ae09f) (l 16711843942) (l 0x2f009204302100f2035) (l 0x1f20f407383601ae0d5069027410a037)) (n4 (l 0xdf06b830008001e) (l 0x1fa0f407383701820a2) (l 0x9481e40e8068) (l 0x1f80f1073835c0f801e))) (n4 (n4 (l 0x1fa0e106c03541a40c4) (l 0xd806b835418c096) (l 0x7c839c1ac056) (l 0x9c03381780ae03c01b80d406401c)) (n4 (l 0x5c02dc04e017) (l 16712081639) (l 15503990991) (l 0x1e80bc05c02d4164085)) (n4 (l 0x7c83b81d00e7) (l 0x1e80d806a834819a094) (l 0x1b40c805a027013008402c) (l 0x3420680328110078035)) (n4 (l 0xf907803981b00d5) (l 2007278) (l 0x16606b83000f8068032810006e01e) (l 0x1f20e706b835419e09f))) (n4 (n4 (l 0x3d01b80d706a831016a09d) (l 0x16a0ae056028813e09d) (l 0x1640328188088035) (l 0xe805701b80d4048014)) (n4 (l 0x70835c18a084) (l 0x8c819408c044) (l 0x34207d036010406a014) (l 0xe60490218108066)) (n4 (l 0x7e83e41d80dc) (l 0x166037019c0ca057) (l 0xfd076035418209d) (l 0x9c04b8254108035)) (n4 (l 0x156030816c0ae016) (l 0x1f20e106a834818809d) (l 3407907) (l 0x73037818e086))) (n4 (n4 (l 0xfd07883841ba09f) (l 0xfd07c83801aa0c005b81800ae01c) (l 0x15602f015c08c01f) (l 0x1fa0ea05e82d415c0a2)) (n4 (l 0xfd076038418209d) (l 80273342496835) (l 0xf107383840c801e) (l 3514711)) (n4 (l 2531609) (l 0x6a01e00ae037) (l 16174997711) (l 0x33a06803381780ae026)) (n4 (l 0x1e20c105b82cc1620a2) (l 0x3f01cc0d105a01e40ae034) (l 0x31206a02d0138098042) (l 235)))) (n4 (n4 (n4 (l 0x6300d406102f815c098042) (l 0x30a06a01d00b8058022) (l 0x7c83c41b20d606082e4168034) (l 0x7883bc1d20e106f03601aa0cd)) (n4 (l 3416373) (l 0x13403a00d4048013) (l 0x7a03c41d40c105e02e016a0a2) (l 0xfc06d033819807c)) (n4 (l 0xbc01e40e8067) (l 0xbc03f00f2068) (l 0xf906b835414a085) (l 0x3f41e20e606a830414409f03c815c06e035)) (n4 (l 0x1e20e706a02d80f2057) (l 0x1e80e006e03601ae0d5069029810e067030011806a014) (l 0x7e839c1ae0cf) (l 0x62025006803300d8048006))) (n4 (n4 (l 0x17906a019c06e035) (l 0x3c41820bc05c02dc1660a2) (l 0x1fa0f106a819806801e) (l 0xf907803981c20d5)) (n4 (l 0xf906f035c1aa096) (l 0x3d01dc0e7071037c1ae0d205b82c81580a2) (l 0x156077039c1c40b705902980bc057) (l 0x7e83b01b80bc)) (n4 (l 0xe605a015c06e034) (l 0xf405e02e016a0a3) (l 0x7e835416a09d) (l 0x332042011004800c004)) (n4 (l 0x137033819406e035) (l 0x1e80d806a8348128084) (l 0x2f807d03a0170076035) (l 2072783))) (n4 (n4 (l 0x7e83841ae069) (l 0xe607001800ae037) (l 0x18c0ab01a80c20570290130084037) (l 0x3f41e00e706b83541820a2)) (n4 (l 3514649) (l 0x3f41e00dc06a82f40f2040) (l 12349530275) (l 0x3f41e80f106e030415c0a2)) (n4 (l 0x4d00e806a02100f006a02e0160088028006) (l 16779059359) (l 0xf9070835016c078) (l 0x6b835414607c)) (n4 (l 0x1e80dc06c03541a4085) (l 0x290144034019008c004) (l 0x1e80dc06a834812808d) (l 0x18c0b305580d006703281880ae052))) (n4 (n4 (l 0x1fa0f907883541820b5) (l 0x1ce0e106c035c1a40cf) (l 0x7c83781ae0d5) (l 19865075747)) (n4 (l 3514721) (l 0x2c8074036019c0ca024) (l 22012534851) (l 0x6d0338198087)) (n4 (l 0xe606f03681b20ce06382e813e09c) (l 0x7d82dc14c096) (l 58830784872501) (l 0x3c41820bc05c02dc164086)) (n4 (l 3252519) (l 16779108559) (l 0x1f00e106e835419c078) (l 235)))) (n4 (n4 (n4 (l 3432829) (l 0xf206c034019c0ca024) (l 0x3c41b40d806a827c13a085) (l 0x6841fa0dc034019406a014)) (n4 (l 0x7e83d01b80bc) (l 0x6e03601aa06803280f006a030) (l 0x7382e016e0af) (l 0x3d01b40d806a834819c094)) (n4 (l 0x5e42d807d03a0174076035) (l 0x6740dc068033815c08c016) (l 0x1e20e606f035c12c086) (l 0x6c033819406e035)) (n4 (l 0xfc07a03801b40d806a8348138094) (l 0x1fa0f907803841aa094) (l 0x1cc0e106c035c1a40ce) (l 3080313))) (n4 (n4 (l 0x1fa0f006e83681aa0ce) (l 0x17c0b201f40e806803281700a204d) (l 0x1cc0e005b02780c0035) (l 0x16603c81ac0ce046)) (n4 (l 0x26809e01e00d406401e) (l 0x55826c05e02b80f806e016) (l 0x9404980d006601b00d400c005) (l 0xe00490218108060)) (n4 (l 20737630324) (l 0x3f41e80f107083701b00d5068833816809c) (l 0xd604e015806a015) (l 0xfd07883801aa0cc06002d00c8057)) (n4 (l 0xbc01e40d0065) (l 0x7e83d01d80e106e03601aa06703280d4048014) (l 0x7c83a01ae0d5) (l 0xfd06082f415c0a2))) (n4 (n4 (l 0x1fa0f407883041700a2) (l 0xf906f035c1aa087) (l 0xbc05c02d4148094) (l 0x34207d02e00f006a014)) (n4 (l 0x2cc06e034019c08c037) (l 0x55826c05e02b80dc04c016) (l 0x1e20de06082f414409d) (l 0x6b033819408c035)) (n4 (l 0xf807a03801b40d606a834819c0b603c81940c0057) (l 0x3d01dc0e706c03581aa0c404a024810c084) (l 0x1fa0f806e835419c078) (l 3416445)) (n4 (l 0x1fa0f906e035c1a80ce) (l 0x1fa0f407303801ac0b403c010006c034) (l 0x1cc0de06b833816e093) (l 0xb204a01dc0e706301d00ca005))) (n4 (n4 (l 0x17906802c00e806e0340194086026) (l 0x33a07a03a01880a4032) (l 0x13403280f006a014) (l 0xfa074837818e086)) (n4 (l 0xfd05e82b814409d) (l 0x94019406a030) (l 0x3d01b80d806a82e016a085) (l 0x3f01f20f406c02dc0f8040)) (n4 (l 0xf107383041620a2) (l 0xfd076037018209d) (l 0x78024810c084) (l 0x3e41e80e106b82d816a023)) (n4 (l 0x2c807403401940c4005) (l 0x26806501a80c8028005) (l 0x7c835c170023) (l 235)))) (n4 (n4 (n4 (l 0x16403a01940c4005) (l 0x2c807d03401940c404d) (l 0x2f20e605b01e40c8057) (l 16108069005)) (n4 (l 0x7e83c41aa0c104f01840ae036) (l 0x7c83c01d00b5034019c0ae046) (l 0x8c01e40d4067032015c09c04c022810806a016) (l 0xf206702b810806a016)) (n4 (l 0xda0670330180040) (l 0x148034019408c005) (l 0xd505a825410c01c) (l 0x1fa0f907a03c41820b5)) (n4 (l 0xce85982ac14803501a00ce06102f015c08c042) (l 0x5702900dc064007) (l 0x7a82e016e0a6) (l 235))) (n4 (n4 (l 0x5c02dc0ce06502b80f006a014) (l 0xf106b82b014409f) (l 14228062310) (l 0xdd06a833813a085)) (n4 (l 0xe8067032811006e024) (l 0x148034015c088007) (l 0x6703280dc06a016) (l 0x1f20f40738180080036)) (n4 (l 0x7883b01a00c105e82e414409d) (l 0xdc06c0354188015) (l 0x2e016e0b203381940bc057) (l 0x7d03d01a40a3)) (n4 (l 11544076420) (l 0x312042011004800c004) (l 0x3e81b00d006502080d4064024) (l 235))) (n4 (n4 (l 0x7e83d01e20ea06082e016a0a2) (l 0x7e83c41a8066) (l 0x3f41e20e106e02d414409f) (l 3547417)) (n4 (l 0x13403a00d4064005) (l 0xfd078833417809d) (l 0x7e83d01d80bc) (l 0x7e83701820b5)) (n4 (l 0x34206c034019406a014) (l 12080455732) (l 0x1c20d506082dc146078) (l 0xf107483041620a2)) (n4 (l 0x13401e00d4048014) (l 0xab015c08c013) (l 0xee073837c1ac0a3) (l 235))) (n4 (n4 (l 0x2cc06803381880be04f) (l 0x7e83c40cc064) (l 0x17c03e81d00d605c) (l 16980304031)) (n4 (l 0x1f60dc06a834419a094) (l 0xe006f835819a09e) (l 0x25006803280d4060026) (l 0x1ce0de06b834813e087)) (n4 (l 0x2ac06a02f01680ae04e0260108044004) (l 0xe106b83541a4087) (l 0x3f01f20e006d03541a40cc04e025c108035) (l 0x32a042011004800c004)) (n4 (l 0x3f41e20e606a83000f206102b810006e035) (l 0x6d83601ae0c6) (l 0x1fa0fb07083601aa0d1) (l 235))))) (n4 (n4 (n4 (n4 (l 3514697) (l 0xf907703a01ce0e2) (l 0x7903380dc06a016) (l 0xfd070835c1aa085)) (n4 (l 0x7e837419c09d) (l 0x3f41c20d806a82e416a095) (l 0x8c015c06e014) (l 0x3e41e20d806082d00ae034)) (n4 (l 0x15602f015c06e013) (l 0xd083701b00d50340194078035) (l 991299) (l 0xfc06f835c0f801e)) (n4 (l 0x78839c1ae0cf) (l 0x3d018a0bc05c02d4128086) (l 0x78839c1c20db) (l 0x7e83d019a0bc))) (n4 (n4 (l 0x1fa0f905c02dc16a0a2) (l 0xb60490218108036) (l 0x26c05702080dc04c01f) (l 0x12805881a00ca035)) (n4 (l 0x7c83a41c20d7) (l 0x1bc0d706902e016e09f) (l 0xd505e02e016a093) (l 0x26807901b80d4048014)) (n4 (l 0xc402cc12e06803381940c205702300f006a02e) (l 0xc105e82d415c0a2) (l 0x6082dc16a087) (l 0xf906b8354188094)) (n4 (l 0xfd07603841aa0bc) (l 0xe106f8358198056) (l 0x7e01f00f2069) (l 0xb403e018006801e))) (n4 (n4 (l 0x628294124086) (l 0x1cc09204302100ae037) (l 0xcf051024810c084) (l 0x13402080d405a014)) (n4 (l 0x3f01aa0c105a82b80f8036) (l 0x7c83a01820b5) (l 16779190503) (l 0xbc03f01e0079)) (n4 (l 15906414724) (l 0x144032013008a025) (l 0x5b829812c033) (l 0x13405e819406e035)) (n4 (l 0x1e80d806a8250126084) (l 0x7e83d01e20e106e03601aa0bc) (l 25233924197) (l 0xb701bc09c02e))) (n4 (n4 (l 0x2680fc07c01e006a01d) (l 0xca01bc09c02e) (l 0x7c83a01c20d5) (l 0x5e41c20d7034019c07c037)) (n4 (l 0xc7051024810c084) (l 0xfd07883701aa09f) (l 0x7c839c18e0a7) (l 0x1e40ce06102b80dc06a01f)) (n4 (l 0x1fa0fa06a82b814409d) (l 0x1ce0d806b834812c087) (l 80273342496868) (l 0xfd07c82dc16a0a2)) (n4 (l 25233924199) (l 0xfd06e835019c09d) (l 0xd505b827c13a093) (l 235)))) (n4 (n4 (n4 (l 0x7c835c1aa0b8) (l 0x15609b015c06e007) (l 0xe106b835416a09d) (l 0x16407a03701aa09403401940a6024)) (n4 (l 0xfd07c03c40f0034) (l 0x1bc0d7069031816e09f) (l 0x1fa0f907883041700a2) (l 0x128034019404c005)) (n4 (l 0xa401e40a0046) (l 0x7c835c168023) (l 0x1f80c105a82980f8036) (l 0x1fa0f907083541a4094)) (n4 (l 0x26807401e00d406401d) (l 0x7e83e41b00b8) (l 0x1a9033819406e035) (l 0xf907302e00cc060))) (n4 (n4 (l 25234669689) (l 0x5980de068033818808c02f) (l 0x3f41f20f407803701820b7) (l 98964167532596)) (n4 (l 0xd083601aa07d0340194078035) (l 0x7c0300172035) (l 0x13403280f006a032) (l 0x28c06602b013808e006)) (n4 (l 0x2cc068033818802e007) (l 0x6082dc16a096) (l 0x1f20f4078039c1c20de06e03601aa0ce05c82d410e084) (l 0x7d82b81580a2)) (n4 (l 0x13602b80f806e035) (l 0x9401e4060024) (l 0x7c83c01b20d7) (l 0x6b015806a025))) (n4 (n4 (l 0x3f41f40f407803b41b80d1) (l 0x16403c8194086035) (l 0x7e833013e060) (l 0x7e83c01ba0d5)) (n4 (l 0x1ae0b605a81f0080036) (l 0x9b01a80ae04201d00dc06402e0160088024004) (l 0xfd07a03981c00d603c0180080036) (l 0x7383781ae0c005c02dc08001e)) (n4 (l 0x7c03580d2056) (l 25233956985) (l 0x68018009002c014) (l 0x7e83e01e20e006a83000ae040)) (n4 (l 0x7e83c41c20d505e82d00f2035) (l 0xf906082e406c034) (l 0x9c049021810801c) (l 0x1fa0f007083540f2040))) (n4 (n4 (l 0xa4019c0ae044) (l 16980549684) (l 0x1fa0f106f037016a0a2) (l 0x3801ac060023011006e014)) (n4 (l 0x7e81900c001e) (l 0x7e835418209d) (l 0xf907003500cc057) (l 0x2f20de034019c08c037)) (n4 (l 0x6382dc164087) (l 0x5980ce06501b80c805e024) (l 2810185) (l 3252483)) (n4 (l 16174932127) (l 0x3c41d40c105e82d41620a2) (l 0x1640338194088035) (l 235)))) (n4 (n4 (n4 (l 0x19d07303581a80b603c81a006e026) (l 0x7e83841aa0bc) (l 0xf107703041620a2) (l 0x1f20c105c82d00ae034)) (n4 (l 0x7903a01a0060026) (l 0x6b02d813c017) (l 0xfd070835c1aa0c4) (l 15973703839)) (n4 (l 0x7e836c1b00d5) (l 0x7e83b01b80d5) (l 0x1e80b805a82c815a094) (l 0x5f00fa074032817006202d)) (n4 (l 0x6f835c1a801e) (l 0x6d035019c0cc) (l 0xd60490218108056) (l 0x7883701aa0d006082f41720a204e8250126084))) (n4 (n4 (l 0x14803401840ae04f) (l 16108011625) (l 0xd705b82c814c087) (l 15973728467)) (n4 (l 0x1f00f1077039819a0b0) (l 0x1d40c105e82d415c0a2) (l 16980336855) (l 0x1fa0e106c0354188094)) (n4 (l 0x33006a02d0138098042) (l 0x3f01cc0c005e829c138086) (l 16980386007) (l 0x7e03e41ce07c)) (n4 (l 0xce06502200d4064014) (l 0x1f60f406e0354188094) (l 0x94019406a026) (l 0x6002e416c035))) (n4 (n4 (l 0x166073019c0ca05a02b8138098042) (l 0x2f807d03a017007803b) (l 0x6b027812e085) (l 0xfc07c83840f8037)) (n4 (l 0x1f20d505b82d414809d) (l 0x6702f015c06e016) (l 0xf806d0338198078) (l 0xdb051024810c084)) (n4 (l 0xca859825206703280dc06a022) (l 0xf9070835c1820b5) (l 0x13602b80dc064007) (l 0x73835c1a801e)) (n4 (l 0x1cc0de06b83481800b805b810006c01e) (l 0xfd03c819c0ca057) (l 0xd705a827c13a093) (l 0x67423405f02b80fc07403200e0058028013))) (n4 (n4 (l 0x7d83d01b00d506902f016a094) (l 0x8c03f01e80f107003601aa0b604f82700ae01c) (l 0x1b80d806a83481880b5) (l 0x33a05e02b80dc04c016)) (n4 (l 97314900181028) (l 0x1fa0f107003540c0034) (l 0xea06d03381980c5) (l 0x1b40d806a833813a085)) (n4 (l 0xf9070835c168034) (l 3318085) (l 0x7a82d00f0034) (l 0x6a027006a015)) (n4 (l 0x156033815c0a4016) (l 16643850275) (l 0x7c83c41ce0e2) (l 235)))) (n4 (n4 (n4 (l 0x3d01c40d205b82b81580a2) (l 0x1f80c005e82d015809b) (l 0x7e83841a8056) (l 0xfd078830417a0a2)) (n4 (l 0x7c03640c2057) (l 0x5d02b81580a2) (l 8120746052) (l 0xea06d0338198087)) (n4 (l 0x13403e80dc06a02d) (l 15436030057) (l 0x7c82dc16a087) (l 16980517039)) (n4 (l 0xfd07a03881a40b2) (l 0x1fa0f106a830013e040) (l 0x70837c198056) (l 235))) (n4 (n4 (l 0xbd05a82b814409d) (l 0xfd07082d8082023) (l 0xf9073035c1a8060) (l 0x2cc06e034019c0c4057)) (n4 (l 0xdf06b82d806c01e) (l 0xf407703601aa0b5057028813a094) (l 0x15602f015c09e01f) (l 0x6b03500ce047)) (n4 (l 0xe705b82c813e087) (l 0x78039c1b00d70690248108017) (l 0xb3019c0ca05a02b8138098042) (l 0x1e80b805a82c8128084)) (n4 (l 0x2c80680338194088035) (l 0xce06502200f006a014) (l 0x7c03c41cc0e106b835012c07d) (l 235))) (n4 (n4 (l 15973752991) (l 0x1f80f4070037c1ae0d5069027012e094) (l 3088741) (l 0x15602f015c066016)) (n4 (l 0x6d835413e09d) (l 0x33a05e02b80dc04c01f) (l 0x3f41f20e807381e0080036) (l 0xf9078839c1820b5)) (n4 (l 0x2f20d606a01a00ce037) (l 0xf006d0338198092) (l 0x7c83841a80b703381940ae017) (l 0xfc07302d80f8057)) (n4 (l 0x15602b814808c037) (l 0xe705b82c815e096) (l 0xf906c03541820b7) (l 235))) (n4 (n4 (l 0x8c015c028007) (l 8121032739) (l 0x3f41e20d5060027c0ae035) (l 0x1cc0b604f01980ae017)) (n4 (l 0x9b00f806e013) (l 0xde06b834812c047) (l 0x13407883801ae0c105e82880fa079033818006e035) (l 0xe606002d80ae040)) (n4 (l 0x7d03c41ce0de) (l 0x5e41ae0d4034019c06e035) (l 0x7c01e006a025) (l 13691822212)) (n4 (l 0xfd07d035418209d) (l 0x1fa0dc05e02d4148094) (l 0x78036819c0cc) (l 235))))) (n4 (n4 (n4 (n4 (l 0xf907383501820b5) (l 0x7e83701aa0ad) (l 0x6c40fa07402080f806e035) (l 0x7e837017806d)) (n4 (l 0xda0670330168034) (l 0x7c836016e0b5) (l 15906152580) (l 0xf106a034419a010)) (n4 (l 2433305) (l 0x6d0338198085) (l 0x1f20e706c034c18e0b5) (l 0xd3051024810c084)) (n4 (l 0xf8073035816c078) (l 0xe605c02dc1640ae) (l 0x1d00d0067032811006e024) (l 0xfd06e02f01700b5))) (n4 (n4 (l 0x5f01e20d006082f41720a204e81f40f4074) (l 0x35017c0b4056027013008401e) (l 0x1f60f007383701aa0d106682dc13e09d) (l 0xfd06e03041700b5)) (n4 (l 0x920480218108010) (l 14228070517) (l 15973703895) (l 0x1fa0f1070036819c060)) (n4 (l 0x13602b80dc064026) (l 16175079631) (l 0x74839c17a0b805b82c415c0a2) (l 3481929)) (n4 (l 0x78039c1c20cc) (l 0x1e20ea06082e81620a2) (l 0x1f80d505a825410c07c) (l 0x13403e80ec06a024))) (n4 (n4 (l 0x13403280f006e035) (l 0x6a834c19c0cc) (l 0x5f00fa074036017006202d) (l 0xfd070827003c01c)) (n4 (l 0xfc05e82d015e09c) (l 0x13401a80b403a014) (l 0x31a04201b808802e004) (l 0x6602f817903e81d0076035)) (n4 (l 0x5e41bc0d7034019c06e035) (l 0xe106c035c1a4096) (l 0x9401a0060023) (l 16643948579)) (n4 (l 0x78027006a015) (l 0xfd07a03c41b00d5066030416809f) (l 0x7803580ce047) (l 0x7e83d01b80c105e02c4144091))) (n4 (n4 (l 14966907031) (l 0xe106f035c1aa0c6) (l 0xfd07803841ae0d503c81a006e035) (l 0x59026806c034019406a014)) (n4 (l 0x136033815c06e035) (l 0xf905b82d4148094) (l 0x1f20e7070030416a060) (l 0x7e83c41aa0cd)) (n4 (l 0x5900e8068032817409a024) (l 0xe605b01980ae017) (l 2531625) (l 0x3541700b505902b814409d)) (n4 (l 0x1fa0f006a82780c2057) (l 0x3801ac07d03c8180082035) (l 0x7303781b00d7) (l 235)))) (n4 (n4 (n4 (l 0x1fa0f906c03541a40c005c82d40c0040) (l 0xf907a03a01c20d7) (l 80273342496875) (l 0x17c06001f40d6035)) (n4 (l 3547445) (l 0x1f20dc06c03541a4085) (l 0x3f41d40bd05c02dc16a0a2) (l 0x6b03500ce037)) (n4 (l 0x7903a01a0060024) (l 0x5981e20ef05a01940ae034) (l 0xfd05c02dc1640af) (l 0x1fa0f807883981c20dc06a81e00d006702b8118080035)) (n4 (l 16980385951) (l 3252549) (l 0x34207d0328170078035) (l 0xf907a03841aa0b8))) (n4 (n4 (l 0xe006d0338198060) (l 0xfd07c03540f0040) (l 0xa30490218108069) (l 0xc105e82b814409d)) (n4 (l 0xfd07c03841aa09003c01a0082035) (l 0x7c83a016e0b5) (l 0x16c036819009802c) (l 235)) (n4 (l 0xf107703a01a00ad) (l 0x1d40c105e82b814409d) (l 0x1f00e106f833013e078) (l 0x7e83701780b5)) (n4 (l 0xe604f02700f2074030815c06e01c) (l 0x7883781580a2) (l 0xe605a015c08e034) (l 0xe606f03641ae0ce056827c138096))) (n4 (n4 (l 0x9a03f01cc09c03c819806e035) (l 0x148034019c0ae044) (l 0x7e83e01cc0d505a01e00ae037) (l 0x7e83c41ae0cf)) (n4 (l 0x7c02d00ea034) (l 0x1fa0f1070835019a0c103c81a006e035) (l 3547447) (l 0x78839c1c209f)) (n4 (l 2941225) (l 0xb40490218108034) (l 0xfd078837016a0ad) (l 0x2cc079033817c0ae02f)) (n4 (l 0x7c035416e09f04e825c12a078) (l 0x30a06a02d0138098042) (l 0x5982ac068033815c0a204f) (l 0x7803bc1cc08f))) (n4 (n4 (l 16980435119) (l 0x77039c1ac0ce04301e40ca035) (l 0x2f807d03a01b00be05b) (l 0x13403e80d406401d)) (n4 (l 3547433) (l 3219787) (l 0x5b027812e085) (l 0x26c0f907a038416a04001b80c804c023)) (n4 (l 0x70018006a025) (l 0xab016c0ae01f) (l 0x1f40e907382e016e0b2) (l 2941239)) (n4 (l 0x32806a01d00b8058022) (l 0x67032815c06a026) (l 0x3c416a0b1051027c13a091) (l 235)))) (n4 (n4 (n4 (l 0xfc06b81f00cc01e) (l 0x13601b80c804c01f) (l 0x7c83a01ce060) (l 0x1e20e606f035c16e09f)) (n4 (l 0x3c01ce0e106d034c1a20c5) (l 0xbc83841a8068033810406e01f) (l 2072814) (l 0x1cc0df067033013e066)) (n4 (l 0xf807883981c20d706803341600a2) (l 16980435156) (l 0x31206a01d00b8058022) (l 0x7a03a81b40d806a834819c094)) (n4 (l 14027366532) (l 3383655) (l 2072798) (l 0x24c06601b00b804e006))) (n4 (n4 (l 0x5981e20b4032817c0ae034) (l 3481897) (l 0xf005a827412a086) (l 0xe705c02dc1640af)) (n4 (l 0x7e83c41c20cf) (l 0xa4019408c044) (l 0xcd051024810c084) (l 0x7c83c41d00e7)) (n4 (l 0xda05e8278136092) (l 0x39c1c40c605e82d413a087) (l 0xb705980f2068033819409c046) (l 0x94019c06e024)) (n4 (l 16912425077) (l 0x3e41b80d50690330128084) (l 0x3e41cc0e106a8198080036) (l 0x6a033810807402c0138088024004))) (n4 (n4 (l 0x33206a01d00b8058022) (l 0xfc07c83841b207c) (l 0xf907a03601820b7) (l 0x1f20d605c8158080036)) (n4 (l 0xfd070835019c0cc) (l 0x6501e00d4060014) (l 0x1c20dd06a8338168034) (l 0xfd07c83c41c20d4)) (n4 (l 0x2ac06702b814802c007) (l 0x79036019c0ca024) (l 0x2c807403581a00ca024) (l 0x1b80d706a82d413a045)) (n4 (l 0x7e839c168034) (l 0x3f41f00e006b0354198064) (l 0x166037019c0ca037) (l 0x8c81a0060024))) (n4 (n4 (l 0x1e40ca05e02b80dc04c016) (l 0x3c41cc0c105e02e016e0a2) (l 0x74039c1ac0a3) (l 0xfd06082f40cc01c)) (n4 (l 0x13601f00dc06a026) (l 0x9e049021810801e) (l 0x144032013008a004) (l 0x1280340194060005)) (n4 (l 0x1e80d806b8354188094) (l 0xf207403381780ae016) (l 0x3420bd0340110086035) (l 0x3e41bc0d706a828812a084)) (n4 (l 0x33a06102b80dc04c01f) (l 0xef05c02dc1640af) (l 0x3c41ac0c105b02c40f2056) (l 235)))) (n4 (n4 (n4 (l 0xc00490218108040) (l 3088713) (l 0x1f40e106d834813e09d) (l 0x1e20de06082dc16a0a2)) (n4 (l 0xfb06e0354188094) (l 16980517095) (l 0x3f41e80f106e02b814409d) (l 8121024579)) (n4 (l 0x1820bd05a82b814407c) (l 0x2cc06e034019c0ca037) (l 0x26807401e00dc06a024) (l 0x18a09204302100f8056)) (n4 (l 0xab01780ae043) (l 0x1fa0e106c03541a4094) (l 0x2f807d03d01b0082035) (l 235))) (n4 (n4 (l 0x1d40bd05a82b814409d) (l 0x26c05701f00dc06a01f) (l 0x5b82cc079033819409c046) (l 0xd083e01e20e706b035413e07d0340158078035)) (n4 (l 0x2cc07903381940ae007) (l 0x7e833418a0bc) (l 0x59026806803280d4028005) (l 0x1fa0f907383841aa094)) (n4 (l 6912925751) (l 56630687850549) (l 0x6b82e016e093) (l 0xfb06f03601ae087)) (n4 (l 0xd506082dc16a09d) (l 0x13603380dc06a016) (l 0x790338194088035) (l 235))) (n4 (n4 (l 0x31806a01d00b8058022) (l 0x5f02c807d034019406202d) (l 1491011) (l 3547457)) (n4 (l 0x2ac14807a03701b00d5034019c0bc057) (l 0x15603381780ae052) (l 0x7e83c41c00d506081e40ae034) (l 0xf407303801be0da06c035c1aa0d204e825c0c0035)) (n4 (l 0xf1077038419a0ad03c81d00d0026) (l 0xf907403801ac0b8) (l 59928820097061) (l 1351821)) (n4 (l 0x6f036817409f04e025811c087) (l 0x59026807d0328110082035) (l 0xf907383641aa060) (l 235))) (n4 (n4 (l 0x3981bc0d806b834819c086) (l 0x6841fa0e106a81a00ca035) (l 15705358563) (l 0x3e019c0cc04f8274136078)) (n4 (l 3318043) (l 0x7e835c1aa0a3) (l 0x1fa0dc05a82b81580a2) (l 0x1660a401a80d0067030817c0b4057029813808c042)) (n4 (l 0xde06d83601ae087) (l 0x32206a01d00b8058022) (l 0xfb07703881be0d605b82bc0cc056) (l 0xf906c030416e0a6)) (n4 (l 0x6b028c13c097) (l 0x7e83c41aa0b4030815c082035) (l 0x3d01b80d806a834816a09d) (l 235))))) (n4 (n4 (n4 (n4 (l 0x1e80dc06b8354188094) (l 1843419) (l 3383639) (l 0x13403e80d406402d)) (n4 (l 16175055023) (l 0xe8073824810c084) (l 0x790340184088011) (l 0x1fa0fa07a03b419a0bc)) (n4 (l 0x1b00d706a831816e087) (l 2941271) (l 0x7e83e41d00b8) (l 0x7d03c818406a01d)) (n4 (l 16779190447) (l 0x1fa0f907303801aa0b402b810406e035) (l 0x3e41800b603381800ae035) (l 0xee073838808e027))) (n4 (n4 (l 0x67426c0fd07803981bc0d706a82d80d0035) (l 0x1f20f406c0300168037) (l 0xd403380dc06a016) (l 0x1f20d505b81900c0040)) (n4 (l 0x68033815c08c037) (l 0xe106f035c1aa096) (l 0x1d00ce05701e00d402c014) (l 0x1fa0fa07a03c01b80cc)) (n4 (l 0x2f00fc05a01e40d0034) (l 0x7001e40d2060) (l 0x4d01f00f107303801ae0c105e8180078035) (l 0xbc01e40d0035)) (n4 (l 0x7c82dc16a096) (l 0x3f41cc0d806a830013c079030815c080035) (l 0x78839c1c20d7) (l 0x6282b012008d))) (n4 (n4 (l 0x1fa0ec06e03601aa094) (l 0x35010007403101700b0044010) (l 3383607) (l 0x1e20ee07083341600ad)) (n4 (l 0xe606d0338198066) (l 0x1fa0f907002d40c0036) (l 0x7e83e419a0bc) (l 0x1fa0ea05e82b814409d)) (n4 (l 0x3841b80d806a833816a085) (l 0xf9074839c1c0060) (l 0xe106e03601ae0d0) (l 0xf106082f01700ad)) (n4 (l 0xf006e835419c09d) (l 1818843) (l 0xfd06c03541a20cd) (l 0x35010007e03d01700b004401e))) (n4 (n4 (l 0x77039c18c0a6) (l 0x26807901e00dc06a014) (l 0x2680e603300d4064014) (l 0x6302f817903e81d0076035)) (n4 (l 0x2cc06803381880a204f) (l 0x73036c1b00d7) (l 0x7e83841b60d7) (l 0xef07302e016e0b2)) (n4 (l 0x3f41e80dc05e02d4148094) (l 0x6f037419e0bd057827c13a096) (l 0x7702b81580a2) (l 0x55825006802b8148048007)) (n4 (l 0xfa07902e010406a014) (l 16980549752) (l 0x5f02cc148077037816e0b404b01f40e806803381840be057027011806802e) (l 235)))) (n4 (n4 (n4 (l 0xf906e035c1aa094) (l 0x13403e80d404801d) (l 0x3f01de0b403c819c0ae034) (l 0x13403e80d405a014)) (n4 (l 0x1e80db06c035413a094) (l 0x3e01e80c005e02d4128025) (l 0xfd07883a41c20d5) (l 16980492510)) (n4 (l 66528238960675) (l 0xf907383701b00d506382d410c085) (l 0xf907083541820b7) (l 0x1fa0f106082e016a0a2)) (n4 (l 0x6d0338198093) (l 0x13405a01f4082023) (l 0x13602080dc04c01f) (l 0x73029c11e086))) (n4 (n4 (l 0x15609403c41ce0e102b80d806a01e) (l 0x128034019c06e024) (l 0xfd07883841aa0b5) (l 25233924149)) (n4 (l 0xdc06c035416a093) (l 0x32a06a02d0138098042) (l 0x39c1c40c605d02b014c0a2) (l 0x7c839c1c20dc06c035419e0b5)) (n4 (l 0x59826c06803380dc06202f) (l 0x7e83701aa0bc) (l 0xfc049021810807c) (l 909407)) (n4 (l 0xbc01f40f2068) (l 0xc105d02c4144091) (l 0x1fa0dc06c03541880bc) (l 0x6a02100e805c02c011004800c004))) (n4 (n4 (l 0x26a0e606b015806e024) (l 0xfd07882f414409d) (l 0x1f20e706e03601aa0c605b02d4124086) (l 0xfd05e82d415c0a2)) (n4 (l 0xf107703a019a0b0) (l 0x2cc06e034019c0ca026) (l 0x1f40e1049021810801e) (l 0x1f60f406e03601aa094)) (n4 (l 0x7c03c41cc0cd06082e815e0a2) (l 0x2cc06e034019c0ca057) (l 3416421) (l 0xf9078038416e040)) (n4 (l 0xf80490218108078) (l 0x6d03381980a3) (l 0xd806b834819e096) (l 0x3e01e80c005e02d4148094))) (n4 (n4 (l 0x31806a02d0138098042) (l 0xda06b0338198056) (l 0x1e80e006c03541a40cf05b025c128060) (l 0x1fa0f907883841ac056)) (n4 (l 0x3f41cc0e106a82d00f0034) (l 0x94019406a02f) (l 0xf1070835c1580a2) (l 0xf0077839819c0ae)) (n4 (l 991267) (l 0x7c83c41ce0d8) (l 0x13403280d4064014) (l 0x26807d03a00ec06a024)) (n4 (l 0xf806b01e00ce037) (l 0x2500d605881a00ac035) (l 0x188035810007e01e) (l 235)))) (n4 (n4 (n4 (l 0x1fa0e106c03541a40cc) (l 0xd0824810c08403e8170078035) (l 0x1ce0e206b02bc13e08f) (l 0xfb06c0354188094)) (n4 (l 0x1fa0d806a83381980a3) (l 0xde06c035c1a4087) (l 13691822245) (l 0x1e00e706e835413e09d)) (n4 (l 0xf9078839c1b00b5) (l 0x73033818e086) (l 0x1dc0b0057829813e091) (l 0x1f00f107603981a00b0)) (n4 (l 0x7e83e41d00d8) (l 0x1e80c105e02dc16a094) (l 0x9b039c1bc0d706a833c06e035) (l 0xc685580bc057021008802c004))) (n4 (n4 (l 0x7c83d4168034) (l 0x5e02b80cc02c014) (l 0x1e20ef06b01e40ac037) (l 1884387)) (n4 (l 0x1e80bc05c02dc16a0a4) (l 16711950551) (l 0x3c41b80d0066831015a09d) (l 0xf807301e00ae037)) (n4 (l 3088743) (l 0xea06d0338198085) (l 0x1f20b4030010006c034) (l 0xc5051024810c084)) (n4 (l 0x7e83c419e09f) (l 0x17c03e81b00b803c) (l 0x1fa0ea06082f415c0a2) (l 0x7e83e41ce0dc06c035418209d))) (n4 (n4 (l 0x1f40bc05d82c813e09d) (l 0x5981cc0b604f01940ae01e) (l 0x16406e035c16a074034019404601c) (l 0x5c02dc16a096)) (n4 (l 0x6f02b81580a2) (l 0x3e01e20e606803341600ad) (l 3481957) (l 0x7302b814e086)) (n4 (l 16980386011) (l 0x1f40f407103481760b7) (l 0x6c035416a093) (l 0x1fa0f9078035416a040)) (n4 (l 0x128034009002e007) (l 0x7c83a01b00d5) (l 0x7d03d01cc0ba05b0270136035) (l 0xfb07a03c41c20d806a830016e0a604f8270080035))) (n4 (n4 (l 0xd806b834819e0c6) (l 0x1480340184088011) (l 0xfd078833418209d) (l 0x7803a00f0060)) (n4 (l 0x5b02780ae017) (l 0x1b00d706a8258112087) (l 0xab019c0ae013) (l 0xfd073835414409d)) (n4 (l 0x1f00f1070827c0f0066) (l 0x7383781580a2) (l 0x67029c12008f) (l 0x26807d03a00ec06a014)) (n4 (l 0xfd07803741aa0ce) (l 0x1fa0e7070035416a060) (l 0x6a024810c084) (l 235)))) (n4 (n4 (n4 (l 16712114228) (l 0xd604f025c12a086) (l 0xfa067032811006e035) (l 0xdf06602d813e036)) (n4 (l 0x3f41e20dc06c035419c094) (l 0xfd07883801aa0c003c815c080035) (l 0x1f20f407403801ac0d4) (l 0x9a03f41e20d50330194082035)) (n4 (l 0x2cc12807e83e01e80f106e029814409d04881e00d0067032815c04801e) (l 0xf907a03c41ce0d8) (l 0x1fa0fb07083601aa0cc) (l 0xb805a82b413a085)) (n4 (l 0xfd07c839c1b00d4) (l 0x31a042011004800c004) (l 0xfd073835406a015) (l 235))) (n4 (n4 (l 0xdc06c0354188094) (l 0xf106f02d41660ac) (l 0x322042011004800c004) (l 0x1fa0f007083601aa094)) (n4 (l 0x3c41bc0c105b82d41600a2) (l 0x1d40c105d02c4144091) (l 0x7c02e416c035) (l 0xab03ec1e20ee07383841be0cd05b82c0144057)) (n4 (l 0x3e41ce0e106e83601aa0b5) (l 0x31c1700b70590288124084) (l 0x1fa0dd06a833813801c) (l 0xf906b835419e096)) (n4 (l 0x17c07e01d00d603c) (l 0x3f41b8079034019406a014) (l 0x1e80d806a834816a093) (l 235))) (n4 (n4 (l 10939736169) (l 16107118697) (l 0x6240ca0450210088024006) (l 0x73033818e0a7)) (n4 (l 0x16603381940ae026) (l 0x128034019406a02f) (l 1794207) (l 0x3a81820bd05a82c4144091)) (n4 (l 0x7c83841aa0b8) (l 0xe606f833013e066) (l 0x1f20d806a8348188094) (l 0xf106082e81620a2)) (n4 (l 16175128798) (l 0x1e20e105b027c0cc036) (l 860195) (l 235))) (n4 (n4 (l 0x1f20de06e035c1aa0a2) (l 15503966383) (l 0x1cc0c105c02dc16a0ae) (l 0x78035c16e01e)) (n4 (l 0x2dc16605b82980d006703281840ae02e) (l 0x9b01a80ce04201d00dc06402e0160088024004) (l 0x26e0d6033815806e035) (l 0x34207a03a01880a4032)) (n4 (l 0x7e83e41e20e006a83040ae036) (l 0xf907a03601820b5) (l 0x7e83841ba0ce) (l 0xb303f01ae07c034019406e01e)) (n4 (l 0xfc07883b81ce0b703e01e40ae035) (l 0x2cc068033819406202f) (l 0x19d01f00dc064026) (l 235)))))) (l 235) (n4 (n4 (n4 (n4 (n4 (l 0x9c04a8248108035) (l 0xfd07a035417809d) (l 0x3f41c20d706a82d0138092) (l 0x1e80d806a834814a094)) (n4 (l 16443154556) (l 0x7803b41980ac) (l 0x26807d01e00dc06a014) (l 0xb404e025c12a084)) (n4 (l 0xc105c82dc0e8023) (l 0xfd07c83c41ce0d8) (l 0x4a024c06803300d8048006) (l 0x7c83601820b5)) (n4 (l 0x16403c81ac0d0035) (l 0x7e03500f2075) (l 0x6f03601aa0c404e0248108035) (l 0x6b027806e017))) (n4 (n4 (l 0x3e41ae09204302100c0034) (l 0x26807d03a00d406402d) (l 0xf405e02ec1700b5) (l 3481959)) (n4 (l 0x1e80d806a82cc128084) (l 0x7e83b819e09f) (l 0x128034019408202d) (l 16643432483)) (n4 (l 0xf907a03a01c20d5) (l 16913170556) (l 0xa0010407c03c) (l 0x7c83c41d20e7)) (n4 (l 0x7c02700f001c) (l 16779165918) (l 15034122336) (l 303139))) (n4 (n4 (l 1859747) (l 16912449636) (l 3424613) (l 3424627)) (n4 (l 3424565) (l 3342661) (l 0x1e80dc06c03541a4094) (l 0x7883841a20cd)) (n4 (l 13758931085) (l 35738356244535) (l 1946329107) (l 0xce057027811e086)) (n4 (l 3227975) (l 811091) (l 3375433) (l 12214255651))) (n4 (n4 (l 14362001443) (l 3162407) (l 819235) (l 3424553)) (n4 (l 0xb805b82c814c096) (l 14832771277) (l 68723570745373) (l 1946329093)) (n4 (l 1966315) (l 0x7c03001720b6) (l 0x6782bc13e08f) (l 0x7c03800f0060)) (n4 (l 2056379) (l 0x6082f416a0ad) (l 16980549813) (l 235)))) (n4 (n4 (n4 (l 0x5c02dc164096) (l 3309933) (l 4765048839) (l 0x6c835c18e097)) (n4 (l 5838725143) (l 3557187603) (l 14966989007) (l 1925327)) (n4 (l 0x4f00f803d01d00d005801c) (l 3244363) (l 0x7e03800f8060) (l 51131384569883)) (n4 (l 0x6682b413a08d) (l 0x6b827c12e093) (l 1736867) (l 6912663591))) (n4 (n4 (l 12885721152) (l 909419) (l 3522833) (l 1286173)) (n4 (l 0x7882c415e091) (l 0x5b82bc14e087) (l 16040730831) (l 0x7883841a20cf)) (n4 (l 0x7c83a01b00b8) (l 1466419) (l 14362632278) (l 15906218125)) (n4 (l 10134560903) (l 3309863) (l 3375425) (l 0x148034014008c044))) (n4 (n4 (l 0x788304162091) (l 14966972575) (l 5436465167) (l 0x74839c1c60a7)) (n4 (l 0x7c83a41b20b9) (l 3539321) (l 0xde06c035c1a4096) (l 35738356244511)) (n4 (l 85771570872336) (l 1925332) (l 68726792429645) (l 0x5e82d415a09d)) (n4 (l 1335443) (l 0x5c02dc14c096) (l 1007699) (l 12080472116))) (n4 (n4 (l 3557138469) (l 0x70828413e091) (l 3162391) (l 0x6f83641ae0c7)) (n4 (l 3391835) (l 0x2f807d03d01d00d805c) (l 0xfc07803b41d40cc) (l 52232909938719)) (n4 (l 0x5900e806c0340194088024) (l 0x6082f41720a1) (l 1925293) (l 0x1600a00488238118088)) (n4 (l 15435915366) (l 0x1b80a004e826812808c) (l 15771877406) (l 235)))) (n4 (n4 (n4 (l 0xde050027c13408e) (l 0x7c03980f0066) (l 0x7e837419a09d) (l 1966115)) (n4 (l 0x6002d0080034) (l 3539325) (l 0x22803400e0054024004) (l 14027432077)) (n4 (l 0xe6057029c144086) (l 1925155) (l 8389599349) (l 86871082516496)) (n4 (l 1695949) (l 0x27c03f01d00d805c01e) (l 3293463) (l 5838921751))) (n4 (n4 (l 3416479) (l 0x73835c19e0c7) (l 0xee05802bc14c08e) (l 1925187)) (n4 (l 11074084997) (l 16107601972) (l 15906513101) (l 0xe106f03701b00d0)) (n4 (l 0x73835c18e087) (l 12148170899) (l 5839151123) (l 0x21c04e017004001e006)) (n4 (l 3195163) (l 0x78834419a091) (l 0x6e827413608d) (l 14295916691))) (n4 (n4 (l 958547) (l 0x2cc06e034019c0c4046) (l 0x7002d00c0034) (l 15772155968)) (n4 (l 33539064504349) (l 1499191) (l 0x7e83741aa09d) (l 14967038111)) (n4 (l 0x13601f00dc04c016) (l 98967120789636) (l 0xfd07d03d01d80dc) (l 0x6002e416c0b4)) (n4 (l 9664495632) (l 3691241495) (l 0x23805c01e007403400c) (l 98966650126366))) (n4 (n4 (l 1335429) (l 16040714439) (l 14967070879) (l 16644333688)) (n4 (l 0x6a82d412a085) (l 0x26807401a80c8048014) (l 14430134419) (l 3162439)) (n4 (l 1466531) (l 16040714415) (l 0x5f00fa07a03a01b00b803c) (l 8389615707)) (n4 (l 14228357148) (l 3506485) (l 3187075) (l 235)))) (n4 (n4 (n4 (l 15906250925) (l 0x6a827412a085) (l 16107700288) (l 0x6682b411a085)) (n4 (l 1007723) (l 0x7883bc1ce0af) (l 3449251) (l 1949918)) (n4 (l 0x7e02400f8010) (l 8389615675) (l 2056315) (l 3691307015)) (n4 (l 0x70834419e091) (l 8121032807) (l 68725987057693) (l 235))) (n4 (n4 (l 35738222026805) (l 3383707) (l 14832738501) (l 3288719375)) (n4 (l 0xe106f03701b00a0) (l 10603749406) (l 1728691) (l 6913040483)) (n4 (l 0xcc056027011a084) (l 8255168603) (l 0x6f828413e08f) (l 12214689846)) (n4 (l 98966515908636) (l 3440955) (l 5839052807) (l 235))) (n4 (n4 (l 16912449643) (l 1958123) (l 11074183301) (l 53332555702301)) (n4 (l 3285391) (l 1941613) (l 0x1bc0a004f826812c08e) (l 0xa004f826812c08e)) (n4 (l 4094042157) (l 12080414772) (l 3490121) (l 6912532487)) (n4 (l 3375481) (l 3522847) (l 0x7303580cc056) (l 235))) (n4 (n4 (l 2080563219) (l 0x6082f417609d) (l 6107619411) (l 1220629)) (n4 (l 0xd604f025c124086) (l 0xf107703b01d00b0) (l 3293533) (l 68727329366109)) (n4 (l 15101321423) (l 47832446984211) (l 95118293082253) (l 57349)) (n4 (l 0xe106f03701a00a0) (l 0x66824411a085) (l 7449731143) (l 235))))) (n4 (n4 (n4 (n4 (l 3375385) (l 0x6082f01700a0) (l 0x6b834c18e097) (l 0x7e82f416a0ad)) (n4 (l 876643) (l 6778363941) (l 0x1b80bc050027412808c) (l 0x60828413e09d)) (n4 (l 0xf907a03a01b00b8) (l 3556941829) (l 0x7c02d00f0034) (l 68725718605853)) (n4 (l 860263) (l 5436465223) (l 10469269532) (l 0x16003081780b8050))) (n4 (n4 (l 56628540203047) (l 8389566517) (l 53332690001999) (l 14966972559)) (n4 (l 3506535) (l 1966147) (l 61029808365607) (l 15033262176)) (n4 (l 55531981545509) (l 1007667) (l 35738221912093) (l 0x7e02780f801e)) (n4 (l 0x6b833c18e087) (l 0x1dc0de068033c18c08e) (l 3473789) (l 16107421726))) (n4 (n4 (l 16040845519) (l 0x1d80dc068033418808c) (l 3318163) (l 3539301)) (n4 (l 2617434119) (l 0x16003081780b8050) (l 0x7783a41ce0c7) (l 3424537)) (n4 (l 0x6b02700ac01c) (l 1630279) (l 3375485) (l 14967087323)) (n4 (l 0x15602f015c08c016) (l 16980582645) (l 0x78834419e091) (l 0x7c02400f0010))) (n4 (n4 (l 1736811) (l 0x7c83041720b7) (l 68725987057741) (l 12684992653)) (n4 (l 3557007381) (l 0x70837c19e09f) (l 0x6082f01700b0) (l 0x5b82c814c096)) (n4 (l 6912794631) (l 14228373534) (l 3539273) (l 61029808136231)) (n4 (l 12885778496) (l 0xde06b834818c096) (l 6778560517) (l 235)))) (n4 (n4 (n4 (l 34638307647519) (l 0x7302400cc010) (l 565315) (l 1908841)) (n4 (l 0xee074039c18c0a6) (l 0x7e02d80f8036) (l 0x6f83641ae097) (l 0x6f835c19e09f)) (n4 (l 29139004465171) (l 6241787981) (l 68723839311901) (l 6376087579)) (n4 (l 7315628109) (l 1237015) (l 0x1f80f007683a81980ac) (l 417827))) (n4 (n4 (l 0x6f827c136097) (l 0x15602f015c0a4046) (l 6510223437) (l 3219847)) (n4 (l 0x7c03580f0056) (l 15033720928) (l 2072827) (l 1794253)) (n4 (l 0x7783a41ce0a7) (l 3293461) (l 1532077) (l 745551)) (n4 (l 0x7002400c0010) (l 3260711) (l 0x4e80f403e01e00ec06401a) (l 68723570810925))) (n4 (n4 (l 0xf107703a01a00b0) (l 991337) (l 3293511) (l 0x2cc06e034019c08c026)) (n4 (l 3288703013) (l 2080563207) (l 0x6e835419a09d) (l 0x67827c12208f)) (n4 (l 1204357) (l 7449747535) (l 0xde050027c134096) (l 16846282975)) (n4 (l 0x2f807d03d01d00b803c) (l 11879686309) (l 0x7c03801b20d4) (l 4362477585))) (n4 (n4 (l 12215148598) (l 9195012228) (l 3408153) (l 47832447049751)) (n4 (l 0xd605b027812e092) (l 3162479) (l 0xd605b025c124086) (l 3959873587)) (n4 (l 3539297) (l 86321394720901) (l 3211583) (l 0xa0010407c030)) (n4 (l 0x21804c016004001a004) (l 15906480269) (l 0xb001840bc050) (l 235)))) (n4 (n4 (n4 (l 3408193) (l 0xda05d0270136092) (l 3309867) (l 0x7382dc14e087)) (n4 (l 0x23805c01e0074034014) (l 16846119067) (l 11074117765) (l 0x7883b419a0ad)) (n4 (l 1368227) (l 0x7883841a2091) (l 0x5c82dc166097) (l 0x1a00b0050024411c08c)) (n4 (l 6241869907) (l 14228258832) (l 1581121) (l 15906611405))) (n4 (n4 (l 35738356211743) (l 15033172035) (l 3490145) (l 12684992677)) (n4 (l 7315529805) (l 15435874404) (l 16107618358) (l 0x7e83c41da0cd)) (n4 (l 0x6e82f414209d) (l 6778626117) (l 3408249) (l 35738221977645)) (n4 (l 9663963152) (l 2056403) (l 18790662164) (l 68723839311917))) (n4 (n4 (l 16912769148) (l 3178801) (l 0xa401a008c044) (l 0x23c05e01f007c02c00e)) (n4 (l 0x66827412208d) (l 3178773) (l 0x6a833418a085) (l 15772336214)) (n4 (l 0x70834419a091) (l 1695823) (l 1335396) (l 1433647)) (n4 (l 3359007) (l 0xfa05e02ec16409a) (l 99517413499013) (l 52231030431767))) (n4 (n4 (l 12080144436) (l 14362173526) (l 99516339626131) (l 0x13601b80c804c016)) (n4 (l 3178813) (l 14967038159) (l 2056437) (l 16108036326)) (n4 (l 0x4580ac03600f005c024006) (l 1532079) (l 3408169) (l 0x9401a004c024)) (n4 (l 3288653861) (l 0x7883041620ad) (l 0xe00508278138090) (l 235)))) (n4 (n4 (n4 (l 0x7e82f416a09d) (l 1204359) (l 35738222026781) (l 0x6b02780ac01e)) (n4 (l 16107405340) (l 0xde06c035c1a40c6) (l 1812111379) (l 0x7c03000f0040)) (n4 (l 0x7e83841ba0cd) (l 0xea05d02b81580a2) (l 52231030431771) (l 0x13601f00dc064026)) (n4 (l 11745419407) (l 0x70837c1b20a1) (l 1736739) (l 235))) (n4 (n4 (l 4228243495) (l 0x7002700c001c) (l 3244337) (l 958515)) (n4 (l 33538661834773) (l 647245) (l 0x2cc06e034019c0c4026) (l 0x6b827c12e087)) (n4 (l 1433773) (l 1335363) (l 0x6f835c18e097) (l 7315497029)) (n4 (l 1531963) (l 51131384569877) (l 0x1e80d806a8348188094) (l 235))) (n4 (n4 (l 0x4900c80340160094044004) (l 3506553) (l 12885426211) (l 2048222)) (n4 (l 11208302727) (l 2072701) (l 16712114357) (l 16040452263)) (n4 (l 745549) (l 68723570860061) (l 0x6082f01600a0) (l 15435874371)) (n4 (l 0x6082f41760b5) (l 9664552976) (l 1794139) (l 235))) (n4 (n4 (l 1859763) (l 3244399) (l 12685025453) (l 16644923512)) (n4 (l 3178861) (l 16912449571) (l 2056411) (l 3293535)) (n4 (l 33538661785629) (l 0x7002780c001e) (l 1433763) (l 3514795)) (n4 (l 10469531676) (l 3506487) (l 0x7083741b60d5) (l 235))))) (n4 (n4 (n4 (n4 (l 12886237248) (l 14430150867) (l 6376005711) (l 0x6082f41620a1)) (n4 (l 0x7c82e416e0b5) (l 0x6002d8080036) (l 4764917767) (l 0x7302700cc01c)) (n4 (l 0x1fa0fa07a03b01b80bc) (l 1810525) (l 16175194287) (l 0x5d827c13a09b)) (n4 (l 0x5900e80680328188088024) (l 8121032807) (l 0x26807401e00d4064014) (l 68723570860085))) (n4 (n4 (l 0x7c02d80f0036) (l 15772467302) (l 1736804) (l 5436448837)) (n4 (l 15033172003) (l 0x7e83c41da0ad) (l 0x5900e806c03401940c4044) (l 25840603766799)) (n4 (l 0x1e80bc05c02d4164094) (l 0x6b82dc12e093) (l 0x1c00df06d035819c09e) (l 3473689)) (n4 (l 3326245) (l 16644907238) (l 9664225296) (l 5436448781))) (n4 (n4 (l 0x7c03801b20d6) (l 16845856923) (l 3178789) (l 0x1e80b805a82c8148094)) (n4 (l 876644) (l 0x2b807c02e816809801c) (l 59930162520101) (l 3288719399)) (n4 (l 3293515) (l 12214632502) (l 0x7e83741b60d5) (l 0x70837c1b609f)) (n4 (l 1335331) (l 3556941843) (l 14698602707) (l 0x6b02400ac010))) (n4 (n4 (l 16643981412) (l 0x7c83d01d00d8) (l 13356032135) (l 30239992635415)) (n4 (l 4228341787) (l 0x5b024006c010) (l 0x1e80bc05a82c8148094) (l 0x5b027806c01e)) (n4 (l 0x6a82d412a093) (l 0x70830414209f) (l 0x77839c18e0a7) (l 68727732019293)) (n4 (l 99516339626117) (l 6376087635) (l 0x7002d80c0036) (l 235)))) (n4 (n4 (n4 (l 0x60828413e091) (l 14228570166) (l 3288719377) (l 0x7382dc15e0a7)) (n4 (l 6778429477) (l 3244315) (l 0x2f807d03d01d00d803c) (l 50031738740763)) (n4 (l 4362477615) (l 0xfd07d03d01b80bc) (l 0x5c02dc1640a6) (l 16779165918)) (n4 (l 34638576148511) (l 0x60828413a091) (l 1728595) (l 10603487262))) (n4 (n4 (l 3277119) (l 1105927) (l 0x1a00b00488238118088) (l 0x2e407a03a01880a4032)) (n4 (l 0x6b03000ac040) (l 1679437) (l 3440961) (l 87420906365063)) (n4 (l 7449600047) (l 16040911055) (l 3424633) (l 1613893)) (n4 (l 3375401) (l 11879702695) (l 0x7e03000f8040) (l 0x1f80c005e82e815809c))) (n4 (n4 (l 1351843) (l 7852564533) (l 0x2d807c03681a809802c) (l 11208417415)) (n4 (l 8254890043) (l 6912860231) (l 0x70837c1b60d7) (l 0x4c807403601a00cc044012)) (n4 (l 0x5e82e416a0b3) (l 16107880534) (l 2039929) (l 15772074038)) (n4 (l 13221798021) (l 0x70828413a091) (l 0x7883bc1d20d1) (l 0x7e03980f8066))) (n4 (n4 (l 2007251) (l 0x6082f416a09d) (l 0x9401a0060024) (l 3473717)) (n4 (l 0x1e80dc06a8348188094) (l 0x7c83d01b00b8) (l 3162463) (l 0x7303800cc060)) (n4 (l 1966180) (l 0x7e830417a09d) (l 0x1e80bc05c02d41640a4) (l 0x1e80dc06c03541a40c4)) (n4 (l 0x7e03e00f8078) (l 0xb604f025c124086) (l 0xbc01e40e8068) (l 235)))) (n4 (n4 (n4 (l 16040452239) (l 0xb001840bc05c) (l 87421711769747) (l 3211569)) (n4 (l 1859795) (l 66527500755045) (l 3178845) (l 10134610055)) (n4 (l 88521223348365) (l 0x1e20ee07603a01a00b0) (l 0x9401a0060026) (l 13221601413)) (n4 (l 13355901063) (l 0x7003000c0040) (l 6510223377) (l 14967070935))) (n4 (n4 (l 0x7c83041720b5) (l 3557072901) (l 8121131109) (l 0x1b80bc04e826812808c)) (n4 (l 3408215) (l 860261) (l 0x7883041620af) (l 3162371)) (n4 (l 10604077086) (l 53332689936415) (l 5436399685) (l 4362477613)) (n4 (l 14027448519) (l 10469802012) (l 4228259887) (l 0x7083741aa0cd))) (n4 (n4 (l 3440993) (l 0xbc01e40e8068) (l 0x60027808001e) (l 98965710602256)) (n4 (l 3375457) (l 0x204042011004800c004) (l 155653) (l 3391797)) (n4 (l 0x6b82dc13e097) (l 0x5c82d4166095) (l 0x7302d80cc036) (l 1794255)) (n4 (l 3522845) (l 35738356211759) (l 0x26807401e00d4064024) (l 1368103))) (n4 (n4 (l 12282405043) (l 68723839311931) (l 0x1b80bc050027413408c) (l 0x6b82dc12e087)) (n4 (l 0x70837c1ae0cf) (l 0xf107703b01d00d0) (l 0x4d00e803c01a80c8048014) (l 56628540137479)) (n4 (l 0xde06c035c18c096) (l 1826911) (l 33538661720085) (l 0x70837c1ba0d9)) (n4 (l 0xfc07683a81980ac) (l 29140480991253) (l 53332690001951) (l 235)))) (n4 (n4 (n4 (l 1335431) (l 7047012421) (l 88521357631633) (l 3195157)) (n4 (l 2483200005) (l 15101321435) (l 0x6a827412a093) (l 0x5b827c12e093)) (n4 (l 1482805) (l 0x25406a01d00b8058022) (l 14362116182) (l 1941739)) (n4 (l 0x110028004401c00c) (l 6375989319) (l 6912925767) (l 235))) (n4 (n4 (l 3506497) (l 0x70837c1ae09f) (l 3277149) (l 0xa401a00a0044)) (n4 (l 1543675923) (l 8121131061) (l 0x5b827c12e087) (l 3350935)) (n4 (l 0xbc01e40e8068) (l 15101321375) (l 0x11002800c002200e) (l 15101321431)) (n4 (l 0x7e830417a0ad) (l 3408225) (l 0x23403a00f0070036012) (l 235))) (n4 (n4 (l 1302559) (l 16980598971) (l 1532067) (l 25233924212)) (n4 (l 0x7e83841ba09d) (l 16443416757) (l 3539303) (l 1630403)) (n4 (l 0x2f807d03a01b00b803c) (l 0x7302780cc01e) (l 9597689991) (l 6510223439)) (n4 (l 12282388627) (l 0x6a82d413a095) (l 0xea06d03381980c2) (l 235))) (n4 (n4 (l 0x7003641ac0d4) (l 6778298373) (l 53332690051153) (l 2056371)) (n4 (l 1966243) (l 3359063) (l 53331750412305) (l 96217938911367)) (n4 (l 0x2cc068033818808c026) (l 14362001475) (l 7315365933) (l 7449485359)) (n4 (l 11208351879) (l 0x23c05e01f007c03400e) (l 8389566565) (l 235))))) (n4 (n4 (n4 (n4 (l 6912598055) (l 3691405331) (l 0x7e83841ba0d5) (l 0xa401a00a0046)) (n4 (l 15436775526) (l 3691421747) (l 811075) (l 15033204832)) (n4 (l 1450033) (l 3490073) (l 7047274597) (l 1417261)) (n4 (l 52232641437727) (l 0x6e836c1aa09d) (l 3408231) (l 3342663))) (n4 (n4 (l 3547567) (l 0x15602f015c0a4016) (l 0x7883b41d20b1) (l 68725987057755)) (n4 (l 0xde050027c12c08e) (l 3326235) (l 1761367) (l 0xd404e0254124084)) (n4 (l 0x6b02d80ac036) (l 16040911023) (l 3506533) (l 0x7883b41d20d1)) (n4 (l 10134659219) (l 0x1d80bc05802b414808c) (l 53332690034775) (l 1966292))) (n4 (n4 (l 876635) (l 3359035) (l 16913399932) (l 0x70837c1ba0a1)) (n4 (l 16107307024) (l 16175194343) (l 1007715) (l 0x7302d00cc034)) (n4 (l 2007157) (l 18790662164) (l 2007219) (l 0x7e830417a0b5)) (n4 (l 0x7e02d00f8034) (l 7047274597) (l 0x2b806002e816809801c) (l 0x1a00a00488238118088))) (n4 (n4 (l 0x6b02d00ac034) (l 3260747) (l 4630683653) (l 1843297)) (n4 (l 3342701) (l 0x6082f41720b1) (l 14966972615) (l 0x5900e806c03401940c4024)) (n4 (l 52228882882575) (l 0xc105e02e01600a0) (l 0x5680f405e02e016c0a401a) (l 0xb001840b8050)) (n4 (l 12885450816) (l 16643981419) (l 235) (l 235)))) (n4 (n4 (n4 (l 0x23405a00f0070036012) (l 0x7083641ae0d5) (l 3959857203) (l 16175194319)) (n4 (l 0x2bc05f02d015809c01e) (l 0x5b02d006c034) (l 3441021) (l 811059)) (n4 (l 0xe106e03601a00a0) (l 0x26004001880b8058010) (l 16040468655) (l 68726792429613)) (n4 (l 3211631) (l 12080930868) (l 25233924200) (l 10604019742))) (n4 (n4 (l 0x1b80bc0500274134094) (l 0x7c83841b20d5) (l 4630814725) (l 0x7882c415a091)) (n4 (l 679987) (l 1614019) (l 3211591) (l 0x12803400c004c024)) (n4 (l 16644964472) (l 6376104027) (l 0x6082e01600a0) (l 0x7c02780f001e)) (n4 (l 59930162274341) (l 3211535) (l 12080021539) (l 8255152219))) (n4 (n4 (l 43432789811215) (l 3375461) (l 0x600240080010) (l 3178821)) (n4 (l 3211559) (l 3277077) (l 53332690034719) (l 3211615)) (n4 (l 3408201) (l 16643981347) (l 0x7c03001720b4) (l 1712209)) (n4 (l 0x23405a01d0070036012) (l 0x7e03580f8056) (l 1548349) (l 3422724115))) (n4 (n4 (l 0xee074039c1c40c6) (l 3375413) (l 0xda05d0278136092) (l 1417379)) (n4 (l 0x7083741aa09d) (l 3691372583) (l 4228341811) (l 5839118407)) (n4 (l 6241755205) (l 1351717) (l 16643981379) (l 1335403)) (n4 (l 50029859676187) (l 35738221977629) (l 235) (l 235)))) (n4 (n4 (n4 (l 4228358203) (l 8121032805) (l 94569074278532) (l 0xe106f03601a00a0)) (n4 (l 0x60027008001c) (l 0x1800bd05d02d015809c) (l 1736771) (l 14698586323)) (n4 (l 0xde04f826812c08e) (l 5838659591) (l 18790662164) (l 2293780)) (n4 (l 1892455) (l 34638307581975) (l 0x7e83741aa0cd) (l 56630687948871))) (n4 (n4 (l 0x6e82f413a09b) (l 0x13601f00dc064016) (l 10469859356) (l 3691175943)) (n4 (l 96217938927759) (l 16644735096) (l 0x70837419a09d) (l 0x7e02700f801c)) (n4 (l 0x29406a02d0138098042) (l 3506473) (l 68726792364093) (l 0x23c05e01f007c034016)) (n4 (l 0x5e82e416a095) (l 0xc00508278138090) (l 68723839311925) (l 14228553780))) (n4 (n4 (l 319523) (l 0x6e835418a095) (l 2293782) (l 0xf107603a01a00b0)) (n4 (l 5436465169) (l 0x6082f415a09d) (l 0x6f828413e097) (l 3473751)) (n4 (l 0x1a00b00500244118088) (l 0xa00104078030) (l 0x7c83841b20d7) (l 893035)) (n4 (l 3227955) (l 0xe605b029c144086) (l 14363033686) (l 3342703))) (n4 (n4 (l 3691175955) (l 0x6082c415e091) (l 483375) (l 7315267629)) (n4 (l 14228652096) (l 0x5b027006c01c) (l 53332555816989) (l 47834326425623)) (n4 (l 4094124059) (l 3244397) (l 3252619) (l 0x6082e416e0b5)) (n4 (l 68723570810909) (l 0x7c83641ae0d5) (l 235) (l 235)))) (n4 (n4 (n4 (l 16107962464) (l 2048238) (l 819267) (l 2007267)) (n4 (l 1089541) (l 14027432133) (l 0x7083741b20a1) (l 0xee073838818c0a6)) (n4 (l 0xd806b834818c096) (l 1957999) (l 29139004465157) (l 16712114389)) (n4 (l 0x70830414209d) (l 0x7303000cc040) (l 12550856883) (l 2056419))) (n4 (n4 (l 8121032805) (l 0x7e830417a0bb) (l 3154436111) (l 3424585)) (n4 (l 0x7883bc1ce0cf) (l 0x23405a01d0078036012) (l 3539287) (l 0x7883bc1da0e9)) (n4 (l 5838659603) (l 0x70828413e09d) (l 15436374118) (l 0xb404e0254124084)) (n4 (l 0xf107703b01a00b0) (l 86871887822876) (l 0x73833c18e087) (l 0xee074039c1c40a6))) (n4 (n4 (l 0x7003580c0056) (l 0xe8073838818c0a6) (l 15906349229) (l 16108011622)) (n4 (l 3244301) (l 811043) (l 18790662164) (l 0x66827411a085)) (n4 (l 1106053) (l 13355835527) (l 14967070875) (l 0x6c83541a6095)) (n4 (l 0xfa07a03881a40b2) (l 0x7e83741b609d) (l 1966187) (l 16912449603))) (n4 (n4 (l 3490065) (l 0x5e828413a095) (l 15906480325) (l 3277079)) (n4 (l 13221568645) (l 1409392645) (l 0x1f80e006e836819809c) (l 3288702993)) (n4 (l 35738356146207) (l 13355786375) (l 0x6f828413e09b) (l 16980549845)) (n4 (l 0x7c83d01d00b8) (l 3391869) (l 235) (l 235)))))) (l 235))
set_option maxRecDepth 524288 in
private def pNeg : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4a548bc472b889a2594db6998088e74ef423981708bb72c94cb0915d38ba0bd44b6800927425334a9c86c30b4a1734bc685da8e475e141ee9065328a1c8c50a46d3964a65848ae9c5d05ea25b400493a133ba11ac36983ed267a134c2e686c3242a1af45684723902a4ab4d1c81d50efa2c748f8471b8e162152389d539373a6fe46de825a8e173754b284703a33a717237dd2cd2aaa2c74d1c46f3b3ba11aa375d19d0b491b8e6de9dcc8db76774369dd5d1e620fb423546cbb41a55b2361c3b132c245743ac46bbb3ca71720d1cb2d03451ace54a93608d5735b44a446a396ea3dd490697208d376b94f284693ae9a3a722f9dc5d0cb64574dc285f28d177a145be9b9d23091a0e596915c8cf777746ce4673aa0a7782305d2ad26c2182cd0c466bb2e2198e2e19dac8cb70774a82937c8ca70f14038464b902a5e149a28f75186a6a841da99f523fa4e5492c4643a27a41d412e45eb87626584e2e915d28aa5414dc285ea8c77141427246339e5a1b82315c3b132c24cc42e19c5d22ba46d41f48275248a6374311d0f91679186e0c9828b38ba46d4309d9e51b7a4e52305d2512ca20434301de55269117ee0f2937c8be76374e5045eb861a178e2e685dba1f267f22e1c3b132c2170a2e9ddcd38da27d4dd69eb88b9731f46ea9c348b87457472e94548b774cf442a45b3b70a71722d5cecd08f9168e8e697d88447088cc7a459bbae24832205c40b1019044e08997548817102ca5e4593a68a6a822c5d9b526b26e72201d1ed0805160e09199748af74074efe8c49255a76d48fe9a988ae717942b5daa53589154e9e685528ac76e7430a9d5d33ba73b407d412b9f7a04aa2adc1232909154ecfa878528927ad424a454b819a66b446e45439f7a5b74d6e412b8256357229ddec5319260f4d348cd938210d2e296834a8a676bd454e452bb5ea1a52291d10d37d9146e88693e48a274434896450ba21a32b224dc365093511ceaee84728a07577438244fbb15a61d2279d7c5175913aebe293b489c75f14de244dbaf8a2612269d7c52349132e04e90a4898702743aa44bbbbda07f2255d2650955128e06284a28917239424544b391ca1d32255d9053169128e1d2959c8937267426e44939dca5ab2245c91d2d5911ce3ae847286976ab41a54483806a203206dde4501b5072ead281ca82672af4099447bbd0a05b2239de2d366911aeeae913488c704d46a2445bb8ea58b2229dc752749112e2268f5c85f71fd417d4443ba3a203221dd4bd1f522032219dc8d335a28b2215ca2d285a2f72211d9750837048ced64413813a3d921f1c3e32979102eb6c943d24a1100ea1e9ca887f73654a5e43f386da1fd4ed24383870630721f5db2d1d190f8e75a8f2487b731f443e43d390fa50d4a0a8b1d08890f2e16e829c878759d4c9643bb9f5a13921d9dc1501790eae68685f487476a941ea985c87374e141a1439391ea61721c5daa530b90e0eef6949c86875fd4e1e8a0d2b8a0d0cdce437ba97a4b54658880c86e756a48a6436b83aa125416c869d22ca1ce206dce2d01b50d8e1b19564861703641854363bbda0a321add715266a29b21a9c83d0ba10d2ea569865237a2d74c6a43438082441219dd5e524190cce8a487f11a8a41749b698cd092a33140ea83ac865772143fe432396ea2b7218dd58500890c4ea5e880d36f10c2e5da88bd3db90c0e2089c5c85f719b4e8242f3a85a3572175df2d1ab90b8ef968d5d01ea77b4b2a90cd3b39034e069975485b703341e841e390aa67940f185ac85a767941da42cb9e2a4df2129c25322b90b0e38680a32f59042e60e810b2c290aeeaf29c4c856703ac1e842ab981a7172151d9e5182a4c1214dd9e526f90a4e95a828ba4ca6c32141d8dd22b909ee0268d5c84e74154a96426baf8a6b545aa4263b8ba004cece425b994a4e52129dc953921092e16289ac848754e429e423bb8ba1602119dd9d02f67a92115cad50b69088e0bd9d9c843770548ea4213acaa6552105c1513eb9080e5f2812d258a1f5200dc01b38b907ee8d69c5c83e738b48ae41ebb41a52f20f1dc5d32c100ce112803283b72f5425887d483a7028c42a4043808621520e5db75025a2f9436a9a4d2ee9070eb0a80d381a652120a9c1530e59030e061885483772154065948483670d34f8e41abbb3a010e021872c834713745aa9da91849066e60a83b483274994cc2418baf5a060ec0e817b82aa05ce93298fc82d736f4d5e414b82965d520b1d98524ca4ad20addf2d1c99054ea42808381063ff20a5c72d015648f2075c0eb2909050e22685c5070a06b209dd51d2a8904cec2e843d273a7434872977482572554091d2b502374994a5a411381a63572085dded1f89040e0da847c81f731d426e904d221a1452079d10d2c8903ae88c96a481c762b436240db804a2852069c08336a9032e07a83a0818722b4051c0a317e902ee782861481670674fa29edd102a6d1499240aba4ca0c12051c8e506a9026ee8e82408127137475e8bb0811731b4a0a90c481070314026407bbb0a72f46ca9a6c80e74db4bc287b480d70d947564063857a05147de862880b7457444e90190019014e7d2920d09a1012e28290e531a9010e77a9d408077003488c4033afaa00ae8ae8023801a23945fa870c80372154009db0d24ca0552005de5d211a22b2001c0cd2909) (q (ReplayFast.packedGroup 6 0x6274b32963d164a53344b6811b2a7200249d0878b0a361f0c60a966522b24e841d89961313a11d4361876b09c6717436d870313b1138e0ee8f452aa2138c3819dcd0c2a1694d8a99951cba4c74cee94dd123230f4249985501c600f23e1c4cb07626584361915d2aa2456423a87c3206a7734e2e82f50c462ff4381861535ca794419e8ea52f0203cc9fa85cd027a19d23e1c7c30e06773430a85a5362a6b94cee9e51187a1e8487647c3a2b211d4271451b8e961a2c3c58c152cca58f44b6800927424354a66953922b22c941d8996132e211d421a9cd50d86146c3b587c30e0677342d2881b9cba5374a4247c383ba134a28dd63d164a658428d915c8eb72754d9294848a3758f459286c321aa3054b3294cd2a7245644b6800927420ec4cb0997108ea136c271c6db38b9136eaa893550e06773430a85a535ca5374f289485067a3a94a2880f3364a17323f5dca10bc6132466a87eb0e574494bd646db85ea188a3c5cc152cca58f44b6800927424354a66953922b22c94cb0989d231a11d44fa915d38ba679417a92450c462d3490a981d15a275d4e5a8f310f1606320a1dd95262a2702345c74b182a4354b1e94cd2a721a2c0a1902d243a7df436d92948d172fb434586dbaf0a4ab45b295448287050cb1e896d00125334a9c8b2507626584cb8964d0e96435423a86db168a361439586c30b2213ac0ee84db0e067734e2e85a53c4a6e1437983ed104a138c28d8b15395a1d6a26dc59139aa10d4e509de1073a1bccdce820d0f623414a42906d09a51caee6a84351b7a27d48ae9c5d03ba63747a299e51cf24504b9e94851a0a05c40b299e109a91b6e0a1963d299a54e459283b132c210d43a590d50db61b0c2c8872b0e0677342d286150de66b941f684db3ca11cae21a84eb21aa58f4a6695390b222c9436183b132c27734e2e82f539423b841ce833d0de61bee4209e5089d71dccb1e46dbac7a25b41d08b2532c21d2c23a89f522ba717436d8c2d09d65eb236dd63d12da0e843a586db2f5a75d437d47eb8d0639e40b89b25290a17747fa46fbac7a2c94cb0915d38ba0bd4cf28e2d13ea36f43b28e51182a11d437d86830bb643e459e87eb099205943959ce48df738b42f187d30df60144395c1d51fd26e3439592508df71bec174478b96ea006236dd63d164a65844b68009299a54e43a590d523ea1e2c36d47d3b5ca12a236dd15d38ba1b6c385816482871d2c0a187d321aa13d43b28e51164a1dac7a2968107627734f12876b1e8a3054db080508fa7050c3e983291c5a1f0cfaa90d510275804ee647d3a2ba43543fd4143982a43546de814309ea2c943b299611ca24574e2e8f4533ca5a043e99df890171e4cb1e4143982a43540a188039c5a1dea3fdc32112da13d23f9d6d531ca65320a1c329028632a4b5a8015328a5e149568c350dba48c236dc2f5197a1b6c37581a289d70bd465e8aed32ca188c9228b2d169a13ac11e47eba7ba49123f1dd5d0de605441ce46db8c5a1b6a3edd2953a3a60423e9d7853a3a16623e5c1b9093639e487a950516291f0e0ea9b8c8287050c65496b520ca71a22edc6830bb51eeeeee97853a3a0b623d9ca712aa91eaebc29d1d26c1050e0ea81432d6a0054ca2978533024e52375c9f50dd51e8ed72929484b736f419687cd13ea39e48768c3d2daa096ce36479b859a1bca3c9d96116491e2e73a981c8f073d143bdc4f50ee72c943b5d96122b91d8ebc29d1d1cb11c8e39196b48bb727d4e2e915d05ea7282269c62338b9050eeee814308e2450237dc6fb14591d2eb1e896d07422154b1e874b12da0e84ece965509a51a6eee6869b0c29188e311924489a74354b1e94cd3a82712459283b108ea134c21a99a10a274354b1e94cd3a821b4ca9c896d07427674460901523c200243b28e51164a65843d881510a1603cc2899f5d3e124e84e2e915d01f60bd4ee2933d0e5a50b42ed924489a758f459283b133424354b1e94cd2a7275044b683a13b3a230420e847509f67534efa9b1521aa58f44b683a13b3a74f40e09015299a75048f08b2507626584269933d03724574ee681e5165a27d473c44d389a633b4c62879d2d2a2b9456480352ad9134e80a90d52c7a5334ea091e112da00243b28e51164a0ec4cb088913b8a2e948ae9dcd09a607744fa86bd31ba31c4e509e1d0eb76aa456844d392da002459283b132c271748ae9dcd05ea27d435e85e3242a2b4227dd63d12da0e84ece901521aa5334ea09c4923c200243b28e51164a658461e891930aa253463286ab09f6134c27184f3174a7c24a9293a138ba4574bc082f5248a4cf42eddde52f1a17345688c7135511b4e4ea89488e9758f44b683a100122c94cb0811b08ea767442a8dd5202a1d0c88e816517da7df464288150e965ad421a9cd50da642b4e2e915d05ea38b4c6e8f451f1a22446869c2d19ca2b44bc690f93bc22cf43d892451a0a6eb483684928da758f46ea911d0e965ad4e6a8435102a2dd4fbe8bed02ca40544b68009164a6584cb894cd21aa11d48569c5d22ba1b4ccf282f51c5a3e346868ad12f1a068c99e8f9519ca176c6de848d3e725cf4a42847337f1068e0d188908ea7675464a94b88e9705345929961083a0be4516965522ba11947a29c8d006a3ac47c2956c8e8758f44b683a10e351cee68287b08e67224411e820d367a) (ReplayFast.packedGroup 6 0x77a499e914d19b261b4686983d07d51cee5ba885d056a58f44b683a110aa2c941d89971030a11d439d451394ca60d4f7e47c3886a73543d8473b8e76048ced687c32e7a7b3428685131eea03b40b59f388e772174b1e896d0742215421a9cd50a25192ea0a99808c571d2ca3a885d2c7a2c94cb0999d022a4574e2e975d05ea679442e82b52c7a25b400494cd3a8254e459283b121aa27346fa81851a6a11d45ba80f9260a72d412a914d31ea485470690ad0c565d94d7292950c2a36f44fa9f390db67284b9e839d0992048c37993dd3b8a1cb2315cd0d0cba2c74d549a7d257a7d54d148ee08e9724b43a545c390aa14ae009915c8e971d2c29585c30c563054b1e8b2532c2192c39d8d148c5758f44b683a100122c941d8996120fa461423a9b61120a45747168ca91a2a71748da828303ba09d43159ca12cca76743c588548e6768347588fcd2ad9170e29580a50e9658f459299713b5a048cb9e83b132c2170c345915d28aa3454a8e84e39c5a17aefaa9b8c8d576bb4d5a9a69345a5c349b296c5389917cec5e82a5210a31b2359d785301a1aca295c52b21aa1d2c23a963d164a53344b699610762750400483a12a226f44ece8855202a17cc9d090ad22ba71748da94550bf638b418682f5141a7284ef086ab040a09ac99e8f4519527394264426bac7a2c941d891b5141a25b41d09d9d215a6f44a88800927425154cb0915d061a717417a826b07da4354a669d4110aa4054e509de10d5611ac77092bd2a7217acf128bbd35522b4424684e3023a1cca271d63d164a0ec4a889bd112da00249d0945532c245741869c5d05ea39e4e5091b5141a67941d09d9d215a215480a94cd21aa138c26481712e7a0cd47ca87128d570ec4a2a951123c21aac26487b1267a2ef42f540e3baba083494a44938bfa76b23e1d42d0245026ee04996c8d8767d4cb645f38e9611d42f98b75040a0f74091942d0d8517ce295874b0be6026c3ce916d0f1a1f0cb9e84e3ac7a2c944b699610762130c1d0915d38ba6f448da94553b3a215418682f5141a42b4eba96551cf27284264837d385a1eb4ba247c38d162c94b1e468bb2c20ec4345409bac7a2c944b6997132c20ec400483a13b5a4574a8893a110aa170cfa685ea8be71d2c23a86c30be61fb404d46c3a4ba026eb1e8b2532c20ec43eddbd10bf517ce23a8f750be636f44fa9f392e7a048c3ce963d164a146ecb083b10bf5048e6ae81232c7917ce86a84308b37166cf9c406bb41a46f2345dc5d236a679451c452b8a56305486a874b0d1613d459294cd12da65841d8953900120a0ca889bd100d608142f993dd32ca196c28d87db1dc24af404d9c5d28aa6794f128019396a63d48a69d753551026e102809b19091f6e816921d0fb67df228dc20505061e743c683dd1cf206e4eba9c5d31ea679428d45f3b7a211d42f946fb963a08b2345c52b0e9601ac194806b182a1a2a391d8f510e1194ee2e9f508d1707543458ca93bba38b4a1a915d3eaa725446894548d170814b5a83dd102a1a2ccea8c950ca64c1491687228d17651400a868a8ca7194c1ee406b88ea5994b1e8b2512da65841d8800937a217ce9d085fbaa2251548ae9c5d061a1b6a295c74b2c7a2c94cb89dad0b8658f459299711aba5cf44b68009299a54e4cb0964d21aa11d429585fb0be64e8403545f3ac7a2c94cb89dad076217ca2fdc1652aa25e146de86bb3e7101aeb1e8b2507626f44cb88d5d3b5a0174a88996100d61a0c2fd8a0d236917ee41087b1079a778421295050bf514aeb1e896d00124e84295406bac7a2c94cb89dad1aba017472283b12a2256b405a945100d62834afa9abd0d861bea295d63d164a65c46ae94cd2a72305486a918d313a5994a6e852b041a063486e9d512529146ee5a80188a5758f459299711aba7b34cb0915d2c7a2c94cb89dad076214ac2f9c0ed28a914aeb1e8b2532e23574ed6805d076254444b683a101f65144ad6852b023775d4bd6452bbe9a3912281d9dd22211d2e3a585030a56046c325d63d164a25b4cb083b100120e8442a9d9d22ba375484a88151c5a192c7a29e3d03ba38b4141907d230a728413e9c5d0be609d476a9dcd2e927894ac48acd098a3e323c5cdd50c972c14325411b814a3454b1e8b2532c21cee0f98ca88a5758f44b683a110aa76746ea963d12da00245929cd50a551fae13a9dcc8a57425440a996120fa461423a81f31f1a192c6868b05229a14ac8ae9c5d0e060bd423d86c33941192e84a88151f1a3434856914d0e064f42281c74b0b6a140c482864b2129184ecb086c30c267172325d785182a192c3f5809b01491fae60a907d230a0c54f96843539aa58f43a28b2532e265848ae8f4503ba6374f1e87eb1daa7174dc28eed3bc21ceca4247eb902a01b483a86a28c97305468a864b014a74743dd876322ca6a8454a86e08c9741f418a8475086a7354b1e8b2512da65c4cb0841300120e843258ed527ba65948ae87eb3bca4854361847b303a4454eba8f308fd741f48c2831538ba0bd4dc287ea8d170754bc292ad0efa30d48f899811ed1192e036864a8a0730543a585b520fa461418a841d08ea4634c4e96652c7a425476a8b2512da2dd47ba996100120064e5a98f5229a74f4eba915d38ba06e490a86db0a0609f4d549de90cba47f4e2c474ba1aa1d2c60a868b231a))) (q (ReplayFast.packedGroup 6 0x192e3a584bd055a1a2c325466385164ad4a424533b2c21aec00c464b80e61ed4cf699c524a2192c305418383067672375c8151f191a2e3a5819515aa1a2c3a59a6d055a0654375853310aa16b4cb886630a665fd442a8ef53a821b4c2d69961050654e4ade8f9d1a7a10d4e6a82230f86196c0b888c107e275d48ae8ab91e8a0774ee28e792dea27d438180bb094514ceade8f9d1a7a11d460a9665231a627456e868516ea3dd400c9cb502f675d455c84c90a661aac3e185fb0fb67b343d846ab93aa31946829bad290a5a9495a848b051645747a281dd00791bae3a5868b168a3614d3681952fea12f415695bd33da3e7469e99c50dd61aac1f99d3d202a42b4b2a824b3e1a5cf4a169ecd0d0a17ec041976d267a72f456e8b750be6166a2fdcbbd1eaa17ea1f9dd9d0cd616b2125d0152fea3574b52804d223254e4ea088c10e5a15d46469dc5387a020c4488bbd10a11aae3a58195055a69b434586eb2fea12f4ade99ed1f3a34f420e9f2d086a7354f8682233a7a405485680832eda771499e9cbd10365cf4a16868515ba166e83a8b751eea166cf9c932d0d5675c4125855c90375fd43968a4532e265841d894850506457468281dd1cba05c4d148e7884475fd4ade8f9d1a7a767411186850cb750b42d68ef532e265842619d4100060a0c32d86d30e5a1f0cee283f13bc22bf4dc2824c8dd75fd4ade8d3d08ea3054b3291f515ba1a145ba8101396a63d4ac6853d32e265841d8953905064574e2e86db13ea1bac40d9dcc8d171d2cd36868b07e517eeed6816328a90fce3a581952b7a11d41f988550b5a65c4cb083b10bf61d2c0ca97f507e6215477a9d410da654e42d683b132c212f41568f9d1a7a11d421a9cd50f86514428580f3067a148ca16915d38ba0bd42558683248a27d4381869a89570bd42e69de52489148ee6a8d3d1f3a0654bfa88551dea750436984353e5a7c3420e85ad32c202540ea95bd33da010c2ba94653b8a2d94a9280fb15ba35345ba88150efa47c458e8e853caa4d247628c55324a07ccdc643f38e960654bfa95bd1f3a34f41f9973d0a4640542558d5d215a013495a9d410516064c396915d38ba6f44ee282f5034512ae29190152e7a02540ea82ad2fea56f47ce8d3d08ea10d4e6a90ad01063e54ee2933d0e5a72f4522923d0aaa65c4cb083b102e66e34a42915d38ba7d5417a9dcd08e627d42f19215229a1234255452389b6148a1f9c74b012a075425e819507e6148c85696553e1a1a4c342942d1aba4ad4191861a8d270254291901503aa6294349933d2b7a3e7469e847515ba1f6c5ba89d53d9a186c07d92b509251a4e6ea82ad2b7a67b47ce99c5397a2244ba4855520ea5db414e952d356a0b74d969c150e724d246368dad349a62f43494613816a3912291d5bd08ea76742d6997132c20ec42fdcd5d37a250b42fd43f38e9602540ea81952fea56f47ce8d3d086a735426d901507e61a14a1685230106771499e872d148a65848ae9c5d05ea6e1456e85e316ea184a291d42d202a5fd42b695253d2a15d4522997109865214ba2946d072a08f429187c287e74054e9e874b3e5a7c34e6a8435083a37540ea82ad032a5fd425e95bd33da3e7469e99c5215a020cbb6933d397a155483a952d371a0a74e0a82dd365a0fcc63693492bca693474e43f3bae215741f9824a810703ec44886d301061d6a26ddcd5086a5fd4ade8f9d1a7a76742d68ef532e275043698df1016a088c342942d0aea1cb4a4295253b8a391466a80fa844734f47ce97f53b3a3bd4ea086d30f86142c2d6996108ea6294111915d38ba1c0c17a92448d171d2cd3681952b7a67b4ce284752cca1a14345973d01e21f6c56e82ad182a59943428f7516ea20540809cb5313a463404a81d534da56f4cf68f9d1a7a671426d85db3aea05ea3edcd5d256a0a2c0c987da8bb756f47ce84c93a9a34f4f969cd53e1a03ec2ed9cbd368a155483a83ca8bb71d6c95a828b032645742ed84e33b9905eebd6817b31e91a2e3a58add055a3054b3286851eea2dd40809cb5012a0754d3681952b7a34f42cd9f390d1675c439a98f531aa1b84ef49d3d2caa13b4a568f2d0c8a6ab4f869075237a18ae43689ad3a0a42d226dd89d231a59940ea8dd523ea63d4ac6997132c245747168f8d0d165cf407894853e9a6e344488aa5306a353462c468bab1a65848ae9c5d05ea14f4a9c83b132e25fd423a868b0c267ce421a9cd50c4636f426d474b8e9618ac69a84fb1e7a5e14e8e9b61255a4d84f2696513a1a26e4c1e887c89f751d427d975d0e762174b1e896d07424354a6695393a82767446089cd1bea06145ba885d2c7a2c941d89bd112da0e84ece8855202a658423a915d38ba17ec17a826b267a068a27dd4750e762174b1e896d0742767442a8b2507626584998964d1bea0614a529b4d08ea5d745ba965522ba717427d8e2d33ca0bd4ea69b1519522b24ee6849d0506096a39dc85d1bea11d460a9b612eba3cf45ba96652c7a143459289b51eea65841d88e59093a1cec3ed43eb824a38d4ab6473b883a1b2cc368f450ed518ae3a5975d0e9651d442e963d12da0e843158c1510aa3754ece8009164a6584a529b4d1a6a2dd439d8f3d268a5974a8a850d0a765954f8a9d3d202a37544e68df5030a6d34cce8115215a4574e2e99e505ea6e14b7681a3396a) (q (ReplayFast.packedGroup 6 0x26e4dc843ab8fe651d4d72864b15aa2ac424e809302ea4db43fe89cd1bea061423a8f3d0bf614341d59f152caa7cb41b5851b07e62cd48c6989d112117eebfa8ad5285a59942fd9dc50cd62154ece9d75215a2242335c5ad0cb619aa2fdc5fb0686206a1d5d4a5369a41d47ba83ab0d463b34d2e859b124a26e41a6920d01e71864078459bb4ba3dd483a85f30a760d3490646a3a0ea1a8c29a85f301e274943be9d2d054a080a1d5db4d265a38744dc970d03b760f40ed44d3856a2b54558849d012637d4a52847508562c746ea8925238a26e419c841d09a67c54b2a851b24a23cf228dcad502f65eb41f9978d0b5a599428d44d3b17a0a94acc4093939a37d4cce986d1e8a03348ae803b001a7254faa9e25177a71942599c912eca10ac58e8dd5045a6534686939d303a5254b2a9d75215a5db40499cc48d575ca41c48e1d1e711d2eb52911911b91bee2c2831306391c0e4da91408027717400997ac8fe71fcc325870301aa1a2e0149e9c8fe71fcc325936d0e0603543fe9c85305a00a434590952cda063410e86491e8a1bea345c0d500521a2c41a46fba2ba1bec00647f38c961c0c06a80292c4a3ac47c29d1880e7599442a4313806a0c4a3edc9c51d091c0e38187db00e64194325936d3d3a3f7440a85851baa6d14f2a8bcd3d1a71440668f451eea4574136800d051612cc95a815539ba5214e12885480e71f6c3259e9d00e64b32381c64b0fb608acf4e870302ea1fca2e9d455010710448ae47f380e61fca381c3f50e067a321b5d41d35ca78941b585f48c17032c42a424b819a092a3edc7db0c16192c04180a507ba2b543c6916d0c023d14b60915d390a003473e86fb9ca214cc10540838c96020cf129f5526da1bec2e9874b1599174e2e98fdd102a37549b69e55179a1aacb608f45390a457444a800d0516714425992b502aa3dd4e6e948510aa7094d0a474bb90a5b0237dc21d390a1beccd289948ba7033432496c1390a6d146ba40838106174c01d8f450e95174e066874bb68a78f2041c64b010600ec7a2874a810703343a5c6490d574db46ea86ab1fba2054da29e55179a00a4b6097a538a2355436e9c8533ca3dd44ae91f138ba3bf4e58877d235a7024a329d412fea5994a16872c8d5720547ee86aa84973d1401d47db8c162d1432587db014a00541ee8ad50e061fca3edc64b0fb6092a01dd15d007615122fdc4350bf5092e1258d8d212a2b5492e818d1a4a59b4b12936d0e9610ac10e91f13c4a020cc648c7d282a2ce41ac9375383a65c49989961076276b41f48283086a174a041de2535ca1d2cb129651190a5fd456a808333ea51940a987c52e92134cb088dbd0be64e54cf2879538ba5f640069aed1ca20eac7c644d38f8a2b5492e818d2cda11d4bc684d30b365154cf28795086a7354e2e97d9001a22d488c83e90ba5054eb32942d02a5166eb128475314a134cee68dbd272a17cee928eb089a74974b3686b519ba446419083e90506134a041dc350efa31f46528b3938da76c2215dc8508562c749c49c353cfa06f23a5cad524ba0634b3696251a0a3d54d32996d1d6231f458e8ecd383a08740b88c7126ea0a34cb080090e964572125c0cd1e8a457400691190a8a7d54f12821d0857721458e9c353cfa7bf23edc8151fba4c945a287f335da29b4b609c8518b26802305c64b0c161a2c41a9b45142a4db440a8fdd2df274d468a8dd53caa2f3401496c1390a47c435593c923fa43949828d550dba1f6c9b08a2c8fb75fd45b69d350efa51943c291bd0fb62f74215966500851f6e7ba9395009669a408446abbb6a5bb460a81e28d1708549b68bb5245a1a62371c8d10dc62e42305c64b0c1634540d68ad50d1620d4381d36d102a3f74b7c932514da38b4d768d0d22ba0e24e4a83c539225bb4e5a914c8d17192c30588350fe74db440a8fdd2df24c9453686551f69182e5589c85042a182a1c1c38338b9182e0ea9a6532b250d4a0a99d536b101ce10a802887a76a8461a8a953cfa25d44be81bd36da31b2105de251e8a0034e4a91191ca22344428854518e27734dd6802d3e1228341054533bc4a6b94a0e8c712fca17d23a5ce2d03ba63747c68e791a1a3182325c64b0e960ab429983d30f6a01cce8e860a87a712f41e98095032a2b54ce287f30d16412438186ab22ba3d14e5e9b4534c91aaece28ad50d164124e4a828b11a20554a2a8b0d3eaa7894e9e88450dfa1aacf2a8bcd269247f4f26887d033266949e68ecd3b6a2b72355d9c51d6270d4d269e7d27da4d244629a7c8fe712f41e98095032a2b54b2695bd1f3a34f4ce2841d0e061fcce5e9b451d6269947c28c7d163a55b442280353e1a31c4b2a828d07422c323f9cf4522ba46b4006828b096605543f98b0d2caa75d485680bb123230f431a985539ba68d4bc040bbba8254e4bfa99dd065a1594dce931d2b891c0e60a966515ba1a145ba8815136a040436586a3396a72f471a8f453e1a4574b2a8223b92a7244c7a45338e9612f432582ad1baa0f4c04a819515aa14ccd32868b98fa2c744229e2518e20dae29894548a672b7420e8dd5097a0f4c04a819515aa67145ba9a6532da3ac463e983d163a4fb44228e9526926934638995d26ea29f45c2853287a767b4ce281d53bba32a4c38843b286a6754f2a8bcd07a64d249e69d2d06d62b24c0a98350591) (ReplayFast.packedGroup 6 0x17824f5c8cb17f1278e465931093b7232cf8c47e391961f8a36dc8cb0db5188e46586228f97232c3e549d3919624623e1c8cb0f8511ce465847281f7232c07d45e39196178a4e5c8cb3cb1270e4658df09377232ca2849b3919620824d5c8cb02e1268e46581509337232c3d84993919677824c5c8cb1cf1260e4659ca092f7232c77045639196158a4b9c8cb3da125ae465852092c75eb4616885492b708948ae4953b60a4b743f2461b8c360b92051c0a30e191c8e39197b4928759544a1447ba22a11ea4a5cde5103a67324a1d7b50be676721e9c4fd113924ee1ee893b15622854b6082b53c8a1c2c7869945002a2d24015915d1cfa3434006911920322d04faa822d14ca0bf4cc083d32cba5454230493bb90a39f41ee893b2cea1c2c0158e2d3c8a1a6450a493b856a20540148fdd0fe600c2499dd653b9924ae4659751114a08d450e8da93c4a50743d89dcd11961522491daa130c24832339c8cb370a19ca48dcc2d1235130e73684c282876f940a1491bafea2302095caf5025512ae5ba84aa8df70fd437d4913bbba10ea0edda2503b51f4e52a87d29217295459c489b96ea040222dcfad08b5232e46596bd11366a12481dc35163a316247ddacd360a6572479ca953541226e44d8185119630a2475dc85163a1ff4c3e8808918730b458a461ba44a10f2049c4c12ea9226e46596bd02ba226c66e96c92309226e44d8bed255a59b4efe88cb2d7a311438a832138ba0e34b069345186a6c64e34984491375c0444d80933e09226e110889b22da232cb5e888d080a232cb5e888d2cda7444110889b0c3645b244dc8cb1c71186ef1688cb2d7a22341109e85178a0e34b06861b117a0a54622871511360decc22489bb41a38d4f1a86cd044a5f54295817a9197232c69e889b17da511421c88c31197232cf8288eb030a024ef2288d33c5a057424848ebaf824a7406a88eb01260a52475d36d11967702471c1451139226e4659f053c5a057444d9e4511b76734469cfed0642457244dc89b0fe60a5244dd7790b7234f4bc288cb3e0a7a14f16815d3b9a1ad488c9bb111d2232e465889b1f91232e44d88c39a7a27a245dc79338b913ce2799f0891671654e74489b91361a62455d6750065228e9ae94bc913738b4f42815d22ba72544689dcd2ef1198e331937c912774f485a488bacca50b402147fb8ff64df2441c38d04da4d14f4e487b8b0a0fd4cc09b190e222b12439d01922327914560486bb1da23720edc645354a076a431d6dd2909216e3d09e509037206c9b04853a2d258f2425d7d510a9210e6ea996c90770d342ae48339ca217d222ddca508b5160e2c18d5c90577b14982482399ea1f92389c815107a34423c5cfbd2c290c8e9b6832282d774f46ea9ac484b733f4172426bb26a11f239dc0cd3b5913ee8fe8a04879719f43f245db98fa25123a5c74b2909124e46281d88c3771f45da432381aa1252349c9c1137a585226dddfd268a10520d1ccb534f91a6edbe80528d0731343f244ab9c120ed2291de4522b9140ef6685031ab9166ec4e969d075747941d546a3a6ba02b47d24483b4ca65b47e89ca886870d0c241481b80ca4e321a1c9e515f207aa261d35d245a5f3426183e50d4a42d232dd7d52f5919ae39a86e087e74c949ce8c588a374654db6959536b10daeb92804287572154051889c8a77203447e8e912979134ec8e8c3489876234d2a9d0482f75954bd645f3874225b2361ccd52f59082e10583988bf73d540469c6c81173d14066994c86277c244a2420b83c25eb2079d26d0e790cce6868a6c8aa73d1406688dc8c973fe4ed647f38fe634d4325809301aa1fcca529b4d26da154c79e81608aa7192c9b687f301260354a3a89cd030a5294da6999d0aa660b4e429765066612749108f8515923ac4a0a887d27da03ccc3694951e8a3534105915c81e71fcc32594750126154c199849d26da0354e429765294a6d349108ac9282a21f4cfa8f851d6237543b68e91297a60b4079831329ca7c54045965508962c342be85ad0dc2658435d991481e75fd460a96652eba14344da8f75092a45049728dbd01e60ed2199c7f30c96024c06a94a5369a4db4cce81d508762ed40fa9871195250d49ae9935066616541f245538c962c24049c7f31a6a192c3f98093294a6d349b68553255a1864cc0936135fa21f22a9c7f328ea024c3259c852eca6b94c6c82b5139a37d40c2936d1e7a5fd42a9849d3c4a092cc3685fb0a1a1b0cbae947515aa5294da68f750be6375449291c51372714499692e501f272d42828a7d2c2205ec6de965509864e522f9cf750be6134c9729a5d0a764e549968dbd01f203cee5a961089a765b40e446c3b90a5d94a529b4d26da66740fa83251eea1b0c6ea8925238a26e499684d3076a3b3497280f30929134e56a94a5369a72d42828a7d2c2205ec6de96552282130ef8a80f120ea1b8e15282dd38991b0e2f986c30929154e32587f328ea2b549b6999d03aa08545da81f50aa60094a1a8e2d25ea69d4faa915d2c9272541e286e28aa708540ea94751e7a5fd415a936d30da0ccc7ba9d7d0a1a154c3be4333842a07545c883330049154eb32942d28ca154c396804302a66794522946d09860932049c64b26da26543f98d350fe666740fa864b28ea2b5415a8ab1093a024c269976531b20eacb288925238a)))) (q (q (ReplayFast.packedGroup 6 0x310ece48c429c573ef42c5c38d1ac504ee49a9b8d1b42329409d858b1869304e6099c5c9c472b347019a149c375554709c8ab3729380e1c688e3a2ba1604adc4cb3bbfa32ccaa24d6384761d82705cac52ca24714f5080c102ea59446ea9dfd215277f4120973d1752382c32e8d6311c66742705ce0b1c065552705d2cd143a238cc404e0391c668526fdc52d0a112c8e88c901916452feedc88bfa9be761048d64debacaa20b25f5ddfd268a68345f548cba6fa46b4006822120322274cb481452c29238e50e9e45071a4df48d6800d044240644719614925724ac7348e9912576e4423a9dfd1e2224ac1304d5b846a3542495c7e1372224ac3d48259384224ae5d48af50d622d148b88a1d15ea24ac3d299e91aea5f5463484f5164a1d94998823120326724478954908122ef431a8d5b13325d54a3e88ca9ab71e946ad91989257287457a9b891c2a13d459287650462394416085ed068a24acf1e4bcb95ea38545e54de39ca224aa641cc832551356e6ad842d28fa264a5f5cc3512ea2faa5ddd0751775376e68587509ba719cc5bd4d0b98a259e46854dcb996a2a126e1c52b2f592a2ecb883b1151536ee49c8b609b672d148b88a1d119536ae8ae9c950642234407a8a8b951646d26c9cdb51b25232e0d288ca9a774d146da867d070230d469d8ec89b1731746c54da398ba457269dcdb5241a290c69d9e989b3725ecf104d938cfa20326c5d6e50055308ec7a981d199a308a6c1df2d23691a0e79a86829af708c4adc4d0b8ea2342c50e9e45168a45c490491ad001a088488c90192b721aa4ce680ed2ca2375444e81452c2a2f1402e81a511aa0c544e589aa9ae773343b0832d1ab935ae93a8d309ac76e54efe81ad1c025944b2e98789ab70d142f6899a9aa741b4a46899a9a974d14a7c4c13982672524e1d9610555184e4e186129a8736b4432920c9a2703943e14d0b9a1634ce496880b90167172685cd0b1a66344cec24d3baada7c42689cadd203a50340ca8ad51a2534ce685940d032a2db456a8d029a3738d4a5e4d0b9a163e64d708d0b26d27214562982d1a3534ae41a81f51a4726347144d1b96da16d4681c235126a717432991ad392a6584110856111a272442d68bc52d922bec81e9b150fc5342e5388d0b158a340cc169e9d0b6a01f480e8d13b08207ea685ca7133b229c4681cac516da33ce2da8ad519e5008e011937c99f7289427e8c2b178933ce11a893538ba194c8d69c9532c210d41109539392216b45e2999115f640f43f14ceb8f264df2671ccfd29621f9266dcc7d0681320e64199b499a77d54ec04ccb80da0dd4f084b8bb0f22e2a661c1d5042a50c47084cbb87ea7622101cdb5040532ceeda91fd146277a2255c06d1eea4504bc29345092a67d420a92e5095615f49084bcb871a2f2a549d41d152511aea0e846a86f719f41bd4a639fba298a3f1d9dd0fc52cee4d28b3a8637249418d463bb8aa18ea655d57d2379328e094954499177a846454c9ba07a03ea649cb8d3589322eddc92508b175cf45b2858b2ea9318eb9e8c6295d7289481e8aea97f72fecb284c83a6b22e825e1de45044a2f0a63dc225397931ce49d824498d76db4ddc4c6384621d821a1d54d0e8a78f41a18ed498b77474221927d3c21314e6da82408a7714ecde64c4bb90a2b32621c00d26f92dee6828b7a893734147aa849a987767c4a96425b99ea096a619db0508792d8e4c58b6295c72b8c95849dbb39a03b44ed4c0b98162dc2615c58126f9308eb728a2298372c2c2644203b1622d74a0a820297f724945fd4c13b9226072111c22322b9302e60c8d389807262c01043739baa0dca5fdd1c526912fce626843c97d775e4ab64be3985a7a921b9d67506e622b25eddaa50fc92f0e5e1979497a738b401244a3bb8a128a06dce2d03aa32a406d4bcb844a1fea5e1cd9537292eee1e0920d017a5794e0a8a6897676c9407d4babb5ca18525d1cb930e592e6e0729ccd13352e4e6469754971718641ac46438c8600d4d06852497074194d06826c96f73d544cd4b73a5ea3c925b5d1e102c90d0ed58834286f76ac41bd440bb562102a29ddab10a7510eed58843a92276ac44894203b562080a099dab102652d8ed9285fd13552d6edfe903513552d4e13a91b490b7216c4d54b4b93aa2d0a399c73326812d0e63292348f771d8c3dd916535392cee67a868296672c2c4c185508ab7156cb1e4b2b81da12d49764b23afaa66b4cb4854a963746348569d9c940762745014b13adca262a585c4fd18ba260a581c9ab38ca262a57dd0ad31ea16f4ece4af38f863572575c9730be92b8e4d983ec95b725c424d4ad3a33a1b6a565cf1514452b0eeee91f8957746743114ab39aba058c8da460b8c163572555d29504867a92551c23b2c2903ae07586a895373944ba84a93a7c214c459c4a8babaa3572541c9a33eb909ae8ca826a94f77b3407d4a73a07a28944b9441b883658f2535d5912ea9298e4a0881503e1296ef1283d094a713b46e68a5c94973cc492a971c948772948be920c827767d409d4a3bb1aa57f49064a33a78a32549924a2ba90a357468287c29447260c2644a1baaba38a2509c52d22ca49348de98d488d708d449a9ae50dd26e74e76846a94175954232449b9326266a461c8c3093643d2501dd7501f527eee8694949197232c59449f39196) (q (ReplayFast.packedGroup 6 0x2c74d1c81650df259c48f0942d3e4a305486e831501c672d444d818c8a272c742e0887d3cfa4fb43c28513037a072c5344eeb9dd61d0c25e84d389a638cc45e857935e228246ed44d39c66134c65d8dcb1276376a6e5ce3309a632ec6ed9d5884f7720413d4cbb9c66376c7ec8e331dd6134c6ed8cbb259a79148ae800d16464ab4efe83f53d1a372c0d89939263230d4a8a97e889a71d0c25e8eeb94e238ce719901d1dd677f4a5084d3117a15e46fc8a0931f22fcc8c444d38e86134c25e4e339c663baccbe8743108a6ed4a7e8e3b3b12555271dc7431c762112761c00d392a4064e4883709c6759d47758e3311926f347618a609c673bac26996750c1a0a6458c8e331dd5134e77584750e8608a2775c7431dd60ee4775874309a6211456688bd0af22b5435991891cfa396cde644d39dd6134cde69dfd090a3b0a269ceeb203a1d0cefe860d09a667140ca8e7b046a27c47258fb1056246b4ae6961d0d0a7d544ad847889a71834269837313e267940fd4e7b8c1a59d480e874338613bae7759b1d228a2b144558e7b3e8911aedc28b0b099247949ee80c29cf76e445c486d91cf536aea0e8dab22ba73548d6953908d53bae7758e232c9a1d0c6799a1d3b0a5e54725898099e7388c7f89bcd32fa5934efe8ec328327514385860d2cea2db40158e2d0b6a33ccd7282351f62220cfaa813a9d871d0c25e4eeb8942388c7758e189c471d0cefe929d1c463d0471187433bfa4a749948ec3108a53f473e95551c1626340a04ec39c463b0c75d90651c17382c3c84ebb8bf247a445591549d871d0c4584e23894228742788e7d175279147114eeba2621d0e49687429ca719cce2e4743bbfa1d0c729901d1dd63b0c75d963d164a658496681d5048234cc8ae8e2d1ed221ea761cec32c9a54d4a048ebb1ca63bac5a28d853c8a77f4255963d164a6584cb8901d00065cf4120400380065df4c88937d2a0a6e14141899314553bae6ed874287a753141e94ee3981a264a76dd19d22993b4e7de94848ff70e343fd47439d761d0ccbe4ecb96162c123a1c92d0e8658f44b680090eca394480c8b2532c25024b3a93d9126260744ad83a935ca0bc468083792f1a0e6400e899313113b0e7299f291d77394c85c8e53203a77f41208e53125a58f459299610e862db4394895b3d1139eea8a82108f97303478a89828be717ccb1e4ea3883a6572735d69d27ba2152759d48d39aa35723a1d99d1ca7394c3a1807c9d37328471e47439ca61d0c7298e9b1d663054a8a965d12f258f44b683a12e7a1d9480c8b2504620ec4cb894cd1aba21546ea8e6b07ea5fa475199389d675cf472989791d3658f43b28e51299a54e459299711aba3acc3e58dd507ea16d4c9c8c4934ca06c45b28c7d1cf665f23e5ce531d365cf475994a112f258f459299711aba25b41d087651ca25334a9c996116da2154bd68963151a5df41fa85b504da64e486a8c4927ba2d940d8997d1cf60bc45d09c5d1a5a27d43e54eb392f258f459299711aba1d9480c823107625334735ca8d0b6a39ac5624e9b9ca63a6c3a1c9790e8632e2755d9e51a653a6e72989791d361d0e60a87429d473714d324e9b9ca62c82749c41d0df93a2efaa8da09d072c8c1aa884a9cf743545d087cd121539ce31e97510a667c226a9cd530cb73d5421a9dac9cc742b4cb29d9c9aa7354c5154beb9b6a2faa729d535253a6e447a88e531cc62f2486a970912da0e847a490a1255a54d4efe97d50cb62154e9e8c15102230d4b9e8583083a29c474a94fd363a04b4a0a93f0925731f46804e53aa6a394ce944e639cc6278449598b9164a08c47319a789cd754e457a885d046a55449549c810ec20af481e8a25233a1f0cecc89929cc711d47299b913bfa73044968e62925729e4729d3713bfa29c4496964d2a6a394c731892b3439398e57a89550eca394480c94cd2a722c94118892935ca08d417897a9373a2d949b0973d25521d8415e9f3d233a262cf904e5394e25934a9a9bb5125709a44954c63b11a42d476e4ca3a03a77f465197e089a722f4efe901d132a312cb3a837333ca71740069c9520327244c0e914d3a7a72d4d6280811baa58d45b84bf3aa62407413c811935926a9430d8c93213a142431d9ac51dba0ff4c4690b499276a946494373917a4074e148279359258d4d529cb506e66b1272dddfd117a31e480e8e5b046a27c472591ad2b9a68544ad91b51aea7cb467e8bf31059396eefe88bd203a265411a8e5b33ca3b0411a8935203a77f45b29acd393a2e8402c9ac5087a64347668c6309a5396e4f895cd046a24d445e9dfd203a2654e14827902326b247669aa516ca42742848c35358a2e8413e83fd38aa5cf4c46990d216a08c4baa9285236a773481e8a253e5a5a547b689728d674074efe86b31cb63b3402c9db52e32394c5784e5b986a328c729cda508791ace80e9dfd0d663c22725c2351c55384ef129bb490e721cc006895a80d701acc6a4b8bbbba6242511d1e51445330ee5c8c408f6731f45b88f0531d11ace80e9dfd1b6a369421e861b198124ee49d81a09c676e4471986b31c8676243d946b38d664ab432e8cc3035a2e2c7094e339c6638ea721c1052f9253f271dddfd38c2791449d9b9122ba0034591965114e27a84d288d749c6779143858b48821728747de838d02164df2129c2533039) (ReplayFast.packedGroup 6 0x32ce38e92ad1fba2054b289ea13caa0844b2e8cb29f277214562469bb55a4b7434d4f8b98fa05a27c1c6453aaa4ff2315c93b2819288ea9c861537f227d4a628a2282672054359932511ea11f492480590a0a29f432298090a1239c480e9dfd2a8a6a84099897513fa29748028a531dba47b431549db93b623727bdcfa510d248324a1d4452cca250a049ca1d01253dce50e9445266208c4ce69a8928e2221478a8c0d1ed778545814f63b1ba1dea7add5f533ba160a619ded51865020e04196c89ea7271408685d491b76f5446d40d3911a5b740694f4b88ea118a7a1c9dd31613ceeb6e8d629e674234dde802a9e57020c8da4f23a29273a278dcb2b01f53c4ed72941d04153c2e4c5912097470884ea08ba28c970134ea08ed896576b94595864a92f73c544bd4ad3a2ba2b4ce2e4f03a66a296277dcb75182a5994a3083b488076994a5e840310193bce0ea8c89064521ae4358d3a94572874b6e874a9d7720f475d4e7bbaaa4cd473d4003a66a21eebf682e49d774074c7c8ca339fa10f44fe86890a125ae2679c13500ea1714b9e96dd285a33ca74dce3d22ea04d42e299bd1d3664547ba9eb49c172e141724883ac5266d2675cceb2c7933ce71e94612729388e71e9d1d2f0a3a6a1b9cdd5066539ee62c89909cb767947504ec3b96a1af407c8c151db1242ea16855a97c716f45f14e439c860fd26f9c19d0e867b72495cbcd3caa0842049d4452dba024a09dc7432d09018e1c6937d235a0034110901900c61f22695d15d1c5a65625e5cf2d271914ee94e9095031a497429d968503ea4ea432e967514227b7449a80331f623634faa9df107ba2f2c93c8d2b190a316cb6e8e2d02763684728892b10f92f2e92e951d1e1a6e346428e3b9c5a316a3b1d661176914ee29d8c009c6762c4406453ba12a55a484a925d3d3a6d446428c5bacea3c74d72865d0056457412991ad001a4054a9c90191ca221843e48f950291172e80c8c410b961c3209dcf1d35ca1ad44de893d250a4aa43e08a729b573844a5e87809a074904a5e880d292134ae5a29685253a34ac1ee821d212a6b94c168f0d16da497411a9bcd1f62392c6819f553aca1f1478a8c0d13060e746d58e2d027641147be87a91c9134ee3b999748fa71f4c8ae4d93aa3a4b946404a338a061b4c4d54b23bc8a2c8c3ddc00d22b92acee6a9ecd1565040e65a88c5037916ae2d581032a89110e36a9ba118b12e2e2ac8b8b08861eec5199069131a40746c9819d28ea0ab442e8ef93bfa67941c68d3b0a19364e41e86b28f771c94a529625107a4924802901d1b6a19f4578861b1e7128ce2218b8b14661eec80e94391b2640140ce9475055a1434f548c5a8f772e2c8344a3388862e2ca78819d2eba51d4f54901d2872364c156850d18b721741c69841235a5734b668ccb85027732221cb8b3bba110c665989118b64074c8e975d14661eea5c5cb8b0a7638cc33e87c5333a59345a287631c760e346ed821d212a36546c6822517962b74a0e898d1c525b3493e8df28ec72e2c29d8e330cfa1d8c3dd869d19512e2e80e8b8b28721d0c29d8e33333a593403d82250e16242c33e8685168a376c71d8845071a50e43a181953bfa407478e8ec328b9242e73696508a7758943a195609c67110c6ed8e33333a59345a284431c76376c84a821d0a7624d411a8d5116ca0e0448587c48a773e6456e898d0a761ff271ddedd29b21d0ca064443bbba110a485c7432e122c9411883b110ba063492e8475046a0e346ed8761178a2c4410e973d2ada1074de88a7327c12f2e6ed87433dba36343e28bcb043935ee15588538992079459689828f472c944b6996100124574900981c81c70f743a182b487f720341fd876d3af12fce50e8f15181a2c0c4f199cc96072ef458141cbafea3592355c98d004924ee45d84f49b97372c4e6893b351a1aace7a81cb031a26420e5c65d304a40340e546abb51a73d454c818c92772734e728dcb0cba24ec3558f9d17e624ec6e59ce5139a19743558f9d32ea25b41d087651ca25334a9c80e3041a2294eae8e65128a59446ea97ad29aa1e8c18a40e39b9673944e6865d12761aac7ce8165288a65d4a669d4116d63054b32818d21ba0c54a229975299a54e4eae8a551aa2038ce5a889b046a7c92355c215131a7c943c6818d38fa2054b60982d062a1aac42981648d570854f92831531b224d411a86692aa23294a26990d0d5635ea49dc9cd1276242c7ce4cbbaaba73d45da84a5279a06d465d490b8052063249dcdcb139a739449d9a8d121638b418a8a550fe67c946adc7733931242e18a9d5d1216356cf92490b914a07541c29f5512161364b844bf3a1aa0c5249dc93b107a063249dc93b39ea197410688a514da29646868c591cca27144a29a391ca205943b286b8997729b452c99c0839773d45368a593e01214ebfa82653aba08d4aa893592d1a59c249dc8150319372e3d289cd1b963e7418a90d51276214cf928cbb039524ee18a87a51b9621747ce48538f4a372c7ce831521aa214a6e5c9cd1b9624ec63c977c8d5767941c6818d054271f4e7c88151fba4c146409e5508fa3044dd086390d5524eee3e818c9b973f740c64853862a08d4429955083971e340e587f3351932eee7287a53b7a5df4eee85c1248232249c641cbac7a5334a9c9d412efa73d43d282653aba))) (q (q (ReplayFast.packedGroup 6 0x2bd43fd4cfb9e2a33ea4e5c6711395086e71a821a974722345d1503bbcfa40ea54dcbcd15351a6e296869a87b72f341ed4f03ae2a3c0a7e1c8f51f85412e94e87f29407258c42a8a032f5933ce67996dd16ea38f20d9c5b31287368c4c55013871a7172569c5030da63574a4285752daa0b3407d5043be5a0bca045d1b101f5068ec2696fd03451f6e4ad8d34a0771e1495c44eb87ba50b43e24d6b83ca2cb44c5439b925a79042ad8b2532e265846ae915d39aa2d8e0f28b2d16c539ee9a68fe512193eae3a1911c90d70674a604663acfa7054dc695d936c925ee606897a920750348d0502ba0564d42259c4b31206198c78c44b389661b9433191452cca594438e44b3958a198c259881510d620f47d58a5927da0e6c73d486b8cc6594438e8d65228a21ac6b58e3d182a198c0fc940d315258f44b68009102a13ac9e68019396a3c6c81d8f8c89d74514c4e918d1c7a305433181f9281a62a4b1e896d001212cc40a8f1b1f1a343463084eb3e8a0da43ed821089d738f460a866303f25034c54963d12da0e84f9281cd09d60794596898b03721b0eeba86c289d738f460a866303f25034c5484ea9e3758f4105cb2532c207ca435ce3d182a198c0fc940d2046091440a886b313a463471e8c150cc607e4a0698a920460914b1e896d07421d9472894cd3a8254e4592997109667c940e6868d098a0844d8e836935ca7d14105875b1e3629ea259ce3d182a198c0fc940d315207346b284b3314a022c45a963d164a25b4cb0800915a6410a259c4b3355a1b94b32914512073eac562408b958a38f460a866303f25034c54963d164a65840f9866301164f34322881512063e32045ce3d182a198c0fc940d31522054b1e8b2512da6584004808b003272d48ae92012299410e71e8c150cc607e4a069023048a205481d886b9f1a38b4d7699d53e8a28f4066886aa0773434568408b9c7a305433181f91d5650327d5c663182a20f47d546639256198c259c71d37222b1278dc9711e35198e8118663281a0914e7a9145368a7d14c54892b2c7a2c94cb8875b3e4a62740e68ab51baa25b41d097ad3aea2ae43e18a7b8eb676b46ae85fd14f5198ee7a91452cca1b9440a8c150cc671f47ee80393b6a35ace5a84191aca343435d8b008cc7408c1229b453e8a28f40668f4539ea45144958ab51baa3054f9281cd10d650346598039313a6794331937d3d9a27540069961096644642d6808b2c725eb487e912501f521aec54963d164a4cc44355023982a40ac8a2902320763fecc54902b228a3754da2892b3caa3fec5d4871d288a5ed44b68ac507425eb40bd9d3d32aa38d41a68125389a1574aba8d6b135a14b4029503ba05645147fd8ba90e3a5114c5488152076410c80988031f19404e3228d0d18b23feca2298a92f6a25b40048ffb1aca62a45688ac520264f342f450439ff62ea438e9445315220548218f8d1afa37f4b1e89430f466554e9e8e350365410e7fd98a9100540eecb693ed042240ced008ac4a0573fecc548815107a3444e7a89911c5a6b14e9e8d0d04a5408e3728c151c7a599438e9dfd048261a4562421b93ba3ae4c58821aa0376ad4e265013b96a0064cf2893a9f3721b47cd4d6b90ca35aa805d33d01f5400e23e93251a1a37540c54a83925a0bea4a1d4452f6a25b44a188b5039a0c840048ad313b13eae7d59ac4873724ac2f4400b801603ea299cda315a663d21edd2a50daa2a6ec6481d885f717ccece42139be612627a1d4bd1e8620320f5c1eb341a203496a98b099a76794e5a9c889ff73fec5624fdba3127b727fdcffb033a5034d048ffb033a50346598b6d1c7a7b7445e9145158a3f6c6b888eb3ac26c742788a3d19a6130c1094fdb958a50348108ffba81a3fec215cfdd3db93feef6e940d1ff63ca4562842b363a78942e491451fb61b946599665253a7c94b6082fb016660b4cf2915d1aca00ec0069ae5153612d488c8e5107b667342999465375a7c241cd8a8285f75b0440a8fdd38fa32cc5b68c810c8224ac7f093ed0be26702059ce2d1e8a02ca7fdd40d00527b727edcac5281a3f6c2158e3d1ff628f479482fb10fa5054c588e1111410bee21599f505f600027fdd40d1fb617248a28e3d1fe67d142159b1d2c9a7c940e68f453c4a4574306803b001a725431a802d223239444689c91339a22e4a2a9a3d103a0cb44e985f5133627642c690bd132510ae71e8b1d08561704e42833912550f6e72883db2ea13fceda287329fb750340ce8fdb30913faedd68b02861762c4ab64fdb833a5724a068fdb061645127edd40d0ffa3f6c5624fe3844a7d127edd40d1c7a23aceb09b1d03d622acfa24fd3b06a51627e5cdd50085334e8a28e3d19662db426188eb363a3584a5e938d05f61b9418897cd2cca3844cfa996d1baa6d149ae8b0d033a3c94669835485f723acd8e8d651c7a62c45ae94151d623a0443e8dd5176a67d401294e1245a0672261c8eb024a346ca5e938d062200d470899f52a3a59f43ba996d10fa2ed43fe8a69021a5cd4cc684c31e4a6d6417d836d21693f0e2aa8a989f774a746f98f809f67365475dc95b3e8904ce50d955d301204cc7208ebb24ea68127d5daa5360a08421b1dae50c1a17d41b18ad09f4768147504f9b8afa73f2659ccb33db9134e1d0949c95374df454d800c99671c7465984d30339) (ReplayFast.packedGroup 6 0x250c0ce9cf534ca60f48159edc928741cca0685f3228a3c6c1228b8b0e3a51146b0894312aa2c94cb08fb31f767b744ad9f4519ea1ea49a887e49fb75cb42ea45f38be641cca0689431fb66c722f9cf1b048a17ccf6e4df3a31a78341668ba49e37408c839940d1e3606746f9871d288a65d45929961096633d475d44b3a0e6503478d8df30e3a5114cba87651ca240640ce8be309653a2e7458944896741cca068943363a3994b3a8b711ba23c147168e8b31d13c6e839940d20467b74c548f1b0e252f8e4a19edd204637545f184b3363a594438e9073281a5114732963d299a75043698b2532e2140cf9283db13467d743b28e510c5635921edd63d0eca39441ed8a4b084518ae7329ae503c25342525db153bea64b25f1cd0d2d6226440ce44b392866c74839940d1cca58f44b680093dba12cc0ce967517c61d947289019164a6584811999d039a7c9452597313039292e9ec8cbd149606cc0dc502392866c74839940d228a408c8a28943363a7b740ce862b1baa594428d462ba0e65034732963d12da0e8442a84b31fb7408c0ce4213acca50b417dcad33b39250e4a19edd158a29c428dc71d20e6503428d87933c81146e28d91450be6091417d915c92873594839940d1be61c74a22819d10ba7b745628b1d0ef23a0443e8dd51d9a4fb44a182131a1a5b9459294cd0eca65841d8953920327d041e98fdb314a256cfa28cf5022a1904cf2862a9fb707343119c5ca0e741ccd8e8d651e3a3f6c8a2842b033a5ac4659908d3aea062a659cfdb228a32cc555918d313a3c740e6846b1ff63182235ccb31fb64514555989d039a7c948c684c91e3a08cc9ec92fd32c211aa119cb0b1306362c8fa825295573f6c8a28cb3039a7c941b18aab199a5e3411984c91616316a481d88529d108ce78e9d7503052aae7ed914519660d8c78e9ae5155608ca1b1d69d23ca030a555d7f5215a549455542339fb6451478e8233039a06a47fdd70503c73944a74442b8856078a119dd75166a08ca391dd75377a062a051d7d50146212a0f1cd651966078c0ce8723158a3fec0e68db9363a5ac4568836318b65c14faa8e2d1ca23684618887c9ff77b74e3e899503c60674f6e9cb51ff6305407c99e512063e4cb584903b05a3f6c8a281e3033a7174e4a9c91001a406460a9edd38fa60748fa8ac506e27214d8e4ffb9fb6451465981e32a6a3fec122819d039a7c94481982d0396060c8569d75158a72146b29b1d2fea192cbc6846b235a0034ea090191ca21b4c9ec897306f111ae7ed9145039a7c946d19c5d22ba1b6c23584fd036600820e5ccb3039654d47fd82451fb6451465981cd3e4a5b9443a94d53b3a16b477a815532e26584ea081730a661b4c1798e530f85240e7ac9edc83c7078ca9a89033db9078e65995351ff609140f18dd51fb6451449588550b5a6584f6e82fb38fa205414d8c809fc72054ee88ea09fb73f6c56c819c9fb72b147ed9edd117a3f8c8199a6526a25cd4d624fe3a0e65ac47f1507395022b127f1cdd519ea3f8c015408b93aa6eb43a54723aa6a3fecea28a3d09e26c744758ac492874a7456a81cd04262c943b2896d32c240640048f6118c2250c94e8ad5042625b40048ad1199a60743b28e5120327b7456280d1039a7c94456870d23ca08940dc9f451a9a75d41ae914532aa4d4459d491bafea333448d87228a37205441e81f31a21078e2599edca0474a746f9871d288a59d473281cd3e4a10843b2896d203239440048661253a37cc38e944508421d944b680091ca259d473281cd3e4a4234b4e9bf1211a3754b3a929d1be61c74a2284210eca40644b680091ca25334ea08e650ed21f2451e8e2d3a625e6494e8df3207117ce7fd98a90be6408cece9d3d03c65954caa8e3d158a3ac40928ffb2a6a1de4cb69a6527da60f41088b5896073ac40928e3516ba55b20f1cdd510a917ce2f98ffa8c977354f669c3d0c96357217dce2d3dba205425982fb054271f47ee8dd51256078c64042fbbdba12cc40a8e2d039a7c94a069445315258f459294cd12da65c41d89d410742140c36988551baa3e3468692691a66467417a82fb147a63744c98b0285f738b4b26953d1e4a5034c54963d12da0e8400494cd3a822c941d881cd3e4a7d54f6e881509660bec42a8dd5202a3e34686851b24d2515457d9dcd39aa10d4d1c95710e3a3b64a2289d501152c0e3e18b0328a9206e37a881a99d758f459299610b6665c46a989930ce60774675494bbeaa252a549de251525090eca48a2d12a23214e3e9bc1120a447450882430e3a7cb4725846535ba3cd462683bd0879090e1219949145a25444828ad514221c7411a8652848767946429c7d120a2544ca48a2d223a31e45089f350e3a6b941c69add077a00e407c8f3d396a440412181a890e70334439506b943a070a43ddd1510f53a2e63e85f51d163a121edc0ed096a64b2831caf52dba160a5e5cbcb20c620f410e506397960dd49cc906306320f541ed9ac4a0c70dd48319ac5360a65f2831dcf51795416e766864539e207c25e5d7651dd608721c9c7430439382e47a8e0b072540eed32996d261a3274cfa903b19122f2cada482ba4ea20aa12dc3bd117a096a521ddc5197a1cb222dc45b14863dea829ce653e692b4e8f08ad29467478451948dbb1ba236a461cc2d1185310ef228c428ff7)) (q (ReplayFast.packedGroup 6 0x3bca825c2b902662d1489c82b918726b04ae08389390a412c8e84aaba85a09b2475c07d1a6a00ccf464cb3a68a14322e1cdb92239114ea3a8eeb2129228e50e823501a5158ebaa8f6b968a45c4f568f6a99474074651843c83273bac6c647db968a45c446e8feb0a893c2e066874a891700f4632848a8117341404540abacca4574f6691ad0642750407a8ed933ba35723b5de45046a2b543b5990d25fa24d4c808c0d1e2a679450e8b4522e202acc148ccd1cc23c2a381cf750e05120ee3e88151fba76d2055c88d3c8a2d148b88ad5046a640478a8c0d0ed6563497e990d15c263d4c1490ad1e151c0e06a87028b471f143ca85a28d172b5455996dd111a46b4e4a832132c20884b1888d101ea16b4edc918d313a2de443180fb14063354309453b8a765d725e9d07119fa30444a992dd36fa1a8a099ca810265248ecf282b52eba3cf44358db5268a1fa4a80892330c201aa791c2251e45340e3f9907286e708ecadc5003a00638b46e1837304a504ce09992cd0b6a01f4546977d1a0641cc49a823517a626348329e9d0d1634d4685911d2dba08ac55981731aba218c21a80ab247a055424186133b721b4ccda8fc5313a4634e488321019245741558c1a81575df414580ab0fb676e43094173846a24d402692b5044254e4b188173032676e4954989d01922de48da9a3d0ac510ae49a823519f62b5415491ad0a7a3bd4215468bb8fa41942da8fdd102a1a2c4518ea124ea392c136468b902a3f7483285b5146208ac725826d268a638488e96dd05525ce48d681f297a72f4c3458d349147114c4514bd3a59a04cc681907300fa2f4ccfa8ca50b8616d411a8935045632cc43e88eb32d932ce88e977d151a4194b6e9755336a3f14e488321074233ec215cda315f60aac6018b1390aa5eb44b1989d3aea06e42648b1338b9120ebea875b1aba735421a8a0297a74b340998d0317a641ca28ddf5501052f4e2da8bd301067d54a1a45c39dd67a72681c07d0b6a0fd4ec4911d2fea1fcc10a81d517a60fd494e8d0331a24db4a3485c304da434407484948b8701f488e90650b362a34b3285c3211a45748d6832132c23bceea080f50b5a084a681c1d5042a32a45849489248250d468184ad1de669949ae887882674b34f4e8133042a15e2099c5b520e608d409982433d3a22f4a1c90652dba08ac28d8221181220e4241451b8b6a41ccf4e91ad2872419445e9c7d132a0a2472587db04da096cf4641339bb634d4f4e88bd142204ca4d1decd1345292ed768d888467153421e4a9b996a231454d4b13981a3c54589823283a7074c386462b99fa3dea281c24328492b2e6068aca86670ccca3a4be3a8ea7aa45d0413b827605f21c9c3932ec937eeb3287c48ea71d4c64243b3b41a4b54ebc98b1076501aec6a93cd1d9a293448a83b51bf601aa75dc6f120e512cec3890729227244c8394fbbbb9241ca241c3bd04d9114ecea8c952b81118eeee90729e5754b4c469b648ec7206cd844a6b903644723c9d0130f2662e2625ca6939523d32261c67d077a0b927b9c2351ee5206e3a19e9c916707546549489229222cc1f245cbb36216048094dab9e2a25ca475d29d333a35c4c169d2d021a375447596751b563c9471685cb0f7536ae32e9b9903aa41ccb3e951d2cea4a74cce8d71305a4c84b269f5536da76045349bb91b560034b82881b1f9a130c9c698b138ba6074be6838d2caa190a475d29d333a35c4086932111d66564792802520e67d54db684ad194a59f45349bb91f9a312c9c68935046a5b24b9e8a6a91d74a74cce8d71264238b44759b9932fa32940ea967d3af2312ca0a9073271a380cc589a1491d738b494e999d1ae260b4e96810d264256c447592411a0612b465292e503aa59f453485b526ba1d8c8398ddb046a380c8a489fb17c207d4795826d08c63b44229841d16ba115474e4feb903a3faa451cd892b81180e5e6860286671d0c84a481390260ccc3da9949284a1fcc40983330f6a03545ba84f13e6a0cac88e4f23afaa370a199c8132d121b446c98f3d10064a743f987132849000e41e800281671fac311475390261d4c79e96891b2779141a9c6d10ef51d4e94e8753102a37841a98b752d22204cb448d93322a1b44e748735003202ca1a9cb752d22204cb448d9339d22dd4b488d93322a36f439a89050da20d4cb769709164a0ec41994353902a02ca199cea9083a0ccc93e94bc866754d4a12904b0229364eb488cc5297230844b680090da2364c059c0b31e79364e9728b75253a1fcca12883d1b264c14b7697ed396a30448a683d506651d4e3f99424902728b4eee881319523cf40ea8b7533aa1d4cb4899150fe61cd41a99424902728b40ea9ddd102650d43da814d1e463bcca4496909e470754eee84ed32b22a9475a8f23029a228c2414f23ad224a740ea9ddd16ea3c8a409ca2d03aa77745ba9689061250a455288132d2264546de9f5506067732409d689145a77740ea94293eaa2dd4cf299151b7a1b444094fb3ae7a529464498b120e621ac902502ba88a17ca811dd1d20e5250e644907297b717945ed4f1b8bca0e2a839dedd1ac241cca068f1b147a250c811819d016779143bd50239e3628f4839940d20464a74c54883d09ea02cc3b94943a0e60cc22f9cf451a750eeee5283ba93673d544d94f1b958a3c6c12285f3228a) (ReplayFast.packedGroup 6 0x4634ca0400b911a5b748d6800d06420884ca0901901ea58546b9989d10c6357415e903d2daa002a08dd08d02350d8ec4e83628ad70f542b5423b9eea41ca741d02920e52b4e5218ad282676a0483942cb99aa13240dc89831ad60b2a77dcefb20e509ced069b451c4a09ca41dce35024a20ea409c0d520e510ee06a843a863726d48394233a5ba08ca4d9cd0513652a8e551905115466b442da831b102604cc7419e9d38fa08ec136977d0ed52a8e409831b026679147418a1d305a7214bbe85b511c62a8c11a9e9d1396679478a856338fa09b4c86805b00fa1dae7b59e8d0ed6696202dce83026628744099e450636272c1369c7d0b6a22f41de8239305203e4982805b04a12fce50e8b4522e260649028bf3135536ce50e99b1111a60646d9431b863673224e5c38d185666c26d9ca1d3c8a4464ce68bbd0d5240645a291711356266c5f983f1320223546d989cb3e91342e9be85812409204e84088131a16170c0998e8312460634ea48f6b943a3d145518f6b22b9248e68590949ed746b47b5822102213dae50e8f4511c6020c78a8f6a9a1771f47ee8c79102a04cc7418a1d04da16d46858ea133ca49d44718ce89f774254451ca1d10d62d148b88ad506e608d44518fbb1e2a2acc24d45c386366b746428d0b102a3f74e3e831b02663a0c50e89051d4267941b94d0b902a3f74e3e81333801204e18d88131a163f7411d85c2949770241504d0b863608ec79e48138636321411dce83071a04cc50e823b3361158e4468a1d266208c42b199cc9547303447147f39b2a382a18dc31b0fe630142da431b86362a8c40987f3180a3a0c23a8e290d6601f218dc7f3180a7a74409831b0fe6301474184751a162db40998a1d2c9a292c491837294971fcc6028a4b02663a0c50e826d3d1a3d147014a4b902a3c343f98995305a38a47418935180a04cc50e8a4b3d021f6401c84830e426794e5a86510a1226b4ef49aa10a0a5cf46d28b9d2c2a1574cda9c9113b20c7218dcaa310264d143f99ed890271fcc7868e8308ea04cc44c4aa38fe619e27ddd8dd38ca020a435cc0d10d51fce3f98fdd2c421d0474187f31fba4254b108133143a11d47c48fbb06e521ae15585811f811fce74184751a165d7474184751a165294dec8e8308ea342c3f982b528ea24d40998a1d10d614347de8aa28fe73a0c23a8d0b28ea52947868133143a3804bae934510d60dca741ce8320e6204c3f943abad3a4f741d5481382667914741881306362d148b8915d1e6600341909961203203d42d68a8120ca5df41368d531cc61c0455c431b863641cc741999d14764a740fa94a106560c94d6890731d06667451d929d03ea52841958325064644640999e451026120465a90652efa2c8c8ae9e8d235a72549bc953911a25fa455a822b0fb50c8e0999e450f750cae94e8e83333a35c4c16881320e64db419581333c8a45748d6800d392a6584a9c911911a272442d68afb2efa1f6e7998b4522e2419488e85b501164a142cd97f501f63d543ed4703acaa0c72409ce83333a28ec839936d01aa0c6c94e81f5102626d47ba870306464b949c68f2d044619ac0cd4813a0e63a0ccce8a3b06364a740fa8eeb10266da4111966504d9088e8398e83333a28ec18d929d03ea124c7758813305a04ccf229b6901aa2d148b88223253a6674bbe85b50df64574bfa9e8d11d63ccc8d6800d32c25f54b7290190b5a65a444e8b0d2e4a3c1485694d51445088e8398e830636124cc1681333c8a6da41fa80d526da2d148b8965522ba3ccc111800d392a658488c9c910b5a2c34bbe85b51baa5a74bc68c23129640ea249cb0920e50c6e83987f31d0728ec74188bd063641cc0084e83a0e60c6c9c847db91ba1f6cd1e8060863728ecbb88a3b02660f74b42955d2eba7a74be49e7d0bd2375467a88731b1928ee839936d18f228ea7f1cf4522b908ce79a823294777a748398a3b1fc613e422c807d26da38749968f7508b255646b48cb507ea2ba409984f926da701470e932d1eea1164aac8d691536412c60a8fa11d9a67d4c02939501ba133418d90651d067a327f1d07314764db463c9c0509f255647f18eeb2a2a59748258d69102a124a7f1c13300fa08ac5a291710fe679148ae90651e66725419099612efa724407a85ad223a09b457d8d530b362ae2825c7f302f928ee839936d176a41cc51d904b0a3203548008a3b26da31e40998fe31ff6375467a88733d193fee9b68a3b18f20ae4ae0904b29513f8e9b68a3b18f20fd469a9cf51fc5016ed628dd500b5412ed5c8a3ba6da28ec9828f7533ca4724e5a904b1ff6131468688b5026666a42359c851bf23bca51dcffb282111ae9b6840d01aa04cc6dc8ef29ff74db44ca904b0afa4db40999c851ff679f412a8ea1239267947ba9de923fa2ed4aa280d508d53feee42904b116a4db40998bb501aa3fec76692e534ba346451d8ef39de63bac3f94ef3a0ca1fccbbe8ef33c8a447455580ab04d92aae5a291711556374c1364ef38fe679147794aab8fe679145a29171155609b43a59b851fd600ea51dc57d05723dd407c9de90a0a3344c6a93950cd652b48de8a3b32d93fee9b68bb501aa7214825857d02663a848e499e50dba3dd4ef4931908d701f42359e450fe511ae8328ef3a23a2d148b887f30b364df42da826d235a0c84cb08f332fea))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c80543338c6a23c2529d2ad1916294c61a4c2398460ccc86a80e31997791469d40e3968a308ca9a85631b0a038c1998ccb2eba2c9480e996107623f8cc3684ab3e5a34d459d9f14895727344968b4522e251545e09c65095633ac2864c238ac62d146118d812eb9308e80e8eeb055a2a8c2bc88bd0cb2416cf649bcd2066308c33584493592046431d91fd0a124274e4e89b907fa10f4d628c9318c5416eefe901d2d7230d457894788047791401145638ac6416c81188488ac7158c2bd8f4533c236322bdd05b0ac6428c56e892d22ba0c844b68a9109e9158ebae84f10ac5416e82d8f033d39416e781905b102a20f42bd505ba0b6014c78188491946376cd6c4ca38af222f46d28ca280a70ab40298578a0b71d0c82d8f0308a64642781cb451e0654d447d874306f6205441e87f300b123eef5083511e06114c59847f388da6b34d509b050fe610f4c0a88fb0dfa3a549868a650b567b0439280751f693c0ea64964d01563bac6c0445382422b5422946b38af222f4359505bac9a02aa569d0152dba2b4a1adcaa33aaa0d6a221cecd14da6b1482d844286b755741ad8f0318b11e2e57a878aa1370cac84d4be39166260ce4a88d1126522cee2e8de39b461f2a441de451a1522ee45d98b8a0971f74b329940996732cc15a43fb9b2a0fea665d53528ea14a436040ab9a6a0ad405582ad1546014cbb294752eba15e4665849d2096220c6f14ccba94a014cbae9c7d0ffa7584a3a8aa3271a52f4665887d34ca67d4a1a80253eaa38b49ae80831165332ea5294153732250cc588ca529820dca055c0ab056a332c69a8be3282a0864928887d1e7a79f4af894451a6a332c5f1941510fa519410c8dd525aa05f4210896d0742434c6ea896d074201cc28694cd3a8252941f591031a3602425f1c17d294a2f8cebc85c11f9a4124b3e878515863ac4c1e820118961e4cabe850d02b252525f1d4a517c66994928887d1baa3cf4a3286cb1a06144c1009c19305a1434b1e83eb12da7c541d0817a8d9751146fa89cd2eca2b0c210820138322c94a66896d0a1a6584ea083a107d61b2c6f997ad10aa7c54c3693f5313a35ee6bd915c97c72d14a528b1d2eca2b0c70a98b9164a53343b2896d32c254e472883a104022744a3a87d317c60fac34d4be3a8ea5bc457a8be339da0aac6fa89cd3e2a71748ae965502f63c542f18a83197a0b2a055cd35056a127486c97d10156699452d817d360a3a2252dde4112da0e8488150d382f67c52055c0ab02fa127437e9a6519ea3a24f029acd1f671b4469d40ab825a60b424e963d164a6584141896d074208c4d328dd52f5a21540558a1d2a6a4be49c68af51bea27347d99f1521a671749fa8f3d1e2a627452d40abb33a412a7d9c49d2a6a2bd497c94bd271a38d486980ab1f65440e6ea9d3d2f593ece50e8fb321a63cf2159d6dd05652a0e0298a83055932ceb6e8fbd19663cf23a5ca1d1f7a1d2a87dcf0d048143ce1d88d9a94b730344c5896303712a4e6c696250c921cca3d5d095253a2a8c10e8f4525c2340c8519684a0577a74b128eb10c9279545e68e4920562ad4f4e9625190a29c49289acd043a31f4a0a87ab212a2a4c53486a114b67104b6a86ed0fc5158e870821d0ac65d72875ccfd12a5438e0a297251115268e4ea89a286773734f5a9815218940ee81d833b2115436e3a18d8c9bc77aa455197653c4a287402994a51a6a734435a911910a261b40f594c12b7251d2869d73d1b6a5304b0a40539026014c79e964d32a2434c5519765143a60644469e2528ea7aa4b649db91bc61ad2869c8133d525934ca88aa30271014e55197652c9a654440993f9255a54d47cc8aa32eca5934ca89e25102628744c694a510a26734c368e2d3d4249449bc89b9263236946da9ec111fa0154db297589c674d14bae4ccbaeba24b41bd88eb08c6288cf208d33164a6794cb083b10b8645746de8cca86f724b41bd869bac7a2c94cb090130a190dee69a94a506f658f459283b10cfa5d741de881917b626e44a99b0519ea34cccf2869b1c6648340299e489c6752947d684e12ada3ee21f1c3e31c6541ce56e94452dd238b469d443b887641ca865d7f120e5412e8259072a1874f0483948b3916641ca3d5c7ab20e518ae23a862a8b47168c83950bbad2241ca3a9c75320e5116e23a845a9f3711d47cd50b3a91241ca7d1c4751f4542ae9449072a14735248394f7b88ea3dea6edc4751bb5426e044907287f70fec8394d2b9a5641ca359c4750d65424e8b09072895712ac839508b920241ca06dc0db20e5420e8d49072a0f723e48394a5388ea294a561cac320e540cea509072853754c4839492baf6241ca299c34920e5192ea349072839770e48394f93a8c241ca01ddd9120e519ee33d90729ba75564839489b913641ca055c47506212aaec9c90729de75124839446b995241ca7fdcab120e5252e5c89072a07703a48394c23b01a41ca511c1d520e523ae5ba90728df70f14839466b8dba41ca0cdc59520e5088e9ca90728fb73e1483943238eda41ca195c21520e528ee24a90729c0765648394923b8f241ca2e1d91520e5016eada90729727305459d4f5bb99a2bd47ad8d5d2ce20cb45c945638e86314264dcb4b01f5010eee2989d008535cea428d5d2daa35cc64d96148017002ce2e436b86d6030a3b5d1ad0016) (q (ReplayFast.packedGroup 6 0x212a17dc96d0742767480a94cd3a82290c17d4efb83963becd6084c3a53a340a77dcefb164a65848ae8e2d39ea2a64bec41e388c64c842594efbbc82212a7fdda65163a5102425c1cb0e72212cb248d030109212e39c95c1109622240e5832b253a3fec0389321122611ac2598e9ba6ba0f927fdc1cb109622247fd97d906562a8cd8096752b1260b42bc9ac105462db46318b812c9a3a6c1b1872338223bec6958183001a42b40f1484b954624220e5d7d90396592415190311702212c26187391a52418c59294cd32e208c4ea088631eb65b54459d4cd3a822c94118996132e25b7444688b31b460aac1ce896b1e2a264c4c587c3088228ca261c2a309866b0442581cb2c9240c45c08aa336025624b6e8235196650744468cfb17c659d41b18ab31f621c8c2648a732a4a5b82425c4c33582072cb2482a316da5704038884b0e722a8cd8088ab09e22f44ac488891f6226349bc9f5526423c9450092d103d65782425c071039659241518d29164a212c60a86bb17a256242619ac105467064b949a0d2a6a072c631811519c2186a35dcd290d272c94cb0895a90970a8c69494cd10b2130cd6088bb039659241518d2912da0e844258bd138325ca4d06888d2e7a5754ab683c889870a8c26188bd0e721a4c60a927d077a5ca41c6879900e2500435d8b248d27130c45e87390d26318ccf282712b124ce407e81cb2c920a8c44682250ef51a4e26188bd11761ce235dd5890c3708c41d880fd23825cf4ab698888987130c1de861b0e7262e4592996118c61aec07c461b98c6130c1de80f933ca186c03882a32dba072cb24888d20622e045519c7d1e026c04b1a8995305a56246048b5139aa59d47d89ae50a7a0b547b08c6114e625cc63286928987186c03897291c96562230dcc630c36130cb02461b8c365ca415187dd071a37540e5964919ea2f4411288ca8c375704151888d18c60ef433e80f91866186ccf289111e021ce4ac480fd1275072e1818739054624b4b1e8b2532c20aaca669d412a7208c41d89031170234cc8ae8f152b122b6e11a96c917722f04f48830d15b50c0ebec8c6305462a8c7ee9c7d39126c04cf29589046a3cec0389151060622222ddd89d0b751daeb6e876a80d701ac906491b81fa246a19dc4ed067540ee83a903a8d4721943514723a11a1c8a605cf1d18152b8eeae8ae29e8738d47a14e239c46072a41dcec51075430e47590c2a19723ac8654e9b91d63a6a645caa31915298e5518a629dd70e4c8704e438e4a390a151ce4322124b44da48e4918c652e47219c1122120a8c6a58eeb2c924924d608cf31a661ce26a5ddfd33ca0e346a583b485473bacb2494b918c649246819ac099e73f746819dfd2af276d49a280049dd73baca5c4ceb871a0dca721d4b92fb22fc4775964898c773648588c632fb256247219ac139b257b4e5a95c13bd2194477589ad0c8a1414a5c8ceb0e7248641488cf3024a157485a80353a0933ce69494cd2a722c941189961089a171400a8f7122ba23ac74d8e2d371a3612675cc632b127364e5a8aa3360206a4278853d035a54e4bd4832b2641318eac49cd918c667145519b01283a5924bec9cd93a427364b248c63338a5f6440a9c7d39c251945519b011fba56247219ac1396a2e0481897f51a0633acbd48235035a64349ac9151076208c4b468015126676e467982a304f61d845128ee30f85082e521804298c773640bc8e43358271c4ac490d5396a40c4f208d0324322c94a668235076208c4a9c9c811d521694edc8b791ee257d44e94e43afb277a4180964939b211342e290e514fa3baca5c8e4318c606b4dc687f1104736544114c638602318a721c3012c923baca5c8e4318c62222721c3012c927364ac48eeb29725fd422685c5396a390c39c997504166e32721c01519e612ac45e8e431e3a06a4154853c98c75924f229cd909e253f45518739288a34ea675d5891a0641e27c9de55179a5fa250dc49d0e8620d286dcd33370a0e6a0c9dc8d032672f486d8a1b1a0637b250ddc8d032672f486d94c930d9064e19581931a0661b450d8dec8b473e4c2d144ab91d60cacf1846a3924a63843514a1395465d92149cd5d052645720d5d665035538ced9098d113a1162e7e68e9c9b572a8cec28dab02fa687458e887d27da3b349e68779155a1704b42858b292a15045519d8510fa67d455684e91c6626c22c5caa33b0a32646d5817d343a2c7443e99f50ef2375409d9425288a2ab42e087a9273a37b40cc9f5509ea2c943b283b116d25e54b648e329b571de4da28ded155a2c74948860901622a8cec285c1193229c4a12887d1b564f34f3e8ecd33ea1e147198aa1343a08d4d2686fd170a6914762858b2ada3a747a58a132f99162eb9e8b5d0b1623b2719c463271a63444a14dab95467614a2287832f29040e5e681033cfa17a2151c88d0e5a0a8c9ea4403880665b217dc96d07425334ea08b2532e20bea2c9cd35015666e40be85931a050c0e1819cd08b277aa42c98dab294a24e4a604daba1f636ac71994c09b577aa42c9c5931ac532ce6068d628b275934551976528ea50742c98c0d055646b4c208cb32eb9164e7de850d399a0394b9e8235126a2a8cbb2941d35ca37d44e6975d0b262d94dce990d32c20ec4e2e8dab2d91038e90a85e2a01737ec642478b943a0e343c54a039406) (ReplayFast.packedGroup 6 0x5114625963d164a65842618ac385562b0a555d6852c7a25b41d087651ca22c94cb8925d031a7a74b128c851b762aac3e2909502563b4c75993dd1ff23c4c5d94f53ac7a2c947a9883498977354f66858295872d8c69d4f53b2c254d48ae972d1c5a3d4a68dc8631a05440e2ad9b2502463d6cb6a87f284673cd4c2e82332cd1052eb6e814a8e5724146dd8ed4882725b41d08b25082633543958ff4936773d4648996d27da020a23dcb2532e23572739c81d05ea67324ddcf551a0a26ec73989b308f5434e50a9b9505d21ccc5ee45abaa0a06ca3f9cb1b14050dee76693ed1342020a7edc5f339193d4e99285d51d9a4b942d48e851ea63f6a689c4a90bc5106e20d8d130ab52f4e1688bd2869764c455592910105040e58e92910206020a229c95b1b1923cef2a80829bf738146428dfb07b92b8eeec8ae3260136eec988dbb1272020cf2a8f7d11e5012e64893790105014ed6680829ab73cd467e9c4499371e4cd6e43db9cca5ed44b683a10eca3944a669d41164a08c4cb896751eb62c6c08d83db06c653a4a408c9a9bf725b41d0925d1bf613ac17d885497a72aac04141cbb062059247dc8fb2f120c2c5329835218a4164ac29bf53cfa07b412a81cb371a21945e9432390f62e34041400396e20af48f2836113e50e8e41e83a300060c8a705c83d1b2a382c43d83a301050c8e619808291f71c9447d480388c6200c9908323128614e249dc8191922020cd829cf52e82114447dc1c500ea072a6d5cb1d2c121de4984928139ea4f34766878501065d84ebc9ed5360a1bf48fe83b53b6a39b4a5e956d25f219aa219daa5010718e4dd08c1117c5396ebf68a750fc90cce1998db2861719f41854353b54a60f474a812c92a719f44a9409b80c227ca54dc83d153542eed728e652cea53343b2896d2a724064728800910c23184c0e973112d523ce4798eb085a70f742b18b8b106901aee2a806a8f0732143c18e43145a78047d9cf451f65390e58e9291102a4a743bc8905179a68847218e2d29da066428d8d029c872c7443e8e43120a3a042e0892d08d6368411a9f55306a7734e548cdd349a0c8437e9c5d170a29f41694783be6a1e0c51690bb164a6584f9a915d38ba38b4cf2846b28820e345e69e5535ba6884996809b003209c4a8e861936b26e3204ddcb52de2241285dc8151c861084c5c851d217612cc2358ebb12d11e0ef9a87830da210823c1df351c862c94cb083b139a236f43c190bb1fc6723404d88e133ea1f6c1a94783925a2bd480487831ff738b4e048ffa8de7435445a9f7d253a340cb788421046a2c946a89961076208c4e7682ab1442260c754839d0de5068e642857d2a6a2c7448281a3391a3d2c055887d279a3b34cfa84e9145a5c2459299612412045472d41a3963a068c2628199253a2414faa984d145a340c7a28082834705d44828b1d01565f5443e87793cfa4fb4a4a939d0346066451684333eaa07427a5c86d1c86723404d9c091fe64de4d7687850dd621346be845c8b173d2c2c54fdb98b21bac7ed4e43838a01d4721413ba84a04ecc989a9102764b22555c9a9255a782430c8aaa99475094a228aad194636acbca880311f624ec4768ff307d6356c356493ba88a0e3449d4d5b955a23344019c99164a65841558ded1ab635ac1d89a8d202624ec47699e52d0a014ca56804b3eaa114a025d9d510da43246d0951d32da79545e68cab0162012c996801880a7675402990c91b4259f430c8a6880a77d54552824914d21bb45ad48fb900623ece4c8b2532c2511402988ed12766794b4281f3155a3fcc6d09b8d0c3265b43ba967d14d279545e68be3016263841a54053b9322c9411887fb00a666c247ddf5539322c941d884538b627732401c463144642cced04dab9b566ed4a2284f50ef638b47a28ded368a65b4dd48ecd17d1328e6d59bb5284a51145568ca32f2a13d4592823127d250946519795288a2ab43ed88e10f0637b2651d4451946200c2354ca3aa6a726459282312e7a36aca4c40539c5a5422615cc2b0ec1408e71893d08af71a945ec43f3902a0fca4a5c6fb2842252a425ccf90832212a865d19536b1324e4098bb487e70fcc4404ee3bb0a3b8c40a9c7d15462e6464990cb04764cb42e880b103b21a342bd90232f2915ee64a81090a65408eec28b4515462e6440a8c9321964cb40589c7d04763b8c8dc4c939dc62a8c5cc91a1102a71f45519b709dc72054e3e8aa317326ed44409cf91a1a65e462c80b119024cb4cf2823b1c413a2e9469d8d1d1541ae066906a84f736ac72a4cf3964a0ec4b6494cd2a7208c4cb082352b724bc468e8a2514e60c346cd421ba53a376c3a18eea98f7375467a8c7b0055406e10d901a99874064b3a8225198646022b5d55d0ad53aae40a934d10ca0ed230dd9cd07a2485424d4c63adba4812831cf9d15461e92151c2a332da3b34514959534c90a8e6d0996c9df776646cd435391d6088a3a9c5030f6a3cf43a98463145a24b4f22850306a61ed2695c4631a552f8e5f1884b1df60a8ca22906309ea2c94cb081cb2fb223aca9a8c632b823a5458e861b366204547558d408c373becb24895b17a12f8eac4884b1df65924151944520c613d44b680090eca3944a66953917022864d809ae52cea2184030981d073225ae80c93d92cea3944a7490f123ca2cccfae5063925a))) (q (ReplayFast.packedGroup 6 0xec4cb0892d15ea3d4c40a96dd22ba34cc15587a303e62c6c1058f153aea49a40dc8adb20450a0e9f69a409f673b6c8b887fb2ca228b40b2892d1f66723414196b51fe63d2a141caf5143a7904592823106c2658449682d322ba0a0ce6a81dd13262dec20d47fb80fa1fec94e9073168a372c496963d2812270ccfc42d3951634ca3fdd651223941ce03e90731ea61fec496917115ea2054b1e8b25266208c4bbe92cd143a0b4ce0c836110a609b4f46871906d26f840418bf320ca2e0c13995c110ca6df42da9d0924192fce5f99010a0e701f476d8f530ff624b440a963d164a4cc411892cd05a6447483987d920ca1e2c3758d330f4609b44fc99e517761c0a3fdc7fb15ea24b44aa87651ca25334ea08b2504620ec499891712efa4b3450e846906c265f4f128ef128aa07744f184b913d666623fdd11d15ea24b44aa8b2526621d947a980989f474ec47d14f4b9ea63d2c7fd87fa85a73d4cb2c50739db664823fdc7fb35b93b6e39281c500ea2f8a36dc96d00122c94cb08f5322ba202c36d81f31db5424e1968b7a85f725b41d0942d00e6599417d4553aa2a020a375c5f33d1907ce68681f30dd517ce2f998ed0aa53d4e7a983dd3d3a58948499073163a1704b0496993c825d743b2901905a632443bc887d01066be2169cf5321267a7483996992eba0b4c7028ccb106941ce7a9909305a638141ee9e9d24ba0634b129535043a38542108b250eca25b411890191ca2002483988191922020c55a880312765d74b3a84292e62000c6ea8953012524ee40c8c910106200c9dc8fcd127541ce7a9909305a6381410e84210eca385441a9e2500923d4c1698c8520e67a72849cf5307ba7a748498b1d20565d74289877910fa42540548dd53cfa67d4592876532c20ec480c92a13eaa5b246954513a0565d74f4e90930c4140aef4e9093163a5a147a983dd24ba0634b12929d2056144c9288d030ef260b464286492c7a270e59289c310a540aef4e8f5307ba424cb42883520561de4324817b1e8a14aa0bdcb1d252258942e08dd5179a020cd2686fd02f66842849d685043a3854b1e9093106a15a470a963d253a340c6f450939ea60f7410e8e152c7a2c94cb096853d3a5894849975d08a61ea49bc8083025612cc489935d08d504ae55a975d1ea60f7410e8e152c7a25b4004876520322c94118996124ba0634f4e962515ea04ac6429c190f8a1ccc6ea89bb8192000a095d1d93b927172849cf5307ba087470a963d164a65846958f5307ba3854b1e8b2532c25a14f4e925d031a424c6429c190f8a2a4c155885392da0e842dd8b2532c245743618b1b10a5424ef4e96251b76024eee488ba9ea724b4f4e8f530126087458e909302d23632849d093288a17cc0954093825658f47a98a511b1a33d4dd49ae902567a747a9963d14a23634049818d2c4a66244709c1d1375024e0959e25212658f43b28e51164a08c49988f5324ba063450e809308d2318c16d88d51ce636340b4861b19b5424e095963d3d3a3d4c6428961190a2c949989e9d2c4a789405094c92eba42246c69093030104aeb1e8b2532c23d4cf4e883502566cc46c68bd3106a7a743bc812a97a773d44ad975c825758f459299611ea604ace7a8cf508a65d72095d6253d3a3d4c0958bd3190a3814b1e94cd3a822c94cb8964d15861a4c6c68d2128ca012c87587c509d6410c3968b931c992b0ef4e8f532c4a04ac5e98c8520e754d48394bd38ab22f4a095c21d2c7a5334ea09e9d1ea62bd409596dd15861a4c6c68d2128ca1cb460a847b1676056a349d75d0d2658f2561c21d02567a747a9962539ea4ee42769c1d1586363469085551d9a36848658f8c95875b7457a963d164a658492e818d1586156a095caf52c7a5334a9c8b2504627a747a99625190a0b44afc90952de208d45d08b6539da6a84b9e893925521f1481e812b086a1f8a7a9cf532c7a440c59299610a45440e8818d032d093d4e41a9e9d1ea62c74b42964d24ba5894b1e8b250eca25b4cb083b120320e845388c851bf6629468d8dd52206288c84a8855182a340c35d8d8d09d2168c6d183d31eb6393481d892b1fa53d6ef969c5d37a2188a35dd6850d76340a881cd1b3d3a3d4c5388c8522065d74b1e8b2532e25b74a669d41046249740c68f5b1166048a881d63d164a65c4b4296dd12da0e84a669d41046249740c691030c91346ef4e87791ea5280ed928a029ea73d4cb1e896d07425d7410e968524ba346c6ea87b300e60f6cb1e8765203225b40048b2532c22aea1edcf532d0a5d7468d87b3043a49740c6944507b51ece10e8c851baa58f43b28e5120321ecc9284d1bac9a3d4cb42963d2ca237ecc52896d00121d9480c8b2532c25d7410e925d1a362aee6d181a927b22aec6994d1b9ea658f4b288c851c0a5d7492e818d2dba048c62588b3886a22ca7a9c21d2d0a3d4cf12925d031a7a74b12963d164a25b4cb893310742346c6ea86490e76033416d843539aa6004e36896318fa6eb41a58a031909346eb1e8b2532e24a74b288c851a3658f4592818d17e6340a4ddc7651ca22c941d89cd11a6609d44dd4bf39eaa341411893312dba2fca7a9c21d2d0a49740c6963d164a25b4cb8996107423d4c6ea8649179a7954041885512c62aaca2280730b761d6c6258ed3084610d43e180fb07e2104c0799c5c9da7) (q (ReplayFast.packedGroup 6 0x140c149835b3d39110e40c9cf5088665b21adc5031db600e4cf2848303f22a8ce7a9cb52dba6ed47749a1c85270a4cb42856baaba15ac1ad8083360a5462149cedb2dba2a8c0fc8483007271f4e5a99e5052608d47748761376a66d441883a311a260b479a8d8310590a4ee7a9a1c85673eec60a82b33d3a2a8c835dbcd2d810ace55182b317972f2cdda42b396da0aca069db4501a53eee7dd906b052630547c9826b134632142a18483007272d4cf28ee884d724144d1d64d13453e6e55188151fba00e45188f9a9f270a4c8358fbb1f263054159d64d1db66294159881509063f7401c8a3138fa20ac0149cb533ca0c0cf6499d504d61caca8486c88567014c6424f93a0d60a4c60a8f9322393eee8358aa305263054f9a805320d62a8ccbe506ba0d62b72515ce4b032941ae14987b5098612f2149cc15231a6274149906b182a4634c4e8a2b031a7a740ba864901a63eec41a40d395466142515cedb111a5b740fc80391baa67940099c5d1ac675d48d68321046a088407a831520fa35ca835d06b21c2063492e8d8d0c1a2acc501506b9db65b740fc80391baa67948358ae5002671746b19d75235a069411a9481260141ae44696dd253a41ac6e58f3b034a08d483e8a0285272b747ce964d155220541499cbd0227044c04a88a303292ace0d28ab282276d145444293ac9a2aa4ade8f9d111a5b7414580cd012a280ce6a81a50526044c7168ca50049280e1459b250bfa280c07d85ad3aea3354cb08dc305562d8a361d6dd0d86287444688631456034c15981c32d4a077413a808d2232278c4f58a3509151b0e50e8f0a8517218c95a80f505160e843618d7a8197032c4314f0b9e8a3c2a7cddd011f360fca4d1c0531e1a2a8c5294053b2621404b289e5500a53e4e28096513d3a3e4c8fe848289875944dc8860295b72b6c2619cf5134624b4b1e94cd3a8254e459283b132c265c4da28ded119a6a34f2a8bcd1ea634cc8ae8e2d05ea3d14596979508d6395403e813b288a1d6c44d88ed285a436a44dc8cd351a020cc52932d1136188ce5a8b530fd609d4d0e843512e22eac42d4adb898673d44d1892d2c7a5334ea09539164a08c41d89961368a37b44669a8d179a3d4c40a8d3322ba0aac78a8f45165a25ec19e9a1d046a2b6ca0294252de272d46a549a3a53a340c496963d299a7504a9c8b2504620ec4cb094091346130cda2929d1a6645741558f151fb659343c189c309aa414a4e1c9c31e8a372a7edcf5309862f34f2a892d2c7a34cc78a8b2532c20aac8ae94cd3a8254e411883b12812020c4d19b91368a072c7ed885320a72b6cf1e4fdb9ea6130c5e69e550106268cdc8892d2c7a5334ea081cb1a663c541c68b2532c20aac8ae8af507625024da29c090f063f6c4829053165a08d432e8d9a8f073d4c2618bcd3caa020cdc89cf52d6a1e0c0d186f293474a7468189a3125a130cda2963d28125df426d89c33d19136e7a98d33071a44745d4826c93474a7468184c3179a79540419b451ea620544d1892d2c7a5df4592996128123d4c69982ab071a4474f469065073609b49568d4b2e7a47f426d49a3aefa5024f4689a320c9414e2619cf5284a3754e049f7d15ea414cf9a963d164a53343b2896d32c254e472883a12f5a1b0c42a880b1186303478a9ebd0c9a2414d7287d31382262c1768fd51bba048c3cd9b9c8987130c7a987131c5a1dccf2044c389861fec7d98c992c7a2c94cb086db1a56395236dc6db09864a747d98f532ca25094a228c992c7a5334ea08b2507626584cb88b45119a6a3440a942d12160bcc7598d330f4645742d990db086a0bd40f985e30c2649a41868b432ae2773236dc4c30ff63ecc7a99651284a511464c963d299a750459283b132c22334d46881511da3aec72a8d330f46457436d82f503e67794186924524d25154ee6850b0f8655c45a54fb3898659444968fb3194601f27d9c4c32f2a5944a128d29164a6584cb8892d288a2334d468e551f6623b46a98f639ec6394a7d9d8a509861fecb28892d2f2a50946949445119a3d8c36d44c38ff6130a4d1de4112da0e8458d8b2532e224b42dd875b0d86132455c87c3024676b42fe89a28ff73d4c3fd96511f66509440a9535125a79046518b251caa5b745f9979515522a24f208b2532c22334d468ded19370aac1cd4bf3b51a2bd45f94fb39db64a747d98b451b963d4c3fd88151936390c758996d0ef269949f6983d01065d04105892d2c7a50247a99c19138622ea105cedb34ca60f43bc979132da4fb475894ad14523fcc2d048bba95a3bf48de8b5d265a1894c6a99e51175390ea9a8fb31552326ca04929d168a372cf208e430416270cd944e439ea63eccf2095351552326ca04929d168a372c40a820b13861d2264dcf531f661fecb288c9b1c861e0c379df350de6241264dcf533c822c94cb0892d28124a745a28dcb102a54d4b5a8aa91936457469982ab0f460b4c7168f15141610d4e6a8f73391a178c7929075053a0a8c45a9e389ee70e6c6b580e513553ece3fd8fb31ee61de4f2087651ca22c94cb0892d383245c47a990d3138607ccc6087a4a1a73b6c59282312c9a5944869851102623fcc6ba4f73a2e22bd44969e41164a53341d882312a727504c18820b142a28741b080a5046a3dcc5108ada841779044b683a1299a7504a9c8b250462) (ReplayFast.packedGroup 6 0x12f438d8deb022a11243d49b9126910aee8f682ba801759d41b1908d09921f2c0054fbba79a6ce27cdcd8b22ba10446cd43cbb2da0f2c1f040138d22348441190908e371c6c0098f9b15463eec41d90e91f761c6c0098f9b10762a8c029821d0c1a3c2c069818d10d5014e7dd871b00263e6c41d8aa3253a014c5a28dbb1b967724469821c80a71c6c7dd80131f3620ec009871b00a664c4cf0810a90d749746428d8d10d62b4c6068f1522ba0a2c59685ad132665c4545875b0f8521aeb6e99411dea0a2a785d171106a3c2c4359c1d1d5521ae50e88db031a4254642893510d65b74685838d1e2a264c5bd886303761b0c0269d411485342eb6e8a1d1a16070c0ee849a8217425441a8d8d04121f1449a8f4502153c2e50e8c851b1a5b74785483bac9a2a8c94e88151fba71f4b608029173260b4f648b452b02372c531964134823754cf2801b343a6ed4466838297972b345e58e4b34293e6e009871b15463e6c3ce8e7d0f1a183405283dd102a3f74e3e8b992b026904cf283829f37004c38d8f9b15b25a145518fdd10765da470590c09f371c6c0098fbb1f3623cc94e8c01190a1eac6e58ff3106a26344698c0d3b923c5492e90951b1a02ec7a18e4d1ad64572469c60d24ba0e0c84a4ff381a620d23d5d0991c5a1eac5518ff31d566d143d4883b3d6123cec9892ad099665b498c88f29f371c6c0098aa31fba71f4b608b9910764544c168f9b11a667948b88aa3253a292c4468f6b19a6372c1c18d1491a72a8c7ee8b9938fa20547509a41276273e2669ca1d3c4a334c4699e3c9ed71e9456695551ed635d27cdd9313722020a705dc7d1fba205470583a30cfa3e6cc8e8fa305410e0e11a83831ac6194ce2e83732f1a1594e4a8a7311a25b22669c235143a0b84669837299d733acd0a47ab8f563632525caa3145a7cd44828a1d3c4a4b8435088511c5a292a009c01319561c6a41dcaa3080132aef4e8aa30d01004e38d96a891a73d144698850835722343ee81aa8e371c6c56e883d097a26ce2b99ed513653b6e76d8dd886173b6c185484b9db6212a6ddcedb1b753fce76d8ff28c073b6c4e844039db6100a1f1cedb07c50fee76d83fa88773b6c21d4eab9db62382081cedb27710ece76d83b283d73b6c0f54c539db601a25d1cedb03f10dee76d9d609e873b6c7a1509b9db6426a7e5cedb24512fae76d8bea87d73b6c2c444cb9db661a2035cedb12712bce76d927084073b6c101508b9db6422a841cedb21051cce76d873289873b6c95c440b9db6102a089cedb0b812c0e76d9d7880773b6c01d49139db6244a131cedb1d612d6e76d98b092873b6c4a144bb9db629a26b5cc0d1ad62cb47b58ad5046a3c54b2a84bb16b67a44cda8fc511a272441d08d9b13b260745868ccd267a2b2a25dd6551782337425d83a129ea167458640bb95aa08d48d69c9504422344e489e9117722f04b6480bb13a626acb2a898b204a607238dcadd097a761438d8263181a3c54581964d155256f47ce8fbb022672f426187b515a65b74145915d0b5a2cb4cb889930eb62bca089c8151f3a130c08987b49607761476d9a6d33ca56f47ce8fbb160672f403587b5111a132cf8683eb2e7a62c430c821928ca3f2a265c88d1e2a3034b2a9d9d0b5a3bd4cb084cb3a824574b508b2d1ad6264c5ad94f5352a0dec4cd81a5174501ae8ec93453bfa36d46e080190fd201acef44b039db63fccd364263897a761413195bd1f76717456984c30f69098ed368edb0e3612f4ec28fbb04c6006c6ea8b028e371a141c69d850e367172145cad310aa2c6c2dd828b3e9a4572569c88d235a0c84cb09d4101ea16b442a8ad33b391c6e7dd91ad32c2412c2d6871b0f690deef0a9ead1355098ef86965504c5110e9968e1d01053eee60a8fbb08860dec7dd4deb8ac62e2c04a4fbb9db63eec6f59a6d097a314cc16860d108a2c7408185c10671314e76d8deb182a761462987b515ba599434284bd1f7669b47f98eab1baa180c0099d3d2caa7c3471a8125195620ec1a69c4d2aea26b2009cedb2cca1a147dd9a6d1fe672f4c4e918d2b7a3e740ca82351ed6004c78a8c0d2f5a370c0c585ad165a2b2c8794eab9db63ac45ae996d34ca4f349f6983d26921894d268eab0b15400e9e88d09181a2f12655c8650a5a38d46a18dad13ca32ac7d2501b9db66834762834d2035314e6f58add1db637ac7dd9a6d182a2054efe8e0118a64ab4c6c86850efa06541c68ca506e537ae60a8deb2d0a3f747718f9a9bd73eec6f5900320d6402cf4e4acb966a16345654c6b804a3c94cfa8c6b10f9402e805882b106a1eac549482b9db6402c551898d13a262c45ae8eb1282a186474099f522a248b4012506b954641ac76d88151fba71f460a81f9007267947cd882b14620c0c2bd8483396a2a8cc6c96c1305a1424ef486511076758437e9d2d0efa329415950039546305473e83dd090600e4e5a99e5014a0e0e1c197a89bd73eec60a805320ca3c3460a8c531f367a72719cedb1e1a36d461a99f5131a38ca159caa305661b246f5900285671d14b2a90028ae754642b99b05010658245cc4bdb99fa2f6c87580829f773eec1599d8506f72b7441e8815182a73d425e85732a325904d82837b0bd10ace1598fbb182a3e6cb42856b3d39110eaae8aa308850a4e332854d01050ace7dd8c150566)))) (q (q (ReplayFast.packedGroup 6 0x334b288d791ae907ee38d975d03f605f44659475046a018c715850c80c71c6c5f58aa32eca183445e802300c65b741de8a413e5a7c54626823283f71c6c5f5806311965b74b26975d15465d944e68df50c1a32cc0fd850d04b63ceccf28f1515662b2c56982e322ba7c542c9986d05162d8c06545938e3612745f580230b2637d40ba93792f121ea483a85e30106110c45a8ec5069a592473d9a4d1ef52b2e38d8beb00c6232c55197650c1a2acc6fa89cd1e763c5412d96dd19664634c4e8acb140651d411a9ae50d1645742f19d65126620cc35a4f3b8c1a5b7444683831e7671740d291ad06422b4c11080f5231a2b8c21a8d5c84b71c6c5f588cb00c62734451947491971c6c0554023bd3a1c6c69a8beb154665f401188cb2e2223241de88bd04b67a34112825302d600aa201caa32da1232e03e871b1a6a2fac551997d2efa2a34465888d00465c4446484031e864194b6e804319660dac391802b231a306a7a1caa332fa22acf4688c905324b344c69a0d1e860f8c3818e2d04a5002eb82981c88072a8ccbe88ab3d1a0a64966977d151a37542019065022631740058183a31a42b40c14403931a683420144fb95466282465c0230e362fac0319e9d223a4d14551997d11964b3427d8e2d255a43ec280925107d65cf45b29b6d0b6a6e3449a8235194a320a27dc71b17d6018c88e8aa332fa59446ea97110055232e88e8f0d3d3a2a8ccbe9e4521f6594428088112e7a375446599e524a231f42da84fb076a58d46054d2380c632145518eeb03ea13c4691883480c7164c79e402384da008c7de8beb15461c6c1c6997d151a5df469a971100c623241c18cb338ba2c2ce4a8b0539223c82011c02317d674e42b187dd17d62a8c5299171071a220ce7295552cea172a2b1c023333a2fac28192cd0ac64192659c8d51965008e03e826d0046294c5f58aa332fa2a34bbe911d111a1f741c6929909fa317447141fb871a412c0fd4a538e3634d2011c07d04da1c6c5f58f0d1546008ccbe97113d3a294c9568593154665b44c69ea124a21c2c645840b28621f646359f31287a1dd42808e2d26ba45241f283bb05865f34352889294a764a452940238e364ab45f58593154665f4b8892cd071a210c0114bfb95463642875ccf521d5438e8718adc90b70b9421e8a750525128edd287bd09452dee55c80fb16f631940a9476b9f321daa871cf9937224ab45389ea124a255044889415102263646ac84ba8187599487180c280d755b43d4844307651eee3069d809bb737543bc4beb97d6376c38d87bb055a3e740359cbd044a256c439802b2cea216c0ca406b80d62fec67a842a97d71eec5fd871b097a0ab46ea8beb397a256ce4a88d114561a1456e83bd0d067c34f968bc1032928ae51587ba97d73754215806b8f7628ac34250eba1d6012a215cbfb097a2b745edc3bd06d22f6a6edc71b055a1ed46ed884517f62b7480e8f990f7612f42159cbd044a018c0358684885718c45fdd5bd0f761c6cec28bfb055a0454b6e8f9d15ba10ac0ca4113a2ba094c8fa8ad297f7761438d84bd055a1ed46ed8add1f3221144559cbd17f61a143b5d34500d701ac1204bfb8f761c6c1568f9d2b7a0e345fd87b50ed671725fdc4bd17f62b723ddda6d097a1eec0898beb3b0a69b46f586850cfa146c3dd84bd163a21f43bc956d061679f4cfa878516ba60d4dc681910985216e11a91ad001a7254110901911a27a4438699692d922ee4b72981910b537aed368beb3b0a37ac3da871b055a20ece5e8225071a1f74af48c2a8f771c6c156883b397a0894422860d19861eea28dda6d17d6761425e871b055a025427888451b562b725f5c71b055a20ece5e8225097a2fac0198d0d163a066428d8194866744641994beb8e360ab441d9cbd115621126b1c235071a1f746b1483b95ba69b438d82ad1076791404a8e2d02ea12f45f59d8500f637ac3da8aeb11f6406c3424aeb897a2bac1de8ce319ea254c61d4aeb8e360ab442296751bd61ed47ce95bd0d0a172e3ee838d0c1a404c2e58d63001a68f446a81a51ca22baa5f5da6d0e360ab441d9e45012a38b425e8beb10461a140e99a0d024a2c0ce0a8f2b0cc5074ed06956d16b62994c1a8f69218a07b482c48238e360ab46ed87b520370e343ee95e91ac52fae38d9a6d055a20ecf22809509fa31745f587b5108a12f480d99e5071a1a14d0687a908860eccab68e950405406e306871b055a59d4cce8115097a3e74ade88e30d0a5e243d4937908866f249a4873920367c344e5d6551825238e446860d2cea1f746b18c1338ba235485691ad001a72544c582212032724401089ba97d721143069a6d097a3e74ade8beb0d0a0e341c1819490772b740ba9a6d097a20ec4719d8500f6272c47d8685071a208c68e48fb8e3623ec1de812516060ecc67187310cc5208e8d682210e360ab46ed818893971c6c1568ddb0f6a025450e84bd25f2272c0f5868491c720ec38d84bd055a667408a87a9163a1de49bc887d032a3a046ea8ecd3482679447188d890771c6cd3684bd055a2114b3a883b0f6a1ea49bc9349104676140e986850e66375401548238f525e84d82882283a712f43d4937926921c6c15696752cca1f7444681d31baa6994cb6826318fa51947e69a4d03561cb4e9e950d32ba60b46204ce38c8a6a94671483bb4da) (q (ReplayFast.packedGroup 6 0x6cb415d4b73b09a2dca679cdb3179624b457a9975164a08c41d89961299a07a43cc990926023474679862d256213f42658ddc8e372a34bbe8bcb103644746d992cd15ea65d43b290193d3a65f438d99e5181a0e3413683bd00261a44f468ab5079636c46ea89f325d11c6e546977d1796206c88e8db3125a2bd4cba8b25046260e43e5ccf30b6936ce5e58af532ea1d9480c94cd3a822c941189961266248244148db30f966c425f5cadb1795404e8099a149d973b2c79044cb8f424b044c546038b1a7594c964fab9f5601f2355cbcb24c13eae5e58adb2efa3eac1558d349f572f2cf4e8fab17962c4e56d8d3485572f2cf20896d07422c94cb09409125a0aac6998b1b1b462c4c78a8c0287270e4cf9a47938f262f2a0fdc58d3039240edc882d10ab2020a051d6750e1a028c1d58f3336ba65944814ceb8e122f8a021d69d00852f2e5e58ceb03f62f2cb3a860d0d56180c2658beb0e36044c725853b1966008c112802b18b63754b28850280472fac01186031bda3bf445e876b077a140cb6e8a413e5a71146ad885a99672fac01181fb0c061aac5e5811309961c6c29d93790f52020cdc885032dba3ec4faa967536826b943068c5b196638b45398da126ea176c43e411397d6132c38d853b03f62f2cb3a860d022608944ad802b001a725430e9ba5203239446209c910f92200478288a882272fac355802303f62f2cb3a81130a060c54d0e9e3d21d6172c76a4113b72259448948dd500560894f1e4bcb8d56180c5f581fb00462a8c10e9bb5231222f45e58acd305a140c72596dd342a43ac1de8d75181246b44ad46ab899607ec355860d2cea044c816921d03525634b829961203239448ae8671128a17d47168dd51d15044e0fd86ab2cea18343018113126a08d4d728fb136820e0c67d801d3aca30344c189933eba2e6c539958d26ea03241894a73876208c49428a732551044e2658beb0e3614ec0fd86030d561834b3a811318261a2a089d64d16da5b741b1811319661c8c5858b051e4214f40c19d4103961322345c023120a1dac76a4c1383f61aac30183151825044e089802a98273ef460946ab8c06132c5a281fb00462fac5519d6d0f4a08743558935046a2b547258cfb342a1dacf9a96dd0d1632cc0b98da31b3635744c995cd0f860884f4846ab97d62a8c566460397d6132c5a281fb00461c6c29d86030d56100cc4c8fb13eaa2e2c72a91892472140c32191551157089462d464397d622f40119c7d099634848759f58971707ec7d89f5517d6132c5c586430a05100e55184033769180e5f584cb03f6008c551902d3ada1e740d4860d131a14f430195d08d5707ec35596752b4207ec35588ab17d6008c2658b3306861f74f0a9ead1396303478a81eb12e63ec24e5c1fb0d5622acb3a860d139626ec11a8fb1003a274c5e095292b9a13f4110953925e225ca4ddc4cb004607ac5f54343966622340fd86ab1156183438d8beb0046132c29d8c130686303478a81eb1f627d5400e9d6512f6262c31e864322aa4de43d48083156a00844dd83f88c87263471d8f2483d702944c69e3d03d63b521a1c1fb115659d430684cb0046272c94c8e2d0686455489e825d26f21ea4321808308863b141a686e3014a3ec47749f55396a6e3496c967d09752cce0fd86ab11562fac01184cb15462cccb9e8fcb071a2bcc4c686029f971834265802317d60e0c052898d1f952cce5f5802303f61aac45596750c1a132c6098af3131a0d0c7e58fb13eaa0074eb28f25286a25ec2444fcb9f9624121a1c4cb03f622ac5f5898d2cea18344e5834301c12bce8aa96b515e609721a1c98d0685304eb3a860d071a0e0c6599c5d18260034e4a90ad3aea4064e4893d91e4264f45828f3123ca2cca355d99d17d6132c5a281fb00462a8c38d8e7d131a1aac3018d71159a5cf4c168235185630341c68f151f3668546ea8b5d04c533ae0fd8cf09c673b140414b8b80462fac30684cb17166a344669a1d07060e3447693451c651aae5f58aa30046132c566898d03f638b41128d7503d61aac6528cea899707ec5f584cb2c9a7b24775961917d62a8cf144eeb899607ec5f58aa322e2008c775860d09e259d44559ce5372a345449a82350706392c7d88cfb181a2f7400e9d651306264c5799d6915661c8c1b1899b14e61324632918d02953bae2658beb15461e94aaa8eeb11462b32265c1fb00462fac551871b09963c0ceb4833309e2285441a979522e2345462d8bc310f62922199cbeb154607ec2658f033ad22fec19944cb83f6132c2788a15106a1c6c5f5802303f6667427888ab372a1ea49bc80831a4634541d98d6303d62f724ddc60d26ea0a341188009370226ea1d9c71b17d6008c0fd999d09e222acdca87a926f2020c6919ce50c1a45c468a83831ac667945ee9a0d088601ac1d98b5b040618641928fba9a472a8ceb49b911a45132ecce81fb00462fac551871b1cfa2fec10e84cb3ad20cce8ae8beb1546555450e81fb17f61e948d6800d04424464234833313b6044456644cbb8fa2a8cdc8965109967a846bc89fb048121ee45e8c3310f60c8c1c580829e0707ec5f58f0309e22854bca86b310693c0e0118beb15466ed473e8f032aa92bce78686d938d208245794eeb83f679140118beb15461c6cf9a8eeb1e1a6e44465874b01d66854b9e88049197) (ReplayFast.packedGroup 6 0x4574799808b0b36418c5669c950642658456a88d1392203d42d6928515f6196c07d4923822a361449150c3a1862f2ebca9d8517962a8c70950c3a2e2340c1ec9083154675a45918d1518b65552591cd03164613c46ba50839a0602545919cbc8d4745c4b26953515b624b4f2081151b0a2c94cb086a30aa6202c8ae99e5210609f48618c1516d65e54f22845a96d77904592996122ba24b440582f50da225b41d08009299a75046818afb16d621546d18c029247374c475823b0472420c2be90c33792248c9d6892520f6422c51d8d98a10723ac1428ef28d47790459299611c0729248ae403b8a66192a5d1db4517451d4e3a98a628a670cac51188eb0a6608ec01d8ef31c06086492686a3229117ae6819975164a65844ad9e3d10ba13f46d183b10bd602cce2e45eb9c5a288c2f5406b863608ecd06806a82a73d545de8152818759d478e97f535ca030c841969d09a653a49ba961d051a65c4ea083a10425420e8469e5d0185154edc887a90aa6020c8e290828267118c511813300b618cc33d464b8656288c551864b286a332485545f3917a17cc2bc901d2066112482d8659053610cc335843d358a046498280f9359a42744889de90c762e34c4683fd1c663b720b1d28502c63aca779cef30b850fee23183fa9fd74a147f54f63968a45c47b14a6b94d612f2779cef30dc1298ed3687432d692e8e5d18f8314c5134e43084d31635066e0cd86fb17c542ae47590ab02662f8a719d0b52e1a38ca7d5cf5315b9284e50982aca1470f748518adc9cb7140c3da4bcb849637b24a5cbcb129534ae5e58d2a8ea72f2c3a944ab979612aa0c9cbcb03250fee5e583fa86372f2c18d50c39796430a21dcbcb08750cae5e5832a9d772f2c75d44939796124a701cbcb1c0542ce5e590b2a1572f2c85550a39796428a741cbcb1d05426e5e5909aa1172f2c84540db9796036a841cbcb210541ee5e5907a98e72f2c6395033979640ca14dcbcb053514ce5e5853282672f2c099464b9796192a711cbcb1c4500ee5e5803a9a072f2c681467b979619ea0f1cbcb03c511ce5e584729ba72f2c6e94ef397963bca489cbcb122511ae5e5846a92872f2c4a14a239796288a475cbcb11d517ce5e580788df72f2c37d466b979619aa0cdcbcb033508ee5e5823a84472f2c11147db97961f6a231cbcb08c5204e5e5881294772f2c51d49239796248a2e1cbcb0b85016e5e5805a9cc72f2c55184931cf9054ea168153290a5a9464697f890972f2c1958a232a6a3f7442545abae0a1ad4ee690bd2299324e5e58c931ca901cea04944516da599403985ab1cc62dac01045ab8b5634ca059cbcb01651c6e38d85f317b6086a251d1e5381a128a425d4f1109530ce00e83789e373c6c6198e5b01052f6e67a8bda8e372b6c28647bb95b651d21e1ce51078672e43dd4553acba154a5e5cbcb0e3639943c4876512da4064728800928123eacb3a81a908525cc4c4a85fb132630344b58eca9f572f2c38d8789164a0ec47328fab132633cc0d291b539aa0e4a679cbcb12f63c541c68c0d28121e245928231072633cc4cd91dd01ca40f4954839b0436236c5e594090f1225b41d080090eca3944592823132c2399457a915d15f6038c2f1900303f6180cc9e9d7509e5266e78a8c0d179650243c48b25076239944cd8973086a51524cdcf15181a2f2ca04878912da002459283b11cca25cc4cd96c91935264e6998bca91b72b6c6d945fb9796698250dca1b145933ce5e58cf312f61e2459282312662399457a8a1d0bf6236c4c98b9b28e2160c849855a99e72b6c6fa4db382fa43ac286497b95b627323e9c78912da00243b28e51164a658473287d31335326e6e489930b1a3c823e9cdc9132616343e98f2088676c14219471b97963eac38d8c9b253a62e459294cd0eca65841d882313a824064496940912f65934b6e895b306236cc6798c0d1e2a1e4c1558043270208d477d92a880872f2c7c842ab979662e4a669d412c9a60c415547938f26010a4bdcc9b179662e4592996112b6326c5e598b90eca406459283b132c21c6c7d5897b0d5602e46ba90eb20251aae5e5892d31725334a9c86ab1f561c6c64d811b055609ea4bdcbcb281262e43b29019164a658499888291b664824354897b2f71046e3d282ab37691e4e10e8d750f2633d45ed9a1480872f2cc5c94cd3a825934c1896dd12da0e84592823132c265c457a9d6d376a010c08d8b1b1ae6378c2644c9b8e362f2c1c9964d2dba5024f208b25299a6584ea0983119362f2c38d83931f567904a6696dd2a6a24b440d821b17d63d4cc78445b95b605f21c9cbcb15b602aa10dcadb30d91c6e5e5871b04364a741c98fab08b62c745e587f888b72f2c175de41164a65842918a2c9df70af477d471b9f562f2c40d8a710f951aae5e586048f972b6c79e481b95b65d92071d15d01c645327d5cfab103644745e5878912da00243b28e5120322c94cb08e652efa2a343e58c0d17d634d4b8881a9085242ecb9898951d961aaa3e5d11d17961e24592823126623994bbe8a8d30722fac69a83910f95206e5e5881b16253eaebbe8a8d17963eac57a953532fa2fac69a881b32ea4474f4e8b2532e265846d992cd0e364194554895b0f265b74f46826d05d633f4bc483bd063a33cccf2845b06d20a4c5b98be31cf6350c6d680830c56))) (q (q (ReplayFast.packedGroup 6 0x256c00690192c122c745118c9134ca4c240418dd53cfa3b349509f55306a174c7dd8c529cb712ac0ca95bd333a240c72d8a23108a3a54b3a8c5b03b631ec71682252f42098ce5e8b3b09da52b48759379371a57643b89b589d0712ac7418103107a3f0c2b983a31dba5e84c5e8a9b06a51eee351871b0956240c49686d13c821d9480c87bb09767904592996112b6457471683b1125a69c45118e95032633d49bc9b8d04c6012c2199f55349a3a8ca2a4193832635d485d9e3c8f771a8c496871b10167904592996122ba0bd43b28e5134e22b6c5a2999d0f761f2c10d9b311b665d94dc29ae51a251f2e351871b12061f2cf208b2532c2457471683b132e224b440599e50da22b6c3ad897b163a58242198f1b34ca59a4eea8e929f771074c8c4e93963a288c9849b8d04e27d548fe8e9328a93c6eb048433163a3c6cd32991d1f764c224bdc92d3c822c941d887bb250a25ec405996122ba0bd43b28e51299a54e4cb89a712eca6b9459580610fa51c6e351871b1f563d4ca90471ba2e2593438d89b31426308c68a8095154617cc45e82432aaa316c52484fd17b62f74619800d1ca23e2c6804c3399ea71740d999e513da30cc1468009035272d4c2c8d20986723ac6808c3318fa7c24e1a98c91a9a0a0a611c8eb333a13c46118e5b20c633d42ec88bd132a69940259820a0c713c483188eb1bb62a8c45e89951aea2b34125895b2fea46b40069c952a724464468854b347a0184c168fea9bb713c44229cbd1bb621ca509c9b3055a127450994751e3a7894665986d10f62694f8a9f2d28aa1ad47288f8b2ea1332ef12824a936720f44d9471ba2e22b6cf208b2532c21c6c4ad8ccb1a2a286cdca90bb1ef1332e3a186d119951c6ef208b2532c24cc4cb8892d093a1c6c3dd897b21aa3d8c6a94813902615e225dcc9114462c74b04930934ca020cf3e87851baa4a84faa9835097615c2351c6a300fa380c9668a230b6a2a346818afb097a2a8c195909b32fa447471d802495f71a8c03e8e03259a288c11585b52efa435457d84e30ef5380e351807d1a06380cf22997d22ba2a8c19084bd12da1d8a351c6a31f565a1401988350a764a7468140339ea64384701c4f11a051a8e3518e030066438c75d89130a66374c1958a23004a192c0f1935d0875374e511832b11d6192c23590b32292066c77949139d7669b408a846b2166078c4898dd31d353aee8718ebb34da252c4254ebb902a23ac75d846b2166078c0cd8968806754d456d9409022a02acf2087430066687413d875321766ed2019de4112da0e84a669d41164a658456d80ab281254d44ad80331a56029453190bb00e639f411d825c80671d0c8aa9c8d1d7601cc77e4e038d4623ac70180332f2a761413d8c93376a3f7427880aa8067380c4758d030066154c0158aa337d210ec249881300d600d4c16837b271a250ca0a8619043267d46ea94e506767d54225857d1de667946219555172a59d41e19655001500ae2a98d03253a23ac04a87b934da0454f22884500d62c746ed930926f279f4766864133ca00acf0c8c42806700cc5518e633ad231cc4098e229cc700cc7318aa3253a29248b88e1b09e2418c5668d75342a5fd4bea8fe32cca3ccc8d6800d32c254e425190190b5a22745868f05215a026a731caa31c362a8c2788e631cfa0dec409831b271900ce94e8a49012a1ee4e5e884500662c748ae8d0d001a1f44faa81989c072b6c0558e032f2a09ec4904e03925a58f44b683a1299a750459299610e862b6ca9a811511d6380c49182eb00e62722491cadb2a6a01ac4914e0395b6380a351d64d0d4634cc8718f230e467614069803a8e47438cb268d03253a00ec681929d1e46438c51188eb1f3a065408a95bd0f6a5fd43918b1d09d208ecd24819b0d0a1904b32942d1d9a65b46ea8d8b1116006c305867318ca1f0a11dca2309d223ac11d836919d64102391c19515aa1c8cade8f9d14462114d72967518b6134c1b18e2d09fa3174a7481b9371a39444c59f550b553c8e8718f23343a2334ec28ded0a062a8c1959bb5005222ac0be50e3a136438a791cd03253a593401d8d031f3a0654ade9cbd0f6a2b544ad8f230e4672541909961215a234407a85ad250a1d6c2dd87f3086a29ea699c6a314462d14475953515b624b4f2081151a662c94a66876533ca65841d89d4122ba38b417a903302ea154cdc686d13eaa5154ee69cd5086a36f4111973d0ab61be4309847315f6687422d94251d862d2c369926937ba050a57dc92d1a66790459283b10fd665848ae82f512da0e8400494091a061c8c57d8da3161602cc73584c8a0677904592996128121a8c8198d0312b61d0c0c986d105f617aa819de41164a658422d895b1bd917aef208b2532c24574a0485ea8d471a8c81990c30aa6058cbca9d8515462e8cdda84f102f9058e8b88d0302c62a8ceb4808b1a2a2f74061955482c7340c8b88f9d032a02543da868515aa5fd4f22816302a60eac391915d16f665842d68b1aa18740cc35190c3179645c4681908307b22a8cb288b231baa3454dca8bdd01465552819c6a32066430c2cd97953b0a2a8cdda84f102fa3f74771459ba0661a8c8b8964d1a064a744918aa33ad2022ce728d152aaa2b54bfa9ae52cea316c39184d306c613f462e81b929d2262cb0e953900c1022e6819e4509e2) (ReplayFast.packedGroup 3 0x28cc4d59c0d1696132435e9bbd24d1364e966822b16261d0c6c9471b8d461c6c4d984ab1f563d4c851853a8957288c47584ab120669b4231846b2166078c1fd819b39ea452477949038956240c56d892d34e2790436880ab0eca40643bd84bb14c51dee23180db0ef5298e0528a63217639f24d9c71b0d4626cc7a990e1106a428cd1849b3936602ac3dd8813154636acd364813b7d2204c30847bb8f766cc43a186d1136624b4524877a8f7779043b28e51164a6584830895b12b205a463e8d010a46555238dc6a30e361eec7d5853b065632ea3ddc71b0d46593447584ab0f76065456a8e83055a396cd989cbd044a)) (q (ReplayFast.packedGroup 2 0x23ac27d84bd16267904592876532c23944535906512b67a3467a81691b2a31f4680997d1db61f6c0998523259929ae351871b3d3a13ec25e8b133c825334ea09539164a0ec4cb0997114d61d0c368822b0b6a5df45468d931446312c4058d3b1b46246c17a8e2d371a7d541249dcd01661fac21a81b31616) (ReplayFast.packedGroup 0 0xd471a8c38d9e9d0b6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem okNeg : (runProg 6 (evenMask 217) (sNeg,get4 sNeg 0) pNeg).2 = 0 := by rfl
set_option maxRecDepth 524288 in
private def sPos : Store4 := (n4 (n4 (n4 (n4 (n4 (n4 (l 0x1f20e706c030016a040) (l 0x6b030417a0ae03c81840ac035) (l 0x6982e016e0a6) (l 0x7302c414e086)) (n4 (l 0x7303601ae09f) (l 16711843942) (l 0x2f009204302100f2035) (l 0x1f20f407383601ae0d5069027410a037)) (n4 (l 0xdf06b830008001e) (l 0x1fa0f407383701820a2) (l 0x1f00f107303341600af) (l 0xd806b835418c096)) (l 0x7c839c1ac056)) (n4 (n4 (l 0x9c03381780ae03c01b80d406401c) (l 16712081639) (l 15503990991) (l 0x1e80bc05c02d4164085)) (n4 (l 0x17c0b201f40e806803280c405a024) (l 0x1e80d806a834819a094) (l 0x1b40c805a027013008402c) (l 0x3420680328110078035)) (n4 (l 0xf907803981b00d5) (l 2007278) (l 0x16606b83000f8068032810006e01e) (l 0x3d01b80d706a831016a09d)) (l 0x16a0ae056028813e09d)) (n4 (n4 (l 0xe805701b80d4048014) (l 0x70835c18a084) (l 0xf905e02dc16a085) (l 0x34207d036010406a014)) (n4 (l 0xe60490218108066) (l 0x166037019c0ca057) (l 0x9c04b8254108035) (l 0x156030816c0ae016)) (n4 (l 0x1f20e106a834818809d) (l 3407907) (l 0x73037818e086) (l 0xfd07883841ba09f)) (l 0xfd07c83801aa0c005b81800ae01c)) (n4 (n4 (l 0x15602f015c08c01f) (l 0x3f41e80dc05e02c415c0a2) (l 0xfd076038418209d) (l 235)) (n4 (l 80273342496835) (l 0xf107383840c801e) (l 0x17c03e81b0076035) (l 235)) (n4 (l 3514711) (l 2531609) (l 0x6a01e00ae037) (l 235)) (n4 (l 16174997711) (l 0x1e20c105b82cc1620a2) (l 235) (l 235)))) (n4 (n4 (n4 (l 0x3f01cc0d105a01e40ae034) (l 0x31206a02d0138098042) (l 0x6300d406102f815c098042) (l 0x30a06a01d00b8058022)) (n4 (l 0x7c83c41b20d606082e4168034) (l 0x7883bc1d20e106f03601aa0cd) (l 3416373) (l 0x13403a00d4048013)) (n4 (l 0xfc06d033819807c) (l 0xbc01e40e8067) (l 0xbc03f00f2068) (l 0xf906b835414a085)) (l 0x3f41e20e606a830414409f03c815c06e035)) (n4 (n4 (l 0x1e20e706a02d80f2057) (l 0x1e80e006e03601ae0d5069029810e067030011806a014) (l 0x7e839c1ae0cf) (l 0x62025006803300d8048006)) (n4 (l 0x17906a019c06e035) (l 0x1fa0f106a819806801e) (l 0xf907803981c20d5) (l 0x3d01dc0e7071037c1ae0d205b82c81580a2)) (n4 (l 0x156077039c1c40b705902980bc057) (l 0x7e83b01b80bc) (l 0xe605a015c06e034) (l 0x7e835416a09d)) (l 0x332042011004800c004)) (n4 (n4 (l 0x1e80d806a8348128084) (l 0x2f807d03a0170076035) (l 2072783) (l 0x7e83841ae069)) (n4 (l 0xe607001800ae037) (l 0x18c0ab01a80c20570290130084037) (l 0x3f41e00e706b83541820a2) (l 3514649)) (n4 (l 0x3f41e00dc06a82f40f2040) (l 12349530275) (l 0x4d00e806a02100f006a02e0160088028006) (l 16779059359)) (l 0xf9070835016c078)) (n4 (n4 (l 0x6b835414607c) (l 0x290144034019008c004) (l 0x1e80dc06a834812808d) (l 235)) (n4 (l 0x18c0b305580d006703281880ae052) (l 0x1fa0f907883541820b5) (l 0x1ce0e106c035c1a40cf) (l 235)) (n4 (l 0x7c83781ae0d5) (l 19865075747) (l 3514721) (l 235)) (n4 (l 0x2c8074036019c0ca024) (l 22012534851) (l 235) (l 235)))) (n4 (n4 (n4 (l 0x6d0338198087) (l 0xe606f03681b20ce06382e813e09c) (l 15973769438) (l 0x7d82dc14c096)) (n4 (l 58830784872501) (l 0x3c41820bc05c02dc164086) (l 3252519) (l 16779108559)) (n4 (l 0x1f00e106e835419c078) (l 0x3c41b40d806a827c13a085) (l 0x6841fa0dc034019406a014) (l 0x7e83d01b80bc)) (l 0x6e03601aa06803280f006a030)) (n4 (n4 (l 0x7382e016e0af) (l 0x3d01b40d806a834819c094) (l 0x6740dc068033815c08c016) (l 0x71824810c084)) (n4 (l 0x1cc0e106c035c1a40ce) (l 3080313) (l 0x3d01b80da06a8338198094) (l 0x1fa0f006e83681aa0ce)) (n4 (l 0x17c0b201f40e806803281700a204d) (l 0x1cc0e005b02780c0035) (l 0x16603c81ac0ce046) (l 0x26809e01e00d406401e)) (l 0x55826c05e02b80f806e016)) (n4 (n4 (l 0x9404980d006601b00d400c005) (l 0xe00490218108060) (l 20737630324) (l 0x3f41e80f107083701b00d5068833816809c)) (n4 (l 0xd604e015806a015) (l 0xfd07883801aa0cc06002d00c8057) (l 0x7e83d01d80e106e03601aa06703280d4048014) (l 0xfd06082f415c0a2)) (n4 (l 0xea06d0338198093) (l 0x34207d02e00f006a014) (l 0x1e20de06082f414409d) (l 0x6b033819408c035)) (l 0xf807a03801b40d606a834819c0b603c81940c0057)) (n4 (n4 (l 0x3d01dc0e706c03581aa0c404a024810c084) (l 0x1fa0f806e835419c078) (l 3416445) (l 235)) (n4 (l 0x1fa0f906e035c1a80ce) (l 0x1fa0f407303801ac0b403c010006c034) (l 0x1cc0de06b833816e093) (l 235)) (n4 (l 0xb204a01dc0e706301d00ca005) (l 0x17906802c00e806e0340194086026) (l 0x33a07a03a01880a4032) (l 235)) (n4 (l 0x13403280f006a014) (l 0xfd05e82b814409d) (l 235) (l 235)))) (n4 (n4 (n4 (l 0x94019406a030) (l 0x3d01b80d806a82e016a085) (l 0x3f01f20f406c02dc0f8040) (l 235)) (n4 (l 0xf107383041620a2) (l 0x78024810c084) (l 0x3e41e80e106b82d816a023) (l 235)) (n4 (l 0x2c807403401940c4005) (l 0x7c835c170023) (l 0x16403a01940c4005) (l 235)) (n4 (l 0x2c807d03401940c404d) (l 0x2f20e605b01e40c8057) (l 16108069005) (l 235))) (n4 (n4 (l 0x7e83c41aa0c104f01840ae036) (l 0x7c83c01d00b5034019c0ae046) (l 0x8c01e40d4067032015c09c04c022810806a016) (l 235)) (n4 (l 0xf206702b810806a016) (l 0xda0670330180040) (l 0x148034019408c005) (l 235)) (n4 (l 0xd505a825410c01c) (l 0x1fa0f907a03c41820b5) (l 0xce85982ac14803501a00ce06102f015c08c042) (l 235)) (n4 (l 0x5702900dc064007) (l 0x5c02dc0ce06502b80f006a014) (l 0xf106b82b014409f) (l 235))) (n4 (n4 (l 14228062310) (l 0x2cc068033818808c037) (l 0xdd06a833813a085) (l 235)) (n4 (l 0x148034015c088007) (l 0x6703280dc06a016) (l 0x1f20f40738180080036) (l 235)) (n4 (l 0x7883b01a00c105e82e414409d) (l 0xdc06c0354188015) (l 0x2e016e0b203381940bc057) (l 235)) (n4 (l 11544076420) (l 0x312042011004800c004) (l 0x3e81b00d006502080d4064024) (l 235))) (n4 (n4 (l 0x7e83c41a8066) (l 0x3f41e20e106e02d414409f) (l 3547417) (l 235)) (n4 (l 0x13403a00d4064005) (l 0xfd078833417809d) (l 0x7e83d01d80bc) (l 235)) (n4 (l 0x34206c034019406a014) (l 12080455732) (l 0x1c20d506082dc146078) (l 235)) (n4 (l 0xf107483041620a2) (l 0x13401e00d4048014) (l 0xab015c08c013) (l 235))))) (n4 (n4 (n4 (n4 (l 0xee073837c1ac0a3) (l 0x7e83c40cc064) (l 0x17c03e81d00d605c) (l 16980304031)) (n4 (l 0x1f60dc06a834419a094) (l 0x25006803280d4060026) (l 0x1ce0de06b834813e087) (l 0x2ac06a02f01680ae04e0260108044004)) (n4 (l 0xe106b83541a4087) (l 0x3f01f20e006d03541a40cc04e025c108035) (l 0x32a042011004800c004) (l 0x3f41e20e606a83000f206102b810006e035)) (l 0x12803c819c06e030)) (n4 (n4 (l 0x1e40dc06803380dc04c016) (l 0x1fa0fb07083601aa0d1) (l 3514697) (l 0x7e837419c09d)) (n4 (l 0x3f41c20d806a82e416a095) (l 0x8c015c06e014) (l 0x3e41e20d806082d00ae034) (l 0x15602f015c06e013)) (n4 (l 991299) (l 0x78839c1ae0cf) (l 0x3d018a0bc05c02d4128086) (l 0x78839c1c20db)) (l 0x1fa0f905c02dc16a0a2)) (n4 (n4 (l 0xb60490218108036) (l 0x26c05702080dc04c01f) (l 0x12805881a00ca035) (l 0x1bc0d706902e016e09f)) (n4 (l 0xd505e02e016a093) (l 0x26807901b80d4048014) (l 0xc402cc12e06803381940c205702300f006a02e) (l 0xc105e82d415c0a2)) (n4 (l 0x6082dc16a087) (l 0xe106b834818c096) (l 0xf906b8354188094) (l 0xe106f8358198056)) (l 0x7e01f00f2069)) (n4 (n4 (l 0xb403e018006801e) (l 0x628294124086) (l 0x1cc09204302100ae037) (l 235)) (n4 (l 0xcf051024810c084) (l 0x13402080d405a014) (l 0x3f01aa0c105a82b80f8036) (l 235)) (n4 (l 0x7c83a01820b5) (l 16779190503) (l 0xbc03f01e0079) (l 235)) (n4 (l 15906414724) (l 0x144032013008a025) (l 235) (l 235)))) (n4 (n4 (n4 (l 0x5b829812c033) (l 0x13405e819406e035) (l 0x1e80d806a8250126084) (l 0x7e83d01e20e106e03601aa0bc)) (n4 (l 25233924197) (l 0xb701bc09c02e) (l 0x2680fc07c01e006a01d) (l 0xca01bc09c02e)) (n4 (l 0x7c83a01c20d5) (l 0x5e41c20d7034019c07c037) (l 0xc7051024810c084) (l 0x6d03381980c5)) (l 0x1e40ce06102b80dc06a01f)) (n4 (n4 (l 80273342496868) (l 25233924199) (l 0xfd06e835019c09d) (l 0xd505b827c13a093)) (n4 (l 0x7c835c1aa0b8) (l 0x15609b015c06e007) (l 0xe106b835416a09d) (l 0x16407a03701aa09403401940a6024)) (n4 (l 0xfd07c03c40f0034) (l 0x1bc0d7069031816e09f) (l 0x1fa0f907883041700a2) (l 0x128034019404c005)) (l 0xa401e40a0046)) (n4 (n4 (l 0x7c835c168023) (l 0x1f80c105a82980f8036) (l 0x1fa0f907083541a4094) (l 0xf907302e00cc060)) (n4 (l 25234669689) (l 0x3f41f20f407803701820b7) (l 98964167532596) (l 0x73035818e086)) (n4 (l 0x7c0300172035) (l 0x13403280f006a032) (l 0x28c06602b013808e006) (l 0x6082dc16a096)) (l 0x1f20f4078039c1c20de06e03601aa0ce05c82d410e084)) (n4 (n4 (l 0x26807401b80d4048014) (l 0x13602b80f806e035) (l 0x9401e4060024) (l 235)) (n4 (l 0x7c83c01b20d7) (l 0x6b015806a025) (l 0x3501900b404e0260114084004) (l 235)) (n4 (l 0x3f41f40f407803b41b80d1) (l 0x16403c8194086035) (l 0x1ae0b605a81f0080036) (l 235)) (n4 (l 0x9b01a80ae04201d00dc06402e0160088024004) (l 0xfd07a03981c00d603c0180080036) (l 235) (l 235)))) (n4 (n4 (n4 (l 0x7383781ae0c005c02dc08001e) (l 0x7c03580d2056) (l 25233956985) (l 0x68018009002c014)) (n4 (l 0x7e83e01e20e006a83000ae040) (l 0x7e83c41c20d505e82d00f2035) (l 0x9c049021810801c) (l 0x1fa0f007083540f2040)) (n4 (l 0xa4019c0ae044) (l 16980549684) (l 0x3801ac060023011006e014) (l 0x7e81900c001e)) (l 0x7e835418209d)) (n4 (n4 (l 0xf907003500cc057) (l 0x2f20de034019c08c037) (l 0x6382dc164087) (l 0x5980ce06501b80c805e024)) (n4 (l 16174932127) (l 0x3c41d40c105e82d41620a2) (l 0x1640338194088035) (l 0x19d07303581a80b603c81a006e026)) (n4 (l 0x7e83841aa0bc) (l 0xf107703041620a2) (l 0x1f20c105c82d00ae034) (l 0x6b02d813c017)) (l 0xfd070835c1aa0c4)) (n4 (n4 (l 15973703839) (l 12080586869) (l 0x1e80b805a82c815a094) (l 0x5f00fa074032817006202d)) (n4 (l 0x6f835c1a801e) (l 0x6d035019c0cc) (l 0xd60490218108056) (l 0x26807401e00ec06a024)) (n4 (l 0x7883701aa0d006082f41720a204e8250126084) (l 0x14803401840ae04f) (l 16108011625) (l 15973728467)) (l 0x1d40c105e82d415c0a2)) (n4 (n4 (l 16980336855) (l 0x1fa0e106c0354188094) (l 0x33006a02d0138098042) (l 235)) (n4 (l 0x3f01cc0c005e829c138086) (l 16980386007) (l 0xe106d0344122085) (l 235)) (n4 (l 0x7e03e41ce07c) (l 0x1f60f406e0354188094) (l 0x94019406a026) (l 235)) (n4 (l 0x6002e416c035) (l 0x6b027812e085) (l 235) (l 235)))) (n4 (n4 (n4 (l 0xfc07c83840f8037) (l 0x1f20d505b82d414809d) (l 0x6702f015c06e016) (l 235)) (n4 (l 0xf806d0338198078) (l 0xdb051024810c084) (l 0xca859825206703280dc06a022) (l 235)) (n4 (l 0xf9070835c1820b5) (l 0x13602b80dc064007) (l 0x73835c1a801e) (l 235)) (n4 (l 0x73036418e097) (l 0x1cc0de06b83481800b805b810006c01e) (l 0xfd03c819c0ca057) (l 235))) (n4 (n4 (l 0xd705a827c13a093) (l 0x67423405f02b80fc07403200e0058028013) (l 0x8c03f01e80f107003601aa0b604f82700ae01c) (l 235)) (n4 (l 0x6d0338198064) (l 0x1f20f406e035c1aa094) (l 0x1b80d806a83481880b5) (l 235)) (n4 (l 0x33a05e02b80dc04c016) (l 97314900181028) (l 0x1fa0f107003540c0034) (l 235)) (n4 (l 0x1b40d806a833813a085) (l 0xf9070835c168034) (l 0x16603381940ae037) (l 235))) (n4 (n4 (l 0x7a82d00f0034) (l 0x156033815c0a4016) (l 16643850275) (l 235)) (n4 (l 0x7c83c41ce0e2) (l 0x1f80c005e82d015809b) (l 0x7e83841a8056) (l 235)) (n4 (l 0xfd078830417a0a2) (l 0x7c03640c2057) (l 0x5d02b81580a2) (l 235)) (n4 (l 8120746052) (l 0xea06d0338198087) (l 0x13403e80dc06a02d) (l 235))) (n4 (n4 (l 15436030057) (l 0x7c82dc16a087) (l 16980517039) (l 235)) (n4 (l 0x3681b00d50670274128085) (l 0x1fa0f106a830013e040) (l 0x1ae0c004b810006c01e) (l 235)) (n4 (l 0x70837c198056) (l 0xbd05a82b814409d) (l 0xfd07082d8082023) (l 235)) (n4 (l 0xf9073035c1a8060) (l 0xdf06b82d806c01e) (l 0xf407703601aa0b5057028813a094) (l 235))))) (n4 (n4 (n4 (n4 (l 0x15602f015c09e01f) (l 0x6b03500ce047) (l 0xe705b82c813e087) (l 0x78039c1b00d70690248108017)) (n4 (l 0xb3019c0ca05a02b8138098042) (l 0x1e80b805a82c8128084) (l 0xce06502200f006a014) (l 0x7c03c41cc0e106b835012c07d)) (n4 (l 15973752991) (l 0x1f80f4070037c1ae0d5069027012e094) (l 0x15602f015c066016) (l 0x6d835413e09d)) (l 0x33a05e02b80dc04c01f)) (n4 (n4 (l 0x8c00d402c005) (l 0x3f41f20e807381e0080036) (l 0xf9078839c1820b5) (l 0x2f20d606a01a00ce037)) (n4 (l 0xf006d0338198092) (l 0x7c83841a80b703381940ae017) (l 0xfc07302d80f8057) (l 0x15602b814808c037)) (n4 (l 0xe705b82c815e096) (l 0xf906c03541820b7) (l 0x8c015c028007) (l 8121032739)) (l 0x3f41e20d5060027c0ae035)) (n4 (n4 (l 0x1cc0b604f01980ae017) (l 0x9b00f806e013) (l 0x13407883801ae0c105e82880fa079033818006e035) (l 0xe606002d80ae040)) (n4 (l 0x7d03c41ce0de) (l 0x5e41ae0d4034019c06e035) (l 0x7c01e006a025) (l 13691822212)) (n4 (l 0xfd07d035418209d) (l 0x1fa0dc05e02d4148094) (l 0x78036819c0cc) (l 0xf907383501820b5)) (l 0x7e83701aa0ad)) (n4 (n4 (l 0x6c40fa07402080f806e035) (l 0xda0670330168034) (l 0x7c836016e0b5) (l 235)) (n4 (l 0xf106a034419a010) (l 0x6d0338198085) (l 0x1f20e706c034c18e0b5) (l 235)) (n4 (l 0xf8073035816c078) (l 0xe605c02dc1640ae) (l 0x5f01e20d006082f41720a204e81f40f4074) (l 235)) (n4 (l 0x35017c0b4056027013008401e) (l 0x1f60f007383701aa0d106682dc13e09d) (l 235) (l 235)))) (n4 (n4 (n4 (l 0xfd06e03041700b5) (l 0x920480218108010) (l 15973703895) (l 0x1fa0f1070036819c060)) (n4 (l 0x13602b80dc064026) (l 16175079631) (l 0x74839c17a0b805b82c415c0a2) (l 3481929)) (n4 (l 0x78039c1c20cc) (l 15973728379) (l 0x1e20ea06082e81620a2) (l 0x1f80d505a825410c07c)) (l 0x13403e80ec06a024)) (n4 (n4 (l 0x6a834c19c0cc) (l 0xfd070827003c01c) (l 0xfc05e82d015e09c) (l 0x13401a80b403a014)) (n4 (l 0x31a04201b808802e004) (l 0x6602f817903e81d0076035) (l 0x5e41bc0d7034019c06e035) (l 0xe106c035c1a4096)) (n4 (l 0x9401a0060023) (l 0xfd07a03c41b00d5066030416809f) (l 0x7803580ce047) (l 0x7e83d01b80c105e02c4144091)) (l 14966907031)) (n4 (n4 (l 0xe106f035c1aa0c6) (l 0xfd07803841ae0d503c81a006e035) (l 0x136033815c06e035) (l 0xf905b82d4148094)) (n4 (l 0x1f20e7070030416a060) (l 0x7e83c41aa0cd) (l 0x5900e8068032817409a024) (l 0xe605b01980ae017)) (n4 (l 0x3541700b505902b814409d) (l 0x1fa0f006a82780c2057) (l 0x3801ac07d03c8180082035) (l 0x7303781b00d7)) (l 0x1fa0f906c03541a40c005c82d40c0040)) (n4 (n4 (l 80273342496875) (l 0x17c06001f40d6035) (l 3547445) (l 235)) (n4 (l 0x6b03500ce037) (l 0x5981e20ef05a01940ae034) (l 0xfd05c02dc1640af) (l 235)) (n4 (l 0x1fa0f807883981c20dc06a81e00d006702b8118080035) (l 16980385951) (l 3252549) (l 235)) (n4 (l 0xf907a03841aa0b8) (l 0xe006d0338198060) (l 235) (l 235)))) (n4 (n4 (n4 (l 0xfd07c03540f0040) (l 0xa30490218108069) (l 0xc105e82b814409d) (l 0xfd07c03841aa09003c01a0082035)) (n4 (l 0x16c036819009802c) (l 235) (l 0x1d40c105e82b814409d) (l 0x1f00e106f833013e078)) (n4 (l 0xe604f02700f2074030815c06e01c) (l 0x7883781580a2) (l 0xe605a015c08e034) (l 0xe606f03641ae0ce056827c138096)) (l 0x9a03f01cc09c03c819806e035)) (n4 (n4 (l 0x148034019c0ae044) (l 0x7e83e01cc0d505a01e00ae037) (l 0x7e83c41ae0cf) (l 0x7c02d00ea034)) (n4 (l 0x1fa0f1070835019a0c103c81a006e035) (l 3547447) (l 0x78839c1c209f) (l 0x6001e40d2040)) (n4 (l 2941225) (l 0xd705c02dc16409f) (l 0x2cc079033817c0ae02f) (l 0x7c035416e09f04e825c12a078)) (l 0x30a06a02d0138098042)) (n4 (n4 (l 0x5982ac068033815c0a204f) (l 0x7803bc1cc08f) (l 0x77039c1ac0ce04301e40ca035) (l 0x2f807d03a01b00be05b)) (n4 (l 0x13403e80d406401d) (l 3547433) (l 0x26c0f907a038416a04001b80c804c023) (l 0xab016c0ae01f)) (n4 (l 0x32806a01d00b8058022) (l 0x67032815c06a026) (l 0x3c416a0b1051027c13a091) (l 1818735)) (l 0x13601b80c804c01f)) (n4 (n4 (l 0x7c83a01ce060) (l 0xfd073830417a0a2) (l 0x1e20e606f035c16e09f) (l 235)) (n4 (l 0x3c01ce0e106d034c1a20c5) (l 0xbc83841a8068033810406e01f) (l 2072814) (l 235)) (n4 (l 0xf807883981c20d706803341600a2) (l 16980435156) (l 0x31206a01d00b8058022) (l 235)) (n4 (l 14027366532) (l 3383655) (l 235) (l 235)))) (n4 (n4 (n4 (l 2072798) (l 0x5981e20b4032817c0ae034) (l 3481897) (l 235)) (n4 (l 0xf005a827412a086) (l 0xe705c02dc1640af) (l 0x7e83c41c20cf) (l 235)) (n4 (l 0xa4019408c044) (l 0xcd051024810c084) (l 0x7c83c41d00e7) (l 235)) (n4 (l 0xda05e8278136092) (l 0x39c1c40c605e82d413a087) (l 16912425077) (l 235))) (n4 (n4 (l 0x3e41cc0e106a8198080036) (l 0x6a033810807402c0138088024004) (l 0x33206a01d00b8058022) (l 235)) (n4 (l 0xfc07c83841b207c) (l 0xf907a03601820b7) (l 0x1f20d605c8158080036) (l 235)) (n4 (l 0xfd070835019c0cc) (l 0x6501e00d4060014) (l 0x1c20dd06a8338168034) (l 235)) (n4 (l 0xfd07c83c41c20d4) (l 0x2ac06702b814802c007) (l 0x79036019c0ca024) (l 235))) (n4 (n4 (l 0x2c807403581a00ca024) (l 0x1b80d706a82d413a045) (l 0x7e839c168034) (l 235)) (n4 (l 0x3f41f00e006b0354198064) (l 0x166037019c0ca037) (l 0x1e40ca05e02b80dc04c016) (l 235)) (n4 (l 0x3c41cc0c105e02e016e0a2) (l 0x74039c1ac0a3) (l 0xfd06082f40cc01c) (l 235)) (n4 (l 0x9e049021810801e) (l 3088727) (l 0x1280340194060005) (l 235))) (n4 (n4 (l 0x1e80d806b8354188094) (l 0x3420bd0340110086035) (l 0x33a06102b80dc04c01f) (l 235)) (n4 (l 0x3c41ac0c105b02c40f2056) (l 0xc00490218108040) (l 0x3401940c404401a80c8048014) (l 235)) (n4 (l 0x1f40e106d834813e09d) (l 0x1e20de06082dc16a0a2) (l 0xfb06e0354188094) (l 235)) (n4 (l 16980517095) (l 0x3f41e80f106e02b814409d) (l 8121024579) (l 235))))) (n4 (n4 (n4 (n4 (l 0x1820bd05a82b814407c) (l 0x26807401e00dc06a024) (l 0x18a09204302100f8056) (l 0xab01780ae043)) (n4 (l 0x1d40bd05a82b814409d) (l 0x26c05701f00dc06a01f) (l 0x5b82cc079033819409c046) (l 0xd083e01e20e706b035413e07d0340158078035)) (n4 (l 0x2cc07903381940ae007) (l 0x7e833418a0bc) (l 0x59026806803280d4028005) (l 0x1fa0f907383841aa094)) (l 6912925751)) (n4 (n4 (l 56630687850549) (l 0x1c20dd06a8338180040) (l 0x6b82e016e093) (l 0xd506082dc16a09d)) (n4 (l 0xd481a004c024) (l 0x13603380dc06a016) (l 0x31806a01d00b8058022) (l 0x16c036819008a02c)) (n4 (l 0x5f02c807d034019406202d) (l 1491011) (l 0x2ac14807a03701b00d5034019c0bc057) (l 0x15603381780ae052)) (l 0x7e83c41c00d506081e40ae034)) (n4 (n4 (l 0xf407303801be0da06c035c1aa0d204e825c0c0035) (l 0xf1077038419a0ad03c81d00d0026) (l 0xda067033013801c) (l 59928820097061)) (n4 (l 1351821) (l 0x59026807d0328110082035) (l 0xf907383641aa060) (l 0xee073838818c027)) (n4 (l 0x6841fa0e106a81a00ca035) (l 0x3e019c0cc04f8274136078) (l 3318043) (l 0x7e835c1aa0a3)) (l 0x1660a401a80d0067030817c0b4057029813808c042)) (n4 (n4 (l 0xfb07703881be0d605b82bc0cc056) (l 0xf906c030416e0a6) (l 0x6b028c13c097) (l 235)) (n4 (l 0x3d01b80d806a834816a09d) (l 0x1e80dc06b8354188094) (l 1843419) (l 235)) (n4 (l 0x2cc14807883a016006803381940ae046) (l 3383639) (l 0x13403e80d406402d) (l 235)) (n4 (l 16175055023) (l 0xe8073824810c084) (l 235) (l 235)))) (n4 (n4 (n4 (l 0x790340184088011) (l 0x1b00d706a831816e087) (l 0x7d03c818406a01d) (l 0x1fa0f907303801aa0b402b810406e035)) (n4 (l 0x3e41800b603381800ae035) (l 0x67426c0fd07803981bc0d706a82d80d0035) (l 0x1f20f406c0300168037) (l 0xd403380dc06a016)) (n4 (l 0x1f20d505b81900c0040) (l 0x68033815c08c037) (l 0xe106f035c1aa096) (l 0x1d00ce05701e00d402c014)) (l 0x2f00fc05a01e40d0034)) (n4 (n4 (l 0x7001e40d2060) (l 0x4d01f00f107303801ae0c105e8180078035) (l 0xbc01e40d0035) (l 0x7c82dc16a096)) (n4 (l 0x3f41cc0d806a830013c079030815c080035) (l 0x78839c1c20d7) (l 0x6282b012008d) (l 0x1fa0ec06e03601aa094)) (n4 (l 0x1e80dc06a8348128045) (l 0x35010007403101700b0044010) (l 3383607) (l 0xe606d0338198066)) (l 0x1fa0f907002d40c0036)) (n4 (n4 (l 0x7d03d01e40b803c) (l 0x7e83e419a0bc) (l 0x3841b80d806a833816a085) (l 0xf9074839c1c0060)) (n4 (l 0xf106082f01700ad) (l 0xf006e835419c09d) (l 1818843) (l 0xfd06c03541a20cd)) (n4 (l 0x35010007e03d01700b004401e) (l 0x77039c18c0a6) (l 0x26807901e00dc06a014) (l 0x2680e603300d4064014)) (l 0x6302f817903e81d0076035)) (n4 (n4 (l 0x2cc06803381880a204f) (l 0x73036c1b00d7) (l 0xef07302e016e0b2) (l 235)) (n4 (l 0x6f037419e0bd057827c13a096) (l 0xbc83f41c20d503a01a00ca035) (l 0x55825006802b8148048007) (l 235)) (n4 (l 0xfa07902e010406a014) (l 16980549752) (l 0x5f02cc148077037816e0b404b01f40e806803381840be057027011806802e) (l 235)) (n4 (l 0x36819c0cc05a024810c034) (l 0x13403e80d404801d) (l 235) (l 235)))) (n4 (n4 (n4 (l 0x3f01de0b403c819c0ae034) (l 0x13403e80d405a014) (l 0x1e80db06c035413a094) (l 0x3e01e80c005e02d4128025)) (n4 (l 16980492510) (l 66528238960675) (l 0xf907383701b00d506382d410c085) (l 0xf907083541820b7)) (n4 (l 0x6d0338198093) (l 0x13405a01f4082023) (l 0x13602080dc04c01f) (l 0x73029c11e086)) (l 0x15609403c41ce0e102b80d806a01e)) (n4 (n4 (l 0xfd07883841aa0b5) (l 25233924149) (l 0xdc06c035416a093) (l 0x39c1c40c605d02b014c0a2)) (n4 (l 0x7c839c1c20dc06c035419e0b5) (l 0x59826c06803380dc06202f) (l 0x7e83701aa0bc) (l 0xfc049021810807c)) (n4 (l 909407) (l 0xc105d02c4144091) (l 0x26a0e606b015806e024) (l 0xfd07882f414409d)) (l 0x1f20e706e03601aa0c605b02d4124086)) (n4 (n4 (l 0x1f40e1049021810801e) (l 0x7c03c41cc0cd06082e815e0a2) (l 3416421) (l 0xf9078038416e040)) (n4 (l 0xf80490218108078) (l 0x6d03381980a3) (l 0x3e01e80c005e02d4148094) (l 0x31806a02d0138098042)) (n4 (l 0xda06b0338198056) (l 0x1e80e006c03541a40cf05b025c128060) (l 0x1fa0f907883841ac056) (l 0x3f41cc0e106a82d00f0034)) (l 0x94019406a02f)) (n4 (n4 (l 0xf1070835c1580a2) (l 991267) (l 0x7c83c41ce0d8) (l 235)) (n4 (l 0x13403280d4064014) (l 0x26807d03a00ec06a024) (l 0xf806b01e00ce037) (l 235)) (n4 (l 0x2500d605881a00ac035) (l 0x188035810007e01e) (l 0x1fa0e106c03541a40cc) (l 235)) (n4 (l 0xd0824810c08403e8170078035) (l 0x1ce0e206b02bc13e08f) (l 235) (l 235)))) (n4 (n4 (n4 (l 0xfb06c0354188094) (l 0x1fa0d806a83381980a3) (l 0x1e00e706e835413e09d) (l 235)) (n4 (l 0xf9078839c1b00b5) (l 0x73033818e086) (l 0x1dc0b0057829813e091) (l 235)) (n4 (l 0x7e83e41d00d8) (l 0x9b039c1bc0d706a833c06e035) (l 0xc685580bc057021008802c004) (l 235)) (n4 (l 0x5e02b80cc02c014) (l 0x1e20ef06b01e40ac037) (l 1884387) (l 235))) (n4 (n4 (l 0x1e80bc05c02dc16a0a4) (l 16711950551) (l 0x3c41b80d0066831015a09d) (l 235)) (n4 (l 0xf807301e00ae037) (l 3088743) (l 0xea06d0338198085) (l 235)) (n4 (l 0x1f20b4030010006c034) (l 0xc5051024810c084) (l 0x7e83c419e09f) (l 235)) (n4 (l 0x17c03e81b00b803c) (l 0x1fa0ea06082f415c0a2) (l 0x3e81bc0dc06d834813e09d) (l 235))) (n4 (n4 (l 0x7e83e41ce0dc06c035418209d) (l 0x5981cc0b604f01940ae01e) (l 0x16406e035c16a074034019404601c) (l 235)) (n4 (l 0x5c02dc16a096) (l 0x6f02b81580a2) (l 0x7302b814e086) (l 235)) (n4 (l 16980386011) (l 0x1f40f407103481760b7) (l 0x6c035416a093) (l 235)) (n4 (l 0x1fa0f9078035416a040) (l 0x7d03d01cc0ba05b0270136035) (l 0xfb07a03c41c20d806a830016e0a604f8270080035) (l 235))) (n4 (n4 (l 0xd806b834819e0c6) (l 0x7803a00f0060) (l 0x1b00d706a8258112087) (l 235)) (n4 (l 0xab019c0ae013) (l 0x1f00f1070827c0f0066) (l 0xfd07802f416a040) (l 235)) (n4 (l 0x7383781580a2) (l 0x67029c12008f) (l 0x26807d03a00ec06a014) (l 235)) (n4 (l 0x1fa0e7070035416a060) (l 0x1a109a03f41c20d503a01a00ca035) (l 0x6a024810c084) (l 235)))))) (l 235) (n4 (n4 (n4 (n4 (n4 (l 0x2c806c0340194088035) (l 0xd604f025c12a086) (l 0xfa067032811006e035) (l 0x3f41e20dc06c035419c094)) (n4 (l 0xfd07883801aa0c003c815c080035) (l 0x9a03f41e20d50330194082035) (l 0x2cc12807e83e01e80f106e029814409d04881e00d0067032815c04801e) (l 0xf907a03c41ce0d8)) (n4 (l 0xb805a82b413a085) (l 0xfd07c839c1b00d4) (l 0x31a042011004800c004) (l 0xfd073835406a015)) (l 0xdc06c0354188094)) (n4 (n4 (l 0xf106f02d41660ac) (l 0x322042011004800c004) (l 0x1fa0f007083601aa094) (l 0x1d40c105d02c4144091)) (n4 (l 0x7c02e416c035) (l 0xab03ec1e20ee07383841be0cd05b82c0144057) (l 0x3e41ce0e106e83601aa0b5) (l 0x11807a03681b00d506903380ae037)) (n4 (l 0x31c1700b70590288124084) (l 0xf906b835419e096) (l 0x17c07e01d00d603c) (l 0x3f41b8079034019406a014)) (l 10939736169)) (n4 (n4 (l 16107118697) (l 0x6240ca0450210088024006) (l 0x73033818e0a7) (l 0x16603381940ae026)) (n4 (l 0x128034019406a02f) (l 1794207) (l 0x3a81820bd05a82c4144091) (l 0x7c83841aa0b8)) (n4 (l 0xf106082e81620a2) (l 16175128798) (l 0x1e20e105b027c0cc036) (l 860195)) (l 0x1f20de06e035c1aa0a2)) (n4 (n4 (l 15503966383) (l 0x78035c16e01e) (l 0x2dc16605b82980d006703281840ae02e) (l 235)) (n4 (l 0x9b01a80ce04201d00dc06402e0160088024004) (l 0xfd07083741a80ce) (l 0x26e0d6033815806e035) (l 235)) (n4 (l 0x34207a03a01880a4032) (l 0x7e83e41e20e006a83040ae036) (l 0xf907a03601820b5) (l 235)) (n4 (l 0x7e83841ba0ce) (l 0xb303f01ae07c034019406e01e) (l 235) (l 235)))) (n4 (n4 (n4 (l 0xfc07883b81ce0b703e01e40ae035) (l 0x9c04a8248108035) (l 0x3f41c20d706a82d0138092) (l 0x1e80d806a834814a094)) (n4 (l 16443154556) (l 0x7803b41980ac) (l 0x26807d01e00dc06a014) (l 0xc105c82dc0e8023)) (n4 (l 0xfd07c83c41ce0d8) (l 0x4a024c06803300d8048006) (l 0x7c83601820b5) (l 0x16403c81ac0d0035)) (l 0x7e03500f2075)) (n4 (n4 (l 0x6f03601aa0c404e0248108035) (l 0x3e41ae09204302100c0034) (l 0x26807d03a00d406402d) (l 0x1e80d806a82cc128084)) (n4 (l 0x128034019408202d) (l 16643432483) (l 29058990115) (l 0xf907a03a01c20d5)) (n4 (l 16913170556) (l 0x7c83c41d20e7) (l 0x7c02700f001c) (l 16779165918)) (l 15034122336)) (n4 (n4 (l 303139) (l 16912449636) (l 3342661) (l 0x7c03641ac0d4)) (n4 (l 0x1e80dc06c03541a4094) (l 0x7883841a20cd) (l 13758931085) (l 35738356244535)) (n4 (l 0xdc05e027412808c) (l 0xce057027811e086) (l 811091) (l 12214255651)) (l 14362001443)) (n4 (n4 (l 819235) (l 794641) (l 14832771277) (l 235)) (n4 (l 0x7c03001720b6) (l 0x6782bc13e08f) (l 0x7c03800f0060) (l 235)) (n4 (l 2056379) (l 0x6082f416a0ad) (l 16980549813) (l 235)) (n4 (l 0x5c02dc164096) (l 0x2400600200078038010) (l 235) (l 235)))) (n4 (n4 (n4 (l 5838725143) (l 3557187603) (l 14966989007) (l 0x7e03800f8060)) (n4 (l 0x6682b413a08d) (l 8255135803) (l 4362330141) (l 0x6b827c12e093)) (n4 (l 1736867) (l 6912663591) (l 12885721152) (l 909419)) (l 2080612369)) (n4 (n4 (l 1286173) (l 0x7882c415e091) (l 16040730831) (l 0x7883841a20cf)) (n4 (l 14362632278) (l 15906218125) (l 10134560903) (l 3326247)) (n4 (l 0x788304162091) (l 14966972575) (l 3539321) (l 0xde06c035c1a4096)) (l 85771570872336)) (n4 (n4 (l 1925332) (l 68726792429645) (l 1335443) (l 0x5c02dc14c096)) (n4 (l 1007699) (l 12080472116) (l 3557138469) (l 0x2f807d03d01d00d805c)) (n4 (l 0x5900e806c0340194088024) (l 15435915366) (l 0x2080440120050018005) (l 0x7c03980f0066)) (l 1966115)) (n4 (n4 (l 0x6002d0080034) (l 0x22803400e0054024004) (l 1925155) (l 235)) (n4 (l 8389599349) (l 86871082516496) (l 1695949) (l 235)) (n4 (l 5838921751) (l 0xee05802bc14c08e) (l 11074084997) (l 235)) (n4 (l 16107601972) (l 0xe106f03701b00d0) (l 235) (l 235)))) (n4 (n4 (n4 (l 0x73835c18e087) (l 12148170899) (l 5839151123) (l 235)) (n4 (l 0x78834419a091) (l 0x6e827413608d) (l 958547) (l 235)) (n4 (l 0x2cc06e034019c0c4046) (l 0x7002d00c0034) (l 15772155968) (l 235)) (n4 (l 33539064504349) (l 1499191) (l 0x7e83741aa09d) (l 235))) (n4 (n4 (l 14967038111) (l 0x13601f00dc04c016) (l 0xfd07d03d01d80dc) (l 235)) (n4 (l 9664495632) (l 3691241495) (l 1597475) (l 235)) (n4 (l 98966650126366) (l 1335429) (l 14967070879) (l 235)) (n4 (l 16644333688) (l 0x6a82d412a085) (l 0x26807401a80c8048014) (l 235))) (n4 (n4 (l 0x7e82f415a09d) (l 10403111059) (l 1466531) (l 235)) (n4 (l 16040714415) (l 8389615707) (l 14228357148) (l 235)) (n4 (l 3506485) (l 3187075) (l 0x6a827412a085) (l 235)) (n4 (l 0xdc05e0274134094) (l 16107700288) (l 1007723) (l 235))) (n4 (n4 (l 0x7883bc1ce0af) (l 1949918) (l 0x7e02400f8010) (l 235)) (n4 (l 8389615675) (l 0x6082f01700b0) (l 52232641470535) (l 235)) (n4 (l 2056315) (l 3691307015) (l 0x70834419e091) (l 235)) (n4 (l 8121032807) (l 68725987057693) (l 14832738501) (l 235))))) (n4 (n4 (n4 (n4 (l 1728691) (l 59930162520133) (l 6913040483) (l 0xcc056027011a084)) (n4 (l 0xd0058024411c08c) (l 12214689846) (l 98966515908636) (l 5839052807)) (n4 (l 0x2bc06002f816809c01e) (l 1941613) (l 4094042157) (l 12080414772)) (l 6912532487)) (n4 (n4 (l 3375481) (l 0x7303580cc056) (l 0x6082f417609d) (l 6107619411)) (n4 (l 1220629) (l 0xd604f025c124086) (l 15101321423) (l 95118293082253)) (n4 (l 3375385) (l 0xd00488238118088) (l 6778363941) (l 3556941829)) (l 0x7c02d00f0034)) (n4 (n4 (l 860263) (l 10469269532) (l 6510092319) (l 0x16003081780b8050)) (n4 (l 8389566517) (l 53332690001999) (l 14966972559) (l 3506535)) (n4 (l 237585) (l 1966147) (l 15033262176) (l 1007667)) (l 0x7e02780f801e)) (n4 (n4 (l 0xb00488238118088) (l 0x6b833c18e087) (l 0x1dc0de068033c18c08e) (l 235)) (n4 (l 16107421726) (l 0x1d80dc068033418808c) (l 0xdc04e826812808c) (l 235)) (n4 (l 3539301) (l 0xde04f826812c08e) (l 3195197) (l 235)) (n4 (l 2617434119) (l 0x6b02700ac01c) (l 235) (l 235)))) (n4 (n4 (n4 (l 1630279) (l 3195149) (l 14967087323) (l 0x15602f015c08c016)) (n4 (l 16980582645) (l 0x78834419e091) (l 0x7c02400f0010) (l 1736811)) (n4 (l 0x7c83041720b7) (l 68725987057741) (l 12684992653) (l 3557007381)) (l 0x70837c19e09f)) (n4 (n4 (l 0x6082f01700b0) (l 0x5b82c814c096) (l 14228373534) (l 3539273)) (n4 (l 0xde06b834818c096) (l 6778560517) (l 0x7302400cc010) (l 565315)) (n4 (l 1908841) (l 0x7e02d80f8036) (l 0x6f835c19e09f) (l 29139004465171)) (l 6509813777)) (n4 (n4 (l 68723839311901) (l 7315628109) (l 0x5e827412a08d) (l 1237015)) (n4 (l 417827) (l 0x6f827c136097) (l 0x15602f015c0a4046) (l 6510223437)) (n4 (l 3219847) (l 0x7c03580f0056) (l 15033720928) (l 2072827)) (l 1794253)) (n4 (n4 (l 87421577519247) (l 1532077) (l 532497) (l 235)) (n4 (l 745551) (l 0x7002400c0010) (l 0x6f836c1ae09f) (l 235)) (n4 (l 68723570810925) (l 991337) (l 0x2cc06e034019c08c026) (l 235)) (n4 (l 3288703013) (l 2080563207) (l 235) (l 235)))) (n4 (n4 (n4 (l 0x6e835419a09d) (l 0x67827c12208f) (l 1204357) (l 0x7083781b00d0)) (n4 (l 0x2f807d03d01d00b803c) (l 4094124083) (l 0x7c03801b20d4) (l 4362477585)) (n4 (l 6241361941) (l 12215148598) (l 9195012228) (l 3408153)) (l 47832447049751)) (n4 (n4 (l 0xd605b025c124086) (l 3959873587) (l 0x1f40de06e036c1a409a) (l 3326241)) (n4 (l 0x7083781b80d0) (l 86321394720901) (l 15906480269) (l 13221666949)) (n4 (l 0xda05d0270136092) (l 16846119067) (l 11074117765) (l 0x7883b419a0ad)) (l 1368227)) (n4 (n4 (l 0x7883841a2091) (l 6241869907) (l 14228258832) (l 1581121)) (n4 (l 15906611405) (l 35738356211743) (l 87421510402190) (l 15435874404)) (n4 (l 16107618358) (l 12953551024) (l 6778626117) (l 0x6d827c13a09b)) (l 3408249)) (n4 (n4 (l 2056403) (l 16912769148) (l 3178801) (l 235)) (n4 (l 0xa401a008c044) (l 0x66827412208d) (l 0x6a833418a085) (l 235)) (n4 (l 0x70834419a091) (l 1695823) (l 1335396) (l 235)) (n4 (l 1433647) (l 0xfa05e02ec16409a) (l 235) (l 235)))) (n4 (n4 (n4 (l 99517413499013) (l 12080144436) (l 14362173526) (l 235)) (n4 (l 99516339626131) (l 4362592305) (l 0x13601b80c804c016) (l 235)) (n4 (l 3178813) (l 14967038159) (l 2056437) (l 235)) (n4 (l 0x21804c016007002000d) (l 16108036326) (l 1532079) (l 235))) (n4 (n4 (l 3408169) (l 0x9401a004c024) (l 3288653861) (l 235)) (n4 (l 52232641372183) (l 0x7883041620ad) (l 0x7e82f416a09d) (l 235)) (n4 (l 1204359) (l 0x6b02780ac01e) (l 16107405340) (l 235)) (n4 (l 0xde06c035c1a40c6) (l 0x7c03000f0040) (l 0x7e83841ba0cd) (l 235))) (n4 (n4 (l 0xea05d02b81580a2) (l 0x13601f00dc064026) (l 11745419407) (l 235)) (n4 (l 10000343173) (l 1736739) (l 4228243495) (l 235)) (n4 (l 10940022812) (l 0x7002700c001c) (l 3244337) (l 235)) (n4 (l 0x2cc06e034019c0c4026) (l 0x6f027c13408e) (l 0x6b827c12e087) (l 235))) (n4 (n4 (l 1433773) (l 1335363) (l 12953518256) (l 235)) (n4 (l 0x1e80d806a8348188094) (l 3506553) (l 188437) (l 235)) (n4 (l 12885426211) (l 2048222) (l 11208302727) (l 235)) (n4 (l 2072701) (l 16712114357) (l 16040452263) (l 235))))) (n4 (n4 (n4 (n4 (l 14832738445) (l 15435874371) (l 0x6082f41760b5) (l 9664552976)) (n4 (l 1859763) (l 0x7083701b00d0) (l 0x6882c412208d) (l 12685025453)) (n4 (l 16644923512) (l 3178861) (l 16912449571) (l 2056411)) (l 33538661785629)) (n4 (n4 (l 0x7002780c001e) (l 10469531676) (l 95118293049477) (l 0x7083741b60d5)) (n4 (l 12886237248) (l 14430150867) (l 6376005711) (l 532511)) (n4 (l 0x7c82e416e0b5) (l 0x6002d8080036) (l 0x7302700cc01c) (l 1810525)) (l 16175194287)) (n4 (n4 (l 0x5d827c13a09b) (l 0x5900e80680328188088024) (l 8121032807) (l 0x26807401e00d4064014)) (n4 (l 68723570860085) (l 0x7c02d80f0036) (l 1736804) (l 5436448837)) (n4 (l 15033172003) (l 0x1e80bc05c02d4164094) (l 0x6b82dc12e093) (l 0x1c00df06d035819c09e)) (l 3473689)) (n4 (n4 (l 16644907238) (l 9664225296) (l 0x7c03801b20d6) (l 235)) (n4 (l 0x1e80b805a82c8148094) (l 876644) (l 59930162520101) (l 235)) (n4 (l 3288719399) (l 12214632502) (l 0x7e83741b60d5) (l 235)) (n4 (l 0x70837c1b609f) (l 1335331) (l 235) (l 235)))) (n4 (n4 (n4 (l 3556941843) (l 0x1a40b204d0258128093) (l 14698602707) (l 0x6b02400ac010)) (n4 (l 16643981412) (l 0x7c83d01d00d8) (l 0x5b024006c010) (l 0x1e80bc05a82c8148094)) (n4 (l 0x5b027806c01e) (l 0x6a82d412a093) (l 99516339626117) (l 6376087635)) (l 0x7002d80c0036)) (n4 (n4 (l 14228570166) (l 3178833) (l 3288719377) (l 0x7382dc15e0a7)) (n4 (l 6778429477) (l 0x2f807d03d01d00d803c) (l 9463472261) (l 0xfd07d03d01b80bc)) (n4 (l 0x5c02dc1640a6) (l 16779165918) (l 34638576148511) (l 0x1a00b00488238118088)) (l 3162451)) (n4 (n4 (l 0x6b03000ac040) (l 1679437) (l 16644964585) (l 87420906365063)) (n4 (l 6509797393) (l 16040911055) (l 1613893) (l 3375401)) (n4 (l 11879702695) (l 0x7e03000f8040) (l 7852564533) (l 86322065875085)) (l 11208417415)) (n4 (n4 (l 8254890043) (l 0x70837c1b60d7) (l 16107880534) (l 235)) (n4 (l 0x6f027c134096) (l 2039929) (l 13221798021) (l 235)) (n4 (l 0x7e03980f8066) (l 2007251) (l 0x6082f416a09d) (l 235)) (n4 (l 0x9401a0060024) (l 0x1e80dc06a8348188094) (l 235) (l 235)))) (n4 (n4 (n4 (l 0x7c83d01b00b8) (l 0x7303800cc060) (l 1966180) (l 0x7e830417a09d)) (n4 (l 0x1e80bc05c02d41640a4) (l 0x1e80dc06c03541a40c4) (l 0x7e03e00f8078) (l 0xbc01e40e8068)) (n4 (l 16040452239) (l 87421711769747) (l 3211569) (l 6107586579)) (l 1859795)) (n4 (n4 (l 66527500755045) (l 0x6a0314184084) (l 0x6082c415a091) (l 10134610055)) (n4 (l 16040714383) (l 0x9401a0060026) (l 13221601413) (l 0x7c02e416c0b4)) (n4 (l 16846135515) (l 13355901063) (l 0x7003000c0040) (l 14967070935)) (l 0x7c83041720b5)) (n4 (n4 (l 3557072901) (l 8121131109) (l 3408215) (l 860261)) (n4 (l 12685107379) (l 0x7883041620af) (l 4362477613) (l 14027448519)) (n4 (l 6510321745) (l 10469802012) (l 4228259887) (l 0x7083741aa0cd)) (l 0xbc01e40e8068)) (n4 (n4 (l 0x60027808001e) (l 98965710602256) (l 0x5c82dc14e097) (l 235)) (n4 (l 0x6b82dc13e097) (l 0xbc04e826812808c) (l 0x7302d80cc036) (l 235)) (n4 (l 35738356211759) (l 0x26807401e00d4064024) (l 1368103) (l 235)) (n4 (l 12282405043) (l 0x6b82dc12e087) (l 235) (l 235)))) (n4 (n4 (n4 (l 0x70837c1ae0cf) (l 3244349) (l 1826911) (l 235)) (n4 (l 33538661720085) (l 14161207443) (l 53332690001951) (l 235)) (n4 (l 253981) (l 0x1f80c005e82e81680ac) (l 1335431) (l 235)) (n4 (l 15101321435) (l 0x6a827412a093) (l 794653) (l 235))) (n4 (n4 (l 0x5b827c12e093) (l 1482805) (l 14362116182) (l 235)) (n4 (l 1941739) (l 34638307680279) (l 6912925767) (l 235)) (n4 (l 0x70837c1ae09f) (l 47830836371475) (l 0xa401a00a0044) (l 235)) (n4 (l 8121131061) (l 0x5b827c12e087) (l 12550840499) (l 235))) (n4 (n4 (l 3350935) (l 0xbc01e40e8068) (l 15101321375) (l 235)) (n4 (l 15101321431) (l 794655) (l 1302559) (l 235)) (n4 (l 16980598971) (l 25233924212) (l 0x7e83841ba09d) (l 235)) (n4 (l 16443416757) (l 3539303) (l 0x2f807d03a01b00b803c) (l 235))) (n4 (n4 (l 0x7302780cc01e) (l 6510338141) (l 9597689991) (l 235)) (n4 (l 6510223439) (l 3473719) (l 12282388627) (l 235)) (n4 (l 0x6a82d413a095) (l 0x7003641ac0d4) (l 11611185293) (l 235)) (n4 (l 6778298373) (l 0x2a405a02b014c084012) (l 2056371) (l 235))))) (n4 (n4 (n4 (n4 (l 1966243) (l 253969) (l 16845873339) (l 680003)) (n4 (l 96217938911367) (l 0x2cc068033818808c026) (l 14362001475) (l 7315365933)) (n4 (l 7449485359) (l 0x4f008003d01d00d005801c) (l 11208351879) (l 8389566565)) (l 3522821)) (n4 (n4 (l 6912598055) (l 3691405331) (l 0x7e83841ba0d5) (l 0xa401a00a0046)) (n4 (l 15436775526) (l 3691421747) (l 0x2a00600288138098010) (l 15033204832)) (n4 (l 1450033) (l 7047274597) (l 1417261) (l 0x6e836c1aa09d)) (l 0x7083741b609d)) (n4 (n4 (l 3408231) (l 3342663) (l 3547567) (l 0x15602f015c0a4016)) (n4 (l 876603) (l 0x7883b41d20b1) (l 68725987057755) (l 14832853147)) (n4 (l 1761367) (l 0x6b02d80ac036) (l 16040911023) (l 4093878293)) (l 0x7883b41d20d1)) (n4 (n4 (l 7449862223) (l 0xc2051024810c084) (l 10134659219) (l 235)) (n4 (l 0xdc05e027413408c) (l 53332690034775) (l 1966292) (l 235)) (n4 (l 16913399932) (l 16107307024) (l 16175194343) (l 235)) (n4 (l 1007715) (l 0x7302d00cc034) (l 235) (l 235)))) (n4 (n4 (n4 (l 18790662164) (l 0xe106f03701b00d0) (l 0x7e830417a0b5) (l 0x7e02d00f8034)) (n4 (l 7047274597) (l 0x6b02d00ac034) (l 4630683653) (l 1843297)) (n4 (l 3342701) (l 0x6082f41720b1) (l 14966972615) (l 0x5900e806c03401940c4024)) (l 12953551032)) (n4 (n4 (l 12885450816) (l 0x7083641ae0d5) (l 0x6f027c12c08e) (l 3959857203)) (n4 (l 16175194319) (l 0x5b02d006c034) (l 811059) (l 0x26004001880b8058010)) (n4 (l 10940039198) (l 16040468655) (l 68726792429613) (l 3211631)) (l 12080930868)) (n4 (n4 (l 25233924200) (l 10604019742) (l 0x7c83841b20d5) (l 0x7882c415a091)) (n4 (l 679987) (l 1614019) (l 3211591) (l 0x12803400c004c024)) (n4 (l 16644964472) (l 6376104027) (l 0x7c02780f001e) (l 59930162274341)) (l 12080021539)) (n4 (n4 (l 3375461) (l 0x600240080010) (l 3211615) (l 235)) (n4 (l 3408201) (l 16643981347) (l 0x7c03001720b4) (l 235)) (n4 (l 1712209) (l 0x7e03580f8056) (l 1548349) (l 235)) (n4 (l 3422724115) (l 0xee074039c1c40c6) (l 235) (l 235)))) (n4 (n4 (n4 (l 3375413) (l 0xda05d0278136092) (l 0x7083741aa09d) (l 0xd0058024411c088)) (n4 (l 3691372583) (l 5839118407) (l 1351717) (l 1335403)) (n4 (l 4228358203) (l 3277117) (l 8121032805) (l 0x60027008001c)) (l 6510338129)) (n4 (n4 (l 0x7e83841ba0db) (l 11879702671) (l 0x6782bc12208f) (l 6509813789)) (n4 (l 1736771) (l 14698586323) (l 5838659591) (l 5570207763)) (n4 (l 0xf006002c415c0ac) (l 1892455) (l 0x7e83741aa0cd) (l 0x6e82f413a09b)) (l 0x13601f00dc064016)) (n4 (n4 (l 3691175943) (l 96217938927759) (l 16644735096) (l 0x70837419a09d)) (n4 (l 0x7e02700f801c) (l 0x5e82e416a095) (l 68723839311925) (l 14228553780)) (n4 (l 319523) (l 5436465169) (l 3227925) (l 0x6082f415a09d)) (l 0x7c83841b20d7)) (n4 (n4 (l 893035) (l 0xfd07d03d01d80bc) (l 14363033686) (l 235)) (n4 (l 3342703) (l 3691175955) (l 0x6082c415e091) (l 235)) (n4 (l 483375) (l 7315267629) (l 14228652096) (l 235)) (n4 (l 0x5b027006c01c) (l 3244397) (l 235) (l 235)))) (n4 (n4 (n4 (l 3252619) (l 0x6082e416e0b5) (l 68723570810909) (l 235)) (n4 (l 0x15602b814808c016) (l 0x7c83641ae0d5) (l 16107962464) (l 235)) (n4 (l 2048238) (l 819267) (l 1089541) (l 235)) (n4 (l 14027432133) (l 0xee073838818c0a6) (l 0xd806b834818c096) (l 235))) (n4 (n4 (l 1957999) (l 29139004465157) (l 16712114389) (l 235)) (n4 (l 0x7303000cc040) (l 12550856883) (l 2056419) (l 235)) (n4 (l 532509) (l 0xd00580244118088) (l 8121032805) (l 235)) (n4 (l 0x7e830417a0bb) (l 47830836371463) (l 3539287) (l 235))) (n4 (n4 (l 5838659603) (l 15436374118) (l 0x5e827413608d) (l 235)) (n4 (l 0xf107703b01a00b0) (l 86871887822876) (l 0xee074039c1c40a6) (l 235)) (n4 (l 0x7003580c0056) (l 15906349229) (l 16108011622) (l 235)) (n4 (l 811043) (l 0x7083781b80d8) (l 0x66827411a085) (l 235))) (n4 (n4 (l 1106053) (l 1966187) (l 15906480325) (l 235)) (n4 (l 13221568645) (l 0x6f827c12e08f) (l 483373) (l 235)) (n4 (l 794689) (l 13355786375) (l 15435874339) (l 235)) (n4 (l 16980549845) (l 0x7c83d01d00b8) (l 235) (l 235)))))) (l 235))
set_option maxRecDepth 524288 in
private def pPos : Prog := (q (q (q (ReplayFast.packedGroup 6 0x355417281c3ab6a064a125cc5115da35320ddc2430bfa511200dc6c52cca47920f9c84d145a08320fdd76d326a3da4a568a2d1b1a2994106424384862dd42fe81fb027a02347e881f3003606ec7c241f383e6090c125813d298a2d4447a81c3027a2fb48448fa103a5070e4d28b750386088cada81a30356080c0cd4243849607cc09e808d1fa253145a885fd017a2dd447a8243192a074ca4042438486575456a41bba07a569403893e1205a31b407282f5069a4be47b485410ee1006e00d95a919ba1f5443e81ab0376090c3868fd527624de20c5d0ad2cca2df2101c775215907ee0f98955049607ec09e8bed21123e8410182252cea086ce2084a506ba2a540ed4203827a53145a88ad52baa26945ba85fd11ea074c0e182030486068e2a684c52469074e4aa813d0e9a470480494c516a21ed4a468ad509622fb48448b750bfa59d4622825d1bca074ce9e8945079a53d41fa9529267a247441095d10346291429c824c83f759d42fe8b7500b657747b281fb0bea1dd40c5813d2b7a014c3a691c10802093434a8c30828749742a2418b83164d62125c13d298a2fb484491e10aaa2dd4b3a9c95347a092cc4e802d028636d43ba9365215a4934ada967d0dda64b4596803d051a1d920a1c13d298a7254b3a8b75134a15545f690890496627401694f5266a47840a1936516fa2a547da828d007a64b407282ac828704f45f6908929ea4cd4ada9c81273a45340c9c4c51a99092e2fe805b2bba25c4a7a41e3a07a273400c41fb9a6a57740fd9c5c83e707cc2fe9445093a59d41018d5483e725540f99c9503c630b47f2813d298a1d340468bed15a247848ac91c121123e848bc824b02e217f40c98b75134a15541408143042632e4d5e83e5119a473401e86dd026614e4ae08ab5101a53d20a1cb5127da2f740ae88ed0b2a6af4a2a81431ec219b4556813a83272d4424e8192849717f43fa90ed0f5a72547f2813d17da42247d089550e9a45648bc91c1298a2d4456887ed093a23d44d285550326092c2ee9555042624444b6815d110a743462e8c1d04a62ad2125dabd0496515418e9485029630720f1c5fd03c506ee3ea81bb0465006ead4801b0465094ee9e94f4849732e4d5e88cd28aa49b40ae8bdd1ec1090e3ea88ad096a0f5443e81d482672534d6e813283c71274b3a81e31a6a08ee02d81cbb94257720f1c21b1a99088e10181c2846734d4c0481d4843740f4ada835c803706ac00d41f392aa127447a813d298a2fb45a895a103e6086cc868193254a1d348ac91c1098216f44d28b750bfa59d4ca4900917da4224a628ad104666af40e98cb928aa0f9446683f51f42093411188210a725494e2a896d21da3794482891484671d348e09949298a2d44568849d0bba555420e8595122237041194193934a2dd42fe96750386080caee81d5137a32543ba85f501ca1f541ea88ad217a57544ae88ed00a6616210dc1f320ea255409e874d238240245f69089093a23d4b3a85fd16ea269432e821b032602f41018894832704f4a6292a50e9a47045a891e115a225540c98ddd03c60eb40e585dd2aaa1654488823391ca25b40ae9d0d11da09343fa8c1d280a21d20e5c9451bba1d348e094c515a26af465c91cd07ca09341118539122204ca0c9d1c122b25dd4da28193281a74340e590ed045755544b641e3827a5314952874d23822d4456889551bba25143c881e316ca70d411185dd2aaa165460e891111ca31740ae88853951088e6ee94c515a21d3429c9abd19722444a2a956d149a050c2c286dd0cda20349ca93ed02ba04eca02421b96ea17f40e18203313a57740ea8c95005a2a546544213aaaa1654472420b8da222d20f9c49d2cea17f40f9835d1a6a080eada8d4c83e717f40f995dd00b607ee54a966525da076a0f9c49d207a35320f5dc9d04d1078e1268b650f21076e3ba85f50a4a46820e9d775368a5d940e941cbba1a1e741f29c3d21da4a640e5896c83a706d4c10846d1839070eb3a8b7503862df20e5c15311da1fd40e58af5113a271401e41cba4da0ac20e1d67500b606ac3ee41bb90fa1e920d1cad116a2068a0d9c9dd069a28920d5c7d510fa33420d1c7b515aa1fd4a468de504ba43c435088cd17ba1b720cdc87d0faa03e425a925d2baa6cf20c9dc1d22b24704e1e879d3689062e18c8524830718f477c93dd23d905ee33a928d1ed105ce1ca91492b8a1d82019c033328905ae7ca92e51339058e0ba98cc82b705d4d62415380fa55720a5c52d2b19050e296882c82673594099413ba23a04ea099c6b5026504ee30e954480a70a540294133b03a3fd2021cb3d008504ae81e863c824747b4564863c823717946f641138b6a04b4a4a410ba0ea3df2081d4cd0a4903ee4ae90bc81e704543b240ebb4aa3dc4c8e40e38a6a47b206dc9b50d3a3df2069d8c500ea6132065c4f53099030ec62984c817747b45aa92510c7902ced8e84cc81576a3429240a3974a3db204dd1ed0c7a4c12049dc950599022e2d29ca4810775343b2407bb51a0832039cc550ec901ae57e8fcc80c731541da405b8bfa59d4e2e4053a8ca717410c404b822a0e72021d3b511a900ce36698b500661e9201dc115076900ce57e816c80571bd40d491408047569481e9ab4803707d4386838d0fe1004e9fa8afd0999002e62a826d17a9000e9c685250ce1) (q (ReplayFast.packedGroup 6 0x14ec9d2853d22ba427434686e50a3a08d415a995528827134076803d2b921ed4c9680452baa1274a9e88ad1a9a0854da081e51fb237122a1cd4d396114ee25d85331dda14f44d29675245a5294211c4c5084512ee2998db926c214cc4488ca50a9a3d942169675097514ce3f885330bfa14ec89a4513a13a6a5450a82cb127a6ce428982e88a774e7493e913d213a6a541c68513142a0b2cd9c95108a671fc42fe89f88a5719d4a88452388b21dc228ddc0d01aa3e72289c0dd0f2a3df2285d28d0cea05ec22c87b88a07694416644fbba9a0ed207dc0fb007510ee8ba843a8147331405144f3966a7292275d0e50b51138e5a69d2109c9136e27e8d6c89a71f341854013a17a4d343ca801280d704542ba806a8997360401e430bb1620c2a261d5cd05ca04cc6aa44bb88c653b20d9cd4d19b24f7486a857503662602029c0531cd912ce68c83b4895775349c644a3a2ea3df224dcb2514290d2e1a5825089271a74cae84588917269491644838c5a116a23dc14d142911ce4a88f6c88d714146a64463b0aa18f201dc03b2ad1116ec6282cc88a703d477a8940889746b4362444383ca49e2175d85505d510ee4f2863d2a3a078a0c1ca51030504ce52881328177294405d405394a2014a091ca510245066e528819a82f729440bd409b94a2026a181ca51060500ce5288032886742f416a9ca4885750749bc4423b0aa353220dc7dd30aa32520a1cca11a2230340a1424b849655020adc15b1849104ea6a8db103a9102e8ba825a87f745d41fd4403915a1f721fdc8ad217a5074e2c43f387a60c8c77843eb829a0df21f1d34506150f6ed06832a87a705f496e832287970d0c6f2832a8417082c94e434b869630521e1c49906f50bce179835b36910eee6cc8968876762f442283128757417416643a3a4da0cf4d48439b988a072a1c9c7751dca3ed21c5cac51afa14921c1caf916e10dee199833a837706ec3d44373837668221b5c1bb07090d8e0dd82b086b706ec65c4353837651e21a5c1bb30410d0e0dd9298867706ec2a8433383765022195c1bb28090c8e0dd86a0863706ec7b04313837623c2185c1bb2a410a0e592995d05990b2e1658f7c85870b0cc6e86ad0d890b0e5e2833516f90b8ea8e9ca4839717149b8423b904246f420642dbb24a3df2169d5dd05a60b6c11d94d485a7329417e95dd05a6511425681cb05c6016ca6a42e3845a44f484e82e3192a125402a42e3a5ea31142e2990520d26c3483a90891f8a16f4c4e42d3826a2a541548a7d04861cc217dc1bb16e2711415a8a9d3192311464e855111da06ec934416b966a4a3465a42eb9942598429242f383760c542d68cb880570ad401542dba27a11e2119c7750465052e3ba814a860721f409141bb83761cf455283030e4a06ec094430383761cf41818bbd0dea0b6ca0a8b6d0ffa04941969d2d05e65b946ea9c2d2b7a0baa179c303177a06ec39e86f505b65054910874d05e50b2e8228a1485e725d43a281a501aa0bca181c303095a15740d28745194a57f46d084d132090c0e18185ed02d60b2a181c30305b650545b687fd1ff90c0e216830285d76ad4b32890c85b7340416d8303ba4a741418142dba4420b6c2f681bb0e7a0c34d12922105b60bac2f642db83763162175c32d03761cf41869221024a5b94e16890d238a3e5405d8744837706ec5de82eb282a0f1452c82db037706ec28a82fb0b120b4c39284ad05c67494196855d0e8a3294afe82c31eea2b4411841bb85a61c941719d25065a15742e2926d17ea41c40b584ad1b410b4e630851d0daa0b4c0dd851485a73fb4171926085e71fc4afe42eb865a15741719d2505d62ef417985c524da52e404682d305060692175c2f305c6749417584ad06070494196855d0b8a49b45fa829885d70bac28a95a51ffa1b5417dc5fd0bd90bce17582430a290baee8289d9177a56941719d25024a0cb42ae88ed366a52e49a882e32bd105ae2148b6c85c70b8c0b5916885c705ac16ddc9117790b4e4aa81a485871df42ae92f5143905aec5c84950faa12d424a8fed0faa1cd40b582c30bda3e548e287490a6a12548f642c385860b2e2fe851485871254d828b6c82d7440468a919d02d50aee0f6966d18e90acecae8bcd27190aae81a9cc48547099414dcbcd19f90a4e82290c513c90a2e33a9c1521990a0ea2e897484f745d41664273931a0ab2135d5e53099098ebbe800284b7053416642338bea56d40a5cfb52911094e596938c827732f44f241338c7a4234c4291ec84272974dac40538c7a1bf4a1891ec84070834c2e92b53019066e66a8a5507da7554c4a919d25f250a20f5d85d256a0832121c24303d606ec36a96751f1a06aeada863c83470c640069a34844723144ae820c837707ac0dd41d3979a14920ddc5fd026907eed1a831917a907ae12189a503d607ec36a8445028a026c8a641fb83d6070e2fe95dc83d726945ba85fd05521b5402d81d5137a3fb454a8a7d0bea0fb457497e5393a07acd888ae10dda2b341fe884d36aa32320f5d3ad295a2b82121c2431a5a14f4b3a85fd16ea2694a528eed2a7a48b48ae84c501d256d420a86e5152a076c0f581c3393a07ec4268a2d07122b3410641ebab6a2a540ed81eb038756d402681da8487090c8da96750bfa26947c68135038660d2121cdad048641540dd9675134a) (ReplayFast.packedGroup 6 0x12ec2d18f650ac634c22d1cd850d222dd40ea44bb8b7601422d5c61910aa0bf432481ba8ba723442ddc5bb0ba616ace509a9509fa12ea2e9c5d305d6168a2e9c5d30b77108c2e54023a8a2008a175c2eb1ec9172e2e585bb2af90cce1e991248b7716ec6d685ab027a2fb4844808d1fa2366424492f507f20344c4e9a953892403420c8b01320a2ab40dc809d066668a22ddc5bb0b9669222ddc5bb0b97168c06c85a3213a1ff4e2085a30b9616ac3f68a49352a06222e5c5a301b2168c6d6813d298a47848d8874d17da42240468fd1213a2ed43fe89490b960c2cd5a857508d6162a185c6fd0b161464185458b8d7a14142c545d381b2168a2e5d44517720712191dc8d006a0c8a2e1d06527ca0c8c2328a1d07ba027451445abb47a168a0d1c1db034614922a9c35319ea154a2d1c5a30b7716ec93e401bb42a13720d9c84d1ed916ee2fe85ba8b675ba4a4a45bb8b4616ec7b292d92cca1ff43f685b32cea26940d9801a8b77168c08287fd0b765994aca94dd27f2016c89082e916b226442d589d1397116ee2d1852085f72314ab44203841a50b410145b3acea15b22d1cbb50a3a2cc41b885a30b6653a4b34910d1541168e5da85a3049116ce2d9880905f62364a6291b1140a16ce47a85a316621ff45a08dad0b550bee10285a38d321ff43f88dad329a2ed42d185ab05f66a722d5c6f50eaa02347e88d990e9a4564a6291b11b52403415a8419259270f460693e12b7a34a47f0833d0f7a48f419583a08b471fc4ca68bb510aa0bee6b482fa8047171404680231b3241d4c16459b9b022a22275d09d0ffa13ac4444513a27a6c1428982890b25144e89e85830a2651122c9d09d059660120a1c7fd227a681484e8143056a146407687b5349a11ec95641438ffa44f484e8a35056a050c1469341213a1c7450a41438a3203b415a9535227a1ff484e8a3522526014d5c89c9039a63146068b1d0f126ad47e287a128fa0ff496a95bd261a1634e5a91b11baa0a943da88ed317a2114d268995302a0c4a2c1d09d0ffa160c0a181cd2bb26ce450a414389d628522c1d09d0ffa160cc1440238b8a0234ea890c085d7041484e905512aa25d4a62874d23c2456417587c50062008c43e828d15121532175d05528820a34e1682eb29d9008e01181cd207a1ff425c81428b171a349949c0d032a3e74a2885988b0742743fe9855142a0b2cca0446ba13a1ff44a48dad12ea53143a691e123623fe4ae6846b061731f4ae68b952b7a6154da08d550f9a70b4a48830a85a70b4c5d0457b8ffa3384e50805a8ae716541ad456b96ea10d22b1c7c500e253948909ac100e241d43fe8b290ffa7104ade86490ac63374b3a95708ac706ec2a68a9d2cea02020ddd675292914ee4aa945d12ea53140468ad11b321b0217dc2fb17d20ae417dcb3111ea1ff465880e138122cc417d82c910f2188417dc6490dea11447328c99153a1bd417d8d45022207d493a81e912ea53140468ad1236236642748a1918d26a2412e94b50a7654e46ea88fd037514ee6a2853b3a710bee54e86f50c5244544ba94c5011a46c47e89cc10c2a199417d893c8ab73f4417d453b8a7672b447e833288d76ad42ba846a888764d4646455386563bf41a94013a5aa0ff46464423a2e214ce6e89c050a65062e7328c99153a06ea25dcd6d116106ee9a281ba87175994c2a9181356a0e2c6e4454396ea13921c5d8550a4a0e2c2a192b885b70c6cc5044d3955a4fc2299d1710a662a742e28e6519322a24e26848d244252e46cc83d9135249b49b6807120ea647493299152dca11749a28155172a0d4c1a140739cea01ca29dc6650c2a0cea209cacd082501ae84e957526c914ce2998bb5158253148f091b100d614ec55e9ad529221bd431e8a0d189a3264ca684d28a7701ac299853b05b612ec56094c5236247840c5803d0d7a42743fe851d325a0114272842330aa6d0424882151fb2004a0c5c03d0dea42743fe992d0846062c8b286cd1159108ed5a84230d9a610225dc533158253148f0803d0a6614ec63286f515825314a96806b05b61ff48d8992d031612ec2868d6d2cca108e6a69ab5130262d4c2044bb98ca54b437a91b103162eb46a684c524f90b6e56094c523c21d34352803d36ba1474c968045215a0b6c8a6850d26ca12ec8c042db976a152c5c282db0f2a2d242e699251429152e3168033909a42f2035c533158214ec03580b50c6a2af484e874d1b5a51046ca4413ba9a06b49e48c8c80d714cc56094c523c200f429d87ed008a0624299992d008a2b0429d8bb5277a1d34035841309fa53148d88033099256f47f082b5389100ce6b680332cca1c42035c6a52bba13f401993652aea059465084bba62a3034a2e85e0831756f4da09915316a00a220dd67529d914ee2998bb50bfa59d429d8c9535aa106c31e453bacea26945ba853b031612ec03587fd0a9645146729475003a15b421188308a97152c2a986c50a8613142214553b0aa3fc45aa8d4c8a973674a7698550a8501ae222806a8317152c0c5406ba29a4d94c2a8d4d00d633622a5c54b0fda154cb32801b29da13146a68443b68262d42214553a73a453421193648a97451467294750ada5994bfc453b8bfa57740e29ad100b604f4b32874d28825112269d5bd0836134cda044bb897a42b44e892d88a6714cc25d8b151dda))) (q (q (ReplayFast.packedGroup 6 0x4832389c66b235a6a544ea84e508161f12375c6eb1479188e311870b82a66d722a1c3750a8631920a9c7c50ce71bcc3394623b81a18cc3468a3d0d7a1f14ace86fb038a3324682847d25fa188c0168e7d316a054c23a84e522ea59d463241538d7a18ec906460ba5c200b42e046fb947a18cc3468183307a6d743118a5d0df619aa319cbb50c6607143359b5d227a182c3e242fbb27a0bea381d3350891188e28e995510da2d1431194c5011a2fb48f08d9921125f8423892e1313a553438181530656524496e89c5305a09f4b3a850d252a623410547038a3a65543118bed211211c4aa6989d011a3f446cc9b5d0f8a21c44368b45265a60b4c46804536b213946e683f51aba31944ea94f108151bee3e28ac1011a3f443798a3d176236643a69159383a21b45a29c8913ca41d48ba928d09ca26440229b51126a64741b9952528c11bce45e860a8a1745d4272460b8bc6142c30546eb8a3a060cc1e83c525ea1f944368b45184202345f68d991fa24224a70851d030660f41e28c21011a2fb48448fd125ea1f944368b45161a2e7438c8b0d20ea4bd428e8183307a0f14610808d1b322fb48448fd10e9a47043f29a9112d22af4c9694d12b7214740c180588a8703942a146e3802a0832239dc153a9a11ca36dc14d20ba2852341c069195a0bc425290fd20c213f48d6835d352a479482e8a151efa0b2c38685cd0d051b4e7be91a53099118e3ca84628b974d942e5835c871716ec14e40cb89ea0e2c06544a3a0ba44f4251422b84566cf2365c69d0f2a0b32361ccfd191a2374692410b82166ca20d1c5f50345154ec0c855286a760641a94263a09a098a329cadd0ca5172e66e85ca8d7704547b646b38a3a090a355d0ad25521392351d4bd0e9a2554a9294fd22b25234e1e469bb52a2df2349c5bd05991a2e2e6985c8d071e54210467b95fa04544568df926990c6ee46831a8ce7319432585fd038919ae2fe8c648cc74134001464b8c963194b3a920d0c9631945ba866309c9192e45e864a8cc71af432187c480974f7466c90510095196ec9a820c895772742554653b93a5be2325c3750c150fae26283ea8c1761343058f7c84074f744ae82028c1746943058293132213546f6447388e67292311c1830c7118ce3e28633147a1a34944868d36ba44f43e286230f8a1a3411086338d1a3ba463286332cea4832319c7c50d1a18cc7748c650d7a150c321c0e5049518ce3468a3d0c66532231dd0511a9918ce0b4868d1ffa1f1435e862b8fc247b2311cc650c4626944ea4623898a47b230dc51d03060082309c14d0195098e396995d04c5182e8169045234a2642301d40d0f5a3f82155c9b5055517ee9c68b690a4917ce54e83c515a246c49368b091032429401a9c8d062a0f2a2f5db1d10b9178eeaa849a8bb74eb4155458b86562c8218dc035063511aec46995126590c2ee8e924885d714344184563b51a2f5207dc3d501f5168e45e84ea82170dd4a8045ab936a118ec4a8f7c89d742742758a14871746947be437b953a54d415a9a5d13da2d448d883052b9220641ec90a51bca0c54e46803506f5134e1ba82588b87623469e932c830728f42dd9b5c838716ec35244bb8a3a4c5425d86a51bea03248c89b5d1aa257540e189988977280498a8a9119ba11149ce84bb36ba1f5424a83032bba6a5485691750f32364225dd39d0de2337422288f50976577421680bb030512ee98a939d0de21294e0e92f5047a4034d1682dd26ba0ad46a8860d097636647e890c1305a25a40ce833d0b86723426944bb847a4034d9a805d037a0a9469484610765060e31e90b11b2247b47c04053818247b431e923084d701d4135412ba98a478401e41438af2050c095805303064da4216909d097628f487a8d2d28ba72143fe828d385a0e2c7c644bb917a160a029d145058a111445e86c9204a4274c2a8c1905962d620c1c12b0286060c02984bb08c640942d598348977050c9b440538306050c84c983508c616ae2868f8c8287050c22285bb2bc1050e0958423028668f4ca68e65025616ac2119315053a014ca9a82b52de230348c084bb26c9014e6dc915d085a014c7fe45abb6ba13e42dd868c825721f409544bb8b7608a4a6291b116a25174d1682dd11ea0ad4e1684231fc25b94c58829d2b7a353424e977107662822169c57b03aa20744de457ba35a6a545e24593953a00d4e4683cb06c649b2289dcc52cfa52b453c43cb84ba0f2a2e9c5d30b7614f42898143227a6c14e0c82890845144e0a185130b2615ec16984228af7050c289859308461de22c9c143084617f43fc45138b7614f42e9c7f10287050c2e98513227a6c1414485932109144e2dd85130a79050e0a185d32afa21542dd857b3a89050e97a85d30286552473684bb11c1050e2e9851325ea043461c86b90af6174a289c5d311ea16ec25445d38b76174ceac85d30b76144cea29b4d227a65542c1842905fa050c73645138ba6144c73687fd354a12ea289c5d3213a16ec3fe810d0a261b9411a85ab056a146427e8d5130a203b408e94a52baa6a549024513821a42743fe913d0a2614641de9155021652622d5c10d25ea42742dd85b08ba7174c2d5994d0b76168c9d2863509fa1c022d1c5fd0b5512ee2dd853c8ba752842d585d3307116ae2dd87fd0a3a16ac5e085ab0b761ff428e8fa90b56) (ReplayFast.packedGroup 6 0xaac87e9a05236a0dd454a93a121fa681400e813128721c140cd98953aaa70a2065da0527390aae269871b153a1c8cb3a868306a21594d909c2d0a1a00f4c968ae50d4a4774856914d0eba0aac065826b16911c8e391861b041614cc212871b11ea160c93e47238e4614cc212841a8e47186c10596650a6605e2105c533045a1c6c47a84d32471186e2998c048d67132c1ec41ab953a57240769b35244252e41ec93ed24d914ce2998a7d21420f042998a7d0eba1a9485090a92cea4d92299c71b11ea14cc8ee871b11ea14cc0d58135227a026e2fe857c83571c6c47a8533058a08b460091dd213a59942be96751f191c6e440871b0de619ac36a81ab0cd61c6c848801d0daa59d44d2809b0d891c4e2c4866a8e371c6c389913d0d6619ace8847138cd60cc4359c71b26325774352939d06d24bf4188917501476a54856471b8cd63fb4d02871a87976574249869d05211c6e9ce866b0e360f2c942827924fa3fb4e4e804d0bea09e4abc8291166a0074bf48fed284a727402685f504f255e41489a41039a5fd4c129a3539ba028c7b2910d07190f2e335871b1fda6814a1283cb25091c6e3358fed00aa19ac38d86b322721b54000871b1fda681438991750c476a541c647139fda1c6cd0290d914c21ca4359c2d90e373fb438d83250bea0a3497493350d661c4c032802d09a65124ac2805a8e374e44389cfed146a1acc0fe8fed194a1c4c32a81210bea015436a83ca8e271acc7f680550daa64e402d81fd0bea1814d8893250a4a39c21e5c05b24f91ace86c84d31cca1b6486c925912822984a148ca50d6635c2351c60b17aa6a343404563b82a753417185628e1709b462a860b0ac71a046f485628c1725747b6458ba1ea174c98a422ba3b249f2179c2b532aa0bcc2c696fd2a6a0404e468035051a2a747328c9904566aa4aa686e10b1508ae1868e651932655415a8101006a723417998ad2dfa16341b094f535526cb42c542f3861a2a7411582f28ce737a4292464bb2ba1a745c844bb89764772029c5f117220a0ccae977d04a5134e44084d28487090c33544d389a6153493e8053085a1bca029c54d09a649f400e85fd1eca4e7487e80531ff91bce2fe8f6489a715349ce9a591eca13f4d4a94ed09460e32271c5cd14291a0e341984489f7539427d450b838615f21c5c38b1119038e07184a481e72d54282905101e50e0ec4c866a830737c43354303860619aa1f5cc0d07d5078e43e866a8467194cac440738ca616722a1d05d1ef917ce15a85f28ca716ec9ce42f396a246c44d287b52b320bca21dc9a51b391aee35d8cd880474c5456680231cea02a4c9a9d35179a10ea011cbcd0046020c174884d351a57343299569022a33147b64653979a150c3294083b93a020a329c95d00462f343298765217a75345e68acd0046257432980730152010466a873506ca371490a918c8ca7727453280a305d1008e5e6917d351a2b3489680230ca610ee7b68543b82233141744653979a6a34ae6884d17fa25741748653203a55a2011d5cd269a21344ae993505d255a40548add06aa20d210dcda521aa35322d5c8bd0b55038e3ba80e304360d742fa8d152dea27345f285050b39038e07180231b7a150c30c85b508ea10ec3864543acea6112011c51d00462a5420487090eea70c42a1839524ba249411494c516a246a424e91ec8a8700344329ad928422fb48448543308a26948f296f5046659d410d4233939a3364056414ba32a2a022a1dc310eea150ceaa93cd1f69150ee1887750a863ed40a58233266a086c0f194f50a1a16f423a91e504061c322a1c9cd20ba0d7404d850d23c9008e121984481c732b443e938901c624a2319d03d0cd5054e0a18d1d153a2ed487a8849045253143a691b122b20f6414683412aea46046068005266a47743fe8dc90a21146ed84866a8df74e642ac445ba51a116a115c25d15a22d44115466b8f8a6d746f0866b0df6146c0a98a3d0c661a3435e897500460984d6a91ec8a3718ccc6840239f3a19ac55e86330d1a146c01146fb838a19ac55e86330d1a1bec7ce8543307a060c07e9c0d070608a22a1c6330d1a44543358abd188a150c1e28755298a02345688fd10a1603f404495ad0eda64b42e2802d257a28f44b68d09039a138a285c5430cd62af462294c515a251642729175011a3f44319868d222a142cea4896d11ca4af4c9685c512c228f40168d088a17150c3358abd169a142c4f241838a8618cc34684d303051bee0e28543381a1bec3799b5c8a8718cc3468543307a36b432545438c661a340c1854300e1192e3e29c0d0cd62af4319868d0c960714824808d36ba19cc51e8fd12dd21bec7ce464b8cd618cc55e8c650d1a41245f69089011a3f446cc874d22b253145a883c536ba21b45a2864b147a70343e28bb12dd23e74305870b09ca193493a853b09d203acd4494b50d460f2a385c66b0c662af43469049298a6d743258a3d23c20b24582847d28da07348ca9a848cd71f1433581c50e161c4c51e470b8c661a343858c650cd607140a1983d078a1c6c3118f9d0eaa2fb4844808d1fa2366430d9b5d10da2d14a2886a90ed20544d8a820b09ca45d416494f10599082eda8881d04151c6e319868d0c46146a375cbcd04191c2e38586330d1a188c3758f9c8e27192cdae466b8cd66d74389905d09fa)) (q (ReplayFast.packedGroup 6 0x49e41b2919507d1052e026814b0ce65fb423e40fb81ca03ec85e81ed326a4de21d1c5c51f7a4df401695d507450aae1a993a5055615f4d4e959d08fa70540e6946d1a0a54b413086a5058674543a08353274a11f4bfa952d202201ac8a842c386a64e9405c82ab0afa6a74ace847d2fea341483a850b308a0f14a968261059250f404a8d392baa25d4a62808d16a2184431a95c900d50aae68280e5012a54b4ace903119123ec4130847d055651b497e81cd2fea6a84e66837d04ca3534eae82c280d7078c0568a710a350aae1a98475055635b2161c2c3012a35b43228bac8c6751b4bfa872a813746d4429809b2ab112aeab284aa8b4713f47c6426b84d6168c31984c884d7168c135863318926024e2090ad08ea01aa135d1dd0c3209aa2d1c5a310d64e722d1c86b0b460a4c37d886b09d6108c17c44eba27a13aa37dcd2d0df66c12149c5bb052621ac2c5893090d721ac43985bb02a62a5445e849b2bb121ce89084f110d6162c168449badda126a435cbc9329a214c2e995808b176484caa858a8b0744f42c14293b29a214a42dcacd0ea614920e9c04d03a507ce3e98acd03e51b8e115874a829751b40e697f502961e94294871a8fe71ccc3f942038a36080c9ee895d0dc5218e4d2883087c70f14da2462b903a0252429d1b5026a214c69682c50df6477487e862b1ff9214e429813507c646d443186950f324f4423e8dbd25fa06641e291b507c6218c34a847d0bca1e645aa857d1842216cb3a8f8d0e9a47041628193052647b4ac848638afa090c400819310b5214e8da81351a3a39e442983f090b72694c1a485390a615f45da89e522ea33b415584751f19214e5da967505563e32149c265052615645ba94e519d9212e22283490495156e98a851d06a60a745728b6104861fec352419ba73a1114628837506922dd435246cb8d9645d40cd426b82c20a7413591dc908719d434e825a8d471a8c30587828407080c28d40ab8f0602ac3f1452380822e4429146fb87961bec6de994d25e2210c1a9888d153a56641868c4521ea2ea4ae48bd90ab66cd2421c3cb17526534978835329b11bee1a9888d329a4bc41e593853a5a2ed46dc8353111a65349788c4507962a7421682c50ea249b4676992d22424f44582855912726154da086fd08aa4d347bc415387c634748da82c5176a2a7446c8285298a46c40a98dbd06a202ec7c643e3a36a0b141818dad23ba46d41f186fb3aaa2c947c6827b08ea33b237dc13d0e9a050c6de8f8d20fa1bec1a08d41392a742416646fbb18a1bea1f1d1b5058a02ec09e94c523622d448f091dd20ba050c6de83c52732116c2ac8283164a45d467683e3051a098c421852500061522421c2c5259a15846a685d887c74874162906d007a20747d69835032656f48288fe10f9a0f8a335da110cd657741d283d5014519ae8ae829d06ea64b433581e3016a311488a9d51011119ae9ce866b050a54541ea8fd5215a5fe4518864b107711d49b2466b86ea0a141ea90ad103a096c8a646738ce619aa091c1230cd520ce1cc866a9057218433548239ce219aa351c6a30cd5158e2b1866a8e171c2c335421b843619aa071c0e30cd5206e138866a90271424335480b861219aa401ca110cd51fee234866a8bf723d42fd442391ea108a3f9c6890cd5068e0d1866a8b0723d42c147eb93c219aa3f1c6810cd51f6e042866a87270e4c33547d3aaa219aa3e5c8690cd50aee47a82ba83f707ec33547c393d219aa3ddc4e10cd51ece298866a8f5755e433541db83b619aa0b9c1730cd51e8e074866a8f3745243354793ba5219aa3c5d9310cd51e0e6f4866a8ef71f5433547738eea19aa3b5cee50cd51d8e5ae866a8eb730d43354753a86a19aa005c00b0cd51d2ed1a866a8e873694335473ba02a19aa399c4950cd51cae68a866a8a670de4335420b880a19aa30dc3950cd5032e12a866a845701b43354483a73a03140358445029a120c3658b4917c22f341118fc083370a0c5a4426b8b763742339c5f50ce50bcec5c866a8e3717d433544d3a55219aa255d161159a2e649e684ab258107aec2e81eb28990aae6a691ed2b6a6b52019ccc5006510ce66284328e476204335406381ca6914031429b898a0a6a1e5c6d50cd5048e36a8122803756d433542fb85f607aa009cacd359a0ff40098cfd12ba213400d83cb0a49138ecae84e2889713f4225435386a607441a9947120aa1c8c15584d30e364e7487e967529da27f4179435385561c8c26985c50e362a7465289fd20aa1acc9ce818b051a43f4a76835324fa0bce5ba85fd071a0bcc83c43538e36134c54e82ab0b8a1c8c0c594ed21fa44f482e90590c0a0c9450a83d08b272a747328c992b3248942c9834286772a741a8830d2b320cea391c7230b9114ae2718f7d059614aa0c5dc2d09960d4219dca9d0b8a52e4936825d135236647328c9906860cec2c99519020205540c5835311d10aae30082ab033609aa06dda95012909ae135875d01b64d9487e9a0529d9036e3ae80db0456032c6da93a1169265741ba8f7c81971d74065422b8eba2a5482e850104561f4450a426b8d4a43f453e9a0524f9066e155819b16ea51a20cdd0fd14fa681454a84d30e362a74a769055045604841468e750d666042115ca9514fa43f42699a00855759d4155822b227a29f42be422b8456) (ReplayFast.packedGroup 6 0x206c5f888639a420c0a40dc47b0ba60424bfc8733360a206a2e9c353231111eebfc847b128217f423d89410ba64d240d187ed14c22fc4431835906a60c045ba86190ee202a40848d51085a2c14aea8d21328a400463880bb1811218e5f881a3209253144319c95015211ec5da85d306f646546b0854290c7068c824874d0fb211ec4a0886303460c34ade82751a9a33a2431c1a320921d345308d412b7a064c431447b834611ec89e835905d6725482e9249385a16e45f8920105965312175c47b227a0d64900808d1b321d348ac82eb06f60a34af89c8d01520564a7e85d32692068c53081b107020114da8881d1062096c83a991d0302549452e866106e50bae23d913d06b2174c9a482eb0ee20114095920085d711ec89e835914c20baca6290b90fca45d4682830085d711ec89e835905d62fc4165c0a90a8746c45a894fd0f8256f46a6910885d72984d4a91ad05d61dc223dc37b08f6150c052447b88f649248ba84750ee111ee530837b20ba11ec2f182cb106202c452a946d103a05622e9d7f90ba625040058375021604c2005ca610ba62504bfc88bd152a0dec1ba9ab10622150c98080788ba717f405489a50ba60d640d181b11b5a0ad409e94c50e9a2d448d89159238218c42b9c7b511da12642b9402b80564fb42f943c3856a57243ac80610c621e341e145d3aff22a541bd835314fa43f4a848301104a14044a080a90bfa2fc45788109035731140d541f399ca07ca129d56504a5080e00d82028e174514385434b83ba0d2a14dc265053520ae3b9882a90671dcc41942f3a35a0bca401c38b02c1068e0d1838918e229a45a4837b35b2200c5f885d326921b2440dc5fd1281174e2e99ad890076b6440189410c9259d492441a3b5b25fe4e8c85d326910dee67c885106f6250467c933514c26c443e8944d264a068c1ac80391062206c2628cfc8347068c0548cf9266a0d4c18084490c320ef4626915925921ccc69041a3a6925fe467c81a119f24d240d186e52ff243f41a9830114fa0dec4a0933500163134578881b8bfa0a520d1ccf90d0a0dec4a090190152255499a81b11582090c01c94c50e9a0ad45a891b122b26a048d4854517b20c1458c9a1d06b50deebfc9b1112024d2467c86cd22ca5f9433e85d335b20dec62688ad04f646621bdc90106f50bae20588309007050c135810886f74d247328cf922ca262499a944d0c3225f41a98359078a36b44ba8445298a2fb48f09089151253d414685bd01526c441bd93250ee6200c3a583a5003630f49248cfd05d5002e0548243200913ee68e85bb0169120e241914c88872f34221403bb52a54f2179c5fd1759158e20185630ef60bcc01d86232022124445684fb0d9a1f8c3c191ad0bfa2eb40199a8d1f62002c4a0875303a61a9201dc2f30806158c01d877b352a12f4856905d0ee6068c248878280771dec8088491115a45d43668d05076a00ec3c1881b18aa298484a822b0a4a1d2c325946d08650bce34d82f309b5158e2b1845309b717f426d44538ac6188c8d685fd175a54b42298acd0ea61a94e0882531bda1a8c93e85a5035a07cc17d82651f61188e2fe80da8ac7100c2b1862306ea54547ea869b352a12f43b8857b0ea6216c3c1818490b72b3442d8bd50c9617ac59a808a8c47158c311869b89fa1a6a311c563080665343bd8623228a46744b281fb0f0654744f28675251a116415982d283f707ec3b2946d02d6124a311c5630806188cace8a8d0e6a335469c46238c46158e201877b22ea404407a8d0514c20bcc8d6994d22ea34143bd9011103600748ba8d9d0ac62b349e48013273a417433995f105c50bce20191751a0a13f4a764403a35a17f4d4a84fd08060bcc365844b16fa03d4059840b29d902ce8ba80b303661aaa059d66d0166182a0d9c9ad26ca7554c4a9119099a06ca355d1750ada2de2365d1ad0bfa6a5427e840305e61b2c2bd86ab329a10ac25e828b31aa3354962868a85173f2425e8771100a259453a82b30eca0a2c2918783251a579486e83650dc620f2365d1ad0bfa6a5427e840305e61dec8ba8ef501ea1b2c3a9813b08e612d48dc8d91394a45b4a368f6d02e6104c6ce4473a35a17f4d4a84fd08060bcc1ea8ef501ea1b2c3bd873322ea04ec23983928dc719a48c643938ea633948ba9d21082251b40e6839306ca1b8a1c9cb910c961b4c166867d0726649209dd17514620a0c5828b908d9720c45308a310816053482e86ca85e735b45d6809507aa114c56687532a5a1dec17986a50ee6094c09d86e38fc61e0c371413b8ef612d4399875302760b0a179c3d50afa114c56687531dea21543bd91d530024de48dc895d353a06340b9946d394a41d4ab0440389fa6a542fe91ad329a1dec2018d6d2a5a2eb404a88ad09f60bcc01980fb1f622f340a586a48807100cd4a994d0ef60fec2bd84bd0dd622b486495ed283a1a2e34590ac8dd76a543bd840307f615ec37588ac8857417485646eb8ef60fec9bc980122da5fb44f28675251a1bac291440389fa6a543bd8e6508962df42019175217a2574215468ba0ba1a2c1498c8d351a2f340bd825b09ba32f48c69ca5382a0102149c71b20ba13b490a85cd0ce64e34001817b197a0a4a345c68b30ba05ecaf2933900810a4e6669ca48dd71734375406b8ee61ccc3d84253998a458412942c3b822)))) (q (q (q (ReplayFast.packedGroup 6 0x78e93e81e316ea26120f1d27d03c6044c3358dad152a04f4a628ad123621534115903916ea53b41c68b3938224824095806314c25594bbe9055105214922c9c5930321078e93e81130cd616740f186f28cd719ac37a8dad0eaa02347e8874d238253148d88b5115a232644fe854d153a5da41f0957d188a2a6456a8bdd06c62b641b587388cd7167437a8dad0eaa5314568808d022628e2369d3fd25024e02115c11318f1078e2019320907759d41ae419b8c6a40e43ee4403a28a3394a3a854284e75db41394113822657749ce84450806066cace826139122ae456091dd011a366441d8a311a0a11f40958a849077044caee844508064e740cd8ac1298a098455c931523ba567431584a505ba68b405a85c50be610446a690ad003620ea0cdc113080618ac31295dd273a0b74d168445176a0a7488a8c21298a02345f691b11b323f44844819b273228c4095893503c608ac8ee992525ea1aa40a882eb20ea1b4a115d399146204ac0f181d915da08aa0cdc113080618ac312829d1842023488a80b5188a6b2414e9115022618ac25295dd273a2ed4588819b0cd61d0c19c4403822657749ce84032b3a146c8ee83031a0a11f498a832920ea4bf4bfa94c5011a2d446cc84a12baa572443143038a3647749ce84030141146e9ce81132bba100c352819b1a0a5674818844504c20d24636812b399a0df4356839088071a9414e9115027a100c05a9891222a04f428e82431621100e08995dd0d4a4e7422284030a360b24582812b060624d48ee81132bba0a7488a813d17da42240468d99298a46c416e9a2d273a111437a884b094a40e49b2824b20ea028e6a482ea909711142b48193134a4532201c1132bba4e74222830302265774352939d0806129481c936516ea212a201c6a53012014a089cdad273a044c20180a30539100e201813d02262f44856917511922044201939d022604f45e890ad0fd60f142228c292dc26c942ea949d14da040a3f5c403027a4e7408984a503c21294a628ad1273a111462282a11792477448490ad0fd67402201d39d022602d420180a3a5a2028a201c403053a04f49ce81130dea032c9ae9a95215a45d4e9085e508f62c9404940cb8dea04f43a69159273a044c22284a51b6249c48568785262a0ad43d08c0d1942736492293648b271754d9291b115a24d742c941138bfa1a92271d84d09c617a21f1c139343a6d12081c755273a28c42228bc906ea31444f28ded01fa5674a3697f50bca70540958103164a65340468fd10e9a470473280932b7a4d7409683e316e2044a1f1cb25126a2ed41a583e3392a0e94065804321f23552081c755298a2d4408141138506044a049c74d2382024c126474b992a3fa412587dc820718242da46c3a89a1b0a3a9c75302061d2a219cb750801192e69a9a950e19146e352805396ea42b223dca31160a04aa085c10b315218ec0f298b51b8a3f645d2821d25fa085432a847b115a5594029473b88c618b409542ebb9320cf4c4683e106e516ae45e80d381a616ac2f1812a8217451408541e383c60bac690873b0a362562115d399146204ac592837527821744085cce528ea11ea3b1d59d391234146c4908106ea51b40e685a5025600242829d55164a0df48fe8fb523da3534142876280176314095c45900822e442a142cb83ea207495647bb8c321532185d00d0fca4bd43a6808d17da45646cc8fd121121984970989d02a20fca315d5dd04d6050c05a450bb08a142c86898310a160722155c2ab2a5a35342628aed175a5b8431542eb83c61dec4098a4085570aac42a9845078a54b4175863512ea53148d891112a5a1d0c00d96e11ada11d404a42ebaa5a0c0c5da90b9298a46c4ade82ab1171132e2658fe090670d4c54a91f90a25110e13284428f171dace10878a8ba7121441c85d282370f2c02a41cba74a072c54a90fd06a626e408d88330e3601340f88fb103f22634175830b0c690baea8a89890f950c2e9d28e6506a626e454a811b106601347d890fd0e36072c6ac411b83960d4c4dc85a1152a43f41a9811883972a5487e835313722154e008c85005a441453c8fb115020134146871b11410dee15594d485b753145a895c90e9a45648d891e1056a0f64a0c803d108a0ecc3c682da9007147421185bb10050e6e1b6944c903762a432d8542809733f48fa820c8cb7012c32d41a3a7720b6a269c7730e95038e34192551b7a038c0f18cad0c3216d4c2284d339121294c2285e30841134e34192551b7a038c0f18cad0c3216d4840984490c7078c43145438152150c26993490ba6068c1e2881b12ea02347e894c523c26304530839b06025674544837b20ea00240e5942936310dee14684d32ff2174c5da837b14c2068c188811b00f257c48ca9c9520ba0c2c09c439b96e213641cd45438212150c2e984d308f65fe43b98bb506f629840ca959d05d64b444a09195038259d43dd42eb89a611ec54687710f266a545f845438152174c269934903460f1440d897517da42240468fd10e9a45641c08f990602403497a866128c262740dc83f39b320fe497a8fd104224864c4683f307b9206e6d685d289a711ec26989410c27147412144d388f62984bfc88bd09a6492423a850d0ee2184c418418383c634840c145d388f60d642e99349048622922e9c35914c2174c084847b0e66) (ReplayFast.packedGroup 6 0x2694b3a92350fba064c5e6826504461e8a39dc10d1eea6c348d890890b02028a231c04b07760d4c17e9675292a26949568b75098a07d46a682c9160a1e8c095895d179a099410646dba27a178c21a8475103a1f7436d92348bc744f42f184630e76030c095486b8f760eec4358619192a18d42c180b490d7012c1dd835310aa0bf443593d4854708b4a7c91e931120a8a3ddc1e323ba1eec2be86f321ea168c0f183bb06a62234086913d0096026c9ae905d0c826934c1a814d09c51eee2fe86f383c6214a025d39d03c646d41dd804b0de61eecca6905d227a128c29582d28f770d4cabe8f6534b21eea21dc35301e11bce93e81e3236a0eec1a9957d009652c437983532afa552461c854d085a04cc21d427386a64a8204dc09b1b79012ea7684fd00960eeccac804b04e641f418683bb06a6152ce1681e30b364f54e1c850d399248d405a913d08c610ccc268a153aaa1cea2cdc59b244909ce0259a3d07761a0c2a6826b1ec9152e0f191b48097106c93e407b86a66cc2141d175050518ee31d915c857714942fd82bb342a6a3403d804b1a49122e7be8a150cea10ca255cdb9095518ee6dc8b313a5a1fc489093d1138202c434a87112cf235e42ed40f39a9a0b2406d80f287770eec01d863b091645d42a5463b877613f4a524283850611ea2a5c48b0a7a457414dd05d38220a6a245c48b274912aeb3284ab3881122e2fe83bb9dda14f41dd81f31dda122ca52854b077614f4ace847d1a0a353431d92fd2fea1694eae98b5115a1ac4139448b9dda122c9d2814324aa078c696805b2a7a0114e16907d2622132a1ddc05b2a7a3bb429e83bb098a207491643bb89164e9477681e31a5a016ca9e804502864954ea283bb294a457482e853d2732116c31d940104d1152e776848b274a14f40f18d2d162a1864ea2876322b9122e331805ba2ba016cc96848b274a14f42a5905d0a0645d414184b28a9714f4a52850d245a152c220840a8917078c7768d2d00b6171458a81e3347a465429e9675294a62a41648b0501b61ba4245826880b74574776853d00b61acc9d2827b02165294e1684230079042e0f1810b20ba131417980f30a06734433d4423b89a48840f18d2d084648a213dc1e31a5a108c92a8b15153a14f4142818b01765292359c05b03c614f46969a3d232a0b24ace8d05160a11f411a8c8120ea0734460828d0d6619e202dc1e31dda14f4ea282c900b62c54582826904f64e948ca9675294a62a406d86e909170d6432d848a84f70b242208b2504f5016e0f193d88777078c6969c2d03160eec01e4503a78a631428143bb891a0cf41dd42ab9bda0b3410443d38862748413d8f9081a73e947dc80d302aa0f4a289cbcd1035034ead8907d385a062c01e84cb108a1c540aa8f89065668c41b041e383c6034c289835305561fa42fe8512855765341a98a9514fa0aa43e482ab0f020b04311451381a6078c1a985132bba2a5453e82a90f921e04160805b29a9144e06981e30a2623e4352835314fa0f0c64885ab1981144e0f180d30a2628042ad8053055602d22adda39325a156c1a986431076039416483c338a1144e0f18a7d21fa0f0c57883530a2615ac0d58b751279144e5ba81f480b7399453e8a9506a62dd44d2805b03aa4fa44de85131066110c3e9455b8ab642b2069c0d30cd6078a1e1c353040119ae9ce83530901034e1d481e383c6457445e80d30a79100e20185f89037100c40d463b880618ea2e9c4030ba5190e20186428e97100c2b840ab880602aa101c4030405048e20181229077100cb7046bb88061aea079c40301e502ee20180ba8b27100c3f04133880604ca3f9c4030fe517ce20194a88957100ce6c42a388063fc23f1c4030fc509ce20198d883e7100c13042f3880614123d9c4030f651e8e20190508f07100c3c145db880655a23e9c7d30bb604aa0f1d3a50bfa3bb49d28663080614f432194a52cea4e9206dc04d393a04aa001c4ed0005050e13581431629198e5ba953c8cb7100c1328bcd0cb50e6eb3a94a48537116c141812a886757942e6812a855703941a991d08fa70f5442694ad2179184e30983750fa636b4072809502266a5423a94d51ada192415547d38c260394e6a8c6d02261f4c4d2812b2cea2dd42198bc516fa0994262829b179a013402586c30736198a3e9c61301ca2dd41c644338bfa10ca309c613022604c401688bd15822fb484486a90b7a6132309c61300e236b43e982ab855649f23e9c61329aa136c20187d30c26535406d811303c62a543d19c1105e51f4e93e861383c6184a179c2f30fa607cc2a1976d04e60ab40958dfd054507ce3b981f30955078e08981e300e217ccc228a95176a36b456082ab298a53542c986350a52188cc844593aa1a1bd42c945f3880617cc08981e3152a20ec3a58c511bda34144f29c15057a04ac9e0866b022640e45ba83c28cd7100c4f282bd1a0a74c46f69c1518a226b4654864310810f0e4d68b7d10ba7574026824507391d2e5da85f30a521d2c2fe8b7500911d2e08985f3176a14a47328a950bfa2dd473445f383c620ec2f98d05158236b481c8b75080653148d8994d00e21d2c95886510c8607d22f9cc990dea36b456094c50e9a2d448d89159238226c42fe8c95153a0f84a2282b50be668841e1483b8806078c0388b750e1a17f469a86431075)) (q (ReplayFast.packedGroup 6 0x1d2a18dc6530be636b424488d9011a36643a69159298a478419187ed00560c6c9ba8475008a2dd4048803d051a0b2c3619c890576028c1ed42bb8be6044ce2e82d320ba053422d812b179a0aea1eddc892b3a17cc46c94c523c2011401e8035012202346cc9b511b5a12245f69089236207cc51889e51a9a04ac83a95bd126a0604a088d2914ba0f6a165db5126ea351442a829d292a0b2c82e884304b6116c83a812b0aa6060449a82128637194c2f988d9011a3664a628b51064600ac18d865b0cb20a740fa82c927320a0c09585133aaa102a32dc5f31b5a23643a69159014600ac1918653063614742f98bb5232a196c0cd837b2cea36b446c874d23824564a628b510dea056c4d289210ae624f42f9811300565114ace814905920b946aa80230256036c37482651035066e2f98bb5050a325405d819a863717cc24488d9011a3664a6291e115a22aa419d8a8913520c6c6ec4573856a15ca32dc5f30912351442a82fd03ea0a7419d967505924f54a4a89a5160a04ac06d86e931524ab432d85428d770a740fa84fd22ea0a6ca4a474b8bfa2152361c37b16ea2152329c38b352a17cc191838b00562b043a6935d176a36b432988030d86044cd0c438b8be6184c42948038c2633b2191c5f300560c8c28e880307161d2cc2286bb2b3a12942f98bb50ec61044325474b8be60c8c401851d071600ac3a586bbab3a17cc012474b8be6147425296750e9600ac5da82850bfa02ec69a41a3867a068a191c02b0be6194c3f88322814717cce1243238c2636f2329c613111900ae01586530b3a17cc4548bed211202347e88d99298a47843f289fd1a1a0c8ce4686c3236a52c422486a906160544d8a833301450c8e2ce85f3115253148d88ad10fca27f468688590d8646d489883228ca717cc32984f2805700ac36186bb2369000e19d85f31b5a1bd46ba94c523622d448f0874d292216e45c49901007a0b6c496825102fa000c7ee46bb9a1a27f42f986530b3a0cec2a686f51aea02346cc939d2afa1aec1469c8d385a53b482e83d308620e3449a82ab36a241d41b980108d7734344fe85f30ca6167419d8dad0dea35d4a6291b110b20c8e16d9054867717cc37a8d75011a36643a691c1298a46c48f08ad115122aa419d832315611b0e30985f284c72f3413186c28a275254019c50d25590cce19989a087b74ea4dac83db0799000e920814106551b0e00186c28c5718ac2524483a6ca120c856402b805649f2051c5f321c100ae2f986130dea00ac3f288a9298a02345f691b11b3242244fe8489236a4bd43549b2d0cba028a279c613236900ae2f98bb50c2646549ce8dad158259d4a628bed23c24224ad089fd2afa46d4a7688030b3a2dd41c69c110bfa26947b28d9d005615340ad84f3321a16f401980db0dd2144c0954033998a00cc4268ef50d7607aa279d0750cba53d4c4e933505da00f4146860500f213cc59c415b8be62b045f690891b5a35240468d99298a2d4424489f50aaa30b498e989d06e64724d06815502b500ae2f98ac117da42246d68d49011a36643a691c1298a46c424486f50056171419d9b012702248449686d28e970d742dd8f8c87170e2c2da443b966249c42bc812a80f740a42a145f38be601ec2f9810d08761d2c3d183bb03c621ac27e84bb0f766a541dd804b0e9602545be913d09564174341935d0c8269342458bc48f770eec02587bb0e9610ec2f9810d25ea21ac27e87a303c612ecea08d51056a2c14164812b16621a0c9ae91ad0bc62eb46b68265179a036c2fd921119e24cd45569355171a0ecc60697608bf74bd4ea08d51021a65341469c8d0bf6118c87c98ad0e0521ae1dd87a303c612ec3a59a95077610ec435804a8be710ec3a583bb00960d4c42a84fd292a0a0c179da9503e910ee2fe874a88c72d448d882a5076634a23a5c3bb0f4639943dd81e309761d2c231843b08723544aea82f329aa44f42f981d505a6122c82e847538b917ce1dd913d009643f43d19d2105065de2179c7bb1aa257541dd87a305e6012a21dc353087621523a5c3bb0f461eec0258353355a205405e8449021a10b41de874b13e1118e3dd846325ea09043dd84630776012c3d185f3098641f418a85ad0e76723401a82230626354239dc7bb08c604344d2873b056a354404e835b00c26124076817d24424564a0c83128e771e8c02582230775130e2f9830d0f76118c5ba810d03c60eec02587a3097659d42619c8d006a088c6a895d5013a183418d832b397a0bcc0ea8b05059204ac49a90210e764612179c42d096a2bf417991ec8447511421680bb1aa9130e3dd8b750f46012c4d29c39325a130c0ea89bd38ba2c14164812b01b609945e68223288a354490895d5266a22b487c8afd0bb517ce5ba83bb00961e8c2f995bd2cea0a8c216863c8be70eec02587bb08c62dd497a810d0f4659d4151842d098617cc6a895d5013a1834ca284b506364c222f9c5f31249130e3d187bb077610b44d284c31dc10a8e0ea8d3505467172261c42d098501ee3dd809890d76a742f1893c8f471eec1dd87a3329a1f24435823907760d4cc94486b8bfa1e8e3dd804b07761e8c4358619016a1b6c31a486b87760d4c3dd87a310d64a449ea807b10aa2a740c5829d292a44f482e84a309160b2a3d1c7bb0096118c30c8b75192a10d41648b050256) (ReplayFast.packedGroup 5 0x5314568808d1b322aa43a691c122b22554caa91f10c9a49d412e9b010a7660b40759a89296a29741a2952506865184195471b8ef640443b9871b382201ec620463b8fe618ea26dc56309b6188c2fe8635274a0d4c42a86190afa29f40e547aba32a0e943d54623b29a2ed43099195074a188c26d87ab8f561dcc38d90590f3607f441586e90416033466287db0fc61cac1dc479b8ee662943cd47838f06020a071c0e30a851cce399877b0ee61f2c38d87b30f3614cc3cc94cd04a63f22079c01b0e3603ca0edc01b20ba076a3e1c7330ef60d4c3e184b50792202a3cdc79b0c35076e0ed800d0e361dcc292802b09a657d43b04343a8ba70741a19b59291a4cc41f1407380e614f23cdc79b0ec1150e77685bb1a691d6e3ad876b0a85202e3b9880b0e46150a12dc11322b91feeaee87fb22b9064e0a681930406096a135c70d04d60752015c02b0ea51e2e015878a843700ac10d44d38056134a071c02b01c501ae015806a8ac700ac2b142038056080a00dc02b003520ae015882a824700ac091473380561cca1c1c02b070514ce0158532902700ac409480b8056202a3fdc02b0ff51fce01587f28fc700ac3f147db80561f6a3e5c02b0f951c8e01587228f8700ac3e147b380561eca121c02b0485060e01581828f5700ac3d541db8056076a3cdc02b0f35218e01588628f2700ac3c9478380561e0a3bdc02b0ef51dce01587728ed700ac3b5475b80561d6a38dc02b0e350f2e01583ca8e5700ac395420b8056082a30dc02b0c351c4e01583530e260bf22e9c02b0e661dec5da8a7d0ba5046e015811b29a917ce2f99a950536200a385c02b22ea1c6c82e870b0156257417190bd0c66033466a882283a700ac00d80828ba742642e940838106074c095429ba2ea0a6a2f9c6131f1900ae01585f306461f94454808d17da36647e8908909120e2c97a84490d520544d8a865305d672341f9833285d717cc2448653008a1bd4454808d1fa24bd4a608d990fca2fb484486a902a253148d88449362a0bac83a85bd0c321d348e08b510c06197416d823b0b86070c27e91ad0b72142c2e58483075612920e1c603362a17cc24486f5038611acd4c9919087a3f743da95f90696058c85a80d28387070c31586930b76755423d870c871717cc015838b09fa17f4d4a88030c260a0a301d3450c061ed2329c5f305c1120e2dd848289f713ec65641c383866112141c57d05063e32285c50b0be5002e592800a864717cc01583230ca6147446c94c50e9a02345a891b1238236646d68489063665349ae9a9513620cec0019c8d006a1aec2fe874b17020ad40d18d288e9717cca9846bb8d76))) (q (q (ReplayFast.packedGroup 4 0x2b04a6291e10c322a2414684fd0d3645d414d8d0529291a6e34d857b20ba210c0a6845b04c7098c09545f389fa17ca1e5c3cb36091dee518877b2b3a72246c489e502564bf42d2907509425754c5a85db1231136e26d927d273a090c2a685bb1eca0e0c20d424389b641544fe8d0d273a49f42dd8f65048607ccabe8353226a14f403982330a765314046838d15a247846cc9675134a2a24a768d9d051a074c3c18cc520820e8a2ddc4db0bfa49f23c1cb352a3a1e0a26dc4db04b61a942dd80b50976147412145bb822605840f9c6190485136e26d81f30b7618ec3c985d30e66048c3e145d390c63bb23c9c63b0f263bb43c585d28f272a543b983830f26204c0c1875b182116ee5da8613091246544298ac10b76198cd4e837b01c60c2c42a46639582184c4298489176a2dd43318863288a150c185967505fa1c6ce2e466383aa0e0cb3a8b7c83e7136c3b981f30cc618d49d2837b0236215453e861910a5198e0f982430cc60e6c1a9812332210e6e77680f30735198e331871306a615ac30c81ba8e2715ac1a986190e260bf42c983cb003602b20f9c61310a607cc31a837b064107ce6d6813d298a47842dd8613176a46543b98b7503e61eacb3a90e88f57184c5da80f30f5507ce0ea84350c3259d40fa8b7d03e6006c6a6453b8452) (ReplayFast.packedGroup 3 0x1deca22854306160bf22d5c5f309b616ac0898161016a1fec1d845ab8b56214c2d983cb06a61d8c77643cbb2220f2c2c845b38b664b442d9959d15821d348e094c523c216ace64803d051a002c23a850d089a74740ea843504d62f141f586f880172ed4e44800b0ec628c41699c5d1132098a2d9cac1011a3f44c888e6103b616cc23a897922ea104407e8193160200ca2d9c5b30fb917ce2b184db0be6096c08987208be717cc2f187730db62c523b9c7730c3200ec8ba8bf9227a28d44f2847b144100ee30c803b06a60bca2f1c5ab1a5a6a542f18cec8be732643098ac10be66a5434d8d9509f610d418595048d37)) (q (ReplayFast.packedGroup 2 0x11d41c69175082203f4580957d0806086c2868d9c8ac7136c2f9939d04e614f42b1854d329a2ed430984f315820e9430c94c5352a55f48d691e1071a13f46ce8a8922ea53b4146870b0f0641022f9c4db0be616ac035825b02261fec25d406b80d6174c035843b0c2636b4bf88ac12ce2214c0468d9910c6) (ReplayFast.packedGroup 0 0x26dc4db0be64e7482a82730a7a13cc560808d1fa2158c7b281db29da)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem okPos : (runProg 6 (evenMask 217) (sPos,get4 sPos 0) pPos).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b

theorem readAllFits {f : Nat → Bool} {s : Store4} {a : List (Nat × Nat)}
    (valid : Good4 f s) (ok : fits4 s a = true) {d : Nat}
    (hd : Sat f (mkLits 64 d)) : ∀ i, Sat f (mkLits 64 ((a.getD i (0,d)).2)) := by
  induction a with
  | nil => intro i; exact hd
  | cons p tl ih =>
    rcases p with ⟨j,w⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    intro i
    cases i with
    | zero =>
      change Sat f (mkLits 64 w)
      rw [← ok.1]
      exact valid j
    | succ i => exact ih ok.2 i

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  intro h12 h20 h28 h36 h42 h44 h56 h59 h63 h64 h76 h95 h114 h123 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have sharedGood : Claims4 f sShared := ⟨⟨⟨⟨⟨⟨(R Z4122 u42 42),Z2678,Z459,Z459⟩,⟨(R u127 (R (R Z3263 u95 95) u123 123) 127),(R Z4115 u42 42),Z459,Z459⟩,⟨(R u21 (R u1 Z836 1) 21),(R u85 (R u65 Z875 65) 85),Z459,Z459⟩,Z459⟩,⟨⟨(R Z4146 u114 114),(R u65 Z450 65),Z459,Z459⟩,⟨Z2166,Z2051,Z459,Z459⟩,⟨(R u101 Z1938 101),Z2169,Z459,Z459⟩,Z459⟩,⟨⟨Z3323,(R u57 Z2926 57),Z459,Z459⟩,⟨Z3652,Z3985,Z459,Z459⟩,⟨Z3997,(R Z4001 u114 114),Z459,Z459⟩,Z459⟩,⟨⟨Z1536,(R Z1391 u123 123),Z459,Z459⟩,⟨(R u101 Z1933 101),(R Z4155 u56 56),Z459,Z459⟩,⟨(R (R Z1445 u76 76) u84 84),Z346,Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨Z4138,(R u127 (R u121 Z3144 121) 127),Z459,Z459⟩,⟨Z1537,(R u121 Z2979 121),Z459,Z459⟩,⟨(R (R Z1390 u95 95) u123 123),Z3816,Z459,Z459⟩,Z459⟩,⟨⟨(R u1 Z104 1),Z2205,Z459,Z459⟩,⟨(R u12 Z519 12),(R u57 Z1245 57),Z459,Z459⟩,⟨Z3525,(R u57 Z2915 57),Z459,Z459⟩,Z459⟩,⟨⟨Z3665,Z293,Z459,Z459⟩,⟨Z3670,Z551,Z459,Z459⟩,⟨(R Z3996 u42 42),(R u20 Z945 20),Z459,Z459⟩,Z459⟩,⟨⟨(R Z1233 u84 84),(R Z4071 u114 114),Z459,Z459⟩,⟨Z3522,(R u37 (R u21 Z2716 21) 37),Z459,Z459⟩,⟨Z1218,(R (R Z3103 u123 123) u128 128),Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨Z1235,Z3998,Z459,Z459⟩,⟨(R u85 Z1112 85),Z3780,Z459,Z459⟩,⟨Z3501,(R (R u36 Z1839 36) u44 44),Z459,Z459⟩,Z459⟩,⟨⟨(R u127 Z2428 127),Z429,Z459,Z459⟩,⟨Z3098,Z3864,Z459,Z459⟩,⟨(R Z2219 u123 123),(R Z4119 u42 42),Z459,Z459⟩,Z459⟩,⟨⟨Z2770,Z1543,Z459,Z459⟩,⟨(R u65 Z31 65),(R (R Z1392 u95 95) u123 123),Z459,Z459⟩,⟨Z4044,(R u20 Z894 20),Z459,Z459⟩,Z459⟩,⟨⟨Z2201,(R Z3179 u64 64),Z459,Z459⟩,⟨Z3899,Z2395,Z459,Z459⟩,⟨Z2567,Z4148,Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨(R u57 Z2916 57),Z4151,Z459,Z459⟩,⟨Z2375,(R Z4009 u56 56),Z459,Z459⟩,⟨Z4035,Z3879,Z459,Z459⟩,Z459⟩,⟨⟨(R u101 Z1935 101),(R Z985 u84 84),Z459,Z459⟩,⟨(R u57 Z2947 57),Z4136,Z459,Z459⟩,⟨(R u101 Z1889 101),(R u12 Z522 12),Z459,Z459⟩,Z459⟩,⟨⟨Z3331,Z1808,Z459,Z459⟩,⟨(R Z1180 u95 95),(R u65 Z23 65),Z459,Z459⟩,⟨(R Z4046 u56 56),(R u101 Z1934 101),Z459,Z459⟩,Z459⟩,⟨⟨Z3948,(R Z2482 u128 128),Z459,Z459⟩,⟨Z1811,(R u121 Z1271 121),Z459,Z459⟩,⟨(R u57 Z2080 57),Z2053,Z459,Z459⟩,Z459⟩⟩⟩,⟨⟨⟨⟨(R u121 Z2100 121),(R u57 Z2917 57),Z459,Z459⟩,⟨(R Z2615 u59 59),Z4041,Z459,Z459⟩,⟨Z4074,(R Z3210 u128 128),Z459,Z459⟩,Z459⟩,⟨⟨(R Z4082 u42 42),Z1341,Z459,Z459⟩,⟨Z2374,(R u127 Z2427 127),Z459,Z459⟩,⟨(R (R Z1366 u28 28) u59 59),(R Z3205 u128 128),Z459,Z459⟩,Z459⟩,⟨⟨(R (R Z1441 u76 76) u84 84),(R u12 Z518 12),Z459,Z459⟩,⟨Z3964,(R u101 Z1996 101),Z459,Z459⟩,⟨(R u127 Z2424 127),Z4012,Z459,Z459⟩,Z459⟩,⟨⟨(R Z4088 u114 114),Z505,Z459,Z459⟩,⟨(R Z1312 u28 28),Z1546,Z459,Z459⟩,⟨(R u121 Z2106 121),(R u85 (R u65 Z873 65) 85),Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨(R (R Z1761 u100 100) u114 114),(R u57 Z3111 57),Z459,Z459⟩,⟨(R Z3950 u42 42),Z3784,Z459,Z459⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z3318,Z459,Z459⟩,Z459⟩,⟨⟨(R u85 Z1106 85),Z503,Z459,Z459⟩,⟨(R Z4075 u56 56),(R u37 (R u21 Z2720 21) 37),Z459,Z459⟩,⟨Z3861,(R (R u127 (R (R Z3262 u95 95) u123 123) 127) u128 128),Z459,Z459⟩,Z459⟩,⟨⟨(R u57 Z3112 57),Z2181,Z459,Z459⟩,⟨Z3105,(R u20 Z944 20),Z459,Z459⟩,⟨Z2046,(R u36 Z2655 36),Z459,Z459⟩,Z459⟩,⟨⟨Z2345,Z3341,Z459,Z459⟩,⟨(R u101 Z1936 101),(R u121 Z2944 121),Z459,Z459⟩,⟨(R u57 Z2490 57),Z3661,Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨(R u65 Z449 65),Z3325,Z459,Z459⟩,⟨(R u36 Z1774 36),Z4158,Z459,Z459⟩,⟨(R u101 (R u85 Z2742 85) 101),(R u65 Z69 65),Z459,Z459⟩,Z459⟩,⟨⟨Z3830,Z3823,Z459,Z459⟩,⟨Z2753,Z3619,Z459,Z459⟩,⟨(R u21 Z1078 21),(R Z2060 u100 100),Z459,Z459⟩,Z459⟩,⟨⟨(R Z4042 u114 114),Z3658,Z459,Z459⟩,⟨(R u20 Z946 20),Z3858,Z459,Z459⟩,⟨Z4126,Z1529,Z459,Z459⟩,Z459⟩,⟨⟨(R u57 Z2076 57),Z4093,Z459,Z459⟩,⟨Z459,Z3327,Z459,Z459⟩,⟨(R Z560 u76 76),(R Z2907 u128 128),Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨(R u127 Z2416 127),Z528,Z459,Z459⟩,⟨(R u65 Z32 65),Z3432,Z459,Z459⟩,⟨Z1544,(R u37 (R u21 Z2719 21) 37),Z459,Z459⟩,Z459⟩,⟨⟨(R u20 Z896 20),(R u12 Z473 12),Z459,Z459⟩,⟨Z4047,(R u36 (R u20 Z2657 20) 36),Z459,Z459⟩,⟨(R u37 Z1959 37),Z3941,Z459,Z459⟩,Z459⟩,⟨⟨Z954,(R u57 Z2953 57),Z459,Z459⟩,⟨Z2387,Z3791,Z459,Z459⟩,⟨(R Z4095 u56 56),(R u57 Z2925 57),Z459,Z459⟩,Z459⟩,⟨⟨Z3979,(R Z3977 u56 56),Z459,Z459⟩,⟨(R u101 Z1998 101),Z1957,Z459,Z459⟩,⟨(R Z1577 u63 63),Z3756,Z459,Z459⟩,Z459⟩⟩⟩,⟨⟨⟨⟨Z3783,(R u1 Z102 1),Z459,Z459⟩,⟨Z2626,Z3951,Z459,Z459⟩,⟨Z1765,(R u101 Z2304 101),Z459,Z459⟩,Z459⟩,⟨⟨(R (R Z2195 u44 44) u59 59),(R u121 Z2973 121),Z459,Z459⟩,⟨Z3915,Z1427,Z459,Z459⟩,⟨Z2343,(R u12 Z471 12),Z459,Z459⟩,Z459⟩,⟨⟨Z2417,(R (R Z1654 u95 95) u128 128),Z459,Z459⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z3970 u42 42),Z459,Z459⟩,⟨Z4073,(R Z2222 u123 123),Z459,Z459⟩,Z459⟩,⟨⟨(R u36 Z1728 36),(R u37 (R u1 Z1666 1) 37),Z459,Z459⟩,⟨Z2647,Z4063,Z459,Z459⟩,⟨Z2203,Z2156,Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨Z2426,(R u37 Z2291 37),Z459,Z459⟩,⟨Z4100,(R u37 Z1913 37),Z459,Z459⟩,⟨Z512,(R u21 (R u1 Z847 1) 21),Z459,Z459⟩,Z459⟩,⟨⟨(R (R Z2191 u44 44) u59 59),(R u36 Z2022 36),Z459,Z459⟩,⟨Z3868,Z4130,Z459,Z459⟩,⟨Z4000,(R u127 (R u121 Z3132 121) 127),Z459,Z459⟩,Z459⟩,⟨⟨(R u101 Z1891 101),Z2627,Z459,Z459⟩,⟨Z3862,(R u85 Z1062 85),Z459,Z459⟩,⟨Z1518,(R Z2910 u128 128),Z459,Z459⟩,Z459⟩,⟨⟨(R u36 (R u20 Z2667 20) 36),(R Z2619 u59 59),Z459,Z459⟩,⟨(R u21 Z1077 21),Z2373,Z459,Z459⟩,⟨(R u65 Z21 65),(R u37 Z1961 37),Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨(R Z3181 u64 64),(R u20 Z1199 20),Z459,Z459⟩,⟨Z3986,Z3433,Z459,Z459⟩,⟨Z531,Z2325,Z459,Z459⟩,Z459⟩,⟨⟨(R Z1309 u28 28),Z3608,Z459,Z459⟩,⟨(R u101 Z1941 101),(R u65 Z70 65),Z459,Z459⟩,⟨(R Z669 u69 69),Z3524,Z459,Z459⟩,Z459⟩,⟨⟨Z982,Z1791,Z459,Z459⟩,⟨(R u65 Z67 65),Z2795,Z459,Z459⟩,⟨(R u101 Z1898 101),(R u85 (R u65 Z868 65) 85),Z459,Z459⟩,Z459⟩,⟨⟨Z903,(R Z3907 u42 42),Z459,Z459⟩,⟨Z1606,(R u101 Z1939 101),Z459,Z459⟩,⟨Z1559,Z3762,Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨(R u85 Z1107 85),(R Z3208 u128 128),Z459,Z459⟩,⟨(R Z4141 u114 114),(R Z4061 u56 56),Z459,Z459⟩,⟨Z2793,(R u36 Z1724 36),Z459,Z459⟩,Z459⟩,⟨⟨Z648,Z3859,Z459,Z459⟩,⟨Z1511,(R u121 Z2940 121),Z459,Z459⟩,⟨Z3968,(R Z2802 u114 114),Z459,Z459⟩,Z459⟩,⟨⟨Z4014,Z3545,Z459,Z459⟩,⟨Z4066,(R (R u36 (R Z1842 u4 4) 36) u44 44),Z459,Z459⟩,⟨Z1756,Z4128,Z459,Z459⟩,Z459⟩,⟨⟨Z2052,(R Z4002 u114 114),Z459,Z459⟩,⟨(R Z1496 u95 95),Z926,Z459,Z459⟩,⟨Z4036,Z491,Z459,Z459⟩,Z459⟩⟩⟩,⟨⟨⟨⟨(R (R Z1365 u28 28) u59 59),Z3905,Z459,Z459⟩,⟨(R u127 Z2425 127),(R u121 Z2931 121),Z459,Z459⟩,⟨(R Z1737 u42 42),(R (R (R Z2696 u84 84) u100 100) u114 114),Z459,Z459⟩,Z459⟩,⟨⟨(R u85 Z1066 85),Z3509,Z459,Z459⟩,⟨(R (R u20 (R Z1013 u4 4) 20) u28 28),(R u20 Z990 20),Z459,Z459⟩,⟨(R u101 Z1890 101),(R u101 (R u85 Z2745 85) 101),Z459,Z459⟩,Z459⟩,⟨⟨Z1223,Z1545,Z459,Z459⟩,⟨(R u65 Z25 65),(R u101 (R u65 Z1704 65) 101),Z459,Z459⟩,⟨Z3971,(R Z3957 u56 56),Z459,Z459⟩,Z459⟩,⟨⟨(R Z2217 u123 123),Z4076,Z459,Z459⟩,⟨Z2369,(R u85 (R Z1075 u69 69) 85),Z459,Z459⟩,⟨Z740,Z1785,Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨(R (R Z1363 u28 28) u59 59),(R u85 Z1167 85),Z459,Z459⟩,⟨(R Z3995 u42 42),Z4037,Z459,Z459⟩,⟨Z3942,Z3952,Z459,Z459⟩,Z459⟩,⟨⟨(R u57 Z2918 57),(R Z2616 u59 59),Z459,Z459⟩,⟨Z556,(R u85 Z1060 85),Z459,Z459⟩,⟨Z3991,Z2214,Z459,Z459⟩,Z459⟩,⟨⟨(R u37 Z1911 37),Z2167,Z459,Z459⟩,⟨Z3863,Z3987,Z459,Z459⟩,⟨(R (R u127 (R (R Z3260 u95 95) u123 123) 127) u128 128),(R u121 Z2976 121),Z459,Z459⟩,Z459⟩,⟨⟨(R u85 Z1168 85),Z4089,Z459,Z459⟩,⟨Z1527,Z3821,Z459,Z459⟩,⟨(R u85 Z1104 85),Z4157,Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨Z3639,(R u127 (R u121 Z3143 121) 127),Z459,Z459⟩,⟨Z1517,Z3972,Z459,Z459⟩,⟨Z3337,Z3578,Z459,Z459⟩,Z459⟩,⟨⟨Z2356,Z3988,Z459,Z459⟩,⟨(R u121 Z2093 121),(R u101 (R u65 Z1703 65) 101),Z459,Z459⟩,⟨(R u37 Z1960 37),Z1424,Z459,Z459⟩,Z459⟩,⟨⟨Z4050,(R u1 Z103 1),Z459,Z459⟩,⟨Z3954,Z2329,Z459,Z459⟩,⟨(R u127 Z2841 127),Z981,Z459,Z459⟩,Z459⟩,⟨⟨Z647,Z2565,Z459,Z459⟩,⟨(R u20 Z2656 20),(R Z1311 u28 28),Z459,Z459⟩,⟨Z1507,Z4062,Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨(R Z2537 u114 114),(R (R Z4116 u42 42) u114 114),Z459,Z459⟩,⟨(R (R Z1628 u28 28) u64 64),(R u37 Z1906 37),Z459,Z459⟩,⟨Z2794,Z2562,Z459,Z459⟩,Z459⟩,⟨⟨Z1337,Z2488,Z459,Z459⟩,⟨Z554,Z2430,Z459,Z459⟩,⟨Z3436,(R (R (R Z2697 u84 84) u100 100) u114 114),Z459,Z459⟩,Z459⟩,⟨⟨(R (R Z2274 u76 76) u100 100),Z1338,Z459,Z459⟩,⟨(R Z4142 u114 114),(R u21 Z1130 21),Z459,Z459⟩,⟨Z3668,(R Z4057 u114 114),Z459,Z459⟩,Z459⟩,⟨Z2361,Z4084,Z2412,(R u85 Z1109 85)⟩⟩⟩⟩,Z459,⟨⟨⟨⟨⟨(R Z4096 u56 56),(R u12 Z462 12),Z459,Z459⟩,⟨Z455,(R u121 Z2102 121),Z459,Z459⟩,⟨(R Z4145 u114 114),(R (R Z3099 u123 123) u128 128),Z459,Z459⟩,Z459⟩,⟨⟨(R u65 Z130 65),Z1339,Z459,Z459⟩,⟨Z3965,Z495,Z459,Z459⟩,⟨Z2639,Z3512,Z459,Z459⟩,Z459⟩,⟨⟨Z502,Z4056,Z459,Z459⟩,⟨(R Z4054 u42 42),Z980,Z459,Z459⟩,⟨(R u20 Z898 20),(R Z3180 u64 64),Z459,Z459⟩,Z459⟩,⟨⟨(R Z3207 u128 128),(R (R Z1389 u95 95) u123 123),Z459,Z459⟩,⟨Z1335,(R (R u127 (R Z3258 u123 123) 127) u128 128),Z459,Z459⟩,⟨Z3401,Z2064,Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨Z3961,Z3610,Z459,Z459⟩,⟨(R (R u57 Z2929 57) u59 59),Z4069,Z459,Z459⟩,⟨(R u21 Z1144 21),(R Z1814 u100 100),Z459,Z459⟩,Z459⟩,⟨⟨(R u127 Z2849 127),Z3860,Z459,Z459⟩,⟨(R (R Z2830 u56 56) u63 63),Z1712,Z459,Z459⟩,⟨Z3508,(R u85 Z1156 85),Z459,Z459⟩,Z459⟩,⟨⟨Z4077,Z1550,Z459,Z459⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 Z2955 57),Z459,Z459⟩,⟨(R u65 Z128 65),Z2409,Z459,Z459⟩,Z459⟩,⟨⟨(R Z4129 u56 56),(R u85 Z1490 85),Z459,Z459⟩,⟨Z3052,Z4060,Z459,Z459⟩,⟨(R u65 Z71 65),Z2891,Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨Z4152,(R u121 Z2933 121),Z459,Z459⟩,⟨Z1538,Z3635,Z459,Z459⟩,⟨(R (R u20 (R Z1015 u4 4) 20) u28 28),Z3568,Z459,Z459⟩,Z459⟩,⟨⟨(R Z1234 u84 84),Z2168,Z459,Z459⟩,⟨(R (R Z3101 u123 123) u128 128),Z3824,Z459,Z459⟩,⟨Z4134,(R (R Z4144 u56 56) u114 114),Z459,Z459⟩,Z459⟩,⟨⟨Z1542,Z1336,Z459,Z459⟩,⟨Z2164,Z4165,Z459,Z459⟩,⟨Z3572,(R Z559 u76 76),Z459,Z459⟩,Z459⟩,⟨⟨(R (R (R Z3073 u44 44) u59 59) u64 64),(R u85 Z1171 85),Z459,Z459⟩,⟨Z645,(R u121 Z2942 121),Z459,Z459⟩,⟨Z2649,(R (R Z1762 u100 100) u114 114),Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨Z1222,Z2630,Z459,Z459⟩,⟨(R u101 Z2000 101),(R (R u20 (R Z1014 u4 4) 20) u28 28),Z459,Z459⟩,⟨(R u65 Z68 65),(R (R Z1444 u76 76) u84 84),Z459,Z459⟩,Z459⟩,⟨⟨(R Z2776 u56 56),(R u65 Z129 65),Z459,Z459⟩,⟨(R Z1815 u100 100),Z4070,Z459,Z459⟩,⟨(R u36 Z2029 36),(R u127 Z2420 127),Z459,Z459⟩,Z459⟩,⟨⟨Z1433,(R u20 Z897 20),Z459,Z459⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u57 Z2948 57),Z459,Z459⟩,⟨(R u36 (R u20 Z2663 20) 36),(R u85 Z1478 85),Z459,Z459⟩,Z459⟩,⟨⟨Z4090,Z1217,Z459,Z459⟩,⟨Z1328,Z3319,Z459,Z459⟩,⟨(R u20 Z1193 20),(R u101 Z1985 101),Z459,Z459⟩,Z459⟩⟩⟩,⟨⟨⟨⟨Z3663,Z4098,Z459,Z459⟩,⟨(R Z3953 u114 114),(R u21 Z1131 21),Z459,Z459⟩,⟨Z2366,(R (R (R Z3074 u28 28) u59 59) u64 64),Z459,Z459⟩,Z459⟩,⟨⟨Z3966,(R (R u1 Z18 1) u5 5),Z459,Z459⟩,⟨Z3564,Z557,Z459,Z459⟩,⟨Z4058,(R u101 Z1895 101),Z459,Z459⟩,Z459⟩,⟨⟨(R Z1310 u28 28),Z936,Z459,Z459⟩,⟨(R u121 Z1265 121),Z558,Z459,Z459⟩,⟨Z2413,(R Z2906 u128 128),Z459,Z459⟩,Z459⟩,⟨⟨Z962,Z1532,Z459,Z459⟩,⟨Z956,(R Z2221 u123 123),Z459,Z459⟩,⟨Z2382,Z3519,Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨Z2389,Z1548,Z459,Z459⟩,⟨(R u65 Z26 65),(R u127 Z2411 127),Z459,Z459⟩,⟨Z492,Z550,Z459,Z459⟩,Z459⟩,⟨⟨Z1288,(R u21 (R Z1059 u5 5) 21),Z459,Z459⟩,⟨(R Z4125 u114 114),(R u101 (R u85 Z2736 85) 101),Z459,Z459⟩,⟨(R u37 Z1969 37),(R u36 Z1773 36),Z459,Z459⟩,Z459⟩,⟨⟨(R Z1314 u28 28),(R Z3182 u64 64),Z459,Z459⟩,⟨(R u101 Z1894 101),(R (R u36 (R Z1844 u4 4) 36) u44 44),Z459,Z459⟩,⟨(R u1 Z408 1),(R u57 Z2950 57),Z459,Z459⟩,Z459⟩,⟨⟨Z555,(R u121 Z1268 121),Z459,Z459⟩,⟨Z3328,Z3656,Z459,Z459⟩,⟨(R (R (R Z3076 u28 28) u44 44) u59 59),(R u127 Z2418 127),Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨Z2889,(R u127 Z2414 127),Z459,Z459⟩,⟨Z1541,(R u121 Z3138 121),Z459,Z459⟩,⟨(R u85 Z1069 85),(R (R (R (R Z3075 u28 28) u44 44) u59 59) u64 64),Z459,Z459⟩,Z459⟩,⟨⟨Z2371,(R u121 Z2982 121),Z459,Z459⟩,⟨Z3792,(R u101 (R u65 Z1698 65) 101),Z459,Z459⟩,⟨(R Z3184 u64 64),Z3974,Z459,Z459⟩,Z459⟩,⟨⟨(R u36 Z2016 36),Z3577,Z459,Z459⟩,⟨(R u121 Z1277 121),Z504,Z459,Z459⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z2271 u76 76) u100 100),Z459,Z459⟩,Z459⟩,⟨⟨(R u85 Z1108 85),(R u20 Z899 20),Z459,Z459⟩,⟨(R u121 Z2941 121),(R Z4010 u56 56),Z459,Z459⟩,⟨Z4086,Z3716,Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨(R u37 (R u1 Z1677 1) 37),Z343,Z459,Z459⟩,⟨(R Z2618 u59 59),Z4083,Z459,Z459⟩,⟨(R u21 Z1133 21),(R u65 Z126 65),Z459,Z459⟩,Z459⟩,⟨⟨(R u57 Z2951 57),(R u20 Z943 20),Z459,Z459⟩,⟨(R u57 Z1251 57),Z2367,Z459,Z459⟩,⟨(R (R u36 (R Z1843 u4 4) 36) u44 44),(R Z4117 u42 42),Z459,Z459⟩,Z459⟩,⟨⟨(R u57 Z1239 57),Z2617,Z459,Z459⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z4133 u114 114),Z459,Z459⟩,⟨Z1182,Z3437,Z459,Z459⟩,Z459⟩,⟨⟨(R u20 Z2651 20),Z2362,Z459,Z459⟩,⟨Z2359,Z3786,Z459,Z459⟩,⟨Z3620,(R (R Z2193 u44 44) u59 59),Z459,Z459⟩,Z459⟩⟩⟩,⟨⟨⟨⟨(R u21 Z1057 21),Z3521,Z459,Z459⟩,⟨Z3579,Z2170,Z459,Z459⟩,⟨Z4055,(R Z4143 u114 114),Z459,Z459⟩,Z459⟩,⟨⟨(R u127 Z2850 127),(R u37 Z1972 37),Z459,Z459⟩,⟨(R (R u65 Z34 65) u69 69),(R u65 Z434 65),Z459,Z459⟩,⟨Z1128,Z4052,Z459,Z459⟩,Z459⟩,⟨⟨Z3570,Z2383,Z459,Z459⟩,⟨(R (R Z4120 u42 42) u56 56),(R Z4163 u56 56),Z459,Z459⟩,⟨(R u127 Z2837 127),(R u57 Z2923 57),Z459,Z459⟩,Z459⟩,⟨⟨Z4043,(R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44),Z459,Z459⟩,⟨(R u101 Z2320 101),(R u121 Z2934 121),Z459,Z459⟩,⟨Z1539,Z4048,Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨(R Z296 u69 69),(R u36 Z2650 36),Z459,Z459⟩,⟨(R Z642 u5 5),Z3515,Z459,Z459⟩,⟨Z4040,Z3193,Z459,Z459⟩,Z459⟩,⟨⟨(R u1 Z44 1),Z2435,Z459,Z459⟩,⟨Z3817,Z1643,Z459,Z459⟩,⟨Z3789,(R u101 Z1995 101),Z459,Z459⟩,Z459⟩,⟨⟨Z2563,(R u21 Z1052 21),Z459,Z459⟩,⟨Z3517,Z2250,Z459,Z459⟩,⟨(R Z983 u84 84),(R u57 Z1242 57),Z459,Z459⟩,Z459⟩,⟨⟨(R u127 Z2840 127),(R Z2408 u63 63),Z459,Z459⟩,⟨Z4034,Z3876,Z459,Z459⟩,⟨(R u57 Z2927 57),(R Z1206 u56 56),Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨Z3962,Z1551,Z459,Z459⟩,⟨Z2771,Z3820,Z459,Z459⟩,⟨Z3984,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z459,Z459⟩,Z459⟩,⟨⟨Z3835,(R Z3973 u114 114),Z459,Z459⟩,⟨Z2261,(R u1 Z45 1),Z459,Z459⟩,⟨Z1224,(R u57 Z2928 57),Z459,Z459⟩,Z459⟩,⟨⟨(R u101 (R u65 Z1692 65) 101),Z3992,Z459,Z459⟩,⟨Z3321,(R (R u20 Z1011 20) u28 28),Z459,Z459⟩,⟨(R Z4162 u56 56),(R u37 Z2278 37),Z459,Z459⟩,Z459⟩,⟨⟨Z3978,Z2560,Z459,Z459⟩,⟨Z3983,(R u85 Z1481 85),Z459,Z459⟩,⟨Z3775,Z3632,Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨Z3500,(R Z349 u69 69),Z459,Z459⟩,⟨Z3752,Z3653,Z459,Z459⟩,⟨Z4011,(R (R Z1446 u76 76) u84 84),Z459,Z459⟩,Z459⟩,⟨⟨Z2011,Z4131,Z459,Z459⟩,⟨Z1500,(R Z2641 u123 123),Z459,Z459⟩,⟨Z3563,(R Z670 u69 69),Z459,Z459⟩,Z459⟩,⟨⟨Z2368,(R u36 Z1770 36),Z459,Z459⟩,⟨(R u37 Z1910 37),Z883,Z459,Z459⟩,⟨Z4097,(R u21 Z1142 21),Z459,Z459⟩,Z459⟩,⟨⟨Z4007,Z1512,Z459,Z459⟩,⟨(R u21 Z1449 21),(R u20 Z2662 20),Z459,Z459⟩,⟨(R u65 Z27 65),(R (R Z932 u84 84) u114 114),Z459,Z459⟩,Z459⟩⟩⟩,⟨⟨⟨⟨Z2358,Z1547,Z459,Z459⟩,⟨Z4159,(R Z4081 u42 42),Z459,Z459⟩,⟨Z4051,(R u121 Z2096 121),Z459,Z459⟩,Z459⟩,⟨⟨(R Z776 u95 95),(R u12 Z521 12),Z459,Z459⟩,⟨Z2594,Z3447,Z459,Z459⟩,⟨Z2372,Z707,Z459,Z459⟩,Z459⟩,⟨⟨(R (R Z1364 u28 28) u59 59),(R u121 Z3137 121),Z459,Z459⟩,⟨(R u12 Z520 12),Z334,Z459,Z459⟩,⟨(R Z4121 u42 42),(R u37 (R Z1888 u5 5) 37),Z459,Z459⟩,Z459⟩,⟨⟨(R u101 Z1997 101),Z1326,Z459,Z459⟩,⟨Z532,Z1513,Z459,Z459⟩,⟨(R Z4039 u42 42),(R u21 (R u1 Z842 1) 21),Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨(R Z2911 u128 128),Z1659,Z459,Z459⟩,⟨Z1540,Z3721,Z459,Z459⟩,⟨(R u21 Z1083 21),Z2165,Z459,Z459⟩,Z459⟩,⟨⟨Z2255,(R u37 (R u21 Z2710 21) 37),Z459,Z459⟩,⟨(R Z3206 u128 128),(R Z4114 u42 42),Z459,Z459⟩,⟨(R u12 Z515 12),Z3439,Z459,Z459⟩,Z459⟩,⟨⟨Z1216,Z1533,Z459,Z459⟩,⟨(R Z4068 u42 42),Z3945,Z459,Z459⟩,⟨Z1340,Z3813,Z459,Z459⟩,Z459⟩,⟨⟨Z3322,Z2892,Z459,Z459⟩,⟨Z1421,Z1519,Z459,Z459⟩,⟨(R (R Z2194 u44 44) u59 59),Z2855,Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨Z2252,(R Z4137 u56 56),Z459,Z459⟩,⟨(R (R u127 (R (R Z3259 u95 95) u123 123) 127) u128 128),(R Z4087 u114 114),Z459,Z459⟩,⟨(R u121 Z2932 121),(R u101 Z1932 101),Z459,Z459⟩,Z459⟩,⟨⟨(R Z2646 u123 123),(R Z2220 u123 123),Z459,Z459⟩,⟨Z2806,Z4008,Z459,Z459⟩,⟨(R u121 Z2975 121),Z4072,Z459,Z459⟩,Z459⟩,⟨⟨(R u121 Z1274 121),(R u121 Z2939 121),Z459,Z459⟩,⟨(R u36 Z2661 36),Z1282,Z459,Z459⟩,⟨Z1530,Z2886,Z459,Z459⟩,Z459⟩,⟨⟨(R u12 Z516 12),Z4004,Z459,Z459⟩,⟨(R Z506 u76 76),(R Z2909 u128 128),Z459,Z459⟩,⟨Z3940,(R Z2642 u123 123),Z459,Z459⟩,Z459⟩⟩,⟨⟨⟨Z4124,(R Z2644 u123 123),Z459,Z459⟩,⟨(R u85 Z1111 85),Z3722,Z459,Z459⟩,⟨(R Z4150 u56 56),(R u21 (R u1 Z849 1) 21),Z459,Z459⟩,Z459⟩,⟨⟨(R u101 (R u85 Z2746 85) 101),(R u65 Z19 65),Z459,Z459⟩,⟨(R u65 Z127 65),Z3833,Z459,Z459⟩,⟨(R (R u121 Z2945 121) u123 123),Z2365,Z459,Z459⟩,Z459⟩,⟨⟨Z3776,(R u101 Z1937 101),Z459,Z459⟩,⟨Z2379,(R u21 Z1046 21),Z459,Z459⟩,⟨(R u65 Z118 65),Z4003,Z459,Z459⟩,Z459⟩,⟨(R Z1813 u100 100),(R u121 Z2978 121),(R (R Z3100 u123 123) u128 128),Z3874⟩⟩⟩⟩,Z459⟩
  have sharedFinal := (runProg_sound (st := (sShared, get4 sShared 0)) 7 217 (init4 sharedGood) ((init4 sharedGood) 0) pShared).1
  have defaultValid : Sat f (mkLits 64 16913170556) := (R Z4122 u42 42)
  have B := readAllFits sharedFinal commonOk defaultValid
  let occ := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h16 : occ 16
  · have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
    have u80 := (R u16 Z777 16)
    have good : Claims4 f sPos := ⟨⟨⟨⟨⟨⟨(B 2),(B 4),(B 5),(B 6)⟩,⟨(B 9),(B 10),(B 11),(B 12)⟩,⟨(B 13),(B 14),(B 15),(B 19)⟩,(B 20)⟩,⟨⟨(B 21),(B 23),(B 24),(B 25)⟩,⟨(B 27),(B 28),(B 29),(B 30)⟩,⟨(B 31),(B 32),(B 33),(B 35)⟩,(B 36)⟩,⟨⟨(B 38),(B 39),(B 41),(B 42)⟩,⟨(B 43),(B 45),(B 47),(B 48)⟩,⟨(B 49),(B 50),(B 51),(B 52)⟩,(B 53)⟩,⟨⟨(B 54),(B 55),(B 57),(B 613)⟩,⟨(B 58),(B 59),(B 60),(B 613)⟩,⟨(B 61),(B 62),(B 63),(B 613)⟩,⟨(B 64),(B 66),(B 613),(B 613)⟩⟩⟩,⟨⟨⟨(B 67),(B 68),(B 69),(B 70)⟩,⟨(B 71),(B 72),(B 73),(B 74)⟩,⟨(B 76),(B 77),(B 78),(B 79)⟩,(B 80)⟩,⟨⟨(B 81),(B 82),(B 83),(B 84)⟩,⟨(B 85),(B 87),(B 88),(B 90)⟩,⟨(B 91),(B 92),(B 93),(B 95)⟩,(B 96)⟩,⟨⟨(B 98),(B 99),(B 100),(B 101)⟩,⟨(B 102),(B 103),(B 104),(B 105)⟩,⟨(B 106),(B 107),(B 109),(B 110)⟩,(B 111)⟩,⟨⟨(B 112),(B 114),(B 115),(B 613)⟩,⟨(B 116),(B 117),(B 118),(B 613)⟩,⟨(B 119),(B 120),(B 121),(B 613)⟩,⟨(B 122),(B 123),(B 613),(B 613)⟩⟩⟩,⟨⟨⟨(B 124),(B 125),(B 126),(B 127)⟩,⟨(B 128),(B 129),(B 130),(B 131)⟩,⟨(B 132),(B 135),(B 136),(B 137)⟩,(B 138)⟩,⟨⟨(B 139),(B 140),(B 142),(B 146)⟩,⟨(B 148),(B 149),(B 150),(B 151)⟩,⟨(B 152),(B 153),(B 154),(B 155)⟩,(B 156)⟩,⟨⟨(B 157),(B 158),(B 159),(B 160)⟩,⟨(B 161),(B 162),(B 164),(B 166)⟩,⟨(B 167),(B 171),(B 174),(B 175)⟩,(B 176)⟩,⟨⟨(B 177),(B 178),(B 179),(B 613)⟩,⟨(B 180),(B 181),(B 182),(B 613)⟩,⟨(B 183),(B 184),(B 185),(B 613)⟩,⟨(B 186),(B 188),(B 613),(B 613)⟩⟩⟩,⟨⟨⟨(B 189),(B 190),(B 191),(B 613)⟩,⟨(B 192),(B 194),(B 195),(B 613)⟩,⟨(B 196),(B 198),(B 199),(B 613)⟩,⟨(B 200),(B 201),(B 202),(B 613)⟩⟩,⟨⟨(B 203),(B 204),(B 205),(B 613)⟩,⟨(B 206),(B 207),(B 208),(B 613)⟩,⟨(B 209),(B 210),(B 211),(B 613)⟩,⟨(B 212),(B 214),(B 215),(B 613)⟩⟩,⟨⟨(B 216),(B 217),(B 218),(B 613)⟩,⟨(B 220),(B 221),(B 222),(B 613)⟩,⟨(B 223),(B 224),(B 225),(B 613)⟩,⟨(B 227),(B 228),(B 229),(B 613)⟩⟩,⟨⟨(B 231),(B 232),(B 233),(B 613)⟩,⟨(B 234),(B 235),(B 236),(B 613)⟩,⟨(B 238),(B 239),(B 240),(B 613)⟩,⟨(B 241),(B 242),(B 243),(B 613)⟩⟩⟩⟩,⟨⟨⟨⟨(B 244),(B 246),(B 247),(B 248)⟩,⟨(B 249),(B 251),(B 252),(B 253)⟩,⟨(B 254),(B 255),(B 256),(B 257)⟩,(B 258)⟩,⟨⟨(B 260),(B 261),(B 262),(B 266)⟩,⟨(B 267),(B 268),(B 269),(B 270)⟩,⟨(B 272),(B 274),(B 275),(B 276)⟩,(B 278)⟩,⟨⟨(B 279),(B 280),(B 281),(B 283)⟩,⟨(B 284),(B 285),(B 286),(B 287)⟩,⟨(B 288),(B 289),(B 290),(B 292)⟩,(B 293)⟩,⟨⟨(B 294),(B 295),(B 296),(B 613)⟩,⟨(B 297),(B 298),(B 299),(B 613)⟩,⟨(B 300),(B 301),(B 302),(B 613)⟩,⟨(B 303),(B 304),(B 613),(B 613)⟩⟩⟩,⟨⟨⟨(B 305),(B 306),(B 307),(B 308)⟩,⟨(B 309),(B 310),(B 311),(B 312)⟩,⟨(B 313),(B 314),(B 315),(B 317)⟩,(B 319)⟩,⟨⟨(B 322),(B 324),(B 325),(B 326)⟩,⟨(B 327),(B 328),(B 329),(B 330)⟩,⟨(B 331),(B 332),(B 333),(B 334)⟩,(B 335)⟩,⟨⟨(B 336),(B 337),(B 338),(B 342)⟩,⟨(B 343),(B 345),(B 346),(B 348)⟩,⟨(B 349),(B 350),(B 351),(B 353)⟩,(B 354)⟩,⟨⟨(B 355),(B 357),(B 358),(B 613)⟩,⟨(B 359),(B 360),(B 361),(B 613)⟩,⟨(B 362),(B 363),(B 366),(B 613)⟩,⟨(B 367),(B 368),(B 613),(B 613)⟩⟩⟩,⟨⟨⟨(B 369),(B 370),(B 371),(B 372)⟩,⟨(B 373),(B 374),(B 376),(B 377)⟩,⟨(B 378),(B 379),(B 381),(B 382)⟩,(B 383)⟩,⟨⟨(B 384),(B 385),(B 386),(B 387)⟩,⟨(B 390),(B 391),(B 392),(B 393)⟩,⟨(B 394),(B 395),(B 396),(B 398)⟩,(B 399)⟩,⟨⟨(B 400),(B 401),(B 404),(B 405)⟩,⟨(B 406),(B 407),(B 408),(B 409)⟩,⟨(B 410),(B 411),(B 412),(B 414)⟩,(B 416)⟩,⟨⟨(B 417),(B 418),(B 419),(B 613)⟩,⟨(B 420),(B 421),(B 422),(B 613)⟩,⟨(B 423),(B 425),(B 426),(B 613)⟩,⟨(B 427),(B 430),(B 613),(B 613)⟩⟩⟩,⟨⟨⟨(B 431),(B 432),(B 433),(B 613)⟩,⟨(B 434),(B 435),(B 436),(B 613)⟩,⟨(B 437),(B 438),(B 439),(B 613)⟩,⟨(B 440),(B 441),(B 442),(B 613)⟩⟩,⟨⟨(B 443),(B 444),(B 446),(B 613)⟩,⟨(B 447),(B 448),(B 449),(B 613)⟩,⟨(B 450),(B 451),(B 452),(B 613)⟩,⟨(B 454),(B 455),(B 456),(B 613)⟩⟩,⟨⟨(B 458),(B 460),(B 461),(B 613)⟩,⟨(B 462),(B 464),(B 465),(B 613)⟩,⟨(B 466),(B 467),(B 468),(B 613)⟩,⟨(B 469),(B 470),(B 471),(B 613)⟩⟩,⟨⟨(B 472),(B 473),(B 474),(B 613)⟩,⟨(B 475),(B 477),(B 478),(B 613)⟩,⟨(B 479),(B 480),(B 481),(B 613)⟩,⟨(B 482),(B 484),(B 485),(B 613)⟩⟩⟩⟩,⟨⟨⟨⟨(B 486),(B 487),(B 488),(B 489)⟩,⟨(B 490),(B 491),(B 493),(B 494)⟩,⟨(B 495),(B 496),(B 498),(B 499)⟩,(B 500)⟩,⟨⟨(B 501),(B 502),(B 503),(B 504)⟩,⟨(B 505),(B 506),(B 507),(B 508)⟩,⟨(B 509),(B 510),(B 511),(B 512)⟩,(B 513)⟩,⟨⟨(B 514),(B 515),(B 517),(B 518)⟩,⟨(B 519),(B 520),(B 521),(B 522)⟩,⟨(B 523),(B 524),(B 525),(B 526)⟩,(B 527)⟩,⟨⟨(B 528),(B 530),(B 531),(B 613)⟩,⟨(B 533),(B 535),(B 536),(B 613)⟩,⟨(B 538),(B 539),(B 542),(B 613)⟩,⟨(B 543),(B 544),(B 613),(B 613)⟩⟩⟩,⟨⟨⟨(B 545),(B 546),(B 548),(B 549)⟩,⟨(B 550),(B 551),(B 552),(B 553)⟩,⟨(B 554),(B 555),(B 556),(B 557)⟩,(B 558)⟩,⟨⟨(B 560),(B 562),(B 563),(B 564)⟩,⟨(B 565),(B 566),(B 567),(B 568)⟩,⟨(B 569),(B 572),(B 573),(B 574)⟩,(B 575)⟩,⟨⟨(B 576),(B 577),(B 579),(B 580)⟩,⟨(B 581),(B 582),(B 583),(B 584)⟩,⟨(B 586),(B 587),(B 588),(B 589)⟩,(B 590)⟩,⟨⟨(B 592),(B 593),(B 594),(B 613)⟩,⟨(B 597),(B 599),(B 600),(B 613)⟩,⟨(B 601),(B 602),(B 603),(B 613)⟩,⟨(B 605),(B 606),(B 613),(B 613)⟩⟩⟩,⟨⟨⟨(B 607),(B 608),(B 609),(B 610)⟩,⟨(B 612),(B 613),(B 615),(B 616)⟩,⟨(B 618),(B 619),(B 620),(B 621)⟩,(B 622)⟩,⟨⟨(B 623),(B 624),(B 625),(B 626)⟩,⟨(B 627),(B 628),(B 629),(B 630)⟩,⟨(B 631),(B 632),(B 635),(B 636)⟩,(B 637)⟩,⟨⟨(B 638),(B 639),(B 641),(B 642)⟩,⟨(B 643),(B 644),(B 647),(B 649)⟩,⟨(B 652),(B 653),(B 654),(B 655)⟩,(B 657)⟩,⟨⟨(B 658),(B 659),(B 660),(B 613)⟩,⟨(B 661),(B 662),(B 663),(B 613)⟩,⟨(B 665),(B 666),(B 667),(B 613)⟩,⟨(B 669),(B 670),(B 613),(B 613)⟩⟩⟩,⟨⟨⟨(B 671),(B 673),(B 674),(B 613)⟩,⟨(B 675),(B 676),(B 677),(B 613)⟩,⟨(B 678),(B 679),(B 680),(B 613)⟩,⟨(B 681),(B 682),(B 685),(B 613)⟩⟩,⟨⟨(B 687),(B 688),(B 689),(B 613)⟩,⟨(B 690),(B 691),(B 692),(B 613)⟩,⟨(B 693),(B 694),(B 695),(B 613)⟩,⟨(B 696),(B 697),(B 698),(B 613)⟩⟩,⟨⟨(B 699),(B 700),(B 701),(B 613)⟩,⟨(B 702),(B 703),(B 705),(B 613)⟩,⟨(B 706),(B 707),(B 708),(B 613)⟩,⟨(B 710),(B 711),(B 713),(B 613)⟩⟩,⟨⟨(B 714),(B 716),(B 718),(B 613)⟩,⟨(B 720),(B 721),(B 723),(B 613)⟩,⟨(B 724),(B 725),(B 726),(B 613)⟩,⟨(B 727),(B 728),(B 729),(B 613)⟩⟩⟩⟩,⟨⟨⟨⟨(B 730),(B 732),(B 733),(B 734)⟩,⟨(B 737),(B 738),(B 739),(B 740)⟩,⟨(B 741),(B 742),(B 743),(B 744)⟩,(B 745)⟩,⟨⟨(B 746),(B 747),(B 748),(B 750)⟩,⟨(B 751),(B 752),(B 754),(B 755)⟩,⟨(B 756),(B 757),(B 759),(B 760)⟩,(B 761)⟩,⟨⟨(B 762),(B 763),(B 765),(B 766)⟩,⟨(B 767),(B 769),(B 770),(B 771)⟩,⟨(B 773),(B 775),(B 776),(B 777)⟩,(B 779)⟩,⟨⟨(B 782),(B 783),(B 784),(B 613)⟩,⟨(B 786),(B 787),(B 788),(B 613)⟩,⟨(B 789),(B 790),(B 791),(B 613)⟩,⟨(B 792),(B 793),(B 613),(B 613)⟩⟩⟩,⟨⟨⟨(B 794),(B 796),(B 799),(B 801)⟩,⟨(B 802),(B 804),(B 805),(B 806)⟩,⟨(B 807),(B 808),(B 809),(B 810)⟩,(B 812)⟩,⟨⟨(B 813),(B 814),(B 815),(B 816)⟩,⟨(B 817),(B 818),(B 819),(B 820)⟩,⟨(B 821),(B 822),(B 823),(B 825)⟩,(B 826)⟩,⟨⟨(B 827),(B 828),(B 830),(B 831)⟩,⟨(B 833),(B 834),(B 835),(B 836)⟩,⟨(B 837),(B 838),(B 839),(B 840)⟩,(B 841)⟩,⟨⟨(B 842),(B 843),(B 845),(B 613)⟩,⟨(B 847),(B 849),(B 850),(B 613)⟩,⟨(B 851),(B 852),(B 853),(B 613)⟩,⟨(B 854),(B 856),(B 613),(B 613)⟩⟩⟩,⟨⟨⟨(B 857),(B 858),(B 859),(B 860)⟩,⟨(B 862),(B 863),(B 864),(B 865)⟩,⟨(B 867),(B 868),(B 869),(B 870)⟩,(B 871)⟩,⟨⟨(B 873),(B 874),(B 875),(B 877)⟩,⟨(B 878),(B 879),(B 880),(B 881)⟩,⟨(B 882),(B 884),(B 887),(B 888)⟩,(B 889)⟩,⟨⟨(B 893),(B 895),(B 897),(B 898)⟩,⟨(B 899),(B 900),(B 902),(B 903)⟩,⟨(B 904),(B 905),(B 906),(B 907)⟩,(B 908)⟩,⟨⟨(B 909),(B 911),(B 912),(B 613)⟩,⟨(B 913),(B 914),(B 915),(B 613)⟩,⟨(B 916),(B 917),(B 918),(B 613)⟩,⟨(B 919),(B 920),(B 613),(B 613)⟩⟩⟩,⟨⟨⟨(B 921),(B 922),(B 925),(B 613)⟩,⟨(B 926),(B 927),(B 928),(B 613)⟩,⟨(B 930),(B 932),(B 933),(B 613)⟩,⟨(B 935),(B 936),(B 937),(B 613)⟩⟩,⟨⟨(B 938),(B 939),(B 940),(B 613)⟩,⟨(B 941),(B 942),(B 943),(B 613)⟩,⟨(B 944),(B 945),(B 946),(B 613)⟩,⟨(B 947),(B 948),(B 949),(B 613)⟩⟩,⟨⟨(B 950),(B 952),(B 953),(B 613)⟩,⟨(B 954),(B 955),(B 958),(B 613)⟩,⟨(B 959),(B 960),(B 961),(B 613)⟩,⟨(B 962),(B 965),(B 966),(B 613)⟩⟩,⟨⟨(B 967),(B 970),(B 972),(B 613)⟩,⟨(B 973),(B 975),(B 976),(B 613)⟩,⟨(B 977),(B 978),(B 979),(B 613)⟩,⟨(B 981),(B 982),(B 983),(B 613)⟩⟩⟩⟩⟩,(B 613),⟨⟨⟨⟨⟨(B 984),(B 986),(B 987),(B 989)⟩,⟨(B 990),(B 992),(B 993),(B 994)⟩,⟨(B 996),(B 997),(B 998),(B 999)⟩,(B 1000)⟩,⟨⟨(B 1001),(B 1002),(B 1003),(B 1005)⟩,⟨(B 1006),(B 1007),(B 1008),(B 1009)⟩,⟨(B 1010),(B 1012),(B 1013),(B 1014)⟩,(B 1016)⟩,⟨⟨(B 1017),(B 1018),(B 1019),(B 1020)⟩,⟨(B 1021),(B 1022),(B 1023),(B 1024)⟩,⟨(B 1027),(B 1028),(B 1029),(B 1030)⟩,(B 1031)⟩,⟨⟨(B 1032),(B 1034),(B 1035),(B 613)⟩,⟨(B 1036),(B 1037),(B 1038),(B 613)⟩,⟨(B 1039),(B 1040),(B 1041),(B 613)⟩,⟨(B 1042),(B 1043),(B 613),(B 613)⟩⟩⟩,⟨⟨⟨(B 1044),(B 1047),(B 1049),(B 1050)⟩,⟨(B 1051),(B 1052),(B 1053),(B 1055)⟩,⟨(B 1056),(B 1057),(B 1058),(B 1059)⟩,(B 1060)⟩,⟨⟨(B 1061),(B 1063),(B 1064),(B 1067)⟩,⟨(B 1069),(B 1070),(B 1071),(B 1072)⟩,⟨(R Z4122 u42 42),Z2678,Z3958,(R u127 (R (R Z3263 u95 95) u123 123) 127)⟩,(R Z4115 u42 42)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4146 u114 114),Z3641,(R (R Z2273 u76 76) u100 100)⟩,⟨Z2166,Z2051,(R u101 Z1938 101),Z1554⟩,⟨(R Z723 u80 80),(R Z352 u69 69),(R u57 Z2926 57),Z3985⟩,Z3997⟩,⟨⟨(R Z4001 u114 114),(R u16 (R u12 Z795 12) 16),(R u101 Z1933 101),(B 613)⟩,⟨(R (R Z1445 u76 76) u84 84),Z346,Z4138,(B 613)⟩,⟨(R u127 (R u121 Z3144 121) 127),Z1537,(R u121 Z2979 121),(B 613)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u16 Z801 16),(B 613),(B 613)⟩⟩⟩,⟨⟨⟨(R u12 Z519 12),(R u57 Z1245 57),(R u101 Z1986 101),Z4139⟩,⟨Z293,(R u57 Z3124 57),(R u16 Z780 16),Z551⟩,⟨(R Z3996 u42 42),(R u20 Z945 20),(R Z4071 u114 114),(R u37 (R u21 Z2716 21) 37)⟩,(R u16 Z779 16)⟩,⟨⟨Z671,Z1218,(R u101 Z1987 101),Z2045⟩,⟨Z3998,(R u85 Z1112 85),(R u65 Z116 65),Z3506⟩,⟨Z1228,(R u127 Z2428 127),Z3864,(R Z2219 u123 123)⟩,Z3896⟩,⟨⟨(R Z4119 u42 42),Z2770,(R u65 Z31 65),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u57 Z2924 57),Z4044,(R u20 Z894 20),(R Z3179 u64 64)⟩,⟨Z2567,Z4148,(R Z61 u4 4),Z4151⟩,(R Z4009 u56 56)⟩,⟨⟨Z4035,(R Z484 u42 42),Z4006,(B 613)⟩,⟨(R u57 Z2947 57),Z3897,(R u101 Z1889 101),(B 613)⟩,⟨(R u12 Z522 12),(R Z1180 u95 95),(R u65 Z64 65),(B 613)⟩,⟨(R Z4046 u56 56),(R Z2482 u128 128),(B 613),(B 613)⟩⟩⟩,⟨⟨⟨Z1811,(R u121 Z1271 121),(R u57 Z2080 57),(B 613)⟩,⟨Z2053,Z706,(R u57 Z2917 57),(B 613)⟩,⟨(R Z2615 u59 59),Z4041,Z4074,(B 613)⟩,⟨Z1506,Z1341,Z2374,(B 613)⟩⟩,⟨⟨(R u127 Z2427 127),(R (R Z1366 u28 28) u59 59),(R Z3205 u128 128),(B 613)⟩,⟨(R Z3910 u114 114),(R u12 Z518 12),Z3990,(B 613)⟩,⟨Z3964,(R u65 Z22 65),(R u127 Z2424 127),(B 613)⟩,⟨Z4012,Z505,(R Z1312 u28 28),(B 613)⟩⟩,⟨⟨Z1546,(R u65 Z443 65),(R u85 (R u65 Z873 65) 85),(B 613)⟩,⟨(R u127 Z2852 127),(R u57 Z3111 57),(R Z3950 u42 42),(B 613)⟩,⟨Z3569,Z3866,Z503,(B 613)⟩,⟨(R Z720 u80 80),(R Z4075 u56 56),(R u37 (R u21 Z2720 21) 37),(B 613)⟩⟩,⟨⟨Z2839,(R (R u127 (R (R Z3262 u95 95) u123 123) 127) u128 128),Z3916,(B 613)⟩,⟨(R u57 Z3112 57),(R (R Z1653 u80 80) u95 95),Z2181,(B 613)⟩,⟨Z3105,(R u20 Z944 20),Z2046,(B 613)⟩,⟨(R u36 Z2655 36),Z2345,(R u101 Z1936 101),(B 613)⟩⟩⟩⟩,⟨⟨⟨⟨(R u121 Z2944 121),Z2547,(R u57 Z2490 57),(R Z298 u69 69)⟩,⟨(R Z403 u80 80),Z4059,Z3944,(R u36 Z1774 36)⟩,⟨(R Z2406 u63 63),Z2753,(R u21 Z1078 21),(R Z4042 u114 114)⟩,(R u20 Z946 20)⟩,⟨⟨Z3858,Z4126,Z1529,(R u57 Z2076 57)⟩,⟨Z459,(R Z560 u76 76),(R u127 Z2416 127),Z287⟩,⟨Z3432,(R Z401 u80 80),(R u20 Z896 20),(R u12 Z473 12)⟩,Z4047⟩,⟨⟨(R u36 (R u20 Z2657 20) 36),Z3941,(R u16 Z787 16),(R (R Z2456 u44 44) u64 64)⟩,⟨(R u57 Z2953 57),Z2387,(R u101 Z1999 101),Z3791⟩,⟨(R u16 (R u12 Z788 12) 16),(R Z4095 u56 56),Z4135,(R u57 Z2925 57)⟩,Z3979⟩,⟨⟨(R Z400 u80 80),Z1809,Z2009,(B 613)⟩,⟨(R Z3977 u56 56),Z1957,(R Z719 u80 80),(B 613)⟩,⟨Z3783,(R Z772 u80 80),Z3599,(B 613)⟩,⟨(R u1 Z102 1),Z3951,(B 613),(B 613)⟩⟩⟩,⟨⟨⟨Z1765,Z3373,(R u101 Z2304 101),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u121 Z2973 121),Z2047,Z3915,(R Z4118 u42 42)⟩,⟨Z1427,Z2343,(R u85 Z1110 85),(R u12 Z471 12)⟩,Z2417⟩,⟨⟨(R (R Z1654 u95 95) u128 128),(R (R Z1393 u95 95) u123 123),(R Z3970 u42 42),Z3660⟩,⟨(R Z2222 u123 123),(R u36 Z1728 36),Z3911,(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2647,Z4063,Z2426,Z465⟩,(R u16 Z786 16)⟩,⟨⟨Z1516,(R u37 Z1913 37),Z714,Z512⟩,⟨(R u21 (R u1 Z847 1) 21),Z763,(R (R Z2191 u44 44) u59 59),(R u36 Z2022 36)⟩,⟨Z3868,Z4130,Z4000,(R u127 (R u121 Z3132 121) 127)⟩,(R u101 Z1891 101)⟩,⟨⟨Z761,(R u85 Z1062 85),(R u16 (R u12 Z794 12) 16),(B 613)⟩,⟨(R u37 Z1879 37),Z3909,Z2421,(B 613)⟩,⟨Z1518,(R u36 (R u20 Z2667 20) 36),(R Z2619 u59 59),(B 613)⟩,⟨(R u21 Z1077 21),(R u12 Z517 12),(B 613),(B 613)⟩⟩⟩,⟨⟨⟨Z2373,Z335,(R u65 Z21 65),(R (R Z2486 u80 80) u128 128)⟩,⟨(R Z3181 u64 64),(R u21 Z1452 21),(R (R Z2275 u76 76) u100 100),(R u20 Z1199 20)⟩,⟨(R u16 Z684 16),Z3986,(R (R (R Z191 u76 76) u84 84) u100 100),Z3433⟩,Z531⟩,⟨⟨(R Z562 u76 76),(R u57 Z1248 57),Z2325,Z3475⟩,⟨(R (R Z2485 u80 80) u128 128),Z284,(R u101 Z1941 101),(R u65 Z70 65)⟩,⟨(R Z669 u69 69),(R u101 Z2322 101),(R u65 Z67 65),Z2795⟩,(R u85 (R u65 Z868 65) 85)⟩,⟨⟨Z2057,(R u37 Z2281 37),(R Z3907 u42 42),Z1606⟩,⟨(R u101 Z1939 101),Z1559,(R (R Z771 u80 80) u95 95),(R Z4141 u114 114)⟩,⟨(R Z4061 u56 56),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u36 Z1724 36),Z648⟩,Z3859⟩,⟨⟨(R u121 Z2940 121),Z4014,Z3545,(B 613)⟩,⟨(R (R u36 (R Z1842 u4 4) 36) u44 44),Z288,Z1756,(B 613)⟩,⟨Z2052,Z1958,(R Z4002 u114 114),(B 613)⟩,⟨Z1129,(R Z1496 u95 95),(B 613),(B 613)⟩⟩⟩,⟨⟨⟨Z926,Z4036,Z4127,(B 613)⟩,⟨Z491,(R u16 Z1614 16),(R (R Z1365 u28 28) u59 59),(B 613)⟩,⟨Z3598,(R u127 Z2425 127),(R u121 Z2931 121),(B 613)⟩,⟨(R Z271 u5 5),(R (R (R Z2696 u84 84) u100 100) u114 114),(R u85 Z1066 85),(B 613)⟩⟩,⟨⟨Z3509,(R (R u20 (R Z1013 u4 4) 20) u28 28),(R u20 Z990 20),(B 613)⟩,⟨Z2188,Z1223,Z1545,(B 613)⟩,⟨(R u65 Z25 65),Z3971,(R Z3957 u56 56),(B 613)⟩,⟨(R Z2217 u123 123),Z4076,Z2369,(B 613)⟩⟩,⟨⟨(R u85 (R Z1075 u69 69) 85),(R (R Z1363 u28 28) u59 59),(R u85 Z1167 85),(B 613)⟩,⟨(R u65 Z63 65),(R Z3995 u42 42),(R u21 Z1140 21),(B 613)⟩,⟨Z3942,Z3952,Z3547,(B 613)⟩,⟨(R Z2616 u59 59),(R (R Z774 u80 80) u95 95),Z556,(B 613)⟩⟩,⟨⟨(R u85 Z1060 85),Z3991,(R (R (R Z1657 u80 80) u95 95) u128 128),(B 613)⟩,⟨Z2167,Z3863,(R u16 (R u12 Z566 12) 16),(B 613)⟩,⟨Z3987,(R (R u127 (R (R Z3260 u95 95) u123 123) 127) u128 128),(R u65 Z117 65),(B 613)⟩,⟨Z3158,(R u121 Z2976 121),(R u85 Z1168 85),(B 613)⟩⟩⟩⟩,⟨⟨⟨⟨(R u101 Z1940 101),Z4089,Z1527,Z3912⟩,⟨(R u121 Z2943 121),(R (R Z2487 u80 80) u128 128),Z395,(R u85 Z1104 85)⟩,⟨Z4157,Z3810,Z4013,(R u127 (R u121 Z3143 121) 127)⟩,Z1517⟩,⟨⟨Z3972,Z3947,Z290,Z2356⟩,⟨Z3988,(R u121 Z2093 121),(R u37 Z1960 37),(R u16 (R u12 Z783 12) 16)⟩,⟨Z1424,Z4050,Z3954,Z2329⟩,(R u127 Z2841 127)⟩,⟨⟨Z647,Z2565,(R u20 Z2656 20),(R Z1311 u28 28)⟩,⟨Z1507,Z4062,(R (R Z4116 u42 42) u114 114),(R u37 Z1906 37)⟩,⟨Z3999,Z1337,Z554,Z2430⟩,Z3436⟩,⟨⟨(R (R (R Z2697 u84 84) u100 100) u114 114),Z3904,(R (R Z2274 u76 76) u100 100),(B 613)⟩,⟨Z1338,(R Z4142 u114 114),Z2548,(B 613)⟩,⟨(R u21 Z1130 21),(R Z4057 u114 114),Z2361,(B 613)⟩,⟨Z2412,Z830,(B 613),(B 613)⟩⟩⟩,⟨⟨⟨(R u12 Z462 12),Z455,(R u121 Z2102 121),Z3908⟩,⟨(R Z4145 u114 114),(R (R Z3099 u123 123) u128 128),Z3902,Z1339⟩,⟨Z3965,Z495,Z502,(R u37 Z2287 37)⟩,Z4056⟩,⟨⟨(R Z4054 u42 42),Z3689,(R u20 Z1188 20),Z980⟩,⟨(R u20 Z898 20),(R Z3180 u64 64),(R u65 Z62 65),(R Z3207 u128 128)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R u127 (R Z3258 u123 123) 127) u128 128),Z1565,Z402⟩,Z3697⟩,⟨⟨Z4069,Z1905,(R (R (R Z2699 u84 84) u100 100) u114 114),Z331⟩,⟨(R u16 Z792 16),(R u127 Z2849 127),Z1712,Z3508⟩,⟨(R u85 Z1156 85),Z4077,(R u57 Z2955 57),Z702⟩,(R u65 Z128 65)⟩,⟨⟨(R u21 Z1456 21),Z2409,(R Z4129 u56 56),(B 613)⟩,⟨(R (R Z773 u80 80) u95 95),Z3052,(R u65 Z71 65),(B 613)⟩,⟨Z4152,(R u121 Z2933 121),Z1538,(B 613)⟩,⟨(R (R u20 (R Z1015 u4 4) 20) u28 28),Z2168,(B 613),(B 613)⟩⟩⟩,⟨⟨⟨(R (R Z3101 u123 123) u128 128),Z4134,(R (R Z4144 u56 56) u114 114),Z1542⟩,⟨Z1336,Z2164,Z4165,(R (R (R Z3073 u44 44) u59 59) u64 64)⟩,⟨(R u85 Z1171 85),Z645,Z3546,(R u57 Z2083 57)⟩,(R u121 Z2942 121)⟩,⟨⟨Z2649,(R (R Z1762 u100 100) u114 114),Z1222,(R u65 Z125 65)⟩,⟨(R u101 Z2000 101),(R (R u20 (R Z1014 u4 4) 20) u28 28),(R u65 Z68 65),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u101 Z2310 101),(R u65 Z129 65),Z4070,(R u127 Z2420 127)⟩,Z1433⟩,⟨⟨(R u20 Z897 20),(R u57 Z2948 57),Z3718,(R u36 (R u20 Z2663 20) 36)⟩,⟨(R u85 Z1478 85),Z1217,(R u20 Z1193 20),(R u101 Z1985 101)⟩,⟨(R u16 Z2450 16),(R Z3953 u114 114),(R u21 Z1131 21),Z2366⟩,(R (R (R Z3074 u28 28) u59 59) u64 64)⟩,⟨⟨Z3966,Z3901,Z1375,(B 613)⟩,⟨Z557,(R Z718 u80 80),Z4058,(B 613)⟩,⟨Z1558,(R Z1310 u28 28),Z936,(B 613)⟩,⟨(R u121 Z1265 121),Z558,(B 613),(B 613)⟩⟩⟩,⟨⟨⟨Z2413,Z3601,Z2382,(B 613)⟩,⟨Z1305,(R u65 Z447 65),Z2389,(B 613)⟩,⟨(R u16 (R u12 Z778 12) 16),Z1548,(R u65 Z26 65),(B 613)⟩,⟨(R u127 Z2411 127),Z492,(R u16 (R u12 Z790 12) 16),(B 613)⟩⟩,⟨⟨Z550,Z1288,(R Z4125 u114 114),(B 613)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z1353,(R u36 Z1773 36),(B 613)⟩,⟨Z2415,Z525,(R (R u36 (R Z1844 u4 4) 36) u44 44),(B 613)⟩,⟨(R u57 Z2950 57),Z555,(R u121 Z1268 121),(B 613)⟩⟩,⟨⟨Z3613,(R (R (R Z3076 u28 28) u44 44) u59 59),(R u127 Z2418 127),(B 613)⟩,⟨(R u127 Z2414 127),(R u16 (R u12 Z784 12) 16),Z724,(B 613)⟩,⟨(R u121 Z3138 121),(R (R (R (R Z3075 u28 28) u44 44) u59 59) u64 64),Z2371,(B 613)⟩,⟨(R u121 Z2982 121),Z3792,(R Z3184 u64 64),(B 613)⟩⟩,⟨⟨Z3974,(R u16 Z2439 16),(R u65 Z115 65),(B 613)⟩,⟨(R u36 Z2016 36),Z3577,(R u121 Z1277 121),(B 613)⟩,⟨Z504,(R (R Z2271 u76 76) u100 100),(R u85 Z1108 85),(B 613)⟩,⟨(R u20 Z899 20),(R Z2086 u42 42),(R u121 Z2941 121),(B 613)⟩⟩⟩⟩,⟨⟨⟨⟨(R Z4010 u56 56),(R u16 (R u12 Z782 12) 16),(R u85 Z1482 85),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z343,(R Z2618 u59 59),Z4083,(R u21 Z1085 21)⟩,⟨(R u21 Z1133 21),Z1521,(R u65 Z126 65),(R u57 Z2951 57)⟩,Z3338⟩,⟨⟨(R u20 Z943 20),(R u57 Z1251 57),Z2367,(R (R u36 (R Z1843 u4 4) 36) u44 44)⟩,⟨(R Z4117 u42 42),(R u57 Z1239 57),(R Z2035 u56 56),(R Z4133 u114 114)⟩,⟨Z1182,(R u20 Z2651 20),Z1076,Z2362⟩,Z2359⟩,⟨⟨Z3786,Z3651,Z3339,(R (R Z2193 u44 44) u59 59)⟩,⟨(R u21 Z1057 21),Z2898,Z2332,(R u101 Z2311 101)⟩,⟨Z2170,Z4055,(R u127 Z2850 127),(R u16 Z683 16)⟩,Z2897⟩,⟨⟨(R u37 Z1972 37),(R (R u65 Z34 65) u69 69),(R u65 Z434 65),(B 613)⟩,⟨(R Z721 u80 80),Z2383,(R (R Z4120 u42 42) u56 56),(B 613)⟩,⟨(R Z4163 u56 56),(R Z3914 u56 56),(R u127 Z2837 127),(B 613)⟩,⟨(R u57 Z2923 57),Z4043,(B 613),(B 613)⟩⟩⟩,⟨⟨⟨(R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44),(R Z2483 u80 80),Z1539,Z4048⟩,⟨(R u36 Z2650 36),Z4040,(R u1 Z44 1),Z2435⟩,⟨Z3817,Z1643,(R u101 Z1995 101),Z2563⟩,(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,⟨⟨Z4065,Z2250,(R (R Z775 u80 80) u95 95),(R u57 Z1242 57)⟩,⟨(R u127 Z2840 127),Z4034,(R u57 Z2927 57),(R Z1206 u56 56)⟩,⟨Z3962,(R u85 Z1159 85),Z2771,Z3820⟩,Z3984⟩,⟨⟨(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R Z3973 u114 114),Z2261,Z1224⟩,⟨(R u57 Z2928 57),(R u101 (R u65 Z1692 65) 101),Z3644,(R (R u20 Z1011 20) u28 28)⟩,⟨(R Z4162 u56 56),(R u37 Z2278 37),Z3978,Z2560⟩,Z3983⟩,⟨⟨Z3775,Z3903,Z3752,(B 613)⟩,⟨Z3653,Z4011,(R (R Z1446 u76 76) u84 84),(B 613)⟩,⟨Z2011,Z4131,Z1500,(B 613)⟩,⟨(R u1 Z414 1),(R Z2641 u123 123),(B 613),(B 613)⟩⟩⟩,⟨⟨⟨Z3563,(R Z670 u69 69),Z2368,(R Z404 u80 80)⟩,⟨(R u20 Z941 20),(R u36 Z1770 36),Z883,Z4007⟩,⟨(R u21 Z1449 21),Z3602,(R u20 Z2662 20),Z3946⟩,(R u16 Z2444 16)⟩,⟨⟨Z2358,(R u85 Z1158 85),Z336,(R u16 Z781 16)⟩,⟨(R Z4081 u42 42),(R u121 Z2096 121),(R u12 Z521 12),(R u1 Z415 1)⟩,⟨(R Z1230 u84 84),Z2594,Z2372,Z707⟩,(R (R Z1364 u28 28) u59 59)⟩,⟨⟨(R u12 Z520 12),Z334,(R Z4121 u42 42),Z2370⟩,⟨Z3959,Z1326,Z1513,(R Z4039 u42 42)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z2018 36),Z3415,Z1540⟩,Z2255⟩,⟨⟨(R u37 (R u21 Z2710 21) 37),(R Z3206 u128 128),(R Z4114 u42 42),(B 613)⟩,⟨Z3825,(R u12 Z515 12),Z1216,(B 613)⟩,⟨(R u21 Z1050 21),(R u21 Z1080 21),(R Z4068 u42 42),(B 613)⟩,⟨Z3945,Z3813,(B 613),(B 613)⟩⟩⟩,⟨⟨⟨Z3854,Z1421,Z1519,(B 613)⟩,⟨(R (R Z2194 u44 44) u59 59),Z2252,(R Z4137 u56 56),(B 613)⟩,⟨(R (R u127 (R (R Z3259 u95 95) u123 123) 127) u128 128),(R Z4087 u114 114),Z35,(B 613)⟩,⟨(R u101 Z1932 101),(R Z2646 u123 123),(R Z2220 u123 123),(B 613)⟩⟩,⟨⟨Z2806,Z476,(R u121 Z2975 121),(B 613)⟩,⟨Z4072,(R u121 Z1274 121),(R u121 Z2939 121),(B 613)⟩,⟨(R u16 (R u12 Z789 12) 16),(R Z405 u80 80),(R u36 Z2661 36),(B 613)⟩,⟨Z1530,Z530,Z3724,(B 613)⟩⟩,⟨⟨(R u12 Z516 12),Z4004,Z705,(B 613)⟩,⟨(R Z2909 u128 128),Z3940,(R Z2642 u123 123),(B 613)⟩,⟨Z4124,(R u85 Z1111 85),(R Z4150 u56 56),(B 613)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2484 u80 80) u128 128),Z291,(B 613)⟩⟩,⟨⟨(R u65 Z19 65),(R Z4154 u56 56),(R u101 Z1937 101),(B 613)⟩,⟨(R u65 Z65 65),Z768,(R u21 Z1046 21),(B 613)⟩,⟨(R u16 (R u12 Z796 12) 16),(R u65 Z118 65),Z4003,(B 613)⟩,⟨(R u121 Z2978 121),(R (R Z3100 u123 123) u128 128),(B 613),(B 613)⟩⟩⟩⟩⟩,(B 613)⟩
    exact refute (finish_target 6 217 (init4 good) pPos okPos)
  · have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
    have good : Claims4 f sNeg := ⟨⟨⟨⟨⟨⟨(B 0),(B 1),(B 2),(B 3)⟩,⟨(B 4),(B 5),(B 7),(B 8)⟩,⟨(B 9),(B 10),(B 11),(B 12)⟩,⟨(B 13),(B 14),(B 16),(B 17)⟩⟩,⟨⟨(B 18),(B 19),(B 20),(B 21)⟩,⟨(B 22),(B 23),(B 24),(B 25)⟩,⟨(B 26),(B 28),(B 29),(B 30)⟩,⟨(B 31),(B 32),(B 33),(B 34)⟩⟩,⟨⟨(B 35),(B 36),(B 37),(B 38)⟩,⟨(B 39),(B 40),(B 42),(B 43)⟩,⟨(B 44),(B 45),(B 46),(B 47)⟩,⟨(B 48),(B 49),(B 50),(B 51)⟩⟩,⟨⟨(B 52),(B 53),(B 54),(B 56)⟩,⟨(B 57),(B 58),(B 59),(B 61)⟩,⟨(B 62),(B 63),(B 64),(B 65)⟩,⟨(B 66),(B 67),(B 68),(B 613)⟩⟩⟩,⟨⟨⟨(B 69),(B 70),(B 71),(B 72)⟩,⟨(B 73),(B 74),(B 75),(B 76)⟩,⟨(B 77),(B 78),(B 79),(B 80)⟩,⟨(B 81),(B 82),(B 83),(B 84)⟩⟩,⟨⟨(B 85),(B 86),(B 87),(B 88)⟩,⟨(B 89),(B 90),(B 91),(B 92)⟩,⟨(B 93),(B 94),(B 95),(B 96)⟩,⟨(B 97),(B 98),(B 99),(B 100)⟩⟩,⟨⟨(B 101),(B 102),(B 103),(B 104)⟩,⟨(B 105),(B 106),(B 107),(B 108)⟩,⟨(B 109),(B 110),(B 111),(B 112)⟩,⟨(B 113),(B 114),(B 115),(B 116)⟩⟩,⟨⟨(B 117),(B 118),(B 119),(B 120)⟩,⟨(B 121),(B 122),(B 123),(B 124)⟩,⟨(B 125),(B 127),(B 128),(B 129)⟩,⟨(B 130),(B 131),(B 132),(B 613)⟩⟩⟩,⟨⟨⟨(B 133),(B 134),(B 135),(B 136)⟩,⟨(B 137),(B 138),(B 139),(B 140)⟩,⟨(B 141),(B 142),(B 143),(B 144)⟩,⟨(B 145),(B 147),(B 148),(B 149)⟩⟩,⟨⟨(B 151),(B 152),(B 153),(B 154)⟩,⟨(B 155),(B 156),(B 157),(B 158)⟩,⟨(B 159),(B 160),(B 161),(B 162)⟩,⟨(B 163),(B 164),(B 165),(B 166)⟩⟩,⟨⟨(B 168),(B 169),(B 170),(B 171)⟩,⟨(B 172),(B 173),(B 174),(B 175)⟩,⟨(B 176),(B 177),(B 178),(B 179)⟩,⟨(B 180),(B 181),(B 182),(B 183)⟩⟩,⟨⟨(B 184),(B 185),(B 186),(B 187)⟩,⟨(B 188),(B 189),(B 190),(B 191)⟩,⟨(B 192),(B 193),(B 194),(B 195)⟩,⟨(B 196),(B 197),(B 198),(B 613)⟩⟩⟩,⟨⟨⟨(B 199),(B 200),(B 201),(B 202)⟩,⟨(B 203),(B 204),(B 205),(B 206)⟩,⟨(B 207),(B 208),(B 209),(B 210)⟩,⟨(B 211),(B 212),(B 213),(B 613)⟩⟩,⟨⟨(B 214),(B 215),(B 216),(B 218)⟩,⟨(B 219),(B 220),(B 221),(B 222)⟩,⟨(B 223),(B 224),(B 225),(B 226)⟩,⟨(B 227),(B 228),(B 229),(B 613)⟩⟩,⟨⟨(B 230),(B 231),(B 232),(B 233)⟩,⟨(B 234),(B 235),(B 236),(B 237)⟩,⟨(B 238),(B 239),(B 240),(B 241)⟩,⟨(B 242),(B 243),(B 244),(B 613)⟩⟩,⟨⟨(B 245),(B 246),(B 247),(B 248)⟩,⟨(B 249),(B 250),(B 251),(B 252)⟩,⟨(B 253),(B 254),(B 255),(B 256)⟩,⟨(B 257),(B 259),(B 261),(B 613)⟩⟩⟩⟩,⟨⟨⟨⟨(B 262),(B 263),(B 264),(B 265)⟩,⟨(B 266),(B 267),(B 268),(B 269)⟩,⟨(B 270),(B 271),(B 272),(B 273)⟩,⟨(B 274),(B 275),(B 276),(B 277)⟩⟩,⟨⟨(B 278),(B 279),(B 280),(B 281)⟩,⟨(B 282),(B 283),(B 284),(B 285)⟩,⟨(B 286),(B 287),(B 288),(B 290)⟩,⟨(B 291),(B 292),(B 293),(B 294)⟩⟩,⟨⟨(B 295),(B 296),(B 297),(B 298)⟩,⟨(B 299),(B 300),(B 301),(B 302)⟩,⟨(B 303),(B 304),(B 305),(B 306)⟩,⟨(B 307),(B 308),(B 309),(B 310)⟩⟩,⟨⟨(B 311),(B 312),(B 313),(B 314)⟩,⟨(B 315),(B 316),(B 318),(B 319)⟩,⟨(B 320),(B 321),(B 322),(B 323)⟩,⟨(B 324),(B 325),(B 326),(B 613)⟩⟩⟩,⟨⟨⟨(B 327),(B 328),(B 329),(B 330)⟩,⟨(B 331),(B 332),(B 333),(B 334)⟩,⟨(B 335),(B 336),(B 337),(B 338)⟩,⟨(B 339),(B 340),(B 341),(B 342)⟩⟩,⟨⟨(B 343),(B 344),(B 345),(B 346)⟩,⟨(B 347),(B 349),(B 350),(B 351)⟩,⟨(B 352),(B 353),(B 354),(B 356)⟩,⟨(B 357),(B 358),(B 359),(B 360)⟩⟩,⟨⟨(B 362),(B 363),(B 364),(B 365)⟩,⟨(B 366),(B 367),(B 368),(B 369)⟩,⟨(B 370),(B 371),(B 372),(B 373)⟩,⟨(B 374),(B 375),(B 376),(B 377)⟩⟩,⟨⟨(B 378),(B 379),(B 380),(B 381)⟩,⟨(B 382),(B 383),(B 384),(B 385)⟩,⟨(B 386),(B 387),(B 388),(B 389)⟩,⟨(B 390),(B 391),(B 392),(B 613)⟩⟩⟩,⟨⟨⟨(B 393),(B 394),(B 395),(B 396)⟩,⟨(B 397),(B 398),(B 399),(B 400)⟩,⟨(B 402),(B 403),(B 404),(B 405)⟩,⟨(B 406),(B 407),(B 408),(B 410)⟩⟩,⟨⟨(B 411),(B 412),(B 413),(B 414)⟩,⟨(B 415),(B 416),(B 417),(B 418)⟩,⟨(B 419),(B 420),(B 421),(B 423)⟩,⟨(B 424),(B 425),(B 426),(B 427)⟩⟩,⟨⟨(B 428),(B 429),(B 430),(B 431)⟩,⟨(B 432),(B 433),(B 434),(B 435)⟩,⟨(B 436),(B 437),(B 438),(B 439)⟩,⟨(B 441),(B 442),(B 443),(B 444)⟩⟩,⟨⟨(B 445),(B 446),(B 449),(B 450)⟩,⟨(B 451),(B 452),(B 453),(B 454)⟩,⟨(B 455),(B 457),(B 458),(B 459)⟩,⟨(B 460),(B 461),(B 462),(B 613)⟩⟩⟩,⟨⟨⟨(B 463),(B 464),(B 465),(B 466)⟩,⟨(B 467),(B 468),(B 469),(B 470)⟩,⟨(B 471),(B 472),(B 473),(B 474)⟩,⟨(B 476),(B 477),(B 479),(B 613)⟩⟩,⟨⟨(B 480),(B 481),(B 482),(B 483)⟩,⟨(B 484),(B 485),(B 486),(B 487)⟩,⟨(B 488),(B 489),(B 490),(B 491)⟩,⟨(B 492),(B 493),(B 494),(B 613)⟩⟩,⟨⟨(B 495),(B 496),(B 497),(B 498)⟩,⟨(B 499),(B 500),(B 502),(B 503)⟩,⟨(B 504),(B 505),(B 506),(B 507)⟩,⟨(B 508),(B 509),(B 510),(B 613)⟩⟩,⟨⟨(B 511),(B 512),(B 513),(B 514)⟩,⟨(B 515),(B 516),(B 517),(B 518)⟩,⟨(B 519),(B 520),(B 521),(B 522)⟩,⟨(B 523),(B 524),(B 525),(B 613)⟩⟩⟩⟩,⟨⟨⟨⟨(B 526),(B 527),(B 528),(B 529)⟩,⟨(B 530),(B 531),(B 532),(B 533)⟩,⟨(B 534),(B 535),(B 536),(B 537)⟩,⟨(B 538),(B 539),(B 540),(B 541)⟩⟩,⟨⟨(B 542),(B 543),(B 544),(B 545)⟩,⟨(B 546),(B 547),(B 548),(B 549)⟩,⟨(B 550),(B 551),(B 552),(B 553)⟩,⟨(B 554),(B 556),(B 557),(B 558)⟩⟩,⟨⟨(B 559),(B 560),(B 561),(B 562)⟩,⟨(B 563),(B 564),(B 565),(B 566)⟩,⟨(B 567),(B 568),(B 569),(B 570)⟩,⟨(B 571),(B 572),(B 573),(B 574)⟩⟩,⟨⟨(B 575),(B 576),(B 577),(B 578)⟩,⟨(B 579),(B 580),(B 581),(B 582)⟩,⟨(B 583),(B 584),(B 585),(B 586)⟩,⟨(B 587),(B 588),(B 589),(B 613)⟩⟩⟩,⟨⟨⟨(B 590),(B 591),(B 592),(B 593)⟩,⟨(B 594),(B 595),(B 596),(B 597)⟩,⟨(B 598),(B 599),(B 600),(B 601)⟩,⟨(B 602),(B 603),(B 604),(B 605)⟩⟩,⟨⟨(B 606),(B 607),(B 608),(B 609)⟩,⟨(B 610),(B 611),(B 612),(B 613)⟩,⟨(B 614),(B 615),(B 616),(B 617)⟩,⟨(B 618),(B 619),(B 620),(B 621)⟩⟩,⟨⟨(B 622),(B 623),(B 624),(B 625)⟩,⟨(B 626),(B 627),(B 628),(B 629)⟩,⟨(B 631),(B 633),(B 634),(B 635)⟩,⟨(B 636),(B 637),(B 638),(B 639)⟩⟩,⟨⟨(B 640),(B 641),(B 642),(B 643)⟩,⟨(B 644),(B 645),(B 646),(B 647)⟩,⟨(B 648),(B 649),(B 650),(B 651)⟩,⟨(B 652),(B 653),(B 654),(B 613)⟩⟩⟩,⟨⟨⟨(B 656),(B 657),(B 658),(B 660)⟩,⟨(B 661),(B 662),(B 663),(B 664)⟩,⟨(B 665),(B 666),(B 667),(B 668)⟩,⟨(B 669),(B 670),(B 671),(B 672)⟩⟩,⟨⟨(B 673),(B 674),(B 675),(B 676)⟩,⟨(B 677),(B 678),(B 679),(B 680)⟩,⟨(B 681),(B 682),(B 683),(B 684)⟩,⟨(B 685),(B 686),(B 687),(B 688)⟩⟩,⟨⟨(B 689),(B 690),(B 691),(B 692)⟩,⟨(B 693),(B 694),(B 695),(B 696)⟩,⟨(B 697),(B 698),(B 699),(B 700)⟩,⟨(B 701),(B 702),(B 703),(B 704)⟩⟩,⟨⟨(B 705),(B 706),(B 707),(B 708)⟩,⟨(B 709),(B 710),(B 712),(B 713)⟩,⟨(B 714),(B 715),(B 716),(B 717)⟩,⟨(B 718),(B 719),(B 720),(B 613)⟩⟩⟩,⟨⟨⟨(B 721),(B 722),(B 724),(B 725)⟩,⟨(B 726),(B 727),(B 728),(B 729)⟩,⟨(B 730),(B 731),(B 732),(B 733)⟩,⟨(B 734),(B 735),(B 736),(B 613)⟩⟩,⟨⟨(B 737),(B 738),(B 739),(B 740)⟩,⟨(B 741),(B 742),(B 743),(B 744)⟩,⟨(B 745),(B 746),(B 748),(B 749)⟩,⟨(B 750),(B 752),(B 753),(B 613)⟩⟩,⟨⟨(B 754),(B 756),(B 757),(B 758)⟩,⟨(B 759),(B 760),(B 761),(B 762)⟩,⟨(B 763),(B 764),(B 766),(B 767)⟩,⟨(B 768),(B 769),(B 770),(B 613)⟩⟩,⟨⟨(B 772),(B 773),(B 774),(B 775)⟩,⟨(B 776),(B 777),(B 778),(B 779)⟩,⟨(B 780),(B 781),(B 782),(B 783)⟩,⟨(B 784),(B 785),(B 786),(B 613)⟩⟩⟩⟩,⟨⟨⟨⟨(B 787),(B 788),(B 790),(B 791)⟩,⟨(B 792),(B 793),(B 794),(B 795)⟩,⟨(B 796),(B 797),(B 798),(B 799)⟩,⟨(B 800),(B 801),(B 802),(B 803)⟩⟩,⟨⟨(B 804),(B 805),(B 806),(B 807)⟩,⟨(B 808),(B 809),(B 810),(B 811)⟩,⟨(B 812),(B 813),(B 814),(B 815)⟩,⟨(B 816),(B 817),(B 818),(B 819)⟩⟩,⟨⟨(B 820),(B 822),(B 823),(B 824)⟩,⟨(B 825),(B 826),(B 828),(B 829)⟩,⟨(B 830),(B 831),(B 832),(B 833)⟩,⟨(B 834),(B 835),(B 836),(B 837)⟩⟩,⟨⟨(B 838),(B 839),(B 840),(B 841)⟩,⟨(B 842),(B 843),(B 844),(B 845)⟩,⟨(B 846),(B 847),(B 848),(B 850)⟩,⟨(B 851),(B 852),(B 853),(B 613)⟩⟩⟩,⟨⟨⟨(B 855),(B 856),(B 857),(B 858)⟩,⟨(B 859),(B 860),(B 861),(B 862)⟩,⟨(B 863),(B 864),(B 865),(B 866)⟩,⟨(B 867),(B 868),(B 869),(B 870)⟩⟩,⟨⟨(B 871),(B 872),(B 873),(B 874)⟩,⟨(B 875),(B 876),(B 877),(B 878)⟩,⟨(B 879),(B 880),(B 881),(B 882)⟩,⟨(B 883),(B 884),(B 885),(B 886)⟩⟩,⟨⟨(B 887),(B 888),(B 889),(B 890)⟩,⟨(B 891),(B 892),(B 893),(B 894)⟩,⟨(B 895),(B 896),(B 897),(B 898)⟩,⟨(B 899),(B 900),(B 901),(B 902)⟩⟩,⟨⟨(B 903),(B 904),(B 905),(B 906)⟩,⟨(B 907),(B 908),(B 909),(B 910)⟩,⟨(B 911),(B 912),(B 913),(B 914)⟩,⟨(B 915),(B 916),(B 917),(B 613)⟩⟩⟩,⟨⟨⟨(B 918),(B 919),(B 920),(B 921)⟩,⟨(B 922),(B 923),(B 924),(B 925)⟩,⟨(B 926),(B 927),(B 928),(B 929)⟩,⟨(B 930),(B 931),(B 932),(B 933)⟩⟩,⟨⟨(B 934),(B 935),(B 936),(B 937)⟩,⟨(B 938),(B 939),(B 940),(B 941)⟩,⟨(B 942),(B 943),(B 944),(B 945)⟩,⟨(B 946),(B 947),(B 948),(B 950)⟩⟩,⟨⟨(B 951),(B 952),(B 953),(B 954)⟩,⟨(B 955),(B 956),(B 957),(B 958)⟩,⟨(B 959),(B 960),(B 961),(B 962)⟩,⟨(B 963),(B 964),(B 965),(B 966)⟩⟩,⟨⟨(B 967),(B 968),(B 969),(B 970)⟩,⟨(B 971),(B 972),(B 973),(B 974)⟩,⟨(B 975),(B 977),(B 978),(B 979)⟩,⟨(B 980),(B 981),(B 983),(B 613)⟩⟩⟩,⟨⟨⟨(B 985),(B 986),(B 987),(B 988)⟩,⟨(B 989),(B 990),(B 991),(B 992)⟩,⟨(B 993),(B 994),(B 995),(B 996)⟩,⟨(B 997),(B 998),(B 999),(B 613)⟩⟩,⟨⟨(B 1000),(B 1001),(B 1002),(B 1003)⟩,⟨(B 1004),(B 1005),(B 1006),(B 1007)⟩,⟨(B 1008),(B 1010),(B 1011),(B 1012)⟩,⟨(B 1013),(B 1014),(B 1015),(B 613)⟩⟩,⟨⟨(B 1016),(B 1017),(B 1018),(B 1019)⟩,⟨(B 1020),(B 1021),(B 1022),(B 1023)⟩,⟨(B 1024),(B 1025),(B 1026),(B 1027)⟩,⟨(B 1028),(B 1029),(B 1030),(B 613)⟩⟩,⟨⟨(B 1031),(B 1032),(B 1033),(B 1034)⟩,⟨(B 1035),(B 1036),(B 1038),(B 1039)⟩,⟨(B 1040),(B 1041),(B 1042),(B 1043)⟩,⟨(B 1044),(B 1045),(B 1046),(B 613)⟩⟩⟩⟩⟩,(B 613),⟨⟨⟨⟨⟨(B 1047),(B 1048),(B 1049),(B 1050)⟩,⟨(B 1051),(B 1052),(B 1053),(B 1054)⟩,⟨(B 1055),(B 1056),(B 1057),(B 1058)⟩,⟨(B 1059),(B 1060),(B 1061),(B 1062)⟩⟩,⟨⟨(B 1063),(B 1064),(B 1065),(B 1066)⟩,⟨(B 1067),(B 1068),(B 1069),(B 1070)⟩,⟨(B 1072),(R Z4122 u42 42),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2678⟩,⟨Z3958,(R u127 (R (R Z3263 u95 95) u123 123) 127),(R Z4115 u42 42),(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4146 u114 114),Z3778,Z3837⟩,⟨Z3566,Z3641,Z2166,Z2051⟩,⟨(R u101 Z1938 101),Z1554,(R u12 Z460 12),(R Z352 u69 69)⟩,⟨Z3645,(R u57 Z2926 57),Z3652,Z3985⟩⟩,⟨⟨Z3997,Z3498,(R Z4001 u114 114),Z3510⟩,⟨(R Z1391 u123 123),(R u101 Z1933 101),Z1520,(R u12 Z470 12)⟩,⟨(R Z4155 u56 56),(R (R Z1445 u76 76) u84 84),Z346,Z4138⟩,⟨(R u127 (R u121 Z3144 121) 127),Z1537,(R u121 Z2979 121),(B 613)⟩⟩⟩,⟨⟨⟨(R (R Z1390 u95 95) u123 123),Z3816,(R u1 Z104 1),Z2205⟩,⟨(R u12 Z519 12),(R u57 Z1245 57),(R u101 Z1986 101),(R u101 Z1896 101)⟩,⟨Z1525,Z3665,Z4139,Z681⟩,⟨Z293,Z551,(R Z3996 u42 42),(R u20 Z945 20)⟩⟩,⟨⟨(R Z4071 u114 114),(R u37 (R u21 Z2716 21) 37),Z3399,Z671⟩,⟨Z1218,Z979,(R u101 Z1987 101),Z2045⟩,⟨(R (R Z3103 u123 123) u128 128),Z1235,Z3998,(R u85 Z1112 85)⟩,⟨(R u65 Z116 65),Z3505,Z3614,(R (R u36 Z1839 36) u44 44)⟩⟩,⟨⟨Z1228,(R u127 Z2428 127),(R u37 Z1962 37),Z2624⟩,⟨Z3098,Z3864,(R Z2219 u123 123),Z1556⟩,⟨Z3896,(R Z4119 u42 42),Z2770,Z1543⟩,⟨(R u65 Z31 65),(R (R Z1392 u95 95) u123 123),(R u57 Z2924 57),Z4044⟩⟩,⟨⟨(R u20 Z894 20),Z812,Z3422,Z2201⟩,⟨Z3735,(R Z3179 u64 64),(R Z2800 u114 114),Z2395⟩,⟨Z2567,Z1644,(R u85 Z1064 85),Z400⟩,⟨Z4148,Z719,Z3976,(B 613)⟩⟩⟩,⟨⟨⟨(R Z774 u95 95),Z4151,Z2375,(R Z4009 u56 56)⟩,⟨Z4035,Z3879,(R Z484 u42 42),(R u101 Z1935 101)⟩,⟨(R Z985 u84 84),Z4006,(R u57 Z2947 57),Z3897⟩,⟨(R u101 Z1889 101),(R Z1579 u63 63),Z3428,(R u12 Z522 12)⟩⟩,⟨⟨Z3331,Z1808,(R Z1180 u95 95),Z4092⟩,⟨(R u65 Z64 65),(R Z4046 u56 56),(R u101 Z1934 101),(R Z2482 u128 128)⟩,⟨Z1811,(R u121 Z1271 121),(R u57 Z2080 57),(R Z323 u5 5)⟩,⟨Z3443,Z2053,Z706,(R u121 Z2100 121)⟩⟩,⟨⟨(R u57 Z2917 57),(R Z2615 u59 59),Z4041,Z4074⟩,⟨Z1506,Z1341,Z2374,(R u127 Z2427 127)⟩,⟨(R (R Z1366 u28 28) u59 59),(R (R Z933 u84 84) u114 114),(R Z3205 u128 128),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z3910 u114 114),(R u12 Z518 12),(R Z695 u16 16),Z3964⟩⟩,⟨⟨(R u65 Z22 65),(R u101 Z1996 101),(R u127 Z2424 127),Z4012⟩,⟨Z505,(R Z1312 u28 28),(R u121 Z2106 121),Z3642⟩,⟨(R u85 (R u65 Z873 65) 85),(R u127 Z2852 127),Z3183,(R u57 Z3111 57)⟩,⟨(R Z3950 u42 42),Z3569,Z3318,(B 613)⟩⟩⟩,⟨⟨⟨(R u85 Z1106 85),Z503,(R Z4075 u56 56),Z292⟩,⟨(R u37 (R u21 Z2720 21) 37),Z2839,Z3861,(R (R u127 (R (R Z3262 u95 95) u123 123) 127) u128 128)⟩,⟨Z3916,(R u57 Z3112 57),Z3105,(R u20 Z944 20)⟩,⟨Z2046,(R u36 Z2655 36),Z2345,(B 613)⟩⟩,⟨⟨Z1501,Z3341,(R u101 Z1936 101),(R u21 Z1132 21)⟩,⟨(R Z2484 u128 128),Z3967,(R u121 Z2944 121),(R u57 Z2490 57)⟩,⟨(R Z298 u69 69),(R u37 Z2290 37),Z759,Z4059⟩,⟨Z3944,Z3593,(R u36 Z1774 36),(B 613)⟩⟩,⟨⟨Z4158,(R u101 (R u85 Z2742 85) 101),(R u65 Z69 65),Z2344⟩,⟨Z3823,Z2753,Z772,(R Z771 u95 95)⟩,⟨(R u21 Z1078 21),(R Z4042 u114 114),Z3658,(R u20 Z946 20)⟩,⟨Z3858,Z3467,Z4126,(B 613)⟩⟩,⟨⟨(R u12 Z513 12),Z1529,(R u57 Z2076 57),Z459⟩,⟨(R Z560 u76 76),(R Z2907 u128 128),Z3747,Z3175⟩,⟨(R u127 Z2416 127),Z528,Z287,(R u1 Z3 1)⟩,⟨(R Z2485 u128 128),Z286,(R u37 Z1970 37),(B 613)⟩⟩⟩⟩,⟨⟨⟨⟨Z3432,(R (R Z1655 u95 95) u128 128),Z2211,Z1544⟩,⟨(R u37 (R u21 Z2719 21) 37),(R u20 Z896 20),Z723,Z806⟩,⟨(R Z3102 u123 123),(R u12 Z473 12),Z4047,Z2339⟩,⟨(R u36 (R u20 Z2657 20) 36),(R u37 Z1959 37),Z3941,(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z954,(R u57 Z2953 57),Z2387,(R u101 Z1999 101)⟩,⟨Z3791,(R Z4095 u56 56),Z2607,Z4135⟩,⟨Z2551,(R u57 Z2925 57),Z1514,Z3979⟩,⟨Z1809,Z2009,Z3877,(R Z3977 u56 56)⟩⟩,⟨⟨(R u101 Z1998 101),Z1957,Z3756,Z3783⟩,⟨(R u1 Z102 1),(R (R Z2457 u16 16) u44 44),Z2626,Z3434⟩,⟨Z3951,Z1765,Z3873,(R u101 Z2304 101)⟩,⟨(R (R Z2195 u44 44) u59 59),(R u121 Z2973 121),Z2047,Z3915⟩⟩,⟨⟨(R Z4118 u42 42),Z1427,Z2343,(R u85 Z1110 85)⟩,⟨(R u12 Z471 12),Z2417,(R (R Z1654 u95 95) u128 128),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u36 Z1775 36),(R Z3970 u42 42),Z3660,Z2613⟩,⟨Z4073,(R Z2222 u123 123),(R u36 Z1728 36),(B 613)⟩⟩⟩,⟨⟨⟨Z1570,Z3911,(R u37 (R u1 Z1666 1) 37),Z2647⟩,⟨(R Z2645 u123 123),Z4063,Z2203,Z2426⟩,⟨Z465,(R u37 Z1907 37),Z1516,(R u37 Z2291 37)⟩,⟨(R u37 Z1913 37),Z512,Z2803,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨Z763,(R (R Z2191 u44 44) u59 59),(R u36 Z2022 36),Z3868⟩,⟨Z4130,Z4000,(R u127 (R u121 Z3132 121) 127),(R u101 Z1891 101)⟩,⟨Z2627,Z3418,(R u85 Z1062 85),(R u37 Z1879 37)⟩,⟨Z3909,Z3503,Z1470,Z1518⟩⟩,⟨⟨(R Z2910 u128 128),(R u36 (R u20 Z2667 20) 36),Z3649,(R Z2619 u59 59)⟩,⟨(R u21 Z1077 21),(R u12 Z517 12),Z2373,Z335⟩,⟨(R u65 Z21 65),(R u37 Z1961 37),(R Z773 u95 95),(R u127 Z3251 127)⟩,⟨(R Z3181 u64 64),(R u85 Z1103 85),(R (R Z2275 u76 76) u100 100),(R u20 Z1199 20)⟩⟩,⟨⟨Z3986,(R (R (R Z191 u76 76) u84 84) u100 100),Z3433,Z531⟩,⟨(R Z561 u76 76),Z3818,(R Z562 u76 76),(R u57 Z1248 57)⟩,⟨Z3764,Z284,Z3608,(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z270 u5 5),(R u101 Z1941 101),(R (R (R Z2460 u16 16) u44 44) u64 64),(B 613)⟩⟩⟩,⟨⟨⟨Z3615,(R Z669 u69 69),Z3524,Z982⟩,⟨(R Z694 u16 16),(R u101 Z2322 101),(R u65 Z67 65),Z2795⟩,⟨(R u85 (R u65 Z868 65) 85),Z2057,Z1370,Z403⟩,⟨(R u37 Z2281 37),(R Z3907 u42 42),Z1606,(R u101 Z1939 101)⟩⟩,⟨⟨Z1559,Z4085,Z3762,(R u85 Z1107 85)⟩,⟨(R u37 Z1908 37),(R Z4141 u114 114),(R Z4061 u56 56),Z2793⟩,⟨Z713,(R u36 Z1724 36),Z3859,Z1511⟩,⟨Z3898,(R u121 Z2940 121),(R (R (R u12 (R Z586 u4 4) 12) u16 16) u28 28),Z1515⟩⟩,⟨⟨Z4014,Z3545,(R (R u36 (R Z1842 u4 4) 36) u44 44),(R Z749 u16 16)⟩,⟨Z288,Z3412,Z1756,Z4128⟩,⟨Z2052,Z1958,(R Z4002 u114 114),Z1129⟩,⟨Z3460,(R Z1496 u95 95),Z926,Z743⟩⟩,⟨⟨Z4036,Z4127,Z491,(R (R Z1365 u28 28) u59 59)⟩,⟨Z3598,(R u127 Z2425 127),(R u121 Z2931 121),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,⟨Z538,(R u85 Z1066 85),Z3509,(R (R u20 (R Z1013 u4 4) 20) u28 28)⟩,⟨(R u20 Z990 20),Z1223,(R Z825 u76 76),(B 613)⟩⟩⟩,⟨⟨⟨Z1545,(R u65 Z25 65),Z1503,Z3971⟩,⟨(R Z3957 u56 56),(R Z2217 u123 123),(R u1 Z411 1),Z4076⟩,⟨Z2369,(R u85 (R Z1075 u69 69) 85),Z740,(R (R Z1363 u28 28) u59 59)⟩,⟨(R u85 Z1167 85),Z2468,(R Z3995 u42 42),(B 613)⟩⟩,⟨⟨(R u21 Z1140 21),Z3952,Z3547,(R u57 Z2918 57)⟩,⟨Z1294,(R u37 Z1873 37),(R Z2616 u59 59),Z556⟩,⟨(R u85 Z1060 85),Z3991,Z2214,(R u37 Z1911 37)⟩,⟨Z1447,Z690,Z2167,(B 613)⟩⟩,⟨⟨Z908,Z3863,Z3987,(R (R u127 (R (R Z3260 u95 95) u123 123) 127) u128 128)⟩,⟨(R u65 Z117 65),Z3158,(R u121 Z2976 121),(R u85 Z1168 85)⟩,⟨(R u37 Z1875 37),Z1510,(R (R Z1656 u95 95) u128 128),Z4089⟩,⟨Z1527,Z3912,Z2276,(B 613)⟩⟩,⟨⟨(R u121 Z2943 121),Z3821,(R u85 Z1104 85),Z4157⟩,⟨Z3810,Z4013,(R u127 (R u121 Z3143 121) 127),Z3755⟩,⟨Z1517,Z3972,(R u85 Z1065 85),Z3337⟩,⟨Z3947,Z3578,Z2356,(B 613)⟩⟩⟩⟩,⟨⟨⟨⟨Z3988,(R u121 Z2093 121),(R u37 Z1960 37),Z1646⟩,⟨Z1424,Z4050,(R u1 Z103 1),Z3954⟩,⟨Z3209,Z2329,(R u127 Z2841 127),Z647⟩,⟨Z2565,(R u20 Z2656 20),(R Z1311 u28 28),Z1507⟩⟩,⟨⟨Z4062,Z4149,(R (R Z4116 u42 42) u114 114),(R u37 Z1906 37)⟩,⟨Z3999,Z2794,Z2562,Z308⟩,⟨Z1337,Z554,Z2430,Z3436⟩,⟨Z3496,(R (R (R Z2697 u84 84) u100 100) u114 114),Z3904,(R u37 Z1909 37)⟩⟩,⟨⟨(R (R Z2274 u76 76) u100 100),(R u85 Z1493 85),Z3488,Z1338⟩,⟨(R Z4142 u114 114),(R Z2354 u42 42),Z2548,(R u21 Z1130 21)⟩,⟨Z3668,(R Z4057 u114 114),Z2361,Z2412⟩,⟨Z830,(R u12 Z462 12),(R u121 Z2102 121),Z3908⟩⟩,⟨⟨(R Z4145 u114 114),(R (R Z3099 u123 123) u128 128),(R u65 Z130 65),Z1355⟩,⟨(R u21 Z1461 21),Z3902,Z1339,Z3965⟩,⟨Z495,Z813,Z2639,Z3166⟩,⟨Z502,(R u37 Z2287 37),Z4056,(B 613)⟩⟩⟩,⟨⟨⟨Z811,(R Z4054 u42 42),(R u20 Z1188 20),Z980⟩,⟨(R u20 Z898 20),Z3445,(R Z3180 u64 64),Z634⟩,⟨(R u20 Z1187 20),(R Z3207 u128 128),(R (R Z1389 u95 95) u123 123),(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨Z1565,Z817,Z2064,Z3961⟩⟩,⟨⟨Z3610,Z88,Z402,(R (R u57 Z2929 57) u59 59)⟩,⟨Z4069,Z1905,Z3616,Z331⟩,⟨(R u21 Z1144 21),(R u127 Z2849 127),Z3860,Z1712⟩,⟨Z3508,(R u85 Z1156 85),Z4077,Z1550⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R u57 Z2955 57),(R Z2777 u56 56),(R u65 Z128 65)⟩,⟨(R u21 Z1456 21),(R u36 Z1771 36),Z2409,Z1256⟩,⟨Z1315,(R Z4129 u56 56),Z3052,Z4060⟩,⟨(R u65 Z71 65),Z818,Z2891,Z4152⟩⟩,⟨⟨(R u121 Z2933 121),Z1538,(R (R u20 (R Z1015 u4 4) 20) u28 28),Z3568⟩,⟨Z2168,(R (R Z3101 u123 123) u128 128),Z3750,Z4134⟩,⟨(R (R Z4144 u56 56) u114 114),Z1542,Z1336,Z2164⟩,⟨Z4165,(R Z559 u76 76),(R (R (R Z3073 u44 44) u59 59) u64 64),(B 613)⟩⟩⟩,⟨⟨⟨(R u85 Z1171 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z645,Z3546⟩,⟨(R u121 Z2942 121),Z2649,Z3742,(R u65 Z125 65)⟩,⟨Z708,Z2908,(R (R u20 (R Z1014 u4 4) 20) u28 28),(R u65 Z68 65)⟩,⟨(R u65 Z129 65),Z4070,(R u36 Z2029 36),(R u127 Z2420 127)⟩⟩,⟨⟨Z1433,(R u20 Z897 20),(R u57 Z2948 57),Z722⟩,⟨Z3718,(R u36 (R u20 Z2663 20) 36),Z1217,Z3317⟩,⟨Z3975,Z2391,(R u36 Z1819 36),(R u20 Z1193 20)⟩,⟨(R u101 Z1985 101),(R Z3953 u114 114),(R u21 Z1131 21),Z2366⟩⟩,⟨⟨Z3760,(R (R (R Z3074 u28 28) u59 59) u64 64),Z3966,Z3901⟩,⟨Z3758,(R (R u1 Z18 1) u5 5),(R u1 Z5 1),Z3564⟩,⟨Z557,Z1317,Z4058,(R u101 Z1895 101)⟩,⟨Z3458,Z1558,(R Z1310 u28 28),Z936⟩⟩,⟨⟨(R u121 Z1265 121),Z1504,Z721,Z558⟩,⟨Z2413,(R Z2906 u128 128),Z1313,Z956⟩,⟨(R Z2221 u123 123),Z2382,Z1305,Z2462⟩,⟨(R Z2804 u114 114),Z1296,Z2389,(B 613)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u36 Z1821 36),Z805,Z3413⟩,⟨(R u1 Z43 1),(R u127 Z2411 127),Z492,Z550⟩,⟨Z1288,(R u21 (R Z1059 u5 5) 21),(R Z4125 u114 114),(R u101 (R u85 Z2736 85) 101)⟩,⟨(R (R Z375 u4 4) u16 16),(R u37 Z1969 37),(R u36 Z1773 36),(B 613)⟩⟩,⟨⟨Z3618,Z2415,Z3746,(R (R u36 (R Z1844 u4 4) 36) u44 44)⟩,⟨(R u1 Z408 1),(R u57 Z2950 57),Z555,Z3328⟩,⟨(R (R (R Z3076 u28 28) u44 44) u59 59),(R u127 Z2418 127),(R (R Z378 u4 4) u16 16),(R u127 Z2414 127)⟩,⟨Z1541,Z3759,(R Z639 u5 5),(B 613)⟩⟩,⟨⟨Z724,(R u121 Z3138 121),(R u85 Z1069 85),(R (R (R (R Z3075 u28 28) u44 44) u59 59) u64 64)⟩,⟨Z2371,(R u121 Z2982 121),Z3792,(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z3184 u64 64),Z3974,(R u65 Z115 65),(R u36 Z2016 36)⟩,⟨(R u121 Z1277 121),Z504,(R u101 (R Z1904 u69 69) 101),(B 613)⟩⟩,⟨⟨(R (R Z2271 u76 76) u100 100),(R u20 Z899 20),Z2437,(R u121 Z2941 121)⟩,⟨(R Z4010 u56 56),Z3716,Z2020,Z343⟩,⟨(R Z2618 u59 59),Z4083,(R u21 Z1085 21),(R u21 Z1133 21)⟩,⟨(R u65 Z126 65),(R Z748 u16 16),(R u57 Z2951 57),(B 613)⟩⟩⟩⟩,⟨⟨⟨⟨(R u20 Z943 20),(R u57 Z1251 57),Z2367,(R (R u36 (R Z1843 u4 4) 36) u44 44)⟩,⟨(R Z4117 u42 42),(R u57 Z1239 57),(R u37 (R u1 Z1678 1) 37),(R Z4133 u114 114)⟩,⟨Z1182,Z3437,(R u20 Z2651 20),Z1076⟩,⟨Z2400,Z2362,Z3786,Z3651⟩⟩,⟨⟨Z3620,(R (R Z2193 u44 44) u59 59),Z2898,Z2332⟩,⟨(R Z775 u95 95),Z3449,Z2170,(R Z507 u76 76)⟩,⟨Z4055,(R u127 Z2850 127),Z3782,Z2897⟩,⟨(R u65 Z434 65),Z1128,Z2383,(R (R Z4120 u42 42) u56 56)⟩⟩,⟨⟨(R u37 Z1885 37),Z3589,(R Z4163 u56 56),Z2465⟩,⟨(R Z3914 u56 56),(R u127 Z2837 127),(R u57 Z2923 57),Z4043⟩,⟨Z2946,(R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44),(R u121 Z2934 121),Z1539⟩,⟨Z4048,(R u36 Z2650 36),(R Z2351 u42 42),Z401⟩⟩,⟨⟨Z4040,Z3666,(R u1 Z44 1),Z2435⟩,⟨Z3817,Z1643,(R u101 Z1995 101),Z2563⟩,⟨Z742,(R Z1653 u95 95),Z2299,(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z4065,Z4156,(B 613),(B 613)⟩⟩⟩,⟨⟨⟨(R Z640 u5 5),Z2250,(R u57 Z1242 57),(R u127 Z2840 127)⟩,⟨(R Z2408 u63 63),Z4034,Z3876,(R u57 Z2927 57)⟩,⟨(R Z2487 u128 128),(R Z1206 u56 56),(R u85 Z1159 85),Z2771⟩,⟨Z3820,Z3984,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R Z3973 u114 114)⟩⟩,⟨⟨Z720,Z2261,(R u1 Z45 1),Z1224⟩,⟨(R u57 Z2928 57),(R u101 (R u65 Z1692 65) 101),Z3644,(R (R u20 Z1011 20) u28 28)⟩,⟨(R Z4162 u56 56),(R u37 Z2278 37),(R (R Z1657 u95 95) u128 128),Z3978⟩,⟨Z2560,Z3384,Z3983,(R u37 Z2284 37)⟩⟩,⟨⟨Z309,Z3775,Z3903,Z3632⟩,⟨Z3500,Z3417,Z2386,Z3752⟩,⟨Z3653,Z4011,(R (R Z1446 u76 76) u84 84),Z2011⟩,⟨(R Z643 u5 5),Z4131,Z1500,(R u1 Z414 1)⟩⟩,⟨⟨(R Z2641 u123 123),Z3563,(R Z670 u69 69),(R u85 Z1061 85)⟩,⟨Z2368,(R u20 Z941 20),(R u21 Z1458 21),(R u36 Z1770 36)⟩,⟨(R u37 Z1910 37),Z883,Z4097,Z4007⟩,⟨Z622,Z1512,(B 613),(B 613)⟩⟩⟩,⟨⟨⟨(R u21 Z1449 21),(R u20 Z2662 20),(R (R Z932 u84 84) u114 114),(R Z2486 u128 128)⟩,⟨Z3946,Z1547,(R Z4081 u42 42),(R u121 Z2096 121)⟩,⟨(R Z776 u95 95),(R u12 Z521 12),(R (R (R u12 (R Z587 u4 4) 12) u16 16) u44 44),(R (R (R (R u12 (R Z591 u4 4) 12) u16 16) u28 28) u44 44)⟩,⟨Z2594,Z1358,Z2372,Z1782⟩⟩,⟨⟨Z707,(R (R Z1364 u28 28) u59 59),Z3955,(R u12 Z520 12)⟩,⟨Z334,(R Z4121 u42 42),Z2370,Z3959⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3514,Z3178,(R Z747 u16 16)⟩,⟨Z1326,(R Z824 u76 76),Z1513,(R Z4039 u42 42)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z2161,(R (R (R (R u12 (R Z590 u4 4) 12) u16 16) u28 28) u44 44),(R Z2911 u128 128)⟩,⟨(R u36 Z2018 36),Z1540,Z757,Z3721⟩,⟨Z405,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2255,(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3557,(R Z986 u84 84),(R Z4114 u42 42),Z3825⟩⟩,⟨⟨(R u12 Z515 12),Z1216,(R u21 Z1050 21),(R u21 Z1080 21)⟩,⟨(R Z4068 u42 42),Z3945,Z2333,Z2185⟩,⟨(R u21 Z1455 21),Z3813,Z3322,Z1421⟩,⟨Z1519,Z2252,(B 613),(B 613)⟩⟩⟩,⟨⟨⟨(R Z4137 u56 56),(R (R u127 (R (R Z3259 u95 95) u123 123) 127) u128 128),(R Z4087 u114 114),(R u121 Z2932 121)⟩,⟨Z35,(R u101 Z1932 101),Z2474,(R Z2646 u123 123)⟩,⟨(R Z2220 u123 123),Z2806,Z476,(R u121 Z2975 121)⟩,⟨Z819,Z4072,(R u121 Z1274 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u36 Z2661 36),Z1530,(R u21 Z1141 21),Z3654⟩,⟨Z2838,(R Z644 u5 5),Z3724,Z2886⟩,⟨(R u12 Z516 12),Z807,Z4004,(R Z506 u76 76)⟩,⟨(R Z2909 u128 128),Z3940,Z1810,(R Z2642 u123 123)⟩⟩,⟨⟨Z4124,(R Z2644 u123 123),(R u85 Z1111 85),(R Z4150 u56 56)⟩,⟨Z3375,(R u21 (R u1 Z849 1) 21),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z291⟩,⟨(R u65 Z19 65),(R u65 Z127 65),(R u101 Z2317 101),Z2147⟩,⟨(R (R u121 Z2945 121) u123 123),Z2365,(R Z4154 u56 56),Z4099⟩⟩,⟨⟨Z3397,Z709,(R u101 Z1937 101),Z3427⟩,⟨(R u65 Z65 65),(R u1 Z40 1),Z2379,(R u20 Z1194 20)⟩,⟨Z1561,(R u65 Z118 65),Z754,(R u121 Z2978 121)⟩,⟨(R (R Z3100 u123 123) u128 128),Z3874,(B 613),(B 613)⟩⟩⟩⟩⟩,(B 613)⟩
    exact refute (finish_target 6 217 (init4 good) pNeg okNeg)
