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
private def s2732225 : Store4 := (node (node (node (node (node (lf 57349) (lf 1581121) (lf 1139548161054703836) (lf 57349)) (node (lf 47830836371475) (lf 6510223437) (lf 3375461) (lf 47830836371475)) (node (lf 3691372583) (lf 9298167940976811278492) (lf 3691372583) (lf 3691372583)) (node (lf 11363716799950764785684) (lf 1958119) (lf 11363716799950764785684) (lf 11363716799950764785684))) (node (node (lf 2617434119) (lf 6912860231) (lf 3547567) (lf 2617434119)) (node (lf 87421711769747) (lf 14698602707) (lf 3408249) (lf 87421711769747)) (node (lf 1433773) (lf 15101321375) (lf 1433773) (lf 1433773)) (node (lf 100617260679318) (lf 1007699) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 86321394720901) (lf 1794253) (lf 3473717) (lf 86321394720901)) (node (lf 122606218076311) (lf 999917878962176198) (lf 1474612) (lf 122606218076311)) (node (lf 4228259887) (lf 123710025179297) (lf 4228259887) (lf 4228259887)) (node (lf 68723570860085) (lf 1024117) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 7674638256168252833928) (lf 6376005711) (lf 3195211) (lf 7674638256168252833928)) (node (lf 123705863954589) (lf 53332555816989) (lf 123705863954589) (lf 123705863954589)) (node (lf 11879702673) (lf 1612349146650951718) (lf 11879702673) (lf 11879702673)) (node (lf 106115557138589) (lf 136905574121688) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 1204359) (lf 1441187618913386528) (lf 1139544861982818492) (lf 1204359)) (node (lf 47832446984199) (lf 123709085573265) (lf 3539301) (lf 47832446984199)) (node (lf 6912532487) (lf 53332690001999) (lf 6912532487) (lf 6912532487)) (node (lf 9002857885867424759972) (lf 16040911023) (lf 9002857885867424759972) (lf 9002857885867424759972))) (node (node (lf 11208302727) (lf 127008023109831) (lf 3375401) (lf 11208302727)) (node (lf 837756402579759250) (lf 1098999269854691476) (lf 3506553) (lf 837756402579759250)) (node (lf 1417261) (lf 122609976598687) (lf 1417261) (lf 1417261)) (node (lf 136902151184565) (lf 679987) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 112711552966797) (lf 6241787981) (lf 3522871) (lf 112711552966797)) (node (lf 1318945) (lf 999917328870719638) (lf 1835104) (lf 1318945)) (node (lf 16040468655) (lf 1013431976446263456) (lf 16040468655) (lf 16040468655)) (node (lf 35738221912093) (lf 2040053) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 14161207443) (lf 14027448519) (lf 3359063) (lf 14161207443)) (node (lf 106113677893777) (lf 68725718491165) (lf 106113677893777) (lf 106113677893777)) (node (lf 1466419) (lf 1071984270166999238) (lf 1466419) (lf 1466419)) (node (lf 103915996946589) (lf 8389615707) (lf 103915996946589) (lf 103915996946589)))) (node (node (node (lf 10000343173) (lf 106115221553312) (lf 1949918) (lf 10000343173)) (node (lf 100615985488007) (lf 14027432081) (lf 3506535) (lf 100615985488007)) (node (lf 127005875364007) (lf 52232641437727) (lf 127005875364007) (lf 127005875364007)) (node (lf 1499191) (lf 16040927409) (lf 1499191) (lf 1499191))) (node (node (lf 13355835527) (lf 126458200121478) (lf 3506473) (lf 13355835527)) (node (lf 121508719730843) (lf 1761367) (lf 3416479) (lf 121508719730843)) (node (lf 7315365933) (lf 1843297) (lf 7315365933) (lf 7315365933)) (node (lf 136352328261812) (lf 2056403) (lf 136352328261812) (lf 136352328261812))) (node (node (lf 113811198713999) (lf 7315628109) (lf 3440961) (lf 113811198713999)) (node (lf 53328528793617) (lf 136354476007638) (lf 138548935098396) (lf 53328528793617)) (node (lf 1450033) (lf 1603345246266867780) (lf 1450033) (lf 1450033)) (node (lf 68723570810909) (lf 2007221) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 10537312403) (lf 16040714439) (lf 3318163) (lf 10537312403)) (node (lf 3557138469) (lf 14832853149) (lf 3557138469) (lf 3557138469)) (node (lf 12282405043) (lf 1941613) (lf 12282405043) (lf 12282405043)) (node (lf 35738356244535) (lf 2056411) (lf 35738356244535) (lf 35738356244535)))) (node (node (node (lf 13221601413) (lf 13758931077) (lf 3293443) (lf 13221601413)) (node (lf 819742003734659206) (lf 5839151123) (lf 3342703) (lf 819742003734659206)) (node (lf 162730271342600) (lf 123710025195679) (lf 162730271342600) (lf 162730271342600)) (node (lf 1396149973036613654) (lf 1007733) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 1122313) (lf 180325276237832) (lf 3309867) (lf 1122313)) (node (lf 8117414157133615890572) (lf 1540282755446259734) (lf 3383707) (lf 8117414157133615890572)) (node (lf 15906218149) (lf 12986944728738600452128) (lf 15906218149) (lf 15906218149)) (node (lf 16845856923) (lf 1126034062429536434) (lf 16845856923) (lf 16845856923))) (node (node (lf 7674566190327676371080) (lf 13758931085) (lf 3408201) (lf 7674566190327676371080)) (node (lf 53330676293661) (lf 16846119067) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362477613) (lf 1892455) (lf 4362477613) (lf 4362477613)) (node (lf 103916399665309) (lf 25233924212) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 12147990677) (lf 16040714383) (lf 3473761) (lf 12147990677)) (node (lf 303109) (lf 123709890863261) (lf 303109) (lf 303109)) (node (lf 12282388627) (lf 16980484269) (lf 12282388627) (lf 12282388627)) (node (lf 35738356146207) (lf 14020088513050675347516) (lf 35738356146207) (lf 35738356146207))))) (node (node (node (node (lf 141838207991812) (lf 35738356260913) (lf 1139548161054703804) (lf 141838207991812)) (node (lf 47832446984211) (lf 53331750395921) (lf 3391845) (lf 47832446984211)) (node (lf 6912598055) (lf 1826911) (lf 6912598055) (lf 6912598055)) (node (lf 11363716796102272647188) (lf 1958095) (lf 11363716796102272647188) (lf 11363716796102272647188))) (node (node (lf 4764917767) (lf 6912925767) (lf 3383707) (lf 4764917767)) (node (lf 102815008792731) (lf 14430134419) (lf 3424633) (lf 102815008792731)) (node (lf 1532077) (lf 14967070935) (lf 1532077) (lf 1532077)) (node (lf 106115288719541) (lf 1007667) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 95118293082253) (lf 1794255) (lf 3506485) (lf 95118293082253)) (node (lf 999887088878043286) (lf 999917878962176150) (lf 1490998) (lf 999887088878043286)) (node (lf 4228243495) (lf 1013431976714764496) (lf 4228243495) (lf 4228243495)) (node (lf 68723570860061) (lf 8389566517) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 1543675923) (lf 7449747535) (lf 3244363) (lf 1543675923)) (node (lf 106113677910161) (lf 68725987057741) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953460909) (lf 131407277777095) (lf 12953460909) (lf 12953460909)) (node (lf 139101174472885) (lf 136905574121656) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 9798992004) (lf 106115490054320) (lf 16779165918) (lf 9798992004)) (node (lf 100615985488019) (lf 14027448465) (lf 3359079) (lf 100615985488019)) (node (lf 56628540203047) (lf 53332690001951) (lf 56628540203047) (lf 56628540203047)) (node (lf 9002857885867424759956) (lf 16040714415) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 13355786375) (lf 118211393151111) (lf 3408169) (lf 13355786375)) (node (lf 981886983952621714) (lf 1098997070428668052) (lf 3539321) (lf 981886983952621714)) (node (lf 4094042157) (lf 14967038111) (lf 4094042157) (lf 4094042157)) (node (lf 105565532897460) (lf 2056437) (lf 105565532897460) (lf 105565532897460))) (node (node (lf 87420906365063) (lf 7315529805) (lf 3277119) (lf 87420906365063)) (node (lf 35736342749213) (lf 15101272279) (lf 1884262) (lf 35736342749213)) (node (lf 11745419407) (lf 1013430876934635680) (lf 11745419407) (lf 11745419407)) (node (lf 68723839311917) (lf 16712114357) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 7748434236364146507923) (lf 14966989007) (lf 3408215) (lf 7748434236364146507923)) (node (lf 123705863938193) (lf 15101305051) (lf 123705863938193) (lf 123705863938193)) (node (lf 3691421747) (lf 1071984270166999206) (lf 3691421747) (lf 3691421747)) (node (lf 139100905971885) (lf 8389615675) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 11074084997) (lf 1613893) (lf 16779165918) (lf 11074084997)) (node (lf 118208171532423) (lf 15101206673) (lf 3539303) (lf 118208171532423)) (node (lf 127005875298439) (lf 12913153249393756454942) (lf 127005875298439) (lf 127005875298439)) (node (lf 1396149973036711974) (lf 130857723298000) (lf 1396149973036711974) (lf 1396149973036711974))) (node (node (lf 11208417415) (lf 4765294601) (lf 3522857) (lf 11208417415)) (node (lf 6936696433977169445004) (lf 1540282755446358086) (lf 3441021) (lf 6936696433977169445004)) (node (lf 15906250925) (lf 1585320401457348688) (lf 15906250925) (lf 15906250925)) (node (lf 4228358203) (lf 2056371) (lf 4228358203) (lf 4228358203))) (node (node (lf 927837191354310790) (lf 14027432133) (lf 3522881) (lf 927837191354310790)) (node (lf 53330676293663) (lf 6376104027) (lf 100066161770526) (lf 53330676293663)) (node (lf 4362477615) (lf 1603345246266867748) (lf 4362477615) (lf 4362477615)) (node (lf 106115557187765) (lf 2039929) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 12147925139) (lf 13893165199) (lf 3375457) (lf 12147925139)) (node (lf 368677) (lf 15101305037) (lf 368677) (lf 368677)) (node (lf 12550840499) (lf 8389501005) (lf 12550840499) (lf 12550840499)) (node (lf 35738356244511) (lf 2056379) (lf 35738356244511) (lf 35738356244511)))) (node (node (node (lf 11074183301) (lf 13691822212) (lf 3350935) (lf 11074183301)) (node (lf 963857191810515078) (lf 1761491) (lf 3482023) (lf 963857191810515078)) (node (lf 162730942447624) (lf 15101321431) (lf 162730942447624) (lf 162730942447624)) (node (lf 101167352135846) (lf 958547) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 73733) (lf 180325276221448) (lf 3326251) (lf 73733)) (node (lf 1302559) (lf 122610110881991) (lf 1179664) (lf 1302559)) (node (lf 12684992653) (lf 1585320401457250336) (lf 12684992653) (lf 12684992653)) (node (lf 1126003273486450842) (lf 8389599349) (lf 1126003273486450842) (lf 1126003273486450842))) (node (node (lf 7674638247921714299016) (lf 15906611405) (lf 3424585) (lf 7674638247921714299016)) (node (lf 53330676293649) (lf 9224371956933029675162) (lf 53330676293649) (lf 53330676293649)) (node (lf 35737416605713) (lf 1612349146651181126) (lf 35737416605713) (lf 35737416605713)) (node (lf 139100906021045) (lf 25233924212) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 12147925125) (lf 8781650092566125265038) (lf 3490145) (lf 12147925125)) (node (lf 99517413499013) (lf 16980353229) (lf 99517413499013) (lf 99517413499013)) (node (lf 1482805) (lf 15906480301) (lf 1482805) (lf 1482805)) (node (lf 34638576148511) (lf 14020088513050675216444) (lf 34638576148511) (lf 34638576148511))))) (node (node (node (node (lf 1106053) (lf 1441187619047702560) (lf 1139548161054572732) (lf 1106053)) (node (lf 47830836371463) (lf 6510223377) (lf 3457381) (lf 47830836371463)) (node (lf 3691307015) (lf 53332690034775) (lf 3691307015) (lf 3691307015)) (node (lf 11363716799950764670996) (lf 1958063) (lf 11363716799950764670996) (lf 11363716799950764670996))) (node (node (lf 9597689991) (lf 5839052807) (lf 3490077) (lf 9597689991)) (node (lf 120407194837147) (lf 1098999269854691524) (lf 3449251) (lf 120407194837147)) (node (lf 1532079) (lf 14967070879) (lf 1532079) (lf 1532079)) (node (lf 136901614297269) (lf 811091) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 112710479126669) (lf 14631420108) (lf 3522869) (lf 112710479126669)) (node (lf 999887088878043278) (lf 972895731106496662) (lf 1572928) (lf 999887088878043278)) (node (lf 7449468967) (lf 1013431976714764448) (lf 7449468967) (lf 7449468967)) (node (lf 35738221977629) (lf 958517) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 10134659219) (lf 6375989319) (lf 3293515) (lf 10134659219)) (node (lf 123705863954577) (lf 53332555702301) (lf 123705863954577) (lf 123705863954577)) (node (lf 11879686289) (lf 128108608413863) (lf 11879686289) (lf 11879686289)) (node (lf 106115557073053) (lf 136905573990584) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 1409359877) (lf 106115490054304) (lf 2048238) (lf 1409359877)) (node (lf 118208171532435) (lf 15101206733) (lf 3408231) (lf 118208171532435)) (node (lf 10847144912193109417990) (lf 53332689936415) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 9002839869819446395028) (lf 16040960177) (lf 9002839869819446395028) (lf 9002839869819446395028))) (node (node (lf 10134610055) (lf 117661570228358) (lf 3424553) (lf 10134610055)) (node (lf 1286173) (lf 1098999269451923604) (lf 3219847) (lf 1286173)) (node (lf 7315267629) (lf 14966972575) (lf 7315267629) (lf 7315267629)) (node (lf 136351858475188) (lf 2007251) (lf 136351858475188) (lf 136351858475188))) (node (node (lf 96217938927759) (lf 6241755205) (lf 3375425) (lf 96217938927759)) (node (lf 53328528793629) (lf 16711885015) (lf 2031736) (lf 53328528793629)) (node (lf 16040452263) (lf 843875) (lf 16040452263) (lf 16040452263)) (node (lf 68723839311901) (lf 2072821) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 1220629) (lf 16040730831) (lf 3473751) (lf 1220629)) (node (lf 1008894837821505680) (lf 123709890977949) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 3959857203) (lf 1071983720075411622) (lf 3959857203) (lf 3959857203)) (node (lf 139100905906333) (lf 2072827) (lf 139100905906333) (lf 139100905906333)))) (node (node (node (lf 13221568645) (lf 630853) (lf 3227907) (lf 13221568645)) (node (lf 118209782210711) (lf 1728595) (lf 3211631) (lf 118209782210711)) (node (lf 126455515504774) (lf 12913148743045081579550) (lf 126455515504774) (lf 126455515504774)) (node (lf 1396149973036711958) (lf 130857723101360) (lf 1396149973036711958) (lf 1396149973036711958))) (node (node (lf 13355901063) (lf 180325276237892) (lf 3244331) (lf 13355901063)) (node (lf 8117288054694580748428) (lf 1540282755446358038) (lf 3506557) (lf 8117288054694580748428)) (node (lf 12684992677) (lf 12986944728738600452128) (lf 12684992677) (lf 12684992677)) (node (lf 12685107355) (lf 1859795) (lf 12685107355) (lf 12685107355))) (node (node (lf 114910844559501) (lf 14832738501) (lf 3547567) (lf 114910844559501)) (node (lf 35736342732817) (lf 14967087323) (lf 138553901154406) (lf 35736342732817)) (node (lf 3288719377) (lf 1603345245595533348) (lf 3288719377) (lf 3288719377)) (node (lf 106115557187741) (lf 25233924212) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 99516339626117) (lf 16040845519) (lf 3408225) (lf 99516339626117)) (node (lf 3557072901) (lf 16980386013) (lf 3557072901) (lf 3557072901)) (node (lf 12148170899) (lf 8389500973) (lf 12148170899) (lf 12148170899)) (node (lf 35738356211759) (lf 68726792364093) (lf 35738356211759) (lf 35738356211759)))) (node (node (node (lf 13221666949) (lf 1630279) (lf 3416479) (lf 13221666949)) (node (lf 32437673631771) (lf 1794259) (lf 3252619) (lf 32437673631771)) (node (lf 162730942431240) (lf 15101321423) (lf 162730942431240) (lf 162730942431240)) (node (lf 101167352135830) (lf 958515) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 139273) (lf 181425459019852) (lf 3375413) (lf 139273)) (node (lf 122606352326807) (lf 122610110881943) (lf 1277980) (lf 122606352326807)) (node (lf 8707709976289488437388) (lf 1585320401323032608) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1548349) (lf 991349) (lf 1548349) (lf 1548349))) (node (node (lf 7674638256168252850316) (lf 8707854109071898083468) (lf 3457353) (lf 7674638256168252850316)) (node (lf 88521357631633) (lf 1810525) (lf 88521357631633) (lf 88521357631633)) (node (lf 4362477585) (lf 1612349146651181094) (lf 4362477585) (lf 4362477585)) (node (lf 139100906021021) (lf 3080313) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 810733704834072708) (lf 1712209) (lf 3514795) (lf 810733704834072708)) (node (lf 11544076420) (lf 14832738461) (lf 11544076420) (lf 11544076420)) (node (lf 11363464594523139899412) (lf 1957999) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 34638307647519) (lf 14020088513050138345532) (lf 34638307647519) (lf 34638307647519))))) (node (node (node (node (lf 1204357) (lf 1441187619047604256) (lf 1139548160517701820) (lf 1204357)) (node (lf 47832447049751) (lf 15101206735) (lf 3506533) (lf 47832447049751)) (node (lf 6912663591) (lf 53332690034719) (lf 6912663591) (lf 6912663591)) (node (lf 103916265447573) (lf 16040911055) (lf 103916265447573) (lf 103916265447573))) (node (node (lf 10134560903) (lf 56630687948871) (lf 3227943) (lf 10134560903)) (node (lf 120409073885339) (lf 990910679371776148) (lf 3473785) (lf 120409073885339)) (node (lf 12483674284) (lf 14967038159) (lf 12483674284) (lf 12483674284)) (node (lf 136902151184567) (lf 811059) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 112710479093893) (lf 1679437) (lf 3359031) (lf 112710479093893)) (node (lf 999887088878010510) (lf 999917878962077846) (lf 1753174) (lf 999887088878010510)) (node (lf 11879702695) (lf 1013431976714698912) (lf 11879702695) (lf 11879702695)) (node (lf 68723839311925) (lf 16980582645) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 10403111059) (lf 7449862223) (lf 3342667) (lf 10403111059)) (node (lf 123708011454623) (lf 68725987057693) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953460881) (lf 131407143297191) (lf 12953460881) (lf 12953460881)) (node (lf 139101174472877) (lf 2056315) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 4630814725) (lf 106115489988768) (lf 2048222) (lf 4630814725)) (node (lf 118209782145171) (lf 123709085556881) (lf 3457383) (lf 118209782145171)) (node (lf 100617059360903) (lf 52232909938719) (lf 100617059360903) (lf 100617059360903)) (node (lf 9002857884217955877012) (lf 16040927441) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 11208351879) (lf 126457663250566) (lf 3457321) (lf 11208351879)) (node (lf 85837127663781805736280084) (lf 1098999269854576788) (lf 3391869) (lf 85837127663781805736280084)) (node (lf 4094009381) (lf 8265145767599913156766) (lf 4094009381) (lf 4094009381)) (node (lf 136352328261814) (lf 2056419) (lf 136352328261814) (lf 136352328261814))) (node (node (lf 113810124972175) (lf 7315497029) (lf 3408193) (lf 113810124972175)) (node (lf 35736342749201) (lf 16711950553) (lf 2064508) (lf 35736342749201)) (node (lf 16040452239) (lf 1884387) (lf 16040452239) (lf 16040452239)) (node (lf 68723570810925) (lf 16980549813) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 99516339626131) (lf 14966972615) (lf 3211615) (lf 99516339626131)) (node (lf 1351717) (lf 16980353243) (lf 1351717) (lf 1351717)) (node (lf 3959873587) (lf 16712016103) (lf 3959873587) (lf 3959873587)) (node (lf 9298023808194401632412) (lf 16980598971) (lf 9298023808194401632412) (lf 9298023808194401632412)))) (node (node (node (lf 11074117765) (lf 565253) (lf 3252619) (lf 11074117765)) (node (lf 118209782145159) (lf 6107619411) (lf 3285391) (lf 118209782145159)) (node (lf 162730942447652) (lf 15101321435) (lf 162730942447652) (lf 162730942447652)) (node (lf 1396146124410372118) (lf 130857454665904) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 13356032135) (lf 180324605132808) (lf 3260715) (lf 13356032135)) (node (lf 8117414157133615939732) (lf 1540278906820018198) (lf 3539325) (lf 8117414157133615939732)) (node (lf 11611185293) (lf 1585320401457348640) (lf 11611185293) (lf 11611185293)) (node (lf 12550824091) (lf 1728691) (lf 12550824091) (lf 12550824091))) (node (node (lf 6493974569610265067656) (lf 15906480325) (lf 3375433) (lf 6493974569610265067656)) (node (lf 53328528777233) (lf 14832853147) (lf 138555109113976) (lf 53328528777233)) (node (lf 35737416622097) (lf 1603345246266621988) (lf 35737416622097) (lf 35737416622097)) (node (lf 139101174472891) (lf 25233924212) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 10537312389) (lf 14966972559) (lf 3440993) (lf 10537312389)) (node (lf 434213) (lf 15101304989) (lf 434213) (lf 434213)) (node (lf 12550856883) (lf 16980484301) (lf 12550856883) (lf 12550856883)) (node (lf 35738356211743) (lf 14020088513050675347548) (lf 35738356211743) (lf 35738356211743)))) (node (node (node (lf 13221798021) (lf 5839118407) (lf 3514795) (lf 13221798021)) (node (lf 50029859676187) (lf 1728659) (lf 3375481) (lf 50029859676187)) (node (lf 163831125229612) (lf 123710025097375) (lf 163831125229612) (lf 163831125229612)) (node (lf 101167352037526) (lf 1007715) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 9195012228) (lf 1695949) (lf 3391797) (lf 9195012228)) (node (lf 87421577519247) (lf 119311441649815) (lf 1294366) (lf 87421577519247)) (node (lf 3288719399) (lf 123710025212065) (lf 3288719399) (lf 3288719399)) (node (lf 68723839311931) (lf 8121131061) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 7674638256168252850312) (lf 5436465223) (lf 3490121) (lf 7674638256168252850312)) (node (lf 106113677910173) (lf 68725987057755) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953460911) (lf 1612345298024710182) (lf 12953460911) (lf 12953460911)) (node (lf 106115557138605) (lf 136904835801273) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 1237015) (lf 6510223439) (lf 3539297) (lf 1237015)) (node (lf 1368103) (lf 16980353181) (lf 1368103) (lf 1368103)) (node (lf 11363716799950764785700) (lf 201218077605934) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 11732412989545260630046) (lf 14020088509751603462204) (lf 11732412989545260630046) (lf 11732412989545260630046))))))
set_option maxRecDepth 65536 in
private def p2732225 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136606581f70409 0x67226dc2230565 0x12c424144dd82e2 0x10241d584068907) (w 0x102625c8468880f 0x12ba26fc4b9088d 0x11d623a84e18962 0x86a271c3b10815)) (q (w 0xf3415282a9003a 0x6d405544e5853a 0xad20dac0b50172 0xeb415344e78752) (w 0xfb420042a7855e 0xaba1d6c3cd055f 0xd341ad42af878e 0x13ae1f6840489d3))) (q (q (w 0x1182276c4b1089d 0xf3c27544ef895a 0x12e423944f183c6 0x123c24d846c89e7) (w 0x13de1c0840c89eb 0xacc234c4f308d1 0x11ee23e847a8567 0x100a279c4ed087d)) (q (w 0x111c0c944f987da 0x13ee0b58182888f 0x5f60c2839d02f9 0x11920c2c41f0849) (w 0x47c11e843908e2 0x1cc0ba818a873b 0x10961de83d8883f 0x106e08f841b0875)))) (q (q (q (w 0xf6421f84b10941 0xa6c154443b89f6 0x13f61d3835489f7 0x10fa21dc3bf0875) (w 0x13cc10444b18962 0x14061b8840689ff 0x1144281c4a50945 0x122a283c3d70a0b)) (q (w 0x10e408f45098972 0x12ce25284b28873 0x12ba285c44d0409 0x12fa276c20509da) (w 0x3bc08b450d81a6 0x11dc252845a8a1f 0x102a22dc33b0472 0xf425d451187da))) (q (q (w 0x10d424e84148a27 0x7ac09345158006 0x10b6252842c8a2f 0x145a252c2dd0559) (w 0x11d41fd41db83b6 0x145e1cf835288eb 0x64a28cc1710319 0x11402c451b82d6)) (q (w 0x7740f681268a3b 0x7b60bb83b883bb 0xcda28fc0f7022d 0x13b41fd42b38566) (w 0x13ce279820489db 0x11d419b45218302 0xe5c099839288eb 0xaec1d583e08267))))) (q (q (q (q (w 0xf8215dc411081a 0x49a1c9c3c9059a 0x102c0a383e187e6 0x9a413783970266) (w 0xd9401b82bb045a 0x11f422f413386ce 0x46c11c8431045b 0xd9606f82108577)) (q (w 0x105620b84150005 0x82a20bc423088d 0x28c0614423828e 0x111e0b881888863) (w 0x1122219c4210865 0x108422244498842 0x111628a811e8843 0x146222fc37107ed))) (q (q (w 0x10d408f447d834a 0x14561d38192886b 0x49a231c4630479 0x76409341d383a6) (w 0x29416d41d983d2 0x62a28cc3f1064a 0x4d40c545238036 0x117624d845c826b)) (q (w 0x1372292c1a5088d 0x126c2174527834a 0x14a603f82b8885f 0x1032295c1f70331) (w 0x5ac0cb452d87da 0x14c61d482b68a5f 0xfea299c0f70231 0x6060c085358746)))) (q (q (q (w 0x107620e843f095e 0x10fe15c84690675 0xee2257c16500b9 0x60229bc29f02f2) (w 0x6061e184b50886 0x5fa221c4b90851 0x6dc1dc44b589e6 0x13bc23741b78372)) (q (w 0x104a0dcc315047a 0x574104431587e6 0x74e0ef81d28973 0xd4a277c213054d) (w 0xd6a279c183074e 0x17a29cc2b7074a 0x27c1ce453b809a 0xb3c1f2409d813a))) (q (q (w 0x26a29ec3c9013f 0x2e229fc007000a 0x148c29245418086 0x794093452382e2) (w 0xc8420741d583aa 0x15161d2835e8a87 0xd22247c49b091d 0x110c2454349850e)) (q (w 0x121624d84848887 0xf541fd84b30945 0x126e204849e8917 0x128e11183d50572) (w 0x12ce1ea849b0569 0xd522a3c0a30375 0x28c05b45498426 0x152e1e884c08147)))))) (q (q (q (q (q (w 0x15361b683af0819 0x74a11dc03d0475 0x88c1b041d382be 0x154602680c68a9f) (w 0x66a092c12503dd 0x7be1f6840d029a 0x114a09ac1350319 0xd341af445388aa)) (q (w 0x76a2a9c22308ab 0x10320f7c17103de 0xbc02b455587c2 0x39c10845578052) (w 0x156e019819a8ab3 0x75e0f381d7024d 0x81a0f3c3b30819 0xf822aec3d90a0a))) (q (q (w 0x157e208840f070a 0x158610881d30419 0x4de00b813701f9 0x11f2292c3cb0a49) (w 0x68c26e447d8796 0x148e0d285228ac7 0xa295c0870a55 0x10dc08f40038832)) (q (w 0x1066230823c823f 0x8f221bc4650479 0x12b420c423d88ce 0x109e24e84268833) (w 0xa08fc497023d 0x11c421b400388e2 0x11861e58522886f 0x13ca232c24109c9)))) (q (q (q (w 0x141c104446781ee 0x125e07b835688e3 0x127607b84fd02fd 0x1342256c31d0489) (w 0x1272268c1c5038e 0x12761e284b10906 0x13960fb80870329 0xaaa256c3170959)) (q (w 0xfb420744f38426 0xa64112841489fb 0xd0a291c2b50572 0x13622b2c31d050e) (w 0x5fa26cc1cd0a0e 0x84c15644ff89fe 0x62600d81888a0f 0x13841a9839f07ed))) (q (q (w 0xf921cfc3c10906 0x11122b3c3c9059a 0xcda081c1030212 0x5cc2a34109860e) (w 0xa8c046806a8a8f 0x1ae03780a102ea 0x129a046c0950339 0xc8c12240a1885e)) (q (w 0xfbe1f784048547 0xaa2253c0790551 0x4140cb456980f6 0x129603684a4820b) (w 0xab412c80190435 0x661e880790172 0x70c1f5c3eb07f5 0x15ae1bc84f88387))))) (q (q (q (q (w 0x15b60b881a30315 0x68c10581df0abd 0x15c61d3835e8adf 0x6660a0813f0331) (w 0xffa2b9c0950591 0x6fc1f545758256 0x15de071820e87d7 0xd6a011c02306bd)) (q (w 0x8a133c26504ce 0xe1429640218042 0x93412883568047 0x9461c08410849b) (w 0x8121abc29b0559 0x6822bcc1bf03e6 0x4b42ba457b8222 0x15d613f833a825b))) (q (q (w 0xab22bec3810825 0xf722bfc29b00f2 0x81a2c0c2090a0a 0x954180458383f2) (w 0xe0c28845858556 0x15aa2c3c3270a23 0x1722b5c3cf03d6 0x83a2c4c04f0516)) (q (w 0x162e06f855f02c6 0x16360a981590871 0x163e0b380e9041d 0x15be2b781630abd) (w 0x104a0ffc44b03fd 0xa6c164444b875e 0x164e1c2840c8b23 0x15522cac4430235)))) (q (q (q (w 0x15b22cbc16302be 0x15b61e881e100f2 0x86a2bbc1670aed 0x166615482ab04aa) (w 0x3f22cdc00700e6 0x6941e5844708c2 0xaac12a8244888f 0xe0c20844618552)) (q (w 0x167e22484928b3b 0x13b617381cd09d9 0x168614d82cd0551 0xd34083859506bd) (w 0xa0e141833c8b2b 0x49a2d1c2e7066d 0x2ca2d2c16302be 0x6522d3c18f026e))) (q (q (w 0x62a2d4c44d09be 0x5842aa41898312 0x11405c455582ca 0xddc17d83ac8b57) (w 0x584026805c85f7 0x6940f78446875b 0x1e40ec818a888f 0x100c09c85248317)) (q (w 0xf2c1f681ef088e 0xe5e2aa839683df 0x4de09b83b7031d 0x9fc11a82650675) (w 0x111e0ab85828807 0xf0410a837306a1 0x98c12f835a86e7 0x98e24a837e84bf))))))) (q (q (q (q (q (q (w 0xb02186c30d0675 0xe8424545258646 0x11dc28183d48aab 0x4cc1b54477866e) (w 0x71c1fc413386d2 0xdae138822e86d3 0x11ec254436386c6 0x14a2c1c3370a07)) (q (w 0x165a13bc277005a 0xd8c20545ad8702 0xcdc23482b486c7 0xefc17384768b5f) (w 0x82c1c684f888ef 0x75e296838503ae 0x1821c6c3a108e9 0x9cc02945b18086))) (q (q (w 0x15162a284da8b67 0x15e026814700ad 0x16d60b8855b0a4d 0x9dc04d802700b5) (w 0x16e05e82bd01da 0x452076c1e70335 0x13d41ad41e78066 0xb2c27d42778572)) (q (w 0x10242848538857b 0x51e0a3811489f7 0x101a29cc4570471 0x30405a45b785ea) (w 0xa5c2d740bd817a 0x16be16f83050183 0x4b60e5812d0411 0xaa22dcc4df093d)))) (q (q (q (w 0x761e482a5003a 0xd1a1c2c3850821 0x11c0da45bb8526 0x16f618e8410808f) (w 0xc8420845bf8706 0xe0c19684108b83 0x171621084888b87 0xb34161826f0589)) (q (w 0x171e16682c284df 0x95615482550555 0x6aa2c2c5850551 0x16a410241ab82f6) (w 0x17260ae82068b53 0xb0e16080350585 0xb1e049822b058d 0x172e0fb80d3040d))) (q (q (w 0x173614d82cd0585 0xd12162c0330589 0xebc09945cf81c2 0x16e41ec4133881a) (w 0x17461d18399032a 0xcca115c22b0591 0xec4161433384fa 0x175618d83428ba7)) (q (w 0xb6a2ebc29f0551 0x104216dc31707e2 0xf92135c26b04da 0xa84161426d8796) (w 0x176602280608797 0xe0c29645db8522 0x177e18583368bbb 0xdfa2f0c22f0581))))) (q (q (q (q (w 0xc7428845e3828a 0x179627381968a23 0x49c1f081d90a8d 0x179e0b281610a8f) (w 0x17a617c80450169 0x5c40d280790319 0x139c0ca45eb8792 0xa8615085248bdb)) (q (w 0x149614280d10675 0xae2082c0890209 0x17be111855309ea 0x17c617381cd08e9) (w 0x632136c1a504d9 0xc8427e45f3876e 0xdf418184108beb 0x17e61dd83d88bef))) (q (q (w 0x14022fdc2850679 0xec41564501837a 0x13be03684ee8bfb 0x13ca2ffc2ff0809) (w 0xf242d044f380da 0x16d60d285b48b43 0x15fa2e3c29b0b8d 0xa6c137457f87a2)) (q (w 0x15a61e8856884df 0x11922f4c0eb0bd1 0xf1424b42ef85de 0x125e1e8859a88cb) (w 0x13b2223c0cf088d 0xf440c544ed81b2 0x15561cd85548317 0x1362233c3c508cd)))) (q (q (q (w 0xd0402d44d98776 0x125e14f849680b7 0xd5221dc0f70875 0x166e1a680f7078a) (w 0x18061c3831d0815 0x6cc03180210889 0x45c0c1817f0282 0x10cc210851b032e)) (q (w 0x86083816b0892 0x8408b812b02fd 0x41c0b584330842 0x8400681828043) (w 0xd52006c16b0842 0xf1400684890466 0xd34083835f0232 0x137c20485e4801b))) (q (q (w 0x60c2e283548043 0x14541ae4063878a 0x4ae111835a822f 0xfb41dc4233869a) (w 0xde40f5840686b7 0xf54281833c83d7 0x1064237831286bb 0xde611182b68627)) (q (w 0x65e2a9859f032d 0xae21aec28506b9 0xbe41a343b988d2 0x120c2334407851a) (w 0xa3c1448244888b 0xcec124833688df 0x122616a832e8493 0x131a28ac27f0739)))))) (q (q (q (q (q (w 0x180e26685e5859a 0x8561ce821506a1 0x9121a8c0d90b45 0x157c29682d504ea) (w 0xf3c27c84f104b6 0x60a0f1c56b03c6 0x69c261816b01ee 0x118a0c1c4cd098a)) (q (w 0xab212dc309060a 0x46a16ac3d100f6 0x146a050c3db0142 0xa6c2f044f1820e) (w 0x79c0ce44f98b9a 0x87429441e78336 0xad228dc36d0342 0x152415645298106))) (q (q (w 0x4bc09883528a93 0x15ae07a817e825f 0x64a2a2c2230a89 0xdc16245718ae2) (w 0x10242848544858b 0xde01b822e8a8b 0x168e07b83c502fd 0x5fa018c031045d)) (q (w 0x5bc0c9416d82da 0x18160a2841a8327 0xcf228ac2df0a29 0x1392303c2e30502) (w 0x139e185808709ce 0x81a141c2e30505 0x10520abc15703ea 0x36c2e446098112)))) (q (q (q (w 0x182e01582c88b93 0x31c017814b0229 0xc842dd460d8342 0xdd61ba83f88c1f) (w 0x46408e813f0219 0x162c0f2855e821b 0xdd60e58374827f 0x78e26081e3099d)) (q (w 0x10d20b6c1c102d9 0xd820e0c1f303f2 0x7d421c4361820e 0x10e62b784c287f3) (w 0x162e1fd83a302fd 0x1042112c225056d 0x224112461186fa 0x184e06784ba844b))) (q (q (w 0xcba0f1c1e30989 0xcbe27e852d04ea 0x14b6192832d0489 0x12f403780750015) (w 0xd4e1b8835280df 0x49a143c287068d 0x13d41bc43478862 0x17ee06d85fa8863)) (q (w 0x91227ac4f50465 0x136a176c2ed05f2 0xa341a544f589ea 0x173e19085ce8697) (w 0xfe230ac0a50169 0xa1411d43f983e2 0xe461c885968477 0x79e0cd842303cd))))) (q (q (q (q (w 0x108e0be850108cd 0x772233c1610a75 0x3ac02f41dd8046 0x3c6078817e8a03) (w 0x13e229dc0e50c1d 0xf0c1b444f9859a 0x122e1dd848a86d3 0x320c1c3c50305)) (q (w 0x36284842f01ee 0xd1a217c3b30341 0x29406143478aa2 0x154606c84bc8187) (w 0xf3c0ed83ef024d 0x12c4241842283b7 0x12c422243cf81ee 0x108e0d3853c87df))) (q (q (w 0x68200dc01b054d 0x17fc25e444582d2 0x43607a810c8b2f 0x29405f846f00b1) (w 0x13e02780c6814b 0x29208fc11f03fd 0x86a052c04101c2 0x7142cb41ff84a6)) (q (w 0x16ea237c3cd037a 0x57408e459781d6 0x183e14b82b48bff 0x21620a80850a45) (w 0x162294c2990a51 0x1b428346178096 0x141e1e683cf093a 0x13be24e84ef02f9)))) (q (q (q (w 0xcba30cc16b0b45 0x14b420742ef85de 0x1512197c3ed05f6 0xe942a4461b820e) (w 0x17741224549852a 0x112420485ec8bbb 0xf6e1ed84ab093e 0x102427345ed877a)) (q (w 0x21c25f44e789be 0x187e29684fc8c3b 0x67407f807f0bdd 0x110c29946218336) (w 0x84c23244438aa6 0xec41b882ad08cb 0xe9c1a984008a67 0xf3428385a30762))) (q (q (w 0xd4e07b848305ea 0x6f42db85330809 0xf341e7806d06a6 0x1284210848305ea) (w 0x17140be43538956 0x9d613a8394879f 0x13f2200c3170af9 0x41c2a94405862e)) (q (w 0x7ac01181da8a0f 0xe6c2a4402385ea 0x3e410b835483b7 0x7ae1bb824481f3) (w 0xdf426d83a50255 0x17dc27d412b8606 0xbd60d383e4842f 0x17721aac4c50986)))))))) (q (q (q (q (q (q (q (w 0xd6e0b4835b053a 0x13f4168852d05dd 0xbbe1e982fb0562 0x16321bbc37d0465) (w 0x33425e44fb886e 0xf42ff452d866e 0x152606985de8a67 0x49a2dbc4e708e6)) (q (w 0xe2c208416182c2 0x148c04080848b8b 0x6409b80b8810b 0x7240ac8208826f) (w 0x56e0ad85808393 0x98a291c0830c11 0x8cc2a98419028a 0x98e28183dc828b))) (q (q (w 0x1302281c4e7093d 0xbbc1de83d706a6 0x12fa011c2ef0046 0x1462177c4110642) (w 0x2440d04353853a 0x10c6218835e8a33 0x14622eec30309b5 0xdac20841138226)) (q (w 0xa6c16582c08bbf 0x8340e985588bff 0x9c6138839483a7 0x2621dac3b506d9) (w 0xe641ff4099800a 0xbc41a9439987fa 0xafe15f823086a7 0x8f2078c1cf01e1)))) (q (q (q (w 0x1e415e41cf85be 0x16e40cc42bd87a2 0x16920ccc55d07b2 0x167c28343fd82ee) (w 0x88411a44f189e2 0x8bc164422184be 0x103c20883b10706 0x10f4006844084bf)) (q (w 0x15661758344801b 0x177a15ec2f70579 0x2541a3455d8636 0x68c2ad8562868f) (w 0x14d42d1455b82e2 0x12e229ac4b109c2 0x13842c544b981b6 0x41c297458b8962))) (q (q (w 0x6e00f801a8b3f 0x10fa00fc107032d 0x9120cbc30904fe 0x18a21fc2fd05e2) (w 0xbcc1a545b9869a 0x19403380b28697 0x2ae16b80aa8bbf 0xb5e1dd82e706b9)) (q (w 0xd7617380cd066d 0x82206bc0d705ad 0x16e206ac1cd01aa 0x342d142d781ee) (w 0xaa617882a88b73 0xc022dcc16b0b71 0x11a11fc23f0486 0x14a023c24105f2))))) (q (q (q (q (w 0x112c1b6414f829e 0xbe623d84868483 0x4ca03ec00500f9 0x4fa099c38106de) (w 0xff4105413f8656 0x8340af81d48417 0x8ba106c36501be 0x53a117c2a10796)) (q (w 0x98c19e414f84f2 0xb3414d82c084c7 0xa8606e834684f3 0xe72180c15d0b29) (w 0x1940054347860e 0x1f21b2c5cd0b8e 0xbc430a407d8012 0xdbe1f8840e86db))) (q (q (w 0xf2e27485e308a9 0xb3400e83650b41 0x9fc18643658536 0xff62c185f8861b) (w 0x1402225c0d90be1 0x57406a4487851e 0x504125839c81ab 0xfac104820507fe)) (q (w 0xea4112412d825a 0xcdc28a833a8283 0xd415f42258492 0x92e1e8841e8493) (w 0x11a078c3c301e1 0xf1c0eb4047800e 0x65e10f819683af 0x14b215fc3c30b15)))) (q (q (q (w 0x7d40cc43c78616 0xf461e085348333 0x8c209bc079026d 0xfc420042318aba) (w 0x496090812487d7 0xb4e1f482d307f5 0xfee17b82cf0b9d 0x175a161c31b0585)) (q (w 0xc642ac407180e2 0xf5c28285c88633 0xfc4192840e87ff 0x107e30284988803) (w 0x14060df816f0b51 0x137c20485310329 0x137e10c82a6832b 0x102a0b0c16502c1))) (q (q (w 0xee42a445058756 0x123c0a243b98616 0x12be02184ae891f 0x7b609383e103d9) (w 0xd9e16483670825 0x734096c12d0679 0x126c1bc451585ce 0x11402e437987aa)) (q (w 0x140e28183d88937 0xc228ac0d90a29 0xc741a4403184e6 0xa1e18e828684e7) (w 0x41212ac2d104a9 0xc9c15141058282 0xa8e109859a8283 0xb741fa8465054d)))))) (q (q (q (q (q (w 0x68e0d184c088cb 0x13020f3c20b03cd 0x15b4260420b8ade 0x16940ea80a28a5b) (w 0x30a051c0df02be 0x1b423240c3864a 0x3dc241839f07de 0x69e0d384c482bf)) (q (w 0x13ba192c1cb0835 0xf421cfc0f70962 0x8921f7c39f05ba 0x15e4104815902a6) (w 0x2ca104c30b01a6 0x76405c441b8156 0x5d4039818e88cb 0x5ac07b806282eb))) (q (q (w 0x13be182860e80c7 0xf2414d82cd0549 0x91421f84de8a63 0x14060f8850089bf) (w 0x85229ac3870b79 0xa41da412f825e 0xaa614e82a8842b 0xda61e0851706d1)) (q (w 0x151a026c04d0189 0x31602680b30086 0x15a403d801b0be5 0xc1417080c08037) (w 0x121425b83688183 0xf0c0bf84410842 0xbdc03842e1838e 0x7860f084c086d3)))) (q (q (q (w 0x13021dac1a90ac1 0xf9c22f41a98352 0x176222fc40b072a 0x130225bc0e902ce) (w 0xcb402741898312 0x145e1d585fc809f 0x9121a2c3170689 0x1041ab821906da)) (q (w 0x13021b6c0dd087e 0x1e426042bd857a 0x1566195855e8a93 0x15d220ec3c30839) (w 0x149c260455d8612 0x90c191822e8a4f 0x90e1c682b2845f 0xe361f482df08e9))) (q (q (w 0x148203cc07908c9 0x71427680d90746 0xb7429d43e98786 0x7a60f484c088cb) (w 0x130207dc0fb0981 0x1374260418d831a 0x6960d284c088eb 0x13020efc1df0981)) (q (w 0x1d4260418f831e 0x1ce03984c080eb 0x13020c3c1870981 0x5c4260407b80f6) (w 0x5ce0b984c082e3 0x6b20d8c17b0361 0x76426041ad82f6 0x11f623e84c083b3))))) (q (q (q (q (w 0x130226ec5630981 0x1ac2604135826a 0x14862bf84c080d7 0x130200cc0190981) (w 0x62c2604497892e 0x14ee2da84c08317 0x13022b1c5a70981 0x17ac26045618ac2)) (q (w 0x15b62f384c08ad3 0x130216ac2d50981 0x1bc26044398872 0x151e2a384c080df) (w 0x130209bc1370981 0x7bc26041d383a6 0x9b613684c083df 0x1302125c24b0981))) (q (q (w 0x5ec03e455b8ab6 0x5d60ba84c080fb 0x1302062c0c50981 0x129c260401b8036) (w 0xed61da84c082f7 0x151a03cc0790981 0xc92253c1d90a82 0x1340ec4325837e)) (q (w 0xe84225404d818a 0x38420340c58736 0x112428485708737 0x102a203c4ab093e) (w 0x17ba205c3f10646 0x101a225c0870616 0x18441b04407820e 0x2e21b0c49f0a12)))) (q (q (q (w 0x48c0f2841b8836 0xa0418384368983 0x1662183c33d066e 0x3dc0b6429f853e) (w 0x74a2a0c4ab0842 0xb9c24541d381ce 0x744173841c8adf 0x7be0d281ee883b)) (q (w 0x9540ce81b10a91 0x6761d583b10766 0x3ee0f480fb031d 0x9562b680410b11) (w 0x2e22b8c2fd0b55 0x26205cc04100ea 0x1dc1b64007800e 0xc1e18683068133))) (q (q (w 0x896112830d068d 0x16340a9830705c6 0x12ac229812c82a7 0x12a423d84a109c2) (w 0xc1e2e284a6825b 0x151a0b9c1730375 0x6ee233856d0b62 0xaea174c2e90625)) (q (w 0x21c01042bb820e 0x4f60b1813c8043 0x151c020801300ad 0x22c23e81350016) (w 0x14ec293819b00de 0x15e0b883c9034a 0x31c090804b0229 0x1032025c32b0542))))))) (q (q (q (q (q (q (w 0xbf40ce8079029a 0x13c12280450096 0x12e0b881a10186 0x2f20cec2d109bd) (w 0x16205ec32d087e 0x2c4135818f0026 0x13405f819d060e 0x2c0208353017a)) (q (w 0x254048808b00de 0x154402b854b0096 0x36406d850d0976 0x80406481710662) (w 0xbdc14a82d48027 0x133400a83bb06f2 0xc840268057014a 0x131c03f85f5099e))) (q (q (w 0x2c03a80ad012a 0xb5200ac08b0122 0x88c14a82370426 0x12a4116851306f2) (w 0xfec26683bb07ae 0x1fc2fa84cf05ee 0x131c04580910016 0x562658015012a)) (q (w 0x12e2a581a5013d 0xa5c2aa826705d1 0xeec1bc84a3074a 0xeec1eb849f0a12) (w 0x12f40e6804b099a 0x1fc04a84c7002a 0x133c05d84cb0192 0x183400984c90bea)))) (q (q (q (w 0x132406481710642 0xa3c24d40158026 0x104418b831d048a 0x51c08a814d0296) (w 0x13625e81710342 0x155a02bc2d90825 0x91204fc04302ca 0x29c2df82930a3a)) (q (w 0x27c1f0812702e6 0xa4017810f03b2 0x12f40b8804d0342 0x1361b78244805f) (w 0x121c02f84ad0512 0x12b40a4805680bf 0xa3c03c80b5036a 0x152417b800900aa))) (q (q (w 0x11425685968013 0xbdc02f800900b2 0xbc25e802d004e 0x12fc06580cf0976) (w 0x32400984c9002a 0x10c2ef841a8013 0x162013c12303d2 0xe2c13d402d8526)) (q (w 0x9141248289063a 0xda405b82db03b2 0x152c033806905ee 0xb402280410016) (w 0xfc15e853e805b 0x912016c4c9005a 0x1461f883e100a2 0x14fc023831b0826))))) (q (q (q (q (w 0x1442568412808f 0x11c00580670bd2 0x1bc013802d029e 0x1324064802f0012) (w 0x12ec06584bd0026 0x2600a84bf019e 0x942009c3030c41 0xb600480158642)) (q (w 0x26c01980350a99 0xbe01680090702 0x2dc1d5860105d9 0x184c25f40358ac6) (w 0xc5c18e82450bd2 0xd40ec83890822 0x5c4017806500ce 0xbe01680090192))) (q (q (w 0x12f401ac0cb097d 0xbe016802f008f 0xbb405583870629 0x10602080b90166) (w 0x1040ec83890821 0x33c005806f0976 0x23c18d80090192 0xbc0238035012e)) (q (w 0xb601684bf005a 0x254017c50d0991 0xd4c12a819c806b 0x1bc26480db0976) (w 0xbc089808b0016 0x2409980c902e2 0xd6056802d006a 0xd4020c5510991)))) (q (q (q (w 0x54020402d805a 0x4da00ac009008e 0x4440ec82f70a96 0xb406481710342) (w 0x91201ac0150012 0x12ec02784a705fa 0x2b4264806f01b6 0x15ec01780c90186)) (q (w 0x5401a802f0226 0x26004802d02e2 0x132200ac0290c2d 0x152c0ba402981b6) (w 0xd619482c6805b 0x13e2014c0290975 0x1dc26f40418266 0x1461e1816c808f))) (q (q (w 0x6a02ac54b02f5 0xa4425b401b8a96 0x1661e0837480af 0x129a02fc0770179) (w 0x57c1f7406581ba 0x1a616f810880cf 0x1be15f84a502f9 0x128427082d30259)) (q (w 0x12a423d833d04c2 0xeac03a80fa80ef 0x4cc26540758766 0x184012805c8117) (w 0x46008803e804b 0x432030c023099d 0x109c04280010076 0xbac17982448003)))))) (q (q (q (q (q (w 0x18e1a68062811f 0x31a04dc1a907c9 0x10cc28f40318062 0x141c2dc82030926) (w 0xad204fc10709e2 0x64a052c2b704ca 0x29e0ac858d07f2 0xb22055c26904e1)) (q (w 0x2ae055828b04ea 0x45a010c30b0041 0x14242558449020e 0xb0c2f040ad893e) (w 0x107c1e540b18636 0x5f2059c45509d2 0x1234210849d09e6 0xe5205ac0f70926))) (q (q (w 0x61a05bc28d06f6 0xd04108820f035a 0xe5412b82ad054a 0x9142d282f3051a) (w 0x14d41d583b107e6 0xe041f5825109ee 0xc6418f82448173 0x174c1b582c0817b)) (q (w 0xcac20784110762 0x1fc10e8590817f 0x12ac224859f06c2 0x67c1db83668187) (w 0x23604680950766 0x31e245813107ed 0x13618d85bf0099 0xc6c20883810995)))) (q (q (q (w 0x5640e584708197 0x172c2bc8153019f 0x24c11540fb81a6 0xd4417380768213) (w 0x1de254847b039a 0xce01b80330591 0x90201bc0d900ed 0xb2403f852f01fe)) (q (w 0x1de14d83870452 0xda086c2190a2d 0x7442b74113877e 0x48e27e84ce822f) (w 0x12ac21081c70c31 0xbf41298356825b 0x10ec25e839500da 0xf9c122811706f6))) (q (q (w 0x15f403b85050816 0x30c0b184cb0702 0x130c09684c50abe 0x48c1ee84ab0892) (w 0x11c430384fa80ef 0xbc18680690af2 0x12ac22983bf097e 0x71c1ee84a908f6)) (q (w 0x15cc06e80308187 0x12f425d80c3012a 0x13140e381130972 0xa6c1ee84ab08a6) (w 0x1602018c0770246 0x1a42bc860709f6 0x71c25f802f061a 0x6c409184c5011a))))) (q (q (q (q (w 0x11ec255845307a6 0xc403b83dd0952 0x1440aa839c8063 0x3bc1868069023a) (w 0x4f406485130976 0x12425f820f0b1e 0x45c25e813f03ca 0xdec12381630252)) (q (w 0x11ec25584210866 0xe0c12283dd0952 0x103c20883e707e2 0x132409180310abe) (w 0x6e410984028063 0xcec16e82df0a42 0x181c11682b104c6 0x1261ee84a908f6))) (q (q (w 0x3742a582550131 0x2c049860a80a3 0x12ec06e81bb00a2 0x1ac14d827d050a) (w 0x91401585da80ef 0x2c04981090592 0x324014856d00a2 0x1ac1a980770092)) (q (w 0xdc07d84bd097e 0x114c23d84c3098a 0xa6c1ee84ab0952 0x14609183bb0062) (w 0x87407480270591 0x84c11d82350976 0xa6c13182dd0a42 0x942d9408d8a92)))) (q (q (q (w 0x9c02184af0592 0x9f414284bb01d2 0x48414d8549011a 0x132a046c55f02c6) (w 0x117c1be8381015a 0x98c112827d03fa 0x23425e82e70386 0x58c09483bb0c0e)) (q (w 0x8b425084e10abe 0x10e42fc84a908f6 0x4e4055408d8176 0x15c4178802d048a) (w 0x152403c84c1004e 0x33425d84bd0086 0x2ec04680c901a2 0x77c0b181210536))) (q (q (w 0x35c25d40278abe 0x12fc09f8577097a 0x1442af81df004e 0xc92013c1230062) (w 0x16342c0820703f2 0x15e4186823d086e 0x181c255845300d2 0xb61ee84a908f6)) (q (w 0xb425f80770091 0xf740048037097a 0xc401383bb098a 0x9c0c884390246) (w 0x8c2013c4c90062 0xb0c2ff80cb06b2 0x9e01382cb0536 0x12f42a481e10ae1))))))))) (q (q (q (q (q (q (q (w 0xbec26740318976 0x9c1938323048a 0x71c2c685808087 0x91c21b8541098a) (w 0xefc1938323048a 0xcdc16f833b04fe 0xc0c1ee84a908f6 0x164a024c043004e)) (q (w 0x14c01f8011021a 0x114008c05d004a 0x12ec0b3805701d2 0xa1416e8049097a) (w 0xcec19b847704fa 0xc8c122832b0606 0x12a423d8027064e 0x1312021c04307ba))) (q (q (w 0xbf40084049805e 0xa440b38057008a 0x149406684bb097a 0x10c0648049097e) (w 0xc0c1ee84a908f6 0xc8c122832b0636 0x1312008c027064e 0x3a400c4043805a)) (q (w 0x11ec0f085250976 0xb7417384a9097a 0xa6c02183fd07aa 0xeec19584bf0606) (w 0x91417d8011099e 0x6601383270646 0x34406680310989 0x12fc00c80c9005e)))) (q (q (q (w 0x914195831b0022 0x132401383270646 0x912008c0270636 0xbec0a040198516) (w 0xc8c0f5402789fa 0xbe2c382af09fa 0xc607b83cf0b35 0x97c1d88033085d)) (q (w 0x4cc04a85c3081e 0x1b401884ca8067 0x71c29885a10426 0xb7426680438266) (w 0x12401384d68093 0xb7401784d480a3 0x12602881330092 0x25c162844505ad))) (q (q (w 0x84c036800b0356 0x741e480710ace 0xa6c29882cd0b42 0x14402482dd0402) (w 0x84c0368030803b 0xbc26885310b42 0x12402882dd003a 0xbe1958032803b)) (q (w 0x384143839b0489 0x9141f5822e8063 0xce2ea8565051a 0x1b417a80630985) (w 0xb342d083c90426 0xb7426584c50a62 0x762668133003a 0x132024c3270b39))))) (q (q (q (q (w 0x272019c03305e6 0x2bc19c81c904fe 0x61423d844f03f2 0x7140c0841d07d2) (w 0xd4005404d81b2 0x14609980be806b 0x14e2c382fb0489 0x1664230800704dd)) (q (w 0xb3411783c90536 0x340c140078266 0x1c03684cb0986 0xf242b3805105ea) (w 0x13142668133059a 0x12f417e8042801b 0x13240368247009a 0x2c423082450606))) (q (q (w 0x12426784bf0082 0x8bc0d58053005e 0xa6c16683c90ace 0x7400682010266) (w 0x774275400d899a 0xd4c018401d85fe 0x186c29c402f85ee 0xc6142803d0446)) (q (w 0x28a021c22308b5 0x12610785c3087e 0x36c01e82850085 0xb9c06282b28087) (w 0xf3400e404d81b2 0x70407a8084803b 0x1024102817f01e2 0x11fc23984530842)))) (q (q (q (w 0x212028c1c70786 0x118c20484b10ad6 0x181c2ae844d089e 0xc2c1c680510412) (w 0x2028c1c70786 0x118c204842d09b6 0x8242ae844d08a2 0x71c1e1830b071a)) (q (w 0x14e11182ba8003 0xb6c0db85370151 0x7a02bc29d07e2 0x130a02ec16b0c3a) (w 0xd2412240638846 0xb3c1a58319017a 0x1c607c810280d3 0x96c291803b0885))) (q (q (w 0x22c083800d098e 0x13342008245048e 0x6f42dc40778b86 0x1dc01884bb0aee) (w 0x22c0b5805d003e 0x131400684c7099a 0x8cc2fb83348063 0x115c22e850908f2)) (q (w 0x12ec17382850472 0x83407184bd0a26 0x76a03bc0c90446 0x67c241811500fa) (w 0x13d4244805b091a 0xe0c1c7813b0466 0x103409381d506fa 0x5dc0bc840f0b26)))))) (q (q (q (q (q (w 0x12fc18586210766 0x133c07b821100ee 0xf8c0f381d70722 0xc41aa84c3034e) (w 0x342638133098a 0x133404583c90662 0x16e14f800a8063 0x131a03cc08b0999)) (q (w 0x203ec00d013e 0xea417184db08d2 0x12fc18580510486 0xb9424740018a1a) (w 0xee4060819708da 0x1c2028c2230572 0x7cc0ac8545090a 0x12d427f843d0882))) (q (q (w 0xf1400684c70b46 0x2041ad834d01ee 0xc0c30f84bf00a2 0x13f42a884bd08de) (w 0x131c00e83ed05f6 0x4cc1a783c9001a 0x84c0374051899a 0x124c2468421093a)) (q (w 0xc2420781450762 0x342638303060a 0x1be07b84cd0792 0xfbc1cb83df01d9) (w 0x9dc23580ff06fa 0x131c11182b90bde 0x914148834d001a 0x1c626684010b86)))) (q (q (q (w 0xdc424282a304b9 0x3dc2d182e10882 0x5408a4081838e 0x1fc04081690342) (w 0x10fc02283ad00e2 0x12ec25e829101ba 0x91c0378043009a 0x4cc20085c3048a)) (q (w 0x342638223099a 0x133c0e3807d0986 0x133c0e3800100a2 0x88c03e83c500a2) (w 0x1e4018800d098e 0x1a407384c48003 0x34263808b00ba 0x8040d54015899a))) (q (q (w 0x562648191002a 0xbec28884050489 0x170405a83768063 0x3426385430762) (w 0x10e26682cf0792 0x1b41c184e30555 0x5f4109808f067e 0xf24258849d073e)) (q (w 0x11626682cf01ee 0xa940a282130441 0x136c1238295052e 0xd0c02b8303048a) (w 0x23a028c34d0aca 0xa4c07580510b7e 0x11ac24685330976 0x131c022842b08b2))))) (q (q (q (q (w 0x3dc1e4834f001a 0x4cc26582cf0086 0x912006c1c7099a 0xd2c139808f068a) (w 0x131416784c3001a 0xc426784cd00c6 0xb3c1e483e5002a 0x626680010992)) (q (w 0x41df82170945 0x93c1cc400d8446 0x5614082e3046a 0x4021c011098d) (w 0xfd41998394808b 0xb4403383ef06e2 0x128415883d30662 0xf54254847b00c2))) (q (q (w 0x14600083bf008a 0x91408880b703d9 0x132405c85bf0a36 0xec41d983f100a2) (w 0x103418183ab075e 0xf4c1c085ad0822 0x1141ea849f0812 0x132c2628001077e)) (q (w 0x1b428b84f680a3 0xf440be821305ba 0x108425080f7093a 0x132c1df83d50956) (w 0x40308051038e 0x17742084051808a 0x153c1af837d074a 0x4ac20640578446)))) (q (q (q (w 0x41c261842f081e 0x3403f805701fe 0xf5424f85090812 0x14400083bf008a) (w 0x3617181ce8003 0x52017c321005d 0x125424c8419064a 0xc1420381f506fe)) (q (w 0x186c111854f0612 0x142425084e1020e 0x17e4254822d093e 0xf40ae8052802b) (w 0x654285403d850a 0xb6069802c808b 0x5c40d080ff00ad 0xf6424f85090812))) (q (q (w 0x1462028c0010776 0x14e0008171021e 0x1540358035087d 0x10c201ac0010536) (w 0x41c00f83a70752 0x3c11b401f8446 0x115c214803b0232 0x11341d18416801f)) (q (w 0x3640e684ed040a 0x406e81ba8077 0x15e000818c80ab 0x68a02ec0010351) (w 0x40c740638002 0x1ae000854880cf 0x61a036c00100e5 0x403d406f8002))))))) (q (q (q (q (q (q (w 0x1ce000854a80e3 0x137203cc00102e1 0x409a407b8002 0x206000849680fb) (w 0x62a042c0010415 0x429d408d8002 0x24e0008560811f 0x15a204ac0010311)) (q (w 0x42b640978002 0x27600081e28133 0x9b204fc00103dd 0x412540a38002) (w 0x2ae000855a8153 0x14b2056c00108e9 0x40d240af8002 0x2d600083b48163))) (q (q (w 0x78200dc0010035 0x40e940bb8002 0x2fe0008254817b 0x22032c00100c9) (w 0x402540098002 0x26e000809a8097 0x452000c00100e9 0x2540054075824a)) (q (w 0x2a04ac0730152 0x92036c06d00e2 0x1410d81ff04b2 0xdcc17c8606804b) (w 0xd9411f804080e3 0x1f603e80fc8083 0x118c079824d018d 0x2f2054c3c1086a)))) (q (q (q (w 0x1f402b40bd80c6 0x66c03a809480af 0x2c403c8133011e 0x1f605784c480eb) (w 0x23e0df81f10409 0x341ce832502b5 0x89c026400d85be 0x42c09740958612)) (q (w 0x1140cb848107ea 0x16dc22585af0a02 0x21c0fb80d309ce 0x11611183c1069a) (w 0x114c270847b0a29 0x514249848d0922 0x36404a830500e2 0x88c1e0834d009a))) (q (q (w 0x23c0ab800c809b 0xa42fd82830aba 0x12ea006c3310976 0x66422380c90b76) (w 0xc3c02c8373073a 0xe9c0b783030622 0x7dc27283db0ba2 0x8c26783bd010e)) (q (w 0x2a014c4bd05ee 0x20400d82a7004a 0x12ec07184be8017 0x24c17380d7078e) (w 0x6e00884c7097a 0x2ec03580df0091 0x19c0a1850e804b 0x12e40d981bd023e))))) (q (q (q (q (w 0x1261de815d07fe 0x11c032805300b5 0x1ac03982a9087e 0x1542ed8018808f) (w 0x661a980dd0132 0xe1400b805f0a7d 0x1ac0468057015a 0x2c403c8073012e)) (q (w 0xef428184be802f 0x134a029c4c90086 0x8c2678053005a 0x852029c4c90086) (w 0x1cc02d85990056 0x12ac229800c8057 0xf7426784a908f6 0xaa006c0230992))) (q (q (w 0x2c1c0843f017e 0x640d782d10996 0x1ac00680dd0132 0x12f400883d30402) (w 0xf742678037002a 0x13240218023077a 0x132a005c4c300a6 0x1c09984c7008a)) (q (w 0x132426184bf099a 0x1e035801d099e 0x9c26783c10075 0x132c083844b098e) (w 0x12fc26681f70266 0x1c26484c3097a 0x141b18278800f 0xd41c9832b0002)))) (q (q (q (w 0x133426386030ab2 0xe4053811a8003 0x1124219800f0006 0x142404480830032) (w 0x88c00f84bb0926 0x41c000803d0a0e 0x130c26681330996 0xcac02040018992)) (q (w 0xc02684c68007 0x12f426681330996 0xcbc26780010992 0xfa000c00b000e) (w 0x11c05f804f0122 0x12425d80dd0032 0xb4401684bf019e 0x7403584cf077a))) (q (q (w 0x2403c819100e6 0x114c1e984c90022 0xe1ee84ab0866 0x18425e83bd006d) (w 0xf7426480030086 0x159c00b80748007 0xc26680b1013e 0x1052000c2010002)) (q (w 0xe841d280a901f2 0x12cc29481fb043e 0x40427785ed0572 0xef401080870616) (w 0x41425084e10906 0x12ac224849f0812 0x942624003884a 0x8c2678003097e)))))) (q (q (q (q (w 0x1bc1d88584800b 0x15dc00d84f70802 0x131416884cb0976 0x12fc00284bd01ae) (w 0x11ec26785070006 0x127c25480230a12 0x4421284c9098e 0xe261807307a6)) (q (w 0x17942258077097d 0x41c05a809b00ba 0x22c264809d098a 0x1cc2618003099a) (w 0xd7425e40038002 0x6a002c30b00fa 0x12fc262802500c6 0x133c254847b000a))) (q (q (w 0x13242638023084a 0x1600080030022 0x13142f280130109 0x1334058808b0146) (w 0xc03c8001000a 0x14fc03680568003 0x131c30180328007 0x136401440058086)) (q (w 0x120c255844908a6 0x1e1ee84a109c2 0x35424584650975 0x15f425e83e7039a) (w 0x1c25f8321005e 0x142426185070996 0x133c255849f08a6 0x1e002802307ba)))) (q (q (q (w 0x39425d85130601 0x112429584bf00d2 0x41c28382230926 0x130c26681330996) (w 0x1e0008005000e 0x40c03f82990149 0x154c02880f90166 0x24067834d0446)) (q (w 0x102425084830782 0x10c212849f0a12 0x58428980a08017 0x44409380b702a2) (w 0xfcc181851b01fe 0x13dc2088245075e 0x16fc03c838107d6 0xdf42bc82ee801b))) (q (q (w 0x3426582330016 0x127c22984090a12 0xf0402184250956 0xc402584cf099a) (w 0x1e00080070012 0x142428380b90995 0x261e983dd093e 0x24266805d0a79)) (q (w 0x1626184c5000a 0x1ec05580bd0005 0x1334262801100c6 0x1cc00280790096) (w 0x1000e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2732225 : (runProg 5 (evenMask 217) (s2732225,get4 s2732225 0) p2732225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h20 h28 h36 h42 h44 h56 h59 h63 h64 h76 h95 h114 h123 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u106 := (R (R (R Z3929 u12 12) u42 42) u76 76)
  have u50 := (R (R (R Z3932 u12 12) u76 76) u114 114)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u120 := (R (R (R Z3936 u12 12) u56 56) u76 76)
  have u52 := (R u50 (R u36 (R u20 Z2663 20) 36) 50)
  have good : Claims4 f s2732225 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1606,(R Z3205 u128 128),(R u1 Z3 1)⟩,⟨Z525,(R u36 Z2022 36),Z3775,Z525⟩,⟨(R u20 Z941 20),Z2379,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1311 u28 28),(R u127 (R u120 Z2837 120) 127),(R Z1311 u28 28),(R Z1311 u28 28)⟩⟩,⟨⟨(R u1 Z102 1),(R u36 Z1771 36),Z3339,(R u1 Z102 1)⟩,⟨Z645,(R u121 Z2102 121),Z3859,Z645⟩,⟨(R u85 Z1060 85),(R u127 Z2418 127),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u57 Z2924 57),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z284,(R u101 Z1891 101),Z3568,Z284⟩,⟨Z763,(R Z2217 u123 123),(R (R Z3923 u12 12) u76 76),Z763⟩,⟨(R u21 Z1131 21),Z2468,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1507,(R u57 (R u50 Z2951 50) 57),Z1507,Z1507⟩⟩,⟨⟨Z405,(R u37 Z1960 37),Z3663,Z405⟩,⟨Z807,Z2333,Z807,Z807⟩,⟨(R u120 Z1218 120),(R (R Z2619 u52 52) u59 59),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z1538,(R (R Z3099 u123 123) u128 128),Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1632 u28 28) u64 64),(R Z3210 u128 128),(R u65 Z25 65)⟩,⟨Z532,Z2046,Z3783,Z532⟩,⟨(R u20 Z946 20),Z2387,(R u20 Z946 20),(R u20 Z946 20)⟩,⟨Z1336,(R u127 Z2850 127),Z1336,Z1336⟩⟩,⟨⟨(R u65 Z117 65),Z1808,Z3508,(R u65 Z117 65)⟩,⟨(R Z665 u69 69),(R u106 Z2166 106),Z3863,(R Z665 u69 69)⟩,⟨Z1076,Z2426,Z1076,Z1076⟩,⟨Z1433,(R u57 Z2928 57),Z1433,Z1433⟩⟩,⟨⟨Z293,(R u37 Z1907 37),Z3579,Z293⟩,⟨Z777,(R Z2222 u123 123),(R (R Z3931 u12 12) u76 76),Z777⟩,⟨(R u85 Z1159 85),(R Z2486 u128 128),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1514,(R u121 (R u106 Z2975 106) 121),Z1514,Z1514⟩⟩,⟨⟨(R u65 Z447 65),(R u101 Z1985 101),Z3716,(R u65 Z447 65)⟩,⟨Z817,Z2349,Z817,Z817⟩,⟨Z1235,(R Z2641 u123 123),Z1235,Z1235⟩,⟨Z1543,(R u57 Z3111 57),Z1543,Z1543⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1657 u95 95) u128 128),(R (R u127 (R (R Z3262 u95 95) u123 123) 127) u128 128),(R u65 Z63 65)⟩,⟨Z555,(R u120 Z2053 120),Z3791,Z555⟩,⟨Z980,Z2400,Z980,Z980⟩,⟨Z1341,(R u120 Z2892 120),Z1341,Z1341⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1815 u97 97) u100 100),Z3514,(R u65 Z127 65)⟩,⟨Z707,Z2170,Z3875,Z707⟩,⟨(R u21 Z1085 21),Z2435,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R (R Z1446 u76 76) u84 84),(R u121 Z2940 121),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩⟩,⟨⟨Z336,(R u37 Z1913 37),Z3616,Z336⟩,⟨Z786,(R (R Z2274 u76 76) u100 100),Z3959,Z786⟩,⟨Z1182,(R (R u50 Z2562 50) u52 52),Z1182,Z1182⟩,⟨Z1519,(R u121 (R u106 Z2982 106) 121),Z1519,Z1519⟩⟩,⟨⟨(R u106 Z492 106),(R u101 Z1996 101),Z3756,(R u106 Z492 106)⟩,⟨(R u20 Z894 20),(R u106 Z2362 106),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u121 Z1265 121),Z2753,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1554,(R u127 (R u121 Z3143 121) 127),Z1554,Z1554⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u106 Z1756 106),Z3325,(R u65 Z68 65)⟩,⟨(R Z559 u76 76),(R u57 Z2080 57),Z3825,(R Z559 u76 76)⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),Z2412,(R (R (R u20 Z1013 20) u28 28) u52 52),(R (R (R u20 Z1013 20) u28 28) u52 52)⟩,⟨(R (R Z1366 u28 28) u59 59),(R u57 Z2915 57),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z141,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3524,Z141⟩,⟨Z723,(R (R Z2195 u44 44) u59 59),Z3881,Z723⟩,⟨(R u85 Z1109 85),(R Z2459 u64 64),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u85 Z1493 85),(R (R u121 Z2945 121) u123 123),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨Z401,(R u101 Z1938 101),Z3653,Z401⟩,⟨Z793,(R u101 Z2322 101),Z793,Z793⟩,⟨(R u20 Z1193 20),Z2594,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1532,(R (R (R (R Z3075 u28 28) u44 44) u59 59) u64 64),Z1532,Z1532⟩⟩,⟨⟨(R u106 Z504 106),(R u101 Z2000 101),Z3761,(R u106 Z504 106)⟩,⟨(R u50 (R u20 Z899 20) 50),Z2370,(R u50 (R u20 Z899 20) 50),(R u50 (R u20 Z899 20) 50)⟩,⟨(R u121 Z1277 121),(R u120 Z2794 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1561,(R Z3180 u64 64),Z1561,Z1561⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1608,(R Z3206 u128 128),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z528,Z2026,Z3776,Z528⟩,⟨(R u20 Z943 20),Z2382,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R Z1312 u28 28),(R u127 (R u120 Z2840 120) 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩⟩,⟨⟨(R u1 Z103 1),(R u36 Z1773 36),Z3341,(R u1 Z103 1)⟩,⟨Z647,(R u121 Z2106 121),Z3860,Z647⟩,⟨(R u85 Z1062 85),(R u127 Z2420 127),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1421,(R u57 Z2925 57),Z1421,Z1421⟩⟩,⟨⟨Z287,(R u101 Z1895 101),Z3569,Z287⟩,⟨(R Z773 u95 95),(R Z2219 u123 123),(R (R Z3924 u12 12) u76 76),(R Z773 u95 95)⟩,⟨(R u21 Z1140 21),(R Z2482 u128 128),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1510,(R u57 Z2953 57),Z1510,Z1510⟩⟩,⟨⟨(R u1 Z408 1),(R u37 Z1961 37),Z3665,(R u1 Z408 1)⟩,⟨Z811,Z2343,Z811,Z811⟩,⟨(R u120 Z1223 120),Z2626,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1539,(R (R Z3100 u123 123) u128 128),Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1654 u95 95) u128 128),(R (R u127 (R Z3258 u123 123) 127) u128 128),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z550,(R u120 Z2047 120),Z3784,Z550⟩,⟨Z954,Z2389,Z954,Z954⟩,⟨Z1337,(R u127 Z2852 127),Z1337,Z1337⟩⟩,⟨⟨(R u65 Z118 65),Z1809,Z3509,(R u65 Z118 65)⟩,⟨(R Z670 u69 69),(R u106 Z2167 106),Z3864,(R Z670 u69 69)⟩,⟨(R u21 Z1078 21),(R u127 Z2427 127),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R (R Z1441 u76 76) u84 84),(R u121 Z2931 121),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩⟩,⟨⟨Z331,(R u37 Z1908 37),Z3610,Z331⟩,⟨Z780,(R u106 Z2250 106),(R (R Z3933 u12 12) u76 76),Z780⟩,⟨(R u85 Z1167 85),(R Z2487 u128 128),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1515,(R u121 Z2976 121),Z1515,Z1515⟩⟩,⟨⟨Z455,(R u101 Z1986 101),Z3718,Z455⟩,⟨Z818,(R u106 Z2356 106),Z818,Z818⟩,⟨(R u57 Z1239 57),(R Z2642 u123 123),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1544,(R u57 Z3112 57),Z1544,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1712,(R u127 (R (R Z3263 u95 95) u123 123) 127),(R u65 Z64 65)⟩,⟨Z556,(R u120 Z2057 120),Z3792,Z556⟩,⟨Z982,(R Z2406 u63 63),Z982,Z982⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R u120 Z2906 120) u128 128),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z128 65),(R u36 Z1822 36),Z3515,(R u65 Z128 65)⟩,⟨Z718,(R (R Z2191 u44 44) u59 59),Z3876,Z718⟩,⟨(R u85 Z1106 85),(R (R Z2456 u44 44) u64 64),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u21 Z1449 21),(R u121 Z2941 121),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R Z352 u69 69),(R u101 Z1932 101),Z3619,(R Z352 u69 69)⟩,⟨Z787,(R u37 Z2278 37),Z3965,Z787⟩,⟨(R u20 Z1187 20),(R (R u50 Z2563 50) u52 52),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z1527,Z3052,Z1527,Z1527⟩⟩,⟨⟨(R u106 Z495 106),(R u101 Z1997 101),Z3758,(R u106 Z495 106)⟩,⟨(R u50 (R u20 Z896 20) 50),(R u106 Z2366 106),(R u50 (R u20 Z896 20) 50),(R u50 (R u20 Z896 20) 50)⟩,⟨(R u121 Z1268 121),(R u50 Z2770 50),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1556,(R u127 (R u121 Z3144 121) 127),Z1556,Z1556⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z1761 u97 97) u100 100) u114 114),Z3328,(R u65 Z69 65)⟩,⟨(R Z560 u76 76),(R u121 (R u106 Z2093 106) 121),Z3830,(R Z560 u76 76)⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R u127 Z2414 127),(R (R (R u20 Z1014 20) u28 28) u52 52),(R (R (R u20 Z1014 20) u28 28) u52 52)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u57 Z2917 57),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3525,(R u36 (R u20 Z157 20) 36)⟩,⟨Z724,Z2201,(R (R Z3895 u12 12) u76 76),Z724⟩,⟨(R u85 Z1110 85),(R (R Z2460 u44 44) u64 64),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R Z1496 u95 95),(R u57 Z2947 57),(R Z1496 u95 95),(R Z1496 u95 95)⟩⟩,⟨⟨Z402,(R u101 Z1939 101),Z3654,Z402⟩,⟨Z797,Z2325,Z797,Z797⟩,⟨Z1196,(R (R Z2615 u52 52) u59 59),Z1196,Z1196⟩,⟨Z1533,(R (R (R (R Z3076 u28 28) u44 44) u52 52) u59 59),Z1533,Z1533⟩⟩,⟨⟨(R u106 Z505 106),Z2009,Z3762,(R u106 Z505 106)⟩,⟨Z926,(R u106 Z2372 106),Z926,Z926⟩,⟨Z1288,(R u120 Z2795 120),Z1288,Z1288⟩,⟨Z1565,(R Z3181 u64 64),Z1565,Z1565⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1629 u28 28) u64 64),(R Z3207 u128 128),(R u65 Z19 65)⟩,⟨Z530,(R u36 Z2029 36),Z3780,Z530⟩,⟨(R u20 Z944 20),Z2383,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R Z1314 u28 28),(R u127 (R u120 Z2841 120) 127),(R Z1314 u28 28),(R Z1314 u28 28)⟩⟩,⟨⟨(R u65 Z115 65),(R u36 Z1774 36),Z3456,(R u65 Z115 65)⟩,⟨Z648,(R u106 Z2164 106),Z3861,Z648⟩,⟨(R u85 Z1066 85),(R u127 Z2424 127),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1424,(R u57 Z2926 57),Z1424,Z1424⟩⟩,⟨⟨Z288,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3570,Z288⟩,⟨(R Z774 u95 95),(R Z2220 u123 123),(R (R Z3925 u12 12) u76 76),(R Z774 u95 95)⟩,⟨(R u21 Z1142 21),(R Z2484 u128 128),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1512,(R u57 (R u50 Z2955 50) 57),Z1512,Z1512⟩⟩,⟨⟨(R u65 Z434 65),(R u37 Z1969 37),Z3668,(R u65 Z434 65)⟩,⟨Z812,Z2344,Z812,Z812⟩,⟨(R u120 Z1224 120),Z2630,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1540,(R (R Z3101 u123 123) u128 128),Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1655 u95 95) u128 128),(R (R u127 (R (R Z3259 u95 95) u123 123) 127) u128 128),(R u1 Z37 1)⟩,⟨Z551,(R u120 Z2051 120),Z3786,Z551⟩,⟨(R Z962 u17 17),Z2391,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1338,(R u120 Z2889 120),Z1338,Z1338⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1813 u97 97) u100 100),Z3510,(R u65 Z125 65)⟩,⟨Z671,(R u106 Z2168 106),Z3868,Z671⟩,⟨(R u21 Z1080 21),(R u127 Z2428 127),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R (R Z1444 u76 76) u84 84),(R u121 Z2933 121),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩⟩,⟨⟨Z334,(R u37 Z1910 37),Z3614,Z334⟩,⟨Z781,(R u106 Z2252 106),(R (R Z3937 u12 12) u76 76),Z781⟩,⟨(R u85 Z1168 85),(R u57 (R u50 Z2490 50) 57),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1516,(R u121 (R u106 Z2978 106) 121),Z1516,Z1516⟩⟩,⟨⟨Z459,(R u101 Z1987 101),Z3721,Z459⟩,⟨(R Z825 u76 76),Z2359,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨(R u57 Z1242 57),(R Z2646 u123 123),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1546,(R u127 (R u121 Z3132 121) 127),Z1546,Z1546⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u50 (R u36 Z1724 36) 50),Z3321,(R u65 Z65 65)⟩,⟨Z557,Z2064,Z3820,Z557⟩,⟨(R (R Z985 u81 81) u84 84),(R Z2408 u63 63),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R u120 Z2909 120) u128 128),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3521,(R u65 Z129 65)⟩,⟨Z719,(R (R Z2193 u44 44) u59 59),Z3878,Z719⟩,⟨(R u85 Z1107 85),(R Z2457 u44 44),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u85 Z1481 85),(R u121 Z2942 121),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z395,(R u101 Z1936 101),Z3620,Z395⟩,⟨Z791,(R u101 Z2304 101),Z4152,Z791⟩,⟨(R u20 Z1188 20),(R (R u50 Z2565 50) u52 52),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z1529,(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64),Z1529,Z1529⟩⟩,⟨⟨Z502,(R u101 Z1998 101),Z3759,Z502⟩,⟨(R u20 Z897 20),(R u106 Z2367 106),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u121 Z1271 121),(R u50 Z2771 50),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1558,Z3178,Z1558,Z1558⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1765,Z3331,(R u65 Z70 65)⟩,⟨Z621,(R u121 (R u106 Z2096 106) 121),Z3854,Z621⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R u127 Z2416 127),(R (R (R u20 Z1015 20) u28 28) u52 52),(R (R (R u20 Z1015 20) u28 28) u52 52)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u57 Z2918 57),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3563,(R u36 (R u20 Z160 20) 36)⟩,⟨Z757,Z2203,(R (R Z3918 u12 12) u76 76),Z757⟩,⟨Z1128,(R (R Z2461 u44 44) u64 64),Z1128,Z1128⟩,⟨Z1500,(R u57 (R u50 Z2948 50) 57),Z1500,Z1500⟩⟩,⟨⟨Z403,Z1957,Z3656,Z403⟩,⟨Z805,Z2329,Z805,Z805⟩,⟨(R u20 Z1199 20),(R (R Z2616 u52 52) u59 59),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1536,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z1536,Z1536⟩⟩,⟨⟨(R Z506 u76 76),Z2011,Z3763,(R Z506 u76 76)⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),(R u106 Z2373 106),(R (R (R Z932 u81 81) u84 84) u114 114),(R (R (R Z932 u81 81) u84 84) u114 114)⟩,⟨(R Z1309 u28 28),Z2806,(R Z1309 u28 28),(R Z1309 u28 28)⟩,⟨Z1570,(R Z3182 u64 64),Z1570,Z1570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1631 u28 28) u64 64),(R Z3208 u128 128),(R u65 Z21 65)⟩,⟨Z531,(R u120 Z2045 120),Z3782,Z531⟩,⟨(R u20 Z945 20),Z2386,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1326,(R u127 Z2849 127),Z1326,Z1326⟩⟩,⟨⟨(R u65 Z116 65),Z1782,Z3501,(R u65 Z116 65)⟩,⟨Z654,(R u106 Z2165 106),Z3862,Z654⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u127 Z2425 127),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1427,(R u57 Z2927 57),Z1427,Z1427⟩⟩,⟨⟨Z291,Z1905,Z3572,Z291⟩,⟨(R Z775 u95 95),(R Z2221 u123 123),(R (R Z3930 u12 12) u76 76),(R Z775 u95 95)⟩,⟨(R u85 Z1156 85),(R Z2485 u128 128),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1513,(R u121 Z2973 121),Z1513,Z1513⟩⟩,⟨⟨(R u65 Z443 65),(R u37 Z1972 37),Z3670,(R u65 Z443 65)⟩,⟨Z813,Z2345,Z813,Z813⟩,⟨(R u120 Z1228 120),Z2639,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1541,Z3105,Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1656 u95 95) u128 128),(R (R u127 (R (R Z3260 u95 95) u123 123) 127) u128 128),(R u1 Z45 1)⟩,⟨Z554,Z2052,Z3789,Z554⟩,⟨Z979,Z2395,Z979,Z979⟩,⟨Z1339,(R u120 Z2891 120),Z1339,Z1339⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1814 u97 97) u100 100),Z3512,(R u65 Z126 65)⟩,⟨Z694,(R u106 Z2169 106),Z3874,Z694⟩,⟨(R u21 Z1081 21),Z2430,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R (R Z1445 u76 76) u84 84),(R u121 Z2939 121),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩⟩,⟨⟨Z335,(R u37 Z1911 37),Z3615,Z335⟩,⟨Z785,(R u106 Z2261 106),(R (R Z3938 u12 12) u76 76),Z785⟩,⟨(R u85 Z1171 85),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1518,(R u121 Z2979 121),Z1518,Z1518⟩⟩,⟨⟨Z491,(R u101 Z1995 101),Z3752,Z491⟩,⟨Z883,(R u106 Z2361 106),Z883,Z883⟩,⟨(R u57 Z1248 57),(R u120 Z2678 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1550,(R u121 Z3138 121),Z1550,Z1550⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u50 (R u36 Z1728 36) 50),Z3322,(R u65 Z67 65)⟩,⟨Z558,(R u57 Z2076 57),Z3823,Z558⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u127 Z2411 127),(R (R (R u20 Z1011 20) u28 28) u52 52),(R (R (R u20 Z1011 20) u28 28) u52 52)⟩,⟨(R (R Z1365 u28 28) u59 59),(R (R u120 Z2910 120) u128 128),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3522,(R u65 Z130 65)⟩,⟨Z720,(R (R Z2194 u44 44) u59 59),Z3879,Z720⟩,⟨(R u85 Z1108 85),(R (R Z2458 u44 44) u64 64),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u85 Z1490 85),(R u121 Z2944 121),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨Z400,(R u101 Z1937 101),Z3652,Z400⟩,⟨Z792,(R u101 Z2311 101),Z4165,Z792⟩,⟨Z1190,(R (R u50 Z2567 50) u52 52),Z1190,Z1190⟩,⟨Z1530,(R (R (R (R Z3074 u28 28) u52 52) u59 59) u64 64),Z1530,Z1530⟩⟩,⟨⟨(R u106 Z503 106),(R u101 Z1999 101),Z3760,(R u106 Z503 106)⟩,⟨(R u50 (R u20 Z898 20) 50),(R u106 Z2368 106),(R u50 (R u20 Z898 20) 50),(R u50 (R u20 Z898 20) 50)⟩,⟨(R u121 Z1274 121),(R u120 Z2793 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1559,(R Z3179 u64 64),Z1559,Z1559⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u36 Z1770 36),Z3337,(R u65 Z71 65)⟩,⟨Z622,(R u121 (R u106 Z2100 106) 121),Z3858,Z622⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2417,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u57 Z2923 57),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R u101 Z1889 101),Z3564,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z761,Z2205,(R (R Z3919 u12 12) u76 76),Z761⟩,⟨(R u21 Z1130 21),Z2465,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1504,(R u57 Z2950 57),Z1504,Z1504⟩⟩,⟨⟨Z404,(R u37 Z1959 37),Z3658,Z404⟩,⟨Z806,Z2332,Z806,Z806⟩,⟨(R u120 Z1217 120),(R (R Z2618 u52 52) u59 59),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1537,Z3098,Z1537,Z1537⟩⟩,⟨⟨Z512,(R u36 Z2016 36),Z3764,Z512⟩,⟨Z936,(R u106 Z2374 106),Z936,Z936⟩,⟨(R Z1310 u28 28),(R (R (R Z2830 u53 53) u56 56) u63 63),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R Z1579 u63 63),(R Z3184 u64 64),(R Z1579 u63 63),(R Z1579 u63 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2732225 ok2732225)
