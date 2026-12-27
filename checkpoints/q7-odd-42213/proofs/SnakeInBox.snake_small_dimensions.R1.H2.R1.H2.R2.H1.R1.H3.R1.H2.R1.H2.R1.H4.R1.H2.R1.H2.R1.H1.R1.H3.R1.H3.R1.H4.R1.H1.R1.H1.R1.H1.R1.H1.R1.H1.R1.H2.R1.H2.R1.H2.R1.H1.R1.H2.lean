import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2715286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912769148) (lf 57349) (lf 57349)) (lf 7449600047) (lf 8781650092566125265038) (lf 132507192107217)) (node (node (lf 110512261177481) (lf 13422649416) (lf 110512261177481) (lf 110512261177481)) (lf 855785096552530086) (lf 999917328870719638) (lf 17248936127)) (node (lf 819738705199775878) (lf 12819325111) (lf 141302345490653) (lf 3342661)) (node (lf 100617059377319) (lf 114912455614661) (lf 9150666052579048063176) (lf 123155503644696))) (node (node (node (lf 872488965) (lf 12080144436) (lf 872488965) (lf 872488965)) (lf 7583703057) (lf 101553901283135817486237712) (lf 811091)) (node (node (lf 7674566190327676371080) (lf 15772418144) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1116994424628740264) (lf 68725987057741) (lf 17248952545)) (node (lf 1286173) (lf 1728707) (lf 1876069) (lf 3211615)) (node (lf 128105521160359) (lf 745539) (lf 62129722662989) (lf 117658213859356))) (node (node (node (lf 2617319431) (lf 123157516910646) (lf 2617319431) (lf 2617319431)) (lf 3959873587) (lf 8265082710607389065360) (lf 16712007864)) (node (node (lf 12147990681) (lf 16108052592) (lf 12147990681) (lf 12147990681)) (lf 12550824091) (lf 123709890863261) (lf 3178761)) (node (lf 88521156264080) (lf 8412634141899923931268) (lf 60480052543526) (lf 3219847)) (node (lf 1417379) (lf 7315529805) (lf 139104127590573) (lf 13422362654))) (node (node (node (lf 40133315338245) (lf 15435874371) (lf 40133315338245) (lf 40133315338245)) (lf 12416622771) (lf 1761367) (lf 68727664902204)) (node (lf 30238247673863) (lf 68723570810909) (lf 12913153249393756454942) (lf 3195179)) (node (lf 99517413531813) (lf 118210990497927) (lf 128108608659625) (lf 9664552976)) (node (lf 11879686309) (lf 5436465223) (lf 132507191861423) (lf 548899)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597608) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226791) (lf 44535523123217) (lf 132507057660081)) (node (node (lf 42333143965709) (lf 138551887888456) (lf 42333143965709) (lf 42333143965709)) (lf 855784546461073558) (lf 8255152219) (lf 16846151871)) (node (lf 1677901832) (lf 4161241136) (lf 141302345474257) (lf 3162443)) (node (lf 127004935774343) (lf 128106595147913) (lf 9150666052578913616040) (lf 15771828248))) (node (node (node (lf 4630814725) (lf 123157382692916) (lf 4630814725) (lf 4630814725)) (lf 97318390276241) (lf 132506252353743) (lf 2056419)) (node (node (lf 1237139) (lf 126459138850916) (lf 1237139) (lf 1237139)) (lf 1531963) (lf 12839366271999406604316) (lf 141303956250849)) (node (lf 10805813403) (lf 42336097181701) (lf 59380406452260) (lf 3342687)) (node (lf 101716168319113) (lf 1679555) (lf 68726792429645) (lf 10469859356))) (node (node (node (lf 4764917767) (lf 15772074038) (lf 4764917767) (lf 4764917767)) (lf 12148170899) (lf 5839151123) (lf 8389615675)) (node (node (lf 1482905) (lf 16913358972) (lf 1482905) (lf 1482905)) (lf 4094124085) (lf 16980353181) (lf 3277079)) (node (lf 303139) (lf 56630687899719) (lf 131407277777095) (lf 9663963152)) (node (lf 1532079) (lf 3984911095072614285324) (lf 9298240007368015970476) (lf 15435874334))) (node (node (node (lf 84122371432583) (lf 1597547) (lf 84122371432583) (lf 84122371432583)) (lf 1499191) (lf 51682885648454) (lf 141304224768189)) (node (lf 47832446984211) (lf 139100905971885) (lf 123710025162959) (lf 3326251)) (node (lf 125906229469349) (lf 127008023044231) (lf 136904835915977) (lf 138548129792016)) (node (lf 12684992677) (lf 7449731143) (lf 8855513644349823500462) (lf 13422362659)))) (node (node (node (node (lf 1597573) (lf 15302197348) (lf 1597573) (lf 1597573)) (lf 8781505959783715618958) (lf 62127843418185) (lf 9445818464107210014896)) (node (node (lf 43432789811215) (lf 14362173526) (lf 43432789811215) (lf 43432789811215)) (lf 101717107875993) (lf 14967087323) (lf 140754267390142)) (node (lf 10805780617) (lf 491568) (lf 1153045214564941984) (lf 3293515)) (node (lf 8486285992611741450374) (lf 1044945627757707400) (lf 876643) (lf 10469228572))) (node (node (node (lf 13221568645) (lf 15772057652) (lf 13221568645) (lf 13221568645)) (lf 1080961229026328744) (lf 114912724066449) (lf 1859763)) (node (node (lf 12013723795) (lf 136354743648356) (lf 12013723795) (lf 12013723795)) (lf 4228341811) (lf 123709890977949) (lf 3195139)) (node (lf 52231030431767) (lf 13758963909) (lf 1062977070778040484) (lf 3342701)) (node (lf 8560118009301034123428) (lf 1794255) (lf 110016824868412175078228012) (lf 138548935098396))) (node (node (node (lf 13355786375) (lf 13422362691) (lf 13355786375) (lf 13355786375)) (lf 6863008549520194945170) (lf 14698602707) (lf 2056411)) (node (lf 810733705035399300) (lf 68723570860061) (lf 53332690034775) (lf 3309861)) (node (lf 1368227) (lf 47834057990151) (lf 1071984270166999238) (lf 100065222246416)) (node (lf 1053944579064430754) (lf 14027432077) (lf 62129856897071) (lf 16643981342))) (node (node (node (lf 110511187370119) (lf 16643981379) (lf 110511187370119) (lf 110511187370119)) (lf 30239925518358) (lf 423386199232135190) (lf 1153060609606910140)) (node (lf 84023517546408279781031942) (lf 1135011022429847708) (lf 14967038159) (lf 3326257)) (node (lf 125906229436549) (lf 1646665) (lf 132506789388457) (lf 10939990040)) (node (lf 8707709976289488437388) (lf 14966989007) (lf 62129856716849) (lf 15301640227)))) (node (node (node (node (lf 1335443) (lf 16107503728) (lf 1335443) (lf 1335443)) (lf 62125695688721) (lf 62128917192777) (lf 9445818463007429755056)) (node (node (lf 1187857) (lf 138552827412566) (lf 1187857) (lf 1187857)) (lf 136901614280873) (lf 1810525) (lf 17249050865)) (node (lf 50029859676187) (lf 680003) (lf 1859683) (lf 3195229)) (node (lf 101716705222823) (lf 745549) (lf 1925347) (lf 100066027552796))) (node (node (node (lf 13221798021) (lf 12214362166) (lf 13221798021) (lf 13221798021)) (lf 1466419) (lf 123709085524113) (lf 141303956185273)) (node (node (lf 1253523) (lf 131956831289446) (lf 1253523) (lf 1253523)) (lf 12685107379) (lf 15101305037) (lf 3293443)) (node (lf 88521223381137) (lf 13490495621) (lf 1892455) (lf 3309935)) (node (lf 8560118009301034107016) (lf 1053962173398220994) (lf 139104396091597) (lf 12080021534))) (node (node (node (lf 13355901063) (lf 15033172035) (lf 13355901063) (lf 13355901063)) (lf 4026966066) (lf 1810643) (lf 68727732019261)) (node (lf 47830433718291) (lf 4094009373) (lf 53332689936415) (lf 3260711)) (node (lf 55528894341157) (lf 118211393167559) (lf 1071983720075411622) (lf 117657408552976)) (node (lf 7315267629) (lf 15906611405) (lf 132507192058063) (lf 12080021539))) (node (node (node (lf 110511187370117) (lf 117661166649416) (lf 110511187370117) (lf 110511187370117)) (lf 105015777091751) (lf 122060220809414) (lf 17249034479)) (node (lf 118207768879239) (lf 4228309039) (lf 53332622934096) (lf 3178821)) (node (lf 56628540203047) (lf 43985364631620) (lf 136905372803273) (lf 10201096216)) (node (lf 7449485359) (lf 13893165199) (lf 62129789599792) (lf 1335403))))) (node (node (node (node (node (lf 155653) (lf 12080971828) (lf 155653) (lf 155653)) (lf 11879702695) (lf 1712209) (lf 141303419363561)) (node (node (lf 110512261243017) (lf 15772221512) (lf 110512261243017) (lf 110512261243017)) (lf 855785096552530070) (lf 1794139) (lf 17248805055)) (node (lf 963853893275631750) (lf 12819292335) (lf 141302345490641) (lf 3227975)) (node (lf 127005338443943) (lf 128106595147973) (lf 9150666052579048063144) (lf 125354526933016))) (node (node (node (lf 2483101701) (lf 13087703092) (lf 2483101701) (lf 2483101701)) (lf 11216124826914795126800) (lf 123709085573321) (lf 811059)) (node (node (lf 7674638247921714299016) (lf 131956428636256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1116994424628740248) (lf 53332555702301) (lf 141304224751857)) (node (lf 32987295203340) (lf 1859779) (lf 59380406698052) (lf 3244383)) (node (lf 128104447402121) (lf 876635) (lf 62129722662957) (lf 123155772080156))) (node (node (node (lf 4764803079) (lf 125356540198966) (lf 4764803079) (lf 4764803079)) (lf 3691405331) (lf 8855446076609906966672) (lf 140754200363192)) (node (node (lf 1286297) (lf 16643981419) (lf 1286297) (lf 1286297)) (lf 16845856923) (lf 139103322218653) (lf 3227913)) (node (lf 123156108116120) (lf 1630279) (lf 56631426072614) (lf 83572547584016)) (node (lf 1532077) (lf 6241755205) (lf 130307497500845) (lf 14362001438))) (node (node (node (lf 40133852209157) (lf 15436636262) (lf 40133852209157) (lf 40133852209157)) (lf 12685090997) (lf 52232641470535) (lf 68727664771132)) (node (lf 47830433718279) (lf 95509714816837451367415836) (lf 12913148743045081579550) (lf 3244331)) (node (lf 95119098552453) (lf 127007083520135) (lf 136905372803303) (lf 15771762704)) (node (lf 12685025453) (lf 6376005711) (lf 16040911055) (lf 1597475)))) (node (node (node (node (lf 1106053) (lf 13423149128) (lf 1106053) (lf 1106053)) (lf 16040452263) (lf 62128917192783) (lf 141303419314353)) (node (node (lf 95117487743109) (lf 123159664394326) (lf 95117487743109) (lf 95117487743109)) (lf 101717107974313) (lf 6241869851) (lf 16040845503)) (node (lf 1677901832) (lf 507964) (lf 123709890896033) (lf 3195211)) (node (lf 127005875364007) (lf 1044949476249747652) (lf 1925227) (lf 131951596797976))) (node (node (node (lf 9463472261) (lf 125356405981236) (lf 9463472261) (lf 9463472261)) (lf 132503030833321) (lf 123709085573265) (lf 2056403)) (node (node (lf 1269907) (lf 15301697636) (lf 1269907) (lf 1269907)) (lf 4228358203) (lf 12839492372788972978204) (lf 1157563659344281824)) (node (lf 10805813389) (lf 55530236715013) (lf 130307766132901) (lf 3178861)) (node (lf 101716705222793) (lf 1794253) (lf 68726792429613) (lf 15771861020))) (node (node (node (lf 4765048839) (lf 131953610063926) (lf 4765048839) (lf 4765048839)) (lf 12550856883) (lf 1761491) (lf 2072827)) (node (node (lf 1286277) (lf 136355548954736) (lf 1286277) (lf 1286277)) (lf 4094124061) (lf 139103053652125) (lf 3293463)) (node (lf 319523) (lf 47833655336967) (lf 128108608413863) (lf 10939924496)) (node (lf 1925295) (lf 14027432133) (lf 9298226494919463764140) (lf 876574))) (node (node (node (lf 92918464454791) (lf 1925315) (lf 92918464454791) (lf 92918464454791)) (lf 30239992635415) (lf 51682885648406) (lf 141304224653533)) (node (lf 47830836371463) (lf 139100905971869) (lf 15101321431) (lf 3178801)) (node (lf 125905424130181) (lf 7896134315035445444742) (lf 136904835915945) (lf 85772107743256)) (node (lf 11611185293) (lf 7449862223) (lf 1974385) (lf 13423108168)))) (node (node (node (node (lf 1204359) (lf 15436415078) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 44535388905489) (lf 8892402629997261095088)) (node (node (lf 9961593105863934074886) (lf 15772336214) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 136901614297257) (lf 16846135515) (lf 140753462083774)) (node (lf 12416458905) (lf 1597507) (lf 9445746397716005126304) (lf 3342667)) (node (lf 8486322024707295297670) (lf 1044949476249747592) (lf 1007723) (lf 10940022812))) (node (node (node (lf 11074117765) (lf 131953475846196) (lf 11074117765) (lf 11074117765)) (lf 1080961229026328720) (lf 132506252353741) (lf 1728691)) (node (node (lf 14161207443) (lf 138553766936676) (lf 14161207443) (lf 14161207443)) (lf 4228341787) (lf 16980353243) (lf 3227907)) (node (lf 423355409148067854) (lf 125907840344261) (lf 1044961022799544484) (lf 3211631)) (node (lf 8560081976655523119240) (lf 1925327) (lf 139104396091621) (lf 286750))) (node (node (node (lf 10134610055) (lf 13423370312) (lf 10134610055) (lf 10134610055)) (lf 1482805) (lf 14430134419) (lf 2056379)) (node (lf 1237015) (lf 4094074925) (lf 53332690034719) (lf 3326245)) (node (lf 1466531) (lf 56630687883271) (lf 1071984270166999206) (lf 9664225296)) (node (lf 1417261) (lf 14832738501) (lf 13503521126143666798638) (lf 16912449566))) (node (node (node (lf 110512261111943) (lf 16644595832) (lf 110512261111943) (lf 110512261111943)) (lf 34088551759894) (lf 122609976631447) (lf 1153060609606779068)) (node (lf 100615582834835) (lf 1564735) (lf 1008928926708973774) (lf 3277117)) (node (lf 6641602578041397330052) (lf 44535120453701) (lf 136904835899593) (lf 11275534360)) (node (lf 1433647) (lf 16040730831) (lf 62129722499121) (lf 15302156388)))) (node (node (node (node (lf 1597587) (lf 16644374648) (lf 1597587) (lf 1597587)) (lf 3288702993) (lf 53331750363153) (lf 1007715)) (node (node (lf 44533509398537) (lf 125359358771296) (lf 44533509398537) (lf 44533509398537)) (lf 136901614280857) (lf 68725987057755) (lf 17249050849)) (node (lf 120409073885339) (lf 811075) (lf 6913040483) (lf 3244381)) (node (lf 97318121824393) (lf 876621) (lf 2056427) (lf 10469531676))) (node (node (node (lf 1105927) (lf 13087719478) (lf 1105927) (lf 1105927)) (lf 3691421747) (lf 132505178546321) (lf 17181909224)) (node (node (lf 1286291) (lf 136354877866086) (lf 1286291) (lf 1286291)) (lf 12685107355) (lf 16980386013) (lf 3318163)) (node (lf 123705863938201) (lf 125907571875973) (lf 56631493189671) (lf 3342703)) (node (lf 876591) (lf 1679437) (lf 139104396091565) (lf 12214255646))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (lf 3557179428) (lf 1728709) (lf 68727731888189)) (node (lf 17044108140551) (lf 8389107757) (lf 52232909938719) (lf 3309863)) (node (lf 55528894275589) (lf 127007486189767) (lf 132506789404901) (lf 123154966773776)) (node (lf 4094009381) (lf 15906480269) (lf 132507192058031) (lf 12080930868))) (node (node (node (lf 110512261111941) (lf 123158724870216) (lf 110512261111941) (lf 110512261111941)) (lf 105015777091735) (lf 122060220809366) (lf 17249034463)) (node (lf 118209782161559) (lf 4228309023) (lf 6510329948) (lf 3227973)) (node (lf 56628540137479) (lf 40136872591368) (lf 136905372803241) (lf 13087473688)) (node (lf 4228243495) (lf 16040845519) (lf 62129655382064) (lf 1925283))))) (node (node (node (node (node (lf 155655) (lf 12215189558) (lf 155655) (lf 155655)) (lf 12819243183) (lf 53331750412361) (lf 141303419347153)) (node (node (lf 7379382255801213173892) (lf 131954818023496) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 828762948696850582) (lf 6376104027) (lf 16846282975)) (node (lf 1253401) (lf 105015844192430) (lf 123710025113761) (lf 3293511)) (node (lf 100616656707719) (lf 110514274869385) (lf 8855486620552901755048) (lf 126454038577176))) (node (node (node (lf 4630585349) (lf 109963242962996) (lf 4630585349) (lf 4630585349)) (lf 97318524493969) (lf 132505178595529) (lf 679987)) (node (node (lf 7674638256168252850316) (lf 136354475212896) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1116994424628641944) (lf 68725987057693) (lf 141304224751841)) (node (lf 50581561647130) (lf 1613893) (lf 59380406698020) (lf 3277151)) (node (lf 101716705222821) (lf 12175328519692063703106) (lf 68727060930637) (lf 125354795368476))) (node (node (node (lf 4764852231) (lf 126456051843126) (lf 4764852231) (lf 4764852231)) (lf 12282405043) (lf 1728595) (lf 2056315)) (node (node (lf 12147957893) (lf 16644923512) (lf 12147957893) (lf 12147957893)) (lf 9224227824150620029082) (lf 16980353229) (lf 3293449)) (node (lf 123156108116112) (lf 47834058006599) (lf 60480052314150) (lf 85771570872336)) (node (lf 1925293) (lf 7315497029) (lf 139104127393965) (lf 15033171998))) (node (node (node (lf 40133852274697) (lf 876611) (lf 40133852274697) (lf 40133852274697)) (lf 12416622757) (lf 47834326425623) (lf 68726725247036)) (node (lf 47832447000599) (lf 139100906021045) (lf 123710025195735) (lf 3260715)) (node (lf 125905692598437) (lf 127008023109831) (lf 132506789404873) (lf 131951059927056)) (node (lf 11879686285) (lf 7449747535) (lf 16040911023) (lf 1335363)))) (node (node (node (node (lf 1204357) (lf 14362673238) (lf 1204357) (lf 1204357)) (lf 16040583343) (lf 53331750412305) (lf 141303419117745)) (node (node (lf 112710479126669) (lf 125358687682646) (lf 112710479126669) (lf 112710479126669)) (lf 101717107974297) (lf 6376087635) (lf 140754267521246)) (node (lf 204808) (lf 4161241136) (lf 1153045214564942032) (lf 3244363)) (node (lf 127005338427527) (lf 936859236700815496) (lf 893035) (lf 136349643374616))) (node (node (node (lf 1122437) (lf 126455917625396) (lf 1122437) (lf 1122437)) (lf 132503030800529) (lf 123709085556937) (lf 2056371)) (node (node (lf 1466515) (lf 15772450916) (lf 1466515) (lf 1466515)) (lf 4094124083) (lf 15101305051) (lf 3162371)) (node (lf 12684894365) (lf 11953832472922519257092) (lf 130307497435301) (lf 3260781)) (node (lf 128105521225897) (lf 1925325) (lf 110016382146554406048989228) (lf 131951865233436))) (node (node (node (lf 10134560903) (lf 136351656640566) (lf 10134560903) (lf 10134560903)) (lf 12282388627) (lf 1794259) (lf 16980599003)) (node (node (lf 1482909) (lf 138554572243056) (lf 1482909) (lf 1482909)) (lf 8389107771) (lf 9298167940976811278492) (lf 3178789)) (node (lf 417827) (lf 56629748359175) (lf 127008828350631) (lf 11275468816)) (node (lf 1532067) (lf 14832771277) (lf 1957999) (lf 1925150))) (node (node (node (lf 110510650499207) (lf 16107044931) (lf 110510650499207) (lf 110510650499207)) (lf 34088551858214) (lf 47834259308566) (lf 139104127525053)) (node (lf 47832447049751) (lf 139100905906333) (lf 15101321423) (lf 3211569)) (node (lf 125906229502117) (lf 8486430125394151096454) (lf 128108608430249) (lf 10200793112)) (node (lf 15906218149) (lf 7449731087) (lf 62129856946257) (lf 14362632278)))) (node (node (node (node (lf 1335431) (lf 1376363) (lf 1335431) (lf 1335431)) (lf 3288719377) (lf 62128917192781) (lf 9445818464107209818288)) (node (node (lf 113809185431687) (lf 131955757547606) (lf 113809185431687) (lf 113809185431687)) (lf 136901614297241) (lf 16846151899) (lf 137454927200446)) (node (lf 828750302635278472) (lf 565315) (lf 1153045214564843680) (lf 3178833)) (node (lf 97318121824421) (lf 1044949476249731208) (lf 1941739) (lf 11275567132))) (node (node (node (lf 1351813) (lf 136351522422836) (lf 1351813) (lf 1351813)) (lf 1080961229026295952) (lf 123709085556881) (lf 137454121795762)) (node (node (lf 10537345171) (lf 15435915366) (lf 10537345171) (lf 10537345171)) (lf 8254906427) (lf 14832853149) (lf 3252619)) (node (lf 423372451913875470) (lf 112713432342661) (lf 1062975421309026468) (lf 3244399)) (node (lf 8560118005452542083208) (lf 1794243) (lf 132507057823949) (lf 1335326))) (node (node (node (lf 13355835527) (lf 14362001475) (lf 13355835527) (lf 13355835527)) (lf 33538661834789) (lf 14698569875) (lf 16846119099)) (node (lf 17044108140563) (lf 4094074909) (lf 53332690001999) (lf 3211559)) (node (lf 1859747) (lf 98530627489893313900199942) (lf 1044962122311188646) (lf 13087408144)) (node (lf 3288703013) (lf 15906480325) (lf 13503516619794991923246) (lf 1376291))) (node (node (node (lf 92918464454789) (lf 16912449603) (lf 92918464454789) (lf 92918464454789)) (lf 105015777091763) (lf 118211661586583) (lf 1139548160517701820)) (node (lf 118207768879251) (lf 4228341815) (lf 1843297) (lf 3277119)) (node (lf 8412526040113556504708) (lf 44535120453641) (lf 136904835899561) (lf 98966247473176)) (node (lf 3288719399) (lf 14966972615) (lf 62129789829200) (lf 15435874339)))) (node (node (node (node (lf 873787397950718084) (lf 16912810108) (lf 873787397950718084) (lf 873787397950718084)) (lf 7583703085) (lf 62127843385361) (lf 1007699)) (node (node (lf 360297316978098184) (lf 126458870415456) (lf 360297316978098184) (lf 360297316978098184)) (lf 136901614182553) (lf 53332555816989) (lf 17249018097)) (node (lf 102265051635858) (lf 1614019) (lf 15504023779) (lf 3277149)) (node (lf 128104984289447) (lf 647235) (lf 1941613) (lf 13087506460))) (node (node (node (lf 1006706695) (lf 109963377180726) (lf 1006706695) (lf 1006706695)) (lf 3959857203) (lf 132506252353681) (lf 140754200363192)) (node (node (lf 1482899) (lf 138553901154406) (lf 1482899) (lf 1482899)) (lf 12819325107) (lf 15101304989) (lf 3326211)) (node (lf 123705863938193) (lf 15369609413) (lf 61029808136231) (lf 3252619)) (node (lf 10994736881380318609442) (lf 5436448837) (lf 132507057627309) (lf 548894))) (node (node (node (lf 1122313) (lf 15301640259) (lf 1122313) (lf 1122313)) (lf 4026966052) (lf 1810629) (lf 68726792364093)) (node (lf 30238650343447) (lf 8389107741) (lf 52232641437727) (lf 3326247)) (node (lf 10773132750418740527108) (lf 113812943986823) (lf 136904835916005) (lf 125353990062096)) (node (lf 7315234853) (lf 8707854109071898083468) (lf 16175194319) (lf 12214255651))) (node (node (node (lf 92919001391241) (lf 125357748158536) (lf 92919001391241) (lf 92919001391241)) (lf 101717107859607) (lf 118211594469526) (lf 17249034431)) (node (lf 118209782145171) (lf 4228243487) (lf 6510329936) (lf 3260741)) (node (lf 10846928735012479320070) (lf 43985364631560) (lf 132506789159081) (lf 109961363914776)) (node (lf 3154436111) (lf 14966972559) (lf 132507192107241) (lf 16107462768))))) (node (node (node (node (node (lf 548871) (lf 1376323) (lf 548871) (lf 548871)) (lf 16040468655) (lf 62127843434569) (lf 141303419347121)) (node (node (lf 15944059559941) (lf 136352864600136) (lf 15944059559941) (lf 15944059559941)) (lf 855785096552431766) (lf 6241869907) (lf 16846282943)) (node (lf 204822) (lf 4228358193) (lf 141302345490593) (lf 3342663)) (node (lf 127005875314855) (lf 128107132035271) (lf 9150634525732254580904) (lf 10201423896))) (node (node (node (lf 2483134469) (lf 117659824472116) (lf 2483134469) (lf 2483134469)) (lf 132503030849705) (lf 114912858284177) (lf 67076786634802)) (node (node (lf 7674638256168252850312) (lf 138553498501216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1116994424494424216) (lf 68725718491165) (lf 141304224686305)) (node (lf 50581561647116) (lf 55530505183301) (lf 55531914428452) (lf 3318163)) (node (lf 97318121808009) (lf 1695949) (lf 68727060930605) (lf 126454307012636))) (node (node (node (lf 2617434119) (lf 12214689846) (lf 2617434119) (lf 2617434119)) (lf 12550840499) (lf 6107619411) (lf 8389615707)) (node (node (lf 1253509) (lf 16912449643) (lf 1253509) (lf 1253509)) (lf 1548349) (lf 14832738461) (lf 3211535)) (node (lf 1335331) (lf 56630151028807) (lf 128108608643271) (lf 9663922192)) (node (lf 1433763) (lf 7315628109) (lf 8855504637150434525356) (lf 15301640222))) (node (node (node (lf 9740205138888510980100) (lf 1925187) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 846777897163571364) (lf 52232641372183) (lf 141304224768221)) (node (lf 47830836371475) (lf 139100906021021) (lf 15101321435) (lf 3309867)) (node (lf 99517145063557) (lf 127007486173319) (lf 132506789404841) (lf 136349106503696)) (node (lf 15906250925) (lf 6375989319) (lf 131407143362735) (lf 1597603)))) (node (node (node (node (lf 1335429) (lf 15033761888) (lf 1335429) (lf 1335429)) (lf 16040452239) (lf 53331750395977) (lf 9445818464107210014928)) (node (node (lf 918828892453707908) (lf 126458199326806) (lf 918828892453707908) (lf 918828892453707908)) (lf 136901614297269) (lf 4501428942933745877018) (lf 140754267521214)) (node (lf 10805780631) (lf 507952) (lf 1013431976714698912) (lf 3260747)) (node (lf 127005875298439) (lf 8560226109437932765320) (lf 909419) (lf 138548666662936))) (node (node (node (lf 11074084997) (lf 12080472116) (lf 11074084997) (lf 11074084997)) (lf 797232803100295312) (lf 132505178579145) (lf 1859795)) (node (node (lf 1728659) (lf 131956697071716) (lf 1728659) (lf 1728659)) (lf 4094124059) (lf 139103322218715) (lf 3187075)) (node (lf 34636696870935) (lf 11953940561512599404548) (lf 1062977070778040516) (lf 3309933)) (node (lf 6789194545579406164104) (lf 1695939) (lf 110016824881924623630434348) (lf 136349911810076))) (node (node (node (lf 11208302727) (lf 138550679928886) (lf 11208302727) (lf 11208302727)) (lf 12550824083) (lf 1728659) (lf 16980598971)) (node (node (lf 1482885) (lf 138555109113976) (lf 1482885) (lf 1482885)) (lf 68723570860085) (lf 1826911) (lf 3227941)) (node (lf 1351843) (lf 56630687948871) (lf 131407143297191) (lf 98965710602256)) (node (lf 1925307) (lf 15906513101) (lf 62129856897103) (lf 16107044894))) (node (node (node (lf 92919001325703) (lf 16107724912) (lf 92919001325703) (lf 92919001325703)) (lf 34088551858198) (lf 51682885550102) (lf 1153060609606910172)) (node (lf 47832446984199) (lf 851282596235411612) (lf 14967070935) (lf 3244337)) (node (lf 125905692565637) (lf 8486466157489704943750) (lf 132506789388489) (lf 10200834072)) (node (lf 15906349229) (lf 14027448519) (lf 62129856946225) (lf 15033720928)))) (node (node (node (node (lf 1597575) (lf 1925288) (lf 1597575) (lf 1597575)) (lf 7583703087) (lf 53331750395921) (lf 9445818464106941382832)) (node (node (lf 113261375774854) (lf 136353804124246) (lf 113261375774854) (lf 113261375774854)) (lf 101716973658265) (lf 9224371956933029675162) (lf 17249050873)) (node (lf 32437673631771) (lf 581699) (lf 1153045214430625952) (lf 3178845)) (node (lf 101716168335525) (lf 647245) (lf 1958123) (lf 98966515908636))) (node (node (node (lf 1613957) (lf 138550545711156) (lf 1613957) (lf 1613957)) (lf 1080961228892078224) (lf 132506252353737) (lf 2039929)) (node (node (lf 12147957907) (lf 15772467302) (lf 12147957907) (lf 12147957907)) (lf 12819341499) (lf 139103053766813) (lf 3260675)) (node (lf 423372451913842702) (lf 15369576645) (lf 1062977070777794724) (lf 3285391)) (node (lf 8560118009301034123400) (lf 1925339) (lf 132507057823917) (lf 1376286))) (node (node (node (lf 11208417415) (lf 14362894422) (lf 11208417415) (lf 11208417415)) (lf 32988906012708) (lf 14832787653) (lf 2072701)) (node (lf 30238247673875) (lf 8389107765) (lf 53332690001951) (lf 3227943)) (node (lf 1351717) (lf 98531217785703672605851654) (lf 1071984270166769830) (lf 109960827043856)) (node (lf 4094042157) (lf 13758931085) (lf 16175194343) (lf 1376419))) (node (node (node (lf 92919001325701) (lf 16913031292) (lf 92919001325701) (lf 92919001325701)) (lf 101717107957927) (lf 122609976533143) (lf 1153060608667254972)) (node (lf 100615582834823) (lf 4228341791) (lf 53332690051153) (lf 3350935)) (node (lf 1368103) (lf 44535120437257) (lf 128108474212521) (lf 100065759117336)) (node (lf 4228259887) (lf 16040714439) (lf 62129789829168) (lf 15436374118)))) (node (node (node (node (lf 1089541) (lf 100067638165556) (lf 1089541) (lf 1089541)) (lf 62125695672337) (lf 62128917192721) (lf 1007667)) (node (node (lf 6493974569610265067656) (lf 15033262176) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 833265998702641304) (lf 68725718605853) (lf 17249018081)) (node (lf 119857237680274) (lf 1630403) (lf 8634112179769926238370) (lf 3293533)) (node (lf 101716168335497) (lf 876623) (lf 68727060930661) (lf 109961632350236))) (node (node (node (lf 1543577607) (lf 117659958689846) (lf 1543577607) (lf 1543577607)) (lf 3557187603) (lf 8855446076609906966728) (lf 17181909176)) (node (node (lf 10537345157) (lf 16107044971) (lf 10537345157) (lf 10537345157)) (lf 16845889723) (lf 139103322218701) (lf 3350935)) (node (lf 123705863905425) (lf 15369543813) (lf 60480052543558) (lf 3187075)) (node (lf 1433773) (lf 6241787981) (lf 139104127590605) (lf 1597470))) (node (node (node (lf 40133852209159) (lf 15302418532) (lf 40133852209159) (lf 40133852209159)) (lf 101716973740197) (lf 14765670596) (lf 68727664902236)) (node (lf 47830836387863) (lf 68723570810925) (lf 12913153249393756520526) (lf 3162411)) (node (lf 10773348923200854310916) (lf 127008023060679) (lf 128108608659657) (lf 126453501706256)) (node (lf 7315365933) (lf 1695823) (lf 16175194287) (lf 12215148598))) (node (node (node (lf 110511187435657) (lf 126457259802696) (lf 110511187435657) (lf 110511187435657)) (lf 105015642742935) (lf 122060220711062) (lf 17248936159)) (node (lf 118209782145159) (lf 11732412989545260630046) (lf 6510313552) (lf 3293509)) (node (lf 10847144907794593103878) (lf 43985364615176) (lf 136904835670185) (lf 117657945423896)) (node (lf 7449468967) (lf 16040714383) (lf 141303419363565) (lf 16644333688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11a2468c2fb0615 0x91414148d38692 0x235e2b6838e91ab 0x11e246cc4d708dd) (w 0xd2423748db89e2 0x237e318855291bb 0xd02470c62b0d19 0x19bc22f85b3006e)) (q (w 0x472471c44d0c9a 0x42a094c1290156 0x187c13748e580ca 0x23a6312846a91cf) (w 0x117c01b80bb0039 0x23b611d826e91d7 0x192c33748ef81da 0x13a41ac847e91e3))) (q (q (w 0x23d616a825891e7 0x37c46c48f78c4a 0x1b6639b86d891b3 0x14fa47cc69711e1) (w 0x1d0438548fb8a36 0x1cb639b872c91fb 0x206a47fc64b0ce5 0x19ca480c2970536)) (q (w 0x240e34d864b05d2 0x15a4482c6970c75 0x24263a086e0920f 0x1552485c5770a5d) (w 0x243e1af890d830e 0x117a488c35f08f9 0xa7441a49138662 0x19c241ac9011006)))) (q (q (q (w 0x22b40e849018c96 0x24560a7816102d2 0x1e5248bc69b11fd 0x1e5a48cc7af053a) (w 0x10dc28b491b8192 0x247e11d825a923b 0x248624c859d0ce9 0x2092491c0c91005)) (q (w 0x32440f49258192 0x24a62bf8640924f 0x20ca35dc6bb0d95 0x1c9c38846cb8192) (w 0x24ae0de83a50dce 0x24b62cb85df03a1 0x72497c1850509 0xd8400e4931817a))) (q (q (w 0x6f435f86e89267 0x24d60c282868dd3 0x19ca49bc6230a4d 0xbcc18742eb85d6) (w 0x246e061891a9273 0x24ee25a84c70771 0x24f64018291103d 0x24f414b828d1009)) (q (w 0x1e541488798927b 0xe441e58392927f 0x250e0f081d09283 0x21ce3ff88730039) (w 0x251640a8291108d 0x251e26585b90ced 0xbae264864b05d5 0x155a4a4c24d0039))))) (q (q (q (q (w 0x604143494b830e 0x253e18081d0929b 0x24ca4a8c2990c79 0x5440da4933863e) (w 0x18cc1424953829e 0x1b9e37381bc92ab 0x22924abc4bb122d 0x6da4acc80f053a)) (q (w 0xa124adc56d0312 0x25260c383631292 0x1efe3da87bf0039 0x5440a982850fbd) (w 0xd941ad887892bb 0x23d611d88f492bf 0x32c067879f104a 0x9f441e80a9003a))) (q (q (w 0x1904225815108f6 0x1294170866292c3 0x24ee49d88ea92c7 0xb844b2c23b04b1) (w 0x20f4149880a92cf 0x33c498496792ce 0x22244b388251263 0x190424883b9098a)) (q (w 0x220c225893b0f3e 0x7c40e8496982a2 0x202c0c18199032e 0x259c444864f0cd2) (w 0x12541dc83d507ae 0x2f405688250c6a 0x25a422f8037003a 0x18ec4b0893b0f3e)))) (q (q (q (w 0x220c1b5844b0c82 0x152c02d8151063e 0x129433141998a9a 0x113c065801c83e3) (w 0x84c18846699276 0x100c02e839492c3 0x25a624c866292cf 0x1db24b5c44b08f5)) (q (w 0xa3c3bb496d91a2 0xa6c40f496f8eea 0x198a4b7c96f052a 0x14c43c149718c8a) (w 0x1294332859d0b3e 0x1a5c34e878f0f16 0x65c3b5877505aa 0x1e243b9893b0532))) (q (q (w 0x25ce320844b02a2 0x14ca4bac2210621 0x25d43c54977866e 0xe54218842f0e86) (w 0xb843b9819f0662 0x1a5c3c749798eea 0x187c331497992f2 0x25f60a8893092f7)) (q (w 0x25e631d89790c81 0x191432689630f1d 0x1a54179826c92c7 0x117c248869492ff) (w 0x741288339057a 0x258c31a8277015a 0x1dd44bc83b9089a 0x1904334876b12fa)))))) (q (q (q (q (q (w 0x16c0a8831f06b6 0x1e242a6854f0a96 0x258e1798694857b 0x25fa13cc2790d29) (w 0x9e44bcc7770476 0x13f213cc64102ee 0x135c3b6497d8832 0x24140f8878e92ff)) (q (w 0xdac1fa82790c8a 0xb5402d831f08c2 0x1dfc1b2897284f3 0x153c02d831f04f2) (w 0x152c31d82bd0a9a 0xbec3b642798eea 0x1e3c16b866292e7 0x191447584990992))) (q (q (w 0x16c0a8831f0c56 0x260613c876b0eea 0x260e1d288fd0e65 0xc7c1b5844b1275) (w 0x190249dc05b02a2 0xc941bc4985853e 0x1dcc0c38978930f 0x1dac4c0893b07ea)) (q (w 0x153c0bb877504f2 0x117a13cc2bd0f12 0xb7418842bd8932 0x190414c87729277) (w 0x9b213cc54b04f2 0x192c34649798476 0x1b8c39e86b29303 0x7b42e449898012)))) (q (q (q (w 0x6e24c5c52f0a66 0x26362e481e703da 0x263e17282e903a1 0xde24c8c59f0bf5) (w 0x8ec12b49938832 0x265e30d8524932b 0x7424ccc5bf0a5d 0x1af2173c2e705da)) (q (w 0x92c31a46bd8d7e 0x266e12581d08d7f 0x183a4cec41909fd 0x18ea4cfc61703ce) (w 0x267c2e549a18a96 0x194c0e849a38c1e 0x269e16b8310934b 0x11ba4d4c41906f9))) (q (q (w 0x8ec13849ab81ca 0x26be2d38660935b 0x42a4d8c0df0215 0x100c27f49b381a6) (w 0x1ad43598008936b 0x21f42cf88848d67 0x26de374873a8d6b 0x41a4dcc59d0c25)) (q (w 0x100c30949bb81a6 0x26fe1228266937b 0x6f24e0c18303a1 0x93c31a49899312) (w 0x1b8e37181bc849f 0x148a4e1c62304d9 0x1c341d249c58c36 0x271e2cf86648e1b))))) (q (q (q (q (w 0x272634b869d1199 0x23524e5c05d0219 0x170429849cd851e 0x274606e8272939f) (w 0x1ab635786ad0011 0x2692357c0e508d9 0x38408549a58b36 0x275617d827293a7)) (q (w 0x1eea4ebc64b0d1d 0x18c08649d981be 0x277646c87ba93b7 0x20624efc8d90f6d) (w 0x25f442549e192fa 0x26824f2c83d13c7 0xa6432049e78d2e 0x152c32049e98a96))) (q (q (w 0x11b4312827093d7 0x16c49849ed81ca 0x14ca4f7c31f02a2 0x189423649f1867e) (w 0x6f4484872093e7 0x54418f86689213 0xd0c4ee466980b6 0x25ec12c49dd907e)) (q (w 0x27761b289dc92f7 0x18d44fac23904b1 0x9624fbc44d0ca2 0x12944bd49f985ae) (w 0x19a43cc49fb85ae 0x213c42489dd13f6 0x1e424eec9e704f2 0x8ec4fc49fd81ba)))) (q (q (q (w 0x9c2500c9dd13ff 0x133c501c47b01a6 0xd7c225888912fa 0x28164f3823b02ee) (w 0x22644d584d70fa5 0xd0c50089c9140a 0x26ae4ee89e704f2 0x1f4a4eec0df0f81)) (q (w 0x279c40e4a0191b2 0x1e52502c9ab030e 0x166c33484fb094a 0x9dc23d8635099e) (w 0xd94225864104fa 0x26ac0c3854d0a96 0x23ac3ca4277940a 0x9f602d8151063e))) (q (q (w 0x18ac13e82d712d1 0x26ac0c38a050c8a 0x23ae179830a84fb 0x7c413e49698d2a) (w 0xfd42a789690c8a 0x18d20f8ca0505ae 0x200a13ec44f049a 0x1ee20f8c9ef03e2)) (q (w 0x207c072846f09ae 0x61c2a7c9ab104e 0x27bc13c834303e2 0x1ee20f8c9a106ca) (w 0x267441949ab91a2 0x20dc252869d140f 0x9dc41886690f2e 0x279c18f836b0332))))))) (q (q (q (q (q (q (w 0x152c0f8863b13de 0xd0c2a7419980b6 0xd7c31d89ef04f2 0x200a13bc54b0332) (w 0x190413b829313de 0x187c12c454f8a96 0xcc44fb83b89413 0x13fc02e8403072a)) (q (w 0x153418f84a5021a 0x6640f882d704f2 0x19a43ca854f0a96 0x19040f882770526) (w 0x9dc14988170a96 0x20da0ccc54b0c82 0x27bc31d8199140a 0x10fa0ccc54b13ce))) (q (q (w 0x7c6053809f07a2 0xc3a13bc29d0c81 0xf46110827985f6 0x197a2a6c2fb12f1) (w 0xb0431a454f8b3e 0x23f439042c18586 0x11b2161c4e3074a 0x884186466981a6)) (q (w 0x279e076846e91fb 0x19040cc829d0f6d 0x27be0bb854d0a96 0x27ac14a829d1009) (w 0x1f3a4f5c19913de 0x18dc41a49ef8832 0x19044f5819913ef 0xbec3e241998a96)))) (q (q (q (w 0x1a7c4f4880e93d7 0x1f124f4c1991342 0x27fc4144a0591a2 0x210434b88a713d2) (w 0x268434f880f030e 0x188c29249a18332 0x185c1e7861093d3 0x6400a81029417)) (q (w 0x283e310853e941b 0x10741be4a1188da 0x45c08c892a9427 0x285628e8554822f) (w 0x2c0814a178aba 0x17940e84a19801a 0x287627484789437 0x3f450fc45308f9))) (q (q (w 0x288e225847c9443 0x1502512c0fd10e5 0x15cc3204a278a36 0x16402d82849453) (w 0x28b631085429457 0x154a498c31f1261 0x15a43204a2f8a3a 0xa0c10481909463)) (q (w 0x452519c63312aa 0x18942384a35809e 0x28de216851688e3 0x3ec4ae4a39897e) (w 0x10a427485149477 0x28fe2cf8660947b 0x452520c3430ab1 0x15743204a43805a))))) (q (q (q (q (w 0x291e516846c948b 0x28d2524c4bb0ced 0x16cc3384a3580ae 0x22541a488849497) (w 0x250e1028942949b 0x99a527c0510aa9 0xf3c28b4a518c62 0x1af635e800894a7)) (q (w 0x11fa52ac4e508fd 0x79c29a4a5789d6 0x296e1a4846c94b3 0x297642580ed0f9d) (w 0x253a52fc3490a89 0x82c140494f8606 0x192c181868f14c3 0x2354104828494c7))) (q (q (w 0x13ac23d4209848a 0x299e20e85fa94cb 0x150a534c94f11a9 0x29b61a48a6b8a36) (w 0x298e1228a63131d 0x29be21b85650725 0x28ea538c0570501 0x18b43474a3b84d2)) (q (w 0x29d628e855094e7 0x1e62537c36314dd 0x269253bc84f05ba 0x29e634986910bbe) (w 0x29ee45e82dd0f4d 0xdba128c15304a1 0x165c2f4436f863e 0xdb618f836c8bd3)))) (q (q (q (w 0xdaa28fc3230a3d 0xc741a0436b863e 0x64e0a881928683 0x171a0c8c1510321) (w 0x16542e445c78b2a 0x172e2ca85ca8b93 0x5d20b9c14f02e5 0x53c4a14175829e)) (q (w 0x16c62c685b09287 0x16b22d7c58d0b5d 0x52c0be45ad8b1a 0x5fe0a5817e82fb) (w 0xd52197c315065d 0xc5c1ab4355862e 0x5760a4815c86af 0xcb22e9c58f0ba5))) (q (q (w 0x163c2ea432d862a 0x57e0a4815e8bab 0x24a24adc07312b5 0x3b44ea4a7d8526) (w 0x26362ca898c93ab 0x2522471c3b511c5 0x129427d4949863e 0x1ae635c800894ff)) (q (w 0x22358c6b10011 0x1b7c0de40098d6e 0x1b7e37081bc8d6f 0xe920dec6e50379) (w 0x1c2c1d246e18e12 0x1c2638783a48dcb 0xe92385c7110749 0x1cfc35b43a58e26)))))) (q (q (q (q (q (w 0x1b8639f86e08d6f 0x1ac2387c7410e31 0x1d0436f46b18e82 0x1b963a086e48dbf) (w 0x1b3a361c73d0d85 0x1cf436b46cf8e7a 0x1bee39e86fa8daf 0x1bf2381c73d0e05)) (q (w 0x1cdc00446fd8e6e 0x6f639b81bc8013 0x1b12384c7370e11 0x1c9c37f46c58e4e) (w 0x1c1639387048dff 0x1ae2388c7270e3d 0x1c9c38546b98e4e 0x1b4e37b86d28e17))) (q (q (w 0x1bc236ec6f70db9 0x21ac00e46f18dee 0xebe1d7801c8def 0x72190c3210039) (w 0x1f8c00e431d863a 0x1c66434801c8e27 0x72189c3130039 0xc8c00e431f863e)) (q (w 0xea61d4801c8647 0x721dac3b50039 0x217c00e471f9012 0x1cde429801c8e4f) (w 0x7239ec8770039 0x215c00e473f90de 0x1f8e41d801c8e83 0x72404c8630039)))) (q (q (q (w 0x216c00e477b8ef6 0x208e411801c9077 0x723aac7550039 0x6c1dc401d8f3a) (w 0x1e763f383b88037 0xee2008c0110771 0x1fec3ce4017802e 0x1bde3fd86f68773)) (q (w 0x1c4a28fc1550a3d 0x1fe438c4147828e 0xc4e3f283128e27 0x1c7a191c1550645) (w 0x1fcc39347198fae 0x1c9e3f587368e3f 0x1cfa39bc8010e79 0x1fb43a0473d8ffa))) (q (q (w 0x1d063ef87e28e7f 0x1dea3cec7f71011 0x1fbc41d477b8ee2 0x1f9e3ed88228fc7) (w 0x723a5c74b0ea9 0xeac471401d8f26 0x2026311825a8eab 0x23ba411c59d0a69)) (q (w 0xb5c3d8483b85f6 0x8f44c4485385aa 0xcdc1ca4857847e 0x21ca42dc4370ade) (w 0x231400880170036 0x3dc079831c90bf 0x3dc079887290c7 0xbec076826e90d3))))) (q (q (q (q (w 0x16d4219860e90d7 0x139c276801690df 0x23160f7867290ef 0x7840ba48e38b8e) (w 0x6242b6895b036a 0x26264a7828292b7 0x1c62540c2d50621 0x299a541c0b9018e)) (q (w 0x2a161108a678b3e 0x10dc543c57d0725 0x20941a4882c9513 0x11241a586b29517) (w 0xf22546c46b08de 0x129c19380890826 0x136c38540898b52 0x88418743c989ba))) (q (q (w 0x218c18f8390951f 0x1e5a431c0f301ee 0xc82548c2d705ba 0x19ba549c955030a) (w 0x10a428648e391c6 0xbec41e4a9589da 0xf544714a978f82 0x23c43258a9988be)) (q (w 0xc044a14a9b8976 0x237c0db81b50502 0x2a760c385d70ace 0x2a7e2eb856711bd) (w 0x2a8607b80f30e31 0x1f9a551c2dd11a1 0x2342552c0f701e6 0x61c2a94aa785aa)))) (q (q (q (w 0x1f42555c5d71553 0xd41334aad81ba 0x149430d865e955f 0x2ace20c837e9563) (w 0x1a4255ac41509fd 0x35c3594ab78c96 0x102c20a83a49573 0x2af631686749577)) (q (w 0x17ea55fc5a10be9 0x13ea490c4ff1242 0x133c3464ac189a6 0x163c2fb4ac38b9a) (w 0x243644ac58b1a 0x1cbc2d8400981e2 0x90c13746c98e16 0x171a564c0d7158f))) (q (q (w 0x13bc42f4acb87b2 0x2b3e312826e959b 0x1bca568c64f0ce5 0x42a171c2e3037a) (w 0x33c18946f381ba 0xd741c64ad3817a 0x2b5e1ec867295ab 0x244a56cc35911b5)) (q (w 0x163c2fa4adb898a 0xfac2fa4add8b1a 0x2ae60708ab895bf 0x112c0a5814d1405) (w 0x92612486349407 0x148a570c0dd04dd 0x217443a8ae38b3e 0x197a572c3150636)))))))) (q (q (q (q (q (q (q (w 0x191c1614ae78b26 0x134c3e34ae98cc6 0x2bb6324866295d7 0x3fc51242d185a2) (w 0x1b8439585ae944b 0x2bbe2c681d90782 0x1c52578c6b70dd5 0x11e2210c4210dc2)) (q (w 0x7642d7471586be 0x2bce34c89808b5f 0x2ada57ac5910a49 0x3f439b4af78d32) (w 0x1bc41d24af981fe 0x7dc0fa827295f7 0x2b9e2c68ae695fb 0x16ac57fc1d70cc9))) (q (q (w 0x2bb61668aec9603 0x16a41de89c50cbd 0x2c1602485429607 0x2c1e0fc81f5144d) (w 0x14fa584c51b0a49 0x2c361f38b0b87d6 0x1bba582c0471609 0xef419646ef8d66)) (q (w 0x2c462eb8616961f 0x14a2589c51b0a45 0x1cc258ac3c3078e 0x16be2c685af0dd2) (w 0x154258bc3c70a45 0x146c5824b1986be 0xabe15781349637 0xbcc58ec2c70615)))) (q (q (q (w 0x163457a4b1f8ce6 0x16ac0eb866095eb 0x27164e286609643 0x1e4201cc0390639) (w 0xbdc1854b23819a 0x106c1bf4b25859a 0x16ac4cb8b20964f 0x6c00b871e9643)) (q (w 0x76457f4b298022 0x1a542eb86aa95ff 0xc9422f4b2b8d22 0x2cbe0668798965b) (w 0x155a598c0cf0e6d 0x27f40834b338bae 0xe60a7803893fb 0x13ec06984cf08fd))) (q (q (w 0xe942d586e8966b 0x2ce617e830e966f 0x2cee2c685910a45 0x240259ec5dd1301) (w 0x2d061748b3f8b76 0xc7a5a1c69911fd 0xf044954b458036 0x2d262eb8552968f)) (q (w 0x1cfa5a0c6991681 0x224c00d8011002e 0x2d3620284fc9697 0xbf45a7caed1255) (w 0xbfe37a82fe96a3 0x175c240862f0aa1 0xc2a37ac56506be 0x1a525a9c2cd05ea))))) (q (q (q (q (w 0xbec4e84b558c52 0x2d5e512847a93a3 0x2d661b080ff08f9 0x217c21783310719) (w 0x11e423e84ef009a 0x2d6e1b0844b15b2 0x117a5aec0dd020d 0xcac1bd4b5f8c56)) (q (w 0x2d8e28d852696c3 0xe925b2c4c510bd 0x112c38a4b67864e 0x2da638383548e2b) (w 0xa3c5b5c69d0c7d 0x2dbe1f184fa96db 0x4025b8c69d0c75 0x2dce23d847900b2))) (q (q (w 0x117c5bac49909f5 0x2de624284e296ef 0x13f25bdc6971201 0x2dfe20c8b7d899e) (w 0x10fa5c0c3f70d29 0x105c27f4b8387de 0x2e1620d84fc882f 0x99a5c3c59b0d19)) (q (w 0x2e1a5c4c153029e 0xd0c2404b878b2e 0x15525c6c0d31717 0x1a3a5c7c4810c5e) (w 0x33c00e4b918c8a 0xd845a24b93819a 0x5c39e4b4586b2 0xc2a5cac8c10036)))) (q (q (q (w 0x19fc2ab4b9785ba 0x2e6e1af87151733 0x2e4a5cec2db0621 0x10ec1c94b93817a) (w 0x166428f443b80da 0x2e8620f85fa973f 0x2dea5d1c20d0bd1 0x1341c64ba595ae)) (q (w 0x2ea62298320974f 0x23c24d1c5dd1345 0x25c25d5c5b9098a 0x1f0a4b8c4a505ba) (w 0x2bec1114bad81ba 0x2c9e0328b2695f7 0x2ebe1bc83e709f9 0x2ec6408828b1085))) (q (q (w 0x2cba5d9c0cd0f29 0x2ed62528bb30516 0x184c51385d71025 0xc3c10981f503f2) (w 0x2054269892b05fa 0x19942ce88070faa 0x24ec16e8b0115d2 0x13ec5768807102a)) (q (w 0x103c5d984ff0806 0xa2c40584ff080a 0xcac369815c976f 0x191c0ed8523074a) (w 0x197c55886650c36 0x2c1c269892a8da7 0x1e6453b893b15d2 0x2bb43ee88471072)))))) (q (q (q (q (q (w 0xdd40864a7789f6 0x175c422851b0a7e 0x1b4c2ce86130b9a 0x10142078751045a) (w 0x211c27f84030836 0x2edc402883d1072 0x13d43558253176a 0x10145d74ab19762)) (q (w 0xc2c0fb8222975f 0x2ede2d5865d0622 0x4325dcc4a51765 0x17c085437786ee) (w 0x134c0fb892a9777 0x24ec16e8ae90616 0x1b4c2d580cd0f2a 0x13fc27d8405081e))) (q (q (w 0x201c4058bb915da 0x94c14588150faa 0x16ac0668a769773 0x13fc202840f0da6) (w 0x29de423883904a6 0x211453b84a5165d 0x2ee4402883d0ace 0x2ec427a86ab1562)) (q (w 0x2ac610a8b3894ef 0xf8c21082c3169e 0x2ee65808b9c965f 0x2c0c59784d30f6d) (w 0x17ac5dc84ff09f6 0x201c3ea881506e2 0x2cbc26987ba977b 0x2ee427f84fb1606)))) (q (q (q (w 0x211c41c83710bd6 0x1bd25dfc28b0fba 0x2efc5de46f59376 0x29dc5d884f50d56) (w 0x2bf41874a77976a 0x2d3c06e82fb15fb 0x134c3e44b4f8586 0xf8c43087f5169e)) (q (w 0x1fd657384fb09fe 0x3740a5814d04e1 0x2c8a5d8c2c3169e 0x2ec42698ae905ba) (w 0x2b9c27d84ff07c6 0x26de4db85d29647 0x1f842a1853f02f2 0x1fd428d8b23062e))) (q (q (w 0x13ec1f18bb915da 0x2c8e27f8b0315ce 0x2d3c17d82db0615 0xdd40854b4f8586) (w 0x1aac2f58b22976b 0x2c1c1874b2389ea 0x1f425dfc2f9177b 0xd1c5854bc185f6)) (q (w 0xc9c2d485229617 0x2b9c59b86d29787 0x1aac2b38b22966f 0x29dc13482a509ea) (w 0x8b43a34b23820a 0x175c3fa4bc58c26 0x2f1e27f8403178a 0x189c29f826b1769))))) (q (q (q (q (w 0x17345e38a270a36 0x134c323848d178a 0x94c3698bb10b3a 0xf8c581840315ce) (w 0x2ee427f841b09f6 0x175c29f87f484d7 0x8b42ce86130b9a 0xc5418d87530a46)) (q (w 0x100c5dc826b062e 0x9ae27f841b1606 0x2d3c3fac4d30f81 0xf8c13587e910a2) (w 0x2b9c27f84fb1606 0x26e611689b884d7 0xa9427a826b0d55 0x2c8c0828a7704d2))) (q (q (w 0x2c8e17d826e84d7 0x2bac5a74bb581ba 0x13fc27d840f080a 0x22ac3f8885d10fa) (w 0x24a135ca7704d6 0x42c139803d03fa 0x1f2406e82fb026e 0x218445a86e50d8e)) (q (w 0x2edc1bb8522807b 0x126c25086e50dda 0x3343d440938836 0x1b1e2b3803c826f) (w 0xdec16d806302b9 0xddc1a189c50a52 0x1bb43678551176e 0x24c372870d0a32)))) (q (q (q (w 0x2bae20d849b0942 0xc6c3a989b90a45 0x17ac2eb8aeb062a 0xd024dcc41b0806) (w 0x26e401e4aeb87aa 0x126c25082530d8e 0x106c27b84a5026e 0x2edc378873a807b)) (q (w 0xc5429f85230ba6 0x146c5df8093062e 0x4dc2f5841b007a 0x2d74161403d894a) (w 0xc5c18a83788d8f 0x128401e84fd0d8e 0xf625281370936 0x6ca09bc0cd0f4d))) (q (q (w 0x159c1328b930312 0x18343038bc48d8f 0x181e2b385d70d8e 0x181c09b851b1615) (w 0xf9c1be805d00ca 0xf420284fd09b2 0xd1c1bc403d894a 0x13d401e86aa826f)) (q (w 0x41453b8269054a 0x2d743e0403d84d6 0x1294066879e854b 0x183658684fc8c0f) (w 0xf6135803d0c0d 0x29dc01e8b5d0f8d 0x1cec2e9853e807b 0x280c23c86e90686))))))) (q (q (q (q (q (q (w 0x2b9c28d8bbf0896 0x9ae5dc84cf15da 0x1e9c53d8aa315d1 0x22a45818ae710c2) (w 0x19941e08ae88c0f 0x21743d282dd1546 0x17ac066860704d6 0x133c37a84ff15ce)) (q (w 0x16ac5d8460789f6 0x198c33286470b52 0x2b9c454886114f6 0x1ba40258b688d8f) (w 0x146c5df853f144e 0x1bc45df89b68de3 0x1bd655187d08de3 0x13d435586070079))) (q (q (w 0x2dbc27f403d94ee 0x26de57882228c0f 0x9b2501c05d0365 0x9c253dc2f902f2) (w 0x1b8c35c8ab902f6 0x181c01e4af18dce 0xf941f0853e807b 0x27f2306c60d161b)) (q (w 0xf425289fd819a 0x101459b403d94ee 0x13fc0fb86470b52 0xc2c16886630cca) (w 0xb4625282dd1276 0x13fc32385a9165d 0x24ec58086630cca 0xb7425282d109f6)))) (q (q (q (w 0x201c40880cd0f2a 0x17ac12988150faa 0x2d4253bc4f50d56 0x84c116830f0e92) (w 0x2b9c369859d0c26 0xdec02e8a9c8e93 0xc5c43383151072 0x2c0c201841b0e92)) (q (w 0x1d2626985d70ace 0x1d243f48851165d 0x2c0c57385eb09a6 0xc5418d85228e93) (w 0x2f142ce86d31603 0x2c0c57384030836 0x21443fa8b2e8da7 0x1d24369c6d30fd2))) (q (q (w 0x2b9c2f585670bae 0x8e431347499606 0x2cbe10981b68feb 0x9cc187805d02ee) (w 0x1b4c06e82fb0216 0x2b9c2f585670bae 0xddc29346d39606 0x189c11c826702ae)) (q (w 0x123416387c90a36 0x2b9c5d88ae90c8e 0x2422246cb0316ba 0xe8443084e3177e) (w 0x123427f43a18fc2 0x13ec5ae8bb90742 0x174a1d0cae715da 0x1bc443f448d8e66))))) (q (q (q (q (w 0x2ee436983a10fd2 0x2bb457385eb04a6 0xe8630384fb09fe 0x26fc0b089bb14d1) (w 0x1bc62b389b88da7 0xc5c18a837910a1 0x29c01580a48fd3 0x159c2eb86128057)) (q (w 0x242626c84fc814b 0x23524dcc1810501 0x18d233ec67d1376 0x2c0e33e8ae98896) (w 0x13ec1f18749173e 0x1d2612282531772 0x1f7441e82d10f31 0x13fc12987491072))) (q (q (w 0x3fc19142d18742 0x61c06780bd050a 0x9144b886350a3e 0xe8622587a5115a) (w 0x2bfc0fb8647168d 0x2bb4331866509fe 0xb7430383110616 0x22ac3f8885d0f4a)) (q (w 0x146c3d342d185a2 0x17ac20280930de2 0x24e252879b0f52 0x147c18585d712c5) (w 0x19f43698635058e 0x27f43cc451f848a 0x24c27e84cf0a3e 0x1e4c3d587a50896)))) (q (q (q (w 0x94c16884a50f3e 0x1aac01e8a77019a 0x61c599409389ea 0x2c0a168c57d06be) (w 0xb461688b9f048a 0x1c545b98b9f0491 0x112c27d84cf12e2 0x9ac36342498f32)) (q (w 0x181c27d84cf0e2a 0x17ac08282d10492 0x9ae27784788493 0xcc45c98361002e) (w 0x1eac2258ad908be 0x1f1a168c499094a 0x1e941d088431546 0x33404982d10492))) (q (q (w 0x13d4355803d14ee 0x24e2b38aaa807b 0x154a124c61d0cc5 0xe862a882d19342) (w 0xdb228fc2d70cc1 0x19f62a4860787ee 0x1641fa847706d5 0x1b4e26b84fa8d8f)) (q (w 0xa1a378c4d70f6d 0x1a9431f474981a6 0x1fc634f863e8f53 0xff61fe8053012d) (w 0x19ba4b1c3f506dd 0x167c4e249718b66 0x27f633e868c9343 0x271a527c04f149d)))))) (q (q (q (q (q (w 0x3ec23d4a7785ae 0x2c0e4aa847c9557 0x1a743214b3781f6 0x2d1e03883208c87) (w 0xdb25a7c41f09fd 0x11f423d8b5187ea 0x173c1a3853e96d3 0x2dce2e0867496df)) (q (w 0x13e25d8c4cf0d21 0x28b44694bb789ae 0x15440cc85529773 0x2efe26b84fc8333) (w 0x14ba5e2c51d0a61 0x29825e3c55d0a3a 0x2f438c4a61841a 0x63c50b4bc9819e))) (q (q (w 0x91453889cc9797 0x29c61fd85e8939b 0x2f362ae851d0331 0xe2a5e7c51b15c5) (w 0x112c22f4bd186be 0x2f5619b845e97a7 0x288a5ebc0651425 0x134427d4bd981fe)) (q (w 0x12844ce4bdb8936 0xb6c57f831097bb 0x52c0a6826c95ff 0x2f7e28e86348297) (w 0x19f25f0c03708bd 0x3b43de4be38af2 0x14fc4304be588da 0x2fa621b850c97cf)))) (q (q (q (w 0x264e18a83171325 0x217206ec0dd0f79 0xc5c5f24beb8a46 0x167c5804be58632) (w 0xc6418b86689603 0x178c1ad855097db 0x2fbe2eb868c86b7 0x20825f8c2d70615)) (q (w 0xc5c2364bf38192 0x13b43494bf58632 0xc4a5fcc5dd17ef 0xdea5fdc01b0022) (w 0x5ca5fec315062e 0x29ac4304bff83da 0x300e26486749803 0x1ef2367c6cf02bd))) (q (q (w 0x14744bb4c05976a 0x302619b8536980f 0x1452494c29d1251 0xfd423e4c0b8856) (w 0x1a5c55b4c0d88f6 0x30462b4863a981f 0x95a569cad31041 0xd9446d4c1385ae)) (q (w 0xd7c2b48940982b 0x305e2e6853e9283 0x18ea60cc5630c75 0x1a7c31d4c1b8aba) (w 0x307e2258478983b 0x308623c805908f5 0x8b40d94c238896 0x1aa431d4c2580ba))))) (q (q (q (q (w 0x30a602b847c984f 0x30ae18c831708d1 0x2e8e3468ba30d21 0x1de2616c3370a5d) (w 0x112c56d4c2f820e 0x1de406e8c2e9863 0x30be212839481bb 0xe42619c2390c69)) (q (w 0x6242aa4c3586c6 0x308261bc3630a3a 0x23d43cd4c398c56 0x30f620187e89877) (w 0x143261fc571100d 0x112c4884c4189d6 0x219c00b8bfa9887 0x3116102861497f7))) (q (q (w 0x14ca623c577100d 0x13b45fd4c498a3a 0x20e406480dc9897 0x30c602877881bb) (w 0x37441088390476 0x31362348854980b 0x313e2738651092d 0x1a4a628c57d100d)) (q (w 0x30ea629c3f107e6 0x20e406e8821180a 0x20e6315866e81bb 0x30161e583cf08be) (w 0x30824d7c2db135d 0x15ac3204c3b88a2 0x30161e68c0498ab 0x315e61584d70f79)))) (q (q (q (w 0x244262cc49909fd 0x1f844db4c5b88a6 0x259c27f47e190ca 0xcdc1c54967821a) (w 0x26de1ac84250ade 0xe322f0c5e10c21 0x3e423f807107e2 0x3e407a831298bb)) (q (w 0x31861798bf098bf 0x31c62f4c638d2a 0xc4a62fc44b08f6 0x11e2632c06f00ee) (w 0xb1c4b24c6786da 0x31ae19b8bd298d3 0x25aa636c45108f5 0xfd45114c6f81f6))) (q (q (w 0x317e06e80fb18be 0x114423d849108bd 0x37407d8c5f17f6 0x216453f887498bf) (w 0x1e6c26784b9098a 0x112c061847b08be 0x317e62f80dd01f6 0x13c299802f0625)) (q (w 0xa0c1438631049a 0x934142402f81ba 0x14cc5ff852e98e3 0x10dc1ca4bff8c5e) (w 0x31d6148880698e7 0x315c42a4c7781ba 0x2ff44284c5798be 0x31ee62b885898f3))))))))) (q (q (q (q (q (q (q (q (w 0x2e406380f70625 0xc2a63fc11518fb 0x3244108c8185aa 0x1e6c23684690262) (w 0x2fb408a813b0f7a 0x215463b8319062e 0x245a5f6cc7b18be 0xb5443a879b097a)) (q (w 0xbcc18582c705ae 0x2fb463b8c7b005e 0x1e463c402f97e6 0xbc02680f30626) (w 0xbe06e8bed00ba 0xba5f6c1870369 0x10743a94c47988e 0x264c42c813f0fd2))) (q (q (w 0x214405c8c65022a 0x30fc4364c65900e 0x19a4623802f18ca 0xc6418b8c5f10aa) (w 0x19a649c8288805f 0xba61fc2f30611 0x19ba017c0dd18ea 0x311e32585b30d32)) (q (w 0x18fa62fc1ff0ba5 0x61c6004c658d2e 0x1a8c31e4c0182ee 0x31ee041839498f3) (w 0x372641c083100d 0x26c3f44c7f98fe 0x1d4c3cd8a8117fa 0x315c42c813f0276)))) (q (q (q (w 0x320c63947e990a2 0x31fa641cc5710b2 0x21443f48bfd00ba 0x2c044368c830fd3) (w 0x21b25fec02f10ba 0xbc42e8b0118a2 0x37463a87e917fa 0x112c07d8a648fd3)) (q (w 0x2ff625d845e9603 0x12ec628c69b11e1 0xc54291859d18eb 0x315c42c8c7f8636) (w 0x1fa443a802f10ba 0x1fa60c38284805f 0x1902017c02f17e5 0xc5c6004c578af6))) (q (q (w 0xb7448d4c0181ba 0xa0a642c2d71907 0xbcc4108c8793ea 0x321406e830b0192) (w 0x139c6254c7798ee 0x1a6c478869107aa 0x7bc4a784bb0c96 0x12ec34d891711e2)) (q (w 0xbc06e88670fca 0x3132625cc7710ea 0xfec1ea8bfb09de 0x2adc347866f099e) (w 0x192c0178319062e 0xa446008286989b 0x214419b885d100e 0x313434c886d1326))))) (q (q (q (q (w 0x31dc43a802f01ba 0x16742e08bea805f 0x253c18582c70cea 0x219c3f2802f05e6) (w 0x216406e831b062a 0x31dc43a864b1896 0x17342f18be6805f 0xc2c26782f30d2a)) (q (w 0x2fec3cd82d509f6 0x126426284b30992 0xc6c18b864b005e 0x31dc43a8c4b10b2) (w 0xbe06e8c7d17e6 0x2cf25f3c4eb0d19 0x7ac0b94b3d89da 0x15b403d81b483d7))) (q (q (w 0xe9c21489a297d7 0x23a413849a38d42 0x11ec1b48ba897e7 0x91c1334ba988fe) (w 0x12141d24bfb82d2 0x7fc0be4c01878e 0x2432625c53f0a86 0x6c3bd4c4d8a3a)) (q (w 0x31de3c48011002e 0x31f6211842d002d 0x9ba644c94f13ad 0x32360728c8b91d2) (w 0x19bc0f782b703a1 0x445ca4c8f8ce6 0x9841284b959182 0x215c12c4c91815a)))) (q (q (q (w 0x9ae228826a90af 0x3132649c5c30a69 0x12e44894c4d8ac2 0xd5e1f083569227) (w 0x28a64ac28f0fe1 0xc3a095c0a70256 0x10645df4c978426 0x326e07d847c9933)) (q (w 0xa1264ec0ff125d 0x51c0c28c9f9376 0xa2c06480bd0ede 0x51e06787d5048a) (w 0x1a543b7c4cf08d5 0x28be0c58a2e8fab 0xe52650c4450c4d 0x175c4eb4ca38872))) (q (q (w 0x52c17d87b2994b 0x19d20a3c1470fba 0x12642ce814b858e 0x107c27f85fb0622) (w 0x133c34947b38442 0x129427f47dd8b9a 0x260e4c185d2994f 0x32a62a983f706d5)) (q (w 0x2432655c5cd0be9 0xd8c2aa4cad9952 0xf3c2974caf8312 0x32ce2eb83a09963) (w 0x96a65ac2930c81 0x51c3ec8149029a 0x5261f88516828f 0x13f20a6c3bf0955)))))) (q (q (q (q (q (w 0x32ca3ecc4cf0806 0x14744874cb38ac6 0x316e07a8c5a921f 0x26f265bc5bb0ced) (w 0x12645f049bd8b9a 0xbe01787789973 0x32923bcc28f1399 0x1a8454a49cd8d32)) (q (w 0x315e1488c56952b 0x243a600c58d1801 0x12cc3aa490f8ac2 0x2e963258ba48eab) (w 0x256a4d1c3b31345 0x1a6c54d495b8016 0x1b262c686c89537 0x2e72590c1d51641))) (q (q (w 0x6fc11b4b9d843a 0x1a5c5d24235846a 0x256e039895a846f 0x2e9640d807310e5) (w 0xcb250fc0a9143d 0x96a652c70d0df6 0x1a6c4c04cbb82b6 0x32fe149863c997b)) (q (w 0x11b2660c3d50ced 0x330e1a4844901b2 0x1bba65fc57b197d 0x1bbe0a382230fc2) (w 0x9b615582ad04d9 0x7e40fb89c30a81 0x33161a4853e9387 0x3940844cc78a36)))) (q (q (q (w 0x2ca64568b289993 0x19da665c64b0c69 0x5f2666c5bb05d2 0x3642354ccf8082) (w 0x1ab4268844719a3 0x51c19686f90dc2 0x1bc0c281b4865b 0x1b9439084e099a7)) (q (w 0x335e0ff85d499ab 0x199266cc4d711b9 0x33762cf8cdb894a 0x18d266fc5e50aad) (w 0x167c5844ce18cf2 0x339626b87cc99c7 0x28fa673c0f30fc5 0x286a4cbc59f132e))) (q (q (w 0x221250dc5590b2e 0x144220dc41f0836 0x1a5c4c041498292 0x7d40ff85f899d3) (w 0x108c276851299d7 0x17e40ec86c88a27 0x14423f46c98bea 0x136c2354ced809a)) (q (w 0xefc27d4cef81be 0x51c08b4cf189fa 0x1ab60a386ac822f 0x1af2358c1470d61) (w 0x51c35946bd828e 0x1ae60a386b88d67 0x1ba2373c1470dcd 0x51c37146e9828e))))) (q (q (q (q (w 0x1ade0a386b68dc7 0x6f236fc1470dbd 0x51c54641bd828e 0x260a38008951b) (w 0xb8a495c1471255 0x51c2d742e3828e 0x2ae60a38ab88b5f 0x215a578c14715e1)) (q (w 0x100c30c4147828e 0x101449548578426 0x33d605d871899e7 0x32fa67bc5751969) (w 0xce41c84cbf8d46 0x1ae436d817e99f3 0x1c26384871c99f7 0x301c4474cfd829a))) (q (q (w 0x1b9a603c879111a 0x1b6c0be4cff8d72 0x86c4954d018d72 0x3ac2354d038842) (w 0x341e2b58cb49a0b 0x6ba684c8df0509 0x2ac24b4d0b80fa 0x7b40f086129a1b)) (q (w 0x19c35686c09a1f 0x344635c86d08d83 0x344e37186d702f9 0x1f8a68ac4190bf1) (w 0x228400d8011002e 0x346635e83a49a2f 0x346e22980fd08f5 0xe321e9c3d31981)))) (q (q (q (w 0x2f840168cc1879a 0x16a44954d1d8662 0x198c33286490c8e 0x3486316866e9a3f) (w 0x12a24e0c1511381 0x14da254c6e10e2e 0x724177416f82de 0x56412b4d23837e)) (q (w 0x349e14589be9a4b 0x34a60c483690aa9 0x34ae26a84d10e19 0xa1c14181811335) (w 0x1a52696c2931337 0x3941374d2f929e 0x37c2354d318476 0x16542cd86709a67))) (q (q (w 0x34de028836a9a6b 0x1bda69cc55b0aa5 0x166c5578635015e 0x13cc5c340af8b32) (w 0x232269dc3b70766 0x2a408a4d359a6a 0x3cc07b86f69a7b 0x16642ca8c2c9a7f)) (q (w 0x308c2258c66985b 0x350e25d88f09a83 0x1bda6a2c5a71255 0x15dc6164d478172) (w 0x352646e8883185b 0x2ba26a5c4f30d29 0x2ba612285990b36 0x35364648c030f55))))))) (q (q (q (q (q (q (w 0x353e13886250d5d 0x61c1a189ed1091 0x224c2a9855102ee 0x2c662cb85991632) (w 0x35462ca859b0cdd 0xc7a0cac1950a61 0x15b41184d538172 0x35560e581c50aca)) (q (w 0x355e1c984390465 0x16642cd84450c69 0xdc055831e9ab3 0x2fc05a831e806f) (w 0xb1c16b8d348157 0x356e1798c969a6b 0x35762cb859b0d2a 0x72c45689150a61))) (q (q (w 0x24562cc8595039e 0x2aa62cc85971551 0x357e0728acf0d5d 0x166c16b82d51a99) (w 0x2ff26a6c2c70b2a 0x112c5f04d618896 0x1f326b2c4bb1ac7 0x9e43e64d6790d6)) (q (w 0xa1a6b5c2131ad3 0x61c55481ad1272 0x84c3638d6b1092 0x286a6aecd5d102e) (w 0x16640e787fb038a 0x35b40ce85509adb 0x35b640b85990b2e 0x2c643c480c71a8d)))) (q (q (q (w 0x35b46ae8d5506c6 0x2a246ab4d47902e 0x355e07281069aab 0x1f326aec0c90f12) (w 0x35be4248d6d85f6 0x1a526b8cd4d12c1 0x35ce2cb859b09d6 0x352a6bacd4d0621)) (q (w 0x59c37b4d4b85e6 0xe9407386bc9aef 0xf0c1f287d51a0a 0x17dc30e86470052) (w 0x28fc58486650bf6 0x2304464859f15c6 0x1f3427986a10d36 0x166c3478695099e))) (q (q (w 0x162c1db83b30b2e 0x146c449821310ce 0x84c61f8d47116e 0x116c1c8888287cb) (w 0x69c0698a2b14b6 0xa140578d590c6a 0x166c1458245137e 0x224c6a388b70b32)) (q (w 0x69c6ae8848834f 0x245444983e5058e 0x14920d3cd711062 0x6d21f2c1db03be) (w 0xa2c1228c9d1aee 0xa2c122828501fa 0x35c44188d6b1092 0x42c3c447d5834e))))) (q (q (q (q (w 0x91414280d301f6 0x24546b48848922b 0x69c3ea805d0356 0x69e1098d711062) (w 0x6ae2cb859b17cd 0x1ba23eac2d70611 0xbc248ac2c905a6 0x24aa060c2670182)) (q (w 0x34c1444be785b6 0xd245dc4c3f85e6 0xd4c0778a469773 0x69e0d38816948f) (w 0x165c2cd8d5b0d1d 0x35666ba88309a0b 0xbcc1098281048a 0x72c11881ad192e))) (q (q (w 0x69c682860b038a 0x1a3a0d3cc971ade 0x6b62cb859b05e6 0xc123a4c2f30e91) (w 0x72c2758d7318de 0x66c0c84c97839e 0x16c614419b809e 0x1bdc0678d589853)) (q (w 0x30a40c9836d1442 0x69c10983b30396 0x6520c9c44b1a8e 0x33945dc4195833a) (w 0x351c45b81a702ee 0x16642ca81949773 0x1a843464195834e 0x11a426781950462)))) (q (q (q (w 0x29b42a188ad0c42 0x72c2cb859b038a 0x22dc1a481a702ee 0x224c5dc88a11a8e) (w 0x10ea0c9c8830326 0x166c6ad868f0c16 0x71411782310b2e 0x69c0c9819100b6)) (q (w 0x35520c8c1cb1a8e 0x5dc0e28a6b0686 0x6740c981cb0336 0x22b46a388b7034e) (w 0x1cea117c191032a 0x10ee2e982318dd2 0xc3c15583e50402 0x71411985eb0622))) (q (q (w 0x146c109858b0396 0x22b45358a2707d2 0x351c45b8191032a 0x189a1f2c1a702ee) (w 0xac417b84e308c6 0x24ac1868721056a 0x248424282c70dca 0x162c2cd84ff09fa)) (q (w 0x17441f4821310ce 0x168c1c98403144e 0x2b8c46485230b42 0x66c0c98391064a) (w 0x228453583430396 0x69c0bb819d045e 0x146c1f2822d1182 0x22dc0c88195115a)))))) (q (q (q (q (q (w 0x16c1b641919a8e 0x6560ab82568327 0x18fa0cdc5d11255 0xa4196419d852a) (w 0x106467284fc834f 0x312c35c86da845f 0x190414c8816856b 0x21246b6830a861b)) (q (w 0xb5c40b8293065b 0x2414464830d1062 0x55c12e430d8c82 0x2f841a0845e87cb) (w 0x234c3108cc487d3 0x2304117888289c7 0xecc5be8d40845f 0x220c45084191142))) (q (q (w 0x1a7c450822f1126 0x15ec460857f0ad6 0x8be18688170c7e 0xc2a305c62511a5) (w 0xc1414788311a6a 0x1a3c17981cf0396 0x166c186822f0c72 0x1541b6422f8b2e)) (q (w 0xdf41a48892861b 0x1d8c22080650356 0x220c20183b3075a 0xeb60ab85348357) (w 0x5ca220cab90dc5 0xb1c12c4921806a 0x341611e82569773 0x318a69ac0d308d5)))) (q (q (q (w 0x224a631c5970b36 0xf632b822f007a 0x20c425280cd0f55 0x13fc27e84cf18c6) (w 0x165c30984030f57 0x351e46081910b2a 0x133c3768b850445 0x347c24d8c630dca)) (q (w 0x146c5908bc30c1a 0x219c2c58571115a 0xc4418581f71182 0x1b92631c81705ae) (w 0x7fc2e9873317b6 0x183401e8a6d198e 0x15c4456851b1786 0x20c446088670b16))) (q (q (w 0x1e246a38c63102e 0x5dc4e887cc807b 0x159c55485531092 0x22dc40b85990b2e) (w 0xf63c488c1007a 0x22554c6b70e55 0x1a844504009847e 0x228201ec8c1007a)) (q (w 0x184c20184370f56 0x6442ca85970afa 0xf446088171106 0x15f421e81aa807b) (w 0x185440b8567116e 0x16542cb81910c22 0x133c5c341ab9182 0x100c0d588a109fa))))) (q (q (q (q (w 0x16542cb803d0c2a 0xf63c488c10322 0xf446486991181 0xf46a188c88357) (w 0x354221ec5950356 0x10f445084ff0932 0x165c0d586150806 0x232446081910b2a)) (q (w 0x2c5c27f403d807a 0x1bb20d5c40f064e 0x88c031805f0d62 0x10f621c850e864f) (w 0x197a3d5c59518e9 0x52a58bc647090a 0x126c55d414b8932 0x1af25c3c4fb09fa))) (q (q (w 0x2b82631c0d901c6 0x166c3e6844b1866 0xb3c3304ae18b32 0x1eac4504d1f8c92) (w 0xbcc6b94d479192 0x355606f81069aa3 0x22826acc7890f9a 0x35466ac88931aa2)) (q (w 0xa2c1228c9d015d 0xc2c16382d71062 0x224c6a380af902e 0x2c6264ecd511ab2) (w 0x30cc1374b198ada 0x112c6aec96b01a6 0x228427585990b36 0x32744248d591126)))) (q (q (q (w 0x7642fa4c9d9aa2 0x69a6acc5f91aa3 0x289c291853f0096 0x219c2c58b090a36) (w 0x17cc61688ad034f 0x19d416383110be2 0x33c42ca859b1126 0x205c20584fb0932)) (q (w 0x1e2427e84191106 0x1bda2c5cc9d007a 0x112c13e8b5917c2 0x220c58c88b70b16) (w 0x13ec27e84990832 0xf440b85990b36 0x35bc4648789193a 0x13ec0a5830a8b17))) (q (q (w 0x232464e85950b36 0x1aac347414b8b16 0x17ac2cb859b05e6 0x32740a5865709ea) (w 0x34ea2c5c03d045e 0x195c27a85eb0d56 0x8bc0a5803d193a 0x2be0a5858b015e)) (q (w 0x167c32f84a1034d 0x352429e834f115a 0x187450d88b712fa 0x11bc23581770686) (w 0x1fec0e280e517e6 0x52c40b8599039e 0x212401e8c9d0f12 0x162c570414b815e)))))))) (q (q (q (q (q (q (q (w 0x2bc424814b1126 0x85c49540af8f12 0x10c0208d4e8297 0x339405741a781ca) (w 0x35b46ae41c59a8e 0x2bc26785990b36 0x224c57488490896 0x35344b441c5838a)) (q (w 0x2bc26785970b36 0x1b520e2c1c51062 0x6540d741cf8dbe 0xf8c1f383788b17) (w 0x73e0e7817e8b2b 0x165c2cd86ab0d19 0x195c05784cf0bd6 0xf40e28c9d09ea))) (q (q (w 0x2be064803d845e 0x28d437b80b90079 0x71601e82871486 0x8be1c483850a6d) (w 0x34fc1fe802b0ec5 0x140c46081c50442 0x6b434a86a10a0e 0xa44185831105e6)) (q (w 0x1eac46482d7102e 0x6440e585970b36 0x359a015c831007a 0x228401588490476) (w 0xf2015c0af1062 0x22840158893192e 0x64630d85408057 0xecc2cb859b1a95)))) (q (q (q (w 0xac27a8461076e 0x18d42278a92835b 0x1fec2cd80c51a7e 0x91401e82910b32) (w 0x353418541c5902e 0x6b60e28831035a 0x135c07688e910d5 0xe1625084168397)) (q (w 0x212401581cb0f99 0x3bc359402b835a 0xe260bd8a46835b 0xece0fd82010a81) (w 0x3ec40b8291190d 0x20c40158893007a 0xcb418582f3038a 0xf60ab81ae8057))) (q (q (w 0x24aa057c0af1061 0x2ba0e2cab1081a 0x17ea015c02b1a9a 0xf8c2fc40af83be) (w 0x1a6c55b432d87d6 0x1af41a9846c876f 0x16ac33043fd98c6 0x165e3248660882f)) (q (w 0x17ea2ccc5f5117d 0x56412e459b8442 0x105a3b1c2d30def 0x10dc1c5441785b6) (w 0x1eae2738c768f13 0x165a3e6c28d0509 0x63c2aa47fb859a 0x1f3612287cc902f))))) (q (q (q (q (w 0x20c62c985910c4d 0x21262ad85d714e9 0x3412433c3c70b61 0xbf43714883859e) (w 0x7f409a489385ee 0x19b429a413583f6 0x17044a78ab683fb 0x25c433787fd1096)) (q (w 0x228a336c02b0c96 0x7aa450c69b0d32 0x7ae29a80338066 0x22b60a981510501) (w 0x22de28e85d71a71 0x14ba460c0f70fc5 0x22dc45f48c98c52 0x290e2f28cbc946b))) (q (q (w 0x2b1a523c55b0a5d 0x28d445a4a7581d2 0x17040b94a359156 0x291e28e8a46958f) (w 0xb9a0e8c02b03a1 0xac4c542e78056 0x250e01589429317 0x263a4a7c02b129d)) (q (w 0xac531498f8056 0x29a60158a6894c7 0x2a724c4c02b1311 0xac0084a9d8056) (w 0x5e01580168023 0x21da00dc02b0035 0xac5a248778056 0x2ba60158c8e95c3)))) (q (q (q (w 0x31f258cc02b1911 0xac6964b458056 0x30b60158d2e97e7 0x266a4e0c02b1381) (w 0x3cc460402b8056 0x266e00887e69183 0x1d0263ec2f90dcd 0x2cca643c0110036)) (q (w 0x15f46394c898ace 0x5c4cd4c8f8106 0x16dc2984c978036 0x138264ec57102ca) (w 0x1c62672c3970732 0x312a696c0110036 0xb5c3324d2f960a 0x34ee30f82569a73))) (q (q (w 0x1b9a624c5611891 0x1e5269fc2c905a6 0x34ec3314d4785ba 0x2a260418a889a93) (w 0x178c57484bf18ed 0x1dc465e8ab70bca 0x11b26a5c69b0c96 0x1734349434b8696)) (q (w 0x3be077834a9a9b 0xd2e3c881390e8d 0x31226aec2cd0615 0x23045344d6782d2) (w 0x59e3f7816102ce 0x23fa4dcc94f1371 0x24d26b4c69b05ce 0x8ac0e8493581ee)))))) (q (q (q (q (q (w 0x15f40d98d6b844e 0x35be0b48d269adb 0xd4409981190749 0xfec2794045808a) (w 0xaa08ccab713ae 0x5c00e402b929e 0x275a099c0110036 0xba413343518bca)) (q (w 0x1fbc1228a6902ce 0x1a844664167852e 0x31446042678d36 0x84c0d7416782ce) (w 0xb4c69248c18bf6 0x228c45089709a4b 0x9343f448a18c96 0x4ec09f87449ae3))) (q (q (w 0x175c11586109ae7 0x5c6964d758ace 0x321e00b8c869a5b 0xc3a6bbc2450fd1) (w 0x35ee17c8d79842e 0x35f63f486311219 0x8845404d7f8ada 0x360e0fd817e9b03)) (q (w 0x36163ce856d1219 0x5fa6c3c1870501 0x36143934d898dba 0x15840da4d858646) (w 0x25344c74d8b8312 0x363662687c8929b 0x363e0a987e90fed 0x23226bec5671af9)))) (q (q (q (w 0x23264b885710b66 0x5dc0c38a270f09 0x25264a48d7e9b23 0xde26bfc6d70e19) (w 0x150445a43bf877e 0x16442c78177030e 0x5a457a88aa9b27 0x32a42aa4d9582ae)) (q (w 0x2ba26cbc56b1953 0x135c3e84d998606 0x367607186b89b37 0x23fa6cfc161129d) (w 0x5944e74da18d2e 0x36962ed85529b47 0x14c26d3c6a712e1 0x7426d4c5b30ae2))) (q (q (w 0x263c5fd8a51139e 0x273e0da81b90406 0x1722527ca4f1b15 0x2dea528c53107aa) (w 0x273a5bdc2370b8e 0x31e24e7c16912a6 0x16946a24bfb8af6 0x33ae6758cfa98f3)) (q (w 0x14da6a2c5e31979 0x217a6c5c5b50666 0x228a6d5c4e709da 0x1943a74dad8fe2) (w 0x27046d24daf8216 0x38c5dd4db183a2 0x36ce1a184689777 0xe441ca83ef06dd))))) (q (q (q (q (w 0x36de63183a49b6b 0x15dc0b5833b0a6d 0x36e6515831e8677 0x2fb26ddc17704e1) (w 0x15d43204bed8ac2 0x2aa655485ac9b7b 0x224a367c6cf1125 0x10cc28b4dbf8d66)) (q (w 0x370e07982849b83 0x34aa6e2c1591255 0x5ec67f4dc78dae 0x30de2bb8c369b93) (w 0x96412d82d302bd 0x8a411281d09b97 0x37361f9885e844b 0x31f25d0c2211741))) (q (q (w 0x130c6b44c7d85ea 0x35a6011825c8987 0x1fc26e7c2930c7d 0xb9c3394dd1853a) (w 0x290c2578ae89ba7 0x1dc43258ab71a96 0x53c6d487fc9a97 0x1a3c1fd8ab69b53)) (q (w 0x3b42354dd58c96 0x37660f481729baf 0x2b1e2978ac70a65 0x1fac4a9c08312a5) (w 0x37762f285529bb7 0x1c9a6efc0df0fa1 0x378600d8011002e 0x35d24ecc0e513b1)))) (q (q (q (w 0x27046ee4d758b76 0xccc4cc49c183a2 0x37762dd81d09333 0x378e2dd81e30c21) (w 0x2c6208dc11b092d 0x379617382ed0bbe 0xb9a5e2c55b1789 0x2c626f3cb190bca)) (q (w 0x17a44eb4de98bca 0x19bc52988e29bd7 0x37b626b87ce94a7 0x37be2df84cb0cdd) (w 0x37aa6f8c3cf11c5 0x12645744deb9baa 0x37d615b82ee9be7 0x19ba3d5cdd50f55))) (q (q (w 0x85c69f4df19be2 0x28be2f28a2e9bef 0x23820cdc5cf0335 0xa4449a4df98bc6) (w 0x35de1458d76926b 0x334a6c5c56f1b15 0x1a6c59e4cd38522 0x10f609f843c967b)) (q (w 0x16ba6d4c1551b51 0x111c67745af83b2 0x379634c8de499df 0x66a63cc58d18f1) (w 0x5e44e1419b8b1e 0x352e34d8d4a9387 0x3772688cd1102b9 0xb9c33986770c9e))))))) (q (q (q (q (q (q (w 0x19de032810c85cf 0xaa6eec62d0511 0x2b5c4804dfb80b2 0x240c6f4898e95af) (w 0x5844df4dfd922e 0x8c42ea4dff931e 0x15742f183a08463 0xadc1824e018a3a)) (q (w 0x3062701cd231bd6 0x6c4cd4e058d46 0x266e27684e710ee 0x381e10e82170dd1) (w 0x38265a0894f1399 0x253c2dd8de30ce1 0x192c34c89cd0bae 0x382e1b1831e9bc7))) (q (q (w 0x1a644e68d75129d 0x35d40aa80929aeb 0x3836148802a9aeb 0x742707cde50f4d) (w 0x2d22568c98f15a2 0xc8a708c15102aa 0x384e00b801b0022 0x3856318824b1381)) (q (w 0x385e0c3894f0502 0x2e5270cc2c904b1 0x20c4424b9589ce 0x35543e84e1b8f16) (w 0x387e6aa87b69c3b 0x1d8c12e815b028d 0xd5c24384688ec7 0x18ea1abc7050e16)))) (q (q (q (w 0x131469644878d4a 0x2efc3b64e218966 0x176e2ed86169c47 0x23fa712c03513e1) (w 0x35543dc48ff858e 0x192c46288f09c4f 0x54c0a88284918b 0x38ae70f87729c53)) (q (w 0x37de1858df7061d 0x38b628e855f12ed 0x38be2df833d0a69 0x245a718c0df0f71) (w 0x366c27d4e33858e 0x6f60de82fe9c6b 0x74217fc4b316c9 0x85c3b14205840a))) (q (q (w 0x32b60c38cac96cb 0x38de465897d110d 0x38e625984c50265 0x30fc1854e3b8992) (w 0x84c5014e3d820e 0xf961f28311021a 0x38f616a89f51c79 0x79c33a8c031c71)) (q (w 0x27042f181570366 0x18c412588df04b6 0x192c0c3823902a6 0x7b40f381b29c73) (w 0x1e443da894f1806 0x192c0c38e390512 0x38e416383e49c73 0x41c08680d300ba))))) (q (q (q (q (w 0xf966aa81871c7a 0x38e628e816b13e1 0xf9671583e51c4d 0x2436191831f1219) (w 0x1e443da81ef1bcd 0x245c325869b0cde 0x61c6aa8e3d0976 0x23146f44de79c4e)) (q (w 0x130e25d869b0986 0x34826f3cde71c55 0x348631686331532 0x13546318b6706f1) (w 0x25f40318467090a 0x41c0868419133a 0x1f2c3e787c10f8e 0x2d9e6aa87c50f7a))) (q (q (w 0x36726f4cd3f0ec5 0x367665d810701b2 0x38fe16582d90dcd 0x15b42b38de716cd) (w 0xf961f28e2b0ac2 0x56c65d832b126d 0x2d9e1e58340926f 0x149a6f3cd550f75)) (q (w 0xf946f34e41804a 0x1d8c022847087cb 0x87410b86e904b2 0xeec2df87830622) (w 0x1dac1778c770552 0x133c27684e7058e 0x245c26188c50f16 0x35d434d8d4b18ea)))) (q (q (q (w 0x1ddc0178e2b0eda 0x12ec3ba87870ee2 0x92c144404587ca 0x23141778471929e) (w 0x34c34d89170986 0x61c3b884bb008a 0x1161f28e2b0eee 0x388a261c23d04b1)) (q (w 0x388e3c08d4b8832 0x38e461b827d0ef5 0x532721c56d0a3a 0x96437082d50e2e) (w 0x13ec678840b088e 0x135c5df846b11d2 0x195c6ba878b0eda 0x1e043bb8787005e))) (q (q (w 0x35d4711878a9c8b 0x37a417e8d789c47 0x13ec678840b06ae 0x1db407584d7177e) (w 0x388c3be8e430f06 0x39143258d750f16 0x38ac29c80450f02 0x1dd43c38777005e)) (q (w 0x20c436f404587ca 0x5fc67d86d50892 0x8c0d381db0556 0x9c4664896503f6) (w 0x37411d891f1a62 0x1f9a0d3c0e504d2 0x69c71343578176 0x21ca1f2c0450a72)))))) (q (q (q (q (q (w 0x35543e248318176 0x9740ea83109993 0xbec6984d7985a6 0x8ec435876c9a63) (w 0xf943ba80451bd3 0xf962648dd2808b 0xee400b801b0639 0xdea6e9c33f067a)) (q (w 0x23ac3474e23877a 0x34fc1884e438bca 0x391e5da87c49c8b 0x251a724c23b1769) (w 0x2efc3e849479bca 0x2ed43e84e4b8832 0x19ca727c23b1c9b 0x38446f14e51963a))) (q (q (w 0xe9c1d584f29bc7 0x394e2628c9689e7 0x3232081c1030511 0x192c7284c8d85f6) (w 0x12cc7294e518d32 0x395615d82ee9ca7 0x2a3272bc44708d5 0x24aa72cc6b301d6)) (q (w 0x7dc17a8e5b8946 0x13fc0ea84d509a2 0x95c4be83110616 0x397620c823b05aa) (w 0x206472fc2210e99 0x35c2730c13f1502 0x1f8a6b8c29101e6 0x72731c0b9018e)))) (q (q (q (w 0x23d43dd4e6591ea 0x25944264e678f22 0x2c8e11d8b229cd3 0x39ae1e583f3002d) (w 0xee4190831d17f9 0x10cc00b80110036 0x247428b81490eaa 0x2ff248ec6a70976)) (q (w 0x23bc3e24e6d8682 0x39be226845e91df 0x27640834e718966 0x39d631084689ce7) (w 0x39de469862504b1 0x2e7c17782b91995 0x12cc2268c47118a 0x47e08f82c49cf3))) (q (q (w 0x221a162c1cb0fa1 0x18d273dc76700ca 0x5541dc8e7d889a 0x20ec3db4e7f82a6) (w 0x273473c81189d03 0x16ec0f186149cf3 0x19cc1f28e788b77 0x4644eb84b30bbe)) (q (w 0xfc42dd43e58c96 0x6fc0e183048b77 0x2dee6fa8b7a93af 0x16fc00d801101a1) (w 0x3a0e14e863e9cf3 0x19bc5f08aeb08bd 0x3a1e2bc863a9d0b 0x25c4464864d1ba5))))) (q (q (q (q (w 0x3a263128a5a9193 0x32ce0aa8cb30fed 0xf92490c9210a69 0x16ec4c04e8b929e) (w 0x1f122ddc5dd1632 0x2fa43aa4e8d9076 0x2fba747c4bb09ce 0x2cf46964e9189ce)) (q (w 0x350e6a185b91d1e 0x1e02747ce8d1081 0x345a723c23b1c8e 0x742749c4b3098a) (w 0x193c6d18d6b0bc2 0x17862b885b30c52 0x193e3c28cc70ef9 0x354a634cc6912ad))) (q (q (w 0x323c063833110ee 0x313a6a9cbe91512 0x325c177844d0576 0x4ec5d58917118a) (w 0x31a425d8775123a 0x23147068c869ad7 0x24743aa810f1756 0x139c55b4e958976)) (q (w 0x2eac462894f18ee 0x3a5274bc4bb0eee 0x12ec6b58e971aa6 0x35ae03289b09aa7) (w 0x113462780bd0239 0x1efc6aa877a823b 0x5c00d8e958192 0xbac5d5811d0022)))) (q (q (q (w 0x12ec6668ad10392 0x3a5e1a48d5e823b 0x39b625d8be11cd9 0x28422f0c5e11191) (w 0xc845fe47dd8fba 0x3240618e549193 0x12ec48b844d189e 0x395618e845e989f)) (q (w 0x4ec62980c91be9 0x314e27681490a1a 0x156274ccd550f9d 0x6362f3818d06ce) (w 0x6ba1b3c5cd1421 0x5d470181890466 0xc8409f81131a46 0x30c06380b90222))) (q (q (w 0x231448b8a9b0a2e 0x44625d864b1be2 0x4443da883b0fb5 0x442119c0c904d2) (w 0x8cc6fa828312ba 0x145c061810f0226 0x231448b80c91a42 0x44625d864b1be2)) (q (w 0x8ce50882f31a99 0x3422f3c0e51abe 0x4b451c4d4d8152 0x357e4eb8b7a9473) (w 0x39b25dccbb90ce5 0x20ec3e44e038c56 0x37c46028e029cdb 0x20e45fe4e9b8976)))))))))) (q (q (q (q (q (q (w 0x20e625d8dd31cf2 0x5c73cc3b90641 0x2ec065862b1bde 0x20e66e9883917fa) (w 0x4b46fa8d231bd5 0x3a7625d8917118a 0x1a426a2c4ed1a89 0x3a24435476f8ede)) (q (w 0x33345684e8981da 0x179c267846e95a3 0x72c3db45e781ca 0x3a7e25184fe999b) (w 0x37cc27d4ea1881e 0x1edc1f284d70606 0x201432587d708c2 0x2e7c73e81189be7))) (q (q (w 0x2d041228e09129e 0x1f5c4028df30c96 0x3a2c40f411988c2 0x333408c4b418fb6) (w 0x2c243068dc48233 0x11841f24ccd8a36 0x4644074dc58fe6 0x126436987b68233)) (q (w 0x382608c8c471be7 0x16ec42082c71409 0x22844808e930fde 0x382408c85b30bd6) (w 0x11146d9838c8233 0x1d8a450cadb00fe 0x11440988fb06a6 0x202c47183d51142)))) (q (q (q (w 0x397c2f8864b11e2 0x205440c880312fa 0xc440fb88071022 0x36ce27e84030616) (w 0xbcc6d9864b1761 0xbdc3db4bb18616 0x36ce205849d1256 0x205440c8795043a)) (q (w 0x33c417581f7100e 0xc4418584fb09fa 0x1bc408c82c71762 0x37cc33942eb9be6) (w 0xbae1758bb18c96 0x374c00d832303f9 0x131425980170022 0x2d7e5af867283fb))) (q (q (w 0x20625c4cb890fb5 0xd7469641198232 0x22847388719071a 0xcdc05c80c700fe) (w 0x25f427e880b0806 0xbac1888e5f0de2 0x2ec47158119058e 0x36cc27e407f901e)) (q (w 0x20544038cf109f6 0xc2c10b821d0de2 0x206440182d51502 0x46627a807f0d32) (w 0xc44185821d18f9 0x466064811885d7 0x38aa450c4151d3d 0x1a6403f41198232))))) (q (q (q (q (w 0x30c3ca407f89ea 0x1eda6d9c1191763 0x13f42058cfd19de 0x201c32b8cf109f6) (w 0x1dcc3788819102a 0x1fe08c807f1b66 0x39e54680e71cb1 0x1ee208cc7090955)) (q (w 0x62c66f46f18192 0x1c2646c87ce8317 0x1f3a546c5cd0c25 0x34bc2374cdf988e) (w 0x36ce46983490c42 0x37ce268849d09f5 0x2aea704c4d70f81 0x396627e84fb093a))) (q (q (w 0x13ec24c88ff12c9 0x23fc0e586f091ff 0x39c38648ff8d32 0x1fdc1f24e8b926e) (w 0xc2c1798e77139a 0x94c27a846105aa 0x1b54387814c9d27 0x3a7e4698db3088e)) (q (w 0x11843258b1f07c9 0x24c3fb4b1f89ea 0x3a7c58f81550fbe 0x23fc03f86571d26) (w 0x13ec24c84fd04a6 0x1ed41f24e938d32 0xc0c26482e69d47 0x1ed43dd8ea30f22)))) (q (q (q (w 0x3245a04ea58d32 0x126427a8461118a 0x3a4c5a0c4fb0d32 0x211c6664e9391fe) (w 0x15f40dc4ea79086 0x2c2444081570106 0x3aa6082802f199a 0x371627a86991b89)) (q (w 0xbc75382911d51 0x273445a4ea7820a 0x11bc07587629d53 0x3a9c7548d0307c2) (w 0x195c17b85af1b8a 0x17ac082802f00fe 0x37cc67884fd04a6 0xbcc54081f70426))) (q (q (w 0x23fc74982d50616 0x3a8e34c8ea281d7 0xb5418582f301d6 0x3ae12984f508c2) (w 0x2bd459d815b161d 0x3a9e28d860d0dc2 0x371434c88c5129d 0x3a9a6e2c7f31086)) (q (w 0x53438b871d0dfa 0x20f40418a868dfb 0x2c1c2d78b08950f 0xbcc185830f04aa) (w 0x8f454382910506 0x189c06983430472 0x111c244846b08d2 0x1fc32b851b0dfa)))))) (q (q (q (w 0x13ec2f58105005e 0x1bf627e840319e2 0x2a1e3ef8699163d 0x3aa469f86f70d6d) (w 0x1c5c17982fd05ee 0x195c0a68e510e22 0x12646e286fd09fa 0x3a4c075825309f6)) (q (w 0x383c5a1414d91fe 0x34c1a18d8f1afa 0x534223846b08d2 0x371437e8a870522) (w 0x94c47f8e9300fe 0x3a9407584fb0932 0x23fc27a846101d6 0x3ae47f8b4104a6))) (q (q (w 0xb540a6c0c30f21 0x1bf60e589650def 0x1c2c1758d7b1c7d 0x72c37e86f08e23) (w 0x1c5e6f98e8a8dfb 0x1b2a47fc0c30f59 0x4140178cf10e2e 0x13f4202897d117e)) (w 0x25f445788ff0f9e 0x71781d6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1744450650321683476025132579864580),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(21,6789226072426266509462),(23,548888),(25,98967322140813),(27,896324638614970502),(28,108312969494662),(30,6789194545579405934629),(34,1139537711398584407),(63,139099495997527),(68,4612140924325849178129),(73,1085494518957400233),(82,8892393620047616409769),(85,896305396825923718),(87,508950742452011053),(96,623978001639660807331530440857),(110,1491011),(115,119989355976491107170377732),(117,76473450448173657494372439),(119,391858252457369607),(129,529895767542884515523658399878),(136,633901773527669425845677793367),(139,2150128559605231334346751075393563),(140,307041169708493860410606764060),(141,75566055071195379099197597),(142,633901773564549392749659701335),(143,619035913110468662295442718866),(148,12483567771),(149,7674638254518985408648),(153,981897982155915292),(154,423364206113579034),(155,463914747386470468),(163,262463237818372264577114095620),(164,1153045214430617760),(165,2292174755704676234238832587186220),(166,10267901980),(174,1315079681447600132),(175,1315106069726666756),(179,76472823056228566133055584),(183,8707908163811694452869),(185,810742502202318980),(186,1026919682631049348),(190,1324087980348203014),(191,1324114368627269638),(197,1044962120432017583),(198,1040455772629491847),(200,67627347927078),(201,1035941177416278183),(202,90713736257586),(204,9187550532977523703905),(205,279808000370424893023302664236),(206,140754199961753),(211,459414994439020569),(213,454917444944371785),(214,119989097627488584571437060),(222,32038858770779428822024222),(226,17614238560735380151424580822768017425),(229,53332152868895),(231,32040297616812779986280454),(232,102266259734690),(245,71335072983970160288530573),(248,4868332964281059952614886513688712),(254,9335083947121561804964),(258,860289795288826018),(260,828762948898250902),(274,837766848812695697),(279,8707894637619850805385),(280,33551602663459632861003820),(281,77379443273623589295218710),(282,131953274978448),(283,139104932700348),(292,68725651431484),(295,1126024165750956179),(296,837769598330101906),(307,141302344679536),(309,14698602694),(310,33539064520742),(315,136904768299161),(316,3691380767),(318,137454121574547),(338,109955995066393),(343,3468267142573356998670),(346,255045269358210332626765529092),(350,14094467165),(352,124258908332187),(353,262472003637517751443241058334),(354,1116958684795822135),(360,9187550532977523704007),(369,307041168527758110209454997532),(371,77380587593326032367927453),(373,1819516378978680887),(383,1139547059999326328),(390,1035941177416278159),(393,80273342496835),(398,887298196832829572),(399,896305396087570564),(400,950348591616016516),(401,124804368744580),(403,18610672720312785016853349397329739785),(406,62128782958640),(407,1459221259950268420),(413,1062975419631083653),(416,1026932878649892996),(421,725163654659670032),(424,1153060608331464879),(426,12027664488512367419398),(427,810734253583138868),(429,1044962122311262409),(435,1076416941629423638),(437,963883583378350214),(438,1035941177416278150),(439,1035945575865442438),(443,44535120437273),(450,68725986926609),(452,56630687752199),(464,1121527164670107874),(466,15053020595190753755202),(468,923326993851793540),(470,1062975421309026341),(471,932334193106534532),(473,56631426015279),(474,986377388634980484),(475,139103322226878),(476,119860593524899),(479,418877101442646084),(484,122407650373614628820762655),(488,62126098210833),(489,1153060606586691772),(498,633901773564544893548682969250),(500,1026941675414061256),(510,1012666085185398941849200246788),(523,68727664844845),(525,1080973868241920017),(528,2271892346101135253292025345753104),(541,33854018603818425759678508),(542,8302034753246343667857),(544,2150098843603716468584700197396484),(568,6899906536868322492566),(579,139104932921569),(582,1765472634030112814),(596,262472305979671133941301526556),(609,4027015221),(625,495452590168531017),(633,123160269340877),(649,9445746396615621025952),(655,68727664902197),(678,30240126844959),(679,563017031214735452),(709,455615133428830154069354389554),(714,52232104517700),(715,68726724984891),(716,1080924390957080656),(717,62129655382033),(726,13429734148748914294828),(727,37480832969660160073408558),(728,13429788191944442740780),(733,77380587593318886549151906),(739,1080994217999302828),(740,1135039063399170220),(741,1135037413527748780),(745,1648379043718479918),(746,1648378493358686254),(749,77380144830941916288123055),(752,633901773933556344464889684130),(755,9445196884334363467801),(756,1080995317645164718),(771,1076486768202145926),(773,463922444504735795),(774,56631426293839),(801,136905372795064),(807,69520614010078284644802584),(820,824256599484973104),(822,77380587539283939437707318),(827,4899151889),(830,1076488417469587590),(854,1751936540138848260),(855,391858252256043033),(856,1769950938648330244),(857,1787965337157812228),(858,8855464086055177527368),(859,1751958533056086060),(860,1823994134176776196),(861,3318039),(862,1842008532686258180),(863,1126024165750956215),(864,21763099804354644795244548),(865,3252489),(866,3318025),(867,122608969900183),(868,2515298598550835422096582739853378),(869,131951663906868),(871,32040223852353383303471108),(873,53332488675359),(875,3252519),(876,3285287),(878,3350823),(879,1769972931565568044),(880,14352044320389790793794),(881,1783483730447679532),(882,14499618272979467206722),(883,1819512527466643500),(884,1842030525603495980),(887,2271773491464582780496249394085892),(888,10268082206),(889,30238650343432),(890,1116961435118133277),(891,84116733599774),(893,3252549),(894,84119149797431),(895,3318085),(897,3252551),(898,3318087),(900,8854941611871003263001),(901,14942340130748496445506),(902,14610298737421724516418),(903,3219805),(904,279806488733480985624857468957),(905,80273342496875),(906,127008492937417),(907,76472970495026982466281545),(908,92368775725188),(911,1026900988382969956),(915,900800198816596040),(918,3285357),(923,1134987379439861884),(926,1080944183911415920),(927,963850593599782998),(928,819735405523927094),(932,828762947890700311),(933,657604719426961424),(938,1153060609002791112),(945,32040260759361126771572742),(951,9445858970105576833046),(956,1121500773102297223),(957,684627416702812184),(964,8892375602350102462660),(974,1035908187637710950),(980,139104932864184),(981,633901772974244574092791578648),(985,1139548152262303761),(991,80273342496798),(998,824258248752439446),(1002,68723637919792),(1004,14966988897),(1006,77378262682007271071334422),(1008,33852395074151213481426960),(1009,1008886589873487968),(1011,810728206269186100),(1012,8523224525002509721750),(1016,16711950520),(1018,98414478770258),(1021,8389492795),(1028,6644211748),(1035,8560329705973257527431),(1041,1031448572636463213),(1048,1116979028244332664),(1050,101715094208564),(1052,633901773121827541579378098328),(1053,47832447229983),(1060,132506655170758),(1065,138548934582325),(1067,9445818463007428714545),(1069,1085493419378811016),(1071,1117012568181407864),(1073,574464933503090080909326614660),(1075,13429788191944442880044),(1076,9150409303414520447096),(1077,47832447205407),(1079,77380144857964065217847501),(1081,1116972980930379896),(1083,123710025072775),(1089,68723436593188),(1097,1783483730783207455),(1104,62128917159965),(1110,104465954168995),(1115,132506655170726),(1120,455613017697956356830343823440),(1122,140754468700333),(1124,76472860008253061803851908),(1128,4026982431),(1129,463922444504809545),(1130,855785096552554646),(1131,69823140833611887920095368),(1132,436896997308620825),(1133,118211594543302),(1134,463922444504735766),(1135,1071984270166614182),(1136,140753462083795),(1137,77380587633869427754893516),(1138,40133852315665),(1139,67624126308374),(1140,51682885394454),(1141,1564732),(1142,34088551882774),(1143,8264573738419023700021),(1144,140754468831452),(1145,1013428127551529110),(1146,3691421725),(1147,5570469917),(1148,139104932954332),(1149,60480052568134),(1150,62126568210449),(1151,131951663906844),(1152,140754468831420),(1153,1139534415548293293),(1154,16980582632),(1155,139104932913353),(1156,53331683303455),(1157,8707894651363880632489),(1158,574474000446768720772995268740),(1159,8523427204579471057065),(1160,1040449725517078678),(1161,123709152665801),(1162,1842030525804879918),(1163,139103322210492),(1164,833251703239147548),(1165,10268082204),(1166,139104395993248),(1167,3691421732),(1168,71335072983970160288563368),(1169,11275542580),(1170,109961431023668),(1171,100065826226228),(1172,136902687924377),(1173,262470492037476332793191841836),(1174,1085498914319466658),(1175,6789226075724801294471),(1176,109413554995334),(1177,7933005284632488460420),(1178,855784545856987271),(1179,55530236583941),(1180,1564720),(1181,8389001245),(1182,101715093667892),(1183,833251703238606876),(1184,9187518998432538239112),(1185,105015844151461),(1186,101715094102070),(1187,77380587593317786634698909),(1188,571989053461507392895953584260),(1189,8781695141206178586793),(1190,5131920104067335264631718816268438),(1191,105015642783906),(1192,1153058409375244457),(1193,8560194574892745908377),(1194,950360688727212182),(1195,16980385980),(1196,1008908031625199712),(1197,69823878703367138647023751),(1198,101166009729078),(1199,1040445326731427912),(1200,1450044),(1201,1035950524204638342),(1202,4026982453),(1203,8560194581484983255065),(1204,137454927200316),(1205,14899929238),(1206,83566910693400),(1207,1121498015665127448),(1208,9445872513900143747292),(1209,83567112019992),(1210,7583793169),(1211,1044961022799585444),(1212,34088551882790),(1213,68725651243061),(1214,62128917299273),(1215,684600476050317336),(1216,140754468847838),(1217,277332120402534598015944507438),(1218,9187523483888545759384),(1219,108307264643142),(1220,6789226075725002719382),(1221,76171182117838041390874820),(1222,623994324093810174514053849224),(1223,1139514621721690274),(1224,563012082606932016),(1225,62128917127235),(1226,32989040255012),(1227,563012082606768164),(1228,9335097462319832735945),(1229,1013432525396541492),(1230,62128917282889),(1231,9445818464106941382829),(1232,563012082606833724),(1233,9298244508218461790415),(1234,138000387637410),(1235,8389042224),(1236,508960089106333704),(1237,98960073482292),(1238,30240126844950),(1239,68727664943149),(1240,47830836387848),(1241,10133643272),(1242,14026547292),(1243,1085493418707771593),(1244,55617340012340872215863458),(1245,1237017),(1246,8892393620595224207441),(1247,846777897297813668),(1248,70126220951326327857029282),(1249,56628540219439),(1250,563009333827764284),(1251,563012082607030332),(1252,141303955292272),(1253,1122329),(1254,139104396042430),(1255,76473118411300978417803400),(1256,30239120154649),(1257,30238247550983),(1258,47832447107103),(1259,12819284141),(1260,100061396803607),(1261,4899151877),(1262,900767759061950487),(1263,756658069551235097),(1264,1080956276055982153),(1265,8855256863845388984374),(1266,8855337975368127332406),(1267,423386198426705951),(1268,59380406312996),(1269,123151745278007),(1270,391851654179504153),(1271,1080917242319282206),(1272,1044961022799282309),(1273,47833453846550),(1274,12012978229),(1275,136901614051380),(1276,8389042226),(1277,68725986730013),(1278,77380476876833894348415110),(1279,8389058613),(1280,9297717512835560947737),(1281,8560081976655523119113),(1282,123151745253431),(1283,8855247856646000025652),(1284,8254881845),(1285,9445818464106941358256),(1286,117658684162199),(1287,60480052420678),(1288,495452589698629654),(1289,508946894765039624),(1290,1044962122512515238),(1291,1121523316177813670),(1292,117657945956485),(1293,69823804902881143901438114),(1294,1013428127752904902),(1295,14430027923),(1296,118210789040275),(1297,14430027926),(1298,9150553435095270719608),(1299,60480052568102),(1300,136904567234744),(1301,896317493198864519),(1302,56630419439654),(1303,1044962122512392367),(1304,136904701452472),(1305,569516195697485668369336287366),(1306,747659117976141924),(1307,9445746396615486808224),(1308,77380587521260193804951709),(1309,968375087236669593),(1310,9445818456958974943392),(1311,563017031214735420),(1312,1071983720075149383),(1313,1139537714419056815),(1314,136904701681848),(1315,1085497268072390852),(1316,1153060608667295932),(1317,9445872513900143747260),(1318,8855401035659521876039),(1319,574474002144125892829205790855),(1320,623994323909329235073576566948),(1321,633901773896658352168423358624),(1322,1013430327111630998),(1323,123709488152726),(1324,8449626707038779580580),(1325,463918595878494230),(1326,1080963973643952151),(1327,495452589698654246),(1328,1076461478293684399),(1329,77380587359119061139497122),(1330,123709488251030),(1331,4612194980715517313041),(1332,6789226077374270161046),(1333,56631627399206),(1334,463926292795432998),(1335,8892371098750474584199),(1336,1080995317645303982),(1337,140753461821619),(1338,47832917008403),(1339,563012082607030325),(1340,9445818455308029493410),(1341,56628540227631),(1342,136902688039081),(1343,68725987065885),(1344,3557163037),(1345,11275542662),(1346,563012082606874641),(1348,8892344063958369771673),(1349,8486403092793753395252),(1350,8892393620597372223599),(1351,7583809553),(1352,98966516506685),(1353,522466313918402277334697787524),(1354,132506252443855),(1355,109963377180735),(1356,633901773896658357116427010258),(1357,1139542662422733010),(1358,8892371076209278525576),(1359,1085494515803168934),(1360,824251101054427268),(1361,68723167977501),(1362,6752319063033396625460),(1363,30240126787613),(1364,277331515939669825596911108140),(1365,999917328870596761),(1366,1116958681976741911),(1367,846777897163571333),(1368,3154370577),(1369,508960089106317320),(1370,62128917282893),(1371,140754468716734),(1372,14647012062339038109700),(1373,123314603042287727034376258),(1374,1139540462862303411),(1375,508967237811044429),(1376,53332488708127),(1377,140754266480735),(1378,7584178224),(1379,626467786025566774630070681732),(1380,34088551653395),(1381,1080994217999442092),(1382,9150589481488167305336),(1383,45633893752854),(1384,77380587593326032837787810),(1385,8993136692),(1386,7674777890300112208007),(1387,1153060609606656188),(1388,118211594543305),(1389,139102315454665),(1390,7584178256),(1391,508966137896763471),(1392,65894390187793823386845316),(1393,563012082607079492),(1394,138553766846531),(1395,8389484636),(1396,77380587633858430155210914),(1397,1067478469435760772),(1398,8389361723),(1399,307042983687519094362476134449),(1400,144296838723706290810476723457673614475268),(1401,139104396099806),(1402,7181475876),(1403,139104395968702),(1404,9298127387684947132540),(1405,18611342099259593226771535723690819600),(1406,34088551833622),(1407,8389361709),(1408,123709488029849),(1409,7932991765588678590614),(1410,56631425687559),(1411,56631627227183),(1412,59380540940324),(1413,463924644064911433),(1414,56631426162767),(1415,1459210814321369092),(1416,9445818460808339390640),(1417,59380540940356),(1418,55531578957860),(1419,68726725271643),(1420,9445872507299181199522),(1421,56631627014151),(1422,1548350),(1424,68726255132717),(1425,30240126787606),(1426,8389091359),(1427,436889300592959505),(1428,1026940575633997924),(1429,76171551124778208997392574),(1430,14765670469),(1431,8560118005452541853745),(1432,1135006621698670716),(1433,1085495069048881318),(1434,968382778046119959),(1435,7932991765588678590617),(1436,3221610527),(1437,7181475908),(1438,139104395993295),(1439,1153060609002537133),(1441,139104395952316),(1442,1013429776953188487),(1443,63778253305456582278062212),(1444,1085495069049110694),(1445,981902380337037398),(1446,53332622827593),(1447,62128917282833),(1448,1035950523265114246),(1449,8389091383),(1450,130857119236286),(1451,74961592138865116760277112),(1452,968389382095954055),(1453,9150670546281123864696),(1454,3691241497),(1455,1153060607593316540),(1456,454903699236519941),(1457,56631627382820),(1458,279806489139255303253973671942),(1459,1026935627428962436),(1460,8486470663288422318214),(1461,16712081592),(1462,136905372393653),(1463,508963389319012425),(1464,16712081640),(1465,9335178527112722612397),(1466,14831853662),(1467,115461875048542),(1468,12913148744694349021214),(1469,626472924366137510876149022876),(1470,14966071376),(1471,122603130593353),(1472,1126021966526472382),(1473,8855446076609772716231),(1474,53332622778385),(1475,123315045795675641727402050),(1476,103366442377268),(1477,999917328870326343),(1478,999917328869679127),(1479,70126220933327874010955926),(1480,140753461821563),(1481,12147802140),(1482,8855450587906115731568),(1483,8389115933),(1484,9482671416008819392678),(1485,9482671416008282546342),(1486,8389533741),(1487,15436906723),(1488,62129655521297),(1489,9445858997602965242062),(1490,9150490364358582894712),(1491,7674750867053080666247),(1492,8523395679379461947524),(1493,140754468872397),(1494,963817602948472855),(1495,53331616145476),(1496,11275542556),(1497,12148080668),(1498,30239925461017),(1499,436899747228942367),(1500,9445872513898733019186),(1501,47833654960135),(1502,56631627333679),(1503,53332153073695),(1504,136347495424055),(1505,563005485335814217),(1506,1085497268072390820),(1507,1121526065091354820),(1508,12148080774),(1509,9187519006128649724039),(1510,1121527164602982497),(1511,563012082741321796),(1512,8560329699926614810820),(1513,14765711556),(1514,125908847050953),(1515,508946894765105169),(1516,118210789040263),(1517,68725987041367),(1518,563012082338472009),(1519,1126026915805282482),(1520,14765670533),(1521,9187564047624830509190),(1522,5839020087),(1523,2535563670948496279326199804018734),(1524,9445818456959444811977),(1525,69822882502617717389164677),(1526,69823915520293541906776200),(1527,1153058959735447774),(1528,8389115957),(1529,75262642858011976906588310),(1530,5839020054),(1531,1153052361591742654),(1532,1153054010859184318),(1533,1139547611097137321),(1534,139103322128580),(1535,70126147096801536703266948),(1536,15053034108739421585474),(1537,1139548160517439645),(1538,140754468610253),(1539,70125593482758460514418760),(1540,1062977070777835684),(1541,9445746397715132317841),(1542,118211594543254),(1543,139104932839614),(1544,140754200355017),(1545,68723033915428),(1546,127008023134415),(1547,131398552535110),(1548,140754200436967),(1549,140754200355045),(1550,16712007905),(1551,14899929286),(1552,122060220809351),(1553,14899929223),(1554,72846340682231216505757705),(1555,136905372795105),(1556,118211594215559),(1557,6308945987),(1558,9224444015624163000482),(1559,8892375592454497796232),(1560,139102650998985),(1561,137454121795635),(1562,8560329692229227577479),(1563,1040457421494231175),(1564,138003609215111),(1565,122060489285767),(1566,14027391043),(1567,824256599484260375),(1568,1153045214430683344),(1569,127008023060630),(1570,77380144857966262831538351),(1571,139104396026076),(1572,1040457421158686884),(1573,10847149439983603335174),(1574,1040457421293019305),(1575,1139534415481110681),(1576,139104060448988),(1577,77379554481075166639390873),(1578,136904701313193),(1579,1121528810648707225),(1580,14831853648),(1581,1040449724912705683),(1582,64987400661665223802036359),(1583,1648379043718479911),(1584,12818817077),(1585,15089828501747556081668),(1586,16980582584),(1587,69521425950599287018160262),(1588,139103320858677),(1589,125908847091913),(1590,122060489285782),(1591,122060220588185),(1592,828762947891413139),(1593,8892375602350102446216),(1594,16980476129),(1595,981897982155882520),(1596,309519165997544756919495245870),(1597,8560226109437798326425),(1598,1819512527802261548),(1599,139103321235523),(1600,4161183773),(1601,84121028632628),(1602,10268680253),(1603,981897982156128310),(1604,1085494517078237350),(1605,423386197889835030),(1606,423386197419876377),(1607,8892344063958235553945),(1608,102266998014131),(1609,8449626711987856973988),(1610,136904298651829),(1611,981897982156111924),(1612,508960090045882399),(1613,968389381894627481),(1614,1085493419445690537),(1615,828762948696850457),(1616,116006664814642),(1617,8560302670631463428232),(1618,262470492037476336092465086468),(1619,68725986951197),(1620,70126220951341722898841734),(1621,131399223705680),(1622,574474002033391393988452622470),(1623,8560329705973458739335),(1624,8560320698774741164228),(1625,136905372229734),(1626,136904768413865),(1627,9445872508950931800237),(1628,14093951069),(1629,55528894382085),(1630,139104194666718),(1631,1139547611097129129),(1632,8154384229017440518280),(1633,463918595274121235),(1634,495452590436966473),(1635,495452590638293065),(1636,123151745474585),(1637,139103389237426),(1638,147019596870127848735323388234053750005806),(1639,1324087980348203017),(1640,423386199231766547),(1641,8560113501852780404871),(1642,262472306053458110236139733022),(1643,1648378493358686247),(1644,3800466176181677580310),(1645,563009333559263261),(1646,4612194980717128024093),(1647,1139536614570983454),(1648,1157556511042060466),(1649,563012082741321764),(1650,1576312652513779742),(1651,67706598095883976588689504),(1652,139104932970718),(1653,279805279438672425981776543748),(1654,122060220211335),(1655,50033617788953),(1656,6510329933),(1657,17614238560735380151456110419145769004),(1658,92369513922692),(1659,136904567087273),(1660,1044945627757215877),(1661,30830043577577798159613956),(1662,2515281262251981717995589676318748),(1663,262463237744553761983627837444),(1664,19949268479188366558019588),(1665,152464114477142015958780081212700852887598),(1666,32989308690468),(1667,136904701305001),(1668,71939646596753318401589398),(1669,55617081717386495296479377),(1670,9224371956933029675155),(1671,8892402627796626940069),(1672,19949194683203772953444356),(1673,32038674285319895036256262),(1674,508967237542551600),(1675,1008926177124515936),(1676,262470492037476332790507159556),(1677,122060220588179),(1678,945868635180155013),(1679,68726724976693),(1680,9445872508401713119411),(1681,103915929854108),(1682,55528894382125),(1683,846777347407683748),(1684,8560329705974398263431),(1685,119687567288493311217205314),(1686,119860593524904),(1687,10847149439983603335191),(1688,391843407708020761),(1689,423386199231815705),(1690,83019436843090),(1691,963883583378350217),(1692,68726725247029),(1693,67623992074276),(1694,828750302635253896),(1695,1819512527668027438),(1696,1035949974515990728),(1697,1153060609002840232),(1698,139103724904655),(1699,92369446740029),(1700,563000534983155748),(1701,5608319158497749573656),(1702,810733705035440260),(1703,3210048751038498021398),(1704,508967236401504301),(1705,5192923329040788625404662987898904),(1706,5838725145),(1707,5838921753),(1708,62129789599789),(1709,1564849),(1710,8389115963),(1711,626472924366137510876283306140),(1712,139103322169540),(1713,14765711493),(1714,139103322169477),(1715,1040457421158785193),(1716,32988905676805),(1717,391853301836226577),(1718,596747854320938922644857962632),(1719,1031427681043259561),(1720,1040432130579177619),(1721,1013398437112283152),(1722,1139543212379529385),(1723,1040432131384615062),(1724,434221),(1725,7583752239),(1727,10884056434532395089986),(1728,62125963976721),(1729,1324114369768120326),(1730,490279570148915054280358805576),(1731,8523251547150365376681),(1732,1842028325774876678),(1733,1085493418036633764),(1734,8449500599101850173470),(1736,55314591999050906608640024),(1737,100616656707691),(1738,99517145063531),(1739,616563963369094323334083297414),(1740,77380587633858430155284642),(1741,1116958684795887703),(1742,122407465870133548290555929),(1743,7047480494406002581666),(1744,139104932823228),(1745,9335097462319832473769),(1746,8892375605650314879142),(1747,9335178533710396661980),(1748,1139536611148849264),(1749,1117016417612955768),(1750,1121528260959535200),(1751,6641476425017444212758),(1752,596757225156504618829234905250),(1753,10847149437785721086006),(1754,70126184003803232857030790),(1755,2150158273491163044391430960373764),(1756,60150848751903525773131908),(1757,91812912316438),(1758,136904567095465),(1759,262463237929012188374643032068),(1760,9445818456959310471328),(1761,6789226075724599992467),(1763,89162190343223924555874370),(1764,17614360195764928077432756408097587204),(1765,1315106070330753028),(1766,9150661540731674001528),(1767,140754199961769),(1768,136904298537113),(1769,125908712800453),(1770,140754468593854),(1771,423386199232012319),(1772,851279296895164548),(1773,8560118005452340666440),(1774,1130507972356915350),(1775,1116958684124225559),(1776,981897982156275784),(1777,1139543212447031479),(1778,9335137972723360481437),(1779,100061397041177),(1780,684594975807545368),(1781,9445872508401847091374),(1782,1080925489730412631),(1783,9445872513899338244253),(1784,77380587633869427754893521),(1785,53332421566493),(1786,860291444757594268),(1787,1819516378978697269),(1788,1153048513099751631),(1789,60150848751900227708141703),(1790,633901773195614518972184436898),(1791,626453277218428270220366127266),(1792,136904701681871),(1793,9335183030162929844424),(1794,139104932995303),(1795,1842034377115516977),(1796,900773258164101192),(1797,8523301094991194112132),(1798,6752283043033209053334),(1800,132506722295971),(1801,124809201172684),(1802,70126220757667695589400738),(1803,70126220762173494240026786),(1804,3959857202),(1805,8855198339041673674776),(1806,136347495620633),(1807,11275001881),(1808,139103053660328),(1809,364833905914200072),(1810,127558718603397),(1811,98961885397017),(1812,101167352012950),(1813,11275534423),(1814,127008962584740),(1815,1139536614974398628),(1816,810695765172363287),(1817,139103322210365),(1818,1116958684795863127),(1819,9150666034429723156574),(1820,1044962122512277637),(1821,139103053660188),(1822,824249994830913561),(1823,1819512527667970077),(1824,454917440850173957),(1825,1153058959063900220),(1826,1819512527131115566),(1827,1008889885857603637),(1828,30240126787609),(1829,9150125554644139302985),(1830,1116958681976946713),(1831,1116958681976971289),(1833,1139532215585505332),(1834,8117513237424191357060),(1835,51683154124822),(1836,123314603042287727302688797),(1837,17614238568165740544017971682778382365),(1838,2292174757820628446446961331445789),(1839,92368641335345),(1840,72543850968404178132967453),(1841,123155571064928),(1842,5756041750219114078261),(1843,100066027544606),(1844,1116992771199565877),(1845,1076480171736342663),(1846,1035883995227152437),(1847,14765744324),(1848,16980336836),(1849,12214525977),(1850,54432134520902),(1851,3800452665382795706421),(1852,65894242622850078675615876),(1853,9150485859658302169097),(1854,137454121869490),(1855,137452779569315),(1856,92364815654965),(1857,140754199847065),(1858,77380587633862830148174024),(1859,140754200436937),(1860,463918595274367007),(1862,1008859098928046133),(1863,1008906378532282421),(1864,9445858998152788189403),(1866,815231805896556631),(1867,3800421132488084480025),(1868,131948912238617),(1869,77380587588826834210005192),(1870,77380587588827933721395361),(1871,2515273834914088168105286662799388),(1872,53331481927709),(1873,76473450430192800331366430),(1874,626470505924139414808539938844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715286,get4 s2715286 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715286 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x333439e8d711171 0x212c2d78935018e 0x41401788af117e 0x364c041803c8b5f) (w 0x22044558af5108e 0x102c10e892b128a 0x7dc17982f70b5e 0xb54540830b0426)) (q (w 0x38fa01ec105005e 0x20b4185830f160e 0x1c2c49a895b05e6 0x2494415882f0fce) (w 0x32406380b9124e 0xf449e86cb0816 0x41401786571be6 0x13f437e871719e2))) (q (q (w 0x1e9a01ec07f01d6 0x1e94129895b1626 0xc3c19285f31236 0x3dc54982f308be) (w 0x1e7c3c9893f126a 0x2e4061801d0f32 0x126427e88ff018e 0x1f2c49545af89f6)) (q (w 0x7dc10e8259047a 0xbc16a8a810616 0x1f3c20586f1020a 0x1c5c2d78df3007a) (w 0x1fc27e8cf10dfa 0x72c66f403d81d6 0xf427d897d0932 0x13ec24c8c4681d7)))) (q (q (q (w 0x368c6fd45af807a 0x14742b08c4d195a 0xe9436e8db31172 0x212c6d488bf0522) (w 0x33c44be8405093a 0xbc23084fd09f6 0x1fc2d78371020a 0x23fa075c0eb007a)) (q (w 0x3ae07585af12fa 0xcdc2d7c5770729 0x1b2e0828e1b110a 0x16be19b80830b5d) (w 0x1bf60e588f50de1 0x33f42238dd70f81 0x220462386cb0816 0x33c420184990b5e))) (q (q (w 0x1fc32b84fd09f6 0x4ca365c105005e 0x16bc2188e71084e 0x10c63cf8745066e) (w 0x3ac01e86fd0d95 0xb5447589348d97 0x31c05c89250e4e 0x1b2c20185af107a)) (q (w 0x1fc01e80eb09fa 0x16bc061879e8d97 0x1fc27e86cb0806 0x1d2a01ec0eb007a) (w 0x540a781511a16 0x6b2075c019001e 0x6ac4c140e981d2 0x29b4663851b02f2))))) (q (q (q (q (w 0x192c34c8bef0f92 0x135426787c70f96 0x6b62f584d709a2 0x1b2e2c78cc71169) (w 0xf4082802f0359 0x1f3c72e814c835b 0x135c082802f0f96 0x16620d6c1ad007a)) (q (w 0x12322ccc58d0b1e 0x29b437ec6e503fe 0xbaa365c6cb198e 0x3a8436547179c7e) (w 0x135c0d686f08e8b 0x215c18841ad807a 0x292c24c82c709fe 0x16cc3258c470d32))) (q (q (w 0x6b403f87938ae2 0xde4012832e90af 0x335c13848ff86fa 0x1b2447f84670692) (w 0x34ac37286fb0e66 0x249620c84d109aa 0x5dc28e85610aa9 0x119c1a482710f92)) (q (w 0x13fc1e183790686 0x1f2c3e789250832 0xbc32b852109ae 0x6b411d8857020a) (w 0x135c378807f007a 0x1d143e441ad807a 0x13d423087c71d4a 0x192c34c8bef0bd6)))) (q (q (q (w 0x6ac6e38cce8e8b 0x29b428d85d106fa 0x215e20c8349198e 0x6bc49581571a09) (w 0xb541098217043a 0x2302492c1191502 0x249458a85a102ae 0x1f442b87c9030e)) (q (w 0x10643d984ff0e8e 0x1f1c3e587cf0522 0x41401786570f76 0x1d1426b84d109aa) (w 0x414017807f04a6 0x135c26884d5099e 0x1bc432581ad007a 0x34aa2d0c03d09ae))) (q (q (w 0xf0c3a2c8ff0df6 0xd246c648c186f2 0x106427f88c10686 0x1eec3e587930f9e) (w 0x135c082802f00fe 0x168429081ad007a 0x168646084fe835b 0x2ee2460c62f1331)) (q (w 0xbaa492c64b0d32 0x249e16a84a30e16 0x126449287cf029a 0x1354082802f09fe) (w 0x135c3e5823b09a2 0x2bbc540493f807a 0x146c19287910a46 0x24943e483950992)))))) (q (q (q (q (q (w 0x17ac34c8bef0afa 0x133c082802f0cae 0x20c32584d109aa 0x6b401e84d70f82) (w 0xbaa492c40300fe 0x1f3c20a870b0dee 0xbc3e3893f124a 0x8ec26884d5020a)) (q (w 0x1bde01e84d70f96 0x1ecc49380c30861 0x1e4c20187cf09fe 0x1f043e586f70b5e) (w 0x1354082802f00fe 0x6b401e84d709a2 0x228438841ad8c96 0xf426b86f08863))) (q (q (w 0xbcc64041ad835a 0x13d42308ea31d4a 0xf426b81ad04a6 0x1bde261892a835b) (w 0x22843c9c217043a 0x1354492ca8105aa 0x53426b87cb09a2 0x41401781ad0f9e)) (q (w 0x135c378803d09ae 0xd242f3403d807a 0x17d41e38118829b 0x249e0e5876c835b) (w 0xc4249fcd57007a 0x6b427f49838136 0x37946fa83e4835b 0x1dc434c8b43118a)))) (q (q (q (w 0x2a0416a87929333 0x1e4e205802f1be6 0x5dc29d87f50511 0x15dc19b838e8a77) (w 0xc4412a8b088feb 0x344a12ac5f10bda 0x1db44a7813503a6 0x9546c885410512)) (q (w 0x146c3138239047a 0x1241a187f50f06 0x1224235846901a6 0x1e4c67e84470916) (w 0x102c3a1877d0102 0x26643c587b312fa 0x13d423086570c96 0x1e1c3b8802f00fe))) (q (q (w 0x1143c2893f0eee 0x100c678803d04a6 0x12627d849909fa 0x2a4a09ac577139d) (w 0x9f466584451a6a 0x192c3b8807f173e 0x122e49f803d0eee 0xa2c17489b9131d)) (q (w 0x253c1404793848a 0x349c2458161030e 0xa2c3b887931ade 0x1ddc122807f019e) (w 0x1243ba893f007a 0x215c2d04049807a 0x14fa245c4190692 0x122231c62108c6))))) (q (q (q (q (w 0x1f22024c03d12fe 0x39fc1f245a19aaa 0xb1c18582f31baa 0x118434c8bab1686) (w 0x3a7a42bc64b09ea 0x3a624bfc8d311ee 0x12427d849910ae 0x2a0416a8b6490af)) (q (w 0x111c47b8cfc9333 0x276402448f788d2 0x74c10b8d129373 0x14ec179894f061e) (w 0x189c11e82550a82 0x146c4cc8cfd0912 0x1d1c04087f50f8e 0x102c20187b50f82))) (q (q (w 0x1fc32b84650686 0x34c32587b3127e 0x23dc02480df01c6 0x26e42058cf11856) (w 0x13f427d897f020e 0x1f2c32b893f0092 0x12442b810701be 0x390212ac0491c4e)) (q (w 0x122232c10d02b6 0xf402282550b42 0x8c4048d2e84ab 0x41c086846718c6) (w 0x34ac1d286d70913 0x228429dc4d109aa 0x6b626884d5035a 0x6b2244c6dd0911)))) (q (q (q (w 0x6b624484d11576 0x128c244cea50f9d 0x24fc27a84610a76 0x128e024825509ae) (w 0x38c04d80230ddd 0x35e40fb82b1047e 0x97412c8107021a 0x122454082d50616)) (q (w 0x13d423084a309fe 0x12412a84d7127e 0x95426b87cb0f7a 0x5942e085368913) (w 0x1f1c6168577066e 0x192c3dd87b50f82 0x14ec1e183c71626 0x122c26b84cf09fe))) (q (q (w 0x95424481ad0b9a 0x195c03f893f0092 0x17c43858e448947 0x6b42e884a3082a) (w 0x134426a893f0cae 0x6b6244804904aa 0x164429f8467020d 0x12412a81ad0b1e)) (q (w 0x95426b87bd0f72 0x11412a84d70f92 0x39cc024403d807a 0x25746ff8a68835b) (w 0x34c0d6828b0412 0x1fc49f803d020e 0x367c4df403d8092 0x15dc4bb40498502))))))) (q (q (q (q (q (q (w 0x8c012852880ff 0x8260228784835b 0x2e419b8e0b0721 0x38b40a78e390106) (w 0x91c22d863484ab 0x2b6a123c64b1382 0xfbc1b780171182 0x20c2d78e710722)) (q (w 0x89c2ed4489866e 0x4419044a395a2 0x7f40f48df48a77 0x240426483e50b76) (w 0x36a42d98699188e 0x219435b41fd8bd6 0x38c0af86cd0d5a 0x9740fb823d047e))) (q (q (w 0xc2c12c81071af2 0x4321f2c2d50622 0xb541f285db9ad2 0x203c3538d4287cb) (w 0x2a9c3db4627807a 0x1f12377c8030f2a 0xf440747cb93aa 0x2c64740880490af)) (q (w 0x204466385cd118a 0x12ec3eb880b1006 0x179c402486590ae 0x240c0648b190ee6) (w 0x20441a48cc70b9a 0x219425d87d71016 0x313c696486590ae 0x245c46285bf18a6)))) (q (q (q (w 0x23063b984bb18ea 0x201406f83671631 0x12ec46285e70f6e 0x219446083490fae) (w 0x215c34d880b10ae 0x3a7428b45e79026 0x192c34d80c91be2 0xf440788658976)) (q (w 0x1a6c28b48c18c4e 0xc845a287951cc2 0x2e473880c31006 0x230419b80c917aa) (w 0x12ec31387d7018e 0x38ac2f3803d101e 0xe54028838a8bcf 0x23de5678a5a9183))) (q (q (w 0x20a2481c03d1d19 0x1e04481893f8192 0x32043d14903807a 0x266626788dc92ff) (w 0x25fa4dcc03d1cc5 0x26e449a82f30186 0x240c42081671052 0x59e2f3803d0f02)) (q (w 0x9a411d886b1ccd 0x25fe17d86f09207 0x29245af80c715d5 0x12ec4bf830b058e) (w 0x133c4f3497f8d4e 0x2a245f486f10686 0x247409d890312fe 0x179c43284bb0d4e))))) (q (q (q (q (w 0x2cf46a946f182ce 0x2cf408e49038d4e 0xa4688411d8d4e 0x2c24589830903aa) (w 0x31d448b859d058e 0x37a44b98a750976 0xbc1c486f10f06 0x47448146f182ce)) (q (w 0x240e067877a823b 0x4743258bab1cfd 0x59c2f386a7167a 0x24744328166923b) (w 0x348c51c864e90cb 0x238c6f587930b9a 0x245c4628b19129e 0x1dc43bb864b0d36))) (q (q (w 0x12ec2f388650f06 0x59e48e86f102ce 0x193e212842f0021 0xa22378cd5702cd) (w 0x5443ef8865941a 0x18c5b048e382a6 0x23ec1a98d00923b 0x11246684973944e)) (q (w 0x26e611f8d9c92ff 0x1b6c4dc846512e5 0x289c47d835302fa 0x33221a9c51b0766) (w 0x330c15a4465807a 0x2c646f342b58692 0x1a6c46283530b9a 0x1bc447181670976)))) (q (q (q (w 0x59c082846505e6 0x1e4c3dd435388c2 0x355425d89170f72 0x118408282f311c6) (w 0x119463f86f106a6 0x245a1a9c1670bce 0x59c23284bb163a 0x35543e3435386a6)) (q (w 0x59e0b383530de3 0x94c23081fd1d1d 0x12ec2f08da683fb 0x7f41a9c5eb1b52) (w 0xf44f541fd8d32 0x25ce2bb84888bc3 0x133c09883670d29 0x87444986d71b66))) (q (q (w 0xd9e17983490622 0x36cc2fd84110791 0x224c60186d70b3a 0xb541698d3f0f46) (w 0xbf41b382c7060e 0x227c01785e10f8a 0x23ba1b3c64b007a 0x24d473145e1807a)) (q (w 0x1e8c1768c0291df 0x23bc4a785c11902 0x21ec1b385e11082 0x1e04451864b12e6) (w 0xf40fe84610fde 0x23220fec5e702ce 0x31c00b8dd30772 0x1a6c6298c4f0172)))))) (q (q (q (q (q (w 0x17042df84bb122e 0x1eac34842ed98ea 0x31d434d85bf05da 0x253c3bb43678c96) (w 0x17043b88c6906ce 0x59c0fe8c7505da 0xd4e353835283fb 0xf40fe893f0f01)) (q (w 0x17860b382ed06cf 0x1eae5ea862f00fd 0x12ec48b82c712d9 0x1ddc3c98d6e9193) (w 0x17843b887751192 0x59c2f381fd06ce 0xd9e0b487aa83fb 0x19b42df84ed1729))) (q (q (w 0x178625d8c750d36 0x962336c6210569 0x2c642e68cc50c46 0x23141638de70f6a) (w 0x355425d869b122e 0x23be11e8e188f57 0x1c941be86d9199d 0x150c66a84e10822)) (q (w 0x237452d8621088e 0x355c3d546d98692 0x3a74289472588ca 0x1f0419b8e711072) (w 0x12ec082869b1aaa 0x11941a9872504a6 0x144e0b385e703fa 0x1ac4194806306f5)))) (q (q (q (w 0xfac2708cd50e42 0x11bc17d84470b1e 0x23dc35780dd1422 0xd2413480e50712) (w 0xc6433643899986 0x26c452d805f00c6 0x173c36c44e181be 0x284418c858f0ba2)) (q (w 0x253218cc34914b6 0xb1c18582f311c6 0x27642308d6f0516 0x13843dc831901a6) (w 0x41401e83890bc2 0x1f0218cc46506a6 0xc646aa87b906ce 0x59c28984650976))) (q (q (w 0x4420b3c1fd0bce 0x179c08e81118d36 0x1e143fb803d113a 0xbb444e41fd82ce) (w 0x59c3c281fd007a 0x211446887c883fb 0x59c2d081fc8633 0x154c02d836a82cf)) (q (w 0xb5450241fd8aa2 0x162a1a9c03d1052 0x84c3f1823900ee 0xbcc54089350502) (w 0xa440c38d711902 0x215c16a83531082 0xf44148167008a 0xd4c06187a286a7))))) (q (q (q (q (w 0xd4e0b38045007a 0xd4c0648d570f01 0x1e4c0244367807a 0x21041458187048a) (w 0xf43f7816706ce 0x297201ec35310ae 0xc4423582831cbe 0x4fc08984cf1bea)) (q (w 0x145c28680c3021e 0x2a6c6f88d21088a 0x245c0f782c70c4e 0x12ec3258c750d36) (w 0x12601e8167008a 0x2eac08e87550771 0x59c088869b1a8a 0x1141a9c03d020a))) (q (q (w 0x384408e436782ce 0x41401e81670222 0x59c02283670ada 0x15b465740498092) (w 0x32402441118c5e 0xd9e46887b6823b 0x37f2232c4bb1c66 0x144e3eb88050d36)) (q (w 0x38aa2c5c9db0d71 0x2f5c3a8411d823a 0x1a9c21b84a28bc3 0x1e4c3bb44a38ada) (w 0x12ec3b888c9122e 0x474024803d06a6 0x1a6c721898e86a7 0x234416387b50c96)))) (q (q (q (w 0x12ec0b38917058e 0xd422f3c049007a 0x23ac471898f0d36 0x245c0828461058e) (w 0x12ec0b385e706a3 0xd4e1a98049007a 0x2a6a1a8cd5706a1 0x1dc43bd84a30222)) (q (w 0x12ec06480bd019e 0x12408e835306a2 0x12601e84bb02ce 0x1240b382ed0089) (w 0x476232803c8223 0x4740b384bb0a25 0x1dca08ec03d0222 0x44401e42ed9aae))) (q (q (w 0x359c6d182468223 0x47408885610a3a 0x39fa123c1670092 0x38bc123864b1a8a) (w 0x474088851d02d2 0xf60b38049007a 0x232a024c9ef09f9 0x352c3c541119c96)) (q (w 0x59e2758478823b 0x91e6ca828b0361 0x1a6c6d1894f156d 0x91c417851f118e) (w 0x1fe42c6851d0ac2 0x91e0c384eb0b26 0xd4645a8d771029 0xd4e1af856d0aa9)))))))) (q (q (q (q (q (q (q (w 0x1662232c4eb12d5 0x155a251c8bf0832 0x18f2289cb8f0d16 0x179e46f82870d02) (w 0x227a313c56316e1 0x2b1420c8213048e 0x243c51a888115ba 0x22d44558815030e)) (q (w 0x231a123c8471122 0x164c2c6851f1ac2 0x235a336cb3b064a 0x22043b0835f0102) (w 0x16642018419083e 0x147c4638d75117e 0x2cec192866d113e 0x22442c9858d102a))) (q (q (w 0x91e45a8247108e 0x34c07d81070f0d 0x211c123882f06a2 0x64c14342479122) (w 0x16442c7853e8327 0x13ac23c834306a3 0x147c46345998896 0x2c0a336c5930b1a)) (q (w 0x14fc2a0834302ee 0x211c4dd85910b1e 0x2202358c2471122 0x164c28f46d98946) (w 0xa2c40a45938b1a 0x1ac4336882f0e4b 0x1c3c2554761908e 0x20bc16a817d0daa)))) (q (q (q (w 0xe8c1cd81bb0e4a 0x22aa1cdc657108e 0xdcc34c8b131496 0xe6c4ce84ff117e) (w 0xd342a0864b0b1a 0xb1c2c8858f0a7e 0x91c3c386b10ec2 0x25c458988aa869b)) (q (w 0x13ec27e849906e6 0x128c34c8af7099e 0x14fc1a6830b05e6 0x192c2c8858f0b1a) (w 0xd363c382470ec2 0xd5438386dd02f9 0xe7c29f85410096 0x91c2c8858f0376))) (q (q (w 0x166444f417d869a 0x5f6123889102fa 0x14fc6c98343166d 0x211c2c8858f102a) (w 0x2244123817d128a 0x91e098810682fb 0x20121a6c83b0fa5 0x1ee21cdc30b05f6)) (q (w 0x1e5c41b896f1546 0x147a1cfc29b020a 0x1a7c40743a38b3a 0x1eea2ccc29d0b23) (w 0x1bba1cdc8530736 0xa7414a839b0536 0x3ec144429b873e 0x22cc42d88888737))))) (q (q (q (q (w 0xf8c73a439f914e 0xaec09446b1961a 0x12bc326844d092e 0x12bc288864d0ce6) (w 0x42c5c6837c8253 0x18c11d80088577 0x41c0868259007e 0x54c0aa86348013)) (q (w 0x1c1e02d82888ddf 0x6dc0d7852b02e9 0x1c3e1ac84788a57 0x18522a3c547173d) (w 0x13a4387472587ee 0xfbc00b836c8e1f 0x1e4e2748c0a8ec3 0x1eae2f183650aa1))) (q (q (w 0x20e607f80fd0639 0x20ee57f8aed0dc5 0x19d21dbc4eb076d 0x15742a848578c96) (w 0x16c45b48ab8a3a 0x12e422f48c99092 0x126c1d248d79ba6 0x104021854291c7)) (q (w 0x1082021cb1b0216 0x11e2210c215042e 0x11e247bc31f0642 0x7248bc63b17c6) (w 0x16c249ac4a5019a 0x2afa2d8c6e90e62 0x15742994415882a 0x19243238c78927f)))) (q (q (q (w 0x25360b181ae928b 0x11ba4b7c19b0be9 0x32d24b8ca111586 0x2f0c49549738af6) (w 0x273e018898c9373 0x55c30f83a30a6d 0xe8e16b825d04b2 0x6d466980771219)) (q (w 0x24366b88291030e 0x2f5431783ad04b9 0x198c33084990b3a 0x5542aa43ad866e) (w 0x1fb41af89d582a2 0x13c42778c9693cf 0x27be01e882693d7 0x302506c6a91831))) (q (q (w 0x7340a781530382 0x28d617d87b48183 0x3aa51cc2d70612 0x28e4075c2130442) (w 0x20045b587fd0fae 0x3043f38a3b0e82 0x54007801918ca 0x192c22586ee8183)) (q (w 0x1c6251cc8010ddf 0x640608a5d853a 0x2daa060c015001e 0x64007801514ba) (w 0x1a5c6f54a5d8ffe 0x29d634b8e8294d3 0x3ac51a87d51002 0x3243f387d7053a)))))) (q (q (q (q (q (w 0x643b88a5d0ffa 0x3ae3ff800f002a 0x1fac3eb857f1bb5 0x1a7c3f784d711ba) (w 0x38a43df80d3033a 0x1fb40758741052a 0x3c00a87ff0182 0x254a075c7710032)) (q (w 0x546cb829d0ad6 0x1fdc38c815502a2 0x1dc43ff80c101d6 0x30600a800f0032) (w 0x1d02075c2911475 0xbcc1cd819d946a 0x3c0a980190737 0x1f6a4a9c151002a))) (q (q (w 0x9bc11d8a358192 0x25ac63780d30e82 0x54007801909d6 0x280e50187d69477) (w 0x106468a837d0426 0x1fba52ec151029e 0x3c3938a5d1476 0x38443fe8019002a)) (q (w 0x154c1a185cd12a6 0x1fdc0aa81510aaa 0x54400a8ca892a7 0x1fdc4a98a3b82aa) (w 0x198c322896892a7 0x11a24b4c03d1002 0xefa52ec447090a 0x2c840a543bf8786)))) (q (q (q (w 0x15842b3871f0ffa 0x5400780190fae 0x23fa0a5c7f90fca 0xc2a1e1c59f0be6) (w 0xf42f9c801190a 0x2a2617b87b4950f 0x2a1c544814b0621 0xfd44b48a5d077e)) (q (w 0x5540a885590686 0xf44008c850fee 0x644a9872707be 0x15624b4c015001e) (w 0x5443f6896906d6 0x25a600a87f702aa 0x54c1cd86ef0be5 0x54007801902a2))) (q (q (w 0x13ac60f439b92d2 0x167c2b087f28be7 0x10644b4c5f50fae 0x175c2f987fd0fde) (w 0x3c3938a390b9a 0xe6c00a867d0032 0x39fa2f9c7f712a6 0x158438c4a878ca2)) (q (w 0x5400780191513 0x165c323814a956f 0x1c7c2cf8a3f0bee 0x25a42088407156e) (w 0x3c00c85d70ffa 0x200464285cd002a 0xe6c2f987ed007a 0x3c00c872712a6))))) (q (q (q (q (w 0x1c620a5c7f7002a 0x3c00c839b8ada 0x31ec3eb4597802a 0x27142fa83250806) (w 0x384439e45f38b3e 0x3214716871f0be6 0x5400780190b2e 0x165e0a587f7029e)) (q (w 0xf439f83530e31 0x5442e685971002 0x54007801902aa 0x154a2cbc14b0fee) (w 0x1fdc0a585970736 0x3c00c815502a2 0x15f439e414b802a 0xeb438f8a3f0fae))) (q (q (w 0x3243f382590c3e 0x321400a800f0032 0x6ca1cdc03d1002 0x5443eb808312c2) (w 0x53c01e8801190a 0x53c298439b8736 0x280c1be43ad82aa 0x53c10986130806)) (q (w 0x167c39e831102a2 0x173464283490b3a 0x5401e8801198e 0x34ba2cbc00f0032) (w 0x1c2c38686db01d2 0x191c52d846907d6 0x2c4c330832b0c3a 0x146c6638bc30b2e)))) (q (q (q (w 0x32141a487f90fca 0x150a074c03d1002 0x2c342f58cc50dfa 0x172430d8647077e) (w 0xcf4330866506f2 0xeb4299859d064a 0x53c0e080e90fe6 0xd243fc87e502aa)) (q (w 0x3a601e8801190a 0x174c47f85f10621 0x1c2c37087390df2 0x150c23481ff07d6) (w 0x187432383bf198a 0x1f9433086650c36 0xf440083490ff2 0x1cf42b887188657))) (q (q (w 0x4c43df45978bda 0x297427b84a9172e 0x186c310866308d2 0x1fe43f2853f1422) (w 0xc941bc86b10782 0x3214195859d0a6a 0x20043f98155029e 0x3c00c8015007a)) (q (w 0xc941bc85970692 0x1fcc195859d0a6a 0x32141a48155029e 0x1c9c074803d1002) (w 0x3c00c814b0736 0x1b2a195c771002a 0x1b2a2cbc66314ba 0x1ac42cb85390c8e))))))) (q (q (q (q (q (q (w 0x32141a485390fca 0xf4400851b1786 0x3243b187e68b2f 0x17ac2cb837d0082) (w 0x331c536858103fe 0x3214074832b0a42 0x20041cd87270692 0x643fc87e5007a)) (q (w 0x14e431b8015001e 0x10606087710296 0x3ec6378b5108f9 0x2c3409b40c18896) (w 0x1d04075871881d3 0x54007801912ca 0x64007873f190a 0x3c39f8a39002a))) (q (q (w 0x1ed2075c0150032 0x1fc38c413791a2 0x3ae0758a3480ff 0x52e27784f10771) (w 0xcae32586991495 0x1063b8804101d5 0x5540a7856f12ed 0xe6e170801c81d7)) (q (w 0x28da2cbc3ef06d9 0x136427c45ed8972 0x17ce5c987da8be3 0x1c84592848b16f1) (w 0xf7c37286c91256 0xf1c2b0879d0bd2 0x17d43eb821d042e 0x26744be84851a2a)))) (q (q (q (w 0x71c00a800f0032 0x14842e687f90fca 0x1a520e3c7fd0832 0x122e34986ab0c96) (w 0x17a617984cf0b9a 0xf4309c6ef0e7d 0x5400c800f0d93 0xc942ca892a8db7)) (q (w 0xeb40e3853505ea 0x1aac2cf86930fe6 0x16741e386db1002 0x34542fa821d042e) (w 0x53c2f582f30bd2 0x13d43fc87e502aa 0x25f424284cf0832 0x2b7c49541c7933a))) (q (q (w 0x1f946ae84a10cba 0x874242830b0ff2 0x20021d6c30f042e 0x26741d685e98d92) (w 0x54007801912fa 0x33417843ad8832 0xa4c38c42f19712 0x540078019115a)) (q (w 0x5400c800f033a 0x6761d682f3038e 0x2a1a0e3ccab0ab1 0x1fa1d6c3b10756) (w 0x6743f58155029e 0x1fcc00a8019001e 0x64007871880ff 0xa2c4ae4155802a))))) (q (q (q (q (w 0x5400780190e82 0xa2463087e68d93 0x1b0406b87410d92 0x34c01f81ad1742) (w 0x5440a98107021a 0x1fc2cf80410fca 0x6400786db1002 0x1fe0aa819d002a)) (q (w 0x5560ad89e91975 0x67616b82dd0be5 0x30720d6c4bd01a1 0x70417845f38aba) (w 0x6720e0c7db039a 0x12b4288419d802a 0x35543da41cd89ca 0x6400780c90ef6))) (q (q (w 0x34c53242f1802a 0x1fbc364c44b020e 0xbc439f804100fe 0x1fe0078019002a) (w 0x41c1858c3f0e81 0x4dc3a042f191a2 0x5401e880105ae 0x40a09bc00f0032)) (q (w 0xb5c09b815311d6 0x1fc3f3803d1002 0x41400c8151001e 0x40e00a84610082) (w 0x4de25c84ad0771 0x54c00c82f10f69 0x1040a88015001e 0x1cfc377880105ae)))) (q (q (q (w 0x5403f87e70206 0x23dc03fc019001e 0x15fc482410389d6 0x11e43ec838c85e3) (w 0x1fc1908e548dc3 0xc8418e8b768ddf 0xc7c23c84cf00fe 0xebc0818d170642)) (q (w 0x40e03f83b50752 0x1b8237cc8231651 0x11f4069810b00ba 0x126436987be8dc3) (w 0x110c4e5838e8dfb 0x355c5df81bc8e43 0x17ec59081f917e2 0x2041c784030bea))) (q (q (w 0xc7438985eb0e42 0x347c68b8719063e 0x2d2c01e87370b3e 0xed41d483af0206) (w 0x364360438f80fe 0x146c08681070086 0x1e740aa83130132 0x1c646f0838f0ada)) (q (w 0x2d2c01e87370b3e 0xed41d483af0206 0x1354495409980fe 0x13f424d8219043e) (w 0x107c5a783850bf6 0xe3c04c874a871f 0x347c18987131a2e 0xebc0818b4b0b3e)))))) (q (q (q (q (q (w 0x26603f83b50752 0x56432384a70335 0x347c51f86650bea 0xe3e170859f1612) (w 0xe2c1c880810885 0x15dc04c871e8e43 0x1cdc26680c30ef6 0xc742f58721007a)) (q (w 0x37840818b4b063e 0x1fc1d483af076a 0x1c7a04cc6ef0e32 0xe442018577071e) (w 0x740688083071a 0x2645fe84bd0e6e 0xc8418f831d0626 0x1bbc38c82531bc2))) (q (q (w 0x1fc1da83a9075e 0x1c8404181ac8133 0x2643ce856d0722 0xc7c18e85eb0dde) (w 0xea41d783b51bc2 0x26638c825300fe 0x1f9a0d6c4a51725 0x40c5a580991d2a)) (q (w 0x1fc1da83a9075e 0xe3e12286348133 0x2962390c29918a9 0x1bf422f41e183c2) (w 0x2d2c190831d1a2e 0xed41d483af0206 0xb844bd46fd80fe 0x28fc37c851e8e73)))) (q (q (q (w 0x96412e861f02ae 0x1cdc18e832305ae 0xebc0818b4b007a 0x1be603f83b50752) (w 0x1cdc51f82dd1725 0xebc0818b4b007a 0x359c38f83b50752 0x5fa3b8c07f063a)) (q (w 0x9c40fd83451afe 0x39447380ef0d5e 0x191c1c78bc30e82 0x187c322861b0c3a) (w 0x1e746b3871f0ee2 0xc7418987130646 0x2d2c01e87370642 0xed41d483af0206))) (q (q (w 0x3be38c809900fe 0x1efa0bfc4f50711 0x1f9c077817f09c2 0xebc0818b4b0df2) (w 0x26403f83b50752 0x1622077c6fd0ef6 0x5fe2ac8551030e 0x23fc1a48a890f39)) (q (w 0x1694695898b0df6 0x153c32f84f91652 0xc4c38983230bd6 0x2d2c01e8737063a) (w 0xed41d483af0206 0x26604c841900fe 0x26425280c30265 0x40c5a5803d0e6e))))) (q (q (q (q (w 0x1fc1da83a9075e 0xe6c331409981de 0x1f9c3778499097a 0x1cdc04c8d170192) (w 0xebc0818b4b007a 0x3bc03f83b50752 0x2ca40ca85348133 0xb84332859d0b3e)) (q (w 0x1cdc18e8323003a 0xebc0818b4b007a 0x187c03f83b50752 0xe2607780c30132) (w 0x3bc1c480c90fcd 0x32412c87e68713 0x26430f83890cb6 0x2d2c01e873701de))) (q (q (w 0xed41d783a90206 0x13a4610409980fe 0xe262728c2081df 0x39f21cdc61d08d9) (w 0x1a6c09444f98ca2 0x196e658898a8b13 0x1bbe05b80c50e7d 0x1be607980f70e7d)) (q (w 0xece28d83b31779 0x17c15a46fd9256 0x128427f42b580c6 0x9723dac40f0ee3) (w 0xb5c4ca47d985c2 0x1fae26a846e8fcb 0x35223f9c4b91315 0xfec23c47f78932)))) (q (q (q (w 0x12d400847f98aa2 0xd9450e4823898e 0x23ec0ff843a92a7 0x370221dc51b0a86) (w 0x1b74600495d8972 0x76418849699896 0x17c4e9497783be 0x274e17988ec9317)) (q (w 0x133c25e813d0a1d 0xcbe1de832e9407 0x14321dec4e518d9 0x24fa50ec4290d52) (w 0xb44455493f8a3a 0x2b418f42d18a3a 0x1fc44534a35806a 0x28e627a8a3798ca))) (q (q (w 0x295a525c6a11621 0x1a44346827b0a92 0x9ec3494a5789d6 0x30e453281670cfa) (w 0x1a7c6088a570c56 0x199252bc7f109d6 0x167c24c84c11522 0x20cc64b882b0a1a)) (q (w 0x245c1fb8573070e 0x20dc13d86930cfa 0x19443258a6502ce 0x13ac34f862b1872) (w 0x9ec4b543878fe2 0x1a7c3f883870d22 0x13321c3cc1d09d6 0x1d3a48bc3a70762))))))))) (q (q (q (q (q (q (q (q (w 0xd640084a598102 0xf3464b4a8795c2 0x325a544c49107e2 0x10ac64b4ab7895a) (w 0x83c04b4abf886a 0x83e34f8df8812f 0x325a561ca910615 0x88449d4ac58972)) (q (w 0x2b463a78797159f 0x1f9a4fbc9f70fe1 0x24ea56ec0f901ea 0x2efc3dc4adf9cbe) (w 0x2bbe2bf863a95c3 0x2b8257ac03d106d 0x15d44014ae18832 0x2c0e41b86970c76))) (q (q (w 0x12cc67484f1192d 0x8dc48086730bfa 0x30c4eb8df516f6 0x18fc31d864b052a) (w 0x17f658188370d2e 0x15ec74284c91abd 0x18ec325829f05e2 0x112c41b86970c7e)) (q (w 0x11f2178c5fd1606 0x9d413d86350a8e 0x18fc31d864b05e2 0x2c0c22588370d2e) (w 0x30c42628e8485e3 0x303c6ea84ef192e 0x192c2258b0305e2 0x209a178c8370d2e)))) (q (q (q (w 0x9b2178c2f115ea 0x2c068454799f6 0x10a42198c968bfb 0x3fc07e87e69203) (w 0x145c2728abe95eb 0x130464b4b038a22 0x4f458184b10f26 0x130654282f08963)) (q (w 0x12c43c9ca911355 0x373c40f84c10e9e 0x130641582f11006 0x18ec2ba8387053d) (w 0x309a260c9f70982 0x27dc1c3829f0af6 0x145c2728900870f 0xe1c41949ab8a22))) (q (q (w 0x28f456243878982 0x13064d584ad1356 0x18ac61c867d02cd 0x14cc1ea89ce8cfb) (w 0x2f624d5c16b0a62 0x2a4418849cf86d2 0x235e46b8c969607 0x2b423d84950c69)) (q (w 0x147424ac44b0152 0x291e2da8a46960f 0xeac22589eb1841 0xd462488029613) (w 0x2c1c58487e7067e 0x2c262b08802867f 0x374c22f83d90a5e 0x1474225833f192e))))) (q (q (q (q (w 0xd9458487f8867f 0xcfe28e844b067e 0xdb2584c9eb08f5 0x27ac588c26b1876) (w 0x25e1ff8096962b 0x2c6e031805f0d65 0x20a44dac4991369 0xdaa594c4bb163f)) (q (w 0x1ee259bc8491192 0x2cf64148b3b976e 0x12642018c970846 0x2a2438a8827079a) (w 0x2d042568b3c9683 0x12642018715104e 0xf3455b4b419512 0x86410f89b896a3))) (q (q (w 0x17ec30d86470c92 0x154210cc59f0a9e 0x864415851d0ac2 0xf7c201882f1042) (w 0x10ac3a783ef07e6 0x20cc24c8b511006 0x2d044128b29106e 0x87e2018b3a8433)) (q (w 0x153e10c88290932 0x153c4dccc1f104d 0xf3454482191706 0x12b448042199682) (w 0x86658f82190a9f 0x234258fcc170d29 0x108c55b4b3b9522 0x2ade1e689b51052)))) (q (q (q (w 0x20a4284850b0981 0x238446d44c1936a 0x325c3b083f30a17 0xf345448509095a) (w 0x236a10cc219156e 0x86421f8b830896 0x86655b84c1079a 0x126410c821f104d)) (q (w 0x12b455f8ad0843f 0x20dc10f8829097a 0x153c59e421f9652 0x1264201821f1066) (w 0x142a10cc219104e 0x350210fc3f307de 0x66a21fc3b109ca 0x167c2cd44c18ff6))) (q (q (w 0x2f5421c882b0e9e 0x1dd2284c2190806 0x246c3ba454f820e 0x23864f58bee8ff7) (w 0xa9a4dacc3113d5 0xd40d941a18342 0x3f407f81871b0a 0x27bc1af853906e2)) (q (w 0x200c040856d0426 0x2742544c2210e9e 0x207c15181b702ee 0xbc43ba87b91512) (w 0x2042b682130cae 0x2746110874f1006 0x207a544c71513dd 0xcd441c830f05f6)))))) (q (q (q (q (q (w 0x27ac23988290dc2 0x27443dc8a8909d6 0x27bc1af87db0eea 0x6cc01c8390866b) (w 0xc3c10988030ada 0x1e417d827302ee 0x2b7407c881f0f72 0xd7c19a80fb18b6)) (q (w 0x33fa19ac0d313de 0x9bc0bd82410486 0xc3c10e821704e6 0x207c3dc801f05f6) (w 0x20bc41080fb15ba 0xcd441680d313de 0x5ec4dd877482f7 0x112c6188b0882f7))) (q (q (w 0x2d1a0bdc17b13de 0x394c574407980f2 0x2bcc57b820d0fb6 0x5ec41986990c96) (w 0x2bca19ac9ef136a 0x5ec41983350bba 0x5ee19a89ef09e2 0xcd62ee84f115e5)) (q (w 0x2c52239c6991755 0x5ec2398c9711c2 0x1b8634c864b13de 0x238628e85611a51) (w 0x26d628a82190a21 0xa124e8c36908f9 0x11f2544c24d01fa 0x117a55bc44b06c2)))) (q (q (q (w 0x27ac198838d0432 0xd8455b804d1842 0x11ea55bc44b104a 0x134c4954abf96fa) (w 0x2b760638adc95a3 0x2e4081897d156d 0x133c5328829018e 0x2c5656e844b08f6)) (q (w 0x197c0ef8aed0dbd 0x1b94323849b0cc6 0x20bc41085d30e66 0x1b8441b83bb0c1a) (w 0x29ac0ff8b151066 0x3034584851b11f6 0x11f41a18a651052 0x20ca0efc44b15ba))) (q (q (w 0x129420c88370dc2 0x2ac3cb84fb09fa 0x20b41af8369104a 0x303423e87db03be) (w 0x11ec2678a651052 0x2dda055cadd0896 0x3034055882b1ba6 0x13bc2678a651052)) (q (w 0x2ae56e844b08f6 0xc7a0efc0cb06ad 0x307c611896b0152 0x17f600985fc86af) (w 0xde22f8037092d 0x2e8a370c1d7061d 0x2adc0ef4add8ca2 0x1e5c25288369613))))) (q (q (q (q (w 0x20a44128b0902f6 0x2944014b0989d6 0xbf45f340a58426 0x2c56592830f0622) (w 0x20cc05283d508bd 0x101458a840312fa 0xeec58484cf09fa 0x27ac417849b1042)) (q (w 0x20a43dc844b0932 0x2c8437e40a589d6 0x374c2da83dc9643 0x2944168b211056) (w 0x10143a7808d162a 0x2c9427e8b850806 0x126c3cb897d1066 0x133c4178821094a))) (q (q (w 0xeec3dc84ef09e2 0x12644f584eb1052 0x11cc419408d9612 0x2c24046883712fa) (w 0x133c27589eb1052 0x2ba41068980811b 0xd5a052c64b0d22 0x234106c44b17c2)) (q (w 0x2422046c7db0932 0x1a6405249eb880a 0x24b64968c2c9613 0xe52562c4ad1589) (w 0x20e46214b21805a 0x15846d14b298672 0xa743c74b3d8a3a 0x18b41404b41903a)))) (q (q (q (w 0xf843584b478d2a 0xadc0f1820487c3 0x816011891e83c7 0x1b1c14442b7821a) (w 0x61c46f85570d63 0x7ac1ee4b518ace 0xf7629c86ca83d7 0x2e02365c03d1039)) (q (w 0x36fa1fac36b07ea 0x1aca5b0c0d501b6 0x1ada5b2c0d501b6 0x205a5bbc2fd05ee) (w 0x3ac51d4b7b86c6 0xc725c0c07f0ffa 0x5c44f8c53313e2 0x154c2a8818f063e))) (q (q (w 0x2e0e5c080bd0a3a 0x5c439ec0990e79 0x116c2994b8993e2 0x1a1c4a7863502da) (w 0x63c2aa80590512 0x2f4122851d1712 0x2e0c2eb8b831702 0x5a40b887188d0f)) (q (w 0x5c628e80bd13e2 0x54403f88b70ff9 0xda440b417182e2 0x14743438171102f) (w 0x1fe03f87fc82e3 0x3141468dc31b71 0x158440c428d848a 0x2c6a343c1710ab6))))))) (q (q (q (q (q (q (w 0x37c4d8846d0892 0xd0c6ae86e30f6e 0xa343b98815100e 0xa22224c03d103a) (w 0x1dcc22482f31376 0x91410e82171016 0x152c14685610abe 0x1a1c0b8855b00fe)) (q (w 0x1fc02c8930851b 0x91433481710ab6 0x203414681710a96 0x24c2146c1710ac2) (w 0x156c03f828d06d2 0x1a142ac428d82e2 0x152e26286748893 0x47a0b6c16d1925))) (q (q (w 0x194c4a7828104c6 0x286c0c7807f048a 0x33c06683a9031e 0xa340b8855b00fe) (w 0xcf40b683ab017a 0x13e400b411f8a3a 0x63c2ac816d8bc6 0x1474122811f051a)) (q (w 0xa36067873c823f 0x2f40b8855b023e 0x38bc6ec854a823f 0xa244a78b3d02e3) (w 0x192c0c7811f0a3a 0x374c29743ab8b7e 0x742334c5c309f3 0x28bc0b2847188e2)))) (q (q (q (w 0x28aa33ac5611892 0x63c14a855d0bce 0x59466945e780b2 0x5a342c5611c1a) (w 0x11c428e873d0cd2 0x1640c7807f145e 0xf5c49044718e7a 0x141c28180a107b6)) (q (w 0xf6c71786aa87b7 0x92c0e88211046a 0x377414486950d1e 0x47c28e8173129e) (w 0x179c02a8051002e 0x63c02c807f0d0a 0x5ce23885490e7a 0x1a1408f851d02e1))) (q (q (w 0x5c0b985c300fe 0x1cf402c818f1bba 0x140419e81ea82e3 0x1a3c0b886ab0a06) (w 0x47c28e8ddd0d2a 0x1642f3807f0d0a 0x170c2388549031e 0x5c639e801702e6)) (q (w 0x27a108cbf11199 0x397c3ea409f8226 0x27c4018819103a 0x36e429a81e10066) (w 0x14408f851d0756 0x16403f868500aa 0x51204fc5c30e7a 0x30c25c83cd0146))))) (q (q (q (q (w 0x78408a803308be 0x27c31982750a6a 0x170c0b882f3067a 0x47c28e868502e6) (w 0x164028801700fe 0x17f2019c73d00aa 0x27e319845f098e 0x253c15385c3178d)) (q (w 0x374c04f82891b72 0x5c0c7807f023e 0xce019873d00b2 0x1640198dd30ce9) (w 0xce39e818f00fe 0x5c605c80c7075d 0x5ce25684b91a59 0x6dc0f0c24b1285))) (q (q (w 0xa4404187e9050e 0x240a11ac56d121a 0x15941c84275817a 0xeae18f831d0e7a) (w 0xf6e198842f0729 0x24aa11ac1870469 0xc2c33281f70782 0xf0657f8aed0622)) (q (w 0x20ac4198ae3106d 0x18a432989c088e3 0xb462ae82d08a03 0x11b41a18373038d) (w 0x14a429286210a32 0xdce0ce830a838f 0x140e5358c5f11f5 0x1b6c400819d11d5)))) (q (q (q (w 0x13f424d8cf28a6b 0x9c22a4ccf109f6 0x2922f3c26f1b06 0x186c58f46698d36) (w 0x146452046758c8a 0x12b425c885e8d0b 0x1fa6659807e8d0f 0x1fa3fece1100fd)) (q (w 0x158471c40eb81d6 0x1be607d86f891d7 0x28d22c4c4e70b11 0x3340ef4903829e) (w 0x9d6064827483bf 0x2cfa12ac57704a9 0x11441c449218d32 0x83e276820e8713))) (q (q (w 0x16ea10fc4f1043d 0x16342d844518d32 0x16ee1b287f88b63 0x1222285c4f10a15) (w 0xd143f5425584aa 0x39e61580e68913 0x10823f5c2f915f9 0x20ea0ddcd030376)) (q (w 0x2b9c1e0442195ce 0x1fe621b8a4a8783 0x3a4241dc333148d 0x29e24a1c6a10ca2) (w 0x14d44a749b1929e 0x2694101855293e3 0x4439e42038c52 0xc8464d87409457)))))) (q (q (q (q (q (w 0x12143314a35863e 0x13ac3344a418c8e 0x29e60ea8524948f 0xaae15682ab04dd) (w 0x2922156c4eb1841 0x10b41b64a498d4e 0xe9c2868c3908f2 0x3fc1444ae78c56)) (q (w 0x107e20f8bbe95fb 0x8060fd82010a89 0xcbe1be832f06f5 0x1f4a2bcc579184d) (w 0xa6441b823b176a 0x28e4149884f1682 0x37c3e94a39903a 0x2cfe6aa87d2963f))) (q (q (w 0x2e0622684ad17a9 0x39625c1ccd90fa5 0x9141424b8d9a56 0xe9455d8770971f) (w 0x1dc65c384d509a2 0x13ec26789bb08f5 0x200a5c3c08d0896 0xdf25cac8250106)) (q (w 0x1cd43728b1b1c46 0x26d25d0c5d30e66 0x266e350895d1336 0x183c2c3822b1c19) (w 0x14fc2ce85cd0c2a 0x1114310866111ae 0x237446980d30c3a 0x1a843ed85390692)))) (q (q (q (w 0x18522c3c9f706e2 0x253c5c8460f92c2 0x183c2ce85bd0cc2 0x1f6c2c3882d0bae) (w 0x325c28284cf0d42 0x2a4441384ed09ce 0x1ee409d8b3b103e 0x20a427589ef106e)) (q (w 0xcc464788028a0b 0x13b464b8505104a 0x216a282c82909ce 0x85c5814587972a) (w 0x20843318665128a 0x25863508be88c1f 0x1d3c21e8e270ee9 0x2c0e41289b5959e))) (q (q (w 0x2f425c8c0ab0ee9 0x1bfc5874bab8ad2 0x355c40f4b0f8dce 0x27ce4f9826e9773) (w 0x2ee434f8dcf1005 0x30724fbc9f70eea 0x15ec5b84bb98ad6 0x20941c3863e977b)) (q (w 0x15e44fb88270d52 0x884258874e870f 0x207c17d830f1586 0x27dc41382f11b9e) (w 0x200c3dc83871066 0x77c56143878d3e 0xdc41788ab70963 0x27f22bcc7b905f6))))) (q (q (q (q (w 0x2ef450349f78c72 0x15e441283871052 0x15e453e881e8af3 0x25cc50349fd811a) (w 0x15e440f89fd104a 0x200c04683871052 0x27f66ab88268af3 0x29f4503c81f0af2)) (q (w 0x2b844194a7d9006 0x29f44128a0712e6 0x20a42bc88271006 0x2ef44014579870e) (w 0x281e16e8cdc92e7 0x9dc2ba882b1236 0x15e43ba82f11006 0xe1c41489731066))) (q (q (w 0xe1e0b18bea85e3 0x24322bcc8df0511 0x28fa486c56102ca 0x167c292861b1906) (w 0x12024b9c9ef106e 0xda40bfc17f0d16 0x55c0b187e712e6 0x243441582351066)) (q (w 0x6ba4b9c2f10fb6 0x2a143a7807d044a 0x25cc05589ef106e 0x8d4412890d1056) (w 0x255414387db0056 0x20cc125824d0c62 0x8960c38285153e 0x253211acd55104d)))) (q (q (q (w 0x5fc1b487e700ea 0x84c110874f046a 0x25543ed802b061e 0xa1c179824d0c62) (w 0x1ee411287751066 0x61c1428a9f05e2 0x61c1c3894882ff 0x59452787e6844b)) (q (w 0x5fc2b08b3d1356 0x18c41268a9f044a 0x61c3ed82850056 0x214018816e8057) (w 0x2fb411481e7045e 0x385c0b2890d0362 0x61c626856100b2 0x1d46d787748063))) (q (q (w 0x209401580d300ee 0x27bc5338836810b 0x1d3c472877501f6 0x6bc41982130452) (w 0x20ac0698187153a 0x5be3ed802b0062 0x214552810b0ee9 0x2094069816f00ba)) (q (w 0x17408540858056 0x2a943ba80d302df 0x71c2cf883682ff 0x40a0e3c82713de) (w 0x34c0e38a8901fe 0x58c0bf8a9d1066 0x20ac0c3808502ae 0x1f6c0158031104a)))))))) (q (q (q (q (q (q (w 0x17943638694810b 0x18c412581d11436 0x2144a78d870c5a 0x21601581870fb6) (w 0x42c187805d165d 0x1dd41268d8705e6 0x385c1c38aa50fce 0xc4042856d12b6)) (q (w 0x61c3ed802b01a6 0xc671388268057 0xa24018835f0a25 0x61c12680a9010b) (w 0x9a4015893d0eea 0x2143ba41038ada 0x18c40158269127a 0x2160c3856d16f6))) (q (q (w 0x1dd404280ff0061 0x2160158269127a 0x17dc17985cd0af1 0x167c08380d3061e) (w 0x79c419833b1056 0x1ec0d98d6d0426 0x40c04287e702c6 0x15b40c387db0386)) (q (w 0x24f43ba817b106e 0x209a042c2690056 0xd7c267810388de 0x17940c58c2d0686) (w 0xd0c081417f8fb6 0x30b44a584cf08ee 0x385414480d30a02 0x2144a781870ada)))) (q (q (q (w 0x85c58741038fb6 0x17dc2fa8523043a 0x243c28c882b0b3e 0x175c4198a1906a6) (w 0x74415481030b9a 0x20dc1b8882f02fe 0x9a4015893d02f6 0x385414480d30a02)) (q (w 0x2144a781870ada 0x40a0bfc01f0fb6 0x2cc5ef418b8bae 0x140461b88eb0fce) (w 0x61c2b68e150512 0x2ce3ed8085129e 0x84c1108a590365 0x167c0bf85f702ea))) (q (q (w 0x40c2e680b31056 0x5ec41b856d030e 0x2160c58833010a 0x1a52059c99d1051) (w 0x101c2fd41039bba 0x224c17e85d50b46 0x1ee45b2830f0e6a 0x1dd429c8821105e)) (q (w 0x20940158269127a 0x24e41db4175810a 0x17dc414859f106e 0x21441281751a2a) (w 0x5ee3258c0282eb 0x16742fa83770a51 0xb1c71f879702f6 0x2c94185815d106e))))) (q (q (q (q (w 0x1ae437188930d9a 0x36c06a8b650d5a 0x1dd404288251042 0x8744178269127a) (w 0x20ac00f8175042e 0xaba0aec8330056 0x175418583eb07da 0x57439a86e31126)) (q (w 0x87410b87b916ca 0x14e4410882f02ea 0xac134893d0eea 0x5764158833003e) (w 0x2ce04684650165 0x24f43ba815d020d 0x2ca0aec2690056 0x2094419815d15ea))) (q (q (w 0xbcc25840b3810a 0x5745a8869482bb 0x35d43148369106e 0x2cc04985d71912) (w 0x21619f8085030e 0x9a449e80310ee9 0xae401802b010a 0x1afa042c419194d)) (q (w 0x197a049c1d1134a 0x16b40fa81f90322 0x24ac17e83b3061e 0x1c2c3978b2515fe) (w 0x20dc53f891a8167 0x2ac41384d713de 0x209a0aec7750f72 0x13fa0bacd55170e)))) (q (q (q (w 0x129416e817b8782 0x5740ba87b882ff 0x138466a415d9052 0x13743dc4175890a) (w 0x9a4410882f02ea 0xd241df815d09ea 0xac416808d104e 0xc4404d874e82eb)) (q (w 0x12a428782dd027e 0xde42ca837b0806 0x5d43ba82bd064a 0x57427a8821105e) (w 0x20dc2428499099e 0x209c1a483bf13de 0x236015882d011a 0x19a204dcb2d06f1))) (q (q (w 0x2dbc4a241758976 0x198c33282170c36 0x138426f418b8622 0x24ac374872919ca) (w 0x10440cd4191842e 0x2dbc0c885fb0bee 0x64630d86470cb2 0x71e41782470379)) (q (w 0x9a40e382fd0f71 0x5d441b8aff15da 0x2343ed815d099e 0xd0c54589b8838f) (w 0xf0c37d8420844b 0x16940e3830f042e 0x246c3ba81910cbe 0x2084417818b05ba)))))) (q (q (q (q (w 0x2bfc57684f504d2 0x20b43ed8175106e 0x133c1b88225011a 0x15120c5c02b02ba) (w 0x140a0c8c1f503f2 0x33520e3c51b1616 0x23fc58b83e30166 0x1cec0e387310b5a)) (q (w 0x1bec5768aff0dd2 0x2e5c48d41c78842 0x284406f81310eea 0xe5c1cc85d309be) (w 0x1ca439d81c719ca 0x13d4410882f0dd2 0xc3a0e3caff15da 0x71c117c2010322))) (q (q (w 0x1f6c0ba88370316 0xdc4112808d105a 0x236015815d099e 0xc2c0fb81310379) (w 0xe6c5768aff0622 0x1c3c54888270cc6 0x20bc24c8ac5097a 0x20dc046882504d2)) (q (w 0x1f6c0ae84cf02ea 0x146c5968ae28317 0x2f544b0882b1066 0x20dc04688250316) (w 0x1f6c0ae84cf02ea 0x153a0c5c02b105a 0x200c192838d0106 0x20cc28d8ae30a12)))) (q (q (w 0x71e5ea89611056 0x1a444a286a11065 0xc4418582f303ee 0x1994112c6451042) (w 0x126425e8a910cc6 0x307c4138467038e 0x20940c5834307ce 0x20dc015882d011a)) (w 0x1f6c0ae84cf02ea 0x11b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,25994598643619853163020313),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(21,127005875404852),(23,548888),(24,117659824193561),(25,4868350302393597628638938247872644),(27,619037123143232545581432062086),(28,108312969494662),(30,2072663),(32,1335320),(33,463926293533237255),(34,1139537711398584407),(36,1080917243191697438),(60,7785431311701242953865),(63,1966243),(66,563012082338439197),(68,4612140924325849178129),(70,945856539142119476),(73,8338874177855457427618),(75,16040190086),(76,80273342496881),(77,990907372111732806),(79,7564047874715941011591),(82,1153060607727730850),(85,118209580834868),(87,508950742452011053),(89,20771459326489341064171438803962576927),(96,8486470657789723353222),(110,1491011),(115,14647138180724011819012),(116,463924642991120452),(117,15369576611),(119,1013428127752904839),(129,8781650082668909740182),(136,9150665990447714459721),(139,2150128559605231334346751075393563),(140,307041169708493860410606764060),(141,75566055071195379099197597),(142,8855121755856098107416),(143,127008962437301),(148,1153060607929073883),(149,7674638254518985408648),(153,981897982155915292),(154,76473007604735746594119816),(155,123709890871459),(163,262463237818372264577114095620),(164,1153045214430617760),(165,122609976574115),(166,9445196884334564794393),(170,59380406329349),(174,15033860148),(175,1315106069726666756),(179,123709488251078),(182,8818584123005593862279),(183,9194119190),(184,113810326364294),(185,123709890871464),(189,37782510945688110338949180),(190,7181353014),(191,4612122917074501124125),(198,1040455772629491847),(200,56629546852399),(201,569514685130579030131716055190),(202,90713736257586),(204,9187550532977523703905),(205,279808000370424893023302664236),(206,10939768893),(208,9150634500990021460120),(211,459414994439020569),(213,454917444944371785),(214,815225208222523485),(221,18611342099260499994968271632409772081),(222,32038858770779428822024222),(224,138550814466100),(226,17614238560735380151424580822768017425),(229,53332152868895),(230,1153045214363574432),(231,32040297616812779986280454),(232,102266259734690),(239,10537189428),(240,860288146155643045),(241,105016045478050),(245,4787215711312213236697871265726632),(248,4868332964281059952614886513688712),(254,71939646596776410226475208),(256,56629546967087),(257,75868876875959185482023074),(258,30240126607365),(260,9334863232799689334808),(262,122060556394658),(263,1121523315909484751),(264,1135039055009398837),(268,121510062096436),(271,140751918473423),(274,4564091860605342676909609785458740),(279,6912786479),(280,33551602663459632861003820),(281,77379443273623589295218710),(283,139104932700348),(292,68725651431484),(295,1126024165750956179),(296,837769598330101906),(298,76473118411317472434397337),(307,141302344679536),(309,14698602694),(310,33539064520742),(314,12147802136),(315,136904768299161),(316,3691380767),(318,137454121574547),(326,131953543233670),(333,1135044007711441049),(338,109955995066393),(341,33539064520726),(342,123709488251015),(346,255045269985431162929767718921),(347,30240126738437),(349,67103316034363521415454728),(352,124258908332187),(353,262472003637517751443241058334),(354,1116958684795822135),(360,136905171460325),(369,307041168527758110209454997532),(371,77380587593326032367927453),(373,1819516378978680887),(374,92369177993271),(376,16711581748),(383,1139547059999326328),(390,1035941177416278159),(393,80273342496835),(396,126456051843132),(398,887298196832829572),(399,896305396087570564),(400,950348591616016516),(401,124804368744580),(403,18610672720312785016853349397329739785),(405,139104396026044),(406,62128782958640),(407,11953940559863398596612),(410,139104395911375),(416,1026932878649892996),(421,725163654659670032),(422,1134975281657208885),(424,7181492294),(426,12027664488512367419398),(427,122060220416132),(429,1044962122311262409),(435,11274780727),(437,963883583378350214),(438,1035941177416278150),(439,1035945575865442438),(441,10939768894),(450,68725986926609),(452,123709756727431),(455,1126024165750923445),(461,67625804152854),(463,76171218578922891765350472),(464,1121527164670107874),(465,1044961020785696821),(466,15053020595190753755202),(468,923326993851793540),(469,69822882403525879189782660),(470,1794211),(471,932334193106534532),(473,6913040431),(474,986377388634980484),(476,119860593524899),(478,123709756727446),(479,51132458672198),(480,37782326469235226186367036),(481,802222928558244470100425490481),(484,122407650373614628820762655),(488,62126098210833),(489,1153060606586691772),(493,1085495067304075400),(494,2271884921785777626877429379833922),(496,56630687965263),(498,450407795049865241),(500,1026941675414061256),(506,9224335917139552092294),(510,1012666085185398941849200246788),(522,508967237811183693),(523,68727664844845),(525,1080973868241920017),(527,508960090045538321),(536,279806488991789446951831265309),(541,277330609134629154882717171756),(542,8302034753246343667857),(543,1035951624051941576),(544,2150098843603716468584700197396484),(548,9261305980775898333350),(552,9335137982619367956642),(561,495452590235639891),(562,15101255830),(568,76171182099796696255463476),(569,16980517069),(579,139104932921569),(580,436896997912944662),(581,9150666055327424430270),(582,1765472634030112814),(586,124259512541331),(593,131948576776265),(596,262472305979671133941301526556),(608,2535581008457013753881659217297452),(609,4027015221),(625,495452590168531017),(633,123160269340877),(636,8707908163813708087502),(640,9261310487120881983650),(641,13503521121745284743238),(642,72846008690374736117235764),(645,1153052360920654022),(655,68727664902197),(661,4807386692408058821700975837905028),(666,1564835),(669,65894242622850079749456006),(675,2068969206095951766085968437755908),(676,2535563673064706745951360481869868),(677,1139548160517578940),(678,30240126844959),(707,596756318240666385682344247348),(708,16980386011),(709,14942191498763096440838),(712,141303955652704),(713,8389484597),(715,1035942826683719814),(716,1157562005848268896),(717,62129655382033),(720,126450683011097),(726,13429734148748914294828),(727,1031438677367398553),(728,37480722248663321169739820),(733,8560329705974398599375),(739,1080994217999302828),(740,1135039063399170220),(741,1135037413527748780),(745,1648379043718479918),(746,1648378493358686254),(749,32988905807877),(752,55011437963705750565339161),(755,10847144912743133528070),(756,734167012603887740),(758,1153045213423935648),(760,436899746759172127),(761,136904701681889),(766,98966516727943),(771,1076486768202145926),(773,463922444504735795),(774,56631426293839),(775,445705566861896845269548892212),(777,9334786668309637005398),(787,16712081639),(801,136905372795064),(807,1085487370991116421),(813,76171182117838041390915780),(822,16912310325),(826,999903579136122950),(827,4899151889),(830,75868913773947637013864648),(834,1071983716048068679),(835,1117016417478754424),(854,1751936540138848260),(855,391858252256043033),(856,67404994037465852044263590),(857,1787965337157812228),(858,8855464086055177527368),(859,1751958533056086060),(860,1823994134176776196),(861,3318039),(862,1842008532686258180),(864,21763099804354644795244548),(865,3252489),(866,3318025),(868,15101255705),(869,11275305047),(871,32040223852353383303471108),(873,53332488675359),(875,3252519),(876,131954817982561),(877,2072739),(878,3350823),(879,1769972931565568044),(880,4161249325),(881,1783483730447679532),(882,14499618272979467206722),(883,1819512527466643500),(884,1842030525603495980),(887,963869836328353878),(888,125351037165593),(889,30238650343432),(890,1116961435118133277),(891,2150158270771006118242927549726764),(892,824242854582845526),(893,3252549),(894,2150190464163867563800249042944044),(895,3318085),(897,3252551),(898,3318087),(899,7342659925882862485639),(900,8854941611871003263001),(901,14942340130748496445506),(902,14610298737421724516418),(903,1013428127752904905),(904,279806488733480985624857468957),(905,80273342496875),(906,127008492937417),(907,14905478176593018208285),(908,92368775725188),(911,1026900988382969956),(912,136904701288617),(914,77380144848943670346965168),(915,900800198816596040),(918,3285357),(923,1134987379439861884),(924,68725651185693),(926,131951194325124),(927,963850593599782998),(928,819735405523927094),(930,17614299425299583302691257629165535298),(932,828762947890700311),(933,657604719426961424),(938,1153060609002791112),(944,8486484173537817460935),(945,32040260759361126771572742),(951,9445858970105576833046),(952,123315045795675641727344706),(956,1121500773102297223),(957,684627416702812184),(964,8892375602350102462660),(969,810733703222714420),(974,1035908187637710950),(980,139104932864184),(981,1044962122311327951),(985,1139548152262303761),(986,68725986926665),(991,80273342496798),(997,1008859098928046118),(998,824258248752439446),(1002,68723637919792),(1004,68723033800733),(1006,77378262682007271071334422),(1008,33852395074151213481426960),(1009,1008886589873487968),(1010,68723168157732),(1011,810728206269186100),(1012,16711442534),(1013,3691372566),(1016,16711950520),(1017,623994323909329235075456016580),(1018,8449545644995675234440),(1019,995364241152581668),(1020,8892375605650247983280),(1021,98959536390168),(1022,15571148963),(1028,6644211748),(1035,8560329705974398378119),(1041,121509860581509),(1048,1116979028244332664),(1050,101715094208564),(1052,7932987261437885997188),(1053,1085494519158907081),(1060,132506655170758),(1065,138548934582325),(1067,139104060407996),(1069,1085493419378811016),(1071,1117012568181407864),(1073,574464933503090080909326614660),(1074,64684541936387269961474200),(1075,13429788191944442880044),(1076,9150409303414520447096),(1077,47832447205407),(1079,77380144857964065217847501),(1081,1116972980930379896),(1083,123710025072775),(1089,68723436593188),(1097,1783483730783207455),(1104,62128917159965),(1109,1121527164602982598),(1110,104465954168995),(1115,132506655170726),(1120,1044949476249731207),(1122,140754468700333),(1124,132506655170695),(1128,4026982431),(1129,463922444504809545),(1130,855785096552554646),(1131,69219305189670870863740980),(1132,436896997308620825),(1133,118211594543302),(1134,463922444504735766),(1135,1071984270166614182),(1136,1040457422433755271),(1137,1010196854899879905402200621122),(1138,40133852315665),(1139,67624126308374),(1140,51682885394454),(1141,127008962322565),(1142,34088551882774),(1143,483381),(1144,140754468831452),(1145,1013428127551529110),(1146,3691421725),(1147,8191322731717166416004),(1148,139104932954332),(1149,60480052568134),(1150,62126568210449),(1151,11953940563712092479558),(1152,8892344073304956895284),(1153,109413420802182),(1154,16980582632),(1155,139104932913353),(1156,53331683303455),(1157,8707894651363880632489),(1160,1040449725517078678),(1161,123709152665801),(1162,1842030525804879918),(1163,1135030266232430748),(1164,833251703239147548),(1165,10268082204),(1166,454903699236659205),(1167,3691421732),(1168,139104395690157),(1169,11275542580),(1170,279806488991789446951831248925),(1171,684600475513184280),(1172,136902687924377),(1173,262470492037476332793191841836),(1174,75566756056459235562979490),(1175,6789226075724801294471),(1176,109413554995334),(1177,7933005284632488460420),(1178,54709280390386419569008733),(1179,55530236583941),(1181,8389001245),(1182,101715093667892),(1183,1121523316177797284),(1184,9187518998432538239112),(1185,132506655138011),(1187,77380587593317786634698909),(1191,105015642783906),(1192,1153058409375244457),(1193,1040455223410835663),(1194,950360688727212182),(1195,16980385980),(1196,1008908031625199712),(1198,1153054010859167904),(1199,1040445326731427912),(1200,1085491220154384585),(1201,1035950524204638342),(1202,4026982453),(1203,8560194581484983255065),(1204,18112820773423618009964136054577872902),(1205,14899929238),(1206,83566910693400),(1207,2292179711394285029385142635282476),(1208,9445858922276820926486),(1210,7583793169),(1211,892973),(1212,34088551882790),(1213,68725651243061),(1214,62128917299273),(1215,51682885181459),(1216,140754468847838),(1217,44534247596041),(1218,9187523483888545759384),(1219,108307264643142),(1220,6789226075725002719382),(1221,40135865606151),(1222,623994324093810174514053849224),(1223,1139514621721690274),(1224,563012082606932016),(1225,62128917127235),(1226,32989040255012),(1227,563012082606768164),(1228,1004359347591520278),(1229,1085491217335320628),(1230,62128917282889),(1231,9445818464106941382829),(1232,563012082606833724),(1233,9298244508218461790415),(1234,138000387637410),(1235,8389042224),(1236,508960089106333704),(1238,30240126844950),(1239,68727664943149),(1240,9445818455307559731362),(1241,10133643272),(1242,37389040621137142045647524548919590941),(1243,1085493418707771593),(1245,1237017),(1246,8892393620595224207441),(1247,846777897297813668),(1248,70126220951326327857029282),(1249,56628540219439),(1250,563009333827764284),(1251,563012082607030332),(1252,141303955292272),(1253,1122329),(1254,139104396042430),(1255,127008022913159),(1256,1040449725516660871),(1257,105007051874326),(1258,127558852591779),(1259,12819284141),(1260,100061396803607),(1261,4899151877),(1262,900767759061950487),(1263,756658069551235097),(1264,1080956276055982153),(1265,8855256863845388984374),(1266,8855337975368127332406),(1267,1044962120633180246),(1268,59380406312996),(1269,53331616145439),(1270,391851654179504153),(1271,139102583685172),(1272,12819292332),(1273,391851654649405462),(1274,12012978229),(1275,619045283872143795546133831814),(1276,8389042226),(1277,68725986730013),(1278,963869279995199513),(1279,8389058613),(1280,9297717512835560947737),(1281,1013424275904929887),(1282,123151745253431),(1283,563012082607071261),(1284,8254881845),(1285,9445818464106941358256),(1286,136905372786913),(1287,60480052420678),(1288,495452589698629654),(1289,508946894765039624),(1290,1044962122512515238),(1291,1121523316177813670),(1292,117657945956485),(1294,9187564039927511089359),(1295,14430027923),(1296,118210789040275),(1297,14430027926),(1298,9150553435095270719608),(1299,60480052568102),(1300,136904567234744),(1301,8855419053362740609158),(1302,56630419439654),(1303,1044962122512392367),(1304,136904701452472),(1305,569516195697485668369336287366),(1306,64985740238497216365363254),(1307,136901546704992),(1308,138555177050236),(1309,1044962121505898659),(1310,9445818456958974943392),(1311,563017031214735420),(1312,68725852823612),(1313,1139537714419056815),(1314,136904701681848),(1315,1139534415548571810),(1316,1139543212715417788),(1317,8892375605650248040624),(1318,8855401035659521876039),(1320,623994323909329235073576566948),(1321,633901773896658352168423358624),(1322,1013430327111630998),(1323,9187528014429228294327),(1325,463918595878494230),(1326,51133398310982),(1327,495452589698654246),(1328,1076461478293684399),(1329,77380587359119061139497122),(1330,123709488251030),(1332,9335174029561080299694),(1333,56631627399206),(1334,463926292795432998),(1335,8892371098750474584199),(1336,1080995317645303982),(1337,140753461821619),(1338,139104932405401),(1339,563012082607030325),(1340,486444291670286381),(1341,56628540227631),(1343,68725987065885),(1344,3557163037),(1345,11275542662),(1346,563012082606874641),(1347,8043748802220925706402),(1348,968375087236694163),(1349,8486403092793753395252),(1350,8892393620597372223599),(1351,7583809553),(1352,98966516506685),(1353,522466313918402277334697787524),(1354,132506252443855),(1355,109963377180735),(1356,633901773896658357116427010258),(1357,1139542662422733010),(1360,824251101054427268),(1361,68723167977501),(1362,6752319063033396625460),(1363,30240126787613),(1364,277331515939669825596911108140),(1365,999917328870596761),(1366,1116958681976741911),(1367,846777897163571333),(1368,3154370577),(1369,508960089106317320),(1370,62128917282893),(1372,14647012062339038109700),(1373,123314603042287727034376258),(1374,1139540462862303411),(1375,968389378672697424),(1376,53332488708127),(1377,98966516506686),(1378,1013431426019131444),(1379,626467786025566774630070681732),(1380,34088551653395),(1381,1080994217999442092),(1382,9150589481488167305336),(1383,68727060275217),(1384,17614238573113873849913672600012554271),(1385,8993136692),(1386,7674777890300112208007),(1387,1153060609606656188),(1388,118211594543305),(1389,139102315454665),(1390,9445813956108596502734),(1391,756683910624976925),(1393,563012082607079492),(1394,138553766846531),(1395,633901168695811224612172914893),(1396,77380587633858430155210914),(1397,1067478469435760772),(1398,8389361723),(1399,140754200109225),(1400,144296838723706290810476723457673614475268),(1401,139104396099806),(1403,139104395968702),(1404,9298127387684947132540),(1405,18611342099259593226771535723690819600),(1406,7932955736241568268423),(1408,123709488029849),(1409,37389040621130793155898642147515465757),(1410,56631425687559),(1411,1040457422702567571),(1412,1139543211775852706),(1413,463924644064911433),(1414,56631426162767),(1416,8486502193434623328456),(1417,59380540940356),(1418,309517049676330112222436392991),(1420,9445872507299181199522),(1421,14647043593583743614985),(1422,1548350),(1423,1134975281656963095),(1424,1044949476249731205),(1425,30240126787606),(1426,8389091359),(1427,436889300592959505),(1428,8523364146487838040226),(1429,76171551124778208997392574),(1432,1135006621698670716),(1433,1085495069048881318),(1434,968382778046119959),(1435,8892371100950370828488),(1436,3221610527),(1437,810733703222714399),(1439,138546787311641),(1440,1135044007711178776),(1441,139104395952316),(1442,1013429776953188487),(1443,8781650082668976988326),(1444,1085495069049110694),(1445,981902380337037398),(1446,53332622827593),(1447,62128917282833),(1449,8389091383),(1450,130857119236286),(1451,74961592138865116760277112),(1452,968389382095954055),(1453,9150670546281123864696),(1454,3691241497),(1455,1153060607593316540),(1456,262463237929012188375112933380),(1457,56631627382820),(1458,14647012049144898576388),(1459,1026935627428962436),(1460,8486470663288422318214),(1461,16712081592),(1462,136905372393653),(1463,508963389319012425),(1464,16712081640),(1465,9335178527112722612397),(1466,14831853662),(1467,1751958533391613983),(1468,12913148744694349021214),(1469,8560329705973458854023),(1470,14966071376),(1471,122603130593353),(1472,125909182669001),(1473,76166901892176011747467286),(1474,53332622778385),(1476,594281345004146879235148103814),(1477,999917328870326343),(1478,8276203600957061104902096953032733),(1479,828762948898177174),(1480,118209580007448),(1481,12147802140),(1482,810732054760718388),(1483,8389115933),(1484,9482671416008819392678),(1485,9482671416008282546342),(1486,8389533741),(1487,15436906723),(1488,152464945569180218110223820248575415361554),(1489,9445858997602965242062),(1490,9150490364358582894712),(1491,7674750867053080666247),(1492,8523395679379461947524),(1493,9187518998432739565764),(1494,963817602948472855),(1495,53331616145476),(1496,11275542556),(1497,12148080668),(1498,30239925461017),(1499,436899747228942367),(1500,136904701649065),(1501,47833654960135),(1503,53332153073695),(1504,136347495424055),(1505,563005485335814217),(1506,1085497268072390820),(1507,1121526065091354820),(1508,12148080774),(1509,9187519006128649724039),(1510,1121527164602982497),(1511,563012082741321796),(1513,14765711556),(1514,125908847050953),(1515,508946894765105169),(1516,118210789040263),(1517,68725987041367),(1518,563012082338472009),(1519,1126026915805282482),(1520,14765670533),(1522,5839020087),(1524,9445818456959444811977),(1527,1153058959735447774),(1528,8389115957),(1529,75262642858011976906588310),(1530,5839020054),(1531,1153052361591742654),(1532,1153054010859184318),(1533,1139547611097137321),(1535,70126147096801536703266948),(1536,15053034108739421585474),(1538,140754468610253),(1539,70125593482758460514418760),(1540,1062977070777835684),(1542,118211594543254),(1543,139104932839614),(1544,140754200355017),(1545,68723033915428),(1546,127008023134415),(1548,140754200436967),(1549,140754200355045),(1550,16712007905),(1551,14899929286),(1552,122060220809351),(1554,72846340682231216505757705),(1556,118211594215559),(1557,6308945987),(1558,9224444015624163000482),(1559,8892375592454497796232),(1560,139102650998985),(1561,137454121795635),(1562,8560329692229227577479),(1564,138003609215111),(1565,122060489285767),(1566,14027391043),(1568,1153045214430683344),(1569,127008023060630),(1570,77380144857966262831538351),(1571,139104396026076),(1573,10847149439983603335174),(1576,139104060448988),(1578,136904701313193),(1579,1121528810648707225),(1580,14831853648),(1582,64987400661665223802036359),(1585,15089828501747556081668),(1586,16980582584),(1587,69521425950599287018160262),(1589,125908847091913),(1590,122060489285782),(1591,122060220588185),(1592,828762947891413139),(1593,8892375602350102446216),(1594,16980476129),(1595,981897982155882520),(1596,309519165997544756919495245870),(1598,1819512527802261548),(1600,4161183773),(1602,10268680253),(1603,981897982156128310),(1604,1085494517078237350),(1605,423386197889835030),(1606,423386197419876377),(1608,102266998014131),(1610,136904298651829),(1611,981897982156111924),(1612,508960090045882399),(1614,1085493419445690537),(1615,828762948696850457),(1616,116006664814642),(1617,8560302670631463428232),(1618,262470492037476336092465086468),(1619,68725986951197),(1620,70126220951341722898841734),(1627,9445872508950931800237),(1628,14093951069),(1630,139104194666718),(1631,1139547611097129129),(1632,8154384229017440518280),(1633,463918595274121235),(1634,495452590436966473),(1635,495452590638293065),(1636,123151745474585),(1645,563009333559263261),(1648,1157556511042060466),(1649,563012082741321764),(1651,67706598095883976588689504),(1652,139104932970718),(1653,279805279438672425981776543748),(1654,122060220211335),(1655,50033617788953),(1656,6510329933),(1658,92369513922692),(1659,136904567087273),(1660,1044945627757215877),(1667,136904701305001),(1668,71939646596753318401589398),(1670,9224371956933029675155),(1671,8892402627796626940069),(1673,32038674285319895036256262),(1674,508967237542551600),(1675,1008926177124515936),(1676,262470492037476332790507159556),(1677,122060220588179),(1678,945868635180155013),(1681,103915929854108),(1682,55528894382125),(1685,119687567288493311217205314),(1686,119860593524904),(1687,10847149439983603335191),(1688,391843407708020761),(1689,423386199231815705),(1691,963883583378350217),(1692,68726725247029),(1693,67623992074276),(1694,828750302635253896),(1695,1819512527668027438),(1696,1035949974515990728),(1698,139103724904655),(1699,92369446740029),(1702,810733705035440260),(1703,3210048751038498021398),(1704,508967236401504301),(1706,5838725145),(1707,5838921753),(1708,62129789599789),(1709,1564849),(1712,139103322169540),(1713,14765711493),(1714,139103322169477),(1717,391853301836226577),(1719,1031427681043259561),(1721,1013398437112283152),(1724,434221),(1725,7583752239),(1727,10884056434532395089986),(1728,62125963976721),(1732,1842028325774876678),(1733,1085493418036633764),(1740,77380587633858430155284642),(1741,1116958684795887703),(1744,139104932823228),(1746,8892375605650314879142),(1749,1117016417612955768),(1750,1121528260959535200),(1752,596757225156504618829234905250),(1753,10847149437785721086006),(1754,70126184003803232857030790),(1755,2150158273491163044391430960373764),(1756,60150848751903525773131908),(1757,91812912316438),(1758,136904567095465),(1764,17614360195764928077432756408097587204),(1765,1315106070330753028),(1766,9150661540731674001528),(1768,136904298537113),(1769,125908712800453),(1770,140754468593854),(1774,1130507972356915350),(1775,1116958684124225559),(1777,1139543212447031479),(1778,9335137972723360481437),(1779,100061397041177),(1780,684594975807545368),(1781,9445872508401847091374),(1782,1080925489730412631),(1783,9445872513899338244253),(1785,53332421566493),(1786,860291444757594268),(1787,1819516378978697269),(1792,136904701681871),(1793,9335183030162929844424),(1794,139104932995303),(1795,1842034377115516977),(1796,900773258164101192),(1801,124809201172684),(1806,136347495620633),(1807,11275001881),(1808,139103053660328),(1810,127558718603397),(1813,11275534423),(1814,127008962584740),(1815,1139536614974398628),(1816,810695765172363287),(1818,1116958684795863127),(1819,9150666034429723156574),(1821,139103053660188),(1822,824249994830913561),(1823,1819512527667970077),(1827,1008889885857603637),(1828,30240126787609),(1830,1116958681976946713),(1831,1116958681976971289),(1835,51683154124822),(1837,17614238568165740544017971682778382365),(1839,92368641335345),(1841,123155571064928),(1842,5756041750219114078261),(1844,1116992771199565877),(1845,1076480171736342663),(1846,1035883995227152437),(1847,14765744324),(1848,16980336836),(1849,12214525977),(1851,3800452665382795706421),(1852,65894242622850078675615876),(1853,9150485859658302169097),(1856,92364815654965),(1859,140754200436937),(1860,463918595274367007),(1862,1008859098928046133),(1867,3800421132488084480025),(1868,131948912238617),(1869,77380587588826834210005192),(1872,53331481927709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715286 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b144d1857d1005 0x5d6412858712c2 0x12f41ef8a910c1d 0x21da0c5c499158a) (w 0x2e43f38b031226 0x209c0ae80c71236 0x209405589ef106e 0x574419818b1066)) (q (w 0x62e05589ef106e 0x71e3ba86c902b9 0x150c2e681770205 0x89433141038a7e) (w 0x258424c84bd1522 0x146c41b84711626 0x71c01842259056 0x2e541c640318eea))) (q (q (w 0x2a2c1a48331085a 0x574015882d0686 0x71e01880ab104e 0x8d627a85051335) (w 0x8d4419859f0981 0x23ec30e8447082e 0xeec41581c708d2 0x139c2768c9711ae)) (q (w 0x234015882d1042 0x27bc41b882702ba 0x344a0e3c0310156 0x17443dc8235964a) (w 0x2c144d78cc50a86 0x234c46e861d0c42 0x20bc419818b0692 0x20b4413808d04d2)))) (q (q (q (w 0x2ac4f788370056 0xbcc081418b8062 0x1e5c31080d3172e 0x4ec1a488d311ba) (w 0x71c0c5899b02ea 0x574046802b105a 0x2ac4f78837104e 0x31c54940318062)) (q (w 0x9a43ed8803127a 0x31c5528031089e 0x180c0298400811b 0xcc428687e7192e) (w 0xe4c1c684570672 0x2ae226844f1202 0xe3419283370449 0xd3c1a1844d168a))) (q (q (w 0x209423584cf08da 0x209c4f780d314b6 0x20b401884450896 0x8644da41038056) (w 0xce4065838d0f2e 0x2ac41981030fce 0xd0c23584cf089e 0x34c52d882508da)) (q (w 0x112c41389ef106e 0xac4168031088a 0x2343ba80d302de 0x1ec1538a328157) (w 0xa9c4aa41038016 0x40c3f38073009e 0x113c01582f10fb6 0x40e055808d0062))))) (q (q (q (q (w 0xcdc64b8a950b05 0xe4c1c684570662 0x18cc3ed82a71b72 0x40c178808d0056) (w 0x113422787e7168a 0xc94112416f8062 0xd3c267838d0fea 0x38c4236846b0686)) (q (w 0x11143f38b4502de 0x209c3ba844d089e 0x112c4f7802b105a 0x5be081808d0062) (w 0xbcc14481a10505 0xce40658db51586 0x18cc081816f0016 0x112c4f788370056))) (q (q (w 0x2ac178808d0062 0x20947188a5a8157 0x209c3ba84450156 0xc4225802b105a) (w 0x29fc3fd402b811a 0x20a43dc84d71aaa 0x209c4f788370056 0x11ba015c0310896)) (q (w 0x32746d8403181be 0x207a046c51d0caa 0x27bc41b802b0f26 0x27f43ba40ab8186) (w 0xae015881f0156 0x2e42055c3b115b9 0x1192081c02b020e 0x574015810301a6)))) (q (q (q (w 0x40e12185e68057 0x2a1a0aec3f90619 0x139c094416f8772 0x139c2768b4a8253) (w 0x62e05e8b3082eb 0x5a0d0c0d715e1 0x2b32077c38901de 0x2ca41c841c789e2)) (q (w 0x8964e8873c8433 0x2aa121c0f913a1 0x2ec39e424789de 0x175c16842a78196) (w 0x9c40fd8dc88553 0x31b20fdc23b11da 0xd741c5427189de 0xaf601e88cc855f))) (q (q (w 0xb4602d804f0719 0xbc607f80fd0e79 0x244a186c3d90b95 0x134143433b8896) (w 0xef4543404f809e 0x2fa219fc0fd1442 0x15944f3435389ca 0xe1e26983a486ef)) (q (w 0x223a1c4c0c90f1d 0xf44454399807a 0x10645df87ba876f 0x11346488bde87db) (w 0x38041d08679190e 0x59449f853107aa 0x306c2ae851d0386 0x294449f41c3948a)))))) (q (q (q (q (q (w 0x1d421fcc55d0a3a 0x25d42fe80550256 0xf641ca820d06d6 0x1f7c29685c9079e) (w 0xac42782d71096 0x267424c849680ab 0xcdc226883d0582 0x285c02a852f09f2)) (q (w 0xfe40cb81a9034a 0x27041d0867f1082 0x30744828e010a02 0x306c3ef855d0a3a) (w 0x70c5228299053a 0x8e412b40559096 0x55c046844d0c6a 0x17fc2ec853109f2))) (q (q (w 0x213c42082d70332 0xac02a86a30d52 0x1f7c2ae851d0532 0x1564028a451836) (w 0x1574046c51d1c49 0x65e11c89f88257 0x63c5e580590512 0xac095827d0e7a)) (q (w 0x66433c8681023e 0xaa460d855d0a3a 0x2412095ccf7103a 0x4ae02a812b0aba) (w 0x306a0c7c61f0a3d 0x28e445341998b22 0x33dc0958198834b 0x2df4106405580aa)))) (q (q (q (w 0x4ac1f6883e8257 0x1fc4278a770932 0x210c62a82990056 0x2104425841900aa) (w 0x6662b589051a0e 0x67c1358941190d 0x2e6c1af844b15b2 0x6a62b5863b18aa)) (q (w 0x20fa0e1c4991a71 0x66441e81a91ce6 0x341c2b582770eee 0x6a65dd87628333) (w 0x8320cccbb90331 0xd94285427789d6 0x10d428b427d8bc6 0xb060cc88048553))) (q (q (w 0xa543f843ed992a 0xfe60cc82c10ee6 0x962200c2db0dd1 0x108616b8411831e) (w 0x15440884678b3e 0x334015446b8332 0x5ca235c46b08db 0x2034225827712a6)) (q (w 0x205449d82170352 0x30720d4c2e1100e 0x1e540d4880b0ad2 0x66403f80551022) (w 0xfb4015846b07f2 0x9de21a8d2c8353 0xf44068a57090d 0x66416081a91472))))) (q (q (q (q (w 0x8920d4c1991032 0x66440c422585e2 0x41c631877087db 0x11440e859f02aa) (w 0x201c4088773101a 0xfb40cc8055102a 0xb04147802b052a 0x117c57588f087f3)) (q (w 0x304460a8e2117c2 0x66402a844b0d2e 0x281c3ca446b87f2 0x112c5f082250176) (w 0x204440e859f0386 0xac1fc846b0387 0x66416083ed051e 0x281c5d9428f80aa))) (q (q (w 0x207440881c30056 0xb040cc805518ca 0x202a02ac28f07da 0x1edc5df84191462) (w 0x281c3b541c3901a 0xa3c02a81c28583 0x6a440783ed0332 0x11443c40558332)) (q (w 0x306402a41999112 0x70e4118be08353 0x15602a869d0351 0x336a0d4c4d11cad) (w 0x36ec2ab428f85c2 0xfe66ab805487db 0xe4a235c2d712d9 0x11c61c885571cd6)))) (q (q (q (w 0x152243c2d711a1 0xa744828b4108d6 0x315414c802b0ad6 0x12c607c873c892f) (w 0x2fda260c4970ee5 0x3a6c28b44df8bc6 0x12c45d444e18976 0x52427382768963)) (q (w 0x9de09f85110a2e 0x12c625880f51751 0xd9a280c0c90055 0x130424b850105ae) (w 0x189c3e744c180aa 0x13bc61d89f68a0b 0x32643e9450984d6 0x125c260881c8a17))) (q (q (w 0x13f424281188a27 0x14a634b80a48a47 0x31c05c82430e79 0x14b62898e050896) (w 0x125c2a2c03d1019 0x1e82289c52d0a26 0x404606452d8992 0x18fc131829e8a9f)) (q (w 0x144c24b805504d2 0x144c260878f0d2e 0x9f42848c7684c7 0x24143258697046e) (w 0xf43bf826318ca 0x241c26085130f1e 0x98e2608497103a 0x14ea13ec0e51759))))))) (q (q (q (q (q (q (w 0x125e2168423168a 0x2072260c0111cf1 0x30a45cd45099a8e 0x1c84313873d101a) (w 0x144e06785691822 0x11c229dc721101d 0x98a02bc04d00ae 0x112c289447187f2)) (q (w 0x2f43908471101a 0x1c8438c44718056 0x2032289c0bd019e 0x30a422445799aae) (w 0x98431a8579183e 0x144c390826300aa 0x281c40e44498c7e 0x160e40888190f2a))) (q (q (w 0x14ec06685878a8a 0x158c39084490896 0x19fc2ac44498aba 0x16462258c1f1852) (w 0x15742b187210b0d 0x3342cac721101e 0x112628984490b22 0x28dc2c8ca850eb5)) (q (w 0x160c43d889b1146 0x14c63281430142 0x18e42ca847d009a 0x158c3908263020a) (w 0xd041eb83cb019a 0x2c224862f08be 0x6922cac55d0a26 0x21ec44d88a30b22)))) (q (q (q (w 0x14c0a180a10b06 0x98c082847d009a 0x19bc2bc80cd0e42 0xf2c1ea83d70b2a) (w 0x18a4317845f0682 0x1542b1855d0892 0x144c005872104c6 0x1c84313858680a7)) (q (w 0x14ee29d80cd0893 0x112c60f8c291731 0x14c31d85130a76 0x18ec1308ce08a77) (w 0x24fa130c51d0c82 0xcf40b6457984ca 0x22ac13086330af2 0x14c320853b0a3a))) (q (q (w 0x1abc40640538a26 0x14c1a1851306d2 0x98c02a8721088a 0x1c84224880e82db) (w 0x334289805306d2 0x15741308552867b 0x16c0b6833d0a3a 0x17cc029c51300a6)) (q (w 0x98621a814082db 0x14c1d3820f07d1 0x13ac1ab420f82da 0xcf4390880c867b) (w 0xcf60298a0d00fe 0x39bc00b80cd04c1 0x414286851116ce 0x83c34f816d04c6))))) (q (q (q (q (w 0x14c50680bd0e7a 0x1c8464687b680a7 0x133c02a8263067a 0xac23880cf00a6) (w 0x2840f2808e80a7 0x634182408f814e 0x137c34682bf0c52 0x178c02a826910ee)) (q (w 0x283405e828c8143 0x28634f84b90142 0x2840b6c0171455 0x12e42568a0d017a) (w 0x6362c1880e8143 0x14c050872118ca 0xac3208563148a 0x112c4dd8c0c83cb))) (q (q (w 0x12cc262880d02da 0x28405e818d007a 0x2f7a0c6c72104c6 0x2f1c298845704be) (w 0x157428e86670cd6 0x20640428794841f 0x83c407880b103a 0x1c84050818d1836)) (q (w 0x11c402981e50c4e 0x14e01580cd0056 0x5b2050c5a313d1 0x4f415440cd8036) (w 0x63600b84c082db 0x1e8444a8a071119 0x124406641e59132 0x192c34b82370ce6)))) (q (q (q (w 0x12dc26580cc841f 0x97e16481ce846f 0x18ec31f856b053d 0x98c082805504d2) (w 0x98634b805304a6 0xa3625984c50199 0xaa602a88f500a5 0x2262056c0ad19c1)) (q (w 0xe8215fc3f913f2 0x30442b48455015a 0x8ec15f40ad8036 0x984131805500a6) (w 0xeaa182c35f057f 0x15540c4819f19f2 0x2b414f830513aa 0x98c082805504d2))) (q (q (w 0x15a4320805304a6 0xfb2056c56906b6 0x154029823b07f6 0x11e448880d30ad2) (w 0x9ac709429f86be 0xafc317835f053e 0x8844d340ad815a 0x2f4c1e68baa853f)) (q (w 0x2b605682bf0662 0x70a15fc42d0199 0x9a4006800b0a9e 0x112c131810500aa) (w 0x1cdc4dd89d0801b 0x112c13182610176 0x3613087b1001a 0xc1605d85d70e79)))))) (q (q (q (q (q (w 0x4cc27c83d917a5 0xc1400e8b071ba6 0x147422588eb0b76 0x26145e688e10aba) (w 0x94c08282690aba 0xaa4131805500a6 0x29dc24c812a8267 0x106429c87e900a6)) (q (w 0xbec28287c7152e 0x34056805504d2 0xaa4006813317e2 0x27fc02a400d80a6) (w 0x340298261034a 0x14c24387c2801b 0x34130889900aa 0x3602a82631aae))) (q (q (w 0x14440a484e70199 0x19f4349405382da 0x156275869f0d22 0x125a056c2990055) (w 0x2e045ea8395089e 0x3074407412b866e 0x52619c8db48267 0xde32684b3006d)) (q (w 0x2aa0b6c4ef1a59 0x2f4a130c00d09ce 0xa6614682639ba6 0x13c446d83f71301) (w 0xbb649182ec8553 0x41a0d6c1ad0055 0x2abc015430596ca 0x4260318108867b)))) (q (q (q (w 0x145428b84ed02e5 0x34b4273851086b7 0x25741ad842902e6 0xd661ac8c5c8743) (w 0xc2c18781911c7d 0xc1603183048323 0x126c69684731039 0xc1408643ab8906)) (q (w 0x2782182c3bf0e1a 0x27ac18284850756 0x1edc1a18815100e 0x277c40643ab86ca) (w 0x33d21d5c3430756 0xb5c0ef43e98196 0x2bcc40e83c10a12 0x134c40683690bae))) (q (q (w 0x101426787b70da6 0x267427f84fb1032 0x2ca0efc8070756 0xc144ce84ff081e) (w 0xd0c4f581df1026 0x2062059c807102a 0xc14264899d1612 0x201c40a89eb0fae)) (q (w 0x87440c43058686 0xbdc1888af71256 0x1c2c0c88e3f05e6 0x207418287951d42) (w 0x8bc26784d30166 0xd0c4f581df1026 0x5b20c8c807102a 0x1f5c19a8b0908e6))))) (q (q (q (q (w 0x207424d80b282db 0x13ec40c849902da 0xd0c46c880d12fa 0xaa059c7b70322) (w 0x1de402d8afd13ea 0x2a3447d419185e6 0x77e1a183830702 0x1c62182c5650ff1)) (q (w 0xe062258d1d143e 0xe0422f804d1981 0x2b646968a230662 0x23421c0c26b0896) (w 0x11b21c1c7b70a12 0xeae32b850905ae 0x34b21e0c2fb0616 0x20d21f6c271181a))) (q (q (w 0xa5440286371d02 0x311434742958c7e 0x6445f843f98bbe 0x20e405d8a230e32) (w 0x12945f08bd30f2a 0x2db401584fb0932 0xeac3db83c1100a 0x112c7438d41099e)) (q (w 0xe9c00687d70d3a 0x2dfc6a04191903a 0x25ea1fdc00d1016 0xcc45e9842d8932) (w 0xfee1d583a707f6 0xbcc3bc83671009 0xfec0158bc90616 0x20740c888190756)))) (q (q (q (w 0x1de417688048323 0xeac5e4830b05e6 0x20740c8802b101a 0xd9e26a8b4c85db) (w 0x1dcc1fdc9fb1761 0xbb440684499c3e 0x1e520c8c191103a 0xfec49142ed93f6)) (q (w 0x10b45f043fb903a 0x3fc5e487190056 0x20141d5844b0152 0xfb440e87b70782) (w 0x20320c8c1910896 0x10b63db83ed9aaa 0x6461fd87730322 0x2c421fdc5a50cc9))) (q (q (w 0x1bda1d8c3b109de 0xc2c18881f71af2 0x115e24d84fa88ab 0xb1c28485b91491) (w 0x27d4089828288e3 0x31c55080c90056 0x10cc1ad830b05e6 0x11c435088d1100a)) (q (w 0x1434275842c8193 0xf446341138d42 0x147c0ea8d3a86b7 0x11c616989770622) (w 0x9960d98265036d 0x38406b80210d71 0xbac083810d024e 0xacc09781bc8043)))))))) (q (q (q (q (q (q (q (w 0x24ec1858107042e 0xb740928b9d0042 0x35e0b0802a8043 0xaa070c25304a1) (w 0x94c068412591aa 0x2de05b802a81a3 0xaa05ec0bd0055 0x33c01540c5818a)) (q (w 0x49e14b802a819f 0xaa0b0c28b0055 0x94c1774245848a 0xa2e172802a84a3) (w 0xa8a0b4c1690055 0x94c150429784a6 0xa8e174802a8543 0xaa159c9510055))) (q (q (w 0x263c01542e5937e 0xbbe531802a85d3 0x2ffa241cb930055 0x24c401544c184a6) (w 0x137e1298d228997 0xaa282c7cd0055 0x94c56345139ade 0x11612980448a77)) (q (w 0xaa2a7c2531be9 0x94c1044135826a 0x157649a802a8413 0x3532295c2530a55) (w 0xe3c015456384a6 0x47e08f802a871f 0xaa04fc253013d 0x94c0f545659712)))) (q (q (q (w 0x9d613a802a83d7 0x2cea2b4c2530bf9 0x2e3c015456b84a6 0xe261c4802a8af3) (w 0xaa2c1c6ef0055 0x94c0cc418b8316 0xae132802a8333 0x94e25a84c70199)) (q (w 0x9963c189a10f15 0x1d9a2c3c5771035 0x2b3c3ae459192ea 0xafe21182be8b2b) (w 0xe2c1ca80510995 0x2f406788728b47 0x2a461088f68b77 0x1194275844b1aca))) (q (q (w 0x100616684008b97 0xe321fdc4a107f5 0x33c4398361174a 0xf3446789ff017a) (w 0x117444b88871862 0xe3402e86f28ba3 0x217c54387d107e2 0x221c3ff845d0ba2)) (q (w 0x20c21f8c491112e 0x112c56c45d18196 0x15a4016831e8bb3 0x4ac22784970716) (w 0x4ae5c08bd5066e 0xea22f2c4eb12c1 0xcfa2f3c0cb0176 0x1cf219fc0190676))))) (q (q (q (q (w 0x112c5ac8d630bca 0x2e9c511433f867e 0xef40b7847c8bcb 0x3be38780ef0202) (w 0xd844798a55002d 0xcfc22580ee8203 0xef400d40ef8676 0x5be19d80a911e6)) (q (w 0x3e408040ef81de 0x2e4020845f063a 0xcec2258105018e 0xc7c0b340ef81de) (w 0x176400b81370022 0x3bc25684b902de 0x76453c40ef8896 0x1944277868c8203))) (q (q (w 0x59e01e87d2826f 0x358460683bd1ba5 0x15bc297416f8896 0x2262199c3330b6a) (w 0xcee16b82d50a5a 0x198c28f83c70b59 0x5a429b433f85ae 0x193c1ca43bd8aee)) (q (w 0x3744406452d8ade 0x23443e145ad912e 0x17ee4ff85008be7 0x17ec44b8a751131) (w 0x20fc62b88968bf7 0x29dc44a45fd8bf6 0x20fc67b888d0bfa 0x1e822fec8970bf6)))) (q (q (q (w 0x222c2fe84a50186 0x319444c45ad8b5a 0x16b644b829d0b5a 0x3142c186f9125d) (w 0x17ec41f85ad048a 0x160e4068897053a 0x1e41c6835d02e1 0x16b619b80b901d6)) (q (w 0xdbc02c894f0511 0x17ec4b288048bf7 0x30c2e185bf10a6 0xb44280845903d6) (w 0x157c2d6818d06de 0xcdc2d78395071a 0x112c226862f0c66 0x7ae05c80eb00f2))) (q (q (w 0x1f4222cc3cd0999 0x107c3e945ad976e 0x22644668769114e 0x170e176880e883f) (w 0x207224ec49d1cb5 0x7ac24b80c30b86 0x125e05c844d01d6 0xe441e783ef0319)) (q (w 0x18bc19b85771216 0x2e40758079089a 0x112c2a2407983d6 0x1e62808079092e) (w 0xf342218545122d 0x1e844fd889883d7 0x2d3c3b443cf9116 0xa3440782ed119a)))))) (q (q (q (q (q (w 0x12640f5838d06ba 0x2d1456a80cc83d7 0x2f5419b8b810972 0x31c05c873d00e2) (w 0x109c56a42ed80f2 0x1f4c4fd8790884f 0x25ea221c4fb09ae 0x110c407449785ae)) (q (w 0x7ac213828d079e 0x30d20f5c0710932 0x124422c43cf8abe 0xd6423f838d051a) (w 0xd6603880f906c2 0x1aac05541eb83d6 0x16bc22c84910157 0x18dc0f5857704aa))) (q (q (w 0xd6403883cf0a02 0x31c05c873d05da 0xcdc03c80c317aa 0x124449480aa83d7) (w 0x15dc12a85af08b2 0xbb41ac8071079e 0x2f5406380b90e7a 0x95619b80790186)) (q (w 0xa6c221c5ad1149 0x28a4055429b8b06 0xa3406684910536 0x1c41e7849907de) (w 0x2e439e82ed06b2 0x7ac19b80c3018e 0x1e45ea83cd0806 0x100c24c84428157)))) (q (q (q (w 0x1c405583910ae6 0xbb41ac81eb0b06 0x2f5406380b90e7a 0x2ae19b80790186) (w 0x2ac1ca85731035 0x1cf403881eb04aa 0x2ae06383370172 0xe541c58071063d)) (q (w 0xe7c39c87a283d7 0x1c400b84b309fe 0x126406183710a42 0x10dc5ea83cd0806) (w 0x31c2b781eb084a 0x140405580eb0172 0x14ea038c33700f2 0xc8c1c884cd0106))) (q (q (w 0x10dc038831f076a 0x2ac2b781eb079a 0x14040618bd5018e 0xcdc07580b900f2) (w 0x384c2d984f880e3 0x4343c04079899a 0x100c21b80ab89fe 0xcdc1c8838b00ba)) (q (w 0x7ae24c856f00e2 0x1134249890317bd 0xdbc716883b099a 0x7ac230803d122e) (w 0xe8c3d8425589ea 0x26dc2b783371c76 0x30c473880788537 0xbb64db856f066e))))) (q (q (q (q (w 0x27ec17689670f1d 0x15bc03883370536 0x1dfa14dc4f50932 0xcdc12a829b12ce) (w 0x95624c856f00e2 0x1f6214dc4bb076d 0xdbc716835982ae 0x7ac45387a3122e)) (q (w 0x216a0f5c2550536 0x1e3a0f5c1eb1396 0xcdc14d81eb0746 0x7ae12a856f00e2) (w 0x124426683591b15 0x229c016856312d6 0x3bc03887a305da 0x25aa12ac25503d6))) (q (q (w 0x181409b40a98152 0xed401a85370c02 0xe5422c84910152 0x7ac07782ed04aa) (w 0x15a42b7833701d6 0x3894068403580e2 0xd422f862f089e 0xd62b78071066e)) (q (w 0xccc0398c2f002d 0x18bc22684c10642 0x3ac22f80cb0176 0x2a601a856f066e) (w 0x7ae00b8425055d 0x2ec3bd89670fc5 0x7ac25e849900e2 0xd405484c7096a)))) (q (q (q (w 0x14b212ac3370ade 0x2a425a8255005a 0x11b4016c337006a 0x117c21b8078806b) (w 0xea41d783210716 0x2f42b780eb063e 0xd601a8337005a 0xd40f5842f1181)) (q (w 0x15bc01680cf066e 0x1e66ab884c806b 0x2e0420184ff101d 0x33c1da88c10932) (w 0x117c05e80eb0ade 0xd42268337005a 0x276413e883e8153 0xef4304802a83d7))) (q (q (w 0x2304028805b0152 0x2f407580cf076a 0xcdc2b7802d006a 0x17420180aa8057) (w 0x2e04038802b0722 0x2304226845f0932 0x3ac0678035076a 0xcdc2b7802d017a)) (q (w 0x113c226818c8057 0xd65ae87c4805b 0x1daa054c0590e0d 0xb1445240ab93f6) (w 0x9564a7868e831b 0x1e32036c06d084d 0x1cf213ec0711396 0xabe01580cf017a))))))) (q (q (q (q (q (q (w 0xe34343835d0b75 0xcdc0158b81057e 0x1abc42642ed84fa 0x16c22f844512aa) (w 0x31ac44b833700b2 0x132c1a180710f1a 0x161c1c8405b81d6 0x16e13e833700b6)) (q (w 0xef409a83d91319 0xcdc02d881b0aee 0x2dd202dc27d0056 0x4d617688a51b36) (w 0x2d6442683f108f1 0x225c22582af06c2 0x1c43c68371026a 0x1e603c878c826b))) (q (q (w 0x16c03c81611035 0x4d4635889700e2 0xafc2c3839480b7 0x9f401588a51702) (w 0x27ec4674079866e 0x9f603c805b026b 0x94c2ec8e35112d 0x1e4015827d0f5e)) (q (w 0x283c23440798932 0x9f626a85cf069e 0x31ac157ce1d112d 0x1e6038878d00f2) (w 0x377c03881070f19 0x48c013825c85db 0x31ac2ec82fe804f 0xbb444b407980f2)))) (q (q (q (w 0x1e6038878d00f2 0x48e32586831b31 0x198430e8d330f6d 0x2c943db41d983b2) (w 0x162c0ec86e705db 0xb741858bbb03ee 0x25fc40388151276 0x102404e41d98d96)) (q (w 0x104c1bf40918122 0x27640580610652 0x111c323849f091d 0x24404e892b022e) (w 0x1b8c0738061010e 0x1d340fb821b164a 0x4fc188830b0f6e 0x29fc40786a10742))) (q (q (w 0x1b2c0ec877305ba 0x1e544058807102a 0xe84087846480c3 0xa8408a40878d42) (w 0x2a0c67680f90a02 0x24627582690c6e 0x24404ecb011009 0x1d341e8809c8123)) (q (w 0x21c40c8091027e 0x1b243b940878f6e 0x2462168087810e 0x31c0348095011d) (w 0x1dcc0b8813f0186 0x10ac1d387d70122 0x2a841c1880480d3 0x2563508bf8811f))))) (q (q (q (q (w 0x2b3c185881905e6 0x1b2c01e87950a12 0x1a43a68087101a 0x1b2c1d58974813b) (w 0x12f454a8819022f 0x2034034874d013a 0xd2404d4069810e 0x34b401689431026)) (q (w 0x1a40b984030866 0x1d3204dc087101a 0x4ec09e87731ad6 0x143426780610f6e) (w 0x21c406880b0136 0x1a841d0806902e6 0x1dcc06180c880c3 0x139c3db8d2d0226))) (q (q (w 0x5cc030843712c2 0x9dc72f406180d2 0xeac6aa83110ee6 0x203436585070f6e) (w 0x20640348173010e 0x2b7c3ca409b80c2 0x26c715813b087a 0x1a4030881902e6)) (q (w 0x26e043880d0d96 0x23c16889f50511 0x30c0638a830a02 0xf041988773100a) (w 0x139c3db80cd1aaa 0x26c28b850f0d06 0x1841d58173007a 0x21c40686cb00d2)))) (q (q (q (w 0x10e408b874c811f 0x20340308819011e 0x8c68c408f810e 0xc941bc837f068a) (w 0x1d3421a802d08be 0x2b3c253849f047e 0xec4bd825d04b2 0x30c54185010f2a)) (q (w 0x5cc40388150756 0x1a471588190806 0x23c40586cb00c2 0x1dca016c087101a) (w 0x23a2048c0910186 0x39c0138259025e 0x14040fb821d0dc6 0x1edc5928b970622))) (q (q (w 0x205409f850f099e 0x23c405806902e6 0x1d3401e8509005a 0x1b2c0488795159e) (w 0x18440c8087101a 0x9e043880d1c56 0xb670f85010ee5 0x9c40784490d95)) (q (w 0x27ec407402d805a 0x2ae44724061804e 0x6f41e182b70446 0x128460089eb07ce) (w 0x152416b851f0cc6 0x1bac37186fb0dd2 0x205450481f70d6e 0x2fc416b8311100e)))))) (q (q (q (q (q (w 0xfa2034c80f08e2 0xb4406844b1842 0x6ec2068222810f 0x115c27e8cf11576) (w 0x1a43758087099e 0x11c417686b70dd2 0x1dcc5f8831103ee 0xb5c03087950186)) (q (w 0x9c4078807102a 0xf8c53f406188da 0x198c32384ff02fe 0x1e542848069894a) (w 0x9c407880700c2 0x26ec24040618cae 0x20644be80b3099e 0x203c405844b02da))) (q (q (w 0x30c3b984c9004e 0xb44068061103a 0x5b419a8e20810f 0x2464dd847e811f) (w 0x20644be80b3099e 0x2074016880d011e 0x9c407880b00c2 0x1c4463788048137)) (q (w 0x25f426c84cf09a6 0x3a8404788190f6e 0xb44068807102a 0x1dcc4058061103a) (w 0x1e54013880f0136 0x13bc01b4027810e 0x1f5c1c08361150e 0x18440e808795b6)))) (q (q (q (w 0xb4406844b004e 0xb61548298804f 0x1a5c1d889050b0a 0x206c225800d011e) (w 0x112c0434061804e 0xf043db406180c2 0x119402a827b100a 0x3bc40e81330fe2)) (q (w 0x206c0308191101e 0x1edc1f68055804e 0x21e02a854480c3 0x206c02a82951019) (w 0x1843b94055804e 0x644407869f00aa 0x9e013881b010e 0x87412b81dd0bed))) (q (q (w 0x12c689405585a6 0x1861ba822e8097 0xc2a043c4070be9 0x2b9c3b0408f8dc2) (w 0x26e31584790a1a 0x2761f18d510659 0x1202059c00d087d 0x23b2064c45301fa)) (q (w 0x225a089c979008e 0x17ca08bc88711ba 0x4be4ab82c7007a 0x2d7c33983d31c05) (w 0x137c33941338976 0x19ca0b6c64b1bd6 0x23320b9c6711596 0x2fc42364191934e))))) (q (q (q (q (w 0x7661798b970ed6 0x2b4211fc513004d 0xa2213bc54913d6 0x1a8c159429588ea) (w 0xcec12c42998af6 0x20fc5fd80ad0476 0x20fa150c027197e 0xa6465f82b392ca)) (q (w 0x2ae408342d1804e 0x1e8417381f30dc6 0x276c16a82c905a6 0xa64577887905a2) (w 0x1fb442a88910542 0x9c65f883f0d46 0x7ce31b85830efe 0x1a5c14ccaef004d))) (q (q (w 0x1cf4027852a8543 0xa4c5308a190162 0x8dc41f88f917e6 0x83c3e1825105f6) (w 0x6fc0e482070416 0x29a46ea868f181e 0x160c00687ed05e6 0x192c01381f30c6e)) (q (w 0x2c7410740b18d2e 0x1a5c0f98dd5181e 0x7ac47642078162 0x160c3bf80b1107e) (w 0xa4c3d440b18c6e 0x222a105c0b1004e 0x2ba41058499133a 0x1fb410380b10606)))) (q (q (q (w 0x1a5c32581f3112a 0x18fa058c2a110f2 0x9c34b80b1015a 0x3c400180668163) (w 0x3c620e859a8007 0x2d0c23984511695 0x1a9c25d87ed0252 0x9a094c12f107e)) (q (w 0x5a401341b98372 0x3d407c887282d3 0x7ce303869481f3 0x9a103cdbd004d) (w 0x2a64337406f80de 0x1c452f887a8417 0x1c441e420f9136 0x343e442379086))) (q (q (w 0x6d60da802684a3 0xb4617c82f50881 0x154c1a181771a9d 0x1f2a173c0e50aa2) (w 0x356c50542ed82ee 0xdc54343038d1e 0xde1b0844b1862 0xc2c6bc81f7028d)) (q (w 0x4340838311007e 0xf43d0432985aa 0xcce29a88ac865b 0x20fa1a2c64b15ad) (w 0x13c40664359807a 0x14d404a437f89de 0x1cf418e83ad1ba6 0xe0e3508c408703))))))))) (q (q (q (q (q (q (q (q (w 0xe041a08b670972 0x21921a0c73d01de 0x4140a881530a6a 0xe061a0831d0082) (w 0x9c644814d0f39 0x54402083810e82 0xcc439383a706d6 0xc7435083410e7e)) (q (w 0xeb41dc414d8e7a 0x1cf40a68535012a 0x184c400414d863a 0x30941bd4341863a) (w 0x2c9c1a1874b004e 0xc94191873d0aaa 0x1f8c18e81510072 0x159c013436b829a))) (q (q (w 0xddc393836b0703 0x115a1b5c31d0e7a 0x1bb437283779482 0xecc0ce83110446) (w 0xc7418987130132 0x2c4c2d48b6303ba 0x1c9c593851b01d2 0x1f8c38f879d064a)) (q (w 0x52c23c41dd829a 0x674188821303be 0x2c4c2ce81dd0662 0x1cf41a0836b0f3a) (w 0x112c38f831d064a 0x52e18e80410e7e 0x1f7a0eec0410639 0x54c06980e50512)))) (q (q (q (w 0x3a41ee415382a2 0x15f43ce87270a36 0x42c02e81b30ace 0x84c2d481530352) (w 0xdcc18889c505e6 0x1cf401e8737033a 0xe419283130132 0x77438f831d02a2)) (q (w 0x9c0a5814d0fc6 0x2b6056802681d3 0x6ca0a5c571004d 0x9c2b8822d1396) (w 0x1d2c0a880390e7a 0xc740758727164e 0x5343f1832501d2 0x28d201cc31d0082))) (q (q (w 0x3a62f480c31cca 0x1cdc074803d0e7d 0xf439b40e98a02 0x126459a810681d7) (w 0x3a43bd831f08be 0x35843f185e90642 0x3ac39f87370072 0x3ae2be802681d3)) (q (w 0x5d20a6c437057d 0x1a7c130415189d6 0x5d60068ba282a7 0x8c20cec07f0961) (w 0x163455441a98b1e 0x77e0068b2a83bb 0x3292118c07f0ac9 0x4842b54261862a))))) (q (q (q (q (w 0x14e09e8052857f 0xf0a09ec00d0915 0x146c02143158b4a 0xa7614e80268087) (w 0x9a18ec57b004d 0x8ac01342298452 0x58e0b180268457 0x9a06bc0d7004d)) (q (w 0x15fc01343418aea 0xdce2b0802686d7 0x9a1cfc577004d 0xa4c01343a18ada) (w 0x8b611680268527 0x9a113c227004d 0x204013407d80fa 0x20e04180268103))) (q (q (w 0x9a03bc077004d 0x1ac013407580ea 0x1ce039802680d7 0x9a148c291004d) (w 0x68c013416182c2 0x6060c080268347 0x9a0c1c183004d 0x61c01341898312)) (q (w 0x5960b28026830f 0x9a0b5c16b004d 0x67c013407b80f6 0x6160c28026833f) (w 0x9a093c127004d 0x6bc01341b18362 0x6de0db8026835f 0x2e82013c1b3004d)))) (q (q (q (w 0x126c56041b38b1e 0xea60b48532874f 0x15521d5c29d0c81 0x3ac1c843ad830e) (w 0x52c29943af8106 0xee60828040876b 0x16740c7c18f1825 0x13440bf8482877b)) (q (w 0x6b418984fb09aa 0x117a0d6c7e301d2 0xc840ab80390fee 0x53e0a780e905ae) (w 0xef2190ca730501 0x52c1da852f02ae 0x3a419180390e7a 0x28d415f87be877b))) (q (q (w 0x22411143c181d2 0x1adc07386eb0792 0xc4423886e70dc6 0x1efc5cb82fd05ee) (w 0xc4c49b83c10e7e 0xef438f80990e26 0x3a4061801d05c2 0xe418f83af0e4e)) (q (w 0x140400ec73d0772 0xee60a583a8875f 0xef60c383811691 0x175c3fe831f0aa1) (w 0x2dc21e0c3230e7a 0xe041e043c3863a 0x10c3b143c18e7a 0xc2c0fb83c10f3a)))))) (q (q (q (q (q (w 0x53c1da871f0622 0x1cf4389831305ae 0x1dec07483230072 0x2b4321414f875e) (w 0x21cc0a7873d063a 0x58419988f6876b 0x2d743df4333829e 0x1dec1998741079f)) (q (w 0x120a199c4eb075e 0x53c07483d185ba 0x1d041c786450cc6 0x3a42ae832316ba) (w 0x1dec3df844b029e 0xf4e19987e3075e 0xc8c1d68a3b063d 0xeb639e838107a6))) (q (q (w 0x11bc2238b0b07b9 0x146c1a480e50d5e 0x111c1fe873a87b3 0x330c1a483dd0a06) (w 0xad41be8b0d07c7 0xd245e1891d07b2 0x1e7428d80990626 0x3a41d7877b0782)) (q (w 0x1dea04cc3d30e7e 0x6b2189c3af079e 0x5840e0831f0f12 0x1c9c07583130e82) (w 0x195c01c873d0132 0xf4c39f814f01d2 0xc8c0a783b90e3e 0x9a01cc73d0072)))) (q (q (q (w 0x9a04cc1870702 0x2a241e940e982ca 0x2f120d6c29100ee 0x176c19441c18b6e) (w 0x61401c431385aa 0x21d446383128647 0x8ac11381d08653 0x5260058148844f)) (q (w 0x1bc0d18c710071 0xc820d1c29100ee 0x251a1dcc291030a 0x39ec50943cf8d32) (w 0x1b9a1e9c8870ece 0x21a1e4c1bd0792 0x2f0418540878b9e 0xa021f4c84d07b3))) (q (q (w 0x3dc01c43ed830a 0x296a1f8cd3d022a 0x1df21fec349145a 0xf43c7440793ba) (w 0xb3e16784c28813 0x2ec01c44138dbe 0x6ba212c0cb083b 0x12e463b416382c6)) (q (w 0x30340c94427895a 0x10720c9c44b1446 0x1f8a215c44b16b2 0x1e02216c0cf017a) (w 0x1a0c31f44358186 0xd041d54439850e 0xa4c4ff8840887b 0x2f3c451443f8c82))))) (q (q (q (q (w 0x3444e843f063a 0x117c1928dd31136 0x112c2788d17098e 0x10fc0658356887f) (w 0x10fe00683b10fde 0x11b2220c0ad040d 0x190221fc8a5087e 0x1664320444386d6)) (q (w 0x3ec0c944458c76 0xb6225802c8327 0x112651f8a090a01 0xd8e1b181890aad) (w 0x6ba229c0f31b71 0x253a237c1570426 0x55c14381af0452 0x398c0a28ce3030a))) (q (q (w 0x68e3f781a3022a 0x210423acaa70a01 0x228c006889d0346 0x226c51b87a3063a) (w 0x22944ac84450682 0x210407b8e628347 0x68e3d181a308ea 0x14046dc82d513e9)) (q (w 0x3ec51180c70172 0x11163d187ef0522 0x862046c3730119 0xe3210cc3a106be) (w 0x30c4198845f08b2 0x1764225826b1a2e 0x9ac1b084ca84d7 0x134511426b8fde)))) (q (q (q (w 0x158a1b0c42d06c2 0xd84135442d97c2 0xd860c28e6284d7 0x110a23ac0c707e1) (w 0x112c5b4448b8526 0x1340288a22891f 0x6b60c381ac8923 0x30c0d1c1a30f89)) (q (w 0x7840db44938c6e 0x7420f0c287050a 0x253c12582870302 0xd840db44b19312) (w 0x61c1c081b6896b 0x61467384b08983 0x6e40db816502d6 0x2274513889b0296))) (q (q (w 0x228c3ad807d0982 0x7e40fa8217042a 0x5ae14887ef0426 0x5ac18482fd0f89) (w 0xb5c4b2884105ae 0x11841db88a70a02 0x83e513820e82d7 0x2d1a10ac029123d)) (q (w 0xfac24643099332 0x227c10788d30826 0x11841db88a702d6 0x12341de889c891b) (w 0xef62f58631048a 0x74c1de83610509 0xd863f782910962 0xe042eb81871a11))))))) (q (q (q (q (q (q (w 0x14140cb8284877b 0x34c23083b7114e 0x5dc5168360832f 0xef444e8349032e) (w 0x22720cbc29101a6 0xd860bb818707fa 0x1b9436f83bf15d9 0x174c4f8873303a6)) (q (w 0x173422383eb0612 0xd245088a5b11ba 0x237c03b84528613 0x175c26083bd1666) (w 0xd84184889d0702 0x227c3f78859032e 0x5ac23083b7114e 0x12d20cbc2910bd6))) (q (q (w 0x65c43d808301d6 0x27fc09341978522 0xedc45381971082 0x3a243e2412788c2) (w 0x3ac1c0887b113a 0x398a184c1971082 0x49c18481b700de 0x49e0cb884105da)) (q (w 0xedc45389a70a01 0x49e093821308c2 0x296c46981310615 0x61c1b98a148263) (w 0x33141a1889d032f 0x229c038887b062a 0x228c2f78461076e 0x1ba438089a7024e)))) (q (q (q (w 0x220c42086230b4e 0x227c3f28c13031e 0x229c09388a302d6 0x19820c7c461076e) (w 0x83c69785ef0c36 0x21ec44e83610692 0x6bc1cf837302ee 0x229c42082910372)) (q (w 0x1f41098461076e 0x49c45182210eb6 0x75420986d513fe 0x229c16b816b113e) (w 0x63c0ab8461076e 0x34c3b7416b9136 0x26bc25886450c3a 0x7c36741b783a6))) (q (q (w 0x3dc07987e30f8a 0x29c434740f7913e 0x6fc31681870d22 0x3dc2588283050e) (w 0x3a344208291036e 0x63c0b587d505e6 0x1aac45188a70fde 0x124c23083b7024e)) (q (w 0x228c22485011136 0x11841db88a7024e 0x11841db88a7190a 0x49e05e803881ef) (w 0x5ae07b8cc90f01 0x1cc0c7c1e10369 0x78c0d841b7830a 0x140a341bf8502))))) (q (q (q (q (w 0x7866618b1a800b 0x83e2d581590a49 0xfe2176c3ef0e49 0xd1433782e9079a) (w 0x2c82184c64b0b72 0x55c0d7431581d6 0x3ac2eb8362868b 0x177410f861686c3)) (q (w 0xef606b81b086c7 0x60e1c081831b49 0x4400b801b0665 0x29605284bf095e) (w 0x1862199ccb71361 0xf360a585b70456 0xfbe0a581690a6d 0xfe627582ad18cd))) (q (q (w 0x24741be83e107c5 0x146c1a482b51786 0x374c2da83ee856b 0xfbe2ad886e87c7) (w 0x175c525899f0405 0x1a4c1fb83f88407 0xff6275844b183e 0x6c00b80110071)) (q (w 0x10cc2de86148023 0x3c00a814e802f 0x114e12680d08037 0x4200dc0190035) (w 0x73651e81cd12ba 0x5320e0c1650381 0x123628a8511095a 0x123427684e70021)))) (q (q (q (w 0x594298448d8bda 0x1dc0a744938b82 0x35c172407780de 0x14140628322895f) (w 0x1ac0d740b7816e 0x1ae46fb40c5830a 0xefa25acb610647 0x3fc2bc44bf8686)) (q (w 0x12ba07fc161030a 0x372a151c1610546 0x3dc44544af8c46 0xa8c11f81728987) (w 0x3ec05b417385de 0x1fc3258172816f 0x381c1d2417382c2 0xefa1d2cb1505df))) (q (q (w 0x134c2fa81190a7a 0x13fc16a89151802 0x153446889eb12fa 0x8ec53d826901ba) (w 0x75c05744c78832 0x75e306892a815f 0x9a406e8ac90645 0x24ac1f388fa8647)) (q (w 0x17d46ac83c70b62 0xbd417c86950b9a 0x133c13480dd05e6 0x181c23c44cd890a) (w 0x1a44349862b1872 0x6866bc81a089bf 0x7dc11184130dd9 0x13e65f889a708e2)))))) (q (q (q (q (q (w 0x1ec2281c4050be1 0x2d82282c78f0652 0x434083821d00c6 0x31e2284c30b0622) (w 0x1884223851f16de 0x80409882f70c3a 0x17bc66242018692 0x187431087d50a3e)) (q (w 0x42100c1310402 0x12c47d44478b72 0x19142e6833f144e 0x2ddc34886930e56) (w 0x269c18581f705e6 0x344a287c2d7164a 0x13740d9451183fe 0xc46778a11045e))) (q (q (w 0xc6661834901be 0x37e10a82051565 0x126c250865d12dd 0x81620589088367) (w 0x4427784b70665 0x1a6419a83cf1bca 0x8c06d8066842b 0x1b0c086825d020e)) (q (w 0x202462540679126 0x1c0c01183550667 0x36c4498b610dae 0xd5436b8332879f) (w 0x1b0438286e30046 0xc3c5478df7042e 0x41c06a80db079e 0x81416482d3021a)))) (q (q (q (w 0xf3e4ba80668667 0xe1416781dd0841 0x77620986ed0446 0x11c4188830b03ee) (w 0x2fc1f844b785ae 0x2fe09d80830522 0x312a289c6eb0445 0x10e28d804306aa)) (q (w 0xa0419e818105d1 0xa8c4c489f105e2 0x6ba151c24502c2 0x97a13fc27f03c6) (w 0x23440fa8113011e 0x97e2a682fb04f2 0x63a19ec4c30f01 0x61c07d8291035a))) (q (q (w 0x6b61b9851d102e 0x27c404986330529 0x2854517851d0926 0x130214ac18706e6) (w 0x3cc1808077044e 0x237c1488d090502 0xd562eb8381030e 0x1eac260c4330021)) (q (w 0x13ac5f786290406 0x5a28ac9430d42 0x1a3412a81510456 0x175c0c385530c52) (w 0x33aa00bc6a10702 0x9a406e80df0832 0xc2409b801084ab 0x29209bc3350d32))))) (q (q (q (q (w 0x1a12052c4eb0d36 0x10541df81ab0b9a 0x136425082ee8613 0x13fc18882f7090a) (w 0x105620c830b12fa 0x11c410b82cf0dd1 0x145e16b83110ee2 0x14963da8d2b12f9)) (q (w 0x32a40288059031d 0x61c28e8373142a 0x16616b850880a3 0x2c943da82db04ed) (w 0xef216dc8d11af6 0xa04180894f044e 0xe041228161030e 0x14ae5ae87d2877b))) (q (q (w 0x16fc628452d8f1e 0x19444a980108a5f 0x1ed413b45338c56 0x14ee2508ab48a6b) (w 0x15164228aab0f09 0x152645982150f49 0x422a6c2f704ed 0x175c350894307de)) (q (w 0x2f8407a801c87df 0x11ec6108501003b 0x25f427f84cf0932 0x212c420883d0832) (w 0x30840f940f58896 0x152a0f9c44b183e 0x117c1ea8965058e 0x34c4e9454b898a)))) (q (q (q (w 0xdfc23d81f30aa3 0x7ce325844b0a96 0x18dc35580f50a02 0x11ec610801c8aab) (w 0x13fc4be8499099e 0x11ea00ec4190896 0x137e22584df0aa2 0x7cc17d801d0421)) (q (w 0x7626f84cf0092 0x7cc00e89ff114d 0x8464ff8888803b 0x3d42aa81f3003a) (w 0xdc60f401d8a02 0xde03f8c3106fe 0x8dc42782d70891 0x259428040f59096))) (q (q (w 0x3d40f9c0c310a6 0x741b880370a02 0xefc1a18090803b 0x3d639688668123) (w 0x21c38e851b12ee 0x24408c84ab16de 0xc4c4be84cf090a 0x211441e8777133a)) (q (w 0x1184425884102fa 0x1e2a224c65701ba 0x131e12f8b5d098e 0x26744c584cd0645) (w 0x1f2406f841912fa 0x192c32b87cf0eda 0x41a26fc657098e 0x68611d8a7b0342)))))))) (q (q (q (q (q (q (w 0x137e72386d909bd 0x259416482b70341 0x21fc440877d0343 0x7406e844909be) (w 0x120425f870c8593 0x112608380d316ca 0x5f406e87bb13d6 0xaec031848508c2)) (q (w 0x1064225897d099e 0x267425fc8411096 0x212c420883d0eee 0x14f413644df803a) (w 0x10c408c82e3077e 0x215c2ce80870bea 0x23c18782c7042e 0x126424284cd0616))) (q (q (w 0x192c32b897d09fe 0x1e2c3c282e38832 0x1b5c55c81028863 0x356463e86e30d72) (w 0xbd417c86950b9a 0x151c373410385e6 0xc3c04786b9042e 0x18c0818ac90616)) (q (w 0x106417182bb00be 0x11fa266c64b0896 0xdd61a183751366 0xc9a23fcb5d0f9d) (w 0x133423f406580ca 0x137c16480dd0862 0x7436c86370d56 0x10c6152877c864f)))) (q (q (q (w 0xc9e00e84df064e 0x10c223fc47f0f15 0x133c27e847f0832 0xc9e00e84df064e) (w 0xc9c29ec0350f01 0xb8a193c4df003a 0x1e2c36c80dd0592 0xb2600e87770f0a)) (q (w 0xb8e03580750e79 0x1e3c16dc2db0ed9 0x3743c587770592 0x1eea164c01d0db2) (w 0x6ca2a3c0dd00b2 0x6ce20a8b25015e 0xc1c63e80050d71 0x1a4c2e68d1500aa))) (q (q (w 0x8ec1918d7b05e6 0x1e4202ac97d099e 0x1f4c252830788da 0xd1c28d88fe8aa3) (w 0x31f416186ff16de 0x17342fa8d59078e 0x133c24282f30d26 0xb341cb84aa868f)) (q (w 0x1c8c371871716f2 0x2c6c35c82170e36 0x2b24185830f011e 0x18c02f897d090a) (w 0x1bfc47f42cd96ba 0xb0c63e859f07ce 0x17343da89af0bea 0x1a4434988bd0c8a))))) (q (q (q (q (w 0x133416682f3068e 0x18c26f8b5d00aa 0x121426782bb00be 0x11844ce841912fa) (w 0x1b6419380dd0896 0x11fc42542c98592 0xb2600e82c9059b 0x7416484311079)) (q (w 0xb2429e88408593 0x27fc13a42c9803a 0xbba193c44b1842 0x102c24d8279164a) (w 0x133c27e84fb0eda 0x1ddc3c3878f064e 0x3341dd80dd0f16 0xe9c1d24327848e))) (q (q (w 0x1eec1028347964a 0x1184425817d109e 0x3341dd803701ba 0x14b21e3c5d9048e) (w 0x1cc1c643e793fe 0x94c22c89330e7a 0x112c067845f017a 0xe36066833100fe)) (q (w 0xf1a193c3270f01 0x21021e3c03707ce 0xc9c1e38035806a 0x176431b80370d56) (w 0xdc3558247071a 0x18dc00e82c90bb2 0xbc45c583be803b 0x112c09080cb0232)))) (q (q (q (w 0xb26230826902fa 0x5f416489250ed5 0x1e2c017846104d2 0x13fc4be848518de) (w 0xc9e637878b0832 0x195c19382050ed9 0xa8c637878b0efa 0xa440c9432780fe)) (q (w 0x1e2c4be877c8327 0x10640d984fe878f 0x1e143be876d0f1e 0x5f463783270f16) (w 0x74017846104d2 0x214c0b28e2e8367 0x30c18586310b02 0x12c41798db9031e))) (q (q (w 0x2c5ec8491030a 0x3ec0c980b70026 0x1fc31b80c10522 0x133c1bf83c7016f) (w 0xdfa0d9c01d0366 0x1e0205bcc6f016e 0x2de00e80b70366 0x121415d80630891)) (q (w 0x264c4be899d0832 0xc2a0d9c2050896 0x5f41998d7900ce 0x6cc43f8851064f) (w 0xa8c230826902fa 0xcce32587b300fe 0x27438e851b01e9 0x12ac5b780870b9e)))))) (q (q (q (q (q (w 0x121404883130232 0x1f043e4897d133a 0x9a40be83330f7a 0x1fc151865708c2) (w 0x13fc24282c88123 0x2763d6886d09fa 0x18c35c8d3f028d 0x41c08680db01aa)) (q (w 0xdd411780f59af2 0x21b418989eb013a 0x1f3c230826902fa 0xa8c04888b9110a) (w 0x2dc00e807f0cae 0x5f410284488123 0x12144c9846104d2 0xaec031899d12fa))) (q (q (w 0xb5c004409d8832 0x112c4c9809d0fa6 0x11c41e7400988c2 0x22240a3c2d717e2) (w 0x9a40be80090f82 0x1294010400988c2 0x3fc56984830316 0x1184134817d0012)) (q (w 0x11b4238850e8013 0xe9c4f5817f0f5a 0x22e444288cd0f9e 0x244355800910da) (w 0x1184134817d0c6e 0x1f02004c0b7003a 0x25f443f8851064e 0x3d2010c4cf08c2)))) (q (q (q (w 0x1f3c030c10d00c2 0x8443688b9110a 0x9a40be807f0546 0x133c27e841b08c2) (w 0x24659283a48043 0x21443e083471111 0x13f4678897d0816 0x11b43d6417f899e)) (q (w 0x5fc4668a7f09f2 0x133c27e841b0042 0x1184134817d0012 0x12d2004c0b7003a) (w 0xc9e6bc810701aa 0x41c08680db00c6 0x5f403f82a301b7 0x228c42c846104d2))) (q (q (w 0xf4428443338f8a 0xccc453805901fe 0x2164451887b0f8a 0x9a40be80b70012) (w 0x1e3a004c461003a 0x32c08387810156 0x25ac63780d305e2 0x2e449940ab806e)) (q (w 0x112c07d80c708fa 0x1dac065842a816f 0xcce3c0878f14fe 0x27ec5f880670f21) (w 0x43428288531306 0x5f427e85e71af2 0x2d641b8846104d2 0x2dc19980b70896))))) (q (q (q (q (w 0x33405584cf00fe 0x18dc3558247071a 0x7400480370bb2 0x229c0a387c4868f) (w 0x2dc19983471146 0x91c1c680ab099e 0xdc42ec80370d56 0x74134817d0012)) (q (w 0x26230863700fe 0xcd458484b30021 0x2c8c3e9401d88e6 0xbd43dd407f909e) (w 0x7dc3da854d1256 0x11c41858377152e 0x2ae16b80dd134e 0x34c1b683df00fe))) (q (q (w 0x112c60f847b1842 0x24020801d0cda 0x23c4e18534828f 0x23e17d8279164a) (w 0x1db2034c2dd00d1 0x741c48787011e 0x14043bb877d0f0a 0x2402080dd028e)) (q (w 0x51e15f87a2811f 0x229c28087c5086a 0x7404788410f02 0x213a020c0090082) (w 0x14032408f8a5a 0x10145d782bb004a 0x27ac4ff87ba800b 0x23c5f880ab152e)))) (q (q (w 0x7401a866d020a 0x6e02080090036 0x213a032c6db0039 0x24032808f8a56) (w 0x11b43cc40658082 0xaee06e8069048f 0x3740348b5d060d 0x6c02080650576)) (w 0xe200dc041006a 0x3e00c800f002a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,46196027622608640038621168621785784326),(2,1361016941572604668010508604473067890250019878373465358361),(4,1080990369440260217),(6,2040039),(7,163),(8,14631420108),(11,8892371098749266837590),(13,69521499769103527624228985),(14,1139543211775811746),(16,5132043910464192443872541489766425),(19,1044931881714614408),(21,16175112393),(22,9445872508401780211927),(23,548888),(24,33853723370342105244491801),(25,4868350302393597628638938247872644),(26,123157516910617),(27,139104328802505),(28,9798992004),(30,2072663),(33,6612793470667110846540488922021913),(34,1139537709519003701),(36,1080917243191697438),(37,32039153918684608174850087),(39,855785096552194183),(40,8523427204029648142519),(41,9445813953359682707601),(42,348467921222657048943230218908426515300356),(43,70126220915305778919956615),(44,309519165886787724685630234649),(45,1117018615159128116),(48,262474421157057033981049167897),(51,2150113700395529666632220345049104),(52,68725986836509),(53,9731907719),(54,932355636938809479),(55,10268778631),(56,15369576601),(57,13490004103),(58,9731907717),(59,84122438541365),(60,136354811420792),(61,13490004101),(62,10268844169),(63,1135007169977425942),(64,13490069641),(65,13490135177),(66,563012082338439197),(67,508966138433626185),(68,4612140924325849178129),(70,15504023685),(71,138550679928857),(72,309519165886864292477909090335),(73,8338874177855457427618),(74,132506252337342),(75,16040190086),(76,8892371075659052908680),(77,5192918373956085552022920720212168),(78,4503227309702921094693594882891801),(79,7564047874164373119029),(80,508962286652989476),(82,1139534415212953762),(84,896320791733747847),(85,60453006158582523059879989),(86,16711622708),(87,62127776178221),(88,139104932773974),(89,1121520016971981000),(91,968384433085497497),(94,1204276),(95,1013420429359161497),(96,8486470657789723353222),(98,6789226074624954081415),(100,999917328065290387),(102,131956026753228),(103,1089588),(104,702645114552483893),(107,11611185204),(109,34156065442655960849178649),(110,1491011),(111,4169401049958079438853),(112,837769598262722613),(115,14647138180724011819012),(116,8560320671284534231176),(117,16175145161),(119,15101255881),(120,62129655324689),(122,32039227741689150276100121),(123,123155570753623),(124,9150553418602596302968),(127,118209782014004),(128,55531914272813),(129,2787895339335649314491393008427501140863664132),(132,40133852315653),(136,9150665990447714459721),(137,34088551882759),(139,74961296923356459604623382),(140,307041169708493860410606764060),(141,75566055071195379099197597),(142,8855121755856098107416),(143,127008962437172),(145,9335056924973035085986),(146,855785096552300596),(147,8993669172),(148,1139543211977130070),(149,4706086072595375068549585390731317),(151,139103322161207),(152,3800421137436625043487),(153,9445872501804441862332),(154,9298275971834409558045),(155,9335137999663542845492),(158,8855509139100526166206),(163,67705601845572964834517023),(164,8560325195776761331845),(165,16175145189),(166,123709689569481),(167,80273342496821),(168,123710025072726),(169,136905305628891),(170,59380406329349),(174,126457260597391),(175,1315106069726666756),(176,12416639028),(177,6789194547778429190277),(178,15369347237),(179,8322211870),(180,15369281588),(181,15033172055),(182,633901773527678430297562775605),(183,1139536614907371670),(184,113810326364294),(185,1153060608935387188),(186,9445859002551438655694),(189,37782510945688110338949180),(190,7181353014),(191,9298163425825264582753),(192,12282355879),(193,132506655146159),(194,12282290311),(195,15503646887),(196,15503515783),(197,138547458703412),(198,1117015860943970359),(199,8560118013149123362952),(200,1135039055009325104),(201,8486470657790193361049),(202,90713736257586),(203,127008962560183),(204,69823362190011879207272501),(205,279808000370424893023302664236),(206,8855477608954727702660),(207,12416508041),(208,3911173650675619242009),(209,1008892088706596960),(210,138555176222816),(211,459414994439020569),(212,4095636594410358423596),(213,454917444944371785),(214,1040457422433869977),(215,828759099600830600),(216,1044936280432230564),(217,549710361374954723923424698393),(218,1044936279761125512),(219,8560194574893685325959),(220,1044936280432214152),(221,18611342099260499994968271632409772081),(222,32038858770779428822024222),(223,574461306762619314506298589346),(224,132506655170733),(225,115462546628741),(226,17614238560735380151424580822768017425),(227,1117015317564457080),(229,53332152868895),(230,1153054010859249824),(231,32040297616812779986280454),(232,102266259734690),(235,17614360275004878909845541880487854124),(236,105013562023960),(238,2535578531065482733655703056400428),(239,9298285040065083850942),(240,119989688017884433942257673),(241,105016045478050),(242,76171182099815391845687382),(245,117659958190103),(248,4868332964281059952614886513688712),(249,138548733206581),(253,17614360195764928077464281604348329988),(254,71939646596776410226475208),(256,2535581006038387216280121032220703),(257,633901169101671124379312455842),(258,62128917176351),(259,16711983288),(260,9334737104521325355032),(261,77380587633869427754893522),(262,122060556394658),(263,563005485335617581),(264,1135017062092431413),(266,9335137987017011642525),(268,8523364146486898344072),(271,140751918473423),(274,72544072541029185182908548),(275,132503634845858),(276,11879686289),(277,16174686381),(278,16174686353),(279,6912786479),(280,72544109497576520995094580),(281,77379443273623589295218710),(282,309517048348020406133274697734),(283,819739251532431414),(287,125906699345972),(289,1040449725516685447),(290,12282388532),(291,100059182432284),(292,68725651431484),(295,1126024165750956179),(296,16710942750),(297,131956228079773),(298,2292164854299797573498757078728710),(303,477437639285710879),(304,32039854985043498058162180),(305,1031445275578392782),(306,72543961576791229438853144),(307,141302344679536),(309,8265109729453152141364),(310,33539064520742),(312,14698602646),(314,8993013784),(315,20771337609740637496645279236191780895),(316,3691380767),(318,508963389251969103),(319,472950223541218124267720466568),(325,139100906020916),(326,139104328851662),(327,563009333559205917),(328,12416639129),(329,16711622839),(330,9335092958719466987682),(331,1116994424628510773),(332,17181909193),(333,139103053725792),(334,16711622809),(335,68727060471825),(336,16980582601),(337,9335133483417384271924),(338,109955995066393),(339,16107413638),(340,1153060607257886927),(341,33539064520726),(342,123709488251015),(343,136353804124185),(345,963870381587267637),(346,2535578530158825217407878577963033),(347,30240126738437),(350,131949717749847),(351,562980193548099613),(352,47153715338181028124303384),(353,262472003637517751443241058334),(354,1116958684795822135),(356,326707962682155154634713925398416048332866),(358,131953610391664),(359,8389091381),(360,262463237929061735117839589380),(365,3083235778920940800254908045910040),(369,131951194415241),(370,846777897297674292),(371,71939646596776401702412313),(372,1139514621251829812),(373,1819516378978680887),(374,9445818463005751959728),(375,279806488733480985624857493553),(376,1080982120351064196),(383,1139547059999326328),(385,9445858998153258008781),(386,1085494518890438832),(387,3489906716),(388,571978472740778771667424485449),(390,1135037413527888044),(393,477417847941996569),(394,1085481872896065669),(396,126456051843132),(398,16712081641),(399,896305396087570564),(400,9445804926916558774438),(401,279806487700359722058557472772),(403,279806487847924655354351239172),(404,1134975279375294489),(405,139104396026044),(406,139102583488540),(407,11953940559863398596612),(410,139104395911375),(413,995413171164913717),(414,123159664394264),(415,110016861820450416187842604),(416,16712016101),(418,828759099600601125),(421,725163654659670032),(422,1134975281657208885),(424,7181492294),(425,77380144799410672321093833),(426,8892371075658113294389),(427,122060220416132),(428,139102583701558),(429,8322375767),(432,132506654941319),(433,9445818460807265640624),(435,53332153065545),(437,16712016073),(439,1035945575865442438),(441,15638257893),(443,68725987041340),(447,131956362371276),(448,16175145191),(449,1085491220020125904),(450,68725986926609),(451,1010191112170186327141122588703),(452,138546787024920),(455,1126024165750923316),(460,139103657705574),(461,67625804152854),(463,15638241481),(464,15638257865),(465,1044961020785696821),(466,2535581006945192283979031268245535),(467,68725987041311),(468,1044961022799544372),(469,16712007833),(470,8523296582594399879300),(471,84122438516868),(472,126458535796936),(473,6913040431),(474,80273342496888),(475,139103255052384),(476,9445804926916491419783),(478,1085494516071546932),(479,51132458672198),(480,127003392000132),(481,2040049),(484,17614197988487021086148540720000385068),(486,1153054011127627949),(487,2292174750263956571586048211279897),(489,74960780162320817275322393),(492,136347495399479),(493,1085495067304075400),(494,2271884921785777626877429379833922),(496,56630687965263),(497,8892362087703265255476),(498,450407795049865241),(500,136351656640572),(502,855785096552530055),(503,1085494519159070926),(504,6789226065828122787972),(506,9224335917139552092294),(508,8486515702034146640072),(509,563012082338471996),(510,9445768917363073810622),(512,1842040974185308206),(515,900803494196871191),(516,83571205922840),(520,68726724984885),(521,14499703850166802300972),(522,309519165886895814925850476575),(523,68727664844845),(526,10537189508),(527,9298240000219847721084),(528,8389492789),(530,1286278),(531,1013431426018902040),(534,8117513234126059266101),(538,123155839189016),(540,9187482952591612362902),(541,277330609134629154882717171756),(542,16711983257),(543,67707778899177174417211488),(544,16711983156),(545,16711753912),(546,8265109719557547958368),(547,1139543212782469326),(552,9335137982619367956642),(553,6752314561083103805493),(554,32039854985043497655435317),(555,68725987065947),(556,9298167940976811319452),(561,495452590235639891),(562,15101255830),(563,68727060865077),(565,684615866528473112),(566,1286196),(567,828753600028483621),(568,8389042221),(569,16980517069),(570,828762947488784520),(577,8993013788),(579,68723168157727),(580,436896997912944662),(581,16711753911),(582,140752589496480),(583,1035946125218201734),(584,14429528199),(585,1139538264443338925),(586,124259512541331),(587,8389361717),(590,2150175606465101724096830399414301),(593,131948576776265),(596,262472305979671133941301526556),(599,1315106073417785348),(600,828762948294164630),(603,4612190479866481352757),(607,594278926635800609144841879577),(608,1085491219885859022),(609,123159664861280),(611,4868154676128955212037340204015647),(613,109412279697460),(614,344402645761870627714509037394691594027033),(624,77380587588826834209931424),(625,495452590168531017),(633,123160269340877),(636,563011533186441232),(640,1253428),(641,436899746692014111),(642,1134992878205894709),(645,9297717521632325197897),(648,33551602465288054177587206),(649,14315177831297999798288),(650,8892375605650248097954),(651,37783101304552712722464821),(655,68727664902197),(657,2515281263461018213571061480964124),(658,980486294215325730432828907586),(660,1139547609822363810),(662,138548666662967),(663,1139536614907412685),(665,1130530515164258508),(666,2535563673063931951170668437274655),(669,68727060832333),(674,69521425950599280037642264),(675,450647957401182959579649450009),(676,596756015640195525860016291868),(677,9335178516666354425909),(678,20771337609740637496645281984970850335),(679,860291444220592181),(680,1134960438652862494),(689,702645114888028213),(692,85772108619829),(705,117658012811350),(708,16980386011),(712,1116971880479072316),(713,8389484597),(714,8412363884684957745181),(715,1035942826683719814),(720,126450683011097),(721,8560226109437798268980),(739,1080994217999302828),(740,1135039063399170220),(741,139103322169506),(744,136349979033720),(745,1648379043718479918),(746,1648378493358686254),(748,14430101705),(752,55011437963705750565339161),(754,7933036810931808010375),(755,112710814769286),(773,463922444504735795),(774,56631426293839),(813,76171182117838041390915780),(822,16912310325),(826,999903579136122950),(827,4899151889),(854,1751936540138848260),(856,67404994037465852044263590),(857,1787965337157812228),(858,8855464086055177527368),(860,1823994134176776196),(861,3318039),(862,1842008532686258180),(866,3318025),(873,53332488675359),(875,3252519),(876,131954817982561),(878,3350823),(879,1769972931565568044),(881,1783483730447679532),(883,1819512527466643500),(884,1842030525603495980),(888,125351037165593),(890,1116961435118133277),(892,824242854582845526),(894,2150190464163867563800249042944044),(895,3318085),(898,3318087),(900,8854941611871003263001),(901,14942340130748496445506),(902,14610298737421724516418),(906,127008492937417),(930,17614299425299583302691257629165535298),(932,828762947890700311),(938,1153060609002791112),(985,1139548152262303761),(986,68725986926665),(1006,77378262682007271071334422),(1008,33852395074151213481426960),(1010,68723168157732),(1013,3691372566),(1016,16711950520),(1017,623994323909329235075456016580),(1028,6644211748),(1052,7932987261437885997188),(1060,132506655170758),(1065,138548934582325),(1067,139104060407996),(1071,1117012568181407864),(1073,574464933503090080909326614660),(1076,9150409303414520447096),(1077,47832447205407),(1079,77380144857964065217847501),(1081,1116972980930379896),(1083,123710025072775),(1097,1783483730783207455),(1104,62128917159965),(1115,132506655170726),(1120,1044949476249731207),(1122,140754468700333),(1124,132506655170695),(1128,4026982431),(1132,436896997308620825),(1134,463922444504735766),(1135,1071984270166614182),(1137,1010196854899879905402200621122),(1138,40133852315665),(1139,67624126308374),(1143,483381),(1146,3691421725),(1148,139104932954332),(1150,62126568210449),(1154,16980582632),(1164,833251703239147548),(1165,10268082204),(1167,3691421732),(1168,139104395690157),(1171,684600475513184280),(1173,262470492037476332793191841836),(1174,75566756056459235562979490),(1177,7933005284632488460420),(1179,55530236583941),(1181,8389001245),(1185,132506655138011),(1191,105015642783906),(1193,1040455223410835663),(1194,950360688727212182),(1195,16980385980),(1199,1040445326731427912),(1200,1085491220154384585),(1201,1035950524204638342),(1202,4026982453),(1204,18112820773423618009964136054577872902),(1205,14899929238),(1208,9445858922276820926486),(1210,7583793169),(1212,34088551882790),(1213,68725651243061),(1214,62128917299273),(1219,108307264643142),(1221,40135865606151),(1224,563012082606932016),(1225,62128917127235),(1226,32989040255012),(1227,563012082606768164),(1230,62128917282889),(1231,9445818464106941382829),(1233,9298244508218461790415),(1234,138000387637410),(1235,8389042224),(1236,508960089106333704),(1238,30240126844950),(1240,9445818455307559731362),(1245,1237017),(1246,8892393620595224207441),(1250,563009333827764284),(1251,563012082607030332),(1252,141303955292272),(1253,1122329),(1254,139104396042430),(1255,127008022913159),(1259,12819284141),(1265,8855256863845388984374),(1266,8855337975368127332406),(1269,53331616145439),(1270,391851654179504153),(1272,12819292332),(1273,391851654649405462),(1277,68725986730013),(1279,8389058613),(1280,9297717512835560947737),(1281,1013424275904929887),(1282,123151745253431),(1283,563012082607071261),(1284,8254881845),(1288,495452589698629654),(1294,9187564039927511089359),(1296,118210789040275),(1297,14430027926),(1298,9150553435095270719608),(1303,1044962122512392367),(1307,136901546704992),(1308,138555177050236),(1311,563017031214735420),(1313,1139537714419056815),(1315,1139534415548571810),(1318,8855401035659521876039),(1321,633901773896658352168423358624),(1325,463918595878494230),(1326,51133398310982),(1330,123709488251030),(1333,56631627399206),(1334,463926292795432998),(1335,8892371098750474584199),(1339,563012082607030325),(1343,68725987065885),(1344,3557163037),(1346,563012082606874641),(1348,968375087236694163),(1351,7583809553),(1354,132506252443855),(1355,109963377180735),(1357,1139542662422733010),(1361,68723167977501),(1363,30240126787613),(1366,1116958681976741911),(1368,3154370577),(1372,14647012062339038109700),(1373,123314603042287727034376258),(1374,1139540462862303411),(1375,968389378672697424),(1380,34088551653395),(1383,68727060275217),(1393,563012082607079492),(1394,138553766846531),(1404,9298127387684947132540),(1405,18611342099259593226771535723690819600),(1410,56631425687559),(1412,1139543211775852706),(1420,9445872507299181199522),(1421,14647043593583743614985),(1423,1134975281656963095),(1426,8389091359),(1433,1085495069048881318),(1435,8892371100950370828488),(1436,3221610527),(1439,138546787311641),(1440,1135044007711178776),(1441,139104395952316),(1443,8781650082668976988326),(1449,8389091383),(1450,130857119236286),(1451,74961592138865116760277112),(1453,9150670546281123864696),(1454,3691241497),(1456,262463237929012188375112933380),(1457,56631627382820),(1461,16712081592),(1463,508963389319012425),(1465,9335178527112722612397),(1467,1751958533391613983),(1469,8560329705973458854023),(1470,14966071376),(1472,125909182669001),(1473,76166901892176011747467286),(1474,53332622778385),(1478,8276203600957061104902096953032733),(1483,8389115933),(1487,15436906723),(1498,30239925461017),(1503,53332153073695),(1505,563005485335814217),(1511,563012082741321796),(1513,14765711556),(1515,508946894765105169),(1517,68725987041367),(1518,563012082338472009),(1520,14765670533),(1522,5839020087),(1527,1153058959735447774),(1528,8389115957),(1530,5839020054),(1538,140754468610253),(1539,70125593482758460514418760),(1540,1062977070777835684),(1542,118211594543254),(1546,127008023134415),(1550,16712007905),(1551,14899929286),(1552,122060220809351),(1556,118211594215559),(1557,6308945987),(1558,9224444015624163000482),(1560,139102650998985),(1561,137454121795635),(1566,14027391043),(1569,127008023060630),(1571,139104396026076),(1580,14831853648),(1585,15089828501747556081668),(1586,16980582584),(1589,125908847091913),(1591,122060220588185),(1593,8892375602350102446216),(1594,16980476129),(1600,4161183773),(1605,423386197889835030),(1612,508960090045882399),(1615,828762948696850457),(1616,116006664814642),(1617,8560302670631463428232),(1619,68725986951197),(1620,70126220951341722898841734),(1628,14093951069),(1630,139104194666718),(1633,463918595274121235),(1634,495452590436966473),(1635,495452590638293065),(1636,123151745474585),(1648,1157556511042060466),(1649,563012082741321764),(1652,139104932970718),(1656,6510329933),(1670,9224371956933029675155),(1671,8892402627796626940069),(1673,32038674285319895036256262),(1677,122060220588179),(1682,55528894382125),(1685,119687567288493311217205314),(1687,10847149439983603335191),(1688,391843407708020761),(1691,963883583378350217),(1698,139103724904655),(1706,5838725145),(1707,5838921753),(1714,139103322169477),(1721,1013398437112283152),(1724,434221),(1727,10884056434532395089986),(1728,62125963976721),(1732,1842028325774876678),(1744,139104932823228),(1749,1117016417612955768),(1750,1121528260959535200),(1753,10847149437785721086006),(1754,70126184003803232857030790),(1755,2150158273491163044391430960373764),(1766,9150661540731674001528),(1769,125908712800453),(1774,1130507972356915350),(1777,1139543212447031479),(1778,9335137972723360481437),(1779,100061397041177),(1780,684594975807545368),(1782,1080925489730412631),(1783,9445872513899338244253),(1785,53332421566493),(1796,900773258164101192),(1810,127558718603397),(1819,9150666034429723156574),(1822,824249994830913561),(1828,30240126787609),(1830,1116958681976946713),(1831,1116958681976971289),(1844,1116992771199565877),(1846,1035883995227152437),(1849,12214525977),(1851,3800452665382795706421),(1860,463918595274367007),(1867,3800421132488084480025),(1868,131948912238617),(1872,53331481927709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715286 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112c15681710eed 0x1fc16b8965001e 0xfdc65e846501a6 0x32e43314015983e) (w 0x1e3c0ec82d70cea 0x9a463782f10a8a 0xd0c232844b002a 0xfe460f83f7197a)) (q (w 0x2415682750896 0xa9441e40158896 0x106065879e8033 0x119406981070029) (w 0x27ec3cc40158012 0x220b8c84100cb 0x1e3a00ac01501de 0xa345f042a5820e))) (q (q (w 0xaee225819d182a 0x1e1c3bb84c70ed9 0xcce32b87810efa 0xc8a0d9c1b30f75) (w 0x37c20c898b0206 0x192c06e85390366 0x1f3a0d9c7150032 0x6cc442884b098e)) (q (w 0x1c5415d86d90cae 0x1c5415d8333002a 0x1c541998035002a 0x6720d9c0150576) (w 0x1dda191c015018e 0x1e2c16dc78705b6 0x3743c787810efa 0x85c47781bc8667)))) (q (q (q (w 0x2fc416b831108e2 0x212c41e884f00b2 0x5438a833301ba 0xd1e0d983230cda) (w 0x15606f898b00a9 0x2b244bc811304a9 0x18dc35580548227 0x1449540558cda)) (q (w 0x7541bb87b505ea 0x1f945f882d703ee 0x112c02a88cd0322 0x3741a382110cda) (w 0xc8c00a87150666 0xc8c19980350366 0x1560d980150e2a 0x151a052c00f0149))) (q (q (w 0x294427846102fa 0x20f43bb844b12a6 0x15400a87151096 0x27fc03f41b38646) (w 0x254c052846501a6 0x6cc02a80150896 0x1214184811880ab 0x1db4102897d09fe)) (q (w 0x9a40be81870242 0x1e0c20c802f08c2 0x1df43c5878f052a 0x15463780150e2a) (w 0x9341d6407f801e 0xbc4240828906d2 0x25c0f841b3830e 0x6cc00580750286))))) (q (q (q (q (w 0xc441798213027a 0x1fc3b582d50616 0x1e3c32587b30e86 0x5438a878b0896) (w 0x2e02a8c6f0f02 0x5f416b84150ed9 0x1e2c017846104d2 0x58c178407f8f02)) (q (w 0x1d0c13d822905c6 0x4f461680c90902 0x192c2f183650f66 0x1e2c03f878f0016) (w 0x1c5422587810efa 0x1546378015030e 0x3434066400b801e 0xeb416388570b8a))) (q (q (w 0xbcc4a783690616 0x112c17881b30902 0xa3400a864b0e2a 0x1545f08097801e) (w 0x1f4a064c28d0896 0x3244538889013a 0x15400a87150896 0x32c3d6409d8016)) (q (w 0x2744668e3d012e 0x1540058015030e 0x1ad420a87c6812f 0x23428f8a3f15ca) (w 0xbcc0ef81b30c8a 0x1c542258bf105ae 0x1184134817d002a 0x14d204ec0550cae)))) (q (q (q (w 0x7dc59280c988e2 0x22140c887cf17e2 0x5438a809d10da 0x195c230826902fa) (w 0x1643e2409d80aa 0x228c43d8859019b 0x5f400a8715013a 0x2c230805504d2)) (q (w 0x27629184fe8017 0x112c0058c15012d 0x109c5f0400b802a 0x112c0e187b0812f) (w 0x58e052846505e2 0x1020c8c0cb0f21 0x106572819100b2 0x58c02081c30f59))) (q (q (w 0x5f40c387151c7a 0x25c046846104d2 0x254c23282f1014a 0x5402a8c6f0016) (w 0x11c6c4400b8896 0x1754155826d0e76 0x215c2ce85f50352 0x27ac16380af042e)) (q (w 0x10643b688d104f2 0x1ddc020c78b0f02 0x14e415d828d0efa 0x1df202ac0150e2a) (w 0x140406e878105b6 0x2c1c480150e2a 0x2c280878b00aa 0x106462c804080ab)))))) (q (q (q (q (q (w 0x1a3435587810f16 0x9cc0bb85590c52 0x4f424082f301a6 0x1ddc02a85e306ca) (w 0x112c31b85010efa 0x2c00a87150a72 0x1b6426684be8083 0x2c00a8715133a)) (q (w 0xd400c804101ba 0xb3400a87150082 0x24202ac041020a 0x2d74102884f0a76) (w 0x26744be84850aa2 0x1b6400c82cd01ba 0x1c54048c105006a 0x154020800b002a))) (q (q (w 0x2a2406783ac8083 0x1560c3816101fe 0x112c15684cb183d 0x2c02a8041001e) (w 0x24ca005c0150e2a 0x5600780cb0176 0x1063e9885311a1 0x121c3c84097909e)) (q (w 0x19d418c40a58f32 0xb8418582f30cc6 0x1f12052c0a5094a 0x25c0528841028e) (w 0x6c23c8343002a 0x3c005801d0896 0x231c12f87d28037 0xbf40644097909e)))) (q (q (q (w 0xb5c052c30b05ee 0x3740be883d0f76 0x5dc5aa8552815f 0x34c13789ad05e6) (w 0x32611d844b08f6 0x742308097015e 0x2c1c085d70a72 0x210204bc00f0e2a)) (q (w 0xe042eb80970192 0x26b200dc00b0036 0x132c23c40979572 0x6c007844b1842) (w 0x23e04783888037 0xc1a064c46d0ed5 0x389457c413d80d2 0x6044968b551bba))) (q (q (w 0x52c00e81c90bbe 0x32c57c4147801e 0x58e22583430902 0x173467085190a7d) (w 0x26940e886950496 0x112c4f889b1028e 0xde20a3c00f0016 0x1464192853f137a)) (q (w 0x16dc0b285310a6e 0x52c0b181470456 0x51e007800b003a 0x51c2a483b301e9) (w 0x9a40be85050652 0x743c7887508c2 0x22240078c6f0016 0x2c00e88bd0fa6))))) (q (q (q (q (w 0x14840ee4147801e 0xc2c0fb846102fa 0x58e23882d70622 0x1ed4017854d0ed9) (w 0xb0c5c284f88323 0x112c230854d000a 0xc2c0fb800b0bd6 0xb5c1bb84710622)) (q (w 0x8d453540058f6a 0x1c3de886110ba 0x140c84007862e 0x1184134817d18de) (w 0xb5c188830b03ee 0xe140eb400588e2 0x21f40338b250a36 0x1443f87c10efa))) (q (q (w 0x11c41bb8163000e 0xb5c188830b03ee 0x9a40be800b0bd6 0x6c0a38c6f08c2) (w 0xc2c0fb80f4800b 0x1e04003c2d7134e 0x21ec42c88a70f8a 0x31bc005801d000a)) (q (w 0x118400d826902fa 0x41c3b54005801e 0x100c63784ff094a 0x1e0418987a280cf) (w 0xe54152806710b2 0x53c00a833900f6 0x308423c8d1b01a6 0x112c00280eb12d6)))) (q (q (q (w 0x5f4637800b003a 0x3c230801b04d2 0x343c4e58098800b 0x27ac0d5809d0806) (w 0x22243c788b30652 0xe0445388750fa6 0x30b41798bf10456 0x154c314851916aa)) (q (w 0xe0438a8187116e 0x2c00e80050bae 0x6c134817d18de 0x62a002c00f08c2) (w 0x132c240406781fe 0xe204cc00f0896 0x26407ec0fd019e 0x1600d800501fe))) (q (q (w 0xbb40a589d70619 0x1a34329822706c6 0xfe41fe85dd152a 0x307c077801d0896) (w 0x145200dc00f0d42 0x28a00ec00f0702 0x5042b1808b00ea 0xc044a78c6f044e)) (q (w 0xff40e684650036 0xab42cb815d0d42 0xfe454a84bd183e 0x3c077844b003a) (w 0xab460f84cb0037 0x3c225800b000a 0x2e03f877c800b 0x7601780690ed5))))))) (q (q (q (q (q (q (w 0x278a03ac00f0b95 0x133c420884f08e6 0x13c4277801109d6 0x192c2a5407f800a) (w 0x214c061878e8117 0x22c3e982fb0616 0x13bc008844b00fe 0xeba045c00509e2)) (q (w 0x39240244099818e 0x1427584cf006a 0xd4239852c806b 0x41427884ef0022) (w 0xd6002808b00fe 0x3ec0c98187050d 0x25f43c5408b8522 0x114c14441478f02))) (q (q (w 0x2f844e782a705e2 0x48c0458009030e 0x13ac2258473098a 0x1427884ef0022) (w 0x214a0a7c00f06e2 0x22c179830b0186 0x22e01a8371029e 0x21d445e806109f9)) (q (w 0x13ac45384cf0fa6 0x2ec1e04061800a 0x61c59983690196 0x1e3c28280610702) (w 0x133c4be88cd0116 0x229c230826902fa 0x142758035029e 0x2d7402487c4806b)))) (q (q (q (w 0x4423984eb099e 0x51c00284f109de 0x133c239850100fe 0x13c4277801109d6) (w 0x12601a808f000a 0x13bc00884730545 0x19c007800509e2 0x210201ac0350092)) (q (w 0xdc401a89ff015e 0x12600284eb08c2 0x61c0638a890449 0x112c00580090522) (w 0xd41b8800509d6 0x11c413b400b8092 0xb5c18582fd05ee 0x19e4be886d00c3))) (q (q (w 0x133c033817f0f9d 0x13c427780110776 0x5f401a865706e2 0x14230804904d2) (w 0x1f1402c88a280cf 0x13ac005806710b2 0x9a40be8035000a 0x1f82005c4610092)) (q (w 0xc44592847105fa 0x18616b80610616 0x115c0fb840515f5 0xc2c188847109fa) (w 0x441dd87bd05ae 0x5f401a84f109de 0x17ac230804904d2 0x142678b850016))))) (q (q (q (q (w 0xeec5c2806080cf 0x133c03385eb0022 0xd400284f109de 0x1184024826902fa) (w 0x10d4222400b8016 0x1c00284eb0f02 0x13ac00588590f8a 0x9a40be8035000a)) (q (w 0x51a005c4610092 0x133c00480550122 0xd432b837109d6 0x126002800b0a02) (w 0x322030c4010621 0x140401a802f00d2 0x2d7412340678016 0xd400284cf14fe))) (q (q (w 0x37409e80670016 0x49201ac00b006a 0x2e7c1c7868901fa 0xd40b080ff077a) (w 0x44225804907c6 0x2c00284f109de 0x1540044035801e 0x492024c00509d6)) (q (w 0x2e7c4dd838f0d12 0x58402483e3077a 0x1f143c08b5d1082 0xdc4275844b006a) (w 0x13bc008800b0a02 0x2e007800509e2 0xd63c78c310ef9 0x90c5f080b90781)))) (q (q (q (w 0x88a02ac44b006a 0x2ddc37486eb1576 0x714188830b05fa 0xe9c16b8b2508e2) (w 0x126402a859300cf 0x133c00484fb09fa 0x13bc00883bb09d6 0xbc005800509e2)) (q (w 0x1eec429896480ab 0x1db461880b70186 0x13bc00880550f82 0x3c005800509e2) (w 0x3ac04183da80ab 0xd601a888900ff 0xc2c1798193152d 0x2a5c185408b8016))) (q (q (w 0xb5c0458355011f 0x4403f800f0016 0x22e00284f109de 0x114c144819f0505) (w 0xafc5cb817105e6 0xe2c23b80150ed6 0xcc4217831507b6 0x22c3b6877d01d6)) (q (w 0x13ac02a8473006a 0x1427884ef0022 0x11642f240358016 0x117c23682751266) (w 0x33c6188331017a 0x112c01a85010efa 0x13c4277801109d6 0xd6007800b000a)))))) (q (q (q (q (q (w 0xa2202ac1871665 0x61c41c8225049a 0x84091845f17c2 0x1264033888908e6) (w 0x2d7427d84fd107a 0x441dd84cf0896 0x1f0401a84f109de 0x2c4408851000a)) (q (w 0x3ac0044021801e 0x34c02e8c43072a 0x13f42018107021a 0xcc42758035099e) (w 0x1427884ef0022 0x1ec2f3856280cf 0xd7c621839100ae 0x8202bc00f0662))) (q (q (w 0x2d7441e402180ce 0x1f0401a80210092 0x1a424140498016 0x2224428801901fe) (w 0x11cc00580350042 0x13c427780110092 0x179401c4019800a 0x2f423684591266)) (q (w 0x33c618833108be 0x13ac22580210032 0x1427884ef0022 0x23d44204019801e) (w 0x21ec06180b70f46 0x6400284eb0016 0xe8402b4021801e 0x13bc00880210012)))) (q (q (q (w 0x2c00c887b09e2 0xf6a004c00509d6 0x1fc07587811396 0x13ac005801910f6) (w 0x1427884ef0022 0x11b413540098012 0x2c00c887b0012 0x71a002c00509d6)) (q (w 0x260078b0908e6 0x660618e4f0f19 0x864438b850ecd 0x1f4201ac4990011) (w 0x195c08c88cb040a 0xd443888c30242 0x195c1cb82c88093 0x71c01b888710e2))) (q (q (w 0x12400c884d0776 0xdc71b4019806a 0x6601a8019090a 0xd6351831d0c75) (w 0xf5447c40498032 0x3c1068bd306fe 0x6624c80190092 0xbba024c2ef0621)) (q (w 0x38202bc31105ee 0x1a0c31a82b90326 0xf541058b9f10ae 0xed442f8dd30486) (w 0x2e4138847b181a 0x2f8401b864b01f2 0x2afa033c44b08be 0x10645f080670ac6))))) (q (q (q (q (w 0x232c2258037110e 0x19e00c84990012 0x23e429484ef088d 0x153a045c00f066a) (w 0x1a5c1bf816d0b8a 0x3447c85291b42 0x1252045c08b001e 0x19a048c011173e)) (q (w 0x6624c80190116 0x19e3d780c30f19 0x6446782d707d1 0xf2c05180208117) (w 0x92c04f822707ae 0x123c0ae84910152 0x71c0658a251446 0x860078105099e))) (q (q (w 0xbcc0108be116ad 0x112c3d7808b17e2 0x6446784a500ce 0x2d6c2e840218932) (w 0x237c3588b5480cf 0x21340c38b330aa6 0xe045f882f305f6 0x19c01087d10bae)) (q (w 0x6446784a50f5e 0xbdc10280488043 0xb5c43888c317e2 0xdcc29840499196) (w 0x8402487d080cf 0x6446784a10936 0xa4c17884388043 0x2f8426789e50093)))) (q (q (q (w 0x30a4007820d0896 0x22e4ff844b054e 0xbc40248185091d 0x22c00689650f32) (w 0xb5c106844b17c2 0xcc41bf4049801e 0x22c25280488117 0x3c24c820d17a6)) (q (w 0x22244be88cc8093 0x133c0458049013f 0x3c24c820d17a6 0x136417b83a48093) (w 0x18f2051c97d17e2 0x6402440af8682 0x6601083c30042 0xdfa010cb410885))) (q (q (w 0x192c29486971bde 0x192c34b820b001e 0xd624c80350896 0x130435483530165) (w 0x694045843e8093 0x3c1068bd309d6 0x87c04d81748167 0x54c275850d029a)) (q (w 0xf0c059409b8d3e 0xd600c8499006a 0x26a059c5bf0021 0xcc4048409b801a) (w 0x3442478c0d18d6 0x2f4c5f085690ac6 0x122048c00d0896 0x13ac04d850d143a)))))))) (q (q (q (q (q (q (q (w 0x126404840498d3e 0x1240d14091806a 0x6424c80350122 0x10cc2998bee806b) (w 0x2a541c186a107f2 0x126427582ad054e 0xd445280ef0896 0x10b423240498032)) (q (w 0x6445284990896 0x291a048c0350092 0xafc426409b801e 0x26c4678c6f0fa2) (w 0x1243d7809109d6 0x126400c8035114a 0x139427482628033 0x112c0658b56806b))) (q (q (w 0x6e275801a8093 0x2294465899d110d 0x29dc46740918032 0x1e445880370137) (w 0x24604888cb0032 0x22064ca771161 0xe1a068c33505fe 0x1af427d8ea10a06)) (q (w 0xfc03187d101aa 0x230c00c8107021a 0x22943c687af10e2 0x132400440e1910e) (w 0x233c24387d08013 0x6424b40098012 0x213410a88cf01f3 0x244070800f0012)))) (q (q (q (w 0x25ac1ed81c68013 0x41c08680d300ba 0x1e34048800901d6 0x24600781d08013) (w 0xba2070c00f1349 0x3c18f40fd801e 0x49600788628247 0x379209ec00f1631)) (q (w 0x3c2284147801e 0x54e0078356829f 0x26c20aec00f03c5 0x3c0494163801e) (w 0x4ae007812a8127 0x14a20b6c00f0b45 0x3c1aa4171801e 0x646007827e82ff))) (q (q (w 0x89a0c9c00f0431 0x3c101419f801e 0x6a600781be8347 0x12c200bc00f002d) (w 0x3c09b41ab801e 0x3e00780b6826f 0x1ebc05bc2d507b1 0x35942b1816e8367)) (q (w 0x25ec467416f8012 0x1ebc16a801902de 0x35942b18a6482df 0x22c404d80090896) (w 0x26e465801902de 0x39a20b7c0750011 0x12f416b80350092 0x5bc46780c90012))))) (q (q (q (q (w 0x12600c88cb0136 0x26024801b0011 0x6e10582a90519 0x312024c0b900ed) (w 0x5142c0822902ca 0x1bc0c283f1031e 0xa4407d80c1018e 0x213407d82910356)) (q (w 0x262037c0090366 0x1a2c2ac409b86d2 0x2554318809b0902 0x61c5448287050a) (w 0x213404dc0fb0522 0x1be03780090366 0x1bc05b800f1099 0xfa2007c0090f5e))) (q (q (w 0x3a037c7af05aa 0x2403780fb08ca 0x22943d7813501a2 0x213400480fb08ca) (w 0x2d403b400f8366 0x30c004406f822a 0xd0431d4009801e 0x192c225801a801f)) (q (w 0x2d634b800f0037 0x644ce40b78012 0x32646887ce8183 0x2dc06084971199) (w 0x1a5c01640b78032 0x30646887c0805b 0xb5c1038293011d 0x23c53b887c811f)))) (q (q (q (w 0x6405a8889110a 0x6a00cc0b70012 0x341d88697005a 0x3e40d2401b8012) (w 0x6600c801b0012 0xd400dc4b90021 0x204651402d89d2 0x117a040c325006b)) (q (w 0x541298c1f0116 0x10400ac44b0bb2 0x644ff836b120a 0x122c42740418012) (w 0x192045c36b120a 0x56045848b002a 0x307400a848b1081 0x2400c804106d6))) (q (q (w 0x122c064884a802b 0xf0c00a401985ae 0x55413040098012 0xaba00ac59f179e) (w 0x147403340418012 0x106020878c80cb 0x34ac033cb1b0219 0x61c1b985528117)) (q (w 0x30146e6408f8a3a 0x2d63aa86110c32 0x237c054862907e9 0x51c5a140a98aa6) (w 0x26605c8098816f 0x1f444438c991195 0x45a05cc009112e 0x1a6446281ab01a6)))))) (q (q (q (q (q (w 0x1774490813c8193 0x1a6406482ff029e 0x5fc45d8a7f119e 0x135c02082910172) (w 0x225c3e88aa7109a 0x30c3d740b98012 0x2e602080b90193 0x1043e88aa70191)) (q (w 0x7a455e40c9909a 0x614062828503da 0x21a40d580990452 0x262068c291018e) (w 0x3e61488287030a 0xbfc04c845d00d9 0x30c0a2406d81a2 0x20c148847500da))) (q (q (w 0x1ebc09c859080db 0x20c1488475051e 0x1b4467859f05ae 0x232c02084f50192) (w 0x1b605c80791162 0x21a403cc1b70131 0x5fc14880eb0292 0x1b406480090106)) (q (w 0x23f2036c0410172 0x2640c2828705e6 0x1d9c08782d50522 0x22944658475027e) (w 0x104064829100da 0x2e602080490f5e 0x11d4068c0f300ed 0x2e4037c13b00de)))) (q (q (q (w 0x324148806d114a 0x6540d740b98082 0x6ac142822b0472 0xb5405c8099030a) (w 0xa4423a813b0f5e 0x10403688a50192 0x1b4063886880db 0x10402480410192)) (q (w 0x345df87c88083 0x1b602080090162 0x88402e80a70e8d 0xfcc2fc89a90426) (w 0x5d42e683ff0286 0x1a5c26784d719d2 0xd2427e84190c96 0x104058841900da))) (q (q (w 0x3a643c5406d8012 0x2402080b100da 0x192c34b897080db 0x101c08340a78692) (w 0x2c4036877d0173 0x18fa036c0410012 0x1b4064c697053a 0x32643c8406d8082)) (q (w 0x1b40b540f38f5a 0x1b602080090162 0x2444a80851131 0x329c036850b010b) (w 0x37b453f40fb8832 0x1b404280fb119a 0x21407987a0810b 0x382453f40858012))))) (q (q (q (q (w 0x22243cf800910f2 0x222a036c06d010a 0x3ce19e80859992 0x20fa036c06d0012) (w 0x2c444c80fb93fe 0x10208bc0410012 0x1b408b81358916 0xdac4828020822f)) (q (w 0x1e3c03888b28043 0x1047398020827b 0x2e3208bc11700da 0x38c06c8c630d66) (w 0x4d408b40e39142 0x1ec208bc9fb00da 0x122c3cc82a113fe 0x3cc08b806d0082))) (q (q (w 0x160c3bf406d8012 0x240f5810681e7 0x104149863e822f 0x1fc209ac0410d3e) (w 0x4d408b41438526 0xa743f8411780da 0x51e553876d028b 0x1040a381450eed)) (q (w 0x11d208bc11700da 0x45a09fc13f00fa 0x36b208bc06d026a 0x34c43c8413589ea) (w 0x1dac48c87f0828b 0x1e840a18799028a 0x30720a2c0410012 0x514036414786d6)))) (q (q (q (w 0x2c444c406d822e 0x10645be81708163 0x45c150887e822f 0x227445e84c9001a) (w 0x7ac0534117801a 0x104058806d022e 0xb1c06040a78012 0x1324053883d1b42)) (q (w 0x171a053c04100da 0x23e446280af09e6 0x29c149869702e2 0x10403680090992) (w 0x2c45c18116814f 0x694444806d0012 0x2c458f8041014e 0x29e05380410012))) (q (q (w 0x196a057c2a10081 0xcdc1ca845f0c5e 0x122c6ab884e8183 0x2405880a7015e) (w 0x13240b840a78082 0x104064877c815f 0x2df405740c9814e 0x8406440af8832)) (q (w 0xcf4020806d015e 0x2222057c009014e 0x1f4c26b802112fa 0x2c4053833d015e) (w 0x3a64010c0090082 0x29e00480410162 0x29c057c0c30f15 0x1382010c06d0042))))))) (q (q (q (q (q (q (w 0xa640078133025a 0x10451c806d0d4a 0x1cc01c400f8042 0xd74129402180f6) (w 0x8406083911b6a 0xdac00683370176 0x1ee00487c280e7 0x215403d84d30145)) (q (w 0x2443c8bdd1122 0x28c3e1407b801e 0x21e45ee807b08ae 0x2400788551122) (w 0x28e16b82ea80f7 0x1ef408380d90115 0x135c0078bdd0b26 0x22e03d84d70f82))) (q (q (w 0x1ec045897d0171 0x2407d407b820a 0x211424387c88117 0x28c00a8842814f) (w 0xb5c1fd80dd0e16 0x36da00ac4d509a2 0x338c13e810702b6 0x5422b89ff1086)) (q (w 0x22c1fd80a70b26 0xdc4245807301ba 0x104006800900f6 0x3c16b865700da) (w 0x540048084802b 0x22e45268708802b 0x2444a8041001a 0x5400c80151146)))) (q (q (q (w 0x1d1200ac00f0082 0x10f443e40198692 0xfec00c40738efa 0xbc039841905ae) (w 0x192411e8ca08033 0xc9424c82ef08be 0x146c57189c70622 0xbc00c82d707f6)) (q (w 0x9442c984d509a2 0x3cc19e84d70082 0x6600780150012 0x1b44be80c30ef9) (w 0x640048015067a 0xdac1d5876c8033 0x1ce02080150032 0x1cc24383ab0eed))) (q (q (w 0x10400c836b0916 0x1dda00cc015001e 0x2bc0364073846e 0x3a00ac0150032) (w 0x50c41f401993fe 0x211203dc0410012 0x1782042c00d0286 0x1a7c3f880530526)) (q (w 0x1ec04284bd0692 0x10403680150032 0x1ec0a1883c80f7 0x6602080150032) (w 0x30c23581430eed 0x3c03680410032 0x51c00a400f802a 0x1d92007c00f0082))))) (q (q (q (q (w 0x39434f805311ca 0x30c3c58885097a 0x212c14981348033 0x3c00488950032) (w 0x51c020806d002a 0x1041e18041002a 0x17744cf89f08013 0x13dc3a2400f812a)) (q (w 0x100c4c38536802b 0xd241e681650b6e 0x10611989f28033 0x14e26884d507b9) (w 0x1b61c588c106dd 0x37437181cf012d 0x40a03dc98b04d2 0x264c4be898b099e))) (q (q (w 0x44c06f864b0832 0x216004800506b2 0x213c045c1a71131 0x2160048005010a) (w 0xf404bc0db0f85 0xdc436c8993000a 0x18c07140a38012 0x29e4c98107021a)) (q (w 0xc241a181971165 0xd9c053809d077e 0x61c20c8993133a 0x21405188bd1132) (w 0x241b886d9000a 0x1402c87c2810b 0x241b886d91326 0xdc436c89930a2e)))) (q (q (q (w 0x3a6444a4085810a 0x2160428009000a 0x1ec2051c3991179 0xefc04e40af865a) (w 0x264c1a4827d014e 0x1404b899d0832 0x2144c983710db2 0xaf444a409d8012)) (q (w 0x2760048005013a 0x81406a80670e19 0x267424d87b5020e 0x188c32e825880cf) (w 0x19c1618b6f010e 0x1ed44be899d0936 0x225442a83710db2 0xdf40f0852480cf))) (q (q (w 0x1f3c1a489930832 0x274033834911b2 0x2141b886d9000a 0x227c06640678012) (w 0x141db88a710b2 0x19e03380091146 0x2161a487dd11b9 0x24002811d0efd)) (q (w 0x1502033c0670f02 0x25a025c53f0096 0x2400288551122 0x25e01e8b3e810f) (w 0x194421409d810e 0x19dc3af40a7908a 0x1d740ab80648173 0x108433b825d0b3a)))))) (q (q (q (q (q (w 0x2e605c846705ae 0x16742cf8157014d 0x29e16b842104ba 0x1134049822901d1) (w 0x178c69b80130066 0x23c0cb8ca9145e 0x61c28e808d06e6 0x4c23386f08027)) (q (w 0x69c05c85a1014e 0x274043846106e2 0x1d4c02c87468027 0xce1a48bd706a2) (w 0x29743118b6f0951 0x108424b82590b4a 0x16616b834906a2 0x24e208859f07c9))) (q (q (w 0xb5c049879b00b1 0x48427a80588127 0x30f45018c2a80b3 0xdc4019809300b2) (w 0x274043806709ea 0x1400440138026 0x21b400387ce8067 0x225401e88cd117e)) (q (w 0x2252009c0130066 0x143bf4059800a 0x21e004801300cf 0x167c0ab80650f05) (w 0xb5c210825d0b3a 0x1e1404382090f1e 0x22049c0130f16 0x8043b6409d80ce)))) (q (q (q (w 0x1e2c204802f05ae 0x4e00980870126 0x1f0a043c00b111d 0x20fa049c03316ba) (w 0x2e00480930016 0x226205cc005107d 0x21c1c080331bc6 0x1444740878012)) (q (w 0x4c043800a8183 0x21e00288908017 0x213a064c0051131 0x23e28e808f05ce) (w 0x213c02a83431401 0x11840518381034e 0x443148302819b 0x99c4a189a303fa))) (q (q (w 0x175c04780cd114e 0x118401e80a30702 0x4c2f583710016 0x1ee15b807a8017) (w 0x1ea047c0050f85 0x2fc42c982f505f2 0xb5c3f2831103aa 0x336002888a80f7)) (q (w 0x144488855000d 0x22003c009011e 0x1c00540d9811e 0x1560548054800f) (w 0x7dc054c2cf0379 0x2fc4188847101b7 0x2c2c982d700f6 0x2d0a003c0071aaa))))) (q (q (q (q (w 0x12bc2a0400b8676 0x1ae40fa81f90da2 0x2d8406a83b3061e 0x17c03180d901ea) (w 0x1c6bc8107021a 0x215203dc009010e 0x2403d80d5800a 0x3661ac884e80f7)) (q (w 0x1ab437f805f065d 0x144202fc6cd0da2 0x33142a18a5b008e 0x57c12d86230c4a) (w 0x7ea023c34906a2 0x247c4b2810903b6 0xd241a88cc301ca 0x14442a140df859e))) (q (q (w 0x96c16f8623198a 0x18c1bd802904ba 0xb3c1a483510002 0x17c23880468003) (w 0xb3c06f82b50002 0x59a000ccc30692 0x62f580010062 0x7fc36e873b0ba5)) (q (w 0x2fd466285431a5e 0x41ce831b17ca 0x4c2f5807b0692 0x240338001800e) (w 0xa60008de9000f 0xe040c381d900a9 0xa43bb40318bae 0x1184104878f0062)))) (q (q (q (w 0x4c1b88785000e 0x5430540298002 0x561a4897b04b2 0xf143324031805e) (w 0x11e20784a106f2 0xb5c02387870061 0x1c1a480010812 0x14c73b40318052)) (q (w 0xb5c1a480470062 0xbc01480070812 0xc600985eb0002 0x138c00885cd10dd) (w 0x640b184cf09ce 0x1a3a00cc6a10296 0x29b42e681771bba 0x34c00c8783198e))) (q (q (w 0x1e043508095010a 0x27fc3bb81d90062 0x1c00084090026 0xfc08640018052) (w 0x4340018007820e 0x2d740474003820e 0x66002888c8027 0xdcc28e849313e1)) (q (w 0x149c11c82890032 0x8c012825b1012 0x2a3c0014029864e 0x1b9c35d86c5037a) (w 0x43400380d30052 0x23bc05c8187020e 0x32400480c10126 0x23420e40038012))))))))) (q (q (q (q (q (q (q (q (w 0x85c59c808e8053 0xe00480010006 0xbcc18582c70015 0x240608033139a) (w 0xc00480c900b2 0x64a001c009010e 0x21541af8a210042 0x2e06e886110a2)) (q (w 0xa628e8b7b0051 0xe000800b0005 0x1092014c3a10051 0x25c001403186c2) (w 0x26540ab8c068007 0xe8400182d31a4a 0x28c02280010332 0xc4201fc23b0066))) (q (q (w 0x273444a82d3043a 0x11401f883f13e2 0xcc051800303a6 0x5640508d24807f) (w 0xa401888b3119a 0xfc04580d90a0a 0xc01980a30332 0x157c09540038002)) (q (w 0x1561ad817c807f 0x10e28d860d0085 0x17e13480dd0341 0xa22031c35b1121) (w 0x2dcc01c89f1030a 0x6411c82c70176 0x945b1825b04ba 0x1f0c193801f0046)))) (q (q (q (w 0x41c086800701a6 0x2401e864b0992 0x2bc26480b7112a 0xc4c02f80d9007a) (w 0xcc01e885500c6 0x2cfc06440038006 0x21e2001c0090006 0x143d04007800a)) (q (w 0xadc168810a803f 0x7540dc805d17e2 0xa5c18881570426 0x2431b82690fca) (w 0x62011c00305ae 0xc4014889508ce 0x7c01180b9000a 0x30404380070742))) (q (q (w 0xc4fd80010016 0x69c054400b8012 0xc4423881f71aaa 0x2c16b8bf10b26) (w 0xe7c604400b8006 0xf3c02184b68047 0x1b9c36f87050daa 0x17c0fb82cf037a)) (q (w 0x2fc42c9831108e2 0x2c001800105ae 0x10e25088e2804b 0x17626a83e109f9) (w 0x11c46aa805f01b5 0xb5c5f885930622 0x2e001800b004a 0x1f043e280ef0f85))))) (q (q (q (q (w 0x42012c00b0002 0x17e03684e70662 0x167c0ab80230de1 0xb5c210825d0b3a) (w 0x21b2011cd550f82 0x29bc3e44063860a 0x2ec01080390f9e 0x218203dc7910196)) (q (w 0x24ec189821300c6 0x164c6aa87c100f6 0xc4c01887a280c7 0x227443d88591146) (w 0x2c011859300c6 0x46a031c0010006 0x440cf84cf0caa 0xd0c1ae802708d2))) (q (q (w 0x31cc1c9818508b6 0x10dc010803907b6 0x32c3e780bb01d6 0x1ee3e087bb0f22) (w 0xf9418b839d0875 0x18940ab807b0626 0x11c412c825d0932 0x27fc4778d55092e)) (q (w 0x18c664859305ae 0xc00580010046 0x268c256801a8047 0x6e075802b12c2) (w 0xa7c4e280810eb1 0x18e07782d70b3e 0x147401f83370fe5 0x195c1d080630032)))) (q (q (q (w 0x33407788950006 0x2400080070016 0x8c012403f8046 0x1b41988150804b) (w 0xac4d1801b002e 0x1b607780eb086e 0x96403dc6230095 0x129c0fb82f70336)) (q (w 0x2e5c1888471093e 0x225401f80c112f6 0x9447a80b900da 0xc16b865701de) (w 0x400380d5010e 0x240058023019a 0x18c00c40258242 0x1b444a83a10052))) (q (q (w 0x2416b89650172 0x1ea014c0ef0cae 0xbdc21082590bde 0xc441858471042e) (w 0x1b444a80290182 0x3bc3e189650172 0x2404382d70cae 0x1c0668025003e)) (q (w 0x24000800b0046 0x2e04e80038006 0x31cc53783390071 0x502010c0eb0042) (w 0x84246822d0176 0x72010c6a1060a 0x843c0878f0062 0xc000877d008a)))))) (q (q (q (q (q (w 0x268c02f401d8016 0x10dc01e802b0036 0x3ac00584610f02 0xc00e80010efa) (w 0x2c9425081ba8047 0x2efc02e83a70622 0x416b876d0da6 0x8c2f58787005e)) (q (w 0xc204801d0f0a 0xcdc1d1401d8016 0x743c584670f06 0xc20480010efa) (w 0x119c3c140238016 0x1df42048023073e 0x743c5800b0002 0x43c0c740018006))) (q (q (w 0x61c148808308ea 0x130c09488988007 0x760d18bee8017 0x422582430131) (w 0x674272802c8047 0x108c1c94025811a 0x1fc008402992be 0xdc404180291286)) (q (w 0xa644783810002 0xacc44a8017111d 0x130c44a800b05ae 0x22005c0330002) (w 0xa2405c40178182 0x25942a78189021e 0x7bc061809914a6 0x255c14d8633058e)))) (q (q (q (w 0x31d434d864b1536 0x22342f584671132 0x223c00084c30012 0x72005c0330016) (w 0x1a8400ec42909da 0x22541b98029166e 0x5a014c00b111e 0x142011c0290046)) (q (w 0x162405940298522 0x27fc44c8c751a8a 0x223c0388029107e 0x2a015c00b0002) (w 0xac01185eb004a 0x2406680170002 0x5e0bf80008017 0x4421981a30605))) (q (q (w 0x250c35085d71346 0x1dc1a240118702 0xa0411c824d04ae 0xc44185821305e6) (w 0x212c16b8291030e 0x460008011119a 0x21ac011c9ff0fa5 0x3dc01e80110476)) (q (w 0x210a008c00b0002 0x9623080d908ce 0x1f4c3e38a850f81 0x25d43ae402b8e8e) (w 0x2ba016c2d708ce 0x88454080318186 0xa4409f802d0ed2 0xb6000803d08c2))))) (q (q (q (q (w 0x1f4a019c1f30001 0x8ec43587c708ce 0xf4008802d004a 0x46000800b01ee) (w 0x76350801d07dd 0x29c425402d86e6 0x3dc016802901b2 0x2c230801100e2)) (q (w 0xd344ff80118002 0x46005803d0022 0xb600080490229 0xe4c007887706dd) (w 0x3ac03f86a10036 0x22e2007c083086e 0x4fc3af800f12ea 0xb5c07b83990522))) (q (q (w 0x2c23080110146 0x2594422403f8002 0x118405182d7007e 0x39a01fc0110016) (w 0xbc49b80890792 0x1e9a022c001020a 0x11c4449804500de 0x1f245f88ab1164a)) (q (w 0x2114148813f0ebe 0x28c00080f7116a 0x2c01f887f08c2 0xe6401980111152) (w 0xce00584610022 0x2ddc3958a09067d 0x1f2414f8bf108e2 0x22d4148813f0ebe)))) (q (q (q (w 0xcc29080a305ae 0x4400080f708c2 0x39b442240338016 0x2e00580110066) (w 0xe8400480030171 0x31c37c40038002 0xb5c20a808e8023 0x1640008105005e)) (q (w 0x15c64040338012 0x134c184811905aa 0x1f0c4f584fd09fe 0x64082802f0066) (w 0x16420c81870002 0x1c04d8009002e 0x400480030172 0x6b4014400382fa))) (q (q (w 0x1c400080090172 0x14e400580010006 0x1e01480008007 0x19b442584150f75) (w 0x36416b883d007a 0x14e40058105005e 0x40018461000e 0x384227824e800f)) (q (w 0x60c0e081230122 0x23400388491192 0x27ac05540078a3a 0x118441e80d90f76) (w 0xf429c800b0cda 0x11bc4c840198006 0xb5c20c899700fa 0x1f043e387cf0056))))))) (q (q (q (q (q (q (w 0x2212014c0010fa6 0x7dc2a686e91576 0x269c23883770616 0x41401782d7164a) (w 0x2efc678809f0002 0x5c0c3802909ae 0x19b400080190522 0xc01e85390016)) (q (w 0x2ddc2894007800e 0xc2c0e281f7002f 0x33c44d3837708e2 0x1eec26b8bbf164a) (w 0xbc06c802505ae 0x2c3368461020a 0x1c4001803d0a72 0x492001c001000e))) (q (q (w 0xa440c3818f018e 0xe8400080830006 0x72c0114003800e 0xc29c800b007a) (w 0x21c12f808e800f 0x240018539000e 0x27fc47a80308007 0x34401640078002)) (q (w 0x1f2200cc00108ea 0x22d4005887f014a 0xc0008105005e 0x28fc029402385ae) (w 0x41401788dd0736 0x344a014c3490002 0xa45828259047a 0x331c5368bc303fe)))) (q (q (q (w 0x1bf2014c51b041e 0x2c94678845700ba 0x83c01487c109ae 0x41401782d70a36) (w 0x11c00a40298002 0x4082802f0692 0x17417781ba802b 0x2c946788457134e)) (q (w 0x543e084d7177e 0x41401782d70052 0x8c01e866d0002 0x174c2314015800e) (w 0xbc100813109ba 0xa616b8001020a 0xa40de82b104b1 0x104c36a87331b66))) (q (q (w 0xd24238830b045e 0xa601e866d05ae 0xcfa015c3b90131 0x1734025861b0a36) (w 0x2ddc350872b0056 0xbcc110821b110a 0x2ac4592830b0622 0xa4409f87570f82)) (q (w 0xf43368029107a 0x54261800105ae 0x5600380010046 0x33c452e83671afd) (w 0x1f4c26b86d31b66 0x1540008105005e 0x212011c349007a 0x224c13386d71a5e))))) (q (q (q (q (w 0x86c11082f30c42 0x214c5408c810262 0x1da43e9813b0f62 0x8c261813f0032) (w 0x36444482910692 0x400a80a300aa 0x5601e80070006 0x33c44d3805d0375)) (q (w 0x135c5df83a7164a 0xdc4082802f0f76 0x40388025108e 0x21dc4b183928047) (w 0x8c261801b086e 0x9442580eb00fe 0xf40038003108a 0x400a808300e2))) (q (q (w 0x5ec25084548037 0xb5c0008105005e 0x103400b834a8047 0x8c26a84fd0816) (w 0xc2c238866d03ee 0xbc0348bdb134e 0x6416b803d020a 0x1eb200bc0010522)) (q (w 0x2fc6b98221001e 0xc842838b468047 0x174c1a7854302ee 0x12c37485cd0e76) (w 0x22bc592821b0a36 0x1652012c7cf0eca 0x8c007802508ce 0xc4417981f70cda)))) (q (q (q (w 0x1c401e80070616 0x4fc005801905ae 0x5400b84c30522 0x2e000801b0006) (w 0x20c0a4812500f1 0x4e420f400f8522 0xbdc3e940178002 0xc2c45081011256)) (q (w 0x1ec44298df31502 0xbc27a805d002e 0xecc28d8001020a 0xf446680030146) (w 0x1ec46c08768802f 0x5c26180bf027e 0x6400780eb119a 0x15406c813d0522))) (q (q (w 0x408280150016 0xe01e80070006 0xc2c179801101f1 0x20fc06187a105aa) (w 0x1400080070006 0xe28080018012 0x6143a440078a5a 0xb1c0c5830b020e)) (q (w 0x1c06c8161047e 0xc3c780c908c2 0xf403340078002 0x4a004c003000e) (w 0x2e0048007007a 0x407f80cf024d 0x3c01e80b8801f 0x6a2008c0070016)))))) (q (q (q (q (q (w 0x5841228169073e 0x41a00ac001047e 0x3f40c0830b0e92 0x3640b0823f058e) (w 0x1c00480110016 0x422040078002 0x1c001878d0013 0x21345ae87d08017)) (q (w 0x1c004800b001e 0x2d4145819e8017 0x16cc0a586990656 0x221c088800100b6) (w 0x233c005889700b6 0x102008c001000e 0x290c07288bb0692 0x3f40b98dab109a))) (q (q (w 0x255c34d8c470a5e 0x221c00888a50976 0x225c001878d00b6 0x400388cf0016) (w 0x14043bf40078012 0x5340b6400b8002 0x419b839f1702 0x1dfc49387808023)) (q (w 0x5e001878d000a 0x1db2008c0110ef9 0x743c280199d12 0x143bf80110296) (w 0x1400c877e8037 0x62403580268033 0x3c40f382310e86 0x16741ea85c9017a)))) (q (q (q (w 0x14741b980650752 0x6c3c580190f0a 0x1c00881690cae 0xc3c680170002) (w 0x446ab80130023 0x66000846c802f 0x41c00b8aad0021 0x405e40118022)) (q (w 0x6e0018776802f 0x61400a401d801e 0x1cc280877d04ea 0x9d200ac0010a42) (w 0x5840ec8287030a 0x8e00080070eee 0x9241f589690cc1 0xec508839b0c42))) (q (q (w 0x9d446e834914b6 0x8fc0698785058e 0xc3bb8023023e 0x2c00a802f000e) (w 0x1e0088001003a 0x1c6f380110171 0x57402740158022 0x6140b081b1036a)) (q (w 0x61464f401d8002 0x91406780170072 0x1c00a800102c2 0xfb40ae80c4802b) (w 0x740a588cb07a6 0x33c44b88730692 0x584007823f002e 0x91402d888702d2))))) (q (q (q (q (w 0x44426811f1176 0x240008007002a 0x260308042800f 0x912007c001019d) (w 0x448d40118002 0x7600082e4802b 0x2b2011c0010711 0x40b040258002)) (q (w 0xa600080d6804f 0x2292000c001026d 0x1e0407b802b819a 0x5c0078038805b) (w 0xbe00387c6802f 0x1e32002c0050015 0xf4002800b8006 0x4c05c40318046))) (q (q (w 0xf429680d88027 0xc4082801308c2 0x8e4726884c8067 0x14e45cf844b0c6a) (w 0x225c467864b0062 0x632018c0070066 0x233c0188461025e 0x7a018c033109a)) (q (w 0x2e4061808f1546 0x4c005803100ce 0x7e37a87ae8017 0x213401880338032) (w 0x543b5400b8016 0xe617d8b97002b 0x6401c80030ed9 0x2c739801b0062)))) (q (q (q (w 0xc617d8e968017 0x27c401481910039 0x6141428281009a 0x460138011002e) (w 0x643b5400b8016 0x1d0a00ac0150186 0x9945678325006a 0x1a401680210f16)) (q (w 0xb7400587850742 0x1c01e8023002a 0x5600280dd0006 0x105c5e187eb1255) (w 0x188c12084dd09b6 0xbec4358c8b11ce 0x1e0c01e802301da 0x1df43b680070f0e))) (q (q (w 0x5400280dd0006 0x5600c8798800b 0x4c002c0050035 0x2132002c0051ce6) (w 0x175c00088cf0066 0x2c00288bb112e 0x401b88968003 0x81424e400b800a)) (q (w 0xb641658217133a 0xac3e888d104f2 0x213446180dd00ea 0x400c87af1196) (w 0x225c467800b110e 0x213400c801f000a 0x21341628001800a 0xcc467400b800a)))))))) (q (q (q (q (w 0x22940008461025e 0x44002884d0016 0x40128c648003 0x1e0400c82c0800b) (w 0x2dac3c580050046 0xc3c18001004a 0x401287f1000e 0x1617780088007)) (q (w 0x942218c651111 0x272431f40098002 0x19ec6198bb48017 0x18fc00781530fa6) (w 0x213c0068b9f0896 0x142c0584013800e 0x4012800b0026 0x40128c650006))) (q (q (w 0x40128a370012 0x1e7c55187c08013 0x94221883d0032 0x1f3a005c0090002) (w 0x4e00c87ad1546 0x10640078b7d02a5 0x945b580090026 0x792007c00b0002)) (q (w 0x2dac00486570032 0x1c0078001004a 0x2d4c002899c801f 0x2f0c4f681790946) (w 0x2dac06e851b0692 0x2f6c2448001004a 0xc004800b01ca 0x4c006802f0f92)))) (q (q (w 0x72c000802516d6 0x52002c009001e 0x14421884b140e 0x24000802516d6) (w 0xb745024005800e 0x1fc431b843f0f46 0x943f887c4800f 0x2274003888b0062)) (w 0x3400287f11082 0x2400080250006 0x8800b06e2 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h16 h20 h28 h32 h44 h52 h58 h59 h64 h74 h79 h96 h106 h108 h122 h123 h127 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4014,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1144 21),Z2009,Z2888⟩,⟨⟨Z186,Z4108,Z186,Z186⟩,(R Z1389 u123 123),(R Z2222 u123 123),(R u127 Z3246 127)⟩,⟨(R Z559 u79 79),(R u127 Z1592 127),Z2464,Z3641⟩,⟨Z967,Z1845,Z2694,Z3931⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4036,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u32 Z1202 32),Z2034,(R u57 Z2926 57)⟩,⟨⟨Z401,Z4136,Z401,Z401⟩,(R Z1442 u96 96),Z2343,(R u127 Z3298 127)⟩,⟨Z671,(R u101 (R u65 Z1703 65) 101),Z2541,Z3752⟩,⟨Z1024,(R u37 Z1882 37),Z2765,Z3951⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4056,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 Z1248 57),Z2059,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u74 Z497 74),Z4155,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u85 Z1490 85),Z2370,Z3351⟩,⟨(R (R Z824 u79 79) u96 96),Z1761,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3868⟩,⟨(R u85 Z1061 85),(R u37 Z1908 37),Z2797,(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z154,Z4089,Z154,Z154⟩,(R u74 Z1317 74),Z2170,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z520,Z1519,(R Z2406 u63 63),Z3519⟩,⟨Z920,Z1800,Z2677,Z3912⟩,⟨(R u85 Z1103 85),(R u37 Z1959 37),Z2842,Z3989⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4021 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1166 85),Z2018,Z2901⟩,⟨⟨Z262,Z4112,Z262,Z262⟩,(R Z1393 u123 123),(R u37 Z2284 37),(R u127 Z3253 127)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2475,Z3661⟩,⟨Z972,Z1854,Z2699,Z3935⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4041,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1220,Z2045,(R u121 Z2939 121)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4141,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1447,(R Z2351 u42 42),Z3307⟩,⟨(R u74 Z698 74),Z1725,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3757⟩,⟨Z1029,(R u101 Z1890 101),Z2770,Z3955⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4060,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 Z1271 121),(R u57 Z2080 57),(R u57 Z3112 57)⟩,⟨⟨(R u106 (R u74 Z501 74) 106),Z4159,(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,(R u32 Z1501 32),(R u106 Z2374 106),Z3427⟩,⟨(R u21 (R u1 Z836 1) 21),Z1773,Z2626,Z3898⟩,⟨(R u85 Z1066 85),(R Z1931 u166 166),Z2803,(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z172,Z4093,Z172,Z172⟩,Z1341,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3188⟩,⟨Z528,Z1544,Z2413,Z3525⟩,⟨Z924,Z1811,Z2681,Z3916⟩,⟨(R u85 Z1107 85),(R u37 Z1970 37),Z2855,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4026 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1180,Z2023,Z2907⟩,⟨⟨Z309,Z4127,Z309,Z309⟩,Z1428,(R u101 Z2304 101),(R u127 (R Z3260 u123 123) 127)⟩,⟨(R u74 Z602 74),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R Z2484 u108 108),Z3668⟩,⟨Z985,(R Z1868 u108 108),(R u37 (R u21 Z2719 21) 37),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4045,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1230 u96 96),Z2050,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z446 65),Z4145,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1458 21),Z2359,Z3319⟩,⟨Z743,(R u106 Z1749 106),(R Z2589 u122 122),Z3817⟩,⟨Z1037,(R u101 Z1895 101),Z2778,Z3959⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4079,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1282,(R u121 Z2102 121),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u74 Z506 74),Z1510,Z2383,Z3495⟩,⟨(R u85 (R u65 Z868 65) 85),Z1783,(R Z2641 u123 123),Z3902⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1935 101),Z2813,(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z176,Z4097,Z176,Z176⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2196 u59 59) u171 171),(R Z3206 u122 122)⟩,⟨Z538,(R Z1550 u96 96),(R u127 Z2425 127),Z3551⟩,⟨Z929,Z1818,Z2686,Z3921⟩,⟨Z1128,(R u101 Z1986 101),Z2869,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4030 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1192,Z2028,Z2911⟩,⟨⟨Z353,Z4131,Z353,Z353⟩,Z1435,Z2329,(R u127 Z3292 127)⟩,⟨Z622,(R u37 (R u1 Z1677 1) 37),Z2488,Z3743⟩,⟨Z1020,(R u37 Z1875 37),(R u101 (R u85 Z2745 85) 101),Z3945⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4051,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1235,Z2055,Z3096⟩,⟨⟨(R u106 (R u74 Z489 74) 106),Z4150,(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,(R u85 Z1478 85),(R u106 Z2366 106),Z3325⟩,⟨Z814,(R u106 Z1753 106),Z2594,Z3824⟩,⟨Z1041,(R u101 (R Z1904 u69 69) 101),Z2793,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4085,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u106 (R u74 Z2150 74) 106),Z3167⟩,⟨Z516,(R u32 Z1514 32),Z2391,Z3503⟩,⟨Z901,Z1796,(R Z2646 u123 123),Z3908⟩,⟨(R u21 Z1080 21),(R u101 Z1939 101),Z2838,Z3983⟩⟩,⟨⟨⟨Z182,Z4104,Z182,Z182⟩,Z1372,(R (R Z2217 u108 108) u123 123),(R u127 Z3239 127)⟩,⟨Z547,(R u32 Z1558 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3632⟩,⟨Z954,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2690,Z3926⟩,⟨(R u21 Z1133 21),(R u101 Z1997 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4017 u20 20),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1156 85),Z2011,Z2890⟩,⟨⟨Z187,Z4109,Z187,Z187⟩,(R Z1390 u123 123),Z2276,(R u127 Z3247 127)⟩,⟨(R Z560 u79 79),(R u127 Z1597 127),Z2469,Z3645⟩,⟨Z969,Z1847,Z2695,Z3932⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4037,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1205 u20 20),Z2042,(R u57 Z2927 57)⟩,⟨⟨Z402,Z4137,Z402,Z402⟩,(R Z1443 u96 96),Z2344,Z3301⟩,⟨(R (R (R Z692 u10 10) u16 16) u142 142),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3753⟩,⟨Z1025,(R u37 Z1885 37),Z2766,Z3952⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4057,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1251 57),Z2061,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u106 (R u74 Z498 74) 106),Z4156,(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,(R u85 Z1493 85),Z2371,Z3353⟩,⟨(R (R Z826 u79 79) u96 96),Z1765,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3895⟩,⟨(R u85 Z1062 85),(R u37 Z1910 37),Z2798,(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z156,Z4090,Z156,Z156⟩,(R u74 Z1326 74),Z2181,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z521,Z1525,(R Z2408 u63 63),Z3521⟩,⟨Z921,Z1801,Z2678,Z3913⟩,⟨(R u85 Z1104 85),(R u37 Z1960 37),(R u127 Z2849 127),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4022 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1168 85),Z2019,Z2903⟩,⟨⟨Z285,Z4124,Z285,Z285⟩,Z1422,(R u37 Z2285 37),(R u127 Z3257 127)⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2476,Z3663⟩,⟨Z980,(R Z1865 u108 108),Z2700,Z3936⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4042,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1221,Z2046,(R u121 Z2940 121)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4142,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R u21 Z1449 21),(R Z2354 u42 42),(R Z3316 u96 96)⟩,⟨(R u74 Z708 74),Z1728,Z2580,Z3810⟩,⟨Z1032,(R u101 Z1891 101),Z2771,Z3956⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4061,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1274 121),(R u121 (R u106 Z2093 106) 121),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u106 (R u74 Z503 74) 106),Z4162,(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,(R u32 Z1503 32),Z2375,Z3428⟩,⟨(R u21 (R u1 Z842 1) 21),Z1774,Z2630,Z3899⟩,⟨(R u85 Z1068 85),(R u101 Z1932 101),Z2804,(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z173,Z4094,Z173,Z173⟩,Z1355,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3198⟩,⟨Z530,Z1545,(R u127 Z2414 127),Z3545⟩,⟨Z925,Z1813,Z2682,Z3918⟩,⟨(R u85 Z1108 85),(R u37 Z1972 37),Z2859,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4027 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,Z2024,Z2908⟩,⟨⟨(R Z323 u5 5),Z4128,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1429,(R u101 Z2310 101),(R u127 (R Z3262 u123 123) 127)⟩,⟨(R u74 Z603 74),Z1659,Z2485,Z3670⟩,⟨Z988,(R Z1869 u108 108),(R u37 (R u21 Z2720 21) 37),Z3942⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4046,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1232 u96 96),Z2051,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z447 65),Z4146,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1461 21),(R u106 Z2361 106),Z3321⟩,⟨(R (R Z746 u16 16) u143 143),Z1750,(R Z2591 u122 122),Z3820⟩,⟨Z1038,(R u101 Z1896 101),Z2790,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4080,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1288,(R u121 Z2106 121),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z512,(R u32 Z1511 32),Z2386,Z3496⟩,⟨(R u85 (R u65 Z873 65) 85),Z1785,(R Z2642 u123 123),Z3904⟩,⟨Z1076,(R u101 Z1936 101),(R Z2830 u63 63),(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z177,Z4098,Z177,Z177⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2209,(R Z3207 u122 122)⟩,⟨Z541,Z1553,(R Z2430 u79 79),Z3602⟩,⟨Z930,Z1819,Z2687,(R Z3922 u20 20)⟩,⟨Z1129,(R u101 Z1987 101),Z2875,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4031 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1196 32),Z2029,(R u57 Z2923 57)⟩,⟨⟨Z372,Z4133,Z372,Z372⟩,Z1436,Z2332,(R u127 Z3293 127)⟩,⟨Z654,(R u37 (R u1 Z1678 1) 37),(R u57 Z2490 57),Z3745⟩,⟨Z1021,(R u37 Z1876 37),(R u101 (R u85 Z2746 85) 101),Z3947⟩⟩,⟨⟨⟨Z88,Z4052,Z88,Z88⟩,(R u57 Z1239 57),Z2056,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u106 (R u74 Z492 74) 106),Z4151,(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,(R u85 Z1481 85),(R u106 Z2367 106),Z3326⟩,⟨Z816,Z1754,Z2610,Z3825⟩,⟨(R u21 Z1052 21),Z1905,Z2794,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4086,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u106 (R u74 Z2152 74) 106),Z3168⟩,⟨Z517,(R u32 Z1515 32),Z2395,Z3505⟩,⟨Z903,Z1797,Z2674,Z3909⟩,⟨(R u21 Z1081 21),(R u101 Z1941 101),Z2839,Z3984⟩⟩,⟨⟨⟨Z183,Z4105,Z183,Z183⟩,Z1373,(R (R Z2219 u108 108) u123 123),(R u127 Z3240 127)⟩,⟨Z548,(R u32 Z1559 32),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3635⟩,⟨Z956,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2691,Z3927⟩,⟨(R u21 Z1140 21),(R u101 Z1998 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4018 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1157 85),Z2016,Z2899⟩,⟨⟨Z189,Z4110,Z189,Z189⟩,(R Z1391 u123 123),(R u37 Z2278 37),(R u127 Z3251 127)⟩,⟨Z565,(R (R Z1600 u79 79) u96 96),Z2470,Z3649⟩,⟨Z970,Z1848,Z2696,Z3933⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4038,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1214,Z2043,(R u57 Z2928 57)⟩,⟨⟨Z403,Z4138,Z403,Z403⟩,(R Z1445 u96 96),Z2345,Z3302⟩,⟨(R (R (R Z694 u10 10) u16 16) u142 142),Z1712,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3754⟩,⟨Z1026,(R u37 (R Z1888 u5 5) 37),Z2767,Z3953⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4058,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u121 Z1265 121),Z2064,Z3105⟩,⟨⟨(R u74 Z499 74),Z4157,(R u74 Z499 74),(R u74 Z499 74)⟩,Z1496,(R u106 Z2372 106),Z3357⟩,⟨(R (R Z827 u79 79) u96 96),Z1770,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3896⟩,⟨(R u85 Z1064 85),(R u37 Z1911 37),Z2799,(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z159,Z4091,Z159,Z159⟩,(R u74 Z1328 74),Z2185,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z522,Z1533,Z2409,Z3522⟩,⟨Z922,Z1808,Z2679,Z3914⟩,⟨(R u85 Z1105 85),(R u37 Z1961 37),(R u127 Z2850 127),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4024 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1170 85),Z2020,Z2905⟩,⟨⟨Z288,Z4125,Z288,Z288⟩,Z1423,(R u37 Z2287 37),(R u127 (R Z3258 u123 123) 127)⟩,⟨(R (R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44) u140 140),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),(R Z2482 u108 108),Z3665⟩,⟨Z981,(R Z1866 u108 108),(R u37 (R u21 Z2710 21) 37),Z3937⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4043,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1227,Z2048,(R u121 Z2941 121)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4143,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R u21 Z1452 21),(R u106 Z2356 106),Z3317⟩,⟨(R u74 Z709 74),(R Z1734 u42 42),Z2586,Z3814⟩,⟨Z1033,(R u101 Z1892 101),Z2776,Z3957⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4062,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1277 121),(R u121 (R u106 Z2096 106) 121),(R u121 Z3137 121)⟩,⟨⟨(R u106 (R u74 Z504 74) 106),Z4163,(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,(R u32 Z1504 32),Z2379,Z3488⟩,⟨(R u21 (R u1 Z847 1) 21),Z1775,Z2636,(R Z3900 u20 20)⟩,⟨(R u85 Z1069 85),(R u101 Z1933 101),Z2806,(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z174,Z4095,Z174,Z174⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3204⟩,⟨Z531,Z1546,(R u127 Z2416 127),Z3546⟩,⟨Z927,Z1814,Z2683,(R Z3919 u79 79)⟩,⟨(R u85 Z1109 85),(R u37 Z1974 37),Z2862,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4028 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1190 32),Z2025,Z2909⟩,⟨⟨Z333,Z4129,Z333,Z333⟩,Z1430,(R u101 Z2316 101),(R u127 (R Z3263 u123 123) 127)⟩,⟨(R Z616 u108 108),(R u37 (R u1 Z1666 1) 37),(R Z2486 u108 108),Z3689⟩,⟨Z1016,(R Z1870 u108 108),(R u101 (R u85 Z2736 85) 101),(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4047,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R Z1233 u96 96),Z2052,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u74 Z486 74),Z4148,(R u74 Z486 74),(R u74 Z486 74)⟩,(R u21 Z1462 21),(R u106 Z2362 106),Z3322⟩,⟨(R (R Z748 u16 16) u143 143),Z1751,(R Z2592 u122 122),Z3821⟩,⟨Z1039,(R u101 Z1898 101),Z2791,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4083,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1293,(R u121 Z2109 121),(R u121 Z3150 121)⟩,⟨Z513,(R u32 Z1512 32),Z2387,Z3500⟩,⟨(R u85 (R u65 Z875 65) 85),Z1787,(R Z2644 u123 123),Z3905⟩,⟨(R u21 Z1077 21),(R u101 Z1937 101),(R Z2832 u63 63),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z179,Z4099,Z179,Z179⟩,Z1368,Z2211,(R Z3209 u122 122)⟩,⟨Z542,(R u32 Z1554 32),Z2435,Z3610⟩,⟨Z934,Z1825,Z2688,Z3923⟩,⟨(R u21 Z1130 21),(R u101 Z1995 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4032 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u32 Z1197 32),Z2030,(R u57 Z2924 57)⟩,⟨⟨(R (R Z375 u16 16) u136 136),Z4134,(R (R Z375 u16 16) u136 136),(R (R Z375 u16 16) u136 136)⟩,Z1440,Z2333,(R u127 Z3295 127)⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3746⟩,⟨Z1022,(R u37 Z1878 37),Z2753,Z3948⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4053,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u57 Z1242 57),Z2057,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u106 (R u74 Z495 74) 106),Z4152,(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,(R u85 Z1484 85),(R u106 Z2368 106),Z3327⟩,⟨Z818,(R u106 Z1755 106),Z2613,Z3854⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1906 37),Z2795,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z141,Z4087,Z141,Z141⟩,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u106 (R u74 Z2161 74) 106),Z3178⟩,⟨Z518,(R u32 Z1516 32),Z2400,Z3506⟩,⟨(R Z904 u20 20),Z1798,Z2675,Z3910⟩,⟨(R u21 Z1083 21),Z1957,(R u127 Z2840 127),Z3985⟩⟩,⟨⟨⟨Z184,Z4106,Z184,Z184⟩,Z1375,(R (R Z2220 u108 108) u123 123),(R u127 Z3241 127)⟩,⟨Z554,(R u32 Z1561 32),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3637⟩,⟨(R Z957 u20 20),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2692,Z3928⟩,⟨(R u21 Z1141 21),(R u101 Z1999 101),Z2886,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4020 u20 20),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1159 85),Z2017,Z2900⟩,⟨⟨Z258,Z4111,Z258,Z258⟩,(R Z1392 u123 123),(R u37 Z2281 37),(R u127 Z3252 127)⟩,⟨(R (R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44) u140 140),(R u32 Z1608 32),Z2471,Z3651⟩,⟨Z971,Z1850,Z2697,Z3934⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4040,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1215,Z2044,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z404,Z4139,Z404,Z404⟩,(R Z1446 u96 96),Z2349,Z3304⟩,⟨(R (R (R Z697 u10 10) u16 16) u142 142),Z1724,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3756⟩,⟨Z1027,(R u101 Z1889 101),Z2768,Z3954⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4059,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 Z1268 121),(R u57 Z2076 57),(R u57 Z3111 57)⟩,⟨⟨(R u106 (R u74 Z500 74) 106),Z4158,(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,Z1500,(R u106 Z2373 106),Z3384⟩,⟨Z830,Z1771,Z2623,(R Z3897 u79 79)⟩,⟨(R u85 Z1065 85),(R u37 Z1913 37),Z2802,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4092,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1336 u122 122),Z2188,Z3187⟩,⟨Z525,Z1536,(R u127 Z2411 127),Z3524⟩,⟨Z923,Z1810,Z2680,Z3915⟩,⟨(R u85 Z1106 85),(R u37 Z1969 37),Z2851,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4025 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1171 85),Z2022,Z2906⟩,⟨⟨(R Z298 u69 69),Z4126,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1424,(R Z2299 u173 173),(R u127 (R Z3259 u123 123) 127)⟩,⟨(R u74 Z592 74),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R Z2483 u108 108),Z3666⟩,⟨Z982,Z1867,(R u37 (R u21 Z2716 21) 37),Z3938⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4044,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1229 u96 96),Z2049,(R u121 Z2942 121)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4144,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u21 Z1455 21),Z2358,Z3318⟩,⟨Z736,(R Z1737 u42 42),(R Z2588 u122 122),Z3816⟩,⟨Z1036,(R u101 Z1894 101),Z2777,Z3958⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4063,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1280 121),(R u121 (R u106 Z2100 106) 121),(R u121 Z3138 121)⟩,⟨⟨(R u106 (R u74 Z505 74) 106),Z4165,(R u106 (R u74 Z505 74) 106),(R u106 (R u74 Z505 74) 106)⟩,Z1507,Z2382,Z3491⟩,⟨(R u85 (R u65 Z862 65) 85),Z1782,Z2639,Z3901⟩,⟨(R u85 Z1073 85),(R u101 Z1934 101),Z2812,(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z175,Z4096,Z175,Z175⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3205 u122 122)⟩,⟨Z532,(R Z1547 u96 96),(R u127 Z2420 127),Z3547⟩,⟨Z928,Z1817,Z2685,Z3920⟩,⟨(R u85 Z1111 85),(R u101 Z1985 101),Z2863,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4029 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1191 32),Z2026,Z2910⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4130,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1434,Z2325,(R u127 Z3291 127)⟩,⟨Z621,(R u37 (R u1 Z1672 1) 37),(R Z2487 u108 108),Z3742⟩,⟨Z1017,(R u37 Z1873 37),(R u101 (R u85 Z2742 85) 101),Z3944⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4048,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R Z1234 u96 96),Z2054,Z3052⟩,⟨⟨(R u74 Z488 74),Z4149,(R u74 Z488 74),(R u74 Z488 74)⟩,(R u85 Z1475 85),Z2365,Z3323⟩,⟨(R (R Z749 u16 16) u143 143),(R u106 Z1752 106),(R Z2593 u122 122),Z3823⟩,⟨Z1040,(R u101 Z1901 101),Z2792,(R (R Z3963 u20 20) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4084,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u106 Z2148 106),Z3158⟩,⟨Z515,(R u32 Z1513 32),Z2389,Z3501⟩,⟨Z883,Z1788,(R Z2645 u123 123),Z3906⟩,⟨(R u21 Z1078 21),(R u101 Z1938 101),(R u127 Z2837 127),(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z181,Z4100,Z181,Z181⟩,Z1369,Z2214,(R Z3210 u122 122)⟩,⟨Z546,(R u32 Z1556 32),Z2437,Z3613⟩,⟨Z936,Z1831,Z2689,Z3924⟩,⟨(R u21 Z1131 21),(R u101 Z1996 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4004⟩⟩⟩,⟨⟨⟨⟨Z35,Z4034,Z35,Z35⟩,Z1198,Z2031,(R u57 Z2925 57)⟩,⟨⟨Z400,Z4135,Z400,Z400⟩,(R Z1441 u96 96),Z2339,(R u127 Z3296 127)⟩,⟨(R (R Z666 u69 69) u79 79),(R u101 (R u65 Z1698 65) 101),Z2537,Z3747⟩,⟨Z1023,(R u37 Z1880 37),Z2764,Z3949⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4055,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1245 57),Z2058,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u74 Z496 74),Z4154,(R u74 Z496 74),(R u74 Z496 74)⟩,(R u85 Z1488 85),Z2369,Z3328⟩,⟨Z821,(R u106 Z1758 106),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3866⟩,⟨(R u85 Z1060 85),(R u37 Z1907 37),Z2796,(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z150,Z4088,Z150,Z150⟩,Z1316,(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z519,Z1518,(R Z2403 u63 63),Z3517⟩,⟨(R Z906 u20 20),Z1799,Z2676,Z3911⟩,⟨(R u21 Z1085 21),Z1958,(R u127 Z2841 127),Z3986⟩⟩,⟨⟨⟨Z185,Z4107,Z185,Z185⟩,Z1384,(R (R Z2221 u108 108) u123 123),(R u127 Z3245 127)⟩,⟨Z558,(R Z1579 u63 63),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3639⟩,⟨(R Z959 u20 20),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2693,Z3930⟩,⟨(R u21 Z1142 21),(R u101 Z2000 101),Z2887,Z4012⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
