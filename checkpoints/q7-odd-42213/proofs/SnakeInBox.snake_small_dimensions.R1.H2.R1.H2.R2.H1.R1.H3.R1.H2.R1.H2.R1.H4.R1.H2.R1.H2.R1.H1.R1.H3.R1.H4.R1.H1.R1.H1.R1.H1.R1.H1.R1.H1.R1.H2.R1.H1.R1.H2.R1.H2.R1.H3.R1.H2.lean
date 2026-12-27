import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2756142 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1396149973036711958) (lf 53332690034775) (lf 100065759117336)) (node (lf 117108525703317) (lf 69823350956091) (lf 1007715) (lf 117108525703317)) (node (lf 12819030159) (lf 5436448837) (lf 3449251) (lf 12819030159)) (node (lf 1417261) (lf 1540278906820018198) (lf 3260747) (lf 1417261))) (node (node (lf 2617434119) (lf 12953526455) (lf 17114603743) (lf 105565196386356)) (node (lf 47832446984211) (lf 17114341567) (lf 17114783959) (lf 47832446984211)) (node (lf 53328528744465) (lf 7449747535) (lf 3178789) (lf 53328528744465)) (node (lf 3288719399) (lf 14564384921) (lf 3277149) (lf 3288719399))) (node (node (lf 1677860873) (lf 35738221977645) (lf 1585320401457250336) (lf 139650862661696)) (node (lf 153933775577110) (lf 106115557171361) (lf 1144052860663316666) (lf 153933775577110)) (node (lf 123705863938201) (lf 12396644407632502292496) (lf 3391797) (lf 123705863938201)) (node (lf 11215908654132681342992) (lf 68725718605909) (lf 3178861) (lf 11215908654132681342992))) (node (node (lf 13892968591) (lf 106115557138605) (lf 16980484269) (lf 13892968591)) (node (lf 1286173) (lf 581639) (lf 14093884496544365527102) (lf 1286173)) (node (lf 450599) (lf 14698602707) (lf 3440961) (lf 450599)) (node (lf 12550840499) (lf 139103053766869) (lf 3359103) (lf 12550840499)))) (node (node (node (lf 9798992004) (lf 105015777091735) (lf 69825498701903) (lf 123155503644696)) (node (lf 99516339626117) (lf 69823216705591) (lf 811059) (lf 99516339626117)) (node (lf 999903581619568790) (lf 7315628109) (lf 3383707) (lf 999903581619568790)) (node (lf 4094009381) (lf 119311441649815) (lf 3375445) (lf 4094009381))) (node (node (lf 13355786375) (lf 12416622745) (lf 140202699579599) (lf 139650057355316)) (node (lf 10268893319) (lf 12819292335) (lf 1777849) (lf 10268893319)) (node (lf 10805813401) (lf 14966989007) (lf 3424553) (lf 10805813401)) (node (lf 11879702695) (lf 15101272217) (lf 3375457) (lf 11879702695))) (node (node (lf 84122371432583) (lf 68723839311917) (lf 1013431976714764496) (lf 138552693194836)) (node (lf 101715631349909) (lf 869299194036617376) (lf 1711436586065559612) (lf 101715631349909)) (node (lf 1351717) (lf 123709085556881) (lf 3522869) (lf 1351717)) (node (lf 106114751766673) (lf 53332555767837) (lf 3285391) (lf 106114751766673))) (node (node (lf 7674638256168252850312) (lf 139101174472877) (lf 8523735087) (lf 7674638256168252850312)) (node (lf 103914654638229) (lf 14362927238) (lf 1148555359906676926) (lf 103914654638229)) (node (lf 100617059360903) (lf 186922681647172) (lf 3178821) (lf 100617059360903)) (node (lf 1387141674136125476) (lf 139103322218709) (lf 3506559) (lf 1387141674136125476)))) (node (node (node (lf 10000343173) (lf 9076653869361651925142) (lf 123710025195735) (lf 100066027552796)) (node (lf 6641530511650192507012) (lf 106115691405495) (lf 2023603) (lf 6641530511650192507012)) (node (lf 1318945) (lf 14832738501) (lf 3375385) (lf 1318945)) (node (lf 15906250925) (lf 9076770979996205891734) (lf 3539285) (lf 15906250925))) (node (node (lf 13355901063) (lf 12819341499) (lf 1843297) (lf 123157516910646)) (node (lf 118209782161559) (lf 9371810785588751548590) (lf 8389615707) (lf 118209782161559)) (node (lf 10805780625) (lf 13893165199) (lf 3162411) (lf 10805780625)) (node (lf 16040452263) (lf 14967087323) (lf 3514795) (lf 16040452263))) (node (node (lf 86321394720901) (lf 68723570810909) (lf 1013430876934635680) (lf 139652339056726)) (node (lf 7969822190145161576596) (lf 5704818693) (lf 139104999932092) (lf 7969822190145161576596)) (node (lf 1315079681447600132) (lf 5839167571) (lf 3473719) (lf 1315079681447600132)) (node (lf 864788446912544912) (lf 68725718556749) (lf 3187075) (lf 864788446912544912))) (node (node (lf 86321931657363) (lf 139100905971869) (lf 16040714415) (lf 86321931657363)) (node (lf 8117414157133615939732) (lf 180324605132808) (lf 3195139) (lf 8117414157133615939732)) (node (lf 162730942447624) (lf 990910679573217476) (lf 3408201) (lf 162730942447624)) (node (lf 846777897163571364) (lf 139103322218653) (lf 100065222246416) (lf 846777897163571364)))) (node (node (node (lf 11074183301) (lf 106115288719541) (lf 140202833862871) (lf 1277980)) (node (lf 47830433718291) (lf 12953575607) (lf 137455463973042) (lf 47830433718291)) (node (lf 35736342732817) (lf 14832738445) (lf 3490073) (lf 35736342732817)) (node (lf 12684992653) (lf 14564384981) (lf 3473751) (lf 12684992653))) (node (node (lf 1677795335) (lf 35738222026805) (lf 53332555735073) (lf 116561118134336)) (node (lf 14429642887) (lf 1441187619047702560) (lf 16980599003) (lf 14429642887)) (node (lf 15100813457) (lf 6510223439) (lf 3309867) (lf 15100813457)) (node (lf 1450033) (lf 1810525) (lf 3424615) (lf 1450033))) (node (node (lf 9731956871) (lf 139101174472891) (lf 196819963920422) (lf 2080894)) (node (lf 10537361555) (lf 5839118407) (lf 1720444884832075870) (lf 10537361555)) (node (lf 1368103) (lf 5839151123) (lf 3277119) (lf 1368103)) (node (lf 3557187603) (lf 105181121531399715726917660) (lf 3416479) (lf 3557187603))) (node (node (lf 117108525670547) (lf 9298023808194401632412) (lf 1958065) (lf 117108525670547)) (node (lf 14966841505) (lf 1695949) (lf 3318163) (lf 14966841505)) (node (lf 1433773) (lf 990910679573102740) (lf 3539273) (lf 1433773)) (node (lf 846777897163456660) (lf 139103053652125) (lf 1179664) (lf 846777897163456660))))) (node (node (node (node (lf 1106053) (lf 1396146124410372118) (lf 69825498701915) (lf 105563317338136)) (node (lf 99516071190661) (lf 35738356211759) (lf 1007699) (lf 99516071190661)) (node (lf 14966841495) (lf 6241787981) (lf 3482023) (lf 14966841495)) (node (lf 3288703013) (lf 1540282755446259734) (lf 3293515) (lf 3288703013))) (node (node (lf 4764917767) (lf 12416639129) (lf 140202699612375) (lf 116560312827956)) (node (lf 47832446984199) (lf 12819325111) (lf 17114783927) (lf 47832446984199)) (node (lf 53330676293657) (lf 6375989319) (lf 3227941) (lf 53330676293657)) (node (lf 4228259887) (lf 15101272277) (lf 3342685) (lf 4228259887))) (node (node (lf 1677860873) (lf 35738221977629) (lf 1585320401323032608) (lf 117661971955796)) (node (lf 153933305790472) (lf 869299194305118384) (lf 2072701) (lf 153933305790472)) (node (lf 106113677893777) (lf 15101206735) (lf 3424565) (lf 106113677893777)) (node (lf 106114751783057) (lf 51133398294557) (lf 3309933) (lf 106114751783057))) (node (node (lf 6493974569610265067656) (lf 106115557138589) (lf 15906480301) (lf 6493974569610265067656)) (node (lf 10478164998020239958028) (lf 5839118407) (lf 1148555360443678942) (lf 10478164998020239958028)) (node (lf 319495) (lf 1744981) (lf 3506497) (lf 319495)) (node (lf 12148170899) (lf 121510733455517) (lf 3383707) (lf 12148170899)))) (node (node (node (lf 4630585349) (lf 101717107859607) (lf 69825364451415) (lf 1245208)) (node (lf 117108525670533) (lf 69823216672815) (lf 679987) (lf 117108525670533)) (node (lf 999903581619568782) (lf 14027432133) (lf 3211543) (lf 999903581619568782)) (node (lf 7315365933) (lf 9076798002144061571270) (lf 3391829) (lf 7315365933))) (node (node (lf 11208351879) (lf 12953526425) (lf 14967038159) (lf 105565330604086)) (node (lf 12282175639) (lf 140200551833775) (lf 16510550200) (lf 12282175639)) (node (lf 10805813393) (lf 16040730831) (lf 3457321) (lf 10805813393)) (node (lf 12819243183) (lf 1008925627905638552) (lf 3408225) (lf 12819243183))) (node (node (lf 84122371432581) (lf 68723839311901) (lf 1013431976714764448) (lf 139652204838996)) (node (lf 119307817394325) (lf 869298094524989600) (lf 1711436585126035516) (lf 119307817394325)) (node (lf 3557138469) (lf 14027432081) (lf 3359031) (lf 3557138469)) (node (lf 12953460909) (lf 68725987057741) (lf 3482023) (lf 12953460909))) (node (node (lf 7674638256168252833928) (lf 139101174472861) (lf 1648386740299874350) (lf 7674638256168252833928)) (node (lf 121506840682645) (lf 5436399685) (lf 1148553160883421374) (lf 121506840682645)) (node (lf 11678310534) (lf 186923151433796) (lf 3227973) (lf 11678310534)) (node (lf 169328817643570) (lf 123709890928797) (lf 3539327) (lf 169328817643570)))) (node (node (node (lf 11074084997) (lf 9076626847213796245654) (lf 140202833862875) (lf 116558702215196)) (node (lf 7822122132367603810436) (lf 12953575611) (lf 2056403) (lf 7822122132367603810436)) (node (lf 18143888220177) (lf 15906480325) (lf 3408153) (lf 18143888220177)) (node (lf 12684992677) (lf 9076798002144061472918) (lf 3359063) (lf 12684992677))) (node (node (lf 13356032135) (lf 12819325083) (lf 53332690051153) (lf 1490998)) (node (lf 12282159251) (lf 1581121) (lf 8389615675) (lf 12282159251)) (node (lf 12953329817) (lf 16040845519) (lf 3195179) (lf 12953329817)) (node (lf 12819226767) (lf 14832853147) (lf 3539297) (lf 12819226767))) (node (node (lf 95117487743109) (lf 68723570745373) (lf 196819964149830) (lf 1835104)) (node (lf 7969822186296669536392) (lf 1459212463857246212) (lf 139104060407996) (lf 7969822186296669536392)) (node (lf 99517413499013) (lf 6107603027) (lf 3506487) (lf 99517413499013)) (node (lf 1466419) (lf 68725718556701) (lf 3219847) (lf 1466419))) (node (node (lf 99516071190675) (lf 139100905906333) (lf 139654017433774) (lf 99516071190675)) (node (lf 8117414157133615890572) (lf 180325276237832) (lf 3227907) (lf 8117414157133615890572)) (node (lf 162730942431240) (lf 990910679573217428) (lf 3424585) (lf 162730942431240)) (node (lf 846777897163571348) (lf 139103053717709) (lf 105562780467216) (lf 846777897163571348)))) (node (node (node (lf 13221666949) (lf 101717107974297) (lf 15101321431) (lf 138548935098396)) (node (lf 30238247673863) (lf 140200686117047) (lf 2089207) (lf 30238247673863)) (node (lf 53328528777233) (lf 1695823) (lf 3522841) (lf 53328528777233)) (node (lf 15906349229) (lf 119311441764505) (lf 3490135) (lf 15906349229))) (node (node (lf 1677795333) (lf 35738222026781) (lf 1585320401457348688) (lf 123158187999296)) (node (lf 14429905047) (lf 1441187619047604256) (lf 16980598971) (lf 14429905047)) (node (lf 15101075617) (lf 5436465169) (lf 3326251) (lf 15101075617)) (node (lf 4362477615) (lf 53332555817045) (lf 3457383) (lf 4362477615))) (node (node (lf 11745239183) (lf 103916399665309) (lf 1941613) (lf 139654889193596)) (node (lf 12550643867) (lf 647239) (lf 1720444884832075838) (lf 12550643867)) (node (lf 3691372583) (lf 14430150867) (lf 3309887) (lf 3691372583)) (node (lf 3959873587) (lf 105181121517887267174711324) (lf 3441021) (lf 3959873587))) (node (node (lf 117110136283283) (lf 9298023808193998979228) (lf 1941713) (lf 117110136283283)) (node (lf 10403111055) (lf 1794253) (lf 3326211) (lf 10403111055)) (node (lf 1532077) (lf 1761367) (lf 3162443) (lf 1532077)) (node (lf 1499191) (lf 8265136760400524181660) (lf 138548129792016) (lf 1499191))))) (node (node (node (node (lf 1204357) (lf 1396149973036613654) (lf 53332690001999) (lf 116558433779736)) (node (lf 117108257235077) (lf 69823350956087) (lf 1007667) (lf 117108257235077)) (node (lf 855771900466610318) (lf 7315529805) (lf 3514795) (lf 855771900466610318)) (node (lf 4094042157) (lf 122610110882003) (lf 3342667) (lf 4094042157))) (node (node (lf 10134560903) (lf 106115288703129) (lf 14967070935) (lf 123157382692916)) (node (lf 10256632912558071889926) (lf 140200551866551) (lf 16577650871) (lf 10256632912558071889926)) (node (lf 53330676293649) (lf 7449862223) (lf 3375401) (lf 53330676293649)) (node (lf 7449485359) (lf 123709622493337) (lf 3211615) (lf 7449485359))) (node (node (lf 139273) (lf 68723839311925) (lf 123709890961569) (lf 123159530176596)) (node (lf 1261025489527685128) (lf 869299194305118368) (lf 1711436586065690716) (lf 1261025489527685128)) (node (lf 123705863905425) (lf 123709085573265) (lf 3473717) (lf 123705863905425)) (node (lf 12953460911) (lf 53332555767885) (lf 3342701) (lf 12953460911))) (node (node (lf 7674566190327676371080) (lf 139101174472885) (lf 1957999) (lf 7674566190327676371080)) (node (lf 86322065875085) (lf 5839052807) (lf 1148555360443678910) (lf 86322065875085)) (node (lf 3691372583) (lf 1531274456545771588) (lf 3522881) (lf 3691372583)) (node (lf 12282388627) (lf 139103053766813) (lf 3408255) (lf 12282388627)))) (node (node (node (lf 4630814725) (lf 7010591510958326464662) (lf 69825364418639) (lf 139648178307096)) (node (lf 117110136348821) (lf 11732417495893935570990) (lf 2056439) (lf 117110136348821)) (node (lf 999903581619536014) (lf 14832771277) (lf 3227927) (lf 999903581619536014)) (node (lf 11879686309) (lf 8191327264458147414166) (lf 3424597) (lf 11879686309))) (node (node (lf 13355835527) (lf 864792845495992472) (lf 17114587351) (lf 116560447045686)) (node (lf 14429659287) (lf 17114325175) (lf 2056315) (lf 14429659287)) (node (lf 12953329821) (lf 14966972615) (lf 3506473) (lf 12953329821)) (node (lf 16040468655) (lf 1794139) (lf 3440993) (lf 16040468655))) (node (node (lf 83572078723204) (lf 33538661785629) (lf 1013431976714698912) (lf 123159664394326)) (node (lf 6789122479188201341064) (lf 1613893) (lf 139105000063196) (lf 6789122479188201341064)) (node (lf 3020201989) (lf 15101206673) (lf 3408183) (lf 3020201989)) (node (lf 11879686289) (lf 53332555702301) (lf 3252619) (lf 11879686289))) (node (node (lf 10134659219) (lf 103915996946589) (lf 17114718415) (lf 10134659219)) (node (lf 6936696433977169445004) (lf 4765294601) (lf 3162371) (lf 6936696433977169445004)) (node (lf 3288653861) (lf 119311307530389) (lf 3342661) (lf 3288653861)) (node (lf 169328347856932) (lf 139103322218701) (lf 83572547584016) (lf 169328347856932)))) (node (node (node (lf 13221568645) (lf 9076653869361651826838) (lf 15101321435) (lf 117658213859356)) (node (lf 1237015) (lf 140200686117051) (lf 2056371) (lf 1237015)) (node (lf 35736342732825) (lf 13758931085) (lf 3424537) (lf 35736342732825)) (node (lf 11611185293) (lf 9076798001593970114710) (lf 3408215) (lf 11611185293))) (node (node (lf 1122313) (lf 9224227824150620029082) (lf 53332690051105) (lf 138550679928886)) (node (lf 118209782145171) (lf 11806208975238779502624) (lf 8523833403) (lf 118209782145171)) (node (lf 15100813465) (lf 8781650092566125265038) (lf 3244331) (lf 15100813465)) (node (lf 16040583343) (lf 16846151899) (lf 3359079) (lf 16040583343))) (node (node (lf 95118293082253) (lf 106115557187765) (lf 196819964149798) (lf 139653010145376)) (node (lf 7969822190145161576584) (lf 13691822212) (lf 2089087) (lf 7969822190145161576584)) (node (lf 11544076420) (lf 5704933395) (lf 3522871) (lf 11544076420)) (node (lf 3691421747) (lf 68725718491165) (lf 3375485) (lf 3691421747))) (node (node (lf 117108257235091) (lf 7084401006900703232156) (lf 1958125) (lf 117108257235091)) (node (lf 12819112087) (lf 180325276221448) (lf 3252619) (lf 12819112087)) (node (lf 483373) (lf 972894631594852500) (lf 3457353) (lf 483373)) (node (lf 828761849185206420) (lf 121510330736797) (lf 116557896908816) (lf 828761849185206420)))) (node (node (node (lf 13221798021) (lf 12416639157) (lf 140202833862863) (lf 139648446742556)) (node (lf 47830433718279) (lf 12953575599) (lf 2023639) (lf 47830433718279)) (node (lf 53330676293661) (lf 5436465223) (lf 3490077) (lf 53330676293661)) (node (lf 8707709976289488437388) (lf 15101272279) (lf 3539287) (lf 8707709976289488437388))) (node (node (lf 1677795333) (lf 68723839311931) (lf 12986944728738600452128) (lf 1572928)) (node (lf 118209782145159) (lf 1441187618913386528) (lf 17114816731) (lf 118209782145159)) (node (lf 88521223381137) (lf 6510223437) (lf 3178801) (lf 88521223381137)) (node (lf 4362477613) (lf 68725987057755) (lf 3506535) (lf 4362477613))) (node (node (lf 11745222791) (lf 139100906021045) (lf 200118431744044) (lf 11745222791)) (node (lf 14698127515) (lf 712775) (lf 1720444884831944766) (lf 14698127515)) (node (lf 385063) (lf 14698586323) (lf 3375425) (lf 385063)) (node (lf 3691405331) (lf 123709890978005) (lf 3506557) (lf 3691405331))) (node (node (lf 86321931657349) (lf 1564735) (lf 1941681) (lf 86321931657349)) (node (lf 12819062935) (lf 1794255) (lf 3350935) (lf 12819062935)) (node (lf 1532079) (lf 1540282755446358086) (lf 3195211) (lf 1532079)) (node (lf 34638307581975) (lf 9298154428528259072156) (lf 85772107743256) (lf 34638307581975))))) (node (node (node (node (lf 1204359) (lf 11437260579116744491030) (lf 69825498701911) (lf 117657945423896)) (node (lf 117110136316053) (lf 69823350956079) (lf 811091) (lf 117110136316053)) (node (lf 999887088542466190) (lf 6241755205) (lf 3547567) (lf 999887088542466190)) (node (lf 7315267629) (lf 122610110881943) (lf 3178833) (lf 7315267629))) (node (node (lf 11208302727) (lf 12953526453) (lf 17114587355) (lf 1474612)) (node (lf 10268893331) (lf 17114325179) (lf 2023609) (lf 10268893331)) (node (lf 10625756967207516209168) (lf 14027448519) (lf 3408169) (lf 10625756967207516209168)) (node (lf 7449600047) (lf 14564368537) (lf 3318163) (lf 7449600047))) (node (node (lf 204809) (lf 35738221912093) (lf 123709890896033) (lf 1736788)) (node (lf 153933775577096) (lf 869299194305052832) (lf 1711436586065690684) (lf 153933775577096)) (node (lf 123708011454617) (lf 15101206733) (lf 3506485) (lf 123708011454617)) (node (lf 11879702673) (lf 68725987057749) (lf 3211631) (lf 11879702673))) (node (node (lf 7674638256168252850316) (lf 106115557073053) (lf 8523735119) (lf 7674638256168252850316)) (node (lf 103914386186381) (lf 13826056326) (lf 1148555360443547838) (lf 103914386186381)) (node (lf 3691307015) (lf 186923151433810) (lf 3547567) (lf 3691307015)) (node (lf 1482805) (lf 123709890928845) (lf 3441023) (lf 1482805)))) (node (node (node (lf 9463472261) (lf 9076653869361651925158) (lf 12913153249393756520526) (lf 98966515908636)) (node (lf 117110136283269) (lf 11732696719620923932718) (lf 2023635) (lf 117110136283269)) (node (lf 999903581216882830) (lf 15906513101) (lf 3293463) (lf 999903581216882830)) (node (lf 12685025453) (lf 9076798002144061571222) (lf 3490133) (lf 12685025453))) (node (node (lf 11208417415) (lf 4228358203) (lf 17114587343) (lf 117659958689846)) (node (lf 100615582834823) (lf 17114325167) (lf 8523849851) (lf 100615582834823)) (node (lf 15100813469) (lf 16040714439) (lf 3522857) (lf 15100813469)) (node (lf 12819226791) (lf 6376104027) (lf 3490145) (lf 12819226791))) (node (node (lf 1155085) (lf 68723570810925) (lf 1013431976446263456) (lf 1753174)) (node (lf 7969714099905612644488) (lf 5704884293) (lf 139105000063164) (lf 7969714099905612644488)) (node (lf 3557072901) (lf 1728595) (lf 3424567) (lf 3557072901)) (node (lf 12953460881) (lf 68725987057693) (lf 3449251) (lf 12953460881))) (node (node (lf 7748434236364146507923) (lf 139100905971885) (lf 17114718383) (lf 7748434236364146507923)) (node (lf 8117288054694580748428) (lf 180325276237892) (lf 3187075) (lf 8117288054694580748428)) (node (lf 162730271342600) (lf 121510599237781) (lf 3375433) (lf 162730271342600)) (node (lf 169328817643556) (lf 123709890863261) (lf 85771570872336) (lf 169328817643556)))) (node (node (node (lf 11074117765) (lf 9076653868811560468630) (lf 123710025162959) (lf 123155772080156)) (node (lf 30238247673875) (lf 106115691372719) (lf 1728691) (lf 30238247673875)) (node (lf 53328528777241) (lf 15906611405) (lf 3473689) (lf 53328528777241)) (node (lf 15906218149) (lf 123709622509781) (lf 3424599) (lf 15906218149))) (node (node (lf 1677795335) (lf 1548349) (lf 53332689952801) (lf 139650191573046)) (node (lf 12282159239) (lf 1441187619047702576) (lf 17114833147) (lf 12282159239)) (node (lf 12953329809) (lf 1712209) (lf 3260715) (lf 12953329809)) (node (lf 8781505959783715618958) (lf 9224371956933029675162) (lf 3408231) (lf 8781505959783715618958))) (node (node (lf 112710479126669) (lf 106115557187741) (lf 196819158614054) (lf 2064508)) (node (lf 7969822190145161560200) (lf 1630279) (lf 69826438225983) (lf 7969822190145161560200)) (node (lf 12080947332) (lf 6107619411) (lf 3211583) (lf 12080947332)) (node (lf 3959857203) (lf 105180088500219139439820828) (lf 3391869) (lf 3959857203))) (node (node (lf 99516339626131) (lf 9298023808194401697948) (lf 16040960177) (lf 99516339626131)) (node (lf 14966595735) (lf 181425459019852) (lf 3293443) (lf 14966595735)) (node (lf 163831125229612) (lf 990909030104334484) (lf 3490121) (lf 163831125229612)) (node (lf 846776247694688404) (lf 139103053717661) (lf 123154966773776) (lf 846776247694688404)))) (node (node (node (lf 4764803079) (lf 106115288719513) (lf 15101321423) (lf 100067638165556)) (node (lf 47832447000599) (lf 140200686117039) (lf 2023607) (lf 47832447000599)) (node (lf 35736342700049) (lf 6376005711) (lf 3244321) (lf 35736342700049)) (node (lf 1433647) (lf 123709622509721) (lf 3178845) (lf 1433647))) (node (node (lf 73733) (lf 68723570860085) (lf 1585320401457348640) (lf 138551351017536)) (node (lf 1253401) (lf 106115691421873) (lf 17114816699) (lf 1253401)) (node (lf 106113677893785) (lf 6510223377) (lf 3375413) (lf 106113677893785)) (node (lf 4362477585) (lf 53332555816989) (lf 3539303) (lf 4362477585))) (node (node (lf 13892706439) (lf 139100906021021) (lf 16980484301) (lf 13892706439)) (node (lf 981886983818403986) (lf 5839052807) (lf 1720444884026638398) (lf 981886983818403986)) (node (lf 3691307015) (lf 14295916691) (lf 3408193) (lf 3691307015)) (node (lf 12282405043) (lf 139103322218715) (lf 3539325) (lf 12282405043))) (node (node (lf 99516339658901) (lf 35738356244535) (lf 130857723101360) (lf 99516339658901)) (node (lf 14966546583) (lf 14631420108) (lf 3416479) (lf 14966546583)) (node (lf 12483674284) (lf 1540282755446358038) (lf 3244363) (lf 12483674284)) (node (lf 1396149973036711974) (lf 1826911) (lf 98966247473176) (lf 1396149973036711974))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdf232ec2dd06f9 0x85232fc2e3080a 0x16b2106c20d0922 0x84210ac5150b9e) (w 0x12bc26e466183be 0x19961a8837e8cc7 0xa5614a829f02fd 0xe0a333c48309b9)) (q (w 0x31428885090b26 0x19ae0ea81ea8cd3 0x19b625084290715 0x80a337c5e30b25) (w 0x16ec2a984570912 0x16642cd85030a0a 0x140e16e81610706 0x1444338c5e30a95))) (q (q (w 0x75406082010ce7 0x19de2ec85d68ceb 0x56c0ff46798b56 0x14d40bb828b0cf7) (w 0x19f600084f309ea 0x19fe247849309c5 0x1a061b9801b05a9 0x14421aec35d06e2)) (q (w 0x1a161bf86838cde 0x1a1e20f841505fd 0x1332344c48b06fd 0xd441b3468b896e) (w 0x1a3e250838e8d1b 0x178c2f04691815a 0xe3424783928d27 0xe4e12181ea871b)))) (q (q (q (w 0x4d406a46958916 0xa4c14e817e8d2f 0x1a6625b84d0853b 0x1a6e2c985e30b11) (w 0x15f234ec5d90abd 0x99434c469f8ba6 0x1a8e2f185a88d43 0x150a352c4410bc2)) (q (w 0x172c2cc46a78b9e 0xab410846a98b76 0x17642c546ab8946 0x164e35185928d5b) (w 0x142429f46a386fa 0x16be2d885ae8d5f 0x1a742a046b18ac6 0x163235ac2b50d67))) (q (q (w 0x106c1c746b78b9e 0x1aee25b84ce8d73 0x157235ec28509b9 0x142c05246bf8bc6) (w 0x1b0e338855c8d83 0x1b1630780870c25 0x41a363c49103e5 0x152c0ff46c98252)) (q (w 0x1b360ea81ec8d97 0x147227cc4f90a1d 0x169c2c1450f8a0a 0x14760bb82f70a72) (w 0x12aa367c49d0955 0x78c0f946d1893e 0x1342369c07b03c7 0x13f429d46d584ca))))) (q (q (q (q (w 0xd6c1b9453b82ee 0x1b66333837c8daf 0x5fa36dc27109a1 0x10b434846dd8976) (w 0x14362e6850c8d23 0x1b1403f80810c45 0x1b161fb83728c47 0x150236fc18d02fd)) (q (w 0x117c26946e18bb2 0x151a372c3f90dc7 0x7b4373c58f0b62 0x7ca375c3690dd3) (w 0xa940bf46ed84e2 0x1afe35f85e0854b 0x163a377c6b30579 0x106c1c646f18b62))) (q (q (w 0x16d62f185b48de7 0x178e24784970425 0x5da37ac3ed0891 0x126c25545398a72) (w 0x1bb60ef86ec8def 0x1be609f826b0595 0x80a361c6c30571 0x176a2a5c5090a96)) (q (w 0x1bee0f586a78d4e 0x132237ec6a70991 0x87430046ff879e 0x8a430f46018bfe) (w 0x7fa300c6010446 0x1b0c0ff4701850a 0x1a742eb46c3850a 0x1582381c2b90d3b)))) (q (q (q (w 0x7a2294c5290b9e 0x47436147058dfa 0x122c0f547078486 0x179c2cd86d88e13) (w 0x153c2a985010a0a 0x1b66142840703fe 0x179c2cbc5cf0b2d 0x122c35e870b86fa)) (q (w 0x1b6620386d9090a 0x16b42b9c5cf0ae5 0x1c3e220870d85e6 0x153a388c4b709c5) (w 0x7fc2a7c5e70b9e 0x1734279471389ba 0x1c5e00085350e2b 0x1c6612e826f02fd))) (q (q (w 0xbdc00087150afd 0x13fc2eb84c88e2b 0x19e633c84c88e37 0x7540f4471d8886) (w 0x1c860ef81f48e3f 0x15c2391c40706f9 0xeda392c58b0bb2 0x7fa1dbc0dd07ca)) (q (w 0x9cc0bf43e583aa 0x8cc158425f84be 0x13ea158c10d020e 0x64c0bf44fb89fa) (w 0x19840fa81f30546 0x19bc2ea44fd83be 0x1ca62d8859a8e4f 0x1dc0f1472b8aa6)))))) (q (q (q (q (q (w 0x1cb614283e483c7 0x1322397c3c906cd 0x1ac415c4731895e 0x1a8c21f4733887e) (w 0x1c0e38184c88d47 0x1ace0f586b30571 0x10fa33cc679087d 0x12fc0bf47358b26)) (q (w 0x1a7634e84c6897f 0xe0c39bc72b0405 0x15da39cc09f03aa 0x5c4179852d0b62) (w 0x146e283851a8a5b 0x1cee2ef8577818e 0xb2c16482670539 0x1adc2ed473d825a))) (q (q (w 0x132424183668d6f 0x140428285db0b1e 0x2282c5430a8e 0x1b2a279c4f509e6) (w 0x16341b344f58a12 0x7ac2ed848b0a02 0x31a280c5050992 0x1a6c39145098a26)) (q (w 0x8422a1c35106ce 0x11c178458d8532 0x140612285008b1f 0x14ba365c1df03e1) (w 0x141c2aa452f8a0e 0x141e28385488aab 0x13122a4c71702ed 0x874390445b88b6)))) (q (q (q (w 0x121428281ea8e2f 0x5da280c501048a 0x12240ff45058a6a 0x1c8635b83668a6b) (w 0x5fa2bfc57f05ed 0x96c0bf473f84aa 0x1764289425b84da 0x640f9426d8a82)) (q (w 0x1d060c981f28bb3 0x145c2bac5cb0ae9 0x1c9639283688e87 0x3ca35ec4850d79) (w 0x162c1b540f380a2 0x874365474589fe 0x31c10a84428e8f 0x1d2e10e86608e93))) (q (q (w 0x1c043a6c48509b9 0x1d4633980c48e9f 0x23a9c6ad0a25 0xd9a276c4ef09da) (w 0x14aa277c4ff0b16 0x162e28b852b8b96 0x10fa3aac6830701 0x1cdc1c04757822e)) (q (w 0xd9c3a980c08e6f 0x1d6e04d80c48eb3 0x158428ac5cf0a29 0x101c39a87228ebb) (w 0x1d7e25b84e48e6b 0x80a3b0c03d018d 0x11c062476383aa 0x12bc14287028ecb))))) (q (q (q (q (w 0x7ac24284c88ecf 0x13fc2a085d70ed3 0x15063a180c489ff 0x16ca037c0d900dd) (w 0x151c3b445d78aee 0xf242a147438bba 0x1dae1ad838e8ed3 0x169617b869f0b49)) (q (w 0xe0234fc1bf0579 0x1cfa103c2070e56 0x64c13c472b84c2 0x9dc0bd827a8327) (w 0x1a3435b84c884ef 0x138213dc25107a6 0x114a270c4530902 0x1caa35bc381090e))) (q (q (w 0x1cfe16482c50386 0x1b3a3b6c3d30d19 0x6340f8476f873a 0x6360c884cf092a) (w 0xb223b8c1c50591 0x16c0344773839e 0x1dde1e983668eeb 0x1d1a3bcc3a30955)) (q (w 0xe2a2ecc1df0bb2 0xd9a3bdc3610822 0x5fa3bec6650d36 0x139a3bfc25704ce) (w 0x72c0bf47818842 0x1e160e582ca8f07 0x1c861e987210991 0x7c23c3c6a90701)))) (q (q (q (w 0x1e260bd81e102aa 0x1e2e23384690a39 0xba23c6c48708ad 0x6bc0b5478f873a) (w 0x178e24b85e30422 0xe021d9c3b301bd 0xd4416e868d0d36 0x35c00981f48d37)) (q (w 0x16f422b47918106 0x166e2cd84890b62 0x81a2dec1c50e55 0x1e12103c3810b36) (w 0x1abc2f0459b84c2 0xb2c0e5829c8bc3 0x172c2dd46af858a 0x172e1a1844e8b77))) (q (q (w 0x113a3c2c41b089d 0x11423c9c343082e 0x8c40c9479587de 0xb220c9c1f503e6) (w 0x984395829d0352 0xb2c0e4829c8f2f 0x16c0db4799858a 0x1cac3cb829d0386)) (q (w 0x7ca3cbc79904c2 0xa5c3c1479b892a 0x1e0e16282cb0522 0x8d23cec29102fd) (w 0xe5c3b5423581b6 0x4400981f88ed7 0x1b7e0d586de8f3f 0xb2c0f981f903c2))))))) (q (q (q (q (q (q (w 0x1e8e04383748f43 0x23d2c2950ee1 0x10641c644fb89f6 0xb2414b872a8f4f) (w 0xaac15247a98596 0x9e60be8278854b 0xaac27281b1041d 0x84a3d5c4a3096e)) (q (w 0x6be0ef8661035e 0x1a3a330c74103e9 0x1c94178468f8832 0x15962b385648e4b) (w 0x1aa2b3c1a90419 0x6bc27e4741869a 0x77c3d5871889fb 0x1eb625f84e48f57))) (q (q (w 0xae013802b00c5 0x1ebe09d829d0591 0x1ec600380030125 0x16e23d9c02f041d) (w 0xfa41b945b98b9e 0x5fc14b87708b9f 0x12fa3b8c26904b2 0xffc22547b5835a)) (q (w 0x9a412c817e8f6f 0x1ee40d6875e8f73 0xa5c2b382c8835b 0x159e1a8877c852f) (w 0x35c00ac01506e9 0x136a3bec48f010a 0x11bc25f47bb895e 0x1aaa3dec4eb09ce)))) (q (q (q (w 0x1e0a3dfc1df0156 0x139a3d4c7a90b7a 0x1f0625f817f054e 0x1e8613287a10589) (w 0x13a6274848d09d5 0x65600b819502a9 0x1efa275c49f0e95 0x8742ec474b8436)) (q (w 0x636137818c8bb3 0x178a3ccc1370f31 0x4dc3cb45e3891e 0x13de27b80008f2f) (w 0x5da000c4f10001 0x14cc0bb44f18a62 0x5de29b81768a63 0xbda299c57b05ed))) (q (q (w 0x160417b45378afa 0x15f62c182f68af7 0x146217bc58505ed 0x174427845198b62) (w 0x14ce2e8853289e3 0x14c2000c5d30001 0x174c29b45318ba6 0x148e2e685228a6f)) (q (w 0x5da2b5c5cd0ad5 0x17242bd41778b92 0x13de2d384f68af7 0xd722bec5a70af9) (w 0xafc0d642fb85f6 0x90c122861a835b 0x7640eb8548857f 0xd760f781eb029e))))) (q (q (q (q (w 0x7d4330801302a9 0x160e2aa82008b03 0xe0c1ac82df09e5 0xd0c224458586fe) (w 0x16c60c787b48b4f 0x1ee40d6829f0591 0xa7e37781e8835b 0xb140e181c90f39)) (q (w 0x6b416245c98596 0x6ac0d98062835b 0x174600c81f08b9b 0x5fc2e9c78903c2) (w 0xb2c162818d0356 0xd4c38a418d8f42 0x1d4c1b546ef86aa 0x1e761e48789818e))) (q (q (w 0x134c26881910db9 0x12741cc84aa8323 0x5740b185488dbb 0x1ed625b84e68a93) (w 0x5520c6c2650319 0x7c40f98019032e 0x6626984d1092a 0x174e0f085d303e5)) (q (w 0x70e0e481c302fd 0x8d20e4c09709e5 0xd841db41e183c2 0x17e211ac4b9084a) (w 0x25c06043b7826e 0xec01b84fa8f7f 0x8023dfc7bf018e 0x1f1604b87c383ba)))) (q (q (q (w 0x77c10c80bb0b19 0x100c21f458d894a 0x1f2625087b48f8f 0x1ab4349866706cd) (w 0x16ae21f85ab0b52 0x31a3e5c4bb09a1 0xefc3e347cd8a2a 0x1f3e00e82d48f8f)) (q (w 0x115a3e8c08f0011 0x57c10147d382c2 0x16362c686328fab 0x15620e4c09b0391) (w 0x5de117828f02ee 0x136a147c4b30991 0x14f22acc1a3034a 0x161a0e0c1c109e2))) (q (q (w 0x8640f9453d8a66 0xab43da458783be 0xb0c13087bc8faf 0x115a3ecc2190536) (w 0x61426547db8912 0x1f7611e828e830b 0x115a3efc42d0c81 0xc9422940238046)) (q (w 0x11c06343238646 0x1f8e13285868fc3 0x15fa010c0210045 0x125426840238672) (w 0x12d426e41f783ee 0x11c17947e58502 0x110419084d88fcf 0xa0415c47e98812)))))) (q (q (q (q (q (w 0x1fb619c82f28fd7 0x5523f7c01d0011 0xdc3ad47f188c2 0x6160c381848eb7) (w 0x1fce28b852b02e1 0x1c423fac4810fd1 0x118435d47f788da 0xb1a3fdc26f0ff3)) (q (w 0xa8409687bd0396 0x15f42e1845c8ffb 0x1fae11e87ea8b87 0x1ffe0dd81bd0a71) (w 0xa6c3ec81cb0f79 0x1f342b047d98946 0x1372400c2bd0f9b 0x1f82401c55d0d26))) (q (q (w 0x13223f0c5b30a36 0x1f8421f473b8e76 0xaec29481708fc3 0x201e0ad8283100b) (w 0x115a386c70d0885 0x1f3415c480982c6 0x200e40182b88f9b 0x14722ebc5d70881)) (q (w 0x146c3df47e58fca 0x6ec3f282f70bd6 0x1a4c26f47bf837a 0xaec35f84de8fcb) (w 0x1a4c35e820089bf 0xa543de46bd8ce2 0x71414a87ac9017 0x2342c347ad8396)))) (q (q (q (w 0x5840b7480d84c6 0x8163a88204901f 0x16ac11b827d0585 0xb522d5c4af0cf2) (w 0x1d461b983750622 0x1f02002c00500f6 0x1fec3e48711036a 0x1b2c2ec81549023)) (q (w 0x8dc3a346cb843a 0x15840b782b90292 0x31c28b85150a56 0x84c0ac84eb04fa) (w 0x5ba409c1df043a 0x1184267458b8b16 0x204a40ac17f0e32 0xbc2409c49d0176))) (q (q (w 0x23c2ba8375059a 0xb5c06280090a2e 0xe3c1c580950172 0x12741ad8399000a) (w 0x11c4098632902f 0x206625786789027 0x16fa409c8130c79 0xabc3de481b8aaa)) (q (w 0xf3c1258702903b 0x1a7634e82b88e07 0x207e20484030af9 0x15fa403c1bb100d) (w 0x191a410c4090806 0x149240bc047102e 0x14a415a482389ea 0x162c06242b582e2))))) (q (q (q (q (w 0x148c0e481510b17 0x148c16887888a47 0x195c0c083c70a0a 0x9fc32c87c90f7a) (w 0x1f2624e827d050a 0x5440ed882302dd 0x13b40e485210a0a 0x19620a8c09b012e)) (q (w 0xce421988110f7e 0xf1c1e282f50cae 0x145c3c485750776 0x6f40a882d10ec2) (w 0x201c3e48205100a 0x16a20a8c49d03ce 0x5840a844ed8fca 0x204c02388170c7a))) (q (q (w 0x19c4349874e82a3 0xd6c1cc83728a43 0x148428880c68e9f 0x1efe21686588a43) (w 0x148432c47c9850a 0x5841ff87c9085a 0x1ac6358843e8a43 0x1f26212842b05fd)) (q (w 0x204c0a885210c79 0x6d43954151808e 0x4dc3cc87970e7e 0x72c15082c28a43) (w 0x5fa130c80b04c2 0x196239fc1cb038a 0x98624e822704c2 0x148c2d688210879)))) (q (q (q (w 0x31c16882cf0a2a 0x18640c083c90f3a 0xedc096829d067e 0x1cfc0b082c30596) (w 0x11c0f385d30c8e 0xf1c257873a8303 0x8dc13286470cae 0x11c2c682610302)) (q (w 0x9860a882270dba 0x982291c7fb0529 0x3ac049458d8f7e 0x161c230800709a6) (w 0x5ac1da84c10bb2 0x1264148872b02fe 0x13ac0d782130f52 0x1b7405f863303be))) (q (q (w 0x12742558387070a 0x16aa075c4d5044e 0x191c32b873f078e 0x3ac0c0826504aa) (w 0x1b7413083ff0b1a 0x18f2075c151044e 0x98c30c41518246 0x89c08b81110d5e)) (q (w 0x1f42075c0eb02a2 0xa1435e415180f6 0x9562e881f28303 0x1a2a130c4af09b1) (w 0x19a131c45f07e6 0x1392148c1c700b6 0x193a1c2c46f055e 0x1eac36540eb81d6)))))))) (q (q (q (q (q (q (q (w 0x96c0f94387843a 0x65c3a343b5811a 0x12dc3d58387099e 0x7c2260c21d070f) (w 0x124426782550fe2 0xb5c1c541f1891a 0x161e18982d489ab 0x19ea191c3230881)) (q (w 0xc74229458d8506 0xc8e19183218642 0x3e034800f00cd 0x131a033c4230715) (w 0xcbc17345ab848a 0x12741d084aa865f 0x174604a820c8b5b 0x1b4233dc4a30ebd))) (q (q (w 0x128c0d6468b8752 0x1dc43c141ad8536 0x11ee23d84cc8d7b 0x138a39dc3a90955) (w 0xea437b4771865e 0xb2c23e84ce8f07 0x1e7616e870e8f2f 0x1eae109802701a5)) (q (w 0x164e21f859306fd 0x1ee416184770d75 0x179223bc75f08de 0x94433184af0e36) (w 0x12c06b45e5879e 0xe3c19682e68e37 0x3523e8c3910f7f 0x1f9602481310152)))) (q (q (q (w 0x1fc62cd82950589 0x5522c9c3b90b25 0x9406b401d803a 0x1e3432e40d781a2) (w 0x138e23a84e28f1b 0x16ec264848108ad 0x19742ca85990cee 0x201e16e83c706a2)) (q (w 0x204603e804b0199 0x204e02d81a900c5 0x13aa40bc35b0721 0x1ece0ef849f0f66) (w 0x5aa411c2dd0705 0x70c39e4825805e 0x27427d425784ae 0xbdc2c288278132))) (q (q (w 0x1aa422b45858afe 0x95e12b87989053 0x1ed22b8c7450ae1 0x198400e47458936) (w 0x1b5e1cb86d69057 0x1ade33785b50d6d 0x134a416c1a902d5 0x2f440b482f87d2)) (q (w 0x3dc07f80ee9063 0x9240c282bc81ff 0x20ce04f8380830b 0x6e1b8801b06e5) (w 0x20d62a885bb08ad 0x1cd61e4811d0e69 0x13a241bc6e703d5 0xd34226483988de))))) (q (q (q (q (w 0xd6c1cd86909077 0x11b420e84e88737 0x20f613584d28d23 0x20fe236842f09d1) (w 0xe122c1c5830b39 0xcb41c84841896e 0xe641c7432d871e 0xe7435c4843893a)) (q (w 0x211611381f28d73 0xdd2423c22b0b59 0x12aa424c3730622 0x4e4227484b8456) (w 0xe2c018838e909b 0x12741ad8399109f 0x214e017839090a3 0x112a42ac34708a1))) (q (q (w 0x117c16a4857825e 0x16fc2aa870090b3 0x1b660b086d88e03 0x7aa42dc0810d89) (w 0x124c427485d84a2 0xd7c1b9485f891a 0xdc424984cc86e7 0x2132187c30b061e)) (q (w 0xd84427484d8842 0x218e040874e90c3 0x2102035c05700d5 0x47415c48658942) (w 0x21a6173838a90cf 0xe3a435c27d042d 0x2bc3d5486d86c2 0x1eae2528216815f)))) (q (q (q (w 0x12aa10fc21f0d79 0x125c108486f874e 0x21ce1f4837090e3 0x1f5a43ac08703e9) (w 0x88c43747d78946 0x10743fb4877893e 0x21e612282b88fef 0x12fc12d82a703c1)) (q (w 0xebc17b41e182fe 0xa2c28e44bf8612 0x2340fa487b8512 0x37a43ec1df043a) (w 0xa9433d42338466 0x21fe118817e8cf7 0x220626884cd0336 0x19e250836100cd))) (q (q (w 0xdd2083c233020d 0x1d624783a700ea 0x8ce25782510dfd 0x1f5237fc24f0991) (w 0x220e29c84f70146 0x22161e7824b0cf1 0x1a2a3c3c78708ad 0x1040634887843a)) (q (w 0x222e22f86ba9113 0x7d22d6c2290b59 0x153c26d488d892e 0x223e1ce86f68a9f) (w 0x2246257840709b1 0x31a449c3c70d19 0x1e9439548958226 0x1a2a395c7f10b36)))))) (q (q (q (q (q (w 0xb7439c468b8446 0x11bc3dc4739880e 0xca619484508f4b 0x1c8a1edc30307b5) (w 0x120e3f4831d0906 0x113a3f4c34d0f09 0x173a0a2c145069a 0x1b922e7c35b072e)) (q (w 0x8743d947f184d6 0x210e1ad88428f67 0x1ae2187c30d061d 0x126c27346b9893a) (w 0x20c62528830912f 0x1ea217dc3e105f5 0x47438147a98432 0x161af80048e07))) (q (q (w 0x22661dd83c505ed 0x124c0cb801d06ed 0x9c436d81f709a6 0x197200ec3f7011a) (w 0x16241b341978cde 0x7ba0fbc351032e 0xee411b83670dce 0x80a1bbc4cd099e)) (q (w 0x27c28146db82c2 0x226e10e86d08a07 0x12443d1882b10e9 0x8a404384ab091e) (w 0x1a0c419482b874e 0x27c02382dd0186 0xd6404c8380913b 0x14d422a489f85ba)))) (q (q (q (w 0x114e16e84528a6b 0x134a450c09f0185 0xbfa137c46104de 0x1ef2451c3df07da) (w 0x1c44237819b1102 0x133422f82ff0826 0x12dc3fb88a30d32 0x10641cf81448337)) (q (w 0x104e04c837e828b 0x80a452c2dd0701 0x1c6a0eec0a103ba 0xca4225471b8106) (w 0xd1c1f7844c8653 0x22a61cb8872914f 0x21fa3c0c2a10f01 0x3bc07881b30332))) (q (q (w 0x7aa078c1090d92 0xd1417f410983ae 0xc0c21f41998692 0x15ec2d041b38882) (w 0xccc17f434587b6 0xc5c405875f0762 0x148c13286bb0d42 0x153c1f243178ff6)) (q (w 0x5960b284690516 0x1332199c7a50ebd 0x86c0d74349892a 0x14cc2cf83d687b7) (w 0x600086c087af 0x9d60bc817d04e9 0x148e20284010afd 0x8022a7c2cf0e29))))) (q (q (q (q (w 0xf922bdc1d5013e 0x146c061459f82c2 0x21441ad88688b43 0x209410846a1893a) (w 0x1aa432e46c1841e 0x101c1e381f68d53 0x1d7e02380c283ef 0xac6018802d0561)) (q (w 0x6a3d2c35b1151 0x14ea3fdc3e906b6 0x1972405c2390482 0x199e33786930cce) (w 0xf1c28048258aba 0x2086279882090d3 0x1e3243fc4690a09 0x1f6c0ff478d85ba))) (q (q (w 0x1554454c5b50fb7 0x214e01988529157 0x1e3633785b50f19 0x1e2a019c03305cd) (w 0x121c22948ad877a 0x179c2cb85b90cba 0xd922cbc4071122 0x1ac415e489186a2)) (q (w 0xaf429481728d63 0x22be01682e68a53 0x7fa458c1c90a09 0x119c26c41db83b6) (w 0x102c1be41ff8812 0x1702459c2dd06ae 0x152422b44f189e2 0x170627b87fe8a93)))) (q (q (q (w 0x13da1a0c53d0681 0x13ca29ec0c70076 0x131a0afc50502be 0x21e2259c4b3047e) (w 0xf3c3ab48798246 0xa1c14085388eaf 0x22de2408454916b 0x13ca45cc1610f19)) (q (w 0x5b41f248bb8146 0x794037416d856e 0xdc04e80c280df 0x22f621087d683cb) (w 0x209c27d82e50701 0x20ee210883a917f 0x1362460c2650031 0xbb406148c3895a))) (q (q (w 0x36c08242ed8702 0xd44176836881b7 0x1ff413387bc85db 0x1fc10d86ec84cf) (w 0x15fc28680a48ddb 0xb4416c87148a1b 0x52c12081ee8e2b 0x5ce0c381728ffb)) (q (w 0x19f210fc21f0c65 0x137233ec1d50296 0x1962117c4b5045e 0x22f63198653117a) (w 0x23161e883c10afd 0x231e32983f10c31 0x87e31e821f0c15 0x1c5616782df0e29))))))) (q (q (q (q (q (q (w 0x2326251829b0f69 0x9360a5824d03dd 0x5842cf84d708b1 0x128c14d84e689af) (w 0x23360b084589197 0x18a430f88c90c41 0x1f0e05087c28c43 0x18220c5c18b08b9)) (q (w 0x185a464c1330276 0x14e2467c13f028e 0xabc41c48d18506 0x17c083810c91a7) (w 0x7c1c0405f8152 0x8e41208538803f 0x235608f85ee820f 0x235e09481350c2d))) (q (q (w 0x5fa46cc0950d55 0xbfa46dc2a90546 0x3c246ec427085e 0x22400440f181b2) (w 0x23862fe88df80ee 0x1b52471c3c90c39 0x3c236ac2650f36 0xb442a740f1814e)) (q (w 0x2cc05b80088a9f 0x11361a1844c8f37 0xb12472c559056d 0x1cfc16348e78f72) (w 0x23ae059800891d3 0x1c86257824b0e41 0x23b60f987190325 0x1132477c8291065)))) (q (q (q (w 0x1ca4176444d883e 0x15342a986ad0a32 0x29e053800891e3 0x7e603f825b03f1) (w 0x1d622d0c5a10b39 0xa8444b48f3878e 0x23ca47bc3ff11eb 0x23ce091809f06a2)) (q (w 0x1d1438881b51101 0x23e624d81b5896e 0x215a47dc57505e5 0x20743e0485787e2) (w 0x1fe612f87f8903b 0x1ca42dd85e909c1 0x1034233837d0b32 0x118414e44e185c6))) (q (q (w 0x183c1e4875891fb 0x239614388e491ff 0xbb2480c40d0a9d 0x151c33785190de2) (w 0x240e33582ed8a7e 0xe4a053c0a9014d 0x1b9e0ea872f0dce 0x20da22ec4f108b9)) (q (w 0x19aa278c77704a2 0x27c4814837846e 0x15de2bb85909207 0x30a2c1c5830cc9) (w 0x2742898595003e 0x59c1728736803f 0x2416230817e82cf 0x1d62468c27f11a1))))) (q (q (q (q (w 0x15323acc3c9022e 0xea422744ef89de 0x13443c588c2920f 0x19ac36682370312) (w 0x167439485070bd2 0xa241dc83bb078a 0x101c2c1856706fe 0x20da0c4c1d506a2)) (q (w 0xee42ce84d10a0e 0xdfe1a8856706fe 0x19d42bd843509dd 0xdfc1ff84e704fa) (w 0xdfe1a884b70936 0x59a277c14f0cf9 0x13bc0f641678146 0x167c0ee81670512))) (q (q (w 0x16742aa850702c2 0xb740ea83510e46 0x16d426b837c8af7 0x64226bc6710cde) (w 0xee416582c50356 0x16240f58367046e 0x15ec46484d70a7e 0x6460ea835105ba)) (q (w 0x182a165c6e906cd 0x64631e81910456 0x1da430c813f043d 0x4fe0c8860b05ba) (w 0x4fc319868b0ca5 0x4fe31e81910c16 0x1be20c8c4790f59 0xec4271421f88fa)))) (q (q (q (w 0x1aec445869907f6 0xa5423b44e3896e 0x1aec10f84e28af7 0x15ea10fc22b0e76) (w 0xd8c10f82690456 0x126c32c421f8cb2 0x4fe09f860b043e 0x126c236842f0e21)) (q (w 0x4fe09f863c843f 0x1b1c25584450755 0x89c13287a10daa 0x4cc0c644e38bfe) (w 0x189a2bdc22b0c4e 0x15ec271458384ca 0x62271c37b06c6 0x1116132818d088a))) (q (q (w 0x89c1bd84ab0756 0x17fc113826503e2 0x32c0c686268af7 0x189a065c22b1096) (w 0x160c065822b03e2 0x4fc1b184e30af6 0xffc35488cc8197 0x12dc27287b508ca)) (q (w 0x32c31e413f85ba 0x62604f81888197 0x18ca271c1211111 0x18620c4c0cb0312) (w 0x12aa12bc5f904ae 0x15ee11084e58756 0x2fc1bd83630312 0x13920c4c4310196)))))) (q (q (q (q (q (w 0x140c30f44e5844e 0x2fc1bd836309ca 0x84a281c4070862 0x140a2c1c16b00da) (w 0xd8c21881890af6 0x62606580bf06f6 0x1b6a281c5a10cc9 0x199604f81d511e2)) (q (w 0x18ca33ac5a11149 0x102c2a7467d8cca 0x9640e146a9881a 0xa6409b85c90592) (w 0xeac09d86bc8b93 0x12ac05f837b06c6 0x239a363c67d0442 0x25414c813b052e))) (q (q (w 0x139431242978cea 0x111622284aa8dab 0x187a36dc0470ce9 0x89c22246e9913a) (w 0xd8c36a86e9088b 0x1b1c05f835106f6 0xd4402382968d8f 0x624363857b0442)) (q (w 0x32c05f837b06c6 0x89c13281f08313 0x62424f867c852f 0xa5c374467d8196) (w 0x624065849f06a2 0xdfc32c41898cfa 0x1d6430e437f813e 0xdfc2bd86328cfb)))) (q (q (q (w 0x62405f837b06c6 0x5da1bfc0cb0862 0x240c366815b0296 0x23c417682030402) (w 0xd720bbc09f03aa 0x4b433e4201849a 0x6363148227031a 0xee4126c8f70acd)) (q (w 0x932176c4b70d32 0x9ac132860f0792 0xd440c684b705da 0x32c04f837f0312) (w 0xec409683fa831b 0x222c34c8221035a 0x1394314861f0c42 0x10c405f837b06c6))) (q (q (w 0x6c42e888fe835b 0x1ee415282210cf6 0x183c314861f022e 0x6b4134826b04ca) (w 0x624065818d06a2 0xa5c314418d86fe 0x126c24f863702ee 0x6360c480cb031a)) (q (w 0x22f4065818902ed 0x18a20bbc18d0312 0x18920d6c655088a 0x6b418b84b70f02) (w 0x5de0bb818d0312 0x126c24f889d0c6d 0x624065835102ee 0x118414a40cb8c7a))))) (q (q (q (q (w 0x62625c84d082ef 0x63626788fd0585 0x23a20bbc1770d75 0x9b40f741ad853a) (w 0x9360e387748363 0x97c139846f0cf5 0xae435f874c84e7 0x19ea161c2850d86)) (q (w 0x45430b42ed88ea 0x77413f8882862f 0x53c2aa859f0b1a 0xd9c16585910296) (w 0x7760b081d506a2 0x152213fc46105d9 0x1224165c1d903ae 0x162428385b503d6))) (q (q (w 0x52c0a7868d0b22 0x1aec1bb83b9046e 0xb7425b827f099a 0x1e2a13fc3510cb2) (w 0xbb626e84d90502 0x120425a878b08a5 0x16ec2f487fd05da 0x1ca41e283bb0a0e)) (q (w 0x19742a1859d0b32 0xbb6203835105ba 0x9fe31380cb04fe 0x97c26883b903b9) (w 0x126c3738619070a 0xd4432c8633096e 0xb7436c41dd8196 0x77417680ca86ef)))) (q (q (q (w 0x15da0eec27f0c4e 0xee4463868d022a 0x5a43c7427f8196 0xcd423e8449036e) (w 0xd0c20f847100c2 0x117c17f817f11b6 0x134c25c84bb08c2 0x182c023827f09a2)) (q (w 0x97a030c6530d16 0x4541ae8619033e 0x141c00f80c70ffa 0x8dc2c886ad0a36) (w 0xdf404e8900803f 0x76438a83510702 0x1444370866f03d6 0x4541e180c70a26))) (q (q (w 0x11442548210836f 0xbfc22f83470692 0x209c2d183d9075a 0xaa42268675012a) (w 0x6dc30c825f025e 0xd9c1b4830705a2 0x182c023827f003e 0x194c0cd868b0cb2)) (q (w 0xd4424f8061046e 0x66a00fc0cb0986 0x231c3db40618936 0x14fc394839306fa) (w 0xb742cf84d70aa6 0x196414281d506a2 0x4d4065865300c2 0x194c332860b0752))))))))) (q (q (q (q (q (q (q (q (w 0x7e0ee801f0c66 0x18602382dd0e49 0x12aa00fc01f0c4d 0x6de24f819b8446) (w 0x77611180ab01a9 0x31213fc8dd0fad 0x11c2eb4037806e 0x75c28e42ed8246)) (q (w 0x11c08a8800860f 0x7a60a581e8866b 0x1fea079c07d01e5 0x4e441d437f872e) (w 0xe161cc86a08703 0x99a02fc00700bd 0xc4c34042678542 0xe8c247839386e2))) (q (q (w 0x1de424683e9099a 0x17e17e805e875b 0x2282078c07101e1 0x130432c43b1808e) (w 0xa9c40a43c3803e 0xd4409f84b7055e 0xf0c32c86330936 0xfc400c413f803e)) (q (w 0x1c2c1427184e2 0x7cc365809302f2 0x77c24f821d0bb2 0x4640df82b48127) (w 0x31c0cb8510854f 0x65e1a884070246 0xeac0cb889b0c61 0x2fc065837b06c6)))) (q (q (q (w 0x2540d78718832f 0x127c13880930cea 0x2fc1a88363043a 0x24e02381970c66) (w 0x1f0c419871506d1 0x102c35686710cde 0xec428185130a22 0x11c0498285013e)) (q (w 0x1862049c0cb06a2 0xb741a886530e6a 0xdec36883ab0dda 0x180431983630196) (w 0x182a0cbc09303ce 0x18cc0cb80930d16 0x32c1bb8652832f 0xa9c2fc42b5832e))) (q (q (w 0xd403980090fca 0x4d434b80d10f22 0x58416e8207012a 0x12440f882370c32) (w 0x8a439d83a904e2 0x32c14283510c16 0x4fc0498197056a 0x12ec482401f803e)) (q (w 0x24e12f84d109a6 0x85a065c11f1111 0x1622068c48d092a 0x30209fc5911156) (w 0x152c2884197822a 0x81e0a781ec83e3 0x97e08e81230bf9 0x27c47784890e6d))))) (q (q (q (q (w 0x97612e85d284e3 0x1f6a153c04b019d 0x16742cc85550b76 0xf7c20a844a856b) (w 0x1c643e5817e86d3 0x26434280c08763 0xda417f43c386b2 0xca62288329061e)) (q (w 0x1b121b4c3e90222 0x12aa1ecc07906be 0x85406043f18442 0xfee1fb883c842b) (w 0x37407d819900c9 0x3ee0d5817e81bb 0xbfa0ccc8fb0a2d 0x3720d5c3e107e6))) (q (q (w 0x14e206ec051025e 0xb52222c23b048e 0x60c15e430b8616 0x19a20c1c24103de) (w 0xda16fc03905be 0x27416f4037813a 0xae414087fe85bf 0x1f1c0114453857a)) (q (w 0xf92011c1b30882 0x1920d9c28b02b6 0xd1c17f428b80b2 0xe941f4832888e3) (w 0x11840d64329826a 0x6b626884d30976 0x7540b081f10181 0x1a240f541f1813e)))) (q (q (q (w 0x144c28886e10cde 0x121c1be447d8182 0x7c608b81f086fb 0xcca254c3a71095) (w 0x126c0bb8269052a 0x11840c7847e82ef 0x18ac12186108667 0x20fc21382fe88c3)) (q (w 0x98c25b88810e8a 0xbfa25bc49b1082 0x12dc1f0821f843e 0xe4c26643e184c6) (w 0x1ee402e81048727 0x37c0538009053a 0x1d43cb826904b2 0xfcc099877d05aa))) (q (q (w 0x123c17d885b0726 0xe9c11584a9091a 0x182c0f8861880bb 0x4b413581ac814f) (w 0x29c0f8c3f7035b 0xe4e0cc80c6814f 0xcfc27182dd0331 0x8842e485f9008e)) (q (w 0x174053860b0c66 0x6660d880c6814f 0x1ce430541b18486 0xbca246c6330cb2) (w 0x121c41a44a98a82 0x122c25bc7370406 0xa5c255427184e2 0x12540c64297844e)))))) (q (q (q (q (q (w 0x6439f836f108a 0x994113829704ba 0x98c13f40198c7a 0x976150883e831b) (w 0x584132c09f04e1 0x58416e826484e3 0x9fe036809084cb 0x197214bc49f07e1)) (q (w 0x112443983ff069e 0x1f9c1788337059a 0x144428b866f0aea 0x182c1b48047018e) (w 0xe8c1f482dd0652 0xda613783b08653 0x110a1d8c33d0a6d 0xaea1f8c33d079a))) (q (q (w 0x5fa15dc2870376 0x12406644c3838e 0x135e01d8826899f 0x1a4c33784830881) (w 0x91c0de82bc8907 0x139610d84fc89c7 0x22ea281c33d05ed 0x2c16945418142)) (q (w 0x148a005c2f305de 0x163a005c00b0ad6 0xd64209452385ba 0x1adc0fe84588827) (w 0x14f429c41fd8b6a 0x194c1bb865888b3 0x194c053863c8a73 0x98c10f40a78c4e)))) (q (q (q (w 0x98e1d3821f85f6 0x18cc1318539014d 0x182a131c3a7036e 0x9942ff453984ca) (w 0x5de0bb84768a93 0x11de0fd81610919 0xf8423b82650c11 0x11de131854904c6)) (q (w 0x199c169856f05e1 0x209c27b88b50ada 0x11c16e814f0296 0x1342246c099013a) (w 0x134073816901a2 0x9340078291020a 0x24c154805b038e 0x6c430c83f70256))) (q (q (w 0xcfc04a85f9091a 0x1c3c3348337067a 0x11c3198659080e 0x7c16e860b0246) (w 0x98c05383e10ca6 0x29e194862708ee 0x39e053882b0c15 0x6bc27e836f06d1)) (q (w 0x19642038669012a 0x87444d849f0982 0x9c432986330246 0x29c0738019008e) (w 0xa0428e401985ba 0x661948018814f 0x39e08e81250bdd 0x41625a828909b9))))) (q (q (q (q (w 0xe3a0d8c0330419 0x88c36741c790e2 0x2ec3b5424d8742 0x9c6384836684c7) (w 0xa461e782510cf1 0x56c0af4369822e 0xc8418f837c82b7 0x1abc2de87ae82bf)) (q (w 0xb4437543218b36 0xf7c23d437d829e 0xf7e1ef84490972 0x134a1f0c411073a) (w 0xc9c17f42c18582 0xba61c482e888ef 0x2d605e80b50011 0x48c0de82490a51))) (q (q (w 0x7a612781e88713 0x1fa223dc08d0dad 0xcbc1c5448d8272 0x18bc00f862c896b) (w 0x108446986c08973 0x134608f869e8983 0x1b8433786951149 0x65e0cb85130a22)) (q (w 0xf5a294c2290955 0x169420743d78612 0x13561ff84d4881f 0x124c23682e70729) (w 0x152625084e709d2 0x112a2a5c13b0f09 0xf742254567861a 0xfae1f5847a8ad7)))) (q (q (q (w 0x11ee24e839d0715 0x15de1cf80ad0de5 0x8422bdc2270edd 0xa6c11088cb092a) (w 0x16c416242118936 0x17a14dc4e90592 0x213a02fc41f026a 0x12400444958822)) (q (w 0x21243e783748b07 0x163e092869e8b1b 0x110a2d1c3c70cb5 0x1d8a2d2c33d0796) (w 0x79c0ab45b182c2 0x58416e84b682af 0x1726023880e896f 0xf8e1fa83e305fd))) (q (q (w 0x3c21fac3e710a9 0xc0416940f18252 0xa140ea86b28253 0x1746203881885a7) (w 0xbfa10ac2150881 0x241c225834307ba 0x4d41d483f50d0e 0x11441a386868ba7)) (q (w 0xc04845d78896 0x6c2c383fa8bb3 0xe641ad83f706e2 0x15542dc853487f7) (w 0x16e61a184708a6b 0xb22131c4a504c5 0x10b41334137826e 0x14d42f342678936))))))) (q (q (q (q (q (q (w 0x71a29ac4db0bd6 0x1dfa0e3c2990176 0x1cf409686af038a 0x19c43082e6825b) (w 0xf401c84f280cf 0x716056886c8073 0xcac193867f0cd9 0x12741d081c48533)) (q (w 0xe641ad838a838b 0x197c28e432b893a 0xbf420883848717 0x104601087d4870b) (w 0x11b421484a10e21 0x17be024828a8bcf 0x1c3a00ac0850029 0xe441c782d707fe))) (q (q (w 0x210c0368008810b 0x924146406d90a2 0x9840d3822f0a3a 0x15f42ad84af09ba) (w 0x137600385d8845f 0x1d3a2adc34b0515 0xd6c1cc801b00da 0xa46257829080db)) (q (w 0x120a0afc31d02bd 0x63c07d431d880e 0xa4c06d40fb8462 0x221206dc12b0386) (w 0x7c303412b823a 0xd44278418f8c0a 0x68c182851c8463 0x1f7415e82b90996)))) (q (q (q (w 0xdc2794185830a 0x2a426742938ec2 0x198c0d382608153 0xc601882e8834f) (w 0x712131c41b04c5 0x4f407941c5884a 0xba61b0849481e7 0xd1214cc4290531)) (q (w 0xa943de43038606 0x5e413c42a58946 0x12c41d784c882f3 0x193c00f864684f3) (w 0x1e603c8372868b 0xd8620d85670f09 0xbc21b9c4170b4d 0x189a094c2f30252))) (q (q (w 0x10542b542f38a52 0xa6407a844e882b 0xf7419782ff09d2 0xcac421885107ce) (w 0x3d620c839d00da 0x113a14cc223111d 0x1d7a186c44b061a 0x11dc3c2432b8ea6)) (q (w 0xea42bb81c506c2 0xe1417f432f826a 0xe8c1b0c3f50f26 0xf76341875e870b) (w 0x1821f3c3510db5 0x15940b6406186a2 0x16cc18e416d8aaa 0x2012212c5110a36))))) (q (q (q (q (w 0x109c2734429837e 0x4c4464427897a 0x2a200ac087002a 0xd542a740a98262) (w 0xd4e1b5836706a6 0x30606084d7018d 0x130a23bc2d90fd9 0x4bc3ca41cd839a)) (q (w 0x125620d84488907 0x15742b185af0639 0x5360a68388863b 0x1c3a1c4c3c71121) (w 0x1a8a16cc33905b2 0x1102261c40106ae 0x1f415344418672 0x10ec18284c4854f))) (q (q (w 0xf2c29b43058796 0xbd601e82f48877 0xb22198c331115d 0x172a162c2c50b7a) (w 0x1ad40f5441d883a 0x1922265c1d50486 0x123c27244cf8792 0x141c0b6871e89af)) (q (w 0x77c10d887482db 0x14a621688f489cb 0x9b642e826d1129 0x14de0f486a70dfd) (w 0x189a152c4190549 0x9410645678f52 0x1f64313420d804e 0x15de40686268ad7)))) (q (q (q (w 0xa3210cc2191181 0xf3c309428d8aae 0xf2c4564557878e 0xa36298828c8b5f) (w 0x41e15d810708a5 0x1932229c4850b55 0x104c1494531803e 0x926124853a8827)) (q (w 0xa5a229c45303d5 0x7c30a45ab8746 0xfdc3a745bd8c26 0x85426a84a88bb3) (w 0x2160238085012a 0xa42075c0eb0c4d 0x11c2c5411b8236 0x4ae0958610842b))) (q (q (w 0x195a148c8df0c25 0x160a26ac01f1126 0x1322067c0cf054e 0xe641b845838902) (w 0x914335458b86b6 0x14c629886448bff 0x17ba303c0950659 0x6432341318262)) (q (w 0xabc08545ef803e 0x60428842af80b6 0x103e192840e8303 0xaec3e2875b08b1) (w 0x15942aa851b0fd6 0x13b421f4459850a 0x154c28c80c289db 0x183e11c86b28aa7)))))) (q (q (q (q (q (w 0x72410186730ebd 0x56e0ea850502b6 0x1124227814107f9 0x235217cc2fd05f2) (w 0x1db432b43fd822a 0x12743bd444f803e 0x187e113872a8c27 0x189a113c2270c4d)) (q (w 0x73c03546219056 0x954313406b8286 0x198c43d822e8287 0x1a4007804c839f) (w 0x13613c8184801f 0x189a034c3eb0c4d 0xd1c37a408d811a 0x8be216881c830b))) (q (q (w 0x110212ac3bd0985 0x68c1c54279880a 0x21e415e848b03ae 0x158c0f58183077a) (w 0x146437084ff0cde 0x48c12285130a22 0x1fe03f86268717 0x13fa1f5c4eb0c4d)) (q (w 0xe2e289838b0796 0x19e17e842300cd 0x7aa057c223015d 0xaf40d18183060e) (w 0xef433c41a38572 0x3ec03143078962 0x894313410b8216 0x54e0a98626844b)))) (q (q (q (w 0x189a114c2290c4d 0x7cc31341f583ea 0x87610e862683e7 0x242043c0870c4d) (w 0x224313409183ce 0x1de03b86268113 0x189a039c0730c4d 0x20c313407b80f6)) (q (w 0x23e04786268107 0x189a10dc21b0c4d 0x79c11641df83be 0x9de0f38276845b) (w 0x189a211c7470c4d 0x96c31344b189fa 0x130e38b862684b7 0x189a275c59b0c4d))) (q (q (w 0x1d2c31344fd8f3e 0x18963d186268b37 0x189a314c6610c4d 0x1c6431341938326) (w 0x6be0d786268c5b 0x189a2c0c5810c4d 0x14313465f8fc6 0xed61da8626800b)) (q (w 0x189a0a8c1510c4d 0x1ecc31345218a42 0x16b62d686268cc3 0x189a332c87d0c4d) (w 0x1c6c313426f84de 0x7600e86268cdb 0x9d21edc3db0c4d 0x2384313427583ce))))) (q (q (q (q (w 0x7860f086268ce7 0x189a33ac8ed0c4d 0x7e431341e383c6 0xc86190862683f3) (w 0x189a1c3c3870c4d 0x221c313467b9136 0x9fe0f3827e8cfb 0x189a2bdc57b0c4d)) (q (w 0x79c26e46818da6 0x5600a862683cf 0x189a26ec4e50c4d 0x135c31342c5858a) (w 0xa46148862689af 0x189a10cc2190c4d 0xe7c03344e58c3e 0x136c20786628c3f))) (q (q (w 0x52c0f7440f895e 0x10e021889483df 0x75410181b31161 0xd9c24384548367) (w 0x136e14484ee88ab 0x6ca101c5530405 0x53c0a583e50512 0x19c429585c90367)) (q (w 0x922144c53f0a8a 0x1454209423d847a 0x9262ae85610cde 0x92443384e31169) (w 0x101c08e857d0afe 0x13ca124c3cd077e 0xa0428280370786 0x219c27182bb0ec2)))) (q (q (q (w 0x474124831d084a 0x19dc2294037880e 0x4bc45342498dc2 0xdfc42c87a4863b) (w 0x7c32b437f905e 0x104e24881f487cb 0x9c2007c34d001d 0x5ca138c6e10d5a)) (q (w 0x1c400441738296 0x104c179407180fa 0x1c0445b407d8452 0x10961428535090a) (w 0x154429a85bb116d 0x584142853488a7 0x1f4247858c8923 0xaec27180a680fb))) (q (q (w 0x167a053c11d10ce 0xc82229c16108a6 0x57410043218276 0xe1e10e83868403) (w 0xe7430982e905cd 0x68445b42e9893a 0xbf417441a18ab2 0xc7c122804c85d3)) (q (w 0x21943fc822e809b 0xfb437142fd8942 0x4ec1f4844c863f 0x182c4238344889b) (w 0xcac1b3448f889a 0x11ec1c6834f012a 0x152c22583270772 0xc9e1ce84170276)))))))) (q (q (q (q (q (q (q (w 0x191a0d9c1b30d99 0x123c2268345064e 0xcae2f7864e864f 0x1142193c32705fd) (w 0xc9c1f6845f0582 0xe743b783e10b72 0x128411742c18656 0x7de0fb83e4845f)) (q (w 0xc9e3b084f7020d 0x2f40b482a90f55 0x5a60228428817b 0xcae2ab84cf0c35) (w 0x4da01dc03b0331 0x206c3e941378386 0xe261c483e48387 0xfb61f285570a85))) (q (q (w 0x4cc16284eb0539 0x126c0c84225844a 0xa6e14d8896858b 0x1352118c1d50461) (w 0xffc32e85950d5a 0x8ac15081330536 0x75425b441786a2 0x8ac3c186308853)) (q (w 0x19741ff82110cd6 0x162404a85070cde 0xf4c3bb869b0b22 0x105c1a8822504a2) (w 0x112e09686168423 0x8ac15082c50591 0x84620b8211119e 0x1864162c22b0259)))) (q (q (q (w 0x19543458636882f 0x1134257827a889b 0x9ee20b82250422 0x1bc42ee82330cb1) (w 0x89420b872f0422 0x9ee13d823386a2 0x14b2118c2250462 0x4b430e441782c2)) (q (w 0x846108822b0462 0x13c4119822b0895 0x89413d81d506a2 0x7b426d859e8463) (w 0x149c29286e10ce2 0x28406a803502e2 0x8ac0b08429012a 0x7541a881670752))) (q (q (w 0x23143464035844a 0xb2413e84e1027e 0xb7401a85410372 0x4cc11581610852) (w 0x7541be82310422 0xd6112835104f6 0xd406ac8470c9d 0xd41f280d4806b)) (q (w 0x191c02e8656806b 0xd4323405d806a 0x9f43b985f8806b 0x101c30c85e50236) (w 0x4cc423864f058a 0x17602e822b044a 0xfd420a805f05fd 0x1df416a80750012))))) (q (q (q (q (w 0x174329814707ea 0x8ac43783a7058a 0xe9c37b8659006a 0x14ea01ac22b006a) (w 0xae415e8281037a 0x67202ec2bb1016 0xa54163405f8396 0x144009881280eb)) (q (w 0x130c314800903c2 0xfac10786730166 0x128c0ef821d0cc2 0xf8c07f40d5855a) (w 0x35412f40ff885e 0x474092859b0bda 0x87426040d58222 0x46e15684a303be))) (q (q (w 0x77c0a181790d81 0x35408d86088267 0xab41f540d58b36 0x16c2c080628237) (w 0x77c105882d02d6 0x1e6c0288089016e 0x51c10e820e828f 0x17dc15684a303be)) (q (w 0x109c17f41478c2e 0xab42108691063a 0x46c0a381678946 0x35408f8123022a) (w 0x128c3e041b98222 0x54c26141cb8842 0x5f41d982ae82a7 0x54434d829082fb)))) (q (q (q (w 0xee40be81cb02a6 0xe0400486150842 0xff405d80b70166 0x46c04a81470372) (w 0x35408f8123022a 0xc5c30440d58222 0xd44390411b84be 0x83431488da828f)) (q (w 0x46430b415383be 0xf6c0fc80e70bee 0x33402580130826 0x19f410d81110106) (w 0x1bc004404b8156 0x1fc06684d702a6 0x127c258406f8436 0x336055821b0107))) (q (q (w 0x14c432681470cad 0x243f283a10c8a 0x17dc066808700e6 0x195403786170232) (w 0x19f410d80d50222 0xfb2037c04b0156 0x1f941d0861505ba 0x188c073861d0012)) (q (w 0x35403f808700e6 0x20c08e804b0436 0x12e055821b00de 0x14427e80dd01d9) (w 0x9e013828a80df 0x1ce2f681230bed 0x2ae08f81250c11 0x2421186df0055)))))) (q (q (q (q (q (w 0x22403b825b00aa 0x84c0d788db0546 0x77c24f83eb0106 0x12c05580730222) (w 0x4c409820e8057 0x7d402888db04b6 0x127c044862903e6 0x2ac039802b0f36)) (q (w 0x4e025811103be 0x16c05b81a9001d 0x3c24f820e801f 0x1ba007c1df0552) (w 0x2dc12d80090112 0x12c009800f0166 0x12c305400f8222 0xac08f85f88057))) (q (q (w 0x9a007c00f0057 0x108c1a6816b032a 0x127c10981af04b6 0x3c009811103be) (w 0x1de43d8400f8056 0x2dc08d849f0106 0x1ae2009c04b001e 0x5aa013c0bb0bc6)) (q (w 0xae0ef8213035e 0x64c0994051893e 0x127c0ef8151075a 0x14c008810a80df) (w 0x19d408180fd0202 0x63c099817911b6 0x2cc004814300de 0x4642f6802700a2)))) (q (q (q (w 0x44415981df0bfa 0x3c24f80130236 0x443a040278096 0x236c33a80fb00a6) (w 0x77c0a1813302f2 0x16f2008c49f0566 0x444754051875a 0x46028849f0056)) (q (w 0xff400880bb0055 0x4c24f8027022a 0x12c088800f0236 0x15414e400f843a) (w 0x16406d810d00c6 0x9ac07980090092 0x1732008c0f1027a 0x124364810d01ca))) (q (q (w 0x24158802d019e 0xe8447c838d054e 0x4407880ad027a 0x4f42ad4011815a) (w 0x10ac17f804900ae 0xe841534013846a 0x22013c0ad027a 0x1c4077802701b2)) (q (w 0xbfc02b813d0026 0x4600882350856 0x4431780190971 0x4e252886a8023) (w 0xdd41b883f70121 0x9e09e88108033 0xbca015c4a100cd 0xd2c035402d8752))))) (q (q (q (q (w 0x12e24d81768093 0x2ba028c4a10c3d 0x101416c4053893e 0x15e0d281a080ab) (w 0x3fa02cc2450491 0x201c1f240638116 0x1ae253877080cf 0x170a037c4af11c9)) (q (w 0x9141c54071830e 0x1e4c17482fe80e7 0xdca03bc39d061a 0x106c3214083873a) (w 0x246411862e8113 0xd6c40b832d0361 0x22055c0b1094a 0x2be24b835f00a6))) (q (q (w 0x16d42ef85830fa5 0x205a058c53f0a0e 0x89c37b40b38f7e 0x3360e1859e816f) (w 0x1f6179808700f9 0x21c26e80af0b19 0x33e11686ce815f 0x79c04983490179)) (q (w 0x1d4416a83110626 0xd6c00380030032 0xf6404580088033 0xd6c059408b8bb2) (w 0xa601488168167 0x2f624e835b0fa2 0xd02012c0250051 0x8fc08440298602)))) (q (q (q (w 0x1ffc46881da81ab 0xc2422e40db837a 0xa1c23487ba81bb 0xb943aa81e481cb) (w 0x74423f40e7813a 0x18e2076c4730666 0xd0c17c40ef8582 0xd1c231847e81e3)) (q (w 0xe5c09d836081e7 0xd5c103858481f7 0xbfa07ec65d0916 0x12d207fc415083e) (w 0x139c274849310be 0x9dc0ce41018942 0x4260c282fe8207 0x42e0da87f71145))) (q (q (w 0x3c40a0830d05fd 0x14620c839f00a2 0x3c625084190215 0x42e150842d0201) (w 0x43606a845d00b1 0x42208dc1d503d1 0x106425087f707be 0x4ce11f828e8213)) (q (w 0x3f20a0c2450e09 0xe5207ec04708ee 0xbfa017c033005e 0x1c06f40338636) (w 0xcc401882e7021e 0x5d42e184b2800f 0x37e471864a8063 0x4631a80110be1))))))) (q (q (q (q (q (q (w 0x4e0e980130e99 0x1e2a087c05d1131 0x51e1e283bb0ffa 0xcf421b805d05ed) (w 0x7a422e41518806 0x5d60eb860e82a7 0x90437280330a39 0x141c0c14033846e)) (q (w 0x62401941778aca 0x5d416982370067 0x5d61428093033e 0x67c11b82390065) (w 0x1fd419140338126 0x24e2d985bf0bd6 0x2ca0bec42d11f1 0x68a0c2c27f03ce))) (q (q (w 0x144c28c86e10ac6 0x11c17680c70672 0x91403683ff0246 0x124c01780d08313) (w 0x2ec41f84e70a92 0x191a017c49d055a 0xf2c1de8189078e 0x20430c40bb8772)) (q (w 0x2ec323874f0c16 0x2ee1dc83c7079e 0x3462b2851b064d 0x9e05480270011) (w 0x43a054c6e1028d 0x146428d85630126 0x64045410f8246 0xe6432340198732)))) (q (q (q (w 0x191a067c0cf0117 0x2ec32b80cf0032 0x218c32340198566 0x61200cc3b90032) (w 0xd6c1cc874f0036 0x51e32380cf893a 0x6160ea81610e0d 0x6dc31986190cb2)) (q (w 0x195c0c4c3a102fa 0x2ec1dc8019028e 0x31c08786588033 0x5f430580470246) (w 0x43c063418f8772 0xba087c123008e 0x64e116802f885a 0x2a20c7c18f0cad))) (q (q (w 0x10d42a685eb020a 0x114c019872d02da 0x18cc0b0828502ea 0xf141dd83b90cb2) (w 0xe841dc817d036e 0x17f2019c657031e 0x37c0c483c9021e 0xd8c019832b02fa)) (q (w 0x661dc80bb0032 0x173c1c280e906fd 0x120a019c6530c8e 0xba4054c2ff068e) (w 0xba423840bb8106 0x20c1f080a881bf 0x194a054c653073a 0xee405d40e98032))))) (q (q (q (q (w 0x112205dc0e9073a 0xba417f83470112 0x19141ce837b0106 0x7340794089819e) (w 0x3b425d817f08e6 0xd1c18f84cd04ea 0x5f404182ff08be 0xacc1dc865707c2)) (q (w 0xf4c30c40e98ca6 0x11242d380de81e7 0x3a206fc39d0832 0x641dc808901e6) (w 0xd1c24a40898176 0x20e04182e905fe 0xee404486530742 0x1fc43e440198032))) (q (q (w 0x6431e86190113 0x191c1e486528177 0xee405d80e1019e 0x13640f485ae8177) (w 0x141c34980d50026 0x11c17885790ade 0x18fc30182d7095e 0xa5c05a88310c76)) (q (w 0x24429858b059a 0xee400d80cf00f2 0x212009c35b093a 0x127430585f9067e) (w 0x46c2d784d8810b 0x15bc283869301aa 0x21421c82ef0af2 0x195c32984af0c66)))) (q (q (q (w 0x12405c881705ae 0x94009863d05aa 0x33c03c82cd0012 0xee41ad858b0036) (w 0x6432383ff093a 0xf1c31f40138176 0xf1c32940b58c76 0x2ec00986570173)) (q (w 0x2ee1e486188027 0x194c1cc80890c8e 0x22600980190c7a 0x195a05ac0b50c71) (w 0x224329808b078e 0x2ec32940138026 0x6431e8647035a 0x2261dc801300da))) (q (q (w 0xee4009806d0c8d 0x4e04486570172 0x7ba044c1610511 0x5f432c408b849e) (w 0x1f7c03640b98772 0x212036c3b9016a 0x1dfc02f80750222 0x19640c8847f08de)) (q (w 0xb5418583150092 0x942c581570b0e 0x1e400d8009093a 0xd6c1cc83b9019e) (w 0x962d1864a8037 0x6c01282670655 0x4c00c80b900da 0x1a940ff40138ca6)))))) (q (q (q (q (q (w 0xb4417a401b8672 0x4c1ce8082804b 0x6431e40138772 0x18f2009c013006a) (w 0x1bf43354019806a 0x8fc12785048093 0x110a036c1c900bf 0x158c2d9843f009a)) (q (w 0x144c28c851b0cee 0x13142d285c2809b 0x1b8433b85b30116 0x100c20485130a36) (w 0x12bc02387e1018e 0x4cc0e0817080eb 0x15342a886770a56 0x14dc0b085b102ca))) (q (q (w 0x9203cc4af03aa 0x71a012c2d10ae2 0x1bba041c4a50836 0x121c208845705b6) (w 0xdac39782d1059e 0x15342db85470de2 0x2160ea82710cd6 0x15e0ae805702e1)) (q (w 0x208205ac75d02a1 0x1f9c21e835505c2 0x1ab42ba85b306ce 0xb3c28985170a36) (w 0x940238789018e 0xd4c2438808804b 0xce435685b506ce 0x9417585130a22)))) (q (q (q (w 0x960238789018e 0x141c2aa81610365 0x2ee04d83528173 0x59403c820700d9) (w 0x11c0ea80890cd6 0x12bc024406d895e 0x16fc22a4049848a 0x1e605c81610b22)) (q (w 0x90c08a82710a11 0x81c04b815a81c3 0x80c234811b01aa 0x7540b080790112) (w 0x1e43234089808e 0x18cc14c865280f3 0x3560968618812f 0xfcc17f86070405))) (q (q (w 0x11c1fd80cf05f6 0x75424e860b0cae 0x33e0b0839906b6 0x196403a812100d9) (w 0x1b600980cf0c16 0x80c2c884670175 0x191c02380b900f2 0x5840ea860b0cb2)) (q (w 0x18ca036c01300da 0x1d60368399052e 0x9408b812104ad 0x196431986470442) (w 0x4c03680750c16 0x1b62c88352804b 0x191a03ac0fb0ca5 0xb0432b86590112))))) (q (q (q (q (w 0x88404140798ca6 0x1e4329839d0c66 0x4c012860b00ea 0x1c1ca40258c7a) (w 0xa840bd8493097a 0x10b412e810b0a52 0x25424e8267045e 0x11c0ea81610406)) (q (w 0xbe0178632800f 0x18f4012860b000e 0x1f8405a80c6800f 0x1d2419c80470246) (w 0x1c00980470246 0xfa40a340258cb2 0xce1b186530066 0x1d611687790c61))) (q (q (w 0x12403a82630ca5 0x127400980330cae 0x196401280070566 0x186446380a88067) (w 0x126023864701c2 0xe74280848d0be9 0x177c2b284d10ca6 0x12432b82450e62)) (q (w 0x4c01280330cb2 0x1b72012c60b000e 0x195a019c2b30326 0x382024c64710d2) (w 0x191c17e8619008e 0x4c00380250066 0x1c01280330092 0xfbc18c81028067)))) (q (q (q (w 0x11e400182ff02ae 0x19fc035847508da 0x82434787a70926 0x12ac084822d054a) (w 0xba406f84190202 0x12740198653073a 0x182c01280070566 0x77407c80aa8007)) (q (w 0x19407640078446 0xdc4269831504ea 0x6ac22f830f0192 0x212404080350956) (w 0x18d40c2861a804b 0x13c09840338cb6 0x17c408e80e30696 0x2c42ff40498c22))) (q (q (w 0x157c287858f0092 0xafc01984ff0e86 0x21240408025000e 0xcb416b833105fe) (w 0x210c40b80b3017a 0x641d0849d06b6 0x1c4a003c1c5015a 0xffc16b80cd0902)) (q (w 0x5840ea838f0722 0xd3c1b38646804b 0x167c2a680250d5a 0xe8424e8633050a) (w 0x1c05680190cb2 0x1e1d0849d0336 0x1e003832f0ca5 0x21430c40258736)))))))))) (q (q (q (q (q (w 0xfe444582370c8e 0xac2f3817d05fe 0x140432b402b82c2 0x9400c802b0c8e) (w 0x9631983a1000e 0x132a015c0f10ca5 0x186408c81bf04fa 0x106402885f90202)) (q (w 0x18f43298097028a 0xac1d080350736 0xc003824d004a 0xf741c140038026) (w 0xcfc0908392800f 0x16cc18280fc8027 0x1b8433b866f0aea 0x144c28885170a36))) (q (q (w 0x52c2da82ca804b 0x6642888489029e 0x11c089804304da 0x80422b402b84a2) (w 0x164424485b70a0e 0xf4c22784f104e2 0xce1f2835104a2 0x1b8433786950cb9)) (q (w 0x199a021c5130a22 0x16cc2d48177116a 0x31c29e80390046 0x27409184070086) (w 0x31a011c1970132 0x11f4413803d00e6 0x174400d83cb05ee 0x91409184af080e)))) (q (q (q (w 0xf618187e08073 0xf445980d10b39 0xb7c334870f0132 0x15416e83e5080e) (w 0x1a6201ec123008e 0x10cc026404384e6 0x11c09187650952 0x12fc0c3853a8093)) (q (w 0x131c07287eb057a 0x19dc34985630e62 0x12bc28985110a32 0x1cc41eb84c6809b) (w 0x60c06e404f895e 0x1b8427f80590ac6 0x91406385130a32 0x14640182870502))) (q (q (w 0x142032c2810b81 0x432028c4af048a 0x1a4c0458309034e 0x144437084ff00b2) (w 0x1ae06182450a26 0x16a4263830502a5 0x1362039c5d50a7e 0x209443340758e16)) (q (w 0xcfc3ce4079880e 0x1ffc14f4081808a 0x29400084f9029e 0x20e0b1848b06b2) (w 0xfc43e3827905ed 0x4742ae85a900ba 0x216092808080bb 0x2312021c3f70085))))) (q (q (q (q (w 0xb7420b40898a82 0xd94459854e8117 0xb741a8813f056a 0x2a643b8646812f) (w 0xea055c0470725 0xd4306403b829e 0x6430540ad8c82 0x99414b84b88033)) (q (w 0x193c1f286490756 0xcf438640b3806a 0x30428140b58796 0x2e6023879d04aa) (w 0x13a05dc0030c9d 0x102400d40bd8cee 0xb7412a80388037 0x30613286328073))) (q (q (w 0x7c430840c38176 0x45c132862b0972 0x10e422d847e8193 0x19dc2ba87e7066e) (w 0x1322066c5950b32 0x15d42ef87e70872 0x33e0f585450a0e 0x13cc333853f040d)) (q (w 0x8fc127805f051a 0x172c17f405f819e 0xe8c1fa841501fe 0x1f9c19d88c4819f) (w 0x166435685750d1a 0xe401e40d18b2a 0x1842011c1230046 0x4bc0674039825a)))) (q (q (q (w 0x44404083b6807b 0x2ec06182210d7a 0x37605d84070c7a 0x4b425783690c31) (w 0x101c06182210cae 0x56441440e38176 0x122424582170e46 0x11a402f40e583a6)) (q (w 0x119c05c809d0132 0xb7425780250b2e 0x734066405f880e 0x122c07287230546) (w 0x7ec003809500be 0x165c23380b908ca 0x101c16e84af004a 0x119c05c81210be6))) (q (w 0x18fc2578597004a 0x127c20380dd01c6 0x1e05d82dd0186 0x30c012c5ab0ca5) (w 0x2fc63d000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1992356458997280194564),(1,1761333),(2,118761551192116),(3,572010483285401625),(5,812117985727608348448565854278),(7,100609676443681),(8,66497635400796697344262160),(9,436887648439771144),(10,65289853400911828973822004),(12,524312),(13,572024229395554336),(14,139102516387892),(15,16979255381),(16,196819158228999),(17,4685909891719199367193),(18,117110941868128),(19,55616380669045303128768657),(20,3542180230654153236496),(21,4612001299540308336657),(22,135255030964276),(23,17114521654),(24,114852564954775051502575669),(25,3210116313280252452870),(26,1581209),(27,314466089861098491197576683545),(28,869295895366516764),(29,270245116848054277),(30,15101239453),(33,1148557007496077469),(36,309514329777667385198683299862),(37,140204712665272),(38,695760690085270382246908887072),(39,7707630123940087290879244996411420),(40,314474552378630195958467731464),(41,7969817696441138839687),(42,436896997912608776),(43,14094924923716940193800),(44,1878069771338522677),(46,124524045330198524194103325),(47,959336543913680921),(48,47834460618777),(49,77077249207642526774820997),(50,38385793133247774305861636),(51,3579091736499086393382),(52,1013428127953821748),(53,314474552378630195957997944840),(54,1945605622263824390),(55,115464222261430136812830767),(56,490941842641748017),(57,68457777386210313418365632568153751598),(58,38387896273766103323918406),(59,123709958054048),(60,38386973832963681820311581),(61,117107988783156),(62,118761551241268),(63,86321931657268),(64,436900846740176913),(65,118432055747448048360925435058371514531863),(66,436900846740447249),(67,117108257234996),(68,309513120556767426531526107140),(69,391857151737724936),(70,117108525670452),(71,117107988668468),(72,12618536816799457394710),(73,1945624864522625056),(75,21103360630196334823321247846185975814),(83,6490685539258284913163526734315549),(84,12282175572),(85,43985162993689),(86,139646432968728),(87,7969952807178738892852),(88,11400650838088157200439),(89,8265105231903321980953),(90,4612122909927138394120),(91,140202229637172),(93,704565),(94,8458079279275199096565293293994012),(96,12214525977),(97,12214247449),(100,626462344124803541586986410009),(101,153935990169617),(103,15101239456),(104,980552181115131010500748582929),(106,12953518108),(107,7969822190145161560199),(109,14906365363179621851174),(111,140202833838295),(112,27808430090392116425596936),(115,47834258939911),(117,53332085735449),(119,1139534415010627648),(122,140202833797333),(128,1148539965267435710),(131,14906410433261427138592),(148,12102523324816919953412),(149,450657327019078901515644575798),(155,869299194170900625),(160,37783433282878050243330084),(161,846777896961876020),(166,37782510824066177831075845),(175,1612476688926122063),(179,140202833535133),(180,292768063189942289),(185,1333125416642519048),(188,1135012671898640540),(192,10367642178258853093398),(197,200118431744061),(198,140204712829111),(231,7748194943147316844747545991684140),(239,12282388532),(241,846777895552704564),(249,846777896961998900),(250,828760198978109492),(251,69825498636373),(254,15237506048676554334263),(258,18740379517029239962648584),(266,171156579197067286),(268,1139531664957300788),(270,12416639028),(271,140204712853717),(275,12953526324),(276,12416393268),(286,1842040971433844782),(298,4612122917624860950560),(299,106115220340752),(301,103915527053364),(304,1720444885033402462),(306,5838921753),(311,139102986281012),(329,14647975850251951218706),(331,14497095863),(333,9408839382824771846304),(334,12953575596),(352,16980385985),(353,38386863053417298511839264),(367,423386195876323335),(372,15101288663),(379,224306412503116),(386,114860939934234693262360653),(387,4612122919274396745760),(400,123708011642932),(403,6491064357976327436819496574271494),(404,139103322153047),(410,292766964349378585),(418,16980295892),(430,11363464594522871529478),(443,572010484829003831),(451,140204712583220),(452,1531277205459083332),(457,360326455244300296),(472,1769967985911013454),(474,7859141735599918260276),(481,423386195876323347),(496,139103322202327),(498,8322211925),(499,47834460266518),(504,1585320400316006429),(506,1013428677710028960),(519,945824578020921707974638534718),(522,1013430327178862752),(526,1148541614534811808),(529,103366375276596),(530,572017630178107430),(541,14499703845221684691022),(544,1585320401457242144),(546,1819489987679600669),(556,1072094462027890865181628301337),(560,7084369465202650300469),(584,572024230267854903),(596,2951794321361308139528),(600,9076626847211917049908),(603,47832447205398),(609,100616321007668),(622,959367336950964276),(623,38387453479834795660148768),(626,140200685862964),(630,38387453493361539474243616),(633,218254266122244),(634,1860020734655873062),(637,224851335888900),(640,563000536660975669),(642,217707194990636),(643,3547445),(646,222852783928999241530162167814),(652,3514649),(653,3547417),(656,106115221299252),(657,180325745983513),(661,3481897),(663,3547433),(664,1139533865390080096),(665,213861052039244),(668,10201260087),(670,14943123725194264461318),(679,3320796782121629925382),(682,3547447),(690,3547457),(691,106115154313268),(693,1148539963723669556),(697,3449161),(698,3481929),(699,959372835784204340),(701,123709488111668),(702,222657145061452),(713,66796730625444760787353622),(715,572025879535558743),(717,140200014716980),(720,188567922065416),(726,14429659188),(730,3383655),(732,15101280465),(733,3481959),(737,490941842641748012),(745,15101239449),(747,123709823844512),(752,3137845),(768,101708449873944),(784,14295441460),(786,7969952822025031721012),(788,828760199582089268),(790,139100905914420),(814,188022797295698),(815,1139516820878950452),(816,104465886666804),(817,1720444885033271358),(818,959367336950997044),(820,28412966809682178847457288),(821,169328817659957),(822,65288783381669163299807284),(823,3383639),(824,3383607),(827,3416445),(828,37783433305411993916112928),(829,14497013812),(832,959370087072161844),(837,15100993689),(841,3383679),(845,50583374045206),(846,37783433354935644885319712),(852,38386900045998382567800838),(853,1148519072331612310),(856,29319919527907518755242016),(868,8191061518541202309262),(893,209460992057394),(897,4612235510912603635741),(910,37783433305410893599178784),(913,12618144956902162448454),(915,3121495),(916,3514711),(920,1711437685778513980),(921,29319919527907518889558048),(939,12987070831177568067609),(946,153933775577110),(947,38388006873149807557795872),(951,15101255864),(956,135255031455928),(962,1013428677844271264),(963,3615953696699328020502),(965,4685972943763988234284),(966,227055460081702),(972,106115490054289),(995,12987079838376621506589),(998,2398355985746635202568),(1001,196819158614071),(1011,180325276237849),(1015,108312969494662),(1017,154484605239304),(1022,169329153187885),(1025,38387896201692564689485856),(1026,2398355979149968146440),(1039,1824027674583752780),(1043,1842020078028251140),(1052,140202632265903),(1062,1148541614534819985),(1067,1139534415682797725),(1076,563003285440045109),(1083,14295687321),(1087,1783495278876639276),(1095,140202833797304),(1103,188022327025683),(1108,15238406759255642660902),(1113,188025011920983),(1114,1819524072808636460),(1116,227055460081719),(1119,123625283020400499682852868),(1131,88520954478620),(1132,1148519072331612183),(1145,37782510923167362550521881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756142,get4 s2756142 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756142 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x148c08383010af9 0x145c28c85750ac6 0xb7402384a9018a 0x1f3205cc40d0816) (w 0x90c19a803b00ca 0xe8c42b4065808e 0x27403286530c32 0x8c1ff80b90132)) (q (w 0x1862062c0bb00be 0x2640328653007a 0xb7406282df0cd2 0x2ec02f8023008e) (w 0x3160678652807b 0x17c011803d0222 0x2f42af403d8176 0x26404e832700ca))) (q (q (w 0x102c20680b9009a 0x11c02882450046 0x148c01487e6809b 0x103402785db0ae6) (w 0x1bea014c2dd0816 0x22cc32e804f0916 0x1bc1ae404f848a 0x141c02c85e902e6)) (q (w 0x165439485650a5e 0x982028c2450b3a 0x122c23381eb0bc2 0x274028865d009e) (w 0x4541228023008e 0x45408f802900d6 0xf432b8245009a 0x17c011804706c6)))) (q (q (q (w 0x8c00340298176 0x3bc29840078176 0x57c17b401f803e 0x144433785b51166) (w 0xb7402380ab018e 0x197406881268047 0x147c16e86a90066 0xb4427d802309e6)) (q (w 0xf9c04c835101ce 0x195c3238061059e 0xc05d8007003e 0xa432340078052) (w 0x1aa4028865c803f 0x39c04c835107ca 0x7c1a883e700c2 0x1e00380bb008e))) (q (q (w 0x103423382e300e9 0x14cc1ab88be803f 0x227c09485690ada 0xcf419c866f0aea) (w 0x31c1c985110a2e 0xb7402381170076 0x4c11082568047 0x30c05d82dd008e)) (q (w 0x196402586568027 0x1c061863d0442 0x4e009863c8053 0xf631e822101a9) (w 0x4e05d80230025 0x4c128803d0185 0x9431e40138052 0x4e06186470026))))) (q (q (q (q (w 0xb7407380330079 0x4c05d83510186 0x8e12180228027 0x48c02380490cd1) (w 0xa60038658804b 0x8e05d80230025 0x30c32b80430c31 0x209c05a82f68067)) (q (w 0x954012803b00aa 0x960918047048a 0xb7401280230065 0x191c01480bb0026) (w 0x186401585f88047 0x194c06281670272 0x1c32c818d0cae 0x8c05d80c305ba))) (q (q (w 0xf4c07040078c8e 0x194c0b386188047 0x2ec1f288690186 0xf9401180290026) (w 0x4c05d8047000e 0x4e2008306800f 0x182a011c0070031 0x1ff42e14025800e)) (q (w 0x13242638305077a 0x19bc28386770b52 0x101c1c1859d0b2a 0x165c23384af048a) (w 0xa6001864f05ba 0x53c285843b0281 0xc2000c001014a 0x17542d48073060a)))) (q (q (q (w 0xd6400081630f1a 0xddc20388b30e46 0x119c23484af048a 0x1c32782dd0b2e) (w 0x198a000c0290006 0x1ca403985e90502 0x91420380010cde 0x193c2cb8469095e)) (q (w 0xfdc00840018006 0x20c39140118c6a 0xa04337878d0122 0x118408e807900ba) (w 0xb7415980110c22 0x193c203808506ee 0x4643b8003000e 0xc1401083bd0a19))) (q (q (w 0x19dc2dd85a90e62 0x1c8c2ca85990cde 0x122424581d908ce 0x12bc01480010b2e) (w 0xb741bb8011048a 0x1c32784070046 0x632380250006 0xf2c45c84330015)) (q (w 0x14fc2a280b10aea 0x432c40078cd6 0x195c12280068003 0x193c16e8633043e) (w 0x941d380a90006 0x632380010046 0x432985d30049 0x140401140018c8e)))))) (q (q (q (q (q (w 0x41f283c7000f 0x175a005c0030c9e 0x41f283d311ae 0x941d483b90c9e) (w 0x2e001800b0ca6 0x193c000800707c9 0x4da000c00b0006 0x1e6412c8269053a)) (q (w 0x207c220857c8007 0x1e08e83f10f8e 0x10541fa841d05fd 0x29a005c3a5026a) (w 0x16b2003c007088a 0x431040118002 0x1f1c1f880068043 0x158c2d9809300ae))) (q (q (w 0x146c2da86930a56 0x1e28885170a32 0xc82011c1810ec9 0x6fc04540258002) (w 0x22a2014c33f008a 0xec438e402b8ce2 0x1f4c23584810b8e 0xb7412a85b503fa)) (q (w 0xebc038869c8063 0xb0c402832507aa 0x45414284910ece 0xce25781610496) (w 0x19e43498253039d 0x95405a87570b52 0xb7425784070036 0x1e1a01dc3cf022e)))) (q (q (q (w 0x58425b84890916 0x53445a403d85ba 0xbdc413823d1006 0x2d433484690afa) (w 0x101c2cb801b04aa 0x12bc16e80470246 0x5bc00682f08037 0x362b78525007e)) (q (w 0xae42ae848509e9 0xfe08e824b0e06 0x153c01885890711 0x19c05180a1080a) (w 0xf9400983c7007a 0x13140c584c88027 0x16c1ff86c88063 0x36411b825b00ce))) (q (q (w 0x403f802703c6 0xfc1418012804f 0x22009c11d0496 0x1fc09e80d70cda) (w 0xf94327403f8002 0x429085fa8087 0x12600081f4808b 0x89a025c00103e5)) (q (w 0x4046404d8002 0x146000807a809f 0x77a02ac001011d 0x421140578002) (w 0x16e00084b080b3 0x130a02ec0010c01 0x42cd405f8002 0x19e000862480cb))))) (q (q (q (q (w 0x18a2035c0010acd 0x4316406f8002 0x1ce000865e80e3 0x15aa002c0010009) (w 0x407540758002 0x1ee00083b480f3 0x50a03fc0010cc1 0x433240838002)) (q (w 0x236000826e8117 0xe1a00ec0010039 0x4034408f8002 0x246000867a80d3) (w 0x1a02049c0010af5 0x400a40998002 0x27600084dc802b 0x15da052c0010431))) (q (q (w 0x410e40a78002 0xb6000802c8153 0x8a2055c00109c9 0x404340b18002) (w 0x3e000800e810f 0x2ba05ac001016d 0x403e40af8002 0xb624d802c8003)) (q (w 0x222015c1610055 0xa140158097001a 0xd440b084af003e 0xf405080a305ba) (w 0x960268024801b 0x15942aa80db056d 0xbdc11e840f0bd6 0x58423484670afa)))) (q (q (q (w 0xae1e883c1050a 0x6f404d845900d9 0x11c1428805040a 0xbdc1e0803080db) (w 0x168444f40318b8a 0x22ca03ec4fb104e 0x1f417b80310e4e 0x39c03082d1059e)) (q (w 0x11c1a884af003e 0xa8409d829a803f 0x32a018c421009a 0x1060df80410fe6) (w 0x22030c17902d5 0x2203ec0990106 0x182a004c05100aa 0x182a028c01100f2))) (q (q (w 0x1443294083806a 0x2260b0842480a3 0x164a04bc0510c9d 0x19c069834f012a) (w 0xdc358406786f2 0x48c20381bd048e 0x13b411d887e8133 0x6ec26f409b8e66)) (q (w 0xefc11d878b0a0a 0x48c20383cd006e 0x26409184070136 0x1be0378154806f) (w 0x8a010c0210c15 0x48c04b8407013e 0xa4c45a80368047 0xf0c04c80070a7a))))))) (q (q (q (q (q (w 0x101c308804705be 0x56410a40078246 0x25403882a9041e 0x17c02d804b0292) (w 0x2a424f80570246 0x200c11b8058806f 0x23413e84ad02aa 0xdb41b7807f0932)) (q (w 0xdc04880550012 0x740038057093e 0x8c32b8123080e 0x1e31e80970042) (w 0x17c2004c377012d 0x76095803f010a 0x2bc3f7801500cd 0x15c007809d00a6))) (q (q (w 0xe9c0438005003a 0x101c004805d0c16 0x6c00384af012e 0x1631e8007012e) (w 0x1404b81f70c8d 0x25c1328082800b 0xdbc0394007800a 0xc2f84009814a)) (q (w 0xdec31a80c90102 0x112001c2b3080e 0x2408884070102 0x134001829700d6) (w 0x20c1bd80b30106 0xe0038097000a 0x18cc053803b0c31 0xec01c4009808e)))) (q (q (q (w 0x20a007c047009a 0xa5c00740098012 0xdec01a83ab0106 0x1400380030012) (w 0x17e2001c653012e 0x182c3c281390082 0xe7400881610b72 0xb0431e864f07c2)) (q (w 0x2a43b740058006 0x193c00280078c66 0xd12002c6570006 0x195c002837b0652) (w 0x4430540058006 0x4443c240098c9e 0x1a4323802b00da 0x22401984670c32))) (q (q (w 0x18f42dc8161008e 0x24049839d05d2 0x193c00280030862 0x1e001864f000e) (w 0x18cc000800d0c8d 0x64305868b0752 0x1c13280018006 0x7c3234009800a)) (q (w 0x18cc24f80a90ef2 0x1c00080030012 0x2443194001800a 0x1603780488007) (w 0x1fc107806100f9 0x1e24f80a900ae 0x193c1e988d90d35 0x18a004c0570c32))))) (q (q (q (q (w 0x16c1558839002e 0x22c027807b000a 0x1605480570936 0x1e2006c0010cb1) (w 0x194c319800f84ca 0x3dc05540118042 0xab4355800700ea 0x23c00280a900ae)) (q (w 0x16323800d0022 0x182a003c02d0c09 0x1400680070016 0x2e00080ac800f) (w 0x193a008c3a30121 0x1c32380c101ea 0x12003c005001a 0x1632380070022))) (q (q (w 0x432a800f0c6d 0x3e1b18004800f 0x142008c0790ca5 0x21342fc401586f6) (w 0x2a4319816102d2 0x1dc2238111111e 0x1064080827d01be 0x18f40068015073a)) (q (w 0x182c479864e802b 0x1400a80430ca6 0x9c0098618802f 0x2c42fc803d012a) (w 0x193c0b0860b0052 0x1400080150086 0x2fc00b40138ca6 0x19431940138026)))) (q (q (q (w 0x5402e84ab0756 0x3c009800d0936 0x2fc1d58002801b 0x3c0098015001a) (w 0x5432740038c7a 0x19640168538801b 0x36000800d0006 0x196405481670011)) (q (w 0xc00a80430c66 0xe0008005001a 0xd400140058566 0x1e404986548013) (w 0xc000800b0ca2 0x1400c400b800a 0x140fd8006800b 0xeac1bd8010800f))) (q (q (w 0x240028007016a 0x2a003c00f0006 0x1c018800504ca 0xbc00540058006) (w 0x1962002c0050c9e 0x141bd83ab016a 0x3c00180010012 0x401280028003)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h20 h28 h36 h44 h50 h51 h58 h59 h64 h79 h116 h120 h122 h124 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u52 := (R u116 Z2647 116)
  have u114 := (R u124 (R u120 (R u116 Z2684 116) 120) 124)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4001 u50 50) u114 114)
  have u81 := (R (R Z4002 u50 50) u114 114)
  have u33 := (R (R Z4087 u50 50) u114 114)
  have u97 := (R (R Z4088 u50 50) u114 114)
  have u53 := (R (R Z4142 u50 50) u114 114)
  have u117 := (R (R Z4143 u50 50) u114 114)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s2756142 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1364 u28 28) u59 59),Z2383,Z3924⟩,⟨Z498,Z1557,(R u57 Z2923 57),Z498⟩,⟨(R u79 Z767 79),(R u37 Z1906 37),Z3333,(R u79 Z767 79)⟩,⟨Z1076,(R (R Z2194 u44 44) u59 59),Z3666,Z1076⟩⟩,⟨⟨(R u1 Z102 1),(R u124 Z1427 124),(R u79 Z2418 79),Z4035⟩,⟨Z528,(R u79 Z1589 79),(R u121 Z3037 121),Z528⟩,⟨Z795,(R u37 Z1961 37),Z3488,Z795⟩,⟨(R u21 Z1130 21),(R u124 Z2259 124),Z3746,(R u21 Z1130 21)⟩⟩,⟨⟨(R u20 Z158 20),Z1511,(R (R Z2460 u44 44) u64 64),Z4078⟩,⟨(R (R (R Z588 u10 10) u28 28) u44 44),Z1644,(R Z3155 u117 117),(R (R (R Z588 u10 10) u28 28) u44 44)⟩,⟨Z816,(R Z2035 u56 56),Z3564,Z816⟩,⟨(R Z1206 u56 56),Z2335,Z3810,(R Z1206 u56 56)⟩⟩,⟨⟨(R u79 Z346 79),Z1537,(R u120 Z2794 120),(R u79 Z346 79)⟩,⟨Z671,(R u51 (R u36 Z1775 36) 51),(R Z3237 u59 59),Z671⟩,⟨(R u51 (R u20 Z945 20) 51),(R u121 Z2102 121),Z3616,(R u51 (R u20 Z945 20) 51)⟩,⟨(R u121 Z1268 121),Z2361,Z3880,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1373,Z2390,Z3931⟩,⟨Z502,Z1566,(R u57 Z2927 57),Z502⟩,⟨(R u79 Z773 79),(R u37 Z1913 37),Z3341,(R u79 Z773 79)⟩,⟨(R u21 Z1081 21),Z2205,Z3707,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u124 Z1436 124),Z2425,Z4049⟩,⟨(R u79 Z543 79),(R u79 Z1596 79),(R u124 (R u116 Z3098 116) 124),(R u79 Z543 79)⟩,⟨(R u79 Z804 79),(R u101 Z1986 101),Z3510,(R u79 Z804 79)⟩,⟨(R u85 Z1156 85),(R u124 Z2268 124),Z3758,(R u85 Z1156 85)⟩⟩,⟨⟨Z172,Z1515,(R Z2482 u128 128),Z4122⟩,⟨Z603,(R Z1657 u128 128),(R (R Z3181 u58 58) u64 64),Z603⟩,⟨Z883,Z2052,Z3570,Z883⟩,⟨Z1222,Z2342,Z3823,Z1222⟩⟩,⟨⟨Z404,Z1541,(R u51 Z2824 51),Z404⟩,⟨Z709,(R (R (R Z1815 u97 97) u100 100) u115 115),(R Z3261 u128 128),Z709⟩,⟨Z979,(R (R (R Z2141 u10 10) u44 44) u58 58),Z3632,Z979⟩,⟨(R (R Z1310 u28 28) u58 58),Z2367,Z3885,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1390,Z2409,Z3945⟩,⟨Z506,Z1580,(R u121 Z2938 121),Z506⟩,⟨Z777,(R u101 Z1936 101),Z3432,Z777⟩,⟨(R u85 Z1106 85),Z2220,Z3715,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1475 85),Z2435,Z4056⟩,⟨Z548,Z1601,(R u57 Z3111 57),Z548⟩,⟨(R u79 Z808 79),(R u101 Z1997 101),Z3517,(R u79 Z808 79)⟩,⟨(R u85 Z1168 85),(R u101 Z2304 101),Z3763,(R u85 Z1168 85)⟩⟩,⟨⟨Z284,Z1519,(R Z2487 u128 128),Z4132⟩,⟨Z614,(R u36 Z1727 36),(R (R Z3207 u122 122) u128 128),Z614⟩,⟨(R (R Z908 u17 17) u50 50),(R u57 Z2067 57),Z3577,(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1229 u84 84),Z2346,Z3866,(R Z1229 u84 84)⟩⟩,⟨⟨Z486,Z1545,(R u120 Z2842 120),Z486⟩,⟨Z720,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3319,Z720⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R Z2164 u122 122),Z3653,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩,⟨(R Z1336 u122 122),Z2371,Z3902,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1421,Z2414,(R (R Z3953 u50 50) u114 114)⟩,⟨Z516,(R u79 Z1585 79),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z516⟩,⟨Z791,(R u101 Z1940 101),Z3437,Z791⟩,⟨(R u85 Z1110 85),(R u124 Z2252 124),Z3721,(R u85 Z1110 85)⟩⟩,⟨⟨(R u36 Z150 36),Z1501,Z2450,Z4068⟩,⟨(R u79 Z556 79),(R (R Z1629 u28 28) u64 64),(R u121 Z3137 121),(R u79 Z556 79)⟩,⟨(R u79 Z812 79),(R u36 Z2016 36),Z3524,(R u79 Z812 79)⟩,⟨Z1182,Z2329,Z3787,Z1182⟩⟩,⟨⟨(R u79 Z331 79),Z1530,(R (R (R u51 Z2619 51) u52 52) u59 59),(R (R Z4147 u50 50) u114 114)⟩,⟨(R u79 Z645 79),(R u36 Z1770 36),(R (R Z3232 u59 59) u64 64),(R u79 Z645 79)⟩,⟨Z936,(R u57 Z2080 57),Z3610,Z936⟩,⟨(R u57 Z1245 57),Z2353,Z3875,(R u57 Z1245 57)⟩⟩,⟨⟨Z492,Z1550,(R u120 (R u116 Z2892 116) 120),Z492⟩,⟨(R u79 Z760 79),(R u101 Z1889 101),Z3326,(R u79 Z760 79)⟩,⟨(R u85 Z1060 85),(R Z2169 u122 122),Z3660,(R u85 Z1060 85)⟩,⟨(R Z1340 u122 122),Z2375,(R (R Z3910 u50 50) u114 114),(R Z1340 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1365 u28 28) u59 59),Z2385,Z3925⟩,⟨Z499,Z1558,(R u57 Z2924 57),Z499⟩,⟨(R u79 Z769 79),(R u37 Z1907 37),Z3335,(R u79 Z769 79)⟩,⟨(R u21 Z1077 21),(R (R Z2195 u44 44) u59 59),Z3668,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u124 Z1430 124),Z2420,Z4039⟩,⟨Z532,(R u79 Z1591 79),(R u121 Z3038 121),Z532⟩,⟨Z796,(R u37 Z1969 37),Z3491,Z796⟩,⟨(R u21 Z1131 21),(R u124 Z2261 124),Z3749,(R u21 Z1131 21)⟩⟩,⟨⟨(R u36 Z159 36),Z1512,(R (R Z2461 u44 44) u64 64),Z4114⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R Z1654 u128 128),Z3158,(R (R (R Z589 u10 10) u28 28) u44 44)⟩,⟨Z817,(R u120 Z2045 120),Z3566,Z817⟩,⟨Z1216,Z2336,Z3816,Z1216⟩⟩,⟨⟨Z400,Z1538,(R u120 Z2795 120),Z400⟩,⟨(R Z697 u10 10),(R u51 Z1782 51),(R Z3258 u128 128),(R Z697 u10 10)⟩,⟨(R u51 (R u20 Z946 20) 51),Z2117,Z3618,(R u51 (R u20 Z946 20) 51)⟩,⟨(R u121 Z1271 121),Z2362,Z3881,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1375,Z2394,(R (R Z3932 u50 50) u114 114)⟩,⟨Z503,Z1571,(R u57 Z2928 57),Z503⟩,⟨(R u79 Z774 79),(R u101 Z1932 101),Z3424,(R u79 Z774 79)⟩,⟨(R u21 Z1085 21),Z2217,Z3708,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u124 Z1439 124),(R u79 Z2426 79),Z4050⟩,⟨(R u79 Z544 79),Z1597,(R (R u124 (R Z3101 u122 122) 124) u128 128),(R u79 Z544 79)⟩,⟨(R u79 Z805 79),(R u101 Z1987 101),Z3512,(R u79 Z805 79)⟩,⟨(R u85 Z1157 85),(R Z2271 u100 100),Z3759,(R u85 Z1157 85)⟩⟩,⟨⟨Z178,Z1516,(R Z2484 u128 128),Z4123⟩,⟨Z604,(R Z1658 u128 128),(R (R Z3184 u58 58) u64 64),Z604⟩,⟨(R u20 Z894 20),(R u120 Z2053 120),Z3572,(R u20 Z894 20)⟩,⟨(R u120 Z1223 120),Z2343,Z3830,(R u120 Z1223 120)⟩⟩,⟨⟨Z405,Z1542,(R (R Z2830 u53 53) u56 56),Z405⟩,⟨Z710,(R u36 Z1819 36),(R Z3262 u128 128),Z710⟩,⟨(R (R (R Z985 u81 81) u84 84) u115 115),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3635,(R (R (R Z985 u81 81) u84 84) u115 115)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u58 58),Z2368,Z3886,(R (R (R Z1311 u10 10) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1391,Z2411,Z3950⟩,⟨Z507,(R u79 Z1582 79),(R u121 Z2940 121),Z507⟩,⟨Z788,(R u101 Z1937 101),Z3433,Z788⟩,⟨(R u85 Z1107 85),Z2221,Z3716,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1487 85),Z2437,(R (R Z4057 u50 50) u114 114)⟩,⟨(R u79 Z550 79),Z1606,(R u57 Z3112 57),(R u79 Z550 79)⟩,⟨(R u79 Z809 79),(R u101 Z1998 101),Z3519,(R u79 Z809 79)⟩,⟨(R u85 Z1169 85),(R u101 Z2311 101),Z3764,(R u85 Z1169 85)⟩⟩,⟨⟨Z285,Z1520,(R (R (R u51 Z2615 51) u52 52) u59 59),(R (R Z4133 u50 50) u114 114)⟩,⟨Z615,(R (R Z1737 u33 33) u50 50),(R (R Z3210 u122 122) u128 128),Z615⟩,⟨Z926,(R u57 Z2070 57),Z3578,Z926⟩,⟨Z1235,Z2348,Z3868,Z1235⟩⟩,⟨⟨Z488,Z1546,(R (R Z2858 u115 115) u117 117),Z488⟩,⟨Z723,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3321,Z723⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R Z2166 u122 122),Z3654,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩,⟨(R Z1337 u122 122),Z2372,Z3903,(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1423,(R u79 Z2415 79),Z3959⟩,⟨Z520,Z1586,(R u124 (R u121 Z3026 121) 124),Z520⟩,⟨Z792,Z1958,Z3439,Z792⟩,⟨(R u85 Z1111 85),Z2253,Z3722,(R u85 Z1111 85)⟩⟩,⟨⟨(R u20 Z155 20),Z1503,(R (R Z2456 u44 44) u64 64),Z4070⟩,⟨(R u79 Z557 79),(R (R Z1631 u28 28) u64 64),(R u121 Z3138 121),(R u79 Z557 79)⟩,⟨(R u79 Z813 79),(R u36 Z2018 36),Z3525,(R u79 Z813 79)⟩,⟨(R u20 Z1187 20),Z2330,Z3789,(R u20 Z1187 20)⟩⟩,⟨⟨(R u79 Z334 79),Z1532,Z2753,Z4167⟩,⟨(R u79 Z647 79),(R u51 (R u36 Z1771 36) 51),(R (R Z3233 u59 59) u64 64),(R u79 Z647 79)⟩,⟨(R u20 Z941 20),(R u121 Z2093 121),Z3611,(R u20 Z941 20)⟩,⟨(R u57 Z1248 57),Z2354,Z3876,(R u57 Z1248 57)⟩⟩,⟨⟨Z495,Z1552,(R u120 (R u116 Z2897 116) 120),Z495⟩,⟨(R u79 Z761 79),(R u101 Z1891 101),Z3327,(R u79 Z761 79)⟩,⟨(R u85 Z1062 85),Z2170,Z3661,(R u85 Z1062 85)⟩,⟨Z1341,Z2377,Z3916,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1366 u28 28) u59 59),Z2387,Z3929⟩,⟨Z500,Z1560,(R u57 Z2925 57),Z500⟩,⟨(R u79 Z771 79),(R u37 Z1908 37),Z3337,(R u79 Z771 79)⟩,⟨(R u21 Z1078 21),Z2197,Z3670,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1432,(R u79 Z2421 79),Z4041⟩,⟨(R Z533 u15 15),Z1592,(R u121 Z3041 121),(R Z533 u15 15)⟩,⟨Z797,(R u37 Z1972 37),Z3508,Z797⟩,⟨(R u21 Z1133 21),Z2262,Z3752,(R u21 Z1133 21)⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),Z1513,Z2474,Z4115⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1655 u128 128),(R (R Z3179 u58 58) u64 64),(R (R Z590 u28 28) u44 44)⟩,⟨Z821,Z2046,Z3568,Z821⟩,⟨(R u120 Z1217 120),Z2340,Z3817,(R u120 Z1217 120)⟩⟩,⟨⟨Z401,Z1539,Z2806,Z401⟩,⟨Z702,(R u51 Z1785 51),(R Z3259 u128 128),Z702⟩,⟨(R u51 Z954 51),(R (R Z2138 u44 44) u58 58),Z3619,(R u51 Z954 51)⟩,⟨(R u121 Z1277 121),Z2365,Z3882,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1388,Z2399,Z3939⟩,⟨Z504,(R Z1574 u15 15),(R u121 Z2935 121),Z504⟩,⟨(R u79 Z775 79),(R u101 Z1933 101),Z3425,(R u79 Z775 79)⟩,⟨(R u85 Z1103 85),Z2218,Z3710,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1441 u84 84),(R u79 Z2427 79),Z4054⟩,⟨(R u79 Z545 79),(R u79 Z1598 79),Z3105,(R u79 Z545 79)⟩,⟨(R u79 Z806 79),(R u101 Z1995 101),Z3514,(R u79 Z806 79)⟩,⟨(R u85 Z1159 85),Z2276,Z3760,(R u85 Z1159 85)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z1517,(R Z2485 u128 128),Z4124⟩,⟨Z612,Z1712,(R (R Z3205 u122 122) u128 128),Z612⟩,⟨(R u20 Z895 20),(R u120 Z2057 120),Z3574,(R u20 Z895 20)⟩,⟨(R u120 Z1224 120),Z2344,Z3854,(R u120 Z1224 120)⟩⟩,⟨⟨(R u65 Z434 65),Z1543,(R u120 Z2840 120),(R u65 Z434 65)⟩,⟨Z718,(R u36 Z1822 36),Z3317,Z718⟩,⟨(R u20 Z990 20),Z2147,Z3641,(R u20 Z990 20)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z2369,Z3895,(R (R (R Z1312 u10 10) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1392,(R u79 Z2412 79),Z3951⟩,⟨Z512,Z1583,(R u121 Z2941 121),Z512⟩,⟨Z789,(R u101 Z1938 101),Z3434,Z789⟩,⟨(R u85 Z1108 85),Z2222,Z3718,(R u85 Z1108 85)⟩⟩,⟨⟨Z141,Z1496,Z2439,Z4063⟩,⟨Z554,(R Z1627 u28 28),(R u57 Z3118 57),Z554⟩,⟨(R u79 Z810 79),Z2009,Z3521,(R u79 Z810 79)⟩,⟨(R u85 Z1170 85),(R u101 Z2316 101),Z3784,(R u85 Z1170 85)⟩⟩,⟨⟨Z287,Z1527,(R (R (R u51 Z2616 51) u52 52) u59 59),Z4140⟩,⟨Z616,(R (R (R Z1761 u97 97) u100 100) u114 114),Z3211,Z616⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),(R u57 Z2074 57),Z3579,(R (R (R Z932 u81 81) u84 84) u114 114)⟩,⟨(R u57 Z1239 57),Z2349,Z3873,(R u57 Z1239 57)⟩⟩,⟨⟨Z489,Z1547,(R u120 (R u116 Z2886 116) 120),Z489⟩,⟨(R u79 Z756 79),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3322,(R u79 Z756 79)⟩,⟨(R u21 Z1046 21),(R Z2167 u122 122),Z3656,(R u21 Z1046 21)⟩,⟨(R Z1338 u122 122),Z2373,Z3907,(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u124 Z1424 124),Z2416,Z3960⟩,⟨Z521,(R u79 Z1587 79),(R u124 (R u121 Z3028 121) 124),Z521⟩,⟨Z793,(R u37 Z1959 37),Z3456,Z793⟩,⟨Z1128,(R u124 Z2255 124),Z3724,Z1128⟩⟩,⟨⟨(R u36 Z156 36),Z1504,(R Z2457 u44 44),(R (R Z4071 u50 50) u114 114)⟩,⟨Z558,(R (R Z1632 u28 28) u64 64),(R u121 Z3143 121),Z558⟩,⟨Z814,(R u36 Z2022 36),Z3545,Z814⟩,⟨(R u20 Z1193 20),Z2332,Z3791,(R u20 Z1193 20)⟩⟩,⟨⟨(R u79 Z343 79),Z1533,(R (R (R Z2776 u50 50) u53 53) u56 56),(R u79 Z343 79)⟩,⟨(R u79 Z648 79),(R u51 (R u36 Z1773 36) 51),(R (R Z3234 u59 59) u64 64),(R u79 Z648 79)⟩,⟨(R u51 (R u20 Z943 20) 51),(R u121 Z2096 121),Z3614,(R u51 (R u20 Z943 20) 51)⟩,⟨(R u57 Z1251 57),Z2356,Z3878,(R u57 Z1251 57)⟩⟩,⟨⟨Z496,Z1553,(R u120 (R u116 Z2898 116) 120),Z496⟩,⟨(R u79 Z762 79),(R u101 Z1895 101),Z3328,(R u79 Z762 79)⟩,⟨(R u85 Z1066 85),(R (R Z2191 u44 44) u59 59),Z3663,(R u85 Z1066 85)⟩,⟨Z1358,Z2380,Z3918,Z1358⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1367 u59 59),Z2388,Z3930⟩,⟨Z501,Z1562,(R u57 Z2926 57),Z501⟩,⟨(R u79 Z772 79),(R u37 Z1910 37),Z3339,(R u79 Z772 79)⟩,⟨(R u21 Z1080 21),Z2203,Z3689,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u124 Z1433 124),(R u79 Z2424 79),(R (R Z4042 u50 50) u114 114)⟩,⟨(R u79 Z539 79),(R u79 Z1595 79),(R u124 (R u116 Z3087 116) 124),(R u79 Z539 79)⟩,⟨(R Z801 u15 15),(R u101 Z1985 101),Z3509,(R Z801 u15 15)⟩,⟨(R u21 Z1144 21),(R u124 Z2265 124),Z3756,(R u21 Z1144 21)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),Z1514,Z2476,(R (R Z4116 u50 50) u114 114)⟩,⟨(R (R (R Z591 u10 10) u28 28) u44 44),(R Z1656 u128 128),(R (R Z3180 u58 58) u64 64),(R (R (R Z591 u10 10) u28 28) u44 44)⟩,⟨Z822,(R u120 Z2051 120),Z3569,Z822⟩,⟨(R u120 Z1218 120),Z2341,Z3820,(R u120 Z1218 120)⟩⟩,⟨⟨Z403,Z1540,(R u51 Z2823 51),Z403⟩,⟨Z705,(R (R (R Z1814 u97 97) u100 100) u115 115),(R Z3260 u128 128),Z705⟩,⟨(R u51 Z956 51),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3620,(R u51 Z956 51)⟩,⟨Z1288,Z2366,Z3883,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1389,(R Z2404 u15 15),Z3944⟩,⟨Z505,(R Z1577 u15 15),(R u121 Z2937 121),Z505⟩,⟨(R u79 Z776 79),(R u101 Z1934 101),Z3428,(R u79 Z776 79)⟩,⟨(R u85 Z1104 85),Z2219,Z3713,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1449 21),(R u79 Z2428 79),Z4055⟩,⟨Z546,(R u79 Z1599 79),(R u57 Z3106 57),Z546⟩,⟨(R u79 Z807 79),(R u101 Z1996 101),Z3515,(R u79 Z807 79)⟩,⟨(R u85 Z1166 85),(R u37 Z2278 37),Z3762,(R u85 Z1166 85)⟩⟩,⟨⟨Z247,Z1518,(R Z2486 u128 128),(R (R Z4125 u50 50) u114 114)⟩,⟨Z613,(R u36 Z1723 36),(R (R Z3206 u122 122) u128 128),Z613⟩,⟨(R u20 Z897 20),Z2064,Z3575,(R u20 Z897 20)⟩,⟨(R u120 Z1228 120),Z2345,Z3861,(R u120 Z1228 120)⟩⟩,⟨⟨Z455,Z1544,(R u120 Z2841 120),Z455⟩,⟨Z719,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3318,Z719⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),Z2156,Z3652,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u58 58),Z2370,Z3896,(R (R (R Z1314 u10 10) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1393,Z2413,Z3952⟩,⟨Z515,Z1584,(R u121 Z2944 121),Z515⟩,⟨Z790,(R u101 Z1939 101),Z3436,Z790⟩,⟨(R u85 Z1109 85),Z2250,Z3719,(R u85 Z1109 85)⟩⟩,⟨⟨(R u20 Z149 20),Z1500,Z2444,Z4064⟩,⟨(R u79 Z555 79),(R (R Z1628 u28 28) u64 64),(R u121 Z3132 121),(R u79 Z555 79)⟩,⟨(R u79 Z811 79),Z2011,Z3522,(R u79 Z811 79)⟩,⟨Z1180,Z2325,Z3786,Z1180⟩⟩,⟨⟨Z288,Z1529,(R (R (R u51 Z2618 51) u52 52) u59 59),(R (R Z4146 u50 50) u114 114)⟩,⟨Z617,Z1765,Z3231,Z617⟩,⟨(R (R (R Z933 u81 81) u84 84) u114 114),(R u57 Z2076 57),Z3608,(R (R (R Z933 u81 81) u84 84) u114 114)⟩,⟨(R u57 Z1242 57),Z2351,Z3874,(R u57 Z1242 57)⟩⟩,⟨⟨Z491,Z1549,(R u120 Z2889 120),Z491⟩,⟨(R u79 Z757 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3325,(R u79 Z757 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2168 u122 122),Z3658,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1339 u122 122),Z2374,Z3909,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1426,(R u79 Z2417 79),Z4034⟩,⟨Z522,Z1588,(R u124 (R u121 Z3029 121) 124),Z522⟩,⟨Z794,(R u37 Z1960 37),Z3471,Z794⟩,⟨Z1129,Z2256,Z3742,Z1129⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),Z1507,(R (R Z2458 u44 44) u64 64),Z4077⟩,⟨Z565,Z1634,(R u121 Z3144 121),Z565⟩,⟨Z815,(R u36 Z2029 36),Z3563,Z815⟩,⟨(R u20 Z1199 20),Z2333,Z3792,(R u20 Z1199 20)⟩⟩,⟨⟨(R u79 Z344 79),Z1536,(R u120 Z2793 120),(R u79 Z344 79)⟩,⟨(R Z669 u69 69),(R u36 Z1774 36),(R (R Z3236 u59 59) u64 64),(R Z669 u69 69)⟩,⟨(R u20 Z944 20),(R u121 Z2100 121),Z3615,(R u20 Z944 20)⟩,⟨(R u121 Z1265 121),Z2358,Z3879,(R u121 Z1265 121)⟩⟩,⟨⟨Z497,Z1554,(R (R u120 Z2909 120) u128 128),Z497⟩,⟨(R u79 Z763 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3331,(R u79 Z763 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2193 u44 44) u59 59),Z3665,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2382,Z3923,(R (R Z1363 u28 28) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
