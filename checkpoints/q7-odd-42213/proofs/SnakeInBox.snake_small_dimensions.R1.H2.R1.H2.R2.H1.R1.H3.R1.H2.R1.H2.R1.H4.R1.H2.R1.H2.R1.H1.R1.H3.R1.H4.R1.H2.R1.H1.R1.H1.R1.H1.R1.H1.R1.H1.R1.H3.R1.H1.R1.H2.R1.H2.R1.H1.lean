import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2695528 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 57349) (lf 57349)) (lf 99517145063557) (lf 12953559217) (lf 128108608413863)) (node (node (lf 756683911430455428) (lf 116558433779736) (lf 756683911430455428) (lf 756683911430455428)) (lf 3984766962290204639244) (lf 5302181903) (lf 131957436039342)) (node (node (lf 117108257235091) (lf 138552693194836) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 117112082825364) (lf 138555311210682)) (node (lf 10403094669) (lf 1116998272919437480) (lf 6510338135) (lf 3326229))) (node (node (node (lf 4630814725) (lf 3195229) (lf 4630814725) (lf 4630814725)) (lf 56628540203047) (lf 125358554316997) (lf 132506789388457)) (node (node (lf 96216999387271) (lf 126455112319016) (lf 96216999387271) (lf 96216999387271)) (lf 3154436111) (lf 62128917192783) (lf 141303419347177)) (node (node (lf 47830433718291) (lf 131956831289446) (lf 47830433718291) (lf 47830433718291)) (lf 33538661834789) (lf 9076798002144061571270) (lf 140754468946108)) (node (lf 14966546575) (lf 12550824091) (lf 53332689952801) (lf 3277089))) (node (node (node (lf 2617319431) (lf 3195245) (lf 2617319431) (lf 2617319431)) (lf 26940786663461) (lf 126457663250566) (lf 13429788193594314358828)) (node (node (lf 6493974569610265067656) (lf 1490998) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941189333009) (lf 1080987069898670284) (lf 67076786634802)) (node (lf 118207768879239) (lf 3691397158) (lf 1008925627905638552) (lf 141303956250817)) (node (lf 1319065) (lf 12953559227) (lf 1859683) (lf 3195179))) (node (node (node (lf 1122313) (lf 100065222246416) (lf 1122313) (lf 1122313)) (lf 385069) (lf 7315628109) (lf 1135037413527748780)) (node (node (lf 12013723795) (lf 136352327729216) (lf 12013723795) (lf 12013723795)) (lf 97318524493969) (lf 14430134419) (lf 16577781943)) (node (lf 17593863946248) (lf 12953510041) (lf 53332555817045) (lf 3350935)) (node (lf 123708011454617) (lf 12953575611) (lf 130307497435301) (lf 3277117)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (lf 125906229436549) (lf 17248559265) (lf 9076870068535266394278)) (node (node (lf 1155085) (lf 126454038577176) (lf 1155085) (lf 1155085)) (lf 15906250925) (lf 4058707078566841466894) (lf 62129856946225)) (node (node (lf 10268876933) (lf 131955757547606) (lf 10268876933) (lf 10268876933)) (lf 3959873587) (lf 52232641470487) (lf 68726792364093)) (node (lf 87971266199692) (lf 1116998272785121432) (lf 12913153249393756520526) (lf 3277079))) (node (node (node (lf 11074084997) (lf 3342685) (lf 11074084997) (lf 11074084997)) (lf 10847144912193109417990) (lf 1630279) (lf 1117020816129425576)) (node (node (lf 113811198713999) (lf 100067638165556) (lf 113811198713999) (lf 113811198713999)) (lf 12819243183) (lf 53331750395921) (lf 9445818464107210014928)) (node (node (lf 47832446984211) (lf 138554572243056) (lf 47832446984211) (lf 47832446984211)) (lf 32988906012708) (lf 9076798002144061472918) (lf 8188182622)) (node (lf 999903581619568790) (lf 35738222026805) (lf 53332622934048) (lf 3195173))) (node (node (node (lf 4764917767) (lf 3162479) (lf 4764917767) (lf 4764917767)) (lf 26391030841380) (lf 181425459019852) (lf 139104396091621)) (node (node (lf 7674638256168252850312) (lf 125356540198966) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416605737) (lf 1080987069898653840) (lf 2023603)) (node (lf 118209782145171) (lf 12819292339) (lf 6376104027) (lf 1157563659344281792)) (node (lf 10805780625) (lf 16980091067) (lf 1876069) (lf 3326251))) (node (node (node (lf 22541666164741) (lf 117657408552976) (lf 22541666164741) (lf 22541666164741)) (lf 1433773) (lf 15906513101) (lf 62129856897071)) (node (node (lf 1220629) (lf 1835104) (lf 1220629) (lf 1220629)) (lf 132503030849681) (lf 51132995510293) (lf 17249018089)) (node (lf 14563877001) (lf 16711606425) (lf 68725987057749) (lf 3326217)) (node (lf 55528357437477) (lf 12819325111) (lf 1062975421309026468) (lf 3178821)))) (node (node (node (node (lf 1089541) (lf 3293521) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 46734412128261) (lf 9076870067985174806694)) (node (node (lf 11611021453) (lf 98967321215016) (lf 11611021453) (lf 11611021453)) (lf 12684992653) (lf 14027448463) (lf 62129789829168)) (node (node (lf 117108257235077) (lf 126458870415456) (lf 117108257235077) (lf 117108257235077)) (lf 12282405043) (lf 47834259308566) (lf 563017030879117372)) (node (lf 103364831641740) (lf 8254890043) (lf 15101321431) (lf 3195163))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (lf 127004935774343) (lf 1468220762757849094) (lf 68727060930661)) (node (node (lf 927837190414786694) (lf 117659824472116) (lf 927837190414786694) (lf 927837190414786694)) (lf 11745419407) (lf 12396716473473078771728) (lf 9445818464106941382832)) (node (lf 10256777044238822162438) (lf 12148170917) (lf 119311441764505) (lf 901214)) (node (lf 1318945) (lf 68723839311925) (lf 123710025179297) (lf 3326245))) (node (node (node (lf 11208302727) (lf 3309935) (lf 11208302727) (lf 11208302727)) (lf 11342766245) (lf 14631420108) (lf 139104396091565)) (node (node (lf 3422724115) (lf 138550679928886) (lf 3422724115) (lf 3422724115)) (lf 62126769446957) (lf 5704933395) (lf 1859795)) (node (lf 118209782145159) (lf 16577454263) (lf 8255168603) (lf 3187075)) (node (lf 15100813457) (lf 139101174472877) (lf 59930162274341) (lf 3309873))) (node (node (node (lf 9740061028098481635332) (lf 131951059927056) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1417261) (lf 15906480269) (lf 7449927727)) (node (node (lf 29138736029701) (lf 2031736) (lf 29138736029701) (lf 29138736029701)) (lf 106114751766673) (lf 50583239688212) (lf 1024123)) (node (lf 155037179535378) (lf 12148088985) (lf 12839492374438441861204) (lf 3326221)) (node (lf 29140078338053) (lf 35738221944865) (lf 61029808365607) (lf 3293509)))) (node (node (node (node (lf 1409392645) (lf 3277139) (lf 1409392645) (lf 1409392645)) (lf 30239321546759) (lf 125908377247941) (lf 136905372803303)) (node (node (lf 13758734477) (lf 116559507521576) (lf 13758734477) (lf 13758734477)) (lf 1433647) (lf 16040845519) (lf 141303419363565)) (node (node (lf 14295670933) (lf 126459138850916) (lf 14295670933) (lf 14295670933)) (lf 12282388627) (lf 119311441649815) (lf 139105067180221)) (node (lf 14966595735) (lf 12685107355) (lf 1008928926708973774) (lf 3326235))) (node (node (node (lf 7231862348606289805445) (lf 3228003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875298439) (lf 127007486173319) (lf 68727060930605)) (node (node (lf 2951623176328392572936) (lf 131953475846196) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 16040452239) (lf 132506252353741) (lf 1007667)) (node (lf 10268893319) (lf 12148056213) (lf 136904298930389) (lf 141304224686305)) (node (lf 53330676293649) (lf 11658900736126696767540) (lf 1153045214564909216) (lf 3260711))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (lf 15637749925) (lf 7315529805) (lf 130307497500845)) (node (node (lf 3025491222364862709779) (lf 123158187999296) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 62126769446929) (lf 14430150867) (lf 16712130791)) (node (lf 18143619768329) (lf 12282405033) (lf 14967070875) (lf 3260675)) (node (lf 15100813465) (lf 16980091061) (lf 59380406452260) (lf 3309875))) (node (node (node (lf 84122371432581) (lf 98966247473176) (lf 84122371432581) (lf 84122371432581)) (lf 4094009381) (lf 6376005711) (lf 132507192058031)) (node (node (lf 10182836929063844724740) (lf 125358553464916) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 132504104607913) (lf 119311307415701) (lf 1007675)) (node (lf 1794203) (lf 16711688361) (lf 1826911) (lf 3195157)) (node (lf 10773348923201055662084) (lf 4362469408) (lf 56631426072614) (lf 3227975))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 155653) (lf 155653)) (lf 125906229469349) (lf 12953559201) (lf 127008828350631)) (node (node (lf 756688309476966532) (lf 117657945423896) (lf 756688309476966532) (lf 756688309476966532)) (lf 11879686309) (lf 7449862223) (lf 131407076245678)) (node (node (lf 12147925139) (lf 123159664394326) (lf 12147925139) (lf 12147925139)) (lf 3691421747) (lf 118761551593620) (lf 2072701)) (node (lf 12684845205) (lf 1116998272919437464) (lf 6510338127) (lf 3162391))) (node (node (node (lf 2508919334607006007301) (lf 3244381) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 56628540137479) (lf 116561924366468) (lf 136904835899561)) (node (node (lf 113809185431687) (lf 131952670539816) (lf 113809185431687) (lf 113809185431687)) (lf 7449468967) (lf 53331750412305) (lf 141303419347153)) (node (node (lf 30238247673863) (lf 136354877866086) (lf 30238247673863) (lf 30238247673863)) (lf 33538661834773) (lf 8191327264458147414166) (lf 139105000063164)) (node (lf 14966841499) (lf 16845856923) (lf 53332555735073) (lf 3293473))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (lf 22542605918217) (lf 647245) (lf 13429734148748914294828)) (node (node (lf 7674566190327676371080) (lf 116560447045686) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695688745) (lf 1008921229322190992) (lf 2056439)) (node (lf 118209782161559) (lf 3691397142) (lf 1117012018962530456) (lf 141303956119745)) (node (lf 1319057) (lf 139101174472891) (lf 6913040483) (lf 3244331))) (node (node (node (lf 13745036271623) (lf 105562780467216) (lf 13745036271623) (lf 13745036271623)) (lf 483373) (lf 6241755149) (lf 1957999)) (node (node (lf 12013756563) (lf 138551351017536) (lf 12013756563) (lf 12013756563)) (lf 132503030849705) (lf 981902380739747986) (lf 16577650871)) (node (lf 17593863929864) (lf 16711688375) (lf 68725987057755) (lf 3178761)) (node (lf 123708011454609) (lf 106115691372719) (lf 1062977070778040516) (lf 3309885)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (lf 810742502202318980) (lf 9445602264933595480224) (lf 8781695141208057757862)) (node (node (lf 1207006482650996740) (lf 131951596797976) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 12684992677) (lf 14027448519) (lf 62129856716849)) (node (node (lf 12147957909) (lf 136353804124246) (lf 12147957909) (lf 12147957909)) (lf 3691405331) (lf 52232641372183) (lf 68727664902236)) (node (lf 103364831690900) (lf 1531963) (lf 123710025195735) (lf 3293463))) (node (node (node (lf 13221568645) (lf 3211615) (lf 13221568645) (lf 13221568645)) (lf 96218610196615) (lf 56630687948871) (lf 1117024664621465768)) (node (node (lf 11745222791) (lf 105565196386356) (lf 11745222791) (lf 11745222791)) (lf 11879702671) (lf 62128917192721) (lf 9445818464107210014896)) (node (node (lf 47832446984199) (lf 138555109113976) (lf 47832446984199) (lf 47832446984199)) (lf 32988906012692) (lf 9076798001593970114710) (lf 999534)) (node (lf 999903581619568782) (lf 68723839311931) (lf 53332622835744) (lf 3227941))) (node (node (node (lf 4765048839) (lf 3211631) (lf 4765048839) (lf 4765048839)) (lf 22542538801160) (lf 1695949) (lf 132507057823949)) (node (node (lf 7674638256168252833928) (lf 126456051843126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055115281) (lf 1728595) (lf 2056419)) (node (lf 12282159239) (lf 12282388647) (lf 6241869907) (lf 1157563658807279808)) (node (lf 12953329817) (lf 12953559221) (lf 59930162520133) (lf 3178801))) (node (node (node (lf 22541666230281) (lf 123154966773776) (lf 22541666230281) (lf 22541666230281)) (lf 1532077) (lf 14027432077) (lf 7584211023)) (node (node (lf 29138736029715) (lf 1867876) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766697) (lf 50583239802948) (lf 17249018073)) (node (lf 7969714099905612644488) (lf 12953493673) (lf 68725987057741) (lf 3178765)) (node (lf 29139809902597) (lf 12819292335) (lf 1062977070777794724) (lf 3195205)))) (node (node (node (node (lf 1409359877) (lf 3342673) (lf 1409359877) (lf 1409359877)) (lf 30239724216359) (lf 55531042021381) (lf 132506789404901)) (node (node (lf 13758505101) (lf 100066832859176) (lf 13758505101) (lf 13758505101)) (lf 15906349229) (lf 14966972615) (lf 508967238280806448)) (node (node (lf 117110136316053) (lf 131956428636256) (lf 117110136316053) (lf 117110136316053)) (lf 12550840499) (lf 51682885550102) (lf 563017030879117372)) (node (lf 12819112091) (lf 3959840795) (lf 15101321423) (lf 3244315))) (node (node (node (lf 11074183301) (lf 3342687) (lf 11074183301) (lf 11074183301)) (lf 100617059360903) (lf 1468229558850871302) (lf 62129722662989)) (node (node (lf 44532435656713) (lf 123157382692916) (lf 44532435656713) (lf 44532435656713)) (lf 16040452263) (lf 132506252353743) (lf 9445818463007429755056)) (node (lf 10268893331) (lf 12148170901) (lf 136904298930391) (lf 141304224751857)) (node (lf 35736342700049) (lf 68723839311917) (lf 123709622460577) (lf 3162407))) (node (node (node (lf 13355786375) (lf 3342703) (lf 13355786375) (lf 13355786375)) (lf 11879653543) (lf 1679437) (lf 132507057627309)) (node (node (lf 1812127763) (lf 1572928) (lf 1812127763) (lf 1812127763)) (lf 35737416572945) (lf 6107619411) (lf 1859763)) (node (lf 1253401) (lf 12282290327) (lf 4501428942933745877018) (lf 3195139)) (node (lf 15101075617) (lf 16980123837) (lf 59380406698052) (lf 3326257))) (node (node (node (lf 84122371432583) (lf 136349106503696) (lf 84122371432583) (lf 84122371432583)) (lf 3288703013) (lf 1062963875027648652) (lf 7449731119)) (node (node (lf 46730922074117) (lf 2064508) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607917) (lf 119311307530437) (lf 8389615707)) (node (lf 155037179789339) (lf 16711590057) (lf 12839492374438441861196) (lf 3211535)) (node (lf 55528894341157) (lf 35738154827808) (lf 61029808136231) (lf 3342661)))) (node (node (node (node (lf 2483134469) (lf 3293523) (lf 2483134469) (lf 2483134469)) (lf 56628540153895) (lf 117111747289221) (lf 132506789404841)) (node (node (lf 918828891648401540) (lf 117659019165736) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719399) (lf 16040714383) (lf 132507192107217)) (node (node (lf 117110136283269) (lf 131956697071716) (lf 117110136283269) (lf 117110136283269)) (lf 12550824083) (lf 122609976631495) (lf 141304224653501)) (node (lf 10403111055) (lf 16845873339) (lf 1843297) (lf 3178785))) (node (node (node (lf 1105927) (lf 3309923) (lf 1105927) (lf 1105927)) (lf 819750800968704134) (lf 127008023044231) (lf 62129722466349)) (node (node (lf 2951695233922430500872) (lf 136351522422836) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 8781505959783715618958) (lf 123709085556881) (lf 811091)) (node (lf 12282175639) (lf 846776247694688404) (lf 123709622493337) (lf 141304224686273)) (node (lf 1297089471455625232) (lf 11658900736126696767532) (lf 1153045214564843680) (lf 3309863))) (node (node (node (lf 13355901063) (lf 83572547584016) (lf 13355901063) (lf 13355901063)) (lf 15637815465) (lf 6241755205) (lf 139104127393965)) (node (node (lf 10134659219) (lf 125357211287616) (lf 10134659219) (lf 10134659219)) (lf 91882494582086001678942224) (lf 14698586323) (lf 16712130775)) (node (lf 18143619751945) (lf 12282405017) (lf 14698569883) (lf 3293443)) (node (lf 12953329809) (lf 16980091053) (lf 130307766132933) (lf 3326259))) (node (node (node (lf 92918464454789) (lf 100065759117336) (lf 92918464454789) (lf 92918464454789)) (lf 7315234853) (lf 7449747535) (lf 132507191861423)) (node (node (lf 10182981044251920580612) (lf 126458065109076) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 132503030800529) (lf 118761551708356) (lf 16980599003)) (node (lf 12550627475) (lf 16711688345) (lf 53332690034775) (lf 3227925)) (node (lf 10773348927599370608644) (lf 35738154827808) (lf 60480052314150) (lf 3293511))))) (node (node (node (node (node (lf 155655) (lf 3260747) (lf 155655) (lf 155655)) (lf 125905424130181) (lf 17248559293) (lf 131407143297191)) (node (node (lf 756688309946753158) (lf 123155503644696) (lf 756688309946753158) (lf 756688309946753158)) (lf 12685025453) (lf 6375989263) (lf 1974385)) (node (node (lf 14295408787) (lf 125358687682646) (lf 14295408787) (lf 14295408787)) (lf 3959857203) (lf 1761367) (lf 68727732019293)) (node (lf 12684845197) (lf 1116992775226982552) (lf 6376087639) (lf 3211543))) (node (node (node (lf 9463472261) (lf 3277149) (lf 9463472261) (lf 9463472261)) (lf 10846928735012546469894) (lf 125358017388676) (lf 136905372803241)) (node (node (lf 11745239183) (lf 136350717116456) (lf 11745239183) (lf 11745239183)) (lf 495422350444249102) (lf 62127843434513) (lf 141303419347121)) (node (node (lf 47830433718279) (lf 138553901154406) (lf 47830433718279) (lf 47830433718279)) (lf 29140480991253) (lf 9076798002144061571222) (lf 140754468831420)) (node (lf 855771900466610318) (lf 9224227824150620029082) (lf 53332622934096) (lf 3326241))) (node (node (node (lf 1543626759) (lf 3309933) (lf 1543626759) (lf 1543626759)) (lf 26940786663433) (lf 745549) (lf 13429788193594314162220)) (node (node (lf 7674638247921714299016) (lf 117659958689846) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622097) (lf 1080978823360118928) (lf 2023651)) (node (lf 12282159251) (lf 30239925518358) (lf 1117015867454570648) (lf 141303419248833)) (node (lf 1581217) (lf 12685107381) (lf 194620404039779) (lf 3260715))) (node (node (node (lf 22541666164743) (lf 1179664) (lf 22541666164743) (lf 22541666164743)) (lf 483375) (lf 3984911095072614285324) (lf 7584211047)) (node (node (lf 14161240211) (lf 1736788) (lf 14161240211) (lf 14161240211)) (lf 106114751783057) (lf 1744981) (lf 2039929)) (node (lf 14563877015) (lf 12282306713) (lf 68725718605909) (lf 3211529)) (node (lf 1351717) (lf 12953575607) (lf 1062977070778040484) (lf 3326269)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (lf 1026915284316102788) (lf 1613893) (lf 9076843046387410583718)) (node (node (lf 1207006484530044932) (lf 136349643374616) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 11611185293) (lf 14966989007) (lf 62129722499121)) (node (node (lf 14295441557) (lf 138552827412566) (lf 14295441557) (lf 14295441557)) (lf 3959840787) (lf 51682885648454) (lf 68727664902204)) (node (lf 103364831690892) (lf 4094124083) (lf 15101321435) (lf 3326231))) (node (node (node (lf 10000375941) (lf 3244383) (lf 10000375941) (lf 10000375941)) (lf 127005338443943) (lf 56630687883271) (lf 1117024664621449384)) (node (node (lf 13892706439) (lf 1474612) (lf 13892706439) (lf 13892706439)) (lf 16040468655) (lf 12396644407632502292496) (lf 8892402629997261095088)) (node (lf 10256632912558071889926) (lf 29140413874196) (lf 123709622509781) (lf 999518)) (node (lf 999903581619536014) (lf 68723570860085) (lf 53332488618016) (lf 3260709))) (node (node (node (lf 2582715319200744800263) (lf 3244399) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 26391030841352) (lf 1794253) (lf 132507057823917)) (node (node (lf 1543675923) (lf 131953610063926) (lf 1543675923) (lf 1543675923)) (lf 62125695672361) (lf 5839167571) (lf 2056403)) (node (lf 14429642887) (lf 12819292327) (lf 8255152219) (lf 1157561459784024256)) (node (lf 15100813465) (lf 139101174472885) (lf 59930162520101) (lf 3211569))) (node (node (node (lf 9739988966106397196292) (lf 125353990062096) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1532079) (lf 15906480325) (lf 7584210991)) (node (node (lf 46730922074131) (lf 1884262) (lf 46730922074131) (lf 46730922074131)) (lf 97318390276241) (lf 50583239802900) (lf 1153058410315186392)) (node (lf 1269787) (lf 12953493657) (lf 68725718556749) (lf 3244301)) (node (lf 55528894308389) (lf 864796144299327662) (lf 1892455) (lf 3227973)))) (node (node (node (node (lf 2483101701) (lf 3162451) (lf 2483101701) (lf 2483101701)) (lf 25841275035655) (lf 1459212463857246212) (lf 136904835916005)) (node (node (lf 11610988677) (lf 105564391079976) (lf 11610988677) (lf 11610988677)) (lf 15906218125) (lf 16040714439) (lf 62129789599792)) (node (node (lf 12147925125) (lf 136354475212896) (lf 12147925125) (lf 12147925125)) (lf 12148170899) (lf 119311441748167) (lf 68726725247036)) (node (lf 14966595739) (lf 549472143847866394) (lf 14967070935) (lf 3277083))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13221666949) (lf 13221666949)) (lf 127005875364007) (lf 127008023109831) (lf 62129722662957)) (node (node (lf 44533509398537) (lf 125356405981236) (lf 44533509398537) (lf 44533509398537)) (lf 12819226767) (lf 123709085573265) (lf 1007715)) (node (lf 100615582834835) (lf 12685058213) (lf 123709622509721) (lf 141304224751841)) (node (lf 53328528744465) (lf 68723570810925) (lf 1153045214564909264) (lf 3211559))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (lf 15637749927) (lf 5436448837) (lf 139104127590605)) (node (node (lf 3422740499) (lf 116561118134336) (lf 3422740499) (lf 3422740499)) (lf 62126769446953) (lf 5839151123) (lf 1728691)) (node (lf 18143619768341) (lf 9076653868811560468630) (lf 14967070931) (lf 3227907)) (node (lf 10805780625) (lf 12685058221) (lf 59380406698020) (lf 3162419))) (node (node (node (lf 92918464454791) (lf 138548129792016) (lf 92918464454791) (lf 92918464454791)) (lf 4094042157) (lf 1695823) (lf 13503521126143398363182)) (node (node (lf 46732801155093) (lf 117661971955796) (lf 46732801155093) (lf 46732801155093)) (lf 132503030833297) (lf 119311307530389) (lf 8389615675)) (node (lf 1269907) (lf 16711590041) (lf 12839492372788973043788) (lf 3244303)) (node (lf 55528894275589) (lf 4362567728) (lf 60480052543558) (lf 3162439)))) (node (node (node (node (lf 2483200005) (lf 3342675) (lf 2483200005) (lf 2483200005)) (lf 56627600613383) (lf 125907840311429) (lf 136904835915945)) (node (node (lf 1216014783430647814) (lf 123156577386536) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 3288719375) (lf 8781650092566125265038) (lf 141303419363561)) (node (node (lf 1237015) (lf 136354743648356) (lf 1237015) (lf 1237015)) (lf 837769598330101906) (lf 118211661586583) (lf 140754468946156)) (node (lf 14966546583) (lf 12819325083) (lf 53332690051153) (lf 3211553))) (node (node (node (lf 1006706695) (lf 3342691) (lf 1006706695) (lf 1006706695)) (lf 1035923583082487942) (lf 126458200178887) (lf 68726792429645)) (node (node (lf 2951695242168969052172) (lf 138550545711156) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1450033) (lf 132505178579089) (lf 811059)) (node (lf 14429659287) (lf 1499191) (lf 136903762026649) (lf 141304224555201)) (node (lf 1297089473536073752) (lf 11658900734477227950124) (lf 9445746397715736690848) (lf 3326247))) (node (node (node (lf 13356032135) (lf 92368640737296) (lf 13356032135) (lf 13356032135)) (lf 15637749897) (lf 7315497029) (lf 1080994217999302828)) (node (node (lf 10403094675) (lf 126456722931776) (lf 10403094675) (lf 10403094675)) (lf 91882494649641645491191824) (lf 14295916691) (lf 16712130743)) (node (lf 17593863946260) (lf 16711606453) (lf 16846119067) (lf 3318163)) (node (lf 15100813457) (lf 9298023808194401697964) (lf 130307766132901) (lf 3178813))) (node (node (node (lf 92919001325701) (lf 105563317338136) (lf 92919001325701) (lf 92919001325701)) (lf 4094009357) (lf 6375989319) (lf 131407143362735)) (node (node (lf 10182981059645083369476) (lf 131955623329876) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 132504104607889) (lf 118761551708308) (lf 16980598971)) (node (lf 10805797013) (lf 16711491737) (lf 6510338139) (lf 3277077)) (node (lf 95119098552453) (lf 12953575601) (lf 128108608643271) (lf 3342663))))) (node (node (node (node (node (lf 141838207991812) (lf 3293515) (lf 141838207991812) (lf 141838207991812)) (lf 125906229502117) (lf 17248559281) (lf 9076870068535266394310)) (node (node (lf 756688309946753156) (lf 125354526933016) (lf 756688309946753156) (lf 756688309946753156)) (lf 11879686285) (lf 7449731087) (lf 62129856946257)) (node (node (lf 117110136283283) (lf 126458199326806) (lf 117110136283283) (lf 117110136283283)) (lf 3557187603) (lf 52232641470535) (lf 68727731888189)) (node (lf 12684894357) (lf 1116998272919339160) (lf 6376054863) (lf 3227927))) (node (node (node (lf 10000343173) (lf 3293533) (lf 10000343173) (lf 10000343173)) (lf 10847144907794660253702) (lf 125358554259588) (lf 1080992019110461608)) (node (node (lf 13892722831) (lf 138549740404776) (lf 13892722831) (lf 13892722831)) (lf 11879702695) (lf 62128917192781) (lf 132507057660081)) (node (node (lf 47832447000599) (lf 136355548954736) (lf 47832447000599) (lf 47832447000599)) (lf 33538661720085) (lf 9076770979996205891734) (lf 8255299679)) (node (lf 999887088542466190) (lf 1548349) (lf 436900847076114464) (lf 3178789))) (node (node (node (lf 2617434119) (lf 3342701) (lf 2617434119) (lf 2617434119)) (lf 26940786647049) (lf 745551) (lf 13429788191944442740780)) (node (node (lf 7674638256168252850316) (lf 123157516910646) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446959) (lf 1080987069898670224) (lf 2023635)) (node (lf 14429642899) (lf 3691298838) (lf 1117015867454554264) (lf 1157563659344281824)) (node (lf 1843361) (lf 139100906021045) (lf 15504023779) (lf 3309867))) (node (node (node (lf 13745036271621) (lf 116557896908816) (lf 13745036271621) (lf 13745036271621)) (lf 163831125229612) (lf 14027432133) (lf 62129856897103)) (node (node (lf 7748434236364146507923) (lf 1753174) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607919) (lf 51132995625029) (lf 16712130777)) (node (lf 10805780629) (lf 16711606441) (lf 53332555767885) (lf 3293449)) (node (lf 29140078370853) (lf 12953575599) (lf 1044961022799544484) (lf 3350935)))) (node (node (node (node (lf 9798992004) (lf 3244369) (lf 9798992004) (lf 9798992004)) (lf 1026919682631049348) (lf 55531042086981) (lf 9076870068535266164902)) (node (node (lf 9731940485) (lf 138548666662936) (lf 9731940485) (lf 9731940485)) (lf 15906218149) (lf 16040730831) (lf 62129789829200)) (node (node (lf 99516071190661) (lf 125359358771296) (lf 99516071190661) (lf 99516071190661)) (lf 11289668611578937106450) (lf 51682885648406) (lf 68727664771132)) (node (lf 103364428988556) (lf 4094124059) (lf 123710025162959) (lf 3162395))) (node (node (node (lf 11074117765) (lf 3293535) (lf 11074117765) (lf 11074117765)) (lf 127005875314855) (lf 1468229559387799623) (lf 1941613)) (node (node (lf 13892968591) (lf 116560312827956) (lf 13892968591) (lf 13892968591)) (lf 12819226791) (lf 12396716465226540220432) (lf 9445818464107209818288)) (node (lf 10256777027746147745798) (lf 32988905898004) (lf 136903762043093) (lf 8188182622)) (node (lf 999903581216882830) (lf 35738221977645) (lf 141302345490649) (lf 3309861))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (lf 26391030824968) (lf 1794255) (lf 139104396091597)) (node (node (lf 1812111379) (lf 136351656640566) (lf 1812111379) (lf 1812111379)) (lf 35737416605713) (lf 6107603027) (lf 2056371)) (node (lf 14429905047) (lf 12819292311) (lf 6376087635) (lf 3162371)) (node (lf 12953329809) (lf 12953559213) (lf 55531981545509) (lf 3260721))) (node (node (node (lf 9740061023700435124228) (lf 126453501706256) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12483674284) (lf 13758931085) (lf 7449927759)) (node (node (lf 46732801122323) (lf 1966192) (lf 46732801122323) (lf 46732801122323)) (lf 132503030833321) (lf 46734747664404) (lf 2056315)) (node (lf 155035032051730) (lf 16711688373) (lf 12839366271999406669900) (lf 3260685)) (node (lf 55528088969221) (lf 1581121) (lf 61029808365639) (lf 3260741)))) (node (node (node (node (lf 4630585349) (lf 3227987) (lf 4630585349) (lf 4630585349)) (lf 56628003282983) (lf 1459221259950268420) (lf 128108608659625)) (node (node (lf 13758472325) (lf 1376296) (lf 13758472325) (lf 13758472325)) (lf 8707709976289488437388) (lf 13893165199) (lf 62129655382064)) (node (node (lf 14295408773) (lf 138553498501216) (lf 14295408773) (lf 14295408773)) (lf 12550856883) (lf 122610110881991) (lf 141304224768237)) (node (lf 10805764239) (lf 12819341499) (lf 14967038159) (lf 3293467))) (node (node (node (lf 13221798021) (lf 3195235) (lf 13221798021) (lf 13221798021)) (lf 127005338427527) (lf 118211393151111) (lf 68727060930637)) (node (node (lf 1771031555610981269512) (lf 126455917625396) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 16040583343) (lf 132505178595473) (lf 1007699)) (node (lf 118207768879251) (lf 12685058197) (lf 136903762043033) (lf 141304224751809)) (node (lf 53330676293657) (lf 11658630518499585720364) (lf 1013431976446263456) (lf 3227943))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (lf 11342749833) (lf 6241787981) (lf 139104127590573)) (node (node (lf 5570224147) (lf 117660629778496) (lf 5570224147) (lf 5570224147)) (lf 62125695639569) (lf 12470404365078758055954) (lf 1126035161941164210)) (node (lf 13745439023113) (lf 12953510069) (lf 16846151899) (lf 3252619)) (node (lf 12953329817) (lf 139100905971885) (lf 55531914428452) (lf 3227955))) (node (node (node (lf 92919001325703) (lf 92369177608216) (lf 92919001325703) (lf 92919001325703)) (lf 7315267629) (lf 5436465223) (lf 132507192058063)) (node (node (lf 46732801122309) (lf 123159530176596) (lf 46732801122309) (lf 46732801122309)) (lf 106114751733905) (lf 117112149942421) (lf 1007707)) (node (lf 1532059) (lf 12953395353) (lf 12839492374438441812044) (lf 3178773)) (node (lf 10773132750418941878276) (lf 4362567712) (lf 60480052543526) (lf 3211591)))) (node (node (node (node (lf 4630683653) (lf 3178845) (lf 4630683653) (lf 4630683653)) (lf 30239724199943) (lf 125908377182341) (lf 136905372803301)) (node (node (lf 9731956871) (lf 125355600674856) (lf 9731956871) (lf 9731956871)) (lf 7449485359) (lf 1712209) (lf 132507191877809)) (node (node (lf 30238247673875) (lf 138553766936676) (lf 30238247673875) (lf 30238247673875)) (lf 1482805) (lf 122609976533143) (lf 1153060609606910140)) (node (lf 12819062927) (lf 16845889723) (lf 53332690051105) (lf 3244321))) (node (node (node (lf 1543577607) (lf 3178861) (lf 1543577607) (lf 1543577607)) (lf 1384489) (lf 117661570228358) (lf 68726792429613)) (node (node (lf 97316511015053) (lf 105565330604086) (lf 97316511015053) (lf 97316511015053)) (lf 35737416622121) (lf 132506252353681) (lf 679987)) (node (lf 100615582834823) (lf 30239992635415) (lf 136904298930329) (lf 141303956250849)) (node (lf 1297089473536073744) (lf 11658900736126696718380) (lf 1153045214162190496) (lf 3162411))) (node (node (node (lf 7305658333200028598407) (lf 98965710602256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560081976655523119240) (lf 5167947789) (lf 1135039063399170220)) (node (node (lf 12013707411) (lf 131954281152576) (lf 12013707411) (lf 12013707411)) (lf 106114751783081) (lf 14698602707) (lf 16577781975)) (node (lf 13745371906056) (lf 12953510057) (lf 1126021967331868826) (lf 3326211)) (node (lf 15101075617) (lf 106115691405495) (lf 128108474179749) (lf 3244349))) (node (node (node (lf 92919001391241) (lf 1245208) (lf 92919001391241) (lf 92919001391241)) (lf 7315365933) (lf 7449731143) (lf 131957436235950)) (node (node (lf 10268876947) (lf 136353669906516) (lf 10268876947) (lf 10268876947)) (lf 8855301943827497320616) (lf 972894631594852500) (lf 16846119099)) (node (lf 12684894363) (lf 864791196094234776) (lf 53332690001999) (lf 3293461)) (node (lf 125905692598437) (lf 17248559295) (lf 131407277777063) (lf 3162443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24b6215857f0a19 0x24be0398079001d 0x1cb2498c0f502b9 0x133428749338de2) (w 0x1c2c35b84ea926b 0x24e635b872c926f 0xcaa49dc46f0135 0x24fe181893d81ea)) (q (w 0xd024a0c46f031d 0x1f0c0fc82670426 0x1d543a887570f4e 0x18224a1c0070e9e) (w 0x5724a2c6c90da6 0x19943954947824e 0x192401a84249293 0x1bec38e84fb09fa))) (q (q (w 0x1ae41a1494b89b6 0x253e2c68450929b 0x1afc28749518b26 0x2556082800e92a7) (w 0x255e27d84fd006a 0x256638e86cd09f9 0x13b24adc3030685 0x1b7c220495d899a)) (q (w 0x3a4afc5230a4a 0x258e09989618272 0x148e29186c70a51 0x22d2294c84f0f71) (w 0x1ee645c88bd0c92 0x23f4480864911f1 0x259e361871c92cb 0x25a61b8836d1129)))) (q (q (q (w 0x25ae1f083e704dd 0x23924b6c5c30be9 0x25be43f88f10a7a 0x21fc478853f11d1) (w 0x25ce08984fc92e3 0x25d648a81d311c1 0x5aa4bbc8591001 0x14ec4724979839a)) (q (w 0x14d4473497b91d2 0xd9445f497d91d2 0xddc449497f912a 0x21f24bfc97f06c2) (w 0x25fc43d887706be 0x2606378872892ff 0x14344c1c6b70e51 0x21dc1b5887c930b))) (q (q (w 0x1334277496992d2 0x2626378872a930f 0x4ba3c8c8590f21 0xbac137498b8f0a) (w 0x2636181832c85d7 0x69a150c2a10681 0x44c456498f8382 0x23fa4c9c8e51323)) (q (w 0x1c924cac8bb0226 0x1d743c549978c92 0x1f1c41888068ebb 0x3a3c5c2670892) (w 0x121c4c24999820e 0xf3439044878902 0x99c3b087c89337 0x267626c84fc8f93))))) (q (q (q (q (w 0x1c824cfc6bd0bad 0x1bf413749a187b2 0x26960e0816a9347 0x1cc23c3c8550f0d) (w 0x1d843c649a78cca 0x26a632787248f1b 0x23c44d5c53711cd 0x26be2b4888e935b)) (q (w 0x1c924d8c6d50a4d 0x164429149b38c5e 0x26de37b872c936b 0x3a4dcc6b90e59) (w 0x1afc27749bb81fe 0x1f1e3e38266937b 0x26fe32882ef0d65 0x3a4e0c9390a1d))) (q (q (w 0x239a09ac13f026a 0x9b418e413f886a 0x270e1bc836f0476 0xcba4ccc11b1331) (w 0xc0c19549c583da 0x444080800e938f 0x26ee08489ba9393 0xfda4e5c2d507f1)) (q (w 0x1bc438749cd8762 0x2746378870c939f 0x155c38049d38c5e 0x275e26c895693ab) (w 0x276643c835d10f5 0x27641b483751151 0x276e2ac859893b3 0x27760d681a50926)))) (q (q (q (w 0x143237fc6ff0dad 0x1afc19549df8b02 0x278e06d800e93c3 0x279622489771095) (w 0x79412449e78cea 0x1744eb843e93d3 0x27ae4dc834093af 0x21543aa49ed8b02)) (q (w 0x27c60e281ac93df 0x178c2f3828f0cbd 0xf1c1eb826e93e7 0x1c4f7880293eb) (w 0x8412549ef8892 0x27e620f89f293ef 0x200a4fdc3030651 0x5e42af49fd90aa))) (q (q (w 0x27fe32a85e48abf 0x9ba500c3030681 0x175a501c3c907b6 0xe741f64a0583da) (w 0x1d7a1cec1ad034e 0xc5407343ed8ec2 0x1dac42b87fe8ebf 0x174a3b0c08d0892)) (q (w 0x3a503c4eb0d76 0x2762504c1150206 0x1b5a4ecc33d0762 0x19d43954a0b862e) (w 0x1b5c2ae8700941b 0x28460f68248941f 0x33e27680cf02dd 0x13ba0b7c6f10e15)))))) (q (q (q (q (q (w 0x1bec36b4a138d76 0x285e0f685d8942b 0x233250cc6bf09d5 0x114250dc8c90c62) (w 0x1ac4355848b0ca6 0x1ac414486a88ca7 0x287e29786ec943b 0x288615382530475)) (q (w 0x144a511c3b107f5 0x16044608a25824e 0x16045124a278852 0x289e1b18a26944b) (w 0x844514c9ed1181 0xfec16a88969457 0x1c32516c8ad0762 0x6dc5164a2f8c72))) (q (q (w 0x5dc0d74a2d91a6 0x122c2498a1d04de 0x287646f843f092e 0x23bc35882bd07f5) (w 0x10fc30286010916 0x6dc02e88ad0762 0xd4c1ae8a2d143a 0x1745158235069a)) (q (w 0x180430288e7144e 0x28741178a28943b 0x239250ec21111ce 0x180436c8a1d143e) (w 0xf3c4b54a1d90fe 0x28b625585aa944f 0x18bc31886ab1171 0x18041b9825302de)))) (q (q (q (w 0x1c2a129c5690c0a 0x944518c5e50c5e 0x180c30088b50de2 0x2802129c2530ad2) (w 0x23041b982530422 0x1f0c1334253845e 0x1c3aa87570f87 0x1d5c3aa8006916b)) (q (w 0xcb435f84ec8eab 0xabc153840a8eaf 0x3d42b487569467 0x23aa51aca1d10fe) (w 0x28d40f281ed1462 0x28742b486030c02 0x287412988970de2 0x1c042ae80e6946b))) (q (q (w 0xce410486d7001e 0x6ba51bc26d0662 0x270c36b87010aba 0x28dc1bf820b0016) (w 0x9a413682b1055e 0x19824e1c7030476 0x198635586b108d2 0x113451bc26b0e01)) (q (w 0xd7421186d70416 0x178c4e180370696 0x1bc4385862f0bca 0x5dc0d449c38e06) (w 0x13942cd85409473 0x23ac31888ee9477 0x9a41538661147b 0x28d4456835d0476))))) (q (q (q (q (w 0x1c0c02e8a1d04a6 0x272a330c6010c0a 0x28fe4778a35836e 0x290e44b8a4191a6) (w 0x15a437886610e15 0x1ac0b04661943a 0x146428a89c2948b 0x1bb43308a3b0a2e)) (q (w 0x2874272856904a6 0x180c300805d0db2 0x1986233842284a7 0x114437fc4df0dfd) (w 0x287601b820a9387 0x22b451dc3b10e1d 0x1f244294a478ad2 0x1afc1a088c09493))) (q (q (w 0x212c42c87529497 0x48c2c18675000e 0x23041a3872d0e56 0x292c27680ed01e6) (w 0x291c1ae823b0532 0x1bc402e82110bda 0x1d2c342887f0ad2 0x94c2cd870307de)) (q (w 0x292e1b988ac948f 0x15a43788a3b148e 0x293622e870a948f 0x2304527c22f112d) (w 0x294e07484f094a3 0x63252ac22d04dd 0x3d44c64a5782ee 0x296e0bb826e94b3)))) (q (q (q (w 0x234a52ec41311d5 0x18c43854a5f8e82 0x234c3a088ef14c3 0x23ac12986f10ad2) (w 0xbc0c84a63948e 0x9a4105803314cb 0x94420483630476 0x1c3c51883a711a6)) (q (w 0x180402e8a630de2 0x291c2b482530c06 0x28c6236842284a3 0xcaa531c0f50ead) (w 0x28ec1d880f50d72 0x13b435b870a94cf 0x29ae35a85d294d3 0x1d2a401c8030891))) (q (q (w 0x291c1288a5f06de 0x94612987030b36 0x94e1ea83c504dd 0x13ac523c6b70e1d) (w 0x29be367833a94db 0xb545084a719342 0x29d64de832c94e7 0xc7253bc0f50659)) (q (w 0x24414b40e381c6 0x1d443b1806e94f3 0x22b253dc0070e9e 0x8bc46082111402) (w 0x29fe255886494fb 0x64253ec37314f9 0xc0419d4a81811e 0xac415789f09507))))))) (q (q (q (q (q (q (w 0x145c28c83630476 0x145e02e87370dda 0x17924f8c6851485 0x145c4f84a438cae) (w 0x1b64300887f14fa 0x1b5c18083408a2f 0x1aac32784510df6 0x84411d88c1054e)) (q (w 0xa1439249f18e66 0x1144137864f0ca6 0xd2c36b86fb0dfa 0x1bb428a89f1046a) (w 0x17436c88ef0e66 0x10d430186050c02 0x1a142ca7d0a2e 0x23ca28ac7510e9e))) (q (q (w 0x144a128c251050a 0x10a44ef4285823a 0x48c0b04517899a 0x1d3e0bc84508ca7) (w 0x239a3a8c3170749 0x16042d445178a2e 0x27a64f485e693e3 0x28ca128c2510a2d)) (q (w 0x1c8228bc3d3038a 0x3c40b14a7d9406 0x160449c850c950b 0x122c21f4a878852) (w 0x2a2e29788e69513 0x9445438a8d91ca 0x2a3e1818344950f 0x239a128c25111c9)))) (q (q (q (w 0x3a427e4a918b02 0x10d426c895e9527 0x2a5602e835311ce 0x13f254bc73711a5) (w 0x132c0d681af02fa 0x124c24b842913be 0x275a54cc505087e 0x17454c8a950926)) (q (w 0x2a1c1a6835304a2 0x2a1e34585aa93af 0x1744ab84d911cd 0x275c12882111452) (w 0x23044f688e692af 0x8444eb89570a5e 0x107c2f3425184a2 0x275e51588e692af))) (q (q (w 0x6ba514c6bf0a21 0xdc007417f82fe 0x2a560f6824a9457 0x31a54cc1750315) (w 0x1ae43874a9b8122 0x215c3c74a9d8656 0x2a7e17a80c68f1f 0x3a550c41f0a05)) (q (w 0x160444d4aa381ce 0x2a9e1d889ce954b 0x2aa626e83190dad 0x414555c17501cd) (w 0x2abe26e8319155b 0x1c42558ca1f087d 0x2ace31787118de2 0x30406480930981))))) (q (q (q (q (w 0x22b255bc1d5156b 0x2aee1288ab986ea 0x94255ec0790185 0x38c0d24abf86d2) (w 0x1cb2071c31f0dae 0x15e40718ac18dde 0x2b0e50e85e281c7 0x179a562c65513fe)) (q (w 0xc74005820b0846 0x2b1422886fb0dae 0x146c28f80e2958f 0x8ec15782b104da) (w 0x137c22840e380ba 0x257a28dcac5158e 0x14740d6451f827a 0xac415780e30a3e))) (q (q (w 0x14dc1be805d0476 0x180c36c84350382 0x38e55f8abb04a2 0x275a128c7330d61) (w 0x62a071c0e3157e 0x292433a42af82f2 0x147e26c85248a3b 0xe861d183a10dad)) (q (w 0xe8e31c83b50e19 0x180e22489771055 0xf724afc08f1579 0xac405843998732) (w 0xf041e7826e87bb 0xf3e33687288783 0x1d3a4bbc53d0dd9 0x25440d681a9092e)))) (q (q (q (w 0x2aee35b84ee93af 0x140a55ec46d0bc9 0x122c2db4abf881a 0x2b1e35e85d4958b) (w 0x10d42a04ac9865a 0x144435d85f49597 0x2b3e05280c8959b 0x1832568c6650e51)) (q (w 0x2b4e36c86150b8e 0xf7e1ef83e304dd 0x14821f1c58f0a41 0x149a56ac4df0b16) (w 0x2b5e371814909c2 0x1c2a56cc149001d 0x1ac4324adb8d6a 0x2b7e33285fa95bb))) (q (q (w 0x1a023f5c8590fd5 0x19c43c54ae1892a 0x1aec2fc4ae38cde 0x2b9e2e3860895cb) (w 0x1a42574c6650be9 0x1ad42fa4aeb8cca 0x12cc2c785bc95db 0x2bc62c585b895df)) (q (w 0xaea579c6310e19 0x2b942884af5814a 0x2bde0bb83a495cb 0x62a28fc52d0a3d) (w 0x192438f4af982ee 0x2bf639e89a095f7 0x6b257fc0530c19 0x11a42df4b018af2)))))) (q (q (q (q (q (w 0xfb61f680069607 0x171c30986df0c19 0x2c1e05281ac960b 0x21c2584c5c30bed) (w 0x1b5a585c2d505a6 0x170c2fc4b0d8736 0x18bc377871e961f 0x2c4e37787229623)) (q (w 0xa0c17f4b158c5e 0x23bc16b8864962f 0x2c6e2bc85b89633 0xf0e1e883c304dd) (w 0x1c7258ec5c70c0d 0x27f43f64b1f8bb6 0x18dc4fec4170892 0x1b2c2f44b218c62))) (q (q (w 0x2c964d187209647 0x2c9e017828d0419 0xf7249dc0311275 0x1b6c50f43dd80aa) (w 0x257e0ea895e943f 0x121a4ebc1c713ad 0x1d6c00344878b0e 0x1d4e3a980068eb7)) (q (w 0x99a003c759000d 0x1f0413347598f7e 0x99e3e282668f7f 0xc3a3e0c7d7061d) (w 0x1f5418747c58fb2 0xc3e3ed830e8fab 0x11223ebc7ff0891 0x201422447d99002)))) (q (q (q (w 0x1ffe40384488fb7 0x135a224c8090891 0x205c26b48019036 0x201e40c84d6900b) (w 0x135a404c81d09ad 0x20e42e244d7902a 0x205e41e85c4902b 0x171240cc8370b89)) (q (w 0x20d42e2481b9076 0x1e0e42b87828b8b 0x1fd23d9c8570f65 0x215c42447f590ae) (w 0x1d6642b8758903b 0x1f5a3eac8570fa9 0x215c26b47d790ae 0x171642b85c489af))) (q (q (w 0x1ea23bcc8590ef1 0x216441047a990b2 0x20d642c88409043 0x1efa3a9c8590ea5) (w 0x21643ec47bf90b2 0x206642c88188fb3 0x1eaa3bdc8550ef5 0x21543db47ab90aa)) (q (w 0x1fb642a87ec8f6f 0x1f023fcc8550ff1 0x215440247c190aa 0x205642a8814900b) (w 0x1fba3d6c84f0f59 0x213c3b747ef909e 0x1f3e42787ce8edf 0x99a003c84f000d))))) (q (q (q (q (w 0x213c3ed4267909e 0x1d9e41887668fb7 0x1e5a3bfc8310efd 0x20c43d147979062) (w 0x1fc641887f08f47 0x20423fdc8310ff5 0x20c441348119062 0x20be418882e904f)) (q (w 0x1ffa3adc8310eb5 0x20c440047ff9062 0x1ec63f387b09003 0x1ef23ccc7e70f31) (w 0x1f9c3b447bd8fce 0x1e063f387808ed3 0x1dc23f2c7e70fc9 0x1f9c3d247718fce))) (q (q (w 0x1f4e3f387d28f4b 0x252a187c7e7061d 0x7b456447e7889a 0x7b44cf83289063) (w 0xc1c18288b4906f 0xcbc19581eb1073 0x20f656383289077 0x8bc420c6e10c19)) (q (w 0x197414987209093 0x140c23686cd109f 0x1e2a42ac95909fa 0x175c13b885788ba) (w 0x199445b48598baa 0xb641fc494b9172 0x213e427871c933f 0x213a563c4b30b69)))) (q (q (q (w 0xca2564c4fb08da 0x10342804b2983da 0x2bcc35c8b289657 0x2cbe331872a965b) (w 0x2cc636586ef0c22 0x1052599c3010685 0x1f5c0f78b358fd2 0xfea59bc5d50ba6)) (q (w 0x2c9c0c84b3985aa 0x2b6e56d85d49677 0x2cf626884cf13dd 0x197259fc4a70b59) (w 0x26f41954b41851e 0x1c8414489a29687 0x87445a4b458e4a 0xb941374b47842e))) (q (q (w 0x47c3aa42f185e2 0x2d2e048826e9693 0x170c332821b0bed 0x2d3e3408610969b) (w 0x11225a8c57d136d 0x11225a9c4a1094e 0x34c0b84b558c66 0x2d4c37b872881a7)) (q (w 0x2d66367872296af 0x244049833b0cba 0x1a3a5adc191164e 0x3a45ad4b5d8c66) (w 0x149a5afc685047e 0x1a2c3984b618d9a 0x9141a34b638b42 0x29c2284b6582be)))))))) (q (q (q (q (q (q (q (w 0x1cac37c87c896cf 0x1a2e5a8868b16a6 0x1bf45b4c31315ed 0x27ba5b5c40b05e2) (w 0x1bbc3904b6d823e 0x18b43044b6f8e5a 0x84412085d50b82 0xc2445a4b71847e)) (q (w 0x92c1a081ef16e7 0x198c3448b7096eb 0x2c443954b718d0a 0x1b7c5b84b118d1e) (w 0x2dc647c821b11f6 0x1af45ba82470ba9 0xd1c1a08123023e 0xb0c47c868916e2))) (q (q (w 0x1f741de4b71859a 0x2cf42764b758eb2 0x168c25084a716ef 0x1bdc067855296f3) (w 0x1f243ca8b53099e 0x56c5bc40cf84ce 0x1b025bcc06900ca 0x137c2af4b7b9036)) (q (w 0x39a5bec6fb0b2a 0x5d418a84e1028e 0x1c3c44b7f8206 0x11c5c1c1311703) (w 0x58412680f301da 0xd5c4304b8582c6 0x2e260ed8860970f 0x13b45c5c1550685)))) (q (q (q (w 0x1cb449c86b9171b 0xcea5c7c5a30b42 0x2cce07481551666 0x2e460f7863313dd) (w 0x2e4e3ff88450c8d 0x159c5cac45d09e1 0x57c08f8b911726 0x79413d82191666)) (q (w 0x2cce381824f049a 0x1afc396859f09d9 0x5640ad83430d72 0x1a5c34a866b1666) (w 0x13aa599cb51171e 0x174410c8b91967a 0x2e5e127824d03de 0x1a4032815b16ed))) (q (q (w 0x3b409183ec96ef 0x2e660b1816101e6 0x2e6e08f80ed02b9 0x2e76034806507d9) (w 0x11225cfcb9b1732 0x16b42d585670b06 0x2d445cf8ba196a6 0xc2408f83429747)) (q (w 0x86410987c907da 0x93c12681ef03d2 0x2e9e1858342974b 0x2e745d24ba9823e) (w 0x2ccc5d14b9d9752 0x3cc0f484169667 0x13ac33687ed019e 0x200c12786f909da))))) (q (q (q (q (w 0x2de439689390e62 0x168c2d084a1094e 0x28641ca40cf96a2 0x1439681710b3e) (w 0x1f2411483bf0df2 0x11243cc87bd0fca 0x9ec5a886330ba2 0x2e961ab88c89433)) (q (w 0x28661278a190499 0x1be4396859f16ee 0x18cc31a84490f92 0x1994335866d174a) (w 0x2d4406786970d2a 0x2dde1f78703063e 0x1f241dc81e90501 0x1cc437c866d0d0e))) (q (q (w 0x13bc2ce84170e5a 0x1fb40458b3d09da 0x12ac25084a71006 0x3b43b887e516a2) (w 0x172c360408b87da 0x1a5c34a87270503 0x35c2778ba50b56 0x3b40ae80d50116)) (q (w 0x2e14034806507da 0x1c0c18f8b511742 0x23945998b7707de 0xee62b084ea8117) (w 0x1a1e2b0857d0b51 0x19942e782290491 0x1bbc34883cf0d82 0x105c39287210c5e)))) (q (q (q (w 0x13b427780d50b3a 0x2cf43aa80ed02ba 0x2e143f6806900ca 0x12845d088030f7a) (w 0x1a5a1e7c687094e 0x1afc1a147719366 0x19ac59e84ee96ef 0x1a5c34a86330ba2)) (q (w 0x54032815b16f2 0x8a25bcc249049a 0x112450c87bd00ca 0x160c332866d0c66) (w 0x33c5b78b110d2e 0x236c5998b7916a2 0x33e381831f036e 0x28665cf868716a5))) (q (q (w 0x1dc450c83cf0ee1 0x1a142cd874d019e 0x2cfa045c08b11ca 0xa5449d40cf8ace) (w 0x1c8c0c8850116b6 0x8fc1e7c6cf0232 0x286626c81b10d0a 0x4640c88b270675)) (q (w 0x6c411f8a191623 0x21a408c8b5a9433 0x6c40da8a191667 0x2c4250cc685047e) (w 0x1c3be43cf879e 0x7407e81231623 0x58c0b0824f1752 0xf3c0ed8adc967f)))))) (q (q (q (q (q (w 0xc7c59f84d9047e 0x105259fc4e50d0a 0x2d6e2e985d503de 0x1a141e7c4d9079d) (w 0x2e160458b79847e 0x2eae3eb881f0ae9 0x11842418bad8a92 0x16b42d586970d2a)) (q (w 0x2e125d7c4e50e06 0x2cfc5d784ab1712 0x28660458a1906ae 0x11b419d80370849) (w 0x1c8439285010d9e 0x1cb259fc4d90232 0x2e263778b858af2 0x1d3459f4baf8a4a))) (q (q (w 0x22c342859b167f 0x86c2fc408b9432 0x2ec60ed88689433 0x13f2045c08b11cd) (w 0x46c27e4bb38232 0x165c2ca8450976b 0x2ba62e18ae8976f 0x1ca2045c3d90115)) (q (w 0xd0258ac68f162a 0x159c3c54bb98d72 0x1cb42d2866b0df2 0x14925ddcb510e62) (w 0x2d7c58c4bbd823a 0x1a14292811d16ca 0x13b426585790362 0x2c644768b5f0dbe)))) (q (q (q (w 0x2d8c5dd85470b3e 0xb0c2cd8153169a 0x2efe34281b1059a 0x2dca5e0c2190689) (w 0xd1c1a180f30432 0x14925b2cba916ca 0x246436f8bc38a8e 0x1afc26583410436)) (q (w 0x2d9408e815509da 0x2d8c5dd85790b3e 0xb0c2cd8153177e 0x2440604bbf859a) (w 0xd5c4604bc5813e 0x236a5e4c8d3178f 0xb545e44ba5974a 0x2cf25dfcbbf1797))) (q (q (w 0x13b4278840f0826 0x167c2c18bcd8246 0x2d8c5af8bbb16ca 0x23140d882cd0586) (w 0x241446b886906ae 0x22c16a82d7177e 0x2e1a5afc3d911ca 0x2e8c5e54b87839e)) (q (w 0x2d7e5af88e50116 0xd145a4c1231691 0x2f2e332868e977f 0x1a1411f8b791665) (w 0x2cce5af808b05ae 0x1a142cd81c5167d 0x2cfc5d888d6967f 0x22c16a82d71666))))) (q (q (q (q (w 0x5ba045c3d916be 0x234450d8b338ad2 0x5545e64a1b9186 0x2eec5b2859f0b06) (w 0x2cfe5b182cd0586 0x1bc438586890e55 0x2cfe59f891f0ad2 0x2cfc4808b711311)) (q (w 0x2cfe34283571436 0x286e34283571435 0x18c43458b710d1d 0x286c5d1890111f2) (w 0x286e16682c3167e 0x23e459fc6f115e5 0x18c45994b5f9202 0x286c47188db11aa))) (q (q (w 0x1f741db4a1b85aa 0xe445b1c7591667 0xe443e48b5296e3 0x1c5438585ad0de6) (w 0x18c42b48ada96f3 0x2eee12083409763 0x2cca50dc08b1435 0x129c37983910fae)) (q (w 0x1a5c38a870b0942 0x15a45d8863103d2 0x132c08e8bc2979b 0x206c18486c10686) (w 0x24643ff86df0f8e 0x19b433585790afa 0x166c34a85a50cca 0x18e45c783ef174a)))) (q (q (q (w 0x54c378870b0c6e 0xc7c5e68ba50ad2 0x23425e1c8f307de 0x120c2d54bcf86ae) (w 0x2f465a984490d2a 0x105a5d1cba3179d 0x133c27684eb01e6 0x2e945cf87f317a2)) (q (w 0x15a42d684a7179a 0x22c18f8bc31746 0x2cda5d1c3ef1436 0x239259bc6b50de6) (w 0x6dc1fc4ba39746 0x236a5e1c8e3174b 0x2f325e8c1b7179a 0xfe446d4bd387f2))) (q (q (w 0xc7c5e18bd117a6 0x2f0c5d288d49787 0x286e0458a1b1746 0x2dc638a8b710e15) (w 0x140423780310849 0x2f0e08c81911747 0x2dc45e8c59f1265 0xb5416182cd0c62)) (q (w 0x2c625eac8f3063e 0xe9c26c8bc303b6 0x2f662ce893297af 0x120c59b8bd715e5) (w 0x139434285ab0d1e 0x18c45bc88d30ad6 0x2de616a82c3059a 0x2de416682c30d15))))))) (q (q (q (q (q (q (w 0x22c47588f317aa 0x2f64385468b9436 0x1a5c25084a7166e 0x165c2914b378c62) (w 0x2f5637a870e96f3 0x1a2c4798b3711d5 0x1a2e0458a1b09ca 0x2c9c19d86d51785)) (q (w 0xf2c0ed8a1b8322 0x2dc42b488f50232 0xb0c166886911ae 0x8fc18f82d705aa) (w 0x2f325ebc9050c62 0x2f5c59b8bd3036e 0xc7c3458905121a 0x18c40b7408b8116))) (q (q (w 0x51c0a6800e8d17 0x2b660a88ad8966f 0x1cc25e6c29f0e55 0x1bbc5974bd3853e) (w 0x92c023851497af 0x3cc07685d102c2 0x12bc27684eb00d6 0x21143eb8811099e)) (q (w 0x116423c8645107e 0x2e325ecc5ad0b52 0x1aba5c6c6b90d6e 0x2f6e328872b0cc6) (w 0x12bc40586870fad 0x2f765cf84489017 0x1be45ed4bdf919a 0xf8422487c904de)))) (q (q (q (w 0x2f7c39d840b07ce 0x1a1c1ec81c506ae 0xaf440582cb0582 0x2f6e23c849f081e) (w 0xe1a5efc7d91019 0x92a5f0c33b0622 0x2f8e0328161008e 0x2d9436186cd1779)) (q (w 0x9c43288bcd0e3e 0x2dac460896b171a 0x21942bc873b06ae 0x6d40d885a511de) (w 0x20d43e64b65879a 0x11645b5c2dd0c8a 0x2e3c4604b8d84ee 0x151c4698b6506ae))) (q (q (w 0x6dc272859b02a6 0x20fc3224b6591e6 0x9dc22c8b8f8fae 0x16b45ed8a06977b) (w 0x1a1c5de4bdb8b52 0x2f6c2d685a908f2 0x2f6613b8bd897b7 0x2f6c46982d31015)) (q (w 0x16b42d48479081e 0x2d944798bd9140e 0x1a4125480b8116 0x2f664b5840a96cb) (w 0x1c921e7c3cf11f9 0x2f6e205896b0ca2 0x8fc1e683cf0e76 0x2f0a1e7c1b1057a))))) (q (q (q (q (w 0xf3c46a84d907b2 0x2e3a1e7c1b70362 0x2ee45e64be584ee 0x19d43944be78536) (w 0x2fae35a85c317d3 0xb74131827310b2 0x2fb63ec87cd1096 0xb745f7c7590f95)) (q (w 0x2fce00f85d897e3 0x202c04583cf11e5 0x1c7c5eb86ae879f 0x1cec205896b0ca2) (w 0x2f7c2574bd7919a 0x176435e8bba97bf 0x2f7c5ddc4550ba6 0x2f5c5facbe7171a))) (q (q (w 0x2f5e1f7849f057a 0xd5c5eb8bf5170d 0x19125ebc3cd07de 0xfb43f94bf584ee) (w 0x27ba5fbc01f082a 0x2e3c5fb85d903de 0x2fe62be80cd0246 0xd1257ac3eb15e9)) (q (w 0x58a122c161048a 0x11e45ef4bfb803e 0x15f423c8bd697fb 0x5845fc88c097af) (w 0x1ac16584a902c6 0x2f5e23c835717ae 0x16b2541c1e51505 0x11425ebc5a917ae)))) (q (q (q (w 0x1b5c47686fb086a 0x174c29585c10b86 0x114c22a86e30622 0x23045de84d9029e) (w 0x11225fcc8e517be 0x2ffe5f181310f1a 0x11e42bc808b17f1 0x2ef45dd4bf98afa)) (q (w 0x11e40458bf917be 0xb4c4694bbb8afa 0x202c0458bd71776 0xf3e1e785ad0b52) (w 0x23ca405c6bd0bf1 0x1f4c22443cf879e 0x2f3413a863d05ba 0x273c2be85830e16))) (q (q (w 0xa6c1a347d38de2 0x6dc0da87d29777 0x15f45fe85ac97af 0x2fe6378870b0c7a) (w 0x1cac2e685f90ce9 0x4c45f180470092 0x1ac0b1816101da 0x1f6c3c48bcd17f2)) (q (w 0x18f42be87ff10a2 0x16b423c86f10e16 0x16b423c8449173e 0x1bc4385863d0afa) (w 0x4c400080fc97fb 0x1f5c3ed87770f12 0x1ac0b18161019a 0x16b423c831f17f2)))))) (q (q (q (q (q (w 0x1bc4385863d0afa 0xeac3c54bf997fa 0x300613a86f1179a 0x19d4601c5c30d81) (w 0x21443c5872b0612 0x3343ed88070ffe 0x1f4c035816302c2 0x18f45fe8bf91802)) (q (w 0x15f43858bcd04ea 0x11e404586f1139e 0x9d438a47d38b5a 0x18f42078a0697f3) (w 0x30061d58bd497fb 0x1f4a588cb1101f9 0x1f4e1e7808b17ae 0x24ca5ebc1e517c1))) (q (q (w 0x17e21e7c3cf0fa6 0xa6c58447d38092 0x3cc0b14c05853e 0x170c2ea4c0780d2) (w 0x13c42078b3c9813 0x120c2fa4c0b89da 0x2fea607c47d181b 0x3341f64bfb80d2)) (q (w 0x91c0f7816302c2 0x1f4e02387d29823 0x91c35e8b8d0ba9 0x304e0b082451776) (w 0x2fd260ac4550829 0x30542ec8c1788b2 0x1d541f688430fe6 0x306e2e185d29833)))) (q (q (q (w 0x2d925f9c1ef17e5 0x20fc42385151822 0x238c4fa833a96cb 0x58c074831106ae) (w 0x111c22284ae93eb 0x22fc39d88cc983b 0x159c07e4c1f91a2 0xb743e687790fb2)) (q (w 0x5840b18299019a 0x9cc12381ef13ea 0x2e3a3bcc31f03ca 0x21642ea826308c2) (w 0x116c23085d893eb 0x209407685749843 0x308e40187db0eaa 0x1ad44288bcd1419))) (q (q (w 0x2f9460485d50ffe 0x15242cf87791842 0x118c3b047798b06 0x7bc5c180450172) (w 0x30845ff4761819a 0x5840b180cd0ec2 0x160c3bc806b0596 0x1d862cf859d0a92)) (q (w 0x2fc43bcc6f90e59 0x2daa5ffcbd304e6 0x53c1aa4b6b84ee 0x175435a872c984b) (w 0x2dae6108b6b184f 0x2f4c04581b517fe 0x15843f58c149853 0x11ec33a8bed1096))))) (q (q (q (q (w 0x176435a8bfb0e52 0x2e345ff8c090baa 0x2fb62d5845717a6 0x238c5ffc3d917c1) (w 0x3a411f815306ae 0x27d260ac06b02c6 0x7945a8872d0d6a 0x16ac5f684a3182a)) (q (w 0x307c3b08bd31852 0x1d4a4fac08b079e 0x1f34615c123023e 0x91c0f782dd02c2) (w 0x2db41224c2d84e6 0x17542ec86bd17f6 0x9165f18c2117ca 0x27405c84630119))) (q (q (w 0x1d4c28a87730ed6 0x30b40b08123023e 0x914139824703de 0x167c2ce85490b06) (w 0x30ac12083468ed7 0x9cc0f782dd0f9a 0x1f365f381b516d6 0x1ca4426847b0ce9)) (q (w 0x47c35a8bfb0eaa 0x30242ea85d917c6 0x2f9c5c68c2d1826 0x2d6c27485d296d7) (w 0x1fcc4298c1717d6 0x115c1208c1116ca 0x2d6c5a8824496b7 0x58c091811f048b)))) (q (q (q (w 0x2dac03584a302c2 0x2f9c3b587cd0b56 0x1f361e7808b13ea 0x27d61e7859f1851) (w 0x23341e68b8717b5 0xaf43b088d1117e 0x1dae5f3876a96b7 0xcec5c181e517c5)) (q (w 0x33431786cf17e6 0x58c392872101d2 0x22fc03583cd02c2 0x1dac3b08b5b11a2) (w 0x1dae36787208ec3 0x234445f83cd14e1 0x1ac0b180e9182a 0x17642748c1896b7))) (q (q (w 0x1e0c0984b6597e6 0x2f8c5b28c17107e 0x58c0668b5b03ca 0x9123c1c06b02c2) (w 0x58c06687830246 0x2fb403584a302c2 0x22c3b08bd30b56 0x9164fa87cd079e)) (q (w 0xfda3b0c46117c9 0x3a45f08783874e 0x54c0f2824702c6 0x1f360db83ef047e) (w 0x1ad43ec884b1419 0x27d661085d51812 0x15242c187610f9a 0x91415f83cf0116))))))))) (q (q (q (q (q (q (q (q (w 0x2d963e4884696b7 0x2d443b04b6b97ea 0x11ec3984b6d984e 0x16ac3e68b6d170f) (w 0x6dc1e7808b16b6 0x11842e94245848a 0x2d6e2e187d28f9b 0x1c725b6c4d90a01)) (q (w 0x128c5f44b8d8c5e 0x23416e80b90b3a 0x1df440e876f0f9e 0x3f40228b5b0eee) (w 0x5840b180cd1622 0x9cc12381ef17a2 0x1bc45e6856b0ad2 0x1eec3ae81308edf))) (q (q (w 0x2fec2eb85c30452 0x5840b180cd1622 0x2f8c3788bcd0496 0x16ac23d8728903b) (w 0x9d43864be38b06 0x86c5064be98c7e 0xb74035824b103a 0x1f5c3ec87cb1096)) (q (w 0xc7c3b78bd117c6 0x2f342b1856b0ad2 0x1dda3b7c6f117d2 0x58c06680fd0fae) (w 0x3f612381ef02c2 0x3f44fa870907ed 0xc7c3b781b717c6 0x2f342b1856b0ad2)))) (q (q (q (w 0x173436040fd8de2 0x1c323b7c7050b9b 0x334588481d94d6 0xf3c07e824493eb) (w 0xd5207ec8eb0116 0x1943294245846a 0x194e00e824a879f 0x283607680d709d9)) (q (w 0x93a535c27717f1 0xfe25e8c1ef00d2 0x11c4fa4be981fa 0x27d6126816102c6) (w 0x136443281db1785 0x1ac5f5c8e50796 0xc7c5e889f511a6 0x2f5a4facbe901fa))) (q (q (w 0x2fb60b1824f01d2 0xd5c60f8a7111a1 0x2fa45e44bf98796 0x160c5c385aa9793) (w 0x2e6c1e787551006 0x159c2b08bc9180e 0x6dc4694b8793ea 0x136408c85009737)) (q (w 0x6d45f58b9a9793 0x2f825f5cb8717d3 0xbf45ed4b3b9676 0x23cc47788650e76) (w 0x6c40da8bdb8796 0x2e1c5f585691736 0x15e42914b878116 0x8fc0a98bec97d7))))) (q (q (q (q (w 0x2fee0f285d897db 0x203a609c6d50a49 0x302c25780ed0eaa 0x273a60ac06500d6) (w 0x30545f68c19874e 0x307e23c8c0717fa 0x281e22a8459140d 0xe9c1fd83d911c5)) (q (w 0x281c6038c1517da 0x16b42d48479183e 0x10a45f54bed8116 0x2e1c07e8bec97d7) (w 0x17443854bed93ea 0x2cf440184eb0aa2 0x93450680470eaa 0x301c60a8161049e))) (q (q (w 0x27405b4c1f88f2 0x203c109808d095e 0x1d545fc876d0eea 0x7940f4804701d2) (w 0x93c1268163141a 0x305460383ef02c2 0x16a45038479183e 0x3f40458c070b5a)) (q (w 0x2365f689f5170e 0x160c39640b797d2 0x302c27686b70edb 0x203e5e8806502b6) (w 0x2dc45cb86f10ed9 0x2ff418f8bc70426 0x203c12781e9049a 0x6d40d88bdb036e)))) (q (q (q (w 0x22c04680b71736 0x1caa045cb8701fa 0x12dc063408d8df2 0x10d424e40b7814e) (w 0x165c05384b70cee 0x115422c893681fb 0x1ffc4228642901f 0x244328829693eb)) (q (w 0x239c04588ea96e3 0x2e1e1d583f68117 0x2e5e15f82c90f8d 0x18225edc11917fd) (w 0x1c2a5f4c679046a 0xafc164878b0c7a 0x1bc42c1857d07f2 0x2b642924bed9802))) (q (q (w 0x1de43c54bf98dc6 0x307e26784ea982b 0x1cba613c3e904dd 0x1bf4391472f8df2) (w 0xbf40e7840a9853 0x30b633187289857 0x204c60e8a0717bd 0x65c0624813973e)) (q (w 0x10a429141978196 0xacc1374a07823a 0x1b2c37e860d0c0e 0x2e7e39287210ca2) (w 0x1c7a60ec10709f9 0x2ed4007471f8dfa 0x1494290805b183a 0x30be36d84d90a5e)))))) (q (q (q (q (q (w 0x2fb62b48bed1265 0x16b2618cb7d08a1 0x2f74409c5671026 0x1ac34285830afa) (w 0x1c943278c309867 0x2f741ec8475186b 0x2f765a885a90ace 0x2fb447987331866)) (q (w 0x23ac0458c2f11ca 0x14bc5d94c2f9182 0x2f744724c3389b2 0x24cc47987331866) (w 0xd744608c2f0af2 0x23025eec8d30116 0x19e43074c2f86ba 0x30e6617808a986f))) (q (q (w 0x14bc292811d02c1 0x1ffa61dc4d90db6 0x92a61ec5830afa 0x2e765ce83cf1822) (w 0x30462c1857d1005 0x15f42c18b9d0891 0x22c61d88e4973b 0x204c5ce4c3b97ba)) (q (w 0xfe416986850b06 0x4fc307481393d6 0xf6461a4b9d8cee 0x2fb44794c358e66) (w 0x23b430c8b9d186a 0x1b6c40982110436 0xee626783b89027 0x23aa5cec6d10a55)))) (q (q (q (w 0x30ec469808b1026 0x13f2409cc3917ba 0x22a5eec4d90a5e 0x30d25f6c8e51866) (w 0x16a2619c8f30b2e 0x15e46198c358ad2 0x165c2284c338116 0x204c6198bec9873)) (q (w 0x28662e18a189027 0x16b2409c8131481 0xdbc4094a418952 0xb9c13748138116) (w 0x1b4430642f385e6 0xdbc5cd4bed8a56 0x31a045c8130116 0x1f945a9481385d2))) (q (q (w 0x30ee1d983fa9867 0x183430382b30475 0x31061ec833a987f 0x175458482410d21) (w 0x3116270800e9887 0x31a623c0930321 0x239a624c2e9014a 0x27c060408b8116)) (q (w 0x313623a84509897 0x310e2e186651885 0x3a627c48f0d01 0x46419d4c51811e) (w 0x315660283f898a7 0x109262bc54f0d81 0x303c2d54c5988da 0x316e0258430981f))))) (q (q (q (q (w 0x317620b87f11089 0x18412f4c5f8c86 0x318e110834098c3 0x1d6c5a482230689) (w 0x17d2632c7c70f86 0x303e607847b08ee 0x1d4633c07b001d 0x31ae233845098d3)) (q (w 0x13c2636c2cf07f5 0x1c32637c41301e6 0x20fc3214c718762 0x1e240964c738eb2) (w 0xad40584c75800e 0x113c2c681a9034e 0x31de33289808163 0x1c7263cc6310d21))) (q (q (w 0x192438e4c7b8e72 0x31fe2ed884e98fb 0x2bfa640c175001d 0x192c2f54aff80a2) (w 0x32160a185249907 0x3a643c0a50349 0x12ac34b4c8980e6 0x149424984409917)) (q (w 0x14543f48416991b 0x193410385e4991f 0x181c07186089923 0x32562e385e49927) (w 0x325e30a85c70bc5 0x51464cc14b001d 0x327626c85269937 0x324a64fc23915a5)))) (q (q (q (w 0x328636c86150b8e 0x1222651c66b0e51 0x14b44ce4487890e 0x26760a88c9c8913) (w 0x6660cc819d0311 0x6761d98a6b07f5 0xd0c5d4822116e5 0x153c2764b73868e)) (q (w 0x49c2884ca58a92 0x32a63318988994f 0x2cb2655c5c70dad 0x1d0c2dc4cad8762) (w 0x13ec01a84fc995f 0x32ce0db815c9963 0x25ca65ac2b90359 0x7742db49738a76))) (q (q (w 0x1ce425f85ba996f 0x32ee05781ac9973 0x1142562c58f1589 0x12440d64cbd8966) (w 0x330637886c0997f 0x82a661c6df0a4d 0xf4c3924cc5851e 0x33262f08500998f)) (q (w 0x5aa65dc5931975 0x332e0848191004a 0x16f2666c7351341 0x124c29345bd896a) (w 0x14bc29245278a4a 0x1b643764ccf8db6 0x334e29c84fc99a3 0x1b0266ac2d307f1))))))) (q (q (q (q (q (q (w 0x18643764cd78606 0x18546684cd98db2 0x33760ef85ba99b7 0x337e290805b0a49) (w 0x337a670c4370a45 0x338e36d84d90a5e 0x181c11b84990d01 0x5342954ce58c1a)) (q (w 0x14cc39f86ec99cf 0x148c6728ce98db6 0x10ec30680590a66 0x19242f24ceb8db6) (w 0x33be32c820a99db 0x1792678c1c70b71 0x176c3764cf3866a 0x33d64ac85030d8e))) (q (q (w 0x33de324864f0849 0x24ca4f6c21b13d9 0x6d45164cf98b02 0x33f621b852a99f7) (w 0x14c467fc10d09f9 0x1b343904d0189b2 0x34162ad84fc9a07 0x337a683c49f0b49)) (q (w 0x1c92684c6c30d9a 0x7842dc4b039606 0x12e42db4d0b8e7a 0x343e33289889a1b) (w 0x34460ef83cb0315 0x13f2689c1d90b7d 0x192438f4d1589ba 0x163c0a08ce08e3f)))) (q (q (q (w 0x345e14a865e99c3 0x5aa68cc5c70bcd 0x1c7268dc11d00c2 0x119c23484fb0d9a) (w 0x28be1d98a2e9a3b 0x256a68fc1c70b6d 0xa4c32f4d21824e 0x349616a86949a47)) (q (w 0x32a693c10d17b9 0x265a694c4bd0126 0x19ec3554d2b87b2 0x34be2b484ea9a5b) (w 0xfea698c4df0a49 0x1ce44cb4d338372 0x34de37183549a6b 0x82a69cc7b70451))) (q (q (w 0x254c1a24d3b851a 0x149421d8c449a7b 0x622622c6df0a46 0xab43404d3f8126) (w 0xbae16f82ea9a83 0x280c33c82e30d55 0x13342884d438e4a 0x11842a484489a8b)) (q (w 0x282e3708a0a9a8f 0x28726a4c5390dd9 0x179450ec5e30516 0x19244cb871d0d96) (w 0xa8c1124d4b8e66 0x21226a6c5f50bf2 0x5642d54d4f8b8e 0xf4c39d87249aa3))))) (q (q (q (q (w 0x9bc5018c289aa7 0x3bc07b83ec9aab 0x35662b48a6c9aaf 0x356e26e81070ebd) (w 0x357609389530685 0xa4c1cbc39704dd 0x351a6afc7210e3a 0xcac386801d07da)) (q (w 0xcaa6b0c3290e1e 0x4e44d248399072 0xc1c0108c74934b 0x13a4195832f0606) (w 0x7f4176825e9ac7 0x19642f441fd80f6 0x353e30b8d4e8cb3 0x1eac0958bc103f1))) (q (q (w 0x35963e387c30eb6 0xed4194827b0e29 0xd1402585109acf 0x11dc2194d698256) (w 0x35b62c089c09ad7 0x1752573c23515cd 0x1fe44264d6f8c5e 0x260e4c1850e9ae3)) (q (w 0x108a6b9c06b02c5 0x81c5214d758412 0x35e63b4806c9aef 0x1d326bdc49b0d01) (w 0x16043944d7d8dca 0x190c3864d7f8de2 0x360e2b4895c9b03 0x30da6c2c64b0845)))) (q (q (q (w 0x125421f4c37845a 0x362642486091b0f 0x19726c5c3a71365 0x2d4a32ec471052a) (w 0x14026c6c06f0ed2 0x3a455f4d8f8d9a 0x1fc1708ace957f 0x364e24685be9b23)) (q (w 0x15d26cac6f70d81 0x6dc2d4457588ae 0xfac0d64d978b02 0x1adc4ef4d998142) (w 0x2b9a6cdcbe308ee 0x115c34b4ae78dc2 0xc5c57b4d9d88c2 0x36862b48a9c9b3f))) (q (q (w 0x1aac359848f0d05 0x193c25c86b29b47 0x369e1e989a89b4b 0x345a6d4c46f0849) (w 0x1a3460b4d1788e2 0x333e26c8cce982f 0x324a6d3c73b1b4d 0x1b646554c938db2)) (q (w 0x2676371899c9957 0x30da69fc1dd1a7d 0x1a345de4c378c36 0x2ef62b68bfc8d1b) (w 0x2cc25fec1b319a9 0x186c6a14b318d86 0x21400480869a87 0x132422584c6810b)))))) (q (q (q (q (q (w 0x182c362860e810f 0x132630f8d4a898f 0x2632305c56d101d 0x159c224460f83da) (w 0x170c502480f8ac2 0x29c43668cc8940b 0xf64664c7210e4a 0xdc62c4d4b8232)) (q (w 0x29c439286cd0a02 0x36ae08c83d91342 0x6426d6cadd10fd 0x36be392865d8cba) (w 0xcb26d8c21b1401 0x1941254db383ea 0x71c0c84db5843a 0x1bec4d04db7964e))) (q (q (w 0x36ee39989969b73 0x14426dec46d0e49 0x16e26dfc4d50242 0xe341a04dc18a86) (w 0x3716093815e9b87 0x143a6e3c2ad189d 0x10ac4f74dc98242 0x24d428681211b97)) (q (w 0x373e31985d29b9b 0x323c224856509d5 0xc2c1a24dd187da 0x29342754dd38252) (w 0x1ddc07c4dd58ada 0x9cc0fd4dd78a2a 0x376e0938d3c9bb3 0x16e26eec4ab11dd)))) (q (q (q (w 0x4ac6eb4d939b26 0x16ea6efc1270252 0xa8c34a4de18972 0x1adc6514de38536) (w 0x379629684fa9947 0x2e4a6f3c0f51061 0x37a6347869504ee 0x1c3a403c54f100d)) (q (w 0x6cc6364deb8766 0xad4148839698db 0x6a44c781890316 0xd04023812e8523) (w 0x18d43c542b58686 0xe5e2eb85d508ba 0x263e37b85850e51 0x10ca4a6c94d0e55))) (q (q (w 0x10442774ded8ffa 0x16142c3878a9bdf 0x37ce182893c9be3 0x12ec6fac4b508a1) (w 0x16ac22b85a89bef 0x1b6c39986ec9bf3 0x2234298890a9bf7 0x14bc29e88829bfb)) (q (w 0x14dc4404dfd9bfa 0x1eec1134dff91ea 0x1f6c4124e018eb6 0xb3c3c545758aea) (w 0x37f46ff42cf97be 0x185c3044dfd8dca 0x1d326ffc5c7045e 0x14543b14e038c92))))) (q (q (q (q (w 0x7e43ad87ae9c0b 0x1f0c3db82249c0f 0x382e2c387309c13 0x38362bd85610b51) (w 0x17da707c5810e61 0x2802708c3450d7a 0x5242924e138442 0x64270ac4e10dc6)) (q (w 0xcb20cac18f032a 0x1b3c38e4e1783da 0xa5414981909c33 0x1f5c40f856e9c37) (w 0xcac00e8e069c3b 0xa8c5004e078652 0x15943c589891c3f 0x38861da83ad0ada))) (q (q (w 0x19ac39484790d1d 0x8c421d860c9c47 0x3346eb4e258dbe 0x15fc2bd88029c4f) (w 0x38ae14f86749c53 0xd0a716c4690b6d 0x1b846ff4e2f824e 0x38ce029843e9c63)) (q (w 0x38d6304805d0c0d 0x38de40187f90865 0x1842673c43b19cd 0x4ac4f74e39887e) (w 0x38f607a815e9c77 0x376a71fc6390f15 0x15243c54e418436 0x39160f6824e9c87)))) (q (q (q (w 0x932723c429098d 0xfb46f64e4980d6 0xd5421482849bdb 0x108a142c6e10c22) (w 0x1afc6534e4b806a 0x2b0c2f24e4d868a 0x393e26a86c09587 0x3a728c1290a1d)) (q (w 0x31d428840dd81ba 0x49c5bb8ca69ca7 0x3956299843e96ef 0x32c26f2c4d91bc9) (w 0x4740ae4e5789b2 0x396e28583469cb3 0x9fc2ea4e5d961e 0xebc3e44e5f84f2))) (q (q (w 0xb40c54e618752 0xec41fa402d831a 0x399610d8a109cc7 0x399e1828307168d) (w 0xd02734c56914cd 0x1e2a405c21b1016 0x262a735c3ab0766 0x1b24c5c30b0ea6)) (q (w 0x4ac5724e059c0a 0x1eac3e14ae5885a 0x1bcc2b2870a9cdb 0x86c72e8e409cdf) (w 0x39760778c749c83 0x86c4058e5b13d5 0x39c62b48aa69cb7 0xcba739c56315c5)))))))) (q (q (q (q (q (q (q (w 0x43427f4e7583ca 0x39e602b84409cef 0x36ca73dc0330415 0xc141944e7d81e2) (w 0x3a0618483409cff 0x3a0e2c1866f0e51 0x29dc19680f10829 0x164429685b6882b)) (q (w 0x3a1e2f9824a9d0b 0x3a260f482c9049d 0x137418c81451559 0x3a2e076815e955b) (w 0x104c2eb4e8d8242 0x10b45874e8f83de 0x161c2244e91843a 0x3a565a4815c9d27))) (q (q (w 0x143274bc0f51685 0x6fa74cc4771946 0x1c2a74dc4490f4a 0x19ac34a4e9d8ada) (w 0x1d52750c4791d3f 0xfd2751c7c30432 0x15243854ea585aa 0x4941f64ea78de6)) (q (w 0xeb43864ea98242 0x16c21f4eab8dea 0x3abe0cf80c09d5b 0x3ac61d982d107e9) (w 0x1f6e3ed88250ae5 0x5c41ca4eb38b0e 0x3ade22d87da9d6b 0x49c02180411c99)))) (q (q (q (w 0x3ae63df87b49c9b 0x18dc38584570d1d 0x3ae675c82269d77 0x3752576caed1291) (w 0x2c2114ebd899a 0x3b0623f84489d7f 0x2a82761c73d198d 0x8442fd4aa1822e)) (q (w 0x3b1e10883469d8b 0x1aba764c0310321 0x1ad42fb4ecb897e 0x3b3e3328ad11d9b) (w 0x3b463ac87dd0775 0xca2520c56b1481 0x3b4e1fa8a010482 0x2aaa5c0cb810569))) (q (q (w 0x6e466a4aab8632 0x10cc23f869499ab 0x4943a987f71ad6 0x133449a850d0242) (w 0x194092815e9dab 0x3b66025824c9daf 0x144476dc4330086 0x1f6422487f71d52)) (q (w 0x3b7e6528ea11dbb 0x389a770c1b3133d 0x24d42868ee38092 0x7bc1274ee5899a) (w 0x3b7c76a4ee78026 0x133427684ef08b6 0x3b7e71b85109dab 0x1442774c021049d))))) (q (q (q (q (w 0xfe2775c93508fa 0x9e41fd4eed82aa 0x934124815b03f6 0x351c64784ea9ddf) (w 0x17cc34a869108b2 0x1d6c1f687af1dde 0x24d42888ea1085a 0x3b407984cd1dda)) (q (w 0x10b42884eef85aa 0x307a778cea907da 0x112420b8ef38a92 0xfc6a24ef58fe6) (w 0x351610e842d049a 0xfd277bce0b13f9 0x174a77cc7c5071a 0x200c20784eb1a8e))) (q (q (w 0x24d4288847d0aa2 0x3be436084cd1dda 0x1334778875b0eaa 0x170c6a280ed01e6) (w 0x3bf639c89a09df7 0x13aa1c9c3930aa5 0x1de22a9c40f0f9a 0x19bc3e384490b0a)) (q (w 0x2fd460482411612 0xb24778875b108e 0x3baa3e6ce91057e 0x159440183f702aa) (w 0x1d543e38c010756 0x3b407984cd0eb6 0x3bae2a686c097eb 0x1d6c4148ef90ae6)))) (q (q (q (w 0x10ac6064eff9de2 0x133477884491b9a 0x1e2c31f8c08981b 0x2b8a780c2170486) (w 0x3c0e584824903d2 0x1bc4360830d1e02 0x24d4288847d0b86 0x159460681211d1a)) (q (w 0x3c0674885c3099a 0x1434782c47f1301 0x1142784c5871e0f 0x6cc0374f0b8b26) (w 0x11f45f28c089e1b 0x24d42888247194a 0x116c3e681211d1a 0x1334277841309da))) (q (q (w 0x1c1418686c097cb 0x91c23e8c0910b2 0x48474689350a22 0x3a445f28565181a) (w 0x104c276845b0b86 0x2f9615f84cd09de 0x1f6a77fc4cd1dfd 0x48449a8ea1194a)) (q (w 0x20a42b94f0f9dfe 0x14442868ea9194a 0x133427684ef08b6 0x3c4e22385729e23) (w 0x3be4360870707e9 0x93c09285cf0eb6 0x104c2668e8d02be 0x3c5623e8f049df3)))))) (q (q (q (q (q (w 0x3c5e2b984470865 0x1bd412585d10e19 0x1d6c3da87c70452 0x58c09283f10ea6) (w 0xb242098e8d02be 0x3c5c7884f19857e 0x49475487fd1052 0x13b4277845b02be)) (q (w 0x3a3477f4f17899a 0x13b4277845b063e 0x7442df4eff899a 0x3bfc78dcadd097e) (w 0x2f9478088f30e72 0x104c276845b0d0a 0x54c37285050a86 0x133427788e909ca))) (q (q (w 0x3c3a77fce910b86 0x3bfc47782d51e02 0x116c18f85c31d22 0x1334277841309da) (w 0x3c5c39c8f1a9dff 0x3c1a780c8e911e6 0x2b7425f85b70af2 0x116c2668edd1df2)) (q (w 0x114276ec5650826 0x3be62c685930126 0x18425f85b70196 0xaf41698f1910ca) (w 0x13b478081c71dba 0x1b9428285430826 0x13bc47484e502a6 0xb5476a4edd899a)))) (q (q (q (w 0xc7c77f8edd11de 0x3b7626684ef0826 0x16ac77fcd6b0a19 0x116c5d28be51c52) (w 0x3aa43fe875509da 0x6dc0ae81250242 0x2f9626684ef0826 0xb5476a892d101d)) (q (w 0x6dc0ae8ea917ca 0x1334277841309da 0x1da40374be59dba 0x3aa47494ed58892) (w 0x2f965f288969dbb 0xb2415f8bf50f99 0x3a442a98efb05aa 0x3cc18f84cd0b86))) (q (q (w 0x3b623e6cbe501da 0x3aa41f6851100ca 0x9941de83f29db3 0x55c744824d0452) (w 0x11f476d43bd82aa 0x3bb426689350a22 0x3cc2668ed90ffa 0x1de43e143f381da)) (q (w 0x3c06715808c9df7 0x3bec3e18f078b0e 0x3cc1f6875510a6 0xafc164868501da) (w 0x213478087c29df7 0x154c35a872a9e03 0x3c3e42984491c56 0x212c35e85530fb1))))) (q (q (q (q (w 0x23437c8675072a 0x3c3c3cc87c902e2 0x11f41f885851e1f 0x19449a851102c2) (w 0x3b42668efb024a 0xfcc15f82c90d0a 0xb240928bf49df7 0x15946004bf5857e)) (q (w 0x1c3a78bc8030f86 0x2e5a78cc5650de6 0x4943ad8eed0ef2 0x3b407989351e37) (w 0x2e5c16a8f069e3b 0x1f7c3da83bd1e0f 0x1d543a9875b10a6 0x2f5a1dec1251d52))) (q (q (w 0x12c494824b07b2 0xfcc6f682d500ca 0x1b941de851108fa 0x3a41f78153099a) (w 0x3bec78e80ed01e6 0xef618f8be50f9a 0x2f5e5de8bf51dd9 0x5841f88f191e1d)) (q (w 0xafc78b875500ca 0x11f41f982d50592 0xef45de8bd70a22 0x3c7407680f3099a) (w 0x200a1decbe50f9a 0x37e42d484770ac2 0x1f3626685ab0a1a 0x2cea5f2c5850891)))) (q (q (q (w 0x161c5f24b3b87b2 0x1b940e38b3a97eb 0x1c3277dc3ef02a6 0xef444b4f178c7e) (w 0x3c7620784ea877b 0x38dc10d8dd313dd 0x329422d84131c9a 0x11f427684ef1b8a)) (q (w 0x49c49a84cd194e 0x3c7e23e8dec93df 0xd1a790c0ed01e6 0x39047908f238432) (w 0x24d42668ca713de 0x393476a49ef824e 0x329422d84130366 0x13b427789471b8a))) (q (q (w 0x24d42668ca708fa 0x37ac5b94e41824e 0x154444e8efb114e 0x1d542248e290a92) (w 0x170c2168ef10aa6 0x1334653847d0b92 0x3cc0748127126a 0xef44f78e4101da)) (q (w 0x133478f8ca696e7 0x3b40798127126a 0x2dcc1de89ef1c82 0x3906025834696e7) (w 0xef40938ca716e6 0xd5c47143bd899a 0x26e43604b7391a2 0x13342e184ed0a9a))))))) (q (q (q (q (q (q (w 0x175c54186c09dab 0x3bee07484e90a9a 0xe4e35c83930f89 0xc7c1ec8efb1b2a) (w 0xe4c3604d95899a 0x36545b985650de6 0x154c3ad8c0d1daa 0xc7c26685c31d1e)) (q (w 0x24d40928121077a 0x1bce23f87308727 0x13bc2098d959bda 0xe4c49a8121024a) (w 0x8a276ac4cd0a1a 0x3bee125824f0536 0x133428686f3101d 0x3c7c6b585a69e3f))) (q (q (w 0xd5c3678afd118e 0x1b941ec833b17c2 0x554074850d02a6 0x7942668ea90ffa) (w 0x3cc3a987b51df6 0xe4c76a81570242 0x37b22d3c935024a 0x3cc2d38b731e0a)) (q (w 0x48409283931daa 0xef426689350a1a 0x11f42cf8e9a8727 0x3a34288815d00d6) (w 0x13b46528c0d0242 0x3a3c7488393077a 0x169e26685c30aa6 0x3032746c06b049d)))) (q (q (q (w 0x154c2d380ed0b0a 0x13342e18e911d1e 0x11f43eb45a78726 0x15cc788881f181b) (w 0x13b4277845b194a 0x3aa44074e9b899a 0x167c2bf815d1dab 0x57a788c4cd09da)) (q (w 0x3c7e75483ed00ca 0x1fdc28880050865 0x11243ec8ea91e3e 0x13bc22d8ca50b0e) (w 0x13bc20984cd09da 0x12c1254f25899a 0x49403285111e4f 0x1ed40ab8efa9e53))) (q (q (w 0x3ca479087530a22 0x3cae07680f3099a 0x1b041c687d51665 0x13ac2e885cf0e26) (w 0x5ba3eac5490aa2 0x19d40464b338ba2 0x6fc5e682d70f8e 0x3cb60b081e90de2)) (q (w 0x3aa476c884b048e 0x11243ec87ff0f4a 0x7a43ea8bbd01e6 0xc7c79280ed1e56) (w 0x238c2c08587099a 0x3a40a986e517fe 0xef47928f2b03ca 0x231a3eac3930b4e))))) (q (q (q (q (w 0xcec3678afd0b02 0x15ca797c35707b2 0x207c42582471e5a 0x1ffc3d28ea91db2) (w 0x161c22487d70fb2 0x3b407984cd0b0a 0x2ccc2754f2d9e56 0x2ef479584cd1e5a)) (q (w 0x7947978bcf1667 0x16047928f2b01d2 0xef41c985a70faa 0xd5c449439393de) (w 0xe4e1c983bd112a 0x39342248ba907d9 0x3714652845b0826 0x329c23e84ed09de))) (q (q (w 0xef60938935099a 0x170c778855317c9 0x24d42668ca708fa 0x1cf46e045a7824e) (w 0x39046f647d583be 0x169c2668ca708fa 0x24d41de80f301da 0x15ca1c9c393024e)) (q (w 0x48464743bd903e 0x116c5f2c1250b4f 0x1c8c37787289c83 0x34ae39c8d2a9c9b) (w 0x3c9612585f30e61 0x3cae64780170042 0x20fc6c0c6f51b01 0x3cb62b287d70f16)))) (q (q (q (w 0x1c32798c45b1e55 0x111c2b98f338dea 0x1fec32184330f7e 0xb541648821106a) (w 0xfc414d87b50f76 0x92c77d824f036e 0x390400b8021180e 0x13bc22d88d31e62)) (q (w 0x49c266850d09da 0x208649a81250242 0x15b4275845d02dd 0x8a26e8cdd11e63) (w 0x37640fd824d04c2 0x48478d4f359df6 0xe4c41080f311a6 0x4847954821926a))) (q (q (w 0x116c2868935024a 0x3c6e26684ed09de 0x1fec795c6f30865 0x5c0108efb0f76) (w 0x4940938f1b1c82 0x13b4277850d126a 0x203c2d44f1b899a 0xcec3678afd118e)) (q (w 0x3c941ab83cd03ca 0x1d6c3d78f350856 0x143418f87530f6a 0x37445b94f25899a) (w 0x1ebc79a842b1e4a 0x3aa43a9875b0f6a 0x3a4079815502ae 0x49441083ef1e36)))))) (q (q (q (q (q (w 0x24d428681270242 0x20861c9831f099a 0x167c6e8c7031d65 0x3c962f886c09e37) (w 0x37c479bc38d011a 0x6fc16b82cb1e5a 0x161c37884490f4a 0xa6c2cf84cd11c6)) (q (w 0x3cb41de4f1b9e36 0xb242c383bd8fae 0x3c6c796c3f105aa 0x93c125829b0b3e) (w 0x169c60380170042 0x13bc6528ed708b6 0x208426684ed0726 0x1ed42c387d89e37))) (q (q (w 0x840938f1b1df6 0x13b422d85a7002e 0xe4c4108ca51dae 0x262278dc4cd09de) (w 0x1e2c1de838d1e4a 0x6fc16b82cb0de2 0x11243de87a51df6 0x92c14d859f099a)) (q (w 0x2f3c79cc587049e 0x3c6c1f7859f1ba2 0x169c00b8021180e 0x20846528393024e) (w 0x13b4277845b1dae 0x1a44fe4bcf899a 0x2f3c288815f08fa 0x13b42778ca508b6)))) (q (q (q (w 0x2f3e4108393099a 0x3bd26c0c3ab1b01 0x3cc07683ed0b0e 0x366404d4dd1824a) (w 0x5d40bb800f04de 0x2ffc0c5802f051a 0x238c0e383d90322 0xfda5ffc8bf11b2)) (q (w 0x2e5c12586f91e6e 0x2ffe5ff8eed1bb2 0x3744229856d0ace 0x20842bc81530dca) (w 0x13340aa811d01d2 0x1ed43ad87af1e6a 0x3cc0ab80ed0ea6 0xe4c0938125179e))) (q (q (w 0x5bc5ff4d99863e 0x3a42bc81530dca 0x1ebc79a8155023a 0x55c3a987b50eb6) (w 0x160418f8127024a 0x13ac5f2845308ba 0x20841c984cd1b32 0x2ffe5e780ed01e6)) (q (w 0x13aa6ccc5491d25 0x4942668d990b4e 0x25ac15e840a9b33 0x81c0e2873d049e) (w 0x3cbc46488c703ca 0xfbc1e58b7306ae 0x36642c084cd1e62 0x20841c983ed17fe))))) (q (q (q (q (w 0x49c07680f301d2 0x2dce5e78157024a 0x3b641f68dd91e51 0x8240074bff8f62) (w 0x1be42f9872a9b33 0x1ebc6ec8b970496 0x7ec13c83f49ba3 0x37b43d78dd1049e)) (q (w 0x3c026e8c47d0eb6 0xafc6ec82d50f56 0x10b47948edb04e6 0x1ff4288847d1ba2) (w 0xe343604dd197fe 0x1be404683f70bde 0x1d6c6f683f9172e 0x3bd66e8806502b6))) (q (q (w 0x396c1a382191bd9 0x144423e8ef49e37 0x3bd626680f301da 0x1334288847d1e35) (w 0x208477a88d29e37 0xc7c1c98bcf16e6 0x35a45418f288727 0x37b410d83469507)) (q (w 0x11f45e383cb1506 0x3b407484cd0a22 0x37641264a8381e6 0x2a0c1c94ef58496) (w 0xe4e4108bcf16e6 0x225a410c45b191d 0x5c64743938726 0x11f400b89fc9507)))) (q (q (q (w 0x58a5b9c51102be 0x3c442cf8bcf802e 0x3c4626684ef09da 0x2dca797c1770349) (w 0x13bc22d8935194a 0xd1a798c4cd09da 0x112279bc94d0be6 0x3cee2b28f059e0a)) (q (w 0xc1479ec2751da1 0xe2279fca77065e 0x3d0637281530726 0x1f1445c838b05e5) (w 0x170c15e86c115d6 0x3b0c6f6840b0c5e 0x15cc223854d07a6 0x22a41f2875b099a))) (q (q (w 0x22cc45e873d03a6 0x4947548829024e 0x116c28689350242 0xe2e26684ef09da) (w 0xcbc13f83050775 0xe2c6f381ed14ee 0x4843ad87e307de 0x24d47208935024a)) (q (w 0xe2e26684ed09de 0xe2c2b2845b1e09 0x24d475484ed09de 0x1ee21c5c4cd0a1a) (w 0x1ee63178f3515d6 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(22,103364831690885),(66,92369178460297),(67,131956429430928),(69,8412530502476195242009),(70,901179),(88,68010157747887788702957702),(91,8892262985418631422092),(103,508960089911697440),(105,155037179535383),(110,85222151471236),(113,1121523314164293729),(126,1085494518219399313),(154,100615582834820),(159,127007486173270),(183,8389492828),(191,8191210156570895892622),(202,122608164176012),(203,7674638251220450508936),(204,122605681148044),(206,563000535318634528),(254,8560068465856640852101),(290,74357461157846294518423702),(296,76473745654672370307825840),(297,12685058222),(307,220455974060076),(320,4501496501875354673202),(322,4827785482278566801817606686490711),(328,8191075029340084420756),(336,30239925592079),(343,120409141018772),(346,10256777044790389964818),(359,2271852729299684337512623165022254),(373,106115355779241),(376,106115355779217),(377,132504104681649),(391,15089697890763104739346),(453,32071276469752653244150909736186970116),(457,6678478025946548576281),(459,279804977871408416812245041188),(460,9298023808193998979227),(462,67102467358087024095707278),(464,1108009767241474203),(465,563017031214342189),(476,53332421550148),(478,152463117677869349081837802291996481929260),(480,12953559214),(481,139101174472878),(487,247720521641435143),(494,113260906021007),(495,106115691372716),(497,74357239914028594649227462),(502,224851335888900),(505,252566065287033447161404792853),(522,97925795604661681705484313),(548,224306412503116),(579,4058707082415199346758),(580,123709488275604),(611,1071984270166769830),(612,9335174030110768922792),(619,14351972260597132320786),(650,213856219611140),(651,1153060605781205159),(653,23112737947774411899109361344386833404154432815272),(654,33854018585804027250196524),(655,9076811516241478590614),(657,999917878962077846),(659,9076770979996205965462),(660,3285287),(681,454917444139106381),(687,137453853434066),(698,37480131907821365780660300),(723,247614304797868534487954014212),(734,77379554490087314904318097),(738,213861857525859),(742,4501496501875354517541),(769,192970331111500),(773,68725181653069),(775,454893802491289620),(809,184668476852469765),(812,8449626711987856973988),(814,8855504633849214926996),(816,116562259910788),(835,53332421550112),(837,68727060865116),(838,4575283472122811891761),(889,6308880455),(895,9076816018191838306482),(904,68726725247036),(911,9445872508951535780027),(919,7382745147),(935,13826097307),(936,9224227824150620070042),(937,216055242866692),(938,218254266122244),(939,414377898519330836),(940,213858904293420),(941,222652312633348),(942,3318039),(943,7748447747163028619411),(944,37480832969669508069965873),(947,3318025),(948,3350793),(949,140754468438195),(950,8188076111),(951,37782953708079925550268453),(952,9445872479806692130864),(956,770107),(957,3252501),(959,3318037),(960,3350805),(961,12684107808),(963,3252503),(965,3320765255823988736044),(966,3350807),(967,3186971),(968,3219739),(971,3318043),(972,3350811),(977,3318049),(978,3350817),(980,3219749),(981,3252517),(982,3285285),(984,3350821),(985,3186983),(987,3252519),(988,26858348817371920579192592169530421652051481116676),(990,3350823),(991,216057927548972),(992,14646976032994075500562),(993,217707194990636),(994,14905230450026009223186),(995,222105241501740),(996,224854020571180),(998,14610258207224705490976),(999,3285297),(1001,56631425687559),(1002,626472621581253276056335949976),(1003,213861052039244),(1004,216060075294796),(1005,4575224926977527496780),(1010,3350845),(1011,9445872508950864920789),(1013,3219781),(1014,3252549),(1015,3285317),(1016,3318085),(1018,3187015),(1020,3252551),(1021,3318087),(1023,222657145061452),(1024,14942268070955837972498),(1025,217709342736460),(1026,14647120165776485146642),(1027,14757823148216879308818),(1028,15052948535398095282194),(1029,56629546901545),(1031,1837521980522930254),(1032,3318097),(1033,72845455265533976401526924),(1034,218259904036963),(1035,224307217989731),(1036,216060880781411),(1037,222108194734179),(1038,563009333827764284),(1040,3689767687441614946308),(1043,3318109),(1047,3318111),(1048,486444288650321940),(1050,3219821),(1051,454900949786730537),(1052,18135842856281024290144260),(1053,18135842856281025699545094),(1054,486444289120182308),(1056,8560329705973257527462),(1060,8560329705973257527465),(1063,9445872513900076630220),(1066,77380587588826833606058132),(1067,32946549349750620708782124),(1068,250093509938992619872183500836),(1114,2140029502323630850052),(1174,463924093772251215),(1175,84122438606985),(1176,382835107532316694),(1177,1024094),(1178,51682885672982),(1179,563009333223923780),(1180,770131),(1181,108313439240333),(1182,382838957232504857),(1183,382838957366747161),(1184,923346238124015764),(1185,2028384578034299038793861311807492),(1186,1071984270166614182),(1187,391843406298685460),(1188,8188207207),(1189,1080990366486618164),(1190,7382425622),(1191,123710025089228),(1192,15101321420),(1193,51682885394454),(1194,117107988676740),(1195,8560320698775009263749),(1196,9445872506201884500116),(1197,3691421718),(1198,50583374045204),(1199,936832844864536709),(1200,84122774159492),(1201,10268893316),(1202,8744711522236567945300),(1203,140754468921580),(1204,99510097608728),(1205,12953575596),(1206,60480052568134),(1207,119305065365528),(1208,119305065463832),(1209,1013427028241064089),(1210,1116981226327769152),(1211,9445854497302006898841),(1212,8302007694811517321352),(1213,119307280056404),(1214,119307280056406),(1215,35187996295192),(1216,8389509214),(1217,60479448473622),(1218,60479448473670),(1219,47834460618772),(1220,1024110),(1221,25993934493259411985842180),(1222,30240126828564),(1223,7382720599),(1224,117108257234996),(1225,84122639433780),(1226,9150274193224595308596),(1227,1153060609002873020),(1228,117110136283270),(1229,1153060609606557877),(1230,7969961830873688367239),(1231,62126769307665),(1232,140754468946101),(1233,139105066664108),(1234,972861642084778119),(1235,7584145502),(1236,1153060609002676412),(1237,136903761535062),(1238,119307280253014),(1239,9297843613625530097688),(1240,9076770979995400429718),(1241,140754468438125),(1242,1013428677844189334),(1243,770139),(1244,770099),(1245,10268876934),(1246,46733808001044),(1247,77380587593332631719485609),(1248,6308945942),(1249,74357276803008194235818162),(1250,454896551270359060),(1251,32989040254996),(1252,117108257235078),(1253,62126769381408),(1254,68723839246368),(1255,8389361724),(1256,8389492796),(1257,15905824828),(1258,138555311251642),(1259,1013422079700615318),(1260,9187302776163004817432),(1261,1008928926440472731),(1262,67707742001203571661652110),(1263,53332153090118),(1264,45633759518740),(1265,83023128215684),(1266,201766424133708),(1267,33854018585810625662386222),(1268,70126147164355522254413862),(1269,6308683814),(1270,463924093772029993),(1271,3726634162789846163481),(1272,53332488675360),(1273,76171182117838041390874820),(1274,33853944789827131569438764),(1275,310770916827136005),(1276,623994323909329235074650570885),(1277,32989040255012),(1278,3689754181594427990020),(1279,9335097462319832735908),(1280,3691421734),(1281,16980091054),(1282,463926291520200745),(1283,999917878961037335),(1284,12147925126),(1285,9224412492627606724791),(1286,414377896640176147),(1287,76171403451734880096239771),(1288,454892702644117542),(1289,54431530385428),(1290,9335160511064878760114),(1291,486444289657053225),(1292,463926291654434857),(1293,68916630877785510250807444),(1294,584377824689863841435209760933),(1295,1153058409375523029),(1296,100067437764742),(1297,562985691106377760),(1298,436896997308817433),(1299,12953575613),(1300,47833453846550),(1301,108312969494662),(1302,508960090515308561),(1303,563017031214440493),(1304,130306356584580),(1305,9445602263833211363488),(1306,508960088569225241),(1307,138555311210669),(1308,999903583431557270),(1309,563017029805154357),(1310,131956697178221),(1311,1080917241245278233),(1312,563003284902903825),(1313,9335097462319832473764),(1314,184665178586136593),(1315,68725651431484),(1316,201764276387884),(1317,16711491636),(1318,563017029805252677),(1319,127005875298344),(1320,127004800630824),(1321,81919790981188),(1322,1040433780048076967),(1323,103366643679372),(1324,382836208453320729),(1325,11678351515),(1326,125350030385157),(1327,141303956250688),(1328,563017031214735452),(1329,414377898519330841),(1330,846767450393575557),(1331,4612100396326712680473),(1332,563009333223923732),(1333,68725651152941),(1334,563000536661000252),(1335,1130506872711053460),(1336,9445872479811256221844),(1337,4169419059958408093734),(1338,382843355278901268),(1339,382835108740366361),(1340,8707709976289488437393),(1341,1475820599486753849348),(1342,140754468946094),(1343,79172421296209),(1344,846764700809175173),(1345,3689691126247949672454),(1346,238708374114467845),(1347,4169464113549619372064),(1348,117661771554950),(1349,136903762026582),(1350,136903760986196),(1351,30240126844950),(1352,14362091615),(1353,118761551708181),(1354,454892702174330888),(1355,141304224751680),(1356,103364831641747),(1357,7674638263316085088398),(1358,563000534983155732),(1359,72845455256526777146785932),(1360,125908578640005),(1361,63475173264295088192798852),(1362,963862685744357416),(1363,68725651284021),(1364,9224480046622218576019),(1365,945856537129287827),(1366,14295687315),(1367,117110270509203),(1368,633900564823228747904940826758),(1369,130300517253180),(1370,594278926303732231058777817224),(1371,594278926303732227210487120008),(1372,16711360564),(1373,67625669918740),(1374,8560320698774472663204),(1375,118761550553109),(1376,2056286),(1377,71335183677961894102401192),(1378,8302007728900203405472),(1379,9445818456959444779215),(1380,5192923331761425261497769799622866),(1381,69823731201487537983512728),(1382,495452589698629654),(1383,7674638264415596716168),(1384,67077793439838),(1385,1121523316177813670),(1386,9076811514592278274246),(1387,972895730301067411),(1388,118209782145156),(1389,563009333827960868),(1390,79167588868105),(1391,62129319755814),(1392,131957435981998),(1393,4095641104608263618604),(1394,463918594066268167),(1395,8781695141208258961583),(1396,62129320009798),(1397,62129655570480),(1398,62129789788230),(1399,77380144799408473029337248),(1400,9445746396066469306528),(1401,563017031214735420),(1402,8781474434586324025489),(1403,1126004373065261234),(1404,103366643679380),(1405,9445872513900143747260),(1406,1139548159779283125),(1407,9076843046387410083975),(1408,855771900198109279),(1409,77380587521266241387331744),(1410,8892371100950437871782),(1411,8191210148874247389329),(1412,60480052568102),(1413,1080943079768596521),(1414,9076816013242291151026),(1415,56631627399206),(1416,3099287203109908037636),(1417,139104060145787),(1418,9334899240156768485456),(1419,8855301943827497287845),(1420,131951059410985),(1421,1153045214161797215),(1422,9076870068535266418886),(1423,9445872513899606876357),(1424,37783101318059662709923844),(1425,1130533264211607716),(1426,1153060605445652652),(1427,125355601207437),(1428,454896551270432809),(1429,117112082432069),(1430,4612194980714644938793),(1431,1958010),(1432,138004213055654),(1433,1393935426897318482580493641685240839441424405),(1434,1747442840008957956),(1435,14429642884),(1436,508942496047636512),(1437,5132063716899214248877074236506260),(1438,3136320334185749331972),(1439,68727060865084),(1440,1080994217999302821),(1441,382843355748802580),(1442,1153060605445677230),(1443,31131979875570177766735876),(1444,1787959290313760772),(1445,102266259513485),(1446,508963389520142377),(1447,609139043400997661833436709030),(1448,794715),(1449,1837530776884428881),(1450,15053052130835049431118),(1451,15053052131384536842321),(1452,139104060145843),(1453,56631627014151),(1454,508967237811044429),(1455,9298185950420471021628),(1456,9261373529272213880982),(1457,2361457992901419450412),(1458,200664764760108),(1459,119860458823823),(1460,1126004373065261237),(1461,307042983687456031321362907180),(1462,118211795779732),(1463,140754468438110),(1464,76473450268042321884119185),(1465,16617276999079299553541270503644381204),(1466,4575067281746565644332),(1467,47833453879321),(1468,972895730905170070),(1469,14905518706793661481010),(1470,16980336855),(1471,14429888659),(1472,25993934488755812022927364),(1473,3173083187703512612868),(1474,1826938),(1475,68723839295520),(1476,2056415),(1477,247725469510869013),(1478,140754468946029),(1479,37480832969667857997201452),(1480,27808430148951558582222852),(1481,37480722248671019093557292),(1482,490942942623146004),(1483,1819489987478298665),(1484,15089819488501457166344),(1485,105559626096665),(1486,9076820523440733208726),(1487,633901773749088905377800044732),(1488,15053052124237241425952),(1489,1026937827122905229),(1490,53330676416537),(1491,3691167763),(1492,3691192339),(1493,4575211414528975290444),(1494,4575220423377497473100),(1495,9261373529272213979286),(1496,4612194980717128228900),(1497,118761551708341),(1498,972894631594729605),(1499,14967038156),(1500,8254840870),(1501,30239858483222),(1502,68726255427661),(1503,14646962519995230396420),(1504,247725470047715335),(1505,8412674679793524318368),(1506,6494033124651959386247),(1507,12953493558),(1508,118211795779765),(1509,62129655570512),(1510,8187682863),(1511,310765968152494085),(1512,454889953395154949),(1513,6308634671),(1514,68725651243067),(1515,2535551290641667265676168652840981),(1516,9445602263833278513312),(1517,626472621138396292153590710424),(1518,136903627808916),(1519,4132476041012858945552),(1520,614076294861681134167680811156),(1521,67076719501344),(1522,30226355566146061338861572),(1523,3691388975),(1524,74357830281905344559374511),(1525,972895727079120967),(1526,609136625549340423124380074134),(1527,167679415926828),(1528,33852284393686771224117264),(1529,486444287844851717),(1530,224306748121164),(1531,3099395315889445421062),(1532,8191327264458147291268),(1533,90716957876292),(1534,35736879570961),(1535,8295753142198552356305400806653956),(1536,68725651284027),(1537,549495786166698034),(1538,56631627227183),(1539,382828510462550021),(1540,59380540940324),(1541,30528771529027799841030148),(1542,1751952487889862727),(1543,463924644199129120),(1544,217709812637772),(1545,9076798002144061317270),(1546,3468393252709913182252),(1547,1639378441399312433),(1548,12684599388),(1549,59380540940356),(1550,972894631594729619),(1551,50583642480708),(1552,55531578957860),(1553,2515249074903823188992562502352900),(1554,9076766462650871070886),(1555,105015642800300),(1556,139104060145851),(1557,9445818439365111021713),(1558,16040018014),(1559,16711589942),(1560,139102651007180),(1561,1427703210793713745),(1562,563003286044188704),(1563,9076883578782177681577),(1564,122610177990860),(1565,562985690770808864),(1566,222657614962764),(1567,609136625549358428175966994566),(1568,1139510223473770644),(1569,508966138433806377),(1570,8523395679932774531204),(1571,923341288442593425),(1572,8892267488468502978700),(1573,6493974569610130817159),(1574,14631403599),(1575,131957436063918),(1576,80274080768134),(1577,959370086871089316),(1578,463926291318824992),(1579,549493036985049138),(1580,130307430326404),(1581,1468220762757849127),(1582,1643868844672458756),(1583,33853944789819434383802372),(1584,8560081976655523119113),(1585,56628540227631),(1586,2089231806845254059076751080964100),(1587,761188611106349190),(1588,92918531629193),(1589,119860794867909),(1590,292766964148019217),(1591,454914145603756037),(1592,563017030878896181),(1593,33853944789819433645621292),(1594,1992356458997280194564),(1595,68727060881502),(1596,563012083211083824),(1597,1139548160853377249),(1598,1153060609606951141),(1599,633901773896658357116762423493),(1600,10402971780),(1601,8892375604549394137252),(1602,74357129233564152391721113),(1603,7010550965915685666961),(1604,689131017068421252),(1605,508966138030718993),(1606,609136020532996765652402487430),(1607,3689691126247949647876),(1608,8892375604550803300525),(1609,9187550532977523703905),(1610,1062977070912282788),(1611,1121526065091354820),(1612,100615448576132),(1613,12282159236),(1614,9076770979996407218326),(1615,9187519006128649724039),(1616,1121527164602982497),(1617,62128715882575),(1618,52232909922324),(1619,391858252256043033),(1620,1958013),(1621,9224493560170953719986),(1622,4612194980714980483113),(1623,9187491980683802845344),(1624,118761551708293),(1625,436884899660742676),(1626,8818543570815791923350),(1627,1013431976446263441),(1628,9335137992517187010705),(1629,8301967182757513920662),(1630,1085491219885859020),(1631,8191295734861366821014),(1632,68726054076466),(1633,8523368657784919343254),(1634,1067452079008948356),(1635,140754468831425),(1636,77380587539278989488464020),(1637,7969840204543671058565),(1638,1139548161390158005),(1639,1121518367436087446),(1640,1153058409375654104),(1641,1121520016569286804),(1642,53330676359185),(1643,549493036112338997),(1644,1153058409979633880),(1645,1153058409308528856),(1646,1153045214564843713),(1647,9076798002144061571207),(1648,8302007728900203028615),(1649,1121518367436087431),(1650,609139043437913678975786860679),(1651,9076838537839242788999),(1652,1121528813937500375),(1653,75264192600716641195188359),(1654,9335137996365948010660),(1655,71637304344289428509073540),(1656,140752589668568),(1657,8707908163813707849909),(1658,633901773859715317827228033172),(1659,1139543212782297220),(1660,8389402711),(1661,508960090515251217),(1662,74357129229057803783684231),(1663,118761551708313),(1664,14430150809),(1665,140754468626620),(1666,986407079945396372),(1667,114905475432540),(1668,1130525566757953671),(1669,9335065933273479258265),(1670,8892344075504450117792),(1671,8389533799),(1672,1013416031178408084),(1673,1153045214162190489),(1674,118761551200403),(1675,138554573168781),(1676,1044962122512498852),(1677,7969714099905477402633),(1678,9445872495206566863053),(1679,123709958062288),(1680,47832447229977),(1681,1135039063399170237),(1682,508967236401635369),(1683,136903627808921),(1684,8892253978219376681096),(1685,1139543212245655733),(1686,77380144848956864486310063),(1687,563003285440184388),(1688,9076798003793396162710),(1689,436884902009765905),(1690,1139543212245655740),(1691,7932955736241568268438),(1692,14647174191377277050886),(1693,810740302977540228),(1694,423386197419933718),(1695,1013422626436186257),(1696,131957436039345),(1697,9445872508952005894313),(1698,3800421139084214607879),(1699,1837528577726980174),(1700,9445854497302006997205),(1701,1153060608197435573),(1702,88859848212345678522023942),(1703,1040457421293019305),(1704,3579091732646768861193),(1705,139104396083393),(1706,139104060031148),(1707,1842018980395655174),(1708,563003285440069692),(1709,959366236768223379),(1710,51682885427225),(1711,1153060609606541486),(1712,2535603286540910613948541442342918),(1713,230282539526668469289428901894),(1714,16617114660564635238629881849370001412),(1715,563000534513369133),(1716,391858251249369095),(1717,1468229559052197894),(1718,6510272534),(1719,130298906689572),(1720,3006791),(1721,184665178586120209),(1722,8449563661043385147557),(1723,9335097462319832539309),(1724,15089544747482167164932),(1725,131957435777167),(1726,1157557060663509113),(1727,68726859505751),(1728,901258131664140871547753029676),(1729,563003285574426644),(1730,8892398122548000759940),(1731,131406002446470),(1732,4990047236500344315675665480597638),(1733,140754467790909),(1734,2292152472784079615701248995540996),(1735,138003005079700),(1736,7674633757517434527889),(1737,1153045214162182304),(1738,3763559168435592151044),(1739,436899747228819481),(1740,1031423831544316038),(1741,436896998047211552),(1742,62128648724528),(1743,1126004373065261239),(1744,4612122914324513988628),(1745,77380144848956866029813934),(1746,77380587593332632860598448),(1747,139104395829441),(1748,125357547167876),(1749,1153060608130326709),(1750,83572547723273),(1751,77380587588826831726575764),(1752,56628540252201),(1753,454892702778163205),(1754,463893304023654407),(1755,8412728710893082550420),(1756,140754468692149),(1757,1139547611097505980),(1758,1153060606586691772),(1759,47833453633555),(1760,633900261816965557705730424984),(1761,33539064520742),(1762,391843405828882440),(1763,131957436063921),(1764,423386199231766547),(1765,255042852133805447216663412740),(1766,17115717215089039464917264092310323204),(1767,508962289807368260),(1768,1115166581682978886389284206286949649234329604),(1769,47832447107091),(1770,563017029335531597),(1771,1918569481602930360324),(1772,10773348927599706152964),(1773,423386197419933721),(1774,131947905556497),(1775,3209981195393813356548),(1776,9445818456959444689056),(1777,62127776063527),(1778,123709488275652),(1780,307043285955912527111399260236),(1781,563017029805154349),(1782,3763487110841554223108),(1783,382851053470777349),(1784,3505273228957730586668),(1785,382838957635182617),(1786,1013429776953213073),(1787,123709689569425),(1788,53332622811168),(1789,9335174030110970544343),(1790,1121515609998917656),(1791,9076870067985376010409),(1792,30829305680793252013326340),(1793,77682819079764236593529024),(1794,885524789128048197636),(1795,247606143699950350403966746630),(1796,17531416839961858464342022),(1797,7382687823),(1798,436899197473169440),(1799,7382769751),(1800,495452587550883862),(1801,56628540252207),(1802,999917878961954963),(1803,454892702778335252),(1804,140754468831411),(1805,130303739035796),(1806,3542193746401240399948),(1807,61026586763311),(1808,37782363340203725060235317),(1809,67077793480783),(1810,8560329705974398263431),(1811,1918569482702643314692),(1812,1783478785128718412),(1813,13503521126143398363185),(1814,8744770122914773704864),(1815,47832447205401),(1816,1071983720276615337),(1817,117661570228361),(1818,9076870068535266394247),(1819,3763541157889266212870),(1820,609138438938087858917432672390),(1821,222855504085979446974875844612),(1822,382835107062530056),(1823,309519165997544756920166334510),(1824,30226576976614541754556420),(1825,28715419661567709145317420),(1826,454892702644117512),(1827,1071984270166507591),(1828,216195324652494865),(1829,116561924366485),(1830,1139540460714180702),(1831,549493036447842323),(1832,423386199232012307),(1833,215426352397745645625091866628),(1834,9187491977934352736390),(1835,118761685950597),(1836,83015275585556),(1837,56630687752233),(1838,210466129132542415076772069380),(1839,55531914371117),(1840,1842007985816510510),(1841,68723839246384),(1842,3800484172986658979881),(1843,31131795439656287464644612),(1844,4612122914324849532953),(1845,37782252628212986168188974),(1846,161082346160172),(1847,68726725238869),(1848,563003285440045109),(1849,309518561313305554164793163820),(1850,90713736257556),(1851,972894631594852505),(1852,126457663250575),(1853,810742502202318997),(1854,454892702778204165),(1855,32989308690468),(1856,3959873574),(1857,67077122302031),(1858,1013428127954239648),(1859,4095641094160554164232),(1860,454899299512557576),(1861,382819713698390024),(1862,216195324518277137),(1863,454917444138770437),(1864,463926292795170823),(1865,1837520880809992268),(1866,14646962510098753290244),(1867,382843355748802585),(1868,508958440778506319),(1869,307038147467718293178493861892),(1870,563017030879060045),(1871,62127776325680),(1872,62128782958640),(1873,143617668984422448746939432964),(1874,62126769537065),(1875,68726725271643),(1876,1842020078028251140),(1877,68726724976693),(1878,117661570228375),(1879,57732701861173651116753032),(1880,68727060570157),(1881,37480242610808754581200972),(1882,85233771693742297719390226),(1883,4575224926977527496773),(1884,30829748429675369062522886),(1885,563017031214809165),(1886,563017029469773901),(1887,116561924366483),(1888,1837529676902924359),(1889,139104060448961),(1890,91816603738182),(1891,11207630870),(1892,887312491423629445),(1893,77380144857966263972266129),(1894,67627347927078),(1895,62129319952422),(1896,4575080794195117850668),(1897,2398346975800010883113),(1898,240188478356786131135161884676),(1899,391835709247488007),(1900,1012661249297499906464179961860),(1901,12027736546106338050089),(1902,28715309021635661319561220),(1903,252566972055261712116812529670),(1904,62126769250321),(1905,2619671858843062804484),(1906,28412966877247168307175428),(1907,454889953395122181),(1908,310774765319159813),(1909,441403896880578610),(1910,292760365736058901),(1911,18777434776265417956711869554173878293),(1912,123616465476733266517180420),(1913,52232909922372),(1914,88255274414892394825711620),(1915,33249149793588844534734852),(1916,123710024589453),(1917,88859811120683203371794438),(1918,1139548160853287093),(1919,98531217857769513719308294),(1920,119687788671930845469458476),(1921,255046176790489844744339136550),(1923,1000366172218645681522445000745),(1924,68725315878991),(1925,123710025187532),(1926,653651987263137681299793297412),(1927,1248980583106747712942577361635924842807394322),(1928,3579096240098713477140),(1929,12839492374438441771084),(1930,8389255239),(1931,563017030409093165),(1932,68725584339004),(1933,235234904736993083466977525764),(1934,454914145604223053),(1935,123615874973725988535549956),(1936,30831113664392051436986374),(1937,30239321407495),(1938,4501505510174120886311),(1939,319778115947659271),(1940,3210102786537310855175),(1941,1468229559924613126),(1942,9135455798410426239723731270022572569425323827233),(1943,855786744276238478),(1944,3689740674640413638676),(1945,68726724984891),(1946,48855051561269917769169213553247305732),(1947,56629614010390),(1948,766322607995478850228662463234060118754182798778833108998),(1949,123315045710100101176328263),(1950,4575080794195117875246),(1951,2515229260004254336623744943071252),(1952,7084306395568158711833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695528,get4 s2695528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ee42e482f31b5d 0x102c0c582bd02ee 0x22f439e8ec307a6 0x22a41f281c51166) (w 0x3a407a81571266 0x1d6c3da87af0716 0x49409081270ea6 0xf4c205438b926a)) (q (w 0x22cc45e83e50e7a 0x3cfc3dcc1b11152 0x3bea6f3c2bd07de 0x1ef44c08f058be6) (w 0x92c266850d1e76 0x3cfe215878a9e77 0x93c14d8f3b1bcd 0x13bc22d80210496))) (q (q (w 0x3cc0348c0709da 0x49c0928f410716 0xe2e1c984cd126a 0x29dc1838f1f1d25) (w 0x169c5b94de783da 0x13bc22d8ca51dae 0x22b22d3c4cd09da 0x13bc22d8ca51bce)) (q (w 0xe4c2d384cd09da 0x170c78045a78716 0x3bb42a982bf05aa 0x3a242c285871dba) (w 0x133409281570eaa 0x212c7834b7381da 0x1f643ff8ef11db2 0x3b662c28de78892)))) (q (q (q (w 0x217c45c81b11971 0x19416982d502c2 0x154c2e18f2107e6 0x2dcc288847d1db2) (w 0x3b42bc84cd117a 0x1f121f9c0f51166 0x17443608f290eb6 0x3a9c2758c010b96)) (q (w 0x379c26685490aa2 0x2ef45eb851108fa 0x3b426689ef07e6 0x3aa45fa43f381ea) (w 0x11247788b328f8b 0x1f14288847d0b0a 0x22ac3ea88bd177a 0x139437283f313de))) (q (q (w 0x15e40a984cd0a0a 0xfce07a88b301da 0x217c3e2ccb91171 0x71c77682d305aa) (w 0x1f124f7c8b3117a 0x1ac219885f1dde 0x1ff40e38dd100ca 0x22cc45e83f317fe)) (q (w 0x15e44f7851108fa 0x1f1626680f501da 0x161c3788ebd0891 0x22ac3e289ef8b0a) (w 0x3d41c583f317fe 0x13342d380ed0726 0x1f544f788bc8f8b 0x22cc1f98bff0f8a))))) (q (q (q (q (w 0x13942d380f501da 0x54c1c984cd0a0a 0xfce1c585790dca 0x1ee22d3cf2d1155) (w 0x42d383ef1e72 0xe2c6038dc5194a 0xaf420984ed08b6 0x84125824f0536)) (q (w 0xe4c26680f309de 0x3bea2d3c3f300d2 0x1efc24187b50bea 0x92c127829b0f16) (w 0xc1413a8df08f73 0xa6c2d38a77065e 0x116c010824b049e 0x3cc03484ed09de))) (q (q (w 0xe2e266838b07e6 0x203c1f9c47f1c15 0x14343e2cea90b4f 0x2cce26684ed126a) (w 0x11246f487bd1e09 0x11fc58a4b738496 0x102c39d88b916e6 0x22ac15e83e507a6)) (q (w 0x6c40db85a3049e 0x1a460384130042 0x159c2b488bd1666 0x143427684ef0ac2) (w 0x49c4548125099a 0x5543e64b15926a 0x49458a80f30eaa 0x3bea3e6c9350242)))) (q (q (q (w 0x1ed46e684771aa2 0x7b47548753101e 0x49409081270826 0x1584277850d126a) (w 0x133407a84ed0ace 0x9d414d8ed0962b 0xcbc125824f060a 0x6dc5f2802114ee)) (q (w 0x15a458a8a8302c6 0x3d427684ef0ace 0x24d409081250f9a 0xe4c1c58581099a) (w 0xebc0f9832e8717 0x1cc42a68ec08f9b 0x104c7548b158e5a 0x26e453b4b3388b6))) (q (q (w 0x2ccc7208b738042 0x224407a84ed09de 0xe4c49a84cd0a1a 0x28cc1aa4b338716) (w 0x1c8420586c3168a 0x10c7864bd78e7a 0x3aa4288815f02ba 0x116c2098e930ed2)) (q (w 0x329426684ed09de 0x224407a88951666 0x15ca5ffc38b0726 0x207c010832f0762) (w 0x161c22487d71d52 0x116c44a8bff1e62 0x329426684ed09de 0xe2c44880f51666)))))) (q (q (q (q (q (w 0x330474d4bff8726 0xfb421983070b86 0x1fe4288815f0086 0x161c22488031d52) (w 0x104c65284ed08b6 0x32e626680f509de 0x2ccc1c583931122 0x3c02a83549983)) (q (w 0x353445081750dc2 0x8453b83010d7a 0x4743de8ea90022 0x3a4c0938893024a) (w 0x74c1f281a9035a 0x474093850b1126 0x32945ff8cc11e62 0x116c44e8b330af2))) (q (q (w 0x224407a84ed09de 0x2cce1c984cd0716 0x143427784130f89 0x3c4449a84cd09da) (w 0xe4c44880f51666 0x2dcc5f247c58716 0x2ccc78889350f8a 0x3d427684ef08b6)) (q (w 0x13341c9838b1122 0x1f162a6872c8727 0x1f6a599c3b31e2d 0x1334286845b07e6) (w 0x354601843296e7 0x112440183ed0ff2 0x1244c086f108fe 0x13b422d87c516e6)))) (q (q (q (w 0x13bc20989350a1a 0xdb445647c5899a 0x10cc2f786c096e7 0x2f96223854d131e) (w 0x1fb43fa88230ae6 0x323c20b80d50fd2 0x208e286804908b6 0x208a5ffc129191d)) (q (w 0x28ca411c935099a 0x2224331861103a6 0x222c1378ad10e52 0x1bf439289970cae) (w 0x1cf436186cb0dde 0x143421483cd15fa 0x3a1c71b4c03899a 0x11fc4fe80170042))) (q (q (w 0x3cfa660c5651302 0x1f0c3e0822917ca 0x3caa5f2c7bf0f6a 0x2e5c3fd8be51cb6) (w 0xa6c46987790592 0x5c010824f0496 0x12422d88230006 0x330449a84cd0a1a)) (q (w 0x1334286804908b6 0xeac1de4823926a 0x3cca1dec5650f16 0x36043df4be58756) (w 0x3bec3da8835906a 0xb2416a83bd0856 0x84127824b0536 0x323a660c45b002e))))) (q (q (q (q (w 0x27de541821b13ee 0x1334276882309dd 0x1ec479a47c58f8a 0x105c3f487f30f66) (w 0x21fc5b987c48f67 0xfb458a47c58726 0x2c561c9887e9047 0x1e2a6a8c35b117d)) (q (w 0x36063bc82bf07e6 0x373621582170f15 0x38da69ccd390f85 0x9346e683f387e6) (w 0x35443bc8e891b02 0x4a41f685a69ba3 0x14340248dd10b4f 0x37462b08935099a))) (q (q (w 0x1b26c0c2c91b01 0x37343b48e5f1a66 0x170c2158f03101e 0x1de46c083f30ac2) (w 0x133428680491aa2 0x169c6e88561126a 0x24d4266850d0092 0x34ce209845b115a)) (q (w 0x2c526e8c3910d81 0x4b2699c3931a66 0x203c4fe878d0006 0x4a44fb83f29bcf) (w 0x116c6f343f38092 0x35e43f949f78ac2 0x3ba23d9c4170f66 0x6e43d987f3802e)))) (q (q (q (w 0x27dc49684770b56 0x15841f980491b02 0x24d4266850d08b6 0x1ecc6a888aa8f67) (w 0x14342b0845b07e6 0x34cc43f8935099a 0x169c43d47b38726 0x27de024887906ae)) (q (w 0x169c699c3611151 0x1241c989f706da 0x104c49a84cd0a1a 0xd5c43d45a78f66) (w 0xfcc1b689f790f2 0xfcc4fb8d330a1a 0xe4c3d985a70a1a 0x158422d84cd126a))) (q (q (w 0x133427684ef0f8a 0x169e11c860c87e7 0x1c94538862f17f5 0x194e00986528f67) (w 0x1f16009801d049d 0xb541648a491c55 0x11fc1518ee50f8a 0x143472d873113d6)) (q (w 0x23424fbc779099a 0x4b25fdc88f06b6 0x3343e28b970eba 0x27dc6bcce270092) (w 0xfcc1c988d30ef2 0x24d4266850d0092 0x379e1b6887a9b03 0x300c39e87b3110d))))))) (q (q (q (q (q (q (w 0x1ece1b683cd110a 0x1ecc1b68933111d 0xfcc27480e90726 0x379a3d9c31f1b02) (w 0xb043e14c0386ae 0x143400f8ee28583 0xe4c266893509d6 0x1ece3d9831f07e6)) (q (w 0x36060f383af065d 0x846f3c9b90659 0x397607b8e5c9c83 0x13bc22d8e411045) (w 0x39061d783f49047 0x1d543ad87c3172e 0x1de40248d789d0f 0xe4c1f988ab13ee))) (q (q (w 0x24d4266850d0f66 0x11fc37b844893ef 0x31d26bcc7310e5a 0x24d4266850d0092) (w 0x309e1f58c269d27 0x1cc437b847f0fb5 0x1fc420b4e9b8e5a 0x3b6674d850c9d83)) (q (w 0x4a44c681ed191d 0x116c49a850d0092 0x3b7626684ed09de 0x1de450082131d0d) (w 0x1334286804911a6 0x27dc07780f7126a 0x1ece3d988ac93ef 0x20c4197827f0c89)))) (q (q (q (w 0x1dac5eb4e8783da 0x26340f58edc8ed7 0x3b761b088c897af 0x3b7469a83611199) (w 0x2dbe1d38b6e9dc7 0x1cc2771c3d31dc5 0x2f47024ee98cda 0x2f613a827d049e)) (q (w 0x120405e872f0775 0x1f7c6b58ded08fe 0x79c4a1427d8eaa 0x86c13e44818606) (w 0x9f61dd82750492 0x104c19683071d25 0x1cbe26684ef03da 0x3b62240c1ed0901))) (q (q (w 0x133427684ef08b6 0xc1c4114e939266 0x24cc4794823865a 0x12472e8e929db3) (w 0x3a4e49a84cd0a1a 0x1ecc74989f717ad 0x27c02f49f78726 0xfbc0de827c9ddb)) (q (w 0x1204194893313ee 0x1ff43cf87df0ef2 0x2f5c07b8d570eaa 0x1ecc74983030252) (w 0x133449a850d0092 0x24b477d427d8726 0x1e143c487d90a52 0x37343db8efa8f67))))) (q (q (q (q (w 0x4b24fbc24b0f86 0x13ac1dc85670f66 0x3b94009801f003a 0x334266850d0092) (w 0x214471547b3926a 0x1be43e487ff059a 0x1cc43968d7908fe 0xee45e9821b0ace)) (q (w 0x743e2824b09d6 0x1ecc7728013003e 0x1334286839307e6 0x24b44fe43f384fa) (w 0x159c2b08e368f67 0x24b423f8ef6925b 0x143402481eb0f66 0x159c2b084ef126a))) (q (q (w 0x208c26684ed0e5e 0x1334286804909da 0x14340248e5d126a 0x37b2397c935099a) (w 0x36c46ca47b388fe 0x1cbc0948bd701ee 0x1434024839307e6 0x9f613e8935099a)) (q (w 0x105a1f9c4770b55 0x116c2b988250fde 0x1fbe3ff881a8e5f 0x27f43f4842b0b89) (w 0x1cbc38386c1082e 0xf4c45f45c588b6 0x208e1e988d88e0f 0x209616682c30f85)))) (q (q (q (w 0x200a496c4610c8d 0xb025ebc56d0aca 0x381412542c18596 0x1d543e182c10536) (w 0x35e61d68e7e8597 0x9226cac4431e25 0x1f0a165cb470596 0x13ba73fc2490426)) (q (w 0x2632410c4ed1042 0x39fa749c0f703d6 0xca41d783a9172e 0xdb44594e7f8606) (w 0x221a772c88511b2 0xe5276ec8db1dba 0x15411e43bf877e 0x15fc4138d949ddf))) (q (q (w 0x30843228b8f108a 0x13b44188ca51b02 0x3c9a322c1ed099a 0xfc1254b8f8086) (w 0x2e3e5c78511008e 0x3bc62768eb709dd 0x6ea77bc0f713f9 0xc9c1fa83f705a6)) (q (w 0x32f637d8cbc9e07 0x1ce44758c7d0b76 0x3c1643f88e903b2 0x114277bcef708a6) (w 0xe4c7824f078df6 0x1f6c229827d0af2 0x3bc42bc8ef709d6 0x9f42c085850b0e)))))) (q (q (q (q (q (w 0x23cc47784cd0726 0x11246108f1c9def 0x3dc07783ed1e0b 0x3bdc0f68645171e) (w 0x9f426685850b0e 0x1ce439d88d88c8b 0x223c1b088d09def 0x12e465e4f0d91c6)) (q (w 0x73476e85bb18fa 0x3b763248d52997b 0x21f2788c90f11b2 0x3bdc7888cbd0faa) (w 0x237a65ec50509ca 0x32f444589131dc6 0x32f62bc85811e1a 0xc1c74387551085))) (q (q (w 0x13bc1968c210826 0x3c12421c1ed09da 0x210c6ab85850b0e 0x191465e81ed171e) (w 0x9f41c984cd0dca 0x1a5c2ce87da8c8b 0x32946c0845b1726 0xb5475084ed09de)) (q (w 0x32f622e86969087 0x34ea6c0cd9d0fb5 0x15246c04d3b805e 0x32f42244d819d42) (w 0x11745c94cbd96a6 0xc9c1fd85a10d2e 0x32f46ab8b8f03ce 0x133442182d51d42)))) (q (q (q (w 0xc9c5c74d9d8af6 0x203c2cf8d5707f6 0xb547508d9d09d6 0x2e4a6cec4cd1086) (w 0x3a8434b845d1c82 0x3c0c5c74e4185aa 0x115422487a51aae 0x360427585851c82)) (q (w 0xb5475088431b3a 0x191413e8393099a 0x36763ea88849087 0x3674720c3611181) (w 0x141427286e511a6 0x160442185790726 0xe4c4218f0d04fa 0x351c18383ec9087))) (q (q (w 0x13bc418832d0826 0x394a6a3c1ed09da 0x104c1838d9d88fa 0x1334277832d1a8e) (w 0xc141654d4783da 0x154436086350597 0x37b422485c31812 0x103c63a851108fa)) (q (w 0x351c6ab80ef01ee 0x394e26681ed171e 0x30842a48e290ae5 0x1d544148e5309d6) (w 0x351c07b80ef1aae 0x191442181ed171e 0x191613e8393099a 0x13bc65285810e5d))))) (q (q (q (q (w 0x1cbe2668e9309da 0x1d543ad8f031cfd 0x1cbc07785150f36 0x3a4c26683031ad2) (w 0x250c37c83949087 0x250e18181e7064e 0xeec130809d0179 0x36c440b86c10722)) (q (w 0x115405ec9430652 0x16142c381710892 0x355c2668303037a 0x1e5428a87dd0f36) (w 0x3bc3a98773000e 0x6f40b880bc9287 0x15242b98d9508ae 0x20a4421894309d6))) (q (q (w 0x14543ee879b1aae 0x1d4c3b980070f2a 0x3a4c13e872f01de 0x191426683031ad2) (w 0x2f613e85810726 0x1cbe61085490ae5 0x1cbc275840f17e9 0x355c41481ed099a)) (q (w 0x38a44078f1c8e5f 0x355c3aa872f0afe 0x2f40f6898d01de 0x19141818e931ad2) (w 0x27f205ec27d099a 0x13b42b686458b0e 0x1cbe26684ef194a 0xed414d89f70f71)))) (q (q (q (w 0x92c12786bd060a 0x7ac00b832d065e 0x32942b6872f0002 0x1cbe26684ed09de) (w 0x13a4389845d191d 0xc945c783230d72 0x1c4e07780f7099a 0x2e3c3aa8d9d17ad)) (q (w 0x1dce07780f7099a 0x1334192871309d6 0x355c4f743258e5e 0x273a3dcc72f0e27) (w 0x13a43dc8b8f064e 0x9f405e872f099a 0x11f409685108f73 0x1c22487891087))) (q (q (w 0x3bc07b84cd1aae 0x8742168ade8f13 0x1b0438688150c86 0x2f5c3ff88450de2) (w 0x161c2b68549099a 0x1dcc0f383270f12 0x1ee427585490ada 0x9f41c9872f064a)) (q (w 0xb2a10ec4cd017a 0x170c60486c10c7e 0x111c2a885111bda 0x3dc077878918ea) (w 0x7b45de8b8f1a8e 0x9f41c984cd043a 0x2ffc288421d817a 0xcac2b4856d0b8a)))))))) (q (q (q (q (q (q (q (w 0x3a4c27684ef194a 0xb2e26683031ad2 0xb2a192c21b0bf5 0x35a405e827d0e26) (w 0xb2e10e84cd0606 0x1f1c223c2131401 0x3bc1d683b50eb6 0xb2c0f6898d0652)) (q (w 0x8741818e931ad2 0x9f205ec4cd017a 0x19945bd421d8b02 0x329475942cb8e4e) (w 0x105c3f887ae8b8b 0x144401f80471dea 0x44fe800108fa 0x1c4e00f89fc8bf7))) (q (q (w 0x21fa397c6cb0bc5 0x23323b9c8c106b6 0x22b23c4c8c70e72 0x1dce05e83930ee6) (w 0x13b4277845b0b89 0x178a3dcc4cd0b8b 0x4a45d347f18c26 0x10cc19f85109287)) (q (w 0xfb401080170496 0x133440d89430d82 0x5c12549f78b0e 0x27f66e983ed0042) (w 0x2b7e445836d11bd 0x2dee16a87c51bad 0x3bd25d3c01f1bd9 0x2ffe10c8bf58086)))) (q (q (q (w 0x4ac10c8bf50a21 0x82a3d4c7a90ea6 0x8641f64bf58cae 0x351e4a18f1a991f) (w 0x1efa6cec01f1bbe 0x375c42587c50592 0x8641098b7b0cea 0xd0c1a3894d0612)) (q (w 0x1e840dd83f69097 0x1b0437c826716ea 0xb4c19f8f01102a 0x1f1412582bf0592) (w 0x2dec6ef8013003a 0x250c72d884b0256 0x1dcc3dc84cd0b0e 0xe4e1c9827d017a))) (q (q (w 0x2fc23d0c5c70fe1 0x1eac5dd82c104e6 0x2e3c5ff8edb0612 0x1ea43fb8ba71ad2) (w 0x10ca160c01f099a 0x250c16047f18ff6 0x2092160c50b0b0e 0x2ffc76d83090f56)) (q (w 0x2e9c5bdc7f71ad2 0x250c00f84cd0f52 0xb063dc85870582 0x34c3f283bf0f91) (w 0xb2c3608797102e 0xefe34782cd0e4e 0xefc4758d3515bd 0x92c109833f1dca))))) (q (q (q (q (w 0x115c009801d0f8a 0x1f6c6ef83d908c2 0x1ee41c98511115a 0x161c2c2838b017a) (w 0x1c0c3b984eb04fa 0x1b0219fc4cd047e 0x206437c83bf8612 0xb343fb87fb0f8e)) (q (w 0x43e284331776 0x1ea45bd8dec8e4f 0x19d44a647278e4e 0x10cc5dd87fb10a2) (w 0x1f0a3cbc0010f8a 0xc243d58bbb04e6 0x35a45c78bff1db6 0x1e5c3d48ded0fee))) (q (q (w 0x142c26685870e4e 0x1c0c3b987b9067e 0x250c11f827d017a 0x144219fc23f0ee6) (w 0xcfc00f82c11bbe 0x2f43b987b9099a 0x8fc13e87030726 0x2b943298dd68583)) (q (w 0x1ee4160821b1ba6 0x1dcc1c580bd04fa 0x3e2160c23f0e06 0xb0219fcdd30ca6) (w 0xb0611f827d0b02 0x3742393c01f1bad 0x8fc10e47978612 0x1dce11f8772843b)))) (q (q (q (w 0x3bd23d4c0cd18e9 0x11f42888047007e 0x1ddc3be87d70f5a 0x2b7e002800101f2) (w 0x14445bdc47d1c6d 0x1d744214ba78f52 0x3bec3da87bb0fb2 0x2e9c0018013003a)) (q (w 0xfb44f7484395be 0x11244a183ec974f 0x13342c285870bf6 0x1dcc11f827d017a) (w 0x5bc4794bff803e 0x13a41608bff08ba 0x1cac1668e2a97ff 0x375c18487c51be2))) (q (q (w 0x84c42889430d82 0xcfc3ff88150432 0x1bc42b68bd70f02 0xe2c05e84cd13de) (w 0xb3611f827d0a92 0x223c471836d1179 0x8fc05e838b059a 0x1dcc5ff84eb0582)) (q (w 0x8fc13e8587099a 0xefe37a83be867f 0x2e3c6a287ad1bb1 0x133407c8dd70efa) (w 0x1df611f838b017a 0x1eb60e581d31109 0xe2c4568c0311a5 0x2e9a40ac23f017a)))))) (q (q (q (q (q (w 0x86c6e98ae50ca6 0xcfc11f827d102a 0x21f219fc2c111e6 0x2f4455838b1aa2) (w 0x86c4fb4815847e 0x1ffc4fbc9fd0ff2 0x161c37889ef17ae 0x13bc652856d0bf6)) (q (w 0x1334471881509da 0xb0411f80bd04fa 0x34cc43c42c1867e 0x17ec4fb48159806) (w 0x13344f78bd70ffe 0x9f42c38585017a 0x27de2b686f1047e 0x13344ae84ef102a))) (q (q (w 0xb0419f80bd0716 0xcfc2c087b9047e 0x3b6a160c23f04fa 0x1efc3fa8217842e) (w 0x1b428887650ec6 0x2e3c124824f0f52 0x144410b824c867f 0x3e400280cd00da)) (q (w 0x1fd43ac87670efe 0xcfc0fd87a70f5e 0x1c540dc83b307e2 0x1c4c22a845d0b5a) (w 0x15ec2bf80bd0716 0x8fc2b48c0104fa 0x1334697801f0582 0xd1c10c8726842f)))) (q (q (q (w 0x7c10b8ddf1286 0xe2c05e84cd1a5e 0xb5434b4217847e 0x4b441a8784867f) (w 0x1b042f78988825b 0x1df471380d10a22 0x1bc475e884315be 0xe2c26680bd0b0a)) (q (w 0xef22bdc23f04fa 0x1f1415f82c905aa 0x133438984eb0af6 0x9f42c38585042e) (w 0x8fc16086f11d7a 0x396c16684ea842f 0x13342c382171b3a 0x85e11f80bd04fa))) (q (q (w 0xafc16482d50259 0x5c660824f0a22 0x17ec6c180030042 0x3294276856d09de) (w 0x9f405e82c1042e 0x1914266823f0716 0x15b413e8ca509de 0x8fc266821709da)) (q (w 0x13b44fb84ee825b 0x4b610b812d099a 0xb0409685810725 0x1442096c23f04fa) (w 0xeda10bc24d007e 0x301412442c19cbe 0x38dc3c582cd9b9a 0x2e3c713851108fa))))) (q (q (q (q (w 0x1c5437a85d10c7e 0x2f413e8f190e1e 0x104c5de823f0716 0xe4e09684cd09d6) (w 0x2e3c36080d11bad 0x154475385d10b96 0x3e406886c0877b 0x27bc0b787810b96)) (q (w 0x133427584130de2 0x8fc1c580bd04fa 0x26222a8c95d025a 0x2f34124857b8546) (w 0x170c71b457f8de2 0x33406885110d82 0x3bea2fdc6f1000a 0x4c00e8e8f0b86))) (q (q (w 0x17ec322c0f90002 0x161c4f787bd0f02 0x15b413e8549099a 0x8fc1c580bd025a) (w 0xb343e345fb8aa2 0x1c1431f86c1061a 0xa02166c5c30baa 0x174416646f58e0a)) (q (w 0x35416085110e1a 0xb062e186c1061a 0x92416b8e2b1311 0x15fc77d822900da) (w 0x144406a86c10b9e 0x1bc400282c11c6e 0xc3a160c7ff10a2 0x1744360870d071a)))) (q (q (q (w 0xb041f68b8f0b9e 0x27bc3de87690fca 0x13bc20985870de2 0x15442a4856d0bf6) (w 0xe2c05e827d099a 0x85a160c12d047e 0x1d645cb847d042a 0x375c3bb877f0fae)) (q (w 0xa040b7421581f2 0xef410a80d10de2 0x30041c984130766 0xe2c266895d09d6) (w 0x4b45de80bd04fa 0x1dbc2e94217847e 0x1912140c5c3059a 0x38da187c77b0f6e))) (q (q (w 0xb3600287ff059a 0x35437a8e6b0e19 0x1bc42bf82cd0a22 0x3545718ede859b) (w 0x173c360872b061a 0x1bc426682cd03d2 0x15240968bbd0b0e 0x356002823f04fa)) (q (w 0x34428882811c6d 0x1406a84ef019a 0x2ef42c387ff099a 0x9f410b8549025a) (w 0x1f02068c23f0582 0x1744360870d0756 0x104c3aa8b8f0b9e 0x200c068830f09de))))))) (q (q (q (q (q (q (w 0x85c2a485870de2 0xe2c05e827d099a 0x8fc160812d177a 0x144410d8b7a81a3) (w 0x133400281291ba6 0x152409680d1177a 0x9f2002c23f04fa 0x1544002823f174e)) (q (w 0x3c8a06ac12d0826 0x35606880d50256 0x85e09684cd1e1d 0x1e8c0dec1bd0171) (w 0xb72140c7c717e2 0x1e3c3e7879b037a 0xa041ca80d30f2a 0x11f423c84850a22))) (q (q (w 0x3b9c3298213042e 0x170c6eb80130032 0x18fc31887090d7a 0x17642eb8b8f0e0a) (w 0x15242b4838b017a 0x1544002823f04fa 0x34426680d509de 0x30343bb41bd825a)) (q (w 0x746ef80f90a22 0x1406a84ef037a 0x9f426685510a92 0x2ef411f838b017a) (w 0x1efa0dec12d01a2 0x6ec3ce87911d6a 0x3b9c15f82d307ee 0x175c5c786bd1bae)))) (q (q (q (w 0x15a40de838b017a 0x1411f827d0a92 0x1c1426680d509de 0x1544384812d0c7e) (w 0x1dbc1848214842f 0xe2c31f8217003a 0x15240de8bbd017a 0x1544002823f04fa)) (q (w 0x34426680d509de 0xecc10a40d1825a 0x34440e8bf30756 0x152400280d509de) (w 0x9f41c584cd0aa2 0x4b45de823f017a 0xdb44474005837a 0x34611f838b000a))) (q (q (w 0x8741c580bd1dc9 0xdb46e040d5847e 0x139406880d50e7a 0x1eb42bc86e50a0a) (w 0x8fc1c5821d04fa 0x234c11f80bd115a 0x35633c8af481a3 0x1d320dec23505d2)) (q (w 0x38ec6a342158ca2 0x16140968413081e 0x8fc4a1827d0b0e 0x7461042178ee6) (w 0x13bc42587db1bbe 0x396c4a1821709d6 0x8743b985850b0e 0x2f413e84cd01a2))))) (q (q (q (q (w 0x14096823f0716 0x2f607a84ec800b 0x355c068c3031ad1 0x7fc32685ea825b) (w 0x3d443d42178c42 0x1334096421d9152 0xe60478038825b 0x1c5213ec5d103f1)) (q (w 0x10c28842818762 0x3b4754816107da 0xca2160c4cd036e 0xd6458a42cd8d72) (w 0x28ec43c42dd86b6 0x185c68c430d911e 0x381c13983f4861f 0xebc3e3438b8652))) (q (q (w 0x51400743938752 0x221407a88b2877b 0xb36166870e890b 0xb022a8c5c30bad) (w 0x133465342c181e6 0xc3e101830e8aff 0x66c50182e10181 0x66e04781890322)) (q (w 0x5822fdc0a50181 0xbbc137406380c6 0x24452d42ef85c6 0x191650181910316) (w 0x174413d87a703f1 0x1ae4010870d0a2a 0x48474b832b065e 0x1bd600280f5024a)))) (q (q (q (w 0xb047548bcf09dd 0x386c39142c1899a 0x14340248e5c8e0b 0x1c5614587248e27) (w 0x1bd2148c1750521 0x8441047278762 0xebc0f983288edf 0x381c1d487c683e7)) (q (w 0x2ee05d81ba8ee7 0x6dc2d482c1101d 0xb0633486948377 0x9ba334c2c707f1) (w 0x225a3beca0315f2 0x11dc224477f800a 0x16ac3438df91d52 0x1e062c0815501e6))) (q (q (w 0x234a3c8cea913dd 0x1dfc3cac8ad06d6 0x4ce09982908f3b 0x19d427582d11b01) (w 0x1efc42989ef0822 0x1ed43de87d90ea6 0xa8c184804b044e 0x25341a183470be6)) (q (w 0x16142c084cd0a22 0xa4600289430b0e 0xa8c11387f10f75 0x1cc44f5847f0be6) (w 0x13342868049000a 0x3cc1f64411926a 0xb7446047a381da 0x1eb61ac88c085bb)))))) (q (q (q (q (q (w 0x1e74148812710fd 0x19b4395429185ba 0xa441b8877e8f3b 0x154e2e185528523) (w 0x22b4148841105b9 0x353c5708dfe8523 0x6dc1f942dd8dc2 0x6ee266850d0376)) (q (w 0xfd21f9c69b098d 0x1ebe386872b0d12 0xfd23dcc6f10762 0x21fa3e7c72b1c56) (w 0x133427787f181ea 0x1fd646083650522 0x205639c84b30b75 0x1fd600287f5112d))) (q (q (w 0x20d66138a3904dd 0x3ada421cbcd07e9 0x212e2c085870b0a 0x9f24aec3651181) (w 0x1c34197827b0042 0x19b4348427d8762 0xd5410b8c2693ef 0x2374370822f05ba)) (q (w 0xc0435e82991a9a 0xed41d684151be2 0x1e4437a81250042 0x3cc446d811d0a16) (w 0x1413e897f1972 0x1ec420685810522 0x1f5c3f489ef0f7a 0x16142c386f11d7a)))) (q (q (q (w 0x21f210bc35f0fea 0x85c07a84e9061a 0xc7c38186f106be 0x85e4ae87f50522) (w 0x85e10b884b0fe9 0x85c26680bd10fd 0x1c1210bc29112ba 0xd541f58c271406)) (q (w 0x32d213ec6cb0da6 0x21243048ae107d6 0x23343a28dc0861b 0x1c243e38bcd13ee) (w 0x1bd445f83b5075a 0x71c3788f310e4e 0x32e422d87db0ffe 0x231c43d821d017a))) (q (q (w 0x1414272895d042e 0xa4418f86e5099a 0x161c2c285810af2 0x85e00288970fea) (w 0x3bc07b875517ad 0x24ca10ec4ef09d6 0x1cf44694415842e 0x1884324872e8deb)) (q (w 0x116c74d470598fa 0x1cbe1af88d28e4f 0x358a3c8cae30e61 0x12422d8791075e) (w 0x1e443798e368f23 0x1de439385610376 0x1334286804908b6 0xa443fa872f126a))))) (q (q (q (q (w 0x6ee4608217082a 0x2f410b87131269 0xa440dd84cd09da 0xd0a0ddc005112e) (w 0x2ec1fc42178a16 0x1dca05dcbe70542 0x154c1c5c38b075e 0x1ed403880bb044e)) (q (w 0x115c231879f0ec6 0x1d5428a87530eb6 0x13bc10e80f70fb6 0x358a10ec3031402) (w 0x161410e884b1c42 0x85c28881290b0e 0xa44002830301a2 0x358210ec1bb099a))) (q (q (w 0x105618186f11c42 0x87422bc37711a5 0x6ec20881530b36 0x223c27287d488c7) (w 0x4a443e84150aa7 0x85c2bf8511043a 0x1b9428285790b0e 0x6ec26680d10606)) (q (w 0x118c208859b0522 0x160447442178376 0x85e0dd8411042e 0x2ee18180bb0715) (w 0x115c442855310f9 0x103c22f84550176 0x161c4f7844900e2 0x14142bc85810b0a)))) (q (q (q (w 0x13ac05e80050dca 0x1d543cf875b025a 0x34407b85150ec6 0x133410b84ed01de) (w 0x6ec20882910376 0xbcc20540058efe 0x2ee570860880e3 0x133449a87810a19)) (q (w 0x34639a8720817b 0x23c2096c1ff1485 0x19e430441bb800a 0x8762c98814842f) (w 0x24d2148c4690b75 0x1046093838b8b02 0x31f220ac0751789 0x195c13744578e72))) (q (q (w 0xaa615481ac88bf 0x118e2f38a310bc9 0x213c38e84691a25 0x1cac331860889d7) (w 0x1bce0d988648aa7 0x28c2389cbcd13ed 0x1c9e2f385e5006a 0x10523b1c29904dd)) (q (w 0x18dc71f441585da 0x1dfe004820e8ee7 0x6ea3c0c3d31155 0xa8c395479186e6) (w 0x1ec61e2833a8f3f 0x22b23edc42313e5 0xb1c4fb47918f22 0x212e33184c68feb))))))))) (q (q (q (q (q (q (q (q (w 0x1e2a4bfc0211685 0x13ba4f7c56d0aca 0x12ac2d645cf8b9e 0x12e421149f7836a) (w 0x28c677f85a493fb 0xb7451cc3eb06a9 0x12e42df4a3b845e 0x2b961b381ba95bf)) (q (w 0x1e4443f8d211181 0x2b9657281bb06fa 0x62258ac37d111d 0xdf443f4ba782f2) (w 0x2f3e2168dca978b 0x13ba425c4291095 0x208619688210042 0x11425f9c1b9133d))) (q (q (w 0x1e9a5ffc7230caa 0x7e2601c1730f1e 0x3036195832d075e 0x1d3265ac2e104dd) (w 0x39b40fc4cb98d0a 0x28ee3708a3a9983 0x13bc27684131da9 0x346607a8d13899a)) (q (w 0x3464697c4a10b55 0xe9c0c84d19836e 0x35162a18cf09a67 0x6dc2c08d1902b9) (w 0x85c1374d1981ea 0x309c1aa86d3062e 0x1dbc1974d478dc2 0x9e4768476f9686)))) (q (q (q (w 0x355e39a88e89aa3 0x2e7a6b0c3671181 0x33c25cfcc371406 0xb447044c378af2) (w 0x30b66168c929ac7 0x12026b4c37911a5 0xdec43f448183d6 0x124c24585ba9b07)) (q (w 0x126424d839c9b3b 0x27745694dcb8cfa 0x1a0415982b70572 0x374e6c188d29ba3) (w 0x375e2e181ed0ba9 0x37426ecc36f1159 0x361c61f4dcb9b96 0x377e5708c9e9ba3))) (q (q (w 0x35ca522c1b51489 0x7b452c4d73836a 0x388646088eb1bff 0x3bec12787b71049) (w 0x2964121815e9c53 0x3d40938303068a 0xd8c44b88c11c77 0x234c6e98d691bb2)) (q (w 0x5ce3c781729ad3 0x1e3e1978d8b1061 0x1fa2537cb2714dd 0x3dc6d9417382e6) (w 0x2c9e055826e8fd3 0x27726b4cd690375 0xf4c3904e3f8572 0x397e095850e9ca7))))) (q (q (q (q (w 0x2fd62f18bf50bcd 0x83a735c0590c19 0x1bf43a84e6d8c92 0x26cc418475182ee) (w 0x39fe05d860c9367 0x25141378e3f0c19 0x2da271fc3170696 0x25ac0384b6987c2)) (q (w 0x3a1e32786b280e3 0x9bc52a867d0c11 0x1b0c37d86fd08a2 0x324c33c826e9d2f) (w 0x3a6e32886cb0dfa 0x1c94759c65104dd 0x1c8436586fd17d2 0xfbc0a9837f1d6b))) (q (q (w 0x3a6c3904ebd9ad2 0x334475e89710e4a 0x23c274dc8f10db2 0x3d41974ebd8c32) (w 0x280a76dc1ed1dab 0xba45674edf8cf2 0x351c0a5843e9dc7 0x71c11a821d098e)) (q (w 0x3b7e1ed8edf1406 0x141427283690a82 0x27ec4604ee599a2 0x7b474d83a71dca) (w 0x3af447888ad11d6 0x3b9639988f09d37 0xa9c3554e9b9d36 0x367e6cf826e9dcf)))) (q (q (q (w 0x26ca77fc36910fd 0x23ac1b4887f01ea 0x36c446049b38e66 0x26cc781c8ed1e03) (w 0x31d24d9c8ad1d36 0xacc7734c75971e 0xe9c76d8efe9dcf 0x3a6c78189b311d6)) (q (w 0x1f4c3d449b3915a 0x26ce4d988f09d37 0x26ca76dc2830d65 0x3b6c2f249b38992) (w 0xa0c2f24edb9586 0x1bec39142839586 0x212e108884a9e0b 0x26ce44b89b311e1))) (q (q (w 0x1bb4786c3690a81 0x2fa41374f0f8dba 0x6b2788c6cb0dfa 0x3b7c75a4f13984e) (w 0x3c6e09d816a9e2f 0x284264ac6131929 0xb544ef8ded0096 0x36c474d89349e3b)) (q (w 0x3dc2c088ed0b86 0xda44634e9b81ea 0x3a6c48884851b62 0x309c122448591d6) (w 0x3c7e1d3832e9d37 0x30b23c7c1ed0f1d 0x23aa616c6cb0dde 0x128474f4f218f1e)))))) (q (q (q (q (q (w 0x23a474fc2d51e3a 0x13342f688eb11de 0x121407780f71ad2 0xca2242c9b31e42) (w 0x2e242dc4f1d874e 0x21fc5c4c1d909d6 0x3d44b889b301ea 0x225c242859b1e42)) (q (w 0x309c3698e3e890b 0x3c8625185aa9c7f 0x35a44778d1911d5 0x3c8e1b488c09a33) (w 0x34643078f2790fe 0x6cc0b14d1991d6 0x1d6c1c94f2980d6 0x1cd468c88e89e57))) (q (q (w 0x29ca68cc4851366 0xe4c1944f2d8426 0x7b42668e5f0eb6 0x143a798cf2d0606) (w 0x3d472ec4cd1cba 0x10b472e4f338b02 0x16047988e9f13be 0x3d407780f7099a)) (q (w 0x23ac6b488ef1aae 0x225c24289b31a32 0x117e37e845e890b 0x1c8c32b8c271b3d) (w 0x3640b984169a33 0x208427780030252 0x159c70683030752 0x5ce1fd84cd0b52)))) (q (q (q (w 0x1dba6cfc6550e39 0x48409284cd16de 0x16046b481b702ba 0x1c743658ac296df) (w 0x2dbe2e48b6e9c1b 0x4ac094c1291041 0x3c8c26683030716 0x20862e48b6f10fe)) (q (w 0xcaa5b7c1251269 0x47449a4e5d860e 0x309c2c980af035a 0x195432b845104de) (w 0x34439286fb0dfa 0x34647483a7038e 0x2dbc0688e5d0edd 0x172471d88c1099a))) (q (q (w 0x208438184cd0b8a 0x1716216850c81a3 0x133449a8e5f0251 0xda44608c370606) (w 0x3444b888e910fe 0x225c24288210b92 0x23b42e28f3281a3 0x139419e8f0f0c2a)) (q (w 0x16042cd84cd0a0a 0x171677483928253 0x4a44608e5f0eb6 0x160407780f7099a) (w 0x1dbe07a8efe8253 0x23bc16a812907e9 0x1cc2094c8971ad2 0x19942dc88218af2))))) (q (q (q (q (w 0x23a443f88ed03b2 0x4a44b88cdb11de 0x12144d980d101ea 0x4a66e58ca081a3) (w 0x35a44778a351dfd 0x6c409488ec92e3 0x397c0b98db1023a 0xb544b888c10716)) (q (w 0x14142c0889711de 0x17246b483ef099a 0x11645c941738e6a 0x1cd40b988e892e3) (w 0x23b40e0812882e7 0x23041c58db1023a 0xfbc282876f10fe 0x225c07a87351ad2))) (q (q (w 0x34439a88e902e6 0x582068c9b3090a 0x344456412980ca 0x5ce0048dd081a3) (w 0x1c92242c469109d 0x117e501872108be 0x1c92242c4850e39 0x1dbe501826f0cb6)) (q (w 0x2fd24d9c2351471 0x2dbe0048a398846 0x290a5fac00b1471 0x17a238ac6570e2a) (w 0xb1c1c94c378516 0x39760f383289b97 0x1c5422f8e3f1d35 0x355271fc6e10b8e)))) (q (q (q (w 0x9163708c27048a 0x26ca540c1091501 0x156c27149b38dc2 0x1b3c4d9455b81ca) (w 0x282c2ad83a49aab 0xae471c43a5862e 0x395a505c0af0156 0x1ce46d24e398a5a)) (q (w 0x395e0e38e849b4b 0x2daa5f4c6e117d1 0x1b7c5f64b6b84ee 0x282e1588a0a97db) (w 0x3a6272fc6cb1d2d 0x1b1413e4e8588f2 0x1b1630d8b9e84fb 0x2a0a5cfcd4b1b55))) (q (q (w 0x70c20a4a838086 0x4ce07f8132882b 0x66a68cca031a31 0xd74068419b8386) (w 0x36ae1038c269a97 0x3a5e3248cf315f5 0x15e42dd84691be9 0x1c945fe893510ca)) (q (w 0x1cd41ec8db9038e 0x35a4093838b11d2 0xdd443f438b9182 0x3446a5838b126b) (w 0x25c434a40d1912e 0x1c9437e8eb28717 0x3424b8ca030e42 0x1bec27540d195ca))))))) (q (q (q (q (q (q (w 0x8bc370830c97fb 0x1b0c3678354861b 0x19ac3328dec9a97 0x3a6613f86909ad3) (w 0x2c1e6138b071069 0x38da33acd710ce9 0x3444784d718432 0x38de0f5832c81a3)) (q (w 0x3a6e03581b302c1 0x29c203cc07902d5 0x16ea6dbc3d91b6e 0x12d42dd4e9f838e) (w 0x64453787229d67 0x1ce41ec8a6f8cba 0xaa41ce4db79b6e 0xe763998cd88553))) (q (q (w 0x3bfe16882c70f91 0x277c4f5884b0e61 0x140684f0f8b02 0x171c50e8c9481a3) (w 0x3cc63318730943b 0x16044ef8429098e 0x1ce43248d429e67 0x2a0c23b8d129e6b)) (q (w 0x159c0b189df0b56 0x261c0ae85a90242 0x11de2c084cd036e 0x1c82541c3d91649) (w 0x161c6f64b258d96 0x3ce615b82dc9a27 0x381e13183a91c0d 0x3ad279dc11d12b5)))) (q (q (q (w 0x23ac0f686e11e3e 0x3b9677288ad112e 0x23c44728d4911d1 0x21ac0de89709e3f) (w 0xdfc75e8ee4837b 0xc1c1964ee587de 0xea45cb8ba49e7f 0x3b5c034875b065e)) (q (w 0x6dc0f68f3f02c6 0x3d0e090815c9e83 0x1f3419781f51071 0x35ac2a5850c9073) (w 0x143a6b5c7fb0ffe 0x35ac2a58f45824a 0x23aa6b5c4a10ffe 0x3d0645688971e82))) (q (q (w 0x3d1e4c184d51ad1 0x3c7a7a4c7351a91 0x34478fc8e90e6a 0x3d2e7a086e111e2) (w 0x14e439a8b1b0b89 0x36b4474875b03ba 0x3cfc0b1806500d2 0x2c6e0f688ef138a)) (q (w 0x34747a6cf07109d 0x1cd47a7c5bf1b26 0x2c6c0d888e90a72 0x114258dc0d111ca) (w 0x2c6c4754f519606 0x22b444b8f410c5a 0x8a258dcee51e96 0x2c6c43f42298082))))) (q (q (q (q (w 0x28fa58dc3ef06fe 0x1b640688f1f0992 0x225c4788b1b0c2a 0x41468a4b1b90fe) (w 0x3b961b188c09a2b 0x2c6e58d8f4191a6 0x22a645483631155 0x140a58dcb1b11e1)) (q (w 0x107c4ab8f4b8066 0x102c1728b449ea7 0x1b941f783889eab 0x2b3c1e14f579636) (w 0xf9417e81cf1eaa 0x16ac24f88ef10ca 0x35cc0b180610b02 0x134c1f68b52959f))) (q (q (w 0x16ac2508ded13be 0x1a40908f598b02 0x2b3c76b816302ba 0x225c7ab88d30bda) (w 0x2b3e58d86e5070a 0xbc27abc6e50711 0x219c1e9840b0ea2 0x1604142475187ca)) (q (w 0x1c8415682350d9e 0xf4c592840b168a 0xe140d88f5707ca 0xa1658d86e5159e) (w 0x23ba567cf571635 0x16aa7abc5ed1eb2 0x4847ab4d9b9b36 0x3b5c0b1815d00d2)))) (q (q (q (w 0x546f34f578e76 0x58c0ae803f1eb2 0x224455288a31e86 0x1414567873b1eae) (w 0x38a2448c2850bda 0x3444724de78ef2 0x28c42698b529c53 0x1de44124a318b4a)) (q (w 0x28c42d1892d0d2e 0xfb43aa87f7107e 0x7b42c087530a2a 0x16046f381e703d6) (w 0x23bc45685ed0e06 0x24b61808354904b 0x1cec09081591049 0xa144488b9b1dae))) (q (q (w 0x143c7a3851282b3 0x1eca142c8fd0b02 0x143c289898309aa 0x57c03485ed0b02) (w 0x56644b8ed702b2 0xcac1ef82351259 0x1b841d383d10786 0x224611a826e904b)) (q (w 0xfe20acc15910fd 0x3bea496c3f71b96 0x344c2884a3183d6 0x2e6e35f830712a6) (w 0x344e04781170321 0x164c6e5c0a70359 0x3bee2a185be9bcf 0x29c0d6848d0191)))))) (q (q (q (q (q (w 0x195420c85e89e87 0x2d1411a8d4a9e8f 0x23a27abc40b0e42 0x20947ab415982b2) (w 0x209639e811d07ca 0xf7a7abc73d1ea9 0x36b47ab88eb0cae 0xcac0f683a70e4a)) (q (w 0x57c0348b9b065a 0x3b5c39e85ed104a 0x5640e98897115a 0x2c6c3728385159e) (w 0x1604560415990fe 0x2472567c721104b 0xe4c3ad81f51c06 0xcac10a826f0532))) (q (q (w 0xc0418b8723065a 0x238437083551a96 0x19445608722842b 0x854613874d0b02) (w 0x8bc08e8121024a 0x23840db815d159e 0x97a10ac15906ce 0x6dc1fb491d9a82)) (q (w 0xe9c1b388e11637 0x3c7a10ac159042a 0x34410a89150c3a 0x85645681590dc2) (w 0x2302701c2c71071 0x26cc5704215842a 0x2c9436786091092 0x3c7e11786e10e42)))) (q (q (q (w 0x362611786e11b11 0x3d5e20d81170a01 0x18227adc36711e1 0x2543b14f5d989e) (w 0x62c0c8839302ee 0x3d7e00881170eb6 0x64439180311b1d 0x3d860e381170cba)) (q (w 0x3d227b1c1170335 0x233c46186d90c3a 0x56406882151eb6 0xd7c1bc88ce842b) (w 0x3cca10ac159042a 0x3ad27adc5811272 0xaf46304f658dc2 0x6f2630c3fb02c6))) (q (q (w 0x79463081b70366 0x351a0dec22f065e 0x16ac24f89bf1cb2 0x6f445981b70b02) (w 0x278479941bd845e 0x6f44dfc8ab11b2 0x6f61178f65074e 0x2c947b2c6ef0aa5)) (q (w 0x3d9e11786e10e42 0x26cc12f807b1935 0x6cc4358a0305c2 0xc040f28c61036e) (w 0x3d9c1d3832b065e 0x396478f4f67845e 0xe9c58d4f69836e 0x6f47b388b31ed2))))) (q (q (q (q (w 0x198c5928608837b 0x160479986b70e52 0x26fa799c8d90dc2 0x8bc0de8f33074e) (w 0x3447ad88f6837b 0x3cce1178f5a937f 0x3d9273ace7518c1 0x19443918f658d96)) (q (w 0x21aa7b3c6e11a8e 0x45c0d980610336 0x47464d815d02be 0x3ccc11789bf1ece) (w 0x280c17d80d4937f 0x31840db81b310d6 0x26fc1d3832f03ca 0x3d6c45940d5845e))) (q (q (w 0x66a06ac22f01aa 0x8144ab49bf80f6 0x3543a64c618b8e 0x56410a81bd0dca) (w 0x3547ad88d881ab 0x3c1a06ac159045e 0x71c4d48721043a 0x182442482b715c2)) (q (w 0x1b843908b251a96 0x1b2c18641bd845e 0x68e0c687230346 0x97c107828d051e) (w 0x28ec7b083f9057a 0x71c11786e106aa 0x79424a891c841f 0x1b4c4a2832d1092)))) (q (q (q (w 0x239248ec22f0602 0x1ce4030891d041e 0x47473a83a7037a 0x8bc068815d02c6) (w 0x212402d8d88841f 0x6f628281bd164a 0x39d6228858d1b81 0x154c7b4c6cb1abd)) (q (w 0x8bc37083551366 0x131c34f8dc69ed7 0x15e4214825f0b76 0x57c4a9851100c2) (w 0x4747b5469f8d7e 0xc0435c81e50d3e 0x6f41d3832b065e 0x11746f841bd845e))) (q (q (w 0x26e43ce85d70baa 0x175e35c86bd0642 0x1fd4705898f16a9 0x3aa43aa87c30cda) (w 0x1f341d485d71b66 0xfd234fc1250242 0x1a7e092869f1c06 0x10540c880dd0319)) (q (w 0xd54613809103fa 0x319a06ec6e1045e 0x1b4c18c891d15fe 0x376370886701ba) (w 0x105431785d510d9 0xc34365800f0e46 0x1af419089b90af2 0x21b434f887096ab)))))))) (q (q (q (q (q (q (w 0x32c3658f5c8d3f 0x97c147828d0e46 0x319e176822f0dc2 0x319c03a8aaf001d) (w 0x1a7c613822f03fa 0x3741aa8a3b1366 0x319e11786e101a2 0x68e14482870345)) (q (w 0x7941978b550659 0x2abc7b081a304be 0x57c0308c27045e 0x3741aa8a3b18ce) (w 0x37606886e1045e 0x1b4c48e8aff1b11 0x280c06e41a38dc2 0x37628281a31366))) (q (q (w 0x63412f81771969 0x7f40cd808f0066 0x3d820d1c867001e 0x5140a5800f18c2) (w 0x5140a5822f0346 0x131c1568a028347 0x794288825f0852 0xe9c195832f0d7e)) (q (w 0x4740af80610346 0x37611780d101ba 0x3720d1cf391c61 0x6c40d981bd0e72) (w 0x1ce478b40dd841e 0x60c28041bd8dc2 0xae44eb81a508da 0x1b544a28e191092)))) (q (q (q (w 0x280c61389b30da6 0x3c7c11781c707b6 0x1847b1885e83fb 0x5140af81b3001e) (w 0x83e08e8e590296 0x3b84007841510bd 0xd5451d8c271ec2 0x2abc45c822f0dc2)) (q (w 0x254423684fa850f 0x1b54391830d0b5e 0x71c14386cf0da6 0x6940c184fc850f) (w 0x251418682b90b5e 0x309c12286d30daa 0xa1c38d83db1406 0x83c0fe822f038e))) (q (q (w 0x3744578505037a 0xc142eb40dd81a2 0x37b20dec32f065a 0x37446941fd8086) (w 0x39d206ac0d502b2 0x71c39c8d430c9e 0x32c43b7842481bb 0xfa46af86cd09f6)) (q (w 0x83e37083551366 0x1b3c36a8ac91c31 0x83e372874d041e 0x1840078f6310d5) (w 0x5740af81b70366 0x83c08e814b028a 0x14142a288e5045e 0x632107c6e501a2))))) (q (q (q (q (w 0x97450180911d5e 0xd544d98c2704b6 0x23ba122c22f0dc2 0x10e422842879dc2) (w 0x1c843b786fb1662 0x17f402f42899406 0x13d40c686d7033e 0x71c391865d052a)) (q (w 0x10e404c8450882b 0x1bec38b8b31052e 0x1d6c26580d889eb 0xe4c27d816d0642) (w 0x1fd4212818d1072 0x1054317865b052a 0x5414484f50e46 0x1a7c01d81bd02be))) (q (q (w 0x3d84438886d001e 0x71c5578a03048a 0x9641f489b30c2e 0x309c138825d04b6) (w 0x1b841178355050e 0xe4c41c416d8c36 0x15c5058b4e837b 0xd240d6800f015a)) (q (w 0x186c11786e10a0a 0x16bc0e383190da6 0x1b5430b8c5909f6 0xe9c39187211ec2) (w 0x5b418086cf0656 0x21920b6c6170c36 0x52c00781170336 0x57c03081b3028a)))) (q (q (q (w 0x23940b6811d02ba 0x83c45680d102b2 0x3540ac86170c36 0x119c21240d5842a) (w 0xd7c06a88d282db 0x1d6c49640d582b2 0x21fc06a88c082b3 0x66e03a8eec81ab)) (q (w 0x2dda107c3050655 0x49c4a686631c8e 0x260a10ac1271d8e 0x9165128d3d1096) (w 0x35412ccd211159 0x96e0828a9881ab 0xfea05dc0bb15a5 0x9761d7832f04e6))) (q (q (w 0x9162c081270489 0x123415d8a5b0355 0x34742284287891e 0x24e430d8f0e8513) (w 0x271a14ac5810e9a 0x35443f4349875e 0xfa638a8e0c81ab 0x119c2458df70989)) (q (w 0x13d61168970882b 0x131a2ebc6c31ec9 0x1a9c34d825f1c66 0x17f630d85bb102a) (w 0x19dc22882ef1b49 0x1b2c37e86fb0c12 0x184234fc61b0d86 0x295422886a7891e)))))) (q (q (q (q (q (w 0x16ec1ed8467082a 0x1dfc21f44159b5e 0x16ec1f988150bfa 0x105428043f38c36) (w 0xf2436586cd0df6 0x71c2dd8daf090a 0x105646083c98dc2 0x1a7c4608edf0e41)) (q (w 0x172420a861b09ea 0x17f62bc80e90a0a 0x11421e4c3c91191 0x1064306876f8916) (w 0x1bf437d850114aa 0x185c2e386c30d9a 0x362402d830c8eff 0xc3630b85c71a9e))) (q (q (w 0x38c41c14839919a 0x18bc41c868f0cc6 0x16ec24f877f0e3a 0x1dfe30b85c70e2a) (w 0x1834304849508a1 0x1bec2808a550832 0x171c36186cd0dfa 0x71c3bf48398c2e)) (q (w 0x1b8478b43c98792 0xf2430d8f351192 0x15e406a80e90a0a 0x23040e3830c8eff) (w 0x17f43bf4415882a 0x151442a45fd81aa 0x52c544477f8a0a 0xb8c33c8d470d62)))) (q (q (q (w 0x3ad4362897107b6 0x1b1611786e10c36 0xae478f817f1c7d 0x38c416e81a31936) (w 0x1b143bf861718c2 0x14142bc85fd118e 0xd520bfc0d501d2 0x11c428081990daa)) (q (w 0x2b04613871d08da 0x16346d7845107b6 0x29442d886e10b26 0x8fc28284151182) (w 0x17240d1c0e910aa 0x10a4331898485bb 0x254220acd4f1c62 0x1c541e488391b3e))) (q (q (w 0xb740d186170b8e 0x68e28280d501d2 0x71c10e894f07e5 0x1c74327872107b6) (w 0x13d479a85050d3e 0x10543bf41a38346 0x14140d188c70d8a 0x5fe0bf80d501d2)) (q (w 0x16ec0c88df50135 0x20f20d1c7250cae 0x106422842dd83da 0x1b346cf84508793) (w 0x105611a897087e7 0x26ca0bfc17f0711 0x11a42358e190332 0x367c6d78a031df6))))) (q (q (q (w 0x164c2c68ac108a2 0x71c2828d450af2 0x13d410e80dc89eb 0x23dc1c481c70a0a) (w 0x3a4068817f1186 0x35ac49640dd81aa 0x5fe6cb85ab1bf2 0x8bc7ad86170efd)) (q (w 0x6dc0bf44f58b36 0x17b427a88bf119a 0x1b141c144f58b02 0x354074850509ea) (w 0x16040bf438381ba 0xe0c1c4417f836e 0xe2430d8f328707 0x230c46a817f11fa))) (q (q (w 0x17b406880dd0706 0x4940aa815881bb 0x363a0acc0eb01e2 0x64404c8723084a) (w 0x280c3be8f610cba 0x26fc007417f838e 0x9a4583814b028a 0x5fe0e3886502fe)) (w 0x15e418680e90366 0x1c1c505038e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8120885333),(3,220453289377796),(22,103364831690885),(28,7231862348606625349765),(49,144128933447737351),(56,77380144655277889844248736),(60,65287897906426778783719557),(66,92369178460297),(67,131956429430928),(69,8412530502476195242009),(70,901179),(88,68010157747887788702957702),(91,8892262985418631422092),(93,5050929130352703849243490825650342),(94,3579091736499086106645),(103,508960089911697440),(104,16979255381),(105,155037179535383),(106,9335092931777203462164),(110,348491185593017252589821145698045293666329),(113,1121523314164293729),(126,1085494518219399313),(148,184665178586136583),(150,9335097462319832473769),(153,122056529354899),(154,100615582834820),(159,127007486173270),(172,34155364430345214162558997),(182,125358352932996),(183,8389492828),(185,4990064567963310287404147288637573),(191,42041703709571509064285109931079794704),(202,122608164176012),(203,7674638251220450508936),(204,122605681148044),(205,7305671852795540676743),(206,563000535318634528),(209,348491185207636623908313816981782540746884),(221,16643711061),(222,122105234316143551899140102),(249,454899300049502253),(254,3763487110841554247684),(263,32989308690452),(266,1044962112981884953),(267,74357830281905344559308966),(270,1139543211977072800),(276,10847144912193109417993),(290,8560329635047307403289),(296,76473745654672370307825840),(297,12685058222),(300,98961885421593),(301,117110606135443),(302,292763115857379348),(307,220455974060076),(318,76472933736684761449152660),(320,563009333223759925),(321,71335183677961894102442152),(322,594275295504482316946038112260),(323,517521505343009488080813162638),(324,77380587489741044532781262),(328,9445800442560935207072),(330,5213193356221695936444693962481719),(336,30239925592079),(340,67102467358088673363148942),(343,120409141018772),(346,10256777044790389964818),(352,508963388110798895),(357,122105677245192745599516722),(358,563000534983155748),(359,2271852729299684337512623165022254),(366,486444289120182313),(373,106115355779241),(375,132503634845865),(376,106115355779217),(377,132504104681649),(390,594281042772673979322696278176),(391,1040457421158785193),(402,495452588557656105),(415,508966136890007593),(420,292764215905984532),(449,23112671044177021961807724415407901314583336525845),(453,2515298598551167508531403343396908),(457,1819489987679658030),(459,279804977871408416812245041188),(460,9298023808193998979227),(462,1139547611097522392),(464,1108009767241474203),(465,563017031214342189),(466,5071174397523272421231499501068471),(476,53332421550148),(478,100615448477828),(479,563003834994483255),(480,12953559214),(481,139101174472878),(484,1031444175731146949),(487,247720521641435143),(494,113260906021007),(495,106115691372716),(497,74357239914028594649227462),(500,633901773380113489857359544488),(502,224851335888900),(505,9445872502353728004302),(520,436896998315450393),(522,9445872508951669956775),(547,30240126918697),(548,224306412503116),(555,1139548160853319905),(559,140754468774062),(561,8560320698774942154884),(571,3579060210200840708116),(576,17531453764973553806098438),(578,9445872513900076630225),(579,4058707082415199346758),(580,123709488275604),(611,1071984270166769830),(612,9335174030110768922792),(619,14351972260597132320786),(629,633901773896658352168423325849),(650,213856219611140),(651,1153060605781205159),(653,23112737947774411899109361344386833404154432815272),(654,33854018585804027250196524),(655,9076811516241478590614),(657,999917878962077846),(659,9076770979996205965462),(660,3285287),(680,56631627382820),(681,9076843046387410321530),(685,117661972979867),(687,137453853434066),(698,37480131907821365780660300),(701,8388993063),(703,391859901523484697),(723,74357498236005667501957255),(734,77379554490087314904318097),(738,14905478169996619653173),(742,4501496501875354517541),(743,3726688205987186515988),(747,138004280434854),(765,6494042131851214160008),(769,192970331111500),(773,68725181653069),(775,454893802491289620),(802,1139506373974982801),(809,22542538678277),(812,8449626711987856973988),(814,8855504633849214926996),(816,116562259910788),(820,62126769430560),(826,12064675088394053337134),(835,53332421550112),(837,68727060865116),(838,4575283472122811891761),(851,74357461319990176701268134),(889,79169199546393),(890,141304224555072),(895,9076816018191838306482),(898,9445872508951535845545),(899,1139514621787897910),(904,68726725247036),(905,67077793480751),(906,9445872504003733766317),(911,9445872508951535780027),(915,8560320698774942154901),(919,12282306624),(935,13826097307),(936,633901772494494108640636207120),(937,216055242866692),(938,218254266122244),(939,414377898519330836),(940,213858904293420),(941,222652312633348),(942,3318039),(943,7748447747163028619411),(944,37480832969669508069965873),(945,12483657775),(947,3318025),(948,3350793),(949,5192923324203904683272233825861782),(950,8188076111),(951,119860794851527),(952,9445872479806692130864),(953,37783101318059662709833774),(956,770107),(957,3252501),(958,1139506374780387476),(960,1139514621653680180),(961,12684107808),(963,3252503),(964,9482765964655509372982),(965,3320765255823988736044),(966,3350807),(967,9445872431973909471252),(968,92914571714612),(970,11341922356),(971,441397847553171511),(972,3350811),(974,8188207151),(975,8187666471),(976,1085497268072390852),(977,1842018978516606982),(978,3350817),(980,1992356458997481521156),(981,3252517),(982,12148088886),(983,563017031214440508),(984,842272648067317908),(985,4095636590559383044100),(987,3252519),(988,68727060570165),(990,3350823),(991,216057927548972),(992,14646976032994075500562),(993,217707194990636),(994,26391030702085),(995,222105241501740),(996,224854020571180),(998,454899300049461268),(999,110621214004751793209745468),(1001,56631425687559),(1002,626472621581253276056335949976),(1003,213861052039244),(1004,216060075294796),(1005,623994323909329235074583462020),(1010,3350845),(1011,9445872508950864920789),(1012,454910295165779973),(1013,3219781),(1014,3252549),(1015,3763586205431351590988),(1016,83568588398613),(1017,37936372719621),(1018,62129655259183),(1020,3252551),(1021,3318087),(1023,222657145061452),(1024,14942268070955837972498),(1025,217709342736460),(1026,14647120165776485146642),(1027,14757823148216879308818),(1028,15052948535398095282194),(1029,56629546901545),(1031,1837521980522930254),(1032,3318097),(1033,72845455265533976401526924),(1034,9335137992517187395744),(1035,224307217989731),(1036,216060880781411),(1037,222108194734179),(1038,563009333827764284),(1040,1826926),(1041,1139533863711408192),(1042,16845119575),(1043,3318109),(1047,3318111),(1048,486444288650321940),(1050,8191178623127905370262),(1051,454900949786730537),(1052,626473528497010440557682827412),(1053,18135842856281025699545094),(1056,8560329705973257527462),(1057,67074571862063),(1063,9445872513900076630220),(1066,77380587588826833606058132),(1067,32946549349750620708782124),(1068,250093509938992619872183500836),(1096,1040433780786299047),(1108,1121495267557163060),(1114,2140029502323630850052),(1174,1819516376227160096),(1175,84122438606985),(1176,382835107532316694),(1177,1024094),(1178,16711589912),(1179,563009333223923780),(1180,770131),(1181,108313439240333),(1182,382838957232504857),(1183,382838957366747161),(1184,923346238124015764),(1185,5838921747),(1186,1071984270166614182),(1187,391843406298685460),(1188,8188207207),(1189,1080990366486618164),(1190,7382425622),(1192,15101321420),(1193,51682885394454),(1194,117107988676740),(1195,8560320698775009263749),(1196,9445872506201884500116),(1197,3691421718),(1198,11342651446),(1199,936832844864536709),(1200,84122774159492),(1201,10268893316),(1202,8744711522236567945300),(1203,140754468921580),(1204,99510097608728),(1205,12953575596),(1206,60480052568134),(1207,119305065365528),(1208,140754468872366),(1209,1013427028241064089),(1210,1116981226327769152),(1211,9445854497302006898841),(1212,8302007694811517321352),(1213,119307280056404),(1214,119307280056406),(1215,3136216737647807332357),(1216,8389509214),(1217,60479448473622),(1219,47834460618772),(1220,1024110),(1221,25993934493259411985842180),(1222,30240126828564),(1223,7382720599),(1224,117108257234996),(1225,84122639433780),(1226,9150274193224595308596),(1227,1153060609002873020),(1228,117110136283270),(1229,1153060609606557877),(1230,7969961830873688367239),(1231,62126769307665),(1232,140754468946101),(1233,139105066664108),(1234,972861642084778119),(1235,7584145502),(1236,1153060609002676412),(1237,136903761535062),(1238,119307280253014),(1239,9297843613625530097688),(1240,9076770979995400429718),(1241,1040432131183337622),(1242,1013428677844189334),(1243,770139),(1244,770099),(1245,10268876934),(1246,46733808001044),(1248,6308945942),(1249,74357276803008194235818162),(1250,454896551270359060),(1251,32989040254996),(1252,117108257235078),(1253,62126769381408),(1254,68723839246368),(1255,8389361724),(1256,8389492796),(1257,15905824828),(1258,138555311251642),(1259,1013422079700615318),(1260,9187302776163004817432),(1261,1008928926440472731),(1262,67707742001203571661652110),(1263,53332153090118),(1264,45633759518740),(1265,83023128215684),(1266,201766424133708),(1267,33854018585810625662386222),(1268,70126147164355522254413862),(1269,6308683814),(1270,463924093772029993),(1271,37782363340203724858834988),(1272,53332488675360),(1273,76171182117838041390874820),(1274,33853944789827131569438764),(1275,508960090381033489),(1276,623994323909329235074650570885),(1277,32989040255012),(1278,8892344070006422151300),(1279,9335097462319832735908),(1280,3691421734),(1281,16980091054),(1282,463926291520200745),(1283,999917878961037335),(1284,12147925126),(1285,9076838540038198648975),(1286,414377896640176147),(1287,76171403451734880096239771),(1288,454892702644117542),(1289,54431530385428),(1290,9335160511064878760114),(1291,486444289657053225),(1292,463926291654434857),(1293,68916630877785510250807444),(1294,596758434119240263244606505128),(1295,1153058409375523029),(1296,100067437764742),(1297,562985691106377760),(1298,436896997308817433),(1299,12953575613),(1300,47833453846550),(1301,108312969494662),(1302,508960090515308561),(1303,563017031214440493),(1304,727939572700690847966047551493),(1305,9445602263833211363488),(1306,508960088569225241),(1307,138555311210669),(1308,5132024103121443089840328007811204),(1310,131956697178221),(1311,1080917241245278233),(1312,563003284902903825),(1313,9335097462319832473764),(1314,436871705521209361),(1315,68725651431484),(1316,201764276387884),(1317,16711491636),(1318,563017029805252677),(1319,127005875298344),(1320,127004800630824),(1321,81919790981188),(1322,1040433780048076967),(1323,103366643679372),(1324,382836208453320729),(1326,125350030385157),(1327,141303956250688),(1328,563017031214735452),(1329,414377898519330841),(1330,846767450393575557),(1331,4612100396326712680473),(1332,563009333223923732),(1333,68725651152941),(1334,563000536661000252),(1335,626470203840141370708018331796),(1336,9445872479811256221844),(1337,4169419059958408093734),(1338,382843355278901268),(1339,382835108740366361),(1340,8707709976289488437393),(1341,1475820599486753849348),(1342,140754468946094),(1343,79172421296209),(1344,846764701144719493),(1345,1153060604975890604),(1346,238708374114467845),(1347,4169464113549619372064),(1349,136903762026582),(1350,136903760986196),(1351,30240126844950),(1352,14362091615),(1353,118761551708181),(1354,454892702174330888),(1355,141304224751680),(1357,7674638263316085088398),(1358,563000534983155732),(1359,72845455256526777146785932),(1360,125908578640005),(1361,63475173264295088192798852),(1362,963862685744357416),(1363,68725651284021),(1364,9224480046622218576019),(1365,945856537129287827),(1366,14295687315),(1367,117110270509203),(1368,633900564823228747904940826758),(1369,130300517253180),(1370,594278926303732231058777817224),(1371,594278926303732227210487120008),(1372,16711360564),(1373,67625669918740),(1374,8560320698774472663204),(1375,118761550553109),(1376,2056286),(1377,71335183677961894102401192),(1378,8302007728900203405472),(1379,9445818456959444779215),(1381,69823731201487537983512728),(1382,495452589698629654),(1383,1153060605445021783),(1384,67077793439838),(1385,1121523316177813670),(1386,9076811514592278274246),(1387,972895730301067411),(1388,118209782145156),(1389,563009333827960868),(1390,79167588868105),(1391,9445818456959042035872),(1392,131957435981998),(1393,4095641104608263618604),(1394,11342110805),(1395,8781695141208258961583),(1396,62129320009798),(1397,62129655570480),(1398,62129789788230),(1399,77380144799408473029337248),(1400,9445746396066469306528),(1401,563017031214735420),(1402,8781474434586324025489),(1403,1126004373065261234),(1404,103366643679380),(1405,9445872513900143747260),(1406,1139548159779283125),(1407,9076843046387410083975),(1408,855771900198109279),(1409,77380587521266241387331744),(1410,8892371100950437871782),(1411,8191178622027588354193),(1412,60480052568102),(1413,1080943079768596521),(1414,9076816013242291151026),(1415,56631627399206),(1416,3099287203109908037636),(1417,139104060145787),(1418,1135044006637436952),(1419,8855301943827497287845),(1420,131951059410985),(1421,53330676514841),(1422,9076870068535266418886),(1423,9445872513899606876357),(1424,37783101318059662709923844),(1425,1130533264211607716),(1426,140754468757692),(1427,102266125279367),(1428,454896551270432809),(1429,117112082432069),(1430,4612194980714644938793),(1431,1958010),(1432,138004213055654),(1433,563017030409134125),(1434,1747442840008957956),(1435,14429642884),(1436,508942496047636512),(1437,5132063716899214248877074236506260),(1438,3136320334185749331972),(1439,68727060865084),(1440,1080994217999302821),(1441,382843355748802580),(1442,1153060605445677230),(1443,31131979875570177766735876),(1444,1787959290313760772),(1445,102266259513485),(1446,508963389520142377),(1448,794715),(1449,1837530776884428881),(1451,15053052131384536842321),(1452,139104060145843),(1453,56631627014151),(1454,508967237811044429),(1455,9298185950420471021628),(1456,9261373529272213880982),(1457,2361457992901419450412),(1458,200664764760108),(1459,119860458823823),(1460,1126006022332702901),(1461,37480832969660160073408558),(1462,118211795779732),(1463,5132024103121443089840328007811207),(1464,76473450268042321884119185),(1465,12953264180),(1466,4575067281746565644332),(1467,47833453879321),(1468,972895730905170070),(1469,3763563682484472832006),(1470,16980336855),(1471,14429888659),(1472,25993934488755812022927364),(1473,3173083187703512612868),(1474,1826938),(1475,68723839295520),(1476,77380587588826834210062489),(1477,247725469510869013),(1478,140754468946029),(1479,391858250309730311),(1480,27808430148951558582222852),(1481,37480722248671019093557292),(1482,490942942623146004),(1483,1819489987478298665),(1484,15089819488501457166344),(1485,30830818372360688690577412),(1486,9076820523440733208726),(1487,140754468642997),(1488,15053052124237241425952),(1489,1026937827122905229),(1490,53330676416537),(1491,120407261872268),(1492,3691192339),(1493,4575211414528975290444),(1494,4575220423377497473100),(1495,9261373529272213979286),(1496,4612194980717128228900),(1497,118761551708341),(1498,972894631594729605),(1499,14967038156),(1500,8254840870),(1501,30239858483222),(1502,68726255427661),(1503,14646962519995230396420),(1504,247725470047715335),(1505,8412674679793524318368),(1506,16711491608),(1507,12953493558),(1508,118211795779765),(1509,62129655570512),(1510,8187682863),(1511,31133160660864922755940356),(1512,454889953395154949),(1513,6308634671),(1514,68725651243067),(1515,1783494178157273166),(1516,9445602263833278513312),(1517,626472621138396292153590710424),(1518,136903627808916),(1519,4132476041012858945552),(1520,614076294861681134167680811156),(1521,67076719501344),(1522,68726725025851),(1523,3691388975),(1524,8892375605650314944687),(1525,972895727079120967),(1526,70126220933327874010955926),(1527,167679415926828),(1528,33852284393686771224117264),(1529,62128917061649),(1530,5132024103121443089840328007811219),(1531,3099395315889445421062),(1532,8191327264458147291268),(1533,1135006620221620248),(1534,633901773527669425849033752729),(1535,9335178527112588542140),(1536,68725651284027),(1537,161084493742107),(1538,56631627227183),(1539,382828510462550021),(1540,59380540940324),(1541,30528771529027799841030148),(1542,722987208486467894123423760388),(1543,463924644199129120),(1544,217709812637772),(1545,9076798002144061317270),(1546,3468393252709913182252),(1547,1639378441399312433),(1548,12684599388),(1549,59380540940356),(1550,972894631594729619),(1551,50583642480708),(1552,55531578957860),(1553,2515249074903823188992562502352900),(1554,9076766462650871070886),(1555,12819292332),(1556,139104060145851),(1557,9445818439365111021713),(1558,9261387048868261929054),(1559,16711589942),(1560,139102651007180),(1561,1427703210793713745),(1562,563003286044188704),(1563,8707894651363545030829),(1564,122610177990860),(1565,562985690770808864),(1566,222657614962764),(1567,609136625549358428175966994566),(1568,1139510223473770644),(1569,508966138433806377),(1570,8523395679932774531204),(1571,923341288442593425),(1572,8892267488468502978700),(1573,6493974569610130817159),(1574,14631403599),(1575,131957436063918),(1576,80274080768134),(1577,959370086871089316),(1578,463926291318824992),(1579,549493036985049138),(1580,130307430326404),(1581,1468220762757849127),(1582,1643868844672458756),(1583,33853944789819434383802372),(1584,8560329707623531487365),(1585,56628540227631),(1586,2089231806845254059076751080964100),(1588,92918531629193),(1589,119860794867909),(1590,292766964148019217),(1591,454914145603756037),(1592,563017030878896181),(1593,33853944789819433645621292),(1594,1764772674006149489202814628544516),(1595,68727060881502),(1596,563012083211083824),(1597,1139548160853377249),(1598,1153060609606951141),(1599,633901773896658357116762423493),(1600,10402971780),(1601,8892375604549394137252),(1602,74357129233564152391721113),(1603,7010550965915685666961),(1604,689131017068421252),(1605,508966138030718993),(1606,609136020532996765652402487430),(1607,15089684372816524361732),(1608,8892375604550803300525),(1609,9187550532977523703905),(1610,1085497268072390820),(1611,1121526065091354820),(1612,100615448576132),(1613,12282159236),(1614,9076770979996407218326),(1615,9187519006128649724039),(1616,1121527164602982497),(1617,62128715882575),(1618,52232909922324),(1619,391858252256043033),(1620,1958013),(1621,9224493560170953719986),(1622,4612194980714980483113),(1623,9187491980683802845344),(1624,118761551708293),(1625,436884899660742676),(1627,1013431976446263441),(1628,1157561458710020209),(1629,8301967182757513920662),(1630,123314603001751481291939888),(1631,8191295734861366821014),(1632,30225285519868054475153412),(1633,8523368657784919343254),(1634,1067452079008948356),(1635,140754468831425),(1636,77380587539278989488464020),(1637,7969840204543671058565),(1638,1139548161390158005),(1639,1121518367436087446),(1640,1153058409375654104),(1641,1121520016569286804),(1642,53330676359185),(1643,549493036112338997),(1644,1153058409979633880),(1645,1153058409308528856),(1646,1153045214564843713),(1647,9076798002144061571207),(1648,8302007728900203028615),(1649,1121518367436087431),(1650,609139043437913678975786860679),(1651,9076838537839242788999),(1652,1121528813937500375),(1653,75264192600716641195188359),(1654,9335137996365948010660),(1655,71637304344289428509073540),(1656,140752589668568),(1657,8707908163813707849909),(1658,633901773859715317827228033172),(1659,1139543212782297220),(1660,8389402711),(1661,508960090515251217),(1662,74357129229057803783684231),(1663,118761551708313),(1664,14430150809),(1665,140754468626620),(1666,986407079945396372),(1667,114905475432540),(1668,1130525566757953671),(1669,9335065933273479258265),(1670,8892344075504450117792),(1671,8389533799),(1672,1013416031178408084),(1673,959370085461532805),(1674,14497259667),(1675,138554573168781),(1676,1139548160047636654),(1677,7969714099905477402633),(1678,9445872495206566863053),(1679,123709958062288),(1680,47832447229977),(1681,1135039063399170237),(1682,508967236401635369),(1683,136903627808921),(1684,8892253978219376681096),(1685,1139543212245655733),(1686,77380144848956864486310063),(1687,508960090515693600),(1688,9076798003793396162710),(1689,87970863480893),(1690,1139543212245655740),(1691,7932955736241568268438),(1692,30829748465705265861550086),(1693,98967322140813),(1694,423386197419933718),(1695,1013422626436186257),(1696,131957436039345),(1699,72846340961463739788607638),(1700,9445854497302006997205),(1701,1130507972356915350),(1702,88859848212345678522023942),(1703,1040457421293019305),(1704,4575080794195117850661),(1705,139104396083393),(1706,1130530512345358486),(1707,141304224751712),(1708,563003285440069692),(1709,959366236768223379),(1710,51682885427225),(1712,16711491638),(1713,2292073234949162710815533139550214),(1714,16617114660564635238629881849370001412),(1715,563000534513369133),(1716,4169464099250867585028),(1718,6510272534),(1719,130298906689572),(1720,252566971723193293342576549927),(1721,436871705521192977),(1722,8449563661043385147557),(1723,9335097462319832539309),(1724,68723436593188),(1725,131957435777167),(1726,1157557060663509113),(1727,68726859505751),(1728,4575301489820795904048),(1729,16711688216),(1730,8892398122548000759940),(1731,131406002446470),(1733,140754467790909),(1734,2292152472784079615701248995540996),(1735,138003005079700),(1736,7674633757517434527889),(1737,1153045214162182304),(1738,1567320846489067599),(1739,436899747228819481),(1740,1031423831544316038),(1741,436900846740561952),(1742,1153045213558136992),(1743,1153060609606852813),(1744,4612122914324513988628),(1745,77380144848956866029813934),(1747,139104395829441),(1748,125357547167876),(1749,1031429330310701221),(1750,83572547723273),(1751,77380587588826831726575764),(1752,56628540252201),(1753,454892702778163205),(1754,463893304023654407),(1755,76472970819332340091977876),(1756,140754468692149),(1757,1139547611097505980),(1758,1153060606586691772),(1759,47833453633555),(1760,633900261816965557705730424984),(1761,33539064520742),(1762,391843405828882440),(1764,423386199231766547),(1765,8191286718314249896081),(1766,2089311044680134223620899460161575),(1767,508962289807368260),(1768,4990064567963310287404147288637574),(1769,16710631448),(1770,563017029335531597),(1771,486445391383273513),(1772,16711688244),(1773,423386197419933721),(1774,131947905556497),(1775,616566683931880379303698219143),(1776,9445818456959444689056),(1777,62127776063527),(1778,123709488275652),(1779,8301967182756507205777),(1780,307043285955912527111399260236),(1781,563017029805154349),(1783,382851053470777349),(1784,3505273228957730586668),(1785,382838957635182617),(1787,123709689569425),(1788,53332622811168),(1789,9335174030110970544343),(1790,1121515609998917656),(1791,3726625139097782788121),(1792,30829305680793252013326340),(1794,885524789128048197636),(1795,247607655078599311672366743558),(1796,17531416839961858464342022),(1798,633901773380113489854272471208),(1799,7382769751),(1800,495452587550883862),(1801,56628540252207),(1802,999917878961954963),(1803,454892702778335252),(1804,140754468831411),(1805,130303739035796),(1806,3542193746401240399948),(1807,61026586763311),(1808,8412534999476538253337),(1809,67077793480783),(1810,8560329705974398263431),(1811,1918569482702643314692),(1812,16980279383),(1813,13503521126143398363185),(1814,8744770122914773704864),(1815,47832447205401),(1818,9076870068535266394247),(1819,238718270792957957),(1820,123709488275589),(1821,3210116305033915342873),(1822,382835107062530056),(1824,12953264182),(1825,28715419661567709145317420),(1826,454892702644117512),(1828,216195324652494865),(1829,116561924366485),(1830,1139540460714180702),(1831,549493036447842323),(1832,423386199232012307),(1833,140754468946113),(1834,9187491977934352736390),(1835,123709488275664),(1837,56630687752233),(1838,270245118056177705),(1839,76473819401112418329657513),(1840,1842007985816510510),(1841,68723839246384),(1842,3800484172986658979881),(1843,31131795439656287464644612),(1844,4612122914324849532953),(1845,74357498236005667501695111),(1846,76473450488720902581428356),(1847,68726725238869),(1848,563003285440045109),(1849,309518561313305554164793163820),(1851,972894631594852505),(1852,126457663250575),(1853,810742502202318997),(1854,454892702778204165),(1855,74357793388417197140197542),(1856,3959873574),(1857,67077122302031),(1858,62128246104143),(1859,77380587593332631719747760),(1860,454899299512557576),(1861,382819713698390024),(1862,216195324518277137),(1863,454917444138770437),(1864,463926292795170823),(1865,382836208453361669),(1866,14646962510098753290244),(1867,633901773896662857967342469301),(1868,508967235126427693),(1869,292756517445353489),(1870,563017030879060045),(1871,140752589668560),(1872,62128782958640),(1873,143617668984422448746939432964),(1874,62126769537065),(1875,68726725271643),(1876,1842020078028251140),(1877,68726724976693),(1878,117661570228375),(1880,68727060570157),(1881,9445746397715132317841),(1883,4575224926977527496773),(1884,30829748429675369062522886),(1885,563017031214809165),(1886,132506789404792),(1887,116561924366483),(1888,1824012829767278596),(1889,139104060448961),(1890,91816603738182),(1891,11207630870),(1892,887312491423629445),(1893,77380144857966263972266129),(1894,67627347927078),(1895,62129319952422),(1896,4575080794195117850668),(1897,2398346975800010883113),(1898,382838957232390169),(1899,391835709247488007),(1900,2064478),(1901,5192893616968946859784893688610984),(1902,139104396026049),(1904,62126769250321),(1905,8892267488468502978696),(1906,16711688246),(1907,9445818463007429484711),(1908,7584071727),(1909,441403896880578610),(1910,7305658333200229924999),(1911,1035923583082487951),(1912,37480242588286357860892692),(1913,52232909922372),(1914,88255274414892394825711620),(1915,1157564208629153856),(1916,123710024589453),(1918,1139548160853287093),(1919,1842034374364053553),(1920,100062470774825),(1921,126456051441705),(1922,139104060399804),(1923,139105066926284),(1924,68725315878991),(1925,123710025187532),(1926,9187487474335262343351),(1928,626473529050466816413817823404),(1929,8191178622027588354190),(1930,8389255239),(1932,68725584339004),(1933,7969817686545534189704),(1934,103907406004260),(1936,436900846203306001),(1937,16711360566),(1938,4501505510174120886311),(1939,16710549528),(1940,292756517445337105),(1941,19647295310230786880356356),(1942,34155880939180379420876841),(1943,855786744276238478),(1944,1957982),(1945,8560329682331810668631),(1947,56629614010390),(1949,10133889077),(1950,4575080794195117875246),(1951,29139474219027),(1952,16710631478),(1953,62568921720526574835605640),(1954,423386199231766535),(1955,9335083949870810767524),(1956,9335174032859749687509),(1957,972894630655074437),(1958,9445872508401713004748),(1959,633901773527669425848832401568),(1960,633901772974222062692798529696),(1961,8560320698775210991749),(1962,77380587377136758519234705),(1963,117112082899077),(1964,279805280065956296231785381892),(1965,1044962118283829335),(1967,4320618759394517014560414764253190),(1971,626470506219363885588262731926),(1972,1153060608063037614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695528 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24b40ac80630eb5 0x3ac07880e902fe 0xc341c188ef0af2 0x234c28281c70af2) (w 0x353c2d7817e861b 0x144c265842909fa 0x3a40aa81b30a1e 0x584021851282ff)) (q (w 0x3ac07881590eb6 0x234c0bf88ef125a 0x3743a688c1061a 0x5fe714838901aa) (w 0x3740bf873911d1 0x280c34c872282ff 0x1b3436882170c12 0xe0e2a284fc861b))) (q (q (w 0x1414370822f061a 0x7f2117c61b0b36 0x55c289898308fe 0x7f62c080eb01e2) (w 0x1d34074822f1181 0x3ccc461422f8b36 0x1d34068861b045e 0x3740bf83890b36)) (q (w 0x195c41c40dd81aa 0x3b0c0ef87211b5e 0xfbc1af88c70e0e 0x124c24c860682ff) (w 0xf2420f85db0346 0x36f42a281df1b5e 0x1b3437d850109fa 0xf4c6638721164a)))) (q (q (q (w 0x5fc1c286e10a0a 0x5fe06e80d501d2 0x15140d1c1c71029 0x1b3456084fd0af2) (w 0xf4c6d387211e0e 0x3a406e817f0a0a 0x1b341c1417f81aa 0x5547ac422f8e42)) (q (w 0xc3607580f1024a 0x3a428283d3045d 0x35406e817f0b36 0x11442a18d9282ff) (w 0x62c0c8855908e2 0xf4c0ef8ec30faa 0x29140d88750845f 0x3440fe830d02c2))) (q (q (w 0x277c5c787b28707 0x175435a86bb0e52 0x1c0c317896503da 0x23f46a9858101a2) (w 0x23dc1af88990706 0x14140bf88c3045e 0x3c407485ed01a2 0x5fe06e80d501d6)) (q (w 0x386c49d83df1ea9 0x23a2117c3d30322 0xe0e06e817f0e7a 0x13f4265830d0a1d) (w 0x160407485050a8a 0x1cec39e88ef0bda 0x6440478c8089eb 0xec43381b10316))))) (q (q (q (q (w 0x7f41428a4502c2 0xf4c1af8899061a 0xe0c27a88c311fa 0x3c407485ed01a2) (w 0x3740bf873b01aa 0x260c03287b281bb 0x26ca0bfc1610a26 0x37445641fd8daa)) (q (w 0x4a6092812881bb 0x3b0c390822f1b1d 0x8be1e9873d03be 0x136c2af428581d2) (w 0x49c6b6430d8df6 0x37612c80dc8707 0x13d60f681e71ac9 0x21522accd6101b9))) (q (q (w 0x16c639a853919b6 0x37406a80e911d2 0x17f629c88e88bab 0x175606e85d5073a) (w 0x3ac07881b702fd 0x17b444b88d30b02 0x234c0ac88ee82ff 0x17542ac80d502fe)) (q (w 0x30b411a8a7c81ab 0x18641bf85811eb6 0x3742ea80d50e66 0x38a406e8ee50ab2) (w 0xe742d840d59a42 0x35445640dd8a72 0x56618184f481ab 0x5fe30882550c0d)))) (q (q (q (w 0x9562c284d30a1d 0x3ea27ac0d510fd 0xca207dc5150eee 0x39422acc0fb003a) (w 0x70c32245b189aa 0x1ea426a850e8bab 0x33407d469f81f6 0x1d4608684f48d8b)) (q (w 0x21723bbc02b1e35 0x352a3bfc2d505b2 0x19f450147b387d6 0xf2439182390c22) (w 0x2bfc029862d0bb6 0x7640b5800f0dc2 0x137436886cd0a06 0x25e23eac4fd09b6))) (q (q (w 0x4ec28187d50056 0x13d4068897b06ca 0x126c02f47d58ea2 0x1f563ea88e89073) (w 0x20e621c88390c21 0x3a41ec09f0185 0x1374281816b0056 0xe02424c53b09fa)) (q (w 0x18b42ed89590e7a 0x5ac424807715fe 0x13f436886c70a06 0x13d43a881cd0a76) (w 0x5fc1c047518faa 0x16dc2338451091e 0x143c28885790852 0x140c08e81cd07de)))))) (q (q (q (q (q (w 0x136c36884cb0d8e 0x13d429d810d09fa 0x119c247845082ff 0x1d443ea817e9093) (w 0x404088896082ff 0x114410886a69097 0x22fc2338303068a 0x15e42148d0b0b6e)) (q (w 0x73408e850f0a22 0x1b4426586c70a06 0x212c29d84fd09b6 0x1d4427a87d502fe) (w 0x250c240417f915a 0x4ac5e046a7931a 0x1a9e18186a70ea3 0x864284875b0595))) (q (q (w 0x2343bc83431286 0x183c0f586a71b86 0x25ea165c303131a 0x5fc47446a781a2) (w 0x1f9c25c845082ff 0x1ce429d85bf1b26 0x5fc3f3c1d90fab 0x35544b8484b89ea)) (q (w 0x7f4137485f8e42 0x7f601880950a02 0x1b34228846f0a01 0x1a7430887230872) (w 0x8e47b3827d0d42 0x5e442f81fd001e 0x2abc0c8818b02ee 0x7f637083a7021a)))) (q (q (q (w 0x1c74487862f05b9 0x3a4595469d98fa 0x13d2350c78f106e 0x2afc19746a78d4e) (w 0x243c48ec1ed106e 0x1b34549493b913a 0x28740f28723065e 0x24ec3248613192a)) (q (w 0x4ec1b286a703fa 0x7f627a81c109ea 0x97c391828d1cd9 0x186c17780770bae) (w 0x3d7c0bb800f0702 0xe9c0c5825b0322 0x250c27a810d07de 0x2804108895b0256))) (q (q (w 0x271a03bc1fd118e 0x1da2acc3030ab2 0x250c09585590382 0x13d40a980d112b6) (w 0x1c203bc1fd118e 0x1c8439286fd0ca2 0x32522acc3a700e3 0x79448786a78c92)) (q (w 0x22742ac83291652 0x3bdc46c81cb06ee 0x7f4463830300ee 0x1de0bf884b09ea) (w 0x1dc45987e709e9 0x109427d407782fe 0x13ac68e86cd03fb 0x4440b386150b7e))))) (q (q (q (q (w 0x1b6406e8f490e6a 0x5aa088c53d073a 0x26c569807300b2 0x114470d865d0872) (w 0xc42378723001e 0x34542818d050d9a 0x4340c5819119fe 0xfd429e839d074e)) (q (w 0x23641be889d05aa 0x14f41ce891306f6 0x13d403b81110382 0x2e6a03bce2900b3) (w 0xcbc00f8b8f0f52 0x2ca40f688370d7e 0x2c0c6c984508137 0x3832275c3a702cf))) (q (q (w 0x136c27d455987a2 0x212e33d82ba8f53 0x6b2038c1c500e1 0x2947a181a513b6) (w 0x253e1e980709277 0x13ea4b0ca4510c9 0x25e638e8cb118b2 0x1c824c2c6cb15f5)) (q (w 0xd546a583011e3a 0x1b1c3738978937f 0x1bec1e446e78d86 0x31f2382cc7d0e0a) (w 0x325c33b83c90df6 0x1f524bcc6491942 0x1b3434e47d583c2 0x103450b469d8d42)))) (q (q (q (w 0x1b34317850113b7 0x285e1d387210e4a 0x1a763c780e90d3a 0x1b3435e8d6f18f5) (w 0x285c0f686a11652 0x13ea50bc78f01d2 0x12643574a1d8d9a 0x140251dc4b3102a)) (q (w 0x9ba52dc5e91cf6 0x1bf409682ef1a5a 0xbbe31086490d96 0x7f253ec64f08a1) (w 0x164c0d141fd9962 0xbbe17787048347 0x7842df8bfd0511 0x1bec72942898a76))) (q (q (w 0x14ec0f08d928e0b 0x8dc21c86109513 0x2a241444a998cfa 0x2a2638284508513) (w 0x265c26486cb19e5 0x132630f864918fa 0x193c55fc6cd03f9 0x2b061e987250e42)) (q (w 0x1214201c4030b7d 0x100c6de4ac98e42 0x1b340fe84fb1a3a 0x100e56081fd9592) (w 0x1c943908c591439 0x2b2619b811b1583 0x2bee44b8dd71159 0x2afa592ca17112d))))))) (q (q (q (q (q (q (w 0x3d22242c4851a3a 0x33d46694b2b8d86 0x2c7c3d44b4f8a72 0x176c50e47a98df6) (w 0x13ea58fc7250e42 0x2caa1f9c3c907e6 0x2c7e29c8721163e 0x1c2595cdb1112d)) (q (w 0x23744508b29074e 0x253c44a40718606 0x3ec79e87c496ab 0x111c3bc85b101f7) (w 0x2e3e18187510b02 0x54c5aa860f1652 0x344381807109ea 0x2442038c303063e))) (q (q (w 0xc7c595807100ee 0x18bc66388d280e3 0x2d5644b81ed1812 0x2304469836109e9) (w 0x1c45aa831f11da 0x1c44a788da80e3 0x11fc151851c80e3 0x1de449c873113be)) (q (w 0x2cac0f985811402 0x3ac34f4b2b8606 0x11743c78bf7003e 0x7b45028e911812) (w 0x1a7e0688581112e 0x19e41f589dd0c21 0x43413e89711416 0x1b8409d81c1082a)))) (q (q (q (w 0x1414450889309ea 0xe9c04d427d863e 0x13d409d815310be 0x1a7c13e88ed1182) (w 0x1c418f86851656 0x1c434e889c80e3 0x2e7c456407191d6 0x9f65cf88b28137)) (q (w 0x26a34ec2bf07f1 0x2e7c43c407180e2 0x11fc33a84328d3f 0xd044ef85f30546) (w 0x4ac49c87311372 0x2252095c5811ada 0x1de4240447f998e 0xc0c2d883290ea2))) (q (q (w 0xf441e68ac28903 0x192463e89970d96 0x1c44128c7c8ceb 0xf4c44a407191d2) (w 0x217e1e988da904b 0x922449c3a705ba 0x224c3c042298452 0x10fa412c62f104a)) (q (w 0x18b43048607046e 0x2b441e188a11127 0x225628288a3112a 0x217e1d386a110bd) (w 0x22ac4a588930785 0x1ca4331889510be 0x1b2c36686ef0b02 0x1414412871d0d86))))) (q (q (q (q (w 0xf0e03883d90dca 0x11fc42f8cc71155 0x112c42787190d9a 0xf0e03883c307b2) (w 0x254c0aa801f18e9 0x2ca419786bf060e 0x11fe240883703da 0x2b3a38ecb9f09e9)) (q (w 0x11fc47543c38786 0x225c1fb8581115a 0x2b3c1e18b9f074e 0x11fe074832e8787) (w 0x234a3c0c3d90f01 0x3774438482587a6 0x12045c782ca906f 0x209456742cb8b02))) (q (q (w 0x213e50e8720904b 0x3b3a165c2cb1c81 0x86c708485f8436 0x257c64480c29127) (w 0x5e40c28599091a 0x2c1c6138aaf034a 0x29424088cd0276 0x2e7c1ed845f1172)) (q (w 0x6dc0dc888b10e2 0x228c2c087830362 0x20941e180710a0a 0x3a9444b40c3874e) (w 0x2b3c41283a70186 0x18bc3158e0c8187 0xf0e37285ed15d6 0x1a8416e86cd1719)))) (q (q (q (w 0x1641e1891085bb 0xf6c45982dd121e 0x236416a83a7173e 0x2274038891307a6) (w 0x252448842dd8186 0x244c39086ef00b2 0x1c616e80710186 0x1c2061c6651125)) (q (w 0x1b345d14071973e 0x75c32e81910e46 0x29ba0ebc3d3021a 0x24ea16ec1190812) (w 0x197439143c3925e 0x12060348a848813 0x1666333842b12d9 0x286a16ec3d305b9))) (q (q (w 0x3a32333c3d90382 0x46459d46a185a6 0x224e2c08d9a904b 0x1c0c1b682cb1159) (w 0x2f1a165c15301a2 0x23b443f84f5024e 0x234c39d88ee912b 0xb2c455c59b00e2)) (q (w 0x35f403842cb912e 0x22ac34282cb0b36 0x22ae2c089a68597 0x143c27a84cb1765) (w 0x1604455889511da 0x1b9428288ef0a8a 0xb2c2cd80710e76 0x2d442ba42cb91a6)))))) (q (q (q (q (q (w 0x16a42d58df91126 0x15d62c080d10e06 0x4ec5578c270785 0x1754460826905d2) (w 0x1414432812b021a 0xb2c2ba81b90362 0x1c4372874d0b36 0x32e416583ef0b36)) (q (w 0xfbc2cd80710dca 0x6dc43f413b8596 0x4ee16585750276 0x1912165c665131d) (w 0x4aa1e1c10d1b22 0xf0c432412b8d0a 0x23bc25581c10787 0x4ec2d5849f0256))) (q (q (w 0x4e4115819a8957 0x122c0478133001e 0xb8455b80c1091a 0x219403f85d5014a) (w 0x234c0dc810d0786 0x12ac0d8812b06ee 0x4ea095c13b0b36 0x4ae2c0812b12ba)) (q (w 0x4ce07880eb07d9 0x253a09cc96910f1 0x269c44543c38e76 0xc7c27a88890786) (w 0x8fc09c812b0b02 0x3574095887d0276 0xa545cf41398b02 0x14342f9888909ea)))) (q (q (q (w 0x16044f589390e62 0xfbc09d859b0dca 0x4e61c1812b0272 0x2302095c12b10fd) (w 0x1cbc09d41398272 0x4e40958575036e 0x4e627a88888257 0x4ee23484670bc5)) (q (w 0x285c47542958982 0x23a2255c739112e 0x1ce45cf450d8256 0x14343ea88d28aeb) (w 0x6c41fb464590fe 0x143425588ac8e5f 0x1f5616988648957 0xf2243ccc3714b5))) (q (q (w 0x1b3437d88790346 0x192469a84570d96 0x1ce45cf850d0956 0x8bc46041a38a1a) (w 0x23ac3c78db101d2 0x232a255c8d3115a 0x4e40748d21045e 0x22dc48c82890f1e)) (q (w 0x14340d184ab11ba 0x15643924139912e 0x16ec24f868f0c5e 0x19940e989a70af2) (w 0x4e447688d311de 0x143437281a30c56 0x1bd45cf850d0dea 0x2346e641398a1a))))) (q (q (q (q (w 0x18cc57485f7131e 0x170c3328c430c6a 0x68c44b88ef11d6 0xfec059824e845f) (w 0x203413f827b095a 0x116474287d91726 0xb544c78aeb1a4a 0x172444b88ef0cca)) (q (w 0x68c0958703045e 0x12b2059c8ed0272 0x18cc3ec880d1dc2 0xa2209cc6910d2a) (w 0x52c1aa41a38e7a 0x236477b894e845f 0x68c46942898256 0x68e43f850d0c8a))) (q (q (w 0x3484255c35f1181 0x15661b588ac895b 0x1562322c3571159 0x234c0d180b3095a) (w 0x269c285894c8347 0x1f9c477866515d2 0x142c2fa44ad8a1a 0x1cac398850b8d6a)) (q (w 0x1f9c48d8665129a 0x12b643f850d095a 0x21fa37ac27315d5 0x12b605984ad12ba) (w 0x49c3f3cf3716ed 0x2d6c09088b4901b 0x26e44e0867103e6 0x26e473e87310ef2)))) (q (q (q (w 0x1b04284815c90f3 0x21643778321064e 0x30141d383a90e42 0xc862e183f907ee) (w 0x16ec25c830d08a1 0x161419081b1102a 0x1ce443c85790b0e 0xc8439c809a8643)) (q (w 0x23ac25681a30a1a 0x142626a8dc88643 0x7cc09c8c051c11 0x2c24046842d0d72) (w 0x23bc3328ae91292 0x4ac43c85870b0a 0x22e20f9c80d047e 0x358a43cc8cd06b2))) (q (q (w 0x2342168139180a 0x1664574898f1612 0x4ac0f988790cca 0xc84475880d047e) (w 0x4e605981a3095a 0x496092842d1599 0x68e39c82ef08ad 0x19944a4850b134d)) (q (w 0x68c4ae895b11de 0x7ce05981390a1a 0xb443ec863b15d5 0x8961128e090f6a) (w 0x22b20f9c1f310fd 0x2cc0f982ef86e2 0x12ac46941f390fe 0x2cc0f987951a42)))))))) (q (q (q (q (q (q (q (w 0x10b61828e068643 0x8942fb86b51291 0x300a112c665085a 0x3641958c0d071e) (w 0x366001830701d6 0x984163838b0fe9 0x141c06c8225844a 0x172456689830856)) (q (w 0x263c0928d21047e 0x10ac11240d98cca 0x4845768665131e 0x23bc332812501b2) (w 0x172411f87031a42 0x2cc09c850d0346 0x22b206cc1f30642 0x46445641258f5a))) (q (q (w 0x36440681248273 0x2ce47681f30166 0x71c20486cd1785 0x4962c985ba81b3) (w 0x1cec09581d71109 0xb5c74641a380e2 0x54c16e80d483af 0x2cc038873b0346)) (q (w 0x5fa038c12b11b2 0x1b94442828906da 0x5fe09588d90166 0x5fc0a9836b01a9) (w 0x4ac05988d900e2 0x4ac03b80b280e3 0x1dc089866680ef 0x794350886a82ff)))) (q (q (q (w 0x13d44128bdb0386 0x1b9444e817f110a 0x1c41f7812b0166 0x1d3430d821482ff) (w 0x2e7c4638371110a 0x2cc372807706b2 0x5fc03883ef0256 0x1c8c5a0833a80e3)) (q (w 0x1dc2ba80708257 0x68e19e838682ff 0x1cba0f9c239045d 0xf6406c4225874e) (w 0x4640bf807700e2 0x178419d407180ee 0x68a0bfc72301b3 0x17a20d1c3ef0dca))) (q (q (w 0x2a64541422f883e 0x195432b800f08a2 0x1b0c37d81070236 0xf3457e8cc90e4a) (w 0x171c03b88d30e7a 0x98628680b300e2 0x1b540bfc3d902fd 0x44c4b985030d9a)) (q (w 0x82411742898a76 0x68e14481a2845f 0x309c1088c9b06a9 0x79410382090492) (w 0x23bc16a8bdb0622 0x230437083d91a6a 0x1dc14488970346 0x2cc372826107de))))) (q (q (q (q (w 0x97a0d1c50d00e2 0x9bc57f8945055a 0xc54189800f14aa 0x5fc18742618d92) (w 0x318472f82610232 0x171c1018f47025a 0x1c40d180770c2e 0xdec46940718166)) (q (w 0x1cec470407791e2 0x2a5c47840b38e66 0x23b457d88ea825b 0x68e03888f082ff) (w 0x23b444b8db11159 0x98479181a284c3 0x5fc3178cc68513 0x5fe038812d11a6))) (q (q (w 0x92a16ecbef05b5 0x58408e89bf0422 0x25c40db81ed07d6 0x5140a58c50861f) (w 0x70c052893b0182 0x36b44b882e907d6 0x1b74282830f00c2 0x23a443f807111e2)) (q (w 0x225c13088c1147e 0x23a4144887f11d6 0x1ccc51f426182fe 0x23a444b887f04c2) (w 0xa240bf807111e2 0x2c94313417f915a 0x23ac39a86e71e92 0x22b40bf807111e2)))) (q (q (q (w 0x2302130cb9f02ff 0x2e9443f42898706 0x1ccc477837505aa 0x23a444b8261025a) (w 0x4b60bf807111e2 0x4b4130873511e1 0x25dc38e412d80e2 0x1ccc09686190db2)) (q (w 0x43442a417f8346 0x5fc5cf84f50a7a 0x4aa130c12d0346 0x1b3436a872308da) (w 0xf643758bb30a06 0x4b427a812b8232 0x1ba47988c9285d3 0x14f467f86d10b02))) (q (q (w 0x5fc13088e905d2 0x13d20bfc1a3025a 0x14e406e8ac90222 0x3760bf812d0e6a) (w 0x98439e81c71049 0x4b427a817f01ba 0x44c0d88db68223 0x1cf447082d507f2)) (q (w 0x22941308739124e 0x5fc088807101ba 0x4b40bf859b00b2 0x37633b8b1c80b3) (w 0x32ba088c74519b9 0x2784276411383be 0x68e399897882ff 0x16da130c2131d45)))))) (q (q (q (q (q (w 0x190a174c593197e 0x9845df430f88ba 0xc8618180eb01e2 0x8ea1b5c2211611) (w 0xdb6304860700ba 0xdc636186c915ed 0x235a1c5c0d111cd 0x37021c7c8d500e2)) (q (w 0xc3437281c716fa 0xc36678859b12f6 0x1c921e6c05d06a9 0x1cf4382442d87a2) (w 0x30243178ec288af 0x1c445d44ab83da 0x394a256c8af1152 0x28ec31545078e7a))) (q (q (w 0xfa41b184010792 0x115c1e8871914b6 0x1cf41ab86cb06be 0x2c7c47843d18d9a) (w 0xd5c27a807107a2 0xf462838e290e7a 0x226447c84ab11f5 0xd5c25684f506be)) (q (w 0x4b41f7833d07a2 0xd7c1e8835709ea 0x14b4201412d83be 0xa143c743d18e7a) (w 0xf44458889b120a 0x163c40a42858e7a 0x19741e8c47108a2 0xf4c76181df0322)))) (q (q (q (w 0x23e439e878f01d2 0xa1447a8899115e 0xa1622b812d06ae 0x38e45fc858f07e5) (w 0x115c47384d90a5a 0x4b414288e50e7a 0xd5c458412d86be 0x1142142c0d101ea)) (q (w 0x195c32a83df1bce 0x57408e84571d86 0x58c035886903c6 0xd7c44d8883050a) (w 0x24121f4c12d01a2 0x226c39e83e90f1e 0x22c4441828506be 0xfa609680d106ae))) (q (q (w 0x21a408e806b02bd 0xf7c1e98f550ed6 0x226c41889050cae 0x18bc1f481b11162) (w 0x220c14283571d86 0x1cf4096835f01a2 0xa162c885ba825b 0x225c475878f1159)) (q (w 0xfa61af83570e7a 0x3a40c883d11b5d 0xf4c76181df07d2 0xf4609684570e7a) (w 0x4b41ef814f0ed5 0xf4c761865703be 0x2244308412d8e7a 0x36b444b43df8b8e))))) (q (q (q (q (w 0xd8409683d087d3 0xf463688610825b 0x162c6c983d31ea1 0x1cf40f085350b72) (w 0x12ae2c785bc88af 0x33c2256c58b19e1 0x1b0c5b045078b22 0x143633587308a17)) (q (w 0x4c0ae45758b06 0xeac6f8401382c2 0x30043e145998766 0xfc605419d833a) (w 0x16f6637815d02c6 0x97a31dc74d0e49 0x197610285e70056 0x1b642e386150c0d))) (q (q (w 0x1a861e484fa8ccf 0x2eba373c3b51cb9 0x2cf238ec6c30d9a 0x13c4276803f002e) (w 0x17e2397c15d02c6 0x2d6c0b080410086 0xb141638bde8ed7 0x1eb608c84888f2b)) (q (w 0x138418c814901cd 0x20965dd83f8901b 0x58418480411169 0x20941a183470026) (w 0x161c70e40139752 0x34446148258b0a 0x1446b4879918a 0xc321c7c38f1123)))) (q (q (q (w 0x211c323430d8b1a 0x129c5ae48958f92 0x22a630a85e6914b 0x22ae068807111ed) (w 0x3362457c08b1135 0x33142f148b18e7e 0x1f0a459c61f0bce 0x2ea45ac4310ff2)) (q (w 0x118470e40bb8c2a 0x180e30185889173 0x2e0245dc6550bd1 0x246e18180ef01ee) (w 0x3bc49dc4d109d9 0x252e2458440928b 0x253e2fb8c5b0be9 0x58a4a9c56914d1))) (q (q (w 0x1d2c668495d836e 0x2ee36c80ba92db 0x25de1f981871b25 0x12142df81871581) (w 0x112c340448590aa 0x1ebe37887ae92f3 0x1d6c26985851e89 0x3c407a80eb0ade)) (q (w 0x367421f4983904e 0x26fe020815e931f 0x1c32242c52d0909 0x27063178d171a66) (w 0x1b8c0a783e506a9 0x277e0a78b0693bb 0x26d629a813d1369 0x1d6a4f0c6370e15))))))) (q (q (q (q (q (q (w 0x1a02076c0ed01e6 0xace30686070566 0x253a27fc52f09fd 0x20c2505c8030ff2) (w 0x14e427d4a178c62 0x287629e8e769437 0x337a51dc53b0a05 0x15742284a3f8b16)) (q (w 0x29562e384350dae 0x2f842f386131a45 0x107c104822f06ae 0x2ffa52dc5c706b2) (w 0xcd428086cd09b6 0x34427a88ff0672 0x356c26e83a094df 0x19f41e48a6e952f))) (q (q (w 0x1bf437d826f07be 0x17743914a6f8dc2 0x2aa400782390c1a 0x81c10485c714de) (w 0x80c1c386e1066a 0x3a84335898094df 0x250c6908b10955f 0x14e45a788549287)) (q (w 0x11b463f86ec90ab 0x140c4ac86c70d9a 0x10d406e495989fa 0x2b0601b8f4a956f) (w 0x2b3606584910181 0x187c567c64b0bc5 0x2bee2ca8d3095ef 0x2bca57ec2d51cc5)))) (q (q (q (w 0xcc27f4b1d8d72 0x148227fc4d9006e 0x2c9636f86070932 0x2cae24a84990a45) (w 0xf8a59dce6b187d 0x21021f1c6df086a 0x11e42574b418b8e 0x642257c5ad0b52)) (q (w 0x100a1ccc1890732 0x162c69844038e7a 0x12cc39f85b496ab 0x22a62e388a896bb) (w 0x307251dc10d1475 0x9cc1974b6189ba 0x182c2d64b8184ea 0x1064281460b8ad2))) (q (q (w 0x2e3e084816a971b 0x19ac1d583b313dd 0x2e6e16a8c79167e 0x2e7e0a08137001d) (w 0x84421489b106a9 0x282a4d8c5f70bea 0x34f2505c0cf181e 0x12f46244ba38436)) (q (w 0x2eee25e8e86975f 0x331a5dfcb371889 0x136427d8cb118b2 0x11425e0c7370a5e) (w 0x2bbe2568aef15be 0x121639a8e390909 0x2f1e29987350a0d 0x1c2a5edc1df15dd))))) (q (q (q (q (w 0x147a2b7c7730ade 0x39e228fc6e3029e 0x14b45774497892e 0x1d142968bda97df) (w 0x2bac1398c0897b7 0x10ec4ce4bf78c6a 0x2fe623385ba933b 0x9822adc55b0741)) (q (w 0xb5c7244bfd8612 0x301625e84509807 0x199c304805d131d 0x263e36c86150b8e) (w 0x181c304805d1441 0x3076570836c9443 0x39a507c3a1141d 0x155c36b40e78636))) (q (q (w 0x13f406d80df0a4a 0x37e2e386df09b2 0x1e8218dc6df156d 0x1b8c29545578c96) (w 0x1b8c6424ab7829e 0x30de09e8d30985b 0x19c05c801902c5 0x1b6c29b8c368033)) (q (w 0x2bb63328aec8173 0x1c8261bc1cd15dd 0x282a621c7230d32 0x184c18d4a0b8d0e) (w 0x3146039883c8637 0x38924efc1c313bd 0x2e4262dc5c70c2e 0x10ec6614b9181e6)))) (q (q (q (w 0xbf43a28eca98cf 0x31ee36f852498eb 0x333a4aac11712a9 0x2eda4f1cce313c6) (w 0x5346334c7f8832 0x1762644c4d9190b 0x9d41fc45d984f2 0x32be0db80131636)) (q (w 0x295a65ac09f018d 0xb9617282f10782 0x2f7252bc41f16d9 0x13642978cb113c6) (w 0x1994766872a93c7 0x32fe15b86809973 0x330e018846f0845 0x3316456810b10fd))) (q (q (w 0x1b9a58acb15114d 0x2632664ca2f0d72 0x2a1654280f1002a 0x70c17883e11e5d) (w 0xd541ee81a485e3 0x57a1eec31702ee 0x3b1461243e187d2 0x149429186d50852)) (q (w 0x20fc32043e9829e 0x11142b845238eb2 0xd4c3af44458aee 0xade15b83548ae3) (w 0x15de370823515ce 0x342e38d871081 0xcd4231464189c2 0x1b3400585c7074a)))))) (q (q (q (q (q (w 0x18221d2c4e109ba 0x1b841d2834d0c82 0x52421f43a58b8e 0x18241aa849508c7) (w 0x1b5c1cf800d1082 0x1b842e38311074a 0x190619c872689bb 0xe8426e8571020e)) (q (w 0xe962e386e1074a 0x179414981030675 0x171c11a826f040e 0x32fa26ec3a50622) (w 0x9bc19c85e50c9a 0xc4406d857706aa 0x18244208495074a 0x36e37085c709ba))) (q (q (w 0x81c2f282930675 0x9bc23185768527 0x182424a80db0526 0x341d284dd1082) (w 0x36e18885c70dc2 0xcec13784e31619 0x10fc393864d089e 0xe9600482090bca)) (q (w 0x1a041ec8f111885 0x182402d84390aee 0xc4437082391082 0x36c00785c71aee) (w 0x8243938c4088c7 0x118e18885c708c6 0x16045fd80bd08ed 0x240448688e3122e)))) (q (q (q (w 0xcf41ab898908c6 0x197c1e3826e817b 0x1c9c20e82930676 0x8241d285e70bca) (w 0x181c5738239001e 0xc442e386e10c12 0x1c9c14943a581b6 0x11de18885c7040e)) (q (w 0x178c34c869b0b69 0x138c2aa844d0846 0x150c05e839f0dae 0x2b841ae835b06aa) (w 0x1b8411c884100b6 0x198c06d83110b8e 0x9bc06d800f074a 0x15542da44dd88ee))) (q (q (w 0x1a6434d86d708a2 0x150c32f839b0cee 0xd7420e833b017a 0x8242f385e50e4e) (w 0x1b8413784dd06b6 0xe9433183110b8e 0x210205ec47708c6 0x8d433e85771d5a)) (q (w 0xe9418885c7017a 0xf245678450817b 0xd541cf86d709b6 0xc44302843f00b6) (w 0x171c5f48c9104de 0xe7e33b86e1017a 0x3a1d2c2391b31 0x8e41d2846392ae))))) (q (q (q (q (w 0x36c1cf860d074b 0xe7e37080bd0b8e 0x118e007820908c5 0x36c2e383a50c11) (w 0x2b821d2c6e1017a 0x8e4420805b0aee 0x36c18885c708c6 0xe941cf83a5017a)) (q (w 0x171c06d8462817b 0x1b8421d85a6873f 0xf1c33b865e874b 0x107419d85e508a2) (w 0x171c00780351456 0x13746cc85e689bb 0x8d423b826f0dfe 0xc44370860d0c0e))) (q (q (w 0x2f41d2839f01b6 0x1c6432f44dd8b8e 0x9bc36b8235042e 0xcec22886ff09be) (w 0x179c2f28727083a 0x1b8423b800f0412 0xe941cf80db0622 0x2f426e84350b8e)) (q (w 0x36e19c880c817b 0xe7e05e861311dd 0x22ea23bc4df1429 0x13761048451083a) (w 0x3a843018d81183d 0x234c16a872d174a 0x1556206887f112e 0x1bbc2aa8dab0bd1)))) (q (q (q (w 0x34dc36b84530caa 0x1384228835706b6 0x11dc26e800f0292 0xc442e386e10e06) (w 0x10ec05e86010c2e 0x15561cf8505086a 0x1d7c36b817b0e01 0x1b840a484e10206)) (q (w 0x30922b8c3110b8e 0x45419d83d5184e 0x1b842b8800f0412 0x10ec05e86010622) (w 0x17a22b8c555089a 0x17a22d3c209083a 0x2ce446946059a46 0xe9c0c481b1112e))) (q (q (w 0xd436b833b0aba 0x11442f484df1986 0xc442e386e10412 0xe7c21a80bd0c2e) (w 0x17a234dc57106ae 0x108c2708a5501b6 0x171c370869b001e 0x36e2b8843b0622)) (q (w 0x348c34dca090675 0xc442b880db0bba 0x155421d80bd0c26 0xf6430240db91ca) (w 0x18544784555866a 0x144734571817a 0x36c47285710c0b 0xd5402d83bc81b7))))))))) (q (q (q (q (q (q (q (q (w 0xc441048207184e 0x3c20f8554877b 0x16c21f844b028a 0xc442e383eb06aa) (w 0x184c30086e101b6 0x314a2aac253017a 0x2f43008311077a 0xef62aa80db0dc2)) (q (w 0x155619d85df0a01 0x29542b8c4190a01 0x295c00781491ab6 0xef421d84d91332) (w 0x36e18886e101b6 0x18ea1dec4d90ae1 0x1c041ed865706ae 0xef4228849907be))) (q (q (w 0x2b5c295855d0a5a 0x184c0a48d5b152e 0x1b5c06d80bd0c2a 0x1b842e3831109b2) (w 0x34dc24c8cbe8293 0x54411c852b0c22 0x46c52b43bd8dc2 0x3c08381488ae3)) (q (w 0x171c26c83bd0ae2 0x36c05e86130622 0x81c1eb833a8293 0xf7c11a82b6877b) (w 0x36c18886e104de 0xadc1de8700856f 0xc446ad8a970aba 0x171c3708aa9020e)))) (q (q (q (w 0x113c340455d828a 0xf5419d45718e02 0x32622efc311040e 0xadc380844d14b6) (w 0x171c18886d70aba 0x1c6605e86150dc2 0x2f438c839b0aa9 0x1b842e383110dae)) (q (w 0x14021cdc35b0bbe 0xf7c137867d0792 0xe6c37d86fd077a 0x171c18886d701b6) (w 0x66474f439b8dc2 0x345c23485030a8a 0x11420ccc7491a46 0xcd42f481991e8e))) (q (q (w 0x32620ccc4db0792 0xd6c0cc833b0412 0xf7c15b826f0cfa 0x185418885c70dc2) (w 0x52406d80bd0c26 0x7ca0ccc39b0aba 0x8243d841f38dc2 0x157418881f3001e)) (q (w 0xf7e13686808737 0xe6a2aac2070cb1 0x15541ab8199184e 0xada1cdc5c70832) (w 0x8e430883df0296 0x1b841cd811b001e 0x157406d80bd0c26 0x171c20c85550896))))) (q (q (q (q (w 0xe3c4c488e28737 0x16ea1c7c66311c2 0x383c43a891703ba 0x24a43a4890d1dc2) (w 0x1c447343df9312 0x314a1efc3df0bbf 0x36c1888a6f07b2 0x18540a4890b06ae)) (q (w 0x262449545e9817a 0x126424783df0bd2 0x184c1ab838f197e 0x1b8411c86110cc6) (w 0x18540a480db0b8e 0xe3e18881f3017a 0x220c0388989111d 0x2f430a838f111a))) (q (q (w 0x8e430886630292 0xd6c37085c701b6 0x195c1e381988293 0x8bc52d83570676) (w 0x3c08d835b0412 0xc442e3839b0292 0x5262ae80bd0c2a 0x6662708a0f1019)) (q (w 0x8be3088cbf06a9 0x3c03082111072 0x794104824f0492 0x184c18885c70dc2) (w 0xada1c7c0db017a 0xcec1cdc3c507aa 0xb540a78311071e 0x239c0cc800511ce)))) (q (q (q (w 0xe7c18885c70dc2 0x1b840cc438f800a 0x18420ccc3110b8e 0xe7e00782391952) (w 0x1b841cd833b0412 0x229c06d83110b8e 0x1430b889b0332 0xe3c44d814f017a)) (q (w 0x239405e8617000a 0x4541cf41998292 0x171c37088f30206 0x239a0ccc19901b6) (w 0xd5c469438f829e 0x2f430a88f10332 0x8241ec869a8333 0x38a41c7439b801e))) (q (q (w 0xe7e1c588e4871f 0xe3e0cc8149071d 0x11441eb8dbd0aa9 0x1bf42d7858f056e) (w 0x2b5c36b852b0a8e 0xd6c1cf847709c2 0x185406d8149071e 0x171c1888199017a)) (q (w 0x8e411742b78dc2 0xe7c23b84dd001e 0x184c06d8149071e 0x171c1888199017a) (w 0x309a117c2b70dc2 0xd541ec87230cae 0x14ac36683110bfe 0xe7c117858f0dc2)))))) (q (q (q (q (q (w 0x36c0a48199071e 0x8e41cd43c5817a 0x36c1e2839b8c22 0x1b842e383110332) (w 0x2cac1cd43c5856e 0xe7c11783c50a8e 0x36c0a4838f06b6 0xc440cc80bd0c2a)) (q (w 0x2f615b86e10b8e 0x242a06dc3c90bc5 0x22a20a4c8ff01a2 0x171c1e480db19de) (w 0x11bc64b40db8c2a 0x9b4380419988e2 0x15244f3422f95c2 0x1cac14f86890906))) (q (q (w 0x31c423083f50e5a 0xade1d889cf0de2 0x10b21c7c1e30955 0x1cfc66d439b8cb6) (w 0x1f3c23089e4878b 0x152437889cf0e1a 0x24cc24186f10e1e 0x5541fb43d79312)) (q (w 0x10b65c884f087bf 0x11c67158be71491 0xecc1fa82770e19 0x155630b8c608957) (w 0x2e228fc5910a3d 0x75454040b98b2a 0x16be0e88de68abb 0x2c7a2f4c735169d)))) (q (q (q (w 0x184c06e45ff8e6a 0x196626f8a3e81bb 0x2c9234dc73510a9 0x70c5834719886a) (w 0x19d639d86748ebf 0xb9205dc5c70175 0x3ac79f42e583b6 0xf860a983e08f63)) (q (w 0xa1a01ac0350eed 0x1e5416742878922 0x1dde37189b0859f 0x34ec1cc828b0321) (w 0x345c70d83988517 0x1f3e31787a08f2b 0x1ab430482a706d9 0x1ab62c68e9e854f))) (q (q (w 0x1b02406c3a713a5 0x2f445647ef8fde 0x27ea420c8c11073 0x21561da89d104f6) (w 0x1f5c40f86f10add 0x207e2b4870e8adf 0x229e48280d111f1 0x64245dc58115a1)) (q (w 0x224446a492b87b2 0x3a4ccc8e11123 0xe341a149b18282 0x114421c80dc871b) (w 0x37636c85c715ee 0x1c924e9c1ed13f5 0x198415349e58e72 0x171c36f82090406))))) (q (q (q (q (w 0xa9e30987a1192a 0x143a330c61f19d1 0x1e860938ca716f6 0x1e424f3c36f11a5) (w 0xfe23c8ce2f0606 0x4a44a380ed172e 0x1a4079815e928f 0x225c71d8dd8942b)) (q (w 0x28fe00288f111a6 0x1a2a524c5910b71 0x12fc4094a559736 0x34403888fa9027) (w 0x29be44a868e94b7 0x2602540cca50c05 0x34da23dc47b08f2 0x280c3914a9782a2))) (q (q (w 0x1f963f28448959f 0x32e256bc58d0b71 0x10fc1594ae78436 0x1b1c30a8c3e95ef) (w 0x243ed4b078da2 0x171c1598c3f0896 0x2c7e7968392961b 0x2e8a592c43f187d)) (q (w 0xfb25a7c1270b02 0x7fc1cc4b7b83d6 0x1e5464b85e51986 0x136c4b947958b8e) (w 0x2e465428f2a92e7 0x380442682d51c55 0x14aa426c1231692 0x44007843b07a2)))) (q (q (q (w 0x8442bc8663109a 0x370c3bc808d0eda 0x2ea45ba8b7f0722 0x47449286df04ea) (w 0x32bc0918b91117a 0x2f9c5d48b1b121a 0xf461c181b707f2 0x1bec598813f08a1)) (q (w 0x38ac342874d0e42 0x1ef43ec885308a6 0x1db410882270f6a 0x2dd41c88dc3011a) (w 0xfbc372859b07a2 0x9d45a88383074e 0x2f9c65781231722 0x6dc58d8ba907f2))) (q (q (w 0x15ac385413f8bda 0x1db4238878b0ee6 0x11c637889890756 0x2d445f385ed027e) (w 0x2c6c0db83f904ea 0x2d445f38470827f 0x66c437447184ea 0x38ac22882d9086e)) (q (w 0x3c3ec885308a6 0x89c00887b50f7a 0x2343b682111c02 0x2dd45be83911b86) (w 0x22845bf847107a2 0x2d441c18907116e 0x48c5c8811d04ea 0x2ea41fc8be7195e))))))) (q (q (q (q (q (q (w 0x4fe09f81b71636 0x1344224878d0569 0x30ea0cdc6bf099e 0x1f5c59a42c98592) (w 0x11c6514834287a3 0x27823dec41b0a05 0xeac2cc866b13de 0xfd43ce872b1266)) (q (w 0x16fa3ebc6f11d62 0x1c9c3ca47d9838e 0x1c0c0e38bbf040a 0x1e562e385330c46) (w 0x5aa426c0ed0f8d 0x1d2c66d4853925e 0x11243218e6e9143 0x24454f4847908e))) (q (q (w 0x1e60848078916f 0x15ac2d284590e15 0x211e3e488468b4b 0x86c4058a07068d) (w 0xe0403e8b8e917b 0xd1a03ec13d177e 0x363c729492f824e 0x281e23e85f493c3)) (q (w 0x1caa514c45b1499 0x23ca526c21b1772 0x47c6324a9f80e2 0x2c463298b109637) (w 0x32421e8c01f07a1 0xe52598c5c70c26 0x312259ac6f90612 0x2940e181ab030a)))) (q (q (q (w 0x16d639c85b4971f 0x2e461e082e50bf5 0x70c0c28c870781 0x2e8e68380c69737) (w 0x193e25e864f08e5 0x319a5dccc67001d 0xc2c5fe4bfb8282 0x307e1e588ac97fb)) (q (w 0x2fc2612c08b112d 0x15a42764bf180d6 0x310607a8da09877 0x9dc2238dc317e1) (w 0x375c73289d30496 0x368a125c21b03da 0xff44b583e70c9a 0xff62c08dda84ef))) (q (q (w 0x287c47280f51ae5 0x30ac43283fd11ce 0xd8c46088970e82 0xff44734bf18c3e) (w 0x86c62088e5143e 0xe9c13b8bf087fb 0x92c475861f07fa 0x1d041f788ed0436)) (q (w 0x376447783631182 0x33e44734277912e 0x7b452c88e5143e 0xff63728ebd0e82) (w 0xff44758b2f1941 0xd8c46086f104ee 0xde444b8dd911de 0x16430f867484ef))))) (q (q (q (q (w 0xff644b8e3b11ca 0x23aa33ac3d31b75 0x3d433a8b2f9c2e 0xc0c3a08a1f11ca) (w 0xde41fe88e7112e 0xd8c460827711e6 0x23aa13bcdd911de 0x186430f88ed0496)) (q (w 0xde444b827707fb 0x37641f783631182 0x9de1bd887f11de 0x23944738379147d) (w 0x19d61f785390a66 0x44c6c9858d0d41 0x1b1c476824b11d6 0x28fc4728d491162))) (q (q (w 0xde444b83fd0e82 0x9dc43f88e90cea 0xfbc6ec88ef06f6 0x92c57788e68497) (w 0x23bc43f87410cea 0x3b9413b88e906f6 0x16342af424b838a 0xff65428b4884ef)) (q (w 0x23f22afcbe70549 0x2f5233ac07101a2 0x117462f4a3f875a 0x1c244ed850295df) (w 0x842e88c5e8e13 0x276e4c68a6909e2 0x24a25eac21f1401 0x28a462f4bf18cea)))) (q (q (q (w 0x1d5c2788e1703d6 0x1afc35b8d670e16 0x393a3abcc3b0ad2 0xdc41ee4c43860e) (w 0x102c15d83c098a7 0x1b4c30882f300ae 0x52c0f9823907ba 0x1b841f28aad001e)) (q (w 0x30ac4068c7487bb 0x192c3144c5f8e8a 0x314a314c6b10d5e 0x52c31482f30802) (w 0x317c1ee8aad001e 0x16ec2bc89810cc6 0x1d141af83e503a6 0x12e4225812d11e6))) (q (q (w 0x654406847287bb 0x16ec20d8117012e 0x12e409688f30e8a 0x74c12588ef07ba) (w 0x1404018818887bb 0x52c1f0800f01d2 0x2ab40bc81a9023a 0xd7c2c685bb097e)) (q (w 0x100626d887f0e8a 0x100422884b30249 0xf740ef83e50e8a 0x16ea092c36111de) (w 0x1447384b30b1e 0x23bc3a2812511ca 0x4744eb852a87bb 0x137c08884bf07c2)))))) (q (q (q (q (q (w 0x21fc3a28de108a2 0xf741f2859103be 0xd7c1ab88ad01ea 0x239c37188ef03be) (w 0x494472887f000a 0xf4c615411186c2 0x8cc051884a824b 0x8cc05082ba86af)) (q (w 0x190c1828b648143 0x1e2a1eec9d10656 0x1bc41ee83ad0eda 0x160c339898087bb) (w 0x24cc04f8b008803 0x225a239c86503b6 0x11cc6b9862986be 0xf9467c88e702a2))) (q (q (w 0x23a447783c311e6 0x11ce1b0887f0222 0xed44e8827b065d 0x21946b988968ce7) (w 0x3a17cc2fd05f2 0x35cc4328d13155a 0x23941d3835f112e 0x23cc0e284730ad2)) (q (w 0x23a41b0887f0786 0x27d2239c8ef0222 0xf7633983dd0802 0xcbc1ee81ed0c51) (w 0x158c2b5847313a2 0x23a447783c311e6 0x2a5447543dd8222 0x11c556800f14ae)))) (q (q (q (w 0x194094816111ce 0x2f8c22483ed0076 0x2dc6024401912e 0x23c1e08c49174e) (w 0x65205bc2fd1a26 0x6b41e081771696 0x52c04f80a1034a 0xbf433180b7001e)) (q (w 0x167c4328981155a 0xd7c0e28401036a 0xf7407480f101d6 0x15a42b188e50de2) (w 0xf0c47983e50ad6 0x21fc08888e911de 0x2444b040a186c2 0xa6467c826f1706))) (q (q (w 0x1c3c1d683b50f8e 0x6440c581770de2 0xcf460c875b038a 0x2be205bc03b112e) (w 0x71417382f30782 0x2bc0a781ac832b 0x140c22885450b2e 0xc404b817704de)) (q (w 0x6440c582af012a 0x2dc0078c19012b 0x3d407588e5155a 0x23cc474887f07ca) (w 0x114204bc1c50786 0x244049826f06ae 0x35cc04a8865001e 0x5e40ba875711ca))))) (q (q (q (q (w 0x30640c8818b02ee 0xf940e28195012e 0x92c47783c311e6 0xd8443f811111d2) (w 0x151204ac8970142 0x244049875f1872 0x35cc20688650a06 0x52c3ab802311ca)) (q (w 0x2240bc8175001e 0x71460c81910316 0x44078806903d6 0x23bc1e188f3012a) (w 0x21fc08888e90496 0x8e44b80a106c2 0x6b40c085791745 0x3c04f814b034a))) (q (q (w 0x35cc556811710ca 0x7143ab88e505f2 0xf0c47983e501d2 0x21fc08888e911de) (w 0x8c44b80a106c2 0x5ba011c64506be 0x37e45d540898c5e 0x25e52d8906812b)) (q (w 0x39ca050c8ab1205 0x1d0434040af8ad6 0x179420c865e816f 0x60630a85c71152) (w 0xcd40c842e78416 0x197c23688a90672 0x2cec63342f39a2e 0x9a456142f98876)))) (q (q (q (w 0x288435842fd8d02 0xd7e01b89fc86af 0x2b0a1abc5b306ad 0x197c21185e50412) (w 0x8dc21f844b13e6 0xdb4304860704d2 0x70c145436d8b8e 0x2dc35986808783)) (q (w 0x9a4211844b08ce 0x178c1418ac3006e 0xf761d48df2816f 0x100634e839307ed) (w 0x22b4239c1b71399 0x1bc46384545817a 0x1abe6bf8dfc8b67 0x185464986631afd))) (q (q (w 0x151443f46b18b8e 0x1b9435889ad11e6 0x11fc27e454591e6 0x1492358c4db08ff) (w 0xc642708cab13aa 0x239c1d28ad91456 0x2b0c01b826b1afe 0x336c34c85e30bca)) (q (w 0x1b64479854506ce 0x171c6498663017a 0x171c7a945258c2a 0x1b64554800f0c2a) (w 0x166c45045458b8e 0x1aba3a0c52507de 0x171c649866309ca 0x166c78687410c2a)))))))) (q (q (q (q (q (q (w 0x2aa2357c8f30e82 0x9a42e386d90ae2 0x1d5e05e82e704d6 0x9a43ab8ddf001d) (w 0x1abc0a9854105ce 0x324c2cd80bd06ce 0x1d0429286150b8e 0x1abe32f8ac285cf)) (q (w 0xc642bb89790fb5 0x14bc1d28ad9001e 0x18542e38c9305ce 0x23f2173c7410a4a) (w 0x288a2bbc9291cd2 0x15dc3bf88f3036e 0x350415c80c510fe 0x324c29b852f0d02))) (q (q (w 0x112c14a81990e82 0x14942e386150b36 0x107445482050052 0x2bdc05e88ad05ce) (w 0x18542e386d90896 0x66617380090a4a 0x18542e38d7b1925 0x15de24784c08573)) (q (w 0x324c2bb82b90189 0xae62cd86150b8e 0x23cc47285690501 0x27e451585e50c5e) (w 0x2f4456819913e6 0x2c29286150b8e 0x1a4a0ccc2e70012 0xa0615c877f14fe)))) (q (q (q (w 0x18bc69d8029162e 0x324c3318c971152 0xd9c05e8a3907de 0xae62e386150332) (w 0x290c31782ff0501 0x28ac01580310bca 0x14ac51c84e10572 0x8d41a9844b0932)) (q (w 0x198c36c860d0566 0xd9c0cc83ef1926 0x18542e383a5017a 0x2b0c32a8c308503) (w 0xa0421a8ae104d2 0x66430a85c71926 0x13d447380bd06ce 0x2caa140c0bd0332))) (q (q (w 0xa0447742b986a6 0xa0646083691182 0x1c5c5548f53001d 0x1c6434082691586) (w 0x14bc50f83a509b2 0x171c30a80bd06ce 0x13d447342e78db2 0xb9c05e819905ff)) (q (w 0x171c649828106d2 0xa0646081990c2a 0xa0439983670991 0x32aa0ccc8c10332) (w 0xe94515831909c2 0x234a140c6150b8e 0x66646083630332 0x82c225800915ed))))) (q (q (q (q (w 0x325c45489f3051e 0xb9e30a85c70db2 0x3b521a9c53311d1 0x149646988e50762) (w 0x27422bbc8ad11e6 0x23cc2bb887d13b2 0x794147820b09fe 0xda464b862f1152)) (q (w 0x12b22bbc363017a 0x23a4349c7350a66 0x10d464b865508a2 0x3d479445778aee) (w 0x236444288f710d6 0x31415c8533113a 0x2c5c1598c4f0936 0x15dc3068607046a))) (q (q (w 0xa3c10584ff0052 0x1b6464b88a91a76 0xd8c05e88ad0b8e 0x1d2a062c61506d2) (w 0x114215cc47716aa 0x355c380449b883a 0x11b436b8ac304d6 0x126c007842309c2)) (q (w 0x336c1a582b90792 0x31405e8363074a 0x181c21a8609029e 0xd4c2e386150db2) (w 0x9a4570850a8573 0x171c2f28ac30502 0x114227fc0bd0c2a 0x2cac27f846d15f6)))) (q (q (q (w 0x3140a782b906a6 0x31646081990db2 0x1b5c271800b0fb5 0xd2c22782b98a8a) (w 0x2ec3408571193e 0x1abc134826b15c2 0x18542e386d90e6a 0x1d2a27fccdb017a)) (q (w 0x13fa2bbc90309ea 0x15143ed44ff88da 0x1a042b88c9f0896 0xdc134826b15c2) (w 0x1cd427f85e51586 0xda466d85c70aee 0x13fe05e83630c2a 0x261a2a2c6b918e1))) (q (q (w 0x2f4173457781ea 0x13d439a89028e33 0x9ac38082b88e83 0x10fc225844f0d5e) (w 0x182430382390696 0x336c3a0871909fe 0x18542e386d906d2 0xd2c36b42b9817a)) (q (w 0x2c13584e30e02 0x112c22784230d5e 0x2f429c8e5505ce 0x185430482390c0e) (w 0x32aa21fc5c70db2 0x113c27986af146e 0x1b6455882e70896 0xd2c2a086150b8e)))))) (q (q (q (q (q (w 0xd8c15c843f0e96 0x182411c8607017a 0x10fe2e386d90c2a 0x15c4271834b1955) (w 0x1abc3ed826b0016 0xacc11a844b089e 0x18542e386d90c1a 0x1aba005c539017a)) (q (w 0x2b841348ac308da 0x18542e382e70016 0x11b4173400b817a 0x2b841348ac30d5e) (w 0x1b5a173c6150b8e 0x15dc2b888f709e6 0x27cc357840d04d6 0xacc11a834b0896))) (q (q (w 0x2c44282e70c1a 0x18542e386d9087e 0x31405e88ad0572 0x31447388c10332) (w 0x240a005c8c106d2 0xbfa11ac8e501a2 0x2f4062800b06d2 0x1ccc264400b9182)) (q (w 0x19dc1e084c2818b 0xa0c35585e51db6 0x8e455142838b8e 0x9bc6a383170742) (w 0x1bac14142b997d2 0x107c64d82b90c9a 0x1b6420c84f909e6 0xd8c30a80c50b8e)))) (q (q (q (w 0x31c2141c539017a 0xa0c64b82b98c5e 0x22b429c88d90de2 0x3144798363017a) (w 0x22b42d988d88507 0xb9c0e3839885cf 0x18bc3268d3b0066 0x2f464b88a91166)) (q (w 0x31447985c706c6 0x17941af8eda85cf 0x71c05e83988697 0x192c7258cc3018a) (w 0x2f439f834b0c9a 0xb9c47485c70c2a 0x3112141c3630506 0xdc1408ad913aa))) (q (q (w 0x9ac32685e30bca 0x270a135c5c70c2a 0x2b0c137864b062e 0x2f436c831b04d6) (w 0x3142e3861517d2 0xae4561426b8506 0x2f445688d90b8e 0x10e435884508503)) (q (w 0x106468a800f193e 0x79401b857711ee 0x19342f185e5081a 0x9ac48186f10502) (w 0x23641d885c7110a 0x18541b480c511e6 0x22c405e88ad06c6 0x664460800b0506))))) (q (q (q (q (w 0x3a005c8c106ce 0x24b205ecd1304b6 0x3a438440c5987a 0x6660f68adb1062) (w 0x21f2135c4bb0b7d 0x225a140c36906c6 0x358444b4283995a 0xb9e1d987c88573)) (q (w 0x23aa18bc5450655 0x2c6b08f410506 0xd2e1ae88ac8507 0x1e3a141c8c10506) (w 0x3d4472435f8e6a 0xd7e456835f0733 0xd7c48285330a0d 0x225c1b484f50e6a))) (q (q (w 0xda46b0800b10fe 0xd7414188f31182 0x1214473435f9182 0xa0c479835f00b2) (w 0xa0e4778d610016 0x34546588ad91771 0x23aa1afc52f09b2 0x22b417f88f3195a)) (q (w 0xd8c1b488ef11a6 0x225c00588c106ba 0x30442e243a19ac2 0x2574032875b0eaa) (w 0x6dc4e288e5180e 0x20c470b8633060e 0x23bc460835d115a 0x225c00588eb1e4e)))) (q (w 0xd7445683991ac2 0xd7c7938f411182 0x22b21afc8c10742 0x2c47543998116) (w 0x743 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8120885333),(3,220453289377796),(5,136904701681718),(9,2398324451753150586902),(12,2951623180726640427013),(17,106115153993840),(22,103364831690885),(26,7969880749585170899077),(28,7231862348606625349765),(44,1139536064345866327),(49,144128933447737351),(56,139102516093015),(59,10268639296),(60,7969714099905612619909),(62,41210753655661502965818725605584404633),(66,92369178460297),(67,131956429430928),(68,15905824860),(69,8412530502476195242009),(70,901179),(74,307038449662306733038871625760),(75,1139537163924217958),(77,140754468642868),(80,1139533865389334624),(87,37783027504065619404734508),(88,68010157747887788702957702),(89,1157564208629350464),(91,338960952926851923830588802865144435900581),(92,136903896260761),(93,9187559539626887987366),(94,959370085461532806),(97,508963386433019926),(98,34155733500347324243025952),(103,508960089911697440),(104,16979255381),(105,155037179535383),(106,9335092931777203462169),(108,71637304308265030409142420),(109,41376907172466382389112919395623305348),(110,75264524642111616764641415),(111,69823915677937673894011027),(113,1121523314164293729),(115,7748474768760792842387),(118,1824004580007124998),(125,168794012184966480344120688314136335106054),(126,1085494518219399313),(136,1013416031312355440),(137,1121520017173315777),(146,9445872508949119877265),(148,391835709717291015),(149,77682819084269485421142197),(150,139103321989303),(153,1842001386330562566),(154,100615582834820),(156,14295408692),(157,1044961022799651021),(159,36573769616018470957547545),(164,1139547059529613432),(172,1764713253186938012756388855562244),(179,77380587521267341637157024),(182,125358352932996),(183,8389492828),(185,4990064567963310287404147288637573),(191,414377898989232148),(192,623997044287580282018168406180),(202,132504104607892),(203,7674638251220450508936),(204,534854476883351220476549963817),(205,25995041442048713005916184),(206,14610384306913283522592),(209,76473745654668521815842913),(221,16643711061),(222,122105234316143551899140102),(235,508929300297359377),(249,1040435979809603719),(254,633901773527669425848832401601),(263,32989308690452),(266,1044962112981884953),(267,74357830281905344559308966),(270,1139543211977072800),(274,12684894273),(276,727939572700668332718904606729),(279,9298289548613520146631),(282,1139533865390080096),(290,8560329635047307403289),(293,16711688304),(296,76473745654672370307825840),(297,12685058222),(298,6107619350),(300,98961885421593),(301,117110606135443),(302,292763115857379348),(304,17531453724441157293981700),(307,220455974060076),(309,9445746394416463216785),(315,137454054760658),(318,9445872499604612448308),(320,136901479104536),(321,1121528264114577462),(322,1153045214095081632),(323,63174011882691587900489888),(324,100062068400153),(325,76169410996186245452005524),(328,9445800442560935207072),(329,70126147164347284642439316),(330,72544109497576526230200526),(336,30239925592079),(339,4888650045273899197649841059971253),(340,67102467358088673363148942),(343,120409141018772),(345,74357793388417197140459718),(346,10256777044790389964818),(347,68726322372661),(348,16710549544),(352,508963388110798895),(356,562985690569449504),(357,62129319927895),(358,563000534983155748),(359,277325772619590373231521382449),(366,33852062992223840661471248),(370,106114751537292),(371,15089999637986056552494),(372,8302007724501015724182),(373,106115355779241),(375,11342651444),(376,869292044929081486),(377,5111783786804079040237716049854624),(380,40878466961410820707946165641032302727),(382,4868370111550362991480637937320104),(383,1139537713680515224),(390,9445872500154771120212),(391,13429734148748914237484),(395,4612172442925298786324),(397,1085494519158989007),(400,982941922646356913473246666773),(402,495452588557656105),(415,508966136890007593),(420,292764215905984532),(421,16711606324),(425,136903762042976),(427,348490022376561416814560754607145165963425),(431,1121528264113528886),(437,495452590638030895),(438,343045504485543991795495103969040855908520),(440,135802438254779),(449,53332152868889),(453,16980295765),(454,33539064520726),(455,77379554463065167384551569),(457,1819489987679658030),(459,279804977871408416812245041188),(460,8412152194057900466201),(461,1153060606586658989),(462,1139547611097522392),(463,16980295892),(464,136904700624950),(465,563017031214342189),(466,8560329705974398378119),(476,53332421550148),(478,9335083925129450070164),(479,563003834994483255),(481,16980517057),(482,9187564043226515775704),(484,1031444175731146949),(486,74356280566225577106915463),(487,247720521641435143),(488,3320792278522472734741),(491,563011532918104124),(494,382841706414252057),(495,292766962805825557),(496,756683903913345044),(497,8523409190731657134287),(500,609133602681357525397862727783),(502,224851335888900),(505,77380587539281740146843854),(510,14646962521644095184919),(512,1819489987142688800),(513,9335079445721628975297),(516,76473782543651417588236436),(520,436896998315450393),(522,9445872508951669956775),(534,27808430148951558582378502),(546,1567320846489067604),(547,30240126918697),(548,224306412503116),(555,1139534415212847257),(559,140754468774062),(561,70126147164364877029589126),(568,47833453879318),(569,563003284097769497),(571,9335160511064878801074),(573,8389271631),(575,7969952822015904096292),(576,238713322386694149),(578,76473745650163272652611797),(579,4058707082415199346758),(580,123709488275604),(587,15436669071),(589,1031444175261311109),(597,68727664549933),(598,1153045214363582679),(599,101553901355201108105232400),(611,1071984270166769830),(619,14351972260597132320786),(622,76473007717344430653874309),(629,77380587521267341636927549),(643,140752589619415),(644,51682885181459),(645,1130522268155822230),(646,7584071759),(650,213856219611140),(651,1153060605781205159),(653,23112737947774411899109361344386833404154432815272),(654,33854018585804027250196524),(655,123709488275639),(657,37480832969673354212917292),(658,7822284247104338821145),(659,9076770979996205965462),(660,3285287),(680,56631627382820),(681,9076843046387410321530),(682,1040457422299537541),(683,1085494519158907076),(684,12953395252),(685,9076816015442857910427),(686,103364361855109),(687,495426198734946318),(695,2535581003922877761965156278419502),(698,7584096335),(701,8388993063),(703,391859901523484697),(716,37782437136186119910039598),(722,563017030140936269),(723,8707894651364148945029),(727,1013423728363749521),(728,51682885427219),(730,9335137992517187469520),(734,30528771529027800646492180),(738,14905478169996619653173),(742,4501496501875354517541),(743,3726688205987186515988),(746,139099899068561),(747,138004280434854),(748,486444289657118765),(751,139102583955577),(756,9335174023513430990996),(765,6494042131851214160008),(766,136903762026592),(767,9335174023513430991036),(769,3542202753600629358668),(770,14362288213),(773,563003285440143392),(775,454893802491289620),(788,12953509928),(797,76473708756679523212722364),(800,8560320698774942294165),(802,12953509940),(807,9335137981520325779596),(809,22542538678277),(812,9076811514592278274183),(814,70126147164344535259332741),(816,1121528813736173783),(819,1121527164602982598),(820,62126769430560),(825,68723033874452),(826,1139542655241158743),(835,53332421550112),(837,68727060865116),(838,4575283472122811891761),(841,1139547610023682263),(845,9335174029560744943764),(846,35737282355232),(847,9445872493553204494360),(848,8449590689239293116622),(851,1139543212379906212),(854,140752589643984),(866,3099161103420054618116),(883,562979093835259945),(889,79169199546393),(890,508966138433347621),(895,9076816018191838306482),(898,140754468692161),(899,1139514621787897910),(904,68726725247036),(905,67077793480751),(906,9445872504003733766317),(910,138003206561942),(911,9445872508951535780027),(915,8560320698774942154901),(919,27808430148951556166459412),(935,13826097307),(936,391843407506776071),(937,216055242866692),(938,218254266122244),(940,213858904293420),(941,222652312633348),(942,3318039),(943,999899734134145169),(944,37480832969669508069965873),(945,12483657775),(947,3318025),(948,3350793),(949,3800484196624749502471),(950,8188076111),(951,119860794851527),(952,9445872479806692130864),(953,37783101318059662709833774),(955,534855083744675554286755438690),(956,770107),(957,3252501),(958,1139506374780387476),(960,139100905013300),(961,12684107808),(963,3252503),(964,9482765964655509372982),(965,3320765255823988736044),(966,3350807),(967,9445872431973909471252),(968,761156171486126105),(970,2776769486675410289274924821656924296226087037),(971,441397847553171511),(972,3350811),(974,8188207151),(975,8187666471),(976,252566972055261711015891640326),(977,1842018978516606982),(978,3350817),(980,77380587557302186171629781),(981,3252517),(982,123709488275637),(983,68727060570172),(984,29139474259987),(985,1130504123529347222),(987,3252519),(988,68727060570165),(990,972894631258914949),(991,216057927548972),(992,14646976032994075500562),(993,217707194990636),(994,26391030702085),(995,222105241501740),(996,224854020571180),(998,454899300049461268),(999,1085494519158833261),(1001,56631425687559),(1002,79169199677481),(1003,4612194973019741364272),(1004,140752589619408),(1005,623994323909329235074583462020),(1010,174278633439308),(1011,463918594066161686),(1012,454910295165779973),(1013,3219781),(1014,3252549),(1015,302088200883787143912926838834),(1016,83568588398613),(1017,37936372719621),(1018,62129655259183),(1020,3252551),(1021,3318087),(1023,222657145061452),(1024,14942268070955837972498),(1025,217709342736460),(1026,14647120165776485146642),(1027,14757823148216879308818),(1028,15052948535398095282194),(1029,56629546901545),(1031,1837521980522930254),(1032,3318097),(1033,72846082454832482526281868),(1034,9335137992517187395744),(1035,224307217989731),(1036,216060880781411),(1037,222108194734179),(1038,563009333827764284),(1039,563017030140862524),(1040,1826926),(1041,1139533863711408192),(1042,3542202755249963958348),(1043,3318109),(1047,3318111),(1048,486444288650321940),(1050,8191178623127905370262),(1051,1080943082923106385),(1052,127008962437172),(1053,18135842856281025699545094),(1054,7674566190327542120583),(1056,127008961380404),(1057,67074571862063),(1059,2535578529251540516355800075452460),(1060,131406270963909),(1062,25691813696313194063241222),(1063,9445872495206566756540),(1065,65287897906426778783727761),(1066,68723168157741),(1067,32946549349750620708782124),(1068,250093509938992619872183500836),(1071,508963389050380329),(1084,1139528367697477686),(1096,963886881375723584),(1097,53332153065504),(1098,37480722248663321169739820),(1106,508967237811183693),(1107,1139536064413335652),(1108,1121523316177797284),(1111,68916667739741308687400985),(1112,1121528813870391512),(1114,25994783133577488414113798),(1115,8892267487368991350926),(1116,4021822604766240997454),(1117,549501283859177559),(1118,8191327264450965594153),(1165,25995041315934176054255622),(1166,7969952762092520382505),(1173,1139510222265680012),(1174,1819516376227160096),(1175,47832447107097),(1176,382835107532316694),(1177,1024094),(1178,16711589912),(1179,563009333223923780),(1180,770131),(1181,50583239294995),(1182,382838957232504857),(1183,382838957366747161),(1184,923346238124015764),(1185,26297235877334292564590596),(1186,50583239565331),(1187,215427258907660947302360809497),(1188,8188207207),(1189,126457864577158),(1190,7382425622),(1191,12027772588649064611918),(1192,15101321420),(1193,563009333559468052),(1194,14295408774),(1195,8560320698775009263749),(1196,77380587629365827322159252),(1197,3691421718),(1199,936832844864536709),(1201,10268893316),(1202,8744711522236567945300),(1203,140754468921580),(1204,99510097608728),(1205,12953575596),(1206,623997044287584786718045962432),(1207,119305065365528),(1208,140754468872366),(1209,1013430326977274009),(1210,1116981226327769152),(1211,5192923325414011220623765154537621),(1213,119307280056404),(1214,119307280056406),(1215,3136216737647807332357),(1216,8389509214),(1217,1002760449472315026431040233493),(1218,9445872508951536099516),(1220,1024110),(1221,25993934493259411985842180),(1222,30240126828564),(1223,633900564528076347923328843936),(1224,117108257234996),(1225,84122639433780),(1226,9150274193224595308596),(1227,1153060609002873020),(1228,1117010369560707136),(1229,1153060609606557877),(1230,8523368657785120546951),(1231,62126769307665),(1232,140754468946101),(1233,139105066664108),(1234,972861642084778119),(1235,7584145502),(1236,1153060609002676412),(1237,136903761535062),(1238,119307280253014),(1239,9297843613625530097688),(1240,968358042658816132),(1241,1040432131183337622),(1242,123709488152729),(1243,770139),(1244,770099),(1245,10268876934),(1246,46733808001044),(1247,175654130839355399),(1248,76171182140318101141430394),(1250,454896551270359060),(1251,32989040254996),(1252,117108257235078),(1253,62126769381408),(1254,68723839246368),(1255,8389361724),(1256,8389492796),(1257,454896551404675113),(1261,2535578526833688868107797263646740),(1262,968380035039117478),(1263,999917327058567313),(1264,9445872493556158439572),(1265,136904097587413),(1266,1139543212715417788),(1267,16711589952),(1268,70126147164355522254413862),(1269,6308683814),(1270,463924093772029993),(1271,37782363340203724858834988),(1272,53332488675360),(1274,33853944789827131569438764),(1275,508960090381033489),(1277,32989040255012),(1279,9335097462319832735908),(1280,3691421734),(1281,16980091054),(1282,463926291520200745),(1283,495452590437032015),(1284,12147925126),(1285,279807698139006029709242441760),(1286,414377896640176147),(1287,9298267022916855414939),(1288,454892702644117542),(1289,54431530385428),(1290,382828509992763397),(1291,4612194980714175078420),(1292,463926291654434857),(1293,1121520016569286852),(1294,1121513419298078873),(1295,1153058409375523029),(1298,436896997308817433),(1299,12953575613),(1300,68727664648261),(1301,108312969494662),(1302,508960090515308561),(1303,563017031214440493),(1304,727939572700690847966047551493),(1305,9445602263833211363488),(1306,508960088569225241),(1309,123709353918617),(1310,131956697178221),(1311,68725651234869),(1312,563003284902903825),(1313,9335097462319832473764),(1314,436871705521209361),(1315,68725651431484),(1316,1153045214162247840),(1317,16711491636),(1318,60480052191273),(1319,127005875298344),(1320,127004800630824),(1321,81919790981188),(1322,37783101282028116039286825),(1323,1031442526463230085),(1324,382836208453320729),(1326,125350030385157),(1327,141303956250688),(1328,563017031214735452),(1329,414377898519330841),(1330,846767450393575557),(1331,4612100396326712680473),(1332,563009333223923732),(1333,68725651152941),(1334,563000536661000252),(1335,2515298598550835377058386100469804),(1336,9445872479811256221844),(1337,4169419059958408093734),(1338,382843355278901268),(1339,382835108740366361),(1340,8707709976289488437393),(1341,1475820599486753849348),(1342,1139543212782469326),(1343,79172421296209),(1344,29017724939481407440912404),(1345,1153060604975890604),(1346,247727118711201797),(1347,4169464113549619372064),(1348,1153060606653857985),(1349,136903762026582),(1350,136903760986196),(1351,30240126844950),(1352,14362091615),(1353,118761551708181),(1355,7932955736241568268423),(1356,9076838540037728886919),(1357,7674638263316085088398),(1358,563000534983155732),(1359,117106310848599),(1360,125908578640005),(1362,963862685744357416),(1363,68725651284021),(1365,945856537129287827),(1366,14295687315),(1367,68727060684848),(1369,130300517253180),(1370,594278926303732231058777817224),(1371,999917328870719671),(1372,16711360564),(1373,67625669918740),(1374,8560320698774472663204),(1375,1130528865292820684),(1376,118761551339653),(1378,8302007728900203405472),(1379,9445818456959444779215),(1380,77380587534777040806256789),(1381,69823731201487537983512728),(1382,7637744768020833730696),(1383,139105000063150),(1384,67077793439838),(1385,1121523316177813670),(1386,9076811514592278274246),(1387,1153045214363582624),(1388,118209782145156),(1390,79167588868105),(1391,9445818456959042035872),(1392,131957435981998),(1393,4095641104608263618604),(1394,11342110805),(1395,62129319632937),(1396,62129320009798),(1397,62129655570480),(1398,7584145478),(1399,4132561619850535206916),(1400,9445746396066469306528),(1401,563017031214735420),(1402,8781474434586324025489),(1405,1108005919353659542),(1406,563012080190791721),(1407,9076843046387410083975),(1409,77380587521266241387331744),(1410,8892371100950437871782),(1411,616563963479761275878819299462),(1412,60480052568102),(1413,1080943079768596521),(1414,41875671934268693385341596796362080424),(1415,56631627399206),(1416,25389360857959355314749446),(1417,139104060145787),(1418,1135044003616849944),(1420,131951059410985),(1421,2089231806845254059076751081005060),(1422,563012082606768179),(1423,1000289707623526445796582400041),(1424,37783101318059662709923844),(1425,1130533264211607716),(1426,4990047236500344315688310736748678),(1427,102266125279367),(1428,454896551270432809),(1429,1076479072627450006),(1430,4612194980714644938793),(1431,1026849855454388244),(1432,1085494519158710445),(1433,563017030409134125),(1434,32989308706842),(1435,14429642884),(1436,508942496047636512),(1438,3136320334185749331972),(1439,68727060865084),(1440,8560329707622524969126),(1441,382843355748802580),(1442,1153060605445677230),(1443,31131979875570177766735876),(1444,1787959290313760772),(1446,508963389520142377),(1447,3800466176180469702681),(1448,794715),(1449,1837530776884428881),(1450,9076811514592278274198),(1451,15053052131384536842321),(1452,139104060145843),(1453,56631627014151),(1454,9187564039927511056591),(1455,9298185950420471021628),(1456,118761551470739),(1457,2361457992901419450412),(1459,119860458823823),(1460,1126006022332702901),(1461,37480832969660160073408558),(1462,118211795779732),(1463,5132024103121443089840328007811207),(1464,76473450268042321884119185),(1465,12953264180),(1466,4575067281746565644332),(1467,47833453879321),(1468,972895730905170070),(1469,15089675365617135403014),(1470,16980336855),(1471,14429888659),(1472,29140346839060),(1473,3173083187703512612868),(1474,1826938),(1475,68723839295520),(1476,77380587588826834210062489),(1477,247725469510869013),(1478,1031443076219510932),(1479,72845971923003323599675537),(1480,7121294480752122101896),(1481,37480722248671019093557292),(1482,490942942623146004),(1483,1819489987478298665),(1484,15089819488501457166344),(1485,7121299000295003660429),(1486,9076820523440733208726),(1487,118207768879236),(1488,15053052124237241425952),(1490,53330676416537),(1491,120407261872268),(1492,3691192339),(1494,4575220423377497473100),(1495,8892253977669620867212),(1496,4612194980717128228900),(1497,118761551708341),(1498,972894631594729605),(1499,14967038156),(1501,77380587593332631518183569),(1502,68726255427661),(1503,1040453574210543748),(1504,9335174022963004088513),(1505,8412674679793524318368),(1506,16711491608),(1507,139104932864215),(1508,118211795779765),(1509,62129655570512),(1510,8187682863),(1511,31133160660864922755940356),(1512,454889953395154949),(1513,6308634671),(1514,30240126918663),(1515,1783494178157273166),(1516,9445602263833278513312),(1517,1085491219684565185),(1518,136903627808916),(1519,4132476041012858945552),(1520,614076294861681134167680811156),(1521,67076719501344),(1522,68726725025851),(1523,3691388975),(1524,8892375605650314944687),(1525,972895727079120967),(1526,70126220933327874010955926),(1527,9445818456958974992544),(1528,1080932088410931287),(1529,62128917061649),(1530,5132024103121443089840328007811219),(1531,62129320009773),(1532,9445746397714998403232),(1533,8523368657784918974599),(1534,2029371555881054167044),(1535,9335178527112588542140),(1536,68725651284027),(1537,508929300431577105),(1539,382828510462550021),(1540,59380540940324),(1541,30528771529027799841030148),(1542,722987208486467894123423760388),(1543,463924644199129120),(1544,217709812637772),(1545,9076798002144061317270),(1546,3468393252709913182252),(1547,1639378441399312433),(1549,59380540940356),(1550,4990067043843388858156450749726888),(1551,12953559092),(1552,55531578957860),(1553,2515249074903823188992562502352900),(1554,8412530541509596594201),(1555,12819292332),(1556,139104060145851),(1557,9445818439365111021713),(1558,8191327264458147291289),(1559,16711589942),(1560,139102651007180),(1561,1427703210793713745),(1562,563003286044188704),(1563,9445818456959042117785),(1565,563003285440184340),(1566,222657614962764),(1567,609136625549358428175966994566),(1568,4612122914324513988633),(1569,549493036447866899),(1570,8523395679932774531204),(1571,923341288442593425),(1572,8892267488468502978700),(1573,6493974569610130817159),(1574,14631403599),(1576,7674566194725924208775),(1578,463926291318824992),(1579,549493036985049138),(1580,130307430326404),(1581,1040457422433755271),(1582,1643868844672458756),(1585,56628540227631),(1586,2089231806845254059076751080964100),(1587,8523368657784918950023),(1588,92918531629193),(1589,119860794867909),(1590,292766964148019217),(1591,454914145603756037),(1592,563017030878896181),(1593,33853944789819433645621292),(1595,68727060881502),(1596,563012083211083824),(1597,8523395679932775022742),(1598,1153060609606951141),(1599,1031446924644491461),(1600,10402971780),(1601,8892375604549394137252),(1602,1040450275608510599),(1604,1040450275608535175),(1605,508966138030718993),(1606,609136020532996765652402487430),(1607,15089684372816524361732),(1608,8892375604550803300525),(1609,9187550532977523703905),(1610,1085497268072390820),(1611,1121526065091354820),(1613,12282159236),(1614,9076770979996407218326),(1616,1121527164602982497),(1617,62128715882575),(1618,52232909922324),(1619,391858252256043033),(1620,1958013),(1621,9224493560170953719986),(1622,4612194980714980483113),(1624,118761551708293),(1625,436884899660742676),(1626,7674638256168252833927),(1627,1013431976446263441),(1628,7584145446),(1629,8301967182757513920662),(1630,123314603001751481291939888),(1632,30225285519868054475153412),(1633,14228693133),(1634,9999646744),(1635,140754468831425),(1636,4612194960922965811241),(1637,7969840204543671058565),(1638,1139548161390158005),(1639,1121518367436087446),(1640,1153058409375654104),(1642,53330676359185),(1643,549493036112338997),(1644,1153058409979633880),(1645,1153058409308528856),(1646,1153045214564843713),(1647,9076798002144061571207),(1648,8302007728900203028615),(1649,1121518367436087431),(1650,609139043437913678975786860679),(1651,9076838537839242788999),(1652,1121528813937500375),(1653,75264192600716641195188359),(1654,9335137996365948010660),(1656,140752589668568),(1659,1139543212782297220),(1660,8389402711),(1661,508960090515251217),(1662,74357129229057803783684231),(1664,14430150809),(1665,140754468626620),(1668,1130525566757953671),(1670,8892344075504450117792),(1671,8389533799),(1672,1013416031178408084),(1673,959370085461532805),(1674,14497259667),(1676,1139548160047636654),(1677,7969714099905477402633),(1679,123709958062288),(1680,47832447229977),(1682,508967236401635369),(1683,136903627808921),(1684,8892253978219376681096),(1685,1139543212245655733),(1687,508960090515693600),(1688,9076798003793396162710),(1691,7932955736241568268438),(1692,30829748465705265861550086),(1695,1013422626436186257),(1696,131957436039345),(1699,72846340961463739788607638),(1700,9445854497302006997205),(1701,1130507972356915350),(1702,88859848212345678522023942),(1704,4575080794195117850661),(1707,141304224751712),(1708,563003285440069692),(1712,16711491638),(1715,563000534513369133),(1716,4169464099250867585028),(1720,252566971723193293342576549927),(1721,436871705521192977),(1722,8449563661043385147557),(1723,9335097462319832539309),(1724,68723436593188),(1727,68726859505751),(1729,16711688216),(1730,8892398122548000759940),(1733,140754467790909),(1734,2292152472784079615701248995540996),(1735,138003005079700),(1737,1153045214162182304),(1738,1567320846489067599),(1739,436899747228819481),(1743,1153060609606852813),(1748,125357547167876),(1750,83572547723273),(1751,77380587588826831726575764),(1752,56628540252201),(1753,454892702778163205),(1754,463893304023654407),(1755,76472970819332340091977876),(1756,140754468692149),(1757,1139547611097505980),(1758,1153060606586691772),(1759,47833453633555),(1760,633900261816965557705730424984),(1761,33539064520742),(1762,391843405828882440),(1765,8191286718314249896081),(1767,508962289807368260),(1768,4990064567963310287404147288637574),(1769,16710631448),(1770,563017029335531597),(1771,486445391383273513),(1772,16711688244),(1776,9445818456959444689056),(1777,62127776063527),(1778,123709488275652),(1780,307043285955912527111399260236),(1781,563017029805154349),(1783,382851053470777349),(1784,3505273228957730586668),(1785,382838957635182617),(1787,123709689569425),(1788,53332622811168),(1789,9335174030110970544343),(1791,3726625139097782788121),(1792,30829305680793252013326340),(1794,885524789128048197636),(1796,17531416839961858464342022),(1799,7382769751),(1801,56628540252207),(1802,999917878961954963),(1803,454892702778335252),(1804,140754468831411),(1805,130303739035796),(1806,3542193746401240399948),(1807,61026586763311),(1808,8412534999476538253337),(1809,67077793480783),(1811,1918569482702643314692),(1812,16980279383),(1813,13503521126143398363185),(1814,8744770122914773704864),(1818,9076870068535266394247),(1819,238718270792957957),(1820,123709488275589),(1822,382835107062530056),(1825,28715419661567709145317420),(1826,454892702644117512),(1830,1139540460714180702),(1835,123709488275664),(1837,56630687752233),(1840,1842007985816510510),(1841,68723839246384),(1843,31131795439656287464644612),(1844,4612122914324849532953),(1847,68726725238869),(1848,563003285440045109),(1855,74357793388417197140197542),(1856,3959873574),(1857,67077122302031),(1860,454899299512557576),(1861,382819713698390024),(1863,454917444138770437),(1865,382836208453361669),(1866,14646962510098753290244),(1867,633901773896662857967342469301),(1868,508967235126427693),(1869,292756517445353489),(1870,563017030879060045),(1872,62128782958640),(1874,62126769537065),(1875,68726725271643),(1876,1842020078028251140),(1877,68726724976693),(1880,68727060570157),(1881,9445746397715132317841),(1883,4575224926977527496773),(1884,30829748429675369062522886),(1885,563017031214809165),(1887,116561924366483),(1888,1824012829767278596),(1889,139104060448961),(1891,11207630870),(1892,887312491423629445),(1894,67627347927078),(1896,4575080794195117850668),(1897,2398346975800010883113),(1899,391835709247488007),(1900,2064478),(1902,139104396026049),(1904,62126769250321),(1905,8892267488468502978696),(1907,9445818463007429484711),(1908,7584071727),(1909,441403896880578610),(1910,7305658333200229924999),(1911,1035923583082487951),(1912,37480242588286357860892692),(1913,52232909922372),(1914,88255274414892394825711620),(1916,123710024589453),(1918,1139548160853287093),(1919,1842034374364053553),(1920,100062470774825),(1921,126456051441705),(1922,139104060399804),(1923,139105066926284),(1924,68725315878991),(1925,123710025187532),(1929,8191178622027588354190),(1930,8389255239),(1932,68725584339004),(1936,436900846203306001),(1937,16711360566),(1938,4501505510174120886311),(1939,16710549528),(1940,292756517445337105),(1941,19647295310230786880356356),(1949,10133889077),(1956,9335174032859749687509),(1958,9445872508401713004748),(1959,633901773527669425848832401568),(1962,77380587377136758519234705),(1963,117112082899077),(1972,1153060608063037614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695528 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0e1af828311d1 0x225c1d081ed0a49 0x35241b482ff11e6 0x1cfc1ae88ad0db2) (w 0xd8c141861911d2 0x18644748ce906ce 0x23041b4887f0506 0x131c28c89b286bf)) (q (w 0x25c45f486790da6 0x336430c88f3082a 0x23ca1d0c8c10506 0xda41ae82ff85fe) (w 0x23921d0c8c10742 0x239c29788d31cd2 0xe841b18cd906be 0xa0c460835d115a))) (q (q (w 0xf06460836910fe 0xec44b785690599 0x21dc443828103da 0x22b41af800b0dca) (w 0xda466c8d6106ba 0xa061d088c10506 0x2ccc6bc8be30a39 0x6dc34e81ed1afe)) (q (w 0x23ac166c8ad0de2 0x1a1400585ed11a6 0xd8c1d083c10502 0xa0c1af88c106ba) (w 0x10d426342818572 0x297c14043a18cee 0x39a41cc43c18506 0x358443f8897082b)))) (q (q (q (w 0xf041af800b1e46 0xec40f6847e887f 0xd741b388ad112e 0x239c47284d90a5e) (w 0xf04460800b11d6 0x1ccc479435d887e 0xd74140c2830502 0x3584166889686bb)) (q (w 0x17b418f88eb1e4e 0xa0c1af86850016 0x2e140835d0782 0x2c140cc2f1159) (w 0xa0e1d8893e8017 0x17942ad89411ae9 0x1a6413782530bc6 0x171c36c8c910cf2))) (q (q (w 0x30fc2258b6e859b 0xd762e38ae10d02 0xcea1afc73519a1 0x13ea18ac315020e) (w 0x11421e0c4d90a5e 0x64c0c7443f8f7a 0x3a04cc0990322 0x63e5ee8d15022e)) (q (w 0x14820c9c0471235 0x64c1a0447f9042 0x2fb20c9c3030686 0x256c500811d0422) (w 0x13264108c448987 0x1a6c66d8ac906fd 0x22c4005833d0e6a 0xce40c844f38a72))))) (q (q (q (q (w 0x171c64b85e51986 0x9a460e44f58c2a 0x1b6458684f505e6 0x18542e3800b067a) (w 0x31e43368a5485e7 0x2ff41a344f585aa 0x364c63544ff8686 0x15161818ed28a4b)) (q (w 0x1cd466d839d1711 0xec42a245718a7e 0x15c4479800b0aef 0x228a2d9c87f11d2) (w 0x23a429f85b31162 0x311229fcbc510fe 0x14fc55c45b39362 0x764145453f90fe))) (q (q (w 0x227c2e386150bca 0x1bc46388b3f0c5e 0x23cc1ba88ad0762 0xec44e380e915fa) (w 0x14fc0058375115a 0x21fc474857111e6 0x360c4698bc51b06 0x4045fd800e8517)) (q (w 0x40626c8bdd1962 0x14fe2d981371889 0x15c621a813d16f1 0xcf436c867d06b9) (w 0x9422d9c6150016 0x136c27e4251896e 0x19360e48c508c1b 0x22a2357c6990e95)))) (q (q (q (w 0x33e414546b1957a 0x42c45646d791ce 0x1c265e288968e03 0x24ca38cc56911c9) (w 0x14dc29f87418af2 0x6c403c47578dae 0x22a23bfc6d70a6e 0x21b40b5802b0052)) (q (w 0x1dfc42e8cad0212 0x2f1429b813d0eae 0xa2c0dc81b10dae 0x24d4456887f1ba6) (w 0xdd42bb88ac8053 0x2c014888b1146 0x22b2014cdd3178a 0xa46e98375139a))) (q (q (w 0x3fc0c4402990fe 0x1934063800f0342 0x1e425e8093188a 0x14dc05c813d08a2) (w 0x84443b885d0742 0x186436b8a010aee 0xaf41fb81b90362 0x22b41d8828b07ea)) (q (w 0x2f146e98029126a 0x16447c40298016 0x26b45df88e680f3 0x30fc00487310b02) (w 0x1b9447585c70c2a 0x2c5e2833d0db2 0x1264331887f0516 0x14f44534495892a)))))) (q (q (q (q (q (w 0x34403c46d78a6e 0x1e42b8890480f3 0x1254650891f0dae 0x21fc1458029178a) (w 0xf2426c8a1c892b 0xbf61ce82fc8daf 0x1b5c22889010caa 0xa45e2853706ea)) (q (w 0x18542e3849510fe 0x1b5e14588eb1942 0x32843318e0f11e9 0xdd406d47578516) (w 0x2c9400484510eae 0x2c19e86d90dae 0x171c24a887f178a 0xbf206dc8eb0c2a))) (q (q (w 0xbf630a85c706ea 0xa436bc38b11e5 0x195417e40db81b6 0x10745cf84c885fb) (w 0x2f1417e874b0aae 0x198c6e983ef0b36 0x14dc66d828b1942 0x23ac06d845110fe)) (q (w 0x21fc05c80db892a 0x2e403c89048173 0x1e60148bc5123e 0x32843318a910e61) (w 0xc7205cc28b00f2 0x1a04136810117ea 0x113c36c839d08ee 0x32842e380db089a)))) (q (q (q (w 0x2f14005833d0516 0x2e429b861506ea 0x108a080c07910fe 0x325c01b8a2b01be) (w 0x4043a586990bca 0x14dc26f8cdb05f2 0x171c30a8ca10172 0x21fc06d844d00f2)) (q (w 0x2f14005833d0db2 0x374c1f7828b0b36 0x2e601488f280f3 0x23ba06dcbad0b55) (w 0x391206fc0b9073a 0x18406f889705aa 0x7041ba816b115a 0x1e45e28dd3027a))) (q (q (w 0x42c30788ac81bf 0x1e406f80e90016 0x2e206fcbc5112e 0x40606f88e71c52) (w 0x37c080805911cd 0x1e42e48bc50172 0x23cc71489ab00f3 0x21fc01480790a7a)) (q (w 0x136c42486068053 0x1e627e85030da2 0x107c4748a25115d 0x2ed408d84d90a06) (w 0xa40058429001e 0x143a05ccb6106e6 0x37e04581270b02 0x2cfc4794101912e))))) (q (q (q (q (w 0x2564080890f1226 0x30fc1d386190dd2 0x132c3688b070676 0x2ed408d8ac10daa) (w 0xa4005833d0db2 0x2d8400780b906e6 0x2a94093850e8173 0x136447480df1136)) (q (w 0x18541b980290996 0x20f206fcbb30016 0x1b44212846f15fe 0x70c27e850300f2) (w 0x3a6c43580090232 0x227448188d9024e 0x2e41b980290016 0x1e606f86d906de))) (q (q (w 0x164080ccf911e5 0xdcc0148079115e 0x1aba03cc0b91912 0xce465585e50e2e) (w 0xdbc66884fd0666 0xf2406e410b8b8e 0x13dc06c40dd8cee 0xce445440d98daa)) (q (w 0x364391428b8a06 0xa4c137874b078e 0x136c06e828b09ee 0x8dc08586cd0daa) (w 0x1e42e3866715a6 0x2e406f8cd106de 0x3661e4828a80f3 0x3644748ca7115d)))) (q (q (q (w 0x2e421d843909b6 0xdcc26580790852 0x1e65d980290016 0x9a427e83390301) (w 0x1741e480bb09b6 0x2d842e384630872 0x18541af828b1162 0x33942478d1e8173)) (q (w 0x118c05c82b30cce 0x2d8436c85c70c2a 0x154a05cc0791162 0x1b6437482b300ba) (w 0x109422584670fb2 0x46427e85030da2 0x23cc37880b91162 0xa40a9836f09e6))) (q (q (w 0x22b4004807906e6 0x181c3748cf080bb 0x1b64245848d091e 0x6c42c985b68173) (w 0x2e446983a707ee 0x136c3de833b08a2 0x46c56086d50da2 0x2d8402e800f176a)) (q (w 0x176456807906de 0x218a03cc8af1205 0x141461240b983ae 0x309447440bb91d2) (w 0xdcc30a8505115a 0x251a06cc029115a 0x34447980dd970e 0x23a446988e5036e))))))) (q (q (q (q (q (q (w 0x2c06c8079112e 0x17445683730052 0x2f9413040d98c2a 0x2854744824d1d16) (w 0x1f5c47940df824e 0x23bc47282d501a2 0x23aa085c05d11a6 0x46647788e509ea)) (q (w 0xf8c22881c71605 0x1cd41ec8ccd0d9a 0x239c08c88f30d26 0x6060ee826a8233) (w 0x42c46986150231 0x225c06c88ad00ba 0x1f6a06cc8ad06e6 0x42e2e3836d02e6))) (q (q (w 0x23920b9c0d912d9 0x5cc11a88e70822 0x5ce02e800b0052 0x239c47282d50fad) (w 0xd7c47988d311de 0xdcc02e889702e6 0x23a20b9c8ad01b2 0x225c014808b0232)) (q (w 0x126c454408b86e6 0x6c417941198412 0xb5475283f9074e 0x234c045889711de) (w 0x1312045c3730a0a 0x8de3a78189011e 0x22b402e808b02e5 0x304428688028117)))) (q (q (q (w 0x23bc51a88e882e7 0x98601488d3112e 0x982135c6f70c05 0x364668808b0e6a) (w 0x22b41b788ad06e6 0x1e412288e88117 0x120c3014079915a 0x22c405d807881b3)) (q (w 0x22c1b980290c32 0x2efa03cc00b115a 0x328434c8c950412 0x21aa05dc57919b2) (w 0xac08e81971d36 0x34c435186a51986 0x82408c85e51152 0x15e418d85c7177e))) (q (q (w 0x22c405d88d9113a 0x1b6430c836f0052 0x3b6205dccd906e6 0xb3205dc0bb073a) (w 0x328434c8c950672 0x1e405d861919b2 0x466045805d115a 0x10a433386410599)) (q (w 0x46448188f70afe 0x336403c85c70176 0x17404586191162 0x17645680290016) (w 0x9bc2ad81c70315 0x190459886d90cf2 0x17401481530a82 0x1e645685c70c2a))))) (q (q (q (q (w 0xcf436c8357131d 0x1cfc30a85c70016 0x17946c288a88117 0x374403c8009066a) (w 0xcf436c83730116 0x18542e388ad0016 0x17401481530a82 0x18542e386b080f3)) (q (w 0x32ac1178b0c8117 0x1134271808b0662 0xdcc6e8800d0216 0x2c19e86150b8e) (w 0xcd4392400d8db2 0x3c1a05dc9ff0caa 0xcd454187210cfa 0x35dc05d84231152))) (q (q (w 0xcf46e88009001a 0x185436c85c70016 0x34446b400d86e6 0x71c4c740bb91aa) (w 0x54c2a086eb001a 0x1e4456805d0052 0x172006c05d06a6 0x56c06e407986a6)) (q (w 0x15b42b287a081bb 0x37c03280dd09da 0x376266863105aa 0x10a43318ec7098d) (w 0x298206fc57f0e56 0x1e4444b410b8ada 0x2c01488ef01ba 0x1bc406f40dd8bda)))) (q (q (q (w 0x2c09380dd0c32 0x1b5c47388d30052 0x239403c800d11d6 0x1e612988ac801b) (w 0xdbc02e85fd0019 0x68c02c400d915a 0x239429788e70202 0x1744778a4b001a)) (q (w 0x22b4612802880bb 0x19e44d140dd801a 0x171c6508b311d2e 0x1864399837301ba) (w 0x3445680d111de 0x104400540df80ba 0x176006805d0052 0x23cc06e8ca91941))) (q (q (w 0xdcc02e800d01be 0x279c456405d915a 0x37e335877281bb 0xf3c60387a31d29) (w 0x166c6ec82608233 0xdcc02e8685001a 0x2e74649400d915a 0x114456586770b2e)) (q (w 0x4741d38b7d1352 0x234c0db89310656 0x1a1430c824b0e66 0x3d454583030db2) (w 0x54c18f80d5151a 0x23a4005800d0052 0x3ae41a0405d8a66 0x38c2eb8720832f)))))) (q (q (q (q (q (w 0xc0c49e83a70986 0x354546853311d2 0xa40a9800d063e 0x301c3ad41a38016) (w 0x185444b88eb163e 0xa4005800d0c3a 0x1bac0d1422f951a 0x24c408f8123045e)) (q (w 0xc0c46981b7127a 0x3418f80d5151a 0x23bc005802902a6 0x68e29988e900ba) (w 0x16cc134826d0a35 0x171c30a8ca106ba 0xc7c005833d0db2 0x25ac7aa422f801a))) (q (q (w 0x2df41e984510736 0x8bc5974245839e 0xc0c0d18379112e 0x35454680f51516) (w 0x340148153063e 0x14cc474805d0016 0x1cdc2cb82448347 0x68c02e853304c2)) (q (w 0x12843ff85c4845f 0x1a1c06785ab0656 0x8bc1bc88d3036e 0x2c1818cfb10ca) (w 0xc7c06a8a8d01ea 0x23bc006802902a6 0x15e429988e900ba 0xc7c38182ff0346)))) (q (q (q (w 0x1760148153001a 0x32c40d1cc85001d 0x354473805d09b2 0xa40a9800d063e) (w 0xdfa117c05d1a2a 0x2c19e8cd10c3a 0x3418f802902a6 0x8bc472424580ba)) (q (w 0x4741088344845f 0xc0c21a8b2b15a6 0x94e02e800d0016 0x3afc04581e514b1) (w 0x350432e800f09ca 0x328412982b301c6 0x171c30a86d9045e 0x336c39b837f18b6))) (q (q (w 0x3418f800b067a 0x1741ce802902a6 0x32ac0708afa8117 0x325c32a871708a2) (w 0x197400784e10116 0x94c1598d4101c6 0x171c1ce86d918b6 0x1cdc1bf86151942)) (q (w 0xc7c005833d19b6 0xa40a9805d001a 0x3ae414c8e7e8117 0x48c50085ed0422) (w 0xd2449e89310752 0x8fc04588d7036e 0x185466d873706fe 0xc0c19e86d90b8e))))) (q (q (q (q (w 0x54c18f80d50016 0x3407a805d073a 0x239a045c029045e 0x54c006831f01aa) (w 0x2d240b940d58052 0x3865a88a5d081e 0x13c2071c3031b65 0x38c5a481730ace)) (q (w 0x2d4407a88eb01c2 0x2c47781b71262 0x8bc02e839d001a 0x225a070c08b0052) (w 0x234c47583791c2e 0x38404580f50606 0x2c014800d045e 0x3860e98a488117))) (q (q (w 0x17439b80d511d2 0x355c122405d8116 0x234a02ec08b00ba 0x14bc658408b8496) (w 0x17447940d589b2 0xa473488d281c7 0x68a0b9c0e3001a 0x35426c84fd020a)) (q (w 0x345400741a38a5e 0x9161bf8c5b045f 0x11cc0b981a311a9 0x5ce00680e30052) (w 0x18c447280f512a5 0x23ac014800d0496 0x9861da87c284a7 0x94e0d1825301c5)))) (q (q (q (w 0x3418f80b70bc9 0x328404486150b8e 0x94c47283790ad2 0x2de07181730346) (w 0x225c51e883111d5 0x1d0c1bc868519b6 0x34474824b0a66 0x3407a805d11e6)) (q (w 0x1d0c66d40e38052 0xbe411741738a66 0x14bc26c80d506f2 0x171c30a817311ee) (w 0x38c005833d0db2 0x38c0d188f682e7 0x3540b685be8347 0x5b629984d91436))) (q (q (w 0x11440c081d710cd 0x1d0c0ef8af10052 0x23f429983791132 0x77c3a188b11b26) (w 0x14cc1bc889903da 0x77c0b688f9001a 0x38c0b981a30e86 0x5b629988b081c7)) (q (w 0xec41418b5f11f9 0xa4005816d11a6 0x38c006805d11e6 0x5ce1d889c682db) (w 0x23a40b6859113c5 0x14bc06a824482db 0xcf446c828311ee 0xa4005831f02a6)))))))) (q (q (q (q (q (q (q (w 0x38c006805d11e6 0x155411740d582da 0xf142c887948347 0x2c19e853306fe) (w 0xa40a9800d063e 0x14cc675837f0346 0x5b42e3861501aa 0xcf405b88f301c6)) (q (w 0xc7c01481530016 0x176473805d001a 0x340148d210015 0xc843e1400b80ba) (w 0x3618186e7138e 0x1c42014c5911209 0x17640e832b09d2 0x23ba05bc59111cd))) (q (q (w 0x15e400588ed134e 0x23041b9825881ab 0x189450f836711ce 0x3541be887f0e7e) (w 0x239457280b681ab 0x2b9447240b781aa 0x14cc29c88e701ab 0x253c3fc8bd681c7)) (q (w 0x19943458c7708fa 0x1cd447788f315d2 0x2c47685c30e7e 0x5b405b8cf082db) (w 0x35647280d501c6 0x1cd40b6cd0f11e5 0x1b6c33086ed11de 0x23ac3118ae511ce)))) (q (q (q (w 0x2c47688e501aa 0x348447340d581c6 0xdcc46088ad13c6 0x2de06a80b706ce) (w 0x2f1206ac51f1181 0x2c7402e40b7816e 0x1cd4376405d8c62 0x68e37888ba81c7)) (q (w 0x2da2117c6db15a9 0x88c42642458796 0x25a445642538442 0x1aec2e78a7684b3) (w 0x252a145c0f50d7a 0x24454d80c100a6 0x2e9c22840c1892e 0x70c0478b6d0836))) (q (q (w 0xb363d688ac8567 0x16d2179c58f16b9 0xec454e42f98972 0x6bc0be81ac85fb) (w 0x6be04f82a882fb 0x16a2154c1a100bd 0x2f3434a431d8ac6 0x86c49743318cda)) (q (w 0xd2613d8aea8667 0x22b21abc3d51159 0x454456433b8676 0x40e08188ac822b) (w 0x22b2083c1071159 0xcdc456410f821e 0x46e08d88ac866f 0x22b219cc3391159))))) (q (q (q (q (w 0xd6445642018402 0xd6e1ad88ac86b3 0x22b2188c3111159 0xf1c45643138626) (w 0x80e10188ac86bb 0x22b2103c2071159 0xc7c1c442098412 0xdb618f838486bf)) (q (w 0xe021b7c31f06fd 0xc7c1054373863e 0xcd619a88ac8417 0x22b21bac3d91159) (w 0x2ecc456437f9342 0xe165bf88ac8703 0x22b21c4cbc91159 0x2f0c456439d97c2))) (q (q (w 0xf1e53888ac878b 0x22b21e5cd111159 0x34ac45643d59336 0xf8e6dc88ac87b3) (w 0x22b2208cefd1159 0x36dc456441b9412 0x4ae09588ac883b 0x22b2225c5a71159)) (q (w 0xa4c456444d89ba 0xef61de88ac8527 0x22b2231c9731159 0x24ac45642a7854e) (w 0x1f618f807c88cf 0xbfa18ac3151159 0x2cc445642ff863e 0x91612288ac863f)))) (q (q (q (w 0x11be20989bd1b65 0x11de27786bf14ed 0x23ea00bc017002a 0x24ca245c8ff0016) (w 0x366378872b01b2 0xcba246cb4902bd 0x2c8224ac0f712fe 0x3c471b44c3899e)) (q (w 0x269c0678c3c898f 0x3192264c93d0726 0x1cf40b344cb811a 0x14b426c86a082cf) (w 0xb9e1d582e6899b 0x378226dc6651299 0x33dc6f244dd838e 0x23ca271c9e51c72))) (q (q (w 0x4b446044e981a2 0x149c5aa83c889e7 0x13d626c852d1bca 0x14d4005859100f9) (w 0x13c451489da80fb 0x276a27bc6f10ad2 0x66a27eca69172a 0x66e27684f108ba)) (q (w 0xb6c04e84a90031 0x1f2c3ba8c1107da 0x6626b88051012 0x4e420486cd0789) (w 0x1184321409d86ea 0x196032824e89af 0xd1c024830b025d 0x1e1c10d880b0682)))))) (q (q (q (q (q (w 0x135a281c7c30a3a 0x98c6bc8eab03da 0xb0616182c084c7 0x17aa1e6c05b0799) (w 0xb5c64544d79566 0x90c733832c85af 0x2be0578d968a1b 0xc7228dc2070675)) (q (w 0x18bc5e545418afa 0x15560258e088aa7 0xfd22abc3a9041d 0x156e168869104fe) (w 0x15fe04781150321 0x14fc2dc84051995 0x27ea202c591027a 0x1d3470c427384e6))) (q (q (w 0x2c31d8a031366 0x10340f284768b4f 0x11de07a85e30bca 0x11020c9c0f50325) (w 0x1b6c299822f0cb2 0xcc46f18ecc845f 0x1b8c1f445b38cca 0x1ad43fb894e87d3)) (q (w 0x16d6046872b0f7e 0x17165e6829b1d99 0x8be005844f045d 0xe341a3821f16c5) (w 0x11c4ad421f8246 0x115439745cf9402 0x33e4274445589e2 0x17f6529833a8baf)))) (q (q (q (w 0x1bc73082c51749 0x58c23783f7007e 0xb160db80f51262 0x11ba30ac6651415) (w 0x9fc2ec446f81ee 0x1ce41ba87248bb3 0x1cf40ef8d928c33 0x19062c98eb28c3b)) (q (w 0x23c430e852d0bbd 0x225a30ec61d0a72 0x115c1cf437786ee 0xe7a321c87f0c3a) (w 0x2c64126439f8c3a 0xe3c44b8dad0436 0x1cf4299866106f2 0xaea1c7c64302a6))) (q (q (w 0x117c51982df07ce 0x16ec248848f07a6 0x1cf41f7859b12ea 0xcf4321815306da) (w 0x23ac1cf858f071e 0x23c400588ec8577 0x225a15dc2bb05bf 0x2de47280b71bfe)) (q (w 0x190c30e82bb11e2 0xdb417582868577 0x195c13683e70a2e 0x1cf4761845f0b76) (w 0x3adc2a68cd684db 0x7d460585d309ce 0x48c31788eb0516 0xcf41a18ec304da))))) (q (q (q (q (w 0x1b940a984750b36 0x2634181838b0b1e 0x239407a82bb03a6 0x9b638186430c3a) (w 0x2f62143c30d08a1 0xdb422882eb0736 0xf4c390830d0dfa 0x1cf419e86e503be)) (q (w 0x2f6215dc4e504da 0x242c02c82eb12ea 0x195437e884f0a72 0x166c39287211b7a) (w 0x1cf41cd82bb07de 0x9b439e8a8907a6 0x12b41f981fc80b3 0x9b439e80590a5a))) (q (q (w 0x14cc07040598786 0x1c82070c8f10e7a 0x9b439e84510df6 0x7f643f893f074e) (w 0x1954234802919b9 0x141439e81fd0e4a 0xa643f893f074e 0x3d340fec2910e49)) (q (w 0x172439e81d30b22 0x9b449f83a70052 0x7f2014c87f0786 0xa1c0e9859107a6) (w 0x9b439e80e10052 0xa602c88e50716 0x14ec39086fb02cd 0xe2c47281e10e7a)))) (q (q (q (w 0xa61e9802908ae 0x1cf404d40e196e6 0x15620b3c8e50052 0x1dbc295426d8052) (w 0x4742c881fd0b76 0x21fc20e80e907c2 0x37dc5c285ba83fb 0x1b0c1e981df03fa)) (q (w 0xf5437d86ef0d9a 0x2c6434b41fd8e7a 0x163c2dd849f096a 0x195422888ef03be) (w 0x1bec31781fd0c92 0x9b444b83d50e4a 0x38401483d30e7a 0x3802014c1670716))) (q (q (w 0x36f455f40e18b9e 0x14aa0b3c84f0e42 0x28020b2c52102ca 0x1d6c20041fd8f3e) (w 0x31a444b426d8902 0xa4608b82b2850f 0x11ec3378587090d 0x8cc1f58d368567)) (q (w 0x1d3434f415182a2 0xbae1ac88968577 0xc3608f81230a29 0xe3e46180051189) (w 0xe6e228849b1905 0x26a1cfcdb504d9 0x4b446243d58e66 0x167439843e18052))))))) (q (q (q (q (q (q (w 0x16a21f9c6651a4a 0x115e34a84a7018a 0x13220bec05502f9 0x11ee0db83030cd2) (w 0x1be098800300dd 0xfe2243c1c91b95 0x11241fb82e7179a 0x1bc40dc8a410a82)) (q (w 0x12461c2800e891f 0x225a24dcdd5108d 0x29fc41b42038406 0x139e54989c68993) (w 0x58c08f812314f5 0x39841fb451582ba 0x27c64045178d3a 0x1472290c1ad0352))) (q (q (w 0x153639585418906 0x9aa30ec6b91372 0x8a4127426b88b2 0x190e31b8bca8453) (w 0x3bba32cc01d0d89 0x14433465d814a 0x20f2333c86910e6 0x21aa33bc00f00a2)) (q (w 0x2212340c85b036e 0x21fa349c1b30372 0x1a66379869786b6 0x53c69b865d0359) (w 0x1a7e32886188cbb 0x198c05684370939 0x1a44228841b093e 0x18bc32d8e1b067e)))) (q (q (q (w 0x18b2056cb7d05aa 0x252447686091072 0xd341a8834b06b2 0x2adc57086ef0d96) (w 0x1a7c2c882690d9a 0xd340568722869b 0xdd41ac88970362 0x4e42ea40ad8b22)) (q (w 0x2721a6c8730292 0x23921a8c139077a 0xd361a684378c0a 0x1a5c0d9834b015a) (w 0x6c434f835104d2 0x2b634f88ef0622 0x242443885910cb9 0x34da302c9270cea))) (q (q (w 0xd340a5859102fa 0x9a4188841d0836 0x1b2c3158a4282fb 0x5f468c8839040e) (w 0x9a434f8351015a 0xd2c1ac81b10622 0x3932056c6970366 0x15e42c684510caa)) (q (w 0x199c2d7875f0cca 0x1954391417d984e 0x32ec11984511a96 0x5f409c82af0efa) (w 0x7cc476814b06ea 0x5220bec311184e 0x18140be809d086e 0x276613831103e6))))) (q (q (q (q (w 0xe740c5802f1901 0xbe1ba841b08ce 0x2742c881511069 0xbe188802f0296) (w 0x186410e86fb14f9 0xfbc056802f0822 0xd2c1ac835b0362 0x622017c6970366)) (q (w 0x2c408a89df0122 0xe140a78179001e 0xd5c2bf409d8b22 0x19da056c5210ebe) (w 0x24c62480790afe 0xc441aa80ad12a2 0x67c0c640ad897e 0x309c03c8091116e))) (q (q (w 0x9ba058c4bf07d6 0x22dc1b880931892 0x148404f80ad12a2 0x12fc2bf800f1936) (w 0x3be440940ad8162 0x62a058cb8f014a 0x2b4081c1750206 0x1e461380b0815b)) (q (w 0x69a058c4bf06ae 0x2b20a4c1ab069e 0x2b634c81b10162 0xe9c06382bd07e9) (w 0x24c69f8c470342 0x4e42dd86ad08a2 0xbc3a481b10c82 0x2c6056834b07de)))) (q (q (q (w 0x5e42c6809f0291 0x12ec11b8451001e 0x4e455686410162 0xd2c05687490362) (w 0x272058c3ef005e 0x16346e08149013e 0x150a04ec34b02f2 0x11440c084bb050a)) (q (w 0x6c4320834b013a 0xbc056874906b6 0x2194058834b07de 0x16ea017c6970366) (w 0x193a04ec1b1093e 0xbc47440ad884e 0x23a2017c697036e 0x136466f800f1c72))) (q (q (w 0x231403888788163 0x5265918722818f 0x16b20bcc6830d51 0x1a4c340417d88c2) (w 0x5160a28aaa8303 0x19020cfc117087d 0x4ac04d41a183a2 0x6ae1ed8b708257)) (q (w 0x2f210ec67106d5 0x289c5cd42378386 0xd3614f85c4850b 0xc5a06fc66d01bd) (w 0x1bc442143178762 0xd460e78b90869f 0xaca1aac1d510a5 0x7ac0ac42b38856)))))) (q (q (q (q (q (w 0x5e079801682b3 0x27021acc5c30ed5 0x66448e436b8e06 0xdc60e281908333) (w 0x225a1bec37d112d 0xbb444b439d8c4a 0xbde17b889685db 0x225a208c623112d)) (q (w 0x185c44b441d8c42 0x10ae30d8896884f 0x225a1b3c367112d 0x156444b437986f2) (w 0xbee17d8896887f 0x225a171c2e3112d 0x1fc44b42e185c2 0x1ee03d889680ff))) (q (q (w 0x225a03ac075112d 0xd9444b42018402 0x8ae115889686cb 0x225a116c22d112d) (w 0x7fc44b42318462 0x816102889683ff 0x225a12bc257112d 0x292c44b42ef85de)) (q (w 0x97e12f88968977 0x8f211dc23f0475 0x8fc106423d847e 0x82e11f820a841b) (w 0xe1a042c23f0109 0x8fc3164387847e 0x150e11f862a8a43 0x2022acc23f0c4d)))) (q (q (q (w 0x8fc0414081847e 0xd7e11f835e8107 0xdba1b6c23f06d9 0x8fc1b9436f847e) (w 0xfdc13a8012847f 0xc24281401387f2 0x163610185e686e7 0x179c2f1828f0415)) (q (w 0x16be20e858c851f 0x187216ecbcd05b9 0xd0c1a383090546 0x31543aa819c8b77) (w 0x2ccc2dd419d86b2 0xcb22ddc6f10e56 0x1716078815f002a 0x18165ad80411c79))) (q (q (w 0x185e076893b0eb5 0x16b42d58583101d 0x1674198878a8c33 0x186e378856b0b06) (w 0x187627686bf1c2d 0x2c444837b11b9 0x1e9c00181f88c43 0xebc3ae8759025e)) (q (w 0xcac19683930752 0xd040c983430446 0x13647ab42238606 0x18961ce8ce88c47) (w 0x189e299873f0b71 0x23d2179c53305e5 0xb9465a462b8b22 0x9e01380828c5b))))) (q (q (q (q (w 0x2202041c00511c9 0x2392320c88f00e2 0x740fc465b80e2 0x666318819883f3) (w 0x57a32ec12d10f5 0x39a021c0430092 0x323464e40e782f6 0x171c102895682f7)) (q (w 0x15e463b4205884e 0x10641e0466799c6 0x2fac5764675976e 0x8fc0874677934e) (w 0x15e44f5468182d6 0x2ba2341c21b117a 0x1a4e36d8c9d0852 0x1a5e6fd836f0739))) (q (q (w 0x11b44b88e1902a1 0x136400484fb084a 0x263998dfb0c3e 0x11fa0a8c4d902f5) (w 0x14c64e405b80b6 0x2c9c007404f809e 0x10963d783d682f7 0xb0c63c82a31421)) (q (w 0x8400f898c89f7 0x83e1d6820e8d33 0x143e288847d0a1d 0x18dc6bc8b7b0891) (w 0x3a045cb45118ee6 0x1a8e2308c728d3f 0x1a9652784271681 0x2622354c0751895)))) (q (q (q (w 0x2b8c39546af8ce2 0xf245b646b18de2 0x316401883708d8b 0x10ac116821686e3) (w 0x1ba62c78ac68db3 0x230a279c02909e5 0x1bae46a8029025a 0x80c1ba898519d9)) (q (w 0xdc10546ef883a 0x192441c82a6806f 0x2b7c56b8f0a8de7 0x195c0ff85e48dfb) (w 0x1c5e77f844883ff 0x3c18082010675 0x4740a683430836 0x3a40c8472f870a))) (q (q (w 0x330c6ac84f1074e 0x3baa39ec569081a 0x28c228454b8a96 0x28e65a80c90126) (w 0x94e0aa8253068d 0x13f232ec65d111d 0x57227ec3031ace 0x31cc18b43fd87fa)) (q (w 0x10c46a64743841e 0x373a3a5c5c306b2 0x1b4c2fe440f881e 0x18bc2f585e5081a) (w 0x15a45238c3a8bd7 0x29b420684d68bfb 0x2ec4193895289af 0x17ae1d385ea8eaf))))))))) (q (q (q (q (q (q (q (q (w 0x263410783b51981 0x11a4260476b938e 0x2440658acd052e 0x28f43ab805c852f) (w 0x24da02ec8ef11d6 0x17942f3862f081a 0xfe2260c5c70406 0x128c2248b99016a)) (q (w 0xbb406540b5836e 0x2d22f3c1c30122 0x109c26040b58952 0x1d40a68eec8983) (w 0x8f203ac43b0462 0x75462342318562 0x1d5e121898c847b 0x2e4c3238c5d0771))) (q (q (w 0x1a5434884a104fe 0x454532833a8773 0x3c2a38cde8c8f 0xd5e1ab851a8edf) (w 0x29e228dc3130dfd 0x1bfe1ba82070cae 0x1dd618584d10d81 0xc340ab87a71de9)) (q (w 0x15411841578ca6 0x1a43e28dc480ab 0xecc0178b388463 0x159c20b477f9992) (w 0x251418384ef1c2e 0x1e4600180ef09a2 0x7ac07b87f314e9 0x1e5620b84ee81ef)))) (q (q (q (w 0x15a46ac830f0e21 0xc2c0668344861f 0x254c57784f0868b 0x7c6ac47118ad2) (w 0x9fc385401f8bfa 0x2dcc443427f8e1e 0xfc430584ae8e1f 0x1d64408883f061e)) (q (w 0xc3e2b48c010f8e 0x1d6c076811f1965 0xb4c15f830e8c17 0x13fa187c56914d6) (w 0x17f400f80f9019a 0x204420a84af07e2 0x1f1c2e48bbd0ef6 0xafc1878c010f86))) (q (q (w 0x15a4535800505a6 0x33638788da803f 0x33f207cc48d0f85 0x24c354430f829a) (w 0xa461488451001e 0x1e2a20ac8071e49 0x16b2246ce1d1ace 0x2d2454740db81b6)) (q (w 0x17f608b8a56895f 0x34a2060c0c1156d 0x3fc073470f83aa 0x3c13784e1026e) (w 0x32c2ae80a90122 0xbdc1e980a30192 0x15a45be88f28153 0x4de1bb88d281cf))))) (q (q (q (q (w 0x157647784e1818a 0x11442ae80e70b51 0x16aa073c8ef019e 0x121a2aec0cf09c2) (w 0x234c09e85e712d6 0x121e03f8579018a 0x23cc49680a911a5 0x75424385a90ad2)) (q (w 0x157424f84c900fe 0x39c22784750ffe 0x21fc34388ef019e 0x18a446040a991ca) (w 0x30444698b4901cf 0x16aa227c8ef018a 0xfc2278a2d1b1a 0x33c3438163002e))) (q (q (w 0x239447780f51262 0x1382054c0a9089f 0x234a243c8ef08a6 0x1ffc06582f7125a) (w 0x128403f809303aa 0x121c2d5849f0992 0x23bc227887f0d0e 0x2a6054845311ca)) (q (w 0x75660a8bd307f1 0x113e4c68d51138d 0xb765c3848f05b9 0x70c6948b670191) (w 0x49639d81248193 0xfe41fb8be70725 0xddc46983651182 0x114e2d68567187a)))) (q (q (q (w 0xd9446083030569 0x21fc2828c110f0e 0x128617d80c8890f 0x121c254886500fe) (w 0x127c4e688f316fa 0x21fc229859d128a 0xfea229c87f026e 0x37e40ea82cf075e)) (q (w 0x1c3a0eac7790b56 0x1144432807f05f6 0x2df40ea84750946 0x15a4479837711a6) (w 0x21fc22985ab0b52 0x234a167c6870d0a 0x230420b8023058a 0x2cf408f87ed09de))) (q (q (w 0x159c3b483ed1822 0x160c07a85ad0c32 0xb142ce8454858b 0xb1649880f50b06) (w 0x128c5be84a110c9 0x16ac24f868503aa 0x14542518802882f 0x234c01188c107fa)) (q (w 0x37e42d588f3082e 0x5c01f82c5186a 0x3d4498816300c2 0x1a144728687059e) (w 0x12dc22840178152 0xbec69480c90153 0xe9c1f887708193 0xb3e70f8730858b)))))) (q (q (q (q (q (w 0x64c4e342fb889e 0x168c16283651182 0x3243a688ef0a0a 0x1fc73888f316fa) (w 0xfbc0d881b910ca 0x32f2162c59b0dca 0x13c40bf878d07e2 0x2d440c98575056a)) (q (w 0x25141b288c10606 0x2df406488ef058a 0x39c443288f300fe 0x21fc0d885050372) (w 0x13c434c875280ff 0x173c15a81930f0a 0x4da15ac9450606 0x1fe00b887f00fe))) (q (q (w 0x167c2b4877905f5 0x2343328e00826f 0xd0c22781231b86 0x25ac09242c58606) (w 0x23bc27b88f30356 0xb14530876a85f7 0x1adc34c81fd05f6 0x4dc4a284ed09e2)) (q (w 0x24fc52c827903ca 0x219417b86291182 0x6dc0da80f511a6 0x25aa00bc01700fe) (w 0x49406482570356 0x239203fc2f716fa 0x165c4ef4017802e 0x165c14a895e8193)))) (q (q (q (w 0x117c4ef820b014a 0x18bc26485e50e2a 0xb543328aeb1a4a 0x21fc46088ef11da) (w 0xfbc3a680170a86 0x3da2092c59b0dca 0x2adc24b81ad07d6 0x7045be84510b2e)) (q (w 0x1b4444588cd0286 0x2ada0d5c6cb1b3e 0x11442fa85970852 0x23044768b7d0cca) (w 0x1b442e08d9f0356 0xfbc3a681250d96 0x23ba092c59b0dca 0x6dc34385171742))) (q (q (w 0x1142092c017024a 0x195432b8b7d0192 0x2c6426486948193 0x170423b41ab91de) (w 0x53c1f287770192 0x6ac1b0887f0a8e 0x230447788ed0cca 0x150c2cd812511a6)) (q (w 0x49647986e5002e 0xd842bc854707d1 0x23b463b866507ca 0x39c446988c111de) (w 0x4962cd86e5024a 0x2d1a105c08d1da1 0x399c70b80ef011a 0x19945fb846f1612))))) (q (q (q (q (w 0x49447788ed11d6 0x9c06540ef802e 0x114414a85d50126 0x319c29389b30c02) (w 0x1b34367850b1a96 0x3247aa8723080e 0x2df41e985c70dbe 0x3242d3402787ca)) (q (w 0x166c4698cd510ca 0x4960a183610197 0x53c06581c3004d 0x151c07a8d7310ca) (w 0x166c372812510fe 0x130c2784027802e 0x3d455780f71876 0xd84205887f057a))) (q (q (w 0x234c1d381c507ca 0x15a473889cf02de 0x23bc013874711e6 0x5c2cd86e51182) (w 0x1fac3c8402781de 0x1b60368e050eca 0x1b43d881b704d9 0x29cc66a824f0082)) (q (w 0x1b623781ed05aa 0x3b441dd8c330661 0x158431a86b9060a 0x298c4188a77065e) (w 0x234c1b0887f01ea 0x23ac02e81ed00da 0x5c01388c111de 0x6145d78450804f)))) (q (q (q (w 0x2944ef81a50b2e 0x53c50183db07d6 0x3c4a02ecb7d0386 0x12dc05388b70b2e) (w 0x203a036c1c3029e 0x2962c1859f0a2e 0x125c69b86d502c9 0x1b8c1f581ad0562)) (q (w 0x19344dd40cb8286 0x114404984bd047a 0x3be5be806d00ba 0x6e42d584a303a9) (w 0x2f8c2068aba81ef 0x3d40db864f03aa 0x3bc228887f0126 0x2df407b886500da))) (q (q (w 0x23cc01188d3014a 0x3de34285690ac2 0x145c2d684a90891 0x16a42be85830372) (w 0x23cc07788650372 0x234a077c0f71ce2 0x2304077812586c2 0x193a077c017004e)) (q (w 0x1b447984510126 0x10340a78afb0e22 0x79c0f681eb10ca 0x3d45318d7309e2) (w 0x3dc077887f0a8e 0x166c37288c10dc6 0x9e0138685002e 0x36c42e78b3d0fdd))))))) (q (q (q (q (q (q (w 0x113c09b86f917c6 0x15842b48e930606 0x13ba077c4470ace 0x24e41c9860f1d82) (w 0x3a4c05285450326 0x3ba052c567088e 0x141405281930c1e 0x13c41208cbc814b)) (q (w 0x2d442ba83ed131a 0x23bc2e78a010326 0x3a4c05289450a0a 0x23cc35388ea81df) (w 0x263427e860f03ca 0x1a146d8819311da 0x9c28280a501de 0x2ca46394027802e))) (q (q (w 0x9c47240a58dce 0x3de2c18d2e81df 0x158407b87ff1259 0x23c207bc1b70ace) (w 0x23bc07b81378e12 0x26a4626878a81ef 0x1c8437d83a7075e 0x25c414c83a70752)) (q (w 0x19ec128418587ee 0x6140c08bbb08a2 0x37ec29b859b16fa 0x25c4171873312e2) (w 0x3dc478839d0e66 0x114207bc5610ace 0x1aac365867b0276 0xa7c28e413b8d66)))) (q (q (q (w 0xe7454686ec8303 0x1b6c07b85050e66 0x3dc472418591e2 0x23b434988ea81ef) (w 0x14bc0058419029a 0x11fc2498c30834b 0x2c0d288ed0cca 0x23bc29784d90db6)) (q (w 0x278c1e0852f031e 0x3de478818501ee 0x23020c2c39d1bf5 0xd9c07481a5938e) (w 0x23c447283b117ba 0x3de07b88f30ad2 0x16541e4891d11d5 0x278c1e0852f0b2e))) (q (q (w 0x15a447888e50762 0x43444441d581ee 0x184c324847683cf 0x2f7447242418b8e) (w 0x1434508424f81d2 0x20c2128cc0702c6 0xea412882bf16d6 0x7b40db832f075e)) (q (w 0x3dc1f988ee84a3 0xdc2f1425785be 0xde63e86cb19da 0x9b61e0840d1409) (w 0x2434b42959202 0x1ccc3c7429f831e 0xb7c12b824f052a 0x93e07b81d511e2))))) (q (q (q (q (w 0x278a004c009031d 0x240448f82958cea 0x2629780088563 0x31f4773814f0f65) (w 0x2447c89650c3e 0xac4399897106de 0x75447882570d0a 0x2612783ef01ee)) (q (w 0x240447c861f1bf5 0x93c00485371a4e 0x2612b88f103aa 0x1ccc30f8649006d) (w 0x25c413488eb006f 0x21fa127c8f30e66 0x1a142b387f104a2 0xda4780424f849e))) (q (q (w 0x95c004824f04a3 0x3dc0ea88f105be 0x2fbc0c384e28013 0x3de48788f90912) (w 0xbcc228862b05f1 0x9b447b822f0a66 0x9a401b80f70a0a 0x23da07bc73312e2)) (q (w 0x3dc1ce8a1f19d2 0x3de00588ed0e66 0x1a4a0eac485121d 0x754489866500b6) (w 0x2f744aa8c7f090a 0x13644f183c10a5e 0x239400588ed0db6 0x1f6202dc00901ee)))) (q (q (q (w 0x1cfc11784510972 0x23dc07bc53305e6 0x7543a089e283ab 0x244463b891283ab) (w 0x16442bc88f30016 0x343c47e424f93c6 0x23cc0ea824f0916 0x19da02dc00900b6)) (q (w 0xcc14b41d59e76 0x1aa40ba8287001e 0x9a40e185d5031a 0xce04882ed07b6) (w 0x2302004c00911d1 0x2f1c00440b7816e 0x192c6248178831b 0x5e60e184bd0126))) (q (q (w 0x137c2ca80c113bd 0x2c2c73140c18386 0x14cc2db822f1bee 0x23cc07b81c70b22) (w 0x2332117c009031a 0x343c1d8888b127e 0x232a127c36701ee 0xd9c12788890506)) (q (w 0x24117837d0016 0x2602d818d11e6 0x71c26e881508a1 0x23c202dc7390b22) (w 0x1b0c13b40098012 0x32a0c6c4df16aa 0x1d243918a031366 0x4f461686cd0daa)))))) (q (q (q (q (q (w 0x12b437484508197 0x22a117c73905f2 0x22a127c6850012 0x15a447142578d0a) (w 0x192409d426d91b2 0x176c5e0413b98fa 0x234c39b8cc7143e 0x17ea13bc0090782)) (q (w 0xb5c432428385c2 0x1c941f3862f1eaa 0x1cdc1e9845f038a 0x146424e429791de) (w 0xab40438597035a 0x102c7aa84510556 0x71439283e70caa 0x21e1e9870508be))) (q (q (w 0x24127829711a5 0xa5e00488d306f2 0x230c6eb8d8b13a5 0x23aa155c48b11f2) (w 0xaaa156c8c10c1e 0xde439b83631c42 0x2413b88d3052e 0x234a13bc8e910fe)) (q (w 0x31dc46842978012 0x24846d888cc8557 0x385c333891e8563 0x232a155c2ab0606) (w 0xac415589190c1e 0x15e4005836318fe 0x255407483c113c6 0x93c13b829717ba)))) (q (q (q (w 0x23f2127c29706f2 0x23ca14bc9290ad2 0x26bc44042ab8e32 0xb162828a8c8563) (w 0x9dc12782ab11d1 0x295c007424f91e2 0x3b245b6427792aa 0x6a2155c955001e)) (q (w 0x51c0ba825b144e 0x1ec1a84147838a 0x1ee0e28d13011e 0x5d412d82850311) (w 0x339a047c1c5020a 0x163c26641058dbe 0x164408941758b16 0x234c12788f10a66))) (q (q (w 0x12640b241138012 0x59636f84350c0e 0x6260f085350809 0x44a0d4c37d11e1) (w 0x157a004c00900ee 0x3a03bc2a11bc6 0x1ee03d8b37011e 0x44e3e38c3d0b51)) (q (w 0x2d12127c3ad04c1 0xa44130c2e11406 0x2df401989df0b2e 0x283409840338386) (w 0x24c4496803f0eba 0xa1607a81b702c6 0xb92148c46916b1 0x34da05fc2f1017e))))) (q (q (q (q (w 0x125c55b86d500aa 0xa862c889de80ab 0x13642938afb0d41 0x15602a81ac85af) (w 0x234a172c53519c1 0xb1447842ed86f2 0xa1623d8284858b 0x2c282887f11da)) (q (w 0x23c400482c511de 0x2ea41ee8c64858b 0xb1447442f38606 0x23c417688f10a66) (w 0xeb41da8112858b 0x23c2089c9c71c26 0x21c15642f785da 0x21e299873706c6))) (q (q (w 0xab60db82d508ad 0xab446980f5010d 0x239443f88ed0cca 0x1e2a043c00b0a5e) (w 0x190c2c1857d0582 0x53c02a42c198ee 0x15e446083e505f3 0x23b407a8c350226)) (q (w 0x44c2d08c768227 0xeb41da82c1094e 0x73c04388f31882 0x35cc43282ad11a6) (w 0x21fc47680f50cca 0x23bc29788e50016 0x24162853311d2 0x53416b408791e2)))) (q (q (q (w 0x10443764113831e 0x23c436d81128583 0x23ac0a686928227 0x2c4768113031e) (w 0x234a089c8f111de 0x44c4728379050a 0x21fc04380090a0a 0x23bc478800b11da)) (q (w 0x63e1b18f008227 0x2433282ad11a6 0x44c47788ed10fe 0x1212089c8f10016) (w 0xa1636d80e30822 0x5b2156c3b109cd 0x23bc00588ed050a 0xd9c05b88ea82db))) (q (q (w 0x23b205bc0e30822 0xb1600582859a1e 0x1b6c0b680b711e6 0x23c447488ef10fe) (w 0x352043c113010e 0x2c47688e91b62 0x2c0c788ec816f 0x44c5e388e882db)) (q (w 0xbf4479418f91e2 0x3d40b688d3031e 0x2443f80b711ca 0x21e47880870226) (w 0x73452440b78352 0x2c12888ec8227 0x21e4788087016e 0x23c205bc8f104ae)))))))) (q (q (q (q (q (q (q (w 0xab4460416d8496 0xab4463418f91e6 0xd9c0c741a991e6 0x63e26c852f030a) (w 0x39a447987831b75 0x23a40c781b711ca 0x2a9c58a42518cc2 0x4ea156c52f030a)) (q (w 0x1ccc6dd8a0305c6 0x187c738888f16fa 0xab44408661110a 0x19d4667413b84a2) (w 0x4ec1f7836f029e 0x3ca402e886484a3 0x3d44798dbb06de 0x4ec1f788e51cd2))) (q (q (w 0x1984474405d84a2 0xbd43af405d80ba 0x21fa060c5950182 0x160c2de405d80ba) (w 0x23ac47280f50b52 0x4ee02e818f036e 0x61467483670351 0x63e1ce84d90a5e)) (q (w 0x61609d83530309 0x23cc533862511ed 0x21fc09d818f030a 0x21c1f7829e8277) (w 0x61605b88f10a5e 0x240c28aa711e5 0x3d430e4185816e 0x4ec02e88eb11ca)))) (q (q (q (w 0x61400488f1010e 0x3c0a004c87f016e 0x1761b4837d0016 0x21e29b873f0225) (w 0x26478805d0011 0x24ca02ec9831035 0x109c30440b78b0a 0x18a09dc5c7149e)) (q (w 0xfac65d4063836a 0x273c45c870c830b 0x293c6a3418f8de2 0x3ac0f6839e8353) (w 0x363c2044251836e 0xc60c882050062 0x1d1456b85250b7d 0x81651d81d90a76))) (q (q (w 0xd409a8d1506a9 0x43451d853b03b2 0x188409388ca806b 0x4b446941358016) (w 0x16432e429f91e6 0x256a02cc8f306f6 0x2c1b188cb026a 0x4d6478800911ce)) (q (w 0xd8c4748b4f1181 0x23c417b800911ce 0x23c41bd887f026a 0xe0c15c413591a6) (w 0xb8412f42ad91d2 0x239a12fc41108be 0xab600488f1055a 0x4da15cc6f70ffd))))) (q (q (q (q (w 0x4d451a82ad855a 0xda446542d791d2 0x2192170c00b12b6 0xb8408e835517e6) (w 0x22240f3853d1a2a 0x79e47488f10016 0xab40f38db11e4d 0x4d616b88f1026a)) (q (w 0x239204ac0950b51 0x2447384e9026a 0x79e27488e4826b 0x4d447742ad91ce) (w 0xcf4014836e826b 0x1c1c2ff840285af 0x23cc29c829f117e 0x23cc0a982ed05ae))) (q (q (w 0x3d3a14fc8f1026a 0x97a16bc167030e 0x286c26285e1050e 0x259c6c985bf1b3e) (w 0x61c11586c30d8e 0xb5c2ff845f0582 0x255429c8d150e6a 0x1ea44bb41878d36)) (q (w 0x156429c87350bfe 0x8ae1b786dd1e92 0x54c005829f07de 0x4d447981870d36) (w 0x239c27488e511e2 0x434115425f8012 0x2c34d818700b2 0x4d412f88e511e6)))) (q (q (q (w 0x23c400488e709d2 0x4d600488e680b3 0x1640c3c2c511e1 0x8ae687888880b3) (w 0x95c02cc05911dd 0x1bf42dc425791e2 0x2304690813484bf 0xb064788367053f)) (q (w 0x3c40758bcf0a25 0x27c42b5831d1966 0x14e412f42c58b02 0x1c941ed803684bf) (w 0x16432488f10e66 0xb5e1a7883a806f 0xde160803711d5 0x3aa4224866f1afd))) (q (q (w 0x27c418e84810ad6 0x16040db88f3058a 0xdc128878e858b 0xb7c47880590e66) (w 0xb0416282c104ae 0xde12b813505be 0x187c474873f1a91 0xe7a162c8eb04a3)) (q (w 0x1cfc12f42e18f62 0x7b417081b111d2 0x1b7416282c104ae 0xdc16f8059053e) (w 0x1ab4228429f91e2 0xa7c472417982f2 0x12fc30f8178853f 0x2194475873f0342)))))) (q (q (q (q (q (w 0x23c44e2800b11d2 0xec4794803700b2 0x13a412b82c101ea 0x4dc01bc135053e) (w 0xde01b887e826b 0x4d400489ed11cd 0x3c8c01b413585be 0x97a09ac8f1026a)) (q (w 0x23c401b873f039a 0x239409a88e900b2 0xdc2bb837c80b3 0x164274825711e2) (w 0xdc791800911ce 0x2a6413b400991e2 0x7fc3be825b0d8a 0x1b7c15785c7084e))) (q (q (w 0x9941138dc2806f 0x1f743a983bb0f6a 0x9e41a1830d023e 0x1f0c75c84ae80b3) (w 0xc60188da8826b 0x1de1818e1f00ed 0x15ac2b18e230ffd 0xeb434586310f8e)) (q (w 0x173c75c41378de2 0x6861ef832a82f3 0x256c0b88b490f25 0x1be43bc83950afa) (w 0xcac07589fb003a 0x9ec37a41718606 0xcac00e80eb18ca 0x3a6200ec30313f6)))) (q (q (q (w 0x160c394425784ea 0x1b8409d425b8cd6 0xce55680328277 0x2772006c1710019) (w 0x24c028862d0522 0x165c04f8451156a 0xf9405f80550556 0x2ab40a78b7d07a6)) (q (w 0xf945ac81f280a3 0x1561e982370192 0x255204bc0971249 0x235a05fc489133a) (w 0x83c07c40c987c2 0x2e041a4832e81f3 0x97e375890083e7 0x9ee6f98cc1065d))) (q (q (w 0xa462fa85550bed 0x7ca064c0c91219 0x1d520f9c66504ae 0x2fa14fc7b71462) (w 0x41400740bf8a5a 0x24cc2a089888583 0x11844c18844858b 0x13d2131ceab04c6)) (q (w 0xb7e3718e3915b2 0xdc2170c0050c81 0x1cec66389e107a6 0x2df402d42e38d4e) (w 0x114404c8d4a80b7 0x53c5be83db159e 0x51c007409984d2 0xed431f89d0828f))))) (q (q (q (q (w 0x31fc082814685db 0x171c30985fd051e 0x2f6c469414789b2 0x3aac45c8a3e851f) (w 0xbde1d6817085eb 0x68217dc34d1749 0x318c1a185cf1e56 0x68607580f10606)) (q (w 0xc361818c631635 0x2632063c0c711a1 0x3a13cc9c704f2 0x2b3c08b86cb074a) (w 0x19441348aad0132 0x9cc1fa40998352 0x64c32c4117875e 0x256c0b989fb0b9e))) (q (q (w 0x15ec50841738762 0x271a0d4c6f1179a 0x39c76889fb03f2 0x1e5a0fcc7c30f56) (w 0x167c40c84f11002 0x1a6407887b50f76 0x173c7008227150a 0x5c42be8ba91402)) (q (w 0x7e407381718ef2 0x243c096891e84e7 0xc7409d88ec863b 0x133c40343319182) (w 0x206441786c10b12 0x89c3da87bb0a52 0x120c5d48a010b9e 0x1be41828779011a)))) (q (q (q (w 0xcc4331808c8693 0x7e613981f90692 0x160c34884a71725 0xb3c5f380770dee) (w 0x7e4073866d03fa 0x3a8422c860284e7 0x19b45f380770d22 0x2304352831c80ef)) (q (w 0x1dc198867f15c2 0x9cc3ce86f70e62 0x1a140fc82990cda 0x36cc2e7805883f3) (w 0x9ce181898d138e 0x3ac070c0e11401 0x39c13982cf81e2 0xfc0b1431d83f2))) (q (q (w 0xd262e6832c8663 0x240a198c33102b9 0x97c47b40c98192 0x1f8c1dd832a869b) (w 0x1e745a887ff0d72 0x19b445282650aea 0x11c02282a486a3 0x10401e82a4808b)) (q (w 0x36c60b804502c2 0x1a5414e804c807b 0x56c0aa85a11bc6 0x4cc3fc842f007a) (w 0x112440185d3108a 0x1cc41e886b50ffe 0x22942ba879d16a2 0xf61a880f50cda))))))) (q (q (q (w 0x1bdc398807701cd 0xc74336803d0f3a 0x1ba01ec8d303f2 0x1160ae81630662) (w 0x23b4023c13b11d5 0x2192026c6631182 0x23cc47288c10066 0x1be37b8b528067)) (q (w 0x22540628b570d1d 0x1a3a03bc08d0f92 0x13403b84a702fa 0x23442ea8860809b) (w 0x2bd203bca4f045a 0x243443485d504c2 0x23b403b8033118a 0x1bc2d540338cc6))) (q (w 0x22943e480c50e52 0x3d40268033011a 0x1d744cf804501d2 0x4fc3a6892d0ece) (w 0x1a14372859b036e 0x19c00907de 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,8120885333),(3,220453289377796),(4,983093),(5,2040039),(6,309514328486327739447064731673),(9,292764214496534550),(11,7933054781343073214504),(12,5624877834271983474805406836607565378669701365587301579767814),(14,279805580932221546692111351833),(15,20771641883029240753533376015639126057),(17,106115153993840),(19,7933054781343073476661),(20,139103321989175),(22,103364831690885),(23,100609676443681),(24,344405636849664455985140976678672813629480),(25,168798831407271905748933755737015023108121),(26,1013427026428895377),(27,5132021627240958695204958791434280),(28,7231862348606625349765),(30,2515298596132467156924824522391577),(33,39034340671495),(34,5639163528149804608878549441609744),(35,1071983717188927528),(39,9076770979996406718599),(40,344405636829372143466228251360842988265513),(42,626467483794062340723597303953),(44,168797002947956995498287926625187227811844),(45,139104395993303),(46,16949685432359187976228232936479203349),(49,436862909226819591),(50,216195324518277127),(54,1085485721589309585),(56,139102516093015),(58,1040449721154461736),(60,12685000756),(61,7933059324528341073960),(62,571996308160163752784331743285),(63,76473450389648856799387688),(64,648593671881523241),(65,14228070487),(66,83572548509737),(67,1121528813467656345),(68,15905824860),(69,16711024704),(70,901179),(71,959372833569530001),(74,37480279499791652702765088),(75,1035945570361876582),(76,344405803023453766948565759055264172130344),(77,140754468642868),(78,1153045214563803169),(80,1139533865389334624),(81,65894131807253458274287751),(82,20771459333908819869865572055300554793),(84,1085487370991141009),(86,626470506071704373948964765828),(87,2535576054278599072690340519837721),(88,74357129233564152592744544),(89,1157564208629350464),(90,240187571588616422325120868369),(91,8389353559),(92,58033752512737373753475097),(93,1139528367697559616),(94,959370085461532806),(95,1040455223410860215),(96,72846267120461842346066065),(97,508963386433019926),(99,963870384137904182),(100,963838496421363776),(101,349851484130956752510705666127066112983193),(102,1026875694917255192),(103,508960089911697440),(104,16979255381),(105,155037179535383),(106,123709488275510),(108,563002736019947596),(110,16710631476),(111,4612194986215491715130),(112,30829637780737223708262404),(113,9335174032859749687512),(115,12952453160),(118,1824004580007124998),(119,968390476238168117),(123,136905372737751),(124,2535437389880744603344391999913988),(125,168794012184966480344120688314136335106054),(126,1085494518219399313),(128,16912228439),(129,103364831633460),(130,1040453574143393927),(131,117107988783156),(133,4612235519711112765517),(135,84122639835188),(136,1013416031312355440),(137,1153045214162247833),(138,10000310324),(139,35737819324461),(140,123627312153226566145671193),(141,117107988668468),(146,12282175552),(148,391835709717291015),(149,9335174029560946270260),(150,139103321989303),(154,16948833462204113462208488191410880516),(155,309519165702428367590812663852),(156,14295408692),(159,36573769616018470957547545),(162,115461003051155),(163,596756922851213214126017257513),(164,9335115476716328812708),(168,74357424381469331945603206),(171,247604632505741808273891450901),(172,215419098289421144135301373970),(178,70126220951342273326080153),(179,9445872501803837989052),(182,12952993904),(183,8389492828),(184,16949685427404404250014950418767216665),(185,4612073363733161091096),(186,1031448024693006549),(188,252557299467982552382476451879),(189,837764098489966724),(191,414377898989232148),(192,33854018585804027250221100),(194,8301967178909223223446),(195,8389591153),(196,1040455223410696345),(198,1013430327178879126),(199,4612118413475276505148),(201,387356300889464853),(202,132504104607892),(203,252557299467969041583594340358),(204,65289853135177458309832745),(205,269898737031286865930041360404),(206,2535556246633323030260554492166148),(207,981903480318443653),(208,3800322043400073453589),(209,563012082741289047),(210,100059585093652),(212,563005482315669545),(213,1080943082788888617),(215,549703412597462412190916157575),(221,16643711061),(222,122105234316143551899140102),(234,7969961775891730587701),(235,508929300297359377),(243,14228095063),(249,508963386298834964),(254,67073900716079),(255,9335097462319832473640),(256,90718635196456),(257,125905154768936),(258,1085491219550183577),(259,125905692565556),(260,125905155432500),(261,4575287961427445661740),(262,1026915284114505769),(263,68723436593172),(266,1044962112981884953),(267,74357830281905344559308966),(270,56631627276335),(271,19345063864337629121290247),(273,17115838899642535859755585480742469656),(274,12684894273),(276,88859811120687052333850660),(277,1035911485568458776),(279,9335137992517187469527),(280,3209981193195998093317),(282,1139533865390080096),(283,117110606012550),(285,819750800901324841),(286,923341287972831377),(287,1116998272918396969),(288,76473450461726237012697113),(290,137451907014708),(293,16711688304),(295,1783494176009527342),(296,9187586566722210668640),(297,255041339906525182220466069525),(298,6107619350),(299,62129789444141),(300,35187862077464),(301,67077793390671),(302,292763115857379348),(303,1013426472713093184),(305,20771459301727517779307730661254832149),(307,220455974060076),(309,37178490775755712606380110),(310,9298167925025503092800),(313,2515271361148559726383479312818196),(315,1031442526463213702),(316,30240126902292),(317,16617074100696583481937785751116873732),(318,9445872499604612448308),(319,68727664771117),(320,16710549556),(321,6457081081462711713832),(322,15436062833),(323,80274080735272),(324,100062068400153),(325,454917993894682649),(327,1085491219684565056),(328,272377942098461814094416937000),(329,70126147164345635039248436),(330,136904567349461),(331,9298239993615932465245),(335,982955220793479184595938246662),(336,1013428125940678801),(339,4888650045273899197649841059971124),(340,67404920101851525834408071),(341,7933059321780568735878),(342,14363033724),(343,120409141018772),(344,9298113859840010592280),(345,68726389661775),(346,3394588265863446962200),(347,68726322372661),(348,222659359653964),(349,5132063720527172443470060849627160),(352,8523395679382683140228),(354,4612190477664639107116),(356,562985690569449504),(357,62129319927895),(358,123709488275508),(359,30829637780737223708319765),(363,309504657079761810266274299910),(366,20771662165438844146949379631884861472),(367,1031448024156119223),(368,684615321202122776),(369,76473450461717448168341652),(370,1013428127551135879),(371,1842040971433844782),(372,8302007724501015724182),(373,12281348136),(374,68726255165485),(375,10268082216),(376,869292044929081486),(377,2089298658629874517615203844300804),(378,37782474043189465130164277),(379,4612122900030527283225),(380,69521425950588290358050857),(381,463924092295569433),(382,563000535318700052),(383,1040449171868319797),(390,255033179546553311831487864836),(391,9076798001593970188423),(392,12282388532),(393,12550823988),(394,959370085729984564),(395,563009331411722260),(397,1085494519158989007),(399,1085494519158644788),(400,982941922646356913473246666773),(402,495452588557656105),(408,17593863929863),(409,463918594066292761),(410,12684927028),(411,12684795956),(412,11074183220),(413,846774597487591476),(415,508966136890007593),(418,30239120072723),(420,36876259343362904409128980),(421,16711606324),(422,954831297166606400),(423,68723839303727),(427,1031422182813761588),(428,463926289104052231),(429,12282175540),(430,139100906020916),(431,1116998270905131049),(434,12282175528),(437,8855504596463134941306),(438,1116992773346992169),(441,18611443501404090396009806521140846616),(442,16980090932),(443,12953264168),(447,140754468945972),(448,118761551708212),(449,53332152868889),(450,14429610036),(451,1116998272919207977),(452,118211795779636),(453,16980295765),(454,33539064520726),(455,963886880704634934),(457,1819489987679658030),(459,279804977871408416812245041188),(460,8412152194057900466201),(461,72846340952475784269037701),(464,8892375605649576943782),(465,563017031214342189),(466,8560329705974398378119),(476,20605326119328444036092139734431039492),(478,9335083923479846879284),(479,563003834994483255),(481,16980517057),(482,8412674679793524146228),(483,9445872479810115239988),(484,1031444175731146949),(485,1013416029366419508),(486,9076694405056833142919),(487,247720521641435143),(490,1139547611097374772),(491,563011532918104124),(492,1139543212245655604),(494,382841706414252057),(497,140754468692020),(510,14646962521644095184916),(512,1819489987142688800),(519,508962289807433805),(522,66463874518071261215460302063141183506),(525,10000318516),(526,132506789388328),(530,68726322372668),(531,128108608659496),(533,132506789404712),(534,27808430148951558582378502),(539,14363033721),(543,12952436776),(546,1567320846489067604),(547,30240126918697),(548,224306412503116),(549,8707894651364148551732),(550,76473007717344430653481012),(551,37479061852533957752897556),(554,27808430162463454560198676),(561,1013430326977044532),(563,1139498676588216372),(567,55531041890309),(568,47833453879318),(569,563003284097769497),(580,123709488275604),(582,20771134768315858466097421907279626286),(583,563003284970283025),(584,118206493655092),(586,46733271146501),(589,20771662165439751099645084773223088172),(597,68727664549933),(598,1153045214363582679),(605,16710533160),(608,69823915254531130474790952),(611,238718270792998917),(613,2231320088674351436269122761146372),(619,70126146885093315647807548),(621,62129319632918),(625,9335137992516717682876),(628,8322211925),(629,77380587521267341636927549),(633,16980385985),(637,4612194980714175127593),(638,37783064348007571302817812),(639,247722171512832004),(641,18611443501404090506708285361907638296),(643,140752589619415),(644,51682885181459),(645,1130522268155822230),(647,47834259382294),(648,20771479616322655425964912011175411718),(653,9076816018191838306356),(654,33854018585804027250196524),(655,123709488275639),(656,1117024664621449257),(657,37480832969673354212917292),(659,9076770979996205965462),(671,8523395679932774555780),(672,33854018585813373099032620),(677,53882311630898),(678,36876370028338093454901292),(680,56631627382820),(681,130299712036944),(683,35738087759892),(684,1080992019110461481),(685,62129789476909),(695,2535581003922877761965156278419502),(696,1040450275608486041),(698,7584096335),(699,562985691240636457),(703,846764700607750196),(710,8560320698773867495464),(716,37782437136186119910039598),(722,563017030140936269),(727,8892362092100639424552),(728,51682885427219),(729,62129319837743),(730,4058747614261955379244),(733,37783064393052364340650006),(738,238718269719232517),(743,3691421703),(746,139099899068561),(747,6510272597),(748,55529901105197),(751,139102583955577),(756,9335174023513430990996),(757,574473395282612384192801513524),(767,9335174023513430991036),(769,3542202753600629358668),(770,31133566480214698580189191),(773,1002760751408522934170427637764),(774,120411020501140),(778,34155954874798553921396768),(779,14942277077601376845828),(781,309519165554845425396550680620),(785,118211795853445),(787,9187564039927511048352),(788,12953509928),(797,76473708756679523212722364),(802,12953509940),(803,846774597219033140),(809,22542538678277),(812,3099219650765100589062),(813,139096341798996),(820,62126769430560),(825,68723033874452),(827,972895727079268455),(832,41210449345230767934855319466225475625),(833,972895723924676649),(835,53332421550112),(837,68727060865116),(838,4575283472122811891761),(844,37936842579973),(845,9335174029560744943764),(846,35737282355232),(847,14905261975772955222054),(849,33853944789828779494457388),(851,1139543212379906212),(855,8389451823),(856,4612149938672131063852),(866,8449590688689537269908),(875,14362312789),(876,9076883578784056729640),(887,9445872508951534665768),(889,626470506440724837014913581108),(895,9335083922380335226932),(896,10268876852),(905,67077793480751),(907,34155475169369098644045873),(910,138003206561942),(911,9445872508951535780027),(915,8560320698774942154901),(919,7932946711441872158760),(926,7822306784348761497685),(928,1826941),(929,2535578529251208416403032958664724),(933,54172004111704972054859675352659394585),(935,13826097307),(936,391843407506776071),(937,216055242866692),(938,218254266122244),(939,2029380561430907093001),(940,213858904293420),(941,222652312633348),(942,3318039),(944,37480832969669508069965873),(945,12483657775),(947,3318025),(950,8188076111),(951,41211057896759131286836115241543286916),(953,37783101318059662709833774),(954,549493036313665555),(956,770107),(959,6752071343057886617641),(960,139100905013300),(964,9482765964655509372982),(965,3320765255823988736044),(966,3350807),(970,97926681120450758465191940),(971,441397847553171511),(972,3350811),(974,8188207151),(977,1842018978516606982),(978,3350817),(981,3252517),(983,68727060570172),(987,3252519),(988,68727060570165),(991,216057927548972),(992,14646976032994075500562),(993,217707194990636),(994,26391030702085),(995,222105241501740),(996,224854020571180),(998,454899300049461268),(999,1085494519158833261),(1001,56631425687559),(1002,79169199677481),(1010,174278633439308),(1011,463918594066161686),(1012,454910295165779973),(1014,3252549),(1017,37936372719621),(1018,62129655259183),(1020,3252551),(1021,3318087),(1023,222657145061452),(1025,217709342736460),(1027,14757823148216879308818),(1029,56629546901545),(1031,1837521980522930254),(1032,3318097),(1035,224307217989731),(1039,563017030140862524),(1041,1139533863711408192),(1042,3542202755249963958348),(1043,3318109),(1047,3318111),(1052,127008962437172),(1056,127008961380404),(1065,65287897906426778783727761),(1066,68723168157741),(1067,32946549349750620708782124),(1068,250093509938992619872183500836),(1071,508963389050380329),(1096,963886881375723584),(1097,53332153065504),(1098,37480722248663321169739820),(1114,25994783133577488414113798),(1118,8191327264450965594153),(1175,47832447107097),(1177,1024094),(1180,770131),(1183,382838957366747161),(1185,26297235877334292564590596),(1188,8188207207),(1190,7382425622),(1191,12027772588649064611918),(1192,15101321420),(1197,3691421718),(1201,10268893316),(1205,12953575596),(1207,119305065365528),(1213,119307280056404),(1214,119307280056406),(1216,8389509214),(1217,1002760449472315026431040233493),(1220,1024110),(1221,25993934493259411985842180),(1222,30240126828564),(1224,117108257234996),(1225,84122639433780),(1226,9150274193224595308596),(1227,1153060609002873020),(1228,1117010369560707136),(1230,8523368657785120546951),(1234,972861642084778119),(1235,7584145502),(1242,123709488152729),(1243,770139),(1247,175654130839355399),(1251,32989040254996),(1252,117108257235078),(1253,62126769381408),(1255,8389361724),(1256,8389492796),(1263,999917327058567313),(1268,70126147164355522254413862),(1271,37782363340203724858834988),(1274,33853944789827131569438764),(1275,508960090381033489),(1277,32989040255012),(1280,3691421734),(1282,463926291520200745),(1283,495452590437032015),(1287,9298267022916855414939),(1289,54431530385428),(1291,4612194980714175078420),(1292,463926291654434857),(1298,436896997308817433),(1300,68727664648261),(1303,563017031214440493),(1305,9445602263833211363488),(1309,123709353918617),(1310,131956697178221),(1311,68725651234869),(1314,436871705521209361),(1318,60480052191273),(1320,127004800630824),(1323,1031442526463230085),(1324,382836208453320729),(1329,414377898519330841),(1335,2515298598550835377058386100469804),(1338,382843355278901268),(1341,1475820599486753849348),(1344,29017724939481407440912404),(1346,247727118711201797),(1347,4169464113549619372064),(1351,30240126844950),(1355,7932955736241568268423),(1359,117106310848599),(1360,125908578640005),(1366,14295687315),(1367,68727060684848),(1371,999917328870719671),(1372,16711360564),(1378,8302007728900203405472),(1384,67077793439838),(1390,79167588868105),(1395,62129319632937),(1397,62129655570480),(1401,563017031214735420),(1405,1108005919353659542),(1410,8892371100950437871782),(1415,56631627399206),(1416,25389360857959355314749446),(1417,139104060145787),(1420,131951059410985),(1430,4612194980714644938793),(1433,563017030409134125),(1434,32989308706842),(1436,508942496047636512),(1439,68727060865084),(1441,382843355748802580),(1444,1787959290313760772),(1446,508963389520142377),(1447,3800466176180469702681),(1448,794715),(1449,1837530776884428881),(1450,9076811514592278274198),(1452,139104060145843),(1453,56631627014151),(1457,2361457992901419450412),(1462,118211795779732),(1465,12953264180),(1466,4575067281746565644332),(1467,47833453879321),(1470,16980336855),(1473,3173083187703512612868),(1475,68723839295520),(1477,247725469510869013),(1478,1031443076219510932),(1483,1819489987478298665),(1484,15089819488501457166344),(1490,53330676416537),(1492,3691192339),(1499,14967038156),(1502,68726255427661),(1503,1040453574210543748),(1512,454889953395154949),(1514,30240126918663),(1519,4132476041012858945552),(1521,67076719501344),(1522,68726725025851),(1523,3691388975),(1527,9445818456958974992544),(1528,1080932088410931287),(1529,62128917061649),(1532,9445746397714998403232),(1533,8523368657784918974599),(1535,9335178527112588542140),(1536,68725651284027),(1537,508929300431577105),(1539,382828510462550021),(1540,59380540940324),(1542,722987208486467894123423760388),(1543,463924644199129120),(1544,217709812637772),(1545,9076798002144061317270),(1549,59380540940356),(1551,12953559092),(1552,55531578957860),(1553,2515249074903823188992562502352900),(1555,12819292332),(1556,139104060145851),(1557,9445818439365111021713),(1563,9445818456959042117785),(1566,222657614962764),(1569,549493036447866899),(1571,923341288442593425),(1579,549493036985049138),(1585,56628540227631),(1590,292766964148019217),(1591,454914145603756037),(1592,563017030878896181),(1596,563012083211083824),(1597,8523395679932775022742),(1599,1031446924644491461),(1607,15089684372816524361732),(1617,62128715882575),(1618,52232909922324),(1627,1013431976446263441),(1628,7584145446),(1633,14228693133),(1634,9999646744),(1637,7969840204543671058565),(1642,53330676359185),(1647,9076798002144061571207),(1654,9335137996365948010660),(1660,8389402711),(1664,14430150809),(1665,140754468626620),(1668,1130525566757953671),(1670,8892344075504450117792),(1671,8389533799),(1674,14497259667),(1677,7969714099905477402633),(1680,47832447229977),(1682,508967236401635369),(1691,7932955736241568268438),(1692,30829748465705265861550086),(1702,88859848212345678522023942),(1716,4169464099250867585028),(1720,252566971723193293342576549927),(1721,436871705521192977),(1724,68723436593188),(1727,68726859505751),(1737,1153045214162182304),(1738,1567320846489067599),(1739,436899747228819481),(1750,83572547723273),(1751,77380587588826831726575764),(1752,56628540252201),(1753,454892702778163205),(1754,463893304023654407),(1759,47833453633555),(1761,33539064520742),(1762,391843405828882440),(1765,8191286718314249896081),(1770,563017029335531597),(1772,16711688244),(1776,9445818456959444689056),(1780,307043285955912527111399260236),(1781,563017029805154349),(1783,382851053470777349),(1784,3505273228957730586668),(1787,123709689569425),(1799,7382769751),(1801,56628540252207),(1802,999917878961954963),(1809,67077793480783),(1811,1918569482702643314692),(1813,13503521126143398363185),(1814,8744770122914773704864),(1818,9076870068535266394247),(1825,28715419661567709145317420),(1835,123709488275664),(1837,56630687752233),(1840,1842007985816510510),(1847,68726725238869),(1855,74357793388417197140197542),(1857,67077122302031),(1861,382819713698390024),(1863,454917444138770437),(1865,382836208453361669),(1869,292756517445353489),(1870,563017030879060045),(1872,62128782958640),(1874,62126769537065),(1875,68726725271643),(1877,68726724976693),(1880,68727060570157),(1885,563017031214809165),(1899,391835709247488007),(1902,139104396026049),(1904,62126769250321),(1905,8892267488468502978696),(1908,7584071727),(1912,37480242588286357860892692),(1913,52232909922372),(1922,139104060399804),(1924,68725315878991),(1930,8389255239),(1932,68725584339004),(1936,436900846203306001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695528 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2302026c1791401 0x2fc4744047808e 0x1be47388e51182 0x103c3ff8a81136d) (w 0x19ac023806f0516 0xae2023c8ed0cc6 0x30343198349094a 0xc1c06b86910d2a)) (q (w 0x11409882d900ce 0x58c0ae875d0ece 0x29ba03bc7ab0662 0x32942c4844308f2) (w 0xfc40bf40bf80de 0x32943ff85731d42 0x2fc037828b081e 0x13402380770e62))) (q (q (w 0x1f1c3e188291066 0xcc47685570f92 0xcc03788ec808f 0x3c407580e101ea) (w 0x2e941354033808e 0x3ba434a8ea10f3a 0xcc16387f50cda 0x5c42274033807a)) (q (w 0x1fc436403d84e6 0x6c40da88db120a 0x2f5402c8a8503ea 0x271c0f286a7007a) (w 0x234a01ec303131a 0x11e4fd81e505c6 0x23bc47682cf0079 0xeec023406f8066)))) (q (q (q (w 0x9945ea80070fc2 0x3a407880eb00de 0xcc47688ef007a 0x11e07388d2800f) (w 0x1be46b80231189 0x23cc4728007008d 0x3d401e88f2800f 0x1394013806e807b)) (q (w 0x1c00488ef007a 0x23a2003c03311da 0x9e147882309c6 0x16423783c311b5) (w 0x296412083430246 0xc0c013834d127e 0x32402388f311da 0x1e01988ef000e))) (q (q (w 0x29441d0814f0131 0x2447980171182 0x23bc47688e70856 0x23a2013c009027e) (w 0x239c47788f300b6 0x1e0038033004e 0x1414013c2ff012d 0xc2003c009000e)) (q (w 0xf4c0e28191006e 0x136446985010786 0x3a407a88e5022e 0x188c007403184f2) (w 0x23a42288319002e 0xa845be85971a6e 0x1d44ef814f184e 0x11c1d78c6d10ca))))) (q (q (q (q (w 0x2944460800904e2 0x23cc00388ed0062 0xdb2003c009004e 0x1c00486e5067a) (w 0xce2cb8dca8063 0x8e454b86d30749 0xf9402a82370a42 0x219401bc3d30d0a)) (q (w 0x2401186e51ae6 0xf6460812d11d2 0x10ec11c82a90209 0xdc155818b010a) (w 0x13640a78aad038a 0x1b9401e80e907a6 0x230401188ed000e 0x23a407780090062))) (q (q (w 0xc44608009025a 0x2400386e506be 0xeec12d87e4800f 0x1c47940318ac2) (w 0xc1422d8030800f 0x298c53a832f0d72 0x9a018c0f5065a 0x3712003c009000e)) (q (w 0x9e0938a8f0eae 0x23400e82570415 0x761818c630cca 0x234c00e83c311dd) (w 0x7600388d301ce 0x14201bc4e90cb5 0x1a142cd85ed03b6 0x1a1446988c10356)))) (q (q (q (w 0x1c00e8db10cca 0x234c01188c0807b 0x746d8803d00a3 0x1c44738009000e) (w 0x3bc004403d8012 0x91c1dc832a80ab 0x185406781630d7a 0x7ac0f680f50cca)) (q (w 0x16cc25383b880b3 0x1be332820b0586 0x5fc35c859f15a1 0x7ac02c806f0656) (w 0x3d40f9803103da 0x16601e80548063 0x1994707803111e9 0x16444880c70046))) (q (q (w 0x2400e803d1b62 0xea4186401d800e 0x2a144ad811707ee 0x303c3a54023836e) (w 0x19c1838c0d0b86 0x1eac3db80450262 0x1f0c3b3875d0ff6 0x5740b183310f8e)) (q (w 0xc60db855704ba 0x295c63f830f001d 0xfda01ec4d90792 0xf44758551064e) (w 0x5145be8b6d081a 0x3a426c88c10dc6 0x14140db82fb0062 0x5c003801d0046)))))) (q (q (q (q (q (w 0x177c00440238012 0xd7a011c023055a 0x8c00e86e507de 0x13cc474401d8012) (w 0x1814587402391a6 0x97a018c0f50086 0x284064800500e2 0x1bdc62b872c808b)) (q (w 0x17c425884650892 0x16650083030cde 0x16d439886b5140d 0x6cc542406f8e56) (w 0x1bc332852300b2 0x1a646d9801b088a 0x39843ad8811104e 0x2ea42e785570726))) (q (q (w 0x6844c689c718c6 0x8c2828303022e 0x353433784308037 0x171435e80598522) (w 0x1d7400180010262 0x1efc3da87c70ff6 0x26fc2fc40038aae 0x1d6c03bc0430fa6)) (q (w 0xc60686bd060e 0x155c3e387590f4e 0x2e0c53d815e8007 0x1af418381f100ee) (w 0xebc0d9832b065e 0x162001c00304ba 0x1efc3da87c70ff6 0x141400d800280b3)))) (q (q (q (w 0x122447240778046 0x3a404cc8e900ff 0x2c3a03bc0770143 0x2d6c021815f0082) (w 0x14142ab87cd00b2 0x1dc05085c30046 0x6e003801d0036 0x253c2c487f91059)) (q (w 0x1ad437b85f508fa 0x10e338872b0e62 0x13bc26785891271 0x1f1c010866f105e) (w 0x45c52c82f300de 0x861ee80f50086 0xc402cc7cd00b1 0xf7401080030b86))) (q (q (w 0x1414021801b01ea 0x6e003801d0046 0x1662e1855700b1 0x1de004865b11cd) (w 0x10c001803100b1 0x1dc00280f50042 0x7401180090036 0xb7c4754003800e)) (q (w 0xa003c8e51182 0x8c1f786e506be 0xe4798009003a 0x6d443280750179) (w 0xe9c0e2801707fa 0x23040fe89c7049e 0x2437888d30c52 0x2a3a00dc8e711da))))) (q (q (q (q (w 0x4d407c8b490082 0x764e3824f041e 0x2d4406f861b02dd 0xa010c9891266) (w 0x1ec432401b8036 0x4d401d812300c6 0x215447388d3002e 0x2437881fd05ee)) (q (w 0x11c00d80f10006 0xc239800319f2 0x2ea420a8a008037 0x99c27289891266) (w 0x318c37888e7002e 0x2417b88550606 0x11cc001801b008e 0x6e0018cf90006))) (q (q (w 0x19cc37881fd0039 0x1edc1138a00803b 0x7f400e87c30002 0x11c10786730de2) (w 0xa3c472401d8006 0x239a020c8e70063 0x10447440438132 0x6c021405991de)) (q (w 0x7600e80e901ea 0x362021c03111d1 0x13f4031c5650ada 0x343c47788e70086) (w 0x384c2654043808e 0x19941d180470606 0x10c07580f10de2 0x16400e80030036)))) (q (q (q (w 0xc00e804301ea 0x3484023401d8036 0x234c08888c08087 0x76021801c808f) (w 0x306a021c04711d1 0x7202cca290c7a 0x63a03bc003056e 0x141d882b3016e)) (q (w 0x7400d80770012 0x1fc47340778006 0x23a403b80f501d2 0xd3c13d407b8036) (w 0xc5c5a1832f0ba2 0x1fe1d884950ce6 0x239c472851f0349 0x1ec03b807f0762))) (q (q (w 0x6c4748003003a 0x239c2bb80d48037 0x337c371836c803b 0x2a840ba8d15001e) (w 0x104477819911d6 0x239c29684d9003a 0x2400d86e509ca 0xb54557401d8006)) (q (w 0xd3c0f6874313de 0x15b43398557065e 0x1061d880f505fa 0x280203bc321049d) (w 0x162203dc0f90486 0x26244178ca50cd6 0x2a0203fc7c71266 0x19b455789811d76))))))) (q (q (q (q (q (q (w 0x1bc4021807f0586 0x10e004820f0ce6 0x3a4c223807b14b1 0x10402180f50ce6) (w 0x166c00e88e501ea 0x8200ec0030036 0x4da020c20f0ce6 0x1bc41d18b2d09f6)) (q (w 0x3417b80768087 0x111c03d898c801b 0x1de18184c710aa 0x28146048b5110ad) (w 0xbb46bc82c51d06 0x1ee37881ed0352 0x23ac0a3874105f1 0xf940e288ef00f6))) (q (q (w 0x9da03dc8d31182 0x3aac2b185110076 0x96c1d18021147e 0x23ac075879d0de2) (w 0x2ab403d80430082 0x11cc47386f11182 0x3403b403b91d2 0x152006c44710aa)) (q (w 0x239c474800d0076 0x3600d8003003a 0xa7a00ec3b105ad 0x205c621875b00d2) (w 0x1f1c3e487c31a1e 0x1bc41d18ed7041e 0x7201dc6f10f3a 0x63a00eced70ce6)))) (q (q (q (w 0x55435f82551e12 0xea020c401014a 0x2dc246403b942e 0xeb41918c211c46) (w 0x7b427d86310d16 0x24002859b165a 0x328c78440438de2 0x1742a540778b0e)) (q (w 0x3aac17a86370596 0x142cd8305147e 0x11a02ec00900ee 0x760048027003a) (w 0x98c23089830081 0xec44e78c71069e 0x4441b640418de2 0x1b9400e804111a6))) (q (q (w 0x3400480050b36 0xea00ec0030036 0x75c0df4027804e 0x1d544e88129064e) (w 0x1d643e187730f36 0x3c403b86f10746 0x2dc3ce87b901d6 0x166c378804300ba)) (q (w 0x6c006801d004e 0x33e4474401b8006 0xc006801b003b 0x361b2800390fe) (w 0x1f200dc3770005 0xc013c36503b2 0xfbc01388ec8077 0xea013c8e70006))))) (q (q (q (q (w 0xee473800306ee 0x9c01d801b11b9 0x34460402791d2 0x1c415b88f2801b) (w 0x234a01dc0270012 0x239401d80418036 0xee0048027000a 0x54c19486590655)) (q (w 0x4342ea40438006 0x31ea023c00310d2 0x243202ec53109b2 0x6e42bc805d008e) (w 0xa6c15183f90e62 0x10c1d4804d0532 0x47408b83410b9e 0x17b401d800312b6))) (q (q (w 0xadc006830309ca 0x1c4080400d8bda 0x242f6803b001a 0xadc46b400d8082) (w 0xab42f6803b19f2 0x17b401d8017001a 0xc1bb8009001a 0x24cc2308824801b)) (q (w 0x13941d889d1139e 0x1c44798cf911a6 0x239c00183770012 0xee47380090106) (w 0x10601d8d010005 0x10400480170075 0x1ce425684ea802f 0x7640ea804311fa)))) (q (q (q (w 0xc0c00188f70a6a 0xad46ca8ef08087 0x209c26887750dee 0x170c3f481bd0eb6) (w 0x23cc02181930446 0xc0c4ad8c630b9e 0x9c020800302a6 0x10e01d8505002e)) (q (w 0x4f433b87890225 0x10c46888c70a6a 0x141400b80270006 0x154c39140438076) (w 0x110424f88df1a12 0xe9c56285b7045e 0x7342c88193138e 0x23644718535136a))) (q (q (w 0xc02188d5117e 0x5c0138041001a 0x362006c03b0a0a 0x230c4e78f1908c2) (w 0x54c0b983b118e2 0x1bc401d85050006 0x3400b804111a6 0x5e2b280d8801b)) (q (w 0xc1b2801b0019 0x34372823e801b 0x4344d2401b8012 0x1b8c0a18151009e) (w 0x67c00740278006 0x9c4ce8afb155a 0xc0a184d90a4e 0x23a402a801b0dc6)))))) (q (q (q (q (q (w 0xc2988054804f 0xc013897d004e 0x12e43a440278a0a 0x2b142dc85b708a2) (w 0x26d429a80090dca 0x76401dc5910006 0x14d40a186e316aa 0x1c6c06540418006)) (q (w 0x10402d85071996 0x16440298e15001e 0x5ac00486e5136a 0x76429a801b0286) (w 0xea020c003004e 0x69c71681830e46 0x63402b8d0908a2 0xb940a089b50b22))) (q (q (w 0x10407f8109001e 0xc013853503b2 0x23b46d8800c804f 0x23c040403b9182) (w 0x149c0b5819f001e 0x272409e81cb15f6 0xc29884d917f6 0xec36f800d004e)) (q (w 0xec0c488e900aa 0xa01dc0270006 0x9e01d802706c2 0x5644fd80fb1319) (w 0x1d442c087790b62 0x111c181800302a6 0x13941f788e7001a 0x2401380c7004e)))) (q (q (q (w 0x114479403b8036 0xec004802707de 0x9c473403b8036 0x23ba020ccf9004f) (w 0x1044748003040a 0x364c1ff82e88087 0x107c306896308a2 0x23ac0868a3b171a)) (q (w 0x340cc853b03c2 0x10c00188e90a76 0x6e00d803b0082 0x6c01dc083004d) (w 0x311c228401b8012 0x2a7c0134041855e 0x7401340438012 0x1f541fa40278086))) (q (q (w 0xec4006801b006a 0x3600180270086 0x3400181250035 0xc01d80088007) (w 0x262bc88bc8007 0x23ca006c0031571 0x9e680801b8bbe 0x166c01ac74d0135)) (q (w 0x10e1ba87228077 0xc17740458006 0xc55c88f0808f 0x13e001834a809b) (w 0x146a013c0270099 0xf2413780538006 0xc7c18d86d90b5e 0x15600186df0b8e))))) (q (q (q (q (w 0x20e403680c10d89 0x35a202bc003029e 0x2ddc5d483470096 0xb541188127129a) (w 0x176001843e8097 0xc60f81950815 0x33b4365804480db 0x80c03dc649083a)) (q (w 0x19da03fc00300fb 0x206332894d023a 0x20e00186e50575 0x1f6001807d11e5) (w 0xc1f786e50069 0x1b7c04088ec806b 0x14b408381750162 0x23bc01a859b0912))) (q (q (w 0x10fc46940358006 0xc479807d006a 0xc3a6827c806b 0x20600182ea80fb) (w 0x23e00183ef0075 0x1b9404782cd118d 0x10fc45f408f8006 0xd403f8081011e)) (q (w 0x1c4473800311e6 0x9c43f403591e6 0x1b941f78386811f 0x3b744694099867a) (w 0x1b2401e40a18132 0x2df409c83890676 0xb0201ec003062a 0x29626c841f18fe)))) (q (q (q (w 0xca01ec3d30079 0xe1413b8041029a 0x21940e780030272 0x79410381d712d6) (w 0x23bc46983d3007a 0x23c00180a10132 0xf601a88f3004e 0x31fc55b83cd0921)) (q (w 0x309c37184d9083e 0xef41c480030622 0x28600183110133 0x136427c8c7f19bd) (w 0xc083811b001e 0x2c419c81488163 0x1b8c32480a106ea 0xc479803d1182))) (q (q (w 0x129c12b88948143 0x349434e8b3915d6 0x199401782d5011a 0x191446940b18006) (w 0x23b405088ef0162 0x1c42088c111d2 0xd427285c9007a 0xe1a003c01b0006)) (q (w 0xc25d401b867a 0x80c03d8926806b 0x26a01ec0350006 0x1a1401d407b8006) (w 0x1c4798035007a 0xee001843f0006 0xd401d82cd1229 0x6a01dc003000e)))))))) (q (q (q (q (q (q (q (w 0x26200dc03b004e 0x233c18888f30272 0x6e00180070036 0x136400d852f0701) (w 0x2cc04d401b8006 0x23c2013c00307de 0xe140524007800e 0x6c6ec80068077)) (q (w 0xcdc2ff401b8006 0x1a01ec0030bd2 0x23a204cc0030976 0xd7438f409b8512) (w 0xc1ea40a18006 0xc5a78280814b 0xf4474800b11da 0x6c473808f0132))) (q (q (w 0x21fa003c8f3000e 0x3404473401b808e 0x23e67c8006807b 0x92418081e50675) (w 0x60428e82130682 0xf5c25583a70756 0xc37889891cb6 0x7644a885b68133)) (q (w 0x118c22884b30a76 0x14ec4c88b8d0006 0x2c6001808f11d2 0x1d2429d81d91b25) (w 0x114400387030162 0x14ec4c88b8d08c6 0xf4001808f11d2 0x5ec0d6403d90fe)))) (q (q (q (w 0x1b0c4b58209048a 0xc0429583570676 0xd042bc8429023a 0x1364499880b068e) (w 0x71460f8139000e 0x23e001821b070a 0xc058cb7310fd 0x1d1409c806c8167)) (q (w 0x307c020406d8006 0x2cc01e40b78006 0x2f66fb8cb6807b 0x2e940db84ab05b9) (w 0x23b4741805d11a6 0x239c47480550de2 0x1a02ac8ef000e 0x17446940bf9a1e))) (q (q (w 0x2fc474813f0183 0xb745d2405580aa 0x1bc40db84ab0eda 0x15602a803c817f) (w 0x7602a801d000d 0xcea02ac2cd11cd 0x72062c3010272 0x23b2064c00300aa)) (q (w 0x85423883470be6 0x32e09386f10e56 0x3244778007083a 0x31436040c9807a) (w 0xb9c1338817100e 0x2ea43ce83a70756 0x1ebc4998a2f1a1e 0x80c27285c90de2))))) (q (q (q (q (w 0x235a062c003000e 0x31400182cd00ba 0x32c21388ec818b 0x1c062812709b6) (w 0x23c401e801d0192 0x2e1c78a88b4803b 0xb24476880b0d3a 0x153449940c5879e)) (q (w 0x326378869d170e 0x1c06285ed0592 0x23a425f8e56818b 0x6dc0d988e710ca) (w 0x24241668912819f 0xc06281b7019e 0x2b9c47640c59396 0xc02a88e8819f))) (q (q (w 0x7406281b700ab 0x184c47640c5807a 0x32e00383330196 0x314065804b11dd) (w 0x27d2025c01d007a 0x23c47640c588b2 0xec1c4408f91a6 0x239c047800311ce)) (q (w 0x9ba01dc01d0096 0x10e4048849d0cfa 0x164c25a80a702ee 0x2dc1e582370322) (w 0xc0f18139183e 0x25ac0e9806c811f 0x23b467c831f11d2 0xccc00388ef11a6)))) (q (q (q (w 0x16946b840918006 0x1bc45128581125e 0x8c44a18dc4814f 0x24bc58c8add0432) (w 0x23b447488d3011e 0x1dc053868509ca 0xccc09382550122 0xec025801d000e)) (q (w 0xc588401d807a 0x12e001835a8077 0x1dcc19f407790fe 0x7600e88c0811f) (w 0x24600182cd1189 0x15c741848f10c9 0x23b402a88d30de2 0x191441c800711ce))) (q (q (w 0x1a02bc0030272 0x23bc0018839050a 0x2ba02bc01d00ae 0x20e44768d7f170e) (w 0x15c003802f0592 0xc01e801d0102 0x104042805e814f 0x61411980ab087a)) (q (w 0x4e40c5817704de 0x106001814b038e 0x17e4e786a313a1 0xe9c3238041001d) (w 0x2e1c55681c700be 0x20e40a985c90d3a 0x4e418883570a0a 0xc003802f0592)))))) (q (q (q (q (q (w 0x23ba020c68511d2 0x29c02088ed1a1e 0xf400e80811072 0x234c001800700ae) (w 0x76001801d0c8a 0xf644489491115 0x72020c2950039 0x239a02bc0030976)) (q (w 0x3443f40418082 0x216001838080bf 0x33e400e82510d8e 0x25ba053c041000e) (w 0x139405385390136 0x29e020801d0dca 0x740058ab90079 0xc05380070de2))) (q (q (w 0x4e430680bc807b 0x24cc74d857910de 0x7400583331222 0xc0038cf9024e) (w 0x1c29c809a800f 0x15c020801d007a 0xc6ec40079182 0x1c06e801c807b)) (q (w 0xd2c00e40078006 0x10a003c003000e 0xc3248ced0d96 0x1062f5816e803b) (w 0x23cc158804389ae 0x1c1778881003a 0x76001841d0406 0x1cbc2a3871d0e41)))) (q (q (q (w 0x1c1f7874d06ea 0x8aa02bc00310f6 0x15c47982b10982 0x1c17788811116) (w 0x10a02bc0030b36 0x1ebc14b40438006 0x15a04dc703139e 0x24ca00ec8e7003a)) (q (w 0x3a0c28140098012 0x1bc452686af1bd6 0x23cc47285691802 0x15e47680070d0a) (w 0x324153859f0111 0x24cc39584ab0cc6 0x17b434280070de2 0x230447980570006))) (q (q (w 0x2c4c3954057803a 0x29e00388e48113 0x10c4097878d0ff9 0x19bc2f7830b0fa6) (w 0x29344058341068e 0x2d6419d40ab8436 0x1924001870106ea 0x8f40548ee2815f)) (q (w 0xdd438081c90baa 0x3c03980a98006 0x3c141c280af0412 0x1924055886f06ea) (w 0x222039c00319aa 0x1bcc3538663066a 0xc003864900e6 0x226614826e80e7))))) (q (q (q (q (w 0x7402b80731181 0x19e41ba808880af 0x1f3c0b740738de6 0x1c479873d0ad2) (w 0x15e02b88e68113 0xc7c044864900e5 0x70c2a386831112 0x22044418cd510b6)) (q (w 0x166c003805710f6 0x37a02bc003003a 0x15a40b789891802 0xeac01088ee80e7) (w 0x23cc378809b0956 0x5942284089800e 0xf1c11e8d030bba 0xf8c1ba87010c76))) (q (q (w 0x248404dc0030b8e 0x166c3a680ab10e2 0x15c1f78cd50112 0x26c06740af803a) (w 0x22466a80af10ca 0xfbc02b859b0e9a 0x1c0c156887f003a 0x230402b80070112)) (q (w 0x106020881e803b 0x15e00180b111a5 0x2260018b7311a5 0x37a200ec87f003a) (w 0x199442f85830b3a 0x194c1a287528137 0x1aec21884ed0fee 0xc942fb85830092)))) (q (q (q (w 0x199410d885f0186 0x1c67c82ac8093 0xb8200ec01d0a0a 0x2f8c71540af99f2) (w 0x1a7c1c8808d0436 0x6dc1fc83f7172e 0x165c3b740b190a2 0x1b0c32a811508a2)) (q (w 0xdfc31d8d03078e 0x1c1c28b7d06ea 0x199416d40b78006 0x1f445cc822700ce) (w 0x30f440787b70eaa 0x2346e18be31822 0x159c5ba83910ef2 0x19e00182750ad2))) (q (q (w 0x3b45a987d105b5 0x160c22a80b50f46 0x48c03385a90b5a 0xfdc5d48be704ea) (w 0x6dc1fc86870026 0x2c205ac0a700cf 0x182c0db83f905aa 0x29c05a83cf180e)) (q (w 0x74058c8c1036e 0x16b42be80c4816b 0x238a05ecbe30b52 0x1fe03f8003087e) (w 0x30e05a80a70ad2 0x1fc00186f10081 0x29c101841d0186 0x3c82020c003016a))))))) (q (q (q (q (q (q (w 0x35cc5a48c231822 0x23ca03fc3cf148a 0x1cec1c340c38ad2 0x54c0618781132e) (w 0x10400e80b5014e 0x1afc5c540418006 0x27d422e8dd509e2 0x5bc05e8b510eda)) (q (w 0x172447986f104fe 0x10400e80a70d0a 0x3b7405a88d28083 0x2ffa020c8c10082) (w 0x25ac2a380330a16 0x53421d82f10dfe 0x3c04f800716fa 0xf4c0e281030afe))) (q (q (w 0x1fcc26040338006 0x2374344842d0eaa 0x343c4c4821f1006 0x18dc12d8ba916a2) (w 0x273c0b786f10c72 0x166c13688e311be 0x104053805d0006 0x1fa04fc01d016a)) (q (w 0x1fcc3aa407f980e 0x18dc3448803085a 0x26243b6821f11de 0x5bc13f8ba916a2) (w 0x30c47986f1139e 0x7405a8041014e 0x2da04fc003013e 0x2de00380bb0e9a)))) (q (q (q (w 0x80c0a9859b087e 0x2edc3b740bd8006 0x195410483850d86 0x18ec05b87211a06) (w 0x1e0400380bb0e9a 0x6d403f40b78006 0x219203fc5670ac2 0x239c019c8ed0066)) (q (w 0x3440a9859b00fe 0x158438185670136 0x54c05b88ef0b92 0xcc469407f8b36) (w 0x3440a9859b0092 0x2f403f88ef13ee 0x7405380b50082 0x29c04f838b013e))) (q (q (w 0xc55c801d9182 0x307a019c0b110fe 0xf446940418006 0x2200ec033003a) (w 0x23cc72d88f50a6a 0x1c44083d905de 0x1c00e88f70006 0x1c17788808067)) (q (w 0x1bcc15640498006 0x1ce4050826f0cf2 0xc18f800711e6 0x84c66189e880ff) (w 0xecc0c0851d0322 0x24cc24183a70756 0x2dcc46a898907ae 0x23f447d86130b8e))))) (q (q (q (q (w 0x1c00e88f703b2 0x12403f80030e02 0x23f447b803311f6 0xce00e80071102) (w 0x11c44287390ddd 0x1912024c003003a 0xc19d409b8006 0x2860018138813f)) (q (w 0xcda058c003021d 0xc1db40b58006 0x2ee00181f6816f 0xc4a05ec0030621) (w 0xc0fd40c38006 0x32e0018208818b 0x264a068c00306e9 0xc12c40d58006))) (q (q (w 0x36e001899481af 0xe1203cc00300f1 0xc3e040dd8006 0x39e00183c481c3) (w 0xe62074c00316e9 0xc1ec40eb8006 0x3c60018e2681df 0x2d8a07ac0030835)) (q (w 0xc16640f98006 0x3fe001812a81f7 0x112a080c0031989 0xc22641038006) (w 0x41e0018292820b 0x119a084c003054d 0xc1c4410d8006 0x446001831e821f)))) (q (q (q (w 0x2642089c0030e01 0xc08a41178006 0x46e001857e822b 0x80a092c0030b19) (w 0xc5b9412b8006 0x4be0018200825b 0x332017c003005d 0xc32340cd8006)) (q (w 0x4ce00181568263 0x222a001c003003d 0x7e4798049008e 0x8d4442897d0d05) (w 0x23cc00e800701de 0x12600f803309d2 0x1a0a09ac00d124d 0x222c48481378a6a))) (q (q (w 0x7400f80491226 0x2f9200fc03309d2 0x15b42b289ef13ea 0x19c433784ab0086) (w 0x4ac37885c91312 0x126019801f083a 0x11c024805d10f9 0x4e600e88e88093)) (q (w 0x93209dc11310a5 0x12ac1b9414185a6 0x2934338866f0682 0x1b9400289990de2) (w 0x4b402681438436 0x12409c8137000e 0x126a00fc033003e 0x3c5425586bf0612)))))) (q (q (q (q (q (w 0x86c40583410d5e 0xaf412640498de2 0x104615840b1b5a 0x21fa09bc74503be) (w 0x1d8a00fc8ef003e 0x1fc476414580a6 0xeac1d9854080ff 0x51e1eb89331312)) (q (w 0x44c1268d1b068d 0x51c15f821303b2 0x2efc065839a8293 0x14d409e859115f6) (w 0x52e36f831b0c26 0x1fc02385350291 0x23720a4c01f0272 0x4b400f81490296))) (q (q (w 0x79404f41498272 0xafc10983a70492 0x239a0a5c14707ae 0x52601980050292) (w 0x62c00780e5141d 0x9bc03c80c30262 0x171c58282170876 0x1e636f86130222)) (q (w 0x1e2a072c1490099 0x2f94228856d028a 0x192c241816f1cde 0x42425589330c5e) (w 0x171c00389890cc6 0x1b7c18d86f10222 0x38d4519823a8213 0x378422841458c12)))) (q (q (q (w 0x2604137857900a6 0x1040a286630cf2 0x35c3a286df03be 0x220c18d810910fa) (w 0x444309888d000a 0x394444800b0b8e 0x4e400f803300fe 0x1644665853e80a7)) (q (w 0x3440ec8535027a 0x4e4002890900ff 0x2c49380331116 0x396029801f1242) (w 0x13fc0a5811d1825 0x14fc00880b1008e 0x1bc449984ab0af2 0x14d436f80e511e6))) (q (q (w 0x249c46f80051212 0x2484445800b025a 0xcc00f813900a6 0x1bdc2a4872c8023) (w 0xce07788f2803f 0x18c02140538272 0x14c00e800711ca 0x10e282812b083a)) (q (w 0x1e421d8115001d 0x1244764053960a 0x1c2e488e50212 0x10e09c80430066) (w 0x2a02024c007086d 0x1afc0aa80639baa 0x12203cc341068e 0xd447840e58086))))) (q (q (q (q (w 0x239a08ac0e50213 0x2c47680110666 0x10c072811511e2 0x238a072c0c10087) (w 0xa447940ef81de 0xa6021813901de 0x19bc09986bf00c5 0x262449983470682)) (q (w 0x1724053821b0de2 0x440728505003a 0x84402940638052 0x74c38180dd026e) (w 0x234c476811112d6 0x3940a9802900c6 0x4600881390086 0x2662014c0cb013d))) (q (q (w 0x1240b680070116 0x230447780430022 0x10e180809e8023 0x32e42ad822100dd) (w 0x37ba029c0110cca 0x20ac41987530f46 0x17d423e86030b12 0x48c35a86b70dee)) (q (w 0x25343958ba9134e 0x8c47940638cca 0x141402980c08047 0x34c1a1405391da) (w 0xc241d58b350f32 0x27a045c78b0892 0xa0c068826f0186 0x7fc770886503a2)))) (q (q (q (w 0x4e400888d311e6 0x108c0158cc30e4e 0x49409585e508da 0x109c02e801b000e) (w 0xd02015c0530b8e 0x41c73f83010422 0xac381865f04d2 0x1c9c2f2812508da)) (q (w 0x14c2e386df084e 0x4434280070256 0xac06780108057 0x136026887e80a7) (w 0x15c45df8afb0209 0x1b7c2e3813d0b22 0x141400e887f12fa 0x30e47980530272))) (q (q (w 0x30c065c153070d 0xfbc01580530016 0x33e00588f08187 0x8a069c11f1d15) (w 0x14fa061c01d0186 0x21fc08085350052 0x15e41f788ed0196 0x153c3608301074e)) (q (w 0x27440b833f01be 0x3a941fc83ab05ce 0x1d24499866d0af2 0x1a142e486e51312) (w 0xb541f787030272 0x30c378802b1292 0x33c02940298022 0x19ac54040298052))))))))) (q (q (q (q (q (q (q (w 0x1d3a065c9891266 0x3c016836b0206 0x171c21d843501ea 0x3754065402d81ba) (w 0xd041a386bf0266 0x10401640cb8de2 0x32c108861103a6 0x141400e89890cc6)) (q (w 0x21fc36f85c70de2 0x239401488d3025a 0x172401580c3000e 0x44342813900a6) (w 0x1b5a014c049003b 0x7401480a7030e 0x28a008c8c10022 0x46c007814d035e))) (q (q (w 0xa1c5be80d11bee 0x760e8859101ba 0x42014c0810021 0x1c8a015c87f0096) (w 0xbc1fb871d074e 0x151c47786490022 0xac0a78153000e 0x23ba003c8f30022)) (q (w 0xfe2003c0070066 0xa416a8011005e 0x15b43ca4007800e 0x3b43ad861709a2) (w 0x36d40a3402d8b92 0x3143f687c7005a 0x172460387c30f56 0xac34e8b870592)))) (q (q (q (w 0xa4008802f014e 0xb54032802c8067 0x1eac3f680c50066 0x1a7460387c30f8e) (w 0x172401582c9170e 0xa400880a7005e 0x239c008804f000e 0x4402780a70376)) (q (w 0x23540968880800f 0x26c025887c8053 0x26c00388d28057 0x340443f40078022) (w 0x23ca008c8e711ca 0xb600380eb017e 0x16b2019c00711d5 0xcc2e987610d1a))) (q (q (w 0x1db40db813f0be2 0x3a437c8dc3011a 0xfdc5f38b5104ea 0x10340db80eb07f2) (w 0xb4381810f000e 0xb600888f11182 0x1c0db80eb0031 0x1e5c2e1813e8033)) (q (w 0x1be43bc8be30032 0x2d44091827501d2 0x4c1fb8ba917ce 0xb44724013974a) (w 0x241405f80128033 0x6dc00c88c51216 0x234c003801101d6 0x1c06880e68023))))) (q (q (q (q (w 0x4600888e88027 0x6603b80eb0101 0x23a4008802d800e 0x3ac45f280208023) (w 0x20c47940218c62 0x1c34288870042 0x1ba024c0111a02 0x19a45d2866505a2)) (q (w 0x14e0db80eb027e 0x4402488c1000e 0x3446d7404991e2 0x724010890101aa) (w 0x23e43428bf310ce 0x14c4404065800e 0x12447f88c300ca 0x1c00886850e9a))) (q (q (w 0x14e03d88f28093 0x23d400389050042 0x44342874d0092 0x12668088848043) (w 0x1bc457983a701cd 0x21ac03e89170386 0x240c26c80491dc2 0x1a14010890f11ee)) (q (w 0x4646980070022 0x46008802d11d1 0x3c2010c04b1105 0x1f141a3824d007e) (w 0x51c3b6819b0426 0x1bc42b4870b0006 0x5a405440038156 0x70409e88650276)))) (q (q (q (w 0x33544798b7d01ba 0x46c056402d91de 0x70c07e84510126 0x216c44480d116fa) (w 0xc479802d1116 0x442728cd50156 0x23a446080070036 0x1c0808dae8007)) (q (w 0xfe41d388f30362 0x11c16a8ea500e6 0x2d4400186850e9a 0xe474887f0022) (w 0x1c07580671181 0x23c4008800311d2 0x23a4003801911a6 0x4602e800391ce))) (q (q (w 0x1c00180eb0165 0x2da001c8e90022 0x2d242e587df077e 0x36427f854f1de6) (w 0x31bc385827f1266 0x465de86f1139e 0x1ac60180d3191d 0x200c3d28119037e)) (q (w 0x284c74740198892 0xd4001402d8826 0x124075805e8093 0xe47480070006) (w 0xc02380af1119 0x233a024c0030706 0x20406340658096 0x20446740678a0a)))))) (q (q (q (q (q (w 0x126001804900ce 0x16ac247856317bd 0x6dc2d28be31b2e 0x234c37880030b02) (w 0x12601a80490036 0x19e00185d711c9 0x832035ccf90005 0x11404f81310ca2)) (q (w 0x34400986cd0daa 0x36c49381c1000e 0x2234001807109d2 0xc02488f300e2) (w 0x6dc27480948027 0x6dc2c0889316a2 0x238403888e2808b 0x79c0018013008a))) (q (q (w 0x23ba009c06b0006 0x1ac00988f3014a 0xb84446401380ce 0x9e0388026808b) (w 0x12604d80c7119d 0x249a013c02711e5 0xc009802717e2 0x1be146809e804f)) (q (w 0xa013c06b004d 0xc67c802703ce 0x383a009c0130496 0x16040db8ba5150e) (w 0x14a013c0130006 0x14e00986850e9a 0x11c0f480e91d49 0x1cb45a886b5072e)))) (q (q (q (w 0xb8477485750ef2 0x235447f88f9004e 0x13a4009858100a6 0x202013c0070006) (w 0x1ac01340539396 0x1a1407f88f2804f 0x1ae00380270026 0x1ac00581a311d9)) (q (w 0x19c0018013004e 0x4b41c180448027 0x141402480030026 0x4c01e80130006) (w 0xe474800319f2 0x2f4436084d310b1 0x4e3ad80e103de 0x13546df850f0865))) (q (q (w 0xa013c1290242 0x1e41fc404581f6 0xc2cd8be70546 0x1bc439589330906) (w 0x2642c389328093 0x138c1128bee80cf 0x222a035c73911ce 0x1ae03589091a02)) (q (w 0xc07d80471105 0x8741b9834080e3 0x24cc4c484830436 0x1ce01986f11666) (w 0xd040f280a10085 0xfc41d382130492 0x1cc06483d7028e 0x23cc37880711666))))) (q (q (q (q (w 0x10e019800300d6 0x10c04880450041 0x14d461b40218006 0x1fc49040438e72) (w 0xc29a86830086 0x1ae02d888a808b 0x239c479801b008a 0x10c00140458006)) (q (w 0x10c02588cc8087 0x23cc473804500d6 0xfc4c540438006 0x9341248341002a) (w 0x16ec15f80158426 0xcc0218009028e 0x2402588c08013 0x2602380030a6a))) (q (q (w 0x3242dd83f10029 0xfbc0a18425028e 0x11c02186f11666 0x8400488f50066) (w 0xfe025838e802b 0x21fc0108009002a 0x15c468684508013 0x14d40c68a191246)) (q (w 0x4f40e68591010e 0xcc00189b50852 0x19200ac135008e 0x50200ac015001a) (w 0x189c0e8885b1b5a 0x2c444821b0b22 0x223401a804f10f6 0x2447380151116)))) (q (q (q (w 0x2202004c0890006 0x18f40b7856d01f6 0x2443f40158006 0xc02d88f28013) (w 0xefc129819c8043 0x133c00f85c301e6 0x2ef404581471502 0x120c001859b0092)) (q (w 0x1bc425589891266 0x7e00480331752 0xc00f80fb11c9 0x3ec461401f8042) (w 0x20446040438006 0x159430b4045803e 0x1265de83590d62 0xc021851f11c9))) (q (q (w 0x1f1c02481468087 0xbc5c3869d180e 0x2ccc02280431182 0x1bc400f80330012) (w 0x166c011401f8042 0xc2010c01f0006 0x42018c003003e 0x2ef4001859b002e)) (q (w 0xc406080330012 0x142004c01f0042 0x264738009003e 0x39c4b586d500dd) (w 0x284020806d0322 0x23ba008c00703a6 0xc07b88f10012 0x5e31e8e9c8013))))))) (q (q (q (q (q (q (w 0x26477800911cd 0x17cc04b842b0429 0x49c4a6834716ee 0x16ea00fc505018e) (w 0xcc00481270fce 0x2400f88c10043 0x6c02e88d30102 0xdc479401b91e2)) (q (w 0x22018c009003f 0xe1c08b88c100ce 0x6c018807707de 0x1844bd816a806f) (w 0x47410980d5049a 0x51c2c383ab0302 0x24cc212872b0b76 0xc002859b1cb6))) (q (q (w 0xcc00486f11666 0xdc44081cd007e 0xc400180050a0a 0x4a01bc0090036) (w 0x1641598df10a12 0x2437880330b86 0x58a009c7c70f86 0x9c3aa80690076)) (q (w 0x1f243e18d390ffa 0x4c00280278252 0xbc094869d170e 0x2401986f11666) (w 0x1b5407340138042 0x8400988c08077 0x4e00d8031006e 0x832008c01111a5)))) (q (q (q (w 0x6e098809f051a 0x642008c0110005 0x6e00380a10036 0x14009801111c9) (w 0x6a008c8f10012 0x17c00840138daa 0xc601a80108043 0x44005833311d9)) (q (w 0x230401080090062 0x2402780108013 0x2d40b3400991de 0x8657380088023) (w 0x2c434080250219 0x4f401088ed177e 0xfbc0e68535008e 0x239c43f80030b22))) (q (q (w 0x11ac262402191e6 0x16dc09d8ac5021a 0x4f44da811301ba 0x21ec2c881cd0a6a) (w 0x1a140018021118a 0x16e2010c8f30012 0x11c16a83f90362 0x14d400489330af2)) (q (w 0x1a1438187490006 0x8447383ef0012 0xeac1d98e42804b 0x54499866d0cd6) (w 0x18c40b7898913a2 0x840128883110e 0x21fc02580070012 0x1082006c87f001a))))) (q (q (q (q (w 0x3c097803917f2 0x2494143807501ea 0x2394031859101ba 0x1d2443a80fb03ba) (w 0xfbc34280030b36 0x1c00680091dc2 0xc00e8864801f 0x3c0048ee107de)) (q (w 0x54c1c388c1001a 0x3a9a006c3ef001a 0xb9c4198589147a 0x2624336866b084a) (w 0xc2cd8d0f1266 0x1c00680090d0a 0xbc0298008801b 0x154472400d801a))) (q (q (w 0xd42ac80e2801f 0x2c004868511e6 0x1c00185330db6 0x766878008802b) (w 0x3400a800b11da 0x56469800d91ce 0x863ac87a70175 0xc2cd800d0045)) (q (w 0x5602e80148047 0xb2012c00d00ad 0x5c737801901e6 0x388c00680030b36) (w 0x2401186f10c62 0x94001859b001e 0x3e46080150066 0x234a00acb4d0011)))) (q (q (q (w 0x36007800d0136 0x32007c03b0035 0x40cb4017803e 0x30842e980210d7a) (w 0xecc3368df11452 0x27444c489330756 0x1bc4006863102de 0x23ac00b80091a1e)) (q (w 0x2740474001800e 0x161475283f90756 0x24cc557866d0af2 0xc00082d51312) (w 0x1a141f78749001a 0x1b9400b87030012 0x6604080019182 0x12c44080a1013d))) (q (q (w 0x9c3db822903ca 0xeac34e8d0f0f86 0xb543bf83fb074e 0xcf405e802f0032) (w 0x3400280090002 0x17446d4001802e 0x176200cc0070002 0x166c2b780f91452)) (q (w 0x1c4c7118003000a 0x3400b86310de2 0x49c12a838d0012 0x2431889d10002) (w 0x22fa00fc00d002e 0x6406b801f00ba 0x148410a40198002 0x3344648d0f1232)))))) (q (q (q (q (w 0x6400086e50d0a 0x1c00b800d0012 0xa40e3800e8043 0xe9c0068003000a) (w 0x1c0048017167e 0x400c8021003e 0xe3c0ef800e800b 0x2cfc1d38005117e)) (q (w 0x2400180190042 0x400b800d0a0a 0x26c46d4005800e 0x3e00380050002) (w 0x2e200cc0810009 0x6c04f81dd03ca 0x24001809b0142 0x26c4cc401b817a))) (q (q (w 0x1b94282802b0036 0x2cfc1d380050002 0x5c0068019001e 0x1608480018012) (w 0x23c2007c0010099 0x1cd400840178002 0x1a141c385390d36 0xfbc00380030012)) (q (w 0x460078153000a 0x2141d381c70025 0x14e44798009167e 0x1400880330006) (w 0x140078153070e 0x79c006400387de 0x1c5c3368c78800b 0x161c00483ab0b32)))) (q (q (w 0x2cfc00689330b0a 0xcc00e88fb0216 0x14378800b0012 0x2382001c003002e) (w 0xd4001800100ba 0x236c00a88dc800b 0x5c00580050006 0x1600b803d000e)) (w 0x14467803d117d 0x5a000c0010006 0x1009e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h31 h36 h44 h52 h58 h59 h63 h64 h78 h92 h100 h110 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u79 := (R (R (R Z3969 u15 15) u36 36) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695528 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,(R u1 Z3 1),(R u1 Z3 1)⟩,Z923,(R u92 Z1643 92),Z2630⟩,⟨⟨(R Z190 u100 100),Z3929,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1102 u150 150),(R u37 Z1971 37),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨Z489,Z4122,Z489,Z489⟩,Z1235,(R (R Z2168 u110 110) u122 122),(R (R Z3155 u117 117) u127 127)⟩,⟨(R u78 Z702 78),(R u92 Z1442 92),(R u63 Z2388 63),Z3420⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3743,(R u1 Z45 1),(R u1 Z45 1)⟩,Z954,(R (R Z1759 u97 97) u100 100),Z2686⟩,⟨⟨Z332,Z4027,Z332,Z332⟩,(R u21 Z1141 21),Z2019,Z2896⟩,⟨⟨Z516,Z4150,Z516,Z516⟩,Z1293,Z2217,(R (R Z3207 u110 110) u122 122)⟩,⟨(R u79 Z765 79),(R u85 Z1490 85),Z2444,Z3472⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R u1 Z91 1),(R u1 Z91 1)⟩,Z990,(R (R Z1814 u97 97) u100 100),(R Z2775 u53 53)⟩,⟨⟨Z400,(R (R Z4053 u36 36) u100 100),Z400,Z400⟩,Z1188,(R Z2058 u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z547,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R Z2271 u100 100),Z3308⟩,⟨(R u79 (R u78 Z804 78) 79),(R u78 Z1529 78),Z2488,Z3519⟩⟩,⟨⟨⟨Z141,Z3902,Z141,Z141⟩,(R u21 Z1044 21),(R u37 Z1913 37),(R Z2804 u117 117)⟩,⟨⟨(R u65 Z446 65),Z4076,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1214,(R u121 Z2106 121),(R u121 Z3040 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u92 Z1426 92),Z2330,Z3328⟩,⟨Z822,(R u79 Z1582 79),Z2586,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,Z929,(R u92 Z1651 92),Z2642⟩,⟨⟨Z247,Z3933,Z247,Z247⟩,(R u85 Z1106 85),(R Z1983 u167 167),Z2863⟩,⟨⟨(R u78 Z496 78),Z4129,(R u78 Z496 78),(R u78 Z496 78)⟩,(R u57 Z1248 57),Z2183,Z3178⟩,⟨(R (R u78 Z719 78) u110 110),(R u92 Z1446 92),(R Z2404 u15 15),Z3427⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3749,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z962 u17 17),Z1765,(R Z2697 u100 100)⟩,⟨⟨Z336,Z4034,Z336,Z336⟩,(R u85 Z1157 85),Z2026,Z2906⟩,⟨⟨Z528,Z4163,Z528,Z528⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2221,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u79 Z773 79),Z1501,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3489⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3818,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2790⟩,⟨⟨Z404,Z4057,Z404,Z404⟩,Z1193,(R Z2063 u100 100),(R u121 Z2938 121)⟩,⟨Z554,(R u92 Z1368 92),(R u37 Z2278 37),(R Z3312 u127 127)⟩,⟨(R u79 Z808 79),(R u78 Z1536 78),Z2541,Z3525⟩⟩,⟨⟨⟨Z155,Z3908,Z155,Z155⟩,(R u85 Z1060 85),(R u101 Z1934 101),Z2813⟩,⟨⟨Z459,(R (R Z4105 u36 36) u100 100),Z459,Z459⟩,Z1218,Z2135,(R u92 Z3096 92)⟩,⟨(R u92 Z611 92),(R u92 Z1430 92),Z2341,Z3359⟩,⟨Z896,(R u79 Z1591 79),(R Z2592 u122 122),Z3632⟩⟩⟩,⟨⟨⟨⟨Z35,Z3694,Z35,Z35⟩,Z936,Z1730,Z2646⟩,⟨⟨(R u78 Z287 78),Z4017,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1110 85),(R u101 Z1988 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z500,Z4134,Z500,Z500⟩,(R u121 Z1265 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3182 u64 64) u190 190)⟩,⟨(R (R u78 Z723 78) u110 110),(R u21 Z1456 21),(R u79 Z2415 79),Z3443⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,Z972,(R (R Z1787 u33 33) u36 36),Z2764⟩,⟨⟨(R Z349 u69 69),Z4040,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1167 85),(R Z2036 u36 36),Z2910⟩,⟨(R Z538 u15 15),(R u92 Z1316 92),Z2253,(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z777,Z1513,Z2468,Z3496⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3824,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 Z1017 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2794⟩,⟨⟨(R u1 Z414 1),Z4063,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1197,(R u57 Z2074 57),(R u121 Z2942 121)⟩,⟨Z558,(R u92 Z1374 92),(R u37 Z2290 37),Z3318⟩,⟨(R u79 Z812 79),Z1541,Z2560,Z3550⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3914,(R Z165 u36 36),(R Z165 u36 36)⟩,Z1076,(R u101 Z1941 101),(R u63 Z2824 63)⟩,⟨⟨Z473,(R (R Z4111 u36 36) u100 100),Z473,Z473⟩,Z1222,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u92 Z1434 92),(R Z2352 u14 14),Z3380⟩,⟨Z900,Z1620,Z2607,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3703,(R u1 Z40 1),(R u1 Z40 1)⟩,Z944,Z1755,Z2678⟩,⟨⟨(R u78 Z293 78),Z4023,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1129,(R u101 Z1998 101),Z2887⟩,⟨⟨(R u78 Z504 78),Z4141,(R u78 Z504 78),(R u78 Z504 78)⟩,(R u121 Z1277 121),Z2205,Z3193⟩,⟨(R u79 Z757 79),(R u85 Z1481 85),(R Z2429 u127 127),Z3449⟩⟩,⟨⟨⟨Z87,Z3769,Z87,Z87⟩,Z982,Z1810,Z2768⟩,⟨⟨(R Z375 u136 136),Z4046,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1171 85),Z2051,(R u57 Z2925 57)⟩,⟨(R u79 Z543 79),(R u92 Z1328 92),Z2261,Z3304⟩,⟨Z797,(R Z1523 u14 14),(R Z2484 u110 110),Z3503⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 Z1030 92),(R u37 Z1908 37),Z2798⟩,⟨⟨(R Z429 u137 137),Z4070,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1202,(R u121 Z2093 121),(R u121 Z3027 121)⟩,⟨Z570,(R u92 Z1422 92),(R u101 Z2317 101),Z3323⟩,⟨(R u78 Z816 78),(R u78 Z1545 78),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3560⟩⟩,⟨⟨⟨Z178,Z3923,Z178,Z178⟩,(R u21 Z1081 21),(R u37 Z1960 37),Z2839⟩,⟨⟨(R Z480 u14 14),Z4116,(R Z480 u14 14),(R Z480 u14 14)⟩,Z1226,Z2158,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u92 Z1438 92),Z2382,Z3413⟩,⟨(R Z906 u17 17),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R u1 Z5 1),(R u1 Z5 1)⟩,Z924,(R u92 Z1644 92),Z2636⟩,⟨⟨(R Z191 u100 100),Z3930,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1103 85),(R u37 Z1972 37),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R u78 Z491 78),Z4124,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u57 Z1239 57),(R (R Z2169 u110 110) u122 122),Z3158⟩,⟨(R u78 Z703 78),(R u92 Z1443 92),(R u63 Z2390 63),Z3422⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3745,(R Z61 u130 130),(R Z61 u130 130)⟩,Z956,(R (R Z1760 u97 97) u100 100),Z2688⟩,⟨⟨Z333,Z4030,Z333,Z333⟩,(R u21 Z1142 21),Z2020,Z2899⟩,⟨⟨Z520,Z4151,Z520,Z520⟩,Z1294,Z2218,(R (R Z3209 u110 110) u122 122)⟩,⟨(R u79 Z766 79),(R u85 Z1493 85),Z2450,Z3473⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,Z992,(R u37 Z1873 37),(R Z2776 u53 53)⟩,⟨⟨Z401,Z4054,Z401,Z401⟩,Z1189,(R Z2059 u100 100),(R u121 Z2935 121)⟩,⟨Z548,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R Z2273 u100 100),Z3309⟩,⟨(R u79 (R u78 Z805 78) 79),Z1530,(R u57 Z2490 57),Z3521⟩⟩,⟨⟨⟨Z146,Z3903,Z146,Z146⟩,(R u21 Z1046 21),(R u37 Z1914 37),Z2806⟩,⟨⟨(R u65 Z449 65),Z4077,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1215,(R Z2112 u97 97),(R u121 Z3041 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u92 Z1427 92),Z2332,Z3351⟩,⟨Z823,Z1584,(R Z2588 u122 122),Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z930 u81 81),Z1656,Z2643⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z3936,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u85 Z1107 85),(R u101 Z1985 101),Z2869⟩,⟨⟨(R u78 Z497 78),Z4130,(R u78 Z497 78),(R u78 Z497 78)⟩,(R u57 Z1251 57),Z2188,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R u78 Z720 78) u110 110),Z1447,Z2409,Z3428⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3752,(R u65 Z65 65),(R u65 Z65 65)⟩,Z968,Z1782,(R Z2698 u100 100)⟩,⟨⟨(R u79 Z343 79),Z4035,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1158 85),Z2031,Z2907⟩,⟨⟨Z532,Z4165,Z532,Z532⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2222,(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨(R u79 Z774 79),Z1504,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3491⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3820,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1889 101),Z2791⟩,⟨⟨Z405,Z4058,Z405,Z405⟩,Z1194,Z2064,(R u121 Z2939 121)⟩,⟨(R u79 Z555 79),(R u92 Z1369 92),(R u37 Z2281 37),(R Z3314 u127 127)⟩,⟨(R u79 Z809 79),(R u78 Z1538 78),Z2547,Z3545⟩⟩,⟨⟨⟨Z158,Z3909,Z158,Z158⟩,(R u85 Z1062 85),(R u101 Z1935 101),(R u63 Z2814 63)⟩,⟨⟨Z462,(R (R Z4106 u36 36) u100 100),Z462,Z462⟩,Z1219,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u92 Z3097 92)⟩,⟨Z613,(R u92 Z1431 92),Z2343,Z3372⟩,⟨Z897,(R u79 Z1596 79),(R Z2593 u122 122),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3696,(R u1 Z37 1),(R u1 Z37 1)⟩,Z941,Z1732,Z2674⟩,⟨⟨(R u78 Z288 78),Z4018,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1111 85),(R u101 Z1995 101),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z501,Z4137,Z501,Z501⟩,(R u121 Z1268 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u79 Z753 79),(R u21 Z1464 21),(R u79 Z2417 79),Z3445⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3757,(R u65 Z69 65),(R u65 Z69 65)⟩,Z979,(R (R Z1788 u33 33) u36 36),Z2765⟩,⟨⟨Z371,Z4041,Z371,Z371⟩,(R u85 Z1168 85),Z2045,Z2911⟩,⟨(R u79 Z539 79),(R u92 Z1317 92),Z2255,Z3301⟩,⟨Z794,Z1515,Z2479,Z3498⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3825,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u92 Z1020 92),Z1905,Z2795⟩,⟨⟨(R u1 Z417 1),(R (R Z4067 u36 36) u100 100),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1199,(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨Z565,(R u92 Z1375 92),(R Z2299 u173 173),Z3319⟩,⟨(R u79 Z813 79),(R u78 Z1542 78),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3551⟩⟩,⟨⟨⟨Z172,Z3915,Z172,Z172⟩,(R u21 Z1077 21),(R Z1957 u110 110),(R u63 Z2826 63)⟩,⟨⟨Z474,(R (R Z4112 u36 36) u100 100),Z474,Z474⟩,Z1223,Z2145,(R u57 Z3111 57)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u92 Z1435 92),(R Z2353 u14 14),Z3384⟩,⟨Z901,(R (R (R Z1627 u28 28) u31 31) u160 160),Z2613,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3704,(R u1 Z41 1),(R u1 Z41 1)⟩,Z945,Z1756,Z2680⟩,⟨⟨(R Z296 u69 69),Z4024,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1130 21),(R u101 Z2000 101),Z2888⟩,⟨⟨Z505,Z4144,Z505,Z505⟩,(R u121 Z1280 121),Z2207,Z3199⟩,⟨(R u79 Z761 79),(R u85 Z1482 85),Z2435,Z3469⟩⟩,⟨⟨⟨Z88,Z3773,Z88,Z88⟩,(R Z983 u81 81),Z1811,Z2769⟩,⟨⟨(R Z376 u136 136),Z4047,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1180,Z2052,(R u57 Z2926 57)⟩,⟨(R u79 Z544 79),(R Z1339 u122 122),Z2262,Z3305⟩,⟨(R (R Z799 u14 14) u15 15),(R Z1524 u14 14),(R Z2485 u110 110),Z3505⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3895,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1033 92),(R u37 Z1910 37),Z2799⟩,⟨⟨(R u65 Z434 65),Z4071,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1205,(R u121 Z2096 121),(R u121 Z3028 121)⟩,⟨Z576,(R u92 Z1423 92),(R u101 Z2320 101),Z3325⟩,⟨(R u78 Z817 78),(R u78 Z1546 78),Z2579,Z3561⟩⟩,⟨⟨⟨Z179,Z3924,Z179,Z179⟩,(R u21 Z1083 21),(R u37 Z1961 37),Z2842⟩,⟨⟨(R Z481 u14 14),Z4117,(R Z481 u14 14),(R Z481 u14 14)⟩,Z1227,(R (R Z2164 u110 110) u122 122),(R u121 Z3137 121)⟩,⟨(R u78 Z650 78),(R u92 Z1439 92),Z2383,Z3415⟩,⟨(R Z908 u17 17),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3666,(R u1 Z9 1),(R u1 Z9 1)⟩,Z925,(R u92 Z1645 92),Z2639⟩,⟨⟨(R Z192 u100 100),Z3931,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1104 85),(R u37 Z1973 37),Z2859⟩,⟨⟨(R u78 Z492 78),Z4125,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u57 Z1242 57),Z2170,Z3166⟩,⟨(R u78 Z705 78),(R u92 Z1444 92),(R u63 Z2394 63),Z3424⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3746,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z957 u17 17),(R (R Z1761 u97 97) u100 100),Z2691⟩,⟨⟨(R u79 Z334 79),Z4031,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1154 u31 31) u151 151),Z2021,Z2900⟩,⟨⟨Z521,Z4152,Z521,Z521⟩,Z1296,Z2219,(R (R Z3210 u110 110) u122 122)⟩,⟨(R u79 Z771 79),Z1496,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3475⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3816,(R u1 Z99 1),(R u1 Z99 1)⟩,Z995,(R u37 Z1875 37),(R Z2777 u53 53)⟩,⟨⟨Z402,Z4055,Z402,Z402⟩,Z1190,(R Z2060 u100 100),(R u121 Z2936 121)⟩,⟨(R u79 Z550 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2274 u100 100),Z3310⟩,⟨(R u79 (R u78 Z806 78) 79),(R u78 Z1532 78),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3522⟩⟩,⟨⟨⟨Z149,(R (R Z3906 u36 36) u100 100),Z149,Z149⟩,(R u21 Z1050 21),(R Z1931 u166 166),(R u63 Z2811 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z4103 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1216,Z2117,Z3052⟩,⟨(R u92 Z601 92),(R u92 Z1428 92),Z2335,Z3352⟩,⟨Z883,(R u79 Z1585 79),(R Z2589 u122 122),Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z932 u81 81),Z1712,Z2644⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z3937,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1108 85),(R u101 Z1986 101),Z2875⟩,⟨⟨(R u78 Z498 78),Z4131,(R u78 Z498 78),(R u78 Z498 78)⟩,(R u57 Z1254 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R u78 Z721 78) u110 110),(R u21 Z1452 21),(R u79 Z2412 79),Z3430⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3753,(R u65 Z66 65),(R u65 Z66 65)⟩,Z969,Z1785,(R Z2699 u100 100)⟩,⟨⟨(R u79 Z344 79),(R (R Z4038 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1159 85),(R Z2033 u36 36),Z2908⟩,⟨(R Z533 u15 15),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2250,(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨(R u79 Z775 79),Z1507,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3493⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3821,(R Z113 u131 131),(R Z113 u131 131)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1891 101),Z2792⟩,⟨⟨(R u1 Z408 1),Z4061,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1195,(R u57 Z2067 57),(R u121 Z2940 121)⟩,⟨(R u79 Z556 79),(R u92 Z1372 92),(R u37 Z2284 37),(R Z3315 u127 127)⟩,⟨(R u79 Z810 79),Z1539,Z2548,Z3546⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3910,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1066 85),(R u101 Z1937 101),(R u63 Z2815 63)⟩,⟨⟨Z463,(R (R Z4107 u36 36) u100 100),Z463,Z463⟩,Z1220,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3099 u122 122)⟩,⟨Z618,(R u92 Z1432 92),Z2346,Z3375⟩,⟨Z898,(R Z1601 u127 127),Z2594,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3697,(R u1 Z38 1),(R u1 Z38 1)⟩,Z942,(R (R Z1734 u33 33) u36 36),Z2675⟩,⟨⟨(R u78 Z290 78),Z4019,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1112 85),(R u101 Z1996 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u78 Z502 78),Z4138,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u121 Z1271 121),Z2198,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z754 79),(R (R Z1470 u31 31) u157 157),(R u79 Z2421 79),Z3446⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R u65 Z70 65),(R u65 Z70 65)⟩,Z980,Z1808,Z2766⟩,⟨⟨Z372,Z4042,Z372,Z372⟩,(R u85 Z1169 85),Z2046,(R u57 Z2923 57)⟩,⟨Z541,(R u92 Z1325 92),Z2256,Z3302⟩,⟨Z795,Z1518,(R Z2482 u110 110),Z3500⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u92 Z1024 92),(R u37 Z1906 37),Z2796⟩,⟨⟨(R u1 Z420 1),Z4068,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1200,(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨Z566,Z1393,(R u101 Z2313 101),Z3321⟩,⟨(R u78 Z814 78),(R u78 Z1543 78),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3553⟩⟩,⟨⟨⟨Z173,Z3916,Z173,Z173⟩,(R u21 Z1078 21),Z1958,(R Z2829 u53 53)⟩,⟨⟨Z475,Z4114,Z475,Z475⟩,Z1224,Z2147,(R u57 Z3112 57)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u92 Z1436 92),(R Z2354 u14 14),Z3385⟩,⟨Z903,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3706,(R u1 Z43 1),(R u1 Z43 1)⟩,Z946,Z1757,Z2682⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4025,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1132 21),Z2009,Z2890⟩,⟨⟨Z512,Z4145,Z512,Z512⟩,(R Z1282 u81 81),Z2211,(R (R Z3205 u110 110) u122 122)⟩,⟨(R u79 Z763 79),(R u85 Z1487 85),Z2437,Z3470⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z985 u81 81),(R (R Z1812 u97 97) u100 100),Z2770⟩,⟨⟨(R Z377 u136 136),Z4048,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1182,Z2053,(R u57 Z2927 57)⟩,⟨(R u79 Z545 79),Z1341,Z2265,Z3306⟩,⟨(R (R Z800 u14 14) u15 15),(R Z1525 u14 14),Z2486,Z3506⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3900,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1035 92),(R u37 Z1911 37),(R Z2802 u117 117)⟩,⟨⟨(R u65 Z437 65),Z4072,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1206,(R u121 Z2100 121),(R u121 Z3029 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u92 Z1424 92),(R u101 Z2322 101),Z3326⟩,⟨(R u78 Z818 78),Z1548,Z2580,Z3598⟩⟩,⟨⟨⟨Z181,Z3925,Z181,Z181⟩,(R u21 Z1084 21),(R u37 Z1969 37),Z2851⟩,⟨⟨(R Z484 u14 14),Z4120,(R Z484 u14 14),(R Z484 u14 14)⟩,Z1228,(R (R Z2166 u110 110) u122 122),(R u121 Z3138 121)⟩,⟨(R u78 Z698 78),(R u92 Z1440 92),(R u63 Z2385 63),Z3417⟩,⟨Z921,(R u92 Z1637 92),Z2623,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3668,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z927,(R u92 Z1650 92),Z2641⟩,⟨⟨(R Z193 u100 100),Z3932,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1105 85),(R u37 Z1974 37),Z2862⟩,⟨⟨Z495,Z4126,Z495,Z495⟩,(R u57 Z1245 57),Z2181,Z3168⟩,⟨(R u78 Z709 78),(R u92 Z1445 92),(R u63 Z2399 63),Z3425⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3747,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z959 u17 17),(R (R Z1762 u97 97) u100 100),(R Z2696 u100 100)⟩,⟨⟨(R u79 Z335 79),Z4032,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1156 85),Z2025,Z2901⟩,⟨⟨Z522,Z4162,Z522,Z522⟩,Z1305,Z2220,(R u63 Z3225 63)⟩,⟨(R u79 Z772 79),Z1500,(R (R Z2457 u44 44) u176 176),Z3488⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3817,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1001,(R u37 Z1879 37),(R Z2778 u53 53)⟩,⟨⟨Z403,Z4056,Z403,Z403⟩,Z1191,(R Z2062 u100 100),(R u121 Z2937 121)⟩,⟨(R u79 Z551 79),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R Z2275 u100 100),(R Z3311 u127 127)⟩,⟨(R u79 (R u78 Z807 78) 79),Z1533,(R u121 Z2516 121),Z3524⟩⟩,⟨⟨⟨Z152,Z3907,Z152,Z152⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1932 101),Z2812⟩,⟨⟨Z455,(R (R Z4104 u36 36) u100 100),Z455,Z455⟩,Z1217,Z2122,(R u92 Z3088 92)⟩,⟨(R u92 Z603 92),(R u92 Z1429 92),Z2340,Z3357⟩,⟨Z894,(R u79 Z1587 79),(R Z2591 u122 122),Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3691,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z934 u81 81),Z1729,Z2645⟩,⟨⟨(R u78 Z284 78),Z3938,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1109 85),(R u101 Z1987 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z499,Z4133,Z499,Z499⟩,(R Z1256 u17 17),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R u78 Z722 78) u110 110),(R u21 Z1455 21),Z2413,Z3441⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3755,(R u65 Z67 65),(R u65 Z67 65)⟩,Z971,(R (R Z1786 u33 33) u36 36),Z2753⟩,⟨⟨(R u79 Z346 79),Z4039,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1166 85),(R Z2034 u36 36),Z2909⟩,⟨(R Z534 u15 15),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2252,(R (R (R u63 (R Z3235 u31 31) 63) u64 64) u191 191)⟩,⟨(R u79 Z776 79),Z1511,Z2467,Z3495⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1895 101),Z2793⟩,⟨⟨(R u1 Z411 1),Z4062,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1196,(R u57 Z2070 57),(R u121 Z2941 121)⟩,⟨(R u79 Z557 79),(R u92 Z1373 92),(R u37 Z2287 37),Z3317⟩,⟨(R u79 Z811 79),(R u78 Z1540 78),Z2551,Z3548⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3911,(R Z164 u36 36),(R Z164 u36 36)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1938 101),(R u63 Z2823 63)⟩,⟨⟨Z469,(R (R Z4110 u36 36) u100 100),Z469,Z469⟩,Z1221,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3105⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u92 Z1433 92),(R Z2351 u14 14),Z3376⟩,⟨Z899,Z1606,Z2606,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3701,(R u1 Z39 1),(R u1 Z39 1)⟩,Z943,(R (R Z1735 u33 33) u36 36),Z2677⟩,⟨⟨(R u78 Z291 78),(R (R Z4022 u36 36) u100 100),(R u78 Z291 78),(R u78 Z291 78)⟩,Z1128,(R u101 Z1997 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u78 Z503 78),Z4139,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u121 Z1274 121),Z2201,Z3186⟩,⟨(R u79 Z755 79),(R u85 Z1475 85),(R u79 Z2426 79),Z3447⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,(R u65 Z71 65),(R u65 Z71 65)⟩,Z981,Z1809,Z2767⟩,⟨⟨(R Z374 u136 136),Z4043,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u85 Z1170 85),Z2047,(R u57 Z2924 57)⟩,⟨Z542,(R u92 Z1326 92),Z2259,Z3303⟩,⟨Z796,(R Z1521 u14 14),(R Z2483 u110 110),Z3501⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1029 92),(R u37 Z1907 37),Z2797⟩,⟨⟨(R u1 Z421 1),Z4069,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1201,(R Z2086 u33 33),(R (R u121 Z2945 121) u122 122)⟩,⟨Z567,(R u92 Z1421 92),(R u101 Z2316 101),Z3322⟩,⟨(R u78 Z815 78),Z1544,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3557⟩⟩,⟨⟨⟨Z175,Z3922,Z175,Z175⟩,(R u21 Z1080 21),(R u37 Z1959 37),Z2838⟩,⟨⟨Z479,Z4115,Z479,Z479⟩,Z1225,Z2152,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u92 Z1437 92),(R Z2355 u14 14),Z3412⟩,⟨(R Z904 u17 17),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3742,(R u1 Z44 1),(R u1 Z44 1)⟩,Z953,Z1758,Z2684⟩,⟨⟨(R u79 Z331 79),Z4026,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1133 21),Z2011,Z2895⟩,⟨⟨Z515,Z4146,Z515,Z515⟩,Z1288,Z2214,(R Z3206 u122 122)⟩,⟨(R u79 Z764 79),(R u85 Z1488 85),Z2439,Z3471⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,(R u1 Z90 1),(R u1 Z90 1)⟩,Z989,(R (R Z1813 u97 97) u100 100),Z2771⟩,⟨⟨Z382,Z4050,Z382,Z382⟩,Z1187,Z2057,(R u57 Z2928 57)⟩,⟨Z546,Z1355,Z2268,Z3307⟩,⟨(R (R Z801 u14 14) u15 15),(R Z1526 u14 14),(R Z2487 u110 110),Z3517⟩⟩,⟨⟨⟨Z139,Z3901,Z139,Z139⟩,Z1038,(R u37 Z1912 37),(R Z2803 u117 117)⟩,⟨⟨(R u65 Z440 65),Z4075,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1213,(R u121 Z2102 121),(R u121 Z3039 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u92 Z1425 92),(R Z2325 u110 110),Z3327⟩,⟨(R u78 Z819 78),Z1580,Z2583,Z3601⟩⟩,⟨⟨⟨Z184,(R (R Z3928 u36 36) u100 100),Z184,Z184⟩,(R u21 Z1085 21),(R u37 Z1970 37),(R (R Z2854 u117 117) u127 127)⟩,⟨⟨(R u78 Z486 78),Z4121,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1230,(R Z2167 u122 122),(R u121 Z3150 121)⟩,⟨(R u78 Z700 78),(R u92 Z1441 92),Z2387,Z3418⟩,⟨Z922,(R u92 Z1639 92),Z2627,Z3661⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
