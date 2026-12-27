import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (lf 57349) (lf 3984766962290204639244) (lf 68725987057755) (lf 3211583)) (node (lf 96216999387271) (lf 34088551858214) (lf 59380406698020) (lf 131951596797976)) (node (lf 10268893319) (lf 1630279) (lf 62129856716849) (lf 10268893319)) (node (lf 55528894341157) (lf 7583965201) (lf 3195139) (lf 55528894341157))) (node (node (lf 13221568645) (lf 7449600047) (lf 15101305045) (lf 3244363)) (node (lf 1543675923) (lf 1116994424628740248) (lf 60480052543558) (lf 136351656640566)) (node (lf 13745371906056) (lf 5436383241) (lf 811091) (lf 13745371906056)) (node (lf 25841275035655) (lf 6107619411) (lf 3326229) (lf 25841275035655))) (node (node (lf 11208302727) (lf 132503030849681) (lf 12913153249393756520526) (lf 3342687)) (node (lf 46732801155093) (lf 68723570810925) (lf 62129722662957) (lf 131955757547606)) (node (lf 14698373275) (lf 6241755149) (lf 1007707) (lf 14698373275)) (node (lf 127004935774343) (lf 990910679573102740) (lf 3178789) (lf 127004935774343))) (node (node (lf 79790579942186610048679940) (lf 32988906012708) (lf 53332488618016) (lf 3309935)) (node (lf 14295408773) (lf 12819292335) (lf 1135037413527748780) (lf 14295408773)) (node (lf 1319065) (lf 4058707078566841466894) (lf 8255299679) (lf 1319065)) (node (lf 8560081976655523119240) (lf 136903762026649) (lf 3309867) (lf 8560081976655523119240)))) (node (node (node (lf 1106053) (lf 12684992653) (lf 68725987057741) (lf 3350935)) (node (lf 13892968591) (lf 855785096552431766) (lf 128108474179749) (lf 1376296)) (node (lf 118207768879239) (lf 6912925767) (lf 62129789599792) (lf 118207768879239)) (node (lf 10773348927599370608644) (lf 123709085573265) (lf 3293443) (lf 10773348927599370608644))) (node (node (lf 13221666949) (lf 12819226767) (lf 139103053717709) (lf 3178833)) (node (lf 3422740499) (lf 4228358203) (lf 1071984270166769830) (lf 1835104)) (node (lf 119309428007049) (lf 5369282568) (lf 2040039) (lf 119309428007049)) (node (lf 56627600613383) (lf 1744981) (lf 3277079) (lf 56627600613383))) (node (node (lf 1140924423) (lf 132503030800529) (lf 15101321431) (lf 3309923)) (node (lf 10182981059645083369476) (lf 12685107381) (lf 68726792429613) (lf 126458870415456)) (node (lf 990879889287708812) (lf 13758931085) (lf 68727731888189) (lf 990879889287708812)) (node (lf 26940786663433) (lf 52232641372183) (lf 3309861) (lf 26940786663433))) (node (node (lf 84122371432581) (lf 103916265447573) (lf 9445746397716005191840) (lf 3219847)) (node (lf 30238247673875) (lf 5167947781) (lf 62129856897071) (lf 30238247673875)) (node (lf 15100813465) (lf 13893165199) (lf 8188182590) (lf 15100813465)) (node (lf 483373) (lf 1117015867454570648) (lf 3244337) (lf 483373)))) (node (node (node (lf 2483101701) (lf 1433647) (lf 12839492372788973043788) (lf 3342661)) (node (lf 44533509529617) (lf 101717107875993) (lf 127558718357668) (lf 116560312827956)) (node (lf 14429642887) (lf 56630687883271) (lf 141303419347153) (lf 14429642887)) (node (lf 99517145063557) (lf 132505178579089) (lf 3178761) (lf 99517145063557))) (node (node (lf 1543577607) (lf 62125695688745) (lf 1826911) (lf 3342675)) (node (lf 10403094675) (lf 4228341811) (lf 136905372803301) (lf 2031736)) (node (lf 7969822186296669536392) (lf 14631420108) (lf 1892535) (lf 7969822186296669536392)) (node (lf 56628540137479) (lf 50583239802948) (lf 3244315) (lf 56628540137479))) (node (node (lf 1140924421) (lf 3959873587) (lf 1843297) (lf 3244397)) (node (lf 14295408787) (lf 139100905971885) (lf 139104396091621) (lf 126459138850916)) (node (lf 999887088542466190) (lf 6376005711) (lf 68727664771132) (lf 999887088542466190)) (node (lf 26391030841352) (lf 51682885550102) (lf 3227943) (lf 26391030841352))) (node (node (lf 1207006484530044932) (lf 101167217803412) (lf 6913040483) (lf 98966247473176)) (node (lf 47832447000599) (lf 55531042086981) (lf 7449927727) (lf 47832447000599)) (node (lf 15100813457) (lf 62128917192783) (lf 141304224751841) (lf 15100813457)) (node (lf 1532077) (lf 8255152219) (lf 3162419) (lf 1532077)))) (node (node (node (lf 4630683653) (lf 4228243495) (lf 14832853205) (lf 3293511)) (node (lf 7674566190327676371080) (lf 136901614280857) (lf 61029808365639) (lf 117659958689846)) (node (lf 13745439023113) (lf 126457663250566) (lf 9445818464106941382832) (lf 13745439023113)) (node (lf 1026915284316102788) (lf 1080978823360118928) (lf 3244303) (lf 1026915284316102788))) (node (node (lf 2617434119) (lf 11215841098488869093392) (lf 6510338135) (lf 3342685)) (node (lf 46730922074131) (lf 12819341499) (lf 1117024664621465768) (lf 126458065109076)) (node (lf 155037179789339) (lf 7315529805) (lf 1153058409375531192) (lf 155037179789339)) (node (lf 100617059377319) (lf 120960776315076) (lf 3211553) (lf 100617059377319))) (node (node (lf 22541666230281) (lf 1482805) (lf 53332555735073) (lf 3211631)) (node (lf 14295441557) (lf 4228341815) (lf 139104127590605) (lf 138554572243056)) (node (lf 53328528744465) (lf 5302181903) (lf 140754468831420) (lf 53328528744465)) (node (lf 128104447385737) (lf 119311441764505) (lf 3162411) (lf 128104447385737))) (node (node (lf 11610988677) (lf 34638307680295) (lf 59930162520101) (lf 117657945423896)) (node (lf 10256777027746147745798) (lf 125908377247941) (lf 132507191861423) (lf 10256777027746147745798)) (node (lf 29139809902597) (lf 5436448785) (lf 141304157634784) (lf 29139809902597)) (node (lf 7315267629) (lf 4501428942933745877018) (lf 3195197) (lf 7315267629))))) (node (node (node (node (lf 155653) (lf 11879686309) (lf 68725718605909) (lf 3277119)) (node (lf 11745239183) (lf 34088551858198) (lf 55531914428452) (lf 138548666662936)) (node (lf 12282175639) (lf 5839118407) (lf 62129722499121) (lf 12282175639)) (node (lf 55528894275589) (lf 62128917192721) (lf 3227907) (lf 55528894275589))) (node (node (lf 11074117765) (lf 4058562945784431820814) (lf 139103322218701) (lf 3260747)) (node (lf 3422724115) (lf 1116994424628641944) (lf 60480052543526) (lf 138550679928886)) (node (lf 17593863946248) (lf 5369282628) (lf 811059) (lf 17593863946248)) (node (lf 56628003282983) (lf 5839151123) (lf 3162391) (lf 56628003282983))) (node (node (lf 13355786375) (lf 97318390276241) (lf 123710025195735) (lf 3162467)) (node (lf 46732801122309) (lf 1423171021246464044) (lf 68727060930637) (lf 136353804124246)) (node (lf 12550627475) (lf 15906513101) (lf 1007675) (lf 12550627475)) (node (lf 1384489) (lf 1761367) (lf 3195173) (lf 1384489))) (node (node (lf 84122371432583) (lf 32988906012692) (lf 141302345441441) (lf 3342703)) (node (lf 14295670933) (lf 1613893) (lf 1957999) (lf 14295670933)) (node (lf 1319057) (lf 14027448519) (lf 8255168575) (lf 1319057)) (node (lf 8560118009301034123400) (lf 136904298930329) (lf 3326251) (lf 8560118009301034123400)))) (node (node (node (lf 9798992004) (lf 15906349229) (lf 68725718556749) (lf 3178821)) (node (lf 927837190414786694) (lf 101717107974313) (lf 130307497435301) (lf 117659019165736)) (node (lf 12282159251) (lf 5839052807) (lf 62129655382064) (lf 12282159251)) (node (lf 99517413531813) (lf 132505178595473) (lf 3318163) (lf 99517413531813))) (node (node (lf 13221798021) (lf 8781505959783715618958) (lf 14832804045) (lf 3211601)) (node (lf 5570224147) (lf 4094124083) (lf 132506789404901) (lf 1867876)) (node (lf 6789122479188201341064) (lf 5369266184) (lf 2040023) (lf 6789122479188201341064)) (node (lf 30239724199943) (lf 51132995624981) (lf 3293463) (lf 30239724199943))) (node (node (lf 22541666164743) (lf 3691421747) (lf 15101321423) (lf 3342691)) (node (lf 10268876947) (lf 139100906021045) (lf 13429734148748914294828) (lf 131956428636256)) (node (lf 990895282853200020) (lf 15906480269) (lf 68726792364093) (lf 990895282853200020)) (node (lf 26940786647049) (lf 51682885648454) (lf 3326245) (lf 26940786647049))) (node (node (lf 92918464454789) (lf 101716973625493) (lf 9445746397716005126304) (lf 1179664)) (node (lf 47830433718291) (lf 6778691653) (lf 7584211023) (lf 47830433718291)) (node (lf 15100813457) (lf 1712209) (lf 8188051518) (lf 15100813457)) (node (lf 483375) (lf 1117015867454554264) (lf 3260721) (lf 483375)))) (node (node (node (lf 4630585349) (lf 3288719399) (lf 123709890978005) (lf 3162439)) (node (lf 2951623176328392572936) (lf 136901614297241) (lf 129757741613220) (lf 123157382692916)) (node (lf 14429905047) (lf 12027736550504854511622) (lf 132507057660081) (lf 14429905047)) (node (lf 125906229469349) (lf 132506252353681) (lf 3178765) (lf 125906229469349))) (node (node (lf 2617319431) (lf 26941055115281) (lf 53332690034775) (lf 3178845)) (node (lf 84672462880915) (lf 4228341787) (lf 132506789388457) (lf 2064508)) (node (lf 7969822190145161576584) (lf 1679437) (lf 1761463) (lf 7969822190145161576584)) (node (lf 10846928735012546469894) (lf 50583239802900) (lf 3277083) (lf 10846928735012546469894))) (node (node (lf 22541666164741) (lf 3691405331) (lf 53332690051153) (lf 3309933)) (node (lf 117110136283283) (lf 16980091061) (lf 132507057823917) (lf 138553766936676)) (node (lf 999903581619568790) (lf 7449747535) (lf 563017030879117372) (lf 999903581619568790)) (node (lf 26391030824968) (lf 999917878962077846) (lf 3260711) (lf 26391030824968))) (node (node (lf 9731940485) (lf 103366241058964) (lf 194620404039779) (lf 100065759117336)) (node (lf 47832446984211) (lf 46734412128261) (lf 13503521126143398363182) (lf 47832446984211)) (node (lf 1351717) (lf 53331750412305) (lf 141304224686305) (lf 1351717)) (node (lf 12483674284) (lf 6241869851) (lf 3277107) (lf 12483674284)))) (node (node (node (lf 4630814725) (lf 3154436111) (lf 16980353243) (lf 3342663)) (node (lf 7674638256168252850316) (lf 136901614182553) (lf 61029808365607) (lf 123157516910646)) (node (lf 18143619768329) (lf 5436399685) (lf 1007715) (lf 18143619768329)) (node (lf 1026919682631049348) (lf 5839167571) (lf 3178773) (lf 1026919682631049348))) (node (node (lf 4764917767) (lf 11216124826914795126800) (lf 6510338127) (lf 3211615)) (node (lf 46732801122323) (lf 104466222637210) (lf 1941613) (lf 136353669906516)) (node (lf 1269907) (lf 6241755205) (lf 1024123) (lf 1269907)) (node (lf 96218610196615) (lf 120960776315028) (lf 3244321) (lf 96218610196615))) (node (node (lf 1677860873) (lf 33538661834773) (lf 53332622934096) (lf 3244399)) (node (lf 99516071190661) (lf 4228309039) (lf 139104127590573) (lf 138555109113976)) (node (lf 158331889188880) (lf 7449862223) (lf 140754468700348) (lf 158331889188880)) (node (lf 128105521225897) (lf 123709622509721) (lf 3195179) (lf 128105521225897))) (node (node (lf 918828891648401540) (lf 34638307680279) (lf 55531981545509) (lf 123155503644696)) (node (lf 10256777044238822162438) (lf 125908377182341) (lf 131407076245678) (lf 10256777044238822162438)) (node (lf 55528894308389) (lf 62128917192781) (lf 141303889133792) (lf 55528894308389)) (node (lf 4094009381) (lf 122060556427418) (lf 3244349) (lf 4094009381))))) (node (node (node (node (lf 155655) (lf 12684992677) (lf 53332555767885) (lf 3309887)) (node (lf 13892722831) (lf 30239925518358) (lf 59380406452260) (lf 98967321215016)) (node (lf 14429659287) (lf 6912860231) (lf 62129789829200) (lf 14429659287)) (node (lf 10773132750418941878276) (lf 101553901350691461298487312) (lf 3252619) (lf 10773132750418941878276))) (node (node (lf 13221601413) (lf 12819243183) (lf 15101305037) (lf 3293515)) (node (lf 5570207763) (lf 1116994424494424216) (lf 56631426072614) (lf 1736788)) (node (lf 17593863929864) (lf 43985163288584) (lf 679987) (lf 17593863929864)) (node (lf 30239321546759) (lf 6107586579) (lf 3211543) (lf 30239321546759))) (node (node (lf 13355835527) (lf 132503030833321) (lf 15101321435) (lf 3195235)) (node (lf 10182836929063844724740) (lf 1423205656064114740) (lf 68727060930605) (lf 138552827412566)) (node (lf 12684894357) (lf 14832738501) (lf 2072701) (lf 12684894357)) (node (lf 26940786663461) (lf 52232641470487) (lf 3227941) (lf 26940786663461))) (node (node (lf 92918464454791) (lf 29140413874196) (lf 9445746397716005191888) (lf 3252619)) (node (lf 117110136283269) (lf 5704884293) (lf 7584211047) (lf 117110136283269)) (node (lf 1843361) (lf 14966989007) (lf 7449862207) (lf 1843361)) (node (lf 8560118009301034107016) (lf 1117015867454570708) (lf 3178801) (lf 8560118009301034107016)))) (node (node (node (lf 1089541) (lf 15906218125) (lf 12839366271999406669900) (lf 3227973)) (node (lf 1187857) (lf 101717107974297) (lf 129757943210180) (lf 123156577386536)) (node (lf 14429642899) (lf 6912794631) (lf 141303419363565) (lf 14429642899)) (node (lf 95119098552453) (lf 132506252353741) (lf 3326211) (lf 95119098552453))) (node (node (lf 7231862348606289805445) (lf 1450033) (lf 16980353237) (lf 3162451)) (node (lf 3025491222364862709779) (lf 4094124059) (lf 128108608659625) (lf 1884262)) (node (lf 7969714099905612644488) (lf 745549) (lf 2039991) (lf 7969714099905612644488)) (node (lf 56628540203047) (lf 46734814781461) (lf 3326231) (lf 56628540203047))) (node (node (lf 1677795335) (lf 3959857203) (lf 14967070935) (lf 3178861)) (node (lf 99516071190675) (lf 16980091067) (lf 13429788193594314162220) (lf 136354475212896)) (node (lf 990895282853150860) (lf 1695823) (lf 68727664902236) (lf 990895282853150860)) (node (lf 26391030841380) (lf 51682885648406) (lf 3162407) (lf 26391030841380))) (node (node (lf 92919001325701) (lf 103366442524836) (lf 9445746397715736690848) (lf 126453501706256)) (node (lf 30238247673863) (lf 5704818693) (lf 7584210991) (lf 30238247673863)) (node (lf 10805780625) (lf 6510223439) (lf 7382745150) (lf 10805780625)) (node (lf 163831125229612) (lf 6376104027) (lf 3309873) (lf 163831125229612)))) (node (node (node (lf 1409392645) (lf 4228259887) (lf 139103322218715) (lf 3211591)) (node (lf 2951695242168969052172) (lf 101716973658265) (lf 1062977070777794724) (lf 1490998)) (node (lf 1253401) (lf 118211393151111) (lf 9445818464107210014896) (lf 1253401)) (node (lf 125906229436549) (lf 1080987069898670284) (lf 3260685) (lf 125906229436549))) (node (node (lf 4764803079) (lf 62125695672361) (lf 6510338139) (lf 3277149)) (node (lf 1220629) (lf 3959840795) (lf 136904835899561) (lf 117661971955796)) (node (lf 7969822190145161560200) (lf 5436448837) (lf 2039929) (lf 7969822190145161560200)) (node (lf 10847144907794660253702) (lf 46734747664404) (lf 3326235) (lf 10847144907794660253702))) (node (node (lf 1677795333) (lf 3959840787) (lf 53332690051105) (lf 3342701)) (node (lf 10268876933) (lf 16980091053) (lf 139104396091597) (lf 131956831289446)) (node (lf 999903581619536014) (lf 6375989319) (lf 68726725247036) (lf 999903581619536014)) (node (lf 101716705222821) (lf 123709622509781) (lf 3309863) (lf 101716705222821))) (node (node (lf 11611021453) (lf 846777897163456660) (lf 1876069) (lf 1245208)) (node (lf 47832446984199) (lf 55531042021381) (lf 132507192058063) (lf 47832446984199)) (node (lf 29140078370853) (lf 6510223437) (lf 141303956250849) (lf 29140078370853)) (node (lf 3288703013) (lf 6376087635) (lf 3309875) (lf 3288703013)))) (node (node (node (lf 10000343173) (lf 7449468967) (lf 123709890928845) (lf 3162443)) (node (lf 7674638256168252850312) (lf 833265998702641304) (lf 56631493189671) (lf 125356540198966)) (node (lf 18143619751945) (lf 4765294601) (lf 1007699) (lf 18143619751945)) (node (lf 1368103) (lf 6107603027) (lf 3227925) (lf 1368103))) (node (node (lf 4765048839) (lf 97318524493969) (lf 6376087639) (lf 3293535)) (node (lf 29138736029701) (lf 1548349) (lf 68727060930661) (lf 123159664394326)) (node (lf 1532059) (lf 7315497029) (lf 8389615707) (lf 1532059)) (node (lf 127005338443943) (lf 118761551593620) (lf 3293473) (lf 127005338443943))) (node (node (lf 2751602697) (lf 29140480991253) (lf 53332622934048) (lf 3260783)) (node (lf 117110136316053) (lf 1432179320012849198) (lf 1080994217999302828) (lf 117110136316053)) (node (lf 158336117121048) (lf 6375989263) (lf 139104060407996) (lf 158336117121048)) (node (lf 128105521160329) (lf 136904298930389) (lf 3244331) (lf 128105521160329))) (node (node (lf 1216014783430647814) (lf 30239992635415) (lf 59930162274341) (lf 125354526933016)) (node (lf 10268893331) (lf 116561924366468) (lf 1974385) (lf 10268893331)) (node (lf 55528088969221) (lf 7584096337) (lf 3162371) (lf 55528088969221)) (node (lf 7315234853) (lf 1810525) (lf 3309885) (lf 7315234853))))) (node (node (node (node (lf 141838207991812) (lf 11611185293) (lf 68725987057749) (lf 3326271)) (node (lf 13892706439) (lf 34088551759894) (lf 130307766132933) (lf 100066832859176)) (node (lf 100615582834823) (lf 5302181895) (lf 62129789829168) (lf 100615582834823)) (node (lf 10773348923201055662084) (lf 132506252353743) (lf 3260675) (lf 10773348923201055662084))) (node (node (lf 11074183301) (lf 11745419407) (lf 16980386013) (lf 3342667)) (node (lf 1812127763) (lf 1531963) (lf 60480052314150) (lf 1753174)) (node (lf 119307280507017) (lf 4698177544) (lf 67076786634802) (lf 119307280507017)) (node (lf 56628540153895) (lf 12470404365078758055954) (lf 3227927) (lf 56628540153895))) (node (node (lf 1122313) (lf 132503030833297) (lf 123710025162959) (lf 3228003)) (node (lf 10182981044251920580612) (lf 1423205656064114732) (lf 68726792429645) (lf 125359358771296)) (node (lf 846764701211852940) (lf 15906480325) (lf 68727732019293) (lf 846764701211852940)) (node (lf 22542605918217) (lf 47834326425623) (lf 3260709) (lf 22542605918217))) (node (node (lf 92919001325703) (lf 32988905898004) (lf 8302034753247350751392) (lf 3187075)) (node (lf 1237015) (lf 6778626117) (lf 62129856897103) (lf 1237015)) (node (lf 10805780625) (lf 14027448463) (lf 8188182622) (lf 10805780625)) (node (lf 385069) (lf 1117012018962530456) (lf 3211569) (lf 385069)))) (node (node (node (lf 1409359877) (lf 8707709976289488437388) (lf 12839492374438441861196) (lf 3293509)) (node (lf 26940249612297) (lf 136901614297269) (lf 129757943210148) (lf 1474612)) (node (lf 12282159239) (lf 56630687948871) (lf 132507192107217) (lf 12282159239)) (node (lf 125905692598437) (lf 123709085556881) (lf 3350935) (lf 125905692598437))) (node (node (lf 1105927) (lf 26941189333009) (lf 16980353229) (lf 3277139)) (node (lf 10134659219) (lf 8254890043) (lf 132506789404841) (lf 1966192)) (node (lf 7969822190145161576596) (lf 181425459019852) (lf 1892567) (lf 7969822190145161576596)) (node (lf 56628003266567) (lf 51132995510293) (lf 3162395) (lf 56628003266567))) (node (node (lf 2751537159) (lf 3557187603) (lf 14967038159) (lf 3195245)) (node (lf 12147925139) (lf 12685058221) (lf 13429788191944442740780) (lf 138553498501216)) (node (lf 855771900466610318) (lf 5436465223) (lf 68727664902204) (lf 855771900466610318)) (node (lf 22542538801160) (lf 47834259308566) (lf 3211559) (lf 22542538801160))) (node (node (lf 92919001391241) (lf 103366442524820) (lf 9445746396616225063072) (lf 138548129792016)) (node (lf 47830433718279) (lf 6778560517) (lf 7449927759) (lf 47830433718279)) (node (lf 15100813465) (lf 7583965263) (lf 141304224751857) (lf 15100813465)) (node (lf 1433773) (lf 6241869907) (lf 3326257) (lf 1433773)))) (node (node (node (lf 2483200005) (lf 7449485359) (lf 139103053766869) (lf 3227975)) (node (lf 6493974569610265067656) (lf 136901614280873) (lf 1892455) (lf 116560447045686)) (node (lf 18143619768341) (lf 117661570228358) (lf 8892402629997261095088) (lf 18143619768341)) (node (lf 810742502202318980) (lf 1008921229322190992) (lf 3211535) (lf 810742502202318980))) (node (node (lf 1543626759) (lf 62125695639569) (lf 53332690001999) (lf 3293533)) (node (lf 29138736029715) (lf 4501284810151336230938) (lf 136905372803241) (lf 123159530176596)) (node (lf 155037179535378) (lf 6241787981) (lf 16711884985) (lf 155037179535378)) (node (lf 10847144912193109417990) (lf 50583239688212) (lf 3178785) (lf 10847144912193109417990))) (node (node (lf 2751537157) (lf 11289668611578937106450) (lf 53332689952801) (lf 3162479)) (node (lf 12147957909) (lf 1564735) (lf 139104396091565) (lf 136355548954736)) (node (lf 1318945) (lf 7449731143) (lf 140754468831452) (lf 1318945)) (node (lf 101716168319113) (lf 136903762043093) (lf 3326247) (lf 101716168319113))) (node (node (lf 13758505101) (lf 1499191) (lf 59930162520133) (lf 116558433779736)) (node (lf 10256632912558071889926) (lf 11953940565911115702276) (lf 132507192058031) (lf 10256632912558071889926)) (node (lf 55528357437477) (lf 7583965261) (lf 141304157634800) (lf 55528357437477)) (node (lf 4094042157) (lf 8255168603) (lf 3178813) (lf 4094042157)))) (node (node (node (lf 11074084997) (lf 4228243471) (lf 139103322218709) (lf 3195211)) (node (lf 7674638256168252833928) (lf 1116994424628740264) (lf 61029808136231) (lf 126456051843126)) (node (lf 17593863946260) (lf 5436399625) (lf 1007667) (lf 17593863946260)) (node (lf 30239724216359) (lf 5704933395) (lf 3277077) (lf 30239724216359))) (node (node (lf 10134560903) (lf 132503030849705) (lf 6376054863) (lf 3318163)) (node (lf 46730922074117) (lf 68723570860085) (lf 62129722662989) (lf 126458199326806)) (node (lf 1794203) (lf 7315628109) (lf 8389615675) (lf 1794203)) (node (lf 100616656707719) (lf 120960574849172) (lf 3326241) (lf 100616656707719))) (node (node (lf 2751668233) (lf 33538661720085) (lf 53332622835744) (lf 3285391)) (node (lf 12147925125) (lf 12819325111) (lf 1135039063399170220) (lf 12147925125)) (node (lf 158336117121040) (lf 7449731087) (lf 1153060608667254972) (lf 158336117121040)) (node (lf 8560118009301034123428) (lf 123709622493337) (lf 3260715) (lf 8560118009301034123428))) (node (node (lf 9731956871) (lf 34638307581975) (lf 59380406698052) (lf 126454038577176)) (node (lf 100615582834835) (lf 125358017388676) (lf 62129856946225) (lf 100615582834835)) (node (lf 29140078338053) (lf 6510223377) (lf 3187075) (lf 29140078338053)) (node (lf 7315365933) (lf 53332555817045) (lf 3326269) (lf 7315365933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2a36ec3090795 0x157236fc30f086e 0x14ec2b546e1885a 0x1b961cd83cc8dc7) (w 0x1b9e2a6851d0761 0x98a374c51d0ad5 0x1bb612586eb8182 0xa02377c30907a1)) (q (w 0x61c0f682db033e 0x15fc2c285c10bba 0x1bc6003857d0b06 0xcc2379c4e50ad1) (w 0xf3237ac44b088a 0x34400546f78a4a 0x1bee12582828df3 0x9ba37ec39b0765))) (q (q (w 0x174a0ebc27303ae 0xa6c34445d38cbe 0x1aa2380c6b10dff 0x5a409947038ae2) (w 0x1c1e14a86888e0b 0xeea384c4710941 0x19a430f470b81ba 0x1c3e0b486a88e1b)) (q (w 0x148424147118266 0x1a2414886948e27 0x1c5e38086748e2b 0x99238cc53b0acd) (w 0x14742b3471b801e 0x19d238fc3cb0e3b 0x14ec2b447218e0e 0x1c962d280f68e47)))) (q (q (q (w 0x992393c5a501f1 0x4400787298496 0x87c10d82808e57 0x1cb60b081508437) (w 0x1cbe1fe84bb0ab9 0x16aa398c4d10abd 0x1c1c347458b8b16 0x178431f86248b57)) (q (w 0x1c7a383c1ed065e 0x178a1acc35906be 0xa221afc1ed0b1e 0x148c24145e3837e) (w 0x1cce169855a8e3f 0x1a422d3c6650b4d 0x15b2348c0d701b2 0x10b41dd473589ca))) (q (q (w 0x16b62c785ac8e6f 0x9ba39cc20303e5 0x1cf6071873b85a6 0xf4a39fc4bb0abd) (w 0x15042b547418892 0x1d1628f856a8e87 0x11923a3c0cb0015 0x106c19844238846)) (q (w 0x1d2e29283b48e93 0x1cca2f0c5e103d9 0x3fc005474d884e 0x3543a340ff820e) (w 0x1d4629d854e8e9f 0x4d23a9c10502a9 0x10e41e5475581aa 0xcbc38686588eaf))))) (q (q (q (q (w 0xb8c191475989e6 0x1d7633285828eb7 0xefa3afc0070bba 0x1d74310476187fa) (w 0x9823aec32f000e 0x146c24047638496 0x1d9e15e854e8ecb 0xfea3b4c41b07f5)) (q (w 0x4fc3b443fb827e 0x1dae29182808ed3 0x7ca3b6c24b0501 0x1d22166c2cd05aa) (w 0x5ec24142d5885e 0x16362c7858c8e93 0x163e1d8852108fd 0x9ba3b7c0cf0015))) (q (q (w 0x5ec0e64771819e 0x1dd606f873a8ee7 0x12123bbc53b0a99 0xbac355477982f6) (w 0x1df61cd83ca8ef7 0xca23bfc37d08c1 0x1e0e1be878180be 0x1e1621c80f107a1)) (q (w 0xec23c3c2eb076d 0xa5c347478985d6 0x16142c180068f17 0x16163af81ec8b07) (w 0x13823afc28f0d1d 0x1e3628a85190686 0xc9a3c7c2eb064d 0x4f40a9479180be)))) (q (q (q (w 0x1e561af86628f27 0xca23cbc33d0a99 0x304394479986fa 0xbf61a382fc8f37) (w 0x7b23cec37d0645 0x14742a645dd8bba 0x146c23f479f8766 0x1886310832e8f43)) (q (w 0xb3e16782c903e5 0x14742a847a384de 0x81413747a58762 0x1e9e0608264840b) (w 0xec23d4c28f04d9 0x15f400347ab880a 0x17c0e7457d8afe 0x1eb61cd87568aff))) (q (q (w 0x1a9a3d7c0ed0245 0x180416e47b18f5a 0xcbc30f86690f67 0x1ede166855a8f6b) (w 0xeea3dcc24b0509 0xcc23ddc0b507fa 0x117a20bc429082e 0xbec248442986fa)) (q (w 0x1efe02f81228f7b 0x73a3e0c0bd0249 0x4ec0a547c382f6 0x16be33385ae8f8b) (w 0x1a2a3e3c05f0f85 0x4ec059468b8872 0x1a3a3e5c0d10f93 0x4ec0a747cd8532)))))) (q (q (q (q (q (w 0x1f3e0238328829f 0x13ca3e8c4bd0a99 0xb042a747958f2a 0x1c3431d47d3898a) (w 0x17c0e8470d865e 0x1f5e17183c08fab 0x12023ecc4bb091d 0x12823edc2650a46)) (q (w 0xca23eec3cf0a42 0x20c04e47df8702 0x1f8e27285668fc3 0x1f9623f851b0a99) (w 0x129a3f3c77b0769 0x66413647e989ca 0x13c438341f183e2 0x148425247eb89de))) (q (q (w 0x1fbe0d384a68fdb 0x139425047f189ca 0x1fd627285068fe7 0x11b23fbc44908d9) (w 0x153a3fcc387088e 0x12f424247fb897a 0x4cc00e812e8ffb 0x1ffe06b8274803b)) (q (w 0x8aa400c3810655 0x14ec2a848038106 0x201e3f683ce900b 0x52a404c2e30905) (w 0x13442ac480b827a 0x203e18483ce901b 0xef2112c2250e71 0xb8c195473981ba)))) (q (q (q (w 0x16362c680069023 0x9c2409c05d0655 0x11c42514195832a 0x8161028270902b) (w 0x67440bc2d70511 0x206e18486ac9033 0xb84144822702a9 0x20761c9809e844f)) (q (w 0x129240fc0230299 0x208e184882188e2 0x129a412c309064d 0xeea413c4e50612) (w 0x40c0974829883e 0x20b617586d29057 0x20be01182070331 0xd6239cc3d90e71))) (q (q (w 0x243a74359887e 0x16262c480069063 0x1a2c0c581000d 0x17640f640078b0e) (w 0x17662ed81ec8b0f 0x95a0f6c5df03d9 0x17d412b45db8be6 0x95e2f882568bbf)) (q (w 0xcba2f8c61d065d 0x188c19745f38c3e 0x1876312832e8beb 0xe9a197c627065d) (w 0x18c41d3461f8c5e 0xe9e31683a68c47 0x11ca312c64708e5 0x191423946278c96))))) (q (q (q (q (w 0x18be32484728c5b 0x168a239c64308e5 0x199c2e645a38cce 0x184e33386128b9b) (w 0x161a318c6670cad 0x199c12b45878cce 0x17c633385f084af 0x11ca1d3c667074d)) (q (w 0x19a42e144738cce 0x17e633485f88b87 0x1602321c6690c9d 0x19a42ec45818cd2) (w 0x17ce33485f28bb3 0x1672316c6690c59 0x19942e2459d8cca 0x174633285d08b8b))) (q (q (w 0x185a306c6650c19 0x199431246178cca 0x171e32f85c68c4b 0x1652322c65f0cb9) (w 0x197c2f545958cbe 0x1e32f80068bd7 0x17d20f6c65f03d9 0x18fc2de45f58cbe)) (q (w 0x183e31f860e8b7b 0x18da30cc63f0c31 0x18fc31e46378c7e 0x162631f85888c7b) (w 0x181a30ec63f0c39 0x18242e546078c12 0x16d630485b48b97 0x16822ebc6090bad)))) (q (q (q (w 0x18242ff45a18c12 0x16fe30485be8bff 0x1f6a2f7c6090bdd 0x1c7c130460982f6) (w 0x9342c2463f82f6 0x99c1318179049e 0x81400f81988c8f 0x82c2ad401f84e2)) (q (w 0x92c131464989ba 0x7e419e87068c97 0x160a327c4810906 0xf441d186578616) (w 0x644138465d879a 0x192632485568cbf 0x982232c38708c9 0xb8c1df466582f6))) (q (q (w 0x1fec28f86648ccf 0x1f6e013826c8cd3 0xe743ae41f183e2 0xdf41954833873e) (w 0x9d40b98482906b 0xedc1d880b50a42 0x1d2e3a58262906f 0x20e60d181a90b09)) (q (w 0x27a0f8c1f104dd 0x5cc41781d3008e 0x3a42c1483b8386 0x13940d384a2907b) (w 0x10d43a1483f88e2 0xdc41bd832e9083 0x29e053813686e3 0x15b2421c4bf0a09))))))) (q (q (q (q (q (q (w 0x72414348458a02 0x3a43ae48478242 0x212e12885849093 0x2ca3b4c44d0ed1) (w 0x33c09d80b3821a 0x213e00385a8909b 0x194c267485181f6 0x20cc1d848538c3a)) (q (w 0x2e4076858c90ab 0x215e0928123017e 0x3a442cc2530505 0x21761ff83b090b7) (w 0x217e1ff843508b9 0x149a430c1b70399 0x1494141486388f6 0x219e23b852690cb))) (q (q (w 0x167a434c8330769 0x18cc208486b800e 0x21be1f6886d8be2 0x156a438c1630cd5) (w 0x11442bd8873885a 0x69c252487589fa 0x21e602f81d290ef 0x10b443dc0e30775)) (q (w 0x1fce23887f290fb 0x74c43fc47d0a15 0x220602f837d0656 0xcaa441c51f0501) (w 0xa12442c05f05d6 0x6944254887834a 0x211c1438283017e 0x150c16e484790b6)))) (q (q (q (w 0x22261bd84609097 0x1a941be88850d55 0x20f6076883c9117 0x324090488d850a) (w 0x5f4446827b04a6 0x1d822cec59d039e 0x49423082e3016a 0x1d8602f837d0656)) (q (w 0x222a447c4e50a09 0xc4a43ac2d310ea 0x101c3bb488b834a 0x224e29d87fa9123) (w 0x1aac35284bd1121 0x17dc16148918d66 0xabc44bc587112b 0x224643a88909133))) (q (q (w 0x22662aa88990a99 0xb8c24281cb0655 0x226e25e80e3077e 0xefc1a4802505fd) (w 0x226a012c0e3029a 0x12f444c83fd08b2 0x1acc12c8231046a 0x224443a86ab0ec2)) (q (w 0x1d8629f85508693 0xd261a488810d55 0x20be0a6882f04e5 0x176243ac4bd0eed) (w 0x8ec42385e705b2 0x85c2b4484783f2 0x85c2b64881842a 0xe40e74891842a))))) (q (q (q (q (w 0x179a44cc04b0246 0x190e11d84cd0c86 0x163a44dc1f90672 0x224444d889d85d6) (w 0x227e442845702b2 0x22862f8864d0999 0x1e22451c1f90672 0x11741a888a3073a)) (q (w 0xd2444f889d08c2 0x10b41698024913f 0x2282451c1570d4a 0x220c44048a583f2) (w 0xc4a441c2150426 0x193c0e78471007a 0x220c11d81e903ea 0x10d42f985e70c2a))) (q (q (w 0x13cc2b348a786aa 0x193c28d84711153 0x196411d81e903ea 0x1792327c5f30bce) (w 0x22b611d88ab8b0e 0x1aca457c0190909 0x18a244fc89f1146 0xb6414046298be2)) (q (w 0x22c60fc84cc9147 0x200a451c2511145 0x724142480385c2 0x6409248b38246) (w 0x16341778790916b 0x284076832f114e 0xd4402f81250246 0x5cc13948a7886a)))) (q (q (q (w 0x3ec2d6832e916f 0x84411d48b99132 0xb2c2f881f30bca 0x5cc0fa827305a2) (w 0x48c05a80a11172 0xd2402f8375024a 0x229a165c43506a2 0xdfc1a482cb06ea)) (q (w 0xb2e44f846108ba 0x1aca44fc4f30ad1 0x17bc19742cb8596 0x7dc263823b114f) (w 0x10d421d854d1102 0xa1a45cc53b100a 0xa0245dc2150426 0x56445c48bd842a))) (q (q (w 0xd241bf88b8917f 0x7dc2aa48b988c2 0xbc42c748c18992 0xcd43f248c3898e) (w 0x183c2f647e5898e 0x21ae43580c8918b 0xb2c1a488bf1171 0x224415488ac9173)) (q (w 0x11740ac88050dc6 0xd2416588c11172 0x22e601d84a48597 0x22fe02980bf0249) (w 0x1282460c4710901 0x23261aa88c786b6 0x22e245ac0531169 0x226c24048b98072)))))) (q (q (q (q (q (w 0x22cc45d81cb0a46 0xce445848bb8246 0x232e238847e9163 0x2282457c17d115d) (w 0xcfc24248cd867e 0x2e420848cf8676 0x18842fa85830c6a 0x234e16e856891a3)) (q (w 0xeac1f780a5074d 0xeae0fc8642814b 0x1a52321c2d304e5 0x3a42c048d58a66) (w 0x48c2f388d781da 0x7d40e5817d0476 0x22d442488b291b3 0x229424084850a46))) (q (q (w 0x1c2424c899119e 0x164c03e80930682 0x3a42c0857d0b2e 0x5f446c812301da) (w 0x10ec42481f50396 0x164e22a845307da 0x148c1d7884708fd 0x48414382850b3a)) (q (w 0x8ec2f481c50396 0x8ec2f388d703ea 0xca22cbc1f502fa 0x13cc33086190626) (w 0x16741ab83288b3b 0x167614281c9034a 0x167408d827f039d 0x148c28d856b0ace)))) (q (q (q (w 0x233c1d588c10902 0x220c0ac84590b2e 0x196c1a984f28757 0x146c45a85830ace) (w 0x1204242889901d2 0x226c46c88bb1182 0xeac22f837f1106 0x96446a88830b26)) (q (w 0x15aa1d5c2cb0692 0xcfc23f45938a86 0x167623888b88b2f 0x482423c4bb0aad) (w 0x149c1d380a50156 0xac4154854f08f2 0x8ec37185e5115a 0x1004203815908aa))) (q (q (w 0x2960fa853b1102 0x24c22983731151 0x16542f580710476 0x16742cd859f0c62) (w 0x28443580c9006e 0x5f40528123024a 0x102420381f50396 0x1e0201bc53b1102)) (q (w 0x11542b3864f06ae 0x1004204815908b2 0x3ea038c53b1102 0x11c40db85d50b16) (w 0x28443588b50906 0x22040e78123024a 0x1212052c8990a76 0xd4c2b340c98992))))) (q (q (q (q (w 0x153a1b9c43b08be 0x227a2cac4c903ee 0x48c05281a704fe 0x196411d8059039e) (w 0xdcc2f885f30bca 0x101c12c803700e2 0x165444084010812 0x38c33340378a76)) (q (w 0x151c23c852680e3 0x11e63d0854e814b 0x21aa318c36d0651 0x11c4293464f8142) (w 0x21ae1bf832a9093 0x165626487650b29 0xd2416580370755 0x5c0e740378d56))) (q (q (w 0x5f402981d28597 0x1d960e382848757 0x48c09280390c9d 0x5cc0e9489983a2) (w 0x1a9416980e304e6 0x17c44c489b8d66 0x226601b82590756 0x4940e980b5116d)) (q (w 0xdc35982d300be 0xcaa44fc899080e 0xff4352805f00e2 0x15aa038c89f08b2) (w 0x221403848a585ae 0x2012038c89f08b2 0xce42c7489f857a 0xe4419458f866a)))) (q (q (q (w 0xdb409181d10762 0x49405f832b0b1e 0xdc44c805f05d6 0x227c417489980e2) (w 0x70c352889b01c6 0x13ca44dc15700be 0x226c44c465b8cb6 0x1d7244dc03700e2)) (q (w 0xe7c2c7836d007a 0xec44428327073a 0x227e175805f03a2 0x227a454c43b0ad5) (w 0x226c02f81d302fa 0x15a244dc071006e 0x89441d48b38a86 0xaf40aa827305be))) (q (q (w 0x201422780850716 0x106421586b30662 0x44e089842d01c6 0x44c112c89f0d49) (w 0x56433586af02ae 0x9040f941138756 0x7c4139883b0406 0xcc4402838b057a)) (q (w 0x38c20c842b0d66 0xa8c11281c3085a 0x70c08a83ab0226 0x55c44d8071006e) (w 0x56433583490d5e 0xe2c04d40379132 0xdc3554071810a 0x187432984ca806f)))))))) (q (q (q (q (q (q (q (w 0x83a0f8c1ff0227 0xdc353420389ae 0x8961ce83b0806f 0x120a1a4c2df03e5) (w 0x1cc04d43ab88e2 0xef41a282fe8137 0x1c4c1d8442b8776 0xde295803689af)) (q (w 0x1c4e21d84350c39 0x20ee21d84350c41 0xcc242ec39d10b9 0x1e92226c44d089e) (w 0x153244cc837057a 0x1f6c137489b8a7a 0x227e03b814c8fb7 0x1a9a45ac0e30f45))) (q (q (w 0x16c4354037806e 0xc8c1aa845e90d7 0x131c23f48bb86da 0x232422f48d785ce) (w 0x23660d882849193 0x17842ee8589107a 0xd4c1a784a091b7 0x2a464c8c911bb)) (q (w 0x27404f807f00e6 0x194035800a91bf 0xbd405f83b691c3 0x544114808a91c7) (w 0x15cc2ab408b82a6 0x239e268855691cb 0x11fa44cc2eb1131 0xc1425048e98976)))) (q (q (q (w 0x1fb436e48eb89ce 0x39c144819d0fdb 0x1b8c476c6ef05ae 0x1a409548ef8612) (w 0x43c00548f181aa 0x67414448f38216 0x23de275856691eb 0x163247cc1fd1141)) (q (w 0x197447dc0eb01de 0xd8247ec621065e 0x13ac181835986b2 0x23fe17183b886c3) (w 0x11c4480c2eb0905 0x24161ea83ba9207 0x157a483c05b1001 0x16c3ef4909883e))) (q (q (w 0x1dbe06f876e8fbf 0x242e1f683f50765 0x149a486c0f1079d 0xa41dd490f8a76) (w 0x1b43aa49118772 0x1c2e1ef870a8eab 0x9d2489c17108cd 0x20a248ac2950326)) (q (w 0xd141de491787ba 0x92c29343458776 0x246e20e83c09233 0xc56088831507a5) (w 0x11a248ec4d1091d 0x135417f491f82ca 0x16c091492189a2 0x249628f82829247))))) (q (q (q (q (w 0x1c8a493c4210775 0x64c138492989ca 0x24b60b7846e9257 0x9ba105c20b09bd) (w 0x1dc04f44df8a6e 0xb4c39843918722 0x3741ec83ba8a6f 0x1cc62b98730925f)) (q (w 0x9c2498c41f0771 0xa4098493381ba 0xa2c13740218042 0x24d6145892a8263) (w 0x145249bc6f70509 0x157c16684f7047e 0x6f411f81e29273 0xcfc1f6832e9277))) (q (q (w 0xb6416d8706927b 0x2506399868e927f 0x1284252821d0365 0x153419d83229287) (w 0x15724a2c4c306ee 0x30c2c64947859a 0x101c3d249498176 0x3c437b82828f4b)) (q (w 0xae615c81f29297 0x153c00b858d1279 0x2536130855104c6 0x4ba4a7c2c10aa1) (w 0x221c0c343e587ca 0x17742c485c501ea 0x7f42aa49518bc2 0xf3a2aac2c104c2)))) (q (q (q (w 0x254e07a8285007a 0x12024aac39b101d 0x10e44774957897a 0x25661fe880491df) (w 0x1cf232fc0e50cbd 0x20241df495b8516 0x1c7638e83cc9013 0x187a4aec33d0645)) (q (w 0x10e43f1495f8bea 0x10e42b349618a76 0x132c2a749638a76 0x259e20386fc92cb) (w 0x25a608380670255 0x137239fc2bd0e7d 0x222226ec34b041a 0x10e422d4889880a))) (q (q (w 0x1bc11e87e092d7 0xd961b2846e92db 0x10424b7c5410a4d 0xb840aa4411866e) (w 0x14743ab40818102 0x142a4b8c373069e 0x20a24b9c33f066e 0x140c458497587aa)) (q (w 0x24ee257893a9163 0x230a4b4c29112d1 0x7d42ca48c38816 0x237e0b188de8b2b) (w 0x24e21b0c43f06c1 0xcdc2c74939895e 0x1f9619b87e48b1f 0x1ca21b0c36f06c1)))))) (q (q (q (q (q (w 0x1014197497782f6 0x11c43a4497987fe 0x14de213853692f7 0x5324bec2d310e5) (w 0x157e2af84dd89ba 0xaa405088b90b09 0x7341328261042a 0x69c125876d050a)) (q (w 0x7340fb826092ff 0x1c6c0d3824b12fe 0x189c293471b8496 0x3cc13d858d12ff) (w 0xf34371830b0612 0xe6c17582ed0796 0x99213dc39b0762 0x12c0e749818306))) (q (q (w 0x3c437249838352 0x261e34a8675130b 0x20da4c4c56f0e65 0xb4c25886ab0ef6) (w 0x35c21c89869317 0x14e429584df0d4e 0xb4c2b7898b0a5a 0xb4c406803689bf)) (q (w 0xa6433a82970d12 0x1aa421686a509be 0x15bc4c483fd084e 0x203421c8984901b) (w 0xa6433a828f0d2a 0x10b435283fd09be 0xa3e4c484270d52 0xa6621c80f10ddd)))) (q (q (q (w 0xca226fc39b0f11 0x3ac1e7480d86d6 0x11a24c3c3090746 0xaac140498987ce) (w 0x1dac251498b8552 0xbfa3b5c217042a 0x12261a2802b0912 0x11c44c6c3090941)) (q (w 0x26463338322931f 0x129a4c9c0f10241 0xc2c27283cf0072 0xcbc30e858d0c5e) (w 0xeca4cac52106c2 0xc3c3ae49978a42 0x266637283cb01d6 0x148417384bf08fd))) (q (q (w 0x267612982849337 0x1e5c1d8499f81e6 0x166c06249a18816 0xa541f249a38afa) (w 0xf960fa8188852b 0x268a1b2c36508d1 0x269607880f301ea 0x11aa4d3c4270ab9)) (q (w 0x116a212c38d084a 0x14224d4c3ef07ea 0x23da4d5c213043a 0xf5449848f78a3a) (w 0x14240fc88529263 0xfd430f49ad8a0a 0x8a410482b88c3f 0x54c39681490296))))) (q (q (q (q (w 0xa0401c80f88293 0x10c1e942098506 0x10f42b3403f807e 0x5ac0a842298a82) (w 0x1cb649285688573 0x1c1a179c2f30769 0x1baa4d7c43d087e 0xe2419846eb849a)) (q (w 0xcdc22e438f871e 0xdb438349b188be 0x19fc037866c9367 0x16242ea81b48cdb) (w 0x10442fa8634936b 0x61c2c485c88823 0x26e61be8508936f 0x26ee1b683030645))) (q (q (w 0x26f614285230945 0x26fe0d682db0ed9 0x10324e0c17b04c9 0xfcc4e1c5f10c66) (w 0x14bc18c83d287e7 0x98c00b89b6938b 0xd4428249c784c2 0x12124e4c4eb0ace)) (q (w 0x272e17583b504be 0xc2c0d784f1094d 0xcbc31089490c4a 0xc0c1e541af8e0e) (w 0x252431349cd887e 0x1c924e7c3090616 0x60413047258b02 0x274e145826c93a3)))) (q (q (q (w 0x18824eac0a11345 0x13ca4ebc4370866 0xa340ca49d9842e 0xb943ae40db81b6) (w 0x197e145865e832b 0xa0a4edc0e5077d 0x1b8a4eec24b01e2 0x10c18b49df8872)) (q (w 0x278e0bd81d293c3 0x9ea4f2c49b0501 0x1db213dc53b0872 0x30409049e7834e) (w 0x27ae262870693d3 0x17824f6c1a703a1 0x69c41149ef857e 0x27c618084a89047))) (q (q (w 0x141a4f9c0f1126d 0x149448649f5897a 0xe8c29349f7850a 0x27ee06a812a93f3) (w 0xf3a4fec0f30799 0x108423549ff8e4a 0x280e3a282809403 0x281607888651219)) (q (w 0x1762503c41f1221 0x2632504c5cf03f6 0x1bce27286f30a36 0x282e14881030511) (w 0x612506c0e7101d 0x7fc2404a0f802e 0x1ba436e4a1183f6 0x93412788389427))))))) (q (q (q (q (q (q (w 0x285e2c6861a942b 0x1fb2393c5810e4d 0x3d440347ed8612 0x17142ee48078622) (w 0x14f4201854c9433 0x39c40b86e89437 0x287605d8724902f 0xed250fc4e90e0d)) (q (w 0x1faa510c2eb0736 0xc243f94a238802 0x209e0d38826944b 0x289e36e85211319) (w 0xc62514c37d12d5 0x5ec4ab4045808a 0xbac1da431988e2 0x2f405b88da92af))) (q (q (w 0x28b6074811e9457 0x188a44cc4071131 0x2dc3ae46238b1a 0x28c61268260945f) (w 0x159a451c8a31159 0x193a519c43b09de 0xbac3a5464f8032 0x16542c2474b8182)) (q (w 0xbac20182248b2b 0xe8421e83ca844b 0x161c3264a358612 0x28e61278850946f) (w 0x1f2a314c6290709 0x2e4090410b8216 0xbd42414a3b81d6 0xc444104a3d82fa)))) (q (q (q (w 0x10fc1974a3f8352 0xcac19d84609483 0x165c2304a4386ea 0x57a522c37505ce) (w 0x16fc0af4a478b7a 0x69c2bf4a49865e 0xd4427585088aff 0x293602f832a9497)) (q (w 0xdf422d4a4f866e 0x294e10c81d094a3 0x29562ee81a50b05 0x295e29e83ed0a99) (w 0x296629f82bf0a9d 0x7dc3834a5b8e0e 0x297e29d87e294bb 0x1424530c1f90a09))) (q (q (w 0x17d431a840e94c7 0xc8a532c43f0c6b 0xcec31a4a6785ce 0x29ae202846094d3) (w 0x3c401a803313ed 0xace159813894db 0x270a537c5d90b9d 0xcdc2824a718986)) (q (w 0x29d6261854d14e7 0x2682537ca6f0369 0xbb42c64a778736 0x29ee1c089aa94f3) (w 0x98253ec19d050d 0xff45144a7f83ea 0x7e00f812a9503 0x128a14ac0d70529))))) (q (q (q (q (w 0x13943f18a838a36 0x161c2fb82c6950b 0x2a260d387ec950f 0x160a4fdc06d13f5) (w 0x6c44034a8b81ea 0x86411084a2951b 0x213e4278208951f 0x73a548c1ff0a15)) (q (w 0x1c6e0bd84710e36 0x482549c0c30b05 0x74254ac04b01de 0xec4ea4a97807a) (w 0xe6c37283cb1533 0x3c0be81d29537 0x2a7e1aa83ce953b 0x23ec2c68311079d))) (q (q (w 0xad615a83f89543 0xfe617885970761 0x149a2cbc5730e99 0xc3c463474d87e2) (w 0xd5c38c48c79332 0x2a8e21f83cb1333 0xe6c2c188c70c41 0x2a961aa8998918f)) (q (w 0x16341e7804b152d 0x146c2b44a9791f6 0x198c19789d907f2 0x148c1fc85f2954f) (w 0x150c27982b70cb2 0x16d41af81371166 0x14f42a84aa7954e 0xfb44684aa98806)))) (q (q (q (w 0x22143c4830b0b1e 0x23461aa80bf0736 0x2aae2c68225065d 0xec2556c4c90a9d) (w 0x163c5554aaf85e2 0x2fc1aa888511a2 0xac43a2458f8172 0xecc1f885270bbe)) (q (w 0x11c437280eb04b2 0x22dc24148858736 0x177a45bc0b5075e 0x25bc15ac51f056a) (w 0xe6c12c82d3116e 0x14f415a8526916f 0x221445b86b30806 0x28f41fc8589118e))) (q (q (w 0x3ac12c839b08e2 0x177a15ac6e501de 0x84c0db48858562 0x190a45bc1cf03a6) (w 0x173c45b8173016a 0x46407580bf0b02 0x1b9407782b51442 0x230c4cc8aaa856b)) (q (w 0x288405f82b50d66 0x1b941e580eb01de 0x115452442b58736 0xf3c08f805906aa) (w 0x242c46380eb1476 0x28f451f82b50766 0x1661cd847107f2 0x16405c843d118d)))))) (q (q (q (q (q (w 0x11c451f8a3d07f2 0x17c202cc2b50736 0x12c09048c786aa 0x73a468c8fb0b1a) (w 0x12c1e78999807a 0x46445b4a3b81de 0x163c2c083cf0b9e 0x2e405f839b1476)) (q (w 0xaac12b88949557 0x11f423d85530a4e 0x95e1f683f70762 0x154e1d7847d0eed) (w 0x221415480a50a9d 0x8dc2f084f31166 0x5dc29d815f1102 0x72c09185530762))) (q (q (w 0x16fc47d8a970cb2 0x2fc19785f30c3a 0x2aac0bb82571186 0xe6c12c8a210172) (w 0x190c3598439087e 0x28845558173016a 0x26ba02cc2b500b2 0x7440bb821507f2)) (q (w 0x28ec143852304a2 0x163c0d289530096 0x1b941cd890d1442 0x2ab202cc05901e2) (w 0x95e21e893f1422 0x18d202cc0590d11 0x177a15ac5450452 0x22dc293818903d2)))) (q (q (q (w 0x23f42e785c907e2 0x1624313805f0606 0x3ac07888fb0b02 0x154e19d83cb01de) (w 0x259229bc5730a6d 0x17c4383864d0a7e 0x14fc2a7458f8806 0xc2417685528bbf)) (q (w 0xf2c12c83b3076a 0xad2442c6e50736 0x12ec26886af14e6 0xad61fe89790aba) (w 0x1b7244ac309116d 0x79c0db49658736 0x22dc1f2818903a2 0x16242e4896514e7))) (q (q (w 0x46412c85810b9e 0x3c402c8885017e 0x221637280ef01d6 0x154e1e583090aa5) (w 0x2aae19785d7116d 0x23ec3c08351065d 0x15145324aad8792 0x126c2934a6588aa)) (q (w 0x26bc15482ab1166 0x57c11b82330b1e 0x10fc29d832f0b7e 0x84c22a839b0d66) (w 0x6c0e981cf14ca 0xcec55688bf0026 0xecc02c83b51216 0x17ca119c8850736))))) (q (q (q (q (w 0x8cc45b85cf087e 0x2ab4009801b01e2 0x242c54a83b30676 0x8ce1cd83b5110a) (w 0x8cc2c7c05f0241 0x4641d783268467 0x20403d48bf8792 0x4ec09e800b03e6)) (q (w 0x190c0a58023040e 0x1acc0b282d3029a 0x2212011c6950d52 0x2ab2040c233117e) (w 0x109c3594643887a 0x10c43bb86a90046 0x10e407880e7016a 0xec43218333067a))) (q (q (w 0x2fc442839b0102 0xf9451d40238466 0x2062e58a970b1a 0x2e40408a4f065d) (w 0xd5412c8059017e 0xfb41cd8023079e 0x190e11983af110a 0x16242e785c914e5)) (q (w 0xb9419748bf8b02 0xf3c1aa843d1477 0x2e40118081110a 0x96402c8233017e) (w 0x8e1cd86430762 0x1660e783e503a1 0xed41e7831d0241 0x8c34440818736)))) (q (q (q (w 0xad410e81d08047 0x1acc0af82cd045e 0x9342f082110d56 0x18e420783f10a4e) (w 0xc0c09285b911a2 0x22dc0ba85890c5e 0xc742c085cf0612 0xcec1e580ef01d6)) (q (w 0xed41d9855301e2 0x23f2119c39b0dca 0x288418182330806 0xecc1da833b0796) (w 0x7dc54342338736 0xa2428f88a4856b 0x67434786950f4e 0x8cc009801b039e))) (q (q (w 0x3c4073839b076a 0x30434742338dca 0x8c152823307cb 0x22da119c535022a) (w 0xd5c3834553893e 0x2ab404046438e32 0xecc1da833b1216 0x2902442c2330736)) (q (w 0x29dc19748a5887a 0x234621e843f0a76 0xf96442802307c9 0x22da442c0230d1d) (w 0x17641ad85cf0942 0x73c0e982130e0e 0x9340fb89ae9483 0x84c44287a704ce))))))))) (q (q (q (q (q (q (q (q (w 0xcec00d81cf03a6 0x2fc02983b3076a 0x8ce1cd823307ca 0xf9647d8303065d) (w 0x9340fb8213150d 0x1e9c13381cf03a6 0x101c18e83e50036 0xecc1da83ff080a)) (q (w 0x1b941e5868f0182 0x8c11984390736 0x255a119c6890047 0x88432143e58182) (w 0xb04321c7190dc6 0x8843da48858806 0x9442f047b586ae 0x17042e88a72949f))) (q (q (w 0x1cea532c5f10c42 0x16254bc0d7051a 0x29ca556c52704fa 0x11cc31385c10bae) (w 0x149c1f88a649563 0x2a645f80a91562 0x189c2e483f11559 0xbb4181875c94cb)) (q (w 0x8d42678504955b 0xbb418180a89567 0xc7401d833b0736 0x1b941cd83cb12ca) (w 0x16342c48a648153 0xc741cd82ed155a 0xcec01d80f30612 0x1b941cd83cb0152)))) (q (q (q (w 0x28841cd83b3076a 0x1acc54b86948153 0xc3c0d1870692cb 0x2a5e157852694cb) (w 0x206654288190e69 0xcaa4b2c9650ce9 0x3c4578a9d0a06 0x8cc05483af1536)) (q (w 0xff439985730d5e 0x211419545038d52 0x5c0e781d304fe 0x1cce37283af001e) (w 0x21161ab8ab30a11 0xf2c01d873313a9 0x1aba399c6e50736 0x140c35587330a6e))) (q (q (w 0x140e35482330152 0x74a165c00f0595 0x2592399c00f002e 0x140e11985030a8a) (w 0x73c2ea827f0aa5 0xd5c00780170c3a 0x100c38c86e31536 0x8cc28186b30816)) (q (w 0xe6c1e5803b0152 0xdac19545038dca 0x22da2a9c6a908d6 0x96428148af8b9e) (w 0xd3c1ab85048a07 0xf2c00c8a989567 0x8cc1cd86e50762 0x140e28182590152))))) (q (q (q (q (w 0x19d250ec0c31439 0x140c3474a998466 0x5d40fb8266956b 0x2ae62a0832e956f) (w 0x2aee2b6856b06ae 0x1c9255ec1f903a5 0x1b941cd83cb0076 0xd261708348957f)) (q (w 0xc24560c5310d59 0xe6c1e586951587 0x2ab416c8742958b 0x1ca40bd81750de2) (w 0xf2c01d824b01e6 0xecc1da833b0dca 0x2b1656287438736 0x1abc2e887e3116d))) (q (q (w 0x7dc10987310bba 0x1aac28f824d057a 0x99c0e981cf0d52 0xbd4009872904ca) (w 0xed41fe8ac502f2 0xe6c1e5803b0766 0x273c4b747318dca 0xe6c17582e5155a)) (q (w 0x22c40e94ac58176 0x149c4e7817b090a 0xcac19b840f07e2 0x4ac0238ac50762) (w 0x18e405a839b0e1e 0x92c14f89490caa 0x39c281853504ee 0x1b941cd83cb0076)))) (q (q (q (w 0x1cc450e83f1956a 0xec1198a99156a 0x1514372839b0796 0x6417588be8a07) (w 0x99c0ff84cc8e63 0x1d0a458c17b0c12 0x22523a1c72902f2 0xb642c94895863a)) (q (w 0x92c0ba86f0917f 0xafc32146f182f6 0x93c13186b30806 0xf2c0bc8175157e) (w 0xe6c1d983b50676 0x93444286b28c87 0xf2c321826504ce 0xe6c1d983b50676))) (q (q (w 0x127c38c82c68c87 0x161c2e885f7116e 0x9341098ab70bba 0x99413381cf03a6) (w 0xf2c01d81790026 0x22161cd83b50dca 0xf2c01d8a1d0c85 0x1a0a321c6e50736)) (q (w 0x140c321874307e2 0x17721f8c233156a 0x273e37182c105b6 0x22fc378826107e2) (w 0x3cc3a180c30b06 0x140c55a86430496 0xe6c37283cb0076 0x259434743f18466)))))) (q (q (q (q (q (w 0x174c36f88b68a07 0x190e2d285a90be6 0x177453285d1116d 0x190c07b46df839e) (w 0x5c1d8885d080a 0xec54d800f0032 0x1b94050839b0796 0x8d433089d88c87)) (q (w 0xd5c2a1835f0c3a 0x10142b6856b1576 0x2174448827f034e 0x5c39981cf0762) (w 0x190c54d800f0032 0xf2c37282330152 0x15aa054c3f10736 0xb1a321c5430552))) (q (q (w 0x190c20389790bfe 0x2afc12782630606 0xecc1e5817902ea 0x221455f49658736) (w 0x28744b28265049e 0x1b941cd83cb0076 0xb1c0fb81cc910b 0x1014514496584fe)) (q (w 0x2aec0cf835709e6 0x25944f3876d0ada 0x22fc3788261139e 0x25242c186630bf6) (w 0x92c07987430186 0xec11980a9110a 0xfc4372839b0796 0x18cc18185f08153)))) (q (q (q (w 0x18ba1f8c33b081e 0xc0c18485fb8c3a 0x1524442c5270e87 0x149a4b2c33b07e2) (w 0x8c42ee49cf8c5e 0x100c3104a65846a 0x109c3544a9b8816 0x28c615f8a30956b)) (q (w 0x7ac1578849036d 0xc2418e87309093 0xcbc2eb81b68e63 0x1ca20dbc3030612) (w 0x1f255bc0c302f2 0xc2c556407d843e 0xd44cc421f85ca 0xe401881ce9333))) (q (q (w 0x2aba4ccc999079e 0x1aa255fc32f119e 0x239c3554ac78ae6 0x1acc3578ac7156a) (w 0x160c3284ac98872 0x233c17a824f1162 0x5ec1d983b504ca 0x10f421f8abe9163)) (q (w 0x5ec4cc88b11292 0x22c6054839b1592 0x18d255fc33d0a15 0x25ce52583ed12e6) (w 0x2afe1b88abf065d 0xed2564c33d10a5 0xe6c565c3b314d2 0x2a421c843d087e))))) (q (q (q (q (w 0x8c42a189ae959b 0x5d412e81d10a4e 0xf3c4cc804f0072 0x2654197821f1292) (w 0x30c21f843d0736 0x2a567c2e50176 0x237c04d8ad180c6 0xcc43358389010a)) (q (w 0x25cc199822d046e 0x4ec56783b10c6a 0x5a40818149027e 0x1aa434a8675156a) (w 0x10f421c84310736 0x8cc56680b5087e 0x26e35988b10152 0x24f4116c24f0b19))) (q (q (w 0xed4304826505ea 0x27fa458c17b0766 0xbd41278acd86aa 0xe6c1da82651162) (w 0x275c20748b182f6 0xbac1d888cf07da 0x2ec4a485830c72 0x5ec4cc88b10186)) (q (w 0x2a4119839b0136 0xf3c079857c8137 0xcec20783f10c66 0x2b3e07980ac87e3) (w 0xed4485843907e1 0x92c4a98ab70766 0x159425343f18736 0x28ea569c1a713ce)))) (q (q (q (w 0x28ee4a4843d087e 0xa0c0d3856312fd 0xf24191497f850a 0xfb4207833712fe) (w 0x252431c8a3b0762 0x92c4a980a907e2 0x2a421c809b0736 0x233c1f6840e87e3)) (q (w 0xec417888a4881f 0x18e40bd839b081e 0x25e455742f19292 0x160c178843713ae) (w 0x5ec39480bb1292 0x92c55b895307e2 0x26e054839b0136 0xe6c1278aad13fd))) (q (q (w 0x68c3f584a685e3 0xfc631087070c4a 0x189c25381c70651 0x149c21f83f0881f) (w 0x5d415f854912ca 0x101c178826504c6 0xed448583b30816 0x8bc1c242f18736)) (q (w 0x68419481d10462 0x1c1c185804f0c56 0x93421f822f8be6 0xca21c2c99902ea) (w 0x10de1e783510062 0x98c15f8965045e 0xbc44cc8175070a 0x242c1d9840b080e))))))) (q (q (q (q (q (q (w 0x2902117c39b076a 0x93416082130dbe 0x99c0e781d30a46 0x40bc801304ca) (w 0xed4485840b045e 0xf3a117c39b0766 0x16042e78725112a 0x30c1cd825d1332)) (q (w 0x2b3454d42f18176 0x30c1cd89990b06 0xbc41d883858176 0xbc6117839b04ba) (w 0x8bc315c94911a1 0x266412f88048c73 0x8bc1cd83af0c72 0x18e611980a90136))) (q (q (w 0x3de1aa80f7079d 0x2524003832f0b52 0x1b7e05d80c30736 0x2256185804f064d) (w 0x132c0d483110fd1 0x14ec293854f0c4a 0xe6c54d861d0ca6 0x1b7c21f840b07da)) (q (w 0x102c1c2817504be 0xbc431c83b107da 0x26c0548233045e 0xe143c4422f8736) (w 0x8bc0bd89991162 0x26c05482330736 0xd6c2c6840e845f 0xf3c1f880f306a2)))) (q (q (q (w 0xafc2a489650a4e 0x98c203840b02ea 0xecc1da87291216 0xe6c1258953156e) (w 0x254c04d80a90c56 0xbc6117839b0496 0x67c3b982150ed9 0xafc16085890bc2)) (q (w 0x5ec39482610176 0x92c55b895305e2 0x26e1cd809b045e 0xf3c407831d14e5) (w 0x8be4c4867a842b 0x273a178c4390151 0x17221c2c56109ca 0xd5421b43f18c1e))) (q (q (w 0x16401c83ce881f 0x17241858437809e 0x1526000840f0c3a 0x2842e485d50429) (w 0x1c9439883ce842b 0x8542b0c0190736 0x6417285490c3a 0x8cc28142158736)) (q (w 0x158c29345038136 0x18ae07988588b93 0x29e42e4c2530b92 0x73a31cc39b0c5e) (w 0x267c2c6801b0026 0x1cc40d386388e63 0x152430e832f0c73 0xcec485843f0736))))) (q (q (q (q (w 0x1cc61cd83b3076a 0x65a3f4c00f0655 0xb9430e419789b6 0xe6c10f85c90c5e) (w 0x1fa226dc43f087a 0xcdc19147e9866e 0x10fc21e863510b3 0x70c2a283b10152)) (q (w 0x94429348a58736 0x18d43f489a29163 0xec421f843d112a 0x151428187310736) (w 0x70c01180a90136 0x7240e382008fd3 0x17fc1af82c50656 0xb641a0833f066e))) (q (q (w 0x18ac31a897f033e 0x1cc43f480a3133e 0xec421f843d0136 0xf241cd85450a06) (w 0x7260e180a9114a 0x6426d89a5079d 0x140c398839b0392 0x70c05485450136)) (q (w 0x201c16589a28393 0x1cc40e481a7133e 0x140c011809b0152 0x3120e4c1c30a8a) (w 0x722100c99f0596 0x7260e180a90872 0xbc226dc251152d 0x7f40c442f18386)))) (q (q (q (w 0x149c15585da8313 0x6242e085c708e6 0x8541fb8a571552 0x1400c85030046) (w 0x2a404d840f1332 0x2ac20c4c39b0386 0x28c1e78527063a 0x8c1cd85610142)) (q (w 0xfdc00c81c30136 0x8c04d80a9042a 0x1c9218ec1890386 0xc7454f840f8142) (w 0x8c00c80a90312 0x10da0c4c39b0386 0x167c2f885c706aa 0x1400080c50b36))) (q (q (w 0x28c3a1890e863b 0x10de20789a3079e 0x17542f9858b01ed 0x3c00b88b70b9e) (w 0x102c18e84370006 0x140c0c483b107da 0x2a4011809b0736 0xc2c1e740f78386)) (q (w 0x1634468418981ea 0x163431285c8863b 0x10fc2a4832f0c42 0x2a404d839b087a) (w 0x10de00c80f70386 0x10da281c0fd0015 0x8d44ec443785ca 0x9e439989af0ad2)))))) (q (q (q (q (q (w 0x172429389a304a2 0x18940d2819f0cc2 0x2a6c2d082010c3a 0xe6c468853b0816) (w 0x2a41f680230136 0xec40e486b30386 0x10fc1cd80f7086e 0x22c207bc1c30152)) (q (w 0x11c41242018a7e 0xa3408181690256 0x9e634a86750d52 0x10f421f82150d1e) (w 0x70c054809b0046 0x85617880f7016a 0xc7221bca0d0255 0x69c4cf88070596))) (q (q (w 0x3dc0e180a9042a 0x73a07bc1c90d66 0xb3c02382e111ea 0x9c4137812b02e6) (w 0x10e4354816901ae 0x1a5414680db01fe 0x1aac01186750152 0x36e0e1809b0d1e)) (q (w 0x18e207fc7cf0255 0x152421f88d10c3a 0xecc1da890b0816 0x2a41cd86b301b6) (w 0x3dc0e481c30136 0x3de087828881b7 0x149a0e4c4df01b5 0x168423b80c50146)))) (q (q (q (w 0xbd429d88d10eee 0x26c054839b0762 0x1bf406d81c30046 0x137e11d8860842b) (w 0x152610e82190e45 0x137c29d8881039a 0x132405288b700ba 0x137e29d84790ff6)) (q (w 0x15860e8831f0a15 0x15840e585010655 0xaa4424856909e6 0x12140bb82c303d6) (w 0x149c23884df0a96 0x1405080a3079e 0x28e30e86610a76 0x5c51e8471116d))) (q (q (w 0x28c0628001001e 0x175c2d085ff0bde 0xfb41cd843f11a2 0x26c06d840b0152) (w 0x8541d781c30046 0x28e2a388668003 0x36c1cd800112ad 0x72e17580da8003)) (q (w 0xbac49f81770191 0x3cc31583cf06aa 0x36c00088c30736 0x3260e180a907da) (w 0x2a41cd89990639 0xbd410a80c90386 0xc7405442c381b6 0xbd410a80c90386))))) (q (q (q (q (w 0xd5412b431d81b6 0x6941e7851f050e 0x11ec18e80f512a6 0x4461839b0586) (w 0xb0e0e180a901b6 0x230c1cd893f154d 0x24a18ec0db0002 0x22b42de809382ba)) (q (w 0x24c11d44df8bc2 0x16cc2d785eb0b6e 0x9fc26f82b7014e 0xd541a8835d079e) (w 0x2a74165819f063a 0x11c44d1800f002a 0x132425e854b0a46 0x121424189990a8e))) (q (q (w 0xfb420380230136 0x85406481c30152 0x41cd82c3076a 0x231c2cd401581b6) (w 0x5c4d280c5079e 0x32416183b5002a 0x2a41cd821507da 0x230c0e180230136)) (q (w 0x1dea000c0db0002 0x2d400f401588ea 0xa340818169076a 0x1a3c33a86950d52) (w 0x8c1cd8439002a 0x11d40e180a90136 0x431a401581b6 0x10fc17881c907da)))) (q (q (q (w 0x25ca00fc1c30152 0x269414286af038a 0xfe400b85230b2e 0x72c1da801f119e) (w 0xbc434786b30d52 0x2a41cd81c9002a 0x406d81c30136 0x5606083b28003)) (q (w 0x252400fc24b12a5 0x12602483288047 0x12cc0c784d30929 0x8e1cd80228127) (w 0xb204dc8b91285 0xa2c54c402d80e6 0x12b424840a7851a 0x31624e81b48153))) (q (q (w 0x32633d80c10d25 0x3fa06dc0790015 0x2a207fc3cf01ce 0xb8c3bd80a98326) (w 0x7260418096831f 0x2b3a083c1070bc5 0x6c2c1862b0566 0x92c0118265076a)) (q (w 0x72e2da839b003e 0x7ca040c0f10101 0x5340a58075027a 0x3142934215859a) (w 0xace0c989d2818b 0x1a52161c33b0769 0xa52053c68f014e 0x63c40d429582c2)))))))) (q (q (q (q (q (q (q (w 0xe6c1d882f18796 0x52609d8148863b 0x7ca1aec4e90a11 0x6d21fcc2cd1016) (w 0x267c31584958432 0x1406176832689bf 0xcba2a3c0010d11 0x217c4d888fb069e)) (q (w 0x10e408b80bf08be 0x10e437286750ac3 0x1aca2c5c39b0eae 0x23f433a45978e76) (w 0xcec21c89cd05da 0x162c1d983ff076a 0x3cc10f458b8736 0x168647d88d08b3f))) (q (q (w 0x2e405f8aa11581 0xe6c33a869511a2 0x2fc0c4858c8b5f 0x24ac35545b58172) (w 0xf4291828704ae 0x2e405f858d12a6 0x234433a80f1121a 0x151c1cd80b50b5e)) (q (w 0x95e29d8a77087e 0x26bc35682551541 0x84429880a30992 0x9bc15e82cf0a9e) (w 0xe6c49a86ab05ea 0x62c13642558a76 0xb8416f82cf03e6 0x2c0df810f0512)))) (q (q (q (w 0x1a5412a80cf01be 0xecc46886750102 0x151c1cd8257076a 0x33e347853b14ee) (w 0x1c8412ac5b50101 0x95e46880010736 0x234412b82550ce1 0x33e1cd80cf014e)) (q (w 0x4c212ac0b50b2d 0x6fc07b413185a6 0x2bc058815284af 0x62c1a482570016) (w 0x59416989d30fb6 0x1acc04086950262 0x151c12a86a90cea 0x1a3c06784310b16))) (q (q (w 0x1ec1c4809c815f 0x31203dc18b03aa 0xa0c142856305b6 0x9cc0eb807a818b) (w 0xcbc1998331010e 0xbe005802f0b1a 0x4ec017819104e5 0x5940a6814b027e)) (q (w 0x2e405f82d3156a 0x20435486b3016a 0x10fc21e80010e42 0x33c05780a70d1e) (w 0x18ba017c58b0a8e 0xac405185270932 0x14ec2b386430bbe 0xf2c3da856680f7))))) (q (q (q (q (w 0x187403d859f0736 0xed41e5856706ae 0x1bf4372840b0806 0x1ee1cd853b0dc6) (w 0x39c14481b90f45 0x165c37186e505ae 0x2064c28695016a 0x6e405882bb03e5)) (q (w 0xd2412b82890016 0x4c44e987db0316 0x1acc37280e705a6 0x29c34a808100f6) (w 0xbc2a38675130a 0x18bc100402f8d1e 0x24d43bd82788103 0x1a5429886ad01ae))) (q (q (w 0x10dc04040a3822a 0x12f42628047135e 0x10c42bb86af0aa6 0x151421c86a902d2) (w 0x20621f843d0c3a 0x29e03381010255 0x202057c0fd0291 0x10dc356818f1276)) (q (w 0x29c057800b00da 0x153c16783fd0422 0xe6c13782bd100a 0x1aa40b484310a6a) (w 0x10e4051853b14ee 0x151c06b859701ae 0x1a3c01780010b56 0x1b9407382948103)))) (q (q (q (w 0x5a429a83c30752 0x28e040802f0a8e 0xcac335838109e5 0x1bc18482210cc2) (w 0x273438c861d008e 0x100c1d7812b0796 0x1b9418e80e714ee 0xe6c29d86e300f6)) (q (w 0xbc00085ab0102 0x16ac2cb80a30a8e 0xed2017c02f0002 0xbc05a839b05e2) (w 0xbe34780810a8e 0x6d203dc00d0b19 0x3c1934081843a 0x2ba051c2ed076a))) (q (q (w 0x652058c169084e 0x2fc2c640cf85da 0x13b42b441318172 0xf3c01883268293) (w 0xcdc195418f8616 0x14ec2018884832b 0x189c4b741d58736 0x11c081812a83af)) (q (w 0x1b7c0b083370656 0xe6c0c783b5016a 0x454148843d005e 0xed406086748423) (w 0x8ba12ac02f0736 0xea406080c902ca 0x143c25440c984b2 0x9541088694845f)))))) (q (q (q (q (q (w 0x4aa108c39b0762 0x98212ac0b502c2 0x15cc064427983fa 0x11aa064c0c10d02) (w 0x4aa14ac573070e 0xcdc19580470e2a 0xec405a818f0dbe 0x1a340818169076a)) (q (w 0x8441198a990d0e 0x10e401780010736 0x1e4c0f9418f887a 0x89c3f380930692) (w 0x24a416b81068423 0x20c406586ad0016 0x11ac1b580ff0a62 0x84435785771586))) (q (q (w 0xb8c29a839b0a8a 0x5a408183af07fa 0x15cc35940ff8522 0x10e407f8634820f) (w 0x63c21f843d0676 0x11dc0d740ff8862 0x149c53b8777035f 0x1bf412d82c1057e)) (q (w 0xbc1cd853b100a 0x5a4057800a8423 0x4ec1a48152815f 0x109c416800b0126) (w 0x25a408182e3015e 0x2c4005409382d2 0x5a44b480930db2 0x14c4336409380da)))) (q (q (q (w 0x24c4ca83811172 0x87c02383cf0652 0x2d405d82551292 0x454017839b0dfa) (w 0xb9417682910206 0x10c4172832f05d6 0x10fc0c780ff0422 0x24e21c86a9087a)) (q (w 0x10e421f843d14d1 0x87c12781d4815f 0x24c34a40b185d6 0xafc0d785268127) (w 0x1bf43bb894f04b6 0x168433a40ff900a 0x10f417680b1079e 0x6be1cd853b14ee))) (q (q (w 0x6ba0eac4ed0a0d 0x3fc017818f0126 0x29dc0c7843f087a 0x3fe1cd802f0a76) (w 0x2be07f80af031d 0xf3c23380311019 0xf0c1d4821f07ce 0x10f436f85350736)) (q (w 0x109c0b280bb031e 0x5433d86fd0d06 0x24c05780ff0736 0x6be01784310872) (w 0x141427285310cfd 0x3240d78335067a 0x14d41e186fd084e 0x10e433d818f0862))))) (q (q (q (q (w 0xbc05780150d06 0x1a5407f80930736 0x2a6a049c0010d12 0xec405d80c30b06) (w 0xec20740af876a 0xe6c56183ca8193 0x2c2049c6950126 0x14ec53b80af0806)) (q (w 0x61a057c39b139a 0x272c4e840b183f6 0x176449e85270c4e 0x175c10c856305b2) (w 0x31414282830b9e 0x92c1cd83c90612 0x216419740c5887e 0x28c079858d019e))) (q (q (w 0x7c00080c5079e 0x10f401780930736 0x60424240a3887e 0x13cc2ee86270982) (w 0x8a416d82d90a4e 0x92c31a8abb0a82 0x2042b640c58cc6 0x7dc53f40818eda)) (q (w 0xb6403e85dd012a 0xcac030808105b6 0x57406283370682 0x16642dd85910b9e) (w 0x8c2c1857d0b02 0x92c00083b50186 0x1df40578309139a 0x1b94079839b003e)))) (q (q (q (w 0x75a000c093005e 0xbb417580cf0b1a 0x92c4e683090002 0x3cc3be839b003e) (w 0x6049802f0dca 0x10141ff81cb0c41 0xe6c4e6800112f2 0x28c049802f130a)) (q (w 0x10f421f80ce8003 0xecc05d801f0762 0xbc049839b0002 0x8c562877c8047) (w 0x92c00083b10766 0x24c017839b003e 0x3c00c88348003 0x1b942b083ca803f))) (q (q (w 0x7fc44b40238736 0x1ac2030c221005f 0x206296807d8002 0xc8a049c16112d1) (w 0x15cc47340958672 0x2be16987fe8147 0x14e2062c0d704e1 0x57625b80ff8aea)) (q (w 0x1f220c7c7a10fa1 0x584053800b01fa 0x9ea053c19101ae 0x29c06241af880e) (w 0x3163aa8502814f 0x72e06b82cf04e9 0x24b20ebc37511f1 0x84632485570686))))))) (q (q (q (q (q (q (w 0x19f436880f1101d 0x2d4510839b0d3a 0x1f4040852904e2 0x240c33f421f814e) (w 0x75644081d4844f 0x15a402a84ed1369 0x956481869e8467 0x89c07889550d59)) (q (w 0x89e294817304aa 0x89a12ac0f112a9 0x1f410f80a70102 0x14a435640818d56) (w 0x87e21c86e4814f 0x1244247802905f9 0x89e272898c8053 0x64c12dc02904e1))) (q (q (w 0x1f41d48081096a 0x13a40d684a28103 0xac626189ea84f7 0x1a3a004c0090335) (w 0x8742b440818102 0xaee4d589b48337 0x404082970d61 0xf8c0ae40818d1e)) (q (w 0xa5e026812082bb 0x31216fc4e30951 0x1aa41f181690202 0x40e1870100fa) (w 0x19c3a3812e818b 0xf8c388816900da 0x1c0403e80c50d52 0x29a062c0010386)))) (q (q (q (w 0x100c38342f192aa 0x3c417842f58816 0x19d429682f18d2a 0x132a062c0c500fa) (w 0xec3d642fd946e 0x9dc20386fd143a 0x6bc34a431d8102 0xe6c00a821f063a)) (q (w 0x31435984070102 0x31621c86dc802b 0x87e0ac838308c1 0x57218ec38d08dd) (w 0x6c42c2415d8536 0xb7e18082de8537 0x15ea19bc377065d 0x28640c3434189fa))) (q (q (w 0xf260fd8a868707 0x1c0c03e43e78552 0x1b9421c8437802a 0x13a6296869488ef) (w 0x25e4514450380fa 0x20421b894906c2 0x11dc2b786af01ea 0x151e03e80150a06)) (q (w 0xecc1ff8361019d 0x1abc2a3839b076a 0x15bc23b80f501e6 0x140c21b801500fa) (w 0x10de1bb8634802b 0x14a4356839b0189 0x14e425a8210818b 0x1aa455a815d07c6))))) (q (q (q (q (w 0x31429a81c30e2e 0x156a062c675002a 0x1bb41fe815d857a 0x5406280c10dfa) (w 0x6d200ac4e90102 0x5e437840819412 0x84656983ca818b 0x84223bc3750655)) (q (w 0xe6c34480a70612 0x39c40c4211802a 0xdfc4094503879a 0x84610884e88a8f) (w 0x154e238817b0901 0x14b435688270d29 0x1a3c14786af0a52 0x5600a82110d12))) (q (q (w 0x1822108c0f10b1d 0x27a22b0c2670e7e 0x10e4011458580be 0xa3e147868e8047) (w 0x65e24681970921 0x162e3cd80b10dd9 0x1f8200ac01500f9 0x67416f407d8482)) (q (w 0x163e255848e85bf 0x155a149c2931055 0x98226cc4d9085e 0x12c0914591818a) (w 0x155c1a186488097 0x166602787988b2f 0x287a2cfc4270f6d 0x5d413044e789ce)))) (q (q (q (w 0x16be02781d08b43 0x1daa2dac3d5140d 0x1426f45c7835a 0x172616c88b289bf) (w 0x1dc20dbc30b036d 0x244417f45d585a6 0xee41a38539090e 0x15c420f855707ba)) (q (w 0xddc02b875c85ff 0x176e0ff8506890f 0x121e1918487064d 0x9922efc13f02a5) (w 0x1a409645e382f2 0x17ae1c4846a80d3 0x1d5c50182df0ad9 0x109c49c46098872))) (q (q (w 0x158231ac57309a2 0x93c132456182f6 0x192607783cc8c73 0x492336c0d10e6d) (w 0x9c1e0467180be 0x117a013c2fb0f7a 0x5e445b468192e2 0x1cc070814c8d07)) (q (w 0x1a7629886948d0f 0x1a7e0fe81f50a15 0x1412368c52d0d61 0x8a419784bf06ee) (w 0x2604177871e8dbf 0x266c31041838306 0xd841e6865d0742 0x1bc612682628dcb)))))) (q (q (q (q (q (w 0xb6c16c8a6d0101 0xa0c14289930c96 0x206078824b0e52 0xa1c31582331325) (w 0x3c44928a050616 0x138c4f88a048467 0x3c453e80f10e5a 0x125c040868e8dfb)) (q (w 0x26d2380c69d0386 0xb7c38e47038746 0x20216fc785126e 0x3c412587290eca) (w 0x1c7c10886848e3f 0x1a7424b87011326 0x1c0606887c48d0b 0x24dc1e682db0e05))) (q (q (w 0xb7a381c0f11296 0x1a9216fc43901e2 0x1a1433a471f85fe 0x13b44d582228d0b) (w 0x161c16d821b1106 0x190c1be82c70bee 0x1ba430447318872 0xf41e846098872)) (q (w 0x1d0e07a82850e7f 0x143c0f089e10951 0x12bc23582950a26 0x143c00483168a1f) (w 0x12bc235822f052a 0x8be1f487368013 0xefc18bc2f90661 0x143e333832688d7)))) (q (q (q (w 0x1c7432e83570cb5 0x1144117451387a2 0x196e2c088ae845f 0xbda32ec11d0655) (w 0xfa43eb47558c16 0x12a3b2c05f106a 0x884374404b81de 0x1dae289871d079a)) (q (w 0x10b4536803d0a1d 0xa1416d86a5136a 0x92c078801513ba 0xfee21683fa8a1f) (w 0x29940e9811d0f7d 0x1abc0d280c50b06 0x143c4ee828505b2 0x2f412580f1016a))) (q (q (w 0x22287c497016e 0x1edc49c843103de 0x2b1c1e8863502ca 0x26d416f803d0d52) (w 0x125c1e181c3095e 0x1a94216819d01e2 0x2b1c2ad4009802a 0x10e42894635885a)) (q (w 0x31413082bd0c6a 0x1a940048689034a 0x277414282db05b2 0x92c0788497002a) (w 0x2f405b850f09fa 0x2634e86850d1e 0x143e0bd817512a1 0x3c449b873f0e05))))) (q (q (q (w 0x1a16296869a8c6b 0x143a34dc0150d49 0xe04024450f8496 0x1c0e1d083cc8093) (w 0x2433a473f887a 0x1dac06483ca8ee3 0x31a064c43d0742 0x982063c57d0b36)) (q (w 0x27f22cdc0c7002e 0x58c10a477d8746 0x103c1d183cc8f27 0x284063440f818e) (w 0xb6c0cf876c8f43 0x1eb606c87708f47 0x1dc43d683df1051 0x1fc04c47ad8d52))) (w 0x25fc10c835e8133 0x3cc4cf862b0efa 0x92c4bb80c50746 0x1ed6394864b03f6)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8120885333),(3,220453289377796),(4,9335092931777203462169),(10,16979255381),(14,7969822190145161576581),(15,62128916701189),(16,7969880750134456926341),(17,436896998315204629),(18,8412706206640183353504),(19,8560320695476676108421),(20,1044961021859758229),(22,7231862348606625349765),(23,490925898380771374),(27,8412530502476195242009),(31,999917878961578119),(34,126457663250575),(36,62127104729095),(37,391835709717291015),(44,88255274414892394825711620),(48,4095668111361614233652),(52,65287897906426778783719557),(56,8892262985418631422092),(61,224859053506566),(62,8892267488468502978696),(64,30830818381368988665061396),(69,67102983767830900373586054),(73,824251650810216583),(74,59928551669828),(76,7674566190327542120583),(77,88859848212345678522023959),(81,1139543212245655772),(82,37782953708079925550268453),(83,2039910),(84,1040457421158785193),(87,1139511872942538905),(88,10773348932546904498180),(89,118207835963539),(98,17531453764973553806098438),(99,3099161102320341663748),(100,277329399766024618892503195652),(103,3320796782121629925382),(109,95117554851974),(123,855785096552431751),(127,9187564043776003080376),(131,141303419248764),(133,14295687315),(137,33853944789827131569438764),(152,1842018978516606982),(164,67077793103919),(167,855771900198150286),(174,140754468700221),(193,55528894136325),(196,47834259185671),(199,4612194984565687418948),(202,51132458631176),(203,76473118411307575420452996),(205,67074370428967),(215,563003285574426679),(219,27204041017110589860069415),(228,6494042131851214160008),(229,828761848916770969),(234,67077793480751),(235,307042983687550624507871477797),(246,220455974060076),(248,33853944789827131569438781),(256,563003834994483255),(257,76473450268042321884119180),(258,101167217877140),(260,84023517582450822507331602),(261,1135039063399170237),(264,391843406902665236),(266,9335043388883304874129),(269,30239925592079),(271,508960090381033489),(274,68726255476821),(275,62129319985239),(276,7382720599),(278,1842001388075270148),(279,76473708639573283685171297),(281,279805279696908837412770357268),(298,463918596079673369),(299,855785096552456327),(301,8560320691076481851556),(316,490925348289396781),(317,508963389318815791),(327,139104932995124),(329,9187451426842921345172),(330,76473450434700800018735264),(331,13745371906055),(332,463924093772029977),(333,255033179546521786635035754500),(344,37783101318059662709833774),(345,1031427681043259561),(346,558479892791304238),(348,8302034716959037333646),(349,279805279438555332391464910852),(353,418881500093194260),(357,22542538678277),(358,16980091054),(359,12685058222),(362,16980353230),(367,8560329635047307403289),(376,1121496368612548633),(377,382851053470777349),(378,37782363340203724858834988),(382,33853944789819433645621292),(383,1139547610023633080),(394,999917878962151559),(395,1031444175731146949),(396,4612194981816908029993),(398,77380144799410672119685280),(407,224306412503116),(411,1837530776414593102),(416,141303889002609),(418,118761551667348),(420,12819292332),(428,4058707082415199346758),(430,508963388110798895),(431,224854020571180),(432,7584014415),(434,9445746396616225054880),(440,1837530776884428881),(441,67076719501344),(449,30225285519868054475153412),(450,122105677245192745599516722),(455,123709689569425),(456,8892253978219376681096),(467,14351972260597132320786),(469,56631627382820),(484,558479892791279653),(498,454910297111961625),(499,558480992504234021),(504,2662693),(505,3542193743102302847003),(508,9335043388884110278804),(509,139103120875733),(519,232759024621524321824216760324),(520,37480131907821365780660300),(523,139103053717710),(529,77380587521269540660576461),(530,9445818456959444689056),(532,62128917299232),(533,1026939476591673476),(539,37480869804610860333277262),(550,14967038156),(562,77380144799411771899838671),(565,8449599697538059452564),(569,213861857525859),(571,53331481886728),(572,563009333827764284),(579,279801652587444636142385905670),(580,8597155632979373236372),(586,10847144917140509089798),(619,454914145604108324),(620,140754468774093),(621,441397847553171511),(622,72544293960510362747142292),(623,10847144930335655264275),(627,34156250045217882449068076),(628,2039862),(640,46733941866501),(641,55617339719567308783018066),(647,1764713253186938012756388855562244),(649,33853686508386850456125444),(667,1139543212245655733),(675,53330877685777),(676,8388993063),(681,486445391383273513),(682,563000534513369133),(687,633901773527669423098173849748),(688,77380587498685011130130452),(702,213856219611140),(703,463901000940683289),(704,216055242866692),(705,218254266122244),(706,382835108136296470),(707,213858904293420),(708,222652312633348),(709,722987209224346665920328048644),(710,224851335888900),(711,1085497268072390820),(712,148570336168010611489771765766),(713,6308741179),(714,309515537338333352333466976260),(715,9445872508401713119441),(716,508960088904769543),(717,207992062442818170610803425286),(718,56631627014151),(719,140754468741294),(720,270245118056177705),(721,3186967),(723,3252503),(725,101715093651496),(726,3350807),(727,26391030841351),(730,1139534415213011077),(734,3318049),(735,3350817),(737,3219749),(738,3252517),(739,56628540219439),(740,7382458423),(741,3350821),(742,3186983),(744,3252519),(745,3285287),(746,139100570427539),(747,3350823),(748,216057927548972),(749,508967235126427693),(750,217707194990636),(751,999919526551486614),(752,222105241501740),(753,238718270792957957),(757,77379554490089513927573649),(759,3350833),(760,213861052039244),(761,216060075294796),(762,220458121805900),(764,3219773),(765,3763586205431351590988),(767,3350845),(771,3350847),(772,8560329635047307460663),(774,3252549),(775,3318085),(777,3187015),(779,3252551),(780,3318087),(782,222657145061452),(783,14757823148216879308818),(784,217709342736460),(785,27204004159657834113449988),(786,218259904036963),(787,224307217989731),(788,33853465129440271045066768),(789,47832917008403),(790,216060880781411),(791,222108194734179),(792,53331616120840),(794,30831076779902308186267652),(795,3318109),(796,29139474219027),(798,3318111),(799,454900949786730537),(801,6308732987),(802,3285359),(803,18135842856281025699545094),(804,423386199231766535),(805,32989040254996),(807,3099363781346339233798),(811,1787976885586771972),(813,252556090025577527100190015492),(814,360325355799781397),(815,959367338091946117),(818,454896551270432809),(819,120960574455877),(820,4612194980714644938793),(822,139102718173331),(824,22542136057876),(832,436900846740561952),(833,727939572700690847966047551493),(834,136904230830134),(835,8117526762517664243845),(837,963862685744357416),(840,84122639433780),(845,16980279383),(846,1892406),(847,62127776047141),(872,1499256),(878,56631157776466),(879,15053052131384805220430),(880,139104060350652),(881,8389378110),(882,4169419075903608242180),(883,563009333223923780),(884,6308913214),(885,382838957635182617),(886,382838957366747161),(887,56631157776406),(888,32989308690452),(889,62129319895102),(890,15101321420),(891,51682885394454),(892,117107988676740),(893,34088551882774),(894,8560329629548071542809),(895,136901614051368),(896,990909028627644563),(897,51683154124822),(898,8302007711854148894856),(899,3320765255823988736044),(900,60480052568134),(901,1013430876733087897),(902,192970331111500),(903,10805780576),(904,7969822186296669438048),(905,222657614962764),(906,101715093667880),(907,101712878960664),(908,8389509214),(909,3800484172986658922534),(910,60479448473622),(911,1139547610023395412),(912,101716972601368),(913,8389509182),(914,1992356458997280194564),(915,3172948079714691497988),(916,30240126828564),(917,30240126607365),(918,60477300727830),(919,139100838273117),(920,307043285476238618455198548012),(921,26391030702085),(922,62129319952446),(923,139102718173332),(924,968391031027835033),(925,139100570427540),(926,139102516609205),(927,6107619350),(928,1013428677844189334),(929,423386197420032007),(930,6308741171),(931,84122639843460),(932,454917442998018089),(933,454910295635566617),(934,441403896880578610),(935,10268876934),(936,8389492796),(937,8191322747111268884622),(938,14315123807345938309124),(939,53332153090118),(940,33854018585810625662386222),(941,13221101638),(942,3320765255821304053764),(943,136901614297140),(944,68725651243067),(945,32989040255012),(946,337597330832112948921198924468339047997465),(947,103912238432364),(948,16980336855),(949,4132530091355816509444),(950,34088551882790),(951,12147925126),(952,1139537711398584407),(953,454892702644117542),(954,139100570427525),(955,8389492828),(956,486444289657053225),(957,15301517381),(958,51682885427219),(959,62128917282848),(960,43985163067417),(961,508960088904769561),(962,436896997308817433),(963,55531511914516),(964,55531511914578),(965,136901614182452),(966,633901471333153050184327233708),(967,55531042029576),(968,38487470710809),(969,1139531663681945745),(970,33854018585804027250196524),(971,563017029805252677),(972,62128917102600),(973,382836208453320729),(974,62128917102660),(975,563009333223923732),(976,3099161103420054618116),(977,30240126918697),(978,563003285440069692),(979,382835108740366361),(980,1121499673590669476),(981,436895898602676292),(982,9335092949921024442455),(983,247715573369208839),(984,117654254428230),(985,1765445692438265902),(986,26296276646657854172987398),(987,140754468700334),(988,30240126844950),(989,118761550749717),(991,22542136057878),(992,238708374114467845),(993,454892702174330888),(995,454892702174330905),(996,10067542163),(997,14295416979),(998,136901614051380),(1000,563017031214735452),(1001,563017031214342189),(1002,26391030841369),(1004,127558718095469),(1006,495452589698629654),(1007,62127104794641),(1009,67077793439838),(1010,68726255394893),(1011,125350030491668),(1013,4095641104608263618604),(1014,56631157776422),(1015,495452588557656105),(1016,508963387439767593),(1017,62129320009798),(1018,62129655570480),(1019,9445746394417134698656),(1020,77380144799408473029337248),(1022,563012082606833700),(1024,62126970511368),(1025,8781474434586324025489),(1026,8389361724),(1028,8117526740523471880228),(1031,56630687973398),(1032,13221101576),(1033,43985028849681),(1034,60480052568102),(1035,6789226069122697814039),(1038,72846082459336082153635976),(1039,8117414159882596286597),(1040,56631627399206),(1041,463926292795285545),(1043,508963388580618281),(1044,1139534415280119956),(1047,68916889132202542184530068),(1049,3136320334185749331972),(1050,62128917086216),(1051,56826302738913760392159300),(1052,31131979875570177766735876),(1053,217709812637772),(1054,1787959290313760772),(1055,508963389520142377),(1056,6510305342),(1057,508967237811044429),(1058,7383104139014794921884396546482217),(1059,140754468700269),(1061,1432212305697226798),(1062,14429888659),(1063,212944427136656475319624056836),(1064,3173083187703512612868),(1065,37480722248671019093557292),(1066,27808430148951558582222852),(1067,15089819488501457166344),(1068,51132458647620),(1069,34088551653395),(1070,53332421550148),(1071,53332421550112),(1073,4501460462632102674469),(1074,45633893752854),(1076,25692551701197325070286852),(1077,53330877554705),(1078,4575211414528975290444),(1079,4575220423377497473100),(1080,1318928),(1081,140754468643004),(1082,68727060865116),(1083,463924642386993193),(1084,26391030824985),(1085,120960776315061),(1086,139102718173365),(1087,4169419068205819101221),(1088,8187682863),(1089,3691388975),(1091,247725470047715335),(1092,508960089911697440),(1093,807167736395659412763515887655),(1094,14646962519995230396420),(1095,62129655570512),(1096,6308634671),(1097,68727060865084),(1099,274751466596843564),(1100,6789217039383924580437),(1101,68726725247067),(1102,59380406648917),(1103,8117490733720645304465),(1104,37480832969667857997201452),(1105,33851952311759398404145168),(1107,167681563672652),(1108,67076719501374),(1109,167679415926828),(1110,4132331908230449299472),(1113,7382483003),(1114,117110337872046),(1115,88859811120683203371794438),(1116,56631425687559),(1117,53331616104480),(1118,247725470584791078),(1119,6308716599),(1120,59380540940324),(1121,68726255427661),(1122,2662705),(1124,463924644199129120),(1125,59380540940356),(1126,37480832969669508069965868),(1127,55531578957860),(1129,11732678730510846312494),(1130,1761334),(1131,68726255534157),(1132,463901001544548359),(1133,2089231806845254059076751080964100),(1134,56631426162767),(1135,936845489315389576),(1136,92918531629193),(1137,454914145603756037),(1138,1139543212715417820),(1139,1153060609002873052),(1140,130298906689604),(1141,62129319985231),(1142,55617339674526364237086783),(1143,6789226046583313539159),(1144,6789122479188201316485),(1145,12282159236),(1147,62128715882575),(1148,37480832969667857997201445),(1149,1842020078028251140),(1150,28413077566733106960080900),(1151,120960776314949),(1152,55531914567716),(1154,1013430876867567764),(1155,62126970576913),(1156,9445872506202488479932),(1157,52232909922324),(1158,391858252256043033),(1159,68726054076466),(1161,8302034753247350751377),(1162,8449455562006065258644),(1163,1139547610023633044),(1164,549493036112338997),(1165,8302007727800557535380),(1166,1139543212447015076),(1167,1153045214564942040),(1168,1139543212782297220),(1169,17593863946257),(1171,123709555384468),(1172,68727060881470),(1175,990910129817165977),(1176,1139534415213011140),(1177,959367887847719065),(1178,1031424932129874068),(1179,423386197419933718),(1180,77380587593334832286630057),(1183,3320765255824324354092),(1184,140754468700212),(1186,563017031214538822),(1187,139104060407982),(1188,1842018980395655174),(1189,423386197889835033),(1190,2535603286540910613948541442342918),(1191,563017029805056045),(1195,55531042127892),(1196,14832083004),(1197,1139527815995498665),(1198,59928753053766),(1199,27204004159657838140555282),(1200,563012082741289047),(1201,68726859505751),(1203,563003285574426644),(1205,53332488675408),(1206,7674633757517434527889),(1208,436896998047211552),(1210,1139534415213011092),(1211,454893802491289620),(1212,1837521980522930254),(1213,463926291520200745),(1214,140754468642997),(1216,454892702778163205),(1217,463893304023654407),(1218,423386199433338905),(1219,56630687506451),(1221,33539064520742),(1222,60480052543575),(1223,60480052568151),(1224,990909025942634566),(1225,391843405828882440),(1227,54432000286740),(1228,391858250309730311),(1229,62129185644621),(1230,30239120080915),(1232,563017029335531597),(1233,1918569481602930360324),(1235,139104060448956),(1236,53332421533776),(1237,62127776063527),(1238,307043285955912527111399260236),(1239,3505273228957730586668),(1240,53332622811168),(1241,29319771904421380357472300),(1242,30829305680793252013326340),(1243,30224768984008543076139012),(1244,62129789739056),(1245,53332153065540),(1246,495452587550883862),(1247,56628540252207),(1248,454892702778335252),(1249,3542193746401240399948),(1250,8191327264457878585478),(1251,247606143699950350403966746630),(1252,67077793480783),(1254,5839142991),(1258,1918569482702643314692),(1261,990909029164687493),(1262,391847256133115929),(1263,68725987008574),(1265,454892702644117512),(1266,4095641109555126394930),(1267,463904850171043881),(1268,382835107062530056),(1270,463901001410486280),(1271,14905532195049400811564),(1273,423386197419933721),(1274,563012083211083824),(1275,3210048751038498021398),(1276,549493036447842323),(1277,6789163015433339715717),(1280,9445746397715535364256),(1282,391851654649405465),(1285,855784545857093785),(1287,10773132750418941878293),(1288,55531914371117),(1289,56631157776446),(1290,31131795439656287464644612),(1291,179771359150084),(1293,68726725238869),(1297,309518561313305554164793163820),(1298,62129320009815),(1299,60480052510807),(1300,62128917282903),(1301,2089231806845364757556692634509333),(1302,247715573369307155),(1303,222852783928994738480156295172),(1304,68723436593188),(1305,67077122302031),(1306,6912958551),(1308,25993897608793307228454916),(1311,463926292795170823),(1313,53331481591816),(1314,454917444944371744),(1315,222657547345936),(1316,3542180229004751282192),(1317,62128782958640),(1318,43985028849689),(1319,1819484489450373164),(1320,62128917299292),(1321,283753167957860360),(1322,143617668984422448746939432964),(1323,68726725271643),(1324,68726724976693),(1325,309517654139239919536151314476),(1326,27203708975711765798461486),(1327,68727060881502),(1328,508967236401504301),(1329,62129789599789),(1330,1783487578738401321),(1331,55530706542662),(1333,436895898468458528),(1334,391843405828792327),(1335,30829748429675369062522886),(1336,309519165997571786765207502926),(1338,563017031214809165),(1341,62125561405457),(1344,121503618965591),(1345,67627347927078),(1346,62129319952422),(1347,558479892791279660),(1348,463922444504588329),(1349,14647106637931078631428),(1350,56630687752199),(1351,56631426015279),(1352,508950742452011053),(1353,14647097629632178044934),(1354,391835709247488007),(1355,441397847553171506),(1357,1783494178157273166),(1360,123616465476733266517180420),(1361,68725315878991),(1362,8389255239),(1365,2069028632356399382493496514510854),(1369,62129655373895),(1370,16980353120),(1371,382836208453361669),(1372,224308627095628),(1374,490917101146767368),(1375,123314603001751481291939888),(1376,1499238),(1377,12281634887),(1379,141304224686176),(1380,37480722248671019093499948),(1381,37480242588286357860892692),(1384,689131017068421252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed407ac0f5110d 0xf141c247b58496 0x150c45982830ad6 0x3d4062858905b2) (w 0x2d433343858496 0x1d722b0c5610c7e 0xb9c06489cd1332 0x99c292824f0032)) (q (w 0x3260bd86650c7e 0x1eb600a87ad0d49 0x1ef612581a70509 0x299a3e2c5210795) (w 0x148440447cf86ea 0x1b1c2a986c88faf 0x15822a9c6930d1a 0x107c2b047db82ba))) (q (q (w 0x120a0aec41f02ba 0xfea241c17d05de 0x135447243fb888a 0xfee20f83fb0662) (w 0x95e1a482570015 0xa522b0c41f0e15 0x1f8620f844b02ca 0x69c18480f113ed)) (q (w 0x5760ae868e8fd3 0x156a2cbc41f0b2d 0x2844450455b883e 0x25ec33288c105ce) (w 0x1c6a3fdc47102f6 0xb642f0471b834e 0x1b7413f86e88fff 0x1a2c403c7ed0dde)))) (q (q (q (w 0x1a2e38d868d0786 0xad606382b50e65 0x10e43d186430efa 0x1994404c24b01ea) (w 0x1dc408a868912ee 0x96400a85450d5a 0x1eb4364480b8496 0x1a2e12c868b1016)) (q (w 0x14941d084ef0ff5 0x10e4405c6dd131e 0x203634484fd0a8a 0x45406482bd10e5) (w 0x1a2427e86ad0ee2 0x1fea064c80d04b2 0xbbc21e832f045a 0x25ec51f880b067a))) (q (q (w 0x1eb41a686c90aa6 0x32434687db082e 0x96427e85450d16 0x25f434740c98d56) (w 0x1a4a064c0c9045b 0xb642c842ef92fa 0xd3612580f50efa 0x31220bc2d30d1d)) (q (w 0xd3413080f50b26 0x239a1a6c24b0efa 0x1c92064c0c9085a 0x1bdc08b80191332) (w 0x19941338525049e 0x154e1a6863f02f6 0x1f8a2c8c77d018d 0x140a2c9c7351096))))) (q (q (q (q (w 0xa9435687e30a3a 0x9641a686950ee2 0x2b0c4c842a58a6a 0x1abc21680d906fa) (w 0x10e41a682a50d2a 0x32434486af057a 0x147436e40c9882e 0x20243da42a58fc6)) (q (w 0xd3621c834d0c86 0x21ca281c1a71509 0x69c4de40c98192 0x1a3642387f48d17) (w 0x1a2a064c0c90d51 0x20bc347468b89ca 0x18fc0b68693882e 0x1aac1bf831b0cd6))) (q (q (w 0x22da37bc0d9085a 0x175c1628181069a 0x196433185f90bb2 0xec36e831f09e6) (w 0x10e432183cd0eae 0x8a43ab82210dee 0x25c420883a11082 0x544d8845d08be)) (q (w 0x1a242a284fd0872 0x1a4a162c1150d56 0x198a2fcc0d9085a 0x88427982dd0c0e) (w 0x21b2349c8410452 0xc7c55546f7919e 0x1a4c37b845b06ea 0x190c3ab86dd139a)))) (q (q (q (w 0xd342a987d71332 0xb140ab85f902f6 0x5408a842d01b2 0x1a242a284fd0872) (w 0x2d439b42c58d56 0x14d41e1867107d2 0x1a24162867508a2 0x1a3c071882e869b)) (q (w 0x1b822fcc42d082e 0xaf435688c10976 0x9640bd85530012 0x19d41a681570bf2) (w 0x1a243558439058a 0xb16031812a8013 0x15ea1a6c4dd0dc1 0x114406484dd8a6a))) (q (q (w 0x10b41a640098012 0x154e02988fa869b 0x1ab2029c0530f81 0xb4c41745f98ee2) (w 0x164a349c42d01c6 0x164e54287350432 0x12ac28b8241128d 0xdfc36e866b0d5a)) (q (w 0x10441d0822909c6 0x1a0400484d1002a 0x117c1b5845d07fa 0x13ca120c5450872) (w 0x1ba4208c5670442 0x90426e46818a3a 0x26c2120c4510192 0x56a120c2410872)))))) (q (q (q (q (q (w 0x124a26ec5830b76 0x74c17184bb02e6 0x8dc02e88130a16 0x18743308680846f) (w 0xc241e385128927 0x884195899100ae 0xb8c374851d0ace 0x16dc0ad4513877e)) (q (w 0x144c1ba86818be2 0xefc17189bb0a8e 0x160c2dd45138742 0x13763be84dc8dc3) (w 0x9fc26e8057039d 0xb8c2a3869d0c12 0x12ac2c7848d02e6 0x1b741e6830b0d5a))) (q (q (w 0x10b406c85130796 0x90400486af09a2 0x14d41a08689022a 0x90621c84510192) (w 0xd0618488ff064d 0x1ab425582df0d39 0x10b433a86af0682 0xc2407185f8891b)) (q (w 0x10b424687830eca 0xfa4344867500be 0x114429a83c30482 0x26c1e840098012) (w 0x26e36e83090a42 0x1ca432581810e61 0x166c32542418496 0x3644b68214891b)))) (q (q (q (w 0xdfc1fe81610cd6 0x117c1b5845d0012 0x20c044839689bb 0x13dc26a822b0a32) (w 0x1edc49c823f037a 0x12bc30482d7085a 0x201c00484510d5a 0x53438080da8457)) (q (w 0x7040de82cd07f2 0x13dc4a340db885a 0xe8424941c18a1a 0x26441e5837506da) (w 0x36c0e084a90602 0x8ac257842d01b2 0x13f400488070d5a 0x1a3a06dc4dd02ae))) (q (q (w 0x67440b41c18e7a 0x1ab43f686dd0dde 0x70c38a86950a62 0x174451986208457) (w 0x1b7404d851d0742 0x8ae11580088137 0x1514120439781b6 0x7c06342418d56)) (q (w 0x16ac39d868e803f 0x2644185801f0482 0x4540e1801501b2 0xdf422d83fd0efa) (w 0x90600483970d5e 0x40c4fd87cb0015 0x1c5434a80d90126 0x55c00482410386))))) (q (q (q (q (w 0x7ec398409389ba 0x1abc00f864b0e52 0x542a2824b0e86 0x7e06d877d022a) (w 0x1a4420b89150d1d 0x240498015003e 0x3cc545401f8456 0xc8c00982f68127)) (q (w 0x10e400f40db8652 0x2f405b858c803f 0x17cc00c84768457 0x6d402a85cf1326) (w 0xf41848303136a 0xe5e125848c8483 0x9021e5c01f0ce9 0xf441e682190742))) (q (q (w 0x70c4a589370efa 0x10e41e580f10012 0x240e1809a8483 0x17e204dc9b10482) (w 0x26e21c809b003e 0x14d41e180e3045d 0x1a5204dc09b003e 0x46c1a0422f8482)) (q (w 0x200c27183e90e3a 0xd0612483c30372 0x238446f8511128d 0xd0410a87b701a2) (w 0x19ac357842d0492 0x7c00484510a6a 0xf2c04d815902ae 0x174c0d9409b845e)))) (q (q (q (w 0x1c7444886030072 0x13943468593150a 0x26c27e857b085a 0x240e184510a6a) (w 0x1dc421c86ad0482 0x24117895b003e 0x7e0ae86aa8013 0x25f204dc7e90d59)) (q (w 0x2b1c06440d18ae6 0xc243c8415d8012 0x1a242b9801e842b 0x57420f80a302ba) (w 0x1aa200fc15d01a2 0x15ec06440d18012 0x1aaa064c535003e 0x65a0aec6af144a))) (q (q (w 0x129c0d4832f00f6 0x1e04171833506c2 0x8a41848215130e 0x1d6c0cb407b89ca) (w 0x5a4233802706d6 0x1aac03d867507be 0xc241528431144a 0x12e434486ad0d5e)) (q (w 0x32420f8535003e 0x124413583be804f 0xa3433a821505c6 0x6742b482d70512) (w 0x129c07386ab0a36 0x1a543ee8a25131a 0x1abc27283090fde 0x12e401386890d5a))))))) (q (q (q (q (q (q (w 0x32420f8535003e 0x3443f083fa803f 0x203a03dc15d004f 0x7d43fa40c990ca) (w 0x3bc18883d081cf 0x3bc18887dc82bb 0x28e20f80a2832f 0x8be3ee827f094d)) (q (w 0x28c18486af09ca 0x282a120c0d100f6 0x1a5427284a7033a 0x1ec05183090d5e) (w 0xb5c1208675003e 0x1bcc357424181a2 0x344120807b0146 0x1bbc2b287dc8483))) (q (q (w 0xc2407889dd04d7 0xddc02a83288623 0x6cc2e785f30b02 0x129c28d85690432) (w 0xd840cb8229131a 0x261c18886af09ca 0x34405181c30612 0x3c41358a048147)) (q (w 0x34c16882568367 0x24d432f82b30516 0xc240d9868f0d2a 0x7c03d82410146) (w 0x243d6801f8d5a 0x1ee151873c8013 0x244be84630d25 0x38c068882901a2)))) (q (q (q (w 0x158406840a38012 0x1632069c6750012 0x159436f85d709be 0x48453680550c6a) (w 0x8ce07883610466 0x25f423182d30699 0x20a401380d10012 0x8cc34e424181a2)) (q (w 0x90405a86ab0d5e 0x7c24b80d3004e 0x9ca013c0a30386 0x1ea051c55d0916) (w 0x34400485610a6a 0x1a7400f407b84ee 0xb4c051407b80f6 0x2420f80e30152))) (q (q (w 0x7c01380d100f6 0x1ab415286ae8013 0x5ec480401f8872 0x1ee05e8582804f) (w 0x31a051c19f14a9 0x1f12054c5831536 0x2232068c8dd06a2 0x92c05b80bd0146)) (q (w 0x8ce0d6881481a7 0x492120c2ed0769 0x105448f425780b6 0xa9600486a684d7) (w 0x92c51c42b38d4a 0x494131803100aa 0x84c0e942d3823e 0xc460bd805f0f86))))) (q (q (q (q (w 0x9aa1a0c2eb1195 0x13ac2b6426b8886 0xb042d0434d8876 0xfe62c8840e8797) (w 0x20ca1fdc401065d 0xedc1d980310026 0x1292018c11f024a 0x16740918033006a)) (q (w 0x10560718904881f 0x118e34c80150d2d 0xacc23bc0010d4d 0x8de1c08236891b) (w 0x124e1af8655099d 0x1ada1bdc37b1085 0x255a252c0150012 0x119a013c0270a42))) (q (q (w 0x10841dc44a98842 0x135619d8858899f 0xc8a26ec70d0881 0x213a271c8dd060a) (w 0x143612580bb0186 0x2a4a288c3550e0d 0xc3425345138176 0xe7c1d945198362)) (q (w 0xda40a845618176 0x2562045c3d30116 0x20441df4591857a 0x8e22c9c0b5023a) (w 0x130c373459b9156 0x100444d459d85ca 0x174e203879e8b43 0x175e221841308d1)))) (q (q (q (w 0x192220ac4210829 0x10342c483a1087a 0x18dc05e80c1016e 0xf6c08287408bf3) (w 0x1676205859c8c13 0x2e605c80bf0b11 0x133a324c40708b5 0x10cc22d44cf87ba)) (q (w 0x14741e7465f86fa 0x1a4606e826e8d1b 0x1872349c0b70b01 0x102423046df8606) (w 0x12241de46e986ea 0x27c1b380968913 0x13401c8122812f 0x1ee05b807a86cf))) (q (q (w 0x1eba18ec41d0639 0xafc05146f3809a 0xf2c05b80bd0147 0x92c14287290ec6) (w 0x1c3619a82f68def 0x12c62ba84b10a71 0xeea21bc36f086d 0x7d413344198832)) (q (w 0x11244e2471583ee 0xbe617c891a8e4b 0x1532038c07109f5 0x11227dc2b1081a) (w 0x7d4460404586d2 0xcaa1b4c4c10fea 0xb6c44b473180aa 0x132449f473b85b2)))))) (q (q (q (q (q (w 0x1d061be85048e7b 0x142a3adc4f70f19 0x4f40a34235846a 0x1540268582828f) (w 0xa0c2e784948ecb 0x183406d478d850a 0x1eb645c88d88f3f 0x15aa3d5c2e50f55)) (q (w 0xd5c19144118822 0x1ebe21d836d0ace 0xc8c19580350625 0x10ec1b6845a8f6b) (w 0x153403087188f87 0x14ec37188050552 0x1f1605f885480c3 0x2ca070c0e10df1))) (q (q (w 0x7ec24240b38286 0x88432182dc8287 0x181429d856b0e32 0x56449146058c3a) (w 0x1f2e02e815a8df3 0x342349c0bd0d25 0x4439440d1869e 0xae21a7c7c1017a)) (q (w 0x1b0a15cc13f088a 0xba222c6bb002a 0x404162402f8552 0xb1629281888203) (w 0x117422f84011365 0x125414246c39362 0x1f141db44958506 0x1ddc17480948f83)))) (q (q (q (w 0x1fac2f084d50b12 0x2794100409589e2 0x10f404a83c504a2 0xc24371862b0192) (w 0xe8404a40c9951a 0xb642b2877d0dba 0x2561848a8d0192 0x13543bb833912b9)) (q (w 0x80611087188193 0x15c42ad42e98dc6 0x135e17584d6878b 0x149a120c0c30481) (w 0x10f420845fb8bf6 0x18ae55c8663065e 0xb043a881fd0ec5 0x18cc29d84fa8cc7))) (q (q (w 0x101c2a844fb8be2 0x14f41f685508f8b 0x1f6e1ba8a6a8faf 0x1342c681311459) (w 0x1a923f0c85700aa 0x1fb6358847788ee 0xa0a3fdc8bd0399 0x2422401c2ab0552)) (q (w 0x10c39248078ae6 0x18241ed81690266 0x2435c4043820a 0x124c2824725802a) (w 0x202648584dc8927 0xd4e1a983510e31 0x129e10c8221094d 0x202e194870d064d))))) (q (q (q (q (w 0x1c722efc1610bbd 0x104c385480d893e 0x10e44768a128827 0x59c08048118612) (w 0xe741cf80ce8203 0x822409c3b70766 0xe7c197893f0b5a 0x4922d6c525073a)) (q (w 0x13822a9c11f0aa6 0x1d42106c20d0696 0xba21a5c4c91422 0x1f9419544e18872) (w 0xc0c31847e585ce 0x1bd618e86f48c63 0x21da40bc0b90bc1 0x1f8419748198a46))) (q (q (w 0x1ddc01785508fc3 0x354034402f8a76 0x116c19c854c80d3 0xb9452640d58812) (w 0x6c0e9481b86ea 0x131411a41d38026 0xac2412c93f046b 0x3b414b4829886a)) (q (w 0x20ae2108912852f 0x141428481f90b35 0x1fee0cf87fa8b37 0x6ca19dc33b0f2d) (w 0xf542eb41b38612 0x94416c82b68baf 0xb1407a47978a86 0x20860d38820858b)))) (q (q (q (w 0xa7a211c5730845 0x20b6096812f00de 0x1c1a417c74307f1 0xa3449948318676) (w 0x212624f87849087 0x73a425c83d1075 0x3b406287290232 0x1db43de82d901d2)) (q (w 0x35449f40c5834e 0x213e29d86630dc6 0x13c40d685c70445 0x20f22e3c2db0436) (w 0x220c1114855869e 0x1d8615f87608447 0xf2237bc17b0ded 0xa1414188030432))) (q (q (w 0xa1410c829a90af 0x27e214dc24b0df6 0xbd41d94859849e 0x1d440fe826690c3) (w 0x8c4b348658582 0x1c9639286be8047 0x1eca433c4091445 0x2f451747b38bb2)) (q (w 0x98c05b89c690e7 0x221629786a690ef 0x1a1e34387010015 0x1a92380c5330d4d) (w 0x233c4e148878182 0xde01b868e911b 0x1a6096806915a1 0x63a381c4330e05)))))))) (q (q (q (q (q (q (q (w 0x100422d418f897a 0x226e3e98a5a912b 0xa0c14080390a19 0x165c237450d8496) (w 0xb04051441f883e 0x540d786b28147 0x1a3a2cbc6a5035f 0x21bc22f40d781ae)) (q (w 0x21ee43d868e90df 0x1372452c69b0d4d 0xd6c26e48ab8a82 0x22c61bc832e915f) (w 0x116a167c2cf0d1d 0x20ec45f48b78876 0x107620e8330917b 0x47c02686930f19))) (q (q (w 0x1e36078824b0246 0x67c2ee80d30421 0x231e12580f1050a 0x153a2f8c5f10ea9) (w 0x231a13cc2c104f2 0x17722a7c24b0796 0x92c1e5864b01a6 0xee618b83b881a7)) (q (w 0x1d5625e84c301b5 0x231e06c83d9025d 0x234602a80bd0241 0x6b60d681b1102d) (w 0x22da0d8c7210d1d 0x270c43a472186a6 0x10fc16d84fa902f 0x1c6439185c914ea)))) (q (q (q (w 0x1422114c53b0452 0x1dda448c4ed1122 0x101c06487c503e2 0x7c621d84350a76) (w 0x114c2f986590821 0x14fc42c445386da 0x38e071868e916f 0x108a20ac4150d1d)) (q (w 0x149413c438d871a 0x13b444085088847 0x934449887691b3 0x237629d87d3057e) (w 0x8d23fac1fd0fe9 0xddc19548e186fa 0x62c34748e58676 0x9c6138868e8317))) (q (q (w 0x1a3a137c26f0d1d 0x9cc34740dd81ba 0x9d613a868e84e7 0x1a3a06fc0df0d1d) (w 0x9a434740cd819a 0x396072868e84d3 0x1a3a0c8c1910d1d 0xa34347428b8516)) (q (w 0xb26164868e851b 0xa720c9c1930d1d 0x964150429d84b2 0xa7e12c829e8543) (w 0x1a3a168c2d10d1d 0x1ea4347426d84da 0x1dd63ba868e8f53 0x1a3a39cc7390d1d))))) (q (q (q (q (w 0x21f43474205840a 0x2136426868e90fb 0x1a3a41bc8370d1d 0x22d43474025804a) (w 0x1dbe3b7868e916b 0x1a3a385c70b0d1d 0x14dc34748ed925e 0x23d64ed868e8a6f)) (q (w 0x1a3a44cc8990d1d 0x96c34741cb8396 0x2be057868e84b7 0x1dc22eac5d50d1d) (w 0x1a44347477184b2 0x104e209868e8d23 0x20b2347c8430d1d 0x14943d3425984b2))) (q (q (w 0x460098011076a 0x4e35d85290d71 0x272450d81d51135 0xed6461853b097a) (w 0x14ec2b488af0dc5 0xd4c55283288d73 0x3e62d480f88d77 0x178a2d4c17504cd)) (q (w 0x220452e45e3817a 0x27242838a570552 0x29d438c87230ea2 0x5435f45078a76) (w 0xb2413940138026 0xee61ea83b88593 0x10923d3c3df124d 0x258c114442582ca)))) (q (q (q (w 0x206640c82808453 0x1d42416c93f0e45 0x5d416081cd03f2 0x16d44908930839b) (w 0x26c431041f9900e 0x16d605e81170b06 0x1a8a403c3c30565 0xaca362c6c50a66)) (q (w 0x210e36286950a66 0x210c403c8070d65 0x22be00a86b29087 0xea435985331149) (w 0xb6c421c8430d2a 0x20660d3881891f7 0x2af247fc17b09ad 0xd8c3fb490182ea))) (q (q (w 0xedc19e85ac86c7 0xcfc26547f78766 0x241638986c29207 0x9c2414c8d91051) (w 0x1db2244c4890f9a 0x1424484c21d0442 0x5ec48149118462 0x240e0f48a3114b2)) (q (w 0xd721f2c83307c9 0x203431a435d8462 0x10e407889f30f0a 0x1812406c0bd0c6b) (w 0x12c115460581aa 0x190c543404b8aa6 0x1c7621c871c8aa7 0x181c1e680f105b9)))))) (q (q (q (q (q (w 0xf363ac862b0742 0x2102315c0350b19 0x44c2c387130402 0x132c3e1864d0ca6) (w 0x12ec44742018a96 0xaa40ff82008997 0x1f14203877701aa 0x1922100c53b0dc6)) (q (w 0x424095464986fa 0x304286406380c6 0x244e30a87b48213 0x139446c89ab1505) (w 0xb941ba8322922b 0x16244f789a29237 0xcac1cf800f023a 0xb941ba89a10fb6))) (q (q (w 0xc340ff88130226 0x101c3e281f10eee 0x247e29d84350876 0x2a0a490c03b0f71) (w 0x292a109c8810426 0x225a1a8c35114c2 0x3b440182870356 0x1db401c86fa8357)) (q (w 0xd40618a169247 0xedc41a87b5073e 0xdf417287ab1236 0xedc19a80308f57) (w 0x244e2f989128063 0x157221bc37d086d 0x50a474c51b11d2 0x114c3da414383fe)))) (q (q (q (w 0xd0423f86150a36 0x114e20288a10be6 0xc1c26685130ca1 0xdb428d832308fe) (w 0x114e20284530f5e 0x11fe55283530645 0x1102266c44b0bd5 0xf43c743f787ee)) (q (w 0x5415945eb8066 0xb6c0cd876c8ca3 0x1884314879e8337 0x13bc21f83588c53) (w 0x324389435986a6 0x1e7e3dd85508f1f 0xcac191800f0c55 0x3c01a89a28c57))) (q (q (w 0x15f2007c32b0646 0x12523ddc0e901da 0x1eec3dc89e90066 0xce2c585c10b9a) (w 0x125616d86630ffd 0x173634b80010d31 0x8b234bc03b10a1 0x794344456f8ade)) (q (w 0x1216397848483cb 0x9c20c9c1930d11 0x1c842d640cd819a 0x1c861a989908b5b) (w 0x192a033c0670d11 0x3643d3472f8f3e 0x1c341e384868f3f 0x244430587b906de))))) (q (q (q (q (w 0x5ec287857d0146 0xe8c12580f502f2 0xc9a1e3c2bf0742 0x15c00c88e50dbe) (w 0x1ca43fd80c70bc2 0xe841cb82bf078e 0xf2c07a851d0746 0x14f430e43978496)) (q (w 0x189c18183770a4e 0x69c193832b0ffa 0xf1e02b82cb0032 0x12f43e88a571119) (w 0xd5429d85270c4e 0x24c3be83cf101e 0x17841af83c70b06 0x1ca43fd8a310bba))) (q (q (w 0xf1e12583cb01ea 0x92c2ee8625121d 0x131c3bc43cf82f6 0x14f615488b2890f) (w 0x52236fc35b0f29 0x130c44747a791f6 0x248c00b87a08fa3 0x1de03b80988f43)) (q (w 0x118a04cc3030e41 0x482181c6990012 0x188440987651172 0x242c475839f05ca) (w 0x118e4cb83b3076e 0x143628689231025 0xc5234cc3011031 0x1c940094315889e)))) (q (q (q (w 0x113e0b688f08027 0x8ca0b5c16b0999 0x58c343423389e2 0x84e10b8212899b) (w 0x143a10bc30f06b1 0x8c457430f82f2 0x4605f80108047 0x1a2205fc471081d)) (q (w 0x90c3444359896e 0x91612286888487 0x1a220c6c18d0d11 0x12d4344418b8316) (w 0x12ce2598688881f 0x1a22256c4ad0d11 0x92434444af895e 0x8fe11f86888493))) (q (q (w 0x1a2211ec23d0d11 0x1bc34441db83b6 0x1b6036868880df 0x1a22035c06b0d11) (w 0x644344406580ca 0xa4614886888323 0x1a22145c28b0d11 0x6e434441dd83ba)) (q (w 0x6ee0dd86888373 0x1a220dec1bd0d11 0x6fc34441d983b2 0x12d63c58688837f) (w 0x1a220efc1df0d11 0x78434441e383c6 0x6660e1819883c3 0x12e2151c1c30545))))))) (q (q (q (q (q (q (w 0x70c14e44b78386 0x70e0e1829e853b 0x1d42114c0010451 0x1a4214fc2c11202) (w 0x97c3c344b9851a 0xbac20384d70f4a 0xd641f180fe8a1f 0xe42ca40ff8dfe)) (q (w 0x1f1c18889e31462 0x1bda2cac05f02f6 0x1d72343c977022e 0xf32241ca350906) (w 0x1e1406a88bf06ae 0x10e44ef84e112c6 0xf0c32843cd8a76 0x9240b8881c8ca3))) (q (q (w 0xc2446889b48d13 0x1eec42b4691807a 0x1bfe25985168def 0x118422f843b12f1) (w 0x91411f81f28e43 0x1c96308880a848b 0x1884308836f01b5 0x15402687650b1a)) (q (w 0x243424e87b881b7 0x1a923aec52101e2 0x24009478b8002 0x2a009c3c30ee2) (w 0x14bc356477180ce 0x285401c865a8f4b 0x27040c18121049e 0xe63e3805f02f6)))) (q (q (q (w 0x48231cc0b70c71 0x55201ac0350076 0x1ce2022c3d3008a 0x122429c465b85f6) (w 0x9c2244c7cd01ba 0x19c3a747fb8326 0x1dca099c12f0266 0x87611889f5043a)) (q (w 0x6600d80190e51 0xc3a1e3c397078d 0x1d3e394864b057e 0x2a378c2bf0de1) (w 0x19c03681d9019a 0x1dce19f82fc83b3 0x14423fec9870ec9 0x15a43848719151e))) (q (q (w 0x144629d84710fd6 0x120626481810901 0x23e20aec43902b9 0x11c41a083ab09c6) (w 0x1ffe17689b68e13 0x1040f9818b03c9 0x111c23240418376 0x138c0a188cc88cb)) (q (w 0x1d2c1a083b7073a 0x1aac3bd87e708e2 0x13f42a280c111ce 0x12cc0c9891c8683) (w 0x10602081de89c7 0x1fe42eb831d0661 0x178c47e431d87aa 0x175e36e85250742))))) (q (q (q (q (w 0x19c3a5c06d0015 0xb440c5826c8ff3 0xebc315418b8516 0x7dc548426d8176) (w 0x162c37b85c085a3 0xfbe1f7874c8b17 0x8fc020874b03c9 0x12cc06b81cb0592)) (q (w 0x1060c985ab019a 0x77a066c0850661 0x92c2c5419d833a 0x20020e5c79b0dda) (w 0x1cac41a41df80a2 0x215408f41e58032 0x1bc416083828b17 0xe5237bc64b0e52))) (q (q (w 0x27c04b820f0686 0xdf415d409780ea 0x64019420f83ca 0x3042e983b7097a) (w 0x1fe2019c24b080e 0x19e207ec13501fa 0x9d2019c6c10066 0x124401483470416)) (q (w 0x4d62568193091e 0x124425d82e30dcd 0x27a105c193091e 0x27e0b180750486) (w 0x78a105c4ad0415 0x6f6257823f037a 0x78e2e884df0b05 0x166215dc1a90b5d)))) (q (q (q (w 0x139c2494343861a 0xd0c0f28726868f 0x5b444f43438f7a 0xafc29f87c482db) (w 0x160c3b085dc872b 0x3a405144938ac2 0x299226fc5850faa 0x137e2c284df107a)) (q (w 0x139e4d189d51339 0x37e06f881f04e5 0x149a29fc04f039d 0x1622c2c253073e) (w 0xb2c3dd81190b82 0x6dc21988948b33 0x15f2219c37d1356 0x182c2c38473116e))) (q (q (w 0x73c118817905ee 0x17c21987c70faa 0xc2c184837d046a 0x3d4063874e8617) (w 0x270c2a640c78496 0x92c1e544339566 0x15440ff854c8b5f 0x194035800a83ff)) (q (w 0x64c25981e08ba7 0x1db4491820e8dcf 0x1d94193420f90b6 0x1cae43784608e4f) (w 0x29623a5c83d0f71 0xd123a6c1e90226 0x44a1a2c3d901ba 0x1d023b6c777129e)))))) (q (q (q (q (q (w 0x1acc35684e5108e 0x101c22885350af6 0x1a941be846107fa 0x18e23e2c6af0a5e) (w 0xb443b283e5030e 0x20ec2e58011009a 0x2224390812505a6 0x10a421d837d0182)) (q (w 0x1d9405886388e43 0x10ec41d83e50b8a 0x21a2008c04d0022 0x2c622f836d0642) (w 0x248c0da849b0b09 0x150c4c585c90412 0x7ec163893f03d6 0x235412587290c96))) (q (q (w 0x169c203843b0786 0x1c4c2fe883b0ba2 0x1f6c42f832f04da 0x2ca190c4610876) (w 0x237c03e81f30196 0x19ac0378249013e 0xdfc037c36b02c2 0x1f1433a8321013f)) (q (w 0x1ca41e4864a8167 0x19d4037845e8197 0x1f14059845f06fe 0x276066809c80df) (w 0xb4a037c06f0d49 0x4943ed83c30022 0x15402680b10182 0x1a9406087db024a)))) (q (q (q (w 0x58c1c8809c8023 0x46008806e813b 0x10ec29d850f0ed9 0xe2c198406f886a) (w 0x9241c8809d0163 0x1ca40fd82c6813b 0x2ce2ff826d0c96 0x33616d89090ad9)) (q (w 0x3e43dc426d8196 0xc1418389b5000e 0x2ec06183af0646 0x2cc4bc80cd0196) (w 0x115420388d5117e 0x30e00883c308b2 0x24fc04782e51069 0xb6c53185090b36))) (q (q (w 0x14342b286af05b2 0x1f0c1e18457086a 0x116c1be86ae819b 0x17ea066c8d5019a) (w 0x146417282eb075a 0x3e612589490c56 0x7cc03c818d0405 0x21c044800b059a)) (q (w 0x3e419783330662 0x1e612286b30196 0x247c17286190f69 0x1f0c037850f092a) (w 0x4ec03c406f85b6 0x177c0a98155027a 0xb6c16c806f020a 0x143416b85630aca))))) (q (q (q (q (w 0xf0c2188457086a 0x13f43e1856102ae 0x1bc04f845a80df 0x4406188d5019a) (w 0x642c0406f8cea 0x82408485a5076e 0x1e62b0824b1246 0x98a043c6430dd5)) (q (w 0x1c1c16e82d10e8a 0xffc06089790c0e 0x21e4488087080a 0xcac17682eb0395) (w 0x116420388570236 0x2263cd86ed0496 0x15841db87870ffd 0x1e6c14b81fb0112))) (q (q (w 0x30400888d50dda 0x22fc136401180de 0x1a92037c455080e 0x139410740118022) (w 0x27e2e482d90113 0x166a044c5650111 0x27c04485091106 0xdf441486488113)) (q (w 0x1f0c35780c38a76 0x33620383950eee 0x128209ec53d150d 0x28cc27783050a36) (w 0x13c0d481ce82a7 0x114c0a1863e82ab 0xffc20382eb004e 0x142c1ab8852804f)))) (q (q (q (w 0x71c0e287991372 0x1ca406582d11316 0x6a61be89110c96 0x279c49188330bf5) (w 0x1bc2a182d906e6 0x101c55b824b0196 0x1be3d1840507fe 0x2cc32a884512f1)) (q (w 0x1014203837d0f3a 0x4241d782d90d5e 0x24fa059c3c300de 0x42428d84c10f5e) (w 0x25dc01387490ef2 0x441e180b305d6 0x2ce20283ff11aa 0x113c041814f0015))) (q (q (w 0x70c03181050f26 0x14fa031c1610cd6 0x25e40ba858d034a 0x20e20283ff127e) (w 0x56c02785130b75 0x20c1b688bb0656 0x2ec08483af0a8e 0x2adc013806f0182)) (q (w 0x441e180b309fa 0xb940d4402791aa 0x116c47f83b71216 0xd0c3d5404f86fa) (w 0x3040848565135a 0x1f0c47f8561009e 0x13e1be845b086a 0x13c3bb87610185))))))))) (q (q (q (q (q (q (q (q (w 0x6944c5404f8f86 0x1be32580cb1026 0x15942b180f9065d 0x20e3e1845b086a) (w 0x13e1e1804f0d5d 0x7c424980a31241 0x28e40286630402 0x19ac22680850ea5)) (q (w 0x18c217841b0662 0x20a031c67502c2 0x20e2a3837f05ca 0xb5c04180630d65) (w 0x1bc05a80c10212 0x158413b83c30a6a 0x2adc05187a30f86 0x13f43d188ff0ac2))) (q (q (w 0x23540088027009e 0x13b411889b8804f 0x98c1f38264809f 0x183c17b87ae80c7) (w 0x199432981790226 0x296415f89031462 0x102429d81e9049a 0x9c352406f8802)) (q (w 0x2160b1809c8107 0x2a04ec4ad091d 0xc72051c101089e 0x25d40fc8573028a) (w 0x109414a83308167 0x2ee2b9844902ca 0xe3413584650661 0x56412b40c38ae6)))) (q (q (q (w 0x1aa420386b281f3 0x7220a7c6a50203 0xb042d441a5847a 0xc1418688728353) (w 0x71e00d82f6838b 0x9920e4c52b0d61 0x72e17b81c7017a 0x7c622184470771)) (q (w 0x1cc20fcc4e50f69 0x26ac111420385da 0x177210dc2db0436 0x742111c2bf0582) (w 0xb94089426b915a 0xecc1db854d073a 0xa5601e832884db 0x7ca169c3010c11))) (q (q (w 0x51e0d282cd028e 0xb34121818d012d 0x1ce03981a5028e 0x74204bc2bf0561) (w 0x2a0a3c1a30426 0x10740f8418d862a 0xdc43e841a3888e 0xb720d2c4350e26)) (q (w 0x23f405e864b0de2 0x17d430182e90dc6 0x1b8c17487b28487 0x12ec04e42cd887a) (w 0xc1e3ac871885db 0x4aa18ec2e30921 0xff422d43218ff2 0xb4454343238776))))) (q (q (q (q (w 0x58408583208667 0x40e06c82910206 0xe6c1d88a35019d 0x13941178928819f) (w 0xa4600f86a8845f 0x1ac435383218a52 0x8f40f043438392 0x4ca0f0c40f0f6e)) (q (w 0x4ce0b080fd81fa 0x8f606c81610525 0xa4e2ad8145083d 0xe6424585d303c1) (w 0xd9423784d9099e 0x167c0a281bb0aae 0x15c42138293078a 0x245c07083dd0cda))) (q (q (w 0x364296829c81c3 0x1acc17f891701c2 0x1a9c45783430d4a 0x192a070c6b10392) (w 0x10d421d889b012e 0x14ec4df837d0fa2 0x18343aa409794be 0x10d441d81c5111e)) (q (w 0x25c52f837d0fa2 0x5160e486a6812f 0x191a0f0c309045d 0x14ec21a87d3038a) (w 0x8be186837d06ba 0x72435381e10d59 0x1a5435880e10a52 0x209c05340e18da2)))) (q (q (q (w 0xa4e3cf867483c3 0x1a52070c0e10d5d 0xbc4358425584aa 0x212449b429d828a) (w 0x19aa178c4390e3a 0xd0e023805b010a 0x1ab4184878509d1 0x1aa40a286b10a52)) (q (w 0x108437a8468828b 0x1a941abc3dd02ca 0x1ac407081450aea 0x516358852d053a) (w 0xd5a006c00d0015 0x1c428a429d8aea 0x7bc12384d300ea 0xf8406c813280e3))) (q (q (w 0x1c5c35881338cea 0x29a0f7c6a5028a 0x1a9c21c86b11512 0x51433a42478392) (w 0x91c11e869486af 0x1a941ab86b107c2 0xa7407041ef83de 0x1a940f786b10d52)) (q (w 0x7bc0e487b083df 0x1a9c35880a70612 0x3fc33a423d8392 0x38411e86a901ff) (w 0x1b72070c1450d62 0x2a6c0674145887e 0x3cc04988af028a 0x90435880a70f7a)))))) (q (q (q (q (q (w 0x1a9c0f7839b0312 0x1ac427480e10392 0x14d43d283e88127 0x4743bf40cf8126) (w 0xff439b86d9106a 0x2d41de83bb05c6 0xeec21686ce81c3 0x19fa070c0b501c2)) (q (w 0x33c35380e10a5e 0x10a2067c24b04c6 0x21ac1be80890b26 0x2d41df82e30daa) (w 0x226125826312b2 0x14d41f4852f0d92 0xb6c1c140e18126 0x19f41768750828b))) (q (q (w 0x14bc04441898cfe 0x198c02688768113 0xb8c04486c1106a 0x92c13180b5077a) (w 0x1af429786c88113 0x5cc0c480e10112 0x1b3a044c0cf0ec6 0x1cbc1dd86d91502)) (q (w 0x8644da803d0d1a 0x3c44ee83e9050a 0x11d404483c30026 0x2d43b180170a6a) (w 0x24c1258263016e 0x22431a86c6819f 0x92c1318763002e 0xa541424089819e)))) (q (q (q (w 0x177441e87650b06 0x27c1be820f05b6 0x5c35780cf8496 0x92c13180b70ec6) (w 0x1aa404487630302 0x27c0a240898cea 0x7ec357820f03ca 0x33a070c24b04ca)) (q (w 0x2dc05e837d05a2 0x3840a2c6af019f 0x626406808081c3 0x1aa20f7c03d1015) (w 0x6d44c540e181c2 0x160416385cf03d6 0x215c3dd80e90bee 0x29bc3a541b583f6))) (q (q (w 0xafc0cd822303d7 0x26040fd81b50a76 0x514125829704ca 0x7ac2ee40e181c2) (w 0x38607086a8828b 0x6d612589090435 0x102420089c90c39 0xafc43a84bd0bc2)) (q (w 0x38433a41eb8a76 0x5c31a40898112 0x1bb43b182630d6a 0x6d403140e18496) (w 0xdf410780cf0066 0x92c0c486c10d6a 0x4407080930022 0x1af2019c0890126))))) (q (q (q (q (w 0x1adc36480010a5e 0xce04980890066 0x19dc00080270cf1 0x24c04480330cf6) (w 0x139453188da804f 0x5c2e3837d013e 0x92c13180b70ec6 0x4dc41e85b08067)) (q (w 0xb6415b84350df6 0x1d8c00b8543117e 0x2261258263016e 0xcca019c0330d5d) (w 0x171c04b837d013e 0x290c41d40978496 0x25c357409f907a 0x11da019c0330752))) (q (q (w 0x24c01980978022 0x236c0fe80e68067 0x1d8c1318017016e 0x171c06540cf8496) (w 0x38627285c90496 0x152c48384630395 0x141c0af8a75097a 0x162c070853b14be)) (q (w 0x16f42ee860d019e 0x171c27285c90bc2 0x171c2ee807b0496 0x13942e485190496) (w 0x3860fb85da80f7 0x171c2e480cf00f6 0x92c01986cb09ca 0x69452f4027804e)))) (q (q (q (w 0x9e01386748067 0x484194803501f5 0x93c3a287650872 0x33e2d3837d04c6) (w 0x564073c239157d 0x2dc3b28a43106a 0x21041a6861d019e 0xd7c2c387b30bca)) (q (w 0x142a067c5dd0bc2 0x214423e86f90472 0x18542f3837d0f6a 0x4c35941378b02) (w 0x21da0d2c0930027 0x2dc1308017026e 0x26a41d341b584c6 0x61c2e084730a4e))) (q (q (w 0x8e44d488a6841f 0x11f423d850b0a4e 0xca401d86f905ce 0x83c0da804d106a) (w 0x9841318017016e 0x33c2a1824d0dd6 0x10ec2b341b586fa 0x1024121421989d6)) (q (w 0x10e451481a5112a 0x33c2a18219036a 0xdec19741b586fa 0x98400b858d10ee) (w 0x2b2210dc263016e 0x86c026883508fa 0x10ec28f853b04c2 0x224446c8741086a))))))) (q (q (q (q (q (q (w 0x6d61be81b509da 0xcbc08e84d50efd 0xb7418988410652 0x16042c686010c2a) (w 0x10b42c9423d86fa 0x24c35380110d66 0xca401d81230483 0x1f4c0d2823d009a)) (q (w 0x984133851f017a 0x298c275869f0c72 0xdf40da81e903ce 0xc4c30985c08077) (w 0x1cac02a84d5030e 0x6d61be81250efe 0x15602a801b1069 0x17a40ac80e70f69))) (q (q (w 0x172c2e281b50c26 0x83c0c380050b82 0xdf435380110752 0x99402a84eb09da) (w 0x17bc30d40058126 0x1f3c28583130472 0x1c8412b872b097e 0x39e27584ed06fa)) (q (w 0x48441a80ab10c5 0x8e443f87b4836b 0x187431085ed0c2e 0x6d408d80ad1336) (w 0xdf409b80e702b2 0x99402a84eb09da 0x13401a832881cf 0x21040738004806b)))) (q (q (q (w 0x150c15482ab055a 0xec16881a5150e 0x16276837d006a 0x21044ef88310f69) (w 0xafc11187b30c2e 0x13b427580050a76 0x161be803b05a2 0xcf42e086130f69)) (q (w 0x244a073c853030e 0x154073837b08fa 0x10d421d851f04ca 0x694543889111b2) (w 0x14f43a0837d05a2 0x1c8c46c87b281cf 0x14f407381378a76 0xdf401d82d1000a))) (q (q (w 0x142c2f48238800b 0x290c19f805b0eca 0x9041be877f0e56 0x3041be82d1034a) (w 0x13b401d8005016e 0x239438340e789d6 0x88c3d987651082 0x13ac073853b057e)) (q (w 0xdf401d82d109da 0x1ed2002c005016e 0x10ec3898613067a 0xb1c44885f70bfa) (w 0xdf416881a5150e 0x143a0853d026e 0x1abc1be803b05a2 0x1341944005804e))))) (q (q (q (q (w 0x10d410d403b861a 0x150c12687e31466 0x13945318915019e 0x24a2067c37d0076) (w 0x33c29e8a870f66 0xdf4272891514c6 0x1aa401380050d5e 0x27c21440058cea)) (q (w 0x34a013c05f0f7e 0x14bc246409f8112 0x72a067c0930d66 0xafc11184df0c1a) (w 0x14ec4728687013e 0x92c0f28027019e 0x9e027805f106a 0x27e04986ad1086))) (q (q (w 0x334472830b0e01 0x9c34a809f0a76 0x1e0c02f88350d5a 0x21b2013c6af000a) (w 0x1f8c52880870a82 0x3143c1830506fa 0x20d42728741067a 0x14f4332408780be)) (q (w 0x10d43838853049a 0x1d04531833d010e 0xdf41ae883509ca 0x21e3c1830500be) (w 0x1f443d982a9045d 0x1e0c062892914be 0x21c1be823506ba 0x1aa43578005004e)))) (q (q (q (w 0x16240f781ce800b 0x15442f0825f0c1e 0x294c0a440278ec2 0x16e40af40878462) (w 0x1f4c06086f10bb2 0x27e02f853b010e 0x7144e183530f01 0x30405b802707da)) (q (w 0x14ec02f80530ce2 0x16002867480a7 0x1ed451884bd038d 0x183430b85e11136) (w 0x1c4c21a8439080e 0x1ba421484611076 0x2342066c53b06fa 0x57a001c00301f6))) (q (q (w 0x251449f40cf8dc2 0x1a3447583a10fa6 0x3c44ee875d121a 0x100432f40d38612) (w 0xe3c03b833081cf 0x3ee3d286a680ef 0x16f400c81df02bd 0x1bc414b85e1028a)) (q (w 0x4de29d819b0cc6 0x125401e8049148d 0x45c3dc8283136a 0x66c09b80bd016e) (w 0x124a024c24b0a76 0x236401a8aa505ea 0x1f4c1c087df0406 0x27c06086f10a76)))))) (q (q (q (q (q (w 0x73c12e83ee806b 0x18dc405803d081a 0x178430686250b06 0x9c05b805f0bba) (w 0x2dc02f88e50fa6 0xddc4558734807b 0x245447d87a706de 0x1c543fa8266813f)) (q (w 0x10840f8882a826f 0x2d44ba86d30cde 0x3841b58381026e 0xf542728a6306d2) (w 0x9343d98568828b 0x1ec09e82630a3e 0x24c228809f09ca 0x1a944ba86c4813f))) (q (q (w 0x2d4060845100f6 0x221c09b409f813e 0x139404f80e1028a 0x27e07d80050d4e) (w 0x129a070c0e1026d 0x1ec3d98915063e 0x1f4c49486f1024a 0x36c19441258a76)) (q (w 0x297c26e81c506a6 0x141c25e853b14ea 0x4de05b80c109ca 0xc3418f88510245) (w 0xafc3d98915094e 0x2dc03d81370fae 0x297c4948125017a 0x61a092c53b0fa6)))) (q (q (q (w 0x16dc2e185a30006 0xc340af82650b72 0x2a3c25383810a46 0x24a403d87b3122a) (w 0x141c25e853b0fa6 0xe378812509ca 0x129c1c0830d019d 0x1f5c15f87b3122a)) (q (w 0xc05e80b7026e 0x14ec3e9812500f6 0x114404f892914be 0x382001c0fb000a) (w 0x25d4352407b89ca 0x1bc43d940cf8d4e 0x4dc1f6802681c3 0xd407080bd016e))) (q (q (w 0x1f4c0438a7500a6 0x297c062853b09ca 0x27c18c805f1252 0x3ec00284510006) (w 0x1fc15c80768007 0x24c0098002806b 0x1744341858280a7 0x15a429e87b280ef)) (q (w 0x148c28d82630f4e 0x6cc272822700f6 0x1ee049800300a6 0x44028a710ea1) (w 0x10ca04fc09306c2 0x1f7c46c88e50562 0x38629d838100b6 0x5ac266810f0069))))) (q (q (q (q (w 0x15dc210810b0ba6 0x38434a88710cd6 0x2194166809f057a 0x4228853506c2) (w 0x20404986f10a8a 0xd604980010d4a 0x29940af8a7b0fa9 0x3ac03b85bb0bba)) (q (w 0x6a41088a950242 0x114401a805f0ce2 0x129c3d940358de2 0xc24378892910ca) (w 0x1403d803501a6 0x46439240358006 0x28940cb87dd0456 0x4029830909ca))) (q (q (w 0xd405e80930006 0x126024878c80a7 0x17c43108657064d 0xb3407788dc80ef) (w 0x1ee29d87d30e7e 0x24c00088e500ed 0x177426181d4813f 0x1343b288dd0c42)) (q (w 0x27a069c53b0fa6 0x1ec06988e5102e 0xd8429d80010092 0x18bc1f740498126) (w 0x27c01e85f9049a 0x2dc05e8001004e 0x239404387d306c2 0xf6049853b00be)))) (q (q (q (w 0x16543728a571135 0x21c472803d097a 0x2dc05e804900be 0x1422883610a76) (w 0x16001803500a6 0x28d406480db013d 0x429d8361144a 0x14c00280930612)) (q (w 0xc01a80bd016e 0x1b7c39140038d5e 0xc92002c7b30dc6 0xd619d815f06f2) (w 0x8ac3b086551205 0xf610882c50a9e 0x97c12e81a11299 0x220421f887903a2))) (q (q (w 0x14ec05b805f05d2 0xcfc2fc86528093 0x9c0028a591206 0x2dc05e803d00be) (w 0x1daa013c0490a76 0x16543f28a31135e 0x12414f802702f6 0x9e05b80bd00be)) (q (w 0x1fac38384a70e45 0x85c51a80c910ca 0x1442024c6f10612 0x1dc29287610aaa) (w 0x2f43fe8aa11386 0x3240248621065e 0x261c1848217146a 0xe001867480a7)))))))) (q (q (q (q (q (q (q (w 0x1ca43788397079d 0x17ea03bc7a30b5e 0xe141d180f30e7e 0x1d443b184c302f2) (w 0xf1a03dc53b0496 0x19a403d408784be 0x1de1b08077010e 0x1ee21387690175)) (q (w 0x21e0918697064d 0x4e049801301f5 0x29204fc8d10ed5 0x13243a840a592be) (w 0x28c400240bb8582 0x17c14f817b0622 0x22042a481d081a7 0xe5403740db8a76))) (q (q (w 0x36c14f80050ec2 0x12ec2c740e180be 0x1b1c5188a5902e6 0x36c14f80d3000a) (w 0x13f407086c900be 0x16f4026803481a7 0xd9c348843f127e 0x1ee404f84950b12)) (q (w 0x66c05e80b70e7e 0x20433180f113ba 0x13f434a853b0312 0xd607d80130006) (w 0x1643286f10009 0x34a01acac10069 0x12040c4fd007a 0x17c06d8001004e)))) (q (q (q (w 0x2042288093007a 0x13f407d8013006a 0x162c45e40058006 0xfbc22e40138196) (w 0x8ac2c1832f1076 0x23245228013016e 0x11c43d685c7069e 0x188c26d40138496)) (q (w 0x98c0c1885b1082 0x9e12580cb00c6 0x236c0c08a110ec5 0x2dc08b86fb05b2) (w 0x4c3d68027017a 0x4e12585c708e2 0x262c0b982450339 0x32c1318729054e))) (q (q (w 0x13e437f40278496 0x19ac1b582490f26 0x11ac171886b0656 0xd0c01380b5077e) (w 0x1da421684b309a2 0x4c35982a10d56 0xc29a80110752 0x1412585c704ee)) (q (w 0x4e35486a70126 0x4c013c8d50d4d 0x114455a83408027 0xd405986a4806b) (w 0x4c35381070d66 0x222009c0050006 0x92c5154035857e 0x149c1d28510807b))))) (q (q (q (q (w 0xa6c37b847111ae 0x198c29d803d11a2 0x1dda031c24b0b8e 0xcac1ba845905fa) (w 0x20f408d80191302 0x177401e858b00c6 0xd4331824b0b8e 0x1c6424c83ee806b)) (q (w 0x187417e8a570eee 0xc9c195830506f2 0x46c0af80191302 0x18c2de858b107a) (w 0x171c37885e10bba 0xfca031c6630496 0x17243cb833f09de 0xf415f8a590ec2))) (q (q (w 0x1e3a01ec0630182 0x1ecc2c486e3061a 0xcec32e40638bc2 0x712040c3750dd2) (w 0x1c8c38c84a7086a 0x22629d808109e2 0x1d8420080a50e99 0x27e1268a3114b2)) (q (w 0x71431085f10e4d 0x28cc05d894f0802 0x20405b80bd0182 0x22404f80630a76) (w 0x2dc05e80c11466 0xf2031c53b0102 0x92c2e38663006a 0x1400184fd004e)))) (q (q (q (w 0x2fc40540138026 0x183c2c48765061a 0xc3440540278bba 0xf63078589006b) (w 0x1b3a013c0270bc1 0x243594081894a 0x402488068113 0x13bc2da40498126)) (q (w 0x10e40ae8a270dde 0x24a04fca35130e 0x12404f8053100e 0x1a8a024c0930002) (w 0xacc359409f8606 0x140248012814b 0x84c38a8a868027 0x178c43c8267049a))) (q (q (w 0x126454b404982f2 0x98c0ba813d150e 0x214412786390156 0x51c06281210092) (w 0x1c8a024c30d00be 0x22b43d981d1093e 0x31402486f10352 0x2ae07c805f028e)) (q (w 0x22b4291864304c5 0x191a059c2bb1172 0x21e2059c0b30aa6 0x1b8a05dc1750e2a) (w 0x115c05986f10f66 0x19c407c80ab0f02 0x51c06280bb0242 0x148c45c40ab80be)))))) (q (q (q (q (q (w 0x742059c64704c6 0x16fc24d815f0122 0x1c341fa86110a4e 0x190c2f1880909ba) (w 0x2a1c277824d055e 0x2ac01c8671027a 0x2ec06281470166 0x1e0419a805f0242)) (q (w 0x295a024c0490f22 0x13bc220832d05fa 0x1ecc2b585690c7a 0x12415f853b0bc2) (w 0x51c01c80ab0166 0x2ec02f8121018a 0x4c002800309fa 0x72c462823a8073))) (q (q (w 0x21c1bf82bb017e 0x290c126872b10a2 0x17c0a387bf004e 0x9aa013c153018a) (w 0x187c29340499072 0x127c24e8567010f 0x1c2f3823b03a2 0x934060830d0d26)) (q (w 0x2dc0a380490a86 0xaea003c05f017a 0x18442be85ef0476 0x190c332880b0c16) (w 0x934003878108ae 0x18c01381590092 0x51c05b80bd0182 0xf2003c0c500be)))) (q (q (q (w 0x17c41c85e10f8e 0x9e05b80bd0182 0x2d436280cf0d51 0x31427e80070182) (w 0x15f43078034800f 0x1994481864d0ca6 0x93400382bf0ec2 0x2f406084fd004e)) (q (w 0x1e02f8147016e 0x147c405849f11a5 0x1a4c13086110c02 0x73c46081f70456) (w 0x5d448088791306 0x2f4060800703d2 0xe402f8147018a 0x1e00980050006))) (q (q (w 0x55c0838a010d49 0xcbc029804b0102 0xdac0008a350872 0x85419a85d70862) (w 0x24c184878101a2 0xc0028013000e 0x192c0fd87288007 0xe0018674800b)) (q (w 0xb6451887a10505 0x11c424040078496 0x85c04a882c8027 0x9e51a83090192) (w 0x2a44c6835b0db9 0x9e40bf851b0a3a 0x143b180f30aaa 0x16160824b151a))))) (q (q (q (q (w 0xd629d84230ead 0x92c002868d04f1 0x1bc3b040058612 0x18c42dc87ca8073) (w 0xe436187950bb2 0x4270843912c6 0xe42f0403d8126 0xe6049800109c2)) (q (w 0x1d3402e81470e0d 0x1442024c0c90c52 0xe4024817b1462 0x28d410b80c90c3a) (w 0xe618480930002 0xa7c01a805d0c51 0x85c06480390026 0xc240498001146a))) (q (q (w 0xe620483fa8027 0x12619d84c71195 0x7aa025c39f0159 0x14ec3e98669043a) (w 0x10fc47b8aa280a7 0xf2c28f87d280bb 0x4ec086808a80c7 0x2063cf800280df)) (q (w 0x4352808b8d52 0xa054c09301f6 0x45441740ab81b2 0x98c13080170006) (w 0x2a9401c40178496 0xdfc028896b064a 0xc08a86c302b6 0x13842f085bd06be)))) (q (q (q (w 0x6421c88bf0cc6 0x5c11181e30073 0x241d486b309c2 0x2a421c824b0e86) (w 0x221434e84970126 0x14645286b2802f 0x44049801708ed 0x24c00b84970152)) (q (w 0x5e08180028023 0x1ab434a86630129 0x9a04ac01112c6 0xc08a8695000a) (w 0x2435980950152 0x1635380170126 0x24c00bc6510d65 0x1423b8092812b))) (q (q (w 0x1bc2188322800b 0x19ac3fc806706fe 0x5840828259025a 0xf6404985350156) (w 0x249a037c0050006 0x1aa400183d90156 0x24a037c00500de 0x157204bc06f012e)) (q (w 0x30c1b586af0996 0x192c1fe82bd08ce 0x11416b810900f2 0xf6c08281690892) (w 0x1a9434a86a90d66 0x1bc0088003022a 0x141e1809701f6 0x424277880880f3))))))) (q (q (q (q (w 0xb5c06487230dc6 0x4142248301008a 0x1aa41ed816f0c12 0x1bc00186a50d2a) (w 0x1e41e1809701f6 0x142998011000a 0x460828002800b 0x231a037c0830125)) (q (w 0xc008806f02c2 0x24c00285350386 0x1d1a008c5330d52 0x1c14097801d007e) (w 0x7608283db0892 0x1c3c00e85330385 0xc00884510a6a 0x24a008c093000a))) (q (q (w 0x761d48011014a 0xc3c3b182b50e51 0x3d421c88bf0efa 0x1e8c1258003022a) (w 0x44353403f800a 0x1df401c80c680df 0x4543d1806f0872 0x7400283a90006)) (q (w 0x1bc201cc08b0d2a 0x1e0018115000e 0x1c0c1e88aa5109d 0x1d3c2c182cb04fe) (w 0x10e4003877d0bba 0x3d42d787a313be 0x22b203cc0050496 0x1ccc35d832b1162)))) (q (q (q (w 0x31c1d0801900ae 0x189442c85270e9e 0x92c00385dd06be 0x16bc013853b0f46) (w 0x1e0018115000a 0x7344a78401036d 0x454009803d006a 0x138429d80050006)) (q (w 0x332009c43901aa 0x258410c80d50d02 0x45429d84e10872 0x1407380630006) (w 0x142013c2370033 0x1aca01ac0390022 0xf60088093091a 0x17340378001000d))) (q (q (w 0x24c01c8011007a 0x104402b86ba800f 0x14001811507f2 0x14604980010a76) (w 0x1444d782e7090d 0x25dc51885d90cb2 0x3d4003817b0e36 0x1e8c01e85af00de)) (w 0xe42e6824b000a 0x3c0930022 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(1,1245237),(2,434216),(3,12214730805),(4,139102516093015),(6,9798991877),(7,2951785325157102559250),(8,1761333),(9,37783433372967637258518581),(10,16979255381),(11,8322490455),(12,4612194978517433622544),(14,14295203893),(15,131956831166551),(16,7969880750134456926341),(17,53332153114649),(18,8412706206640183181364),(19,69215615367916037685551145),(20,1044961021859758229),(22,7231862348606625349765),(23,563000535184474158),(24,27808430162463454560198676),(25,15054367190723140051041),(26,12214829109),(27,8412152194057900466201),(28,14295679029),(29,56630217744391),(31,4575229427278217142325),(32,1085493414545752104),(33,1013428127484280985),(34,69521425955105634350530710),(36,563017030543646797),(37,3136171686807120019475),(39,62128916914217),(41,4612194980717127966761),(42,508960086690045957),(44,88255274414892394825711620),(46,68727060750415),(48,68725785722932),(50,79723788034088),(51,84121834545192),(52,65287897906426778783727761),(53,79723788017704),(54,84121834528808),(55,704565),(56,633898146455071686177347338385),(57,5132043908648479122925895566794792),(59,20771479598993308596880019970177966104),(60,4612122915425636245557),(61,139104395993303),(62,8892267488468502978696),(64,15101239349),(66,1085487366695616552),(67,990388907281792193805437779986),(68,117106310848599),(73,983093),(74,8322211893),(76,8117526740525082402895),(77,1035875746742345753),(78,1062976521021718568),(79,963870384137904182),(81,6789090952341408071825),(82,117656066662484),(83,2039910),(87,1139511871801598004),(88,1085487370991141009),(92,1824004580007124998),(106,563017030140936269),(107,10268876852),(110,117108257234996),(111,990895282853027892),(113,14295408692),(114,117107988668468),(123,855785096552431751),(124,53327991832593),(125,835670),(126,7969822190145161560104),(127,1121528813466222616),(128,138553498247253),(137,33853944789827131569438764),(152,1842018978516606982),(153,1121513417551970328),(154,623994323872435739228702670888),(161,55529901105197),(163,56628003282952),(167,138553499222109),(170,56627600588807),(182,8117490733720175542417),(197,1139511322648936488),(198,972895730904744068),(199,563012082607030340),(200,90718635196456),(201,125905154768936),(202,51132458631176),(204,1026915284114505769),(209,8449622218285310992597),(213,18740600954530314533937159),(214,255041339906525182220868722709),(215,53332153114679),(216,101708315557912),(217,56630687752217),(220,100617059360808),(221,96218475716648),(222,8892371076208741384232),(223,100616522227752),(224,139102516609076),(228,1761400),(233,37936372719621),(234,67077793480751),(235,307042983687550624507871477797),(236,8597011484801921089576),(237,128105521225768),(238,128105520898088),(240,1121458435461144617),(246,220455974060076),(252,98531623762699779104686148),(255,68727664771117),(256,4612190476567745118293),(257,46734613094405),(258,101166680801332),(260,84023517582450822507331602),(261,69823915254531130474790952),(262,138554371768461),(266,463918594938707993),(268,67077793390671),(271,508960090381033489),(274,68726255476821),(276,4612231016112089391159),(278,140754468642868),(281,56631627276335),(282,563012081197359145),(283,125901665017873),(287,132503030849576),(292,132503030603816),(298,819711762869428249),(301,8560320691076481712180),(308,103916265185332),(310,2535603291679657148182740796276756),(311,103366442254388),(312,101166076821556),(313,103365100077108),(314,846777896022474804),(317,508963389318815791),(325,101717106917416),(326,101717107744820),(327,139104932995124),(328,131956832206935),(329,15101239320),(332,463924093772029977),(337,1116994424628510761),(338,139102583955577),(345,139102583201876),(353,418881500093194260),(356,102815344263220),(359,12685000756),(360,62127776178221),(361,123709487784007),(362,16980353230),(367,8560329635047307403289),(375,9445872499604612448308),(376,3800466176180469571606),(377,382851053470777349),(378,37782363340203724858834988),(380,8449622214436684669076),(383,1139547610023633080),(387,309518863507853457226652549166),(394,118761685901447),(395,1031444175731146949),(398,127558718095429),(400,136905305620567),(411,1837530776414593102),(413,68727664648261),(418,968391031631585332),(419,20605326101997283227819880855571382316),(420,12819292332),(421,68726255534125),(424,508967237408383021),(428,136905372803112),(431,224854020571180),(433,77379554463065167384600736),(436,62129320009773),(441,67076719501344),(456,8892253978219376681096),(458,563003285439995957),(469,56631627382820),(474,563012082606972981),(482,1139547610023633084),(486,37783064393050166793789465),(504,2662693),(507,12913274847133786882126),(519,136904835899432),(520,13503566162689428013134),(521,1013430326977044532),(522,123709488275508),(523,16980090932),(524,120411020501140),(532,62128917299232),(533,1026939476591673476),(539,558508482442772561),(546,1139547059529613432),(550,14967038156),(561,34155954861285006192615444),(571,14363033721),(572,563009333827764284),(575,8389255236),(577,2089338282685950365831891876200454),(578,9334899233558557655076),(580,9445854480808056922164),(596,8302034751048126169248),(598,128108608659496),(599,132506789404712),(600,9187564042126735638712),(601,132506789388328),(602,136901613223976),(603,1117024664621465641),(604,959370087005102132),(619,55531511914532),(622,3542202753600629358668),(625,1139543212244238376),(627,16624648652234798334525444),(628,2039862),(637,2535581003922877761965156278419502),(640,46733941866501),(641,508963389050380329),(643,68727060938860),(648,37782732347149391365619756),(652,60480052191239),(667,1139543212245655604),(675,53330877685777),(687,633901773527669423098173849748),(695,1139547611097374772),(702,213856219611140),(703,463901000940683289),(704,216055242866692),(705,218254266122244),(707,213858904293420),(708,222652312633348),(712,14832607357),(715,116554742816823),(716,247604632505741808273891450901),(717,34156213048129349400985616),(718,68727060734029),(720,68726725288027),(723,3252503),(725,101715093651496),(726,20771155055677826996105126393778896920),(727,562980193548214313),(738,3252517),(740,7382458423),(742,963886880704634934),(745,80274080735272),(746,139100570148916),(748,216057927548972),(750,217707194990636),(752,222105241501740),(757,55531041775623),(761,216060075294796),(770,309521885637935053062493675574),(772,123709488152729),(777,3187015),(779,3252551),(782,222657145061452),(784,217709342736460),(787,224307217989731),(790,216060880781411),(798,3318111),(802,3285359),(804,563012082338611285),(807,3099363781346339233798),(813,8449577176787116400692),(819,120960574455877),(824,22542136057876),(834,136904230830134),(836,8892344033168151609384),(837,508963386433019926),(839,959367336950964276),(844,896272954856759337),(845,16980279383),(860,4612118413475410706494),(861,8389255176),(881,8389378110),(883,72846230033291969760231464),(884,68725986926624),(889,30238717452295),(892,53327991848977),(894,8560329629548071542809),(896,1499222),(899,3320765255823988736044),(900,307042983466207710022134759492),(901,1013430876732858420),(904,7969822186296669438048),(905,222657614962764),(908,8389509214),(911,1139547610023395412),(913,8389509182),(918,60477300727830),(922,62129319952446),(924,968391031027605556),(925,283760315320401964),(926,309517956776577237111638843447),(927,6107619350),(936,8389492796),(940,33854018585810625662386222),(941,5192920853160968421677524556570796),(943,136901614297140),(946,218254735982601),(947,103912238432364),(948,16980336855),(951,10000318516),(952,689131016531509288),(953,33853944789828779494457388),(954,139100570034228),(955,8389492828),(957,15301517381),(964,55531511914578),(965,14228070487),(969,1139531663681945745),(972,62128917102600),(977,30240126918697),(978,1761382),(980,1121499673590530100),(983,67076719501380),(989,1751930493294796804),(992,27808430148951558582378502),(993,6510313551),(996,10067542163),(998,136901614051380),(1003,68725852823612),(1004,127558718095469),(1005,53332018831392),(1008,27203967239144243122667545),(1009,67077793439838),(1010,68726255362056),(1011,125350030491668),(1012,463918594066292761),(1014,16644751572),(1015,495452588557656105),(1016,508963387439767593),(1017,62129320009798),(1019,2211010453760302005698900166639636),(1021,1031425479670136872),(1025,33539064520726),(1026,8389361724),(1028,29017724939481407440912404),(1032,828762943663120471),(1033,414377900196921350),(1034,60480052568102),(1037,436895898266837017),(1040,463926291654434857),(1041,463926292795285545),(1042,2535581002109120070639040177037353),(1049,3136320334185749331972),(1051,56826302378620841930293300),(1053,217709812637772),(1055,508963389520142377),(1056,6510305342),(1061,29319956349332572229263364),(1062,14429610036),(1069,34088551653395),(1070,53332421550148),(1071,53332421550112),(1072,309510702520629220342969499668),(1075,37783027504065619404734508),(1077,53330877554705),(1080,1318928),(1082,68727060865116),(1085,120960776314932),(1086,139102718173236),(1090,1892438),(1093,807167736395659412763515887655),(1097,68727060865084),(1099,274751466596843564),(1100,6788964824610383765556),(1102,59380406648917),(1105,33851952311759398404145168),(1106,16980295892),(1108,67076719501374),(1111,8322211925),(1114,117110337814580),(1117,53331616104480),(1120,59380540940324),(1121,68726255427661),(1127,55531578957860),(1130,1761334),(1132,67077793251375),(1135,936845489315389576),(1136,563012082338209833),(1137,454914145603756037),(1138,563017031214538760),(1140,9335043396577402855492),(1141,62129319985231),(1142,990910129816936500),(1143,6789226046583313539159),(1145,12282159236),(1146,990909029164294196),(1150,28413077566733106960080900),(1154,1002769214332031635590257934368),(1155,62126970576913),(1157,52232909922324),(1163,1139547610023633044),(1164,549493036112338997),(1166,1139543212447015076),(1172,68727060881470),(1183,3320765255824324354092),(1184,140754468700212),(1218,423386199433338905),(1219,56630687506451),(1232,563017029335531597),(1235,139104060448956),(1249,3542193746401240399948),(1252,67077793480783),(1263,68725987008574),(1270,463901001410486280),(1287,10773132750418941878293),(1311,463926292795170823),(1316,3542180229004751282192),(1318,43985028849689),(1319,1819484489450373164),(1320,62128917299292),(1329,62129789599789),(1338,563017031214809165),(1348,463922444504588329),(1361,68725315878991),(1376,1499238),(1381,37480242588286357860892692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x189c26185ad1231 0x17841af87770066 0x14ec2038395076a 0x1ad43d180350b5e) (w 0x1c2e68005022a 0x4401c80030d52 0x1e401f40338126 0x173435480330002)) (q (w 0xce04980110072 0x25411484e500ed 0xcc228806f0002 0x45401c85cd000e) (w 0x4404980050006 0x1e20c83168007 0xc13b853b0025 0xe354801d00de))) (q (q (w 0x2400282370cdd 0x1bc013809300de 0x6400e4013800a 0x1aa40018013011a) (w 0x14c002401380de 0x4c00186b30d56 0x24c03786a90012 0x4404984770102)) (q (w 0x1acc21688ec8007 0x16ac13840058006 0x4600180dd0326 0x14009c2a50d65) (w 0x11442bd822c8033 0x9e29a8003003b 0x1ac414789170641 0x1acc00280190d4e)))) (q (q (q (w 0x247200cc00301ba 0xc27140338966 0xe600c8674806b 0x1054001857b05dd) (w 0xd40018535004e 0x19437340278d66 0xf6001823f0376 0x1acc00480270d4d)) (q (w 0x9e15181c08013 0xfe00182770a6a 0x146345884b0a05 0x2400c803f11a9) (w 0x9dc01340098d66 0x260048012804f 0xc0c980330dad 0xc11640138a56))) (q (q (w 0x4c27e801c8067 0xc00486b30a56 0x4c20a86cc8027 0x4e00180090a56) (w 0x4c3598019004d 0x14cc35040138006 0x21f2009c0090026 0xc359801307ae)) (q (w 0x2600486b08027 0x245c17f82690789 0x12d40e040198006 0x7600186b30012) (w 0x7a013c0030add 0x1fa4342401f8a52 0x74013801f0d92 0x4c35380390a52))))) (q (q (q (q (w 0x2635980090032 0x102008c0110ce9 0xb5c34c40138006 0x1141e986ad0033) (w 0x19ac22681670a5e 0xd141718547020a 0x4435383d90e72 0x1054364401d8006)) (q (w 0x5a400c8044803f 0x1ab408283d30033 0xf6429784130346 0x4400e86a70d52) (w 0x23843ac401d8006 0xff420080990e0e 0xb6416d80d5005e 0x10e44ef87191512))) (q (q (w 0xc06e80090a76 0x5a41c384a8804f 0xbe420983310896 0xe600183df01ba) (w 0x11b411b83890cd5 0x112c01c85770d5e 0x104c17c833102d2 0x7401386a907be)) (q (w 0x44004854501ba 0x1d6200ec6750006 0x67c52740278132 0x21aa01cc2870506) (w 0x1ac016403f863a 0x7cc01e800b05f6 0x2134164816300e2 0xc259819301c6)))) (q (q (q (w 0x64c259803f0cd6 0x242a285790006 0x1aa424b86af003a 0xb635387a50d4e) (w 0x21ac37c864f01f1 0xb642cd803d8006 0x236449484e50076 0x1e9401dc53b06fa)) (q (w 0x1a9c35480090752 0xf32016c01d005a 0x1aa401fc0f105e2 0x106016801d0012) (w 0x7414884ad05bd 0x1aa402084fd005a 0x1060718272805b 0xc01684150d4d))) (q (q (w 0x1d4415e8040805b 0x6cc356809d0976 0xb400181930012 0x18b4043402d803a) (w 0x1b8c27986590c8a 0x67c29d86bb0e46 0x166413f827d034e 0x17c33881230142)) (q (w 0x7d445140418006 0x69c2bf89ed028e 0x14e356804580be 0xea4004804102b2) (w 0xfc417b406388ea 0x293400d833b00b2 0x15fc4f680450122 0xc29d805f034e)))))) (q (q (q (q (q (w 0x6c20a86be8037 0x2402080630d52 0x221400184750752 0x6e00d8040808b) (w 0x1062bf805500a1 0x17c29d88e50d5a 0x141a028c009008a 0x15fc27281730fb2)) (q (w 0x154028801e80ab 0x1afc0018009008a 0x2427e84b700aa 0x221400e802d008a) (w 0x270c19d8194803f 0x1bf416d802f008b 0x14ec1d486af0956 0x2932028c0030012))) (q (q (w 0x7fc08983390676 0x1ab202ac53b0eee 0x17c35d803f00a2 0x24078873f0fd2) (w 0x277c1be882480a3 0x8dc09188e51492 0x1cfc028805d00be 0x7c078802d0a76)) (q (w 0xe200ec009003a 0x63200fc61d127e 0x196c1ec8007109a 0x1a9c33980dd0e72) (w 0x7435385330006 0x7600e8694800f 0x1ab2016c5910e15 0x14c4001828d1022)))) (q (q (q (w 0x1c00e86a90cea 0xc01684b8800f 0x2400e80070cea 0x18421a8054800f) (w 0x26001805f0d76 0xc14580e30ff5 0x146380801c805b 0x15640287730ea1)) (q (w 0x1ab410a82e30779 0xfa4001853101c6 0x1441e1811508a2 0x176003801d005a) (w 0x1aa410a84210ccd 0xc29880e30d5a 0x74016805100ba 0x38c1384007800e))) (q (q (w 0xc0038193096a 0x1a9c2958006803b 0xc210887a805b 0x4421c8a8880a3) (w 0x4600380a7005a 0x1c294809b0039 0x19d2008c02d0022 0x1aa41ee85750912)) (q (w 0x7404d8003000e 0x1aba02ec0070a52 0x1c05383090fe2 0x44016805d003a) (w 0x1e003852d0d2a 0x1f2007c39f001d 0x59c3c9816d0162 0x46001841701ae))))) (q (q (q (q (w 0x156200ec003015d 0x1dda016c003082e 0x4c33a405d8fb2 0xdd400789a08027) (w 0x10d4136811305ca 0x8043e1877703fe 0x114423a86a5029e 0xc00386b30a76)) (q (w 0x18e20b855c801f 0x1ae00184d107fa 0xc06b841704e5 0x204c02b84e680df) (w 0xc0d38155039e 0x1a9403781730f4a 0x1f0c34a806b000e 0x13f4009800f00d6))) (q (q (w 0xbc494400f8cea 0x4d429d86ad11b2 0x6c422886b3029e 0xc00386af06fa) (w 0xc0c981b1015e 0x284128820880af 0x1c1c49f80390b4e 0x1c4c41d84350fee)) (q (w 0x19243bb82350f86 0x1144359814f0b3a 0xe6352804f06fa 0x11442bd83fd1281) (w 0xb940fc404f8006 0x12ec2f986130a0a 0x56c01685b90b6e 0x1c2bd86af0d4a)))) (q (q (q (w 0x1f0c2308a51086a 0xdf411b8039009e 0x1a5422886af00ae 0x19d4353800f000e) (w 0x3c003878a801f 0xc4a0400f8d62 0xe600386a4805b 0x101c02bc0350d65)) (q (w 0x17402b406b8072 0xc0c984b300d6 0x1c228814e80af 0x174268806280bb) (w 0x1aca02ec00307fa 0x17427e84750012 0x9ba004c00f00ae 0x118421d8031016a))) (q (q (w 0x14a018c00308ba 0x105c01881590a5e 0x13f408a86a70546 0x15c00780390046) (w 0x1a54001800900ba 0x160c0e9820a8013 0x188435684ff0f82 0x210449487230356)) (q (w 0x130c10c873b10b6 0x20143bb853b098a 0x114408086b30d5e 0x3c00480390006) (w 0xb62bd802c8047 0xc543b780730015 0xb5442685d307d6 0x87c016866b10e2))))))) (q (q (q (q (q (q (w 0x45422888a50d5e 0xb60278003000e 0xb2018c85f0fc1 0x2401c80231036) (w 0x222c02c4053801e 0x80c41d85c50c2e 0x29443cc87c30082 0x11d4029805f06fa)) (q (w 0xb402786af002a 0x3c00480390046 0xe2004c6950006 0x2429586a7035e) (w 0xa413a40098d2a 0x12c2007c003000e 0xc138401587c6 0xb6001826e8047))) (q (q (w 0x9d2020c00304e5 0xc071404f8006 0x15e00180e480a7 0x105a02cc0030309) (w 0xc0d8405d8006 0x1ae00187a880c7 0x1dd2037c003059d 0xc39c40718006)) (q (w 0x1de001820480e7 0x20da03cc0031099 0xc012407d8006 0xde0018036804b) (w 0x23b2040c0031169 0xc29b40838006 0x22e00188f4810f 0x225a046c0031131)))) (q (q (q (w 0xc12d40918006 0x25600185d48127 0x1cea04bc0030829 0xc030409b8006) (w 0xbe001802e80c3 0x70204ec0030d1d 0xc14640a18006 0x2ae001875e8153)) (q (w 0x35a056c0030f99 0xc06e40af8006 0x2ce00181aa8163 0x64a05bc0030969) (w 0xc2d540bb8006 0x2fe0018190817b 0x762060c0030515 0xc0c540c38006))) (q (q (w 0x31e0018a0e818b 0x1662064c00301bd 0xc1a240cb8006 0x2f402e800e8007) (w 0x21c354400f8176 0x24a043c6b30012 0x243544093816e 0x1a60578068819b)) (q (w 0x182408284490031 0x5200cc3db092e 0x643f68015815a 0x19d40098007019a) (w 0x435387a50d5e 0x5435840138072 0x1abc33a80cd0026 0x5616183b28027))))) (q (q (q (q (w 0x6616c809b00a9 0x149412880cb10c1 0x10201cc281050e 0x123c01484bb0ece) (w 0x1d942804055800e 0x17842ee83050b12 0x1c04940ad85ea 0x152067c4b30176)) (q (w 0x1acc25980bb0a76 0x11d400d4035806a 0x7d400c80388037 0x15fc35d89ed028e) (w 0x11d400d81a700be 0x21c00980350786 0x1fa406740198f4a 0x6400387ed0d4e))) (q (q (w 0x14a43f640138026 0x1c009801b8d5a 0xa402040138032 0x13741834019800e) (w 0xa6017840b0806 0x4e34a80130d5d 0xd54290801509b9 0x140c3f784a31216)) (q (w 0x69c34580cb09ca 0x30c0828710802b 0x19d403183db001e 0x3e00486b3019a) (w 0x18240b483630085 0x3341ed80bd0aee 0x4c27e85350a8a 0x3e0e4800f0cea)))) (q (q (q (w 0xbca01ac351068d 0x18ec32085810262 0x12841aa84dd0882 0x3b428d851d0a82) (w 0x1cb42b4885b0e6a 0x17400c403989ca 0x141200cc6b30176 0x2b2c25d8131066e)) (q (w 0x1504475805d134e 0x139428c851b0a3a 0xb94483859a8087 0x237c335405586ee) (w 0x76c531836b0702 0x2e402785e103ba 0x10dc01a404f816a 0x13c48584631012))) (q (q (w 0x1541e1805d00f2 0x1acc28c80430fc6 0x1a9401c82db0032 0x2ec066800908ea) (w 0x4c00384e50b92 0x103200cc3c3001e 0x26c01786330fae 0x2428384c50b0e)) (q (w 0x14ec53a87190b92 0x4c49482db09ca 0x3a4129804a806b 0x242c23180ad0272) (w 0x16cc2f085190172 0x172428384c503da 0x24a416d84e50e32 0x3c0098019006a)))))) (q (q (q (q (q (w 0x1fba007c52f0d5a 0x19d435684e505a6 0x660078013019a 0x6435280150d59) (w 0x4c004800708ea 0x26297800f0786 0x24007c0070fd9 0x542078092802b)) (q (w 0x1a9a003c0070176 0x24003801503c2 0x14cc003c6950026 0x14b40034009801e) (w 0x4fc04240078012 0x44403f806502a2 0x84215400982c6 0x2c403983d9020a))) (q (q (w 0x1dc4095400f800e 0x1e40578161017e 0x4e05e8105003a 0x14bc18088210d59) (w 0x3c22683d3017a 0x19d400183d9020a 0x1aac34a86a50d4e 0x24142f04003800e)) (q (w 0x21c4012400f8dd2 0x1a9402e803d085a 0x3200ac6f3000e 0x188421885830012) (w 0x1e442d88410dc6 0x13243b380248013 0xb6c017800f07fa 0x19ac438800905b2)))) (q (q (q (w 0x1a9437986e9007a 0x54359853b06e6 0x92006c0070d56 0x3e003805d085a) (w 0x201426380b30011 0x22a422a81ff0eee 0x11e2004c53b0dc6 0xb8c15e847f0e7a)) (q (w 0x102420083bf004a 0x2416d802f07fa 0x14c335800f0d66 0xdc006815702b2) (w 0x1a5435286a70d5e 0x1aa400380030d56 0x15c05f80228007 0xe38080028013))) (q (q (w 0xff4355818f0009 0x19d403982e30106 0xec07d4005800e 0x3600386a9006e) (w 0x1400680330d65 0x15ec34a86a50d4e 0x1a9c299800309fa 0x1f40b984848007)) (q (w 0x16359805d003a 0x3611288c30d71 0x18c3bd808d0009 0x1c33a86ab0d52) (w 0x19844748410800b 0x53c30e870900ba 0x117445d83fd080e 0x1aa41d484290fb6))))) (q (q (q (q (w 0x16b2007c0070d56 0x14ec46183b103fe 0x1aa41d486b3029e 0x157a00ac0070d56) (w 0x17405780110af6 0x5cc0204011800e 0x1da400883fd09ae 0x1a4094801500ba)) (q (w 0x1dec2a3866b0146 0x140b0810500f2 0x1aa434a86ab015e 0x1600386750006) (w 0x1343d788330fcd 0x80c19588e9023a 0x53c202845900ba 0x1aa435583a907fa))) (q (q (w 0x75a008c0070ef6 0x135c3e18a5100c2 0x3c008845b113a 0x1aac354877b10ba) (w 0x1154018400f800e 0xa12008c43b080a 0x17043dd857d0bd6 0x7f402c8525073e)) (q (w 0x238c44e84d70f12 0x1401b800f0022 0xc35586950d52 0x1c40054003800e) (w 0x14cc0014005812a 0x1c35540038d4e 0x1a9c2958002801f 0x4603180a08007)))) (q (q (q (w 0x1acc008869b0005 0xd2c433802e8023 0x1b8c38c823305b2 0x5623880030872) (w 0x292008c00f0022 0x1aac3588015130a 0xc21c83c30022 0x6f40404011800e)) (q (w 0x2c09387c88033 0x6403680670856 0x2e35680070162 0x2c00cc5970005) (w 0x4403186750d5e 0x1ac401f80168017 0xa22005c0030016 0x20406081b905c2))) (q (q (w 0x3040df80f68023 0x1acc0628349000a 0x161e1809f0182 0xf0c22280c10141) (w 0x1436d86a10006 0x23ba002c0030016 0x8fc3ad401d8182 0x12bc029808100ee)) (q (w 0x1514001801d0d5a 0x1abc23b80070182 0xc00583c30d2a 0x1ac400285450af2) (w 0x1405b8132800b 0x2c14c86ac8017 0x6400285290006 0x2c27480048017)))))))) (q (q (q (q (q (q (w 0x2e04486b0800b 0xc45786a50006 0x2c400a80268033 0xff429d80d50cea) (w 0x1b8c110802f0802 0xc35584390e32 0x22a00ac0070032 0x27403b81990056)) (q (w 0xff400a86950152 0x1b8c38c8221005e 0x1421c86750162 0x5600380190006) (w 0xb8c3ac817d0755 0xfa41e0809911fa 0x1004204822100a6 0x184371871907fa))) (q (q (w 0xf0c00a81150d56 0x6400180050872 0xc1e187ed000e 0x1ab441184e8802b) (w 0xc00386ab0a52 0xb42002c015000a 0x1684302401586fa 0x14ec21c89c91126)) (q (w 0x5404d401d897a 0x12f421c86e30ea2 0x1400c8003001e 0x5400e800e802b) (w 0x5600c80050006 0x5429482910005 0x42001c00509fa 0x1aa2002c00911e6)))) (q (q (q (w 0x261c24140038006 0x242004ca3f08e2 0x4627d833b0286 0x5605b83590a71) (w 0x66001807b0d65 0x114435c82d90a21 0xd2c29d80490006 0x25c352401d88e2)) (q (w 0xa2011c0030043 0x89416d847f003a 0xc228800d05d6 0x235400c8023001e) (w 0x52a006c6af0d4e 0x1bc0f983310282 0x1d428b84f709ea 0x12bc3448391041a))) (q (q (w 0x1c0b882490726 0xf7c05880fc8033 0xf0c00187ed02d2 0x18c006801d8cea) (w 0x16c00c866a8047 0xb6c0178045008e 0x26435684af0dfa 0x114402984210366)) (q (w 0xc00083c30566 0x66078873f0a76 0xf0c3f686950016 0x9601180c1001a) (w 0x2e000800b0d49 0x1a5200cc0190019 0x2c3528019000a 0x8c0068001004a))))) (q (q (q (q (w 0x66029802c800b 0x32002c0050d61 0xa4c001400b8016 0x8e00683c30fda) (w 0x32402082070331 0x2643f2801e804b 0xc210805300be 0x3400780f10e7e)) (q (w 0x270c2908aa2803f 0x5dc0ff834b119e 0xc0008451003e 0x3c078873f0a76) (w 0x24007401f801a 0x7c34a4009801a 0x14c012814c803f 0x245604025800e))) (q (q (w 0x3c02f86bb0fca 0x2c01187ed003e 0x1ac4002800d0786 0x1407f8002800b) (w 0x6c12a86a48013 0x5429683dd0012 0x142ba800d0786 0x208c34a40098006)) (q (w 0x14006800f014e 0x1abc002852d0012 0x1acc0098674800b 0x15a41aa83f68013) (w 0x139400184510e6a 0x23c090400b800a 0x8e401081ad023e 0x482006c5d90bce)))) (q (q (q (w 0xc6c18f83ab018e 0x1a9c004800d0a12 0x161c2e087f309ca 0x141b4847104f6) (w 0x2c13f8003001e 0x9ec2e485e10c7a 0x20543f9836908e2 0x1a5400284e5001e)) (q (w 0x9dc46a400981f6 0x1a52004c6a70012 0x3c0028009107e 0x2638086a70f4a) (w 0x12f428384e50f49 0x1a9c0028009001e 0x72005c0170013 0x36004853500c6))) (q (q (w 0xc00084510021 0x12f429d81d51392 0x200c00280090016 0x12f43a880f10e7e) (w 0x1a54004800b000a 0x92006c00f001a 0xc00086a502ca 0x224c15e80090003)) (q (w 0x14005887507fa 0x62006c00d001e 0x1d4415e87ed0182 0xf0c002800f097a) (w 0x3400580090a6a 0x224c15e8000801b 0x34007887507fa 0x6002800b0012)))))) (q (q (q (w 0x2e00183dd00a1 0x1ac435280b705fd 0x2400188af0d66 0x4358400d8002) (w 0x3e44980048003 0x2302005c00b0001 0x8cc2e4809103f6 0x6c25e800f09ca)) (q (w 0x1400483c30d56 0x2c34a800d000e 0x1aac41f80a68017 0x1c00080050016) (w 0x1c7c359400b8d2a 0x2ac0048003115e 0x2302001c00b0002 0x224c15e806b02e6))) (q (w 0x1aac25e800b0002 0x1ab40038003000a 0x10a52 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h32 h36 h44 h52 h58 h59 h63 h64 h78 h96 h100 h122 h123 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u79 := (R (R (R Z3966 u15 15) u32 32) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1102 u150 150),Z2332,Z3608⟩,⟨Z332,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3936⟩,⟨(R u79 Z543 79),Z1765,Z2869,(R u79 Z543 79)⟩,⟨Z901,(R u36 Z2030 36),Z3319,Z901⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1144 21),(R u78 Z2368 78),Z3665⟩,⟨(R u1 Z408 1),(R Z1443 u96 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4062⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u36 Z1831 36),(R u57 Z2926 57),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z942,(R u57 Z2076 57),Z3420,Z942⟩⟩,⟨⟨(R u65 Z117 65),Z1218,(R Z2404 u15 15),Z3757⟩,⟨Z475,Z1518,Z2766,Z4129⟩,⟨(R u78 Z654 78),(R u37 Z1914 37),(R u63 (R u57 Z3117 57) 63),(R u78 Z654 78)⟩,⟨Z972,(R Z2169 u122 122),Z3488,Z972⟩⟩,⟨⟨Z162,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3824⟩,⟨(R u78 Z503 78),(R u79 Z1596 79),(R Z2804 u117 117),(R u78 Z503 78)⟩,⟨(R u79 (R u78 Z804 78) 79),(R Z1983 u167 167),(R u63 Z3225 63),(R u79 (R u78 Z804 78) 79)⟩,⟨Z1038,Z2265,Z3524,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1110 85),Z2343,Z3613⟩,⟨(R u79 Z346 79),(R Z1388 u89 89),Z2583,(R (R Z4019 u32 32) u96 96)⟩,⟨Z547,(R u36 Z1773 36),(R (R (R Z2884 u52 52) u64 64) u184 184),Z547⟩,⟨(R Z908 u17 17),Z2046,Z3325,(R Z908 u17 17)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1169 85),Z2372,Z3689⟩,⟨(R u1 Z420 1),(R u21 Z1449 21),(R Z2643 u113 113),(R (R Z4070 u32 32) u96 96)⟩,⟨Z611,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u123 (R u121 Z3027 121) 123),Z611⟩,⟨Z946,Z2117,Z3427,Z946⟩⟩,⟨⟨(R u36 Z148 36),Z1227,(R u79 Z2415 79),Z3773⟩,⟨(R Z484 u14 14),(R u78 Z1532 78),Z2771,Z4134⟩,⟨(R u78 Z719 78),(R u101 Z1938 101),Z3168,(R u78 Z719 78)⟩,⟨Z995,Z2188,Z3495,Z995⟩⟩,⟨⟨Z178,Z1326,Z2484,Z3868⟩,⟨Z515,(R u36 Z1725 36),Z2813,Z515⟩,⟨(R u79 Z810 79),(R u101 Z1997 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u79 Z810 79)⟩,⟨(R u21 Z1046 21),(R Z2274 u100 100),Z3547,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1129,(R Z2354 u14 14),Z3641⟩,⟨Z373,Z1428,(R (R Z2591 u113 113) u122 122),Z4039⟩,⟨(R u79 Z556 79),Z1785,Z2899,(R u79 Z556 79)⟩,⟨Z923,Z2053,Z3351,Z923⟩⟩,⟨⟨(R u1 Z90 1),Z1189,Z2382,Z3706⟩,⟨(R u65 Z437 65),(R u21 Z1458 21),Z2684,(R (R Z4076 u32 32) u96 96)⟩,⟨Z615,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u123 (R u121 Z3040 121) 123),Z615⟩,⟨Z956,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3445,Z956⟩⟩,⟨⟨(R u36 Z154 36),(R u57 Z1248 57),Z2435,Z3813⟩,⟨(R u78 Z492 78),Z1544,Z2790,Z4141⟩,⟨(R u79 Z772 79),(R u37 Z1960 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u79 Z772 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3501,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R (R Z1338 u89 89) u122 122),(R u57 Z2490 57),Z3923⟩,⟨Z522,Z1729,(R u63 Z2824 63),Z522⟩,⟨(R u78 Z818 78),Z2019,Z3302,(R u78 Z818 78)⟩,⟨(R u85 Z1062 85),(R u37 Z2284 37),Z3553,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1140 21),(R u78 Z2362 78),Z3649⟩,⟨Z401,Z1436,Z2606,Z4055⟩,⟨Z567,(R (R Z1814 u97 97) u100 100),Z2910,Z567⟩,⟨(R Z932 u81 81),(R Z2060 u100 100),Z3385,(R Z932 u81 81)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1203 u32 32),(R u63 Z2388 63),Z3749⟩,⟨Z463,(R u85 Z1475 85),(R Z2698 u100 100),Z4117⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1908 37),(R Z3104 u122 122),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z967,(R (R Z2164 u105 105) u122 122),Z3470,Z967⟩⟩,⟨⟨Z158,Z1288,Z2450,Z3820⟩,⟨(R u78 Z498 78),(R u63 Z1566 63),Z2796,Z4163⟩,⟨Z795,(R u37 Z1971 37),(R (R Z3206 u122 122) u125 125),Z795⟩,⟨Z1031,Z2253,Z3517,Z1031⟩⟩,⟨⟨(R u78 Z290 78),Z1352,Z2548,Z3930⟩,⟨(R Z534 u15 15),Z1755,Z2842,(R Z534 u15 15)⟩,⟨Z897,(R u36 Z2024 36),(R (R Z3313 u96 96) u127 127),Z897⟩,⟨(R u21 Z1080 21),(R Z2299 u173 173),Z3599,(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1103 85),Z2335,Z3610⟩,⟨(R u79 Z334 79),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3938⟩,⟨(R u79 Z544 79),(R u36 Z1770 36),Z2875,(R u79 Z544 79)⟩,⟨Z903,Z2031,Z3321,Z903⟩⟩,⟨⟨(R u65 Z67 65),(R Z1154 u151 151),Z2369,Z3666⟩,⟨(R u1 Z414 1),(R Z1445 u96 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4063⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u57 Z2927 57),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z943,(R u57 Z2080 57),Z3422,Z943⟩⟩,⟨⟨(R u65 Z118 65),Z1220,Z2409,Z3765⟩,⟨Z479,(R (R Z1521 u14 14) u32 32),Z2767,Z4130⟩,⟨(R u79 Z656 79),(R u101 Z1934 101),(R u63 (R u57 Z3118 57) 63),(R u79 Z656 79)⟩,⟨Z989,Z2170,Z3489,Z989⟩⟩,⟨⟨Z172,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2480,Z3825⟩,⟨(R u78 Z504 78),Z1712,Z2806,(R u78 Z504 78)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1985 101),(R u63 Z3227 63),(R u79 (R u78 Z805 78) 79)⟩,⟨Z1040,Z2268,Z3525,Z1040⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1111 85),Z2346,Z3632⟩,⟨(R Z349 u69 69),Z1422,Z2586,Z4024⟩,⟨(R u79 Z550 79),(R u36 Z1774 36),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u79 Z550 79)⟩,⟨Z920,Z2047,Z3326,Z920⟩⟩,⟨⟨(R u65 Z71 65),Z1180,(R u78 Z2373 78),Z3690⟩,⟨(R u1 Z421 1),(R u21 Z1452 21),Z2674,(R (R Z4071 u32 32) u96 96)⟩,⟨Z612,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u123 (R u121 Z3028 121) 123),Z612⟩,⟨Z953,Z2124,Z3428,Z953⟩⟩,⟨⟨Z149,(R u57 Z1239 57),(R u79 Z2417 79),Z3774⟩,⟨(R u78 Z486 78),Z1533,(R Z2776 u53 53),Z4137⟩,⟨(R u78 Z720 78),(R u101 Z1941 101),Z3178,(R u78 Z720 78)⟩,⟨Z1001,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3496,Z1001⟩⟩,⟨⟨Z179,Z1328,Z2485,(R (R Z3903 u32 32) u96 96)⟩,⟨Z516,(R u36 Z1726 36),(R u63 Z2814 63),Z516⟩,⟨(R u79 Z812 79),Z2011,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u79 Z812 79)⟩,⟨(R u21 Z1050 21),(R Z2275 u100 100),Z3548,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1130 21),Z2356,Z3642⟩,⟨(R Z375 u136 136),Z1430,(R (R Z2592 u113 113) u122 122),Z4041⟩,⟨(R u79 Z557 79),(R Z1791 u33 33),Z2901,(R u79 Z557 79)⟩,⟨Z924,Z2057,Z3372,Z924⟩⟩,⟨⟨(R u1 Z91 1),Z1194,Z2383,Z3742⟩,⟨(R (R Z455 u89 89) u105 105),(R u21 Z1461 21),Z2686,(R (R Z4077 u32 32) u96 96)⟩,⟨Z616,Z1905,(R u123 (R u121 Z3041 121) 123),Z616⟩,⟨(R Z957 u17 17),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3446,(R Z957 u17 17)⟩⟩,⟨⟨Z155,(R u57 Z1251 57),Z2437,Z3816⟩,⟨Z495,(R u78 Z1545 78),Z2792,Z4146⟩,⟨(R u79 Z773 79),(R u37 Z1961 37),(R (R Z3183 u58 58) u190 190),(R u79 Z773 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z2218 u105 105),Z3503,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z1339 u89 89) u122 122),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3924⟩,⟨Z528,Z1730,(R Z2829 u53 53),Z528⟩,⟨Z883,Z2020,Z3304,Z883⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z2285 37),Z3559,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1141 21),(R u78 Z2365 78),Z3651⟩,⟨Z403,Z1440,Z2607,Z4056⟩,⟨Z570,(R u36 Z1819 36),(R u57 Z2923 57),Z570⟩,⟨(R Z934 u81 81),(R u57 Z2067 57),Z3412,(R Z934 u81 81)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1206 u32 32),(R u63 Z2390 63),Z3752⟩,⟨Z469,(R (R Z1496 u89 89) u125 125),Z2753,Z4121⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1910 37),(R u63 (R u57 Z3106 57) 63),(R u79 (R u78 Z645 78) 79)⟩,⟨Z968,(R (R Z2166 u105 105) u122 122),Z3471,Z968⟩⟩,⟨⟨(R u36 Z159 36),Z1294,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3821⟩,⟨Z499,(R u63 Z1571 63),Z2797,Z4165⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u37 Z1972 37),(R (R Z3207 u122 122) u125 125),(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨Z1033,Z2256,Z3519,Z1033⟩⟩,⟨⟨(R Z296 u69 69),Z1353,Z2551,Z3931⟩,⟨(R Z538 u15 15),Z1758,(R (R Z2858 u117 117) u127 127),(R Z538 u15 15)⟩,⟨Z898,Z2025,(R (R Z3315 u96 96) u127 127),Z898⟩,⟨(R u21 Z1081 21),(R (R Z2325 u105 105) u125 125),Z3601,(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1107 85),Z2340,Z3611⟩,⟨(R u79 Z335 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4017⟩,⟨(R u79 Z545 79),(R u36 Z1771 36),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u79 Z545 79)⟩,⟨(R Z904 u17 17),Z2035,Z3322,(R Z904 u17 17)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1157 85),(R u78 Z2370 78),Z3668⟩,⟨(R u1 Z415 1),(R Z1446 u96 96),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z4068 u32 32) u96 96)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u57 Z2928 57),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z944,(R u57 Z2083 57),Z3424,Z944⟩⟩,⟨⟨(R u65 Z127 65),Z1221,(R u79 Z2412 79),Z3767⟩,⟨(R Z480 u14 14),(R (R Z1523 u14 14) u32 32),Z2768,Z4131⟩,⟨(R u78 Z709 78),(R u101 Z1936 101),Z3158,(R u78 Z709 78)⟩,⟨Z990,Z2183,Z3491,Z990⟩⟩,⟨⟨Z173,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2482,Z3854⟩,⟨Z505,(R u36 Z1723 36),(R u63 Z2811 63),Z505⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1986 101),(R u63 Z3231 63),(R u79 (R u78 Z807 78) 79)⟩,⟨Z1041,(R Z2270 u100 100),Z3545,Z1041⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1112 85),(R Z2351 u14 14),Z3635⟩,⟨Z353,Z1423,(R (R Z2588 u113 113) u122 122),Z4025⟩,⟨(R u79 Z551 79),(R u36 Z1775 36),Z2887,(R u79 Z551 79)⟩,⟨Z921,Z2051,Z3327,Z921⟩⟩,⟨⟨Z87,Z1182,(R u78 Z2374 78),Z3697⟩,⟨(R Z429 u137 137),(R u21 Z1455 21),Z2677,(R (R Z4072 u32 32) u96 96)⟩,⟨Z613,(R u37 Z1875 37),(R u123 (R u121 Z3029 121) 123),Z613⟩,⟨Z954,Z2126,Z3430,Z954⟩⟩,⟨⟨(R u36 Z150 36),(R u57 Z1242 57),(R u79 Z2421 79),Z3810⟩,⟨Z488,(R u78 Z1536 78),(R Z2777 u53 53),Z4138⟩,⟨(R u78 Z723 78),Z1958,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u78 Z723 78)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3498,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z181,(R (R Z1336 u89 89) u122 122),Z2486,Z3911⟩,⟨Z520,(R u36 Z1727 36),(R u63 Z2815 63),Z520⟩,⟨(R u78 Z814 78),(R u36 Z2016 36),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u78 Z814 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z2278 37),Z3550,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u21 Z1131 21),Z2358,Z3644⟩,⟨(R Z377 u136 136),Z1434,(R Z2593 u122 122),(R (R Z4050 u32 32) u96 96)⟩,⟨Z565,Z1809,Z2907,Z565⟩,⟨Z929,(R Z2058 u100 100),Z3376,Z929⟩⟩,⟨⟨(R u1 Z92 1),Z1195,(R u63 Z2385 63),Z3746⟩,⟨Z459,(R u21 Z1464 21),Z2688,Z4114⟩,⟨Z617,(R u37 Z1906 37),Z3052,Z617⟩,⟨(R Z959 u17 17),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3449,(R Z959 u17 17)⟩⟩,⟨⟨(R u36 Z156 36),(R u57 Z1254 57),Z2439,Z3817⟩,⟨(R u78 Z496 78),(R u78 Z1546 78),Z2793,Z4150⟩,⟨(R u79 Z775 79),(R u37 Z1969 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u79 Z775 79)⟩,⟨Z1026,Z2250,Z3505,Z1026⟩⟩,⟨⟨(R u78 Z287 78),(R Z1340 u122 122),Z2541,(R (R Z3925 u32 32) u96 96)⟩,⟨Z532,Z1732,Z2838,Z532⟩,⟨Z894,(R u36 Z2022 36),Z3307,Z894⟩,⟨(R u21 Z1077 21),(R u37 Z2287 37),Z3560,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1142 21),Z2366,Z3661⟩,⟨Z404,(R Z1441 u96 96),Z2610,Z4057⟩,⟨Z576,(R u36 Z1822 36),(R u57 Z2924 57),Z576⟩,⟨Z936,(R u57 Z2070 57),Z3415,Z936⟩⟩,⟨⟨(R u1 Z104 1),Z1214,(R u63 Z2394 63),Z3755⟩,⟨Z473,Z1500,Z2764,Z4124⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1911 37),(R u57 Z3111 57),(R u79 (R u78 Z647 78) 79)⟩,⟨Z969,(R (R Z2167 u105 105) u122 122),Z3473,Z969⟩⟩,⟨⟨(R u36 Z160 36),Z1296,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3822⟩,⟨Z501,(R (R Z1574 u15 15) u32 32),(R Z2802 u117 117),Z501⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),(R u37 Z1973 37),(R (R Z3209 u122 122) u125 125),(R (R (R Z800 u14 14) u15 15) u32 32)⟩,⟨Z1035,Z2261,Z3521,Z1035⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1355,Z2560,Z3932⟩,⟨(R u79 Z539 79),(R (R Z1760 u97 97) u100 100),Z2859,(R u79 Z539 79)⟩,⟨Z899,(R u36 Z2028 36),Z3317,Z899⟩,⟨(R u21 Z1083 21),Z2329,Z3603,(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1108 85),Z2341,Z3612⟩,⟨(R u79 Z344 79),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2579,Z4018⟩,⟨Z546,(R u36 Z1772 36),(R (R (R Z2881 u52 52) u64 64) u184 184),Z546⟩,⟨(R Z906 u17 17),Z2045,Z3323,(R Z906 u17 17)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1167 85),(R u78 Z2371 78),Z3670⟩,⟨(R u1 Z417 1),Z1447,(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z4069 u32 32) u96 96)⟩,⟨Z600,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z600⟩,⟨Z945,(R Z2086 u33 33),Z3425,Z945⟩⟩,⟨⟨Z141,Z1224,Z2413,Z3769⟩,⟨(R Z481 u14 14),(R (R Z1524 u14 14) u32 32),Z2770,Z4133⟩,⟨(R u78 Z718 78),(R u101 Z1937 101),Z3166,(R u78 Z718 78)⟩,⟨Z992,Z2185,Z3493,Z992⟩⟩,⟨⟨Z175,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2483,Z3866⟩,⟨Z512,(R u36 Z1724 36),Z2812,Z512⟩,⟨(R u79 Z808 79),(R u101 Z1988 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u79 Z808 79)⟩,⟨(R u21 Z1044 21),(R Z2273 u100 100),Z3546,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1128,(R Z2353 u14 14),Z3639⟩,⟨Z370,Z1424,(R (R Z2589 u113 113) u122 122),(R (R Z4035 u32 32) u96 96)⟩,⟨(R u79 Z555 79),Z1782,Z2888,(R u79 Z555 79)⟩,⟨Z922,Z2052,Z3328,Z922⟩⟩,⟨⟨Z88,Z1188,(R u78 Z2375 78),Z3703⟩,⟨(R u65 Z434 65),(R u21 Z1456 21),Z2680,(R (R Z4075 u32 32) u96 96)⟩,⟨Z614,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u123 (R u121 Z3039 121) 123),Z614⟩,⟨Z955,Z2135,Z3441,Z955⟩⟩,⟨⟨(R u36 Z151 36),(R u57 Z1245 57),(R u79 Z2426 79),Z3811⟩,⟨(R u78 Z491 78),(R u78 Z1543 78),(R Z2778 u53 53),Z4139⟩,⟨(R u79 Z771 79),(R u37 Z1959 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u79 Z771 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3500,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z184,(R (R Z1337 u89 89) u122 122),Z2487,Z3916⟩,⟨Z521,(R u36 Z1728 36),(R u63 Z2823 63),Z521⟩,⟨(R u78 Z816 78),(R u36 Z2017 36),Z3301,(R u78 Z816 78)⟩,⟨(R u85 Z1060 85),(R u37 Z2281 37),Z3551,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1133 21),Z2361,Z3645⟩,⟨Z400,Z1435,Z2594,Z4054⟩,⟨Z566,(R (R Z1813 u97 97) u100 100),Z2908,Z566⟩,⟨(R Z930 u81 81),(R Z2059 u100 100),Z3384,(R Z930 u81 81)⟩⟩,⟨⟨(R u1 Z99 1),Z1201,Z2387,Z3747⟩,⟨Z462,(R Z1470 u157 157),Z2691,Z4115⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1907 37),(R u123 Z3088 123),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R Z962 u17 17),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3469,(R Z962 u17 17)⟩⟩,⟨⟨(R u36 Z157 36),(R Z1256 u17 17),Z2444,Z3818⟩,⟨(R u78 Z497 78),Z1553,Z2794,Z4162⟩,⟨Z777,(R u37 Z1970 37),(R (R Z3205 u122 122) u125 125),Z777⟩,⟨Z1029,Z2252,Z3506,Z1029⟩⟩,⟨⟨(R u78 Z288 78),Z1341,Z2547,Z3929⟩,⟨(R Z533 u15 15),(R Z1737 u33 33),Z2839,(R Z533 u15 15)⟩,⟨Z896,(R u36 Z2023 36),(R (R Z3312 u96 96) u127 127),Z896⟩,⟨(R u21 Z1078 21),(R u37 Z2290 37),Z3598,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1143 21),Z2367,Z3663⟩,⟨Z405,(R Z1442 u96 96),Z2613,Z4058⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u36 Z1825 36),(R u57 Z2925 57),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z941,(R u57 Z2074 57),Z3417,Z941⟩⟩,⟨⟨(R u65 Z116 65),Z1215,(R u63 Z2399 63),Z3756⟩,⟨Z474,Z1507,Z2765,Z4126⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1913 37),(R u57 Z3112 57),(R u79 (R u78 Z648 78) 79)⟩,⟨Z970,(R (R Z2168 u105 105) u122 122),Z3475,Z970⟩⟩,⟨⟨(R u36 Z161 36),Z1305,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3823⟩,⟨(R u78 Z502 78),(R u79 Z1591 79),(R Z2803 u117 117),(R u78 Z502 78)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u37 Z1974 37),(R Z3210 u122 122),(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨Z1037,Z2262,Z3522,Z1037⟩⟩,⟨⟨(R u79 Z331 79),Z1358,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3933⟩,⟨Z541,(R (R Z1761 u97 97) u100 100),Z2863,Z541⟩,⟨Z900,(R u36 Z2029 36),Z3318,Z900⟩,⟨(R u21 Z1085 21),Z2330,Z3604,(R u21 Z1085 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
