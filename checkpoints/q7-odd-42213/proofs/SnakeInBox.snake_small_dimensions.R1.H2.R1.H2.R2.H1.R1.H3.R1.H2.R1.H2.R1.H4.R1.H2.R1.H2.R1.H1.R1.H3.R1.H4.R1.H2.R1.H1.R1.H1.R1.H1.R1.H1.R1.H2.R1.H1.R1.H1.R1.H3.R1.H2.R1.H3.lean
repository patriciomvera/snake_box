import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2675781 : Store4 := (node (node (node (node (node (lf 57349) (lf 12953460881) (lf 53332555767885) (lf 136349106503696)) (node (lf 7674638247921714299016) (lf 12685058221) (lf 131407143297191) (lf 7674638247921714299016)) (node (lf 6510092321) (lf 118211393167559) (lf 1859763) (lf 6510092321)) (node (lf 792726454291169416) (lf 53331750363153) (lf 3277083) (lf 792726454291169416))) (node (node (lf 13221568645) (lf 32988906012708) (lf 6510338127) (lf 116559507521576)) (node (lf 5704425491) (lf 35738356260913) (lf 15638241449) (lf 5704425491)) (node (lf 10773132750418941878276) (lf 43985364631620) (lf 2056315) (lf 10773132750418941878276)) (node (lf 3020201997) (lf 5704933395) (lf 3326251) (lf 3020201997))) (node (node (lf 10134610055) (lf 30239925518358) (lf 1153045214564941984) (lf 117659958689846)) (node (lf 47832446984199) (lf 46734412161093) (lf 1957999) (lf 47832446984199)) (node (lf 25841275035655) (lf 14631420108) (lf 8188182622) (lf 25841275035655)) (node (lf 7449468967) (lf 117112149942421) (lf 3195211) (lf 7449468967))) (node (node (lf 9731907717) (lf 12819325083) (lf 128108474179749) (lf 126457259802696)) (node (lf 10738647176) (lf 117111747289221) (lf 1153051262549885104) (lf 10738647176)) (node (lf 100617059360903) (lf 7449747535) (lf 3227907) (lf 100617059360903)) (node (lf 35737416605713) (lf 1108003719927611542) (lf 3342701) (lf 35737416605713)))) (node (node (node (lf 1106053) (lf 3557187603) (lf 15101305051) (lf 1572928)) (node (lf 3422740499) (lf 4362592315) (lf 9076843046387410583718) (lf 3422740499)) (node (lf 15100813457) (lf 118210990497927) (lf 16712130775) (lf 15100813457)) (node (lf 1044931881915957384) (lf 15101206735) (lf 3227941) (lf 1044931881915957384))) (node (node (lf 13221666949) (lf 103915996995733) (lf 123710025195735) (lf 126455112319016)) (node (lf 5704687637) (lf 35738289045536) (lf 15638012073) (lf 5704687637)) (node (lf 125905692598437) (lf 1044949476249747652) (lf 2056379) (lf 125905692598437)) (node (lf 11879686309) (lf 14698586323) (lf 3211583) (lf 11879686309))) (node (node (lf 13356032135) (lf 1107989974220161174) (lf 1859683) (lf 136351656640566)) (node (lf 14429642899) (lf 55530236715013) (lf 16040911055) (lf 14429642899)) (node (lf 56627600613383) (lf 7315497029) (lf 2105593) (lf 56627600613383)) (node (lf 12819226791) (lf 117112082825364) (lf 3342667) (lf 12819226791))) (node (node (lf 13490069641) (lf 35738222026805) (lf 1044961022799544484) (lf 125358553464916)) (node (lf 14631002258) (lf 1026932878649892996) (lf 811091) (lf 14631002258)) (node (lf 819750800968704134) (lf 14027448519) (lf 3318163) (lf 819750800968704134)) (node (lf 97318524493969) (lf 8255152219) (lf 3309935) (lf 97318524493969)))) (node (node (node (lf 1409359877) (lf 12282405043) (lf 15101305037) (lf 1835104)) (node (lf 12013707411) (lf 4228341815) (lf 128108608659657) (lf 12013707411)) (node (lf 1351717) (lf 127007486173319) (lf 16577650871) (lf 1351717)) (node (lf 1433773) (lf 15101206733) (lf 3211559) (lf 1433773))) (node (node (lf 4764803079) (lf 846776247694688404) (lf 1843297) (lf 109963242962996)) (node (lf 117110136283283) (lf 141300197744801) (lf 1941733) (lf 117110136283283)) (node (lf 125906229502117) (lf 1044949476249747592) (lf 15906611389) (lf 125906229502117)) (node (lf 12684992653) (lf 14698569875) (lf 3293509) (lf 12684992653))) (node (node (lf 22541129293829) (lf 4228358203) (lf 15436906723) (lf 123158187999296)) (node (lf 118209782145171) (lf 11953868503918762827780) (lf 131407076245678) (lf 118209782145171)) (node (lf 10847144907794660253702) (lf 14832771277) (lf 2105537) (lf 10847144907794660253702)) (node (lf 16040583343) (lf 52232641372183) (lf 3211615) (lf 16040583343))) (node (node (lf 112161729912964) (lf 4362575925) (lf 61029808365639) (lf 125358687682646)) (node (lf 6241394709) (lf 56630151028807) (lf 2056439) (lf 6241394709)) (node (lf 1384489) (lf 16040714439) (lf 3326217) (lf 1384489)) (node (lf 11879702673) (lf 14832853147) (lf 3219847) (lf 11879702673)))) (node (node (node (lf 4630683653) (lf 12282388627) (lf 53332690034775) (lf 98967321215016)) (node (lf 14161207443) (lf 106115691372719) (lf 15638257833) (lf 14161207443)) (node (lf 55528894308389) (lf 1035945575865442438) (lf 140754200477928) (lf 55528894308389)) (node (lf 3288703013) (lf 8265082710607389065360) (lf 3162411) (lf 3288703013))) (node (node (lf 9597689991) (lf 30239992635415) (lf 53332622934048) (lf 136351522422836)) (node (lf 117110136283269) (lf 9445602264933595480224) (lf 1941677) (lf 117110136283269)) (node (lf 1026919682362613892) (lf 181425459019852) (lf 137454792966332) (lf 1026919682362613892)) (node (lf 3288719399) (lf 50583239802948) (lf 3227975) (lf 3288719399))) (node (node (lf 110510650499207) (lf 12819341499) (lf 55531914428452) (lf 116561655005256)) (node (lf 10805764233) (lf 125908377215173) (lf 1153052362330144944) (lf 10805764233)) (node (lf 127005338443943) (lf 14832738445) (lf 17248821441) (lf 127005338443943)) (node (lf 35737416622121) (lf 51682885550102) (lf 3309923) (lf 35737416622121))) (node (node (lf 113259362508934) (lf 12953559227) (lf 60480052543526) (lf 136354475212896)) (node (lf 414364153214615564) (lf 56630687948871) (lf 2056419) (lf 414364153214615564)) (node (lf 22542538801160) (lf 8781650092566125265038) (lf 3227927) (lf 22542538801160)) (node (lf 12953460909) (lf 1810525) (lf 105562780467216) (lf 12953460909))))) (node (node (node (node (lf 155653) (lf 1466419) (lf 6510321749) (lf 1376296)) (node (lf 7674638256168252850316) (lf 864795044787683500) (lf 9076870068535266394310) (lf 7674638256168252850316)) (node (lf 53330676293649) (lf 127007486189767) (lf 1728691) (lf 53330676293649)) (node (lf 1044931881915957412) (lf 12396576851988690042896) (lf 3211553) (lf 1044931881915957412))) (node (node (lf 10000375941) (lf 32988906012692) (lf 6376087639) (lf 117659019165736)) (node (lf 46732801122323) (lf 35738356162593) (lf 128108474212521) (lf 46732801122323)) (node (lf 10773348923201055662084) (lf 40136872591368) (lf 1007707) (lf 10773348923201055662084)) (node (lf 7315234853) (lf 6107619411) (lf 3178801) (lf 7315234853))) (node (node (lf 11208351879) (lf 34088551759894) (lf 9445746397716005126304) (lf 123157516910646)) (node (lf 1252030384766599174) (lf 55530505183301) (lf 7449927759) (lf 1252030384766599174)) (node (lf 56628003282983) (lf 5436448837) (lf 8188182590) (lf 56628003282983)) (node (lf 7449600047) (lf 121510330671253) (lf 3244363) (lf 7449600047))) (node (node (lf 11342520453) (lf 16845889723) (lf 130307497435301) (lf 136352864600136)) (node (lf 10738630792) (lf 125907840311429) (lf 1007715) (lf 10738630792)) (node (lf 127005875364007) (lf 6375989319) (lf 3252619) (lf 127005875364007)) (node (lf 35737416572945) (lf 1108007568553853078) (lf 3211631) (lf 35737416572945)))) (node (node (node (lf 1204357) (lf 3959873587) (lf 14832853205) (lf 1638472)) (node (lf 3025491222364862709779) (lf 35738356211759) (lf 9076870068535266164902) (lf 3025491222364862709779)) (node (lf 15101075617) (lf 127007083520135) (lf 16712130743) (lf 15101075617)) (node (lf 1044931881915941000) (lf 14027448465) (lf 3309861) (lf 1044931881915941000))) (node (node (lf 13221798021) (lf 103366241173668) (lf 123710025162959) (lf 136350717116456)) (node (lf 46732801122309) (lf 35738154827808) (lf 9150634525732254580904) (lf 46732801122309)) (node (lf 99517145063557) (lf 936859236700815496) (lf 16846119099) (lf 99517145063557)) (node (lf 15906250925) (lf 14295916691) (lf 3350935) (lf 15906250925))) (node (node (lf 7305658333200028598407) (lf 1107986125593821334) (lf 6913040483) (lf 109964048269376)) (node (lf 12282159239) (lf 55531042086981) (lf 16040911023) (lf 12282159239)) (node (lf 56628540203047) (lf 5167947789) (lf 17249018081) (lf 56628540203047)) (node (lf 11745419407) (lf 990909030104334484) (lf 3178833) (lf 11745419407))) (node (node (lf 13490266249) (lf 4362575931) (lf 1062975421309026468) (lf 126458065109076)) (node (lf 14631256219) (lf 1026937276964839556) (lf 811059) (lf 14631256219)) (node (lf 1035927981531660455) (lf 14966989007) (lf 3326211) (lf 1035927981531660455)) (node (lf 11879702697) (lf 6376087635) (lf 3342703) (lf 11879702697)))) (node (node (node (lf 2483101701) (lf 12550840499) (lf 14832804045) (lf 1867876)) (node (lf 14161191059) (lf 4228309039) (lf 128108608659625) (lf 14161191059)) (node (lf 29140078370853) (lf 127008023044231) (lf 1117028512710705334) (lf 29140078370853)) (node (lf 1532077) (lf 15101206729) (lf 3227943) (lf 1532077))) (node (node (lf 2617434119) (lf 103366241058964) (lf 53332690051153) (lf 123157382692916)) (node (lf 12147925125) (lf 141300197728417) (lf 15906676941) (lf 12147925125)) (node (lf 125906229436549) (lf 1044949476249731208) (lf 140754267504860) (lf 125906229436549)) (node (lf 15906349229) (lf 1744981) (lf 3342661) (lf 15906349229))) (node (node (lf 9740205138888510980100) (lf 4094124083) (lf 1876069) (lf 125357211287616)) (node (lf 118209782145159) (lf 11953940561512800755716) (lf 15906709681) (lf 118209782145159)) (node (lf 10847144912193109417990) (lf 14832738501) (lf 17248821441) (lf 10847144912193109417990)) (node (lf 16040452239) (lf 51682885648454) (lf 3318163) (lf 16040452239))) (node (node (lf 1216014783430647814) (lf 4362575917) (lf 56631493189671) (lf 126458199326806)) (node (lf 6241624097) (lf 56630687899719) (lf 2023651) (lf 6241624097)) (node (lf 22542605918217) (lf 16040845519) (lf 3211535) (lf 22542605918217)) (node (lf 106114751766697) (lf 14967070931) (lf 1179664) (lf 106114751766697)))) (node (node (node (lf 4630814725) (lf 12550824083) (lf 6510338139) (lf 100066832859176)) (node (lf 7748434236364146507923) (lf 105565935583406) (lf 128108608430249) (lf 7748434236364146507923)) (node (lf 55528894341157) (lf 1646665) (lf 17181909238) (lf 55528894341157)) (node (lf 4094042157) (lf 1728595) (lf 3195179) (lf 4094042157))) (node (node (lf 10134560903) (lf 34638307581975) (lf 53332622835744) (lf 105565330604086)) (node (lf 954862087049461892) (lf 1153027620231053472) (lf 15906480301) (lf 954862087049461892)) (node (lf 1026919682631049348) (lf 1695949) (lf 140753327849660) (lf 1026919682631049348)) (node (lf 4228259887) (lf 50583239802900) (lf 3293511) (lf 4228259887))) (node (node (lf 11342520455) (lf 12685107379) (lf 59380406452260) (lf 117661166649416)) (node (lf 87970997764232) (lf 117111478853765) (lf 1071986469257216176) (lf 87970997764232)) (node (lf 100616656707719) (lf 1695823) (lf 3162371) (lf 100616656707719)) (node (lf 26941189333009) (lf 1108007568553951430) (lf 3342691) (lf 26941189333009))) (node (node (lf 113261375774854) (lf 12685107381) (lf 56631426072614) (lf 126459138850916)) (node (lf 1318945) (lf 56630687883271) (lf 2056403) (lf 1318945)) (node (lf 26391030841352) (lf 1712209) (lf 3277079) (lf 26391030841352)) (node (lf 11879686289) (lf 53332555817045) (lf 109960827043856) (lf 11879686289))))) (node (node (node (node (lf 155655) (lf 3691421747) (lf 6510321741) (lf 1474612)) (node (lf 7674638256168252833928) (lf 1564735) (lf 9076870068535266394278) (lf 7674638256168252833928)) (node (lf 1297089473536073744) (lf 113812943986823) (lf 1126035161941164210) (lf 1297089473536073744)) (node (lf 8560081976655523119240) (lf 12396644407632502292496) (lf 3178789) (lf 8560081976655523119240))) (node (node (lf 13221601413) (lf 29140413874196) (lf 6376054863) (lf 123156577386536)) (node (lf 3556941829) (lf 35738289143856) (lf 16712016073) (lf 3556941829)) (node (lf 10773348927599370608644) (lf 43985364631560) (lf 1007675) (lf 10773348927599370608644)) (node (lf 7315365933) (lf 5839151123) (lf 3227955) (lf 7315365933))) (node (node (lf 11208417415) (lf 855784546461073558) (lf 1153045214564843680) (lf 125356540198966)) (node (lf 1252047976952643590) (lf 55531042054213) (lf 7449927727) (lf 1252047976952643590)) (node (lf 30239321546759) (lf 6241787981) (lf 8188051518) (lf 30239321546759)) (node (lf 11879702695) (lf 120960574963908) (lf 3260747) (lf 11879702695))) (node (node (lf 13490004101) (lf 9224227824150620029082) (lf 1062977070778040516) (lf 117661971955796)) (node (lf 1270064576834265106) (lf 125908377182341) (lf 1007699) (lf 1270064576834265106)) (node (lf 127005338427527) (lf 7449731143) (lf 3260675) (lf 127005338427527)) (node (lf 11215908654132681342992) (lf 9076798001593970114710) (lf 3244399) (lf 11215908654132681342992)))) (node (node (node (lf 1204359) (lf 3691405331) (lf 123709890928845) (lf 1736788)) (node (lf 10134659219) (lf 4362592311) (lf 9076870067985174806694) (lf 10134659219)) (node (lf 123708011454609) (lf 127008023109831) (lf 16577781975) (lf 123708011454609)) (node (lf 385069) (lf 14027432137) (lf 3326245) (lf 385069))) (node (node (lf 1105927) (lf 103366241173652) (lf 123160269373646) (lf 100067638165556)) (node (lf 12147925139) (lf 106115691421857) (lf 1941613) (lf 12147925139)) (node (lf 125906229469349) (lf 8560226109437932765320) (lf 16846266557) (lf 125906229469349)) (node (lf 12684992677) (lf 14698602707) (lf 3178821) (lf 12684992677))) (node (node (lf 22541129293831) (lf 1107989974220062870) (lf 194620404039779) (lf 116561118134336)) (node (lf 14429642887) (lf 46734412128261) (lf 16040714415) (lf 14429642887)) (node (lf 56628540137479) (lf 7315628109) (lf 17249018049) (lf 56628540137479)) (node (lf 16040452263) (lf 120960574849172) (lf 3211601) (lf 16040452263))) (node (node (lf 7379454313395251101828) (lf 4094124085) (lf 1062977070777794724) (lf 136353669906516)) (node (lf 6241624091) (lf 1630279) (lf 679987) (lf 6241624091)) (node (lf 1035923583082487942) (lf 16040730831) (lf 3350935) (lf 1035923583082487942)) (node (lf 106114751783057) (lf 8255135771) (lf 3252619) (lf 106114751783057)))) (node (node (node (lf 4630585349) (lf 12148170899) (lf 1008927827197329612) (lf 1884262)) (node (lf 10403111059) (lf 11732417495893935570990) (lf 16712016103) (lf 10403111059)) (node (lf 55528357437477) (lf 963883583378350214) (lf 2039929) (lf 55528357437477)) (node (lf 1532079) (lf 14027399313) (lf 3309863) (lf 1532079))) (node (node (lf 4764917767) (lf 1499191) (lf 53332690051105) (lf 125356405981236)) (node (lf 14295408773) (lf 1153027620231151792) (lf 15906676909) (lf 14295408773)) (node (lf 810742502202318980) (lf 647245) (lf 140754267504828) (lf 810742502202318980)) (node (lf 8707709976289488437388) (lf 51132995624981) (lf 3162439) (lf 8707709976289488437388))) (node (node (lf 9731907719) (lf 4228341811) (lf 59380406698052) (lf 126456722931776)) (node (lf 963870385950048390) (lf 117111747322053) (lf 15906513073) (lf 963870385950048390)) (node (lf 100617059377319) (lf 15906480325) (lf 17249018081) (lf 100617059377319)) (node (lf 8781505959783715618958) (lf 51682885648406) (lf 3162467) (lf 8781505959783715618958))) (node (node (lf 113809185431687) (lf 4094074925) (lf 61029808136231) (lf 125359358771296)) (node (lf 6241624085) (lf 47833655336967) (lf 2023635) (lf 6241624085)) (node (lf 26940786663433) (lf 14966972559) (lf 3162391) (lf 26940786663433)) (node (lf 11879686313) (lf 14967070875) (lf 98965710602256) (lf 11879686313)))) (node (node (node (lf 10000343173) (lf 1482805) (lf 53332690001999) (lf 105564391079976)) (node (lf 1220629) (lf 105015844192430) (lf 16712016101) (lf 1220629)) (node (lf 55528357404677) (lf 44535120453701) (lf 16712122600) (lf 55528357404677)) (node (lf 7315267629) (lf 5839167571) (lf 3244331) (lf 7315267629))) (node (node (lf 11208302727) (lf 34088551858214) (lf 53332488618016) (lf 109963377180726)) (node (lf 1237015) (lf 1153027620096835744) (lf 15906676941) (lf 1237015)) (node (lf 1368103) (lf 1794253) (lf 8255168575) (lf 1368103)) (node (lf 7449485359) (lf 46734747664404) (lf 3342663) (lf 7449485359))) (node (node (lf 13490004103) (lf 12685107355) (lf 130307766132933) (lf 123158724870216)) (node (lf 10738647188) (lf 125907571875973) (lf 1153052362329948336) (lf 10738647188)) (node (lf 127005875314855) (lf 5436465223) (lf 3187075) (lf 127005875314855)) (node (lf 35737416605737) (lf 999917328870719638) (lf 3178861) (lf 35737416605737))) (node (node (lf 2951695233922430500872) (lf 12953559221) (lf 60480052314150) (lf 136354743648356)) (node (lf 4362346513) (lf 12027664488512367419398) (lf 2056371) (lf 4362346513)) (node (lf 26391030824968) (lf 53331750412361) (lf 3293463) (lf 26391030824968)) (node (lf 12953460905) (lf 6510321755) (lf 116557896908816) (lf 12953460905))))) (node (node (node (node (lf 141838207991812) (lf 3959857203) (lf 6241820749) (lf 1490998)) (node (lf 1543675923) (lf 35738356244535) (lf 8781695141208057757862) (lf 1543675923)) (node (lf 12953329809) (lf 127008023060679) (lf 16712130791) (lf 12953329809)) (node (lf 1044928033423917192) (lf 14027448521) (lf 3195173) (lf 1044928033423917192))) (node (node (lf 11074183301) (lf 32988905898004) (lf 12913153249393756520526) (lf 125355600674856)) (node (lf 5704425477) (lf 35738289143840) (lf 16712016041) (lf 5704425477)) (node (lf 99517413531813) (lf 114912455614661) (lf 2056411) (lf 99517413531813)) (node (lf 3984766962290204639244) (lf 14430150867) (lf 3309875) (lf 3984766962290204639244))) (node (node (lf 13355901063) (lf 1107989974220161190) (lf 1153045214430625952) (lf 126456051843126)) (node (lf 12282159251) (lf 46734143692805) (lf 1648378493358686254) (lf 12282159251)) (node (lf 56628540153895) (lf 6241755205) (lf 7382745150) (lf 56628540153895)) (node (lf 12819243183) (lf 120960574963860) (lf 3293515) (lf 12819243183))) (node (node (lf 11342585993) (lf 1548349) (lf 1062977070778040484) (lf 123159530176596)) (node (lf 12483518610) (lf 954875284611965060) (lf 1007667) (lf 12483518610)) (node (lf 127005875298439) (lf 7449862223) (lf 3293443) (lf 127005875298439)) (node (lf 106114751783081) (lf 6376104027) (lf 3285391) (lf 106114751783081)))) (node (node (node (lf 9798992004) (lf 11289668611578937106450) (lf 15101305045) (lf 1753174)) (node (lf 10403094675) (lf 4362592303) (lf 15638257893) (lf 10403094675)) (node (lf 123158188531856) (lf 118211393151111) (lf 16577781943) (lf 123158188531856)) (node (lf 163831125229612) (lf 114912724066449) (lf 3162407) (lf 163831125229612))) (node (node (lf 1543577607) (lf 99517749035156) (lf 122610177982670) (lf 105565196386356)) (node (lf 14295408787) (lf 106115691323553) (lf 200118431744044) (lf 14295408787)) (node (lf 125905424130181) (lf 1044945627757707400) (lf 17248788669) (lf 125905424130181)) (node (lf 15906218149) (lf 14430134419) (lf 3227973) (lf 15906218149))) (node (node (lf 40134925950983) (lf 9076653868811560468630) (lf 15504023779) (lf 117660629778496)) (node (lf 14429905047) (lf 55531042021381) (lf 131407143362735) (lf 14429905047)) (node (lf 10846928735012546469894) (lf 14027432133) (lf 2105569) (lf 10846928735012546469894)) (node (lf 12819226767) (lf 1761367) (lf 3342673) (lf 12819226767))) (node (node (lf 112159850864772) (lf 35738221977645) (lf 1892455) (lf 123159664394326)) (node (lf 4093911061) (lf 47834058006599) (lf 67076786634802) (lf 4093911061)) (node (lf 1035927981531652230) (lf 14966972615) (lf 3178761) (lf 1035927981531652230)) (node (lf 12953460911) (lf 14967087323) (lf 3187075) (lf 12953460911)))) (node (node (node (lf 2483200005) (lf 12550856883) (lf 1826911) (lf 2031736)) (node (lf 12013723795) (lf 106115691405495) (lf 15638257865) (lf 12013723795)) (node (lf 29139809902597) (lf 1035941177416278150) (lf 140754200477928) (lf 29139809902597)) (node (lf 12483674284) (lf 15101206673) (lf 3326247) (lf 12483674284))) (node (node (lf 4765048839) (lf 34638307680295) (lf 53332622934096) (lf 126455917625396)) (node (lf 14295670933) (lf 1153027620231151776) (lf 1941709) (lf 14295670933)) (node (lf 1026915284316102788) (lf 745551) (lf 140754267373756) (lf 1026915284316102788)) (node (lf 1433647) (lf 51132995510293) (lf 3211591) (lf 1433647))) (node (node (lf 92918464454791) (lf 8254873627) (lf 59380406698020) (lf 136352327729216)) (node (lf 10805764245) (lf 125907840344261) (lf 1153052362330144976) (lf 10805764245)) (node (lf 96218610196615) (lf 13758931085) (lf 17249018049) (lf 96218610196615)) (node (lf 1450033) (lf 47834259308566) (lf 3195235) (lf 1450033))) (node (node (lf 95667176464518) (lf 106115557187765) (lf 60480052543558) (lf 126458870415456)) (node (lf 270233571573268492) (lf 56629748359175) (lf 2023603) (lf 270233571573268492)) (node (lf 26391030841380) (lf 16040714383) (lf 3211543) (lf 26391030841380)) (node (lf 106114751766673) (lf 9224371956933029675162) (lf 100065222246416) (lf 106114751766673)))) (node (node (node (lf 11074084997) (lf 33538661720085) (lf 6510338135) (lf 109962437656616)) (node (lf 3556941843) (lf 1581121) (lf 15638241481) (lf 3556941843)) (node (lf 55528894275589) (lf 40136939708425) (lf 17181909224) (lf 55528894275589)) (node (lf 4094009381) (lf 6107603027) (lf 3309867) (lf 4094009381))) (node (node (lf 13355786375) (lf 34088551858198) (lf 1153045214564942032) (lf 116560447045686)) (node (lf 47832446984211) (lf 1613893) (lf 15906676909) (lf 47832446984211)) (node (lf 30239724216359) (lf 1794255) (lf 7449862207) (lf 30239724216359)) (node (lf 4228243495) (lf 50583239688212) (lf 3162443) (lf 4228243495))) (node (node (lf 110512261111943) (lf 16845873339) (lf 130307766132901) (lf 125357748158536)) (node (lf 10067542152) (lf 125908377247941) (lf 1153052362061512880) (lf 10067542152)) (node (lf 127004935774343) (lf 6376005711) (lf 3195139) (lf 127004935774343)) (node (lf 26941055115281) (lf 1108007568553951382) (lf 3244397) (lf 26941055115281))) (node (node (lf 2951695242168969052172) (lf 12953559213) (lf 131407143526567) (lf 136354877866086)) (node (lf 6509830161) (lf 12027736546106405347334) (lf 1859795) (lf 6509830161)) (node (lf 128104447402149) (lf 53331750395977) (lf 3326231) (lf 128104447402149)) (node (lf 11879653521) (lf 6241869909) (lf 125353990062096) (lf 11879653521))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x932340c2f307a5 0x922122c24509ee 0xe741ea424d8422 0x1a1627285448d07) (w 0x8f2343c2f307b1 0x48c0c78293027e 0x15742b185850b3a 0x1a26003855b0ac2)) (q (w 0x1a2e27b85010909 0xd0403880750101 0x12c401482e880eb 0x149c29983c5078e) (w 0x23c073468d8752 0x1a3e273823e811f 0x1a4629984fb078d 0xeea349c205047d))) (q (q (w 0x13d41f14695873a 0x10ac18083dd87ba 0x2e416d83c887c7 0x1a6625886348d2f) (w 0x147c2a6854b0ca1 0x1a7627885328d37 0x170234fc0b7078d 0x42c30846a18be2)) (q (w 0xf4a352c0e10d47 0x1a9432846a7873a 0x1aae08586088d53 0x12a354c0e10d52) (w 0x13a422c46ad8612 0x1ac625884648d5f 0x392359c3070911 0xf8212bc3ed04ae)))) (q (q (q (w 0x4411243ed860e 0x1ade27285408d6b 0xef216ac2d50789 0xa342a246b9873a) (w 0x1af6252851e8d77 0x31235fc4f70459 0x7cc0cb46c18aee 0x1b1610282248d87)) (q (w 0x111a363c1fd0579 0x139c2a046c98726 0x1476285851c8d97 0x1b3631c80b70cd9) (w 0x15f2367c4b10a75 0x13f429a45698ad2 0x167c2e985c68afb 0x146a368c18f0672))) (q (q (w 0x142c28d46d38a12 0x1b5e0fe82b48dab 0x14da36cc309001d 0x15b42d046db84fa) (w 0xe9c1e345a1831e 0x1b7e02481868dbb 0x1162370c15b0489 0x17b42bc46e389d6)) (q (w 0xcbc1a783308af3 0x15fe2b6857e8dcb 0x14ea373c1a9032d 0x42c31746e9896e) (w 0x7f40c546eb8c66 0x1bbe22584588ddb 0x1512378c4ad0a75 0x140c12546f38a46))))) (q (q (q (q (w 0x139c2a246f589ea 0x1be629383f68def 0x63a37dc4ed0779 0x57c0c4459f8b3e) (w 0xdc426846fd8936 0x1c061a983408dff 0x1114223836f07de 0x1c1626085468e07)) (q (w 0x7ce0f981270315 0x1c1e25c81f509c1 0x622384c68507a9 0x3540cb804503ce) (w 0x25e0f980970426 0x7ce06680c9001d 0x622385c5110495 0x89a386c4a903fa))) (q (q (w 0xa34153470f8232 0x1c4e10282228e23 0x17ca38ac06901b5 0xa3411e471783c6) (w 0x37a38dc2050e33 0x14ac282471d813a 0x1c7e20f83d28a57 0x1aea390c4ed0445)) (q (w 0x107c38c872389ce 0x1c9e2f685608e4b 0x65a394c0070b3a 0x170a395c27b0502) (w 0x1c9e19c80070e4e 0x882396c01b02f1 0x17b42e1472f840a 0x1cce108822e8e63)))) (q (q (q (w 0x119239ac4030879 0x81411e44bd897a 0x1ce608c84588e6f 0x11522b5c56d0ad5) (w 0x65a2b6c3b909d2 0x40421c473b835a 0x151239fc41f0e7b 0x4640bb47418a42)) (q (w 0x1d1610b81968e87 0x100c3a3c0a90775 0x1d2e08c845a8e93 0x1d3632982c50c95) (w 0x137c3a7c1d70555 0x1d4e16283b88ea3 0x15862b18561000d 0x158e0e481c50569))) (q (q (w 0x1d5611284ed0775 0x14aa3abc41f0c1d 0xb1431a4759875a 0xb1431e475b8c62) (w 0x1d14124475d8c8a 0x844115475f82c6 0x1ca6394818e8ec3 0xce22cec59d031d)) (q (w 0x6b411645c38b86 0x12fe25f84668ec7 0x10e2387c2710e1d 0x156c00347658806) (w 0x100c1dd455b8aba 0x1d9e05e83d88abb 0x10e23b4c21704c9 0x814120476b883e)))))) (q (q (q (q (q (w 0x1dbe07a84388edb 0x188a3b8c2e508d1 0x8642824773883e 0x100c39f47758756) (w 0x1de607d80dc8eef 0x17423bdc3a707bd 0x38a2e8c3390d42 0x2f41eb46a180d6)) (q (w 0x1dfe274871e8efb 0xa9a3c0c3a70791 0x13ac22b478381f6 0x1ea3c3c2250f0b) (w 0x117c11547898396 0x146c27884f70a6a 0x6a4115445f8a3e 0x6ae0d5853509fa))) (q (q (w 0xa6a3c5c5550a31 0xa723c6c1910326 0xebc1f0478f83a2 0x8aa3c8c51101a2) (w 0x1e4e0c98213026e 0x1e5602380490495 0x11ea3cbc4e908f5 0x1e6e17987998896)) (q (w 0x129424e864b0ca6 0x1e7e27184768f3b 0x11123d0c4ad0a69 0x12323d1c3890856) (w 0x2f412547a585da 0x7406e47a7827a 0x125428f47a981c2 0x1eb627e822c8f57)))) (q (q (q (w 0xef41fc809d0a6e 0x7e40cb47af8772 0xadc15e82970532 0x1ece3cb83d68f63) (w 0x11623dac297032d 0x12c429a47b7857e 0x1eee17983d68f73 0x84c373c1c70dcd)) (q (w 0x1ef615e822d0466 0x8aa3dfc0b70791 0x140411747c18a02 0x1f161d387be8f87) (w 0xf722b5c56b000d 0x74426e47c78852 0x92a3e4c1ef0576 0x96414d47cb82ce))) (q (q (w 0x1f3e099822e8f9b 0x92a3e8c1cd048d 0x1f4e108824d0392 0x1f562788529032e) (w 0x1f323ebc50f0499 0x8ba3e6c24d0fa6 0x2406a47638ec6 0xa1412240d58016)) (q (w 0x1f6e0e282448fb3 0x1f3610887cd0459 0xf243eec2d9026d 0x103c1e347df845e) (w 0x9fc13c81968fc3 0x1f9622784828fc7 0x1f6e14c87db0575 0x16ba3f3c0210791))))) (q (q (q (q (w 0x16be16983390e62 0x14cc398c4f908d5 0x9f43de82b68fd3 0x10e02187888f7b) (w 0x6aa37ec05f0df9 0x143c3af41ab8502 0x159e2b380068ebf 0x1a2afc55f000d)) (q (w 0x16640c740078aca 0x63e2cd818e8acb 0x83a2ccc5a5041d 0x16fc19c420f8b4e) (w 0x16962e083388b37 0xce22d3c5c50671 0x172419c45bf8b8e 0x17062ed844c8673))) (q (q (w 0x11322e2c5d70899 0x175422645c78bb2 0x15d62f78574889b 0x16d22c7c5ef0b1d) (w 0x17bc2b245b58bde 0x166e2f7859a8acb 0x161a226c5ef0899 0x17c42af45878be2)) (q (w 0x63e2f8818e8abf 0x17122d2c5f10b49 0x17b42c445c58be2 0x164e2f685928b13) (w 0x16622dcc5ed0b71 0x179c00345998bda 0x169e2f385a6800f 0x16ea2d8c5d30b61)))) (q (q (q (w 0x174c2b345bb8ba6 0x16fe2e985be8acf 0x165a2c6c5ab0b19 0x16ac2b845978b56) (w 0x16ae3af82448ae3 0x1d22e4c33d0d19 0x84404b40758012 0x174e08c8786812f)) (q (w 0x175606580c7001d 0x175e08c86e30441 0xf341d582db001d 0x1ca22ecc40f078e) (w 0x88c08b8209040e 0x51c3ce45db844e 0x141c28586550c76 0x17b63c282208bcf))) (q (q (w 0x5742f7c50f0911 0x1a3613882aa8be3 0x3a371c0a90779 0x1e16057875f816a) (w 0x1e1e1c984a90661 0x11640ce83490da1 0xbcc31b478988ae 0xbd42b0479d8c62)) (q (w 0x1fae1ea83d9074a 0x8443f6c12b045d 0x1a7c1d5800e8fdf 0x7b40fb87b48fe3) (w 0xaea0f6c2bd056e 0xfe421c41f78532 0x1fce15f83ca8f6b 0x84c3fac0270455))))))) (q (q (q (q (q (q (w 0x71c0cb87938f26 0x1ef415e82b70356 0x8cc08884588357 0xefc1dc809d09d2) (w 0x1bee37d82228fef 0x1fe60a181490e51 0x4da0d5c27d0355 0x8b401387fb835e)) (q (w 0x14dc27e87fd8456 0x1e4c11647ff8a76 0x13ec1f047938426 0x200e106823e9003) (w 0x10e2402c3fb0771 0xfee1fd88078836 0x14da404c3f90de1 0xff4403480b8a52))) (q (q (w 0x20360d48136900f 0xba2038c35700e1 0x51c23d480f8056 0x204e273823c9023) (w 0x150a40ac1450481 0x151a40bc1bb037a 0x12ba40cc1bb037a 0x67440dc59b0bba)) (q (w 0x6e44098816903b 0x15942d148138376 0x166c2e541e583ca 0xa4411e45658706) (w 0x143418383da8b47 0x207e0ce84ae8b97 0x16ca2d1c20b0b45 0xb4600c82d10ad6)))) (q (q (q (w 0x192a410c2110459 0x13ac23d48238702 0x6ec0dc8242904b 0x20a60dd823c904f) (w 0x8c2415c03508f5 0x112c22b482d84fa 0xd8c1b38476905f 0x20ce13e88209063)) (q (w 0x1152415c0331055 0xdf42e148358896 0x20e613e8760906f 0x116a41dc5510c75) (w 0x14da41ec347069a 0x178241fc23109fa 0x15122f0c81f0b42 0x120a40fc2890a4a))) (q (q (w 0x112c4154841860e 0x10ec1b085409087 0xac00748458842 0x21261d383ec908f) (w 0x116a425c5110499 0x1794263484d8222 0x21462928542909f 0x93a224c44908b1)) (q (w 0x131a429c0bd027a 0x7742cf45eb8bd6 0x58c242485583b2 0x1d8c3ef48578996) (w 0x1f7e34b82150162 0x144418480d307c1 0x216e294853890b3 0x172a391c723047d))))) (q (q (q (q (w 0xbb41ee45cb874e 0xcec216485d817a 0x2186183833090bf 0xf1c1e4835305d1) (w 0x219600580b110c7 0x14d2433c5290a69 0x21a60cb872b0972 0x1c061e387010791)) (q (w 0x21ae210841b0b7d 0x21b6210841b0b85 0x65a402c39f1009 0x10ea437c1f903de) (w 0x13fc24448718702 0xc041a0487387ca 0x21de1d3869690eb 0x1b9637282eb065d))) (q (q (w 0xcc2391c28d0e45 0xca202cc059072a 0xca243cc3310042 0x1fd4116487b85d6) (w 0x1e8613387a08feb 0x199243ec3af001d 0x1ff429a487f8806 0xba23fec4f109ee)) (q (w 0x20c421d488186aa 0x52e0a5823c9063 0x53412048838516 0xd841ae8476829b) (w 0x482418c831110b 0x15ec06148878346 0x155c28f4889800e 0x2f4122488b894a)))) (q (q (q (w 0xdbc18c488d827a 0x224602e800e911f 0x14ca3dec5530f79 0xa6c12448938a9e) (w 0x225e20783cc912b 0x7da44cc4b10a65 0x1ec413c87e310de 0x1f2e28787ca83ef)) (q (w 0xf84215803f062d 0xf406f489b87be 0x12b422a489d8496 0x228606783de913f) (w 0x7da0b0c1610489 0x153428d41f78aa2 0x22962a4851a9147 0x229e06786f507c1))) (q (q (w 0xf7c454c36f062d 0x4da456c3e11157 0x38a457c02b08c2 0x1f72458c0dd0076) (w 0x16b416947dd85b6 0x1d8c09b48b38ab6 0x22de1b282fe916b 0x119a45cc7970d01)) (q (w 0x119a45dc4b50262 0x7443e848bd889e 0x22fe1d383e08fa3 0x5b23eec7dd0799) (w 0x153436948c1808a 0x134e26982b49187 0x1162457c763115d 0xb641e248c5858a)))))) (q (q (q (q (q (w 0x1f763ee822e918f 0x5b2464c2970dcd 0x1d820b6c245038a 0x103c29d48c99192) (w 0x23361c984e09197 0xefa467c0d3117d 0xe4c22248d1858a 0xf9c1f583ba91a7)) (q (w 0x2356146823e87d7 0x235e1e28029078d 0x211a46cc44f062d 0x236e119822d042a) (w 0x10fa35cc0a90d71 0x40438848dd8726 0xe5c22148df84e2 0xc0c24148e18a9e))) (q (q (w 0x238e09682328607 0x88a472c37b0641 0x14341f048e78152 0x23ae03580de91d3) (w 0xf221f6c50d07d9 0x21e443d48ed85b2 0xf7c1b783e090f3 0x1cfe1fc873e90f7)) (q (w 0x814473c27111cd 0xf841b7842c91df 0xd4c1e448f187be 0x78c15448f3878e) (w 0x23de20683cc91eb 0x23e61ed804707bd 0x1e2a47dc30f07b9 0x12c4233478b8a12)))) (q (q (q (w 0x23fe02283e091fb 0x39a480c49d0a3d 0x51c392490384ba 0x241613882228e4b) (w 0x241e1fc80fb0871 0x242608585530881 0x23e2485c4fb0a6d 0x26a486c4f109f6)) (q (w 0x3240568215075e 0x219e2588866921f 0x23b247dc0cd11f5 0x10a437c48ed8756) (w 0x24462a986da8df3 0x122a489c28d0549 0x235248ac50d060e 0x129c28f48d5840a))) (q (q (w 0x24661d783ec922f 0x136248dc5490d79 0x5c4255491d899a 0x248608082a6923f) (w 0xf7402e836b0655 0x2dc36e4923819a 0x217e19e885e8dbb 0x105c492c3ad07bd)) (q (w 0x24a61c98332924f 0x382476c0af11d9 0x24b6065892b80ba 0x1b3a44ec0cb1139) (w 0x152428c492f8a9e 0x24c61f7842c8a33 0x92a499c40f0789 0x2dc117493582ba))))) (q (q (q (q (w 0xf401f88a6926f 0x14443bd48a78a22 0x24e605b88328ef7 0x8ba24ac4950a31) (w 0x54a28cc12d015a 0x4b4399493b8b26 0x2b4059800e8e67 0xf7c189887c927b)) (q (w 0x8aa43ec50d07ba 0x1b0a49fc12d0426 0x143c12346c383ce 0xdc401f83189283) (w 0xbaa18cc3290666 0xce21e1c0290786 0x21221a6c34d07ce 0xa4c36848498a1a))) (q (q (w 0xac09a49438522 0x11ec0e0814e928b 0x113c2f8494788ee 0x28c055856a9293) (w 0x10241d686f89297 0x82400d88888df3 0xedc1118227040a 0x253e06783dc929b)) (q (w 0xb524a4c4931291 0xdc1eb42d5881a 0x1c22206c0c10482 0x1f3a4a8c28d083e) (w 0x142c45149538166 0x2e605c87ec92ab 0x17923dbc7b70795 0x1adc1ea45e58b72)))) (q (q (q (w 0x1fb645380e08d6f 0x8ba4abc40f0db9 0x113c42049598a06 0x256e1aa82e69083) (w 0x1a821f2c0bd07c9 0x1f7a4aec10b016e 0x9dc49f47df8756 0x57c185848892bf)) (q (w 0x258e138822092c3 0xf2a4b2c2670de1 0x242c3f0496789f6 0xdac223490b881e) (w 0xd74272871e92d3 0xdec21d4845908a 0x245e2ab891692d7 0x2462404c2671011))) (q (q (w 0xdb426849198192 0xb9a1b6c4d909c2 0xe44270496d8056 0xe5c222496f896e) (w 0xe9c3f044458212 0x384158824492e3 0xf0e1a983c292e7 0x1722467c511119d)) (q (w 0x1d8c3ee45c98816 0x121c279848a8fbb 0x122e10a8518890f 0x1a0228cc3ab10c9) (w 0xa43724865883e 0x4643624975865e 0x25e6093883892ef 0x1d2a39cc44b0e71)))))))) (q (q (q (q (q (q (q (w 0x20262eb87531012 0x944043882b0e51 0x5dc11282210376 0x51c10287370482) (w 0x5dc0cd82208e53 0x1ad40a382050e52 0x112c0a38179040a 0x47c11246b58232)) (q (w 0x1ca61ce8752823f 0x193c25385e70c39 0x179e369869b0a36 0x1a6e39486d30c9d) (w 0x193434d84030bcd 0x192c24e86530a92 0x22bc49b45e7894a 0x146c27a84f70f7e))) (q (q (w 0x129c2f3869b816e 0xd4c4b645e78a92 0x15242f3851e86a7 0xac23082e88bcf) (w 0x2dc3df88f30da7 0x112c17984768e53 0x12e4140853a88ef 0x3400480ba8503)) (q (w 0x2fc10682408177 0x22be0cc81248f7f 0x22d605b88b5126d 0x2dc095827d0465) (w 0x25f63ab843892f7 0x2dc10a827d0459 0x1bf4377867692ff 0xf2439486c3057e)))) (q (q (q (w 0x140c10980970222 0x238c11682330cea 0x2dc02d80df019a 0x9f44bd897f001e) (w 0x1bf607d897c812f 0x22c434f83f9012e 0x3c02d80df019a 0x25ec11682150a06)) (q (w 0x17ca04bc27d016e 0x25a4220472981fe 0x8f401980c492d3 0x1241ee497b847e) (w 0xfc1ee4045808a 0x108c2a0403b8076 0x1a3c2a1497d8a46 0x25fe2de82fe8d1f))) (q (q (w 0x260621184250da1 0x260e21d83450871 0x2102284c5091149 0x78436848418922) (w 0x46431141e18aca 0x156c2b749858ce2 0x16742c9814e930f 0x26262128546829f)) (q (w 0x21524c5c41f0a8d 0x263615382ab050e 0xebc28880d107bd 0x14ec2938414931f) (w 0x46411249918a6a 0x265627e85329327 0x1ab24cbc10b088d 0xee06680450076))))) (q (q (q (q (w 0x140c27a80cf0491 0x1dee067877a808b 0xb141de821f08b5 0x109417783d29333) (w 0x6440ca82829337 0x267608d82208507 0x1c9a0dec1bd098d 0x143c49a499f8582)) (q (w 0x142e28588a4926b 0x229616d80b50799 0xc524d0c0bd01c1 0x16e417f49a3807e) (w 0x33c12549a58b86 0x8140a3823c934f 0x26ae1ce87469353 0x26b6070808d01c5))) (q (q (w 0x9224d7c0c10e4d 0x912460c2471182 0x1a5c45a49b1819e 0x25764ae80969367) (w 0x1d9a4bfc56b12fd 0x11923b3c24f05da 0xf524a2c467128a 0x2bc06f49b5817e)) (q (w 0x33c07049b78192 0x22d610888b49373 0x15841ff84070b85 0x26f60eb89129377) (w 0x24ca4dfc6f70479 0xe9c46b4933874e 0x87c1df49c1881e 0x270e1e88242843f)))) (q (q (q (w 0x115a090c0170241 0x1a024e2c19f034a 0x51c3a149c78d0a 0x272e03483309393) (w 0x273610382090ff1 0x20960a388250e31 0x22e2360c55f0d81 0x261c02948b985e6)) (q (w 0xbec06087b2930f 0x2f43ec86848f67 0x273e20b89be8fb3 0xa3441289c3137d) (w 0x12447f49c3828e 0x2746024831691ff 0x89a4e9c0b70459 0x46411049d58222))) (q (q (w 0x258e08c896293af 0xef24ecc05501c1 0x9c09a49db858a 0x11644438454826b) (w 0x10842618540910f 0x4540ee817c93bb 0x52417d879893bf 0x16740a285608293)) (q (w 0x2786200843c8f33 0x278e0a8818f0b21 0x279614782890b3d 0x279e11381130bb5) (w 0xce24f4c0f1054d 0xe5c26e49eb86ca 0x27be0f1868c93db 0x22e223cc4e308f1)))))) (q (q (q (q (q (w 0x3c438949f1828e 0x27ce394843a81e3 0x37a4fac0c10ac1 0x1c2bd49f7816a) (w 0x1c74111457b92f6 0x27e61fc873c8e3b 0x1aba4fdc28d1351 0x99c49046af858a)) (q (w 0x40e08188f493fb 0x23d647384ed0e91 0x5ea4ffc0ab0ac1 0x280617f8031006e) (w 0x280e155827313c9 0x281615480ef0549 0x83c12a82530549 0x95650182a8841f))) (q (q (w 0x279421281bd10a1 0x2152503c59d1407 0xb2c1dc4a039406 0x51c3df87269413) (w 0x5f40dc81529417 0xdc0bc4a0d82f2 0x9f42a987fe941f 0x5ec0c681529423)) (q (w 0x63650688af024a 0x9f415e85530c21 0x149423a85429427 0x22bc42a82a302f2) (w 0x14f415242a38b16 0x11cc09284ef033e 0xa8c0bd817d041e 0xd8c2b3897f0b16)))) (q (q (q (w 0x11c412984ee824b 0x27942928851054e 0x150a107c1dd10aa 0x162c0c64253851a) (w 0xa8e2af85670b22 0x51419c82c112fd 0x108c14689c30486 0x28561ce83d706c6)) (q (w 0x285e0bc88af02f5 0x286600a831f1165 0x207c50dc85504a9 0x287e23a8546943b) (w 0x280a510c2f90da1 0x46c1134a0383ba 0xfa44f54a2384de 0x159c4f285450a8e))) (q (q (w 0xa944ef89e493d7 0x287407e80f300a6 0xce42df857110aa 0x143c30a49df903e) (w 0x1b22512c2110492 0x28943034a278a9e 0xbe44c48285051a 0x2f430489df06ca)) (q (w 0xe741e98035068e 0x181416282cf0d06 0xe741de83bb07fe 0x59c056800e93bf) (w 0x2084287824b0fea 0x15443ff4a258422 0x289a514c45304fa 0x18cc3ad8a2b8dd6))))) (q (q (q (q (w 0x277c14f84531452 0xe741de83bb07f2 0xbfc23884ee8eb7 0x277e19b83e912fa) (w 0x28740c680fd00a5 0x15c44ef85af05f2 0x16c42c785b50b1a 0xb4c04485ad0b66)) (q (w 0xf4c01a83471166 0x16142c9818c8ae3 0x13822dac59b0b86 0x63250ec4b1093e) (w 0x16342cb856b017e 0xbbc18f82f30672 0x13bc11c8a169453 0x16142cb818c945b))) (q (q (w 0x13bc517c44d0b82 0x15c4044831f05e6 0xf4c01a86bb1112 0x22cc05f85709463) (w 0x28a41e98035068e 0xd41a38a3107d2 0xe74341860907a6 0x143c50f86548ae3)) (q (w 0x844122824b050a 0x1c142434a1f827a 0x51c32a84910e0b 0x192c50f863b0476) (w 0xbb405e862f0ca6 0x287e09e839d07a6 0x16640a989df1441 0x54e0c785910b3a)))) (q (q (q (w 0xa344e188b70a8d 0x77442a85bb02a6 0x5e40dc8a1f103e 0xb1c00a801b02fa) (w 0xd41a385710006 0x54e341839d07a6 0x28bc27783e90b69 0x28b22b8c2a30112)) (q (w 0x16662e0858b07d2 0xbfc27785bb0b8d 0x22ca19bc33707d2 0x286417981470e5a) (w 0xb1c17787268b6b 0xeec0a983bc8e5b 0x285a0a9c75b073a 0x16cc277858d08e6))) (q (q (w 0x16bc169808907d2 0x22de01a83471166 0x42c2ac827d0579 0x9f42a886ce93bf) (w 0x18c250fc9df0cea 0x75c50f86331456 0x22dc50fc01b02fa 0xbcc14f868307f2)) (q (w 0x22de1ce83d305f2 0xfa4277847112f9 0x5450c85af0112 0xd1c17982f9116e) (w 0x1a0c1ce83d3006a 0x163c2c6818c85f3 0x287c16985ad0b66 0xbbc2b843e9853e))))))) (q (q (q (q (q (q (w 0xfe41ce83e9058e 0x19da1f4c035068e 0x244413e8643144a 0x113427785210c0a) (w 0x286416980890b5a 0xbe41f48015063e 0xd41a383f9017a 0xbe6341839d07a6)) (q (w 0xcdc4d283651311 0x6c0bc823b0472 0x2fc2da8a191166 0x166219bc347006a) (w 0xb1c396856b0ace 0x2fc2da8a19073a 0xbe419b8347006a 0x54c341839d07a6))) (q (q (w 0x1d6c1ce83bb077a 0xbe62b589ea82a7 0x54a19bc93b0b39 0x54e1ce83bb0806) (w 0x65a1f4c1670911 0x924226c2970532 0x20fc256884c8ae3 0x29c4dd458f8a76)) (q (w 0x4400b817c8b33 0x151c1b285988b5b 0xf4c01a8087051a 0x30a2d9c683073a) (w 0x21c2d688550ad2 0x207c2d98889006a 0xd40a980870c12 0x15a6341839d07a6)))) (q (q (q (w 0x1eba2d9c1090be5 0xe741db827d0aa2 0x15a610e81530ad2 0xf4c2dac0351111) (w 0xa3442a8a048eb7 0xb0419c483f903e 0x1d6c41f8608909b 0xee400c80870ace)) (q (w 0xe741e980350ad2 0x15a610e81530d06 0x20cc321810b0f79 0x76e0ed859c907f) (w 0x21bc45bc9df0c21 0x27413e822d0426 0x15a62b4821d02a6 0x285c396823b0de5))) (q (q (w 0x159c2c582c50582 0x1a0c1ce83d3006a 0x44c13782269277 0x5f415086f692fb) (w 0x5400d8225044e 0xef44be834705f2 0xbe62b486048543 0x15141b285230671)) (q (w 0xe743ad45698a8e 0x239c304475b8d06 0x1bca4c4c75b0412 0x22cc344872d0522) (w 0x2fc36281190226 0x1a0c1e98035040a 0xe741dd83bd068e 0x24ba4c4c9890de7))))) (q (q (q (q (w 0x89c328865304ce 0xc08b82cf0542 0xeec1de83f91312 0x1a0c1ce83d3006a) (w 0xa8a150c2f90152 0xca2151c019058a 0x24ea4c4c393093e 0x24ee1ce83d3063e)) (q (w 0x174c11381a5095d 0x45c37941a58232 0x1ec432246f38d8a 0x99c2a9810b125e) (w 0x89411181190f63 0xeec1fc875b0412 0x1ec4113475b873a 0xef43ad8117059e))) (q (q (w 0x1bcc1ce83bb07f2 0x1d6e0fb86448de7 0x1ec618f82f31419 0x1fe0be807f130d) (w 0x1a22404c2c51011 0x1bca4ddc2050226 0xa8617c82a10152 0x184217cc1191375)) (q (w 0x29c44442a18542 0xe741e98035010e 0xd0c1c146f38d06 0x10dc07f893b06ba) (w 0x100c3b285cf0772 0xe741e980350ad6 0xe0e3798683010e 0xd942df85e90379)))) (q (q (q (w 0x8ec0a384010a8e 0x16b40bc83b9100a 0xe0c0088019002e 0xf4c34181530de6) (w 0x15120a9c2a1073a 0x54a0dec52504a2 0x54e150839d0e92 0x11b20edc1df03b5)) (q (w 0x5e20efc4b1093e 0x16740ed81b9130e 0x262432541b98ac2 0xa8a128c6510ca6) (w 0x1b12150c2f3063e 0xee2151c0ab022e 0x41407c4383909a 0x173e3ad86528803))) (q (q (w 0x21520efc1df0c95 0x27543f4475b840e 0x201625886cf04ce 0x1cb616082f50e59) (w 0x5e2426c031141d 0x21341eb8033005e 0x239c3ad82a4909b 0xd1c2df89e504e2)) (q (w 0x2a41dd83bd12fa 0x54c2128423073a 0xce441e8a088eb7 0x19d408586529277) (w 0x19422e7c8050b9e 0x173c4bec54f0aa2 0xeec1de83f9057e 0x173e1ce841f0152)))))) (q (q (q (q (q (w 0x8240d285610bbd 0xef4112883d059e 0x24ea0d2c1190776 0x6944a58423084a) (w 0x1d6c2e78119109a 0x89a0d2c153073a 0x15aa089c11304ea 0x2fc04545cf8412)) (q (w 0xa8c13680ed05f2 0xeec1028223081a 0x25fa045c6c5073a 0x11f2076c241028e) (w 0x177e0a389a90a7e 0x22e0d280a90115 0x194a076c3d101d9 0x13c19141a583be))) (q (q (w 0x51c23e41df85ea 0x1eec18f818c88fb 0x20e4319418d87ae 0x54a18fc6430ca2) (w 0x14a439d475b883e 0x14ec29987e90506 0x1df239dc6350d32 0x1fa408887d50f62)) (q (w 0xafc25882811132 0x184c30383f90efb 0xa7c15f83f90e76 0x78c07e82548e77) (w 0x165439d85ae84ab 0x214239dc3470b7e 0x77442a847513ca 0x28340be817907ae)))) (q (q (q (w 0xc00d80150186 0x153c30847b18b2a 0x15dc3d8808b0e76 0x10941ce85bf0b4a) (w 0x54c1f5834702a6 0x1cee1ce83bb077a 0x285c16985b10b15 0xf5c0178033064a)) (q (w 0xb4e000836306be 0x13c50b803307ad 0x16fc2d7858b05ea 0x194a169c00105a6) (w 0x232415e45b18efa 0x16c413e86a3056e 0x18ec13e892e8b63 0x16c23bec6450c86))) (q (q (w 0x16bc302877d12fa 0xd1c16985bf0b2a 0xef41f583bb07f2 0x22dc30245b1873a) (w 0xf5c0eb82ed04a2 0xb1c00a80c302fa 0xafc2d880030036 0xd1c16985a50aee)) (q (w 0xe741de83eb0776 0xeec1a382d30e76 0x54c04583bd07d6 0x107c0a98425073a) (w 0x16540c6400382a6 0xf5a061c0870b16 0x641ce88890542 0xb0416985bf0186))))) (q (q (q (q (w 0x1192061c39d0032 0x83c0be418d89f2 0xf5c02982ff024a 0x22242b785b704aa) (w 0x21342ad855f0ace 0x27411780a10222 0x30c1ce8211084a 0x181c21184250032)) (q (w 0x30e050859880a7 0xe741178111109a 0xee41088125813a 0x30a107c607073a) (w 0x14c10741df83be 0x1822029c605084a 0x274107c605107e 0xc045815300a6))) (q (q (w 0x13ba001c153083e 0x242431740538a7a 0xa86247846484a3 0x5f22b7c0bf1005) (w 0x15ac00d80151406 0xb4c2df83390bd2 0xa344e1856f084a 0x834029856e8b63)) (q (w 0x14cc258865280a7 0x8e41eb473b8db6 0xb1c00a817905fe 0x14c277856b0036) (w 0x1df6212839d0b8e 0x15ac00d801502f1 0x25f439d40158f7e 0x51c3be85210e77)))) (q (q (q (w 0x169419c85b7002a 0x10941ce82d30b7e 0xfe41f586050b62 0xe741dd83bd068e) (w 0x64396897e85a7 0xc60188a1687d7 0xc41eb45b1828a 0x161c2af80c1028a)) (q (w 0x161e16082fe8063 0x285412181450ad5 0x281a3bec28d0ade 0x159c50281d903ba) (w 0x178c3be80c10ac2 0x15bc1ce80190062 0x27a23d8c9c3051a 0x1ec41dc80f581ea))) (q (q (w 0xc169839d051a 0xa823d8c1530116 0x18dc34c82a1889e 0x6640f246998c6a) (w 0x82c2c4882703b6 0x103442685b11402 0xc42db83eb0e5a 0x16fa1f5c019073a)) (q (w 0x14c2e385bb0b0e 0x108c1ce83eb000a 0x14e16983d1084a 0xf5c04380c10b31) (w 0x54c212808b05a6 0xe740b880030772 0x13bc11b868e87d7 0x17142f48521098e))))))))) (q (q (q (q (q (q (q (q (w 0x209c2db85bb0e76 0x5c2d682ff02f2 0x167211bc0010022 0x82c2c488270332) (w 0x103442685b11402 0x8dc018897f0b6e 0xee41fc842503be 0x1ec41f583d1073a)) (q (w 0x54c045800305a6 0x22c16980a102e2 0x77e0b881530006 0xfe40ef82510c65) (w 0x22c20b839d0772 0x77e0b881530f62 0x261c0ba85a303b5 0x66c20041758ac2))) (q (q (w 0x149412b81b903b6 0x5d450b823909de 0x1c2c08561115e 0x69a0cdc55b0b0a) (w 0x1cc2cf807f01de 0x14f411e813f02e6 0x1fe2b384ef0a4a 0x5dc088882d0349)) (q (w 0x4120b9c2030472 0x67c03980f900fa 0x5f40bd8689027e 0x13bc03f852504ae) (w 0xd241a5819b02e6 0x27419c83430582 0x16042b583b7057e 0x1a6400c8087000e)))) (q (q (q (w 0x15ac2b985830b82 0xf5c04380c10062 0x77c15f801900a6 0x22c00182d3073a) (w 0x54c21284230f62 0x14fc23e400782e2 0x8c410180ed047a 0x5dc08881a504fa)) (q (w 0x1ec419c82c102ea 0xafc2128423013a 0x156c2c28a17002a 0x1c0a387bf0f66) (w 0x54c04582d30032 0x18c2018c1710006 0x154c19c82c111a6 0xc4319862f0dd6))) (q (q (w 0x1ec40458417002a 0x1ecc0a984250846 0x5c40018007028e 0x5406183b8802b) (w 0x109400381470f66 0x22c0a9839d05a6 0x54c20f81710006 0x5c43ad400382e2)) (q (w 0x560438888800f 0x167a018c2ff07ad 0x108c4d240538516 0x54c20f820e80e7) (w 0xeec04e81710116 0x282c018407d873a 0x1ca018c005017e 0x1efc1eb814706c6))))) (q (q (q (q (w 0x161ce8005017e 0x90c08a82931301 0x10340a2884d0416 0x10942e185610182) (w 0xb3c16580050846 0xe7403e87530772 0x16001817102a6 0xc7c50980271019)) (q (w 0x1ce351883f1422 0x181203ec9090c65 0x22c20f860900e6 0xc229817102a6) (w 0xef2039c00507f2 0x444115407f8186 0x3b6206884d0406 0xb3c16280310ac1))) (q (q (w 0x16e407680c3077a 0xf9c1ce84070b86 0x10940018073000a 0x1f413e817102a6) (w 0x141fc84170116 0x18240b88153000e 0x21340508560800b 0x181c108822f0222)) (q (w 0xb2c21285c3059e 0xeec04e84230772 0x5c40a98003073a 0xc60b8808b0c0a) (w 0x17ea039c8e10bed 0xef416288e1144e 0x16cc0398211024a 0x184420385bf04aa)))) (q (q (q (w 0x1c0018417073a 0x109401883e707f2 0x1814002817102a6 0x1df2003c1710116) (w 0xc16782cb135e 0x15bc0a984250846 0x1c0b88005051a 0xee407a83bc8007)) (q (w 0x14003828d0006 0x8142064003873a 0x1ac2548928800b 0xc613e86c6800f) (w 0xaf415b82970d85 0x1f6415894680e7 0x1e1a045c47302a1 0x12c423640ed80d6))) (q (q (w 0x32c37040f98942 0x7ac0fa8196820b 0x22e04584ee822b 0x52092c12d0ec1) (w 0x1de421c40158156 0x1a0c05e8695013a 0x54e05e8682828b 0xe74177872d00fd)) (q (w 0x9bc4ce407f87fe 0x1cc3ed87e282e7 0x5d6108893480e7 0x66e49a85010be1) (w 0xc20d2c0030c05 0xa4c04540318aa6 0x22e11f82410a7a 0x69e13e87ad0db5)))))) (q (q (q (q (q (w 0x6e6061856b0705 0x257c25186c30315 0x107c30841db825a 0x107c351803083bf) (w 0x6e2107c1a503be 0x18220dcc0a70142 0x512107c605041e 0x51610786a30806)) (q (w 0x83c0a2815301b9 0x16c4d0868282a7 0x16c0c04237801e 0x2cc11b423982ae) (w 0x6940a28153015a 0x5163028609041e 0xb3417f807f0771 0x16542d2855f0b76))) (q (q (w 0x70401b81510b22 0xf5c347824308ea 0x441914037873a 0x267a008c2c7077a) (w 0x6e41de407f858e 0x165c2f5415380fe 0x11d40e0815182a2 0xa342a389bf06ca)) (q (w 0xe741e980350006 0xc01b41b98d06 0xa342b784250846 0xf5c0178322806f) (w 0x5d430a420f85ea 0xb417d800f018e 0x2f4475860a82eb 0x5d63f7817507ae)))) (q (q (q (w 0xedc061820f0c0e 0x83e0d28425073a 0xb1430387330c25 0x83c1dc81a5046f) (w 0xb2c3094251873a 0x1ccc0ba856b0672 0x2841288607073a 0xe7410783b90032)) (q (w 0x2860d284250846 0x1fbc30585d511d5 0xef411b860702eb 0x2860d2839d0142) (w 0x56c39581c70301 0x4b4092805b020a 0x2cc0568613001e 0x1d7409680f8824b))) (q (q (w 0xafc18d82c5024a 0x3e61ce809d077a 0x49630880070c15 0x2741de82bf01f2) (w 0x69420f839d0142 0x15bc1ce81528143 0x54e0608145051a 0xa9a0e3c8eb0cbd)) (q (w 0x71c47182670ef2 0xce406183b90596 0x2f41ce80a70ad6 0x128c30540a78182) (w 0x71c09687c308d2 0xd1c19c856b059e 0x29c34a83bd057e 0xa342b781a5073a))))) (q (q (q (q (w 0xdc0a980c1017a 0x108c21280a1028a 0x30e15f8124814f 0x54c053809d077a) (w 0x108c21280a1006e 0x6940a2839d083e 0xef2050c6f3006f 0x6941ce80a1046e)) (q (w 0x18f2053c1a501f2 0x3e60e3873311d6 0x114c0ba88eb0eb9 0x2841de80bd01f2) (w 0x69401b8683073a 0x1ddc06140a1814e 0x29c050809d077a 0x6e40a2839d034a))) (q (q (w 0xde3028145006e 0x1a8c0fb40a18d72 0xe2422140a78ca2 0xe1419240c38a9e) (w 0xf5c07b802f01fa 0x1fc39680e50342 0x89c10482070246 0xc1ce827111ce)) (q (w 0x17341db841f006e 0x16342d385810b4a 0x109421183470672 0x1852017c2c5058e) (w 0xf5c3dd82ed1292 0x1a8c2a98073017a 0xb1401786130c12 0xa92017c41f073a)))) (q (q (q (w 0x288c4f28981102e 0x139c103801b0b5e 0x182413888e7044e 0xd1c2df802f1212) (w 0x105c01b83f9076e 0xbe05084250846 0x77c01789ab006d 0xbe00186030c0e)) (q (w 0x1ca072c4990335 0x9c44a640738216 0xe741e980f7806a 0x18242a9807281f3) (w 0xdc34180f9017a 0x632039c0a1005e 0x49644c84a10962 0xdc01780f90d05))) (q (q (w 0xe743a480a681f3 0xe7434183d301ee 0x1cc050802f006e 0x1ce01b89ab0c0e) (w 0xef2050c38709a1 0xd401b80f9002a 0xbc341839d07a6 0xbe08581f6802b)) (q (w 0x1cc30d80150c3a 0xe7401b87470006 0x543a48624802b 0xc0398037073a) (w 0x17044cc899c802b 0xa440c7834d09de 0x16442cb81bf0a7a 0xbcc0458241047e))))))) (q (q (q (q (q (q (w 0x1094102839d07a2 0xce41a2832080e7 0x4405f856b00fe 0x14001807307ae) (w 0x108c01b8015073a 0x11cc17f4011884a 0x165429e85bb09de 0xf440458241047e)) (q (w 0x6c3934073884a 0x2a41de8225068e 0x4403983d7017e 0x8140018423084a) (w 0x5401b839d000a 0x167414985688007 0x6c0cf856b0ac2 0xd1c4a68225037a))) (q (q (w 0x1a0c05f86e3076e 0x1410280030d4e 0x1d1c00a8037073a 0x1f32001c037073a) (w 0x1610887630ae2 0x12fa008c9a30311 0x132c24240158252 0x7ac0ab8188806f)) (q (w 0x153c1cb844680e7 0x29e26684dc8117 0x65a07bc54f1131 0x12a436f40f9897e) (w 0x3e20a2c06b01da 0x714395893f0f82 0x119a07cc1870316 0x3e20a9c46912b6)))) (q (q (q (w 0xa44ad40f9825a 0x65a0bac46908ce 0x8b41198213024e 0x66e0e08542831b) (w 0x3e4031805b001d 0x105207cc48b0942 0x10441a041a187de 0x45400841a58812)) (q (w 0x39410b868b06e2 0x121a008c15d126a 0x1e5400740e58982 0x5be0e2816e8373) (w 0xe4c0768703000d 0x6f61c684e0800f 0x39208dc11b0da1 0xa1c02940e585da))) (q (q (w 0x6fe08b82f880a7 0x1d2a0e3c5df07a5 0x19120efc53b095a 0x46422b420f893a) (w 0x117c3fe42378896 0x92a128c27d1146 0x158c4604255811a 0x25942e94247848e)) (q (w 0x179c3174257844e 0xb1e26484de856f 0xb2e16e813308d1 0xb5c1a0838709c1) (w 0xb36232852710de 0x62403580d90021 0x85c4a0401182ba 0xb3e361818881b3))))) (q (q (q (q (w 0x1ee443384f90599 0x31c2d542cd8962 0x127c16642d3889a 0xbbe4bc844c859b) (w 0x1f8a17ac3931439 0x21ba17cc4d90996 0x9644a042fb90ce 0x12f212dc11504b6)) (q (w 0xe1c16342d785ae 0xc7e25c8196858f 0x13e429488570a76 0x132418143238a6e) (w 0xc9626684d68607 0x1ee44a281ad08cd 0x152425884f109e6 0x4f40724345893a))) (q (q (w 0xd1e42b819681cb 0x1e6a1a5c4f90a52 0x123c45e434d828e 0x14cc27c894486c7) (w 0x6fe0df822086e3 0x2102012c02500e1 0x8444a940718a1a 0xe162a7896e8707)) (q (w 0x215a17ac54f05e9 0x125c181439d8a1e 0xede0ce85e08607 0xba21dec50d10e5) (w 0x147c22e88d70d7a 0x14cc27a83c506aa 0x152c28d84f1081e 0xf5e283849487a3)))) (q (q (q (w 0x14d21f5c7250ce9 0x14a418f43ff835e 0x137a18fc5370a76 0x135a200c387099a) (w 0x174198440d8632 0x11762f284c6884b 0x18c222fc27b0f25 0x5540c444738152)) (q (w 0x208413d872b022a 0x636395818c88fb 0x1c7c4df80e50a8d 0xd3c17340e5883e) (w 0x6b44a242e7864e 0x151a0d6c44f06c6 0x1404260824f050a 0xbb405e8489090e))) (q (q (w 0x107c287871f07aa 0x1cac4058196864f 0x95e08c8256869f 0x123c25881ad125d) (w 0x102c20983408917 0x12fe26584de892b 0x13be28784970645 0x1d9a283c8450875)) (q (w 0xa1426084870d16 0xc9c27286850a82 0x167a193c50f083e 0x167a135c26b04e6) (w 0x88a292c26d04ea 0x14044a0453d840e 0xbb42608285091a 0xf541ec86b70d0a)))))) (q (q (q (q (q (w 0x1e941e9454b8a1e 0x156e2a386850982 0x9bc11381990555 0x15ae13887128ad3) (w 0x39620f868501c9 0xd022b7c1190bd9 0x574193457385be 0x213a2c1c4990b03)) (q (w 0xf6435b87eb06ca 0xf540e186848b0f 0x1d422c3c5870d6e 0x126c2c0458d84ce) (w 0xe961d289b48b03 0x260c21d8807106d 0x3be07789d68b23 0x1656149813f0e6d))) (q (q (w 0x3042b080ef0b21 0x294102841f0b0e 0x15ac30340ef813e 0x161e06088148ad7) (w 0x17241c8c3910681 0x1c2cbc44712d2 0xc8a003c54f081e 0x440eb82ab04ce)) (q (w 0x103c24c800701f6 0x165a2ccc50f0a9e 0x165e2a7840f0d92 0x180c13887170555) (w 0x167e2cb810901f6 0x422ccc3cf0b32 0x574003832304b6 0x143c2a7840f0932)))) (q (q (q (w 0x4613385d6800f 0x27444b890b057e 0x1874329825b84ae 0x153c20780070916) (w 0x1e1e78599005e 0x181c35582710e21 0x1e2cb80fb000e 0x14cc33a84ad0add)) (q (w 0x2743f943239132 0x17aa245c2570bae 0x2942b3456f8b42 0x1c3084599813e) (w 0x1e001860d0c0a 0x161c292c5990a49 0x1686001860c8b33 0x1f8a2d1c20513ad))) (q (q (w 0x169e15d82bd0392 0x5863f182ad02c1 0x16b627a84f71365 0x47a2d8c69b0a3d) (w 0xdac26e411f814a 0x16ee035870c8b73 0x6b6258848f0359 0x182a2e0c4e907a5)) (q (w 0x1eda2e2c5f30702 0xa721cdc39b09d2 0x18ea2e3c1910326 0x22041e245cd84e2) (w 0x14d22efc53311ae 0x168c30944d389a6 0x134c13386070c06 0x26a430144d389e2))))) (q (q (q (q (w 0x134c14286070c2a 0x228c28f86d507ae 0x15821a2c8a3068a 0xa442ce81e500a2) (w 0x1efc2c38595033a 0x272411b873702f2 0x67608c8205028e 0x275a269c2670a69)) (q (w 0x178610282370f42 0x177e27884f50bbd 0x226409285270ae5 0x19d411b8676824b) (w 0x165a2f2c6330c4a 0x13ec19145e78216 0xafc3a543238916 0x14ec27d84ad0796))) (q (q (w 0x27419182670a6e 0x1664362432384ae 0x96a245c2050b2a 0x13ec1e2425b881e) (w 0xf2c04e88048b2b 0x17a61b984dc8b33 0xf2a061c3890186 0x29a09ac46b026a)) (q (w 0x29e13c87e310de 0x13ec13e87f30b1d 0xac49b446b8db6 0x2dc10888b5112e) (w 0x1f74407822e8b1f 0x1a4444b8503096e 0xc7a2f5c40f0fc2 0x1e9c3cd431f8fc6)))) (q (q (q (w 0x65a2f6c2f307b2 0x14a400a8115123a 0x5625084b109f2 0x172434884b70681) (w 0x3a08ac40f016e 0xea41e380af028a 0x516452842f0276 0x225c28180b905d1)) (q (w 0x2e6207869f016e 0x123200ac0150249 0x49626781650622 0x13720b2c5e70ca9) (w 0x271440d431189a2 0x1ce44eb882f0586 0xd3a267c44b0232 0x1e5c0e344d18502))) (q (q (w 0x18a20e3c14705e6 0x21342b345f192c6 0x81c104801910aa 0x275c2eb822709da) (w 0x8ec34242098232 0x8ee45c86870d02 0x18941e7861f0ee6 0x3bc30545f78d6a)) (q (w 0x19da077c60312ee 0x8742fb80ef000e 0x17ee08381f681df 0x13b41d184c3099d) (w 0x10ea341c68108ee 0x17ec07d85c58b8a 0xf3c3ab860703ee 0x173c26745fb8c12)))))))) (q (q (q (q (q (q (q (w 0xd2416484230672 0x179439c81490d06 0x1254003835b0cee 0x17ec312865d0646) (w 0x1f62077c21d01de 0x22e43438681027a 0x184a164c41f0293 0x7042b740ef81de)) (q (w 0x1a142a3871f06ca 0x107c146871b103e 0xc8e10285f702e6 0x210c2768173029d) (w 0x11dc3438681098a 0x53e40f861f0f36 0x40413882090d19 0x53e20f814f0847))) (q (q (w 0x178c0b984c70d95 0x20641be85a50da2 0x1a3421d8983100e 0x107c30f881f0202) (w 0xdf42df8854898f 0x53c21184c6899f 0xa920a7c0ef0646 0x11dc138853f0412)) (q (w 0x197400386770d06 0x3bc10e814f0c4a 0x260c40384ce829f 0x207c080868d0876) (w 0x19d432f8627083e 0x6aa077c0ef029e 0x182405b846b120e 0x3bc0a7c41f0c0a)))) (q (q (q (w 0x9ac4c641ab8c22 0xdfc202843c8413 0x10160ec82a88647 0x286a104c2090516) (w 0xdf4145c8070b7e 0x107c40f843b1306 0x131e30c846b8202 0x116c22b831d0efd)) (q (w 0x9ac15583b70332 0xa041a781b70da2 0x10e41be83f90b7e 0x40440383230876) (w 0x11ac1e78773103e 0x3be07781ab098e 0x260c21d88450515 0x107c40f81010503))) (q (q (w 0x6ac077861f0517 0x9ac15540ef8c22 0x3be07786128357 0x10e416883f903bd) (w 0x420efc0031306 0x213404381df05a2 0x95c04e839b07aa 0xc4c1843907f2)) (q (w 0x122c4eb40118232 0x181a0efc119040a 0x107c00880fb03ee 0x2744b340118636) (w 0x182212bc2570a66 0x180c0a781df0022 0x53e45288b48023 0x3ba0efc43907f2))))) (q (q (q (q (w 0x4630886130022 0x7041b2845d05fd 0x1bdc11e871f08ea 0xa3406086850a8e) (w 0x46a168c41f12a2 0x46e225882f1062 0x14b423f8775001d 0x138426f88a502ce)) (q (w 0x125c28784ef064e 0xbfc08d862885ff 0xaac14781d7076e 0x207c1388807054e) (w 0x260c18d82d10c36 0x40420f843b06f6 0x46e211841f13f2 0x186c30c810103bd))) (q (q (w 0x207c14041df883e 0xb4408d81df083e 0x4407781010636 0xaac0f185648237) (w 0x260c4228271100e 0x404313831b0876 0x53c32241df883e 0x77c31a831b05a2)) (q (w 0x46c080841f0f6a 0xb1a008c01101de 0xa3c20240ef892e 0x4600886108237) (w 0x161c1d28291037d 0xe2c4f9414f840a 0x1a1a0dfc0a706f6 0x195432588b910a6)))) (q (q (q (w 0x15cc0a781bf0c76 0x8742cc81ad05b2 0x13ec27884b1132a 0xa1436782670a4e) (w 0x107c44c85210a8a 0x18c43ce88e4829f 0x21bc24f82bf09ba 0x9fc0d68371026a)) (q (w 0x13e436784b104fa 0x4d644c852909f6 0xf2c26e838b0ae5 0x3fc2fc80b703e2) (w 0x127c41185f8837f 0xdec26e84d703e2 0x18bc26881bf0876 0x1504260814f026a))) (q (q (w 0x226427d85210a4e 0x1f8a09ac41f0962 0x13720a7c0fb0f92 0x14842a084c105f6) (w 0x107c258814f0f72 0x10e421b837b0c12 0x180c20f813507f2 0x25ac26e41358022)) (q (w 0x40415581d7029f 0x148425885410982 0x107c36782671132 0x184400881350e7e) (w 0x4d60f881968023 0x2294083892d001d 0x181c30585f311da 0x77e2ca8536837f)))))) (q (q (q (q (q (w 0x10c400885510c11 0x7c4145860283e3 0x9cc0ee82aa83e3 0xa0603e83d884e7) (w 0xa4634082f309d2 0xb1e20c83fd0871 0x1a342b481d90bb5 0x132c18f42ff84e2)) (q (w 0x10e41bd83f909be 0xaea18ec5510876 0x394142831d01f6 0x154411d86150932) (w 0x137a11dc1f103fa 0x182c25485bb039a 0xc760fe8551063e 0x3ec362876f0441))) (q (q (w 0x16ec0c585a70222 0x182c102806b0952 0x15440fe823b0c0a 0x8ee0f88431012e) (w 0x1852078c0f301e1 0x164c14886070b06 0x16ea079c1710b22 0x3cc18e429182aa)) (q (w 0x10ec21c837b07f2 0x21c00b85b4863b 0x1c24111822107a6 0x99c14286f70d0a) (w 0xc7407d82bd0576 0x7c40fe85510476 0x7c421880970c0a 0x229403987f0802f)))) (q (q (q (w 0x182c268806b0952 0x266c0a840738c0a 0x1a1406081c10d02 0xa3439189bf0a8e) (w 0x5c0f881710c12 0x21c1688608810f 0x52432a4087802e 0x3ca060c63b0b06)) (q (w 0x5c0f880c10202 0x6ec0f040c1810e 0x201c138868d054e 0x10ec2838609103e) (w 0x2dc23e40f39306 0x18ec317806b0952 0x112c14041498c96 0x1604198863705da))) (q (q (w 0x18c4316806b0952 0x6aa0a8c1710c6a 0x2dc0c681b703c2 0x170c2df859302a2) (w 0xdec4c18507100e 0x3cc0a4881f0876 0x7c400b80870182 0x24b44d6875e81e7)) (q (w 0x192c31d806b0d42 0x3cc07d81010293 0x5c0f880870182 0x9c40528712802f) (w 0x1ac251833281e7 0x5461bd860b05b2 0x54421d418d886e 0x5460f880170182))))) (q (q (q (q (w 0x6320a4c1bf0291 0x3ec07f814907f2 0x30404381510202 0x27d200bc1f1002e) (w 0x107c00b4087817e 0xbbc2a886d6802f 0x7ac25f40bf84fa 0xa5c06c40c189a2)) (q (w 0x96c32940d9859e 0x165c2f386eb0c3a 0x179c30440ff92fa 0x5c4be80110293) (w 0x19d435a863282a3 0x63633b86250c86 0x18dc31a834d0c61 0x167c0d5c6190c5a))) (q (q (w 0x20920ddc017031a 0x1894321865d05e6 0x16320dfc0170cee 0xe24266890b01f6) (w 0x153c08a80b70b2e 0x153c26881bb037e 0x5440dd81bf081e 0x25f407f8010822b)) (q (w 0x10042174151802e 0x182436d81ef0a4e 0x103c46e815109a2 0x5c1e7897d0022) (w 0x96c3094151822a 0x63430186050a9e 0x270c321418d802e 0x6ee00b86770c4a)))) (q (q (q (w 0xea42128305085d 0xe4c05b869f0bb2 0x6fe2a7840f11ba 0xc6428983c10a09) (w 0x153c46684df0a5a 0x99c114874f0726 0x1b2407d87ff0bd6 0x6340dd840f0a9e)) (q (w 0x14541e7811502a2 0x6ec4be411588a2 0x524008c0170022 0x99c388860682a3) (w 0x153c07d80b71216 0x63420786c90377 0x145408a84ab02a2 0x192a08ac0110a9e))) (q (q (w 0x1bac0b2861d038e 0x231c00b85e70b2e 0x103c258889309f6 0x18ea0a8c011022a) (w 0x1a7c00881510bce 0x454258889309f6 0x110a0a8c011081e 0x75c20b80c30722)) (q (w 0xa9c07d89130d76 0x153c4658267051a 0x12c444985270a42 0x4408a8607081e) (w 0x5c308401182a2 0x14a406b88948187 0x2654348828309e2 0x456258892f01ee))))))) (q (q (q (q (q (q (w 0x103c2f3859701fe 0x30c00880170a9e 0x17ac231869081ff 0x103c05b8937112e) (w 0x3fc0a8c2110a9e 0x17fa07fc0c30022 0x5962a785f504b6 0x77c25b80b505d1)) (q (w 0x63613388cb1216 0x180c0b281e30556 0x42407d854f081e 0x103c2cb81150b2e) (w 0x30c008829f0a9e 0x30c008815101fe 0xb6424f840c822b 0x35c12441c78962))) (q (q (w 0x14dc48584f109fa 0xaac1548267050a 0x103c084816503c6 0x1b2430180fb0a9e) (w 0x3fc0a8840f0a9e 0x153c08a8393038e 0x461e780110186 0x3fe199803f0651)) (q (w 0x1a1a084c1490185 0x53208ac4770a7e 0x14c2ce8567010e 0x3cc04f82a7050e) (w 0x5cc441856b04e2 0x14e07d8235040a 0x103c146818d054d 0x21e2cb80fb0a9e)))) (q (q (q (w 0x14c043831b00e5 0x44207854f0b2e 0x14e30980c30212 0x1ce46e888f01d9) (w 0x182c3cd888d0229 0x181c309810500e6 0xe42043c3cf050a 0x105c21f80f38712)) (q (w 0x103c2e4860b138e 0xc140a241058a9e 0x3b403981bf0e0e 0x414254839311ba) (w 0x153c2078011079e 0x153c2078011010e 0x3da029c0530186 0x30c2a7840f002a))) (q (q (w 0x4630a801100a6 0x4200ac2970ed1 0xa9200bc017000e 0x126c4b04053851e) (w 0x1822039c4ff09ea 0x103c34f84fb1222 0x165a043c0c3002e 0x30c00b858f0376)) (q (w 0x1aac4584087810e 0x146444b82e1001e 0x5c06180b70172 0x65426840ed810e) (w 0x153c1c980c0820b 0x103c00880ed0936 0x30604380170186 0x22c4076c2670f05))))) (q (q (q (q (w 0x140c170800f045a 0x1a7c05c8519112e 0x21c00b80c3081e 0x5c05b80c1051a) (w 0x3c44e86068183 0x225c27a850305c2 0x103c34f80b90a32 0x30404380170186)) (q (w 0x176205cc017016e 0x2e405b87e100e6 0x30c0088017010e 0x14e4231823080e7) (w 0x3c092872a810f 0xea41728573010e 0x13d427d85030756 0x113c05b869f112e))) (q (q (w 0x1cc0088017081e 0x8dc31c40118186 0x187200bc67d0cfe 0x443158619068a) (w 0x15242a8865680e7 0x5e00b862a810f 0x147c05cc0110c2d 0x1cf2060c011010e)) (q (w 0xfaa061c6250ee6 0x258c33d4109846e 0xf3c10280c30212 0x18cc39286188213) (w 0xfe408481158c6e 0x4400b85170bbe 0x1c9433f40178182 0x44084c6790c56)))) (q (q (q (w 0x5161a683ea824b 0x30c0a289d70cf5 0x30e08a83cf040a 0x197c30f85e10c61) (w 0x99c06181458cc2 0x13c42ef853507f2 0x5c25681250a2e 0x152408440178182)) (q (w 0x5e0608011002e 0x9c443284ed0441 0x18ac33f86390232 0x4433c86630cfa) (w 0xa2414787888187 0xd6c15383a30556 0x17341a088650202 0xafc25682570826))) (q (q (w 0x116441785490b92 0x18f4322844b0232 0x190c323862d0c36 0xa7c00b80c30a3a) (w 0x67432940178182 0x152403983450caa 0x19d2039c0170956 0x6aa060c677069a)) (q (w 0x12ac2a486d500e6 0xd143164073802e 0x1cc2a486d50c76 0x271a039c0170956) (w 0x18943148773051a 0x8142f840c3879e 0x30c06087250cf6 0x1d02060c073022a)))))) (q (q (q (q (q (w 0x19740a2828d083e 0x5c25585490182 0xe8c40e40c180e6 0x404432835b0556) (w 0x95c20985cd0682 0x20bc15f82c3095a 0x186c31e81190e72 0x83c32186470c5a)) (q (w 0x152436a85c90182 0x1cc14f80170956 0x441e8862a802f 0x153c12d867c80e7) (w 0x5c008807307a2 0x1cc1e8863880e7 0x2e200bc011002e 0x5a039c0170b62))) (q (q (w 0x13d42f640c18b62 0x8b4015852f0796 0x19f405b88b5126e 0x1c9432482110022) (w 0x152433c862b083e 0x440398087002e 0x44060867e802f 0x5c33f8549002e)) (q (w 0xa2436840178022 0x44060866280e7 0x5c3318549002e 0xf4405c40178022) (w 0x2e42a487ab002e 0x21e06783ec802f 0x912060c1191189 0x1944fb40c393a2)))) (q (q (q (w 0x4561d383da8213 0x1f92092c3af1135 0x1c841dd41458992 0xad4132886e8293) (w 0x4e009817682a3 0x17020b2c13f0f31 0x5a20b9c88506be 0x5a624284830092)) (q (w 0x17220c6c0951205 0x102446e419d8726 0xf7400683168357 0x14dc12e818d01ce) (w 0x181c46a8604831b 0x192c3a683208377 0xbb407381050376 0xf6c05e8095019e))) (q (q (w 0x1be40c6850d124a 0x3dc484837b075a 0x1024293833f087e 0x256001860f0356) (w 0x102421f819d0c19 0x443274095812a 0x3f44f740e78c9a 0x256214809481ef)) (q (w 0x41625c827f0a75 0x5060a0881702f5 0x1232091c2750245 0x63628683db09fe) (w 0x42c2a987a30681 0xd020cec4090822 0xe444cb41ab86d2 0x6ee220842912d2))))) (q (q (q (w 0x99c0dfc0a90e25 0x42c0ce81ba838f 0x1f1c1a0419d8aa6 0x77e27888008377) (w 0xf741f083f30859 0x34c068800e83c3 0x864068809a83c7 0xc31f41f1875e)) (q (w 0xc327420f8c82 0x88e10b886e8443 0x8a600180110ccd 0x30606084e913b5) (w 0x109a11bc4b106c5 0x22a41f0423b8ba2 0xe9c28880cf0ef6 0x9c405486fa84af))) (q (q (w 0x28c055857a84b7 0x28c4ff40ab840a 0xa061d083ba84cb 0x1bc422a40a38146) (w 0xf22141c4e907f2 0x1b4c1e44287816a 0x1abc1dc428991e6 0xa961868144851f)) (q (w 0x6440d481af06d9 0x6be0a3876c8353 0x2402155c7450ae1 0x10a449242c38aaa) (w 0xa1e16d8286859f 0x2460138091001d 0xf820dec4bb0379 0x2d18192)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,712789),(2,1107986125795016852),(3,127005673390167),(8,14295179351),(9,216195324652363781),(10,9224241334949502181530),(11,1026937826451980375),(18,13221855373),(23,15101075639),(24,1013416031178530976),(27,9076843046387410395302),(29,999917328266281095),(33,13825794191),(34,118211661512887),(41,35738154827823),(44,1044945627757289607),(56,1071983720276877513),(57,27203708975713965157236780),(58,539804728798110070748749037703),(62,88859848212345678522023959),(63,27203967239142594794635270),(67,1040449725517078711),(69,123709823385745),(71,12483518613),(72,98417364869254),(74,140752589643991),(75,1008923427472842921),(80,1076486768806142126),(81,50583239565331),(83,9445795929614452269245),(85,25995041347460474903633926),(92,16644743255),(93,116560313360519),(95,106115154485417),(96,3726625148993387438100),(97,69520835587228885514117270),(106,117659959222405),(108,70126220802705890685010056),(114,8560329635047307460663),(115,963875881494413376),(118,103914653884478),(119,1153048512093036720),(120,51130982113313),(121,15101280465),(122,51131653275669),(123,35737685008401),(124,15369412777),(127,1044949476249731207),(129,436884902143926289),(130,140752253886637),(132,117111478468741),(137,29140078370836),(138,1108007568553976006),(141,35737282355232),(143,55528894382085),(144,10773132750418941878293),(145,88255274455431388676268036),(146,609136020865038153478327918729),(154,102266461061265),(160,549464995813982215),(162,9076843046387611984070),(164,414377898989232148),(165,463904850171019311),(166,463901001544548359),(167,77380034168461628520775712),(168,77380476696672316262072474),(169,70126147164364328548991108),(176,7121294493397579645063),(178,17531453724441157293981700),(180,609138438975003871658447847592),(182,69520245214845237038596230),(183,1035927981732978822),(185,463918595811434566),(186,70126147164364328548991125),(198,8781690632659889864870),(199,216057927548972),(205,67074370428967),(206,15101255873),(208,1008928926910283980),(210,15101305038),(211,1153042463839395988),(212,1153049063392125093),(213,119860794851527),(214,1040457420689014952),(215,463901001746030614),(220,9076694401208206639236),(221,8302003220352572375190),(222,9445777913566272553133),(223,46733271162933),(227,103909553528885),(237,8449514115399096279176),(239,138003139313814),(240,9076807008792956420246),(241,118209782145156),(242,2361444477154332344336),(246,9445602263833748177041),(248,968374535534575763),(249,14429642884),(251,12953510048),(260,1819489987276906528),(263,117661972742198),(271,3394583752918373408805),(272,117660629770304),(273,106115154469041),(276,123153423269975),(283,15504023716),(284,792729753027379335),(285,3542202753600629358668),(290,104465886920854),(291,5192905994554511962466671706652840),(294,1107989974220185750),(296,1153058406757998760),(297,67077591801911),(298,9076622340864584360083),(299,8486470664937690030214),(301,46733808115765),(306,1787975784867209222),(309,222105711386670),(313,35737148137504),(320,50583239294995),(321,9445579698000815087684),(323,117112082866309),(324,8597142120531425009812),(325,53332152950825),(327,3726656680789191196708),(328,905329640255905961),(336,129757876101316),(337,382836208453361669),(338,9076843046387612049615),(341,9076667379610174193814),(347,136902083084340),(353,16711983329),(355,53332421566496),(356,824215363167903817),(357,8560320698774204096645),(358,1153047412178690236),(359,1108009218089869462),(360,1108003719927611539),(361,1040437629076996243),(362,1013427028241260745),(363,1044961022799618249),(371,954878033323925636),(378,125909182521520),(380,77379960363501178186080432),(381,1153047411641778353),(383,2398315442904628363270),(385,1108012517094449353),(392,77379960354481335419928750),(399,140752253886638),(401,53331481927712),(402,9445795942808659026095),(411,30829748465705265861550086),(412,224306412503116),(419,74357498236005666696650924),(421,9261373538069380522156),(425,995412079304810661),(433,129757876101284),(449,125906363785349),(450,127558449995952),(462,1044962122311065775),(475,490934144717955118),(478,70126220933327874010955926),(481,125359158239381),(488,16711950549),(491,2040039),(494,122060220711062),(497,1013428127551529110),(498,9076798001593970114583),(500,74357498236005667501957255),(509,53332421550112),(511,1153058956178202789),(546,140752589668497),(548,124801348304932),(550,106115691372716),(559,125356876406952),(569,900818887225442325),(572,67627347927078),(579,1071984270166769830),(586,14832804046),(606,1044961022799618244),(616,140752253788334),(617,140754267504701),(644,2040023),(645,2039991),(652,1026937826452086931),(658,274748717414916102),(661,9076816018191502762162),(670,32989308690452),(677,8523220012051395698710),(685,74357461319966529617059902),(686,53332018872340),(687,216055242866692),(688,218254266122244),(689,1153027620096827559),(694,486444291267928132),(695,4095636594410358423596),(697,1031444175731146949),(698,3186967),(700,3252503),(701,25994192765705135744663556),(702,140753327587507),(703,3350807),(708,3252517),(713,3252519),(715,15101239456),(717,213861052039244),(718,217707194990636),(720,1736791),(721,454896551404675113),(725,1040435979809554582),(726,9113718510239037694120),(727,30226466255621554296102916),(729,15100813328),(732,9445804952207943655600),(733,110513871986854),(735,222657145061452),(737,217709342736460),(738,900799096821628960),(739,12819284141),(740,140752186941640),(741,1040453574143418569),(742,864791188107345973),(745,486444288650321940),(746,12282159236),(747,454900949786730537),(752,77380476291299412604788777),(755,15101239489),(756,9445795937860856701104),(759,8560329705973257527462),(834,6308913214),(841,34088551882774),(843,959382182841196677),(846,140754066178268),(850,106112939524192),(852,82472499675200),(854,64987179143083960426365063),(856,127558718603460),(857,74357498236005668642955430),(858,463926290647785513),(859,60479448473622),(861,67076518060087),(863,135802303979668),(864,387322213545590788),(866,30240126828564),(867,1153027620096778400),(870,1116974629257904180),(871,140752858087612),(872,3320765255823988736044),(874,17181909175),(875,1153027620231151785),(876,968384434159108228),(877,1153058958325850293),(878,120960709206197),(882,70126110207819738898301060),(883,105015844151461),(884,140752253984956),(886,1044941227764777096),(887,56631627382820),(890,116010759012502),(894,117658549493852),(895,131407076188334),(896,981901830849675412),(898,8560329690577946525758),(901,968374537145335958),(903,454899300049428500),(905,32989040254996),(906,905311496099233937),(908,35737819299878),(909,35737819324454),(910,675614714923229234),(911,53332153090118),(914,3800466176181140906025),(916,9664471073),(917,12685058222),(919,32989040255012),(920,1130533264211607716),(922,53332018855968),(923,34088551882790),(924,463926291520200745),(929,454892702644117542),(932,53332018872373),(938,414377898519330836),(939,14362091615),(940,9076816018191838306482),(943,117107988775046),(944,103366375415972),(945,99517749108884),(946,53332622876704),(949,53332488675360),(950,30240126844950),(952,8560320698775009263749),(957,122060220833975),(960,118211795779732),(962,14295408774),(965,136904768757975),(966,12886466733),(967,131404458836150),(968,118210789040275),(969,1026924081684324520),(970,1107994922022486151),(975,67627347927110),(980,10738647173),(981,17181909223),(983,9445579741980743319620),(986,121502545199136),(988,140754267447484),(990,1013416031178457236),(992,124807187701924),(993,124806717800596),(994,118211795779765),(997,1040432131183132807),(998,9076662876011016405140),(999,1031423832416747653),(1000,1108016912255041711),(1001,1107986125795221654),(1003,1040435979809628310),(1007,959377233696587923),(1009,12953559214),(1011,959382179284066437),(1014,968374535937245319),(1018,103366241173637),(1019,6936790978778857381956),(1020,31131979875570177766735876),(1021,1067478467288014980),(1023,9445759907413227905192),(1027,6510305312),(1028,77374979080490209713233961),(1032,463924642386993193),(1033,3691388975),(1040,103366375415956),(1042,463909248888660009),(1044,247725470584791078),(1045,56631425687559),(1047,59380540940324),(1049,106115154485396),(1050,59380540940356),(1052,106115154485412),(1053,141299458506806),(1059,108312969494662),(1060,1040449725718405270),(1061,968378385771700374),(1068,968389382095954055),(1069,129757137567931),(1070,122060219670551),(1071,15034212557),(1072,8560329699926614810760),(1073,8412674679794329354372),(1075,140752857825467),(1076,1153058956044050606),(1077,222657614962764),(1078,217709812637772),(1079,12953534641),(1080,436900845800652817),(1082,981902929958609095),(1083,968391031363379333),(1084,70126110207823587592184006),(1085,1108003719927685270),(1086,1040453574142902404),(1087,963886875000152150),(1091,88255311515560969450618884),(1093,16711753921),(1096,110510717608068),(1100,140754267447516),(1103,130298906689604),(1104,1108007568553951415),(1105,16712122561),(1106,120960574890117),(1107,118209782030471),(1109,609136020496080754009288392838),(1110,74357424376962982666748038),(1112,10738630791),(1113,30225949719762040749342724),(1117,1044961022799421613),(1119,1108003720128938134),(1120,74357424264358147099312296),(1121,16711868609),(1123,1031445275242807497),(1125,1153051262080164028),(1127,968391031162069127),(1128,454914145604149268),(1130,35737819324438),(1132,8449631216137508806790),(1133,887312492832915590),(1135,53330676473909),(1140,1040449725517054102),(1141,110512261218452),(1142,125908377215123),(1143,46733606707253),(1144,9076807010442827939990),(1145,117112082899092),(1146,53332018733109),(1147,1013427027905642644),(1148,1108007568553951367),(1149,122060220784775),(1150,127558718603428),(1151,1108003719927357575),(1152,17181909221),(1154,35737685082132),(1158,138003609215111),(1159,118209647952019),(1161,35738154885168),(1162,8781695141207319584934),(1163,16711688361),(1164,127008023060627),(1165,2040009),(1167,9150634525732254580777),(1168,53330676531260),(1169,7933032307332180639879),(1171,1108005919286018143),(1173,110511657238663),(1175,125909182677180),(1176,123160269398222),(1177,123709488275652),(1179,117110136520868),(1180,117110941868213),(1182,12147925126),(1185,3320765255824324354092),(1186,71335183677961894102401192),(1191,122060220711095),(1194,16711688375),(1195,123709488275637),(1196,116010624778388),(1198,959377234502000809),(1206,954875284611965093),(1208,123709488275604),(1209,9482495749231247278216),(1210,70126110207819738898407560),(1213,10256777048639016419346),(1217,53332622811168),(1218,8412679160296561352741),(1221,60479649800254),(1223,122060220588179),(1224,9445795938410880925884),(1225,454892702778335252),(1226,140753327849651),(1235,1108003718115508390),(1236,463904850171043881),(1240,118210252169382),(1243,118211795378312),(1244,118209782218888),(1246,97311141625911),(1247,51681207705638),(1248,123709488275589),(1249,463918594737496105),(1252,3800484172986658979881),(1253,1044949476249747601),(1254,31131795439656287464644612),(1255,122599707697190),(1256,1035941177416278183),(1257,117110606307506),(1259,454896551270432809),(1260,87970997739655),(1261,454910297112125460),(1262,67077122302031),(1263,123708011618480),(1264,436895898468458528),(1265,30829748429675369062522886),(1266,222105711403052),(1267,2213848004916915896326),(1270,9445804952208077619345),(1272,3800452665382795665449),(1275,117108055801989),(1276,121502545199169),(1277,463906499438485545),(1278,103910358917182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675781,get4 s2675781 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675781 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ea16fc2df11ed 0x10d4154407b83a6 0xc4c46741d38a8e 0xbbe083808485c3) (w 0x1eaa111c2230569 0x1f8c17d42f38aae 0x143415242fb83de 0x1ee1bb807a854b)) (q (w 0x45218bc5111141 0x20ac0a641158a1a 0x15443f182cc829b 0xbee2a882fa8633) (w 0xa9218ec0651121 0xdf421b42a5891e 0xc4c47443218842 0x864068824a864f))) (q (q (w 0x15644f640d18a22 0x2d43f343458402 0xd3e28683de869b 0x5ca1afc28d0205) (w 0x13a403e417386ba 0xfa203ec3d907a6 0x1d82185c50f0616 0x113c09884670366)) (q (w 0xec4295435d8922 0x4c41ae815286cb 0x9644104153889e 0x96404c87d684b3) (w 0x2343eb40938126 0x141412f82631042 0x844227850f0126 0x8c40588152811b)))) (q (q (q (w 0x65c09884670366 0x2c108844f02c6 0x84412a400b811a 0x8c2049c50f0016) (w 0x26609884670366 0x24c04c87d1032d 0x143c046800b090a 0x1f3a005c211089e)) (q (w 0x23609982cb02ea 0xa40ba830b001d 0x113c098809908d2 0x17ba049c00b0422) (w 0x113c28781670f2a 0x234005800f0422 0xd02046c211089e 0x14141d48573097a))) (q (q (w 0xc54023824f04c6 0x22ec0cb82110902 0x143c046844f073a 0x1dc400740478992) (w 0x26442386b08133 0x113c023848902ce 0x11e287808d0016 0x59c00781330131)) (q (w 0x234005844f090a 0xb2c007408d8a1e 0x113c04680470616 0x211c3e240478016) (w 0x113c023800b0132 0x143c18983e8811b 0xb8c26483408133 0x4cc0074153801e))))) (q (q (q (q (w 0x65c3ac815308d2 0x122424181630126 0x23400582110a1e 0x54e22780470132) (w 0xb8c1a08759068d 0x24c007813308d2 0x23400582110a1e 0x54c186844f0132)) (q (w 0x1f2a005c48f008e 0xc31140478196 0x85c373408d8c42 0xa841a982368127) (w 0x139c38c40998962 0x516247814482a7 0xb320b3c3af05a1 0x154418f41758aa2))) (q (q (w 0x96606587ec84ab 0x29a131c4f10695 0xb1414740a78aa2 0x12140e28168851f) (w 0xe241bc416989b6 0xb460018668859b 0x1932171c37f13c1 0x20a40bb42218442)) (q (w 0x113c24886b282ef 0x2cc119430b8a1a 0x12c439887b88627 0x153c46543158aa2) (w 0x4b41738168863f 0x113c28684830266 0x4ce24782a106c6 0x19aa0b4c49d0f15)))) (q (q (q (w 0x191a173c0030022 0x99c15343478a22 0xd4e1a185ae8697 0xd7639785250d89) (w 0x25621b4c3071395 0x7e05b834d003e 0x84405980ad0371 0xe7c1d0807e869b)) (q (w 0x24aa03fc3bf0776 0x844385436d819a 0xdde37e81f686e3 0xce44a1857f12f5) (w 0xce6276839f0742 0x230206cc15d01b1 0x7ec09a43798fa2 0x7ee215894e826b))) (q (q (w 0xc5a1bec37d0875 0x21741214317808a 0xe261468147104a 0x150413a83611285) (w 0xe7c1a187130d0a 0x2a43a483bf09ca 0x21ba1a1c403086e 0xc41b0c2fb0f26)) (q (w 0xc6085827d13be 0xd860fe827d06c1 0xc433786fd0579 0xe462a8827d06c2) (w 0xe421cdc6cf0ffd 0x9f42a8839b07f2 0x25c3b286648723 0xaf407d87570722)))))) (q (q (q (q (q (w 0x154401883610cde 0x4fc0bb403184fa 0x29e0538534827f 0x19920bbc2fb05e9) (w 0x1c4c17ac0a90b2e 0xe46017864104ce 0x26414289a90ce5 0x5dc497831f0572)) (q (w 0xbc32084b105f6 0xbd44c941778722 0x81431181770ce2 0xe44363802f0c82) (w 0xae613e860482ef 0xa340a381530a85 0x113c24788ba82a7 0xb4600882d085eb))) (q (q (w 0x24da18fc0cd064d 0xa1439b43278422 0x168c13382b50723 0x187c0a389c903ae) (w 0xe8c12886048747 0x197c25382f30cc2 0x18f42ab851f093a 0xaf2128c88b12aa)) (q (w 0x136215ec27d06c2 0x52a050c4e10142 0xc14194414b8526 0xc1646d878085e7) (w 0xca605680c911d5 0x6f2111c223048d 0xabc0b6424783f2 0x21bc25d831082db)))) (q (q (q (w 0xcec14b844d0532 0x137425984aa8623 0x21a430243a389be 0x6f424b8310874b) (w 0x24e44c841bd871a 0xad409b84b9037a 0x20e41b087f502ea 0x8442a880bf04fa)) (q (w 0x2fe305802f0c0a 0x4e4013802b0791 0xb6c01183c8804f 0x8c083806e8047) (w 0x11340de8027036a 0x7dc27d829710de 0x12e429a82990632 0x17a2011c551089a))) (q (q (w 0x2642013c42d070e 0xa5c43781bd0046 0xbc2a8844d0972 0x8e30580bf043a) (w 0x12a4050806b01b1 0x113443784b90046 0xa6414b85510c16 0x19ca011c2990fc6)) (q (w 0x8a4337406f85ce 0x34063816c8143 0x5412a83f101d2 0xad4111886f09e2) (w 0x154401186d703ee 0xf6443f8376801b 0x1d5c26a887905da 0xfc405088a50a76))))) (q (q (q (q (w 0x2f406785d5067a 0xb4c2d5801501d2 0x5d415a81f910de 0xd0200ac4970aa2) (w 0x149c1318303048e 0x125c287801509f2 0x1544011802f001a 0xe5403c400d8c16)) (q (w 0x75426f824f0082 0x132c0b180ef0a02 0x5624b850f073a 0x154400681ef0569) (w 0x154400a400d8046 0x2614417401583de 0x46404640418ce2 0x10400882d1105e))) (q (q (w 0x19438e404180de 0x14141018219001e 0x33c22882670a5a 0xfbc4ca40798a22) (w 0x1e4013c0270492 0xc5c02280cf02c2 0x15440fb80410a22 0x563f1801503de)) (q (w 0x154418b80cf004d 0x282013c51103de 0xb443384041829e 0x150427389d680f3) (w 0x1e405e86b70c46 0x10426081cd048a 0x9c07d80a10eae 0xbc00a84ad03ee)))) (q (q (q (w 0x99c01185510c16 0x2fc00687e303de 0x13cc2808378802b 0x12c40d6894509b2) (w 0x8743058015093e 0x9fc0118551017e 0xa4400687e303de 0x36305800d0fc6)) (q (w 0x560c785a90529 0x96a011c3650681 0xc342434027858a 0x2c4118402f8992) (w 0xcc0554041842a 0x235438d822500f3 0x8f2046c205051a 0x1e6102823f00f2))) (q (q (w 0x1c6c05e813d0779 0x1fd430240b191aa 0x3661828604817f 0x17f2077c7f70c09) (w 0x86c011413986be 0x53e16089428047 0x58632c80030cb5 0x248a0b1c4971229)) (q (w 0x15cc150416d8602 0x854302418f8962 0xc008860c835b 0x4162a88104837b) (w 0x262c34284750e3d 0x7560668848839b 0x1812093c1270c09 0x8bc30241ef8456))))))) (q (q (q (q (q (q (w 0x86e1268604842b 0x1812111c22d0c09 0x2dc302422584ee 0x8a61188604816f) (w 0x1812115c2330c09 0x2cc30240ad815a 0x4ae09586048167 0x1812108c2110c09)) (q (w 0x9ec30242138426 0x4b60968604845b 0x4ea098c1310c09 0x1d84302413b843a) (w 0x8c63e28604845f 0x1812119c7af0c09 0x1cac302423f8ec6 0x9363e68604848f))) (q (q (w 0x1812127c7d30c09 0x1f0c302425b8f82 0x9de425860484c7 0x181213dc8330c09) (w 0x1464302427d9042 0xa563ef86048523 0x181214bc6970c09 0x1b6c30242a191b6)) (q (w 0xc0e487860485a7 0x1812182c9570c09 0x21dc3024311927a 0xc6636e8604862f) (w 0x2ea04bc0970c09 0x257430240bb843a 0xd7e1c18604867b 0x1812002c0050c09)))) (q (q (q (w 0x1ef430241db83b6 0x69e0d3860486cb 0x18121bbc6bf0c09 0x117c30240f981f2) (w 0xe0e10e847286f3 0x1812165c2cb0c09 0x874003439d93a6 0x8762d68604800f)) (q (w 0x18121d5c4d10c09 0x4cc302400b8016 0xdc61b886048267 0x1812189c3130c09) (w 0x7c302434d869a 0xc9e1938604803f 0x181215ec2bd0c09 0x10430240318062))) (q (q (w 0xd861b086048083 0x18121cdc39b0c09 0xbd430243298652 0xc42a9817685eb) (w 0xd9c11d41778216 0xd9e001860e8477 0xfc407543ad8c1a 0xb561d382d48763)) (q (w 0x33418483e30375 0xb5445280af001e 0x6ee20783a7078e 0x8f611e84eb1021) (w 0x24cc43d82cf0ae5 0x13dc10a42d5874e 0x9040a686c08777 0x8f2120c4ed0742))))) (q (q (q (q (w 0x33406d423d828e 0x273419b43bd80ba 0x1d0c4c986c5040e 0x4640be8051009a) (w 0x5f61dd851a80a3 0x147c0be84f50511 0x24020bec0b70a36 0xa344fe42078a92)) (q (w 0x46c13980728513 0x902039c1011242 0x6b4111424189d2 0xd410680c4866f) (w 0x51c11e87190486 0xa342ce856f0af2 0xc7424f8332806b 0x6aa11ec2d911da))) (q (q (w 0x127c27f832f05ae 0xea411e831d05b2 0x224419941ab91da 0xd442058340847b) (w 0x127c11e8387118e 0xb640d588ed050e 0xd041c382f28357 0x8f41c680fe847b)) (q (w 0x14bc192824681ff 0xb5e24e8016847b 0x1cba134c2690a79 0xcc34941998332) (w 0x99403f40338e6e 0xb66409826a84cb 0x1484271889f0a71 0x87e10f828e85e7)))) (q (q (q (w 0x5da18ec4110dd1 0x168433241778006 0x5de0ce81770bce 0x26e04d827901d5) (w 0x14d213cc5c70569 0x88a192c7b90ff6 0xea60d6838d8572 0xb1407782830465)) (q (w 0xeb41e886168467 0x6f60de860e8507 0x1a400b42838506 0x66c39b401780ce) (w 0x743c0419b8526 0xa4e201863e803b 0xcfe19d833f0829 0x3c0f98309117d))) (q (q (w 0x6ac10e8295052e 0xa820f9c3a7067a 0x2dc43180090572 0xc40f98231074e) (w 0x8941d8830283e7 0x8c418c82a1001e 0xae41bb421d816e 0x33406f803f117e)) (q (w 0xb940f94225816e 0xc41188225043a 0x62e0c5860283e7 0x184410ec10b06c9) (w 0x2b41d442958166 0xa5419ec00f0543 0x1ee4498890c852b 0x8cc33a43658d9e)))))) (q (q (q (q (q (w 0xb4a119c30f06ca 0xf740ef885f0342 0x199c2a882330343 0x682119c65d0572) (w 0x33411983090aa2 0x7ce0f98031052a 0x180a119c1fd0c05 0x6740f9412d825a)) (q (w 0x140c11141f38062 0x2b40d68214852b 0x9dc15881a086cb 0xae413e834d019e) (w 0x100c07741a18a22 0xae4309860b058a 0x1e3c1d140ef83e6 0xad40d0809906a2))) (q (q (w 0xaf4433839b1322 0x3bc2a883610962 0x14540f984310062 0xaf2077c3b30572) (w 0x89406c42778aa2 0xae43068225816e 0x20bc30a427d8062 0x13f429a84ad0c26)) (q (w 0x3c18980bf0222 0x73c0e8803b02c6 0xcfc14e89310ac6 0x5d41cd82b506f2) (w 0x684150855106c2 0x9dc21882b9044a 0xc40f9827d01de 0x3be36c86e48077)))) (q (q (q (w 0x12a437681db0256 0x17f20b1c32900d6 0x68621e8381051e 0x3e40b186130c16) (w 0x41c07d8431012e 0x23c204bc11104ee 0x35c27884fb0a4e 0xe9206bc1a705a6)) (q (w 0x7bc0e484fd0426 0x35c1fc80970302 0xae42a88277056a 0x7f40f984310062) (w 0x16c19e40978076 0xee04b803b00c6 0x185a04bc4030cb1 0x2b419b403b8076))) (q (q (w 0x3e6067824e81af 0xc601888c30075 0xf8201dc10713b1 0x33406f803f052a) (w 0x58e0f38238807f 0x19620d3c4fd0445 0x28400882d10342 0x1dac33c40a1879e)) (q (w 0x14dc3dc83f90142 0x4440d380030aa2 0x9dc08380fb0456 0x2861bb88a30062) (w 0x16ec19282970c19 0x140c109829d0ac6 0xd8413d838d056a 0xc405080030aa2))))) (q (q (q (q (w 0xae410e822b034e 0x183400180308143 0x180a018c0a1016e 0x844023405b80b6) (w 0xc461860e808f 0x183c48b82d68143 0x222c2a6851f1186 0x68627885e0820f)) (q (w 0x28605081070c19 0x41e32281ab0c79 0x13720d3c83b0b91 0xa6415786ff096a) (w 0x69c4b98245089a 0xf1417480e1053e 0x1b6421689310732 0x23fc45f887b10be))) (q (q (w 0x384085803b11f2 0x69e4db800f019a 0x44c1a483b700a1 0x58c30187390ba6) (w 0xc40c881b70276 0x102c1e180fe80a3 0x181a07fc2550952 0x3c18f81a70a22)) (q (w 0xacc29c4163936e 0x61c30141a78a66 0x23c0ca8254830f 0x69c1aa834107ee) (w 0x38406f890d11f6 0x1712047c3c5019a 0x38407d803b082e 0x1a920cac08f019a)))) (q (q (q (w 0xe440a841a7819a 0x4f42a880a70a62 0xdac27884f70096 0x24c443d830f06ea) (w 0x3a401880e10216 0x6544db80cd07de 0x23a025c163034e 0x12e02588fb092a)) (q (w 0x1ad402880ff0c05 0x9b430a85f30c26 0x6ac04e803b0e26 0x12c06680df0062) (w 0x3c01dc163063e 0x2464007404b936e 0xed410f85d680a3 0x23e40482c50182))) (q (q (w 0x17ca053c1f90369 0x2b400740c181fa 0x3f403085f281d3 0x22c407180c7001e) (w 0x30207ec0fb01ba 0xc4406580e100aa 0xc7202ac0fb01fa 0x4410740c18a9e)) (q (w 0xcc03f40cb8c82 0x12a430140fd80f2 0x546298823c81ff 0x180a0b1c4a70c05) (w 0x49c301419583ea 0x69e2508602824f 0x180a0dac4930c05 0x126c30141b78932)))))))) (q (q (q (q (q (q (q (w 0x73e0ff86028393 0x180a0e8c1eb0c05 0x19c30141db83d2 0x1ae035860280cf) (w 0x180a031c0630c05 0x17c301405780ae 0x4ae095860280bf 0x180a0aac1550c05)) (q (w 0x564301415782ae 0x57e0af860282b3 0x180a0aec15d0c05 0x4bc30141298252) (w 0x5fe0bf8602825f 0x180a0adc15b0c05 0x60430141838306 0x6260c486028303))) (q (q (w 0x5aa0c2c1850c05 0x5c409b416b82e2 0x1b60b8806c826f 0xcba0b8c2330311) (w 0x6ac32641e780d6 0x3a0f4c6530c96 0x21820f5c06301a2 0x14444d341ef8726)) (q (w 0xf5c050865483e7 0x6540e8819683eb 0x1ac07f833083f3 0x21401c808283fb) (w 0xa14280855a8073 0x152c05e82450496 0x1962042c50f02ba 0x23fc45641ff8022)))) (q (q (q (w 0x33c2888245008a 0x87602d803a808b 0xe9c45f887b0185 0xc9a061c0cf0a22) (w 0x19c087421f8256 0x27da111c0df01ba 0xd5c040422580c6 0x73c0c483330086)) (q (w 0x10e1c7833b01fe 0x1dc2040c8ab117d 0x4be0da844f025e 0xea0dac2e50f01) (w 0xee1d38009114e 0x23e447d84950d39 0xdcc2dc41cf874e 0x12c417d81cf085a))) (q (q (w 0x241d3821c839f 0x21c0ae86f4843b 0x85c0fc4087819e 0x24120f9c1f30312) (w 0xb9411842038406 0x51c4e783888473 0x15240b1851e847b 0x9561b789d0849f)) (q (w 0x9de059812b0455 0x72040c3a70101 0x5740f5401d8042 0x6b409682148043) (w 0x5bc0c341ad8522 0x24c0c4416f8316 0x62a049c2450496 0x643624195832a))))) (q (q (q (q (w 0x24c0c340198036 0x24e0bf81a88037 0x56c0ae82571321 0x29c2be83590496) (w 0xad422681050972 0x29e06785110466 0x1d0c0bc804d03c9 0x9b41ae809f02ca)) (q (w 0x4644c9813f04ea 0x136102811f0b46 0x46405484030ea9 0x11ec19a82fc820b) (w 0x13a43fc88b30b6e 0x1d241df82810abe 0x9d41368755022e 0x5c208bc0a90292))) (q (q (w 0x17e02f80ff02b6 0xf40cb81270315 0x9fc13c403d82ae 0x1b3c0ba8098823f) (w 0x263a09fc4b105f2 0x7ac007879104aa 0x29a0abc05b00c6 0x5543f182ab0126)) (q (w 0xffa049c511019e 0x60427e844d055a 0x55c049824b1362 0x7dc06785110636) (w 0x12a049c233001a 0x12e1d3806b050e 0x29e17d848f027d 0xde0db8159006d)))) (q (q (q (w 0x119447e838512d9 0x226412f84f903f2 0x4fe0d384b10d9e 0x23ec0c681cb00ed) (w 0x10ac18682cd088a 0x5960bb864c80ef 0x135c26e891f03f1 0x12c4005813282eb)) (q (w 0x69c096846c82f3 0xf601e818282ff 0x4a609484b506c5 0x60e02d8063001d) (w 0x2b4126418d8432 0x15c0c040c7818e 0x34c1b8405782b6 0x49c0ca40d382b6))) (q (q (w 0x6560e8818a8303 0x5ba0e5c101058d 0x142024c1870092 0xc1c0e481e705ba) (w 0x6220afc30b02be 0x5660db81d102b2 0x86a009c01302f5 0xe541b4417b819e)) (q (w 0x14bc01f80d8830f 0x1b6201fc319016e 0x1ac08483e1136e 0x38a084c3a7019e) (w 0x1ca403389b70ebe 0x2dc479418981f6 0x3440c141e5874e 0x3460db815d03e6)))))) (q (q (q (q (q (w 0x23443aa81230291 0x10cc13280010152 0x16fc436858b0e6a 0x1d9420d842105c6) (w 0x157a000c60b0c1a 0x1e42bb83bf0032 0x28c102803312f6 0x3ec0fb86088247)) (q (w 0x7ae00081010c0e 0x53a000c00101e2 0x3f41df839f04ea 0x3c60548749037e) (w 0x3c207ec2c10671 0x43058421079e 0x18340f5834303d6 0x130c178879e8003))) (q (q (w 0x99c18a40f193ba 0x1b420a7c2bf0222 0xb04136804f0282 0xefc0a4807f09ca) (w 0x106c05481130e92 0x15040e18014809f 0x524272868504da 0x13c05481130e92)) (q (w 0x420188f50642 0x197c0a7864a802b 0xefc3aa8149009f 0x25c1c1810511ea) (w 0xefa00ac001002a 0x2a4089874901fa 0x541e784030642 0x13c1df407f8002)))) (q (q (q (w 0x41447781bf0d8a 0x5403f80970706 0xa940c740158002 0x185c1eb8614809f) (w 0x25e0e2816a80ff 0xd1207ec5090c2d 0x6cc01c808300f6 0x7b415d844d0362)) (q (w 0xe62ac8397021a 0x6d203dc0af0305 0x2942bd4083816a 0x1da04fc205013e) (w 0xc040fe40778992 0xe1c43c40a5870e 0x2d624b833b028a 0x21ea086c50b0c7d))) (q (q (w 0x37a089c00f019a 0x35411240bb8176 0x6a06ac11f0276 0x6dc0ae824b031a) (w 0xc336413b8a1e 0xe610080388283 0x51630b88df03e9 0x185a0a7c0a10c95)) (q (w 0x185c0b1851f0a92 0x185c4f881f482c7 0x63607e860f083e 0x2840c6850b0c75) (w 0x432050c1630c2e 0x4361eb866b0e4a 0x185c2a486d50c0d 0x58c03f8725031b))))) (q (q (q (q (w 0x1fe07e860f0142 0x7a425281a10a2d 0x9440a781f50a92 0x27ec0b140a18c2e) (w 0x1fc0b180a1028a 0xa0c308407f831a 0x183c001807f01fa 0xcc4f1407f81fa)) (q (w 0x3f628683468143 0xb520a2c4e513b5 0x53e28889c103c6 0x58e33380010cc9) (w 0x4fe2a78099027d 0x201c435837d0b7d 0x67c362418d8646 0x4040c6418f8e26))) (q (q (w 0x1db41b583e4831b 0x1324186813d09be 0x244a017c50d005e 0xa9a0ccc26f0332) (w 0x404138818d13ca 0x6860b28666833f 0x28614680a10e35 0x2c409e84170e09)) (q (w 0x1972058c28d0e36 0x196a0bbc64b02ee 0x11e42a041b183fe 0x10ea0a1c4c50286) (w 0x8a0b9c41d02e6 0xc7c3c2800f05be 0x4bc09483a7032e 0x14342278037054a)))) (q (q (q (w 0x1ac0f74023827e 0x1e144b84037836e 0x18fa094c3a7063e 0xdc31e8645004e) (w 0x27c482402781a2 0xde1468033040a 0x3041c282671379 0x4a401b8026813f)) (q (w 0x4be0ce863a804f 0x2541a081c70181 0x1dc097812902ca 0x183c01380d10a9e) (w 0x8a013c6110c2a 0x1854307802702be 0x1e00380238c22 0x382013c01100fd))) (q (q (w 0x1ba03dc0dd00f6 0x1fc01183cf000e 0x79c16d8050800f 0x8e0e4830703aa) (w 0x86067802101bd 0xe9c18f87850c0e 0x1e1401040d18c1e 0x214065402185c2)) (q (w 0x11bc00383cf083e 0xd3a042c07f01a2 0x237c00340d1874e 0x1824042c08508de) (w 0x172401787008253 0xe9c11981b70aa2 0x9c307821d0f0a 0x3540c5402f8252))))))) (q (q (q (q (q (q (w 0x1ac0e482330aa2 0x4a401781ab0046 0x8431d4023846a 0x18c2ea40218c9e) (w 0x840db813b02e2 0x57404280270046 0xbe01380230c82 0x8cc0c188470315)) (q (w 0x125443d80c9036e 0x3f43c283c9078e 0x11bc01783a7043a 0x21401380230042) (w 0x66c0a286708043 0x9a408880a1046e 0xcc0b180ab011a 0x884146819901ca))) (q (q (w 0x1c21881b702c2 0x74a011c02108de 0x61405081d70382 0x1e4091811104d2) (w 0x39409e8665011a 0x88414681990e32 0x1c011806b0392 0x8e102802108de)) (q (w 0x72418380b10c11 0x1c01080230002 0x841d6402388de 0xac119818a805f) (w 0x72418381e70dca 0xbc000815f00d6 0x8423780070046 0xce2a880a68047)))) (q (q (q (w 0xafc14980a9077d 0x21c183863f03ce 0x8c01780010392 0x1e23780070042) (w 0x26fa010c0270c1d 0x841d64023839a 0xf3c01b8608804f 0xda017c607004e)) (q (w 0x12c0134079879e 0x53400c85608097 0x28c27483bf0b3a 0x1d24054818f04da) (w 0x12c30681bf0806 0x1c30a82050296 0x17cc03382ee8097 0x47c1bd8381004a))) (q (q (w 0xfe41198551087a 0x182c1e387810312 0x41d3821d0f0a 0x9601780270096) (w 0x9c025c19d0c21 0x96303802f004a 0x1d94021892710e9 0x294306810f03c2)) (q (w 0x3ec2888109019e 0x9c012806b1372 0x80c124402f8862 0x9c4021c2a7050a) (w 0x3ec04e802f0d52 0x144403589b901be 0xbe0138025019e 0x43c0ed846100ad))))) (q (q (q (q (w 0x217c1e2829b05d2 0x1e54498801b042e 0x89443d815702b6 0x95c061877b117e) (w 0x10c400083a700f6 0x940678511000e 0x4940c14001804e 0x940678511000e)) (q (w 0x274021401b804e 0x14444dc80df01f6 0x10e0138025019e 0x15e01780010c21) (w 0x6c35482710085 0x9c01280cf00ae 0x6a2000c02f0002 0x24415582490562))) (q (q (w 0x3fc0f9818b02aa 0x37c4dc85110466 0xbe02f80cf00d6 0x1144dc82b10125) (w 0x9c003807f005e 0xbc0ab8001004a 0x40138025000e 0x26e4035801a800f)) (q (w 0x401280270216 0x1340f44001800e 0x1e00082710b9a 0x1c4c1138119020d) (w 0xc6c00083b3000e 0x4e43264007813a 0x237c326401b8c7e 0x641a940258c7e)))) (q (q (q (w 0x10f41df84210c76 0x100c3b288f507f6 0xc6c0038025020a 0x37c04e80e101f6) (w 0x235430340078002 0xcac1b589308033 0xc1c2e582db114a 0x2f400c8608804b)) (q (w 0x43c06e4007800e 0x45a00cc0c9015e 0x18ec27684e9029a 0x157420181050caa) (w 0x6400d80a911ea 0x1a418d8001079e 0x19402e800f1232 0x2003c611000e))) (q (q (w 0x9cc0cf401985fe 0x403c863d0202 0x1942003c0070c12 0x1c1e78643006e) (w 0x22940f886d8800f 0x1dec216893107ea 0x21ec45f88590f0a 0x6e28880cf074e)) (q (w 0x4041e3809d0031 0x20401683a71262 0x144406783a710f6 0xf1a00cc01b0ef6) (w 0x9e3c2801b9262 0x21ec3bd801905c2 0x1c28880cf074e 0x23d430640078c12)))))) (q (q (q (q (q (w 0x1e3088609000e 0x6600081d900a5 0x1412017c0370c0d 0x8641d7842b11b2) (w 0xde2888791131e 0x3aa021c0f70001 0x3c0f880370a52 0xb406d871500c2)) (q (w 0x2a438789e70c26 0xb3c00089710c1a 0xde13880cf0a22 0x18340a483f90115) (w 0x2743878613029e 0x10c2d985f3006e 0x401782710032 0x1e3048007079e))) (q (q (w 0x2ea00cc06500a1 0xbe066805d0356 0x1e0415f87390c25 0x20ec26940378002) (w 0x46441789e7095a 0x1c14f80010c8a 0x11635a86128087 0xb401b809d0086)) (q (w 0x40a1802f03be 0xc2406683dd082e 0x1854066805d0176 0xa8c1208748805b) (w 0x181c00081470c1a 0x2017c3cf0356 0x1e143c04037808a 0x1ce415f81050c7e)))) (q (q (q (w 0x401780370c8a 0xb6308802d0c2a 0xdcc0b6807105d5 0x75443e81e110be) (w 0xc1c2868009019a 0x122408c8448805f 0x2f43b6813d0c26 0xcbc0f082bf05ba)) (q (w 0x14340008497016a 0x24640078025060e 0xb4303802f0032 0x3200cc007033a) (w 0x1fc00c80070636 0x13dc04d87b8801b 0x1e14040800f09e2 0xdc05e81cf0106))) (q (q (w 0xe9c0ce8001035e 0x3400385510b92 0x5430640198c2a 0x184400c800d004b) (w 0x663038007033a 0x3c041804d0c25 0x4003829f0192 0x21ec00d80d0805b)) (q (w 0xe9c18f87850a1a 0xe9c18f802d0032 0x1a00dc4310032 0x19a200dc01b0096) (w 0x42a880a7009a 0x54003829f0032 0x19d200ac01b001a 0x23a016c19d0066))))) (q (q (q (q (w 0xa7c0bb802d0aa2 0x64000800d000e 0x540d080150036 0x181c003829f0036) (w 0xec43d8026802b 0x33c28883a70ef6 0x340038431004a 0x1b200cc611002a)) (q (w 0x1ea407082590072 0x3400080190216 0x600a80cf000e 0x82003c0110c1d) (w 0x6ac309400d8002 0x41d640158c16 0x98c47e4001801a 0x36000812d034e))) (q (q (w 0x1ca00cc28d0479 0x201c0c6801b84d6 0x5421e837f0236 0x12541ad83f90202) (w 0x3430480010632 0x401880b708a6 0x6b41dd8112801b 0xe9c0d580b7025a)) (q (w 0x19da00ac0010472 0x3432886430032 0x542058305009e 0x40188319092a) (w 0xc340b3800e801b 0x1200ac50d063e 0x342888021819e 0x157a006c001016e)))) (q (q (q (w 0xd42bb81dd0026 0xbdc1058089018a 0x209426287190486 0xa340a984c3028e) (w 0x1e00680068027 0x36000854902f9 0x1e00381ab0c2e 0x96000822d10cd)) (q (w 0x428880b70041 0x74401e80e88043 0x98c123822d0052 0x12c447e817f04b6) (w 0x9e00081a7025a 0xa6007806302dd 0x2464165802f001d 0xb6000849f089e))) (q (q (w 0xbf4062857f0b79 0x130c238820d1056 0x4c41287190486 0x4e146814702a6) (w 0x1984080818d0411 0x216c0cb402f8026 0x201c08d801a8067 0x6e080818d0646)) (q (w 0x6430a403581e2 0xb63038431005a 0xde2588363005d 0x5e426582470065) (w 0xdc098802f0132 0x401680070962 0xa4c190801a805f 0x1c016802f0c7a))))))))) (q (q (q (q (q (q (w 0x182200dc60f004e 0x6c016c0010062 0x16c0ca82468037 0x8dc47e802904b6) (w 0x40968365034e 0x270c07282e68053 0x1c94173848f051a 0xa41e78007041e)) (q (w 0x6c00381410036 0xf3c0188220805f 0xbc00d8001000e 0x64141401b840e) (w 0x193400d86670052 0xbe00080070062 0x65c26581790379 0xbd4003854f004a))) (q (q (w 0xbc33580338002 0x1c33382c30cda 0x410a402f8036 0xe60008228806f) (w 0x2b201dc0010455 0x4059403d8002 0x11600082108087 0x8b2025c0010425)) (q (w 0x4366404d8002 0x146000822e809f 0x8fa029c0010461 0x412340578002) (w 0x17e00083a480b7 0xc0a030c001017d 0x418b40638002 0x19e000831880cb)))) (q (q (q (w 0xd7a034c001056d 0x4002406d8002 0x1c600083aa800b 0x221a039c0010739) (w 0x405b40798002 0x2e000800a80f7 0xd3203fc0010265 0x400f40838002)) (q (w 0x2160008326803f 0x102043c00101b1 0x417a40418002 0x22e00083048113) (w 0x542046c0010621 0x4018408f8002 0x24600080d68063 0x4aa023c001008d))) (q (q (w 0x402a40938002 0x266000812680ab 0x9da04dc00101f1 0x4063409d8002) (w 0x28e00081808143 0x34a053c0010241 0x410f40a98002 0xfe000803e8157)) (q (w 0x5ea056c00103c9 0xc00940018002 0xc43048029005e 0x6e00d86108053) (w 0x65a019c0330c29 0x1c044807f0996 0x1fc019867e80ff 0x153c307802502d2))))) (q (q (q (q (w 0xa401780030962 0xf9c2a2401b8036 0x6c30340298a46 0x6e40ef805e8037) (w 0x1b42ea80a10136 0x9400d8511008a 0x16408740258a9e 0x28400781b906da)) (q (w 0x6c288804500da 0x182a017c29f093e 0xbc0138611006a 0x2e00d800b0c2a) (w 0x183c005829f0049 0xc003860c8017 0x1d2003c02d0016 0x43c0b580970322))) (q (q (w 0x2e1de805d0d5a 0x64c12e81370081 0x1c03380630762 0x23ec1ba800a8037) (w 0xe1c00d800f019a 0x2e056807b00ca 0x43c01c838b011d 0x247c04080e109ee)) (q (w 0x74029802b0012 0x102c24a800b10c6 0x1c03d83a700ce 0x13341c581748013) (w 0x1342978531021e 0x7c04e80e300b6 0x1ec1d380a510c6 0x6e0038067092a)))) (q (q (q (w 0x23c071838b021d 0x218c48f8087003e 0x6c004800b019a 0x1ec033840b092a) (w 0x43a004c007074e 0x38c1b584dd026a 0x7c08a804d0a62 0x1324186803f010e)) (q (w 0x24286831f002a 0xe9c03d8067092a 0x125c0c340098c1e 0x26004860c8017) (w 0x63449082d90551 0x183200ac28d0202 0x2630780090042 0x1ac04e809101dd))) (q (q (w 0x182a00dc0ff000e 0xa2400d8015802a 0x2c00a401b8766 0x40c00985f30c2a) (w 0x24303828d0036 0x10c36c89748013 0x3fc03580df007a 0x8ec129400b800e)) (q (w 0x3d44ed84e50d0a 0x4e14684070052 0x29c4bd85750b09 0xa3c27683a10346) (w 0xb141dc83bf0ada 0x2430840138026 0x2640cb40098c12 0xf4031803b04c2)))))) (q (q (q (q (q (w 0x26c02d809d001e 0x5628880a90002 0x184028878d026d 0xa1400a82a704ce) (w 0x15428880450002 0x183c3048009000e 0x26049800e8003 0x12000c0310001)) (q (w 0x14240004005819e 0x3e05c80018c1e 0xf3c110828d0045 0x3e0078001083e) (w 0x16c0cb804b00e5 0x560db81590146 0x1ac30088710cc5 0x19fc0808015002e))) (q (q (w 0x3c20f80110cae 0x39200ac0070002 0x884335828d036e 0x3c00a8001079e) (w 0x12ba007c0010006 0x1e43778835023a 0x1f4176832d057e 0xdec2c485930bba)) (q (w 0x3fc03585c30b36 0x6c40e589830876 0x107c22582c902e6 0x32c16880550006) (w 0x175200ac007079e 0x23412580370126 0x1bc023815d0a1e 0x32c0738045002a)))) (q (q (q (w 0x88a00ac003079e 0x13c32480ab0baa 0x400180150cda 0xe2007c24f001e) (w 0xf1422b85030222 0xbcc29c82bf095a 0xa341a5852109c6 0x107c4fc86bb0202)) (q (w 0x44001804f0cfa 0xf3200ac0070002 0x15c09b802b0f6a 0x19240228055010a) (w 0x4432b804f002a 0x4001800f083e 0xa2c3264011800e 0x400780030022))) (q (q (w 0xc48d800c8007 0xf3c1b3810c801b 0x40078003001a 0x1844018800300d2) (w 0xe04f83408003 0x302003c0070c25 0xd04079844701da 0x7ec0d2400d834a)) (q (w 0x26c00280710106 0x1628880010a9e 0xc2402480c90011 0x7f407f806b0016) (w 0x183a004c1bb0726 0x182a005c0010116 0x10c4004860d0026 0x26000828d046a))))) (q (q (w 0x25403b81b70005 0x2c000854f0012 0x1dc0064003800e 0x642a780950c2a) (w 0x183c001828d0002 0xc00286068007 0x2001c02d0c1e 0x183cf0506)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  intro h12 h14 h15 h28 h44 h52 h58 h59 h62 h63 h64 h76 h79 h92 h108 h120 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u126 := (R (R (R Z3979 u15 15) u62 62) u79 79)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2675781 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z1228 120),Z2340,Z3915⟩,⟨Z402,(R u126 Z1544 126),Z2639,Z402⟩,⟨(R u14 Z793 14),Z1796,(R u121 Z2943 121),(R u14 Z793 14)⟩,⟨(R Z1036 u92 92),Z2029,Z3446,(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u63 Z2390 63),Z4023⟩,⟨(R u14 Z466 14),Z1608,(R u120 Z2686 120),(R u14 Z466 14)⟩,⟨(R Z904 u17 17),(R (R (R Z1839 u44 44) u52 52) u164 164),Z3105,(R Z904 u17 17)⟩,⟨(R u21 Z1082 21),(R u57 Z2074 57),Z3525,(R u21 Z1082 21)⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2484 u108 108),Z4055⟩,⟨Z532,Z1723,Z2806,Z532⟩,⟨Z942,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z942⟩,⟨(R u21 Z1142 21),Z2152,Z3663,(R u21 Z1142 21)⟩⟩,⟨⟨(R u76 Z178 76),(R u85 Z1487 85),Z2583,Z4107⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1756,(R u120 Z2911 120),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨Z979,(R u37 Z1961 37),Z3321,Z979⟩,⟨Z1196,(R Z2220 u108 108),Z3817,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u57 Z1245 57),(R u126 Z2358 126),(R (R Z3966 u15 15) u79 79)⟩,⟨(R u1 Z420 1),(R u63 Z1557 63),Z2644,(R u1 Z420 1)⟩,⟨(R u76 Z821 76),Z1800,(R u121 Z3028 121),(R u76 Z821 76)⟩,⟨(R Z1040 u92 92),(R u120 Z2045 120),Z3491,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z70 65),Z1320,Z2409,Z4027⟩,⟨(R u14 Z478 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2692 120),(R u14 Z478 14)⟩,⟨Z922,(R Z1865 u108 108),(R u126 (R u121 Z3138 121) 126),Z922⟩,⟨(R u85 Z1103 85),(R u121 Z2096 121),Z3608,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1390 u92 92),Z2488,Z4062⟩,⟨(R u76 Z542 76),Z1728,(R u120 Z2838 120),(R u76 Z542 76)⟩,⟨Z946,(R u37 Z1911 37),(R u126 (R u120 Z3301 120) 126),Z946⟩,⟨(R u85 Z1166 85),(R (R Z2167 u108 108) u122 122),Z3670,(R u85 Z1166 85)⟩⟩,⟨⟨(R u76 Z185 76),Z1501,(R Z2591 u122 122),Z4116⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R Z1761 u97 97),(R u57 Z2926 57),(R (R (R Z666 u69 69) u78 78) u79 79)⟩,⟨(R Z983 u81 81),(R u101 Z1985 101),Z3326,(R Z983 u81 81)⟩,⟨Z1214,(R u37 Z2284 37),Z3824,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1265 121),(R u126 Z2369 126),(R (R Z3972 u15 15) u79 79)⟩,⟨(R u65 Z440 65),(R u63 Z1566 63),Z2676,(R u65 Z440 65)⟩,⟨Z883,Z1810,(R u121 Z3041 121),Z883⟩,⟨(R u85 Z1060 85),(R u120 Z2051 120),Z3500,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1339 u122 122),Z2435,Z4038⟩,⟨Z495,Z1642,(R u126 (R u120 Z2790 120) 126),Z495⟩,⟨Z927,(R Z1869 u108 108),(R u126 Z3204 126),Z927⟩,⟨(R u85 Z1110 85),(R u121 Z2109 121),Z3639,(R u85 Z1110 85)⟩⟩,⟨⟨Z153,(R u21 Z1449 21),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4070⟩,⟨Z554,(R Z1734 u33 33),(R (R Z2858 u117 117) u127 127),Z554⟩,⟨(R Z959 u17 17),(R u101 Z1933 101),(R u126 (R u120 Z3305 120) 126),(R Z959 u17 17)⟩,⟨(R u85 Z1170 85),Z2188,Z3752,(R u85 Z1170 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u14 Z1512 14),Z2606,Z4125⟩,⟨(R u14 Z684 14),Z1771,(R u121 Z2935 121),(R u14 Z684 14)⟩,⟨Z989,(R u101 Z1996 101),Z3359,Z989⟩,⟨(R u120 Z1218 120),(R u101 Z2311 101),Z3868,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1277 121),Z2383,Z4017⟩,⟨(R u65 Z447 65),Z1584,(R u120 Z2680 120),(R u65 Z447 65)⟩,⟨Z898,(R Z1817 u97 97),(R (R Z3100 u92 92) u122 122),Z898⟩,⟨(R u21 Z1077 21),Z2059,Z3517,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z115 65),Z1355,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4047⟩,⟨Z505,Z1656,(R u126 (R u120 Z2794 120) 126),Z505⟩,⟨(R Z933 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u126 (R Z3209 u122 122) 126),(R Z933 u81 81)⟩,⟨(R u21 Z1130 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3645,(R u21 Z1130 21)⟩⟩,⟨⟨Z174,(R u85 Z1475 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4103⟩,⟨(R u76 Z596 76),Z1752,(R u120 Z2907 120),(R u76 Z596 76)⟩,⟨Z969,(R u101 Z1940 101),(R u120 Z3310 120),Z969⟩,⟨Z1187,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3773,Z1187⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R u126 Z1530 126),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4138⟩,⟨(R (R u14 Z695 14) u142 142),Z1782,(R u121 Z2939 121),(R (R u14 Z695 14) u142 142)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2009,Z3425,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u120 Z1223 120),Z2329,Z3903,(R u120 Z1223 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1235,(R u14 Z2342 14),(R (R Z3963 u15 15) u79 79)⟩,⟨Z403,(R Z1547 u78 78),Z2641,Z403⟩,⟨Z797,Z1797,(R u121 Z2944 121),Z797⟩,⟨(R Z1037 u92 92),(R Z2034 u56 56),Z3470,(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u63 Z2394 63),Z4024⟩,⟨Z469,Z1614,Z2689,Z469⟩,⟨(R Z906 u17 17),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u63 (R u57 Z3117 57) 63),(R Z906 u17 17)⟩,⟨(R u21 Z1083 21),(R u57 Z2076 57),Z3545,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2485,Z4056⟩,⟨(R (R Z533 u12 12) u15 15),Z1724,(R u63 Z2823 63),(R (R Z533 u12 12) u15 15)⟩,⟨Z943,(R u37 Z1906 37),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z943⟩,⟨(R u21 Z1144 21),Z2161,Z3665,(R u21 Z1144 21)⟩⟩,⟨⟨(R u76 Z181 76),(R u85 Z1488 85),Z2586,Z4111⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1757,(R u57 Z2923 57),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z980,(R u37 Z1969 37),Z3322,Z980⟩,⟨Z1199,(R Z2221 u108 108),Z3820,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1248 57),(R u126 Z2361 126),(R (R Z3969 u15 15) u79 79)⟩,⟨(R Z429 u137 137),Z1558,Z2645,(R Z429 u137 137)⟩,⟨(R u76 Z822 76),Z1801,(R u121 Z3029 121),(R u76 Z822 76)⟩,⟨(R Z1041 u92 92),(R u120 Z2047 120),Z3495,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1336 u92 92) u122 122),Z2413,Z4031⟩,⟨Z479,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2697,Z479⟩,⟨Z923,(R Z1866 u108 108),(R u121 Z3150 121),Z923⟩,⟨(R u85 Z1106 85),(R u121 Z2100 121),Z3613,(R u85 Z1106 85)⟩⟩,⟨⟨Z139,(R Z1391 u92 92),(R u57 Z2490 57),Z4067⟩,⟨(R u76 Z546 76),Z1729,(R u120 Z2839 120),(R u76 Z546 76)⟩,⟨Z954,(R u37 Z1912 37),(R u126 Z3302 126),Z954⟩,⟨(R u85 Z1167 85),(R Z2168 u122 122),Z3689,(R u85 Z1167 85)⟩⟩,⟨⟨(R u76 Z187 76),(R u14 Z1503 14),(R Z2592 u122 122),Z4117⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R Z1763 u97 97),(R u57 Z2927 57),(R (R (R Z668 u69 69) u78 78) u79 79)⟩,⟨(R Z984 u81 81),(R u101 Z1986 101),Z3327,(R Z984 u81 81)⟩,⟨(R u120 Z1215 120),(R u37 Z2287 37),Z3825,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1268 121),(R u126 Z2372 126),(R (R Z3973 u15 15) u79 79)⟩,⟨(R u65 Z441 65),(R u63 Z1571 63),Z2677,(R u65 Z441 65)⟩,⟨Z894,Z1811,(R Z3050 u127 127),Z894⟩,⟨(R u85 Z1062 85),(R u120 Z2054 120),Z3501,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1340 u92 92) u122 122),Z2437,Z4041⟩,⟨(R u76 Z499 76),Z1648,(R u120 Z2791 120),(R u76 Z499 76)⟩,⟨Z929,(R Z1870 u108 108),(R u126 (R Z3205 u122 122) 126),Z929⟩,⟨(R u85 Z1111 85),Z2117,Z3641,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z163 u12 12),(R u21 Z1452 21),Z2541,Z4071⟩,⟨Z558,(R Z1735 u33 33),(R u120 Z2898 120),Z558⟩,⟨(R Z962 u17 17),(R u101 Z1936 101),(R u126 Z3306 126),(R Z962 u17 17)⟩,⟨(R u85 Z1171 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3756,(R u85 Z1171 85)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u14 Z1514 14),Z2610,Z4126⟩,⟨(R u14 Z687 14),Z1773,(R u121 Z2936 121),(R u14 Z687 14)⟩,⟨Z992,(R u101 Z1998 101),Z3384,Z992⟩,⟨Z1219,(R u101 Z2313 101),(R (R Z3897 u15 15) u79 79),Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1280 121),(R u63 Z2385 63),Z4018⟩,⟨Z455,(R (R Z1603 u79 79) u127 127),Z2683,Z455⟩,⟨Z901,Z1818,(R (R (R Z3101 u92 92) u108 108) u122 122),Z901⟩,⟨(R u21 Z1078 21),Z2064,Z3519,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1358,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4050⟩,⟨(R Z510 u78 78),(R Z1657 u92 92),(R u120 Z2795 120),(R Z510 u78 78)⟩,⟨(R Z934 u81 81),(R u101 Z1889 101),(R u126 (R Z3210 u122 122) 126),(R Z934 u81 81)⟩,⟨(R u21 Z1131 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3649,(R u21 Z1131 21)⟩⟩,⟨⟨(R u76 Z175 76),(R u85 Z1478 85),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4104⟩,⟨(R (R u76 Z613 76) u108 108),Z1753,(R u120 Z2908 120),(R (R u76 Z613 76) u108 108)⟩,⟨Z970,Z1958,Z3317,Z970⟩,⟨Z1188,(R Z2217 u108 108),Z3774,Z1188⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u126 Z1533 126),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4141⟩,⟨Z777,Z1785,(R u121 Z2940 121),Z777⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2011,Z3427,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u120 Z1224 120),Z2330,Z3906,(R u120 Z1224 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1239 57),(R u14 Z2344 14),(R (R Z3964 u15 15) u79 79)⟩,⟨Z405,Z1553,Z2642,Z405⟩,⟨(R (R Z802 u12 12) u15 15),Z1798,(R (R u121 Z2945 121) u122 122),(R (R Z802 u12 12) u15 15)⟩,⟨Z1038,(R Z2035 u56 56),Z3488,Z1038⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u63 Z2399 63),Z4025⟩,⟨(R u14 Z476 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2690 120),(R u14 Z476 14)⟩,⟨(R Z908 u17 17),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u63 (R u57 Z3118 57) 63),(R Z908 u17 17)⟩,⟨(R u21 Z1085 21),(R u57 Z2080 57),Z3557,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1388 u92 92),(R Z2486 u108 108),Z4057⟩,⟨(R (R Z534 u12 12) u15 15),Z1726,(R u63 Z2824 63),(R (R Z534 u12 12) u15 15)⟩,⟨Z944,(R u37 Z1907 37),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z944⟩,⟨(R u85 Z1156 85),(R (R Z2164 u108 108) u122 122),Z3666,(R u85 Z1156 85)⟩⟩,⟨⟨(R u76 Z182 76),Z1496,(R Z2588 u122 122),Z4114⟩,⟨(R (R Z644 u5 5) u15 15),Z1758,(R u57 Z2924 57),(R (R Z644 u5 5) u15 15)⟩,⟨Z981,(R u37 Z1970 37),Z3323,Z981⟩,⟨(R Z1206 u56 56),Z2222,Z3821,(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1251 57),Z2366,(R (R Z3970 u15 15) u79 79)⟩,⟨(R u65 Z434 65),(R u63 Z1560 63),Z2646,(R u65 Z434 65)⟩,⟨Z823,Z1808,(R u121 Z3039 121),Z823⟩,⟨(R u21 Z1044 21),(R u120 Z2049 120),Z3496,(R u21 Z1044 21)⟩⟩,⟨⟨Z88,(R (R Z1337 u92 92) u122 122),(R (R Z2432 u79 79) u127 127),Z4034⟩,⟨(R u76 Z488 76),Z1635,Z2753,(R u76 Z488 76)⟩,⟨Z924,Z1867,(R u126 Z3193 126),Z924⟩,⟨(R u85 Z1107 85),(R u121 Z2102 121),Z3632,(R u85 Z1107 85)⟩⟩,⟨⟨Z147,(R Z1392 u92 92),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4068⟩,⟨(R u76 Z547 76),Z1730,(R u120 Z2842 120),(R u76 Z547 76)⟩,⟨Z956,(R u37 Z1913 37),(R u126 Z3303 126),Z956⟩,⟨(R u85 Z1168 85),(R (R Z2169 u108 108) u122 122),Z3690,(R u85 Z1168 85)⟩⟩,⟨⟨Z190,(R u14 Z1506 14),(R Z2593 u122 122),Z4121⟩,⟨(R u14 Z681 14),Z1765,(R u57 Z2928 57),(R u14 Z681 14)⟩,⟨(R Z985 u81 81),(R u101 Z1987 101),Z3328,(R Z985 u81 81)⟩,⟨Z1216,(R u37 Z2296 37),Z3854,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1271 121),(R Z2377 u78 78),(R (R Z3974 u15 15) u79 79)⟩,⟨(R u65 Z443 65),(R Z1574 u15 15),(R u120 Z2678 120),(R u65 Z443 65)⟩,⟨Z896,(R Z1813 u97 97),Z3052,Z896⟩,⟨(R u85 Z1066 85),(R u120 Z2056 120),Z3505,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1341,Z2439,Z4042⟩,⟨(R u76 Z500 76),(R Z1654 u92 92),(R u120 Z2792 120),(R u76 Z500 76)⟩,⟨(R Z930 u81 81),(R u37 Z1873 37),(R u126 (R Z3206 u122 122) 126),(R Z930 u81 81)⟩,⟨Z1128,Z2124,Z3642,Z1128⟩⟩,⟨⟨(R u76 Z172 76),(R u21 Z1458 21),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4072⟩,⟨(R Z564 u79 79),Z1749,(R u120 Z2901 120),(R Z564 u79 79)⟩,⟨Z967,(R u101 Z1937 101),(R u120 Z3307 120),Z967⟩,⟨Z1180,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3765,Z1180⟩⟩,⟨⟨Z333,(R u14 Z1517 14),Z2613,Z4133⟩,⟨(R u14 Z690 14),Z1774,(R u121 Z2937 121),(R u14 Z690 14)⟩,⟨Z995,(R u101 Z1999 101),Z3422,Z995⟩,⟨(R u120 Z1221 120),(R u101 Z2317 101),Z3901,(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1288,Z2387,Z4019⟩,⟨Z459,(R (R Z1605 u79 79) u127 127),(R u120 Z2684 120),Z459⟩,⟨Z902,Z1819,(R (R (R Z3102 u92 92) u108 108) u122 122),Z902⟩,⟨(R u21 Z1080 21),(R u57 Z2067 57),Z3521,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4053⟩,⟨Z512,(R Z1658 u92 92),(R u126 Z2796 126),Z512⟩,⟨Z936,(R u101 Z1891 101),(R u63 Z3227 63),Z936⟩,⟨(R u21 Z1133 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3651,(R u21 Z1133 21)⟩⟩,⟨⟨(R u76 Z176 76),(R u85 Z1481 85),Z2579,Z4105⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z1754,(R u120 Z2909 120),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨Z971,(R u37 Z1959 37),Z3318,Z971⟩,⟨Z1193,(R Z2218 u108 108),Z3810,Z1193⟩⟩,⟨⟨(R Z376 u136 136),(R u126 Z1539 126),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4145⟩,⟨(R u14 Z791 14),(R Z1787 u33 33),(R u121 Z2941 121),(R u14 Z791 14)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2016,Z3428,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u120 Z1226 120),(R u14 Z2333 14),Z3907,(R u120 Z1226 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u57 Z1242 57),(R u14 Z2347 14),(R (R Z3965 u15 15) u79 79)⟩,⟨(R u1 Z408 1),Z1554,Z2643,(R u1 Z408 1)⟩,⟨(R u76 Z820 76),Z1799,(R u121 Z3027 121),(R u76 Z820 76)⟩,⟨(R Z1039 u92 92),(R u120 Z2043 120),Z3489,(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2404 u15 15),Z4026⟩,⟨(R u14 Z477 14),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2691 120),(R u14 Z477 14)⟩,⟨Z920,Z1845,(R u126 (R u121 Z3137 121) 126),Z920⟩,⟨(R Z1102 u150 150),(R u121 Z2093 121),Z3560,(R Z1102 u150 150)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1389 u92 92),(R Z2487 u108 108),Z4058⟩,⟨(R u76 Z541 76),Z1727,(R (R Z2829 u53 53) u56 56),(R u76 Z541 76)⟩,⟨Z945,(R u37 Z1910 37),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z945⟩,⟨(R u85 Z1157 85),(R (R Z2166 u108 108) u122 122),Z3668,(R u85 Z1157 85)⟩⟩,⟨⟨(R u76 Z184 76),Z1500,(R Z2589 u122 122),Z4115⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R Z1760 u97 97),(R u57 Z2925 57),(R (R (R Z665 u69 69) u78 78) u79 79)⟩,⟨Z982,(R u37 Z1972 37),Z3325,Z982⟩,⟨Z1213,(R u37 Z2278 37),Z3823,Z1213⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1256 u17 17),(R u126 Z2367 126),(R (R Z3971 u15 15) u79 79)⟩,⟨(R u65 Z437 65),(R u63 Z1562 63),(R u120 Z2674 120),(R u65 Z437 65)⟩,⟨(R (R Z827 u78 78) u79 79),Z1809,(R u121 Z3040 121),(R (R Z827 u78 78) u79 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2050,Z3498,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1338 u92 92) u122 122),(R (R Z2434 u79 79) u127 127),Z4035⟩,⟨(R u76 Z489 76),Z1640,(R (R (R Z2777 u53 53) u56 56) u62 62),(R u76 Z489 76)⟩,⟨Z925,(R Z1868 u108 108),(R u126 Z3200 126),Z925⟩,⟨(R u85 Z1109 85),(R u121 Z2106 121),Z3635,(R u85 Z1109 85)⟩⟩,⟨⟨Z151,Z1393,(R u121 Z2516 121),Z4069⟩,⟨(R u76 Z548 76),Z1732,Z2851,(R u76 Z548 76)⟩,⟨(R Z957 u17 17),(R u101 Z1932 101),(R u126 (R u120 Z3304 120) 126),(R Z957 u17 17)⟩,⟨(R u85 Z1169 85),Z2170,Z3696,(R u85 Z1169 85)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1511,Z2594,Z4124⟩,⟨(R u14 Z683 14),Z1770,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u14 Z683 14)⟩,⟨(R Z988 u81 81),(R u101 Z1995 101),Z3351,(R Z988 u81 81)⟩,⟨(R u120 Z1217 120),(R u101 Z2304 101),Z3866,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1274 121),Z2382,(R (R Z3978 u15 15) u79 79)⟩,⟨(R u65 Z446 65),Z1580,(R u120 Z2679 120),(R u65 Z446 65)⟩,⟨Z897,(R Z1814 u97 97),(R (R Z3099 u108 108) u122 122),Z897⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u120 Z2057 120),Z3506,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z104 1),Z1352,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4043⟩,⟨(R u76 Z501 76),(R Z1655 u92 92),(R u126 (R u120 Z2793 120) 126),(R u76 Z501 76)⟩,⟨(R Z932 u81 81),(R u37 Z1879 37),(R u126 (R Z3207 u122 122) 126),(R Z932 u81 81)⟩,⟨Z1129,Z2135,Z3644,Z1129⟩⟩,⟨⟨Z173,(R u21 Z1467 21),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4076⟩,⟨(R u76 Z592 76),Z1750,(R u120 Z2906 120),(R u76 Z592 76)⟩,⟨Z968,(R u101 Z1938 101),(R u120 Z3308 120),Z968⟩,⟨Z1182,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3767,Z1182⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z1527,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4134⟩,⟨(R (R u14 Z692 14) u142 142),Z1775,(R u121 Z2938 121),(R (R u14 Z692 14) u142 142)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z2000 101),Z3424,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1222,Z2325,Z3902,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1305,(R u63 Z2388 63),Z4022⟩,⟨(R u14 Z465 14),Z1606,(R u120 Z2685 120),(R u14 Z465 14)⟩,⟨Z903,Z1822,(R (R (R Z3104 u92 92) u108 108) u122 122),Z903⟩,⟨(R u21 Z1081 21),(R u57 Z2070 57),Z3524,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2482 u108 108),Z4054⟩,⟨Z528,Z1712,(R u126 Z2797 126),Z528⟩,⟨Z941,(R u101 Z1895 101),(R u63 Z3231 63),Z941⟩,⟨(R u21 Z1140 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3661,(R u21 Z1140 21)⟩⟩,⟨⟨Z177,(R u85 Z1482 85),Z2580,Z4106⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1755,(R u120 Z2910 120),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z972,(R u37 Z1960 37),Z3319,Z972⟩,⟨Z1194,(R Z2219 u108 108),Z3813,Z1194⟩⟩,⟨⟨(R Z377 u136 136),(R u126 Z1541 126),Z2633,Z4151⟩,⟨(R u14 Z792 14),(R Z1788 u33 33),(R u121 Z2942 121),(R u14 Z792 14)⟩,⟨Z1019,Z2022,Z3430,Z1019⟩,⟨(R u120 Z1227 120),(R u14 Z2336 14),Z3910,(R u120 Z1227 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
