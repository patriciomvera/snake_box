import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2752987 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6778429477) (lf 7315497029) (lf 1957999)) (node (node (lf 24740957921293) (lf 139648446742556) (lf 24740957921293) (lf 24740957921293)) (lf 7449468967) (lf 121510599237781) (lf 208915598884972)) (node (node (lf 99516071190661) (lf 14228676692) (lf 99516071190661) (lf 99516071190661)) (lf 9076653869361651925158) (lf 68725987057693) (lf 3277077)) (node (lf 119309428072601) (lf 1597507) (lf 1585320401457348688) (lf 3408201))) (node (node (node (lf 2483200005) (lf 83572547584016) (lf 2483200005) (lf 2483200005)) (lf 450599) (lf 6375989319) (lf 1941681)) (node (node (lf 10035389073414974177288) (lf 12080021539) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 401425) (lf 122610110881943) (lf 1720444884832075870)) (node (node (lf 47830836387863) (lf 117661971955796) (lf 47830836387863) (lf 47830836387863)) (lf 12819341499) (lf 123709890928797) (lf 3522845)) (node (lf 102814874558611) (lf 55531042021381) (lf 9445746397716005126304) (lf 3424597))) (node (node (node (lf 1543577607) (lf 85772107743256) (lf 1543577607) (lf 1543577607)) (lf 10994736881380318609442) (lf 5436465169) (lf 2056403)) (node (node (lf 12013723795) (lf 1335403) (lf 12013723795) (lf 12013723795)) (lf 6863008549520194945170) (lf 136904298930389) (lf 17249067261)) (node (node (lf 100615582834823) (lf 15033262176) (lf 100615582834823) (lf 100615582834823)) (lf 1135011022429913260) (lf 53332690001999) (lf 3391789)) (node (lf 8117288054694580748428) (lf 5839052807) (lf 1062975421309026468) (lf 3318163))) (node (node (node (lf 1122313) (lf 139648178307096) (lf 1122313) (lf 1122313)) (lf 11068532859376786243596) (lf 6107619411) (lf 16711884985)) (node (node (lf 29139004465157) (lf 15772057652) (lf 29139004465157) (lf 29139004465157)) (lf 846777897163571348) (lf 14967070931) (lf 3326211)) (node (node (lf 153933305774088) (lf 16913465468) (lf 153933305774088) (lf 153933305774088)) (lf 69823216705567) (lf 140202833862875) (lf 3391803)) (node (lf 123156108116120) (lf 1695949) (lf 2056427) (lf 3424615)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (lf 88255274414894044026257412) (lf 15906513101) (lf 69826438094895)) (node (node (lf 95118293082253) (lf 12214255646) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 972894631594852500) (lf 141304224768189)) (node (node (lf 117108525670533) (lf 15033983072) (lf 117108525670533) (lf 117108525670533)) (lf 9076653868811560468630) (lf 68725718491165) (lf 3375385)) (node (lf 7969822190145161576596) (lf 811075) (lf 141302345490653) (lf 3539273))) (node (node (node (lf 9463472261) (lf 98965710602256) (lf 9463472261) (lf 9463472261)) (lf 100617059360903) (lf 14027448519) (lf 1007715)) (node (node (lf 7674638247921714299016) (lf 1597475) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 9076798002144061571270) (lf 14093884496544365527102)) (node (node (lf 30238650327059) (lf 15772319828) (lf 30238650327059) (lf 30238650327059)) (lf 12819325107) (lf 139103053717709) (lf 3227941)) (node (lf 119859250946194) (lf 125907840311429) (lf 827491) (lf 3359063))) (node (node (node (lf 4764917767) (lf 98966247473176) (lf 4764917767) (lf 4764917767)) (lf 1925293) (lf 12396644407632502292496) (lf 1728691)) (node (node (lf 15944596496403) (lf 16912449571) (lf 15944596496403) (lf 15944596496403)) (lf 169328347856916) (lf 1008925627905638552) (lf 17249067233)) (node (node (lf 118209782145159) (lf 139653010145376) (lf 118209782145159) (lf 118209782145159)) (lf 1564735) (lf 53332689936415) (lf 3391797)) (node (lf 52231030431771) (lf 5436399685) (lf 196819158614054) (lf 3473761))) (node (node (node (lf 13745036271621) (lf 98966515908636) (lf 13745036271621) (lf 13745036271621)) (lf 15906250925) (lf 14295916691) (lf 8389615707)) (node (node (lf 83417800140907063963435012) (lf 12214362166) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1499191) (lf 1810525) (lf 3457285)) (node (lf 88520954929289) (lf 140200551866551) (lf 140202699612375) (lf 3375425)) (node (lf 319523) (lf 1695939) (lf 13429720636300764741676) (lf 3178861)))) (node (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (lf 810742502000967812) (lf 15906611405) (lf 16040714415)) (node (node (lf 774704907479523460) (lf 14362001438) (lf 774704907479523460) (lf 774704907479523460)) (lf 16040452263) (lf 52232641372183) (lf 139104127525053)) (node (node (lf 7822122132367603810436) (lf 1597547) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136901614280857) (lf 123709890978005) (lf 3490073)) (node (lf 1269787) (lf 1859779) (lf 123709890961617) (lf 3260747))) (node (node (node (lf 10000375941) (lf 117657408552976) (lf 10000375941) (lf 10000375941)) (lf 3288653861) (lf 14966972615) (lf 811059)) (node (node (lf 1543675923) (lf 14228414548) (lf 1543675923) (lf 1543675923)) (lf 3959873587) (lf 9076798002144061472918) (lf 140203773386943)) (node (node (lf 47830836371463) (lf 123159664394326) (lf 47830836371463) (lf 47830836371463)) (lf 103916399665309) (lf 9298167940976811344076) (lf 3457321)) (node (lf 1279072873654419468) (lf 1026937276495052932) (lf 59930162274341) (lf 3490135))) (node (node (node (lf 10134560903) (lf 116558433779736) (lf 10134560903) (lf 10134560903)) (lf 1532067) (lf 15101206733) (lf 16712130743)) (node (node (lf 46731190509587) (lf 100067638165556) (lf 46731190509587) (lf 46731190509587)) (lf 103916265447603) (lf 1794139) (lf 17249018081)) (node (node (lf 963870385950048390) (lf 138553766936676) (lf 963870385950048390) (lf 963870385950048390)) (lf 4228309039) (lf 69825364451359) (lf 3522869)) (node (lf 10551960982613777399830) (lf 1477224662940811272) (lf 1925227) (lf 3375461))) (node (node (node (lf 1677860873) (lf 116558702215196) (lf 1677860873) (lf 1677860873)) (lf 12684992653) (lf 1744981) (lf 17114833147)) (node (node (lf 99516071190675) (lf 123157516910646) (lf 99516071190675) (lf 99516071190675)) (lf 1396149973036711958) (lf 68725718605909) (lf 3547567)) (node (lf 88520954912905) (lf 139650796044462) (lf 1144037465621479630) (lf 3506497)) (node (lf 1368227) (lf 1925339) (lf 15906676909) (lf 3244399)))) (node (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 1695823) (lf 1958097)) (node (node (lf 96216999387271) (lf 1925150) (lf 96216999387271) (lf 96216999387271)) (lf 1450033) (lf 1540282755446259734) (lf 1139548160517701820)) (node (node (lf 30238247673875) (lf 16912449603) (lf 30238247673875) (lf 30238247673875)) (lf 1531963) (lf 121510733455517) (lf 3326235)) (node (lf 10404368998033204142098) (lf 6778691653) (lf 141302345474209) (lf 3211601))) (node (node (node (lf 13221666949) (lf 15771762704) (lf 13221666949) (lf 13221666949)) (lf 162730271342600) (lf 14966972559) (lf 2023651)) (node (node (lf 5570224147) (lf 15033720928) (lf 5570224147) (lf 5570224147)) (lf 12550840499) (lf 119311441764505) (lf 9445881521099197104318)) (node (node (lf 84023517438318590189256710) (lf 16644751446) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 139100905971885) (lf 1826911) (lf 3244331)) (node (lf 121506840682645) (lf 712775) (lf 1603340847750348836) (lf 3178845))) (node (node (node (lf 13355835527) (lf 10201423896) (lf 13355835527) (lf 13355835527)) (lf 3288703013) (lf 1728595) (lf 16712130745)) (node (node (lf 46731190542357) (lf 117659824472116) (lf 46731190542357) (lf 46731190542357)) (lf 103916265447573) (lf 104576584825608357357961242) (lf 3227907)) (node (node (lf 1261021641035644936) (lf 16912449643) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 8523341871) (lf 69825364353055) (lf 3473719)) (node (lf 123705863938201) (lf 647245) (lf 1007723) (lf 3506533))) (node (node (node (lf 84122371432581) (lf 10469859356) (lf 84122371432581) (lf 84122371432581)) (lf 3288719399) (lf 1531270608053633044) (lf 17114816699)) (node (node (lf 117110136283283) (lf 16644489270) (lf 117110136283283) (lf 117110136283283)) (lf 105015777091763) (lf 68725987057749) (lf 3408145)) (node (lf 119307280490633) (lf 2621502) (lf 53332690051153) (lf 3227973)) (node (lf 3557138469) (lf 6241787981) (lf 139104127590605) (lf 3359091))))) (node (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (lf 6778298373) (lf 7315628109) (lf 8523735119)) (node (node (lf 9887797121271134814221) (lf 286750) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 4228243471) (lf 121510330671253) (lf 208915598884956)) (node (node (lf 117108257235077) (lf 14362001475) (lf 117108257235077) (lf 117108257235077)) (lf 9076653869361651925142) (lf 68725718556749) (lf 3293461)) (node (lf 119309428007049) (lf 565315) (lf 193520556818512) (lf 3424585))) (node (node (node (lf 4630683653) (lf 85771570872336) (lf 4630683653) (lf 4630683653)) (lf 319495) (lf 7449731143) (lf 2105553)) (node (node (lf 10035389090457605750792) (lf 12080930868) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 11879702673) (lf 119311441649815) (lf 1720444884832075838)) (node (node (lf 30238247673863) (lf 123159530176596) (lf 30238247673863) (lf 30238247673863)) (lf 12685107379) (lf 139103322218701) (lf 3359007)) (node (lf 120409073885339) (lf 97926681115943859833552900) (lf 9445746397715736690848) (lf 3473749))) (node (node (node (lf 4764803079) (lf 10200793112) (lf 4764803079) (lf 4764803079)) (lf 1433773) (lf 6510223437) (lf 2056371)) (node (node (lf 14161207443) (lf 1925283) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 123709622493337) (lf 141304359002337)) (node (node (lf 118207768879239) (lf 15772418144) (lf 118207768879239) (lf 118207768879239)) (lf 1135011022429913244) (lf 69825498701911) (lf 3440943)) (node (lf 8117414155484147122316) (lf 118211393151111) (lf 196819964149830) (lf 3375457))) (node (node (node (lf 1677795335) (lf 10469228572) (lf 1677795335) (lf 1677795335)) (lf 11879686309) (lf 5839151123) (lf 1153058410315055288)) (node (node (lf 46731190509573) (lf 16644472884) (lf 46731190509573) (lf 46731190509573)) (lf 828761849185206420) (lf 16846151899) (lf 3350935)) (node (node (lf 88520954929301) (lf 17047683198) (lf 88520954929301) (lf 88520954929301)) (lf 69823216672815) (lf 123710025162959) (lf 3522875)) (node (lf 123156108116112) (lf 1679555) (lf 1941613) (lf 3457383)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (lf 125906229502117) (lf 14832738501) (lf 13503584176538449985582)) (node (node (lf 112710479126669) (lf 548894) (lf 112710479126669) (lf 112710479126669)) (lf 12819243183) (lf 990909030104334484) (lf 139105067180221)) (node (node (lf 117110136348821) (lf 15301640259) (lf 117110136348821) (lf 117110136348821)) (lf 101717107974297) (lf 105180088500219139439820828) (lf 3408153)) (node (lf 7969822186296669536392) (lf 1614019) (lf 123710025212065) (lf 3162443))) (node (node (node (lf 10000343173) (lf 100065222246416) (lf 10000343173) (lf 10000343173)) (lf 100067236438178) (lf 14966989007) (lf 1007699)) (node (node (lf 7674638256168252850316) (lf 1335363) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3691421747) (lf 8191327264458147414166) (lf 141304358887615)) (node (node (lf 47830836371475) (lf 16644735060) (lf 47830836371475) (lf 47830836371475)) (lf 12550824091) (lf 121510330736797) (lf 3375401)) (node (lf 1286173) (lf 125908377182341) (lf 1053967672365564066) (lf 3408215))) (node (node (node (lf 4765048839) (lf 100065759117336) (lf 4765048839) (lf 4765048839)) (lf 1433763) (lf 15101206735) (lf 1126035161941164210)) (node (node (lf 29138736029715) (lf 16912769148) (lf 29138736029715) (lf 29138736029715)) (lf 1387137825643986964) (lf 1117012018962530456) (lf 17249050873)) (node (node (lf 819738705199775878) (lf 15301697636) (lf 819738705199775878) (lf 819738705199775878)) (lf 4228341815) (lf 69825498701855) (lf 3424565)) (node (lf 52228882882575) (lf 4765294601) (lf 196819963920422) (lf 3490145))) (node (node (node (lf 1677795333) (lf 100066027552796) (lf 1677795333) (lf 1677795333)) (lf 12684992677) (lf 14698602707) (lf 8389615675)) (node (node (lf 83418980732527781374738436) (lf 13087719478) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 30239992635415) (lf 53332555817045) (lf 3482023)) (node (lf 101715631349911) (lf 140200551833775) (lf 140202699579599) (lf 3408193)) (node (lf 417827) (lf 1794255) (lf 13429788191944845393964) (lf 3244397)))) (node (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (lf 1026919682631049378) (lf 14832738445) (lf 1144045712696787118)) (node (node (lf 918828892453707908) (lf 15033171998) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226767) (lf 1540282755446358086) (lf 1153060609606910172)) (node (node (lf 7822230220957683957892) (lf 1925315) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101717040857240) (lf 139103322218715) (lf 3522841)) (node (lf 32437673631771) (lf 1613893) (lf 123709890961569) (lf 3293515))) (node (node (node (lf 11074117765) (lf 123154966773776) (lf 11074117765) (lf 11074117765)) (lf 2617548809) (lf 16040714439) (lf 679987)) (node (node (lf 3422724115) (lf 14362001443) (lf 3422724115) (lf 3422724115)) (lf 3691405331) (lf 9076798001593970114710) (lf 9445881521099734106334)) (node (node (lf 47832447049751) (lf 125358687682646) (lf 47832447049751) (lf 47832447049751)) (lf 139100906021045) (lf 8265136760400524181660) (lf 3506473)) (node (lf 103914654638235) (lf 1630279) (lf 1603340847750594628) (lf 3539287))) (node (node (node (lf 11208302727) (lf 117657945423896) (lf 11208302727) (lf 11208302727)) (lf 1925307) (lf 123709085556881) (lf 17114783959)) (node (node (lf 46732801122323) (lf 12080144436) (lf 46732801122323) (lf 46732801122323)) (lf 101716973740181) (lf 6376104027) (lf 3162371)) (node (node (lf 1253401) (lf 139653278580836) (lf 1253401) (lf 1253401)) (lf 4228309023) (lf 69825364418639) (lf 3359031)) (node (lf 10551960982613777399822) (lf 180324605132808) (lf 893035) (lf 3391845))) (node (node (node (lf 139273) (lf 117658213859356) (lf 139273) (lf 139273)) (lf 15906349229) (lf 51132995510293) (lf 16980599003)) (node (node (lf 117108257235091) (lf 125356540198966) (lf 117108257235091) (lf 117108257235091)) (lf 1396146124410372118) (lf 51133398294557) (lf 3358983)) (node (lf 101715631349909) (lf 139650796011694) (lf 1144037465621446862) (lf 3522881)) (node (lf 1466531) (lf 1053962173398220994) (lf 16980484301) (lf 3285391)))) (node (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (lf 3691372583) (lf 5436465223) (lf 1958065)) (node (node (lf 113811198713999) (lf 2031646) (lf 113811198713999) (lf 113811198713999)) (lf 401455) (lf 12617996332616565440534) (lf 1153060608667254972)) (node (node (lf 47830433718291) (lf 16913031292) (lf 47830433718291) (lf 47830433718291)) (lf 4228341811) (lf 139103053766813) (lf 3391773)) (node (lf 10404369013426501156891) (lf 5704818693) (lf 9445746397716005191888) (lf 3342673))) (node (node (node (lf 13221798021) (lf 16644177936) (lf 13221798021) (lf 13221798021)) (lf 162730942447624) (lf 8781650092566125265038) (lf 2023635)) (node (node (lf 82814444134824463330082835) (lf 15301640227) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12148170899) (lf 136904298930391) (lf 9445881518900173848766)) (node (node (lf 84023517546408279781031942) (lf 138552827412566) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 139100905971869) (lf 53332690034775) (lf 3260715)) (node (lf 103914654638221) (lf 5839052807) (lf 15906676933) (lf 3277149))) (node (node (node (lf 11208417415) (lf 15771828248) (lf 11208417415) (lf 11208417415)) (lf 3288702989) (lf 5839167571) (lf 136905775325369)) (node (node (lf 29138736029701) (lf 123157382692916) (lf 29138736029701) (lf 29138736029701)) (lf 101716973625493) (lf 14967087323) (lf 3252619)) (node (node (lf 153933305790484) (lf 16913358972) (lf 153933305790484) (lf 153933305790484)) (lf 8523341855) (lf 105784551419033653416149022) (lf 3506487)) (node (lf 123705863938193) (lf 745549) (lf 1941739) (lf 3539301))) (node (node (node (lf 79174032212100) (lf 15771861020) (lf 79174032212100) (lf 79174032212100)) (lf 4228259887) (lf 12544200348022960848916) (lf 9372081034554964132026)) (node (node (lf 86321931657349) (lf 138550679928886) (lf 86321931657349) (lf 86321931657349)) (lf 101717107957911) (lf 53332555767837) (lf 3457297)) (node (lf 119309428007061) (lf 21475344432) (lf 1585320401457348688) (lf 3293509)) (node (lf 3020201989) (lf 7315529805) (lf 139104127590573) (lf 3391859))))) (node (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (lf 55528894341157) (lf 14027432133) (lf 8523735087)) (node (node (lf 86321394720901) (lf 1335326) (lf 86321394720901) (lf 86321394720901)) (lf 7449600047) (lf 990910679573217476) (lf 1711436586065690716)) (node (node (lf 117110136316053) (lf 14362894422) (lf 117110136316053) (lf 117110136316053)) (lf 9076626847213796245654) (lf 51132995575837) (lf 3211543)) (node (lf 6789122479188201341064) (lf 581699) (lf 193520556802128) (lf 3457353))) (node (node (node (lf 4630814725) (lf 9663922192) (lf 4630814725) (lf 4630814725)) (lf 3691372583) (lf 7449862223) (lf 2105521)) (node (node (lf 6493974569610265067656) (lf 12214255651) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686289) (lf 122609976631495) (lf 1720444884831944766)) (node (node (lf 47830433718279) (lf 125358553464916) (lf 47830433718279) (lf 47830433718279)) (lf 12685107355) (lf 123709890863261) (lf 3440927)) (node (lf 102265051635858) (lf 125908377247941) (lf 9445746396616225063072) (lf 3490133))) (node (node (node (lf 1543626759) (lf 10200834072) (lf 1543626759) (lf 1543626759)) (lf 1417379) (lf 5436448785) (lf 1859795)) (node (node (lf 7748434236364146507923) (lf 2031651) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 29140480991253) (lf 136903762026649) (lf 17249067257)) (node (node (lf 118209782161559) (lf 16644833376) (lf 118209782161559) (lf 118209782161559)) (lf 1135011022429847708) (lf 53332690001951) (lf 3277107)) (node (lf 8117414157133615890572) (lf 113263053914246) (lf 196819964149798) (lf 3408225))) (node (node (node (lf 1677795335) (lf 10469269532) (lf 1677795335) (lf 1677795335)) (lf 12685025453) (lf 14430150867) (lf 2056315)) (node (node (lf 46732801187861) (lf 138550545711156) (lf 46732801187861) (lf 46732801187861)) (lf 846776247694688404) (lf 14967070875) (lf 3416479)) (node (node (lf 101715094462613) (lf 139654889193596) (lf 101715094462613) (lf 101715094462613)) (lf 69823216672799) (lf 140202833862871) (lf 3277119)) (node (lf 1335331) (lf 1794253) (lf 68726792429645) (lf 3506535)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (lf 125905692565637) (lf 15906480325) (lf 17114718415)) (node (node (lf 112711552868493) (lf 1597470) (lf 112711552868493) (lf 112711552868493)) (lf 12819226791) (lf 990910679573102740) (lf 139105067049149)) (node (node (lf 117110136283269) (lf 15302418532) (lf 117110136283269) (lf 117110136283269)) (lf 136901614297269) (lf 105181121531399715726917660) (lf 3424537)) (node (lf 7969822190145161576584) (lf 1630403) (lf 123710025179345) (lf 3195211))) (node (node (node (lf 11074084997) (lf 9664225296) (lf 11074084997) (lf 11074084997)) (lf 95668720124038) (lf 16040730831) (lf 1007667)) (node (node (lf 7674638256168252850312) (lf 1597603) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959857203) (lf 9076798002144061571222) (lf 141304358756543)) (node (node (lf 47832446984211) (lf 138552693194836) (lf 47832446984211) (lf 47832446984211)) (lf 16845856923) (lf 139103053717661) (lf 3408169)) (node (lf 51129237069845) (lf 954875284410613892) (lf 1876069) (lf 3424599))) (node (node (node (lf 79187223900077411688054791) (lf 10201096216) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1532079) (lf 123709085573265) (lf 17114800375)) (node (node (lf 46730922074131) (lf 17046683683) (lf 46730922074131) (lf 46730922074131)) (lf 1387137825643986964) (lf 1117015867454570648) (lf 141304224751841)) (node (node (lf 963853893275631750) (lf 15772450916) (lf 963853893275631750) (lf 963853893275631750)) (lf 4228341791) (lf 69825364451415) (lf 3473717)) (node (lf 52231030431767) (lf 5436399625) (lf 2040037) (lf 3514795))) (node (node (node (lf 1677795333) (lf 10469531676) (lf 1677795333) (lf 1677795333)) (lf 11611185293) (lf 14430134419) (lf 8523833435)) (node (node (lf 83418980840616371454885892) (lf 116560447045686) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 34638307581975) (lf 68725987057755) (lf 3514795)) (node (lf 119307817394327) (lf 105015844192430) (lf 1008928926708973774) (lf 3440961)) (node (lf 811043) (lf 1925327) (lf 16980484325) (lf 3309933)))) (node (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (lf 1026915284114751620) (lf 15906480269) (lf 1958125)) (node (node (lf 1171471) (lf 15301640222) (lf 1171471) (lf 1171471)) (lf 16040583343) (lf 1540282755446358038) (lf 1153060609606910140)) (node (node (lf 1237015) (lf 2031683) (lf 1237015) (lf 1237015)) (lf 136351858475160) (lf 123709890977949) (lf 3244315)) (node (lf 50029859676187) (lf 5704884293) (lf 141302345474257) (lf 3342667))) (node (node (node (lf 13221601413) (lf 125353990062096) (lf 13221601413) (lf 13221601413)) (lf 3288637449) (lf 13893165199) (lf 1666398938913718322)) (node (node (lf 1812127763) (lf 14362632278) (lf 1812127763) (lf 1812127763)) (lf 92484965266054652776169490) (lf 123709622509781) (lf 9445881521099734106302)) (node (node (lf 47832446984199) (lf 14362173526) (lf 47832446984199) (lf 47832446984199)) (lf 139100906021021) (lf 9298167940976811278492) (lf 3522857)) (node (lf 103914386186381) (lf 5839118407) (lf 1603340847750594596) (lf 3359067))) (node (node (node (lf 13355786375) (lf 123155503644696) (lf 13355786375) (lf 13355786375)) (lf 1053944579064430754) (lf 14027432081) (lf 17114783927)) (node (node (lf 15944596496389) (lf 13087703092) (lf 15944596496389) (lf 15944596496389)) (lf 103915996995749) (lf 6376087635) (lf 3187075)) (node (node (lf 13745439023113) (lf 2031723) (lf 13745439023113) (lf 13745439023113)) (lf 8523341879) (lf 52232641437727) (lf 3408183)) (node (lf 10551960982613777367054) (lf 180325276237832) (lf 909419) (lf 3424613))) (node (node (node (lf 204809) (lf 123155772080156) (lf 204809) (lf 204809)) (lf 8707709976289488437388) (lf 1531274456545771588) (lf 16980598971)) (node (node (lf 99516339626131) (lf 12214689846) (lf 99516339626131) (lf 99516339626131)) (lf 1396149973036613654) (lf 68725718605853) (lf 3383707)) (node (lf 119307817394325) (lf 21475344432) (lf 1144036915530088654) (lf 3547567)) (node (lf 1859747) (lf 1679437) (lf 16980484269) (lf 3342703)))) (node (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (lf 385063) (lf 6376005711) (lf 2105581)) (node (node (lf 113261375774854) (lf 16912449566) (lf 113261375774854) (lf 113261375774854)) (lf 401453) (lf 122610110882003) (lf 2089087)) (node (node (lf 17044108140551) (lf 17046683715) (lf 17044108140551) (lf 17044108140551)) (lf 8254906427) (lf 123709890928845) (lf 3440925)) (node (lf 10404369013426366930962) (lf 6778560517) (lf 8302034753247350751392) (lf 3375445))) (node (node (node (lf 7231862348606289805445) (lf 138548129792016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 162730942431240) (lf 1712209) (lf 2023603)) (node (node (lf 10134659219) (lf 15302156388) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 123709622509721) (lf 9408965512754617893054)) (node (node (lf 100615582834835) (lf 139652339056726) (lf 100615582834835) (lf 100615582834835)) (lf 139100905906333) (lf 69825498701915) (lf 3309867)) (node (lf 121508719763613) (lf 581639) (lf 15369543845) (lf 3342685))) (node (node (node (lf 13355901063) (lf 16644243480) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 6107603027) (lf 17249018073)) (node (node (lf 46730922074117) (lf 125356405981236) (lf 46730922074117) (lf 46730922074117)) (lf 103915996881045) (lf 16846135515) (lf 3260675)) (node (node (lf 1261021641035644936) (lf 17046683755) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 34638576148511) (lf 105785658223678075989245982) (lf 3522871)) (node (lf 123705863905425) (lf 745551) (lf 1958123) (lf 3359079))) (node (node (node (lf 83572078723204) (lf 16644276252) (lf 83572078723204) (lf 83572078723204)) (lf 7449485359) (lf 1531274456545656852) (lf 2072701)) (node (node (lf 99516339658901) (lf 139650191573046) (lf 99516339658901) (lf 99516339658901)) (lf 105015777091735) (lf 68725987057741) (lf 3358995)) (node (lf 101715631349897) (lf 21475344432) (lf 1585320401457348688) (lf 3342661)) (node (lf 6778363941) (lf 5436448781) (lf 130307497500845) (lf 3252619))))) (node (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (lf 55528894275589) (lf 14832771277) (lf 7449731119)) (node (node (lf 112709673787525) (lf 12080021534) (lf 112709673787525) (lf 112709673787525)) (lf 91277957943850287122137102) (lf 990910679573217428) (lf 208915598770268)) (node (node (lf 99516339626117) (lf 15033172035) (lf 99516339626117) (lf 99516339626117)) (lf 9076653869361651826838) (lf 68725718556701) (lf 3277079)) (node (lf 7969714099905612644488) (lf 680003) (lf 123710025212113) (lf 3490121))) (node (node (node (lf 78582687194285503361908741) (lf 9663963152) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3691307015) (lf 7449731087) (lf 1153052362329948336)) (node (node (lf 7674566190327676371080) (lf 12215148598) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318457409680) (lf 118211661586583) (lf 1720444884026638398)) (node (node (lf 47832447000599) (lf 14227955796) (lf 47832447000599) (lf 47832447000599)) (lf 16845873339) (lf 139103322218653) (lf 3522847)) (node (lf 119857237680274) (lf 117111747289221) (lf 1859683) (lf 3539285))) (node (node (node (lf 2617434119) (lf 10939990040) (lf 2617434119) (lf 2617434119)) (lf 1532077) (lf 6510223377) (lf 1859763)) (node (node (lf 1220629) (lf 2031779) (lf 1220629) (lf 1220629)) (lf 169328347856932) (lf 136904298930329) (lf 141304358969569)) (node (node (lf 118209782145171) (lf 138553498501216) (lf 118209782145171) (lf 118209782145171)) (lf 1135011022027194524) (lf 69825498701903) (lf 3375413)) (node (lf 52228882915351) (lf 117661100425350) (lf 1612349146315407398) (lf 3440993))) (node (node (node (lf 73735) (lf 10940022812) (lf 73735) (lf 73735)) (lf 11879686285) (lf 14698586323) (lf 8523849851)) (node (node (lf 46732801122309) (lf 139650057355316) (lf 46732801122309) (lf 46732801122309)) (lf 846777897163456660) (lf 9224371956933029675162) (lf 3449251)) (node (lf 119307280507029) (lf 96114251522628260181950494) (lf 140202833862863) (lf 3350935)) (node (lf 303139) (lf 1925325) (lf 68726792429613) (lf 3539303)))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (lf 125906229436549) (lf 13758931085) (lf 17114718383)) (node (node (lf 112711552966797) (lf 14227767326) (lf 112711552966797) (lf 112711552966797)) (lf 11745419407) (lf 1761367) (lf 141304224522429)) (node (node (lf 6641530511650192507012) (lf 1925187) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614297241) (lf 105181121517887267174711324) (lf 3473689)) (node (lf 7969822190145161560200) (lf 1728707) (lf 123710025113761) (lf 3244363))) (node (node (node (lf 13221568645) (lf 116557896908816) (lf 13221568645) (lf 13221568645)) (lf 100066766635142) (lf 14027448463) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 14227767331) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187603) (lf 9076770979996205891734) (lf 140204578693311)) (node (node (lf 30238650327047) (lf 139652204838996) (lf 30238650327047) (lf 30238650327047)) (lf 9224227824150620029082) (lf 139103053652125) (lf 3424553)) (node (lf 1279072873654468628) (lf 1026932878448541828) (lf 55531981545509) (lf 3473751))) (node (node (node (lf 9597689991) (lf 13087473688) (lf 9597689991) (lf 9597689991)) (lf 1925295) (lf 14027448465) (lf 16712130775)) (node (node (lf 29139004465171) (lf 17046986878) (lf 29139004465171) (lf 29139004465171)) (lf 169328347742228) (lf 1117015867454554264) (lf 17249050849)) (node (node (lf 963870386017198226) (lf 16644866148) (lf 963870386017198226) (lf 963870386017198226)) (lf 8523341883) (lf 52232909938719) (lf 3506485)) (node (lf 52231030431759) (lf 180325276237892) (lf 2031844) (lf 3539297))) (node (node (node (lf 73733) (lf 13087506460) (lf 73733) (lf 73733)) (lf 15906218149) (lf 8043744303020015894674) (lf 8523833403)) (node (node (lf 86321931657363) (lf 117659958689846) (lf 86321931657363) (lf 86321931657363)) (lf 1396149973036711974) (lf 53332555816989) (lf 3522821)) (node (lf 119307280507017) (lf 139650796044470) (lf 1144037465621479638) (lf 3473729)) (node (lf 1351843) (lf 1794243) (lf 15906676941) (lf 3211631)))) (node (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (lf 1026919682161262724) (lf 8707854109071898083468) (lf 2105583)) (node (node (lf 43433863667727) (lf 876574) (lf 43433863667727) (lf 43433863667727)) (lf 8781505959783715618958) (lf 1540278906820018198) (lf 1153060609606779068)) (node (node (lf 17044108140563) (lf 2031811) (lf 17044108140563) (lf 17044108140563)) (lf 136351858458776) (lf 139103053766869) (lf 3293467)) (node (lf 10404224882845128286226) (lf 6778626117) (lf 123709890896033) (lf 3178833))) (node (node (node (lf 11074183301) (lf 9664552976) (lf 11074183301) (lf 11074183301)) (lf 162730942447652) (lf 16040845519) (lf 2056439)) (node (node (lf 3422740499) (lf 15033172003) (lf 3422740499) (lf 3422740499)) (lf 12282405043) (lf 136903762043093) (lf 9445881521099733975230)) (node (node (lf 84022336846697872777953286) (lf 15772336214) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103915996946589) (lf 9298154428528259072156) (lf 3162411)) (node (lf 103914654638229) (lf 647239) (lf 1603336999258325028) (lf 3391835))) (node (node (node (lf 11208351879) (lf 125354526933016) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 15101206673) (lf 16577650871)) (node (node (lf 29139004497941) (lf 116560312827956) (lf 29139004497941) (lf 29139004497941)) (lf 103916265447589) (lf 6376087579) (lf 3195139)) (node (node (lf 1261021641035644936) (lf 2031851) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4228243487) (lf 69825364418591) (lf 3424567)) (node (lf 88521223381137) (lf 180325276221448) (lf 876643) (lf 3457381))) (node (node (node (lf 84122371432583) (lf 125354795368476) (lf 84122371432583) (lf 84122371432583)) (lf 1433647) (lf 1531274456545771540) (lf 17114816731)) (node (node (lf 117108525670547) (lf 15772074038) (lf 117108525670547) (lf 117108525670547)) (lf 11437260579116744491030) (lf 53332555767885) (lf 3326221)) (node (lf 101715094446217) (lf 21475344432) (lf 1843297) (lf 3178821)) (node (lf 1351717) (lf 5436448837) (lf 15906480301) (lf 3482023)))) (node (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (lf 3691307015) (lf 7449747535) (lf 1941713)) (node (node (lf 1187857) (lf 17046683678) (lf 1187857) (lf 1187857)) (lf 3288702993) (lf 119311441748119) (lf 69826438225983)) (node (node (lf 30238650343447) (lf 17047249022) (lf 30238650343447) (lf 30238650343447)) (lf 11585104751532957909018) (lf 139103322218709) (lf 3490077)) (node (lf 10404369013426501148690) (lf 55531042086981) (lf 9445746397716005191840) (lf 3391829))) (node (node (node (lf 1105927) (lf 139647641436176) (lf 1105927) (lf 1105927)) (lf 483373) (lf 6510223439) (lf 2056419)) (node (node (lf 10403111059) (lf 1925155) (lf 10403111059) (lf 10403111059)) (lf 12282388627) (lf 136903762043033) (lf 141304359002361)) (node (node (lf 118207768879251) (lf 125359358771296) (lf 118207768879251) (lf 118207768879251)) (lf 851282596235411612) (lf 53332690034719) (lf 3326251)) (node (lf 121506572181645) (lf 5839118407) (lf 130307497435301) (lf 3211615))) (node (node (node (lf 13356032135) (lf 138548666662936) (lf 13356032135) (lf 13356032135)) (lf 7315234853) (lf 5704933395) (lf 17249018041)) (node (node (lf 46732801155093) (lf 12080472116) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163571364) (lf 14832853147) (lf 3293443)) (node (node (lf 153933305790472) (lf 17047576702) (lf 153933305790472) (lf 153933305790472)) (lf 69823216705591) (lf 123710025195735) (lf 3359035)) (node (lf 88521156264080) (lf 12175328519692063703106) (lf 1925347) (lf 3408231))) (node (node (node (lf 1155085) (lf 138548935098396) (lf 1155085) (lf 1155085)) (lf 4228243495) (lf 119311307530389) (lf 1711436586065690716)) (node (node (lf 117108525703317) (lf 14227767363) (lf 117108525703317) (lf 117108525703317)) (lf 7010591510958326464662) (lf 53332555702301) (lf 3178773)) (node (lf 119307817394313) (lf 2621488) (lf 193520556818524) (lf 3375433)) (node (lf 3557072901) (lf 6241755205) (lf 9298226494919463764140) (lf 3449251))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x124a4b3c35306f1 0x150424949698772 0x18f4183496b877e 0x1ffc3e342ff85fe) (w 0x15fc4b6c70d060f 0x25c615b830292df 0xd944b9c6670d49 0x25de22d849492eb)) (q (w 0x25e633f862b08e9 0x1f4a4bdc62b0d49 0x1ea424c497d9012 0x25fe0af87090dea) (w 0x151424c49818a8a 0xaac06f82c89307 0x194c2b584a8930b 0x262640a87a8930f))) (q (q (w 0xf4c24c898b8efe 0x18c4179498d8772 0x1bb43f1875b0b92 0x12643d787b10dd6) (w 0x1d4a375c3b90442 0x2646384898f902a 0x37c155815b05e2 0x26562a589749327)) (q (w 0x1f144cbc809100d 0x266e2bf867f1333 0x70a4cec5e509fa 0x24cfc40f0816) (w 0x56a4d0c06300d6 0x190435949a3824e 0xe41d749a58c76 0x1a4c24284870bda)))) (q (q (q (w 0x6a24d3c4670ce6 0x26a60e081c5064a 0x12544d5c9890e11 0x1a9431682f0935b) (w 0x1bb440c875b135f 0x26c63d687b10dce 0x121a4d9c6330929 0x26de34989b58c82)) (q (w 0x26e609982ab05e1 0x11da4ddc6710d25 0x194c25649bd88b6 0x270640a8812937f) (w 0x1a0c35289c3900a 0x12524e2c6670aae 0x4cc2ab89c79362 0x18ec25849c988b6))) (q (q (w 0x35c16444ab8956 0x260a4e5c6330963 0x1afc4dd49838242 0x238c47288e7139b) (w 0x274631b8692939f 0x1c6a4e9c5a90b85 0x414243471b9012 0x1ea440a879c93ab)) (q (w 0x2766404876a93af 0x1e324edc5ed1375 0x19c434b49dd9006 0x278640a87c293bf) (w 0x27962c189e39026 0x1fe637a87f90c69 0x1eba4f3c7ff0e95 0x1d1a4f4c7e30fee))))) (q (q (q (q (w 0x18bc2db49eb931e 0x27be404879e93db 0x27843d449f18f8a 0x1f2e3e687ca93c3) (w 0xdec2c189f38ee2 0x27de4ec874893eb 0x1f2c2c049f986ea 0x1f142c049fb903a)) (q (w 0x27fe3ff87a093fb 0x280623e89f10af9 0x1a92501c6710d29 0x20543b44a0586aa) (w 0x282636189de940f 0x4da505c8151009 0x263c3b441378e0a 0x21a408288708e0b))) (q (q (w 0x283e3a982ee941b 0x24f2508c2ab0595 0x1a6a509c64d0c9e 0x190c34a4a158bda) (w 0x1c7e376871e942f 0x28664738105125d 0xf7c39e87c10f25 0x193c3314a1b8482)) (q (w 0x287e3288662943b 0x3e4510c2bb05c1 0x904371873e9447 0x289623284868e7f) (w 0x124a513c6550605 0x18c42db4a2992f6 0x28b619d86969457 0x283407e80ff11ad)))) (q (q (q (w 0x28be2968486941b 0x1d22518c26304a9 0x245c00a4a339012 0x17cc34d4917918e) (w 0x1d3a51bc52f146b 0x28ee3d28a398f9a 0x28f63eb87f70f45 0x161251fc5b708f2)) (q (w 0xcec1704a4193e2 0x952522c10b1487 0x281c409436986d2 0xdfa523c37d140f) (w 0x18cc23d4a4993ee 0x290423e4a4b859a 0x29363e687a49483 0x224a527c4f910bd))) (q (q (w 0x20543ee4a5183b2 0x1a9252ac7d114a7 0x19241824a578cda 0x19cc2734a598c76) (w 0x2976291859a94b7 0x11e252fc6550609 0x1cf41204a618c66 0x298e32686628e7b)) (q (w 0x28b226fc4df0b3d 0x102c1f94a658a4e 0x168c2d2843109b6 0x29a64bd849494cf) (w 0x2236442888d0029 0x229c535c6570609 0x290a536c1f103e6 0x1c141bc4a43856e)))))) (q (q (q (q (q (w 0x1bd43a982f294df 0x279e4f3880a94e3 0x1a0a539c7ff1015 0xa8441849e793ce) (w 0xbbc4c7880494eb 0x29de33383550d06 0x29e6424830d1095 0x29e4187831111a1)) (q (w 0x214418788ec94f3 0x29f61aa82ee94f7 0xbba53fc76906f1 0x2a0e1aa8a8194de) (w 0xde44ecc9d9100d 0x1d24404872c950b 0x2a26063818a950f 0x1db2545c0fb031d))) (q (q (w 0xb1a546c72f0ffe 0x18cc16449e793ce 0x2a462a28842951f 0x12b401c80bd0029) (w 0x13742718485090e 0x1ec45144a9388ca 0x1d6c37386ed1032 0xd542a182ef0eae)) (q (w 0x2a563ff87ac9453 0x2a662498a979032 0x28a43168633140a 0xd6c1be4a298a86) (w 0x1e0e3ff87829537 0x2a7e1ea8a9d8f8e 0x19c43594aa18b06 0x20643ff87569547)))) (q (q (q (w 0x20823abc6a505de 0x1ff436c4aa580e6 0x2aa60008739154f 0x1cba555c33904a9) (w 0xccc5554aad8ffe 0x4553878e9557 0x201c3414aa787be 0x2ac62808aaf8dca)) (q (w 0x16144ccc9990d05 0x2ad615582c69567 0xb8a55bc6290b69 0x150c2494ab9856e) (w 0x1e7c40487809577 0x283e37a8a0e957b 0xbba55fc63105dd 0xcf412a4ac18556))) (q (q (w 0xa3c04e4ac3866a 0x2b1e10085b6958b 0x160c564c9e30d49 0x1b82565c35b0a96) (w 0xaec06246e18dc6 0x2b3631785b28dc7 0x1b943cf87d308ea 0x2b3e15e864a8fa7)) (q (w 0x27ee4ca854b13f5 0x1d6c568c7cd0f61 0x2b563e1857e95a7 0x1ea42494ad789f2) (w 0x2b5e22d8ad70dea 0x8da510c0f51441 0x41c5214ad98402 0x1ea437a8ad495b7))))) (q (q (q (q (w 0x2b0256ec49315ab 0x19cc3254adf86aa 0x13ec072847695c3 0x2b964f9837895c7) (w 0x18cc23a4ae78afe 0x2bae22d849295d3 0xde2576ca850d05 0x2bbe16489f793ee)) (q (w 0x26642bf4af18556 0xca6194864a9333 0x1a02579c67904a9 0xaac5414af593b2) (w 0x2be656982f295ef 0x2bee09382ab0932 0x1e1a4c0c1211301 0x1bc438947878f9a))) (q (q (w 0xf5257ec1610e27 0x4540af4aff80ea 0x2c0e1cc84749603 0x202a582c0d910d1) (w 0x18ac23b4b0793fe 0x1bb440587a50d06 0x1bb63a5874f0dce 0x1d2e36d86d90001)) (q (w 0x18cc37387a108ed 0x1bb434182c91016 0x1e9638581608dcf 0x25bc0b04b098dca) (w 0x2c2e03a816092df 0x2aea586c54b110d 0x2b5a587c54315aa 0x45417a4ad78a86)))) (q (q (q (w 0x2c4e03a83d29623 0x1b9a58ac39911b9 0xe644794b1781be 0x2c6e200867e9633) (w 0x20a258ec2b705bd 0xc1c3974b1f888e 0xc1e223823b0b0a 0x8ec397c6f10e69)) (q (w 0x1d76378875c8e6b 0x1d42508c0df1421 0x2aa412046f18de2 0x2aa61868ab88ea3) (w 0xb2255cca9d0b09 0x2c8631686ed8dda 0x13e458bcb1701be 0x2c9636288e69647))) (q (q (w 0x16ca39cc7390481 0x1e3c1ef4b278c52 0xcdc19882548f1f 0x2cae4ec86869653) (w 0x11d4596c62b0d05 0x2cbe372879f100e 0x2cc62c28a9d079d 0x2cce36286cb12c9)) (q (w 0xcec516864305c9 0x2cde123836c966b 0x2ce63a488090e15 0x84a59dc97d0f01) (w 0x1cb2109c2d704d6 0xdc1704b3d92fa 0x2d0613582e0967f 0x1e125a1c0df0595))))))) (q (q (q (q (q (q (w 0x2d1638787858fee 0x582582c0df1609 0x2740544b47968a 0x2d2e55e84789693) (w 0x204c53e862d1409 0x160c3e186f50ea6 0x1d4e1868b1c8deb 0x16125a6c76d06f9)) (q (w 0x25c25a7c16112da 0x47c17a4b51861a 0x2d5631686a496a7 0x26440af4b5794fa) (w 0x1c2a5adc2f516b3 0x13dc23a4b5d93de 0x1b54369800096bf 0x1b561d98b128da7))) (q (q (w 0x1cc25b0c76b06fd 0x2d963878b638fee 0x125a5b3c4fb0afd 0x1bc45a14af995f2) (w 0x2bce2f08af29687 0x2da623b8b5d02b5 0x57a5b5c39308e9 0x26840008b6d8246)) (q (w 0x1c3236cc6db0db2 0x1c363b686db8ffe 0xd6c44349a182b6 0x2dc6063815a96df) (w 0x1ad25b9c35305e9 0x47c4484b758ce2 0x116c55d4b77824e 0x2dee27d886a96f3)))) (q (q (q (w 0xcfa5bec1211111 0x2ce41654b7f84e6 0x5825c1c1611703 0xaac1794b8580da) (w 0x31c2748486970f 0x2e2e31984969713 0xdfc5c6c70d02bd 0x2bb25c8c075171f)) (q (w 0x223a5c9c66706aa 0x2b44174b95823e 0x2e6606d8160972f 0x2b025cdc2010471) (w 0x14e42564b9d94de 0x2e8604480aa973f 0xb245d1c62d0d05 0x1b943a48807174b))) (q (q (w 0x201e3b583788dcb 0x56c3888a390591 0x2e9e2a2889c9473 0x160a5d4c07512fd) (w 0x57a5d5c49913c2 0x1d45cd4b45968a 0x11a415f864a975b 0x31c57e87ce975f)) (q (w 0x1d3c5d24afd8afe 0x27cc2c24ba5901e 0x2ece27d8b0e9763 0x1caa5dac079014d) (w 0xd944e44bb7902a 0x2b041a9889e9773 0x2ef6099889c9777 0x2b02376c0e50dd9))))) (q (q (q (q (w 0x27dc1634bbf86a6 0x151456a849893ef 0x2f061ad86a495ab 0x192a5e1c4650959) (w 0x25ca195c32d0656 0xd4c540432d86b6 0x2a542494a818556 0x2f1e2a28adc978b)) (q (w 0x1efe1ef89dd0f7d 0x2145da455d8aba 0x2ed6192834093bb 0x125a5e4c2a106fd) (w 0xd125e5c2f715a6 0x30c2374bcd84d6 0xd0c12383468187 0xd1e3338a048687))) (q (q (w 0x27ac1644bcf8a86 0xdf438282f497a3 0x20243aa8bba97a7 0x2c243cf47498e92) (w 0x2eee1c9848c9613 0x1cc43fb870f02bd 0xdfa5eac23b0e63 0x119424449a19342)) (q (w 0x1bb628386ec97af 0x2f025ecc8150fa1 0x2c1c3414bc18aae 0x3942838bdb937a) (w 0x47c5ac8b5297bb 0x8ea5efc35516b3 0x18a43544be180ea 0x30c3254be38b86)))) (q (q (q (w 0x17841f885df1226 0x44006814c8187 0x2f9631785c29227 0x3644354be7892e) (w 0x2fae28389bc97d3 0x170250ec4bb1439 0x141c23b4bed8c8e 0x64c0ca8a1a97df)) (q (w 0x204e5ec881297e3 0x198a5f9c7ff1031 0x91c1b84bf58982 0xc0a64bf78486) (w 0xadc0a74bf9800a 0x85413582e10576 0x53e5fc8913042e 0x1f5255ecabd07ad))) (q (q (w 0x2fee3408a7394e6 0x2cfe15b8b3f0ea5 0x2ff6235855f0951 0x195c0a3846d095d) (w 0xe644f6847897ff 0x300e0a389169803 0x562602c121111d 0x282c3ee4c078e26)) (q (w 0x30264f484969417 0x91c15c821505bd 0x303640487de9817 0xc12505ca0b0b85) (w 0xf4a607c05d00be 0x181450d4c119676 0x18bc2e44c138c06 0x305e4c583d2982b)))))) (q (q (q (q (q (w 0x2964181828d0459 0x275c24b4c198c92 0x306e22d83b9137a 0x4040c7802d05c5) (w 0xbdc319849a983b 0x172217bc7590f5e 0x1ec431887cd0fca 0x3942838a4a8f63)) (q (w 0x125c3d88bca9497 0x4cc2ab82f68f63 0x1ffc3ea42f786ca 0x2f2e3e687d88fab) (w 0x1a5260fca3d0b65 0x2fcc3f04c218bc6 0x10f429c85a297e7 0x1f8e3fb87e29847))) (q (q (w 0x11e2606cc0d0f3d 0x168a612c45b162a 0x5145364c278896 0x112c2b185a29853) (w 0x157c28a859e9857 0x1f765db87dc985b 0x24ec4b285571139 0x16e45398684976f)) (q (w 0x1e8c3a68a4a94e7 0x86408a83049497 0x1f5e3fb87d6985f 0x30c60c6802b0311) (w 0xb8c17083211799 0x30ce07e82e6979b 0x31c34b864305c1 0x30d623a847909d2)))) (q (q (q (w 0x7dc3218c210b71 0x2f0a610c2e705c2 0x17b434a4c37896a 0x2f665ec87a89873) (w 0xee41cc84970b6e 0xa2c5184c3b8b52 0x30f608284889463 0x1b840004c3f88ca)) (q (w 0x31062b284aa8dc3 0xf5a134c2690b81 0xee43d84c4380e6 0x24bc49e845b188b) (w 0xee42e54c4791fa 0x312e19083709893 0x1c7424981c7035d 0x1e8440487ff0f56))) (q (q (w 0xd6c4e241c78f3e 0xda61b583688e3b 0xb8a3cfc24d0689 0x180435a47a1841e) (w 0x6b40e849c58692 0x1e74392847908ea 0x1ea43d688150ffe 0x1c9622d8399092a)) (q (w 0x1ad43d4c2910601 0x1eb632a867106d6 0xadc4b8828d0609 0x313e50386a6989b) (w 0x952628c76b06f5 0x314e31b8675189a 0x312a62ac5a90b89 0xb8a62bc971189a))))) (q (q (q (q (w 0x15944df4b419682 0x14001815098b3 0x2d2e5a583d298b7 0x1dca62ec599031d) (w 0x317e1bd87738eea 0x25c2630c28905fd 0x16a42e44c6386d2 0x2a5c24a4c658772)) (q (w 0x199c54bc5571782 0xadc62b82e098cf 0x318e32a8c6298d3 0x2aaa635c6670d05) (w 0x1c42636c2b70f5a 0xc0884bcb9796 0x16c1804c6f8016 0x31ce5f986a698e3))) (q (q (w 0x30a23f0c7ff0fc1 0x147c24347ff85d2 0x31d60728bee9853 0x2f1263bc02f0911) (w 0x2f025e2c8190aae 0x31e61ad8667148e 0x1a8a393c7750e4d 0x199c5e04c7b8cce)) (q (w 0x1adc3078af298fb 0x4cc47d4c7f8d76 0x18fc2e04c81913a 0x1aea642c6931907) (w 0x254235cc6b90c6e 0x9b410a46bb8732 0x15c5624c878066 0x321e0f78c86958b)))) (q (q (q (w 0x8aa117c1f1045d 0x7cc160422b83e2 0x19ee2f0867a8583 0xf12309c5dd0c25) (w 0xe442d543c5871a 0x11be1c7846e8723 0xeba1d6c38b0759 0xe2c1d843af8716)) (q (w 0x8b60f8822c8763 0x17fa1e3c38d078d 0x7bc10a45ab8bb6 0x8460f78210842b) (w 0x2d4210bc1ef042d 0x7bc10945ff8ca2 0x2d4625c8c3e8427 0x17aa518c1ef1461))) (q (q (w 0x174c2f445eb8ba6 0xad60f582b48bd3 0x182a1d1c3830745 0x79c104460b8baa) (w 0x2cfe1868b3e8413 0x2dca4eec1d713b9 0xe2c5334c3f8266 0x302e1288c0a94cf)) (q (w 0x269a60cc63b1831 0xfbc54949a787de 0x304e2ea8c129527 0x236fc6df0001) (w 0x1b7400046d78dae 0x1b7637480268003 0x132013c6ef004d 0x1bf405d404d8de6)))))))) (q (q (q (q (q (q (q (w 0x1ba639b82408177 0x982120c73b0481 0x1d0c14342618e82 0xad63a282b4850f) (w 0xc7a377c75f063d 0x1d8c18f46f38ec2 0x1bf63c583de863f 0xf7a39bc78d07bd)) (q (w 0x1e4c1ef473b8f22 0xf7e3ca83de8e83 0x13623a1c7b509b1 0x1fec31a44d98f6e) (w 0x1c8e40a87228c6b 0x2ea026c8150099 0x205437740bb902a 0x1d0e40a87428ddf))) (q (q (w 0x1bca130c80904c1 0x202426c46f39012 0x18d6404863489b3 0x1b7237dc7f70df5) (w 0x1f3438846dd8fee 0x1c863ba87208e23 0xc7a013c775004d 0x2004374431f8eea)) (q (w 0x1bf640086fc8dd3 0x1cda36bc8030dad 0x1ff439447379006 0x1d163fe87788e53) (w 0x902000c7f30001 0x1fcc39d42418fe6 0x1c0e3e087028e77 0x1dea38bc7c10e2d)))) (q (q (q (w 0x1f0436f475f8f82 0x1d063e087408dbf 0x1bda38cc7670e31 0xfa400a46f78ece) (w 0xe3e1c7801487d3 0x521c5c38b0029 0x244400a47619152 0xe061c080148ec7)) (q (w 0x521c6c38d0029 0xfbc00a43e387c6 0x1d9e486801487df 0x523bac9010029) (w 0x247c00a47799236 0x1e2e48280148ef7 0x523c6c8eb0029 0x242400a4791909e))) (q (q (w 0x1e5646a80148f27 0xfca00ac86f0029 0x22b41f940138026 0x2600483f28f6b) (w 0x1ed2007c00f07e5 0x7d41c843f39186 0x1d860f287608723 0xe023b1c8c10ec5)) (q (w 0x22f43b343819156 0x1dd645887748ecf 0x1dea3bcc8cb0ef1 0x22d43c5477b919e) (w 0x1e36453878c8f17 0x1e4a3c8c8470f21 0x228c3ca47939172 0x5643380148f2b))))) (q (q (q (q (w 0x2a4a3dac3e5134d 0x241c747b78c6e 0x269430687c1801e 0x1c141ba47cd88d2) (w 0xb1a3f9c3531372 0x1fee10087f79456 0x17cc3e685670f81 0x26dc23484670bb6)) (q (w 0x1d423e0c51f090e 0x7fc3e6c2af055a 0x8523fec2cf0592 0x20061718b41005a) (w 0x1fee519897d0ff5 0x240078013122d 0x4f41c5480392ae 0x4f448b48098282))) (q (q (w 0x4cc17848158282 0x1d74178484f86a6 0x306a454c81f10df 0x116c0728c75038e) (w 0xb820e3c5070772 0x190c33c8b41068a 0x230e1b48a26915b 0x2a8c35b829506d9)) (q (w 0xeec3a548d58ce2 0x23ae24a849908c6 0x23f2480c39912a5 0x166a482c35b06a6) (w 0x24362b389098896 0x12344ea84690715 0xaac5e889b89223 0x247e4d889769237)))) (q (q (q (w 0x269e3a687d70b69 0x28ae178811f1135 0x15fa524ca49058d 0xe4c2454a9389d2) (w 0x306e08a84ae97a3 0x31d614582930149 0xae4644c03705bd 0x321c0e24c0b9816)) (q (w 0x11745534c8b85ce 0x36423e4c8d88be 0x5845ae847c991f 0x13ec648c0d916bb) (w 0x2ae655c83d69927 0x325636d876d06fd 0x18bc17381f70b6d 0x25f423e8475018e))) (q (q (w 0x29841644c9793de 0x1b9a530ca3313de 0x12dc33146e79642 0x88c3a84b218c9e) (w 0x19c435b4c99843a 0xdc13782149937 0x1a5c32182df05c2 0x302c1704c9d8d36)) (q (w 0x4643a54c9f8572 0x295e29e8a569943 0x1a6205ac0b50331 0x19042574ca38c86) (w 0x329e06a8160994b 0x15fa654c22118a9 0xbb411d4cab8a7e 0x14e43594cad82be)))))) (q (q (q (q (q (w 0xac43a84caf8c02 0x32c611c82ef0406 0x32ce0f481e7046d 0x32b265ac4eb07bd) (w 0x1c1a656c72f0e26 0x1b8209dc13b0002 0x15fa65bc06b00c6 0x14f452b8cb993c6)) (q (w 0x4641784cbb89d6 0x86c39f86e10562 0x8ec10181fd043e 0xacc1784cbd847a) (w 0x32f2660c119197f 0x11d265bccc1196e 0x14f42bf4cbd89d6 0x326a662c4eb1987))) (q (q (w 0x16bc31a4cc78ca6 0x57c11e823b05d6 0x33262758caa85d7 0x332e066811702b5) (w 0x27bc4e0897b08ed 0x33362bf87c50f86 0x10dc667c5691005 0x33463298b75198e)) (q (w 0x263c23b863305e1 0x56c385870913de 0x7dc1724cd3823e 0x19d434b4cd5818e) (w 0x33661ad889a99af 0x8f266dc54b1135 0x2ab436d816119aa 0x1c06000870099bb)))) (q (q (q (w 0x330401080ed0246 0x32b40b0815f047a 0x32b639787130eba 0x24a661c4ef1985) (w 0xec1d74cdf881e 0x464064815a99c3 0x33963b9837e99c7 0xf7a673c2210b91)) (q (w 0x1cbc65b4ce9996e 0x42c2434ceb8eba 0x1a5a677c52d19db 0x280c6688cf18822) (w 0x4342434cf38ce2 0x1f3c3b98a9a99eb 0x1b7a67bc54b0b06 0x18b41774cf98192))) (q (q (w 0x1d41cc83d699f7 0x33fe10f82f299fb 0x257c004800f0ef5 0xd861b086a49a03) (w 0x340e031811d02bd 0x57a650c1231941 0x7dc58e4d0580ea 0x306e60d815e9a0f)) (q (w 0x1d744d7c9c1135d 0x1612684c7cf0f86 0x1a044ac4d0b89f2 0x121a686c5d30bb2) (w 0x176433f4d0f818e 0x344e33586829a23 0x122268ac6530d79 0x5246014d17818e))))) (q (q (q (q (w 0x9ec13e86a29807 0xe1c1c184749a33 0x347608e8aa69a37 0xc5268fc0c702c1) (w 0x348617382e5056e 0x18c0af80470471 0x17aa691c72f0e26 0x349e37e8d258fd2)) (q (w 0x34a62e9825d07f6 0x349a695c45d1605 0x34b612e8d278ba6 0x1e5a697c0230b71) (w 0x9742f547978dfa 0x34ce3608aa29a63 0x2c4a69ac02302c1 0x34e61c28d378706))) (q (q (w 0x331a69dc5d70b69 0x18c42e44d3d8d82 0x347668e855c9a7f 0x34426a0c2030471) (w 0x79c11c4d118ba6 0xe7c3e94d4383d2 0x2c9c33f4d458bca 0x3b2593c5e507ee)) (q (w 0x1242e447018e02 0x9f413c8c549a8f 0x1ac06e816084f3 0x13602687089a93) (w 0x352e21084250b85 0x1b8269ac06b1a69 0x80c0b0815f0162 0x11c6a34d4d846a)))) (q (q (q (w 0x34c61fd8d309a8f 0x16ca6a7c34905dd 0x80c6974d518b52 0x354e21f878e9a5f) (w 0x1e326a6cd031a99 0x3556004800f0026 0x1eec06680c90a1d 0x355e3c7873b0e96)) (q (w 0x356617286430d2d 0x1a826adc4031a59 0x1a926aec5d90baa 0x16ca6afc34f0cde) (w 0x16a46a34d618806 0x3596232848a9ac7 0x1ce46b3c34d06f1 0x35a609d8d030e96))) (q (q (w 0x1a826b5c5e30d25 0x35b62a38583083e 0xde269dc5d31a75 0x10fc1ea4d6f869e) (w 0x35ce05887009ae3 0x16da6bac03b0715 0x35e669a8d778b52 0x8526bdc2ed06f1)) (q (w 0x47c44a4d7d8bea 0x348c66a81609aff 0x2db266ac71300c6 0x8411c4b6d80c6) (w 0x33405c84769b03 0x4c00787668173 0x9743434d838012 0x80c035823c9b0b))))))) (q (q (q (q (q (q (w 0x19c436086969b0f 0x5840238d729b13 0x32ce659823b02be 0x8f26c5c71102b5) (w 0x35b26c6c16116ca 0x42c2454d8f8c52 0xd243524d9188ca 0x35d60f78d749b27)) (q (w 0x12aa659cd871965 0x7dc2dc4d958a72 0xfdc1fd87d29b2f 0x36661ab837c8fa7) (w 0x366e2e985d70b65 0x14d26cec11f05e5 0x2a8a6cfc4890816 0x17d45014da18c1a))) (q (q (w 0x9526d2c3391b47 0x8641844da7993e 0xfec4bc4da9822a 0x332c553497987ee) (w 0x2a9e6a48cc91a06 0x36ae3a087ed0bd1 0x35246818ccb0ea1 0xa6c3b987131ace)) (q (w 0x107450d4751853a 0x15fc6648d1312f2 0x1e9c3e788110b0a 0x13e414e829b0ea2) (w 0x25e667287ce8ea3 0x36be27c8dad8afe 0x15fc6d8c96d02bd 0x36d63078aaa9b67)))) (q (q (q (w 0x36de6c486c11546 0x36e614d829d0e79 0x1e2a6ddc6c11b49 0x24dc0098009001e) (w 0x1c040fb8d789b7b 0xb0c0a98cd51a42 0x584058878112fa 0x1c063c4871302be)) (q (w 0x157411484190789 0xde41b581cd0612 0x45425987011652 0x1e243b9871302be) (w 0x195c29c857907ae 0x13f428084f9056e 0x2d226bcc07509da 0x6a45a4c00b00fa))) (q (q (w 0x98c1f083e51076 0x10f42238243048e 0xf5c0e18215075e 0x34843808c870076) (w 0x253c48a88c502a6 0x36441c988f9056e 0x140443e810b00ea 0x13e4495893909d2)) (q (w 0x160c54e83d6848f 0x35346d482388e03 0x1db436d8aad02be 0xa7450d889b1ace) (w 0xdac13b8657118a 0x2a7648a895507be 0x1db436d8aad1965 0x10fc3804cb386fe))))) (q (q (q (q (w 0x231c4b18d79153a 0x24544ab8955118a 0x13b427e88f9056e 0x119403a8d910726) (w 0x13a4280887d0216 0x2a7627c892b1272 0x1e24690c7731add 0x15e42a383d71436)) (q (w 0x1a926a6c4ed09fa 0x36a63b48d799382 0x10fc50d834f1ade 0x2a743338d4d0e02) (w 0x2ca413b8cb3053a 0x36441c98075048e 0x13f4276892b10fa 0xb0c27484f90a02))) (q (q (w 0x255c4aa88c5118e 0x91e49c894f122a 0x58469a80b101d9 0x1d467e8ab902be) (w 0x1f3c38982c30356 0x36e438187c70f06 0x16143e289971a26 0x286a076c8c512aa)) (q (w 0x179433483670a92 0x1d94343868306f2 0x1dcc4cb8d130482 0x23142c287cf0f8a) (w 0xa7414d891512aa 0x344c4ec8d668e07 0x226a54eca1b0aba 0x35362218a9d0a7e)))) (q (q (q (w 0xa6c48a8955118a 0x36fe381841d053a 0x2a9a6e0c9790b09 0x3702553c55d192a) (w 0x2c468e47038e06 0x57c0b08d870cd2 0x265c36d8aad0d06 0x1d4221876b0eda)) (q (w 0x1c0c20e8dbf06fe 0x253c48a8955118a 0x11941c8864a8e07 0x19941b387511256) (w 0x24544ab899906f2 0x1dcc47c82b70cae 0xa6c12087650f9e 0x15fc3e289971a26))) (q (q (w 0x24e414e88c512aa 0x1f3c3b9837f0e06 0x35ba120c7030afe 0x8ea1b3cd1313b2) (w 0x2662381c37d151a 0x9043b2c66719b6 0x35ec11c4241848e 0x57c0b08d730406)) (q (w 0x1dcc389872f16da 0xe4c03a83d70f12 0x15e4495887d1b22 0xb0c27484f90a02) (w 0x6ba123c915118a 0x1c5c36f819f01aa 0x344c3418db90cd2 0x265c4b38b6d19c6)))))) (q (q (q (q (q (w 0x1f143b987130e42 0x3b443e819f8f9e 0x24544aa88c50b0a 0x1ce46a0874a81db) (w 0x57c1a5811905da 0x1c4c397837916da 0xbb634188110ee6 0xa74076841d1a99)) (q (w 0x24544aa88c50536 0x253c49c8241048e 0x157410d8d9c992b 0x18b433485e7153a) (w 0x265c59386830d0e 0x1da43b5898f12fa 0x25e42c2841d06fe 0x91c48a8955118a))) (q (q (w 0xd4438142479272 0x32541234a9d8436 0x662123c241129e 0x1b6c0af811f0232) (w 0xde43b4876d0dde 0x666335834b0562 0x1c640cc8db91965 0x1c0421f874107be)) (q (w 0x42c6b2839300ea 0x13f4276892b10fa 0xb0c27484f90a02 0x325648a8955118a) (w 0x80c69a89ed09b1 0x464334874b032e 0x10fc0af8741023e 0x1ce4593871700ea)))) (q (q (q (w 0xa740768db9033e 0x24544aa88c50536 0x1f3c3898b6d12fa 0x15fc3e289971a26) (w 0x32542bf8979192a 0x90449c894f048e 0x6646dc8cea81db 0xf7c1eb87190f12)) (q (w 0xd542a385790e82 0x1d427684fd0a02 0x1d046b78db88333 0x207c21f8773195a) (w 0x6640cfca050e02 0x42c6b2839300ea 0x13f4276892b10fa 0xb0c27484f90a02))) (q (q (w 0x199c48a8955118a 0x1ac69786dc848f 0x1d2c1fb83fd0406 0x1f2c6608b6d0b0a) (w 0x203c3ae87130faa 0x19fc408880b101a 0xa7439c8a1b0bca 0x17941ef43fd8536)) (q (w 0x265c556867f196e 0x1da43b5876d131e 0x151c29e83fd06fa 0xd9e1b383550cce) (w 0xff61b38cb91409 0x9040768667048e 0x253c48a8955118a 0x18fc35e40ed9272))))) (q (q (q (q (w 0x91e66d89628483 0x1af632b8c030959 0x1b046d283690d6d 0x1dcc1bc46dd8ce2) (w 0x2c9e23284b292f3 0x91a54fca9f0b09 0x255c46385390dba 0x23e432b80ed12c2)) (q (w 0x36d467942479272 0x1b046d2836916ea 0x195c4b08957118e 0x32ce6d48378992b) (w 0x286c1a78cb78cde 0xc2410c823899c7 0x8543c48bf70e5e 0xe4c0fb803b07a6))) (q (q (w 0xcec0858d9105ca 0x10fc67184ef10fa 0x12cc1d98aa107f2 0x258448a8955118a) (w 0x32544b182b70cae 0x119414e829b09d2 0x33ce3b6837899d7 0x226c68ec6db06b6)) (q (w 0x3592697c11502be 0x1f3c1c987131a3e 0x338268fc5830e02 0x36442b882e507c2) (w 0x13bc43e833b0216 0xfe421f8ce309a2 0x23142bb8ceb1a3e 0xadc4b0891512aa)))) (q (q (q (w 0xa6c14e8d2f09d2 0x134603a8c9512c6 0x33540b08d491aad 0x207c3524cd58e26) (w 0x286c1a7866f19aa 0x21f4380833b087e 0x13dc27d84eb0732 0xa6c14e84d11256)) (q (w 0x258448a8955118a 0x258c15b8075129e 0x11c6ab44d1992a 0x57c0b08d870476) (w 0xdfc3b686db155a 0xd6c5a64cd580ea 0x21f419d889b19ba 0x25544628cd509de))) (q (q (w 0x1d44a78961122a 0x1f3c2c183f9087e 0x258c15b84d119ca 0x1246b444d1992a) (w 0x1dcc55c8a9f073a 0x1c4c0af81610162 0x335603a857f0f9e 0x1d0a66ecd5f1435)) (q (w 0x321c4bd81c30322 0x14b444d82e506b6 0x64633689c10676 0x1241e985af0b91) (w 0xc2409d82191a46 0x2454462834906b6 0x23e415b89390cae 0x57c0b080b1022a))))))))) (q (q (q (q (q (q (q (q (w 0x3541bc80750e26 0x1c4c0b08a530ee6 0x117423a45af80ea 0x644695892a8e87) (w 0x110c66e85af10fa 0xa740638cd5087e 0x27043c181610536 0x1f1c3898ce513de)) (q (w 0x15fc3e787c50f86 0x91c64a896309a2 0x255446288f9056e 0x3b44b08939122a) (w 0x369a0c8c075129e 0x101c34942479556 0xa2c40185f30c4e 0x2a8c35a85690ad6))) (q (q (w 0x1b046d282470c1e 0x255c46386530ce2 0x1b6c679424792c2 0x1e3c66086d889a3) (w 0xe741cb875d0e26 0x1d42c28ab90f9e 0x347c1cc892a8b5f 0xa6c67146d98e02)) (q (w 0xaa45154c95853a 0x21f440f8a450eba 0x13ac2778a571256 0x24544aa88c5192a) (w 0x91c4b1835512c2 0x263c5568ce89457 0x207c3b4876d14ae 0x10fc5158ce506fa)))) (q (q (q (w 0x231427486d907f2 0x1d44a7891512aa 0x91c4b18cdb06aa 0x2b9c0a982e9062a) (w 0x91c4b1835519b6 0x54c0c882e9062a 0x582076c0ed1272 0x270435341918e1a)) (q (w 0x1b66627837c848f 0x28ae297851b1005 0x1a62522c7131a91 0x13440ad4c4f8cea) (w 0x26be4c789ae992b 0xf5a66ac7dd0475 0xf4a66dc70f0f0a 0x2cf411c4ce1873a))) (q (q (w 0x338e2d482210b6e 0x1f0c34f8a531951 0x14f42a385850b5e 0x33a606e8b5c8b5f) (w 0x16a465484230b91 0xecc2554ceb8442 0x1d446d74cf3822a 0x2cfa691c54b1a3f)) (q (w 0x1edc1c6867b064e 0x12a43258149028e 0x12dc36586c5095a 0xadc3278b2108ca) (w 0xdac63f47b7861a 0x327a695cb29066e 0x192c271867b064e 0x119436586c50722))))) (q (q (q (q (w 0xeba193c64f1642 0x34be24384890816 0x31aa69ac00501f2 0x19d434a4a85950a) (w 0x17469a814a9a83 0x119425b84ad0952 0x32e44b94d4d8c9e 0x26464c88cc09973)) (q (w 0xc3419383910f6d 0x5241164d5f856e 0x1ae44b883010c1e 0xdc41804d69856e) (w 0x35ee0f8824b04a2 0x1ede6af85df0f6d 0x1edc447854b125d 0xc3415b864f1af6))) (q (q (w 0x367626881609abf 0xd241b48b41018e 0x2c8449488b11ad2 0xadc3278d5f0d8a) (w 0x31c5ae4d5f861a 0x33f40fb85791552 0x1c3c5b187850472 0xc0408a821902be)) (q (w 0xe6418682b712e2 0xde4597876a9b4f 0x152c4b24daf89f2 0x1b146d78db5913a) (w 0x2f2c0b04dbf8d96 0xb840fb80c70b6e 0x256c69585a9163a 0x370615b887f1196)))) (q (q (q (w 0x1b74501833b10cd 0x370455185dd0c2a 0xcec10a8b1c9b83 0x152c4404dc395b6) (w 0x2fdc6da8dc310c6 0xd246df8daf1b82 0x357c1cc8c931b4e 0x57a6afc30d0c9e)) (q (w 0xdc26d3c11509a2 0x31346348c571816 0x36fe6d38c0b8bfe 0x371e4978dc586b6) (w 0x1b146bd87b7111e 0x35ee18682b70c9e 0x2d8c6958d070471 0x2c001870f0222))) (q (q (w 0x31c10c822d02c2 0xda46d38b41060a 0x54c6b4834906d6 0x22c449482b70c9e) (w 0x223c6e3830d1642 0xc343278d7b1642 0x13e466e8b329a0f 0x15fc14d829d09d6)) (q (w 0x366c6a1823b1a72 0x27045b187850f8e 0x1c2438786db12fa 0x45410c815f0e16) (w 0xc3415b89710602 0xe643808443087e 0x2c7459f82149a57 0x369c62b4d7b861a)))))) (q (q (q (q (q (w 0xd246e3cbf71af6 0x34ae18686c51a56 0x35a46e083491b5d 0x33744b24daf9926) (w 0x189c27584f90d16 0x10f421f84430afe 0x33f469c864b053a 0xe446cd8d430476)) (q (w 0x2d8c3c287c71af6 0xa44144897d1382 0x1b6c121824f04ee 0x8b438587090e1e) (w 0x52424f821902be 0xd244b88301022a 0x193c3318399056e 0x369c4b84289861a))) (q (q (w 0x371c148c30d0c9e 0xe646958daf0512 0xc343278d5f1a0e 0x254469189528d17) (w 0x22ec4a586cb0d8a 0x6441be4d079216 0x2d043a880c70323 0x1b741b4834912a2)) (q (w 0x253445e82b71ad2 0x1b7648588bb1296 0x192c38486651af1 0x302c08a849f02be) (w 0x1b744a9854b06b6 0x249468386630722 0x22f44a688950f6e 0xc3415b864f0d16)))) (q (q (q (w 0x1a2e5b28238893f 0x95455585f50d29 0x12a402e814a8dbb 0x348c47e47b7895a) (w 0x229436586c511f6 0x1d025b2c8f511d2 0x2ae429f85490886 0x95c27c8d1f0e7a)) (q (w 0xd5c6638c7f11f6 0x22941a48905069a 0x357e47a88e9114e 0x110c3b887cb154d) (w 0x2ae41be853f0a92 0x1d4627c87511a3e 0x240078013071d 0x183428d852f0c96))) (q (q (w 0x2a8c6db83910572 0x1d4447d88d50ce2 0x229c47b88a50d3a 0x324c43588f511d2) (w 0x127c4448b651abe 0x1d2a3a8c0ed0c9e 0x2a9e6818ccb1a92 0x16cc1be8d5b0afd)) (q (w 0x1b6c4be876d0f8e 0x32ec3c78aa70e16 0x1c0421f84430b52 0x23f42a58d231a07) (w 0x2c645b28d5f0ea2 0x54c4448d4d11da 0x23d447488a50c9e 0x3b403a849f11e6))))) (q (q (q (q (w 0x7f42f38a72893f 0x29ce33389988ea3 0x177c3254b658a96 0x193c23283270bc2) (w 0x198a193c30d056e 0x24bc2508d238d8a 0x193c1a4835b12e2 0x1abc3254d5b861a)) (q (w 0x127425083910bfe 0xadc32786c50cc6 0x2fdc6bd46af861a 0x356c6df4c5798ae) (w 0x1abc186864f111e 0x192a193c3271252 0x198c2f085df093a 0xadc32786c50d5e))) (q (q (w 0x128462b449d861a 0x34ac33182890522 0xc9c18685390c9e 0x12846054289893a) (w 0xa2444a8d070cc6 0x1274193830d0c9e 0x12242748afc8513 0x3c6ba4291890a)) (q (w 0xc9e08582e5133e 0x21ac357c5011331 0x19e40d48327133f 0xc9e47b864b0cca) (w 0x23ea57ec009075d 0xb4c16c83271406 0x2bf4206840b090e 0x15ac59083910522)))) (q (q (q (w 0x14e432786c50ad2 0x119425b8d3511ee 0x12142748998864f 0x267c47d4c5791f6) (w 0x34ae0a584ae9a0f 0x15c41d784310006 0x42c24384db0816 0x23ec3338c571a0e)) (q (w 0x119469a85390aee 0x1c4c60d4c5791fa 0x1a942b8881f0862 0x138e29c866509c6) (w 0xc21c822f052d 0x185426d83af15fa 0x1a5c24485f30c42 0x2c8416882d30d2a))) (q (q (w 0x192c15c836f0dba 0x315c365839109c6 0x222419388fd120a 0x23dc327857702a6) (w 0xb4625b8465114e 0x121c244840b15f9 0x36242978d54864f 0xcec47b85690ad6)) (q (w 0x23f44828d0289c7 0x14e468f88fb09c6 0x21ac47a88e9114a 0x23b458c88891926) (w 0x127c14488f305a2 0x3532144c07501da 0xbd2168c15305d2 0x1c244c7849f8442))))))) (q (q (q (q (q (q (w 0x306e08f84e382be 0x1d743f34c5786a6 0x2bb62808aec9a07 0xde262bcc57111d) (w 0x14f43a04af595ea 0x6641b34d078a8e 0xd9e14d8a9c8333 0x2a762a3853d0f1d)) (q (w 0x1c4c3978db905d5 0x207c40b86330562 0x1e3c3368a570eae 0x1b7c54e86f5087e) (w 0x4641ce83971942 0xbae1aa8b5b0246 0x1d74397829d1961 0xf5c27f8789195a))) (q (q (w 0x4641b384430b5e 0xbac1aa8b5b0246 0x32841018ce28b5f 0xd545ad85af153a) (w 0x7f465845af85d6 0x1d74397897d0b6e 0x1d5c40f88170c62 0x18b454146f58d4a)) (q (w 0x48c17585af0dea 0xd9c1aa8b5b0232 0x1d2c4c8815e8b5f 0xb4462b46f59942) (w 0xb46144807501da 0x1cf41ef86690ea1 0x33406e86df0dc2 0x2ae45ae843f0886)))) (q (q (q (w 0x57a3a8c39909f2 0x1ce438989919942 0x315410181fd0fce 0x227c35c860119c6) (w 0xd241cc87511666 0xd441a9834b06aa 0x32b622e8cbc98af 0x36e421f84430e82)) (q (w 0x2d8c3c2823b19fa 0xe64385870f13de 0x32c45b68c569963 0x20346864c578696) (w 0x25743eb86c5198e 0x32f61aa83491b36 0x171a68fc1e719c5 0x1b1435c8a530c02))) (q (q (w 0xe2469c891d0efe 0x32f468f8c57070a 0x315e1cc834906aa 0x13e43a8866b05d9) (w 0x34c467e42ed86ce 0x1d644be87850b66 0x1ce415882ef0eaa 0x338c10186f50fd6)) (q (w 0x2d6c09183990b52 0x1c0c14e82ed197b 0x347e5ad812306ce 0xac4698ca0f0e55) (w 0x7f465e87390476 0xe6467182030dea 0xdd237acb5b0246 0xa6c3814a8d951a))))) (q (q (q (q (w 0x315c68f4cbd8dea 0x24643658b3498af 0x31c0fb84e909f2 0x27bc0b082391a36) (w 0x1e243c087130e5e 0xe646498d3910da 0x1f445298c549a3f 0xe6462b85d51b36)) (q (w 0x2cf42db4c579a3e 0x34e60f381ed1a86 0x34e43a8823f05d9 0x4c68042ed8732) (w 0x88462b475192be 0x57a62bc3991a72 0x1ca465082090d16 0x1a2c1cd8ce88d17))) (q (q (w 0x254412b84f90e72 0x254c3628cc718fe 0x193c1a483550696 0x242c45d894b117a) (w 0x33a66bf8b5a8d17 0x1a2e16183670d16 0x1a2a680cbdf1129 0xb440768c570442)) (q (w 0xa42168c28900ea 0x2ac2148c465096e 0x192c385889d0cca 0xe440b088631b12) (w 0xb64063810b0906 0x2c8444c832705a6 0x193c36285690ad6 0x14e414884b708ca)))) (q (q (q (w 0xd4c148c88f113e 0x27045ab448386aa 0x12dc243468b931e 0x1a2c53f4ab188ca) (w 0x2d6c08f82910d17 0xa4607685390906 0x33a4241c3531129 0xa46110829096af)) (q (w 0x1b5262bc9c112e5 0x1d414846d58f0a 0x1ce2148c2d10512 0xe6469c8cb11322) (w 0x32f409182ec85a3 0x225c168834b16b6 0x34e4671820303fa 0xb461cc8d1f06ce))) (q (q (w 0xb44176c35316b1 0x306c44a42d18442 0xb4607682d10906 0x120e365833b146d) (w 0x1d414482d10521 0x88466a85c88513 0x1afc50142918b52 0x264636d815685a3)) (q (w 0x15fa5acc4f90afd 0x1acc4af4c1b8a02 0x7bc16f4cb18bc2 0x17746584cbd83e6) (w 0x335632182e29963 0x12ca0dcc1b90221 0x160a674c1150766 0x23ea68fc16112da)))))) (q (q (q (q (q (w 0x199c1fe4d3989f2 0x199c1aa8aec87fb 0x1da44c782f09a9b 0x356e07c838c9aab) (w 0xdfa595cb2b06fd 0x14641f949d993b2 0x26ba6afc015071a 0x35a638489af86aa)) (q (w 0xe425a6c6db1699 0x8845e943918bbe 0x1c0a6bcc35317a7 0x27c423b4d7f8442) (w 0xb826d7c57f1b4f 0x33c41684c899912 0x13ec516886a99e3 0x199c3504db789d2))) (q (q (w 0x370604581c49b7f 0x371e2f985291375 0x20440e48721035d 0x1a0c4cc8aed018e) (w 0x22b62808665115a 0x2aa45a0814f1185 0x192a0a7c30d056e 0x42c23f8873115a)) (q (w 0x22d449b8891029e 0xc3415b893b0c9a 0x54c18686630992 0xa24362864d0aee) (w 0xbb4448414f81da 0x53c456c8ef0442 0x53e144839100ea 0x37261868c6d1af5)))) (q (q (q (w 0x24dc0a78da5115a 0xa243628075116a 0x6640cf414f81da 0x199c1aa8aed00ea) (w 0xff427684fd09f2 0x1d46e288908333 0x1944144814f127a 0xa2447780ed061a)) (q (w 0x66437a85ae81db 0xd9c1aa822105d6 0x240c45982c301da 0x24f44998075126a) (w 0x1d4a076c289029e 0x31b46e4869504de 0x53e18686bf0ce2 0xb7a0ccc9e312e5))) (q (q (w 0x18f434a8c891afa 0x10842c1419f8c6e 0x16ca144c43f079e 0xbc2175c3970bca) (w 0x12a21b3c11f06a6 0x10341d743fd8766 0x1bd6176889a8b5f 0x170a456cd4b0b05)) (q (w 0x1d7c3f649e38c16 0x1f6452684748ebf 0xd4411282ee9afb 0x107c20d85c29b4b) (w 0x182a456c8ad1b8b 0xe0c1e74dc98fde 0xa40554dcb870a 0x15242c14dcd815a))))) (q (q (q (q (w 0x37462b484a89b9f 0xf125b9c11f16e5 0x2fc0d44dd38866 0x193c25f8662817f) (w 0x375e22385829bab 0x2ac05680290125 0x37661aa83788053 0xdca6edc6cd0cc5)) (q (w 0x298a1b7c36f049a 0x6fc04943738d8e 0x2b413380310826 0x19545ba4031814e) (w 0x99e3678692837f 0x155c3924a638bda 0x377e237864a9bbb 0x378626386511bb5))) (q (q (w 0x1a4a6f1c51f0919 0x20040c74de58bda 0x37a6583847a9bcf 0x1aca6f5ca4d08f5) (w 0x1541e24ded9ba6 0x37c626383729bdf 0x62a6f9c3b91541 0x12526fac30500a6)) (q (w 0x278424a4df78c56 0x188c0544df98afe 0xdc41f280930516 0x1ab42b88bf703c6) (w 0x17c02c82bd05fe 0x12bc2568c0f0786 0x514256409388ca 0x199c557881697ef)))) (q (q (q (w 0x37ee03c818e955f 0x198a6fec98912d1 0x29642574dff8d96 0x15146fc4e01828a) (w 0x381621883c49c07 0x11b42578e07895a 0x13a46fc4e098c9e 0xec2de82149c17)) (q (w 0x624028818e9c1b 0x26643158df89c1f 0x384e5a082149c23 0x30544b44e1585c6) (w 0x25a44eb8b029c2f 0x386e4c484949c33 0x12ba3d4c2950f51 0x31c42ff4e1d88ca))) (q (q (w 0x1a5a638c2b70ca2 0x387e33886bf18da 0x2b2c3e1862b1c35 0x294c6324e1b8b06) (w 0x178c21e86269c43 0x323e1cc8c8e9c47 0x8b2712c3b90931 0x86417f4e2780b6)) (q (w 0x2b26564857e9c53 0x1b82715c25f1a4d 0xf7c475811b024a 0x27a42e44e2d8f1e) (w 0x45410c84991c5f 0x326a718c3030602 0x1ea45794e338c9a 0x2bce1b486b90d6e)))))))) (q (q (q (q (q (q (q (w 0x28fa71acb411c19 0x289271bc5a90732 0x294c5f34e39896a 0x147c34d4be79312) (w 0x38f65f986a29c77 0x387271fcc1f08f1 0xe6423e4e418292 0x39162d485b49c87)) (q (w 0x14ec723c4611bf1 0x36141bf4e4989da 0x134c26a84769b0b 0x393609384969c97) (w 0x1d3a727c2ab0591 0x1d46494d8b9b16 0x121401c84869927 0x394e2838b929ca3))) (q (q (w 0x35d272ac4f91a35 0x395e17382e10576 0xdf272cc0d702b5 0x1b442cd4e5b86a6) (w 0x150c1aa89b09cbb 0xe241c28ce69cbf 0x1fca731c7e31cc3 0x150c5b347f38542)) (q (w 0x39962838d1a96cf 0x380a733ca3b0591 0x130c4ea4e698266 0x39ae22b85a093ab) (w 0xf4a736c5071509 0xe1424b4e6f80c2 0x159c35c4e71870e 0x3941644e738c1a)))) (q (q (q (w 0xe241c18ac69ceb 0x16fe2df848a9cef 0x1eca73cc52d0d31 0x1734485486f90de) (w 0x1e8c3eb8e771cf7 0x39f61c1838708ea 0x168a73fc6cd14c9 0x1bc43ed4e81889a)) (q (w 0x12b421884ae9d07 0x193c25b84ac9d0b 0x3a26684857e9d0f 0xb82745c353023e) (w 0x1d1c1644e8d8622 0x10c42b84e8f8ff2 0x1afc7194e91895e 0x3a4e396823c9c67))) (q (q (w 0x122274ac4c11851 0x121a74bc4870816 0x1f5c2db4d9f9b3e 0x15ac7434e998e9a) (w 0x24744ca888a9d37 0x35566aa8378932b 0x3a7e1558e9d86a6 0x170a750c2a106f9)) (q (w 0x1e1c5894ea397e6 0x14742464ea58fca 0x3aa637882ca9d4f 0x222a755c0751821) (w 0x8843f3875d16e6 0x1742564ead9cc2 0xf0c2554eaf8952 0x119425b8eae8787))))) (q (q (q (q (w 0xd4c5374eb18c9e 0x3ad602d84ae9d67 0xe0c1c380df08f1 0x1ebc3c28d369d6f) (w 0x34de1c283871c9a 0x3ae621e85390b35 0x3aee4db85bb1bc5 0x3af62f685f3075d)) (q (w 0x1f9c75fc75d14f9 0x3b0e1108a289d83 0x12e4762c0ff145d 0x183435c4ec788ca) (w 0x18dc3208eae9d93 0x137e27284de9d97 0x3c415d846d0189 0x15942cd44e5827e))) (q (q (w 0x3b3e23484869d9b 0x189a6a0c5ed1a81 0x50c1e14ed18516 0x399e73384788787) (w 0x139e2b0867709cd 0x2132769c6350ea9 0x2b1a76ac3111d5a 0x17344858e6114aa)) (q (w 0xe241c18ed511a6 0x222a76ac8e9122a 0xdcc481891d05ee 0x398411087e3143a) (w 0x245447483851daa 0x3aba76ac9150da2 0x3cc1c04ed788d6 0x3b6630f869281e7)))) (q (q (q (w 0x23a425d8d371205 0x245476a84c7109a 0x3b562a2888a9a6f 0x1a9a76dca530b91) (w 0x40c0794edd93ca 0x1934514891c81e7 0xe146ea86631206 0xc441108d37120e)) (q (w 0x1f7c4be8ac711a6 0x242c1c488e91cc2 0x246276fc3830b9a 0x3b7c36586c5132a) (w 0x23a473087e31036 0x2ac24cacd37120e 0x15e46e54edf81fe 0x1f944b48b030f0e))) (q (q (w 0x398448587a30f5e 0x241c1c385cd1cc6 0x240c26288ff1a6e 0x26564748995097e) (w 0x23a269bc33b1429 0x24544ca884d1d5a 0x26562a2857e91d3 0xbca6e5c3c50951)) (q (w 0x12e45124e61822a 0xd241844a25820a 0x3ab623584ac9cc7 0x2452770ced5120d) (w 0x3b964748ee3861e 0x3b564c48ed50925 0x6326fac1411be9 0x3ac402a85890126)))))) (q (q (q (q (q (w 0x24e0a086511c82 0x2452773c1d90311 0x7747704ee98b9a 0x14e421e85a09dc3) (w 0x3bb632b83089dd7 0x19c42f686c10d25 0x3bc635f86629ddf 0x35aa779c4c50cc5)) (q (w 0x346c6b5c5b309d2 0x23fc72a89190ce2 0xe241c186c51de6 0x1f443ce88e90ca2) (w 0x199416286349deb 0x7dc554869311a6 0x13a406389190bc6 0x11e472a85b30b6e))) (q (q (w 0xe1c77988ff1a36 0x23a432883890706 0x18d41548e309a37 0x24644b986670692) (w 0x2b4440e8d1b0d96 0x24742a18abb0f56 0xe143ce87d11dea 0x23a43288389070e)) (q (w 0x346e1c383851daa 0x3b8c774890b122a 0x17c1e24e3191d2 0x12b425784311cab) (w 0x246276ac3030c92 0x195c73e8dff09f2 0x3b9448a84bf11d2 0x302a73ece311206)))) (q (q (q (w 0x3bd60a286570d8a 0x195c3318e7d11a6 0x245447f84bf11d2 0x38c44818ee91dca) (w 0x3fc04980f29cfb 0x119424484850206 0x12fc77288e91642 0x39f47188903122a)) (q (w 0x194436886628127 0x24c4838e31898e 0x242a049c8e9061e 0x39bc0c74e7d9cee) (w 0x39be1c1838503b2 0x121277bc2a10479 0x1b0c4dd4ef98a3e 0x24c48a4efb8a3e))) (q (q (w 0x3bf608282e28127 0x3bfe01780390315 0x195c02980551c01 0x3c061f285709c03) (w 0xe1c1c285450925 0x18454482ce9e07 0x1f6c3c083d30de2 0x24542628e7d0ff6)) (q (w 0x16b41c183850402 0xec10a4a899dca 0x41477e8b411cfb 0x23a454488d3056e) (w 0x2a2677285ad0126 0x242a5e1c6571785 0x37fa544ca891dd2 0x3ba6328830f098a))))) (q (q (q (q (w 0xf4c77080731059 0x1f644c487870932 0x63c4698e770fa2 0x3b9448a84c51552) (w 0x3cc1d5802f1216 0x4f440489031aea 0x2a2408a81450282 0x23a41c188ab070a)) (q (w 0x17341d840f38126 0x3cc0498a899dfe 0x173468d890a9dc3 0x3b8426389071a37) (w 0x39ba738ce71022a 0x3994404886d0072 0x378426389191dc2 0x27bc3c28d1b120e))) (q (q (w 0x22ac73887ab0f5e 0x3cc47f809311d2 0x51425f8a889a37 0x3cc0498d1b1206) (w 0x1aca049c91511d2 0x159c6d040f38aca 0x23a477180929513 0x2400987748127)) (q (w 0x1dd268dc929001e 0x1dd26d0c0f10202 0xf4a732c0ef01f6 0x39be63283b90466) (w 0x39c620184d307bd 0xadc186810b05c5 0x9545618c4e9dc3 0x34c07386e0989f)))) (q (q (q (w 0x3b9627c8b2e9dc7 0x2400780130f21 0xda40df4f0590b6 0x9cc1908254837f) (w 0xb22783c6970d26 0x11ac6e847cd8f9a 0x12f42554dd18ca6 0x4d467f4f09828a)) (q (w 0x1a1a785c73d0dbe 0x265c51982c704be 0x90c12683409e1b 0x263c5b988829e1f) (w 0xee45144f118e56 0x3c4e0f4864d119a 0x1f6c3ae884f1105 0x173445d83990b6e))) (q (q (w 0x22bc0f681e703d6 0x3c5625f84c51166 0x4cc3ad8ad112ed 0x19446344f179372) (w 0x3c6e3b483769e33 0x31f478ec979103d 0x2872790c35b1e3f 0x3c9645b8f238da2)) (q (w 0x126261dc45b1875 0x3c9e1dc8c6513d2 0x57c06381151e31 0x8e4399871102c2) (w 0xc340f381e900ea 0x350a794c69d1e33 0x22ca795c70f16c6 0x130450e88af1bba))))))) (q (q (q (q (q (q (w 0x209a6eec6cd1bb6 0x200401980a9088e 0x386c080843d1552 0x50409e88b30ec2) (w 0x152c7948845028a 0x370c4328ddd116e 0x220c46685cd1176 0xa4c145836b022a)) (q (w 0x194415b8243189a 0xdc23b0c349061a 0x1d84555830d193e 0x53a3b0c1e5117e) (w 0x17343b081e5117e 0x17340a78f188ec3 0x3c9a413c8bf03ca 0x220c45b88b30a96))) (q (q (w 0x4540f48de1028a 0x2194413884490cb 0x53c46688bb0bfe 0x1d8445f81e50b9a) (w 0x30242e44761861a 0x1d43988d42904f 0xee44c04865822a 0x3b6c3b44c0980ea)) (q (w 0x1d479581609b87 0x2ca45e68ddd818e 0x31343b088bf03ca 0x17fc1868651056e) (w 0xa840c841e590ca 0x152c2bf419180e2 0x7946ee82e090cb 0x1eaa0f2c30d056e)))) (q (q (q (w 0x22ec4b48399165e 0x151422d84f90b9a 0x3bcc6ea88af1166 0x1d84464830d0ca2) (w 0x220e0f288451106 0x7b40f483b90b91 0x220e3628882917f 0xc344418df1116d)) (q (w 0x38c2441c1e5108a 0x131461e4ddd861a 0xe4c1cc88af1c63 0x25f431a85b708b2) (w 0x3b6e0f681e703d6 0x22fc4598ef51ba9 0x173445d8edb0fbe 0x199c0f28845061a))) (q (q (w 0x220c46687611192 0x1d860a284ae83cb 0x3c220f2c1e51189 0xe642db48838aca) (w 0x3c660f681e71deb 0x3332794c5e30b69 0x7740564ccd8a96 0x1c40b04f2b88ae)) (q (w 0x3cbe2f98a029e5b 0x3cc646286cd1ba9 0x3cc4799c3111189 0x3cd628f8a249e63) (w 0xdcc4668ec1117d 0x3cc445981eb03d2 0xb8a798c1e5114a 0x3cc44624f378c92))))) (q (q (q (q (w 0x131c4624f319e66 0x3c4411c4f319e62 0x21140f381e900ea 0x3c460f288a51e62) (w 0x8e2798c12705e5 0x1d645b18f3380ea 0x7ac0f4812705e6 0x3ce60f288a503ce)) (q (w 0x3cee3ac87e3117d 0x23343268f150cc5 0x3cec0f581e914fa 0x211418881e5114a) (w 0x17340764f159e72 0x375479ec8451e73 0x3c544598f11116e 0x3cfc1888f3c9e7f))) (q (q (w 0x3c4678888b71e2a 0x231278aca7d1199 0x1b2c4624f119e22 0x31cc2e24f119e22) (w 0x3cf61888dd498e7 0x45446683b31881 0x294c1798a7d0b92 0x7b40f581e9131e)) (q (w 0x3cfc3958f329e7f 0x22940f381e90976 0x3cce188884503ca 0x3ccc45b848f1e71) (w 0x2112799c311108a 0x17343628f3d01da 0x12ec1b94f3f891e 0x3d0479f88b69e83)))) (q (q (q (w 0x3b6c4224f3f9e66 0x123c2e688bb01da 0x3c4446488cd0cce 0x3cfc4668a7d0eaa) (w 0x7a40f581e5114a 0x3c52464cf331e4a 0x7ac0f484c706e6 0x211276dc1e5114a)) (q (w 0x7ac0f48edb1e62 0x232445981e5114a 0x3b6e46488b31e76 0x1d645b180751a85) (w 0xc44422812705e6 0x22940f581e91db6 0x350e46488b303ca 0x211476dc3111de5))) (q (q (w 0x3c643628127115e 0x1d744be88cd05e6 0xee43f387df1452 0x3c4c2e688bb117e) (w 0x79445281eb03d2 0x23244598d43116e 0x199c2a186a083cb 0x7960f288c4908b)) (q (w 0xb1a452c2bd0601 0xc3c6f048af8de2 0x1f9c3ae8ade9167 0x150c1dc8afa916f) (w 0x2326320848a917f 0x1692466c0c71775 0xd6c1bc4a298856 0x143e1fc850e95f7)))))) (q (q (q (q (q (w 0x35b420d862b1575 0x350e51d84769777 0x378633388110d05 0x8e42db83cb0b91) (w 0x1d345298b630fae 0x7b40f381e90e8e 0x7ac2e688bb058e 0x7960f288a103ce)) (q (w 0x1a6a0f3c3931a2d 0x115c2d141e98bea 0x12d461441eb83ba 0x79446241ed88ca) (w 0x24e049884c83cb 0x3a1a426c30d18e1 0x3adc04948a188ca 0x23160828da09177))) (q (q (w 0x2432638c64d1de1 0x119474d490d8d92 0x368632b8e409a2f 0x1ed2720c5d31ce1) (w 0x140c6a247b58a2e 0x38260058e089a8b 0x1f02678c67119e1 0x41448847c18d92)) (q (w 0x387e1868e1e9223 0x386a579c65515e5 0xc346054e1b8a86 0x15bc1f585729817) (w 0x15ce2348d348adf 0x1f4a678c6bf19e1 0x194460547d387f2 0xc00581b89817)))) (q (q (q (w 0x3b8c65a84748373 0x110c21f8067191a 0x79407383cf07a6 0x13ac27b83de996b) (w 0x39c62d48ac69a6b 0x33e60f280d519f1 0x16fa69bc5271a6d 0x1a5c34d8d590c82)) (q (w 0x16fe085833b0a5a 0x19041378e7d0915 0xcec5168d590d36 0x2a9273ec52d0216) (w 0xaac4574aa580ea 0xa1469882369d0f 0x9e6654822104f2 0x8c6a380b10dbd))) (q (q (w 0x263c16585b705e6 0x1cb43958a3312fa 0x16a417488e90556 0xa160f282210402) (w 0x3a1c3ed83cb0b6d 0x1cf414283cb8472 0x9e42d482210b92 0x32a42ea82010556)) (q (w 0xf2c2e4427983ca 0xb2a142c5a90442 0x2af423a43cb840e 0x88c03182389a63) (w 0x3ade3618aa29d37 0xb3a735c6c91cd5 0x1a4c27484771476 0x3c4611082f29de3))))) (q (q (q (q (w 0x8540e180050351 0x146c5164f13990e 0x30346324f158ce6 0x39be73785b6981b) (w 0x1e8c52987850fae 0x16a422d8b030f3a 0x3c96206869a9e33 0x3bf250fc30d143d)) (q (w 0x18f471acc3d1c6a 0xc4408286630c76 0x26ac7264f31898a 0x49c03a83b902ba) (w 0x11e47718d349e67 0x125a79dc1e51606 0xee479fc4630236 0x16d414c8e229e87))) (q (q (w 0x1e143eb823d07aa 0x3a641654e2396c6 0x56c4d589769d33 0x1a0c5838bee9e8b) (w 0x17125f7c62d0c66 0x9f413d8abf957e 0xec2de83ae84fb 0x170e1dc85c29e8f)) (q (w 0x25346c14f498b52 0x19c432a864a9b07 0x17d419c869a9e97 0x144c2918d829e9b) (w 0x9cc7838c7e9e9f 0x360c2b08aa30c1e 0x3d3c50486930be6 0x19c445e894d1512)))) (q (q (q (w 0x159425e81ea84e7 0x3d3e08d84949b07 0x44e00580030225 0xbca7a8c3b9092d) (w 0x356a7a9cc651a06 0x11ac2594d5b821a 0xacc1794f558ca6 0x1bfc0744f57825a)) (q (w 0x822074c1e50da6 0x4046fd420984b2 0x4147098efc9bf7 0x152c2a2893c9c27) (w 0x22442a1889e9eb3 0x278424c4f599eb2 0x16cc12f85ea93c3 0x167a7adc62f0b6e))) (q (q (w 0x1afc5514a299452 0x4b409a80e89ebb 0x14942d04f5f824e 0x12d477c4f6188a2) (w 0xbbc02381389ec7 0x17c255413985e2 0x1542554f6580b6 0x4cc17a4f6780a2)) (q (w 0x154c50d4f6986ca 0x227b5c1e50a9a 0x122a7b6c453089a 0x4840af4f6f8c8a) (w 0x160c1fc857e9ee3 0x2fc60f28bf09ee7 0x1ff2609c1e51825 0x79464c47fd83ca)))))))))) (q (q (q (q (q (w 0x1b4e0f286d29933 0x1b5a000c1e50001 0x79464646d783ca 0x1b860f286e0991b) (w 0x1b7a3a5c1e50e95 0x79439e46df83ca 0x1cfe0f2873e8e7b 0x1ba239cc1e50e71)) (q (w 0x79447546e983ca 0x4ee0f2813a91d7 0x286a66ec1e519b9 0x7946dc4a1b83ca) (w 0x2a9e0f28aa69b73 0x35ca6abc1e51aad 0x7946504d7383ca 0x38b60f28e2c9943))) (q (q (w 0x3b8a3e6c1e50f99 0x7947854ee383ca 0x3c2e26d856c83cb 0x37fa7bac43f1435) (w 0x12e449c4f778c9e 0x13144294f7990ba 0x21427bccf79096e 0x245a7bdc921097e)) (q (w 0x2bba7bec0ef01f6 0x3dfe1ad854b16aa 0x3e06287873b0f75 0x7440e980450dc1) (w 0x3e0e07081ad019e 0x1160e8804503a5 0x143c0698ee3033a 0x1bf438c87b91f06)))) (q (q (q (w 0x160c7b9841f07be 0x1da439185d50afe 0x15c20cec7710f96 0x24540ce41d189b6) (w 0x295c4b986a706f2 0xd6c2a586a50cde 0x1b7c39e450f9efe 0x3dee7bc8f7a8e33)) (q (w 0x240c47f84e91561 0x1f2c78188bb0afe 0x1dc40ce898913de 0x143c1bc87690ed6) (w 0x1a943378f7f018e 0xd6c353897314ae 0x804499419d8a96 0x22ee223883c8a1f))) (q (q (w 0x6761ad8f1d0339 0x39c42da84010bd5 0x70a2f5c2010b52 0x1401b80330352) (w 0x3c0e3268f5c8353 0xf7a78ec4bb1bb5 0xd2c6dc4f7f8dc2 0xf3a7c1c37906fe)) (q (w 0x17127c2c43f076a 0x3e1e52982f30c62 0x11b432b81470959 0x3c962058f249f13) (w 0x1a4a7c5c7d71ce1 0x35c4384f8d8c86 0x18b43764f8f81be 0x30442d94bdd97ba))))) (q (q (w 0x3e461858c4c9823 0x3e4e0a18f67030d 0x142a5e1c1451785 0x12aa285c6fd0f72) (w 0x10a41e247b9878a 0x4de36b81369f2b 0xcfa7a2c1211e89 0x1e3a7cbc243049a)) (w 0x1e827ccc5410a76 0x3dfa7cdc1010616 0xf9d872a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(19,130868728892618215167950853),(20,515044718053547161499015979150),(24,66800826099900788803485832),(34,10551960982613777399815),(38,84929621543246900267909127),(73,548888),(90,10404368998033204142103),(92,12544200348019135275027),(93,124824616366432827151122451),(95,119859250946199),(97,9076856547839504171159),(116,163423802254450952530827460612),(118,1026920227353051161),(121,77380661420849021799112919),(137,954862087519248519),(155,163424406791147737239764647940),(156,6288235297788053268561628361850898),(157,212945636025492529259076435972),(167,631425893781167081870622892194),(200,34086538346513),(204,1589840495839526974),(206,69825498357791),(207,77380587620352029118365877),(212,66498963705999737574629509),(220,8154415732221512163463),(223,633902378470239620021729198242),(227,4612077878327770341405),(232,1144037465621504206),(242,421967749017640905964235237204143015870468),(243,972894631593811989),(244,1153060607593250989),(245,9445746397715736240273),(246,1139534415213011092),(260,10773348927599706152964),(264,98967590576260),(265,125357010657445),(266,125355869642884),(267,125356406513796),(277,12215238823),(278,11678310534),(279,12215181446),(288,9408947493957323702462),(291,1860056472475123774),(304,15385070972624821321740),(307,1139548160517742812),(308,8449626707038779580580),(313,77380661434359820010135652),(316,13208323652227932004396),(318,13209264902900382294054),(322,13209201877794769248292),(323,126941269622481847775969294),(324,1585447395251576900),(328,454902048962773000),(346,14757656497436332810258),(352,837769598330101906),(360,1148557009912430780),(373,1603350193599430733),(374,247718872306884616),(379,128150822743997068924469279),(383,855785096552431766),(387,3579082707856200441864),(399,15975429841075831193626),(403,579424855201029313284707827860),(404,9224480046622017315003),(405,1108009767241474203),(406,1720444885033271327),(417,138551150149788),(419,1720444885033271351),(432,14093884496543291498527),(435,1396146124410314777),(436,9408893424920318804130),(439,17047216310),(441,1148554809278398648),(448,80273342496835),(453,887298196832829572),(454,896305396087570564),(455,950348591616016516),(456,1868003),(465,11953940565911115702276),(470,116561924366468),(471,125358017388676),(472,125358554259588),(481,8191327264457945718919),(482,13826056326),(483,14362927238),(485,11363649242107861958661),(495,15053020595190753755202),(497,923326993851793540),(500,932334193106534532),(503,986377388634980484),(505,119860593524899),(510,9076798002144061571143),(567,981902380739747986),(577,1139547608681193629),(590,77078208505924642261098677),(591,170428463505430),(597,999917878962077846),(600,1387137825643929625),(616,2302014),(620,126035018123768025208995866),(623,9445746396066468855963),(625,279253415144636424),(626,968373436022988947),(627,9408852908469007302810),(645,2150173130585465956269840052797468),(647,1026938368556441637),(686,2555846082063747991168796903096350),(695,139653010940118),(697,1026939476591943827),(725,1135037413527748780),(727,130307430326404),(735,9445872502353392214173),(737,196819964149847),(756,1639370194458083372),(757,13430833035304396824620),(767,1121500773102297238),(773,1648386740299874350),(777,139654017433774),(794,1878068121400131634),(829,1144052860663316666),(837,572008833883758630),(855,563017030140936221),(860,1153061708313116862),(861,1135032458745126981),(862,74961592143371466979074180),(873,1751936540138848260),(874,233659576123417),(875,1769950938648330244),(876,572017632124321840),(877,3449113),(878,633901773896631307477961785506),(879,1823994134176776196),(880,1842008532686258180),(881,7748447747163028619411),(882,1878069770264682516),(883,563000536660877332),(884,1751958533056086060),(885,51682885427222),(886,562996686222671901),(887,15237560078127449128986),(888,3547445),(889,15385134030717125541914),(890,1116922946707988488),(891,3350797),(893,3481873),(894,14352044320389790793794),(896,436900846270709768),(897,34088081997832),(898,2629943),(902,2629913),(904,3514649),(905,3547417),(907,3318043),(908,262463237744553761983627837444),(909,3416349),(910,572025878327517215),(911,3514653),(912,3547421),(913,3383583),(914,250092300902524068195958235158),(915,3547423),(916,3252517),(919,3547433),(920,163279154626568),(922,238047488950280),(923,14499618272979467206722),(924,1783483730447679532),(925,14794766178158820032578),(926,1819512527466643500),(927,1842030525603495980),(928,14942340130748496445506),(929,1531274456948449348),(930,3252549),(932,11401231821130778976294),(933,1787965337157812228),(936,1144034165945630846),(937,1121499673590669476),(939,38387896201690914952200230),(942,3547447),(943,2990405),(944,74356907868128918665355417),(945,80273342496875),(946,1116962534965649500),(947,1026900988382969956),(953,3547457),(954,954843394345042004),(956,1134987379439861884),(957,1143994578694602878),(961,3449161),(962,3481929),(963,3514697),(965,963850593599782998),(966,819735405523927094),(967,14610298737421724516418),(968,684627416702812184),(969,1008886589873487968),(970,810728206269186100),(971,12433582936723997425730),(975,1135011021691650204),(976,8449437547608159715461),(978,228700096462856),(980,9076874545743393079471),(982,77380661434325732129390767),(984,26297162157932335384018966),(986,1153060607526371541),(987,609133602681357536392912240786),(988,8191327264457878585478),(991,12950091770787864870978),(992,77078356066362584630313108),(997,3514721),(998,6247244621162274576897000062631940),(1001,1878056575655616589),(1002,3449189),(1003,3481957),(1006,2941225),(1008,3449191),(1009,3481959),(1017,391843407708020753),(1019,13135468944696331903012),(1020,1860053722890649650),(1021,229254952943669),(1022,762603103169222970812622077958),(1023,968375087236669593),(1024,8412544059460740612233),(1025,136354073264332),(1027,3407934),(1028,7268841412844082880644),(1033,3137893),(1034,1116993323170717828),(1043,3615953696699328020502),(1058,14093884498193632993367),(1062,1121500773102297223),(1063,1396163716932059167),(1074,1585336894333091871),(1079,1544768760739938326),(1089,9408852905718818726041),(1094,80273342496798),(1104,1121518367436087446),(1106,9076653871010986516646),(1108,1724912745834758166),(1110,1612482187222589519),(1111,238047824592932),(1113,1139547610023387289),(1115,1616862088905793574),(1117,1134986279256858705),(1119,38386973832958183658012697),(1121,631420148985217471730276384918),(1122,815235655193903188),(1124,1130524467044843668),(1126,990910679572062229),(1130,77380661434359819607163062),(1140,1491011),(1141,119998505593084561080893444),(1152,1144039658134085701),(1154,139650191056927),(1156,9445746397716005191887),(1158,1148541614803321039),(1160,544758907138954726934582444164),(1161,117658684162199),(1163,136349240836228),(1165,3210012722242485739540),(1167,38386863152510234679238678),(1203,21475287071),(1204,188022797295698),(1205,1540284404713799759),(1206,2892057),(1207,3579091739243838603272),(1208,9076653869361651949718),(1209,1720444885033271358),(1210,14093884498192558907423),(1211,1540282755446382614),(1212,3547198),(1213,1720444882952806462),(1214,3416421),(1215,3468379737509561810952),(1216,3579060201952221798408),(1217,12618009843414641926169),(1218,1387155418165714969),(1219,9408812373322977894598),(1220,3383639),(1221,2810185),(1222,423386198292217864),(1223,3383607),(1224,1896029188494884872),(1225,3136225745947647483926),(1226,1585320401323089951),(1227,3416445),(1228,563017030140936284),(1229,4612235516962065334364),(1230,4612235513113774637133),(1231,55011880739633654970171446),(1232,26389956968468),(1233,1261055728110739476),(1234,1153061708313116883),(1235,1391671665264181284),(1236,66498963579883003948712076),(1237,2810137),(1238,1265563178176757782),(1239,1860056471401062422),(1240,12655038443398636167190),(1241,1540282755446104086),(1242,1130524467246309524),(1243,77380587570808037050065044),(1244,11437373172956055117855),(1245,1153061709319864540),(1246,1531274456680013844),(1247,9408839395470833500310),(1248,3383679),(1249,3137917),(1250,9445881521099733065791),(1251,38386863152508585411797014),(1252,4685864854623212724255),(1253,1387154318519672857),(1254,1148557009912430812),(1255,8707854093673433104436),(1256,1153060609405583580),(1257,196819964174406),(1258,8302025742199402438809),(1259,2810197),(1260,3121200),(1261,1153061709319807196),(1262,7674552683927042113669),(1263,1153061709319733436),(1264,1589822351347335190),(1265,110629920931002779878080558),(1266,210562987049040),(1267,4612235508163019161636),(1268,2941271),(1269,2548021),(1270,1603336998251692068),(1271,3416405),(1272,2892117),(1273,2892097),(1274,436900846270660656),(1275,34088417640484),(1276,20737146928),(1277,38388006895682650443800607),(1278,1873550777609060432),(1279,3449173),(1280,29319919527918515213860884),(1281,1153061709319864508),(1282,1720444884831944759),(1283,3137857),(1284,1148557008301686972),(1285,209464347869254),(1286,689132662241525788),(1287,1860020734655873062),(1288,11363577185613537116185),(1289,136905774579798),(1290,1153060608197492924),(1291,1153060608666992819),(1292,9371635122109512581172),(1293,262470492037476332793191841836),(1294,1153058408905760952),(1295,1153058408301519029),(1296,846777897163399315),(1297,959370087072440467),(1298,990910129817165977),(1299,9408695262688423854230),(1300,9445746396616225054880),(1301,1139547059999326365),(1302,9445872513898734067869),(1303,9335025395928627650708),(1304,1053947328648847525),(1305,3416373),(1306,1153060607593390268),(1307,1153060606586618013),(1308,238718269719232532),(1309,2793781),(1310,2924885),(1311,30528992889958886600376340),(1312,3579082728199984545812),(1313,9334881264245931221140),(1314,238049971871749),(1315,25703202864),(1316,29140413972516),(1317,128150748948012475185659933),(1318,3514709),(1319,9297843613625530097688),(1320,725165861937872926),(1321,3383655),(1322,2941285),(1323,1720444883154198590),(1324,950360688727212182),(1325,9335052421375286984858),(1326,77380587521269540660576461),(1327,9408668240540568174742),(1328,1878047778421514260),(1329,1139548160047980764),(1330,9445872513899069612189),(1331,633896030576569881606447734944),(1332,115465033918152339079282710),(1333,7932928714643804045462),(1334,968375085894385718),(1335,2547774),(1336,1860016886029533206),(1337,572025878663118940),(1338,117657408553009),(1339,4686035995256873697318),(1340,1121498015665127448),(1341,9187433413538822406168),(1342,1396185707164614694),(1343,3375166),(1344,30240126844959),(1345,69822679760934),(1346,69827377725502),(1347,2531625),(1348,9445881522749001441487),(1349,65288783381671362859958405),(1350,19931840560),(1351,169330361147412),(1352,684600476050317336),(1353,193528878342238),(1354,3449175),(1355,4686022481711024300054),(1356,1724930340168548422),(1357,175930383663135),(1358,119688342092277903713206338),(1359,436899746759098376),(1360,436900846270726152),(1361,9445881522749001547998),(1362,10201726985),(1363,14647975849154721341465),(1364,1121496924677243028),(1365,9335106447525834768546),(1366,3449129),(1367,210565000568924),(1368,1121517267924459668),(1369,563017030140919888),(1370,169328482099236),(1371,1603349094557589540),(1372,436899746759081992),(1373,12618144956902162448454),(1374,187472101801992),(1375,13209264933137824538662),(1376,1396149973036736550),(1377,9335106447525364908189),(1378,13825794191),(1379,1603336999258325045),(1380,4686022487209388245054),(1381,572024229395562527),(1382,1603340847750471748),(1383,9224480046622017282231),(1384,3514711),(1385,2810167),(1386,3579082729298824781846),(1387,4686035998007800537158),(1388,1333121018596032550),(1389,9334881264245931221125),(1390,3579091739247999860806),(1391,1396185707164639270),(1392,9335160511064878760114),(1393,12544222866021097578525),(1394,2891838),(1395,53332622934078),(1396,1531274456545656883),(1397,1540282755446382662),(1398,563017030140674077),(1399,34088417640468),(1400,34088551882772),(1401,5192928278685214803058177340702882),(1402,68727664902206),(1403,69822679785510),(1404,26297162157928486757777430),(1405,21475876895),(1406,8634103167071704154309),(1407,180325276237849),(1408,153941761531912),(1409,1531279404817883218),(1410,810733700538114069),(1411,3121493),(1412,187468410421256),(1413,18790686740),(1414,810717758425391156),(1415,4685909894469455069254),(1416,1396198901773951014),(1417,180324605132825),(1418,1026919676791791668),(1419,563000536660877337),(1420,1026920776303419446),(1421,14020088513049064480837),(1422,846777897297813668),(1423,810727104274112564),(1424,1153058408234655928),(1425,563003285439946777),(1426,1157562005512503348),(1427,9076798001594171441302),(1428,8633927506343123763357),(1429,68726725247024),(1430,208915598639187),(1431,1878069770264944708),(1432,436899746759098436),(1433,141303955308668),(1434,77380587498728999045275796),(1435,105015575691437),(1436,2531609),(1437,2924873),(1438,2924841),(1439,1121499673590669445),(1440,828761849185280148),(1441,15975263202941212065817),(1442,180871340670984),(1443,180871340654600),(1444,4219251282054889239463588514594948),(1445,3136315826187538694152),(1446,18858098736),(1447,3579082725447514095624),(1448,968391031027835033),(1449,11437260579115939127321),(1450,1720444882952634419),(1451,8412165687813412691976),(1452,1585335794821480533),(1453,2287643984011888607240),(1454,3394583752915957219336),(1455,12544222866021097775172),(1456,3407920),(1457,3481897),(1458,572025878663102495),(1459,12987079838376353505309),(1460,3394583760612538630164),(1461,1531332181376016466),(1462,153935319080967),(1463,98964569841716),(1464,153941627314198),(1465,1396146123605008409),(1466,9445881522749001547966),(1467,117651435364375),(1468,12618144956902162473030),(1469,6715317457704702353462),(1470,819702964561322007),(1471,1067457028019355804),(1472,1265540635704983572),(1473,1955580071587468181512),(1474,153933305774085),(1475,1396146124611698710),(1476,972894631594008597),(1477,1540278906014556182),(1478,176473294159880),(1479,26389956968456),(1480,3221430294),(1481,69827377725495),(1482,954809304182104087),(1483,524949447293595765234907906064),(1484,1261037034399662085),(1485,1333121018595950600),(1486,34088551882790),(1487,9076770979996205498463),(1488,62870636653085369849487502),(1489,208915598639155),(1490,1927609366165757972),(1491,1134975282328625239),(1492,423386198426460182),(1493,3579091736498750930966),(1494,1333121018595950617),(1495,9224480046622218576019),(1496,176478126571600),(1497,38386973832974678278848541),(1498,1135011022027194523),(1499,1144052858179518559),(1500,572004987136565279),(1501,945892588104301574292467490895),(1502,1134975281657208855),(1503,1396146124611698719),(1504,1720444884831887391),(1505,8191327264458348617881),(1506,14130777965448451899423),(1507,3579082729299630407711),(1508,2621457),(1509,2924825),(1510,76169374120719644240347284),(1511,14093884498192760496183),(1512,990909030103941189),(1513,34088551841814),(1514,216193674512613384),(1515,972895731307806868),(1516,2924887),(1517,4612235508165301149716),(1518,562997787881807901),(1519,4685720713594532995080),(1520,162730942447641),(1521,115465624213971494347784254),(1522,196819964026950),(1523,1860047125082587158),(1524,6715317451105014849557),(1525,12544348967910376710164),(1526,1062975419295621284),(1527,4612100396325772959764),(1528,2150128559605231334346751075393563),(1529,3137895),(1530,9445854497301537136824),(1531,74357129233564152391721113),(1532,117657945956485),(1533,196271215165548),(1534,9076811514592278274246),(1535,972895730301067411),(1536,13135613059885548470292),(1537,1117010917370028164),(1538,954810955395702807),(1539,1950072384023330824),(1540,53332152672281),(1541,9372067511108275445910),(1542,187473511243814),(1543,9076694401758298259591),(1544,3984951637364395507720),(1545,38387490355314592152240172),(1546,196818151981094),(1547,188570942341128),(1548,7785354762053053759622),(1549,1585335794821480477),(1550,65288783476258500376731781),(1551,1535786853340037188),(1552,7221171720671603680784827072421956),(1553,9445746394413442785361),(1554,102767107193236858792738836),(1555,9445746397715736682656),(1556,9335065929974743187604),(1557,9445746394417134690464),(1558,77379554476576516559077533),(1559,9076626847213795205143),(1560,7969822190145161576581),(1561,6936804533563037032601),(1562,6896653167013176954001666823831620),(1563,9076811516241478590614),(1564,1153060609606852796),(1565,454911396824776726),(1566,7969952822025031950489),(1567,1396163716931960863),(1568,9408852906269715513494),(1569,180325276221457),(1570,3210102798083458121750),(1571,628938225310561773968026812438),(1572,196819964059686),(1573,139650796069038),(1574,9076626847213997645974),(1575,626468995135826796303411855517),(1576,27917795376),(1577,5132071146352543551689834926194838),(1578,196819964174374),(1579,1860056473481756734),(1580,9408852906269715611798),(1581,117659959222405),(1582,636369190424472543453699539080),(1583,29058646064),(1584,7010591510958259429526),(1585,631420148985217473379543826582),(1586,196819360079910),(1587,4686035992509906411542),(1588,76775866172376166591283348),(1589,208915733127260),(1590,5192928284428055190603983178080418),(1591,954848893111279751),(1592,1148557009912266936),(1593,4685968444563615367206),(1594,7047444454062500708488),(1595,7969952822021810364549),(1596,572025877991653407),(1597,1720444885033402430),(1598,1720444885033213983),(1599,77380661402821425928437922),(1600,1135007169977704471),(1601,1130533264211607716),(1602,77380587570812985120686244),(1603,15302172813),(1604,846777897163571333),(1605,564567155771016743521378082964),(1606,262468981064678267941168398340),(1607,12544240884268098887705),(1608,3394583752916225695752),(1609,436895897662758937),(1610,34086538362900),(1611,1032498819066746063026261762116),(1612,32038969451238373051219972),(1613,9445881522749001416894),(1614,77380587534779238151815349),(1615,1026924081684349109),(1616,14647012062339038109700),(1617,1139540462862303411),(1618,9261373529272213880982),(1619,1261023840260128773),(1620,196819964174391),(1621,1585320401323122719),(1622,1531277205727518788),(1623,9445881521099733065823),(1624,1153056760309465214),(1625,69827176415294),(1626,56498842713681530262198909688802091029),(1627,69825297104955),(1628,4686035998008270356542),(1629,572010485097603134),(1630,103366442524835),(1631,1396149973036482579),(1632,1396149973036507155),(1633,1585336894333083677),(1634,1585336894333083733),(1635,9445881522747390746814),(1636,1585320401255964703),(1637,1261054626988498963),(1638,38386973855492675073204244),(1639,9408956492909435797708),(1640,77380661434360918649176254),(1641,27808430076882417189330964),(1642,1130504673687797908),(1643,1153060607593251003),(1644,16644038719),(1645,154486752968712),(1646,63473212927221098099327446318045315116),(1647,887303695062114436),(1648,1477236207812411397),(1649,454900949451046920),(1650,3547184),(1651,196819158614071),(1652,9076798001593969074199),(1653,196819360014391),(1654,8117540287063797440669),(1655,9335025395928627847325),(1656,1148557009912176828),(1657,999917878961037335),(1658,8117540287063797440645),(1659,572010484359102495),(1660,14942159953224739758086),(1661,1396183508611162150),(1662,1477236208819634201),(1663,1396146124410241031),(1664,68913457641418787041517576),(1665,2941239),(1666,18790686742),(1667,122408425186410819356295234),(1668,13023973324872827199510),(1669,1585335794821406800),(1670,25503432811),(1671,990910679573217301),(1672,208915598762076),(1673,208915598639163),(1674,9408965508355497582782),(1675,9408960992110882447510),(1676,1720444884831576111),(1677,981901280825409620),(1678,18858631199),(1679,3579091732646768836616),(1680,29059178555),(1681,1148554810687684792),(1682,1747464832456163372),(1683,37480722203628425615786028),(1684,37480722203630075017445425),(1685,4990007617582793537179848369389702),(1686,37480722203628425615786033),(1687,8412688192243149996164),(1688,3394583760616229994504),(1689,1148557009711120606),(1690,123314344747336099095494722),(1691,9445872502354197520541),(1692,9297978721614351212598),(1693,195720251220004),(1694,1148557008100319422),(1695,196817279410214),(1696,1153060608197230779),(1697,1391662868097286164),(1698,1878069770868924493),(1699,196819158228999),(1700,153937332346885),(1701,196819158818895),(1702,572025878662799389),(1703,1396220891536703526),(1704,195720318328900),(1705,119687567288490562035482690),(1706,34088551858198),(1707,168797668150216573936684183442075429158916),(1708,77380587498732848476881044),(1709,7859209291242790887558),(1710,210015244607582),(1711,4482939947130961613721524744781852),(1712,13134536697925876686916),(1713,196819359555591),(1714,990910129817288852),(1715,21475319839),(1716,1265581320588156950),(1717,881490688558824548731148017732),(1718,14094897809210108289103),(1719,21475876923),(1720,1477234009393643528),(1721,207993875794555024665588318212),(1722,108312969494662),(1723,195719848296484),(1724,30239791243286),(1725,9187505472788772593836),(1726,1607835650211070020),(1727,34088551841800),(1728,1333086381831946245),(1729,9445881507353757687953),(1730,1711543788650594349),(1731,1333121018260299781),(1732,140204712886460),(1733,169876224393236),(1734,216192575000969224),(1735,14094897809208564785231),(1736,8117535783463230546077),(1737,1720480069539807326),(1738,972895730300797023),(1739,1603372184301772868),(1740,175925082054687),(1741,195720251220036),(1742,34086538346504),(1743,623989487689483388551901184148),(1744,7969961830873688367239),(1745,1153061709319471277),(1746,170427993702447),(1747,1589821251701587988),(1748,1445725307562344510),(1749,269902968788186869195566759980),(1750,53332622934064),(1751,3579091739247865643028),(1752,194065480204296),(1753,3579091739243838619656),(1754,1144052852139499615),(1755,5192923331759285186911614091829302),(1756,222108462825521),(1757,140204712566957),(1758,981902380337037398),(1759,1720444885033402462),(1760,66498484090639526938181777),(1761,176478193500198),(1762,196819158704207),(1763,1153061709319676109),(1764,1765480330611507246),(1765,74357129233564152391909510),(1766,7674638256168252850309),(1767,1585320400517718047),(1768,1148538315999994054),(1769,16040648838),(1770,1153058408234418329),(1771,193520556818449),(1772,21475876919),(1773,9335174032859279851704),(1774,1121520014555783321),(1775,619044376919506660841263349906),(1776,237503035449436),(1777,9335065929974743072916),(1778,1153060609606852828),(1779,564565946697609663854377377940),(1780,14056833362067144081428),(1781,15827720793143261036564),(1782,77380661420849020725158022),(1783,13826056329),(1784,1148554809278136473),(1785,436900846740570120),(1786,609131788111892360949530787975),(1787,1540298698834763798),(1788,3579091739247999860758),(1789,65288783476248604302254213),(1790,227055460081746),(1791,1139547611432943800),(1792,65289927187904617560219783),(1793,3579082729299630088214),(1794,14966907014),(1795,74356907868128918732193926),(1796,1121515068900688019),(1797,8153897781426362400790),(1798,13221855397),(1799,7969822190145161560199),(1800,4612122919274464075798),(1801,68916630859771112412356740),(1802,8412544059460740612228),(1803,13209409039531485216806),(1804,3726665691837676298322),(1805,4685909891720205819926),(1806,9076770979996407218326),(1807,631425893781167077472576381090),(1808,227055929843750),(1809,1052326413426133666460315451400),(1810,188022797295638),(1811,11678310551),(1812,855785096552300583),(1813,37480722203628425615786021),(1814,56826646987983072070380302455355416580),(1815,188572821405734),(1816,9187437930889862357145),(1817,1148557009912316094),(1818,534854480019640030567171563668),(1819,454910297111822356),(1820,1013430876867567764),(1821,9445872506202488479932),(1822,1616862093402554430),(1823,32644723813297375276466196),(1824,15053034108739421585474),(1825,1531279404817883156),(1826,195720318328868),(1827,3579091739248268337174),(1828,563003285842878486),(1829,1531276106215890964),(1830,12617964804669589348377),(1831,169328482099220),(1832,990910679573217413),(1833,572025877857493021),(1834,13826056359),(1835,7268863942938726662278),(1836,1261037034668236822),(1837,175925551824927),(1838,9187491980684071469264),(1839,12655038445049581330454),(1840,1396198901304148006),(1841,9076622340864584368191),(1842,7822126636516986896468),(1843,3136315825087020679188),(1844,3579082729299630284831),(1845,9408852909568585629841),(1846,572025877857550365),(1847,108211996414526002029060164),(1848,195719848296501),(1849,1153061707440578750),(1850,1387155418031472669),(1851,195719848288309),(1852,9335178530960543547549),(1853,16710926403),(1854,9445872501803636400285),(1855,9335178538108174377117),(1856,77379554490087314904318097),(1857,2924853),(1858,9076770979996205965462),(1859,238047958835236),(1860,38386973864503722618839062),(1861,38386973864503722148880409),(1862,9187325324955051303060),(1863,4501446951832146821140),(1864,5152341173534926822957440892027030),(1865,228701640097800),(1866,9335174021313602404500),(1867,972894631594926228),(1868,30528992813381748808515604),(1869,162730137034759),(1870,30239925461014),(1871,30240126787606),(1872,21475344401),(1873,210563859497030),(1874,197367035363353),(1875,8302007727800557535380),(1876,1950087779065298964),(1877,196267523735577),(1878,9076798003793396162710),(1879,9076798002144061571207),(1880,1121518367436087431),(1881,20871307295),(1882,74356907868128918665224327),(1883,9408979023553500029150),(1884,9445746396616224137297),(1885,633901773121827542679561085076),(1886,139104127328388),(1887,1950128461331185702),(1888,1616862088905768998),(1889,572010484829044791),(1890,9335025395928627650713),(1891,1139528917520195737),(1892,1153061707239252158),(1893,1130525566757953671),(1894,77380661308244735987212496),(1895,990910679572709523),(1896,9445804952206936891567),(1897,1400686560898859058),(1898,609131789255622022017462886550),(1899,9076798003793396162695),(1900,1153060609606779089),(1901,9445854497300731568281),(1902,4685968444013859700798),(1903,9187469458837173674137),(1904,9187437916045448609949),(1905,15089819494550180372486),(1906,1878069770600489028),(1907,68010047175511386971357332),(1908,1139547609218080921),(1909,9445746396612466040913),(1910,7932955736241568268438),(1911,140204712960220),(1912,5192923331761277002917761473871892),(1913,9445854497300731592857),(1914,1603336999258464292),(1915,162730136969224),(1916,9335065929974743187652),(1917,1148557009039925461),(1918,7859141737249454194841),(1919,7969880750134456926341),(1920,1144037465621381325),(1921,1148557009912447198),(1922,981897982155882520),(1923,633901773896631326170330546338),(1924,8302034750497363517593),(1925,1008928926910300366),(1926,15385147558008279416877),(1927,138551150149807),(1928,170427993702422),(1929,4624934149143260406514033485914260),(1930,1153060607526084765),(1931,28412966877252667945951263),(1932,454914145738465348),(1933,27649359920),(1934,9335174032859279843512),(1935,572025877991768095),(1936,69827377684511),(1937,136904298913976),(1938,1153060606586691772),(1939,454915245249708054),(1940,1603411766250586148),(1941,8301827550826086908040),(1942,153933305774097),(1943,1153061709319610556),(1944,1153058408100176025),(1945,391858251249164308),(1946,9335065929424987136153),(1947,950360688592978068),(1948,1121495819527831577),(1949,462801633332184016474644802299873380966406),(1950,1153058408234393753),(1951,1540278906014343187),(1952,1148554809278390456),(1953,188022327025683),(1954,3468379745756301697044),(1955,13691822245),(1956,196819964174423),(1957,9408979012556504359090),(1958,1153060607593193645),(1959,12617996332616565071891),(1960,188022327492630),(1961,3726634146296836177942),(1962,9408839397120100843670),(1963,1396163716931960851),(1964,139652338819167),(1965,110025384225213620800815172),(1966,9408979025203304448222),(1967,215421516141055859897210675204),(1968,9445746397714998100125),(1969,9335065929424987373764),(1970,999917878961823879),(1971,999917878961578119),(1972,11437553330685045162015),(1973,2576128491667288936085707345477676),(1974,8634089656273022886021),(1975,1022438075987951764),(1976,1261055726500126728),(1977,193520556818509),(1978,2150175605558518084890695901233196),(1979,1139547609419669688),(1980,119311306506264),(1981,1121515609998917656),(1982,1116979029519540358),(1983,262470492037476332790507159556),(1984,20605184100368234344513846969725632540),(1985,222122824515639),(1986,1477234009930588228),(1987,15238406781245405315094),(1988,999917878961954963),(1989,233652999454773),(1990,1153060608667254963),(1991,954848886466486293),(1992,9076622342514455814294),(1993,67103352950413652806238343),(1994,14027382918),(1995,103915929854108),(1996,119687567288493311217205314),(1997,8449433044008532385925),(1998,2150158272886700103058918511525892)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752987,get4 s2752987 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752987 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc27cfc6511bfd 0x8f27d0c2ab024e 0x192461e4fa38402 0x41470782e11cae) (w 0x3e9e09987b09f4b 0x2d4a7d4c2211581 0x15446094b538442 0x5727d5c6a312e6)) (q (w 0x11946e54fad81be 0x170a7d7c64f1d62 0x88411d4fb18c62 0x1cb45198ab49f67) (w 0x389c1814fb58402 0x27a44b44e278602 0x3ee61cc8f189f6f 0x39625d4c3b91751))) (q (q (w 0x3ed411b4e598e22 0x119432b864a9f6b 0x1a4a7ddc5df0bc2 0x22627dec5db0bc2) (w 0x384a7dfc7731536 0x1e3a709c2b70616 0x1d2c07484f30a0a 0x3d8e2328f629f83)) (q (w 0x3f0e28f84651ca1 0x26a27e2ca590959 0x3ca01cc0350072 0x3ce2ee85e10ca6) (w 0x194415b80c30609 0x27044bd89688187 0x3ef44ad4fc79312 0x39067718e409f7b)))) (q (q (q (w 0xb7c17180fd0689 0x8841008fb49f93 0xab41578c989f6b 0x3f3603a87029f97) (w 0xb1a7e7c5431be5 0xe647384fd183fe 0x94c127836c9fa7 0x385e1dc8e169fab)) (q (w 0x3ef627484f91f79 0xfb41878dd50ad9 0x178432686b307e2 0x15dc129836d0bba) (w 0x1784326824f0d6a 0x12744704fd78bba 0x2ab411e856d0402 0xfc41f6876d1faa))) (q (q (w 0x1d44a685770532 0x3f561a4829906fa 0x1acc7ea8fd710b5 0x178432685cd0d6a) (w 0x3f5631289570bba 0xbba7ebc1330dd5 0x3f665298d3f9a7e 0x2f647e94fdb8eba)) (q (w 0x30c22d88e10926 0x24dc1dc8bf51252 0x3f7e090897e9fbb 0x3f74187885b00ea) (w 0xdb42e6894d0772 0x1ad435985391132 0x3cc49b89570c9a 0x17847ea89430c4a))))) (q (q (q (q (w 0x3f56129824f0bba 0xe741cb86031c59 0x124c2db8f4908c2 0x1cac3d7897d14a6) (w 0x80411e8e230e5a 0xc3442d88e100ea 0x243c2e885dd061e 0x18947ea895f0532)) (q (w 0xee42e6894d0b52 0x1d4188885a9c47 0xa647da829111c2 0x3f8e2ab88989fc3) (w 0x257c7f088f71c46 0xee42e6894d1faa 0x19447f18fdc9fc3 0x2c440c64fdd891e))) (q (q (w 0x216c3ae84c703ba 0x319403080750fce 0x23dc11083550522 0x257c14c8fe11fba) (w 0x253431282a71faa 0x93c12483b90b9a 0x25ec457881e9fbb 0x1eca457c5431576)) (q (w 0x238410088af18be 0xc141a482a9056e 0x3b0c47b829905fe 0x22be7ea895f0772) (w 0x45424c8fbf0f65 0xee42a18299115e 0x17344a68fd512be 0x250c76188f70ca2)))) (q (q (q (w 0x3f544af83b91fba 0x150c76188f71c46 0x257c1dc8fdd1286 0x1dbc1bf48af9faa) (w 0x804711c23d16c6 0x216c47080751f7f 0x3f7614c830f061a 0x1d447080df16b9)) (q (w 0x3f864a6839901da 0x3ef47f08dd510b5 0x3f7459089291f7b 0x24dc2e6894d0c4a) (w 0x3cf442d4fdd915e 0xd547da8fcd11c2 0xa647ee88f70442 0x24dc2e6894d0c4a))) (q (q (w 0x3f767ea895f115e 0x23dc187814505fd 0x3cf44708fb506e2 0x25347ea829904a6) (w 0x24dc12786250b9a 0xaa41634fe1915e 0x25f47e989291f76 0x23dc11e872d1466)) (q (w 0x253414c8fb50402 0x1d445789370b9a 0x22627dacfe110b6 0x8ec395898f16a6) (w 0xc3447b822106aa 0x1d47da88e10cc6 0x250c25d8fe110b6 0x22bc49b864f1fba)))))) (q (q (q (q (q (w 0x3f544af82990c4a 0x12bc6f78186915f 0x22be45789569bdf 0x8b4115805f1b41) (w 0x3ad602f8eb49f6b 0x3eee4c48a531c2d 0x25347e98b3d15b1 0x22bc10c82990b9a)) (q (w 0x67444c4ad992ae 0x3cf47e6885a967b 0x21341a482190532 0x178415b864b08de) (w 0x238411586510bbe 0x8b4005895715b2 0x11c41f888af049e 0x12dc7da45df8c4a))) (q (q (w 0x216c1878ef295b3 0x31943f3872f17c2 0x17344a68ad9126e 0xa642ef89290c4a) (w 0x93c11586510432 0xb82115c957115e 0x26247a8424f820a 0x22be2768c128bbf)) (q (w 0x2b664948ef310b5 0x12127dac1f7059d 0x18bc2e14fcd875e 0x206454a87e112d2) (w 0x11d2422c543108a 0x37c5304fd588b6 0x122407f85349fbb 0x152c44c4fe1890a)))) (q (q (q (w 0x3f9631989689fc7 0x1784326856d0d65 0x15dc1f883ed0bba 0x2de457f8ad89fcf) (w 0x1f0c3e389890f06 0x150c47b86510b06 0x10f47f3895f1d86 0x8ac2ed85dd0c4e)) (q (w 0x238256cc9370772 0x8ec7e982190186 0x1e243c0872f12fa 0x2fd44948399079e) (w 0xa8414888f70ca2 0x250c22b883900e6 0x253449b83b915b2 0x1774313843d0b9a))) (q (q (w 0x3ef2061c22b0bb6 0x30c5908929091e 0x28744a14ad98b9a 0x16da061c0c315b2) (w 0x1d2c101839d1d56 0x46c4cc84ed0f1e 0x1d44bf899d024a 0x70a2e8c90f0ba2)) (q (w 0x3bfc01a8341017e 0x123470683af1dc2 0x13a4280887b01fe 0xfc41f382530492) (w 0x216c56b89290cba 0x180c76188f70ba2 0x199c1dc8543108a 0x1b2c4ad86c512be))))) (q (q (q (q (w 0x16a406186d11286 0x62205fc5cd129a 0x1c7444c41c381fe 0x256c362895f017e) (w 0x3eba05fc0c30d96 0x19741f883ed0ae2 0x24dc06186c50da2 0x13e44cc40bf817e)) (q (w 0x94e7f1895e8493 0x199c05f82491251 0x94c365895b12be 0x30c36286d11286) (w 0x30e0d48214817f 0x22a20d4ca471409 0xd1c4d882499366 0x2c0a129c355024e))) (q (q (w 0x1f842e14341960e 0x14e4572858287cf 0x189c21e83491962 0x257c35a822b0bb6) (w 0x178405f865f0cb2 0xee47ef43ed8bba 0x3cc49b889907e3 0x14e403a83ed1286)) (q (w 0x197c32c895f1962 0x27ac16340f3817e 0x8041558fa907db 0xc4447b88e10ba3) (w 0x2534079885b061e 0x257c35a83490b9a 0x178405f865f0cb2 0x80416340f38bba)))) (q (q (q (w 0x3b459e88e08bc3 0x1774313843d1f9e 0x8ac2ed80bf0cbe 0x3cc2e6885b00ea) (w 0x21ee1aa8d7e8cbb 0x23dc1868fbf11c1 0x115c41c82a110f6 0x253403a865d1286)) (q (w 0x176c2ee85cd0c4e 0x3cc05f865f0456 0x1641e2422b90b6 0x3ea410083ec80b3) (w 0x3cc1aa85cd129a 0x23dc18888e10556 0x2fe05f822b061e 0x56a079c39908f1))) (q (q (w 0x32c7bf41198232 0xfb615682c68457 0x1a822edc2b105dd 0x35ca2eec5470c06) (w 0xe6453040238046 0x13c43a1465d81be 0x153424947438732 0x1fa241cc3b908c2)) (q (w 0x32642e446e98dd2 0x216e6dc837e8fd3 0x21ee0fe829d0479 0x16da3cbc7970891) (w 0x161244cc2030742 0x22a622183d707fe 0x110c1cb8d610b09 0x2fe05f895691c3))))))) (q (q (q (q (q (q (w 0xf5a05cc0b90275 0x87c3a548f780ea 0x118c3a5490f8e72 0x46c09286e09253) (w 0x250e3358680926f 0x16124a6c397079d 0xd3c39e495789ee 0x257e683895b86b2)) (q (w 0x1ff256bc02f031d 0x349a56cc2cf03f2 0x18a42e24b07998a 0x2cf604289a88b8b) (w 0x151409989b3109d 0x32c609a874a96f3 0x35ce1bb82311581 0x4e609c80010e0d))) (q (q (w 0x27b2383c2011d0d 0x3a1e58189ed8732 0x3aae73a863315c5 0x1d2a7dec6f113de) (w 0x1b0c64d4fbf81ce 0x3f8e1e084969f9f 0x29927f3c9370dc2 0x358423a4a658d9e)) (q (w 0x149c59a4d61873e 0x108c6df4b358d9e 0x14326dfc5530926 0x143239dc73b0f76) (w 0x18c0af450d87ba 0x179c34047bb824a 0x3fae02582389fd3 0x8e269bc6cf1a6d)))) (q (q (q (w 0x8261108fb30412 0x3ece2e985d90d01 0x221a7f6c201059d 0x4844434fef81be) (w 0x3fce10282ce9fe3 0xdd27fac87b12b5 0xac439e4ff79b72 0x3f41858a429ff3)) (q (w 0x3ff61858a5e9ff7 0xe6c7ffc3b51efd 0x314e05f8c52a003 0x1a6c6ac85e31b2d) (w 0x13cc2828f7e9b2f 0x646c0500381c6 0x217c18588fa9b03 0x3ff615b8ffca00b))) (q (q (w 0xd82803c1f9059d 0x19b41ef43618cde 0x108e35386a50846 0x1702336c25d0479) (w 0x195418450098bda 0x140c278878ea017 0xd341ab8738a01b 0xf661ec850ca01f)) (q (w 0xc76177831d0ff1 0x1b3c286cfb51909 0x17b42864fb58bda 0x250429388788a1b) (w 0xe541dd9000a023 0x10e0218feaa003 0x125c02380410471 0x1cc41f40418086))))) (q (q (q (q (w 0x7cc0f883008087 0x404e20085e89fd7 0x19c1e950158d0e 0x8842e550178776) (w 0x406e0a08778a033 0x32fa801c0d12005 0x2fc12a4cbf825a 0x299e05f8a6684ab)) (q (w 0x2ca2561c0bf1585 0x2fc5184b29817e 0xda605f83689463 0x31b2555c0bf1555) (w 0x2fc6314c6d817e 0x230e05f88c298c7 0x3a004c0bf0011 0x2fc009400f817e))) (q (q (w 0x1b7605f86dc8027 0x2bf2193c0bf064d 0x2fc0a74afd817e 0x387e05f8e1e829f) (w 0x3c1a579c0bf15e5 0x2fc0df4f07817e 0x313e05f8c4e837f 0xc7205fc0bf1ed9)) (q (w 0x2c409b431d8562 0x243ca4f6d8126 0x407e1a8873ca03b 0x408600480130f19) (w 0x2c0a811c0130ef1 0x10741e7502593de 0x275c7a844218842 0x4c007901c93af)))) (q (q (q (w 0x7cc0f782e2a03b 0x18f415c88d4a04f 0x40ae2048692a053 0xb1a7f7cfef1085) (w 0x3c811502d8c5a 0x37c46d50238012 0x40b4341502f90aa 0x40c63078aaaa05b)) (q (w 0x3c00480131119 0x21040728848a067 0x37c42b4b05960a 0x1ae281bc8dd206b) (w 0x4d47f150398c02 0x29465288862a077 0x40f643181d71049 0x244e0f889130609))) (q (q (w 0x56a81fc36b1e0d 0xb0c7f750418242 0x3f8e0988fe29fdf 0x15b27b6c0e71ed9) (w 0x410e64d8b75086e 0x1b04822c5f51375 0x4c0078014a08f 0x2fa442550498012)) (q (w 0x7c452f88a697d3 0x48442f4a5f83e6 0x19a426c504b913a 0x406e80d88fa89b3) (w 0x208e0ec81dd1045 0x1122826c25906fd 0x3c810504f87f2 0x414627d8880a043)))))) (q (q (q (q (q (w 0x3dcc49b841b07bd 0x150c06e8583198a 0x178c2dc5053870a 0x3e761cd8f9ca0ab) (w 0x415e06680dd0dc1 0x25f44f785a91ac1 0x416622585a09ac3 0x403268ccd1906ed)) (q (w 0x11d406980e70e96 0x305c249505b88f2 0x9bc12a505d8772 0x228c55488c6a0bf) (w 0x27a4632506183de 0x1e041e950639ea2 0x21f406c885ca0cb 0x41a64f48f50a0cf))) (q (q (w 0x41ae0ec84c70311 0x2182836c5451135 0x218a837c88101b2 0x2152838c84301b2) (w 0x124a839c87501b2 0x2b443e5897720a6 0x2054631505388b6 0x41de2ab889aa0eb)) (q (w 0x116c5b384fb1b4d 0x3fae1b88fea9b4f 0x31f24efc6bf13bd 0x30346124bc5978a) (w 0x26544434c2591ba 0x3daa83cc9ef0f8a 0x14544014f6b8562 0x41f67178e4ca0f7)))) (q (q (q (w 0x1692701ce031135 0x4206367907f88ae 0x25da841c6110c4d 0x2c0a72fc5431cbe) (w 0x3d424ebc45b13ae 0x4cc44d50858f56 0x13e422d8e02a10f 0xcec6194e03a10e)) (q (w 0x2dae4f78b6a9867 0x41721a0c3410d05 0x847af50898a72 0x2b742a28894a117) (w 0x1d2c7cc508d8772 0x308451e8c34a11f 0x108400c8fc0947b 0x293457583d31606))) (q (q (w 0x1f443ec89890f0e 0x30ec2db812d026a 0x116c2d483b91c6e 0x35f42db40198732) (w 0x2bae73488948843 0x2ece49f8bb310ed 0xf7a4f4c9e91e91 0x301c3d94c21a0ae)) (q (w 0x28f619d8a3c980f 0x224a61ac35912e5 0x2da26bec3551392 0x305c7a84b6989f2) (w 0x307c23a4e698772 0x35ae6b58474983f 0x27261aa89c91135 0x2d340af4fc191f2))))) (q (q (q (q (w 0x40ec1dd8c16969b 0x336e66d815e982f 0x38cc7ae82951e0d 0x424e3c283d4a123) (w 0x1c2284ac1211135 0x149483d50978bbe 0x15842b38802a0f7 0x28f607e8a3ca133)) (q (w 0xbc2299c4db0a65 0x1ebc3ae87e31f62 0xd243008f510f66 0x3ec63268e331eba) (w 0x426e28985232039 0x18d423c82c50b6d 0x3462162c9ef12fa 0x31f44214d1986b2))) (q (q (w 0xd2462f8788a13b 0x26cc164509f87aa 0x2984385815c9367 0xf9e1f38818a143) (w 0x25a2851ce3d18a9 0x303c1c649e993d2 0x386622d8e18a14b 0x3c5a853c4910b91)) (q (w 0x286a78bc54506a6 0x17a2854c50309e2 0x400482d45e98dd2 0x27bc54a8493076a) (w 0x4c440b881909e2 0x31f42ab871d0256 0x1d2c80746e998ce 0x31ac4e18bcea003)))) (q (q (q (w 0x416e22885a49387 0x39d2855c5251e09 0x49c5be50ad9466 0x264e1a98992a15f) (w 0x2102858c5cd1129 0xf047ff50b38a0e 0x42d636089629fff 0x226a4e4c9c912c5)) (q (w 0x6c1e950b79e2e 0x42b685687548037 0x25da85bd0b711f1 0x18c4166486f90de) (w 0x148c4014977947e 0x28ec4bb50b98a26 0x3b8c69a497788f2 0x42f60ce889aa177))) (q (q (w 0xd2c80f50bf92c6 0x3946a18e74a03f 0x350e274852710fa 0x168a7a2c5571e89) (w 0x19946b550c1898e 0xb164f7897d058a 0x2202861cac30d2d 0xe6416250c581ca)) (q (w 0x294c14242c58b52 0x43261aa8fa8a18f 0x23ca865c4471885 0x1cbc86350cd8b9a) (w 0x8042da87db0fa2 0x7cc6ef50c78b52 0x263c18e4ddf8022 0x1ad421b8c9a863b)))))))) (q (q (q (q (q (q (q (w 0x1f8c73750cf8ce2 0x1eac3d7897d0f0a 0x2c5455d8e6f8b52 0xee422d88db11ba) (w 0x237458a8f18a1a3 0x311e0998c46a1a7 0x180429c8fb72031 0xee433886b51936)) (q (w 0x3ede5198fec9937 0x435611680bd0609 0x435e100839912ed 0x3e72603cc071ea1) (w 0x49c8314f9d8706 0x21ba86cc8d10442 0xb3a86dc55706ca 0xe6471f50dd8de2))) (q (q (w 0x437e59c815c9c7f 0x436a870c4db1005 0xa1286dc2ab0266 0x8043ac8b630fc6) (w 0x439659c82cea1c7 0x226a286c4e90a19 0x3d1444a50e79e8a 0x182630486d89e8b)) (q (w 0x3d1681b8f4510ad 0x3ea281bc3550ba1 0xaac1aa8e7513d6 0x27047fa842293d7) (w 0x24dc0aa86df0e5e 0x1f3c3e180cd024a 0x37e458783a1073e 0x13a460f857f1b5e)))) (q (q (q (w 0x116c34a86970bc6 0xc6c15a41558a86 0x18d44e080010846 0x37409289371ac2) (w 0x2c3c3e287c3019a 0x116c2bf8daf1bf2 0x6fa000c5430b52 0xad6561833d0c1e)) (q (w 0x2d5218dc7d71c89 0xd54345439f940e 0x183487086b68743 0x17d42f981bf06d2) (w 0x19c44638a030d2e 0x317a211c6550d82 0x18540df46358532 0x307e86e87da8d17))) (q (q (w 0x42fa62fc5e31c8a 0x146c34c4ff5856a 0x17d434550dd8ce6 0xabc15687e88d17) (w 0x1bc452982c90c62 0x7fc4de87a70f3a 0x1a4c77884e903f2 0x254c1dc86710d16)) (q (w 0x435c4a588bd1216 0x32d2870c6cb08b6 0xee43ec8781149a 0x25744808fd3058a) (w 0x37c049845b12a6 0x22f429c8e18996b 0x185434584e91eba 0x1b2c32882d10d2e))))) (q (q (q (q (w 0x138423750e98ce2 0x3d7400881f30c96 0x194436586150d16 0x3ee443b4f5d8ce2) (w 0xad428d8ddea1d7 0x3d7434984e921d6 0x39465a867121d2 0x1b2c1c8865121c2)) (q (w 0x304a65ac471091e 0x377e35286a1069e 0x22526c9c9c11b25 0x6744b487ab058a) (w 0x1b2c22d8cb50a86 0x13a47ae89ce858b 0xb1486890d311ce 0x19f424784710722))) (q (q (w 0x3c5c44a42c58aee 0x116c86b8cb591e6 0x3cec15588f49e2f 0x29347c29017058e) (w 0x1f6c3ec87810de2 0x8041cc85b90ff6 0xb1a7aec8e908b6 0x34d437884210c62)) (q (w 0x405c79d86e10f4e 0x1fec2e987811f0a 0x116c10083991eba 0x32d406980e711d2) (w 0xee476144219e2e 0x30948459062996b 0x434c110801909f6 0x237c474845b21b2)))) (q (q (q (w 0xb1421088dd11a2 0x10862938a08858b 0xf4a78bc68b05a1 0x1cc8274f5d954a) (w 0x3c641e983cf07b2 0x3b8c3cd87bd0772 0x1e040498f19a02e 0xe643fd80df01ca)) (q (w 0x413e33e845b21ae 0x9cc4598f4512a5 0x1b2c328904f127e 0x1fec3c08f189e8b) (w 0x116c86b839901ca 0xb147a288e90cfa 0x1b2c32682729e33 0x254c86d889484e7))) (q (q (w 0x3c64479893f04e6 0x39a2139c2c51e8a 0x212403a88870242 0x236c58a845b1166) (w 0x1b4c69285b29cd3 0x4d4096850512fa 0x31948318f5f0fbe 0x8840fe8203184a)) (q (w 0x436486980190b52 0x237458a8e6911a2 0xb1413988df11a6 0x9ce2e6867d08b6) (w 0x29347c290171e75 0xb161cc845b0f0e 0x1d3c1cc87d90fed 0x8044aa8915058a)))))) (q (q (q (q (q (w 0x124c77583ce858b 0x1f443ec89890f0e 0x149c0ec83b91fa6 0x21f416289450d9e) (w 0x435c06f80e510ba 0x42fa162c45b0732 0xb144a785ed1406 0x3fd443e4c25928a)) (q (w 0x25a43d589ef15c6 0x2514463845b20da 0x42dc13988e3184a 0x3096139894511c6) (w 0x1b044b190bd11c5 0x30961398945184a 0x405c3fe86050b85 0xb3c0fb85c10726))) (q (q (w 0x1bc45298785200e 0x11dc3d3879d0f46 0x258c318887d01ca 0x18fc2748d430a4e) (w 0x116c61c8a151406 0x253c2f6891512aa 0x1cea50ac6cf058a 0x124c4de8e4b0aa6)) (q (w 0x1d1c3a78989149a 0x116c1c983951f6a 0x2b624dec5770cfa 0x2d2c3d380670de2) (w 0x26f622d89bd08f2 0x84400280331351 0x379433985ed190a 0x124a56cc6cf0a4e)))) (q (q (q (w 0x1122692c3b920ee 0xfe43cd87bd07b2 0xf4c1e78ee300e6 0x27bc3c28475202e) (w 0xe4c69287ab0f5e 0x37c42e81d915b2 0x258c1dc89bd018e 0xcf456189db04ee)) (q (w 0x19f422d81ab0a4e 0x253c463891512aa 0x28543678577058a 0xf6613988e3184a) (w 0x7fc52983b90fd1 0xab4778879d03f2 0x1a3423b8631055e 0x255422d84e91a86))) (q (q (w 0xb144a785ed122a 0x3262346ca150d9e 0xab42e48b4b00de 0xee43ef8631055e) (w 0x32141c98a611cce 0x19d419f825704d6 0x255422d868d1bca 0xb144a785ed122a)) (q (w 0x21f40728a150d9e 0x9cc61283d911c6 0x1944187866284e7 0xf663fd8b60858b) (w 0x1a362f189a7058d 0x1ef66ae88131a75 0x1023f4c0711b19 0x36ba020c72d0f56))))) (q (q (q (q (w 0x14bc349481388b6 0x2b4c24a45f98bf2 0x26f603a8d1e934f 0x276e26381d90b49) (w 0x39d250ac321067d 0x135c0cd4ad38556 0x135e0fc82c68337 0xb221cfc39f15dd)) (q (w 0x1dc48b49f993f2 0x2d8601a8cde95b3 0x3d52612c0ff1cc9 0x193c78e4cdf8ad2) (w 0x2f0e25c8bc29a3f 0x3f0a6a1c2b71f35 0x1b0c5444e4b896a 0x360e3648d829513))) (q (q (w 0x3a2646c3871919 0x12dc7d740e98126 0x399e32b8fc49ccb 0x244a09bc093026d) (w 0x37c7b6491383e6 0xad636082b49cd3 0x2fba30ec61d0d15 0xadc814468b8a0e)) (q (w 0x3bae1c28ffe97df 0x9f24c9c11f1325 0x804142427d844a 0x288619d8a20850b) (w 0x10342dd8e51075d 0x1a4c260863b090a 0x1b345fa86370a3e 0x16fe2df8e7c8b77)))) (q (q (q (w 0x244a73ec3111be1 0xba48308a5f02ce 0xda42fd82d09227 0x389c489814f18da) (w 0xb0c35f8c710f5a 0x244e15b8651061a 0x2d2c3ce82331c41 0x2404710c0f31c6e)) (q (w 0x17341dc845b12a6 0x3bc6139848f1226 0x23f42478905188d 0x11c447e8221113e) (w 0x13ec5168840988f 0x2df46034f1989d2 0x43325bec45b00ea 0x23c46dbcdb71f72))) (q (q (w 0x2df44258a791be2 0x2df635f86710586 0x303622d8c0d01e5 0xd243d881332161) (w 0x1afc326845b1936 0x1ec61108c0d0772 0x2df264dc3531f4d 0x9cc7788c470f62)) (q (w 0xcec2938c9c8f63 0x90c00590d496fb 0x2cfc1708d7b0222 0x44615b8651061a) (w 0x150c0b08dfd0e11 0xc347cf4b3f88b6 0x132459f88f1188f 0x2cfe0a9848f08e2))))))) (q (q (q (q (q (q (w 0x313418281f11555 0x2df40888c07022a 0xc3432882b70b9a 0x1b2c0a9845b08e2) (w 0x7c658c8b4a8223 0x2cfc08883b90b9a 0x116c799807508b6 0x38dc1198c0c8223)) (q (w 0x116c5d94b3f88b6 0x2df41cc8e2096fb 0x3e7c2648ffb0772 0x11c42e6845b091e) (w 0x150c59f905c96fb 0x2df447888f31632 0xb0c53c845b0b9a 0xee45a54b7d8222))) (q (q (w 0x173442b8399167e 0x2df408888b308b6 0x433459f81f096fb 0x2df41dc845b0b9a) (w 0x2cfe65a885483e3 0x16e4318823314f9 0x1b841ef83fb1c7e 0xe645a583cf00de)) (q (w 0x1f5c3c287a70eba 0x154c1dc80f30f46 0x40ec6cd89690a9a 0x1d744c487d7197e) (w 0x3cc3d3879d0f46 0x15361aa845b0732 0x8841dc8c9b1129 0x7c4049845b0a9a)))) (q (q (q (w 0x9cc3d885cd0222 0x7c618d874c8223 0xc6e5298b630509 0x44442e90e712c5) (w 0x18dc32183088a9b 0x3fec6d3887c8b73 0x1534088896304e6 0x1ec608888f9128a)) (q (w 0x3cc3ce89891a49 0x2d2e088896308b6 0x30e416f820b18a5 0x28c46304b7d856e) (w 0x170422586110c4e 0x148c28983ad1006 0x3e4462986391bca 0x2df455583330672))) (q (q (w 0x15341858d43102a 0x1b3c5a5894f0bda 0x23e413988c708e2 0x27222a6c7b10222) (w 0x1e722a6c54d0222 0x17223d8c7a71fb6 0x40c40df49c99a06 0x36ec36088c70846)) (q (w 0x88464d889a9463 0x23e422d8b4b8772 0x9cc2a68b7d9462 0x327c82f41118222) (w 0x1eb463682df1406 0x29c4384454d8616 0x153615b854c8f5b 0x397a1cfc39f06f1))))) (q (q (q (q (w 0x1d448108a719ebe 0x2ece06c80dd11d2 0x16a4000866502a9 0x23f447a88f31a6a) (w 0x3744748f5f126e 0x11cc6cb400181b2 0x414c6fc87d909d2 0x23f447a88f30a86)) (q (w 0x22020aac0c708b6 0x374474886b14e2 0x18c457c4a7181b2 0x2d32603c12720fa) (w 0x35f44784b4d80e2 0x8848314c0d9292 0x55472f895318c3 0x3c545d984190002))) (q (q (w 0x116c36584830b9a 0x61618a710676 0x44308b3f1095 0x123c23884c9188e) (w 0x9cc2648c47181a 0x60888471091e 0x254a0aac7fb0e59 0x30ec43b4a719876)) (q (w 0x12544c487c316ce 0x7dc22d85cd14e2 0x194463481151552 0x31c7fd848f1eb2) (w 0x1c9449f4a71861e 0x224c6a1855706b6 0x29c44a488750f26 0x31a408a813d0282)))) (q (q (q (w 0x44406382731ff6 0x29c6000830f0ca2 0x254c7dc8a3d20a1 0x116c36585cd1202) (w 0x28f45bd4b3f8622 0x116c4798b191f72 0x17343658cb5147b 0x29c46068b3f0622)) (q (w 0xde2000c00104e6 0x2174829877119b2 0x29c62a189550222 0x1b7c1ad83611fed) (w 0x1dcc4e08049026e 0x1f3c3e18b0f1bf2 0x38c0688b6709f6 0x116c1748ffb10fa))) (q (q (w 0x150c48a89550222 0x29c41398fc102a6 0x6000894512c6 0x123c2648a1f1b6d) (w 0x34635f867108e2 0x1934551860d2065 0x14e42a280e38d7e 0x11be002846e86c3)) (q (w 0xaa4172864b042a 0x410c1a4836110de 0x123c19d8f150906 0x1afc326867108e2) (w 0x3ee444a4a719b76 0x28b453884e90266 0x2cfe35f83910ce2 0x2d9e78c8fb910ad)))))) (q (q (q (q (q (w 0x3640938c6110ed 0x116c0688b3f16ce 0x173435f8671018e 0x34600082730222) (w 0x29c410a80171ebd 0xb0c06381ab1866 0xe446dd81530126 0x8400c4a718622)) (q (w 0x24c43c88771ebe 0x2cfe1998c9e8033 0x6444a84fb1f71 0x11ba00cc2c30266) (w 0xb8c325821509c2 0xd2400c886f0552 0x183c46a86b50a72 0x28f41c88a710dba))) (q (q (w 0x19c4238848f1b76 0x409c2a6864d02a6 0xc4459f86bf018e 0x9cc08880d10b9a) (w 0x2d2c47c40198002 0x350c5a0907481a3 0x11be463830b056e 0x9ca270c079030d)) (q (w 0x6600c800116fa 0xee41108c9b1125 0x22e40a788f108b6 0x41398019128a) (w 0x600c89450b9a 0x2d0400ccbf90429 0xc3415b8aa918d2 0x444063848f0ca2)))) (q (q (q (w 0x9bc789486f84e6 0x3c5434d8d590cea 0x149c73f833b04df 0x21bc5f44a3d8d9a) (w 0x31c0008273147a 0x316c10a486f8222 0x20041718b410316 0x131c4598ddb0c7a)) (q (w 0x19c60b4a718622 0x4cc4d38f689697 0x88483889a78aae 0x28f4538886f20de) (w 0x444063845b091e 0x3112437c2730002 0x17344374a3d8442 0xee464d907090df))) (q (q (w 0x28f2538cbe90442 0x116c5384a3d8266 0x244c73e86711cfe 0x444247827310de) (w 0x394435486f8002 0x2d9e190836c94e3 0xcec293826f1459 0x444063826f8d9e)) (q (w 0x400a5bec2730002 0xd4c4eb87250aaa 0xe645a5889b0266 0x253c48a895508b6) (w 0x9cc2a688f910fa 0x4445be9067118e 0x16a46b5454d90de 0x1eac31b89ef12fa))))) (q (q (q (q (w 0x23e4185896918d2 0xd6c39281150266 0x116c1cc889b0aae 0x21f4139894f018e) (w 0x258c0888b7d20ce 0x4367886f0a9a 0x1c960908a968a9b 0x108433289631136)) (q (w 0x149c471833b145a 0x116c42e906701be 0x108643780010222 0x1ebc3ae87e31a7d) (w 0xa2c35c49d78f66 0x159c225860d0c4e 0x3bbc50190b91556 0x189a516c5ed118e))) (q (q (w 0x298c14c90b90896 0x2d0440a8c5306ea 0x231c18582b71a86 0x8844d34a978bda) (w 0x2f8c3008a9711f2 0x2b443b987e3103a 0xee44b487b30f5e 0x28b44b1855706b6)) (q (w 0x408880c708b6 0x21bc44d84210a9a 0x600086cf04e6 0x44631c86470605) (w 0x9ce5558cd704a9 0x3aa2210c84f1125 0x33641cf454d8402 0x269e872816090df)))) (q (q (q (w 0x2e0a516c0750402 0x56a54bc0750402 0x362c16549ad935a 0x26b25a5c2af0236) (w 0x1f3208dc4630236 0x81e7f982cf040e 0x286a4d6c2011b19 0x11a45174b7d8536)) (q (w 0x25b40ad4b8381ee 0x2ece01b848c92db 0x34433852d0ee9 0x210a433c011000e) (w 0x148c68d4be395f6 0x155c6fb4c0d8a26 0x14a44014c179782 0xa2c12a4c458a2e))) (q (q (w 0x314e1ad839e988f 0x412264dd0930e1d 0x29264fc5170a52 0x10141d741b5836a) (w 0x335e15682c8997f 0xb3a692c0f70f29 0x263c2104d3fa09a 0x356629690c28843)) (q (w 0x305e4c489c1182d 0xfcc00780130715 0x122a6b5c3ab074a 0x2457e8013071e) (w 0x124a57ec3f3001e 0x25fa1c3c385070e 0x25a21ddc0650776 0x150c21f8e2d08c2))))))))) (q (q (q (q (q (q (q (q (w 0x35f61fb83d29af7 0x7921ddc1250775 0xd3c6dc41e583f2 0x7926c5c37f06f2) (w 0x79617488e90556 0x15b26c6c2b5146d 0x40726cbc3e107ca 0x3aa6cdc5170a52)) (q (w 0x3ae04986d30dfe 0x4c63a5813111d5 0x3dcc2c18cc31aa5 0x354e31982c68dff) (w 0x1a5c34982bd16fd 0x3be22dcc5b90612 0x4c1f9838f0716 0x1ed4228800f0012))) (q (q (w 0x130c28f85a51452 0x31c5e84b7f8d9e 0xb3a5e8cfb70ff6 0x3be2466c7fb119a) (w 0x2a1c1674da7875e 0x36de15585e0950f 0x178c10081f10bc1 0x7c677789bb129e)) (q (w 0x1834551842b0c4d 0x3c1c2fa8265188a 0x1954463867106d2 0x343c48d4dbb8846) (w 0x1d6c568849508b2 0x28e248dc1331372 0xaac0938d0f81ae 0x28cc4c489b29bcb)))) (q (q (q (w 0x26ce0ad870b0e12 0x4cc7d08e590eb5 0x38867eb88f89bef 0x3d2a4a6c4431299) (w 0x41141c8833f0646 0x38b628b84671dde 0x7c44a7863313d1 0x2dd428b86011dde)) (q (w 0xad47cb8dbb2086 0x15dc2478e210caa 0x226c2a288c70586 0x263c4c48b7883e3) (w 0xfcc233864a96f3 0xca26ddc1f303ea 0x2400788d5071e 0x19c46dd856d0026))) (q (q (w 0x431c44a4329a086 0x1cc82e491b9236 0x28f44434e219056 0x16bc4ee8e211236) (w 0x123422c85e30726 0x14b407f8ec50c4e 0xc841b68f970516 0xd2426282c50b9a)) (q (w 0x385a48dcf030a72 0x1d643ad87e315a2 0x178251ec2211f52 0x1f4437889891fca) (w 0x43341008e450fb6 0x3f5c4684e17947a 0xb442f18e17110e 0x14e421c842b1236))))) (q (q (q (q (w 0xd24194860d1e06 0x17343da83912086 0x15dc24784c5058a 0x122a48dcdc70c9a) (w 0xcfc00280f70b5e 0x26ec32583230582 0xca428b8467208a 0x193433885cd0722)) (q (w 0x38b482142c19b8e 0x4842a289b28653 0x3c782888d01ae 0x145c64f80130012) (w 0xad47cb83291e0e 0x246c2bb848f0582 0x19c43268dc71b76 0xcfc191864a8583))) (q (q (w 0x119c77790450722 0xc8e33890430a2e 0xda40718df70f19 0x240078f050692) (w 0x327c821856d0026 0x1a5c2fa852d0a2e 0x123c6dd82c105a2 0x371c32686710aee)) (q (w 0x99431340e39236 0x4845d442c18bea 0xd2451e88891096 0x39145ec84948653) (w 0x192c090820108b2 0x7d44428847117a 0x178c19482b503e6 0xcfc2968eef1376)))) (q (q (q (w 0x246c33883210582 0x10ac29c864d219e 0xca6071860d1e06 0x183c34b8d590645) (w 0x19c48218b750a2e 0x125621582c08647 0x3f5c4318de51085 0x22161218b368adb)) (q (w 0x260e38489891305 0x12124d9c60d1e05 0x26ee3498e510b5e 0x26242f086331575) (w 0x28f63ed87d10de2 0xc0c10c81151e4d 0x30244444b378602 0x2f6664d81609753))) (q (q (w 0x218264dc6f10bc1 0x3e3264fc89f1812 0x1a3618482a90d1a 0x356663287dd1735) (w 0x3d4a6ddc0d7134d 0x23f443082ab024e 0x254c45f88569bcb 0x196c4dd48bf91e6)) (q (w 0xf5232dc6370c76 0xaac6874b45968a 0xbcc31789c89a1f 0x18cc7d849c995f2) (w 0x88437589c90a72 0x15147eb4af98772 0x193476d88431bef 0x385c489884a9c2f)))))) (q (q (q (q (q (w 0x2184247864d1db6 0x49c57c4e179e62 0x244c5d44af99c2e 0x2be670b8af9091e) (w 0x301e60386331391 0x99a710cd031951 0x178432086311e52 0x8044be851f17a2)) (q (w 0x38b6320848497a3 0x22e432a83690645 0xb1c21087468647 0x411419188f10556) (w 0xc8e46d8201091e 0x19540df84951545 0x28cc5e841bf8c1a 0x20ec1ad8ea08843))) (q (q (w 0x12565bf81dd1136 0x31925e8c0751ee1 0xec77e4e378442 0x127a71fc30b1c26) (w 0x38fc47c449f8266 0x12543b4898f093e 0x226c324896306b6 0x130c4ea87c11bc6)) (q (w 0x125628f88c7020a 0x127e101839d0b6d 0x294c24c8c2f18c9 0x2bf271fc3b91312) (w 0x2bf63da89b70be6 0x369a72cc4510b35 0x301a6d3c51f1ca2 0x397e1108c07824e)))) (q (q (q (w 0x301e11083b9180d 0x3dfa73ec4591ea1 0xd2481c4ea988c2 0x3b6e05e810e9d8b) (w 0xc8a778c4c50589 0x268a191c8b91c3e 0x8046dd4b819702 0x3c663208da69e27)) (q (w 0x1a5c2d786411df1 0x3c7616c810d1c76 0x88471b87e305ed 0xee4863888711ce) (w 0x2bf44db8a890bc6 0xba41898b7f02e6 0x13042dd851f0cb6 0x31461508c508cb7))) (q (q (w 0x20ac21087c1120a 0x7740b988a71112 0x16ec2608b7f1de2 0x3bee30e8efa8f83) (w 0x3e2a62fc20118bd 0x81c242874d0726 0x3262794c2670c82 0xabc150882d106e)) (q (w 0x21ec11e8239055a 0x2a43788aa5058e 0xbc01a84390fb6 0x16bc2cd8e45002e) (w 0x378c22585e30c42 0x130428f8afd136e 0x20b6210872d0402 0x112c1c990890b35))))) (q (q (q (q (w 0x3a5457e8de308b2 0x2a241bc4c10a3e 0x166c0ef802f0872 0x28a431085af16c2) (w 0x2bf44db8de30896 0x147c78e4afd8a3e 0x2bf67a68afc9d2b 0x23cc44a87f31069)) (q (w 0x3c765bf8ef103ba 0x3be429c845912d1 0xf4c21e83930b36 0x1c3c4c4878515fe) (w 0x20dc06381610e12 0x237478e885700ea 0x3be6260851f0772 0x2bf67988e9515f9))) (q (q (w 0x16ec28f8ef90b7e 0x147c75d4e958982 0xfcc1c74ebb8982 0x10e405481de9df3) (w 0x3cce38387e69e3b 0x3d243198c9b0fcd 0x3c2c781860113d2 0x248c247888f0a8a)) (q (w 0x31c0ae4c9b8002 0x3cee3198f509e17 0x3f7a139cf4d04e5 0x15848484f458aae) (w 0x303413385f31a36 0x22c4338864d1512 0x110c21f83de9eab 0x15fc2218f989edb)))) (q (q (q (w 0x3e163a08db89eff 0xa27c5c43f0e81 0x13fc2c24f9b8be6 0xa6c1be4fa78886) (w 0x3bda7d8c3511f5f 0x31c4644ef780e6 0x29a27dacfb70d26 0xd9409989b10492)) (q (w 0x26c62d488ac8493 0x26565bc87c31329 0xa2534c3591f5d 0x189a014c0ab04e2) (w 0x122a7e0c43d0532 0x221a7e1cc8505ba 0xa8c12a4fc59782 0x38b671686969faf))) (q (q (w 0x39f265eccbd1145 0x4ac0984e7d822a 0x1ac49b413191d6 0x329e0358ca69fb7) (w 0x160a7efc06b1731 0x2eee4e089891776 0x2aea7f2c6330bc1 0x35b420d8819152a)) (q (w 0x3fce14e837e9adb 0x952369c6d30eed 0x13fc6ab4ff584e2 0x110c1ef4d5789de) (w 0x81e6d282069fef 0x3d22658c12d1961 0xa046e44fff8baa 0x3ffc7a48c650e6e))))))) (q (q (q (q (q (q (w 0xf3c00e83a29b93 0x32c370500387aa 0xee4589502981b6 0x155c3158968a063) (w 0x40ce4e089891782 0x224a09bc463026d 0xe4c6425039a066 0x40ee50c8860990b)) (q (w 0x1ce436f8cb119fd 0x26ba821c34b203e 0x3382824c5570266 0x36c36f4ce180da) (w 0x3d3e2318f4ea09b 0x2e1667c8b850dbd 0x413e128824d04e5 0x414e10783ab0b81))) (q (q (w 0x238c82fcf331c6d 0x32d44a95061929e 0x42d2831d05f127e 0x41be3658945196a) (w 0x28f20f8c1f10845 0x358c09b44238772 0x205c5e089690932 0x3ed433287ab0fbe)) (q (w 0x3eea09bc3b90d26 0x38a63a383491c52 0x1ecc3018d2d19c9 0x2c3c55d89e909de) (w 0x246a7dac5430772 0x417c49f50758d96 0x246c46d5077a0ea 0x246e2e786cb20ee)))) (q (q (q (w 0x38da83bc4e915cd 0x239a45bc221116e 0x418c46d83b91d86 0x1184696491b9236) (w 0x34b67da84191b5a 0x14b4294886b2042 0xe5c2f1813709d2 0x39c4722849f0726)) (q (w 0x41d447e85430846 0x23c446885a90402 0x24c33e891b219a 0x131416287b502a6) (w 0x212248dc5cf0d96 0xd842b64fb5980e 0xca41f58d890a5a 0x21521b0cdc701c6))) (q (q (w 0x41841b0856d980e 0x379445f43619236 0x15b41748221196a 0x3ed4837891b06c2) (w 0x7c447c43619236 0x13a429c8ae683e3 0x18346c483491546 0x19340718329219e)) (q (w 0xc8a071c36103e2 0x1d478988750a5a 0x24fc4a288f110aa 0x38e1b0891b01c6) (w 0x14a44208d2d1e09 0x4dc274852d0a2e 0x127c2f18393072e 0x150c2118e450b6e))))) (q (q (q (q (w 0x215c43085a90402 0x26da09bc67d0126 0x31c43e85e30a5a 0x28b478984231c8a) (w 0x253c26689630402 0x7c609b8075091e 0x17ac3d9872f10f5 0x1e3c2308a3d1576)) (q (w 0x1d2c21f84430fd6 0x32c06d82231542 0x23f45168d590a86 0xee447488f311ea) (w 0x3f1c53f432380ea 0x2c3c4368ea88653 0xd2434684e90a5a 0x45464f87bd0652))) (q (q (w 0x2a844bf843f0886 0x3c4c10085a90772 0x86451680db0196 0x3d6403a8d590446) (w 0xc8c3288895091e 0x19f409b8c0903e2 0x7c67a28892826f 0x252442a83b900ea)) (q (w 0xd8448d80e3026e 0x4de365885c81c7 0x86408a8a59145d 0x3564063897f10fa) (w 0x1d451685431b76 0x23e44b183170402 0x1b2c360894f099a 0x246c09b83b9091e)))) (q (q (q (w 0x251209bc0e306c2 0x38e07181370d96 0xf7c23084ef15b9 0x304a09bc0d5126e) (w 0x3d241a7887b1986 0x294c7e38b630f9e 0x584384870f0e26 0x30244434323826e)) (q (w 0x38c42488db06c3 0x196c3e040e39236 0xa840398e928847 0x253c41d82010842) (w 0x15b42118e948adb 0x108e3678b7f03ba 0x317c111821d1e51 0x20b43ef80c718ca))) (q (q (w 0x215c42c84c10842 0x147c367842310ba 0x1e92211c0e30126 0x3a5441b8421018e) (w 0x226a2b6c0750d9e 0x108438585eb97a2 0x108c071856d129e 0x108e7a288868843)) (q (w 0x29e477d807511ce 0x1b342dd865b11a2 0x238c46e88a30772 0x29fa210c0e30842) (w 0x15b659b8e3f0692 0x2fe4056805100f9 0x3134149828b03c2 0x10f422382731042)))))) (q (q (q (q (q (w 0x1f0c2bf858309d2 0xadc3288b371c7e 0x150c7618a791096 0x215442b88471c2e) (w 0xb0c24785cf1e62 0x196e21085bf0772 0x25f44c4849f1af5 0x4dc0b0870b0e12)) (q (w 0x2a8421f844312fe 0x23e4518906d12c6 0x21f42d480751cbe 0x251448a8955129e) (w 0x196c21085bf0772 0x54c57c8c9e826f 0x23d4191886a8d1b 0x10fc4bf8e5f11d2))) (q (q (w 0xee42a18aa10886 0x25fc08a8c0b00ea 0xee4346869d0a86 0xc8e03a84210b7e) (w 0x23c40a781f11291 0x397c03a83231172 0x108409b865b0772 0x31a4240827283e3)) (q (w 0x150c4bf8115189a 0x287c328814f12a6 0x24fc45e88f3061a 0x4dc03a8e5f03e2) (w 0x4de1dc84210cb6 0x1a3c245863b0ad9 0xc2c77e82e10076 0xadc4a781051c26)))) (q (q (q (w 0xc8e604889a83e3 0x3b0c47c81f110ba 0x1b044a289630a86 0x4dc1dc84210d96) (w 0x7c61a78a1a826f 0x4dc210849510b9 0x258c7a2889a8903 0x1d460388f91462)) (q (w 0x12061dc84210902 0x12042608afd0b75 0x4dc28f84210b7e 0x2a4a09bc1370d9e) (w 0x41243b444219a12 0x125681e818e8903 0x1682124c5570491 0x4c6af465b83b6))) (q (q (w 0x15a42578009001e 0x119425b84871d2e 0x35c49388a11a2e 0x28fa346c0c701be) (w 0x8041cc8e990c66 0x1adc17e83728f7b 0x34ea3e0c6c70c82 0x17642e9820117f6)) (q (w 0xbf46e986b88fd7 0x31642548eaf105b 0x20de36385650cae 0x2c823d0c10d0f41) (w 0x17344a548bf8d8a 0x249c06f87bd1237 0x25742eb88bf147b 0x24d432b8d22917f))))) (q (q (q (q (w 0x13e470f8958947f 0x252a52cc8c109d2 0x2d0406385cd1c86 0x202c29c89ff15e6) (w 0x23042e98d111336 0x266e52c82b70bb2 0x31b44ffc61d05a1 0x29644cd895894b3)) (q (w 0x28fc25b89270d8a 0x3d044a088bf11be 0x24d447a88c112aa 0xcf416848bf92ba) (w 0x4c3b1433d8bf6 0x15a42fdc00f0012 0xcf41b48e33219e 0x27bc75588790bf2))) (q (q (w 0x252c0b0870b1466 0x175c46087bd00ea 0x19c406f86c50cae 0x153219ecb2312b2) (w 0xaa417d87db0d1a 0xe441008f4b1a76 0xc3446f86571296 0xbec3f5895885f7)) (q (w 0x249c23285cd1296 0xbee18688df067a 0x255219ec9971f65 0x23d449a895d05f6) (w 0x1d8a17dc859117e 0x252a2a6c00f0012 0x148c2a645f98f7a 0x23047c48ead1e0e)))) (q (q (q (w 0x159466386710cae 0x1a3625d89548a9b 0xdac2a647eb9282 0x3adc3618cc70866) (w 0x153662085650cae 0x15344ac8a0b0d01 0x174c3f58c410766 0x25042eb85d50bb2)) (q (w 0x20dc4aa454d91ea 0x12a2251c4a3094e 0x2552253c465096a 0x159425184a90f82) (w 0x153434688f50cae 0x216445f82fb1282 0x255217dc95d126a 0x31c2251c8f5061e))) (q (q (w 0x1b146ea454d897e 0x257417d84a312aa 0x152c44b42fb926a 0x1a8c1ad88968947) (w 0x14e435347c19382 0x1fae17f8e670692 0x20de25f830f1eed 0xc3c0a286571da9)) (q (w 0x175c63948bf897e 0x22fc1a482190baa 0xecc71e85c69337 0x17644cd85390956) (w 0x12fc0a285d70baa 0x171e45f83490432 0x171c3f5833d102d 0xc3c25f883712b2)))))))) (q (q (q (q (q (q (q (w 0x23d44aa81450baa 0x171e2fc88de867b 0x21e423284b5145d 0x31c06f80d7124e) (w 0x287c2e685c68bf3 0x3644aa86cf0bae 0x404428f8593124e 0xbec19e885911ea)) (q (w 0x166a2c9c577126a 0x1b3c49a85930d1a 0x1a3461545938896 0x164e49a86cf0b26) (w 0x20122e3c11502b9 0x166c274867f0f82 0x17642e9844b0da2 0x255425d89590baa))) (q (q (w 0x164e49a82fb0b26 0x174c346c35b15e9 0x225c2ecc9590bb2 0x148c2fd47c185f6) (w 0x40ac2fd47eb8a26 0x12b475686410bf7 0x190423585fa906f 0xecc03a8b448bf7)) (q (w 0x20dc08a85fb0952 0x12ec366859b087a 0x164c3e087eb12aa 0xcf442c88f50cae) (w 0x246a2c9c93505f6 0x17e435388171f6e 0x347c18688df06b6 0x21642ec89550baa)))) (q (q (q (w 0xcf42c98539112e 0x164e47a893505f6 0x25522ecc11518d1 0x21644a080ed0b9a) (w 0x39442748db28bf3 0x12a43b181150a72 0x12dc5ff8da1095e 0x1d451e865708ca)) (q (w 0x17ee4aa88df0bae 0x35723e0ca8f08ed 0x128c2eb85d51d46 0x34ea251c5fb0766) (w 0x175410089d314aa 0x25042fc84a28bf7 0xbec19e88590b26 0x222217dc8f5126a))) (q (q (w 0x15242c0433d833a 0x17e610d890e8b27 0x1e3c80684f501d5 0x251a3f5c0930e96) (w 0x79416348378da2 0x22fe155875d0de2 0x124a487c1450611 0x266e6e2841d0c5e)) (q (w 0x36c2fc8ca105e5 0x428a517c2ab0196 0x3b621b1c363044a 0x144c2cd86730a26) (w 0x45c08e86e0947b 0x7d43254a3f87be 0x17c1844a8f83e6 0x235c00088d880bf))))) (q (q (q (q (w 0x392c0878c288613 0x354257cc465096a 0x10cc3134afd8732 0x11e42f18acc961f) (w 0x2b364f7897d0d36 0x2ffe45a80011161 0x346a3b0c6570ec1 0xf12609cdbd0002)) (q (w 0x3d8a62fc429001e 0x3c00983f30716 0x31b622980bf1a36 0x28f2639c5631d01) (w 0x18dc6524cc78abe 0x3426001814a994b 0x11f2696c0751b61 0x1c4c06e8161003a))) (q (q (w 0x763e289ef0f9e 0x34ee0a481470715 0x3f3a6afc29d1c45 0xf7a6bdc6530aca) (w 0x42c71c4db389da 0xafc0a380c49bcb 0x192425440c588da 0xe3c2544e138c7a)) (q (w 0x44764e17871a 0x5b45cb4e1f91de 0xa2c149843d1002 0x386c4628f9f1bae) (w 0x4540a087c306e2 0x3d646059033166e 0x244c59f8923125e 0xc3c328848f1166)))) (q (q (q (w 0x2ca21b8c925056e 0x3a344008c8718ea 0x21c450681d705c6 0x1f0c6eb8c1b105e) (w 0x22c42a28b371c7e 0xadc161830f0ca2 0x37744914913924a 0xdc61b8892d1226)) (q (w 0x3d9435685cd1815 0xc142ff8dd5118a 0x194418782b7028a 0x2d041b48c689227) (w 0x3dec0a285ff1226 0x54c32888b11242 0xdc2489c2b7061e 0xdc644789130b9a))) (q (q (w 0x2b72489c19d111d 0x25ec21f84431f02 0xd6c63e8e1b14ae 0x151424c8ad1103a) (w 0x27fe15a89fe94af 0xbac72488ad1b91 0x24942d489ff125a 0x1f0c52b892f0b9a)) (q (w 0x1ebc4c4897d0fc6 0xee42a284990f56 0x249c47f84c71246 0x248444781151162) (w 0xb124ffc871028a 0x2e5e4978a578d8a 0x1e441782a118f2 0x223c0a28921031e)))))) (q (q (q (q (q (w 0x21c4612813d0eea 0x27fc7cf892d0282 0x6745cb4c25861e 0x27fc61281d91246) (w 0x223c1b888d710e2 0x15142808ae693ff 0x1cc546823c972f 0x278460d4a8d8542)) (q (w 0x131c49183b90a8a 0x514490811514ae 0x326a4f0c9ff111e 0x18741688693037e) (w 0x278449688b30ce2 0x22c436285cd124a 0xdc446b81451242 0x22cc78f892c8c3b))) (q (q (w 0x24bc1ad819d1246 0x24841b888d70c3a 0x178230ec88f028a 0x15b415489f71c52) (w 0x15142e689250402 0x18741878651111e 0x24ba2b6c37111ae 0x1b44162461d9226)) (q (w 0x1b1430e49e1898e 0x27842b689228c3b 0xc3c30e8dd48adb 0xdc44f0892311ae) (w 0x24ba1b8c56d1242 0x32bc24c456d9be2 0x372230ec98917ce 0x294c1758f5109aa)))) (q (q (q (w 0x1c2420e897d1312 0x25fc0af8b450e16 0x1d426ac3b90b52 0x214447f8f55125a) (w 0x1b1c34e892506e2 0x27fe1b88851180a 0xee403a8981111d 0xdc442889ff1246)) (q (w 0x1d47a2888e9303 0x21444c0892f0772 0x272c7a8498186e2 0x1c2c3848a331312) (w 0x23da4e5c0d702b6 0x3ca4ffc8d7162a 0x4072602c7bd0c5e 0x2ffa612c56b0ad2))) (q (q (w 0x3f225ffc5bb1a3e 0x9440f781f3048a 0x22c47418ef49937 0x3bcc2d482010bc2) (w 0x442e686c50ece 0x1e54155800d000e 0x1ffc6388c9b0f1a 0x3400384bf0c9e)) (q (w 0x173445e47ff8022 0x22341a985d1117b 0xc3c3c683110f2a 0x4400680070ffe) (w 0x1e341878a6c8fff 0x51400680070022 0x3400380110f1a 0x173481b876694db))))) (q (q (q (q (w 0x32be00680070022 0x32bc45183111935 0x29b43ff88cf0cfa 0x193c1888dfe995f) (w 0x17443b34e1b897e 0x232c70d87950b9a 0x233c5368355195e 0x3400380110ffe)) (q (w 0x29b66818e368fff 0xc3c7f54caf9f52 0x1c008878d0ca2 0x386e128824b001a) (w 0xb8c64d80011189 0x7bc00681f30622 0x1dd2462c7ff116a 0x440008bff01c6))) (q (q (w 0x386a071c00d000e 0x1ffc45a88cf116e 0x1c00688c50f2a 0x352c4b448b78022) (w 0x13c43d587df1b92 0x116c7dc87fb0a06 0x232c77988b10732 0x343ca88ab01c6)) (q (w 0x16a42d68011000e 0x38e362864d0d3a 0x1f9c096806f117d 0x3d4c6ac83510696) (w 0xaac1108caf1c6e 0x22dc071830f0f1a 0x1e543ff88b51182 0x44003800d118a)))) (q (q (q (w 0x38e46388bd118e 0x11945474351908e 0x1efc2ad47ff8ce2 0x2f0c70284ae8ab7) (w 0x12e42328657028a 0x211e1db83ce8f7f 0x3a5c1d748ab9b8a 0x1ffe32987fe9163)) (q (w 0x22de33886c11871 0x7d60fa81ef2011 0x4e245ec6030ab5 0x22fe15580d301ce) (w 0xff2460c0d31f7d 0xfac33d43fd8a72 0x9443278e65151e 0x37c60248c588ca))) (q (q (w 0x1d1c18d874c919f 0x233c51d8a108637 0x14842464a118402 0x2ffe2b28c369477) (w 0x944462855f0cf5 0x23163278465151e 0x32f4171810b0689 0x9440f781f3048a)) (q (w 0x14442cf41ef9146 0x14846f241f38abe 0x193c25d84a8848b 0x30161558d5484a3) (w 0x1b7a61cc11f1119 0x122264dc0cd01ba 0x1d47d64cbd896e 0x371625a84849a97))))))) (q (q (q (q (w 0x12126f2c56504a1 0x13041b94e058a42 0x388e26382c49c37 0x3f82131c26304d1) (w 0x130c51d4269898a 0x38a62b18eae9477 0x125a71cc55f1d5d 0x8c0b044978c56)) (q (w 0x1b0c51e402382be 0x3c4080878a8d87 0x4f40a0878a9c7f 0x1e403b878a9c8b) (w 0x1f4c1de8c8c9ccf 0x1f4e1cc83d707a6 0x284c740cc0711f9 0x3d1c2444e838ca2))) (q (q (w 0x3a561738e939d2e 0x1bc4751c9972059 0x1782754c7cf0f8a 0x3aae51989971746) (w 0x2592751ca331d45 0x3b0e0008eb789f2 0x1a26321868905c1 0x27bc4be89ed08e9)) (q (w 0x15be2b7843a93db 0x3a5276ac6cb1e61 0x1314188824f0c92 0x389c63088fc9db3) (w 0x18ec22c893d049a 0x2d4408a8bcd068a 0xec0c581bd0912 0x254c70a8801183a)))) (q (q (q (w 0x9ac76a84c50622 0xb562e68ed905aa 0x9ac16a8e0d0919 0x38c216ac4c51db2) (w 0xb52458c4c51162 0xb56473892f1432 0x1c2429d8a531b91 0x57c4bf843f0886)) (q (w 0x122250cc3b9168a 0x1b44331863b1c1a 0x176447e4c618982 0x254c03a8c071432) (w 0x24f44a4891d0b9a 0x2184244863b08ca 0xb5c16e8c611c1a 0x327c49e45d984d6))) (q (q (w 0x25242ec8a19896e 0x9ac16b82dd18c2 0x260c44f45d992c6 0x5624c1c11502b2) (w 0x3d640908fbb0e12 0xc1410c893d113e 0xc3417080c71306 0x3a0c72f88fd056e)) (q (w 0x24f426089490772 0x8f20acc075096e 0x13f42c249838e62 0x5644304c618886) (w 0x218464f8f3882b3 0x327e4b188e705aa 0x2c8450f8e811279 0xe5f8da2))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,8412679162500887019671),(13,1477219165248200709),(14,1589821251701121029),(17,5679282683805473255364071801290758),(19,130868728892618215167950853),(20,515044718533180521813973803150),(24,66800826099900788803485832),(28,66498963746517840032841861),(32,1873545279245156359),(33,139647641436169),(34,10551960982613777399815),(38,84929621543246900267909127),(44,13826056335),(47,74356280566225577106915463),(73,548888),(90,10404368998033204142103),(92,462799306878925532512718438117670727499780),(93,124824616366432827151122451),(95,1013429776952729733),(97,564567156877839405092045103261),(98,968374535534575763),(104,136351656370258),(113,1335449),(116,15717068780756244143063044),(117,25388475337673277540712452),(118,1026920227353051161),(121,1531279404348096532),(136,1022421581367271574),(137,954862087519248519),(140,1261038133911388179),(141,423386195406520339),(152,119998505593084561080967172),(155,139103523479639),(156,421964425521710937570674693505602948218884),(157,212945636025492529259076435972),(167,77078356174455570743861410),(170,163284255277109),(172,628948803596090488391696842878),(200,34086538346513),(204,1589840495839526974),(205,10404391531424638009371),(206,69825498357791),(207,77380587620352029118365877),(212,4686022485557973016624),(218,467994533489602041545992814728),(220,8154415732221512163463),(223,77380661434338376915804322),(225,65289853400915678606860438),(227,4612077878327770341405),(232,1144037465621504206),(242,51509734987502575441508606129532452868),(243,972894631593811989),(244,1153060607593250989),(245,9445746397715736240273),(246,1139534415213011092),(247,1135024216435089460),(248,2576128490155799620174094440710188),(249,77379554476576516559511712),(250,139103590449315),(259,51513832081297230930176931854115045382),(260,89471284000411808102940676),(264,98967590576260),(265,125357010657445),(266,125355869642884),(267,125356406513796),(277,17614096554156082120614521895129235460),(278,11678310534),(279,12215181446),(288,9408947493957323702462),(290,1013428127954018461),(291,1860056472475123774),(292,69824827285535),(295,7859159753297432559769),(296,9187491980683735875782),(297,4686035996358532849689),(298,102266259734690),(304,15385070972624821321740),(305,1031448572636569773),(307,1139548160517742812),(308,5111783781967674704429161278636185),(311,9335079445719279706260),(313,9445872497403442348194),(316,13208323652227932004396),(318,1612459094592331823),(322,1612451401097994293),(323,126941269622481847775969294),(324,1585447395251576900),(328,454902048962773000),(346,9408978992213727133853),(352,9445872507300859060397),(354,1153058408301519001),(360,1148557009912430780),(362,76775976767255719562608692),(373,1603350193599430733),(374,247718872306884616),(379,128150822743997068924469279),(381,7181353014),(383,855785096552431766),(387,3579082707856200441864),(388,1139528367697461300),(397,169881324937269),(398,15237452002731508555814),(399,15975429841075831193626),(401,136345952116761),(403,68916815471344631917691028),(404,69825297309758),(405,1108009767241474203),(406,1720444885033271327),(414,819724957679796277),(416,4612235513113439019090),(417,138551150149788),(419,1720444885033271351),(424,1335320),(432,810701265079533593),(433,4686022494356683284527),(435,1396146124410314777),(436,1148522920622260386),(439,17047216310),(440,1121512867729973332),(441,1148554809278398648),(448,80273342496835),(451,188022797295683),(453,887298196832829572),(454,896305396087570564),(455,950348591616016516),(456,1868003),(463,572008833883742228),(464,69825297047590),(465,11953940565911115702276),(470,116561924366468),(471,125358017388676),(472,125358554259588),(477,51682885181447),(481,8191327264457945718919),(482,13826056326),(483,14362927238),(485,11363649242107861958661),(492,55529901039664),(495,15053020595190753755202),(497,923326993851793540),(499,210563859497047),(500,932334193106534532),(502,169328750534692),(503,986377388634980484),(504,423386195809214472),(505,119860593524899),(510,9076770979996205047879),(528,66797837443603829191270422),(529,54406347747504689065959432),(567,77078171616918101954863252),(576,1445725305213214751),(577,1139547608681193629),(586,534845713204356845767235960848),(587,1540298698364862486),(590,77078208505924642261098677),(591,195719848542213),(593,64986515123335054932844569),(595,9076811516241478590662),(597,999917878962077846),(600,1387137825643929625),(616,2302014),(618,311998672558412938778761150472),(619,169328347856941),(620,126035128804232467466305562),(623,9445746396066468855963),(624,65287897906426778783719557),(625,279253415144636424),(626,968373436022988947),(627,9408852908469007302810),(645,2150173130585465956269840052797468),(646,762648444787333518975123759124),(647,1026938368556441637),(665,8265145769249046364316),(678,9408979025201223631001),(685,2150173131189928875084353894891550),(686,2555846082063747991168796903096350),(694,75263934260708121764675668),(695,628945479308345479789888979086),(697,1026939476591943827),(713,12986944727638283509791),(725,1135037413527748780),(727,130307430326404),(732,42540427923880029064611990147150610582),(733,1139547610023633080),(735,1153060607123431581),(737,196819964149847),(738,196820836663334),(739,1261090910469521416),(744,55529498402869),(748,76774648709784199312375934),(749,1396149973305188390),(750,1720444884831969359),(751,227054990278678),(752,169331569106994),(756,32947139744644019507281964),(757,153948271599641),(764,262463237744594294381683556356),(765,58830650654773),(767,1121500773102297238),(772,4685896376522069377071),(773,1648386740299874350),(777,139654017433774),(782,1022615853111144956078341013526),(794,29059588158),(813,77379554490089513994657937),(814,1878056575655387161),(822,1333125416105574408),(829,1144052860663316666),(836,9482766002593493065876),(837,562996686088282132),(838,572025880340955167),(855,563017030140936221),(860,1153061708313116862),(861,1135032458745126981),(862,74961592143371466979074180),(865,9408979012007554146520),(873,1463706163987136516),(874,233659576123417),(875,1769950938648330244),(876,572017632124321840),(877,3449113),(878,77380587633839737786450082),(879,1823994134176776196),(880,1842008532686258180),(881,7748447747163028619411),(882,1878069770264682516),(883,563000536660877332),(884,2576175536713327825017577018925087),(885,51682885427222),(886,562996686222671901),(887,15237560078127449128986),(888,3547445),(889,15385134030717125541914),(890,1116922946707988488),(891,3350797),(893,3481873),(894,14352044320389790793794),(895,980554901272097694702830632989),(896,436900846270709768),(897,34088081997832),(898,2629943),(899,238051045859381),(902,2629913),(904,3514649),(905,3547417),(907,3318043),(908,262463237744553761983627837444),(909,3416349),(910,572025878327517215),(911,3514653),(912,3547421),(913,3383583),(914,4686022481711024300057),(915,3547423),(916,3252517),(919,3547433),(920,163279154626568),(922,238047488950280),(923,14499618272979467206722),(924,1783483730447679532),(925,2515281263158786803703400460992540),(926,1819512527466643500),(927,1842030525603495980),(928,14942340130748496445506),(929,1531292599561445461),(930,3252549),(932,11401231821130778976294),(933,1787965337157812228),(936,1144034165945630846),(937,1121499673590669476),(939,38387896201690914952200230),(942,3547447),(943,2990405),(944,7969961829224420925593),(945,80273342496875),(946,1116962534965649500),(947,1026900988382969956),(953,3547457),(954,954843394345042004),(956,1134987379439861884),(957,1143994578694602878),(961,3449161),(962,3481929),(963,3514697),(965,963850593599782998),(966,819735405523927094),(967,14610298737421724516418),(968,684627416702812184),(969,1008886589873487968),(970,810728206269186100),(971,262472305868950137102397882384),(975,1135011021691650204),(976,8449568153646822473861),(978,228700096462856),(980,9076874545743393079471),(982,1265541735216627734),(984,1535765960001511462),(986,1153060607526371541),(987,609133602681357536392912240786),(988,8191327264457878585478),(989,153937466564615),(990,454917444138868756),(991,968391030155190406),(992,12545173129390964776980),(997,3514721),(998,6247244621162274576897000062631940),(1001,8458576925428778621188503364501508),(1002,3449189),(1003,3481957),(1006,2941225),(1008,3449191),(1009,3481959),(1012,216192575000969233),(1013,20771337599837721755763337266649415684),(1017,391843407708020753),(1019,13135468944696331903012),(1020,1860053722890649650),(1021,229254952943669),(1022,762603103169222970812622077958),(1023,1148557007630540963),(1024,8412544059460740612233),(1025,136354073264332),(1027,3407934),(1028,7268841412844082880644),(1033,3579091739247999885332),(1034,1116993323170717828),(1041,1013398437112283152),(1043,3615953696699328020502),(1046,633902377326365820128234496134),(1051,1157563659410440288),(1052,188025011920983),(1058,572025879535558743),(1059,180325276311620),(1062,1121500773102297223),(1063,1396163716932059167),(1069,222122824515642),(1074,1585336894333091871),(1075,1139532212699037724),(1079,1116962532884914196),(1085,162734499274760),(1089,9408852905718818726041),(1090,12819284141),(1094,80273342496798),(1100,1603336999258464261),(1104,1121518367436087446),(1106,9076653871010986516646),(1108,1585447395251560456),(1109,1612468993082908740),(1110,1612482187222589519),(1111,2576175538224854070442836162461740),(1112,616563056195096241600810090628),(1113,1139547610023387289),(1115,140204712960188),(1117,1134986279256858705),(1118,21103746043023850871223109861029462046),(1119,421964425907086625676175469955228434079750),(1120,14647097636781151133702),(1121,77075810226508334890238102),(1122,76776087826062118911385763),(1124,1130524467044843668),(1126,1032535088169657762768803504164),(1127,1531279404347858969),(1130,77380661434359819607163062),(1136,13135667103081949831245),(1140,1491011),(1141,119998505593084561080893444),(1147,180325276221465),(1152,1144039658134085701),(1154,139650191056927),(1156,9445746397716005191887),(1158,1148541614803321039),(1159,74356870862035935812698265),(1160,544758907138954726934582444164),(1161,954832946501156917),(1163,136349240836228),(1165,16710983780),(1167,38386863152510234679238678),(1172,14647106653327127003140),(1179,15089828501747556081668),(1185,208915598770235),(1190,1477236209624916038),(1195,1585320400853270605),(1197,1819524075560099884),(1199,314468810091802611547632033836),(1203,21475287071),(1204,188022797295698),(1205,1540284404713799759),(1206,194065480204308),(1207,3579091739243838603272),(1208,9076653869361651949718),(1209,1720444885033271358),(1210,14093884498192558907423),(1211,30528513261094473681895444),(1212,3547198),(1213,1720444882952806462),(1214,3416421),(1215,3468379737509561810952),(1216,9187505485982911357012),(1217,216192575000985608),(1218,1387155418165714969),(1219,9408812373322977894598),(1220,3383639),(1221,2810185),(1222,423386198292217864),(1223,3383607),(1224,1896029188494884872),(1225,382836208453279769),(1226,436899747228737567),(1227,3416445),(1228,563017030140936284),(1229,13209409035682791940166),(1230,4612235513113774637133),(1231,55011880739633654970171446),(1232,26389956968468),(1233,1261055728110739476),(1234,1153061708313116883),(1235,238710573137821704),(1236,66498963579883003948712076),(1237,2810137),(1238,3726481020059537014792),(1239,1860056471401062422),(1240,1612482187423916111),(1241,1148557009912316111),(1242,1130524467246309524),(1243,77380587570808037050065044),(1244,11437373172956055117855),(1245,633901773896604304574244364498),(1246,436900846270357524),(1247,9408839395470833500310),(1248,3383679),(1249,4686035998008136097847),(1250,9445881521099733065791),(1251,38386863152508585411797014),(1252,3210048751039303434262),(1253,391842306585731094),(1254,1148557009912430812),(1255,8707854093673433104436),(1256,1153060609405583580),(1257,196819964174406),(1258,8302025742199402438809),(1259,1544773159256252454),(1260,3121200),(1261,77380439947315850935247001),(1262,7674552683927042113669),(1263,1148557009912299708),(1264,136904298651801),(1265,110629920931002779878080558),(1266,210562987049040),(1267,4612235508163019161636),(1268,495451490656903250),(1269,572003885611655197),(1270,15385039471619370156068),(1271,3416405),(1272,2892117),(1273,2892097),(1274,436900846270660656),(1275,34088417640484),(1276,279252317310943252),(1277,38388006895682650443800607),(1278,1873550777609060432),(1279,99140329878559286299623449),(1280,29319919527918515213860884),(1281,1153061709319864508),(1282,1720444884831944759),(1283,3137857),(1284,1148557008301686972),(1285,209464347869254),(1286,689132662241525788),(1287,1860020734655873062),(1288,454910295300022297),(1289,136905774579798),(1290,860291444757594268),(1291,1153060608666992819),(1292,76775977001475887279882337),(1293,262470492037476332793191841836),(1294,1153058408905760952),(1295,1153058408301519029),(1296,1139511872942481555),(1297,959370087072440467),(1298,990910129817165977),(1299,9408695262688423854230),(1300,9445746396616225054880),(1301,1139547059999326365),(1302,55528894177300),(1303,65969227100266819955277148344132247573),(1304,1148557009844887733),(1305,3416373),(1306,1153060607593390268),(1307,1153060606586618013),(1308,238718269719232532),(1309,8301994207652605010068),(1310,9445872500154973249752),(1311,2150158270771006118226982751887364),(1312,3579082728199984545812),(1313,9334881264245931221140),(1314,238049971871749),(1315,25703202864),(1316,29140413972516),(1317,128150748948012475185659933),(1318,3514709),(1319,9297843613625530097688),(1320,725163659088871452),(1321,3383655),(1322,2941285),(1323,1148554808674148505),(1324,633902378470289132129839653026),(1325,9335052421375286984858),(1326,77380587521269540660576461),(1327,1148519070989205558),(1328,1878047778421514260),(1329,1139548160047980764),(1330,1139548159779184797),(1331,77379554463061318557016224),(1332,21475876911),(1333,7932928714643804045462),(1334,170980836827191),(1335,2547774),(1336,6715317451105015078933),(1337,572025878663118940),(1338,117657408553009),(1339,4686035995256873697318),(1340,1121498015665127448),(1341,9187433413538822406168),(1342,1396185707164614694),(1343,3375166),(1344,30240126844959),(1345,69822679760934),(1346,69827377725502),(1347,163281033789460),(1348,1148557009711014095),(1349,65288783381671362859958405),(1350,4161044497),(1351,137455463973027),(1352,684600476050317336),(1353,193528878342238),(1354,3449175),(1355,454892702778204180),(1356,1724930340168548422),(1357,175930383663135),(1358,119688342092277903713206338),(1359,436899746759098376),(1360,436900846270726152),(1361,9445881522749001547998),(1362,10201726985),(1363,14647975849154721341465),(1364,1121496924677243028),(1365,1139514621721690274),(1366,3449129),(1367,210565000568924),(1368,1121517267924459668),(1369,563017030140919888),(1370,169328482099236),(1371,1603349094557589540),(1372,436899746759081992),(1373,12618144956902162448454),(1374,187472101801992),(1375,13209264933137824538662),(1376,1396149973036736550),(1377,1139514621251829917),(1378,13825794191),(1379,1603336999258325045),(1380,4686022487209388245054),(1381,572024229395562527),(1382,8458398706495536186236740628414484),(1383,9224480046622017282231),(1384,3514711),(1385,1387155418165714973),(1386,3579082729298824781846),(1387,65289263105105319632732293),(1388,9150274191577006022788),(1389,9334881264245931221125),(1390,3579091739247999860806),(1391,1396185707164639270),(1392,9335160511064878760114),(1393,12544222866021097578525),(1394,2891838),(1395,53332622934078),(1396,1531274456545656883),(1397,68912461503748352097534007),(1398,563017030140674077),(1399,34088417640468),(1400,34088551882772),(1401,633902377326298265033976938658),(1402,68727664902206),(1403,69822679785510),(1404,626465669888815059372287918226),(1405,21475876895),(1406,195720318328917),(1407,180325276237849),(1408,153941761531912),(1409,1531279404817883218),(1410,810733705034899477),(1411,58488607987598038720321357927275839532),(1412,187468410421256),(1413,18790686740),(1414,810717758425391156),(1415,9445795929614452318384),(1416,1396198901773951014),(1417,180324605132825),(1418,1026919676791791668),(1419,563000536660877337),(1420,1026920776303419446),(1421,14020088513049064480837),(1422,846777897297813668),(1423,810727104274112564),(1424,1153058408234655928),(1425,563003285439946777),(1426,1157562005512503348),(1427,9076798001594171441302),(1428,851279847053607069),(1429,68726725247024),(1430,208915598639187),(1431,1878069770264944708),(1432,436899746759098436),(1433,141303955308668),(1434,9335065910730000933012),(1435,609123930094064865856405094487),(1436,2531609),(1437,2924873),(1438,544759509646401568347849367685),(1439,1139536062601167029),(1440,828761849185280148),(1441,15975263202941212065817),(1442,360326454774513672),(1443,180871340654600),(1444,4219251282054889239463588514594948),(1445,3209972179398599802899),(1446,279249566853939217),(1447,3579082725447514095624),(1448,968391031027835033),(1449,1396149973036556313),(1450,1720444882952634419),(1451,8412165687813412691976),(1452,1585335794821480533),(1453,2287643984011888607240),(1454,3394583752915957219336),(1455,12544222866021097775172),(1456,108313439338637),(1457,3481897),(1458,572025878663102495),(1459,105016045519022),(1460,37782510914158511343714324),(1461,1878109352683544658),(1462,153935319080967),(1463,98964569841716),(1464,153941627314198),(1465,1396146123605008409),(1466,9445881522749001547966),(1467,117651435364375),(1468,1860039978256883743),(1469,6715317457704702353462),(1470,262470492037476332793191866412),(1471,1139534415078359193),(1472,26296165957184563057991700),(1473,1139529467276009619),(1474,122414069709916001290829830),(1475,1396146124611698710),(1476,972894631594008597),(1477,1540278906014556182),(1478,176473294159880),(1479,26389956968456),(1480,3221430294),(1481,69827377725495),(1482,954809304182104087),(1483,4612122915424159653917),(1484,1261037034399662085),(1485,1333121018595950600),(1486,34088551882790),(1487,9076770979996205498463),(1488,62870636653085369849487502),(1489,208915598639155),(1490,1927609366165757972),(1491,1134975282328625239),(1492,819708464334290969),(1493,3579091736498750930966),(1494,1333121018595950617),(1495,9224480046622218576019),(1496,176478126571600),(1497,8117540287062857785477),(1498,1135011022027194523),(1499,1144052858179518559),(1500,572004987136565279),(1501,124834577955048839111696463),(1502,1134975281657208855),(1503,1396146124611698719),(1504,1720444884831887391),(1505,999917329071923353),(1506,4686035992509906731039),(1507,3579082729299630407711),(1508,2621457),(1509,2924825),(1510,76169374120719644240347284),(1511,14093884498192760496183),(1512,153937466613785),(1513,34088551841814),(1514,216193674512613384),(1515,972895731307806868),(1516,360326454774497288),(1517,4612235508165301149716),(1518,562997787881807901),(1519,4685720713594532995080),(1520,162730942447641),(1521,175932062031896),(1522,196819964026950),(1523,1860047125082587158),(1524,6715317487940734992405),(1525,12544348967910376710164),(1526,1062975419295621284),(1527,9445881522747390468275),(1528,2150128559605231334346751075393563),(1529,3137895),(1530,9445854497301537136824),(1531,74357129233564152391721113),(1532,117657945956485),(1533,196271215165548),(1534,9076811514592278274246),(1535,9408947486809692741782),(1536,13135613059885548470292),(1537,1117010917370028164),(1538,34088551882774),(1539,5838921753),(1540,53332152672281),(1541,9372067511108275445910),(1542,9335065932723455115348),(1543,9076694401758298259591),(1544,3984951637364395507720),(1545,9335034403677772824780),(1546,196818151981094),(1547,1860056470931103766),(1548,7785354762053053759622),(1549,1585335794821480477),(1550,65288783476258500376731781),(1551,196266382622740),(1552,2150158272886700134584116373004294),(1553,9445746394413442785361),(1554,9408843898519966613556),(1555,9445746397715736682656),(1556,9335065929974743187604),(1557,9445746394417134690464),(1558,77379554476576516559077533),(1559,9076626847213795205143),(1560,7969822190145161576581),(1561,9334881263145278742681),(1562,1720444885033271343),(1563,9076811516241478590614),(1564,5387052824444715343895),(1565,454911396824776726),(1566,7969952822025031950489),(1567,1396163716931960863),(1568,9408852906269715513494),(1569,180325276221457),(1570,1139547059999383758),(1571,860289795288826018),(1572,196819964059686),(1573,139650796069038),(1574,9076626847213997645974),(1575,76473265944715673285705885),(1576,27917795345),(1577,572008833279582228),(1578,196819964174374),(1579,1860056473481756734),(1580,9408852906269715611798),(1581,117659959222405),(1582,636369190424472543453699539080),(1583,119860794851527),(1584,193522435891277),(1585,77075810226509984157679766),(1586,196819360079910),(1587,4686035992509906411542),(1588,76775866172376166591283348),(1589,208915733127260),(1590,626465669999504546960073957460),(1591,954848893111279751),(1592,1148557009912266936),(1593,77379554463065167384281233),(1594,7047444454062500708488),(1595,7969952822021810364549),(1596,572025877991653407),(1597,1720444885033402430),(1598,1720444885033213983),(1599,77380661402821425928437922),(1600,1135007169977704471),(1601,1130533264211607716),(1602,77380587570812985120424005),(1603,15302172813),(1604,846777897163571333),(1605,564567155771016743521378082964),(1606,32039670540121858879045636),(1607,12544240884268098887705),(1608,3394583752916225695752),(1609,436895897662758937),(1610,34086538362900),(1611,1032498819066746063026261762116),(1612,32038969451238373051219972),(1613,14942245541958624911366),(1614,77380587534779238151815349),(1615,9371689152658711150644),(1616,14647012062339038109700),(1617,1139540462862303411),(1618,1130522268155822230),(1619,153933574250501),(1620,196819964174391),(1621,1585320401323122719),(1622,1531277205727518788),(1623,454911395281428533),(1624,14647106643980540108804),(1625,69827176415294),(1626,69825498636343),(1627,69825297104955),(1628,4686035998008270356542),(1629,572010485097603134),(1630,9187446939739324186772),(1631,125358352932996),(1632,1396149973036507155),(1633,1585336894333083677),(1634,1585336894333083733),(1635,9445872500154771898583),(1636,1585320401255964703),(1637,1261054626988498963),(1638,38386973855492675073204244),(1639,9408956492909435797708),(1640,77380661434360918649176254),(1641,27808430076882417189330964),(1642,1130504673687797908),(1643,169328750534676),(1644,16644038719),(1645,360325355262885896),(1646,63473212927221098099327446318045315116),(1647,1148538315932745878),(1648,1477236207812550661),(1649,454900949451046920),(1650,3547184),(1651,196819158614071),(1652,9076798001593969074199),(1653,196819360014391),(1654,8117540287063797440669),(1655,9335025395928627847325),(1656,1148557009912176828),(1657,999917878961037335),(1658,8117540287063797440645),(1659,572010484359102495),(1660,14942159953224739758086),(1661,1396183508611162150),(1662,1477236208819634201),(1663,1396146124410241031),(1664,68913457641418787041517576),(1665,2941239),(1666,18790686742),(1667,122408425186410819356295234),(1668,819738705199775877),(1669,1585335794821406800),(1670,25503432811),(1671,247727118509875222),(1672,208915598762076),(1673,208915598639163),(1674,9408965508355497582782),(1675,9408960992110882447510),(1676,1720550988039798831),(1677,981901280825409620),(1678,18858631199),(1679,1139547610023649464),(1680,29059178555),(1681,1148554810687684792),(1682,64381941429492603098791988),(1683,37480722203628425615786028),(1684,37480722203630075017445425),(1685,4990007617582793537179848369389702),(1686,23689633814),(1687,8412688192243149996164),(1688,3394583760616229994504),(1689,1148557009711120606),(1690,123314344747336099095494722),(1691,1139536614907093149),(1692,9297978721614351212598),(1693,7932987261437885997188),(1694,1148557008100319422),(1695,1441321209106374676),(1696,1153060608197230779),(1697,1031424932129742981),(1698,1878069770868924493),(1699,196819158228999),(1700,153937332346885),(1701,1261054628464893974),(1702,572025878662799389),(1703,1396220891536703526),(1704,195720318328900),(1705,169330361147428),(1706,34088551858198),(1707,168797668231353639991157475904853425307652),(1708,454911394677309448),(1709,7859209291242790887558),(1710,210015244607582),(1711,3020193800),(1712,1878056575655624781),(1713,196819359555591),(1714,990910129817288852),(1715,21475319839),(1716,1265581320588156950),(1717,1031444175731146949),(1718,871548175553122928988525305935),(1719,21475876923),(1720,1477234009393643528),(1721,11807312357147149770789),(1722,108312969494662),(1723,195719848296484),(1724,30239791243286),(1725,1148557008301646014),(1726,1477225213166403592),(1727,34088551841800),(1728,162730271219717),(1729,1148541614467260561),(1730,1711543788650594349),(1731,1333121018260299781),(1732,140204712886460),(1733,222122824687722),(1734,77380661434337277001351325),(1735,14094897809208564785231),(1736,8117535783463230546077),(1737,1860091657988292702),(1738,972895730300797023),(1739,123160269340877),(1740,175925082054687),(1741,9335047913926496256052),(1742,34086538346504),(1743,623989487689483388551901184148),(1744,7969961830873688367239),(1745,1153061709319471277),(1746,170427993702447),(1747,76472970819351584565772492),(1748,1445725307562344510),(1749,269902968788186869195566759980),(1750,53332622934064),(1751,3579091739247865643028),(1752,194065480204296),(1753,1010196854899879905402200621122),(1754,1144052852139499615),(1755,169331569123381),(1756,222108462825521),(1757,238710573406298120),(1758,981902380337037398),(1759,115465033918169381509677135),(1760,66498484090639526938181777),(1761,176478193500198),(1762,8302025743299115630788),(1763,1153061709319676109),(1764,886403153018297812336559882306),(1765,74357129233564152391909510),(1766,7674638256168252850309),(1767,1585320400517718047),(1768,1148538315999994054),(1769,16040648838),(1770,1153058408234418329),(1771,193520556818449),(1772,21475876919),(1773,9335174032859279851704),(1774,1121520014555783321),(1775,945824577910232236332455313452),(1776,237503035449436),(1777,9335065929974743072916),(1778,9408960997608574828742),(1779,564565946697609663854377377940),(1780,14056833362067144081428),(1781,15827720793143261036564),(1782,77380661420849020725158022),(1783,4990007617582793573196550827589780),(1784,1148554809278136473),(1785,436900846740570120),(1786,609131788111892360949530787975),(1787,53332152868895),(1788,3579091739247999860758),(1789,65288783476248604302254213),(1790,227055460081746),(1791,1139547611432943800),(1792,65289927187904617560219783),(1793,9150148063845512028215),(1794,8302007727800893079709),(1795,74356907868128918732193926),(1796,1121515068900688019),(1797,8153897781426362400790),(1798,13221855397),(1799,7969822190145161560199),(1800,4612122919274464075798),(1801,999917878962077875),(1802,8412544059460740612228),(1803,609133602681357510002217107588),(1804,454915245585653845),(1805,1148554809278374072),(1806,9076770979996407218326),(1807,1139528367697477686),(1808,170981440921655),(1809,1153058408905498777),(1810,188022797295638),(1811,9076653869361651925166),(1812,74357239914028594649227399),(1813,37480722203628425615786021),(1814,77380587498748243787415740),(1815,188572821405734),(1816,9187437930889862357145),(1817,1148557009912316094),(1818,534854480019640030567171563668),(1819,196819360079927),(1820,74357239927539943622721671),(1821,9445872506202488479932),(1822,1616862093402554430),(1823,7896021699202881994838),(1824,2211017883516157902312198535028742),(1825,1531279404817883156),(1826,7896030706402270937174),(1827,3579091739248268337174),(1828,563003285842878486),(1829,1139534415213011077),(1830,12617964804669589348377),(1831,169328482099220),(1832,990910679573217413),(1833,572025877857493021),(1834,13826056359),(1835,7268863942938726662278),(1836,9445746397716005191885),(1837,175925551824927),(1838,9187491980684071469264),(1839,5152348601477135713190123041439769),(1840,1396198901304148006),(1841,9076622340864584368191),(1842,1121518367436087502),(1843,7895895594564756512854),(1844,25691666153878105062809606),(1845,9408852909568585629841),(1846,572025877857550365),(1847,188573022871620),(1848,195719848296501),(1849,1153061707440578750),(1850,1387155418031472669),(1851,195719848288309),(1852,9335178530960543547549),(1853,16710926403),(1854,188030649557079),(1855,9335178538108174377117),(1858,9076770979996205965462),(1859,13135613059886018633764),(1860,38386973864503722618839062),(1861,38386973864503722148880409),(1862,9187325324955051303060),(1863,4501446951832146821140),(1864,5152341173534926822957440892027030),(1865,972894631594598548),(1866,65289853518024663893450900),(1867,972894631594926228),(1868,30528992813381748808515604),(1869,162730137034759),(1870,30239925461014),(1871,30240126787606),(1872,21475344401),(1873,1878069770264682532),(1874,197367035363353),(1875,8302007727800557535380),(1876,1589839394112970788),(1877,1878069770868981813),(1878,9076798003793396162710),(1879,9076798002144061571207),(1880,1121518367436087431),(1881,20871307295),(1882,9076770979996205637767),(1883,9372080965826292457557),(1884,9445746396616224137297),(1885,77380587629359780612186260),(1886,139104127328388),(1887,1950128461331185702),(1888,1616862088905768998),(1889,9371513496330056687701),(1890,1153061707238465599),(1891,1139528917520195737),(1892,1153061707239252158),(1893,1130525566757953671),(1894,77380661308244735987212496),(1895,990910679572709523),(1896,9445804952206936891567),(1897,1400686560898859058),(1899,9076798003793396162695),(1901,6641530511650326749316),(1902,4685968444013859700798),(1903,9187469458837173674137),(1904,9187437916045448609949),(1905,15089819494550180372486),(1906,1878069770600489028),(1907,68010047175511386971357332),(1908,1139547609218080921),(1909,32039855025575894636969988),(1910,7932955736241568268438),(1911,140204712960220),(1912,1153058408100192409),(1913,9445854497300731592857),(1914,1603336999258464292),(1915,19864518673),(1916,65894242622850078675615876),(1917,9408979012006949871778),(1918,7859141737249454194841),(1919,7969880750134456926341),(1920,1144037465621381325),(1921,1148557009912447198),(1922,981897982155882520),(1923,77380587633858430155210914),(1924,8302034750497363517593),(1925,1261089810957910024),(1926,15385147558008279416877),(1927,138551150149807),(1928,170427993702422),(1929,454892701368918024),(1930,1153060607526084765),(1931,77380661434361466592878754),(1932,76473819383094722090934476),(1933,27649359920),(1934,4523492387239070366870912740982920),(1936,69827377684511),(1937,136904298913976),(1938,1153060606586691772),(1939,454915245249708054),(1941,8301827550826086908040),(1942,153933305774097),(1943,1153061709319610556),(1944,1153058408100176025),(1945,197369115631669),(1946,9335065929424987136153),(1947,950360688592978068),(1949,188022327238678),(1950,1153058408234393753),(1951,1540278906014343187),(1952,1148554809278390456),(1953,188022327025683),(1954,4685864846374794895368),(1956,196819964174423),(1957,9408979012556504359090),(1958,1153060607593193645),(1959,1540282755445891091),(1960,188022327492630),(1963,1396163716931960851),(1964,139652338819167),(1965,110025384225213620800815172),(1966,1477264250325483588),(1967,215421516141055859897210675204),(1968,9445746397714998100125),(1969,1139534415213011140),(1971,999917878961578119),(1972,11437553330685045162015),(1973,21103644603738430964414112925221240876),(1974,15053020599039849799746),(1975,1022438075987951764),(1976,1261055726500126728),(1977,193520556818509),(1978,2150175605558518084890695901233196),(1979,1139547609419669688),(1980,119311306506264),(1981,1121515609998917656),(1982,1116979029519540358),(1983,980554900497293908461134422082),(1985,222122824515639),(1986,32039854985043497655418929),(1987,15238406781245405315094),(1989,122407650382623477678571586),(1990,1153060608667254963),(1991,954848886466486293),(1992,9076622342514455814294),(1993,67103352950413652806238343),(1994,14027382918),(1995,103915929854108),(1996,119687567288493311217205314),(1997,5132036476173130536090726915252366),(1998,32039855016569794759639046),(1999,1139547609419415735),(2000,11437373172956055117849),(2001,1333121018596032520),(2002,65289853418943272866545817),(2003,193520556679197),(2004,170428463505461),(2005,63473212974271281556346314211920805919),(2007,21475344431),(2008,21475287087),(2011,229254952820756),(2012,55531511930965),(2013,227055460081702),(2014,15976758422209103831069),(2016,1153052362328907825),(2017,42540427899123949468938286470893379765),(2018,14094123190074200481844),(2019,1860056471401324606),(2021,32038969428724223540781060),(2022,68916889258320926755881092),(2024,169328347856901),(2025,195719848435765),(2026,1531274456680013892),(2027,837766849014022289),(2028,15238406759255642660902),(2029,15089828501747556081673),(2030,1878047778421514265),(2031,153935184863237),(2033,1540278906819698695),(2034,169331569352757),(2035,1012738318503120915942388940804),(2036,1711436586065633325),(2038,169331569106964),(2039,684593876161511445),(2040,810695765172363287),(2041,2621485),(2042,851282595832676493),(2043,123314344747334449559617602),(2044,14905446623357811671084),(2045,1139511323186667673),(2046,9408663735840623763606),(2047,196819762847831),(2048,262463237929012188374643032068),(2049,99143871148965503710101574),(2050,9297992278594801811480),(2051,169328347815956),(2053,9408695262138332397718),(2054,119688268305299409180672066),(2055,1783483730783207455),(2057,1639370194458026028),(2058,114861382656080367327944748),(2059,180325745983495),(2060,196819963920439),(2061,76167972019532010070442038),(2062,981897982156111924),(2063,1819512527802261548),(2065,1135026966690889852),(2066,1878056576125411410),(2067,101167217795220),(2068,15089733919008555704326),(2070,14020912673430140526628),(2071,8264952076524132671509),(2072,180325745983513),(2073,227057674674207),(2074,8412399899736201928725),(2075,69825766809653),(2076,1860109799929938007),(2077,9371617095063800545304),(2078,725163654659670032),(2079,633902378470293655521213210786),(2080,1261055726500126740),(2081,421967749017640907475392511722429484253188),(2082,1153061709319733421),(2083,140204712886445),(2085,1134990677303287831),(2086,122406174444903459155230726),(2087,1153060607593242805),(2088,9371648620262064889941),(2089,8707894651364685815941),(2090,1603411766250340388),(2091,15089819494548301324294),(2092,9445746397716005118112),(2093,9445746396616225038496),(2094,423386199232118792),(2095,55531176124469),(2098,228703116754952),(2099,1116978479696093205),(2100,197368176328726),(2101,75263934134592488791523476),(2102,136345952182359),(2104,702645110458007573),(2105,8264843990133075779605),(2107,121502545199166),(2108,12581490159535329566772),(2109,1117016417478754461),(2111,9445746396616224669841),(2112,9335065932173967360145),(2113,9445795929614452129967),(2114,228704257720342),(2115,136345280765975),(2118,8412165710906781261906),(2119,2150175607069896720337864199553028),(2122,136345280520215),(2123,154487222845462),(2124,1148554259522642124),(2125,9335065932723052249140),(2126,14093997089284835434520),(2127,860231513990889480),(2128,25692182662709420084068360),(2130,609126650177158998776142250116),(2131,13208310161772162367511),(2132,2535563671855448907461402672087084),(2133,68010231796101449700802584),(2134,1400666216913584157),(2135,100061396803607),(2136,16710926366),(2137,5756068766866458976280),(2140,1139547060267884750),(2141,2150175606465360032561456377667590),(2142,136347965464629),(2143,139654620520501),(2144,77380439947316950446899353),(2146,9371648620261259255829),(2147,59380406345781),(2148,170432825581621),(2149,180326417072145),(2150,136901412290614),(2151,9445881522749001294014),(2153,8412525996127856271412),(2158,1139540462795194525),(2159,1391626030229389320),(2161,170980836565045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752987 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a4c2328c071279 0x397c18682db11fa 0x3a066038a129cbf 0x56464f8e5f1291) (w 0x239c16a88610bb2 0x85a0acc92f12c6 0xb0c01b82d58b9a 0xec2de82168bb3)) (q (w 0x14846dd8880993f 0x1d42ec8c9f091a 0x218426082c303ee 0x2e1e1108b868bb3) (w 0x12bc45084310ea1 0x220408a85190a56 0x10c62328dbb02be 0x1d4632880750e16))) (q (q (w 0x22042968ea312c9 0x7dc3a88c9f9b76 0x258c430807509d2 0x327e2748c9e8ea3) (w 0x397e430807503ee 0x4943a58f7f0b09 0x5840af8b990196 0x24f472f870b0f8a)) (q (w 0x13a448e895d0ea2 0x17644a4886100ea 0x49c49e412592c6 0x327c385843102be) (w 0x1d409288fd1d02 0x4964b1886103ee 0x2eca218c2ab1701 0x49416a87518076)))) (q (q (q (w 0x2522092c9630586 0x2922ecc5d91432 0x492217c0af085e 0x4212092c9630bb2) (w 0x3bcc49e8b331d46 0x18ec22c8465022a 0x1d44244818b09d2 0x7dc081802d0076)) (q (w 0x176616182d5098a 0x2f2216ac2c305a9 0x272250cc4471762 0x213a4e4c2210772) (w 0x24f444f890514de 0x40c01d848908ca 0xc3c47e82ab05aa 0x1d4216ac4c50bb2))) (q (q (w 0x1766081802d18ba 0x4964b182d50249 0xb562a0843f1755 0x32f2427c4651979) (w 0xde232803b006e 0x562537c5a91d31 0x12aa092c92f024a 0x2e6a0acc433086e)) (q (w 0x2221bc0750e62 0x416a398c52b0a32 0x35c1674b818a3a 0x2ec623484889757) (w 0x15fa5d9ccf91b71 0x2ed40e24c5d9eb2 0xfdc1d141c18382 0x29be1008a6e8747))))) (q (q (q (q (w 0x3e5c0ef82651691 0x19d40db833f15f2 0x147c349869b14ce 0xf8472585af1852) (w 0x3d8c6d3840f080a 0x11941898657095e 0x11dc1c9850c880b 0x157c756447988f2)) (q (w 0x299e2258e5c8a1b 0x17825a4c519090d 0x28ea5dac2ab0636 0x3e42434a3b81fe) (w 0x3ef43e24c9f88d2 0x35c5774cbd8f9e 0x10943514e5d8556 0x11c4e087eb068e))) (q (q (w 0x14243b48021019e 0xde44fb8aef1aaa 0x199c1558a831726 0x248a72ec3551cba) (w 0xdcc4a3456d8ada 0x16ec4b2437398e2 0x15b426283731292 0x1f8c60a849a86e7)) (q (w 0x155c11082f713ae 0x2b5a17bc3b90266 0x126e72884890b32 0x15b62bb88370589) (w 0x24ea56bc35515e1 0x17345908951195e 0xd542dd8577106e 0xdce2bb847106e6)))) (q (q (q (w 0x131c1b9856d11f5 0x20dc79843738b76 0x16ec2bb837311ca 0xe2c0608e3486e7) (w 0x30f42cc81891c1e 0x166424640c1890e 0x2d0477e8e0f1c1a 0x3043248469071e)) (q (w 0x176479b849a8183 0x20b46f240c18182 0x1b1c3208ecb18b2 0x126e7a085650976) (w 0x1d42b6cb0516b9 0x166c58a84e90a4a 0x407422885cd11ae 0xbf40ac88a10a1a))) (q (q (w 0x29e424d86b70d66 0x19441748f41061e 0x126e2b284bb0d8e 0x2a9c39c900f1f5d) (w 0x1c4c4cb8d671b0a 0x221c3e787c50ee6 0x237c469853916b2 0x36e46cc459989f2)) (q (w 0x110c21f87411436 0x344c6c285851992 0x1c4c4cb87710f9e 0x176627c870b0e22) (w 0x10fc3c786690d05 0x20b64cb84f90886 0x1dcc6c2900f06f9 0x36e441685850f9e)))))) (q (q (q (q (q (w 0x20b627c89971a26 0x1f142c28cc91ed9 0x47436f86e1105a 0x2a9c6658d491a0a) (w 0x14d22ecc4f90bb2 0x29ca416c3e107d6 0x101c80e4c158a86 0x160a657c4db0856)) (q (w 0x28342434d2d9a5a 0x366623884e90a02 0xd1a706c3a51d4d 0x54c53c8aaf955e) (w 0x114c226901c9c6b 0x37541b983089cbf 0x10a42554e8391ca 0x158c514859b02d6))) (q (q (w 0x38f671e8ca89d33 0xc2201ec1730079 0xf2753c8d9026e 0x105420485a502fa) (w 0x1a5c3498213081a 0x20a415081a8807b 0x16942cd81dd0a72 0x19c447383550cca)) (q (w 0x3a64663901d007a 0x131c2e68e831d4e 0x239436688b311a2 0x3a64663901d08a2) (w 0x17343668e831d4e 0xa4201ec8e5098e 0x12ac15080730766 0x158c0ee816b1052)))) (q (q (q (w 0x426c184817d9856 0x3a0c468803d0a3e 0x131c47286cd1166 0x5f201ec5cd11ba) (w 0x29e42e688dd098e 0x43020bec65f02a6 0x31e447385670896 0x236401e865f110e)) (q (w 0x10e401841a982fa 0x1e405f81872182 0x6a205fc3eb098e 0x316c05f88290542) (w 0x2fe187865f02fa 0xdd43b48a531c6d 0x2fc0ee88290542 0xd4c46e817d11b2))) (q (q (w 0x54c53c85cd110e 0xa840398d7e817f 0xd4c0ee882902fb 0x6a60a98a79110e) (w 0x23620bec35302f9 0x1da45298d831c6e 0xd4c2e688dd06ea 0x2bc209901c8427)) (q (w 0xa640f584570ac2 0x1e454288e70426 0x2fc0d4817d1052 0x29e432f888706a6) (w 0x13a401e84c702a6 0x6a61ad8a84817f 0x13a401e8df111ce 0x271a05fc887017e))))) (q (q (q (q (w 0x234446c83550266 0x3944162845908ca 0x1b4444380bf098e 0x208c53c8a8a8427) (w 0x1840398bb910d2 0x116c7dc905d0a0e 0xf446e84c702a6 0x84c46b8b15110e)) (q (w 0x6a2204c5cd0a72 0x11444ed88690a0e 0x23642b1855f203a 0x14e410988d70812) (w 0x1b4444380bf007a 0x31e478488d88427 0x20a40be82a111a2 0x84c53381eb078a))) (q (q (w 0x2fc01e8003098e 0x1aca109c6d1110e 0x114430c901d0cee 0x3ee2204c90d0b36) (w 0x29e45fa88d70a0e 0x21a40ee882902fa 0x236422889db0b4a 0x10242b08565203a)) (q (w 0x84c473864d121a 0xf405f86d1110e 0x173446e84c702a6 0x2fe4f088d0807b) (w 0x23741dc80730522 0x20a415082138b9a 0x11442d281dd0813 0x239c46c86c7098e)))) (q (q (q (w 0x208e2e690d2882b 0x147446b89c791b2 0x159c80e841509d2 0x105647385610aca) (w 0x29b61108a6d1ed1 0x131c162888711a2 0x162420a85cd11ba 0x239471a86629517)) (q (w 0x236432785632136 0x131c27485891516 0x41fa2c4c4150a72 0xa8463c4a8b83ba) (w 0xd1c5038ea09773 0x221c20a853906ca 0x16243688a8b1052 0x24205fc0bf098e))) (q (q (w 0x105c4ed869b04e2 0x40741d884510be6 0x17341848cc70ac6 0x23943668a8b007a) (w 0xf62638589017e 0x5cc558821311b1 0x20a4150803d16fe 0x3a0c2c484c71516)) (q (w 0xf605f88e50d9a 0x239a048c13f0f29 0xb146f888d114da 0x23742638dd511b2) (w 0x102205fc8870b9a 0x84e263803d03d6 0x1cac255898f1621 0x1cc148823b0766))))))) (q (q (q (q (q (q (w 0xd4c10988d90442 0x20a405f8a790542 0x131c0a981eb110e 0xf601e85cd11ba) (w 0xf2048c1430121 0x118c76940bf8da2 0x4072109c2b31eae 0x185428b8f030ad6)) (q (w 0x28546788a030d2e 0x19c41878ec7110a 0x102647286bf1642 0x239435f83131641) (w 0xe4432544098812 0x19c4326840905f2 0x119447286bf1642 0x14a44dd42f98b9a))) (q (q (w 0x38cc8678569203a 0x12dc23285cd05f2 0x239435f86710c9a 0x236409b88e485f3) (w 0x2dd217cc5cd05f2 0x102635f864d16ce 0x376c20ac49b0625 0x1afc32684bb007a)) (q (w 0xf647282f90612 0x146c61289b32039 0x1024678449b8a5e 0x2c0a204cc250d62) (w 0x27bc17785898c66 0x32a43f387df0eba 0x3c0c30082211367 0x237446b88d10812)))) (q (q (q (w 0x3c1c27483490b9a 0xc2435f88a30ce2 0x1532204c2f911ca 0xba4649884914f2) (w 0x126c58a88690812 0x1afc33888a31e0e 0x239417c830911ae 0xf601e88db0b9a)) (q (w 0x3e5c29785f3139d 0xdac46a8c2519e2 0x193434e803d049a 0x239417c83090d7e) (w 0x2bf47158ef4807b 0x15f40ca843f0b52 0x1c843eb87c5035e 0x323c3d387a313de))) (q (q (w 0x2b0c4348b0509f6 0x228c6ea88490c1e 0x235c2e688dd11a6 0xfd429c864d16ea) (w 0x221c7198c2519e2 0xf46bd88db0d7e 0x65647282f90612 0x23741cc807516b9)) (q (w 0x236c204c4fb0b9a 0x2394184803d1af6 0x212458282f911ae 0x33c4561886911ae) (w 0xf44518e33184a 0x126e47282f90612 0x29e411083531365 0x21a427d849b02a6))))) (q (q (q (q (w 0x173446e88a31586 0x19345ba860111ae 0x221c7198c2519e2 0xf46bd88db0d7e) (w 0x65447282f90612 0xbe63e587d8832b 0xf45ba860f0329 0xf6472864d0d7e)) (q (w 0x1d741108cfb1c79 0xd540cacca90fce 0x15362e681368937 0x1c86472848f0612) (w 0x10224d9c0751611 0x10264348153160a 0xc9c4e7c003021d 0x12bc7428e09078a))) (q (q (w 0x280e23284b70c9e 0x3b6c01581e10061 0x10d4414884f090a 0xf4c1e284470726) (w 0xecc02e8f9515fe 0x1e1423280750aee 0x280c08a8d050e1e 0x54c2e686cb0f6a)) (q (w 0x236420488d7096e 0x3942018c8e50e42 0x236423284b71526 0x3b6c6974a6d8e42) (w 0xc4254853914da 0x45468287130f9e 0x1b2c2e687b51406 0x102446b84b708ca)))) (q (q (q (w 0x236432788e502a6 0x241421040318e42 0x5144438e5111a2 0x119425f81150122) (w 0x23640188849161a 0x102601e88e70e42 0x15c41f285cd075d 0x1214728803d0aee)) (q (w 0x10244508e851b36 0xc442484bf08ca 0x1c8446c864f11ca 0xd544bd8b0287cb) (w 0x37fc2e68a7911ba 0x1f143e189ef1382 0x12fc01e88e70afe 0x193c47280311092))) (q (q (w 0x235c27d872111b2 0x239a018c86907ca 0xc6018803d161a 0xf963ae87e1157d) (w 0x2bf44d888e11a4d 0x294c3e4887b195a 0x1e1439789ef12fa 0x16a43c487810efe)) (q (w 0x25f47ad80f28813 0x415c0b0870b13de 0x10863a083df0fda 0x108466289f11959) (w 0x2c4c21f8443077a 0x1d4210c40913fe 0x12fc46b8849162a 0x236446f88d3096e)))))) (q (q (q (q (q (w 0x237401e88e70e42 0x2c5421047c98b9a 0x237446f88d308e2 0x1b54387442180ea) (w 0xe4c69d8161194a 0x121472889bb018e 0x235c232852d1562 0x54c03a83130842)) (q (w 0xc401e88e71146 0x1f246ff86cb0b9a 0x239439088d90c9e 0x16cc18e87d08843) (w 0x34a41de8c8d1436 0xf5c1e982030886 0x1c0c2048ce304b2 0x2a0a12cc2210b52))) (q (q (w 0x34d4520431d8566 0xf3418e86e101d2 0x1f9a18ec8df11a6 0x19c18e85c912f2) (w 0x234c65d825900de 0x181411085a911be 0x2c541aa81950c06 0x212453c8ec711ae)) (q (w 0x239c01881ab0842 0x37fc2e688dd007a 0x1c8446c864f0f92 0x3a942e4403191ca) (w 0x416c80e41958b52 0x9666638c2b2136 0xc7622584512039 0x102627485270ad9)))) (q (q (q (w 0x3e5c19f86130581 0x1b6c5808ca4867f 0xdd4001876d078a 0x20a420b82a10762) (w 0x19d419f81db0376 0x40742f982670d36 0xd6c204859b0ac6 0x331c12c831d110e)) (q (w 0x11c458a83090976 0x2394366803d11ce 0x2fc42480750b5a 0x1e5201ec03111b6) (w 0x392c1898149028e 0x13042dd88d9080a 0x2fc01e88d7026e 0x239401888db0d9a))) (q (q (w 0x173446e40318b5a 0x168a018c031007b 0x158c71482511f2a 0x169212cc4bb0c9e) (w 0x157c72f433f83b6 0x4072202c59f0b4a 0x101428a8c730a4a 0x3e54128440583b6)) (q (w 0x14542358e390b36 0x13a434142518c9e 0x14e4128831d0b36 0x1dac4e0899712e6) (w 0x199c1ad837d0ed2 0x1052128c8870062 0xa841284409817e 0x102447384051052))))) (q (q (q (q (w 0x43c76d8e0884a3 0x235c2328ab11ca2 0x2fc01884e90a0e 0x2dbc542440590d2) (w 0x10244738251080a 0x374c6f242518062 0x159425d86411d96 0x10261de83d2880b)) (q (w 0x17e220ac4f91025 0x87c3d644218562 0x18cc10fcb6d0246 0x207c1f288188adb) (w 0x27bc3a143e58d46 0x31c1c9884e8dab 0x1eb61d98cde8e43 0x16123e4ca4712e5))) (q (q (w 0x3b5c1e2481392da 0x1943a548e19ba2 0x195c5fb490580da 0xef41db8f9c92db) (w 0x26ee4d289869363 0x145446b8b0517b5 0x2fc274831d0a22 0x27c647180310cce)) (q (w 0x27fe32782510cc5 0x165447189f111b2 0x125c34149f18b22 0x2fc42488870242) (w 0x203c3ce898911b6 0xc422d8477149a 0x145446b8b050772 0x236c05f84e90a22)))) (q (q (q (w 0xc7646d831d11c6 0x10b621684291375 0x137476b8ded1ba1 0xc7446c842d203a) (w 0x16444f888e70c9a 0x101c65788db0b2a 0x1864359431d91c6 0x265444344978c9a)) (q (w 0x238c65784968b23 0x6642c0449789ba 0x5820ccc54b06b6 0x7e03480a1003e) (w 0xc7421e8acb110d 0xc424b88e70cce 0x13a42c8406991c6 0x14c44248ef111a2))) (q (q (w 0x101c18e857700d2 0x28647180310cfa 0x193c24bc4650951 0x212426280a111b2) (w 0xc742bb8531195e 0x10a447180310cfa 0x2862038069203a 0x125e32784b7092d)) (q (w 0x1d43dd802311ed 0x14d40d5847111a6 0x1f1c3c187cf0e26 0x10a424b88d90b0a) (w 0x15dc0348531203a 0x13a4657867d080e 0xc418e80a1087a 0x2f3c468402391c6)))))))) (q (q (q (q (q (q (q (w 0xc4326865111ce 0x221c0cc8b2480d3 0x238c018831d0046 0x400a011c43d09d2) (w 0x351c67f40a18e8a 0xc761f08f008333 0x18342b586531a65 0x2bf46b08e2a89bb)) (q (w 0x2d7a2c8c97d1dea 0x323423a4595872a 0x51c182474581ba 0x1e3a47bc657057e) (w 0x150c30189691252 0x26ee0818c769253 0x12b41d985391541 0xa8414849f1895e))) (q (q (w 0x10d44ee882900e6 0x50c1d983c5105a 0x8c33e814511a2 0xc425c84651ca2) (w 0x213c1d588dd017e 0x280e048810311c6 0x10e44fd89dd163d 0x30942b8853511ce)) (q (w 0x8c50184a909b6 0x19f474b88db09d2 0xc432780bf1ca2 0x40c25c846511c6) (w 0x51446888870122 0x14d629f8a1a8047 0x259c11085a91b85 0x3bc42e688d111ba)))) (q (q (q (w 0x193c25783b30d8a 0x119401188e7110e 0xbfa4eec4b911c6 0x31ac46888051b26) (w 0xc43338e55155e 0x236c6cc89dd1c6a 0x2fc2578e850a72 0x238c018864f1142)) (q (w 0x8e23284b90046 0x315a128c2511641 0x221c384835b0a96 0xc445081151a0a) (w 0x8c424825111b6 0x15fc2768dde93bb 0x27045b187cf10f6 0x2674384870f0e26))) (q (q (w 0x136c19349fb8cce 0x4540638e85090e 0x1d44fd8d0502c2 0x119446985cd11ba) (w 0x94446d864f0062 0x277429c80231092 0x121418e83ae84a3 0x11942bf84e91ca2)) (q (w 0x1a924eec8db0a72 0x27743e189c116de 0x1b4401886670d3a 0x3492352c53904a2) (w 0x2c3453949dd8212 0x94436888db0062 0x27ee232848709d2 0x3944501c82d1cc9))))) (q (q (q (q (w 0x22844fd89dd1db6 0x8c23286a51d62 0x94436880310cfa 0x228405e838c84a3) (w 0x94205ec4971d62 0x273a128c8e30b9a 0x12dc47146a58016 0xeac6b2425184a2)) (q (w 0x2ac40638c94939f 0x212408f84e911c6 0x221c46883530046 0x1c3c3c28b1293f7) (w 0x29b40638b0a94db 0x27741c98da10766 0x27ec25b8ab1090a 0x1194011884909d2))) (q (q (w 0x159446d850110d2 0x2776471825111ce 0x23944fdc6c11b8d 0x9444738c2513ba) (w 0x3c1c14a8aa293bb 0x2ac2536c6710d6e 0x119425b8e51017a 0x13a44ee88e3017b)) (q (w 0x76c2ce49dd9146 0x2a8e21f8dce9527 0xc4a557c6c114d9 0x374c32f86b905fa) (w 0x125c75888a11a46 0x194c01188e3096e 0x121a55fc25111ce 0x3e542cd4acb9ef2)))) (q (q (q (w 0xeb2355c6b10d56 0x266a580c035081e 0x150c5dd499b8836 0x50409e87749613) (w 0xc841328c46961b 0x214c06b88729623 0x404c3af83a2963f 0x1d7e012825f0b62)) (q (w 0xe742308d631251 0xbac2db89690932 0x20644be8a950fc2 0xee42d48543102e) (w 0xe7400d4b25908a 0xbac02384611252 0x31944b48f490932 0x25f42a183b9164a))) (q (q (w 0x1f843c18a95102e 0x3ffc00dc5a91032 0xe7640c87e10126 0x21e1d38087082d) (w 0xe9e08b811d2001 0x24a608b811d0e95 0x1a8a570c46b15c1 0x230c6344a47948e)) (q (w 0x2a6a592c2b71682 0x44294b5f971a 0x3943454b6790a2 0x449c468b8dda) (w 0x28cc2f046ed9256 0x9ec1fd8a1a96df 0x344c1bf83790d0e 0x1eec3a54b8d9b0a)))))) (q (q (q (q (q (w 0x115c32d4bbb994e 0x2f6e0ed8e6a8cb7 0x3dd25fbc65317fd 0x3dcc2bf858309da) (w 0x1d163a2847c97ff 0x9761bb825d0d01 0x311e25e855f0b45 0x315e288851d1005)) (q (w 0x3912606c51f1819 0x15843614c77828a 0x31e63668eba8d87 0x243a649c6c11b45) (w 0x11ac71c490f8cae 0x33162608e04995f 0x6fa216c56b0859 0x1afc52c41bf8d82))) (q (q (w 0x31b62268c6c94b3 0x22c2678c4bd1d31 0xed416a48b1820a 0x27b61cc89ec85ab) (w 0x23aa592d0271649 0xa843f448eb870e 0x2d361508b4c8fd3 0x4c25a5c0cb1695)) (q (w 0x3f0c34d4131870e 0x33ee7428dee870f 0x2e3245fc093117d 0x37c4724b8d9a22) (w 0xda463f4cff90be 0x22961b488a498ff 0x1e7a63fc65518fd 0x1d843c642438486)))) (q (q (q (w 0x24fa3b0c38d071e 0x134c341479f9ce2 0x449244d38cd2 0x281c57d4d119266) (w 0x3496368907e9a47 0x5840af812320ad 0x255e22189569a53 0x19437090570231)) (q (w 0x105a08ccd2900da 0x50c3c94d298bee 0x12fc7044d33827e 0x358e1aa83e49a77) (w 0x359632985651d5d 0x3b3a6bdc6cf1c75 0x326c7c140f781ee 0x1c4c3b987bb1346))) (q (q (w 0x16946168c6c9347 0xeba636c1db0a4e 0x158c5334d7f9e4a 0xf847658dca9b27) (w 0x2bea6cdc6410c6e 0x24226d1c35b1b52 0xe8c1e949098ac6 0xc4433143a387aa)) (q (w 0x408a6e1c0311b53 0x101c2888dc78896 0x24ec6408e9c9b9f 0x167c51490230abe) (w 0xc4447282ab098e 0x227477888fb06e6 0x20f43f9893a9ba3 0x5ac0ee858f1142))))) (q (q (q (q (w 0x22746e784511ba2 0xc444728ef111f6 0xc4c7a047f386e6 0x373e0a982c305d2) (w 0x2c840b587f32181 0x37462b286c71142 0x2ff476b86771bd9 0x4304203842d2046)) (q (w 0x1594363864d0b3e 0x31426edc85f0976 0xd4c73a8c519466 0x77443f889d107a) (w 0x37444968ddb03b2 0x168a6e8c2ab10be 0x22141a24ddb885a 0x3a4c321867905ca))) (q (q (w 0x374c6ad86b30d72 0x119424b8eb1048a 0x1b1c25d864f1196 0x1aea6adc0310aca) (w 0x1d45ae8def8b9a 0xba46ad892d1c0b 0x1acc35586b69c53 0x408c5fe8ed70cee)) (q (w 0x15942cd842d0c9e 0x3962355c6c70976 0x1aac36385650976 0xc410a82e50372) (w 0xdb46e780030642 0xbf447d814b110a 0x1adc2e6885f052a 0x190423689a502d6)))) (q (q (q (w 0x12ac6f28e131e82 0x1b1c25d864f092e 0x36443f41b98aca 0x166c27485251c0a) (w 0x374c758892d0c32 0x159432786b30976 0x3d0214ac1b90d8e 0x374447d8321861e)) (q (w 0x12ec327885f1b86 0xa5614a84978d8e 0x6e414a8ecb0789 0x6e62b284bb07c2) (w 0x47c1a9807109c5 0xa5644e849711f6 0x11dc11d82231919 0x7fc1ca89ef16c6))) (q (q (w 0x1fa45ae870b0e1e 0x33fc20c89591e5a 0xa8424b807102a6 0x1b1c25d8a1f11ca) (w 0x168c0ed883d052a 0x14544969023085a 0x159436384bb0a42 0x143429b429589d2)) (q (w 0x10b625d864f1142 0xbf435b84050d71 0x1594363864f1e82 0x14dc6e78d5a880b) (w 0x10b420288fb092e 0x38a2271c565052a 0x144449680d91b9e 0x10b420288fb09c6))))))) (q (q (q (q (q (q (w 0x1594274829510fe 0x168a14ac6ab092e 0x6e4202c59f080e 0x12ec3638565052a) (w 0x364669889c8373 0x259447d835511f6 0x39457742958372 0x217c6e182ab085b)) (q (w 0x25943278355052a 0x23ec25d887f0372 0x32344828408852b 0x117422f88ab0f1e) (w 0x764216887e8813 0xd941cf442d8556 0x138e22d80f2892f 0xbde1aa82f71139))) (q (q (w 0x370c1558c811391 0xba4603885f098e 0xbdc4b286c70c9a 0x37c418788fb0c33) (w 0x23ea355c1b91276 0x37aa17bc30f05ee 0xd9448f4cd38c5e 0x388c44e88fb1902)) (q (w 0x259450e893b176e 0xdce1b9892d0d56 0x1aac4b282f71275 0x5cc2d242f786e6) (w 0x3a1248fc4c71562 0x1474811825902d6 0x11943f9891f0a22 0xbdc3278373098e)))) (q (q (q (w 0xc3c0ec829484b3 0x96449682f706e6 0x39424b429589d2 0x158c811852510fe) (w 0xa548608c470a72 0x23ec44e86ab12ca 0x96449682f7061e 0xa561b9831111ca)) (q (w 0x77473a8c511079 0xa544ed85a510fe 0x1aac4b28365098e 0xc3c47d82ab113a) (w 0x24b41b9831111ca 0x1144811429584b2 0x33c4216859f0abe 0xd9418888e5098e))) (q (q (w 0x25941b9830f11f6 0x24b417b889d0d56 0xbc2216c29504b2 0x30b408a887f215a) (w 0x165c6e382ab1d5a 0xa542168587080e 0xbdc3278259125a 0xc4447d88e506ca)) (q (w 0x259444e8373061e 0x15dc41b84c70d56 0x8845ef889c84b3 0x259412c885f00ea) (w 0x6e630c893b0372 0x14001814d1649 0x3dc444e414d9c2a 0x412c7a889890e12))))) (q (q (q (q (w 0x116c12c885f00ea 0x130449684bb1276 0x3d444d58d4a852b 0x18c45a142f788b6) (w 0x80446787bd0f4e 0x25f4600437381be 0x20dc50f442d93de 0x23ec2bb83730062)) (q (w 0xa5412c885f0372 0x2cec818449792a2 0x123449d8393158e 0x35c43f85211562) (w 0x20dc50f88e50b52 0x23ec12c885f0aee 0x24b44a882950372 0x23922c3c0c7092e))) (q (q (w 0x217c03a8a1f135a 0x23ec14a895104b2 0x16922c3c5870372 0x21fc0ed84570a42) (w 0x23941508f13107a 0x1d441b8a1f0b0e 0x24b44a8825910be 0x6e447d8295092e)) (q (w 0x1b4c1d141b98aee 0x6e62e681b884b3 0xa563ae87731ae5 0x2c2224bc6ad144d) (w 0x161e38487130f9e 0x1de22cbc1b912c1 0x1e9a30cc10101e2 0x410a355c937148a)))) (q (q (q (w 0x17344a846d39b4a 0xf0409a88268fe7 0x209e15087028783 0x251c5d38bbd0dd5) (w 0x7dc61d46eb8b2e 0x3f45928aa9022a 0x13247dc84fb10fe 0x123c2e68a1f12a2)) (q (w 0x19442cb894708e2 0x1bac47d8031061a 0x13ac2c846eb92c2 0x27a47dc87ab0c06) (w 0x17344a885a912d2 0x150c4b0845b1232 0x2ccc41bc597128e 0x3722375c9610dd6))) (q (q (w 0x13dc4c48a5312d6 0x3f4c7dc87d109d6 0x1bac2e6883712a2 0x165c4a3845b1232) (w 0x27bc27146eb92c2 0x5bc0bc8b24906f 0x239609e901a919f 0x2d04192824304a9)) (q (w 0x11a415d86e31446 0x26ec3248c1c864b 0x239647288fa8dc7 0x244444e84e91329) (w 0x63c70786e311ca 0x6e426289470312 0x2584375892d1196 0x1e403b87789223)))))) (q (q (q (q (q (w 0x50c09f8778923f 0xd4c75982f49357 0x239444e81150442 0x27a61888960935b) (w 0x289e233851113a9 0x1b8c4d589111275 0x24460828189031e 0x24422cbc597128d)) (q (w 0x6f4192491193d2 0x3a52192cc9f1446 0x24ec5128465037a 0xc9448f81e316f2) (w 0x232c1a983790ed2 0x227448885970aee 0x78e08289e90316 0x36d445d8df31275))) (q (q (w 0x2c94461891f0cae 0x62c5a08061064a 0x78c47d9005056e 0x165c08281531196) (w 0x90c71341e39222 0x12240de863b179a 0x322477e8d750ea2 0x239415b813d0282)) (q (w 0x78c0b5810511f6 0x136c73243259222 0x395c0de882d1b3e 0x28945a884650286) (w 0x5ac2cb8577020a 0x26b2472c91103c6 0x78c4b088e518b6 0x3cda0f1c32505d2)))) (q (q (q (w 0xc9608289bb005a 0x78e0f184c512c1 0xadc08080f12149 0x117422f8f9c8203) (w 0x29aa472c47d08ee 0xe6c1044911856e 0x1e3c3948c430732 0x1ca601687788413)) (q (w 0x12f409f846d18b1 0x14e46f78a00935b 0x21fc7b388bb09f6 0x31c07e861900ee) (w 0x6e44a38189031a 0x24ec4b084bf0622 0x27a60f1892d0dd6 0x1e0c55685490411))) (q (q (w 0x1db44fa84eb09ee 0xa845e483531432 0x63c41e88bb00c2 0x227447d86191bf6) (w 0x27a40a281431356 0x6e418884bf128e 0xb0c48c895912c2 0x78c49686eb1276)) (q (w 0x11b43948f368413 0x1c02275c4ad1ece 0x6e44a388bb1bde 0x5c4275853900c2) (w 0x193c25f820902d2 0x24b4375893b0622 0x34ec48f417183c6 0x1bac49d816902e2))))) (q (q (q (q (w 0x258410481e3125a 0x1b146da857e82e3 0x254472189ef0f8a 0x13ec2e681b9128e) (w 0x3f443f81b9128e 0x12fc188818b018e 0x24b4375893b1e7a 0xa846bc44eb83c6)) (q (w 0x36d474444f7907a 0x6e44a386c51666 0x75c43f835309f6 0x51444e88fb09ee) (w 0x8240b884eb022a 0x258479e81b9128e 0x78c49686eb1276 0x78e2968d9082e3))) (q (q (w 0x14142798c8d0b21 0x5845ae870b0a0e 0x338c1de83b70406 0x240c03a819501b2) (w 0x8842d48399126a 0x8ec7e083d68413 0xf5c1e68a4087af 0x172457e86010bc6)) (q (w 0x294c3c287d71952 0x1e9c3ce87a30e5e 0x8842d483991c86 0x1ad41548d4e879b) (w 0xf32275ccd505c6 0x31c07e887309f6 0x3e34772893a879b 0x10ac22a8dbd09b6)))) (q (q (q (w 0x1acc3aa8b110c4e 0x335417184eb0d6a 0x23640fb83cd05ce 0x2bf47e985b70bc6) (w 0x8842d488b50fae 0x20c4429893109ef 0x189c03980750b1a 0xe6457e85e307ae)) (q (w 0xa2c110878516c6 0x2ca435a86b312fa 0xb9c66a87550eb2 0x338c43981f709d6) (w 0x88445a80750412 0x13dc418458d8732 0x13de1cc87852196 0x23640fb83cd09d5))) (q (q (w 0x16a41108fd31dea 0x16522c8c4f70eb2 0x1fbc36b873708be 0x8dc037827d0c16) (w 0xf3427581f70472 0x172438383bd11b2 0x1cbc5298ca919d6 0x32b42c887db0fa2)) (q (w 0x24c427b87590f46 0x88449a8903098e 0x16a4362869d1426 0x9f62e689330732) (w 0x11f407983f90811 0x294c3c38a4d19fa 0xe642d487d10fb2 0x3cc2018c8c879b))))))))) (q (q (q (q (q (q (q (q (w 0xf5a275c39908fa 0x1e9c3d1872f0f0a 0xf3457e85e309d6 0xedc2c68203018e) (w 0x65446c8ce3077a 0x9f44298a1100ea 0x88449a89030732 0x24cc362869d1426)) (q (w 0x13ac57e427d8b9a 0xb9c4f7897d018e 0xef46548b290fbe 0x654300860f10e6) (w 0x22d4110827d0412 0x80c0fb8399126a 0x173c330820111b2 0x141c5ae42098b5a))) (q (q (w 0xdac426878a84fb 0x21cc594810701ea 0x2964063893b04fa 0x8244778aa90ea6) (w 0x23640fb8399116a 0x16b42e786610402 0x403463540f580ea 0x203c0ae80b70e96)) (q (w 0x1e7452687130ff2 0x240c2758c8d0f4e 0x2de33385a9126a 0x180c1db8ea513a5) (w 0x2bf417580b6820f 0x1d449a8903079a 0x2de1cc81070b52 0x18bc20d8d270b65)))) (q (q (q (w 0x3cc43d8cfd1626 0x27bc4be8b630f0a 0x1c2c387850509e6 0xe64481816116ba) (w 0x1d41cc827d00ea 0x2dc07a893c820f 0x106c2d48d771132 0xe6458983bd19fa)) (q (w 0x96c37b8082816f 0xf7c3978d870fd2 0x11f43a180270a06 0x1f641e68a4d0406) (w 0x2c4c20d80b70fb6 0x6ac03a839919fa 0x1d45a38903126a 0xcec3668c9c804f))) (q (q (w 0x16b4013893b0a4e 0x13241b988d90996 0x21ca013c47102a6 0x3232041c027020e) (w 0x18bc2b6841b1132 0x1e140798cfd1626 0x1c3c28289ef12fa 0xe640b08b5d0e16)) (q (w 0xd9c44840b780ea 0x18bc07987a70eba 0x178c1cc85b30c62 0x2dc439833b0d36) (w 0x3d61b988d9126a 0x106c1fc845d0e75 0x33f4589847d01e6 0x3d43ec8787149a))))) (q (q (q (q (w 0x23bc05b88730a4e 0x24ec3668083061a 0x15dc1cc89351206 0x132c264837311b2) (w 0x1e5a041c47102a6 0x1d0c20d80f58a06 0x3cb467e8b1308fa 0x1f643898787149a)) (q (w 0x1122083c3990fb6 0x32843cc901f169a 0x106c80687370e82 0x140c1cc8cfd1626) (w 0x1dcc4b388908413 0x3bd412f82090f12 0x1d0c31785b31132 0x41c1cc847d01e6))) (q (q (w 0x41e48189350aee 0x9a07ac4f101e9 0x141c4778873061a 0xe644d9847d020e) (w 0x13241b988d90996 0x9e041847102a6 0xc3415b86510299 0x17e45f040838b5a)) (q (w 0x112469841079b72 0xf741ed84f108ba 0xa840af811f016a 0x1e6c06c87130732) (w 0x3343a5871520ae 0xc7c1bb807501ba 0x407c083866b0562 0xdcc46c80ed126a)))) (q (q (q (w 0x1cbc43d87730b5a 0x326c06e80cd00ea 0x20c49c40b59206 0x23640a980b511de) (w 0x23ba05ac0c706e6 0x2d449c808316da 0xdcc46c8153018e 0x1c4c03a81610e26)) (q (w 0x2d63898b0a8107 0x31c06c826f10e5 0x24c4041893b016a 0x16b41b988d901da) (w 0x3c547a680c28107 0x149c3678b35209e 0x21cc076833b1262 0x31c06f80d911b2))) (q (q (w 0x111439d40b58b5a 0x33f4589845d0836 0x1c3c4f7878501e6 0xe640b08b5d0e16) (w 0x24d4481857700ea 0x41e49d81ab016a 0x41c41881db2101 0x24ec05a80270a4e)) (q (w 0x24e43668a1e820f 0x41c43980b711de 0x2d401380ed1262 0x23642d689351276) (w 0x1244d0402786e6 0x3d444c86e10542 0xfe4317845f07be 0x3cc23e87430836)))))) (q (q (q (q (q (w 0x1e9c3ed8cfd1626 0x24d448180830f12 0x16b407680270732 0x308205ac37311b2) (w 0x106c2d483bd05d6 0x1f6c67e8b130e86 0x2d404187890f4e 0xe6449a8903004e)) (q (w 0xe640398ab8804f 0x25ba041c933088e 0x3a5c06380b580ea 0x12dc29c8c25020f) (w 0x277447388e31142 0x45446b846504a2 0x18c02687ba829b 0x13606e9057126e))) (q (q (w 0x13423b86ab16d1 0x36e41be827f0506 0x116c1ef87411436 0x1652026c53b0a82) (w 0x235c46c845b20f2 0x13644b5878e80c7 0x1f143e181971312 0x3e641be857f06ae)) (q (w 0x1d2c39e8db90e2a 0x1c4c6c287bb1936 0x18c46988df0ee6 0x11dc06e80cd01b2) (w 0x235c3758d1308b6 0xf7a0cbc8d90612 0x2d642a0853b1fce 0x237c0cb87b30f9e)))) (q (q (q (w 0x374066806311a6 0x116c18486eb08ee 0x2d620cbc8d711b2 0x1c4c3e587bb211e) (w 0x3740cb8811101e 0x234c46f8477019a 0x236418486eb08b6 0x56a0cbc06311ae)) (q (w 0x14ec24883df20ae 0x2d64689804d0a82 0x1f144078d850f76 0x27bc52687730e26) (w 0x1bac03181970f4e 0x234c46f88d70612 0x3f6c0b0404d91b2 0x179c595406382b6))) (q (q (w 0x2de44434197853a 0x9462a18c348413 0x1cdc4828d7d07a9 0x96e30587ef0fe2) (w 0x132137c6650d05 0x403a026c47109f2 0x277446b427d954e 0x3fc426a427f89f2)) (q (w 0xb9e1da8d708507 0x3552129c54304a5 0x2e2c17843098562 0x40c218fc98f1312) (w 0xa947eb43678726 0x212403a842286d7 0x237414183b9017e 0x1d401888d30b9a))))) (q (q (q (q (w 0x27fa05fc0bf1092 0x2fc46c86d10976 0xf362a58ac8817f 0xc21ebc65f1bd9) (w 0x9fe05f88db04fe 0x221c1e6c35b0799 0x236c13f8ae687b7 0x221c1eec353017e)) (q (w 0x266446d43f98a72 0x199c29c827f017e 0xc2211c03111ce 0x112605f88db0b32) (w 0x5342328b711d2d 0x1c4c424844911ae 0x236c612857f0f9e 0x9fc2118539017e))) (q (q (w 0x192424b82c4829b 0x5340a2830f095e 0x193c1fc88d10846 0x295c1ee88d0829b) (w 0x235a1eec8870a72 0xf744248449020e 0x9fc05f88db184a 0x41e0a684a50a72)) (q (w 0x9fc05f83db11b5 0xc408388e70cce 0x23446bc8886820f 0x221a0a6c115028a) (w 0x2afc46b83db8bb2 0x41c01888d311be 0x1f4a1eec0bf11b6 0x1f8c58182351156)))) (q (q (q (w 0x1d644f789ed0f0a 0x8841a982f50eaa 0x5344688017110e 0x237c08a81450122) (w 0x8c46b85a904fe 0x29e46078c18802f 0x1e745298ce711a2 0x192422c83b31606)) (q (w 0x2c5400b84ad0956 0xf74424802311ae 0x228c2e688dd0b52 0x5e083827f0c9e) (w 0x8e1f083eb0a61 0x29a47f48dbf19b9 0x1dcc4cb89891382 0x199c3e787c50f86))) (q (q (w 0x286c690881e8123 0x35b42c1410799ba 0x27647f4414d8a86 0x281c534427f853a) (w 0x256c083897307bb 0x13b4048814d0e82 0x267446988df182a 0x236c333827f0a86)) (q (w 0x942048c031017e 0x2c220a6ca69140e 0x9463b487710f96 0x121c74b85192039) (w 0x1d2c0358161018e 0x1eec1288d6f0e72 0x53408384190b0e 0x24422c846108c6))))))) (q (q (q (q (q (q (w 0x2674357886904fe 0x234c46f86670a86 0x5c02688d711b2 0x13601880bf11b6) (w 0x234c02680750505 0x136018801711b2 0xf2048c1fb1abd 0x5c4e3403d809a)) (q (w 0x2fc46d803109f2 0x1d7461f8886809b 0x23641108e370fce 0x283424a4107802e) (w 0x150c00d86af1782 0x3bc436288e70cce 0x237408388d114f2 0x234c46f80730b9a))) (q (q (w 0x18401e88490062 0x2fc46d801711b2 0x339a026c04d11ae 0x2724318863320d2) (w 0x53627c8fd4820f 0x2fc46d82090efd 0xf453c801711b2 0x61c5688e7c83f7)) (q (w 0x235c50687e50912 0x173446e8b151c6e 0x111c1c9882903ae 0xee40fd83d507a6) (w 0x5c46c80bf11b6 0xf453c8849009a 0x2ec446b420990d2 0x1dc2e68795162a)))) (q (q (q (w 0x111c1c9882900f2 0x7ec1dc83d507a6 0x2fc46d820902ee 0x2124026801711b2) (w 0x6c7e24177807a 0xc446988df0cce 0x2fc46d801711b2 0x19343628ef28037)) (q (w 0x212446b801b11ce 0x3ee200dc177007a 0x2364018801b09f2 0x237405f88db002e) (w 0x3054473401b8b9a 0x5c46c86630d8a 0x236c018801b0a02 0x150c60d4177817e))) (q (q (w 0x193440e88e70f96 0x2fc46d803100d2 0x5dc00d801711b2 0x8e43af868680d3) (w 0x1f9c3ef872f132e 0x173446e8b151c6e 0xee411083d507a6 0x14040348a7903f6)) (q (w 0x236401e804d0036 0xc405f88db002e 0xc427c8822802f 0x131446b80bf11b6) (w 0x6e00b84bf11b2 0x2a8201ec7c512ad 0xf2026c43f076a 0xedc598403d9a8a))))) (q (q (q (q (w 0x118456e4069887e 0x1f8c6e441778a76 0x2122104c7af03f7 0x2fc46d801b06c2) (w 0x234c46f83da8507 0x2fc46d801b1092 0xa0c46c84b711ae 0x5e4718031002e)) (q (w 0x1ce200dc5631e11 0x47482b40318536 0x1e3c482816102be 0x160a05fcccb07be) (w 0x2a8c05f4283887e 0x138205fccc912ae 0xfec33f40fb81f6 0x17221b0c4fd0af6))) (q (q (w 0x116431782f319d2 0x148454943db8c66 0x16621a805887f3 0x41621fdc567184d) (w 0x20413044238ace 0x2062f381fd053e 0x98607282ab13f1 0xa7e28985231b79)) (q (w 0x36f21ffc3ff1635 0x248221ac5610ace 0x12d40f94449804e 0xac41af86f283e7) (w 0x13ec496435f8cde 0x125e3678a5c892b 0x129631d830b1649 0x84094812f01d5)))) (q (q (q (w 0xaac4fb8aef1aaa 0xd4c578402186a6 0x1bc414a8ab481d7 0x132e2b58cce852b) (w 0x5be0b781690dc5 0x3bf2210c2b30841 0x25ca26cc2b70616 0x1bac496439d873a)) (q (w 0x13e423b44e19276 0x13de2a1841489d7 0x31fa298ce5717ad 0x10442d5456d8aca) (w 0x168c26d85a48823 0x163636e80168af7 0x8a61148099052d 0x21c22c8c17110bd))) (q (q (w 0x22ba2cac4f90a02 0x36c115459989fa 0x16ae0ce88908457 0x21422d9c19d1085) (w 0x3aa42bf45b786e2 0x18666dd88728bf3 0x197e36684bb198d 0x1a02330c0df0fd1)) (q (w 0x6e44a3466f8c5a 0x1b5e00089308d57 0x36ea346c6670d19 0x3d3c5dd46dd80ea) (w 0x1bde22985a48dc7 0x1c568658ce50f11 0x2d7438584e91599 0xb0c189472982c2)))))) (q (q (q (q (q (w 0x76407e8de68627 0x19be33782c88e6f 0x24cc5b383731241 0x80451988cc8e77) (w 0x1d0c2748eaa8e87 0x1e562838c908ebf 0xdfc14e829b17fd 0x3a1a3ccc5451ace)) (q (w 0x29343a687d709f2 0x75c0c4479b8e9e 0x1fa62968ab08fa7 0x2d123f7c37310ed) (w 0x27c408a8d2d07fa 0xdcc4a843fd80ea 0x3b607680168fe3 0x1ef63de862f12ed))) (q (q (w 0x24823fcc9ed13f9 0xd6c54648239302 0x1d3c6698ac69053 0x39452582cf0fae) (w 0x2182424c5070402 0x42ac2d2486986e6 0x3c84444457b8af6 0x228e1e68842910f)) (q (w 0xe643dec2010f79 0x146c2978d1a915f 0x1cc63988e509177 0x25ca466cb2301d9) (w 0xcfa468c379140e 0xa845c7433f8a4e 0x1dc1c748d380e2 0x121246bc18701f6)))) (q (q (q (w 0x34ba46cc465096e 0x1dc46c247318e62 0x236e3858711132e 0x2242184c34b0611) (w 0x22fa46ec667079a 0x13e44e148bf808e 0x228e33388a291bf 0xaac17888bf05dd)) (q (w 0x238e0028d08917f 0xbd236bc6d71245 0xba447482f10842 0x409b888e8843) (w 0x249473a887691cf 0x14c6298801692d7 0x25be86589ed0f01 0x5a4c0c4671691))) (q (q (w 0x2adc34049a19d1a 0x409b89249367 0x271e35f8a6c9387 0x1da24e4c8af1241) (w 0x2477c431f863e 0x2776124889293b3 0x33d408687511e6d 0x2de06c80b693d3)) (q (w 0x1bda224c4491265 0x114c54946f783b6 0x27d608f815e93e3 0x33045b68d490e31) (w 0x1d743898d6f14d2 0xd5417488e90ee6 0x27f64c7842093f3 0x27624ffc63314f9))))) (q (q (q (q (w 0x13bc72349d9801e 0x2ce41e54a018a76 0x343a1e5c06d1732 0x22ee45d8871172a) (w 0x1e3a1e5c0db0795 0x14e44504a07872e 0x1f5c40889b29423 0x26ce163874d0de2)) (q (w 0x29160af80cb1209 0x3e8a525c3551809 0x24140af4a578532 0x2ec0e4819a94bb) (w 0x7fc0f288eb08c6 0x1cf451787170862 0x262417488e90e72 0x263c179821b1f42))) (q (q (w 0x12c426b82ab024e 0x76429b40bb8556 0xfac1f0859b0b46 0x72629080f68337) (w 0x7960008beb0dd5 0x3492179c64f17f9 0x149437b443183b6 0x12c61b58dcc88c7)) (q (w 0x5a29bcd6b0909 0x3e9400b46f79e62 0x1cf664480168e2f 0x2e32475c5610b3d) (w 0x91400b4a2f89a6 0x42e0858016848b 0x125a535c6c71b51 0x3b4435a449788a2)))) (q (q (q (w 0xb0450a4a938c1e 0xd0250ac6710d6a 0x348c4b94aa18cd2 0x5da55bc35b0a96) (w 0x24145cc417789da 0x2afe2a08282920b 0x5a564c6c51de1 0x17fc00b40fd81fa)) (q (w 0xadc5a08c7e8bff 0x2382566c6c5061a 0x5a470c3eb0ad2 0x16f470a42bb8576) (w 0x192424689e91e6e 0xc3c6fa4af1890e 0x2c566fe87689613 0x19a633484ed1331))) (q (q (w 0x2bbe576862d15dd 0x5a58dc0d71a7d 0xc4400b4337866e 0xb7e16f80168623) (w 0x5a171c2e3002d 0xb8400b497192e2 0xc36186801685c3 0x5a082c105002d)) (q (w 0xb0c08742e585ca 0x3c60788016821f 0x5a07cc0f9002d 0x43400b42d985b2) (w 0xb6e16d8016821b 0x5a185c30b002d 0xb4c00b42b7856e 0xae615c801685a7)))))))) (q (q (q (q (q (q (w 0x5a198c331002d 0x82c00b43338666 0x83e10780168417 0x84218bc2c3062d) (w 0xb0c10b42118586 0xd0e1618342842f 0x5a16bc2d7002d 0xcec00b42dd85ba)) (q (w 0xce619c80168677 0x5a521ca43002d 0x1d4c00b4b1d963a 0x2b6e56d80168ea7) (w 0x5a591cb29002d 0x30f400b4aa99552 0x2cae5a880169653 0x5a598cb41002d))) (q (q (w 0x2aac00b4b39979a 0x2cee63480169557 0x5a5a0cc63002d 0x33bc00b4b43989a) (w 0x2d2664b8016968f 0x5a400c801002d 0x15cc00b44838906 0x127624e80168ae7)) (q (w 0x5a426c84d002d 0x67c00b4b519816 0x53e0a78016833f 0x5a5b6cc8b002d) (w 0x275400b4b719cfe 0x1396272801693ab 0x5a5c5cf3d002d 0xb0c7874b8f9e6a)))) (q (q (q (w 0x28965128016972b 0x5a5cccee1002d 0x34dc00b4ba79e9a 0x2ede78a80169763) (w 0x5a5decdfb002d 0xb0c08945bf8b7e 0x2f067c880168227 0x3e5a5e6cd43002d)) (q (w 0x3fec00b4beb8586 0x2996532801697fb 0x5a59acb35002d 0xb0c8174c019ffa) (w 0x2fbe5f78016980b 0x5a582c2c31609 0x28c400b4c0b9866 0x288651080169463))) (q (q (w 0x5a237c46f002d 0xb0c2dc4b3f967e 0xe1e1c380168b73 0x5a60cd053002d) (w 0x9cc00b4c1da09e 0x296652c801684e7 0x128a50fca1f002d 0x377400b44a38586)) (q (w 0x30961618eda9843 0x5a57cc2c315f1 0x22c400b424f849e 0x70616181c09163) (w 0x5a613ce95002d 0x385400b4c2d9c62 0x1a2634480169867 0x5a511ca23002d))))) (q (q (q (q (w 0x2c9400b40c18182 0x1a9616186a4964b 0x5a3d0c7a1002d 0x244400b4a27944e) (w 0x5c60b880169223 0x5a0f1c1e3002d 0x233c00b4c3b9e6e 0x4060808016919f)) (q (w 0x5a192c325002d 0x164400b44d989b2 0x30f671f80168b23 0x5a252c4a5002d) (w 0x1cdc00b416f82de 0x310e6d480168e6f 0x5a4f4c9e9002d 0x29ac00b4c4799da))) (q (q (w 0xb0e1618a1494d7 0x5a50acacd002d 0x12f4470401795e2 0x2bc60998e9e959b) (w 0x156a089c1131c1d 0x199c3518973084a 0x1a8e4d28488884b 0xae615c833105c9)) (q (w 0xcc625a84650a6d 0x200a29bc653164d 0x2f6a26dc4db080e 0x25c2593c5610a2a) (w 0x1b6c37149718616 0x1b8e3b4876d1312 0x150c3a0878f1b16 0x46a277c4ff09de)))) (q (q (q (w 0x1ce43dd874b19f2 0x29a4653834f12b6 0x9442c383791fe6 0x3372128c54309de) (w 0x27043e78cc31ee6 0x3fcc38487130b0e 0x32408d44ef94d2 0x1bb477781368237)) (q (w 0x25842bf84e9091e 0x13bc3e789631836 0x25543718bbb0e26 0x1aba277c11b122a) (w 0x265c33745878c56 0x21bc4b1466f9466 0x21be3338faa8dc7 0x270a45ec4f51179))) (q (q (w 0x2e2c49085cd1c6e 0x2a2460649c38d9e 0x193c81b892f139a 0x431c82f85e31242) (w 0x2eee49585cd124a 0x20bc5aa853903d5 0x206c1aa8ea114fa 0x1f8c49787730eba)) (q (w 0x310c4e1864d0fce 0x24ac26382211776 0x15a435949c38d9e 0x3c9a5ddc6530cee) (w 0x3d8a626c1330a8a 0x31466bd8e4b1d7a 0xb8a375c0010dd5 0x318e70984ab02d6)))))) (q (q (q (q (q (w 0x1292634c6d11715 0xb8a640c96d028a 0x15946ed4c898c7a 0x324606382e29917) (w 0x1f0651989ef0f81 0x1692336c1f90cd9 0x2df264bcc2b2172 0x1f141be82891992)) (q (w 0x25e2144c76b0f02 0x88457b497986aa 0x110c29f874095ef 0x310a29fc5850afe) (w 0xb8a5bec3111912 0x2b7c53e83110552 0x32761cc88489913 0x1b446108ef11242))) (q (q (w 0x316c43988b31276 0x131c0c7818b03b2 0xc445da88ee98b7 0x24ca62dcc5b061e) (w 0x24ca62dcc5b0b9a 0x30f449085cd115e 0xc62d80c70206 0x37c4644893c98b7)) (q (w 0xa8411d872b131e 0x20c4016802b00c2 0x23bc11080051cce 0x2ad2016cc5b13c2) (w 0x23bc28780618636 0x24cc016830f0622 0x2784477402d8b9a 0xc6e49c8933176a)))) (q (q (q (w 0x131c37b81050181 0x1b4462140c18622 0x189a55ac4c70c7a 0x11ec22587a70c6a) (w 0x11ee34984e9053e 0x1f6c41887731d41 0x178c3488afd1516 0x263c14c8f1a8c6b)) (q (w 0x18cc2258a7d0c4e 0x18d4349847b053e 0xe641108355033e 0x24cc31b849b0c02) (w 0x31ac3198de8833f 0x67c49d850714ee 0x31c36886630732 0x2ad439b8c3310e6))) (q (q (w 0x22d411080c11242 0x24f4499802d098e 0x23ba016c3111be2 0x24e418d802d1842) (w 0x18b476085c4805b 0x67e1aa80c187ca 0xb214fc2211ac5 0x24c2016c9390b9a)) (q (w 0x3a4a18dc02d11ba 0x34ba1f2cb7d0c76 0x1f5c6bb447b88d2 0x171611083a08937) (w 0xb449886358a96 0x5b40ce8b3a8c77 0xb44988f9f02ea 0x23bc328830f0d3a))))) (q (q (q (q (w 0x24ca31dc9390c76 0x23bc2e683530ba2 0x24ec35f8dc3058a 0xcec29947379272) (w 0x2a2168c2d1139a 0x20c461982e30066 0x1e1c17790cb0552 0x2bf43ed87d90eba)) (q (w 0xa4c16885e30c3e 0x365c3078b750516 0x174459f88d50b1a 0x22d4477822106a6) (w 0xe6435f86711262 0x20c2299c5cd1266 0x21cc3c381d72196 0x27247e980e50fb2))) (q (q (w 0x24cc1cc853314b2 0x6040ba817f0b9a 0x22d439b8f7b1ef2 0x284c016893102a6) (w 0x24e449d863b127a 0x1dac6b3828882ff 0x13e41cc81971dca 0x17344908933007a)) (q (w 0x8841a98b9d0dee 0xb44988903126a 0x230a144c9390d8a 0xadc0ba816d1662) (w 0x5b6187864d1886 0xfb43e2853f1b71 0x143c75583d90f36 0x13e41cc806902da)))) (w 0x3bc42e689211266 0x24d4362828911de 0x24c449c8903116a 0xb6c17f005a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,8117540287062052339764),(12,8412679162500887019671),(13,8302003220901925413017),(14,1589821251701121029),(15,84634842762101855451463685),(16,3099300731501848789016),(17,1135030266232471759),(19,963825851366547481),(20,515044718533180521813973803150),(22,123709420675158),(24,1783483730447704108),(27,1121514519010779269),(28,66498963746517840032841861),(30,563005485268770893),(32,1873545279245156359),(33,139647641436169),(34,10551960982613777399815),(38,436900846740561928),(44,1630351),(47,74356280566225577106915463),(48,55529028624420),(49,15090697708023262158868),(52,53332488609860),(64,15385147562955544698897),(65,68916667361397157808218129),(67,71334740884036637108084869),(72,3019964421),(73,548888),(80,119997989111270446650196038),(90,436900847075663892),(91,3911164653921724768281),(92,462799306878925532512718438117670727499780),(93,1022631563648936022196663787545),(94,9187478468785342161058),(95,871594416375427377095166386201),(96,572017629976780838),(97,564567156877839405092045103261),(98,968374535534575763),(104,136351656370258),(113,1335449),(116,15717068780756244143063044),(117,30240126787604),(118,1026874047126208537),(120,84122639949876),(121,1531279404348096532),(122,2535563672762438451610998977085456),(123,990910679572783251),(124,117107988783156),(125,65287897924442826694860933),(126,86321931657268),(128,609126650177158989979445272628),(130,117108257234996),(131,47833453879318),(133,117108525670452),(134,117107988668468),(135,5756068780064155664437),(136,1022421581367271574),(137,534854176828846334940351094837),(140,15090697706923750776857),(141,423386195674996755),(146,139649050722388),(152,14648255077280829923332),(155,139103523479639),(156,421964425521710937570674693505602948218884),(157,212945636025492529259076435972),(166,12544348973408069525572),(167,77078356174455570743705652),(170,163284255277109),(172,1076479072627450006),(182,9408803336433083007007),(183,64382088985431893978685492),(184,138548733771828),(187,563003285842878534),(190,3691241489),(191,7895931627208656470047),(200,34086538346513),(202,454902049835106329),(203,68726255484973),(204,13209264926540284968967),(205,5192920848324896140774745310879897),(206,69825498357791),(207,69826370789414),(212,69827377725471),(218,467994533489602041545992814728),(220,138555177050236),(223,9408979002109734609058),(224,623988277066311086771828523061),(225,65289853400915678606860438),(227,4612077878327770341405),(228,1013428677709635731),(232,1144037465621504206),(241,9335020892328060756020),(242,1531271707766267924),(243,972894631593811989),(244,1153060607593250989),(245,9445746397715736240273),(246,1139534415213011092),(247,1135024216435089460),(248,2576128490155799620174094440710188),(249,9445746396066402181280),(250,139103590449315),(253,1052287118282538769173042528322),(259,51513832081297230930176931854115045382),(260,849264951839736404089586155586),(261,125905692565556),(263,125905155432500),(264,94569074032693),(265,4501446954581060010003),(266,125355869642884),(267,125355399610421),(271,30239925411847),(276,71938096854073946101915783),(277,2150158270771006118239077379776518),(278,11678310534),(279,12215181446),(288,9408947493957323702462),(289,138551150108828),(290,1013428127953821748),(291,1860056472475123774),(292,69824827285535),(295,7859159753297231028276),(296,314468810091793610395690967065),(297,4686035998007800291353),(298,102266259734690),(300,6652877963395630028434681800736772),(301,446471402992814812986318586281018823745554),(302,14020966716627682312237),(304,3136225745947647672349),(305,1031448572636569773),(307,1139548160517742812),(308,5111783781967674704429161278636185),(311,208924054626396),(313,9445872497402972487732),(316,13208323652227932004396),(318,693278461670276506360238825497),(319,68727664844845),(321,193520556818511),(322,1612451401097994293),(323,126941269622481847775969294),(328,454902048962773000),(330,238048428613685),(335,69827176546359),(346,9408978992213727133853),(347,12282388532),(348,842263300809064500),(349,12013690932),(352,9445872507300859060397),(353,5192928284428498133151328490455093),(354,1153058408301519001),(360,5172640921855394503668031374852148),(361,101716839276596),(362,53332153065494),(363,103916265316404),(364,103916265185332),(365,101715899752500),(366,103914923008052),(367,846777896962129972),(368,846777896961998900),(369,828760198978109492),(370,846774597487591476),(371,1477234009930588168),(373,1603350193599430733),(374,247718872306884616),(377,9187491979034535583942),(379,391859900382388246),(380,2924897),(381,7181353014),(383,855785096552431766),(387,3579082707856200441864),(388,3959873558),(389,101717107744820),(390,136901614297140),(392,136901614051380),(393,101717040627765),(395,136351858229301),(397,7895895584118053503062),(398,139653010940109),(399,11843201546976181542934),(400,9408960997608574607513),(401,136345952116761),(402,65289853400911828973822004),(403,68916815471344631917691028),(404,69825297309758),(405,1108009767241474203),(406,1720444885033271327),(408,69219305198682468769243342),(409,139100906020916),(411,103915459944500),(412,139100905906228),(413,139100905775156),(414,819724957679796277),(415,77380587521266241588404369),(416,4612235513113439019090),(417,138551149953077),(419,1720444885033271351),(424,1335320),(431,1878070867561734170),(432,114860939934234693262360653),(433,4686022494356683284527),(435,180333128114201),(436,1148522920622260386),(437,102266460979345),(439,17047216310),(440,1121512867729973332),(441,55531041890329),(448,80273342496835),(451,5192923327529778987907505672716340),(453,887298196832829572),(454,896305396087570564),(455,950348591616016516),(456,1868003),(462,314474552637028750722156970008),(463,572008833883742228),(464,69825297047590),(465,99143871148965503038455812),(467,262463237929012188375112933380),(470,116561924366468),(471,125358017388676),(472,125358554259588),(477,51682885181447),(480,3615953696698321387527),(481,8191327264457945718919),(482,13826056326),(483,14362927238),(485,454892702778204165),(486,572024229395660831),(491,631424987086856410796809199750),(492,55529901039664),(493,886458768956150412174258790438),(494,25703735343),(495,15053020595190753755202),(497,923326993851793540),(498,633900564860050178454764814388),(499,210563859497047),(500,932334193106534532),(502,169328750534692),(503,986377388634980484),(504,423386195809214472),(505,119860593524899),(508,68010268680586249578455185),(509,9445881507353825239200),(510,74356907868128911886516249),(511,1711436586065436741),(514,9445746397715736666272),(516,487338849928789141157854662042117690564612),(520,1135037413527888044),(522,4612122919274128515092),(528,93695662009130803884376068),(529,9445881507354093674656),(530,519972560685190730473846523740230540312606),(534,1878056575655247892),(535,7637744768020833730696),(536,9187491979584290922641),(538,9408852910117939150934),(539,454892701972897814),(548,1026938377012428825),(561,9445746394416463192209),(567,77078171616918100075774004),(572,6896781913686355277600016927465492),(573,8412688192238989238404),(576,1445725305213214751),(577,1139547608680996916),(586,9298113844446847803421),(587,1139534415682797773),(589,233652999454756),(590,77078208505924642261098548),(591,195719848542213),(593,64986514884633278894481433),(594,7785350241959946649652),(595,9076811516241478590662),(597,999917878962077846),(600,62871005538427247334113413),(613,1148554259388358860),(616,2302014),(617,208915598663771),(618,311998672558412938778761150472),(619,169328347856941),(620,959367336950964276),(621,1117015317967151310),(622,140204712845519),(623,9445746396066468855963),(624,138552828133500),(625,1531279404482338836),(626,968358592548855860),(627,9408852908469007302810),(629,12544348973407935283220),(631,119995037618713352267341849),(635,4686035998007800537108),(645,2150173130585465956269840052797468),(646,9076811514592278274198),(647,1026938368556441637),(664,534855084593248318369779728436),(666,17614238573113873849913672600012554271),(667,9408839394920943370390),(678,139104932765783),(685,2150173131189928875084353894891550),(686,2555846082063747991168796903096350),(694,77380661308241984993198242),(695,628945479308345479789888979086),(697,1026939476591665204),(701,5192853996842175082208334248607768),(707,563003286044172317),(708,1531279404817883187),(710,77380587633839737316589620),(712,138546787024920),(713,12986944727638283509791),(714,954848891298914397),(715,16912449632),(716,314474553005963631645182869548),(725,963840145755914293),(727,130307430326404),(729,684616968858673176),(731,1121512867729408024),(732,42540427923880029064611982449898078261),(733,1139547610023633080),(735,1153060607123234868),(737,196819964149847),(738,8523595831),(739,1261090910469521416),(744,55529498402869),(748,37782843009596685663068185),(749,1396149973305188390),(750,1720444884831969359),(751,227054990278678),(752,169331569106994),(756,32947139744644019507281964),(757,153948271599641),(764,4612122919274463797284),(765,58830650654773),(767,1121500773102043188),(772,4685896376522069377071),(773,1648386740299874350),(777,139654017433774),(780,64683287120872365655007240),(782,1022615853111144956078341013526),(794,69825498374175),(813,9445746397716004708497),(814,1878056575655387161),(815,1139547610023682263),(816,382835107800752145),(820,68725987065947),(822,1333125416642519048),(823,1878069771338424340),(829,1144052860663316666),(836,9482766002593492795444),(837,68725181423645),(838,69827377856543),(849,633902377916765230322813534356),(850,702645114753835061),(853,138555176222816),(855,563017030140936221),(860,1153061708313116862),(861,1135032458745126981),(862,74961592143371466979074180),(865,1148557008301678808),(873,51509734987504993588304749965982449668),(874,1878069770868973653),(875,1139533865390080096),(876,572017632124321840),(877,3449113),(878,29139474292761),(879,1823994134176776196),(880,1842008532686258180),(881,1144050651102617620),(882,1878069770264682516),(883,563000536660877332),(884,2576175536713327825017577018925087),(885,8322211925),(886,139104865665236),(887,15237560078127449128986),(888,3547445),(889,15385134030717125541914),(890,1116922946707988488),(891,1153058408099946548),(893,3481873),(894,14352044320389790793794),(895,980554901272097694702830632989),(896,436900846270709768),(897,34088081997832),(898,2629943),(899,238051045859381),(902,2629913),(904,3514649),(905,3547417),(906,53330877743121),(907,65289853418943271457202228),(908,262463237744553761983627837444),(909,3416349),(910,572025878327517215),(911,3514653),(912,1121514519009992725),(913,3383583),(914,4686022481711024300057),(915,3547423),(916,5192923313017946177983409226416136),(919,3547433),(920,68916741670855888661094548),(922,238047488950280),(924,1783483730447679532),(925,76472970769809785546784821),(926,846777896961876020),(927,1842030525603495980),(928,14942340130748496445506),(929,15385575468153338372149),(930,6896281736338326593711902633959430),(932,11401231821130778976294),(933,1787965337157812228),(936,990910679572848773),(937,1121499673590530100),(939,38387896201690914952200230),(942,3547447),(943,15385557452099655868469),(944,534855082711522775972787028022),(945,80273342496875),(946,1116962534965649500),(947,1026900988382969956),(953,3547457),(954,954843394345042004),(956,1134987379439861884),(957,1143994578694602878),(961,3449161),(962,3481929),(963,3514697),(965,963850593599782998),(966,819735405523927094),(967,14610298737421724516418),(968,684627416702812184),(969,1008886589873487968),(970,4612068861781056102408),(971,262472305868950137102397882384),(972,871606506334640337183002083359),(973,11400650843037771669540),(975,13135108724347986542645),(976,8449568153646620778548),(978,228700096462856),(980,9076874545743393079471),(982,1148538315932352583),(984,1535765960001511462),(986,1153060607526371541),(987,609133602681357536392912240786),(988,8191327264457878585478),(989,153937466564615),(990,454910296172437524),(991,968391030155190406),(992,1878051627853062164),(996,572025878461530160),(997,3514721),(998,6247244621162274576897000062631940),(1001,65288783368158364753363089),(1002,3449189),(1003,3481957),(1006,2941225),(1008,3449191),(1009,3481959),(1012,9335174015816043831444),(1013,20771337599837721755763337266649415684),(1015,8412417905886226513945),(1016,9298185902040080097305),(1017,138555176222820),(1019,13135468944696331903012),(1020,30528956037008634526957604),(1021,229254952943669),(1022,762603103169222970812622077958),(1023,1148557007630540963),(1024,8412544057809459814452),(1025,136354073264332),(1027,3407934),(1028,7268841412844082880644),(1033,3579082725447514112020),(1034,1116993323170717828),(1041,9187505487084369928276),(1043,34087410737160),(1044,69821404536849),(1046,1135030266232430748),(1051,1878056575789867028),(1052,188025011920983),(1058,572025879535558743),(1059,180325276311620),(1060,4612140928723560341533),(1062,1121500773101920308),(1063,1121514519011033236),(1069,222122824515642),(1074,1585336894333091871),(1075,1139532212699037724),(1076,9371630605863823777845),(1079,7748194943146652653865704089813023),(1085,162734499274760),(1089,9408852905718818726041),(1090,12819284141),(1091,819724959559114806),(1094,80273342496798),(1100,1603336999258464261),(1104,1121518367436087446),(1105,5608382224286366793752),(1106,631423775873361286408464285858),(1108,1585447395251560456),(1109,1612468993082908740),(1110,1612482187222589519),(1111,55531041890324),(1112,75264044945690457300566068),(1113,1139547610023387289),(1115,140204712960188),(1117,626464460852283402320127369241),(1118,1416267479735343653366147573712757497094455325),(1119,6287759928510736227634059071914005),(1120,14647097636781151133702),(1121,77075810226508334890238102),(1122,76776087826062118911385763),(1124,1130524467044843668),(1126,8412278300897062854681),(1127,74356944621990631208722484),(1128,69827377741886),(1129,1677901841),(1130,77380661434359819607163062),(1131,35893435875760034625076810092987433105),(1132,1121517267924459716),(1133,154489773064237),(1135,4686035998007800537143),(1136,1148553159608303831),(1137,100065759912069),(1138,102762605791365006471888902),(1139,139103522447390),(1140,1491011),(1141,77380661308244736188547232),(1147,968375087236694163),(1152,1144039658134085701),(1154,119996218070699937080950789),(1156,9445746396616225120463),(1158,1148541614803321039),(1159,7932955736241568268441),(1160,7932928714642998607924),(1161,954832946501156917),(1163,136349240836228),(1165,16710983780),(1167,9297848144166682435708),(1172,14647012049144898576388),(1179,15089828501747556081668),(1185,208915598770235),(1190,1477236209624916038),(1195,193520556744781),(1197,1819524075560099884),(1199,314468810091802611547632033836),(1203,21475287071),(1204,188022797295698),(1205,93095700780472947628744754),(1206,8191327264458147291289),(1207,30528956027997585840308241),(1208,9076653868809882615860),(1209,1720444885033271358),(1210,14093884498192558907423),(1211,30528513261094473681895444),(1212,29059178551),(1213,1720444882952806462),(1214,3416421),(1215,3468379737509561810952),(1216,986407079945412756),(1217,216192575000985608),(1218,1387155418165714969),(1219,9408812373322977894598),(1220,3383639),(1221,2810185),(1222,423386198292217864),(1223,3383607),(1224,1896029188494884872),(1225,382836208453279769),(1226,436899747228737567),(1227,3416445),(1228,563017030140936284),(1229,1612476688926122063),(1230,4612235513113774637133),(1231,55011880739633654970171446),(1232,9187325323304106098740),(1233,130870131074887135841935385),(1234,1153061708313116883),(1235,238710573137821704),(1236,66498963579883003948712076),(1237,9298127371192272715900),(1238,1148541614467260563),(1239,1860056471401062422),(1240,3911115114326897762322),(1241,4612172462716038299684),(1242,1130524467246309524),(1243,77380587570808037050065044),(1244,11437373172956055117855),(1245,7969952822022145908869),(1246,436900846270357524),(1247,9408839395470833500310),(1248,3383679),(1249,9335065927771692367927),(1250,9445881521099733065791),(1251,77078356174465468966076578),(1253,391842306585731094),(1254,1148557009912430812),(1255,8449599695888791535749),(1256,1153060609405583580),(1257,196819964174406),(1258,8302025742199402209332),(1259,1544773159256252454),(1260,981900731069595794),(1261,77380439947315850935247001),(1262,1008876141962518583),(1263,1148557009912299708),(1264,136904298651801),(1265,110629920931002779878080558),(1266,210562987049040),(1267,4612235508163019161636),(1268,8117540287062052216884),(1269,572003885611655197),(1270,1878056576125411364),(1271,3416405),(1272,68010268698602297154052241),(1273,2892097),(1274,1261038134314082312),(1275,34088417640484),(1276,130870905923706623824855065),(1277,140204712829133),(1278,124825501864207505133060100),(1279,1396185709043703846),(1280,436899197472710678),(1281,623997043697243934864904462492),(1282,1720444884831944759),(1283,119687567306504960343580738),(1284,1148557008301686972),(1285,209464347869254),(1286,689132662241525788),(1287,1860020734655873062),(1288,1121514519010656351),(1290,77078208478881050707263540),(1291,1153060608666992819),(1292,6510313489),(1293,262470492037476332793191841836),(1294,1153058408905760952),(1295,1153058408301518900),(1296,1139511871331786804),(1297,959370087072161844),(1298,990910129816936500),(1299,1013430326977044532),(1300,9445746396616225054880),(1301,1139547059999326365),(1302,55528894177300),(1303,940931148534572090232270340162),(1304,1148557009844887604),(1305,3416373),(1306,1153060607593390268),(1307,1153060606586618013),(1308,238718269719232532),(1309,1013427027301343385),(1310,9445872500154973249752),(1311,2150158270771006118226982751887364),(1312,3579082728199984545812),(1313,9334881264244320534580),(1314,119996218070699937080983573),(1315,572024230267830320),(1316,29140413972516),(1317,69822679785494),(1318,3514709),(1319,9297843613625530097688),(1320,725163659088871452),(1321,3383655),(1322,2941285),(1323,1333162803259154440),(1324,77078356174431381487894580),(1325,9335052421375286984858),(1326,14647975838706609340434),(1327,1148519070989205558),(1328,1878047778421514260),(1329,1139548160047980764),(1330,1139548159778988084),(1331,9187491980684071469263),(1332,21475876911),(1333,77078208586990535132258356),(1334,77380661434359819607441570),(1335,454900949316943892),(1336,6715317451105015078933),(1337,572025878663118940),(1338,117657408553009),(1339,4686035995256873697318),(1340,1121498015665127448),(1341,9187433413538822406168),(1342,1396185707164614694),(1343,3375166),(1344,30240126844959),(1345,69822679760934),(1346,69827377725502),(1347,163281033789460),(1348,1148557009711014095),(1349,9445746396616224612497),(1350,4161044497),(1351,137455463973027),(1352,684600476050317336),(1353,77380661420849021664755887),(1354,3449175),(1355,454892702778204180),(1356,1724930340168548422),(1357,175930383663135),(1358,119688342092277903713206338),(1359,436899746759098376),(1360,4612140932573394804818),(1361,193520556695583),(1362,10201726985),(1363,14647975849154721341465),(1364,1121496923536261172),(1365,1139514621251829812),(1366,3449129),(1367,9408979023552426246306),(1368,1121517267924459668),(1369,563017030140919888),(1371,69827377766431),(1372,436899746759081992),(1373,12618144956902162448454),(1374,187472101801992),(1375,193520556761167),(1376,1396149973036736550),(1377,1139514621251829917),(1378,13825794191),(1379,1603336999258325045),(1380,1148554808472821913),(1381,8117526774611486359576),(1382,9408947486809961193625),(1383,9224480046622017282231),(1384,3514711),(1385,1387155418165714973),(1386,3579082729298824781846),(1387,69822679785492),(1388,9150274191577006022788),(1389,9334881264244320411700),(1390,3579091739247999860806),(1391,1396185707164639270),(1392,9335160511064878801074),(1393,12544222866021097578525),(1394,2891838),(1395,53332622934078),(1396,1531274456545656883),(1397,68912461503748352097534007),(1398,563017030140674077),(1399,4612122901679660310548),(1400,47832447229983),(1401,633902377326298265033976938658),(1402,68727664902206),(1403,8523276341),(1404,626465669888815046177879900213),(1405,21475876895),(1406,195720318328917),(1407,180325276237849),(1408,14228693133),(1409,1531279404817883218),(1410,702645110458195989),(1411,58488607987598038720321357927275839532),(1412,616568496471843373035147133063),(1413,18790686740),(1414,7822243730107432730708),(1415,9445795929614452318384),(1416,105016045478050),(1417,180324605132825),(1418,176477925204050),(1419,563000536660877337),(1420,1026920776303419446),(1421,11807303344999421419545),(1422,846777897297674292),(1423,7895909108658213396501),(1424,1153058408234655928),(1425,851275997957562420),(1426,9076626847211917049908),(1427,1148541614735728785),(1428,7969952822025031721012),(1429,968391031027605556),(1430,208915598639187),(1431,1878069770264944708),(1432,828760199582089268),(1433,141303955308668),(1434,9335065901383682261044),(1435,609123930094064865856405094487),(1436,76169374120717993496444980),(1437,76775866172376164510892084),(1438,544759509646401568347849367685),(1439,1139536062601166900),(1440,77075810226505035684167732),(1441,9076626847213594787892),(1442,360326454774513672),(1443,9335025395928627650612),(1444,1032498819066385770107799896116),(1445,391842307055493139),(1446,34086538362897),(1447,3579082725447514095624),(1448,9372067511108275191860),(1449,1396149973036556313),(1450,1720444882952634419),(1451,8412165687813412691976),(1452,1585335794821480533),(1453,2287643984011888607240),(1454,3394583752915957219336),(1455,4685689184548448026632),(1456,108313439338637),(1457,3481897),(1458,572025878663102495),(1459,1139528367697231896),(1460,37782510914158511343714324),(1461,1878109352683544658),(1462,564567155771016731976304590900),(1463,229254952820786),(1464,9335178538108174180404),(1465,1396146123605008409),(1466,9445881522749001547966),(1467,117651435364375),(1468,1860039978256883743),(1469,6715317457704702353462),(1470,77380439906752664272273460),(1471,1139534415078359193),(1472,9445746394417000456352),(1473,1139529467276009619),(1474,122414069709916001290829830),(1475,170427993726998),(1476,972894631594008597),(1477,1153058408234164276),(1478,940931148534558578333876600898),(1479,9335065929424986906676),(1480,3221430294),(1481,69827377725495),(1482,138551150108725),(1483,4612122915424159653917),(1484,9187437916044307701812),(1485,1333121018595950600),(1486,34088551882790),(1487,9076770979996205498463),(1488,62870636653085369849487502),(1489,208915598639155),(1490,1927609366165757972),(1491,1153060607593127988),(1492,819708464334290969),(1493,1387137824704405529),(1494,1333121018595950617),(1495,9224480046622218576019),(1496,1139536614906896436),(1497,262463237744567264536642625542),(1498,6778445877),(1499,1153060607525888052),(1500,572025877991514129),(1501,1153061708313092311),(1502,65288783381669163299807284),(1503,1396146124611698719),(1504,9076622339214444511284),(1505,999917329071923353),(1506,4686035992509906731039),(1507,3579082729299630407711),(1508,2621457),(1509,2924825),(1510,1031424930250530868),(1511,14093884498192760496183),(1512,153937466613785),(1513,34088551841814),(1514,216193674512613384),(1515,972895731307806868),(1516,360326454774497288),(1517,9408852909568585605265),(1518,562997787881807901),(1519,4685720713594532995080),(1520,162730942447641),(1521,175932062031896),(1522,196819964026950),(1523,1860047125082587158),(1524,6715317487940734992405),(1525,103915594154037),(1526,1062975419295621284),(1527,9445881522747390451764),(1528,2150128559605231334346751075393563),(1529,3137895),(1530,9445854497301537136824),(1531,1148541614467752086),(1532,117657945956485),(1533,196271215165548),(1534,1139511321576022068),(1535,7139717697535322645810782765695020),(1536,9408663727593414115380),(1537,1117010917370028164),(1538,8264825944947502260245),(1539,5838921753),(1540,53332152672281),(1541,9334881253798960111668),(1542,1139534415615606868),(1543,9076694401758298259591),(1544,3984951637364395507720),(1545,9335034403677772824780),(1546,572025878663102551),(1547,1860056470931103766),(1548,8707894651364685422644),(1549,1585335794821480477),(1550,1153060607593242676),(1551,196266382622740),(1552,1121520014555553844),(1553,9445746394413442785361),(1554,5756068781163868618805),(1555,65289853518024663893180468),(1556,9335065929974743187604),(1557,9445746394417134690464),(1558,9187437930889862127668),(1559,9076626847213795205143),(1560,7969822190145161576581),(1562,1720444885033271343),(1563,9076811516241478590614),(1564,5387052824444715343895),(1565,950360687451996212),(1566,7895895596213285339188),(1567,1396163716931960863),(1568,9408852906269715513494),(1569,9445854497300932665396),(1570,1139547059999383758),(1571,8117540287063797243956),(1572,196819964059686),(1573,139650796069038),(1574,3726679199885631471647),(1575,76473265944715673285705885),(1576,1139534415213011132),(1577,572008833279582228),(1578,196819964174374),(1579,1117016417478811854),(1580,9408852906269715611798),(1582,1585406721173233756),(1583,119860794851527),(1584,193522435891277),(1585,4503229787094710572013413173723188),(1586,196819360079910),(1587,4686035992509906411542),(1588,1121520016703037492),(1589,208915733127260),(1590,633901772974213054940499288148),(1591,954848893111279751),(1592,1148557009912266936),(1593,77379554463065167384281233),(1594,7047444454062500708488),(1595,824242854582845526),(1596,9335174023513430990996),(1597,1720444885033402430),(1598,1720444885033213983),(1599,9445881505702342918306),(1600,67103352950426297189957684),(1601,1130533264211607716),(1602,77380587570812985120424005),(1603,15302172813),(1605,77380661308242536896782496),(1606,32039670540121858879045636),(1607,12544240884268098887705),(1608,828760198977323029),(1609,140204712624301),(1610,34086538362900),(1611,633901773822803815281433641120),(1612,32038969451238373051219972),(1613,14942245541958624911366),(1614,563005484463202333),(1616,14647012062339038109700),(1617,1139540462862303411),(1618,1130522268155822230),(1619,153933574250501),(1620,196819964174391),(1621,1585320401323122719),(1622,1531277205727518788),(1623,9076811514592278274183),(1624,14647106643980540108804),(1625,69827176415294),(1626,69825498636343),(1627,69825297104955),(1628,4686035998008270356542),(1629,572010485097603134),(1630,1589824000480419869),(1631,125358352932996),(1633,1585336894333083677),(1634,9187491975735597891741),(1635,9445872500154771898583),(1636,1585320401255964703),(1638,38386973855492675073204244),(1640,77380661434360918649176254),(1643,169328750534676),(1644,16644038719),(1645,360325355262885896),(1646,63473212927221098099327446318045315116),(1647,1148538315932745878),(1648,1477236207812550661),(1649,454900949451046920),(1651,196819158614071),(1657,999917878961037335),(1659,572010484359102495),(1661,609131789255712080813857357972),(1662,1477236208819634201),(1664,68913457641418787041517576),(1665,2941239),(1666,18790686742),(1667,122408425186410819356295234),(1669,1585335794821406800),(1670,25503432811),(1672,1139536064413335652),(1673,208915598639163),(1674,9408965508355497582782),(1675,9408960992110882447510),(1676,1720550988039798831),(1678,18858631199),(1679,1139547610023649464),(1684,8117504253867792375948),(1685,4990007617582793537179848369389702),(1686,436900846270357526),(1687,8412688192243149996164),(1689,8265109703064537825376),(1690,123314344747336099095494722),(1692,9297978721614351212598),(1694,1148557008100319422),(1696,1153060608197230779),(1698,1878069770868924493),(1699,196819158228999),(1702,572025878662799389),(1703,1396220891536703526),(1704,195720318328900),(1705,169330361147428),(1706,34088551858198),(1707,168797668231353639991157475904853425307652),(1708,454911394677309448),(1710,210015244607582),(1711,3020193800),(1712,1878056575655624781),(1714,9408852906269715611783),(1715,21475319839),(1716,1265581320588156950),(1717,1031444175731146949),(1719,21475876923),(1722,108312969494662),(1723,195719848296484),(1727,9445872501802562715780),(1728,162730271219717),(1729,1148541614467260561),(1732,140204712886460),(1733,222122824687722),(1734,77380661434337277001351325),(1735,14094897809208564785231),(1737,9187491979584291397839),(1738,972895730300797023),(1739,123160269340877),(1740,534854480019500388186961190964),(1741,1130525566757953741),(1742,34086538346504),(1743,623989487689483388551901184148),(1744,7969961830873688367239),(1745,69827176415263),(1747,76472970819351584565772492),(1749,269902968788186869195566759980),(1750,53332622934064),(1751,3579091739247865643028),(1752,194065480204296),(1753,1010196854899879905402200621122),(1755,169331569123381),(1756,222108462825521),(1758,981902380337037398),(1760,66498484090639526938181777),(1762,8302025743299115630788),(1764,886403153018297812336559882306),(1765,74357129233564152391909510),(1769,16040648838),(1770,1153058408234418329),(1771,193520556818449),(1772,21475876919),(1775,945824577910232236332455313452),(1776,237503035449436),(1777,9335065929974743072916),(1778,9408960997608574828742),(1785,436900846740570120),(1787,53332152868895),(1788,3579091739247999860758),(1791,1139547611432943800),(1792,65289927187904617560219783),(1793,9150148063845512028215),(1795,74356907868128918732193926),(1796,1121515068900688019),(1797,8153897781426362400790),(1798,8449622214436684669076),(1799,7969822190145161560199),(1800,4612122919274464075798),(1803,609133602681357510002217107588),(1804,454915245585653845),(1805,1148554809278374072),(1806,9076770979996407218326),(1807,1139528367697477686),(1808,170981440921655),(1809,1153058408905498777),(1810,188022797295638),(1813,37480722203628425615786021),(1814,77380587498748243787415740),(1815,188572821405734),(1819,196819360079927),(1824,2211017883516157902312198535028742),(1825,1531279404817883156),(1828,563003285842878486),(1829,1139534415213011077),(1830,12617964804669589348377),(1831,169328482099220),(1832,990910679573217413),(1833,572025877857493021),(1834,13826056359),(1837,175925551824927),(1838,4686036002953455116317),(1840,1396198901304148006),(1841,9076622340864584368191),(1842,1121518367436087502),(1843,7895895594564756512854),(1844,25691666153878105062809606),(1846,572025877857550365),(1847,188573022871620),(1848,195719848296501),(1849,1153061707440578750),(1850,1387155418031472669),(1851,195719848288309),(1852,9335178530960543547549),(1853,16710926403),(1856,1121532105357451289),(1858,9076770979996205965462),(1861,38386973864503722148880409),(1863,4501446951832146821140),(1864,5152341173534926822957440892027030),(1865,972894631594598548),(1867,972894631594926228),(1869,162730137034759),(1870,30239925461014),(1872,21475344401),(1873,1878069770264682532),(1877,1878069770868981813),(1880,1121518367436087431),(1881,20871307295),(1882,9076770979996205637767),(1883,9372080965826292457557),(1884,9445746396616224137297),(1887,1950128461331185702),(1889,9371513496330056687701),(1890,1153061707238465599),(1892,1153061707239252158),(1893,1130525566757953671),(1894,77380661308244735987212496),(1902,4685968444013859700798),(1903,9187469458837173674137),(1905,15089819494550180372486),(1906,1878069770600489028),(1907,68010047175511386971357332),(1908,1139547609218080921),(1909,32039855025575894636969988),(1910,7932955736241568268438),(1911,140204712960220),(1912,1153058408100192409),(1913,9445854497300731592857),(1914,1603336999258464292),(1915,19864518673),(1917,9408979012006949871778),(1919,7969880750134456926341),(1921,1148557009912447198),(1922,981897982155882520),(1925,1261089810957910024),(1926,15385147558008279416877),(1928,170427993702422),(1929,454892701368918024),(1931,77380661434361466592878754),(1932,76473819383094722090934476),(1934,4523492387239070366870912740982920),(1936,69827377684511),(1937,136904298913976),(1938,1153060606586691772),(1941,8301827550826086908040),(1942,153933305774097),(1943,1153061709319610556),(1945,197369115631669),(1949,188022327238678),(1951,1540278906014343187),(1952,1148554809278390456),(1953,188022327025683),(1954,4685864846374794895368),(1956,196819964174423),(1957,9408979012556504359090),(1960,188022327492630),(1964,139652338819167),(1966,1477264250325483588),(1967,215421516141055859897210675204),(1968,9445746397714998100125),(1969,1139534415213011140),(1973,21103644603738430964414112925221240876),(1975,1022438075987951764),(1976,1261055726500126728),(1977,193520556818509),(1979,1139547609419669688),(1980,119311306506264),(1981,1121515609998917656),(1982,1116979029519540358),(1985,222122824515639),(1986,32039854985043497655418929),(1987,15238406781245405315094),(1989,122407650382623477678571586),(1991,954848886466486293),(1993,67103352950413652806238343),(1994,14027382918),(1996,119687567288493311217205314),(1997,5132036476173130536090726915252366),(1998,32039855016569794759639046),(2001,1333121018596032520),(2003,193520556679197),(2004,170428463505461),(2008,21475287087),(2011,229254952820756),(2012,55531511930965),(2013,227055460081702),(2019,1860056471401324606),(2021,32038969428724223540781060),(2022,68916889258320926755881092),(2024,169328347856901),(2025,195719848435765),(2028,15238406759255642660902),(2030,1878047778421514265),(2031,153935184863237),(2033,1540278906819698695),(2034,169331569352757),(2035,1012738318503120915942388940804),(2038,169331569106964),(2039,684593876161511445),(2041,2621485),(2042,851282595832676493),(2043,123314344747334449559617602),(2044,14905446623357811671084),(2048,262463237929012188374643032068),(2051,169328347815956),(2053,9408695262138332397718),(2054,119688268305299409180672066),(2055,1783483730783207455),(2058,114861382656080367327944748),(2059,180325745983495),(2060,196819963920439),(2063,1819512527802261548),(2066,1878056576125411410),(2068,15089733919008555704326),(2070,14020912673430140526628),(2072,180325745983513),(2073,227057674674207),(2074,8412399899736201928725),(2075,69825766809653),(2076,1860109799929938007),(2077,9371617095063800545304),(2078,725163654659670032),(2079,633902378470293655521213210786),(2080,1261055726500126740),(2082,1153061709319733421),(2083,140204712886445),(2086,122406174444903459155230726),(2088,9371648620262064889941),(2090,1603411766250340388),(2091,15089819494548301324294),(2095,55531176124469),(2098,228703116754952),(2099,1116978479696093205),(2101,75263934134592488791523476),(2102,136345952182359),(2104,702645110458007573),(2105,8264843990133075779605),(2107,121502545199166),(2109,1117016417478754461),(2113,9445795929614452129967),(2115,136345280765975),(2118,8412165710906781261906),(2122,136345280520215),(2123,154487222845462),(2124,1148554259522642124),(2126,14093997089284835434520),(2127,860231513990889480),(2128,25692182662709420084068360),(2130,609126650177158998776142250116),(2131,13208310161772162367511),(2132,2535563671855448907461402672087084),(2135,100061396803607),(2136,16710926366),(2137,5756068766866458976280),(2140,1139547060267884750),(2141,2150175606465360032561456377667590),(2142,136347965464629),(2143,139654620520501),(2146,9371648620261259255829),(2147,59380406345781),(2148,170432825581621),(2149,180326417072145),(2150,136901412290614),(2151,9445881522749001294014),(2158,1139540462795194525),(2159,1391626030229389320),(2161,170980836565045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752987 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c40b685ab1279 0x2d647bd4175805a 0x1f240548a748513 0x7545548095190e) (w 0x2d4408a816302d2 0x310c2e686230c4a 0x207439387cb0512 0x54c1ad8973103e)) (q (w 0x24c40b6893d1eb2 0x19440ba817f005a 0x171447740959272 0x5b449e8f59012a) (w 0x20a04ac02d1262 0x5a649c8f7b09f6 0x1d0204ac0951121 0x362c4568cad12ae))) (q (q (w 0x1dcc5298a4d0f96 0x3f4c3ed87d10fb2 0x24cc7bd85a90732 0x240c49a85cd1bfe) (w 0xc3c016893102a6 0x3c5a0b6c9390ca2 0x22bc0728873056a 0x1afc45a85cd1266)) (q (w 0x5b449e8c711ef6 0x5b649c8153061e 0x24e42e68bb51265 0x16220b6c16d11de) (w 0x1e6c3ec82c7149a 0x3bc449084f91fa6 0x24e4362802d1262 0x2b041a5827882eb)))) (q (q (q (w 0x179c3a3898f14a6 0x23bc11090c71b6e 0x24f4499850f02ea 0x24c40b6893b0b56) (w 0x5b649c85cd005a 0x2a0c3b586332049 0x8841aa84fb06f2 0x390c0fb8c9082eb)) (q (w 0x7c20bfc9ef13da 0x7561bc8a691fe6 0xadc0bf87c518b9 0x248427d817511de) (w 0xb449889330dee 0x5b418885cd127a 0x29f20bac9390d96 0x13a44f682a90eaa))) (q (q (w 0x2db40fb89a10442 0xcec60580fd11de 0x5b4188809517fa 0x21ca0f8c9331272) (w 0x173449e81f102ea 0x24ec36586f71242 0x3a20bac93902da 0x2c0c07984fb1b02)) (q (w 0xbd431982b3025e 0x1d743978a4d05de 0x178c57e87db0fb2 0x22441a48d9705a2) (w 0x183c1108b751e06 0x19c40a7858d11de 0x24cc59f81750c9a 0x1b2c37b89210b9a))))) (q (q (q (q (w 0x24c40a988b51276 0x24e40b68311005a 0x24847bd801681d3 0x13a428084f9141a) (w 0xc44016893102a6 0x18442b7414f9272 0xf1c6de844f0136 0x2c8c295816f00f6)) (q (w 0x6240c78e0f0d8a 0x1bdc38b8981002e 0x54c45a89211ef6 0x24e41888095005a) (w 0x53c18d401781fa 0x1b14621407b82da 0x200415d8e6682df 0xadc78888ee82eb))) (q (q (w 0x203413741f18552 0x183c63a87d70d6a 0x7dc6438b231aee 0x4540f882e31342) (w 0x20c43aa8175030a 0x24cc04183991dca 0x22d432686c50b9a 0x24e40a78311012a)) (q (w 0x3a400b802d1262 0x24f200bc16d01fa 0x5e074801700f6 0x1f7c1bc89c518a9) (w 0x24841cc8b2f0ed6 0x1b142e686f71266 0x23bc1108a83127a 0x18f41548643056e)))) (q (q (q (w 0x3a449c816d029e 0x32a4762837880f7 0x2b402b8c008107 0x28541528167187a) (w 0x20c47788cf15e6 0x306c2c28539087a 0x20c43b587c50fbe 0x24cc490816902fe)) (q (w 0x1b142e686f71886 0x2540a988b50c9a 0x24e40b6814f0622 0x24c400b887301d2) (w 0x24f200bc07b005a 0x3a40a780170636 0x3f4170401782da 0x1c7444d407b8676))) (q (q (w 0x25628086e48107 0x3a68578b7711dd 0x53e234846713b1 0x90202ec05d00bd) (w 0xda435a405f8c72 0x18c3dd902882cf 0x1c3c5b18e9a80c7 0x40fa031c0630dc2)) (q (w 0x29620b4c6710d5a 0x15642854175861a 0x1b24739417f8aa2 0x9060a7848683e3) (w 0x2342137c20b05c9 0x19344e3428986b6 0xb4606f8f2c8567 0x61218dc4bd12d9)))))) (q (q (q (q (q (w 0x22fa0c2c0770286 0x32bc1e2434b81be 0xbce32784bb05e6 0xf1e1ca8443079d) (w 0x39473a863308f1 0x166c6cd8c5e88f3 0x1baa285c6410952 0xfac179453397ba)) (q (w 0x14fe46f86ea85e7 0x3a8a2a8c41d145d 0x13e43438ee50b62 0x411c12a456f932e) (w 0x2eec52d81a30c1e 0x68e28d846b0ad2 0x1626367833b0d35 0x24e22d5c5231469))) (q (q (w 0x33cc2e545b19c4a 0x270c6038b668b8b 0x2dfc37640018002 0x188e2af88028b97) (w 0x18e67c78b0510a1 0x259a31dc2491135 0x102218fc353063e 0x323c079806d0a0a)) (q (w 0x294c3c38a4d02c2 0x1f6c3e887d90e26 0x1b606c83990b52 0x3c6206cd0550d31) (w 0x147c71686971e4a 0x169478e859a81e7 0x188430f8dbd005e 0x26dc5b0840d0b5e)))) (q (q (q (w 0xce416c87b51bc6 0x130407983130b7e 0x4dc49c86cd0b76 0x301c22443398a3e) (w 0xce6174833916ce 0xce401681370001 0x123440484a48003 0x136408289d50ea2)) (q (w 0xce61ae89b8805b 0x390c1cc849b0f45 0x3f7c36f8d8a86bb 0x1e3c3cb80a08813) (w 0xae0158bd68143 0x126e5ff8aa30a69 0x23b2252c073104d 0x125443f45359a72))) (q (q (w 0x2dec47644958b2a 0x187e25e8c728b2b 0x231ec45b0dd1 0x1f043d246b58b9a) (w 0x45462585b88d7f 0xcfc5f58b1f02ae 0x864150883108ae 0x1c2c3968b9b1f46)) (q (w 0x3bec18680f30e86 0x1d42dd84c10a3e 0x19442e689330892 0x214c45a86b511de) (w 0x351a0abc6cb002e 0x67409d8e9b0fba 0x240c17482b5127a 0x3c4c43985a9116a))))) (q (q (q (q (w 0x269c06580db1266 0x1734076850f00ea 0x55c498801710a6 0x3044024813a867f) (w 0x24f42f18393033a 0x1a5c4ef869b1192 0x16a43658903067e 0x1cec78988730a5a)) (q (w 0x18447780cb018e 0x143c03a89a701b6 0x24cc0ab893101da 0x12600b88530b9a) (w 0xa743858fcb16dd 0x12421b89831a0a 0x240c49a89a701b6 0x1734076850f1266))) (q (q (w 0x214c0ab893100ea 0x1ac4d34049802e 0x3a6c204406181b6 0x1ae3b987130e5e) (w 0x24e2025c04b07a5 0x2bec448413b8092 0xcfe32482e082af 0x2f0221bcd0319cd)) (q (w 0x50c48b450f828a 0xe644b745b9827e 0x15419f84ae8d2f 0x15fa19fc1430316) (w 0x1baa2aec9570aba 0x190c170414d829a 0x1ba62db892a85c3 0x79403987350f4d)))) (q (q (q (w 0x1a5e100869683cb 0x1c5e25f813f1c11 0xb363418b890599 0x1c764358bb510ed) (w 0x1c9e3c68bb50ecd 0x1cd61008a871f45 0x2d0239bc5f10c4d 0x1cfa39dc1450616)) (q (w 0xde41bf834f053a 0xc3470d475194d2 0x202451d8b0c8f37 0x50609e8141002a) (w 0x23e04784511a51 0x162629385f50b11 0x3b44488d1f1125 0x226c18685cd11ce))) (q (q (w 0x1b3c2d545f5913a 0x157c2b183f28b57 0xf841e28de487e7 0xec41d788c508ca) (w 0x301c3c547a58b9a 0x1f762e689168f77 0x245a400c6c91d99 0x1e961c5867d0f4a)) (q (w 0x2be416c8f77122d 0x7b45c081b701c6 0x1e9446586cf01e6 0x1f741d883af096a) (w 0x1eec1a840e38716 0x1e963c680e30716 0x287c818875f0f01 0x231c36884c106a2))))))) (q (q (q (q (q (q (w 0x1de43b383930f4a 0x38c3c583a5026e 0x231a071c3af0716 0x38c3d2c38b0b9a) (w 0x38c3d283b081c7 0x134e269866881c7 0xb3c157904d1b71 0x3a6c1f682cd07b2)) (q (w 0x1f5c39786f1101a 0x3b473882010fb6 0x1e4c1c983810ec6 0x199425b876701c6) (w 0x193c1d88465151e 0x38e1c5878b118e 0x1d4313872d14ad 0xf8416c86130ff6))) (q (q (w 0x32fc2d78d2f1e4a 0x1b2c3ff8f77075e 0x92c1c980e31196 0x231c25b84650ece) (w 0xd443c583b10716 0xd441c540e38716 0x39c418681ee8497 0x301c3c088a712fa)) (q (w 0x1d9c1c583932062 0x245c12580e30762 0x173407183b1026e 0x7be32b8e6281c7) (w 0x245a071c0e3122d 0x1d4789886711b2 0x3d8c3c980ed08e2 0x7d43b38351091e)))) (q (q (q (w 0x4dc3c5424b81c6 0x4de12580e303ea 0x2dc424183f30a15 0x1e3405b80150a4e) (w 0x347c25d865f061a 0x1e4c36788c70c9e 0x1d9c3b1837301da 0x1e2c1a880e303ea)) (q (w 0x1de409b87750dd6 0x193c0b284ae816f 0x2f5c48b86cb1baa 0xe3c1c680e30972) (w 0x200a09bc779016e 0x4dc3c581658a9a 0x2dc1f183ef07d2 0x5943bc41378ef2))) (q (q (w 0x2dc1f483ef07c6 0x1214296810e82cb 0x12dc2e680ed0912 0xe3c09b8791122e) (w 0x38c7b18793016e 0x43e0b2878b0ef2 0x1d9c15590e31cc1 0x17343b084af0442)) (q (w 0x193c1c7838d097e 0xfbc0878c131006 0x2dc1f483e30ef2 0x43c1b98774826f) (w 0x17343b381370f22 0xfa41f183ef1006 0x3b43c94137816e 0x1dd43758d1f02cb))))) (q (q (q (q (w 0x304c3658b8b0f22 0xfa41f183ef021e 0x7d63bc8137016e 0x3b43c984bb1a55) (w 0x2e2c3c881f5061a 0xe3c1c686cb0c9e 0xf8c3bc83ef1826 0x1dd437580b707d2)) (q (w 0x10d205bc137021e 0x10ac26d410f8aca 0x3ee0eb80fa826f 0x1baa0fac6c90845) (w 0x194c470424b89ee 0xe2e29289f0859b 0x1baa1c6c4c714d5 0x105437543f396b2))) (q (q (w 0x4061858100882b 0x2b32211c6c90ad9 0x1944584442b8ca6 0x122600384b0886b) (w 0x17a20b3c65502cd 0x71c37544b18ba6 0xd8e3028362838f 0x36aa1e0c2270781)) (q (w 0x150402644db8ba6 0x160028038809b 0x3d201cc65907ad 0x199c68c40f589f2) (w 0x13de0eb88d687af 0x1c52161c6c10585 0x297c461450b8542 0x3d422a6c2b705d2)))) (q (q (q (w 0x15b61cc845b1cde 0x245a12dc5d504b5 0x32aa05bc7dd016e 0x295477a45d389da) (w 0x93a2f4c5a918ca 0x1d9a127c2b70616 0x1dd427c8fb90b9a 0x131c262878b0f26)) (q (w 0x196648b80b7097e 0x31a432785711c2d 0x245c1a883e907de 0x1d2a1f4c65902a6) (w 0x84c1e0900d0406 0x1e2c22d8fb90bd2 0x199c14f860307d2 0x2dc3b183810d3a))) (q (q (w 0x1dd42e687670b52 0xd441c780e3185a 0x84e48b822102a6 0x1e4a0b7c64d02dd) (w 0x1e347dc8c2109f2 0x1dec1f482130f16 0x2dc616877502de 0x54c1a8838f01c6)) (q (w 0x245c2e687670cb2 0x25dc0208e688427 0x116c2b6863d0ff6 0x10681b82010732) (w 0x1dd413486d11de5 0x1944187878b0082 0xe0481b878d0ec2 0xe3c33e80e30ec6)))))) (q (q (q (q (q (w 0x54c1a883ef07c6 0x2dc2e687670cb2 0x1e4a020c9170426 0x13e408a80c720d6) (w 0x3ee42b6801512ee 0x1dd41cc884908b6 0x2dc393830f1de2 0x17343b382130402)) (q (w 0x245c020877b0d8a 0x5b45da87608083 0x17343b382130082 0x54c48b83510cb2) (w 0x1041b987908083 0x5b43ee876682db 0x1734516876682db 0x1e44071884f018e))) (q (q (w 0x5b60b687750082 0x80436e4213922e 0x245c2e6876704d3 0x560208791002a) (w 0x3f2c64c866b1d1d 0x1e043d58f3f19c2 0xa741dc8d590b52 0x1d9c03a87430e6a)) (q (w 0xe0466284590b9a 0x2dc109878b0ec6 0x123406380410f22 0x245c07180150a42) (w 0x542608916802b 0x3f2c2f289b2802b 0x357c6ac804d07be 0x18c1dc807502ee)))) (q (q (q (w 0x1d9c10080611696 0x1e2c3b183810b9a 0x1e4400a87930426 0x5648b80b70082) (w 0x19741dc807520c9 0x1dd42e687670732 0x1e44109878b002a 0x65200ac9170082)) (q (w 0x1d9c1cc856d185e 0xadc328830d0b9a 0x1e4400a8c070f1a 0x3baa031c3b90082) (w 0x5347268d0b07ee 0x3743d387b30f9e 0x116c5b489a3019a 0x1e42066c1271c92))) (q (q (w 0x2fd20a6c041180e 0x302444642138da2 0xc3432882130f26 0x5343c680630eea) (w 0x245c0208791002a 0xc34791816480c7 0x5448b80410f22 0x5363ee80630f16)) (q (w 0x2e4c3bd814b18b1 0x2dc23288d909d2 0x3b43c984bb01c6 0x1e443ee814d0f1a) (w 0x245c031878b0082 0x30e43c64015802a 0x18e0208791029a 0x1c2c15080f5165d))))) (q (q (q (q (w 0x18c0af8cdb17aa 0x1dd41cc8195076e 0x1e341108075002a 0xe043ee8767029a) (w 0x1043c880b70ec6 0x1062a58e8a802b 0x1fea031c60313a5 0x12c11c40b78732)) (q (w 0x12e3c0872d00ce 0x1e8c3a68d531605 0xedc69a8e710fae 0x80402588af1dc6) (w 0x54c04989550732 0x1bc43eb87f681c7 0x34d423a87a70f46 0xf3c1e3843f191a))) (q (q (w 0x1e040258ee301c6 0xe644aa81530126 0x2dc45780e70402 0x25140a98f791256) (w 0x1a1a05bc017097a 0x203c81640e389f2 0x52e3d38a4d0de2 0x36320a6c5630c45)) (q (w 0x2400a41658d82 0xbcc004c013001e 0x12ec36884051856 0xd4625d8d928027) (w 0x2821c0c4651b89 0x6c41ea84f51336 0x1c6c4c48a530f0a 0x1c2c384870f12c2)))) (q (q (q (w 0x31c16e81610b56 0x24544aa857707ea 0x28216ec0750772 0x25a41ea84f5083a) (w 0x1c6c4c487850362 0x58438587090e1e 0x1c4c2f541b18772 0x1b843be83a30f12)) (q (w 0xfc0d880d50192 0x1164234838f12c2 0xb74464848b04ce 0x11c42bb83f50422) (w 0x245446389550b5a 0x130c42e80750772 0x14741d283811272 0x107c05040c98982))) (q (q (w 0x1e1423085c307aa 0x1c2438781b114a6 0x99c063896102c2 0x170464185a71ede) (w 0x22c046887d0192 0xfd4043841700fe 0x25542d684710aee 0xe0449c83b9122a)) (q (w 0x217403a851d074a 0x114c04f84c10986 0x88c012825880ff 0x2ab47a18be1047a) (w 0x40c403a83b9152a 0x17bc03f40878f06 0x23684a897e80ff 0x1db45e4409f8a72)))))))) (q (q (q (q (q (q (q (w 0x1fc41d82a1010e 0x217448a85ad08e2 0xe941c089390986 0x2aa03fc4c10a3a) (w 0x842027c0af009e 0x170420b826d0066 0x52019c4510bde 0x147478240a181de)) (q (w 0x380405040ab8a22 0x30c40a2818d0312 0x32c15782ca8143 0xbfc35686628193) (w 0x25b418784af1caa 0x123206ac64d028a 0x52077c52b074a 0x6263248469086a))) (q (q (w 0x18043188d4f1a29 0x263c529901919ce 0x2fc40d7418d8442 0x8467038e1c8363) (w 0x3ea212cc3ab17ad 0xeac595426d886e 0x310c08283e48597 0x13640c48e9285bb)) (q (w 0x368400a4189820a 0xdc55442ffa14a 0xc4c7bb4037821a 0x5247488eb0871f) (w 0x1b2c3da84650c9e 0x2e0c08480148783 0x119410841098fd2 0x15602a8e1c8423)))) (q (q (q (w 0x152015c02f0055 0xc2c59d405180a2 0xc0c146822c80ab 0xa3615f814711ee) (w 0x23c215fc5cd127d 0x22ac3f5430393ba 0x12c529878707c7 0x140c3e887d912fa)) (q (w 0x3f4c1cc80e701a6 0x248c45786eb1f72 0x80482f88f11592 0xf962d481531282) (w 0x45443a80fd1649 0x248c7dc856d0a0e 0x22e40ba8ac9128e 0xfa61f283110c9a))) (q (q (w 0x138c44c85071ebd 0x16a43758fb90ada 0x38dc3ef897d13de 0x248c262816e87df) (w 0xf941f488f107de 0x3f8a1f2c2bf120e 0xfa61dc82231c5e 0x1a3c22c8c67128d)) (q (w 0x224c4f48e93022a 0x62426c824f00aa 0x252477884c5020a 0xfbe328831107ca) (w 0x1bac22d8bc51125 0x25241dc83ef1246 0xf944a4830307ca 0xfbe82f82be8607))))) (q (q (q (q (w 0xfde18185e1057d 0x2f144a38ee90dad 0x23c41dc86331126 0xc0c1f2894907de) (w 0x40e43a34303891e 0xf944a4830307ee 0x19544524303928a 0x36e480f85da87cb)) (q (w 0x181463d43ef853a 0x8142da435986b2 0xfde2f38bfb0bce 0x2a4a20ec429161d) (w 0x3cbc3498aab080e 0x12aa214c6710be6 0x11a61e28537099e 0x2bf46bb88ab1c55))) (q (q (w 0xf1466f448b8b52 0x144c00444cf828a 0x40464045138a46 0xb0415386268ae3) (w 0x7a463f42c18c26 0x169e11388e483d3 0x372a0cdc44b0335 0x16d632985651aca)) (q (w 0xa2c1d584110839 0x54442836d17ae 0x35944d68bc302c6 0x2fdc0f8890d08ca) (w 0x1acc33c84b51916 0x159432984a70866 0x64c37787468517 0xb3a1b6c2ad07da)))) (q (q (q (w 0x1f7c37887fb03ce 0x2a2a0f3c2010fce 0x1fc442f44118986 0xea4641441d925a) (w 0x23ea106c5fd041a 0x1cdc2e743a9980e 0x2ea219c44b0c1a 0x15842d040bb8672)) (q (w 0x112c00443398a22 0x11442fb8626894f 0x14741d280328b87 0x2e0400440338c7e) (w 0x176e6158008874b 0x12d461581f30749 0x4f40788b2483e7 0x4f6181893081e3))) (q (q (w 0x19047658dd30951 0xc0e32986b70d72 0x9d21d2ccad0915 0x10fc2c942758686) (w 0x164e0ed88248687 0x144a2f5c4970011 0x222f7ca6d1512 0x149400445f78be6)) (q (w 0x76420280088bfb 0x1b2425e842b0336 0x3400a419b8aca 0x17ba003c011000e) (w 0x3632985650d92 0x7a2008c9ef08f1 0xad400485690a36 0x59636084dd02ca)))))) (q (q (q (q (q (w 0x7a666b84b10cdd 0x159432985711105 0x2cb42754405800e 0x10ae27c89ef132e) (w 0x215223cc5690011 0x114400444eb827a 0x10a45dd80088a37 0x40022b8c4dd0d82)) (q (w 0xecc0c645ef9fc6 0x194c25684ab0c82 0x37020c6cb87022a 0x23043e6462383ae) (w 0x9be19b826e8cb3 0x126a202c4bd0809 0x2a8c3a0467998c2 0x403a356ccc912ae))) (q (q (w 0x25c232cc3570cb2 0x10a423c46d7828a 0x194c3608d3d09ba 0x100620084b088f3) (w 0x13e44cb90151dc9 0x1a0428184b08dbb 0x88c32c46ef8d06 0x1c6e0338f9c8e2b)) (q (w 0x1b245448a3d0bd5 0x222f5c5650ca6 0x1b240f886b70cee 0x1002393c5650ca6) (w 0x13e40718ee51a26 0x59443b40e3932e 0x11cc167440192a2 0x25f43cf82011d56)))) (q (q (q (w 0x183c5554737927e 0x1d8632988b70ae2 0x43a28ac5150bf9 0x43e0ed85a308c6) (w 0x2224dc34d0935 0x76c5938f610866 0x14c22d1c2a50d92 0x2894082868f067e)) (q (w 0x145c004433f8972 0x27ec26e8aaf0a2f 0x16c25945318ca6 0x136c4a1405b9caa) (w 0x27ec004423f847e 0x12e40828e968bfb 0x4144497468f88ca 0x1d9e7e989528ec7))) (q (q (w 0x7be15481ef16a9 0x7523a8c7511a69 0xf523bac53d0886 0x27b238dc3cf0e36) (w 0x178425847798402 0x1f2c05f477b89ae 0x2fe3b687710db6 0xd2a3c5c1451085)) (q (w 0xd540ce83790e0a 0x180c76e478d95ae 0x22b23c8c547087e 0x1f3c3f3881f1b1e) (w 0x2abc4fd84ca8f27 0x42fc3cfc0070ca6 0xacc2b485f68f4b 0xace00384dd139a))))) (q (q (q (q (w 0x15a661286a50421 0x21742fbc0ff1595 0x1eee5228c948d4b 0x1eec08b89051251) (w 0x1b6c3e58aa30f1e 0x1eee1bc876d0ee2 0x1c4c6968fdf074d 0x286c3e7843f0a92)) (q (w 0x1eec1a683570936 0x45415488c28937 0xa740fc8b911492 0xd4c47c849b04ae) (w 0xc5c48a89550f76 0x357a18bc00702a6 0xc5c44d47dd83f2 0x119424786a5217e))) (q (q (w 0x126a18bc92b10fa 0x269c0fc82011cf6 0x307c73846a580ea 0xbec35247e98402) (w 0x19ba352c48f01d6 0x1c2c0fc820109b6 0x26f40b089a7087e 0x31c352888b00ea)) (q (w 0x1c05e8ab10a72 0x1d43ee849a8cdf 0x19bc49388ff111e 0x1a962e689248cdf) (w 0x13f4276866f062d 0x19be27484f90a02 0x173442b80ff10ed 0x2ac41c980c70fd2)))) (q (q (q (w 0x8444747f191b2 0x19bc3f886e90a6a 0x140427e84ed062e 0xc5e274867d09f2) (w 0x10263b987130811 0x13a449587a512c1 0xd4c2e8466f862e 0x3bbc47c894f0f4b)) (q (w 0x13a40ce896302ca 0x13ec43e831712c2 0x19be44d80070cde 0x28625f830f0141) (w 0x247c0c38b3d1355 0xb34285883d03ae 0x142e25f80c70e2e 0x1d423fbc1450141))) (q (q (w 0x1c4438987710f26 0x24b4159892e8ea3 0x1fa420089528fff 0x31c07f85cd0626) (w 0x23645588b210726 0x1c0d58b330ffe 0x1ffe81b8a7a8803 0x31c55889130801)) (q (w 0x27040f7480989d2 0x39c40a48eb50fa2 0xe4c0b688fb14de 0x394407b90370a72) (w 0x119405e88d9096e 0x3de003864f125a 0x7be08483c1071d 0xc5c33788091459))))))) (q (q (q (q (q (q (w 0x4261e08108901b 0x123c7bd81ef10a1 0x1a742bb80f7101a 0x19bc40484e90802) (w 0x1d5486440f7862e 0x3b7c1b88fb711da 0x2024274840101ee 0x227207bc3170cde)) (q (w 0x12dc08441ef833a 0xe3c25b86a48213 0x202408486a49013 0x100434e857703de) (w 0x3dc27483170cde 0x100476f86a48803 0x3de33784e901ee 0x12dc5588e510ad1))) (q (q (w 0x1a94200c64f08ca 0x433457b89528ad3 0xacc36582c50b9a 0x15a43f986a5897e) (w 0x214413488709013 0x13a440484e90802 0xe4c06387e884d3 0x24ba406c8d91562)) (q (w 0xacc7bb880d0ffe 0x24b23ffc4bf02a6 0x202413487ff101a 0x19bc18b84e901ee) (w 0x5843a8895281ef 0x252c485885700ea 0x13a415985cd206a 0x1d43a8816084d3)))) (q (q (q (w 0x9a613487f28ea3 0x1e1c02588ab2175 0x1f443ec897d14a6 0x37c23980931ce2) (w 0x80481b82fb115e 0x123c15988690b52 0x9a42d6841d09d2 0x1e34479426988e2)) (q (w 0x40dc19e478d92a6 0x23f438387da8fe7 0x17343c687f30ece 0x123c36582b3058a) (w 0x1e3613484bf09d2 0x13a435d850b0f79 0x17344a881ef12ca 0x2102134c2690f1a))) (q (q (w 0x21e44368b050ea2 0x40dc2ca450b89f6 0x142c25f86a5058a 0x125415986cb0ec6) (w 0x19bc07b847104d2 0x314207bc4e9062e 0x24940f681f3036e 0x20a44474269927e)) (q (w 0x225218bcc6d105e 0x14e42e6850b98a6 0x17342b289528b2b 0x31c3f48595057e) (w 0x2f446c8ab10726 0x1dbc54d4595800e 0x1c411e892f16c6 0x223c41782a11002))))) (q (q (q (q (w 0xbcc004845108c6 0xd4436889250402 0x248c42885cd0976 0xbcc28d40718b2a) (w 0xd4436889db047b 0x1c476f89230b2b 0x19be3f4895280e3 0x1c2285c5390a15)) (q (w 0x24fa352c0f709d2 0x24fa35dc5cd06e6 0xb1447885cd206e 0x252435d8855097e) (w 0x428235dc6cb0566 0xd6c430475181be 0x210c4108201151a 0x329408a875110ae))) (q (q (w 0xe4c1d88003078a 0x169455281bb082e 0x1144231869313b6 0x197c00485f3146e) (w 0x1aec2e684bb06a2 0x13a423886cb0566 0x2f220ddc6a501ee 0xafa1d8cf2d0e1a)) (q (w 0x1aee6028693915e 0xa36327800b0519 0x1d4607b86bb0d49 0x1dac2e68a330e6d) (w 0x1fdc0eb88331792 0x2efc87182be8e6f 0x1cdc3b1c8f10442 0x6ec35587511126)))) (q (q (q (w 0x142a39bc6a501ee 0x1984412450ba06a 0x142c1008da31086 0x1982285c5390cce) (w 0x254c41f88610402 0x118c400859b0a16 0x1b44179800908a2 0x12ec27485cd06a2)) (q (w 0x113422980088a17 0x6ec28586aa889b 0x165439b86a501ee 0x3fd20ddc73709d2) (w 0x99c5f584170cea 0x17cc22885ab0726 0xd442b480090fd2 0x10044288f8f0cbe))) (q (q (w 0x10044918417800e 0xcb444744538d56 0x166c4e0892f0a72 0x3fb422887471002) (w 0x1b4417989250012 0x3e3c25d85cd06a2 0x1004229892310a2 0x184c1b585c2865b)) (q (w 0x2fac160867504aa 0x17cc22885ab04ce 0x1b3415983510012 0x1aac229c0070cbe) (w 0x1fba285c6bb09d2 0x8f22b4c5070b9a 0x1b1c2b2859b14ce 0x15a4420423d8976)))))) (q (q (q (q (q (w 0x13a4196850b0a0e 0xafa196c1bb01ee 0x2ac406383930fd2 0x2222285c92311b2) (w 0xd541ad888f1de2 0x11442cd85391966 0xd4436882f30012 0x114c3558667097e)) (q (w 0x35ac33745698a16 0x158c2af8393018e 0x24bc05e88d91562 0x1c285823d0ad2) (w 0x21d407286928a17 0x14e46d18a508ad3 0x141c333859b0b4a 0x114c00486ab08a2))) (q (q (w 0x13a41a886d105e6 0x2b4a2e1c569097e 0x22cc47e82210e92 0x170c44085070d56) (w 0x142c2748569047a 0x3dc27481bb065a 0x1b3c0db81f28377 0x5fa0dbc1ed18a2)) (q (w 0xd6c3468cb30806 0x199c48a89551136 0x24ac0d581b712c2 0x5fe0dd80f7128a) (w 0xcb64b1890d0b69 0x12d423284e902fe 0x3dc0dd89451256 0x7dc6428fdc82ff)))) (q (q (q (w 0x17b40b089a70e16 0x37c03a8373129e 0x2c2a201c6cf10ba 0x100a285c37d0e1a) (w 0x5fc07b894509d2 0x197426d45698376 0x1dac51982cf04be 0x1b8c3468afb0ab2)) (q (w 0x217406f89151136 0x5fc28184f10d3a 0x97e0dd856912c2 0xd24211808f0e4d) (w 0x3f741ba88f90726 0x1c2c51982a1130a 0x20ec16887110ee2 0x2174003856517b6))) (q (q (w 0x13a40bf825f12c6 0x23e0dd80f7128a 0x54c24784650bed 0x167c228814c82ff) (w 0x258a12fc6cf192e 0x226c29c85650512 0x76412f89610513 0x263c7d442d1897a)) (q (w 0x3a8418d876911f2 0x200c41d835b08d6 0x112c228845712c6 0xb442cf859d0d92) (w 0xb4625e81d91136 0x32cc02385591c81 0x2b5c5418a4b15ea 0x11ac18d88f90556))))) (q (q (q (q (w 0x258c401866706b6 0x1674364844b08a2 0x97c4b082890b3e 0x12f448a817f1256) (w 0x2514047889b03b2 0x11e0dd84e901ee 0x35c29c85650dc5 0x42047c87d10ba)) (q (w 0x1c2c4a786cf1466 0x141c585837312c2 0x3dc4a284b51256 0x11c43e885d01ae) (w 0x242400440118376 0x5fe3678497198e 0x12b43b681151321 0x23e444d865715f6))) (q (q (w 0x217406b89551cba 0x119407b8945011e 0x11c43e85071256 0x119403a832d0376) (w 0x5fc4b085071256 0x23c42e887d0022 0x6ec07b8945008e 0x2fac160401189d2)) (q (w 0x7742c785f30b56 0x97c3678563029a 0x1a74144c4bd02fe 0x4402384e90583) (w 0xc6e07b81bb128a 0x11435384270fd5 0x1da439189c103a6 0xde406780e1035a)))) (q (q (q (w 0x14e444d835b073e 0x1424008815312aa 0x11c43e831b12c2 0x397447c40458376) (w 0x444aa80451786 0xc6c4b085071256 0x1160dd804710fa 0x243422882cd0011)) (q (w 0x1144b180479002 0x6ec4a28011097a 0x23b2008c4e901ee 0x29a022c9250ba2) (w 0x214207bc0591f2a 0x3adc49741ad949e 0xedc1de822a8377 0x10fc4f285dc83a7))) (q (q (w 0x157c2b183308457 0xcb685988508637 0xcc622f845d1361 0xe7e29585190011) (w 0x28e05181cf0af9 0x1f1400e89ef0171 0x1374622879e803b 0x15fc7d3895e8173)) (q (w 0x1dc43e78b1b06f2 0x1c2c38887131466 0x15fc29c8530839f 0x1c4c04a87cf12c2) (w 0x109e00380110e16 0x161222ec35509a1 0x1dc454e87cb0886 0x35541bc8ae71942))))))))) (q (q (q (q (q (q (q (q (w 0x10444d445f86aa 0x11ae296879e8083 0x1f3c2bf85510b09 0x1c4438989970ee2) (w 0x73452e44d18e16 0xd0c2e987bb0f1e 0x736268857f18c2 0x58421381cf12c5)) (q (w 0x24544aa801100ea 0xd0e42e80d7128a 0x21f2213c0b9217d 0x1dd44b143438686) (w 0x25842c2846b087e 0x1c4c26887710f9e 0x1d405a81610e22 0x217448a89550022))) (q (q (w 0x219228cc343128a 0x1dcc3ba45319b62 0x2acc4cc8811087e 0x10222a8c66718d6) (w 0x219429887cf023a 0x157e6b3885a8813 0x1f3c08e87730dbe 0x13442b4c1cd1a0a)) (q (w 0x10244b1846b12c2 0x255400880751136 0x146406d80cb122a 0xd0e4a2885d0686) (w 0x11ae58587c10e15 0x24ac008851981be 0x3b221a1c85d0686 0x437c727456b8ad6)))) (q (q (q (w 0x1c12a45ab81ae 0x170e0038ac284ab 0x2aaa1b4c00706d1 0x1c2c645d1800e) (w 0x17760038c4e8b1b 0x6fa15ac0070569 0x1c77d41bf800e 0x9ce00382728bef)) (q (w 0x2aba0bac00702e9 0x1c536465d800e 0x19860038b108cbf 0x2f2337c00718fd) (w 0x1c85240bd800e 0xdae003836a8ceb 0x13da080c0070201 0x1c21144f7800e))) (q (q (w 0x59e00381668847 0x5020b4c00702d1 0x1c0164141800e 0x1a36003873a805b) (w 0x592214c0070851 0x1c0064165800e 0xbfe00382fe801b 0xf920d1c0070345)) (q (w 0x1c2b843e5800e 0x11e600384788ae3 0x24aa003c0070ec1 0xc6c0bf4693962e) (w 0x226a352c4b50a3e 0x1b3600886bb8352 0x148402386bb12c5 0x1a4c1a18011096a))))) (q (q (q (q (w 0x11ac495469392c2 0x147c047817e88d7 0x10ca047c343096a 0xda40ef86bb854a) (w 0x315c2d5872711f2 0x11c0f981150a3a 0x1b344b186c917ee 0x11ac25a808f12c2)) (q (w 0xd0c008887d01ae 0x24aa047c85d00ea 0xd0c29381b70806 0x440478693011e) (w 0x31c6cf408f90ba 0x40e08182588687 0x6642e483b71919 0x2b8c1cd83950c5e))) (q (q (w 0x1f7c3a78a4d08fa 0xaac3e08ad30eaa 0x38409c419981ca 0x263c56b82ab019e) (w 0x37645418769044e 0x2e44b1819d06aa 0x23c0a98915091e 0x1c6209cc87d0556)) (q (w 0x1dac070866b1e1a 0x2bb40978129044a 0x3a74540896701d6 0x2554008889b06a6) (w 0x2582075c2ab122a 0x3ae43e80eb0272 0x3ac49582210331 0x3ae43e89550022)))) (q (q (q (w 0x12f42f5851f0511 0xa2c2da4139811e 0x258472e89630d92 0x21f44aa84650272) (w 0x23c0758945097a 0x263c2b2818c844f 0x2b4c4f5874712c6 0x251425e82271256)) (q (w 0x3ae43e808f01d6 0x16047f9843f17e1 0x1f2c3b58357035e 0x2e9404a8aef0e3e) (w 0x226c1fa8343012b 0x42f44b182cd0996 0x2f0c29c842712c2 0x4424784651ef2))) (q (q (w 0x21f40a9891512aa 0x251404780eb11f2 0x110c5838d50831b 0x290403487d70f8a) (w 0xe6410287a313de 0x211a0d7c35d1c86 0x186c0544205887e 0x2b14116883b00a6)) (q (w 0x104c2be890f088e 0x334429c8137057a 0xda4337816704aa 0x1374338808f0022) (w 0x200a09bceef0d82 0x2bc02c840719be 0x28c1ba40a5814a 0x28e150844700e6)))))) (q (q (q (q (q (w 0x2960c081830149 0x12bc358805d0789 0xb0c323864512da 0x2420584070b82) (w 0x13740a28657059a 0x59e45b8eef0bda 0xc60783ad17d9 0x195c40184cf19be)) (q (w 0x16c1164181828a 0x191408883050d62 0x101c2e082c30c8e 0x59c05281810816) (w 0x9c413580a31076 0x226c5f5813704ca 0x13742f68eef116e 0x23e432b8145217e))) (q (q (w 0x253c65e808f01d6 0x1f0437c876b115e 0x24ac07289450022 0x258202dc87d031a) (w 0x24ac02d80a38d16 0x258202dc87d031a 0x4e444d89630352 0x51402d801117ee)) (q (w 0x2fac15340a5811e 0x189c320869504ca 0x5642258e8503d6 0xb0429190b9029a) (w 0x1b3c2f585ed12c6 0x23c0a2805b097a 0x394457894f0cae 0x23e4052892b10fa)))) (q (q (q (w 0x29449580a301d6 0x16e43e80eb11f2 0x28e67d846d09ed 0x2b7c3c8834b0b4d) (w 0x195c05140a586aa 0x294c3c183a481d7 0x1f0c3e389ef12fa 0x10f429c857d0f8a)) (q (w 0x170c19a8a9311aa 0xfd451b85f30732 0x68c7778803129e 0x137436081651456) (w 0x194c48a89610ce2 0x3c342b780e28223 0xde45ce876b044a 0x1b7209bc2ab06a6))) (q (q (w 0x157a09ccea303f2 0x4e63f681390ed6 0xf1c54f84d31f15 0xef403389970f06) (w 0x1ab436f87c50f8e 0x1b9c06980e70272 0x24ac05b889b0222 0x2454008848f0972)) (q (w 0x42fc02d808f12aa 0xa841c983d8816f 0x3bc41d848d129e 0x33ec26581d70a56) (w 0x8447c81451786 0x24ac07f84651136 0x16c0d5808f02a6 0x8605b90bf0ca6))))) (q (q (q (q (w 0x20ec0a281d70145 0x1b9c50c88f9018e 0x8444d8111026e 0x4485f8653016e) (w 0x864a2805b011e 0x1d2a05bc5ed21b9 0x253a077c12f0252 0x88454040b7816e)) (q (w 0x4a6293825e8223 0x20ec47c814501d5 0x226c1ad8ea11f52 0x31ac40887730eba) (w 0x158c1e189631efa 0x148483d89610336 0x12f400882d10252 0x23c02d802103b2))) (q (q (w 0x16e1c98ab88043 0x2940b080650039 0x1f143ae871313de 0x67440985850f9e) (w 0x1963868774803b 0x11da047cabd08f9 0x1c244f78a5317ca 0x2d740b083c90e16)) (q (w 0x11dc1988afe814b 0x1c2c38789ef0f0a 0x23e0528075011e 0x1f1408a8a110afd) (w 0x224a052c6e502b6 0x22075c11516be 0x4a62b1831b0a3a 0x1afa097c2e90625)))) (q (q (q (w 0x23c0b0413981be 0x345c06a408f80ea 0x35623284bf028a 0x37820a6c37111d9) (w 0x24fa0acc355052a 0x9e20b3c8f30642 0x179c3ef81818cd6 0x2a5a0c6ceab13ce)) (q (w 0xaac03a8ce30e42 0x1e9c47241a38402 0x24fc1b98922844b 0x97e1b988f2844f) (w 0x1d3c45087110b8d 0xa2626e85fc84f3 0x34bc19388e31a2d 0xa2e25b82cd08ca))) (q (q (w 0x249212fc25f11d9 0xbf468b4295945a 0xa9e3628b210ad6 0x32ec3c881191fed) (w 0x37c1aa845d003a 0x23a4496896512b2 0x1940b0401d85d2 0x19621f8075016a)) (q (w 0x19406584091139 0x266434f8a0a8233 0x2a1463583850712 0x2d3a15ec5510cce) (w 0x37c032c07500ca 0xb0615e8919125a 0x256415583cb08bd 0xb46474895111f6))))))) (q (q (q (q (q (q (w 0x1a7c52981d313a5 0x201422180a50a7a 0x13444cc82fb11e6 0x199c6358ab3150a) (w 0x23a424782d11726 0x252c06f81ae814b 0x2e4c00e41af924e 0x218c44581ce803b)) (q (w 0x45403a8d050a62 0xf0425181090422 0x15dc008864f071e 0x4620e7c021096e) (w 0x128c15e83fd1232 0x193c0088075014a 0x73c01084b708ca 0x3412052c0210b9a))) (q (q (w 0x3a144b2811509a2 0x23f444087310212 0x28b40d18f13018e 0x29448e895300ea) (w 0x17343278465096e 0x2962bb80110042 0xd5403280df0089 0x44474825f035e)) (q (w 0x102444740458cfa 0x1d403280df0196 0x23fc1b9890a80cb 0x173402284a300ca) (w 0x11601080a50022 0x11400e82fb0581 0x760528011091e 0x116497837312a5)))) (q (q (q (w 0x842e680a5003a 0x19628f8416803b 0x1b2c238893f04d2 0x840848874814b) (w 0x1960db80648213 0x11c40528f130212 0x29601084b7071e 0x426189821311e1)) (q (w 0x32424f8e771931 0x16a45d6887b07da 0x1f5457d88950402 0xbec3b9872f0de2) (w 0x31ac0ac88111016 0x123c03a80a50d56 0x192052c0210022 0x1734052406588e2))) (q (q (w 0x1c2052c01d0042 0x1c623880210a42 0x162c06b82791755 0x80403884011102) (w 0x254c03a86d103e6 0x842e680a51292 0x4e44924071803a 0x32618b8870814b)) (q (w 0x106438f81b1111d 0xe5c14d829d0e9e 0x1fa439a8fed181a 0x3240d580d708a6) (w 0x294100837311fe 0x12ec791812f05f6 0x17342478075044e 0x2c5c44740a58d96))))) (q (q (q (q (w 0x31ac408877315f6 0x1c402280a50d56 0x4401085cd003a 0x1167428326803b) (w 0x1c600e85b310c1 0x19442f81a91085 0x74430807110aa 0x3fba032c0110042)) (q (w 0x1c6428835d033a 0x176a052c6391fd9 0x1b44052846303b6 0x1c442a84bb05e6) (w 0x1cbc3788ef71042 0x1944288fd30fb6 0x7443088570402 0x7601080110b9a))) (q (q (w 0x31c05a8a2d127d 0x39942da83270a72 0x17341668313054e 0x1b1423284b71642) (w 0x1c645d88ec80cb 0x1e9c3ae86f1040d 0x225444b821f1c86 0x29606f82ab1326)) (q (w 0x56c3e281170399 0x15a2064c4d10dca 0x32426880db0196 0x32647f892d111e) (w 0x8415984dd00e1 0x1c4052825e80e3 0x742e6806511d2 0xa52038c0210022)))) (q (q (q (w 0x1c40b286390a32 0x8400e85cd00ca 0x249c06440718022 0x1734038841d119a) (w 0x8400e8065091e 0x104c13a40718022 0xc00782170a4a 0xe430a860d0c36)) (q (w 0x31646208641134a 0x17ac189842305fa 0x8f42b283030cc6 0x173411384bb05e6) (w 0x193c008806500e2 0x3e010801d0d8a 0x254420852b0fe1 0x14e442a80c707ea))) (q (q (w 0x39942da83270012 0xa24153885f1086 0x2c842e682cd0626 0x24c3628465096e) (w 0x3f94581403990b2 0x1f6c3ec86f1149a 0x21442e688571fa6 0x4400e800f0072)) (q (w 0x7447e6400f8042 0x2f0c7428003063a 0x12fc32784650f7e 0x7bc4b2401d828a) (w 0x9b431487568073 0x12b425785390766 0x2252032c2210556 0x2bdc19e40719fa6)))))) (q (q (q (q (q (w 0x3268718bbe814b 0x23f444f87a512a5 0x7208bc5cd014a 0x44444f401d8b9a) (w 0x15dc00e80a511fa 0x1b2c16281168233 0x1f540384117897e 0xdc4635819d1016)) (q (w 0x46405280390b9a 0xc3c3e94039822e 0x31c862883f028a 0x4dc3738a1911fa) (w 0xe44b2892f113e 0xe625f8119022e 0x84c0b581730089 0xbcc2e686d103e6))) (q (q (w 0x11623284bf0c9e 0x24fc0818d3300c9 0x3ea43aa8a331b6e 0x224c00e835b11e2) (w 0x193c23280451292 0x149c2ca401d897e 0x1f8c142893f12d6 0x1d543ac8a3316c6)) (q (w 0x173415583551f52 0x77430f851280cb 0x3bdc41580a59516 0x8047e987db0e5e) (w 0x19447888ed11e6 0x12fc36582c50b9a 0x17340d4807080cb 0x202c0ac87d5029a)))) (q (q (q (w 0x7403286ab18d6 0x30c40b640658072 0x51418780a10226 0x1c1c41f88fd03ba) (w 0x1f6c100872f1dee 0x25242e6876712a6 0xe400e8065125e 0x254200ec717097e)) (q (w 0xe6110889d0192 0x79c4f385e70301 0x44444a8201218e 0x21aa032c2ab0072) (w 0xfd406380ff012a 0xc0c00483270a72 0x1dac1bc83490ad6 0x23ec44488f30ebe))) (q (q (w 0x354144806505f6 0x54c049848f08ca 0x7416685cd0d8a 0x66443b4065897e) (w 0x32a2038c94b124a 0xb0c30080711e66 0x24203852f1e5e 0x1b1432784dd0566)) (q (w 0x1c611082cd0b9a 0x24944a881371129 0x431c0c68038812b 0xaac03880950402) (w 0x12fc00e85cd00ca 0x26a426e80228073 0x5b41fa80850012 0x814656814307be))))) (q (q (q (q (w 0x1e045268ee30146 0x1de43ec804b03ae 0x8040638a711056 0x22bc34b8b191fa6) (w 0x54c049864f11e6 0x17342bb82cd0e2e 0x123c17d84bf003a 0x8e0328039029a)) (q (w 0x224a01cc4bf0589 0x1b1401c80450ec6 0x22bc0728874808b 0x2415f89230a5e) (w 0xb3426e82b3001a 0x982032c4bf008a 0xc0c43b82a10692 0x360c2b2819b106a))) (q (q (w 0x114492893f02ce 0x19425f85cd0d8a 0x32740cd886a80e3 0x1c45da814d11e2) (w 0x8c02280650d56 0x3c00e86c50072 0x226a007c0110042 0x1fc70640119e42)) (q (w 0x86578889a803b 0x28e438486330bbd 0x3c49c81212082 0xe64c780ba8047) (w 0x24e2022c2b51b11 0x251442e800f0646 0x2d142bc84d080cb 0x23e2038c0751a0a)))) (q (q (q (w 0x282477782b50002 0x155c4e5896310fa 0x147c42e889b0242 0x24e44b080650dda) (w 0x1d4046407f801e 0x3c49c83b900fe 0x3cec164407f90ba 0x1c2c3848a331312)) (q (w 0xd9c641408d82ba 0x226c09089ca812b 0x286007893910ba 0x8e42e80231135) (w 0x1adc01986771005 0x3e8c1a4894f03e2 0x2f6c41d82a106ea 0x8c06f892b0a42))) (q (q (w 0x23e432a80a110fa 0x28cc5b187710072 0x1c2438787110d92 0x3c845e889630e16) (w 0x255429c80751136 0x19442e800f1272 0xfc444d402380fe 0x8c42e800f1272)) (q (w 0x2582011c85d00ea 0xd843bd40338022 0x20143a387c30d02 0x19654c86a08073) (w 0x37ca03fc5430651 0x2f22050c073088e 0x2b6205dcdd713e6 0xa8467b407980f2)))))))) (q (q (q (q (q (q (w 0x161c56e40c9888e 0x183462240d58a02 0x1b04338865d0d66 0x7fc4c485ee81cb) (w 0x17e43e1812b053a 0x306c5cb8e111b5a 0x40e2a285010b0e 0x41141c88acf04a9)) (q (w 0x31140a7860f1dde 0x19c432a90cf16ea 0x5a2088c9fb0d82 0x444072834920ee) (w 0x14cc495810312c2 0x151457888f90caa 0x42fc4aa89151136 0x24e2081c00f1272))) (q (q (w 0x8647c800f0042 0x4c2022c52d0089 0xb1c26b900f03fe 0x1dcc378898906f2) (w 0x4c2089c7cf0f86 0x1e3c4c48a331fa2 0x318455f87690ed6 0x151433481130f32)) (q (w 0x151458a87988227 0xa741da8a1a822f 0x26241bf84930536 0x45c3e787c30ee6) (w 0x18cc156899909fa 0x151433481130c5a 0x1144b0889b0227 0x24e485f8955122a)))) (q (q (q (w 0x84081887d001e 0xa7410080e28207 0x36b42fc87c504f6 0x1bac27c83f315ce) (w 0x24e4081892b20da 0x8040a540e3801e 0x265444d41039606 0x46670186ea822f)) (q (w 0x5a464981bf1889 0x1954072811106d2 0x446658900c81cb 0x275c23a88391f39) (w 0x4be1dc845b0f62 0x167c2d285610899 0xcac5d781a48263 0x1954233867709ce))) (q (q (w 0x255448a863c826f 0x3c49c89630dd6 0x13c04e41399136 0x2e5413280891742) (w 0x1da2044c1c50382 0xd6c15083752066 0x24e40ee889b1076 0x38c4a28023001e)) (q (w 0x24ac5bf8032813b 0x27400789390a66 0x38c4a2887d12c6 0x7412040338046) (w 0x88c10e87cd018e 0x3bdc11d81f903fe 0x1d0c556890d129e 0x1dac3b684c31466))))) (q (q (q (q (w 0x2454299837f1256 0x8c007893912aa 0xa8403980e3128a 0x226a00ec87d0066) (w 0x1d0c396409d838e 0x147c376414b9f46 0x12c45f886f282b3 0x8ec222821d1f96)) (q (w 0x1e0c556868507a2 0x8040ff8393132e 0x173c131876b0eda 0xdd4546863f0cca) (w 0xd2435982570866 0x159c0f8860d0cde 0x245462b889b0832 0x8432a86c912aa))) (q (q (w 0xa8403989390772 0x2584274887d0066 0x38c4a2801d02b2 0x274495401d801e) (w 0x3c49c801d013b 0x42640f5401d90fa 0x77436484c31702 0x7441d809d02b7)) (q (w 0x38c4a280231272 0x76007803310fa 0x2dfc4b08bb91135 0x740ec800f1272) (w 0xce01180e3128a 0xcc04ec1391255 0x13dc243403392c6 0xfac00281410392)))) (q (q (q (w 0x130c23881d90356 0x15d2002c0ff1476 0xfe407f80051302 0x8c00e80210986) (w 0x38c4a28457001e 0x16019883b013a 0x24e400284e90105 0x3c0ec85cb12c2)) (q (w 0x8c0718945003a 0xe640aa400592c6 0xee484f40339f46 0x10f440186770d6e) (w 0x7d436485a11ec2 0x7e40ff87148107 0x1bc41ba8ef70476 0x25a43d987730e5e))) (q (q (w 0x1694261892b08b6 0x20c29c909908a2 0x255448a80730542 0x1954364800f1272) (w 0x76400280211136 0x8c0718945003a 0xdac56283e48107 0x5e402780a7054a)) (q (w 0x22c0448f7d02f6 0x115c5938a8b1006 0x172c0fa80831076 0x1b24007802303b2) (w 0x2514010801d000a 0x2dac641402381c6 0x253c3b581f70be2 0xa840198375151a)))))) (q (q (q (w 0x24ac22d84e900e6 0xd2400789390a42 0x183432a86b303e2 0x1b2429290990cde) (w 0x8c83d8021000a 0xce0718945003a 0x19bc01986bb1075 0x8c292907b2132)) (q (w 0x8400e80050d92 0xdc2002c0e3128a 0x7fc030401d9de2 0x8e00b88528043) (w 0x2a7a019c0491275 0x1db2024c4fd0886 0x3ae44bf4061810e 0x2142041c121168a))) (w 0x87829a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1139536065151549495),(2,2031669),(3,1148557008570081332),(4,14631420108),(6,140204712927447),(7,1761333),(8,136347965694039),(9,1121520017173307552),(10,9798992004),(11,14362550358),(12,8412679162500887019671),(13,8302003220901925413017),(14,1153058406086680660),(15,84634842762101855451463685),(16,3556974597),(17,14362001432),(19,963825851366547481),(20,515044718533180521813973803150),(21,972895731307323525),(22,68010194893609953062494260),(24,1783483730447704108),(25,136903559970902),(27,9187446939737511731252),(28,8356662278590126149701736159658030),(30,563005485268770893),(32,9150157071045102067737),(33,139647641436169),(34,1148557007496077469),(35,1148541614803321047),(36,563003284903215112),(37,228702982275079),(38,53332153065480),(39,7674638256168252833927),(40,9076770979996406718599),(42,76775866167856072209104948),(44,1630351),(45,887262459080605704),(46,9076694405056833142919),(47,1148548762098712766),(48,97019986764748084679671833),(49,1612358492365643846),(50,38387896273766103323918406),(52,53332488609860),(53,1072094461326919092880244154386),(54,107900540565259576305491993),(56,37782510959187913299140630),(60,1116976830026489993),(61,9334881261495541506100),(63,69825498636350),(64,15385147562955544698897),(65,5192853998051395513750300639043592),(67,1121512861085384728),(70,3209972173351084523528),(71,4058761128359841964052),(72,3019964421),(73,548888),(74,99141178536900011668201497),(79,9150589411110294855688),(80,53332622893073),(81,4990007617580948678108949639233681),(82,77380587521266242058133649),(85,8302030245798761136152),(90,436900847075663892),(91,9335169514413761994852),(92,1148557009845149909),(93,6510329873),(94,1121518367771648213),(95,97020208170713515223670809),(96,572017629976780838),(97,564567156877839405092045103261),(98,968374535534575763),(100,69825498177553),(102,309517049934625066598818832409),(104,136351656370258),(106,4612122919274128392221),(108,881489781753644313157145493540),(114,1148557009845133495),(116,117659958190103),(117,67705417387139426523750408),(118,1026874047126208537),(119,14647012062339440762884),(120,9076626847212118368308),(121,77380587534781988810170556),(122,309517049787042104611669819408),(123,7342524797000770191494),(124,117107988783156),(125,7969700589106730508421),(126,86321931657268),(128,9076694401206528942132),(129,4612140932572992127029),(130,117108257234996),(131,47833453879318),(132,616568496361158390695785316405),(133,117108525670452),(134,117107988668468),(135,633902377437122858406795944022),(136,20771337599840442171142082630437232644),(137,37782843009597785174876191),(139,1116946040076558391),(140,1116946039740997687),(141,423386195674996755),(146,139649050722388),(148,8449622218285310992597),(151,172881056532978000370051249329651201490950),(152,77380661308244735986761873),(155,631417732646377912245062918300),(157,16980295766),(158,123159664861280),(165,66498890031566696659419144),(167,117112150016204),(171,175936222781526),(172,1139547060267884758),(173,9408956494008812773521),(183,1148554808673902644),(184,138548733771828),(186,1148557009911996468),(187,563003285842878534),(190,3691241489),(191,9335065933273747882199),(194,64986551926765506207555719),(196,75263602223817844864352308),(200,34086538346513),(202,454902049835106329),(203,68726255484973),(206,69825498357791),(207,69826370789414),(212,69827377725471),(214,9298113859840010592280),(218,467994533489602041545992814728),(219,1139534415213011101),(220,138555177050236),(221,9372081013107238641757),(223,1148557007093473463),(225,65289853400915678606860438),(227,391859900382437405),(230,58488567378209363040694953371949539346),(232,1144037465621504206),(234,96718751519596099962241090),(241,9335020892328060756020),(242,26297272739304389954666513),(244,8458527413569567915109957092343828),(246,1139534415213011092),(247,1134976933408022581),(248,140202833731774),(249,1153045214095122592),(253,1052287118282538769173042528322),(258,180326417162308),(260,849264951839736404089586155586),(261,125905692565556),(262,1130529414310109317),(263,125905155432500),(265,1121531562246709432),(266,125355869642884),(274,130567899642501477490130950),(276,71938096854073946101915783),(277,572024229395677263),(278,11678310534),(279,12215181446),(286,1148554809278431447),(287,940872212478506147679471943739),(289,138551150108828),(290,1013428127953821748),(291,1860056472475123774),(292,69824827285535),(293,572010484829167636),(295,959370087005102132),(296,314468810091793610395690967065),(297,4686035998007800291353),(298,12483674284),(300,8449581681490282053765),(301,54500903685641503329832620768769548306),(302,14020966716627682312237),(303,8412670160791740522521),(307,1139548160517742812),(311,8449410521610939695156),(313,1153060607593136180),(318,693278461670276506360238825497),(319,68727664844845),(321,193520556818511),(323,126941269622481847775969294),(325,631424684080498639506322423956),(326,1121514517064769683),(328,454902048962773000),(335,69827176546359),(347,12282388532),(348,842263300809064500),(349,12013690932),(357,8449577176787116400692),(358,140202431152343),(361,101716839276596),(362,53332153065494),(363,103916265316404),(364,103916265185332),(365,101715899752500),(366,9445854480808056922164),(367,846777896962129972),(368,1130506872912248884),(369,828760198978109492),(370,846774597487591476),(371,1477234009930588168),(373,1603350193599430733),(374,247718872306884616),(377,136904298946775),(379,391859900382388246),(380,2924897),(381,7181353014),(383,4990007617582904154594447344156804),(385,9445881505704557863102),(387,3579082707856200441864),(388,3959873558),(389,101717107744820),(390,136901614297140),(392,136901614051380),(399,391851654179446806),(401,136345952116761),(402,65289853400911828973822004),(403,68916815471344631917691028),(406,7822122132365992763416),(409,139100906020916),(411,103915459944500),(412,77380661308244186030014624),(413,139100905775156),(414,819724957679796277),(415,636377653827542561888771711028),(416,4612235513113439019090),(419,1720444885033271351),(424,1121520017039089871),(428,210015244754991),(430,454914145603846164),(431,1878070867561734170),(432,114860939934234693262360653),(433,572024229663793199),(436,140200551833772),(437,12483698833),(438,36874525160252847302107165),(439,17047216310),(448,1013430876867567812),(451,5192923327529778987907505672716340),(453,8302034751047588880529),(454,9408961009154117541940),(456,1868003),(462,314474552637028750722156970008),(463,121510330744989),(464,69825297047590),(465,99143871148965503038455812),(467,262463237929012188375112933380),(468,1135007169977704473),(470,116561924366468),(471,125358017388676),(472,1677885457),(477,51682885181447),(486,572024229395660831),(491,1720550988039823407),(493,886458768956150412174258790438),(494,25703735343),(495,15053020595190753755202),(497,32704756627650309536322462834097046303399110295556),(499,210563859497047),(500,441400597741297671),(503,14906365385719610220582),(505,1585320401457307733),(507,4612235513113841410093),(509,9445881507353825239200),(511,1711436586065436741),(514,9408852905717811847220),(520,9445746396616023285905),(522,436900846740611092),(528,93695662009130803884376068),(529,1148541614467506348),(530,519972560685190730473846523740230540312606),(532,9445881522749001277492),(533,1878069770600488980),(534,1878056575655247892),(535,7637744768020833730696),(536,9187491979584290922641),(538,75263602088707107264299143),(539,170980635361335),(548,1026938377012428825),(564,5172628534898698727898039652106374),(567,77078171616918100075774004),(572,1148557007630352436),(573,8412688192238989238404),(576,1445725305213214751),(577,1139547608680996916),(580,7674683292164526555269),(581,59490174161320031505381478597382406210),(586,1135023664799686749),(587,1139534415682797773),(589,20771337609744868847694392131647168537),(590,77078208505924642261098548),(591,195719848542213),(594,4161060881),(595,123709689569484),(597,999917878962077846),(600,4021840609816753848364),(613,1148554259388358860),(616,1265580221278158914),(618,311998672558412938778761150472),(620,959367336950964276),(621,32946918338680239438708780),(622,140204712845519),(623,9445746396066468855963),(624,138552828133500),(625,1531279404482338836),(626,968358592548855860),(627,9408852908469007302810),(629,123159664394264),(631,119995037618713352267341849),(645,34088081891348),(646,9076811514592278274198),(647,9076766458802043297844),(649,139103322218702),(650,123709890871453),(651,1139532216055480524),(653,123709689569486),(666,9298113876332685008950),(667,9408839394920943370390),(671,572010484829167671),(678,9408668240540165390388),(685,2150173131189928875084353894891550),(686,479138510115790575144742763362909294182430),(694,55531176370198),(696,9408979023553499947060),(697,1026939476591665204),(701,5192853996842175082208334248607768),(708,1139534412393979956),(710,9445872513896452309044),(712,138546787024920),(713,1013398437380734992),(715,16912449632),(716,314474553005963631645182869548),(721,77078171598925143385284753),(727,130307430326404),(728,1540367426364620822),(729,684616968858673176),(731,1121512867729408024),(732,1117010915356762244),(733,1139547610023633080),(735,1153060607123234868),(738,108207052182773762571419671),(744,139100905914420),(745,1585335794821455903),(748,37782843009596685663068185),(749,77379554472072916932067488),(750,9335115471767049961629),(752,169331569106994),(756,454911396824793124),(762,824226905019629593),(763,1148557008301629623),(765,58830650654773),(767,1121500773102043188),(772,4685896376522069377071),(773,1648386740299874350),(777,139654017433774),(780,64683287120872365655007240),(782,1022615853111144956078341013526),(785,66498484090637877402304657),(794,69825498374175),(797,136347965382711),(798,314474552821451150513767096351),(812,51177427983607004462928266602653728772),(813,9445746397716004708497),(815,9445881522749001416924),(816,12819341489),(822,1333125416642519048),(823,1153061707239055532),(826,74356280539203979342659716),(828,7139717697535322519705594347487263),(829,1144052860663316666),(836,9482766002593492795444),(837,68725181423645),(838,9408807852128613900340),(839,968391031631585332),(849,633902377916765230322813534356),(850,1139536614907371733),(853,138555176222816),(855,563017030140936221),(858,1139547610023641143),(860,1153061708313116862),(861,77380661411830275591479441),(862,74961592143371466979074180),(865,1148557008301678808),(873,51509734987504993588304749965982449668),(874,1878069770868973653),(875,9076766462650870865972),(876,572017632124321840),(877,3449113),(879,1823994134176776196),(880,1842008532686258180),(883,563000536660877332),(884,116560514154520),(885,8322211925),(886,139104865665236),(887,940872213290207926766048493612),(888,3547445),(890,1116922946707988488),(891,1153058408099946548),(893,3481873),(894,14352044320389790793794),(895,980554901272097694702830632989),(896,436900846270709768),(897,34088081997832),(898,2629943),(904,3514649),(905,3547417),(907,136903627317395),(908,262463237744553761983627837444),(909,812120705626226031228701163538),(910,1026920781068017692),(914,4686022481711024300057),(915,1148541614467678398),(916,5192923313017946177983409226416136),(919,3547433),(920,68916741670855888661094548),(922,454892702643945480),(924,1783483730447679532),(926,846777896961876020),(927,1842030525603495980),(928,14942340130748496445506),(929,15385575468153338372149),(930,6896281736338326593711902633959430),(933,1787965337157812228),(937,1121499673590530100),(939,38387896201690914952200230),(942,3547447),(943,15385557452099655868469),(946,1116962534965649500),(953,3547457),(961,3449161),(962,3481929),(963,3514697),(965,968374535332282392),(967,14610298737421724516418),(968,69825498570814),(969,237503035220047),(970,4612068861781056102408),(971,262472305868950137102397882384),(972,871606506334640337183002083359),(973,9408960997608440389684),(976,8449568153646620778548),(980,9076874545743393079471),(982,1148538315932352583),(986,1153060607526371541),(987,609133602681357536392912240786),(988,8191327264457878585478),(996,572025878461530160),(997,3514721),(1003,3481957),(1006,3557138440),(1008,3449191),(1009,3481959),(1013,20771337599837721755763337266649415684),(1020,30528956037008634526957604),(1021,229254952943669),(1022,762603103169222970812622077958),(1025,136354073264332),(1027,3407934),(1034,1116993323170717828),(1041,9187505487084369928276),(1046,1135030266232430748),(1051,1878056575789867028),(1052,188025011920983),(1058,572025879535558743),(1062,1121500773101920308),(1074,1585336894333091871),(1079,7748194943146652653865704089813023),(1085,162734499274760),(1091,819724959559114806),(1105,5608382224286366793752),(1108,1585447395251560456),(1109,1612468993082908740),(1111,55531041890324),(1112,75264044945690457300566068),(1118,1416267479735343653366147573712757497094455325),(1128,69827377741886),(1129,1677901841),(1132,1121517267924459716),(1133,154489773064237),(1137,100065759912069),(1140,1491011),(1141,77380661308244736188547232),(1152,1144039658134085701),(1158,1148541614803321039),(1160,7932928714642998607924),(1163,136349240836228),(1165,16710983780),(1172,14647012049144898576388),(1179,15089828501747556081668),(1190,1477236209624916038),(1197,1819524075560099884),(1204,188022797295698),(1209,1720444885033271358),(1210,14093884498192558907423),(1212,29059178551),(1213,1720444882952806462),(1214,3416421),(1215,3468379737509561810952),(1219,9408812373322977894598),(1220,3383639),(1221,2810185),(1222,423386198292217864),(1223,3383607),(1227,3416445),(1229,1612476688926122063),(1230,4612235513113774637133),(1231,55011880739633654970171446),(1234,1153061708313116883),(1235,238710573137821704),(1239,1860056471401062422),(1241,4612172462716038299684),(1242,1130524467246309524),(1243,77380587570808037050065044),(1245,7969952822022145908869),(1247,9408839395470833500310),(1248,3383679),(1255,8449599695888791535749),(1256,1153060609405583580),(1261,77380439947315850935247001),(1264,136904298651801),(1265,110629920931002779878080558),(1267,4612235508163019161636),(1271,3416405),(1273,2892097),(1274,1261038134314082312),(1275,34088417640484),(1276,130870905923706623824855065),(1277,140204712829133),(1278,124825501864207505133060100),(1279,1396185709043703846),(1280,436899197472710678),(1281,623997043697243934864904462492),(1282,1720444884831944759),(1283,119687567306504960343580738),(1287,1860020734655873062),(1291,1153060608666992819),(1292,6510313489),(1293,262470492037476332793191841836),(1294,1153058408905760952),(1295,1153058408301518900),(1296,1139511871331786804),(1297,959370087072161844),(1298,990910129816936500),(1299,1013430326977044532),(1300,9445746396616225054880),(1301,1139547059999326365),(1302,55528894177300),(1304,1148557009844887604),(1305,3416373),(1307,1153060606586618013),(1311,2150158270771006118226982751887364),(1312,3579082728199984545812),(1313,9334881264244320534580),(1315,572024230267830320),(1316,29140413972516),(1318,3514709),(1320,725163659088871452),(1321,3383655),(1328,1878047778421514260),(1329,1139548160047980764),(1330,1139548159778988084),(1332,21475876911),(1337,572025878663118940),(1339,4686035995256873697318),(1340,1121498015665127448),(1342,1396185707164614694),(1343,3375166),(1345,69822679760934),(1346,69827377725502),(1348,1148557009711014095),(1349,9445746396616224612497),(1350,4161044497),(1352,684600476050317336),(1354,3449175),(1359,436899746759098376),(1360,4612140932573394804818),(1361,193520556695583),(1363,14647975849154721341465),(1364,1121496923536261172),(1366,3449129),(1368,1121517267924459668),(1371,69827377766431),(1373,12618144956902162448454),(1375,193520556761167),(1379,1603336999258325045),(1381,8117526774611486359576),(1384,3514711),(1386,3579082729298824781846),(1389,9334881264244320411700),(1390,3579091739247999860806),(1392,9335160511064878801074),(1394,2891838),(1395,53332622934078),(1396,1531274456545656883),(1397,68912461503748352097534007),(1398,563017030140674077),(1400,47832447229983),(1402,68727664902206),(1403,8523276341),(1405,21475876895),(1406,195720318328917),(1408,14228693133),(1409,1531279404817883218),(1413,18790686740),(1417,180324605132825),(1418,176477925204050),(1420,1026920776303419446),(1422,846777897297674292),(1424,1153058408234655928),(1426,9076626847211917049908),(1428,7969952822025031721012),(1429,968391031027605556),(1431,1878069770264944708),(1432,828760199582089268),(1433,141303955308668),(1434,9335065901383682261044),(1435,609123930094064865856405094487),(1436,76169374120717993496444980),(1437,76775866172376164510892084),(1441,9076626847213594787892),(1443,9335025395928627650612),(1444,1032498819066385770107799896116),(1445,391842307055493139),(1446,34086538362897),(1449,1396149973036556313),(1451,8412165687813412691976),(1452,1585335794821480533),(1453,2287643984011888607240),(1454,3394583752915957219336),(1455,4685689184548448026632),(1456,108313439338637),(1457,3481897),(1458,572025878663102495),(1459,1139528367697231896),(1465,1396146123605008409),(1468,1860039978256883743),(1470,77380439906752664272273460),(1472,9445746394417000456352),(1474,122414069709916001290829830),(1477,1153058408234164276),(1478,940931148534558578333876600898),(1479,9335065929424986906676),(1480,3221430294),(1481,69827377725495),(1484,9187437916044307701812),(1487,9076770979996205498463),(1489,208915598639155),(1491,1153060607593127988),(1492,819708464334290969),(1496,1139536614906896436),(1497,262463237744567264536642625542),(1499,1153060607525888052),(1502,65288783381669163299807284),(1507,3579082729299630407711),(1508,2621457),(1509,2924825),(1510,1031424930250530868),(1511,14093884498192760496183),(1512,153937466613785),(1513,34088551841814),(1515,972895731307806868),(1516,360326454774497288),(1519,4685720713594532995080),(1520,162730942447641),(1521,175932062031896),(1523,1860047125082587158),(1524,6715317487940734992405),(1527,9445881522747390451764),(1529,3137895),(1530,9445854497301537136824),(1531,1148541614467752086),(1532,117657945956485),(1534,1139511321576022068),(1536,9408663727593414115380),(1537,1117010917370028164),(1539,5838921753),(1540,53332152672281),(1541,9334881253798960111668),(1546,572025878663102551),(1547,1860056470931103766),(1548,8707894651364685422644),(1549,1585335794821480477),(1550,1153060607593242676),(1553,9445746394413442785361),(1555,65289853518024663893180468),(1556,9335065929974743187604),(1557,9445746394417134690464),(1558,9187437930889862127668),(1562,1720444885033271343),(1563,9076811516241478590614),(1565,950360687451996212),(1567,1396163716931960863),(1571,8117540287063797243956),(1572,196819964059686),(1574,3726679199885631471647),(1576,1139534415213011132),(1579,1117016417478811854),(1584,193522435891277),(1585,4503229787094710572013413173723188),(1586,196819360079910),(1588,1121520016703037492),(1589,208915733127260),(1591,954848893111279751),(1595,824242854582845526),(1596,9335174023513430990996),(1598,1720444885033213983),(1601,1130533264211607716),(1612,32038969451238373051219972),(1613,14942245541958624911366),(1617,1139540462862303411),(1618,1130522268155822230),(1619,153933574250501),(1620,196819964174391),(1624,14647106643980540108804),(1625,69827176415294),(1626,69825498636343),(1627,69825297104955),(1628,4686035998008270356542),(1633,1585336894333083677),(1635,9445872500154771898583),(1636,1585320401255964703),(1638,38386973855492675073204244),(1643,169328750534676),(1644,16644038719),(1645,360325355262885896),(1646,63473212927221098099327446318045315116),(1647,1148538315932745878),(1649,454900949451046920),(1662,1477236208819634201),(1664,68913457641418787041517576),(1666,18790686742),(1667,122408425186410819356295234),(1670,25503432811),(1672,1139536064413335652),(1673,208915598639163),(1678,18858631199),(1679,1139547610023649464),(1687,8412688192243149996164),(1696,1153060608197230779),(1698,1878069770868924493),(1702,572025878662799389),(1707,168797668231353639991157475904853425307652),(1708,454911394677309448),(1710,210015244607582),(1711,3020193800),(1712,1878056575655624781),(1714,9408852906269715611783),(1715,21475319839),(1716,1265581320588156950),(1717,1031444175731146949),(1719,21475876923),(1722,108312969494662),(1723,195719848296484),(1727,9445872501802562715780),(1729,1148541614467260561),(1732,140204712886460),(1738,972895730300797023),(1740,534854480019500388186961190964),(1742,34086538346504),(1743,623989487689483388551901184148),(1747,76472970819351584565772492),(1750,53332622934064),(1751,3579091739247865643028),(1753,1010196854899879905402200621122),(1756,222108462825521),(1764,886403153018297812336559882306),(1772,21475876919),(1775,945824577910232236332455313452),(1787,53332152868895),(1788,3579091739247999860758),(1791,1139547611432943800),(1797,8153897781426362400790),(1799,7969822190145161560199),(1800,4612122919274464075798),(1804,454915245585653845),(1807,1139528367697477686),(1808,170981440921655),(1809,1153058408905498777),(1819,196819360079927),(1825,1531279404817883156),(1828,563003285842878486),(1829,1139534415213011077),(1832,990910679573217413),(1833,572025877857493021),(1837,175925551824927),(1846,572025877857550365),(1852,9335178530960543547549),(1856,1121532105357451289),(1858,9076770979996205965462),(1872,21475344401),(1877,1878069770868981813),(1881,20871307295),(1887,1950128461331185702),(1889,9371513496330056687701),(1907,68010047175511386971357332),(1910,7932955736241568268438),(1911,140204712960220),(1914,1603336999258464292),(1915,19864518673),(1919,7969880750134456926341),(1921,1148557009912447198),(1922,981897982155882520),(1925,1261089810957910024),(1929,454892701368918024),(1936,69827377684511),(1937,136904298913976),(1941,8301827550826086908040),(1952,1148554809278390456),(1953,188022327025683),(1954,4685864846374794895368),(1956,196819964174423),(1957,9408979012556504359090),(1960,188022327492630),(1966,1477264250325483588),(1967,215421516141055859897210675204),(1969,1139534415213011140),(1973,21103644603738430964414112925221240876),(1976,1261055726500126728),(1977,193520556818509),(1980,119311306506264),(1981,1121515609998917656),(1985,222122824515639),(1986,32039854985043497655418929),(1987,15238406781245405315094),(1993,67103352950413652806238343),(1994,14027382918),(1996,119687567288493311217205314),(1997,5132036476173130536090726915252366),(1998,32039855016569794759639046),(2003,193520556679197),(2008,21475287087),(2012,55531511930965),(2013,227055460081702),(2019,1860056471401324606),(2021,32038969428724223540781060),(2028,15238406759255642660902),(2033,1540278906819698695),(2035,1012738318503120915942388940804),(2041,2621485),(2044,14905446623357811671084),(2051,169328347815956),(2053,9408695262138332397718),(2054,119688268305299409180672066),(2059,180325745983495),(2066,1878056576125411410),(2072,180325745983513),(2076,1860109799929938007),(2077,9371617095063800545304),(2078,725163654659670032),(2091,15089819494548301324294),(2095,55531176124469),(2099,1116978479696093205),(2104,702645110458007573),(2105,8264843990133075779605),(2113,9445795929614452129967),(2115,136345280765975),(2118,8412165710906781261906),(2122,136345280520215),(2123,154487222845462),(2126,14093997089284835434520),(2131,13208310161772162367511),(2132,2535563671855448907461402672087084),(2135,100061396803607),(2136,16710926366),(2149,180326417072145),(2151,9445881522749001294014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752987 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2264218e231111 0xdfa045c5470455 0x13f40f4809d8536 0x1c442688a330ee2) (w 0x269c0b081f90e16 0x2242053c075145a 0x24d427e84ed0936 0xcc03a87dd1206)) (q (w 0x2b92071c00f000a 0x341444881cd074e 0x32c3ee80e309a2 0x240c03a8021014e) (w 0x3c0028033126a 0x1d7c3b58156814f 0xcc26085cd1266 0x1449080a71262))) (q (q (w 0x115c08740e3801e 0x14840a582a11062 0x3c00284c10da2 0x1d4071893d0c32) (w 0x24c42e689330402 0x3c0028921014e 0x11c42e68448814f 0x29e0078005014e)) (q (w 0x3c0c32f860d0a2d 0x2222071c9fb0c9a 0x1d460383b91e8a 0x2ea209cc0a7021f) (w 0x97a0a0c0a7180e 0x23f432685cd0212 0x54c0028141180e 0x12084c139014e)))) (q (q (q (w 0xf9c6ae41398b9a 0x22520a0c5d50bae 0xee47a2814d8272 0x281a0aac0a700ea) (w 0x1d2c818883900c6 0x36c3c487b30fce 0x28b45a5806b0446 0x1d40aa82011ab2)) (q (w 0x22031c0a70772 0xd3c258406b88aa 0xffc1eb89730cda 0x1cbc4cb881d0d02) (w 0x1ecc3d58ad10ee6 0x199c1dc898d0932 0x25f4563890a82ab 0xe2481887810b9a))) (q (q (w 0x55e00280a70706 0x55c03185fb1235 0x18e05380050772 0x1920aec5cd1045) (w 0x1962a98603077e 0x1df437e84611fcd 0x1e147a183a30eee 0x1c3c221843f1312)) (q (w 0x840b08bd90e12 0xee403a80d7145a 0x1d4038897e81af 0x18c09c895280e3) (w 0x302444b80d682cb 0x11443b40d7814e 0x59e084813912a2 0x1244cb8d0d07bd))))) (q (q (q (q (w 0x24dc3be83a30f02 0x5dc0388021009a 0x59a010c0750cfa 0x29c1dc802101ae) (w 0x14007815d02ca 0x3f2c2f040218212 0x13639786f110f6 0x1e243f382e713c5)) (q (w 0x36c37087f5009a 0x28b45a5821d0446 0x8042d48d590bf6 0xee403a80630042) (w 0x29c604888b014e 0x1362e689528043 0x1722038c1212161 0x3d4412d862f0502))) (q (q (w 0x26245298be70f0a 0x1c3c2aa854f0196 0x2f444bf808d0e12 0xee403a814d0242) (w 0x227a046c063014e 0x1b4426085210106 0x4c2041c9491102 0x52c15088250b26)) (q (w 0x224c43184c10a42 0x32e00286c500ea 0x135429c80e30d55 0x1b14065812112fe) (w 0x16b478988230106 0x424002800f011a 0xee4010807500c6 0xbda010c157014e)))) (q (q (q (w 0x8406f88af00e2 0x3262010c0a7000a 0x270466e4063893e 0x279c2f2874709da) (w 0x150c04989b30bc2 0x199c00780210046 0x3aac3d540718402 0x18cc1568abb0b32)) (q (w 0x24c2d483f700e2 0x199c00780210046 0x401a038c6030c0a 0x136c3a580390166) (w 0xd84276878f047e 0x265c3e186830d02 0x1ecc3d589890de2 0x55424c806700de))) (q (q (w 0x181433385430126 0xee442280710c06 0xe600780210046 0x16ca033ccb5010d) (w 0x7419e40718042 0x70a041c0050d96 0x454431903d061e 0x67401c80d51112)) (q (w 0x1c4262808303de 0xee465a80a10282 0x8c002854300ce 0x13201cc00f0042) (w 0x2ccc00e88fd20be 0x84430800f0046 0x1e6444f404d800a 0x254c3af876b0f8a)))))) (q (q (q (q (q (w 0x24bc262804d0b9a 0x1401c886112ba 0x3c01080230126 0x1c623d80148073) (w 0x417c041c5cd10ad 0x3c0108023000a 0x217c0898842811b 0x1ebc27f81fa814f)) (q (w 0x126456a8a0105aa 0x1f5c03140b38772 0x1d341a6829d1f76 0x17844fb8a490e8e) (w 0x3c01080230126 0x3622031c5a90402 0x2b740a784e9037e 0x18c15486331e96))) (q (q (w 0x14e442180b30256 0x1144fd80e31082 0xee4362869d0126 0x212c42c800f0046) (w 0x215c0028391011a 0x216405380210272 0x3c01080230126 0x23cc5788894808b)) (q (w 0x7400780210046 0x1402285cd0d8a 0x15046e440638072 0x3ec697408d8a76) (w 0x21ac08a845901fe 0x23406a849912d2 0x1f7c5e4882b129a 0x1d7c3b587810f56)))) (q (q (q (w 0x1426283b90126 0x3c010802320be 0xde43198b14811b 0x14e4867834913ee) (w 0x27ec07187b50012 0x80482f808d11f6 0x131400e85cd00c6 0x3c0108023008a)) (q (w 0xe432686c50d3a 0x2bc44474039800a 0x1401c8045810e 0xe600780210046) (w 0x215c3a1876b17c5 0x130428f85cd0042 0x8045464063800a 0x222441588f306b6))) (q (q (w 0x1340318a8b003a 0x1aac28f85cd0002 0x13ac00284c10da2 0x227a026c00f0042) (w 0x840118af115ee 0x205c84e4063801e 0x21842e688570ebe 0x84260800f0046)) (q (w 0x221c47e408d800a 0x134031808d003a 0x13ac00286d10046 0x13600780210072) (w 0x8c578905f1129 0x22031c00f0042 0x2364fd8a890d86 0x162c063860d0d45))))) (q (q (q (q (w 0x1d0c16783930156 0x8043688a330ff6 0x1426085cd10ae 0xe4c45540a78042) (w 0x116423084851b92 0x14e4004896907ea 0x1a74486859b026e 0xdb439f40cb8b52)) (q (w 0xd2433282570fea 0x7c4359866f0c16 0x32c055858b0832 0xa0422b81db1082) (w 0x3d2463288210c02 0x1e043d587df1dee 0x8c04980a70e5a 0x193434e86d1001e))) (q (q (w 0x210c10088590722 0x1426085cd10ae 0x23ac00440a78042 0x29c5c083fb0156) (w 0x8436884c11096 0x20438c40a7800a 0xd3411180cf01c2 0x356439a872d06ae)) (q (w 0x1cc1508ef7151a 0x7640ee871d1056 0x8401188f50126 0x2064798201001e) (w 0x53c28884df09cd 0x2045c083fb0012 0x1aac053801d1112 0x19342e68063011a)))) (q (q (q (w 0x13ac26086d1009a 0x1400780210072 0x3c0228022803b 0x7600e80050042) (w 0x40c1dc8bc70299 0x7422d86eb09f2 0xe600780210046 0x1b444ed8a290a35)) (q (w 0x2bc40a64045898e 0x417c00780210046 0x13600780210046 0x181c6dc8097050d) (w 0x1b7c3fe86590fc2 0x3f2c1f485c91f3a 0x335c1cd8631055e 0x28cc53082c9200e))) (q (q (w 0x216400e845b0126 0x8400780230772 0x196c7ce8f5c80c7 0x3f8c29c85550256) (w 0x1e043d589691ea2 0x405a040c3b908b6 0xb1a046cfe31316 0x107c3188c490466)) (q (w 0x1f8c1e783d31156 0x15544b487af0f0a 0x39c239808d0fd6 0x204519806301a6) (w 0x140c278832d1086 0x1b4422d847109d2 0x74375803909d6 0x3c01183b910b2))))))) (q (q (q (q (q (q (w 0x12031c021000a 0x3ee2041c0210106 0x8c00e808300c6 0x2202031c00f0042) (w 0x24c0ec8a510c7a 0x8427580230dd6 0x18f40214083801e 0x1ebc3c2808907aa)) (q (w 0x169429c843d12d2 0x116c04980830b3e 0x1bac28383b9009a 0x13a45458023003a) (w 0x1403184c70da2 0x3c010803909d6 0x20e71188f48087 0x20e44b48c230e35))) (q (q (w 0x202c06989890f06 0x1a2c3738a51100a 0x199c31e806518d6 0x1bac368845b0126) (w 0x1403184c7003a 0x8c1dc803909d6 0x23f2046c00f0042 0x20c021808d1c46)) (q (w 0x13ac368804d00c6 0x1400780210072 0x167c2b080448087 0x14540ec84c70da2) (w 0x71c43b81d907f6 0x8c02185cd0112 0x131c02686d1003a 0xe4275800500c6)))) (q (q (q (w 0xf8a002c00f0042 0x12c28187810fbe 0x17ec06980e70ff6 0xe6410085a91f72) (w 0x1bac1dc8005115e 0x3c0108023003a 0x3e22884a6800b 0x330c68382830e81)) (q (w 0x14a428b401d9f4e 0xe62ac84da8043 0x36ca021ca3f0ab5 0x266c2c1404589fa) (w 0x2532025ca1b0a82 0x52026cf990922 0xce4004406380ee 0x1de36483fb1702))) (q (q (w 0x20e26181dd08ae 0x2e2a02ac14500a9 0x226a044c0050d96 0x2244b188f90c6a) (w 0xcfa046c005000e 0x145c583110c9e 0x2e3c0468944812f 0x3a1432b8005012e)) (q (w 0xb2c01080970b72 0x5c425c8465144a 0xcec73c408d800a 0x1b2c37b40a7800a) (w 0x336403f40ab800a 0x13a408b407f8156 0x258c2378eef11f2 0x1403f81050156))))) (q (q (q (q (w 0x1164068407f802e 0x147c63c8c29005a 0x41403f813d0986 0x5c40468005002e) (w 0x26d4053407f800a 0x17344b0408d8a5a 0x32e0868258814f 0x2172067c6a51289)) (q (w 0x34e03f80d18b9a 0x1d41108bdf1135 0x29c003896301a6 0x16f417240d7800a) (w 0x29c085833b03c6 0x1406b88f9056e 0x330c7d381d481af 0x1c4c3b887cf0f26))) (q (q (w 0x1e446ab40db8e22 0x152c1ad811d15ce 0x329c0b08d051136 0x258c06b887d01b6) (w 0x24544aa80a7000e 0x33c00280d300ea 0x232053c5cd014e 0x32da046c0050216)) (q (w 0x29a45c2873912b6 0x1f3c3b987131fe6 0xeec277811b0dfe 0x33e48a89550a86) (w 0x258c0728c0711f1 0x17b4046887d019e 0x1fc42e8577099a 0x2364b080a71272)))) (q (q (q (w 0x189c14c806106fd 0xe1c6b5844b0c22 0x298c13986410ce6 0x11c42d685ed0d9e) (w 0x24e403f885d122a 0x2344a2851f014e 0x1862e6800512c2 0x1fe00283331a81)) (q (w 0x2e4a046cd691a09 0x140308a2509d2 0x29e42e863b002e 0xb2c26585b9137d) (w 0x8c7bc84650d1e 0x3e141be40cf800a 0x1f0c7b98d67157e 0x2de42a28e490ed2))) (q (q (w 0x123c17488e9027a 0x20ea069c3530266 0x30fa06bcea102b6 0x35c3b4898f0442) (w 0x2554069896306a6 0x263c7ec40d780c2 0x33c06b889a81bf 0x3fe2053c0a712c6)) (q (w 0x33e17a82f10436 0xb8a053c0a710b9 0x32a06bc2bb01f2 0x3acc5b940cb800a) (w 0x35e00280d681c3 0x12d461b850d0251 0x1d411086f481cb 0x152053c0a701cf)))))) (q (q (q (q (q (w 0x1560028657020a 0x32c0a381490029 0x39632b84b501ca 0x258c008c01100c1) (w 0x41423780551272 0x1442e80a711f2 0x18455b889a81ff 0x29c47c80e5128a)) (q (w 0x7c37041039272 0x4740e586db0df6 0x1dbc2a480450162 0x286446983b10eda) (w 0x7e2238bc90176 0x6f4227809b0911 0x1408589cf073e 0xa3c0d981b4808b))) (q (q (w 0x245c03e900b018a 0xdac11480451806 0x954307801f1076 0x255403082b905ca) (w 0x3944a28153122a 0xadc137836901fe 0x1405388f90216 0x359c7c2837e803f)) (q (w 0x1dbc45485d31546 0x1ccc5b187870f96 0x300c80582190472 0x255400f81f7041e) (w 0x251407f8075122a 0x9bc1b4806101ca 0x29c47c810b056e 0x36b200fc89b000a)))) (q (q (q (w 0x14dc29c80b51766 0xda41a2805d0632 0x52401f8657056e 0x1eb4401403f800a) (w 0x10f42278455153e 0xfc1528271009e 0x1d448a89550292 0xfe50c883b10fa)) (q (w 0xa6c022c7cf0cf1 0x34145c8871311b6 0xd148058319022a 0x1415b867d06d2) (w 0x3e541f08028809f 0x14e4259846900b2 0xadc776834915ce 0x1ada014c0050cae))) (q (q (w 0x1284641805f0c2e 0xbf406583ab1832 0x17c415280291806 0x90c01f822d009e) (w 0x119448a89550cfa 0x140450c883b0cae 0x7844a2806110fa 0x29c47c80e5003e)) (q (w 0xa600280ff02a6 0x236c1ab834d0089 0x14040b08d9d0e26 0xadc01482e4807f) (w 0x7c43e803f018e 0x29c47c80e5128a 0x255448a80ff00ea 0x136a014c00500c2))))) (q (q (q (q (w 0x1a1c45485d31546 0x1ccc4cb87870f96 0x402c10c82390e5a 0x83c6af83691806) (w 0x16b401481f70416 0x3fc03a82b7122a 0x18400f887d0a02 0x29c47c80e5128a)) (q (w 0x300c5924029800a 0xfc01480c70f42 0x258c00f887d1136 0x24544aa80610206) (w 0x251432b8075056e 0x23e407f893901ca 0x3fa00fc005014e 0x7a014c01f0646))) (q (q (w 0x1e1404a40118022 0x2f44384870f0c3a 0x17c444d83b90242 0x27c364866f0416) (w 0x1d400889630caa 0x23e400f83b901fe 0x140148945014e 0xbb444f40118b9a)) (q (w 0x25e440f401f8442 0xee40834029979e 0x1164c78f86807f 0x256a027cb651111) (w 0xf7c49b8cb30122 0x5dc024897f0e82 0xee403a85430116 0x941e940498cce)))) (q (q (q (w 0x1dfc395806f0472 0x17627c8764804b 0x442c8892b12c6 0x747c1405f800a) (w 0x20ec0eb842e80c3 0xeb43c290cb005e 0x28ac3ac83931602 0x29f42e086250a5e)) (q (w 0xaa43238a171946 0x17b407e833b05ca 0x1f3a037c0050022 0x219403ec62d1d7e) (w 0x13ec045c89b079a 0x44495806f10fa 0x60c056406f8442 0x26c31b844f0146))) (q (q (w 0x177434c80090546 0x15fa048c1d70c46 0x24427483cd00fa 0x8842a580c91076) (w 0x17b42d680b71136 0x16e416b82db0416 0x23e44b1806f041e 0x741f7407d800a)) (q (w 0x263c55687cb046e 0x37643b4876d0ee2 0x1bc0fb807d10fa 0x255447c89630442) (w 0xc1a02fc8e900be 0xbba037c0730542 0x1dac4c789971746 0x13e41a983790ed2)))))))) (q (q (q (q (q (q (q (w 0x1f644d80111256 0xde43b4862d141d 0x88403e409195da 0x1c03ec8f90b22) (w 0x1f202fc00500be 0x75c0c2407d800a 0x13a4110806f1076 0x28841078ca3002a)) (q (w 0x3f4605833b00f6 0x22a03dc0050bda 0x13ec00389630442 0x1ec43e80111256) (w 0x17c47c807d000a 0x23e202fc85d1272 0x17c008892b0232 0x1c020896280bf))) (q (q (w 0x31c03a8d9c80f7 0x1a641aa868900fb 0x17b419d89630d36 0x1bac4b08939000e) (w 0x4449584e909f2 0x176444d408b800a 0x2554008892b012b 0x1ea04fc05f11d2)) (q (w 0x1bac4b08939000a 0x24ac18a808b013e 0x17c0a988f90022 0x24ac27d804080f7) (w 0x1c49c40418022 0x4449586eb12c2 0x1c2c585408b800a 0x1044b1808b0856)))) (q (q (q (w 0x21f483380111256 0x24ac02f815300f6 0x2ba2020c8f90022 0x17e3b58a8313de) (w 0x228a020c5cd0081 0x2ef400a407b835a 0x1407e81d71c1e 0xce37580328117)) (q (w 0x27e00885cd1255 0xb7a051c005066d 0x1417140a7800a 0x2c6002810a815b) (w 0xb6205ac00501f1 0x1408640b7800a 0x31600282ba8177 0xb4a064c005056d))) (q (q (w 0x1410540cb800a 0x3e6002820e81cb 0x290a07fc0050675 0x1458e4103800a) (w 0x4260028752820f 0x29e2085c0050bfd 0x1456d410d800a 0x45e0028aa88227)) (q (w 0x2caa08cc0051651 0x145984129800a 0x4c60028b388257 0x2d0a09bc0050ba1) (w 0x145a34139800a 0x5060028b48827b 0x120a0a3c0050b19 0x142b94149800a))))) (q (q (q (q (w 0x536002849c8297 0x2132076c00501d9 0x1439e4155800a 0x56e00284e482af) (w 0x28920aec0051715 0x145cc4165800a 0x5a60028ba682cf 0x2eda0b5c0051761)) (q (w 0x147af416d800a 0x5de00285be82e7 0x2ff20bcc0051799 0x14532417b800a) (w 0x60e0028b348303 0x2cea0c2c0051801 0x145f7418d800a 0x66e0028c0a8333))) (q (q (w 0x11ba0cec0051461 0x1481d41a3800a 0x6ae0028c1c834b 0x5d20d7c00504e5) (w 0x141224175800a 0x6ce0028a1e8363 0x309a0dac0051161 0x146cc41bf800a)) (q (w 0x70e0028c2c8383 0x2c920e2c0051445 0x1448841c7800a 0x5c600281708393) (w 0x4020e5c0051875 0x141924101800a 0x73e00284d8839b 0x311a0e9c0050b21)))) (q (q (q (w 0x145c741d5800a 0x78e0028a2683bb 0xc320f3c0050615 0x141c641e9800a) (w 0x7be002831083d7 0x41207ec00501f9 0x145be4105800a 0x7d600282b883e3)) (q (w 0x31a20fcc00518c5 0x142fa41fb800a 0x806002858883ff 0x1e6a103c00505c1) (w 0x14016420b800a 0x83e002854c805b 0x622108c0050d19 0x140b74189800a))) (q (q (w 0x85e00282dc82df 0x10a210ec0050a1d 0x14127421f800a 0x3c600280f08447) (w 0x11e201bc005006d 0x140034227800a 0x8a60028570800f 0x1012115c00504dd)) (q (w 0x1436b4233800a 0x12f436780a4800b 0x294252883a814b 0x2241108355128a) (w 0x10404f86eb002e 0x347a11cc0d103a6 0x1c4b1423b83de 0x1bac00b8089000f)))))) (q (q (q (q (q (w 0x2d9c0068860847f 0x104008823f10aa 0x3611c809f03a6 0x25120f5c64d03d5) (w 0x21f2020c0410b9a 0x3ec03142399ca6 0x2ba031c0fd030e 0x3e404281f506d6)) (q (w 0x3f403c80630b72 0x265c12e86ee80f3 0x207c40b82b10ee6 0x12ac29c89750eae) (w 0x9541b5829700b2 0x4fc117822b0342 0x1e400580c502b6 0xdbc252883b08ae))) (q (q (w 0x199c34e84bd0b5a 0x3f40ec81fb06aa 0x181411c81fb1136 0x884333829f0c02) (w 0xd24252400b83f6 0x360c2b283031076 0x12f400589630d92 0xfa005c22103f6)) (q (w 0x344a02cc5cd210e 0xfbc6dc8755132e 0x21611080de80f3 0x10400580590045) (w 0x2e068809f001a 0x21409780250221 0x884333806506aa 0x4b409a83b908b6)))) (q (q (q (w 0x3bc210400d807e 0x2bec3828b528083 0xfbc1bb405986aa 0x109440f87730eba) (w 0x884301874100b2 0x19628184f106aa 0x1d4057c2ed1125 0x265c12e40c58442)) (q (w 0x27e464d822481a3 0x2d6c14e80790246 0x1e603a83550e06 0x1c248548559135d) (w 0x27d4184821b053a 0x37e08f8bdf16be 0x205c3b980d113f1 0xd5406f8425103e))) (q (q (w 0x34627885030cce 0x2e00585cd01cd 0x212073cc071241 0x173447c40858766) (w 0x425c5e8400b8016 0x11645cf897a81df 0x3ee0c9835e81f3 0x11652985c50089)) (q (w 0x87433a8ca5028d 0x79c63b80f1097a 0x195c24780c902f2 0x1fe367807f0016) (w 0x226a088c0111255 0xd2406384fb199a 0x5ec00281c710fa 0x195c0bc81e7102a))))) (q (q (q (q (w 0x48e4a2800b013e 0x24541ad80bf06f1 0xba424782fb1136 0x48c42e89450016) (w 0x258205fc09f12c2 0x2fe05f8007800e 0x419c091cd1d1615 0x27c03f885d02d6)) (q (w 0x1c05f89611136 0x359c018837c800f 0x21f2018c27d154e 0xd2407e807f9cda) (w 0x79c40a8005038e 0x1c04f865702f2 0x17400340bf8016 0x32ca02ec945013e))) (q (q (w 0x24542d68af50072 0x13c4281829d0cce 0x2a1444d809f000e 0x2a9c2ad4039800e) (w 0x2a1428184f1201a 0x180c4e086db12e6 0xdf452387690eda 0xba424782fb0072)) (q (w 0x1c3338915013e 0x15dc05f885d0016 0x1aa01cccd900ba 0x1daa02ec0a9089e) (w 0x20ec150837b0856 0x41c330827100ba 0x39466f805700a6 0x19d40c28015018e)))) (q (q (q (w 0x1407881a30422 0x3240bc81e7102a 0x258c04f800b0cae 0x1ae00389450072) (w 0xba424782fb0129 0x2454003809f0016 0x2514035885d012b 0x217404a894480d7)) (q (w 0x195c0358349000a 0x141c047406b8016 0x189c833887d0c02 0xa8441d84570b46) (w 0xba424782fb0532 0x17c43648565000e 0x8cc42e809f0846 0x2c01c896300d6))) (q (q (w 0x31c1159066800f 0x142a047c00b0192 0x108c047885d000e 0x258c005806b0466) (w 0x402a04ac09f0072 0x2f8410682191806 0xd245b187270d6e 0x1c58580950e1e)) (q (w 0x1b24211885d011e 0x32403582330aca 0x258c005809f0cae 0x1382003c5cd0072) (w 0xe600380110dda 0x20743e583f30dd1 0x8c2a2801118fa 0x1ae00384eb0016))))))) (q (q (q (q (q (q (w 0x10544b180c70345 0xe4035892b10ba 0x8c27585450022 0x3842035c00b000e) (w 0x36bc06381c7022a 0x16dc375845b09f2 0x1514035865103d2 0x1c011801109d6)) (q (w 0x3c84011406b8016 0xa840f2408f800e 0x14c1328f2b1076 0x5443e810700ae) (w 0x31c07e821901ca 0x68c0c2820f01e2 0x205404789630caa 0x44442e817903ce))) (q (q (w 0x2c00380230072 0x552005c5cd00d6 0x48407740398692 0x24ac49c845b00a7) (w 0x173400580070022 0x2e0fb8108800f 0x3052003c0071135 0x1734003401189f2)) (q (w 0x15e121822c800f 0x52035c0070b9d 0x52047c1c502ae 0x36200ac0b50176) (w 0x50410381f709d2 0x25f407e80ff0336 0xd5455b81d3100e 0x18ac81240958732)))) (q (q (q (w 0x27e43283cd0f8a 0x1f146b0875d13fd 0x7600e8d070f9e 0xe8400e805f1f05) (w 0x7627d83990442 0x17e06381150319 0x2a617582f918c1 0x2d652987850915)) (q (w 0x3bd203dc07b03a5 0x280c05e40bb9796 0x12dc0588d2e817b 0x212a05fc00708ca) (w 0x3b40e988411a9a 0x39600381ef01b3 0x3be03581ef11c5 0x3b44258b9303a5))) (q (q (w 0x3bc0df81bd031e 0x13a401b802b1d0a 0x4f40ea80bf0e62 0x12dc232864f0162) (w 0x392015c00700d6 0x20b40e840bf83d2 0xdc17f40e582ca 0x12dc32780c9006f)) (q (w 0x2fc07280d901df 0x12dc0a5869d017a 0x35fa05fc00700d6 0x2b2c46c8e51016e) (w 0x36600384b708ca 0x263c3e5876900c1 0x3a1408a82f50eb6 0xd5411080d90042))))) (q (q (q (q (w 0x43442c88410d96 0x193c0f480ed11d2 0x1c04b84b708ca 0x193c01580bf1bfe) (w 0xbd2010c06b096e 0x12a408a83b3086e 0x632015c221095a 0x18d44214061828a)) (q (w 0x212c04bc00701da 0x1ac0f481ef01da 0x25441240bf800e 0x8842528835105e) (w 0x54c25f87170116 0x13a04ac00706aa 0x74c04a808709f2 0x1840a9815d0d96))) (q (q (w 0x1ac34e864f01fa 0xd742748168809f 0x41c06381f7042a 0x3fc36581030226) (w 0x215c04b884b00f6 0x13c03580ed10a2 0x13e0038021017e 0xd545768b6510c5)) (q (w 0x365465c407b8cce 0x1403083490202 0x1a745b28889028a 0x3e204ac15303a6) (w 0x51400288170692 0x193c03d8094800b 0x1b2c0e98495097e 0x8b203dc15302ba)))) (q (q (q (w 0x7240c6813918de 0x74425809f0f16 0x215c42c884109f6 0x1a74076809310a2) (w 0x2fc027807b000e 0x76010806b0c9e 0x1d7429c881f1409 0xd5411082f50056)) (q (w 0x7a414680368043 0x45401088f10192 0xe7c3558e850cce 0x119425b81d5027a) (w 0x7449f85a90c9e 0x20ca010c00700d6 0xd6c110808b094a 0x18444988f10e2e))) (q (q (w 0x1a7425f81ef01fa 0xde035801d0c9e 0x199c53b86330681 0x1ee06288f0809f) (w 0xdc42a806b03d2 0x31442a4095803a 0x27e00e8037012f 0x3ac0af82310175)) (q (w 0x24fc10c81c9022a 0x367205dc00700ea 0x140c27883df20ae 0x1dac3858030817f) (w 0x9fc1ad80bf165e 0xedc1de88930cce 0x250448380bb032a 0x24fc1cc80750b52)))))) (q (q (q (q (q (w 0x31c3944031800e 0x251c07f86cb0206 0x23c403a83990062 0xdc42a8095013e) (w 0x1ac49f80211246 0x2f2010c007003a 0x884027403781ca 0xd0400288f0809f)) (q (w 0x141c1cc804f165e 0x5c433380371246 0x193c34e84bf0112 0x8443a806b127e) (w 0x22f2002c007003a 0x16406083a10bca 0xd543338af51726 0x1404b404f8442))) (q (q (w 0x141405a4095803a 0x2d74384870f09e6 0x1d40188161012f 0x248c839839900da) (w 0x23c40f4828d01de 0x21d40028855012a 0x2504483893f0042 0x16003806b003a)) (q (w 0x214a00ec221033d 0x1400b893101da 0x1c4a74005800e 0x861a4839c802f) (w 0x1944018ce1911e5 0x1c0184095800e 0x19f429a8c148063 0x1c0088924813f)))) (q (q (q (w 0x92c02f8df88023 0x150c34e845b09f2 0x116408a8e0a80bf 0x2d624681190316) (w 0x150c14e82511b59 0x150c1288ae68177 0x3061ee8c34817b 0x189a062c12b0429)) (q (w 0x1ea414981e11f36 0x5a40d581af06d6 0x15fc2c184e9087a 0x2cdc1a48fc70f86) (w 0x212c41080c90ca2 0x32d40508177021a 0x74c05588570d96 0x1c03580050a86))) (q (q (w 0x150c093808c81b3 0x30240ff408d800a 0x256c05e40e591f6 0x46c05d80db170a) (w 0x23a447a886b0776 0x4ac00c40bb8a86 0x1a7408b8019831a 0x19440648153091e)) (q (w 0x32ca05ec00703d2 0x55432583490cca 0x2f40d9801508fe 0x5dc05d80c90ca2) (w 0x1c1c885430d96 0x1406c808d01ca 0xa4002408d80d6 0x22c050882a8053))))) (q (q (q (q (w 0x73405a40a1933e 0x73c21a81891aea 0x4140a580a10192 0x2cda050c007098a) (w 0x212c06486510042 0xa408680a110ae 0x199c03580050a86 0x122010c007011a)) (q (w 0xa612988e911ea 0x1abc43688790091 0x59a024c6670a86 0x7a402480b10032) (w 0x54c01480c90ca2 0x14247869d0042 0x66003808d00d6 0x208c0338c0711d9))) (q (q (w 0x86003848f0066 0x1f843e58d6f0095 0x206440e8773152a 0x29cc2768ddf103e) (w 0x7a402f892711fe 0x267413f80c10ca2 0x150c129809f0022 0x17a008c667000a)) (q (w 0x14fc04a8031021a 0x84008806709f2 0x6403580050a86 0x4481c80048023) (w 0x1da457d8892800b 0x25ca002c011000a 0xc141a48219214e 0x7a406481150216)))) (q (q (q (w 0x464e08a530ca2 0x660f680b718a1 0x88442b80751a01 0x14499894f03f6) (w 0x6c2894021800e 0x87403081af0202 0x14367869d03ce 0x30c0c1401b8cae)) (q (w 0x253c0f48f228053 0x14499802111e6 0x301c42b4021800e 0x7a40f788f30063) (w 0x123c00b8d110b76 0x1c00289510042 0x841248894802f 0x344924049800e))) (q (q (w 0x278426388f3042e 0x1b444a5890b10ae 0x2252025c007000a 0x2fd4492845b0e4a) (w 0x124479865103d2 0x12c00286d10cce 0x1c00b8021129e 0x1b3c66385da802f)) (q (w 0x3fc0ec8a370043 0x1ce2024c6cf097a 0x112c84140418082 0x4dc36785130d22) (w 0x7e40b184aa8097 0x338c14881f70766 0x8625e84970042 0x1dac4c780fb0081))))))))) (q (q (q (q (q (q (q (w 0xdd40fe82030ed2 0x144c0d78277151a 0xe6403980210ac6 0x24ac41d887d0542) (w 0x7ec052804912aa 0xd5400281dd0d9e 0x8ec00d889b11f2 0x24c00b800503a6)) (q (w 0x2e4c27481648037 0x112c08a87b88043 0x263c7c9859d019e 0x1da429c85590e82) (w 0x32cc27484f10a06 0x12f413f8b9306f2 0x25541aa80170cce 0x394c43e81d901fa))) (q (q (w 0x140fd80211256 0x1404981fb1136 0x3f477340218036 0x3364495807f0083) (w 0x23e402a814503ce 0x7ec00284bd0d3a 0x6e002801b0042 0x149c0a483510011)) (q (w 0x2fcc654402185e6 0xa8c31386010d52 0x169413381df0cca 0x14e478284510be6) (w 0xbcc0bf8351035e 0x12ec36881b31096 0x10ea024c0050042 0x2bf404d87d1010a)))) (q (q (q (w 0x1a5419785e3028e 0x4dc151804a80ab 0x1a5430a80548097 0x192423681a70096) (w 0x30ac01581df0c82 0x124289844b0ac6 0xbcc327869d06de 0x16a425d81b31096)) (q (w 0x1b4450e801910a2 0x15ea00cc0050042 0x12622b81db1856 0xe8423285390055) (w 0x1244208e5310a2 0x640dc84a51042 0x212c2d4822106aa 0x1b4432784bb0366))) (q (q (w 0x14011801b10ba 0x52c3db4019802e 0x29a00dc00708ca 0x190c18a8157042a) (w 0x3fc10081810042 0x172024c00705d2 0x274402880990546 0x16bc207801503be)) (q (w 0x147c0f98da7026e 0x31447258f6303da 0x1c3678cc708ca 0x1b404b404b896a) (w 0xe64838805182c2 0x225c025888f00ea 0x15dc2cb815310c6 0x106c150879680ab))))) (q (q (q (q (w 0x14141e98cfd06ea 0x2d743c2877109e6 0x1d41cc870f0e22 0x255443e90671616) (w 0x16402a405f82a6 0x640a980170092 0x23a400285770b2e 0x31c014404985d2)) (q (w 0x6ac1cc80750e52 0x804010816d1256 0x1b3c0db852701fe 0xd6c02f4021800e) (w 0x15dc48a889b1256 0x142014c017000a 0x21ac5f480751632 0x12ec0d988e911da))) (q (q (w 0x5c010804b0052 0x54c2bb85970d9e 0x12417d8007000a 0x15dc2cb813b0032) (w 0x17944374021800a 0x1944cb881f0cfe 0x2d4c14f87550eba 0x23a433380050aee)) (q (w 0x1c2a014c35505d2 0xe6406f89f5165e 0x1d44aa88e91256 0x21f2024c89b05d2) (w 0x15dc02481b1009e 0x23a400c8017000a 0x126010895505d2 0x12e4f78d450e89)))) (q (q (q (w 0x25f440f82eb10dd 0x47c18487550eba 0xd5413f85a916a6 0xba44748667111e) (w 0xa7c301807880a3 0x16444b80d10442 0x5c2bb807500a2 0xba447486670032)) (q (w 0xd543e44051800a 0x93430986270532 0x1034065864b0cf6 0x162c00483270702) (w 0x6c29c85630b1e 0x1a74028846503e6 0x8433e801902a6 0x1b4450e864f05d2))) (q (q (w 0xe4400282f30976 0x33f2024c0070092 0x1e0c02580518882 0x2d343b5876d023a) (w 0x3372025c3991d42 0xa044e0878300a2 0x3a8436c87690eda 0xd6c00b82a1094a)) (q (w 0x3742ac804280a3 0x15dc5a6819100a2 0x1461ad8019000a 0x1e0c353841f19f9) (w 0x35bc3b4876d1382 0x47449480bf0e72 0xd6c333827f00ea 0x3d420f824680ab)))))) (q (q (q (q (q (w 0xe640af8cdb0e12 0xa6c3044059802e 0x1644948055201a 0x1561ad8075002e) (w 0x156407a804319b5 0x14409180dd00aa 0x142bb84f10a06 0xe6400c8075122a)) (q (w 0x2a1400b866704fe 0x140d8892b06b6 0x226c02482fb0042 0x1af429c8dde8087) (w 0x270423284b51ca2 0x141c2f387691256 0xde4274850909ea 0x141ad81a915ea))) (q (q (w 0x10c43e89150cce 0x8400b88f91136 0xe2c41540438092 0x234402880090a72) (w 0x13a4278850306a2 0xd6c47482f305f6 0x5c444866704fe 0x6cc0d888ed0042)) (q (w 0x1402184bb0da2 0x22241ad8a850092 0x1b4402481b30042 0x14600280430976) (w 0x141c29c801b11d9 0x14443581a91966 0x1b440d9888906b6 0x14021864f0976)))) (q (q (q (w 0x84333801902a6 0x148421840438092 0xa8449088310982 0xc2413f8bd30052) (w 0x199c00c8017000a 0x10c49c89350042 0x6447780e906ca 0x1122014c0431122)) (q (w 0x1b4432881e917ea 0x24e40148049800e 0xa600280190086 0x21cc0028577009d) (w 0x240c00b80210052 0x24e402488ef126a 0x6602180050032 0xd6c750848111f1))) (q (q (w 0x130c44d883b005a 0x1b3c0ac86ed0822 0x62010c48f000a 0x840e9889b1e42) (w 0x2f42010c01910ba 0x226c0908c170e12 0x1c06280ac8053 0x8401480188087)) (q (w 0xd1c1ac8f6a8043 0x199c175825d14fa 0x1d744be89971036 0x1f7c3f181b90ee6) (w 0x8841aa86b50fce 0x216442585a91c6e 0x123c00b84c1042e 0x1401086d10032))))) (q (q (q (q (w 0x470f402991d2 0x3dac1a34001800e 0x206c12e8a7d05d6 0x1dcc3ae897d132e) (w 0xd8c3f387df0fc6 0x249c2d48e370442 0xd5400b86670032 0x342ea801c8093)) (q (w 0x21aa006c0190092 0x3ee408a85070082 0x21c08684c70ada 0x40dc800d1096) (w 0x123c00b80050052 0x647480210032 0x80c4f7817309c5 0x3ee42f487df0a0e))) (q (q (w 0x77a006ce370ada 0x2d8421c802f00ba 0x17cc310814f075e 0x166c4db8487091a) (w 0x5a400780b70b4a 0x147c0bb87b501e6 0x1c26086d10b76 0x40878018803b)) (q (w 0x1e7406384e28003 0x15b408a8011038e 0x7a432880170b52 0x84c41180190dd6) (w 0x123c328800503d2 0x1c00c80010042 0xc0402b808e8003 0x19440f480c902aa)))) (q (q (q (w 0x8c05c8962800b 0x66457040118002 0x137410f86b10012 0x194c11482270d82) (w 0x5e6fb889a8013 0x661dc8133063d 0xb5405482090b61 0x16a409985451c92)) (q (w 0x5da010c001091e 0x2fe40e340298d82 0x32432680b10086 0xdc0a8402f83d2) (w 0xc77f883f0116 0x70c0da81c100de 0x72c06b81d30442 0x258c0f780ab098a))) (q (q (w 0x25240928861034a 0xe003800111fa 0xc01bcc0701d9 0x1c00088fd1292) (w 0x5401c8d9c8007 0x1d44b18117018e 0xc00081cf10c2 0x16a001c001024a)) (q (w 0x3de423281290382 0xe622380730046 0xe2021c4c502dd 0x226c47c80930042) (w 0xa40e989451076 0x860038043129e 0x212c421817d1041 0x3dc4c340218042))))))) (q (q (q (q (q (q (w 0x1cc44dd80350286 0x4a40a580631a5e 0x34c0118f7908ca 0x75c4aa88f91136) (w 0xa40e980b10086 0x8a010c0070042 0x210c42e828b0032 0x1c05880211096)) (q (w 0x11941668d9e8033 0x313401180111ef2 0x1c4a789450442 0x41402188f91136) (w 0x2440e940118032 0x88462680230012 0x210442183530722 0x4442b88551096))) (q (q (w 0x4600180070032 0x8440118545166d 0x226c4a2894f06d2 0x79c111804304d6) (w 0x1c32a80c9039e 0x210454880d48033 0x74c7bd802f0772 0x7a40ba81b31642)) (q (w 0x6442a885d0d8a 0x23e2008c0030022 0x5e00380ed002e 0x23ca00cc007006d) (w 0x42bc1d4801909aa 0x4474807501da 0x8840574021800e 0x1d4010803591e2)))) (q (q (q (w 0xc00880290043 0x2224059886a8053 0x38c00c853911e6 0x23a40768017215e) (w 0xd400380010d82 0xa400180750042 0x27433c40178022 0x1dc43e7887b1ace)) (q (w 0x1c3c388871316c6 0x245444d89611ee2 0x3b403a8955129e 0x1f40984021800e) (w 0x7a401780050692 0x123c06481530042 0x672002c00701da 0x48426a402182ea))) (q (q (w 0x1b140f48b211262 0x241c4a288930d56 0x8403a8005127e 0x4400b80070002) (w 0x1b4c17740038006 0x25a411b863303fa 0x32c436f804d07de 0x1cbc3c38ad1004a)) (q (w 0x1f9c3f28a530eba 0x38dc1dc812d026a 0x21440b78f7b007e 0x23fc493892f1256) (w 0x1c0008221124a 0x123c07640058032 0x1447680871046 0x1c001892b1246))))) (q (q (q (q (w 0x258c36881f08007 0x49443081a50986 0x160008003125e 0xec47181f10b9d) (w 0x359400a807117ae 0x8c7bc846517ee 0x2142008c0070d92 0x27f200ac92b03d6)) (q (w 0x2a343b481fd0406 0xa84099835306ea 0x253c47c883b1136 0x1c0f5808312aa) (w 0x1d7461f8842802f 0x212c1108e370fce 0x54008801710ae 0x160038003000a))) (q (q (w 0x24bc09281cf10c1 0x162c03b40118002 0x4ac007802d0cde 0x4140f184c303ce) (w 0x82c42e86c90192 0xc0028011002a 0x2ac43888f0a800b 0x2dcc08f858b0eb6)) (q (w 0x13040a9889f0f6e 0x423288fd0442 0x301c0a5893d03e6 0x258c3688e810982) (w 0x1c000807511fa 0x1b4426081b2801f 0xc497800f12c6 0x6a007c001000a)))) (q (q (q (w 0x4625a85650ca6 0x23bc448822101c1 0x135200ac1530022 0x23e400e81b901d2) (w 0x4400a8c0711e6 0x4474807502a6 0x18047104011800e 0xac44789a516e6)) (q (w 0x12ec2b283030692 0x39c32685a90442 0x44495892511da 0xc00786c9000a) (w 0x1aec62b4011800e 0x12d402381f303be 0x82c36481b10846 0x1d484a84d4802b))) (q (q (w 0x24542bb85f70b2e 0x4003820b129e 0x54c10580151272 0x44001800f000a) (w 0x208c0f48f40800b 0x3c00880051256 0x11c4001c0070006 0x286c36a87c4800b)) (q (w 0x65c6b38fb10cf2 0x1c02007c00309f2 0x152421f87f9046a 0xf41cc8e5b001e) (w 0xf6c550400f8006 0x123c00782210aba 0x12aa008c0010006 0x23f40a280610202)))))) (q (q (q (q (q (w 0x220460d85390022 0x432c102883f0116 0x1d543c087c50fbe 0x240438b8b2f0ed6) (w 0x7bc25f89650376 0x123c07688610112 0x254c48e895d0c9e 0x1400380030002)) (q (w 0x1d400f88fc8023 0x7ec36888610366 0x400889490976 0xf6c581401180d6) (w 0x1dac4c78a5313de 0x5600182210ed2 0x6b400a800f1085 0x215c42c81d31096))) (q (q (w 0x1c00288e910aa 0x5e076807a802b 0x1b140ae864f002a 0x2d6200ac007091e) (w 0x210c0d6800f13e6 0x215c42c81d31096 0x1400188e910aa 0x1c00b400f800e)) (q (w 0x57400a8539001e 0x2e32007c48f0d8a 0x1dac3e2880f1992 0x1a45978a41149a) (w 0x210c0d683991c86 0x24c42a885703a6 0x5600380050006 0x21d421680a30015)))) (q (q (q (w 0x1d40b087950e16 0x3b449f85970732 0x7a409580c7002a 0x19bc00380030192) (w 0x240ae800f029a 0x123c03583910d8a 0xaa005c0070022 0x3e35c89a50692)) (q (w 0x215c110807516ad 0x5600381eb11e6 0x3c300804514fd 0x3e2b285a90442) (w 0x76c415804b1111 0x2c6403a879510d6 0x5400788f5021a 0x3d040f484e90c9e))) (q (q (w 0xc0c1a4823d0026 0xc25d86c70aca 0xe4400481b9000e 0x1c03580110016) (w 0x25247618fb88013 0xc0048953127a 0x24ca005c0070002 0x252c49f8857019a)) (q (w 0xc03580090066 0x116c575400f800e 0x2401984f90046 0x3ee4003800300d6) (w 0xcc01184eb09f2 0x46001806b0012 0x54c0078c07004d 0xba447480090022))))) (q (q (q (q (w 0x116c846400f8006 0x13e47dc8003000e 0x24019802309d6 0x3ee2008c00300d6) (w 0x23cc47888ef0a6a 0x440a984c90366 0x1b1400480330cfa 0xc007806b0016)) (q (w 0x24ca005c007000a 0xc0048023004e 0x7ac018400f800e 0x3c005806b12a6) (w 0x2202008c001000e 0x3ee408a85070082 0x7ac26381ef0ada 0x2c03580090066))) (q (q (w 0x32000c0030002 0xc11082e911d2 0x24019800f0022 0x2252006c00300d6) (w 0x23cc4f0885700a6 0x3c22d800b00d6 0x1e0018007001a 0x210c06388370101)) (q (w 0x13a4278832d038e 0x15b47dc8651022a 0xcc086884b10b2 0x2c03586d10012) (w 0x3c003800d0002 0x35da000c0050006 0x1dcc4be837f0462 0x2c4c0ca87890f02)))) (w 0x400383b90732 0x3001e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h20 h28 h30 h32 h36 h44 h51 h52 h56 h58 h59 h64 h79 h116 h120 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752987 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3866,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u20 Z898 20),(R u37 Z1911 37),Z2806⟩,⟨⟨Z261,Z3960,Z261,Z261⟩,(R u21 Z1142 21),Z2156,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z499,Z4082,Z499,Z499⟩,Z1389,Z2345,Z3417⟩,⟨Z610,Z1659,(R (R Z2459 u16 16) u64 64),Z3653⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3895,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u51 (R u20 Z945 20) 51),(R u37 Z1969 37),(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨(R Z375 u16 16),Z3983,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u32 (R u20 Z1199 20) 32),Z2203,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z519,Z4114,Z519,Z519⟩,(R u85 Z1475 85),Z2368,Z3458⟩,⟨Z650,Z1732,Z2485,Z3710⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3918,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z2018 36),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z446 65),Z4007,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1282,Z2261,(R u120 Z3292 120)⟩,⟨⟨Z546,Z4135,Z546,Z546⟩,(R Z1548 u96 96),Z2387,Z3528⟩,⟨Z719,(R u51 Z1785 51),(R Z2592 u122 122),Z3756⟩⟩,⟨⟨⟨Z141,Z3939,Z141,Z141⟩,(R Z1102 u30 30),(R u57 Z2076 57),(R u116 Z3098 116)⟩,⟨⟨Z476,Z4045,Z476,Z476⟩,(R Z1337 u122 122),(R u101 Z2313 101),Z3327⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z4165 u60 60),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1569,Z2411,Z3591⟩,⟨(R (R Z826 u79 79) u96 96),(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,Z908,(R u101 Z1934 101),Z2826⟩,⟨⟨Z287,(R Z3965 u79 79),Z287,Z287⟩,(R u85 Z1156 85),(R Z2167 u122 122),Z3188⟩,⟨⟨Z503,Z4086,Z503,Z503⟩,Z1393,Z2349,Z3432⟩,⟨Z614,(R u37 (R u1 Z1678 1) 37),Z2464,Z3660⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3901,(R u65 Z62 65),(R u65 Z62 65)⟩,Z979,(R u101 Z1985 101),(R u57 Z2923 57)⟩,⟨⟨Z402,Z3990,Z402,Z402⟩,Z1235,Z2217,(R Z3237 u59 59)⟩,⟨⟨Z524,Z4119,Z524,Z524⟩,(R u85 Z1484 85),Z2372,Z3491⟩,⟨(R (R Z670 u69 69) u79 79),Z1757,(R u57 (R u51 Z2490 51) 57),Z3716⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3923,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1064 85),(R Z2035 u56 56),(R u121 Z2944 121)⟩,⟨⟨Z460,Z4013,Z460,Z460⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2271 u100 100),(R u120 Z3298 120)⟩,⟨⟨Z558,Z4140,Z558,Z558⟩,Z1553,Z2391,Z3564⟩,⟨Z740,(R u36 Z1819 36),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3761⟩⟩,⟨⟨⟨Z152,Z3944,Z152,Z152⟩,(R u85 Z1106 85),(R u121 Z2100 121),(R u57 Z3111 57)⟩,⟨⟨Z480,Z4051,Z480,Z480⟩,Z1341,Z2329,Z3334⟩,⟨Z596,Z1592,Z2420,Z3614⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1894 101),(R Z2776 u56 56),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z930 u84 84),(R u101 Z1939 101),(R u120 Z2842 120)⟩,⟨⟨(R Z294 u69 69),(R Z3971 u79 79),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1168 85),Z2188,Z3204⟩,⟨⟨Z507,Z4093,Z507,Z507⟩,Z1436,Z2356,Z3437⟩,⟨Z618,(R u101 (R u65 Z1704 65) 101),Z2472,Z3666⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3908,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u20 Z990 20),(R u101 Z1995 101),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z408 1),Z3996,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1248 57),Z2221,Z3257⟩,⟨⟨Z530,Z4124,Z530,Z530⟩,Z1532,Z2376,Z3512⟩,⟨(R (R Z697 u16 16) u30 30),(R Z1762 u100 100),Z2560,Z3722⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3929,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1069 85),(R u120 Z2051 120),(R u121 Z3029 121)⟩,⟨⟨Z466,Z4034,Z466,Z466⟩,Z1315,Z2276,(R u120 Z3307 120)⟩,⟨⟨(R Z564 u79 79),Z4146,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u32 Z1558 32),Z2398,Z3570⟩,⟨(R Z747 u16 16),(R (R u36 Z1841 36) u52 52),Z2700,Z3775⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3950,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u85 Z1110 85),Z2117,(R u121 Z3132 121)⟩,⟨⟨Z488,Z4056,Z488,Z488⟩,(R (R Z1364 u28 28) u59 59),Z2335,Z3339⟩,⟨Z602,(R (R Z1603 u79 79) u96 96),(R Z2432 u79 79),Z3618⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1901 101),(R u120 Z2792 120),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,Z936,Z1958,(R u120 (R u116 Z2891 116) 120)⟩,⟨⟨Z332,(R Z3976 u79 79),Z332,Z332⟩,Z1182,(R (R Z2195 u44 44) u59 59),(R Z3209 u122 122)⟩,⟨⟨Z515,Z4099,Z515,Z515⟩,Z1447,Z2362,Z3449⟩,⟨(R Z640 u5 5),(R u36 Z1726 36),Z2477,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3913,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),(R u101 Z1999 101),(R u121 Z2936 121)⟩,⟨⟨(R u1 Z421 1),Z4000,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1268 121),Z2253,Z3261⟩,⟨⟨Z534,(R Z4130 u60 60),Z534,Z534⟩,Z1544,Z2382,Z3521⟩,⟨Z710,(R u51 (R u36 Z1773 36) 51),(R (R Z2567 u52 52) u58 58),Z3742⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3934,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1077 21),Z2064,(R u116 Z3087 116)⟩,⟨⟨Z472,Z4040,Z472,Z472⟩,Z1326,Z2299,Z3321⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4158,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,(R u32 Z1562 32),Z2402,Z3577⟩,⟨Z816,(R u37 Z1873 37),(R u37 (R u21 Z2720 21) 37),Z3782⟩⟩,⟨⟨⟨Z178,Z3955,Z178,Z178⟩,(R u21 Z1130 21),(R (R Z2141 u44 44) u58 58),(R u121 Z3144 121)⟩,⟨⟨Z495,(R Z4062 u60 60),Z495,Z495⟩,Z1368,Z2341,Z3393⟩,⟨Z606,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2437,Z3635⟩,⟨(R u20 Z894 20),(R u37 Z1907 37),Z2796,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u20 Z899 20),(R u37 Z1913 37),(R u51 Z2823 51)⟩,⟨⟨(R Z271 u5 5),(R Z3961 u79 79),(R Z271 u5 5),(R Z271 u5 5)⟩,(R u21 Z1143 21),Z2161,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z500,Z4083,Z500,Z500⟩,Z1390,Z2346,Z3418⟩,⟨Z611,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3654⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3896,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u51 (R u20 Z946 20) 51),(R u37 Z1970 37),(R u120 (R u116 Z2902 116) 120)⟩,⟨⟨(R Z378 u16 16),Z3984,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u120 Z1218 120),Z2205,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z520,Z4115,Z520,Z520⟩,(R u85 Z1478 85),Z2369,Z3460⟩,⟨Z654,Z1737,Z2486,Z3712⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3919 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1060 85),(R u36 Z2022 36),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z447 65),Z4008,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1288,Z2262,Z3293⟩,⟨⟨Z547,Z4136,Z547,Z547⟩,(R Z1549 u96 96),Z2388,Z3539⟩,⟨Z722,Z1809,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3758⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z3940 u79 79),(R u20 Z149 20),(R u20 Z149 20)⟩,(R u85 Z1103 85),(R u57 Z2080 57),(R Z3101 u122 122)⟩,⟨⟨Z477,(R Z4047 u60 60),Z477,Z477⟩,(R Z1338 u122 122),(R u101 Z2316 101),Z3328⟩,⟨⟨Z592,(R Z4166 u60 60),Z592,Z592⟩,Z1571,Z2413,Z3596⟩,⟨(R (R Z827 u79 79) u96 96),(R u101 Z1890 101),Z2753,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,Z927,(R u101 Z1936 101),(R Z2830 u56 56)⟩,⟨⟨Z288,(R Z3967 u79 79),Z288,Z288⟩,(R u85 Z1157 85),(R Z2168 u122 122),Z3193⟩,⟨⟨Z504,Z4087,Z504,Z504⟩,Z1423,Z2351,Z3433⟩,⟨Z615,(R u101 (R u65 Z1692 65) 101),Z2465,Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3902,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z984 u84 84) u115 115),(R u101 Z1986 101),(R u57 Z2924 57)⟩,⟨⟨Z403,Z3991,Z403,Z403⟩,(R u57 Z1239 57),Z2218,Z3246⟩,⟨⟨Z525,(R Z4121 u60 60),Z525,Z525⟩,(R u85 Z1490 85),Z2373,Z3508⟩,⟨Z671,Z1758,(R Z2537 u115 115),Z3718⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3924,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1065 85),(R u120 Z2045 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z462,Z4014,Z462,Z462⟩,(R (R Z1312 u28 28) u58 58),(R Z2273 u100 100),(R u120 Z3301 120)⟩,⟨⟨(R Z559 u79 79),Z4142,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u32 Z1554 32),Z2392,Z3566⟩,⟨Z742,(R u36 Z1822 36),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3762⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3945,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u85 Z1107 85),(R u121 Z2102 121),(R u57 Z3112 57)⟩,⟨⟨Z481,Z4052,Z481,Z481⟩,Z1355,Z2330,Z3335⟩,⟨Z597,Z1597,Z2425,Z3615⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1895 101),(R Z2777 u56 56),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z931 u84 84),(R u101 Z1940 101),(R Z2858 u115 115)⟩,⟨⟨(R Z298 u69 69),(R Z3972 u79 79),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1169 85),(R (R Z2191 u44 44) u59 59),(R Z3205 u122 122)⟩,⟨⟨Z510,Z4094,Z510,Z510⟩,(R (R Z1441 u84 84) u96 96),Z2358,Z3439⟩,⟨Z621,Z1712,Z2474,Z3668⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3909,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u20 Z992 20),(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z414 1),Z3997,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1251 57),Z2222,Z3258⟩,⟨⟨Z531,Z4125,Z531,Z531⟩,Z1533,Z2377,Z3514⟩,⟨Z700,Z1765,(R (R Z2562 u52 52) u58 58),Z3724⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3930,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1073 85),Z2052,(R u121 Z3037 121)⟩,⟨⟨Z469,Z4036,Z469,Z469⟩,Z1317,(R u37 Z2278 37),Z3317⟩,⟨⟨Z565,Z4147,Z565,Z565⟩,(R u32 Z1559 32),Z2399,Z3572⟩,⟨(R Z748 u16 16),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u37 (R u21 Z2710 21) 37),Z3776⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z3951,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,(R u85 Z1111 85),Z2135,(R u121 Z3137 121)⟩,⟨⟨Z489,Z4057,Z489,Z489⟩,(R (R Z1365 u28 28) u59 59),Z2336,Z3340⟩,⟨Z603,(R (R Z1604 u79 79) u96 96),(R Z2433 u79 79),Z3619⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2793 120),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u20 Z941 20),(R u37 Z1959 37),(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨Z336,(R (R Z3978 u60 60) u79 79),Z336,Z336⟩,(R u32 (R u20 Z1187 20) 32),(R Z2196 u59 59),(R Z3210 u122 122)⟩,⟨⟨Z516,Z4100,Z516,Z516⟩,(R u21 Z1458 21),Z2365,Z3452⟩,⟨(R Z642 u5 5),(R u36 Z1727 36),Z2482,Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3915 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R u20 Z1014 20) u28 28) u52 52),Z2009,(R u121 Z2937 121)⟩,⟨⟨Z429,Z4001,Z429,Z429⟩,(R u121 Z1271 121),Z2255,Z3262⟩,⟨⟨Z538,Z4131,Z538,Z538⟩,Z1545,Z2383,Z3522⟩,⟨Z711,(R u36 Z1774 36),(R u116 Z2579 116),Z3746⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3935,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1079 21),(R u57 Z2067 57),Z3088⟩,⟨⟨Z473,Z4041,Z473,Z473⟩,Z1328,(R u101 Z2304 101),Z3322⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4159,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R u32 Z1563 32),Z2404,Z3578⟩,⟨Z818,(R u37 Z1875 37),(R u101 (R u85 Z2736 85) 101),Z3783⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3956,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u21 Z1131 21),(R Z2142 u58 58),Z3155⟩,⟨⟨Z496,Z4063,Z496,Z496⟩,Z1370,Z2342,Z3395⟩,⟨Z607,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R Z2456 u44 44) u64 64),Z3639⟩,⟨(R u20 Z895 20),(R u37 Z1908 37),Z2797,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,Z901,(R u101 Z1932 101),(R u51 Z2824 51)⟩,⟨⟨Z284,(R Z3962 u79 79),Z284,Z284⟩,(R u21 Z1144 21),(R Z2164 u122 122),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z501,Z4084,Z501,Z501⟩,Z1391,Z2347,Z3424⟩,⟨Z612,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3656⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3897 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u51 Z954 51),(R u37 Z1972 37),(R u120 (R u116 Z2903 116) 120)⟩,⟨⟨Z400,Z3985,Z400,Z400⟩,(R u120 Z1224 120),Z2207,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z521,Z4116,Z521,Z521⟩,(R u85 Z1481 85),Z2370,Z3463⟩,⟨(R (R Z665 u69 69) u79 79),Z1755,Z2487,Z3713⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3920,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1061 85),(R u36 Z2024 36),(R u121 Z2942 121)⟩,⟨⟨Z455,(R Z4011 u60 60),Z455,Z455⟩,Z1296,Z2265,(R u120 Z3295 120)⟩,⟨⟨Z548,(R Z4138 u60 60),Z548,Z548⟩,(R Z1550 u96 96),Z2389,Z3559⟩,⟨Z723,(R (R Z1814 u100 100) u115 115),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3759⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3941,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1104 85),(R u121 Z2093 121),Z3105⟩,⟨⟨Z478,Z4048,Z478,Z478⟩,(R Z1339 u122 122),(R u101 Z2317 101),Z3331⟩,⟨⟨Z594,Z4167,Z594,Z594⟩,Z1572,Z2414,Z3610⟩,⟨Z830,(R u101 Z1891 101),Z2770,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,Z928,(R u101 Z1937 101),(R u120 Z2840 120)⟩,⟨⟨Z289,(R Z3968 u79 79),Z289,Z289⟩,(R u85 Z1166 85),(R Z2169 u122 122),Z3194⟩,⟨⟨Z505,Z4088,Z505,Z505⟩,Z1424,Z2353,Z3434⟩,⟨Z616,(R u101 (R u65 Z1698 65) 101),Z2466,Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3904,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z985 u84 84) u115 115),(R u101 Z1987 101),(R u57 Z2925 57)⟩,⟨⟨Z404,Z3992,Z404,Z404⟩,(R u57 Z1242 57),Z2219,Z3247⟩,⟨⟨Z528,Z4122,Z528,Z528⟩,(R u85 Z1493 85),Z2374,Z3509⟩,⟨Z678,(R Z1760 u100 100),Z2541,Z3719⟩⟩,⟨⟨⟨Z113,Z3926,Z113,Z113⟩,(R u85 Z1066 85),Z2046,(R u121 Z3026 121)⟩,⟨⟨Z463,Z4015,Z463,Z463⟩,(R (R Z1313 u30 30) u58 58),(R Z2274 u100 100),Z3302⟩,⟨⟨(R Z560 u79 79),Z4143,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u32 Z1556 32),Z2394,Z3568⟩,⟨Z743,(R u36 Z1825 36),(R u120 (R u116 Z2684 116) 120),Z3763⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3947,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1108 85),(R u121 Z2106 121),(R u57 Z3117 57)⟩,⟨⟨Z484,Z4054,Z484,Z484⟩,Z1358,Z2332,Z3337⟩,⟨Z598,(R (R Z1600 u79 79) u96 96),(R Z2430 u79 79),Z3616⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1896 101),(R u120 Z2790 120),Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3881,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z932 u84 84),(R u101 Z1941 101),(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨Z300,(R Z3973 u79 79),Z300,Z300⟩,(R u85 Z1170 85),(R (R Z2193 u44 44) u59 59),(R Z3206 u122 122)⟩,⟨⟨Z512,(R Z4097 u60 60),Z512,Z512⟩,(R (R Z1445 u84 84) u96 96),Z2359,Z3445⟩,⟨Z622,(R u36 Z1723 36),Z2475,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3910,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u20 Z1001 20),(R u101 Z1997 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z417 1),Z3998,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1256,Z2250,Z3259⟩,⟨⟨Z532,Z4127,Z532,Z532⟩,Z1536,Z2379,Z3515⟩,⟨Z705,(R u36 Z1770 36),(R (R Z2563 u52 52) u58 58),Z3733⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3931,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u120 Z2053 120),(R u121 Z3038 121)⟩,⟨⟨Z470,Z4037,Z470,Z470⟩,Z1319,(R u37 Z2287 37),Z3318⟩,⟨⟨Z567,(R Z4156 u60 60),Z567,Z567⟩,(R u32 Z1560 32),Z2400,Z3574⟩,⟨(R Z749 u16 16),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u37 (R u21 Z2716 21) 37),Z3778⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z3952,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,Z1128,(R (R Z2138 u44 44) u58 58),(R u121 Z3138 121)⟩,⟨⟨Z491,Z4059,Z491,Z491⟩,(R (R Z1366 u28 28) u59 59),Z2339,Z3341⟩,⟨Z604,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R Z2434 u79 79),Z3620⟩,⟨(R u85 (R u65 Z875 65) 85),Z1905,(R u120 Z2794 120),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u51 (R u20 Z943 20) 51),(R u37 Z1960 37),(R u120 (R u116 Z2896 116) 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z3979 u79 79),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u32 (R u20 Z1193 20) 32),Z2197,Z3211⟩,⟨⟨Z517,Z4101,Z517,Z517⟩,(R u21 Z1462 21),Z2366,Z3454⟩,⟨(R Z643 u5 5),(R u36 Z1728 36),Z2483,Z3707⟩⟩,⟨⟨⟨Z87,Z3916,Z87,Z87⟩,(R (R (R u20 Z1015 20) u28 28) u52 52),Z2011,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z434 65),Z4002,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1274 121),Z2256,Z3263⟩,⟨⟨Z541,Z4132,Z541,Z541⟩,Z1546,Z2385,Z3524⟩,⟨Z713,(R u51 (R u36 Z1775 36) 51),(R u116 Z2583 116),Z3749⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3937 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1080 21),(R u57 Z2070 57),(R u116 Z3095 116)⟩,⟨⟨Z474,Z4042,Z474,Z474⟩,Z1331,(R u101 Z2310 101),Z3323⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4160,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1565,Z2408,Z3579⟩,⟨Z821,(R u37 Z1879 37),(R u101 (R u85 Z2742 85) 101),Z3784⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z3958 u60 60),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R u21 Z1133 21),(R (R Z2143 u44 44) u58 58),Z3158⟩,⟨⟨Z497,Z4064,Z497,Z497⟩,Z1373,Z2343,Z3401⟩,⟨Z608,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2457 u16 16) u44 44),Z3641⟩,⟨(R u20 Z896 20),(R u37 Z1909 37),Z2798,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,Z903,(R u101 Z1933 101),(R u51 Z2825 51)⟩,⟨⟨Z286,(R Z3964 u79 79),Z286,Z286⟩,Z1154,(R Z2166 u122 122),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z502,Z4085,Z502,Z502⟩,Z1392,Z2348,Z3427⟩,⟨Z613,(R u37 (R u1 Z1677 1) 37),Z2463,Z3658⟩⟩,⟨⟨⟨Z61,Z3898,Z61,Z61⟩,(R u51 Z956 51),(R u37 Z1974 37),(R u120 Z2909 120)⟩,⟨⟨Z401,Z3986,Z401,Z401⟩,(R (R Z1229 u84 84) u96 96),Z2211,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z522,Z4118,Z522,Z522⟩,(R u85 Z1482 85),Z2371,Z3467⟩,⟨(R (R Z666 u69 69) u79 79),Z1756,Z2488,Z3715⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3921,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1062 85),(R u36 Z2029 36),(R u121 Z2943 121)⟩,⟨⟨Z459,(R Z4012 u60 60),Z459,Z459⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2268,Z3296⟩,⟨⟨Z554,Z4139,Z554,Z554⟩,(R Z1552 u96 96),Z2390,Z3563⟩,⟨Z737,(R (R Z1815 u100 100) u115 115),(R (R u51 Z2617 51) u52 52),Z3760⟩⟩,⟨⟨⟨(R u36 (R u20 Z151 20) 36),Z3942,(R u36 (R u20 Z151 20) 36),(R u36 (R u20 Z151 20) 36)⟩,(R u85 Z1105 85),(R u121 Z2096 121),(R u57 Z3106 57)⟩,⟨⟨Z479,Z4049,Z479,Z479⟩,(R Z1340 u122 122),Z2325,Z3333⟩,⟨Z595,Z1579,Z2416,Z3613⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1892 101),Z2771,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,Z929,(R u101 Z1938 101),(R u120 Z2841 120)⟩,⟨⟨Z293,(R Z3970 u79 79),Z293,Z293⟩,(R u85 Z1167 85),Z2170,Z3200⟩,⟨⟨Z506,Z4092,Z506,Z506⟩,Z1430,Z2354,Z3436⟩,⟨Z617,(R u101 (R u65 Z1703 65) 101),Z2470,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3907,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z986 u84 84) u115 115),(R u101 Z1988 101),(R u57 Z2926 57)⟩,⟨⟨Z405,Z3995,Z405,Z405⟩,(R u57 Z1245 57),Z2220,Z3253⟩,⟨⟨Z529,Z4123,Z529,Z529⟩,Z1496,Z2375,Z3510⟩,⟨(R (R Z694 u16 16) u30 30),(R Z1761 u100 100),Z2551,Z3721⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3927,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1068 85),(R u120 Z2047 120),(R u121 Z3028 121)⟩,⟨⟨Z465,Z4016,Z465,Z465⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2275 u100 100),(R u120 Z3304 120)⟩,⟨⟨(R Z561 u79 79),(R Z4145 u60 60),(R Z561 u79 79),(R Z561 u79 79)⟩,(R u32 Z1557 32),Z2395,Z3569⟩,⟨Z744,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u116 (R (R (R Z2697 u84 84) u100 100) u115 115) 116),Z3764⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z3948,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,(R u85 Z1109 85),Z2112,(R u57 Z3118 57)⟩,⟨⟨Z486,Z4055,Z486,Z486⟩,(R (R Z1363 u28 28) u59 59),Z2333,Z3338⟩,⟨Z600,(R (R Z1602 u79 79) u96 96),(R Z2431 u79 79),Z3617⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1898 101),(R u120 Z2791 120),Z3820⟩⟩⟩,⟨⟨⟨⟨Z35,Z3882,Z35,Z35⟩,(R Z933 u84 84),Z1957,(R u120 (R u116 Z2890 116) 120)⟩,⟨⟨Z320,(R Z3975 u79 79),Z320,Z320⟩,Z1180,(R (R Z2194 u44 44) u59 59),(R Z3207 u122 122)⟩,⟨⟨Z513,(R Z4098 u60 60),Z513,Z513⟩,(R (R Z1446 u84 84) u96 96),Z2361,Z3447⟩,⟨(R Z639 u5 5),(R u36 Z1724 36),Z2476,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3912,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z1998 101),(R u121 Z2935 121)⟩,⟨⟨(R u1 Z420 1),Z3999,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 Z1265 121),Z2252,Z3260⟩,⟨⟨Z533,Z4128,Z533,Z533⟩,Z1543,Z2380,Z3517⟩,⟨Z709,(R u51 (R u36 Z1771 36) 51),(R (R Z2565 u52 52) u58 58),Z3735⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3932,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,(R u120 Z2057 120),(R u121 Z3041 121)⟩,⟨⟨Z471,Z4039,Z471,Z471⟩,Z1325,(R u37 Z2291 37),Z3319⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4157 u60 60),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u32 Z1561 32),Z2401,Z3575⟩,⟨Z814,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u37 (R u21 Z2719 21) 37),Z3780⟩⟩,⟨⟨⟨Z172,Z3953,Z172,Z172⟩,Z1129,(R (R Z2140 u44 44) u58 58),(R u121 Z3143 121)⟩,⟨⟨Z492,Z4060,Z492,Z492⟩,(R Z1367 u59 59),Z2340,Z3380⟩,⟨Z605,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2435,Z3632⟩,⟨Z883,(R u37 Z1906 37),(R u120 Z2795 120),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u20 Z944 20),(R u37 Z1961 37),(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨Z353,(R Z3980 u79 79),Z353,Z353⟩,(R u20 Z1194 20),Z2200,Z3231⟩,⟨⟨Z518,Z4102,Z518,Z518⟩,(R Z1470 u30 30),Z2367,Z3456⟩,⟨(R Z644 u5 5),Z1729,Z2484,Z3708⟩⟩,⟨⟨⟨Z88,Z3917,Z88,Z88⟩,(R u21 Z1046 21),(R u36 Z2016 36),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z443 65),Z4006,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1277 121),Z2259,Z3291⟩,⟨⟨Z542,Z4133,Z542,Z542⟩,(R Z1547 u96 96),Z2386,Z3525⟩,⟨Z715,(R u51 Z1782 51),Z2586,Z3752⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3938,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1083 21),(R u57 Z2074 57),(R u116 Z3096 116)⟩,⟨⟨Z475,Z4044,Z475,Z475⟩,(R Z1336 u122 122),(R u101 Z2311 101),Z3325⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4161,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1566,Z2409,Z3589⟩,⟨(R (R Z824 u79 79) u96 96),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101),Z3786⟩⟩,⟨⟨⟨Z247,Z3959,Z247,Z247⟩,(R u21 Z1140 21),Z2147,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z498,Z4081,Z498,Z498⟩,Z1388,Z2344,Z3412⟩,⟨Z609,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3652⟩,⟨(R u20 Z897 20),(R u37 Z1910 37),Z2804,Z3861⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
