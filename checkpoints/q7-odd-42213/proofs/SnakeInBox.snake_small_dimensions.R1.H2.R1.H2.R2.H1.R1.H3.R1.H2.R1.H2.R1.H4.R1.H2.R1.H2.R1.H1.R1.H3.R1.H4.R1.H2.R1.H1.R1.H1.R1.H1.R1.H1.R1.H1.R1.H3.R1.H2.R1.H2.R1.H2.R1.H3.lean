import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2695898 : Store4 := (node (node (node (node (node (lf 1106053) (lf 132503030800529) (lf 14967038159) (lf 3473729)) (node (lf 12147925139) (lf 136351858458792) (lf 1080992019110461608) (lf 3252619)) (node (lf 999903581619568790) (lf 1695949) (lf 2023603) (lf 136351656640566)) (node (lf 128105521160357) (lf 1761367) (lf 210014909087806) (lf 128105521160357))) (node (node (lf 13355786375) (lf 33538661834789) (lf 141302345441489) (lf 3539285)) (node (lf 118209782145159) (lf 8389107771) (lf 139104127590573) (lf 3539325)) (node (lf 1315079681447624741) (lf 16040730831) (lf 3080313) (lf 138552693194836)) (node (lf 1417261) (lf 9076798001593970114710) (lf 3514795) (lf 1417261))) (node (node (lf 9731940485) (lf 828761849185206420) (lf 130307766132901) (lf 3473761)) (node (lf 14832378011) (lf 516155) (lf 131957436039342) (lf 126453501706256)) (node (lf 30239724216359) (lf 123709085573265) (lf 1024123) (lf 131956831289446)) (node (lf 3288719399) (lf 9224371956933029675162) (lf 3309863) (lf 3288719399))) (node (node (lf 6493974569610265067656) (lf 101717107859607) (lf 9076870068535266394310) (lf 3195245)) (node (lf 990895282853150860) (lf 125907840311429) (lf 141303419363505) (lf 1474612)) (node (lf 819750800968704134) (lf 981902380739747986) (lf 141304224768237) (lf 819750800968704134)) (node (lf 1450033) (lf 139103322218701) (lf 3391797) (lf 1450033)))) (node (node (node (lf 9463472261) (lf 3691421747) (lf 1585320401457250336) (lf 3375433)) (node (lf 14295408773) (lf 8254906427) (lf 68727060930661) (lf 3449251)) (node (lf 1318945) (lf 14027432133) (lf 1859795) (lf 1835104)) (node (lf 8560118009301034123428) (lf 188022797295638) (lf 141304224751841) (lf 8560118009301034123428))) (node (node (lf 13355901063) (lf 1387141674136125476) (lf 9445746397716005191840) (lf 3473751)) (node (lf 2214780937) (lf 8389107757) (lf 1135039063399170220) (lf 3441023)) (node (lf 99517145063557) (lf 13893165199) (lf 141303956299993) (lf 131955757547606)) (node (lf 4094009381) (lf 136904298930389) (lf 3490065) (lf 4094009381))) (node (node (lf 13758734477) (lf 34638307680295) (lf 1062977070778040484) (lf 3375461)) (node (lf 12684845197) (lf 12819325111) (lf 62129856946225) (lf 98967321215016)) (node (lf 1324114368627277863) (lf 132505178579089) (lf 16980598971) (lf 138554572243056)) (node (lf 7449600047) (lf 191323345518685) (lf 3457321) (lf 7449600047))) (node (node (lf 7674638256168252850312) (lf 7010591510958326464662) (lf 9076870068535266164902) (lf 3342703)) (node (lf 12819112087) (lf 127008023109831) (lf 141303419314385) (lf 125356405981236)) (node (lf 22542605918217) (lf 22817710100) (lf 141304224653533) (lf 22542605918217)) (node (lf 7583703085) (lf 14832804045) (lf 3522869) (lf 7583703085)))) (node (node (node (lf 11074117765) (lf 12282405043) (lf 123710025179345) (lf 3490121)) (node (lf 1237015) (lf 12819325107) (lf 1639378441600868396) (lf 3187075)) (node (lf 6509830161) (lf 14832738501) (lf 16712130791) (lf 2031736)) (node (lf 8560118009301034107016) (lf 122610110881991) (lf 141304157634784) (lf 8560118009301034107016))) (node (node (lf 2751602697) (lf 103916265447603) (lf 15504023779) (lf 3293533)) (node (lf 153933775552520) (lf 139100906021045) (lf 7584210991) (lf 92368640737296)) (node (lf 125906229502117) (lf 8781650092566125265038) (lf 141303956054201) (lf 126458870415456)) (node (lf 12685025453) (lf 136354476007636) (lf 3424537) (lf 12685025453))) (node (node (lf 11745222791) (lf 1396149973036711958) (lf 1892455) (lf 3506533)) (node (lf 12684894357) (lf 4228358177) (lf 1657386792662171696) (lf 117659019165736)) (node (lf 127005338443943) (lf 1080978823360118928) (lf 68727732019293) (lf 127005338443943)) (node (lf 16040468655) (lf 139103322218715) (lf 3195179) (lf 16040468655))) (node (node (lf 14161191059) (lf 9076653869361651826838) (lf 128108608659625) (lf 3457393)) (node (lf 12819062935) (lf 117661570228358) (lf 9445818464107209818288) (lf 138550545711156)) (node (lf 1333088032240467976) (lf 121510599237829) (lf 1153060609606779068) (lf 1333088032240467976)) (node (lf 7583703057) (lf 6510338135) (lf 3473719) (lf 7583703057)))) (node (node (node (lf 13221798021) (lf 12282388627) (lf 141302345474265) (lf 3391829)) (node (lf 118209782145171) (lf 16845856923) (lf 139104396091597) (lf 3416479)) (node (lf 15100813457) (lf 15906480269) (lf 16577781943) (lf 125358553464916)) (node (lf 1433773) (lf 8191327264458147414166) (lf 3350935) (lf 1433773))) (node (node (lf 92918464454791) (lf 103916265447573) (lf 195720318328868) (lf 3318163)) (node (lf 1794203) (lf 16980091061) (lf 132507192058031) (lf 116557896908816)) (node (lf 1026919682631073957) (lf 7583965201) (lf 1153058410315055288) (lf 126459138850916)) (node (lf 15906218149) (lf 16846151899) (lf 3326245) (lf 15906218149))) (node (node (lf 44533509398537) (lf 101717107957911) (lf 196819964190758) (lf 3424615)) (node (lf 990879889287708812) (lf 175926021586976) (lf 1657386792527724592) (lf 131952670539816)) (node (lf 100617059360903) (lf 14295916691) (lf 1711436586065690716) (lf 100617059360903)) (node (lf 12819226767) (lf 16980353243) (lf 3178801) (lf 12819226767))) (node (node (lf 7748434236364146507923) (lf 136901614297257) (lf 136905372803301) (lf 3359091)) (node (lf 14966841499) (lf 22012362760) (lf 24831279154) (lf 123157516910646)) (node (lf 101716168335525) (lf 990910679573217428) (lf 8255299647) (lf 101716168335525)) (node (lf 132503030849681) (lf 123710025162959) (lf 3350935) (lf 132503030849681))))) (node (node (node (node (lf 1204357) (lf 797232803100295312) (lf 1008928926708973774) (lf 3506497)) (node (lf 14295408787) (lf 4094124083) (lf 1117024664621465768) (lf 3375481)) (node (lf 999903581619568782) (lf 1794253) (lf 2056419) (lf 138550679928886)) (node (lf 128105521225897) (lf 22952001623) (lf 210014908956734) (lf 128105521225897))) (node (node (lf 11208351879) (lf 33538661834773) (lf 141302345441441) (lf 3359063)) (node (lf 963870385950048390) (lf 68723570860085) (lf 130307497500845) (lf 3359103)) (node (lf 99517413531813) (lf 14027448463) (lf 3080313) (lf 123159664394326)) (node (lf 3288703013) (lf 123709622509781) (lf 3547567) (lf 3288703013))) (node (node (lf 11611021453) (lf 846776247694688404) (lf 128108474179749) (lf 3490145)) (node (lf 10403094669) (lf 4228309039) (lf 131407076245678) (lf 131951059927056)) (node (lf 56628003282983) (lf 132505178595473) (lf 8389615675) (lf 136354877866086)) (node (lf 4228259887) (lf 1810525) (lf 3375401) (lf 4228259887))) (node (node (lf 7674566190327676371080) (lf 105015642841255) (lf 9076870068535266394278) (lf 3342701)) (node (lf 10805797015) (lf 125908377182341) (lf 132507057856721) (lf 116560312827956)) (node (lf 1035923583082487942) (lf 1744981) (lf 141304224768189) (lf 1035923583082487942)) (node (lf 3288719401) (lf 15101305037) (lf 3424565) (lf 3288719401)))) (node (node (node (lf 10000343173) (lf 3959857203) (lf 1585320401323032608) (lf 3408201)) (node (lf 14295670933) (lf 12819341499) (lf 62129722662957) (lf 3473785)) (node (lf 270353) (lf 14832771277) (lf 1859763) (lf 1867876)) (node (lf 8560081976655523119240) (lf 188022797295638) (lf 141304224686305) (lf 8560081976655523119240))) (node (node (lf 13356032135) (lf 1387141674136125460) (lf 9445746397716005126304) (lf 3490135)) (node (lf 2214764553) (lf 68723570810925) (lf 1135037413527748780) (lf 3473791)) (node (lf 125906229469349) (lf 16040845519) (lf 136905775325369) (lf 136353804124246)) (node (lf 7315234853) (lf 123159866687700) (lf 3293461) (lf 7315234853))) (node (node (lf 9731956871) (lf 30239992635415) (lf 1044961022799544484) (lf 3391845)) (node (lf 14832328845) (lf 12819292335) (lf 62129856716849) (lf 100066832859176)) (node (lf 1324114369164197927) (lf 132506252353681) (lf 16846119099) (lf 138555109113976)) (node (lf 11879702695) (lf 191323345494100) (lf 3506473) (lf 11879702695))) (node (node (lf 7674638256168252833928) (lf 9076653869361651925158) (lf 9076870067985174806694) (lf 3375473)) (node (lf 14966595735) (lf 118211393151111) (lf 9445818464107210014928) (lf 126455917625396)) (node (lf 26940786647049) (lf 186923151433748) (lf 141304224653501) (lf 26940786647049)) (node (lf 3288670225) (lf 16980353237) (lf 3359031) (lf 3288670225)))) (node (node (node (lf 13221601413) (lf 12550840499) (lf 141302345490649) (lf 3539273)) (node (lf 5838921751) (lf 12819325083) (lf 139104396091621) (lf 3219847)) (node (lf 1319057) (lf 15906480325) (lf 16712130775) (lf 2064508)) (node (lf 385069) (lf 119311441649815) (lf 141304157569248) (lf 385069))) (node (node (lf 139273) (lf 101716973740197) (lf 15436906723) (lf 3342685)) (node (lf 153933775536136) (lf 16980091067) (lf 7449927727) (lf 98965710602256)) (node (lf 125905692565637) (lf 1712209) (lf 136904835801273) (lf 131956428636256)) (node (lf 15906250925) (lf 14832853203) (lf 3473689) (lf 15906250925))) (node (node (lf 13892706439) (lf 1396146124410372118) (lf 24025874535) (lf 3539301)) (node (lf 14832377997) (lf 4228259873) (lf 13577312605488510795824) (lf 123156577386536)) (node (lf 100616656707719) (lf 1080987069898670224) (lf 68727732019261) (lf 100616656707719)) (node (lf 12819226791) (lf 15101305051) (lf 3244331) (lf 12819226791))) (node (node (lf 14161207443) (lf 9076653868811560468630) (lf 136905372803303) (lf 3482023)) (node (lf 14966546583) (lf 126457663250566) (lf 9445818464106941382832) (lf 1490998)) (node (lf 1333091880732508168) (lf 121510599237781) (lf 1139548160517701820) (lf 1333091880732508168)) (node (lf 91882494582086001678942224) (lf 192420978090070) (lf 3506487) (lf 91882494582086001678942224)))) (node (node (node (lf 7231862348606289805445) (lf 12550824083) (lf 123709890961569) (lf 3424597)) (node (lf 12282159239) (lf 9224227824150620029082) (lf 139104396091565) (lf 3441021)) (node (lf 1351717) (lf 8707854109071898083468) (lf 16577650871) (lf 126458065109076)) (node (lf 1532077) (lf 9076798002144061571222) (lf 3416479) (lf 1532077))) (node (node (lf 92918464454789) (lf 101716973625493) (lf 23891583012) (lf 3375457)) (node (lf 12550627475) (lf 16980091053) (lf 132507191861423) (lf 117657408552976)) (node (lf 1026915284316102788) (lf 62128917192721) (lf 1121531562716496056) (lf 131956697071716)) (node (lf 15906349229) (lf 14967070875) (lf 3211559) (lf 15906349229))) (node (node (lf 82209907429036952849055752) (lf 105015777091751) (lf 128108608413863) (lf 3457383)) (node (lf 990895282853200020) (lf 175925887369248) (lf 141303419363565) (lf 136350717116456)) (node (lf 127005875364007) (lf 14698602707) (lf 1711436586065690684) (lf 127005875364007)) (node (lf 16040583343) (lf 123709890928845) (lf 3227955) (lf 16040583343))) (node (node (lf 1220629) (lf 136901614280873) (lf 132506789388457) (lf 3391859)) (node (lf 14966841487) (lf 2686984) (lf 2056439) (lf 125356540198966)) (node (lf 101716705222823) (lf 972894631594852500) (lf 8255168575) (lf 101716705222823)) (node (lf 97318390276241) (lf 15101321431) (lf 3375425) (lf 97318390276241))))) (node (node (node (node (lf 1204359) (lf 1080961229026328744) (lf 1843297) (lf 3522881)) (node (lf 117110136283283) (lf 8254890043) (lf 1117024664621449384) (lf 3408249)) (node (lf 999903581619536014) (lf 1794255) (lf 2056403) (lf 1736788)) (node (lf 128105521160329) (lf 188022797295638) (lf 210014103650366) (lf 128105521160329))) (node (node (lf 13355835527) (lf 29140480991253) (lf 9445746397716005191888) (lf 3408215)) (node (lf 2214780949) (lf 4094074925) (lf 139104127393965) (lf 3383707)) (node (lf 95119098552453) (lf 14966972615) (lf 3080313) (lf 125358687682646)) (node (lf 4094042157) (lf 136903762043093) (lf 3383707) (lf 4094042157))) (node (node (lf 13758505101) (lf 846777897163456660) (lf 130307497435301) (lf 3514795)) (node (lf 12684845205) (lf 516151) (lf 1974385) (lf 136349106503696)) (node (lf 56628540153895) (lf 132506252353741) (lf 1007675) (lf 138553901154406)) (node (lf 7449485359) (lf 68725987057749) (lf 3408169) (lf 7449485359))) (node (node (lf 7674638247921714299016) (lf 100617327796375) (lf 8781695141208057757862) (lf 3211631)) (node (lf 12819112091) (lf 116561924366468) (lf 132507057856689) (lf 117659824472116)) (node (lf 1384489) (lf 22817767509) (lf 139105067180253) (lf 1384489)) (node (lf 7583703087) (lf 16980386013) (lf 3473717) (lf 7583703087)))) (node (node (node (lf 11074084997) (lf 3959873587) (lf 123710025212121) (lf 3424585)) (node (lf 117110136283269) (lf 12685107355) (lf 68727060930605) (lf 3506553)) (node (lf 6509830161) (lf 15906513101) (lf 1728691) (lf 1884262)) (node (lf 8560118005452542083208) (lf 119311441748167) (lf 141303956250849) (lf 8560118005452542083208))) (node (node (lf 7305658333200028598407) (lf 1387137825643986964) (lf 9445746397715736690848) (lf 3539287)) (node (lf 153933775552532) (lf 11658900734477227950124) (lf 1957999) (lf 3506559)) (node (lf 125905424130181) (lf 14966972559) (lf 141303956185305) (lf 138552827412566)) (node (lf 7315365933) (lf 136354006221012) (lf 3375385) (lf 7315365933))) (node (node (lf 11745239183) (lf 34638307581975) (lf 1062975421309026468) (lf 3424613)) (node (lf 14832607387) (lf 105015844192430) (lf 62129722499121) (lf 1376296)) (node (lf 100617059377319) (lf 1080987069898670284) (lf 138555311210682) (lf 100617059377319)) (node (lf 12819243183) (lf 1567320846489067604) (lf 3522857) (lf 12819243183))) (node (node (lf 10134659219) (lf 9076653869361651925142) (lf 132506789404901) (lf 3408241)) (node (lf 14966595727) (lf 127007486173319) (lf 9445818464107210014896) (lf 131953475846196)) (node (lf 10920688686960707141640) (lf 121510599237843) (lf 1153060609606910172) (lf 10920688686960707141640)) (node (lf 7583703081) (lf 16980353229) (lf 3408183) (lf 7583703081)))) (node (node (node (lf 11074183301) (lf 12148170899) (lf 141302345490641) (lf 3293521)) (node (lf 12282159251) (lf 16845889723) (lf 132507057823949) (lf 3375485)) (node (lf 1843361) (lf 13758931085) (lf 16712130743) (lf 117661971955796)) (node (lf 483373) (lf 118211661586583) (lf 141303889133792) (lf 483373))) (node (node (lf 2751602697) (lf 103915996995749) (lf 1876069) (lf 3162463)) (node (lf 1269907) (lf 12685058221) (lf 1648379043718676526) (lf 100065222246416)) (node (lf 125906229436549) (lf 7584096337) (lf 1153058410315186392) (lf 136354475212896)) (node (lf 12684992677) (lf 16846135515) (lf 3490073) (lf 12684992677))) (node (node (lf 13892968591) (lf 1396149973036613654) (lf 196819964190758) (lf 3359079)) (node (lf 14832279693) (lf 175926021685296) (lf 13577312605488510795824) (lf 125355600674856)) (node (lf 127005875314855) (lf 14430150867) (lf 68727731888189) (lf 127005875314855)) (node (lf 11745419407) (lf 139103053766869) (lf 3309867) (lf 11745419407))) (node (node (lf 12013756563) (lf 101717107974313) (lf 132506789404841) (lf 3506545)) (node (lf 12819062927) (lf 2687056) (lf 9445818463007429755056) (lf 116560447045686)) (node (lf 1333091880732491784) (lf 119311307415701) (lf 1153060608667254972) (lf 1333091880732491784)) (node (lf 97318524493969) (lf 123710025195735) (lf 3522871) (lf 97318524493969)))) (node (node (node (lf 10134560903) (lf 837769598330101906) (lf 141302345474257) (lf 3473749)) (node (lf 14429642887) (lf 1548349) (lf 132507057627309) (lf 3473789)) (node (lf 55528894308389) (lf 14027448519) (lf 2039929) (lf 131955623329876)) (node (lf 1532079) (lf 9076770979996205891734) (lf 3449251) (lf 1532079))) (node (node (lf 92368171745412) (lf 846777897163571364) (lf 195720318328868) (lf 3408225)) (node (lf 14698111123) (lf 1135011022429913260) (lf 131407143362735) (lf 123154966773776)) (node (lf 1026919682631049348) (lf 1513271053890756624) (lf 1153058409375531192) (lf 136354743648356)) (node (lf 15906218125) (lf 14698569883) (lf 3227943) (lf 15906218125))) (node (node (lf 114910844559503) (lf 105015777091735) (lf 127008828350631) (lf 3506535)) (node (lf 990895282853200012) (lf 125908377247941) (lf 132507192107217) (lf 138549740404776)) (node (lf 127005338427527) (lf 14430134419) (lf 1711436586065559612) (lf 127005338427527)) (node (lf 16040452239) (lf 139103322218709) (lf 3277107) (lf 16040452239))) (node (node (lf 5704687637) (lf 101717040857256) (lf 136904835899561) (lf 3473779)) (node (lf 855771900466610318) (lf 22012362760) (lf 2023651) (lf 126456051843126)) (node (lf 97318121824393) (lf 990909030104334484) (lf 7449862207) (lf 97318121824393)) (node (lf 132503030833321) (lf 15101321423) (lf 3408193) (lf 132503030833321))))) (node (node (node (node (lf 9798992004) (lf 1466419) (lf 1585320401457348640) (lf 3547567)) (node (lf 12147925125) (lf 4228341811) (lf 1941613) (lf 3424633)) (node (lf 999903581216882830) (lf 14631420108) (lf 2056371) (lf 1753174)) (node (lf 6789194545579406164104) (lf 22951944214) (lf 141304224751857) (lf 6789194545579406164104))) (node (node (lf 11208417415) (lf 33538661720085) (lf 8302034753247350751392) (lf 3424599)) (node (lf 1543675913) (lf 8389107765) (lf 1080994217999302828) (lf 3408255)) (node (lf 125905692598437) (lf 16040714439) (lf 3080313) (lf 126458199326806)) (node (lf 7315267629) (lf 136904298930391) (lf 3293453) (lf 7315267629))) (node (node (lf 112711552868493) (lf 1499191) (lf 1062977070778040516) (lf 3539297)) (node (lf 14832328853) (lf 516143) (lf 62129856946257) (lf 138548129792016)) (node (lf 1324087980348211239) (lf 123709085556881) (lf 16980599003) (lf 136355548954736)) (node (lf 7449468967) (lf 191321466445908) (lf 3424553) (lf 7449468967))) (node (node (lf 7674638256168252850316) (lf 135802505322663) (lf 9076843046387410583718) (lf 3285391)) (node (lf 14966595739) (lf 125358017388676) (lf 141303419347121) (lf 123157382692916)) (node (lf 26940786663461) (lf 186923151433748) (lf 139105067180221) (lf 26940786663461)) (node (lf 3288703017) (lf 139103053717709) (lf 3506485) (lf 3288703017)))) (node (node (node (lf 13221568645) (lf 1378133375436881971) (lf 123710025212065) (lf 3457353)) (node (lf 954862087049461892) (lf 16845873339) (lf 68726792429613) (lf 3539321)) (node (lf 794657) (lf 14027432077) (lf 1126035161941164210) (lf 1966192)) (node (lf 8560118009301034123400) (lf 119311441748119) (lf 141304157634800) (lf 8560118009301034123400))) (node (node (lf 1122313) (lf 1387141674136010772) (lf 9445746396616225063072) (lf 3178845)) (node (lf 153933104447496) (lf 12685107381) (lf 7584211047) (lf 3539327)) (node (lf 99517413499013) (lf 16040714383) (lf 141303956185273) (lf 125359358771296)) (node (lf 11879686309) (lf 136354476007638) (lf 3408153) (lf 11879686309))) (node (node (lf 13892722831) (lf 1396149973036711974) (lf 1062977070777794724) (lf 3457381)) (node (lf 10805747853) (lf 4228358193) (lf 1657386792662171728) (lf 116559507521576)) (node (lf 96218610196615) (lf 1008921229322190992) (lf 2072701) (lf 96218610196615)) (node (lf 11879702671) (lf 123709890978005) (lf 3162411) (lf 11879702671))) (node (node (lf 10403094675) (lf 9076626847213796245654) (lf 136904835916005) (lf 3441009)) (node (lf 10403111055) (lf 127008023044231) (lf 8892402629997261095088) (lf 136351522422836)) (node (lf 1333091880732508196) (lf 119311307530437) (lf 1153060609606910140) (lf 1333091880732508196)) (node (lf 62125695639569) (lf 1826911) (lf 3424567) (lf 62125695639569)))) (node (node (node (lf 13221666949) (lf 12550856883) (lf 141302345490593) (lf 3375445)) (node (lf 14429642899) (lf 12550824091) (lf 132507057823917) (lf 3391869)) (node (lf 15100813457) (lf 15906611405) (lf 16577781975) (lf 123159530176596)) (node (lf 163831125229612) (lf 9076798002144061571270) (lf 3187075) (lf 163831125229612))) (node (node (lf 335881) (lf 103916265447589) (lf 23891640421) (lf 3211615)) (node (lf 1532059) (lf 139100905971885) (lf 132507192058063) (lf 1179664)) (node (lf 810742502202318980) (lf 6510223377) (lf 1153058410315186360) (lf 138553498501216)) (node (lf 11611185293) (lf 14967070931) (lf 3522841) (lf 11611185293))) (node (node (lf 927837190414786694) (lf 101717107957927) (lf 24025817126) (lf 3408231)) (node (lf 846764701211852940) (lf 175926021685280) (lf 1657386792661942320) (lf 126455112319016)) (node (lf 127004935774343) (lf 14698586323) (lf 68726792364093) (lf 127004935774343)) (node (lf 16040452263) (lf 14832853205) (lf 3326251) (lf 16040452263))) (node (node (lf 14161240211) (lf 136901614297269) (lf 136904835915945) (lf 3539313)) (node (lf 14966546575) (lf 22012362760) (lf 1007667) (lf 117659958689846)) (node (lf 97318121824421) (lf 990910679573217476) (lf 8255299679) (lf 97318121824421)) (node (lf 132503030849705) (lf 15101321435) (lf 3178813) (lf 132503030849705)))) (node (node (node (lf 11208302727) (lf 1482805) (lf 141302345474209) (lf 3490133)) (node (lf 14429905047) (lf 4094124085) (lf 139104127590605) (lf 3506557)) (node (lf 55528894341157) (lf 14966989007) (lf 3080313) (lf 136353669906516)) (node (lf 12483674284) (lf 9076798002144061472918) (lf 3482023) (lf 12483674284))) (node (node (lf 17985536013) (lf 846777897163571348) (lf 130307766132933) (lf 3440993)) (node (lf 10805797013) (lf 1564735) (lf 131957436235950) (lf 125353990062096)) (node (lf 1368103) (lf 132506252353743) (lf 2056315) (lf 138553766936676)) (node (lf 8707709976289488437388) (lf 16846119067) (lf 3260711) (lf 8707709976289488437388))) (node (node (lf 97317584773261) (lf 135802505339063) (lf 131407143297191) (lf 3539303)) (node (lf 990895282450497676) (lf 117111747289221) (lf 132507192107185) (lf 100067638165556)) (node (lf 127005875298439) (lf 14698569875) (lf 1711436585126035516) (lf 127005875298439)) (node (lf 8781505959783715618958) (lf 15101305045) (lf 3375413) (lf 8781505959783715618958))) (node (node (lf 151738242203669) (lf 136351858475176) (lf 136905372803241) (lf 3506547)) (node (lf 999887088542466190) (lf 22012362760) (lf 2023635) (lf 131953610063926)) (node (lf 101716168335497) (lf 990910679573102740) (lf 210014909087838) (lf 101716168335497)) (node (lf 132503030833297) (lf 14967070935) (lf 3440961) (lf 132503030833297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c23a6c3eb0ae5 0x18fa134c2690a02 0x1d3e2d882718d12 0x21c09782b50489) (w 0x1d4e108826c8ea3 0x1d5604381290489 0xd923abc5410b05 0x10f4327859f0c3a)) (q (w 0x1a6432547598912 0x10f43aec66d0eb7 0x188c1c4475f89b2 0x1d8e2d687618b4a) (w 0x1f411547658162 0x1a9431147678412 0x17aa3b5c6090ed3 0x1dbe2d6876d8d4a))) (q (q (w 0x1f410480ad04a2 0x1dce34c86968ee3 0x142c23147758c7a 0x24c05647778a02) (w 0x1dee25785808ef3 0xde4249801705cd 0xd5c2a3856d06ee 0x1dfe3b485ac8efb)) (q (w 0x160c3c0c4f704a1 0x168435485f30f07 0x1e16313862b0b3a 0xff43c3c3f7060d) (w 0x1e2e04180068f13 0x1e361bb8379002e 0x1e3e2b6850506f1 0xbca3c8c20904a1)))) (q (q (q (w 0x1e4e1cc839b0a2e 0x1a543cac6a50d45 0x2d404080d68f2f 0xe6427f839e8f33) (w 0xe7e33385be8733 0x1c7439084930e31 0x199e27d856c8b7f 0x148c35186a50d05)) (q (w 0x167434385248f37 0x185a3cfc63f0f3b 0x1e8e31187a18d4a 0x18ea3d2c6990bf9) (w 0x1ea635187a78d4a 0x13e23d5c7a306d1 0x160a33cc5a50cf2 0x1eb62fd85a50d46))) (q (q (w 0x18a23d7c6890bc5 0x18623d8c65b0ce6 0x1e9c31147b38d32 0x191432147a78706) (w 0x10243dbc6030f6b 0x1eee3d285e08f73 0x186a3dec5410afd 0x179c11647bf8d12)) (q (w 0xe6a3e0c61f0b42 0x18f420547c387f6 0x14923e2c6190b36 0x1f1e30c859b0d0a) (w 0x15042c047c986d2 0x1ee63dc82da8f97 0x15043e6c2c50b05 0x1f460ab802c8f9f))))) (q (q (q (q (w 0x17fa3e9c6a50bf5 0x1f5616c879d8f3a 0x17ea3ebc6a50d29 0x140411f47d98eda) (w 0x1f7616282d88fb7 0x8b23efc5eb049d 0xafc16c47e18412 0x1f9627b857e8fc7)) (q (w 0x19543f3c6a50cd5 0x1fae24985748fd3 0x14e23f6c79f0811 0x85411f47ef8a2a) (w 0x1fce04280068fe3 0x16660cb85990bad 0x175e2f086990d09 0x15c23fac35506f1))) (q (q (w 0x12bc2c247f78572 0x1fee1f583788ff3 0x1ff61eb83e9060d 0x17823ffc1af033d) (w 0x12642ba48018d32 0x19142f3480387da 0x1f041b448058c3e 0x19cc30e47c18412)) (q (w 0x10ec1b488078c9e 0x202e05a80069013 0x20360aa851908d1 0x9a2407c2b9047d) (w 0x8444074811829a 0x1a8a409c08b101f 0x1eec16d47d38fa6 0x1f163e2836a902b)))) (q (q (q (w 0xda240bc6450c3d 0x9ec29b4819900a 0x105e20b85709037 0x1a1a40ec4870ae9) (w 0x195240fc5ff0d12 0x143413748218d4a 0x13dc2c1482389fe 0x209e2a383c0904b)) (q (w 0xc1a414c3e10849 0x17540cb482b87b2 0x1f9e3f386a28bab 0x19c4290859f0d15) (w 0x20be1f287f6905b 0xf02418c311060d 0x8b205ec35f017a 0x1a8c2f0858309ee))) (q (q (w 0x17ec2fe85a50b36 0x114a41ac2d91067 0x12bc41bc5a50caa 0x126c0fe84f49073) (w 0x20f62cd85ec9077 0xb5a41fc51b04dd 0x1ebc34d47d98fb2 0x21063fe878c8f5f)) (q (w 0x1572421c6890d35 0x2343f948458f5e 0x7b440a822e8fe7 0xb1416b4815823a) (w 0x17842cd85fd108f 0x1572424c2090456 0x178c2ce85410d36 0x1572425c2a70452)))))) (q (q (q (q (q (w 0x15042ad484d8a82 0x1532428c487109f 0x112438c48538772 0x21061aa884090ab) (w 0x1e4c42bc3ef0f99 0x954127809109ee 0x17ec2d285eb0d46 0x93a42cc2c505b2)) (q (w 0x16942f5885b858a 0xb5a42fc5df10bb 0x1f6412748618bf6 0x1e9434b47d9858a) (w 0x1712432c2d710c7 0x21a62f088678d32 0x21ae2e386890bfd 0xeec201486d85b6))) (q (q (w 0xeee08280fd064a 0x21763ee885d0bf5 0xe0a437c54b0a1d 0x1694311887187e2) (w 0x21d6036800690e7 0x21de015884105e1 0x17cc2d0862b0705 0x21e616283f1049e)) (q (w 0x1aa443dc6890c4d 0x1f3443fc38310fb 0x21e61f8887909ee 0x1832440c1130209) (w 0xbf431f88838d12 0xd4443c409110b 0x1a242f748898222 0x6e425445ef8d52)))) (q (q (q (w 0x67a445c4470896 0x1a242e3488d856e 0x2232448c66f111f 0xa542a648938562) (w 0x225610c850f04da 0x157244bc2990a99 0xb8c44548998eea 0x227610882409137)) (q (w 0xf0244fc8730c2d 0x16943ef48a187b2 0x2e41e047df8c12 0x228605c88a09147) (w 0x143a452c49f0891 0x86e10d88a78a92 0x93a454c29d047d 0xaec0cf48ab8412))) (q (q (w 0xfb441542b38566 0x129400b831a9057 0xc1c0cf8007115b 0x37405c80b700de) (w 0x22be41582b301c2 0xc1c00385470179 0x20ac45780450082 0x1c00a81be9163)) (q (w 0x3742a4806f033e 0xc3c02e857301c2 0xacc458834d061a 0x17641581d500ae) (w 0xb32187c11d0875 0x22c608280ff0526 0x912459c21500f1 0x10142c948b5853a))))) (q (q (q (q (w 0x143c147823c916f 0x6440fe819f0426 0x166c30c83649173 0xb240da819e9177) (w 0x8443a98241047e 0x22fe0408006917b 0x152c460c2170a1d 0x4ce099844a9187)) (q (w 0x17cc462c6450c55 0x8cc12b827c918f 0x1fc604087f09193 0x203a465c755000e) (w 0x4740b748cd8102 0x234610b819e919f 0x1d5a469c087101d 0x1aa4203855d05a2))) (q (q (w 0x16942ce863b0d2a 0x15041c186230c4e 0x15042ac48d5878a 0x236616288aa91af) (w 0x67a46dc5470a1d 0x151c2a48307094a 0x20ac15985750ae2 0x237e1d5853491bb)) (q (w 0x1022470c11d0879 0x1dd420548e3866a 0x1a542ae47758ab2 0x239e3d3840691cb) (w 0x23a637d84890dfd 0x8ac475c7bb05ad 0x82408782a711db 0x102a477c6e900fa)))) (q (q (q (w 0x18f4478c10f066a 0x23ba479c6970b36 0x156424384890892 0xc1a477c3c511e6) (w 0x13cc276831d093a 0x226644c8406893b 0x23ce27981b309d5 0x1a247ac3a50a69)) (q (w 0x218c2ad48f78226 0x23ee15382db11f3 0x58413b86e5021e 0x13ac0f0817b090e) (w 0xa9c3ec48fd89e6 0x1b9447fc209021e 0x4fc37b816104f6 0xa9c43681729203))) (q (q (w 0x1b9401b810f03da 0x24040aa82770da2 0x150409f88fd0e52 0x172c0f6817290db) (w 0xcd417e86110b42 0x1ca4480c03711fb 0x241627989038da2 0xc7443681cb02a2)) (q (w 0x117c015813f05e2 0x4241dd486d88b6 0x18fc1c484090122 0x18342d2859d0c46) (w 0xcd401b82fd0c12 0x231c1294907880a 0x24c104838904a7 0x241e48386ca918f))))))) (q (q (q (q (q (q (w 0x231a484c5a30c25 0x1bfc37688c787e2 0x13cc43c86fe9217 0x241a486c2f1063a) (w 0x74c0e5890d10f2 0xac09f816103aa 0x131c204490787e2 0x1a5c321857f0ab6)) (q (w 0x16942cd85a10d46 0x15042fd85fd0c06 0xa9c246855a8c87 0x16943118382891b) (w 0xcd43d38408921f 0xfc4489c10f1223 0x245e08986b6922b 0x2dc36188f3033d))) (q (q (w 0x18ec20483370226 0x246e44b850e9233 0xc94083890f1231 0x10141dd82f1063a) (w 0x245408782f10652 0x241c0ad825b04c2 0x117c436802b07e2 0x1914308491d88b6)) (q (w 0x156a48fc5cb0c23 0x1a5c2bf89218992 0x18f42d2859b0d46 0x190c20482db0c76) (w 0x21e436f82a7066a 0x24341f88541021e 0x24740aa827b02f6 0x117c015813f10da)))) (q (q (q (w 0x23fc371464388b6 0x4fc0aa827b0dea 0xc34440834e90db 0x74c0e584f309da) (w 0x2436202816103aa 0xd3c1df81130201 0x13cc276830d060e 0x47442a491d880a)) (q (w 0x166c2f082290236 0x23ec16d84870bfa 0x1ec06f4855854e 0x16bc02181bb0166) (w 0xefc1da859b033e 0x156c18386970a96 0x13b435c8487061a 0x21540f081eb09e6))) (q (q (w 0x16da42ac2a7021e 0x248e05985b78b46 0x171c059822502d9 0xb6c2ff859d0b62) (w 0xa9c42a891d03c2 0x95c13b850f0dc6 0x1c74486815b04b6 0x4fc288810f11fa)) (q (w 0x117422f845b0056 0x21b436780370a82 0x23d41c683910726 0x144429a864305d2) (w 0xdc17e464388b6 0x21b604880b090ab 0x14da486c33b0811 0x190c22d891d8a22))))) (q (q (q (q (w 0x122427686ec8c87 0xccc2054925890e 0x1bb42cd84f30c7a 0x23be2ac88ef0d2e) (w 0x24942a0810f058a 0x9ec0bc817b0dbe 0x117c22d85110a6e 0x24960aa83c508ba)) (q (w 0x43c162848711dd 0x14dc0bc817b0892 0x144436f86e90a82 0xf1422e845f08b6) (w 0x1a6a477c92502aa 0x1564492c36b0f7e 0xd9a493c449090e 0x179e2f385a10c3e))) (q (q (w 0x187e15389250ab9 0x1f41e289258a82 0x116c40d88ef1253 0x227c1b348ef8a22) (w 0x5c44338618913f 0x152c0cf486786d6 0x13b41868497060e 0xf1430f492b89e6)) (q (w 0x24b62a0864300fa 0x1b6417a833309d5 0x1a6c2ac84870912 0x186c2cd859d0c16) (w 0x249c36a836b0c32 0x1f4492492f8236 0x24c61df8078924b 0x1c0ce89338a9a)))) (q (q (q (w 0x8ec09a81610a1e 0x24d636482770466 0x4d42878933000d 0x9f40ce82330476) (w 0x24ce29b854f02c2 0x167c0f085c902d9 0x2cc37685b31256 0x9dc287810f11fa)) (q (w 0xdc499815b04ae 0xe341c982e9126a 0x249c29a85370756 0xac09f84050a22) (w 0x153c22e845f08b6 0x190c47783c506c6 0x219a495c541125a 0x9dc3648867806e))) (q (q (w 0x13cc18684aa926b 0x240439d493789da 0x219c36c49398daa 0x72c49b89390eb2) (w 0x14dc49a81610332 0xac09f85111256 0xf142a7845f08b6 0x1d66496864311de)) (q (w 0x16bc433c10f0165 0x72c49b492b806e 0x9dc0b089390332 0x24ba49ac13f0dd2) (w 0x18642cd892b0a82 0x117c22d875906d6 0x190c47783c508ba 0xcd424487748eb3)))))) (q (q (q (q (q (w 0x72c08789370db2 0x9dc2a081610332 0x182a3bac54f0d92 0xdc17d88bb9176) (w 0xf142a789350eea 0x24be0cd854c8eeb 0xb9428781370606 0x24cc00c825704ee)) (q (w 0x15642438449088e 0xd8c34b854f0a82 0xccc2794935878a 0x112c18982f70952) (w 0x24cc0cc81cb0892 0x24ce2a7802b02c2 0x44c49dc0b70201 0xcdc47986b3033e))) (q (q (w 0x23f420586ed0666 0x56c13b825b021e 0xf1409f80371266 0x24d42cd863d0c16) (w 0xeac1c683910726 0x1dd420283630a6a 0x117432188ef125a 0x1444015845b08be)) (q (w 0xb140538254927b 0x1b2413b86cb1266 0x166c2f6860b127a 0xeac1c68393126a) (w 0x4fc20285110a6a 0x1dd43ac836308ba 0x117c32188ef125a 0x144429b802b08b6)))) (q (q (q (w 0x10141d5464388b6 0x1dd601880b08eb3 0x1a6c2ce861b06c9 0x24b618482e491df) (w 0x24ce22484ef0032 0xc1c49ac35b10dd 0x24f624b8495033e 0x4da499c933088d)) (q (w 0xdc17d493f8032 0x157415386c91283 0x166c2ce860b0d36 0x250e1b286190c36) (w 0x250a30fc07d0c3d 0x16643344943878a 0xccc24384ee928b 0x1a6c2058559128f))) (q (q (w 0x186c2cd859d0c7a 0xd924a4c3c50c32 0x43c4a4894b878a 0x244056494d8a82) (w 0x5840e5894c929f 0x116c015894304ee 0x153c2c9854108be 0xd924a6c643080a)) (q (w 0x25340bd89519292 0xf142a0845f08b6 0x190c2a78593021e 0x1ec454494d880a) (w 0x255600a88be92a7 0x56c468c8d104d9 0x255c131893c92af 0x1b7a49ec49702b6))))) (q (q (q (q (w 0x5dc0b0495980fa 0x121c22489330396 0x116c01588ef0ab2 0xd8c2a0845d08be) (w 0x10142a78593078a 0xb94181889491df 0x111c2248019000e 0xe4c1c688ef127a)) (q (w 0x116c01585110a76 0x164c1b182e908ba 0xbd244ac4050a9e 0x18fc477c59d0c1a) (w 0xccc499c40b0c7f 0x67a49ec3c509de 0x8442878753052a 0x8f24adc1af0272))) (q (q (w 0xcdc359495d8422 0x167434d855d054e 0xf143e2836b0c36 0x102c13885c68c37) (w 0xdc19b817304e3 0x186c03e86c90d66 0xf140ff81b112ba 0x143a30dc1e1021e)) (q (w 0x67c4ab8217052a 0x256c30d895f82b6 0x14441c9838d127a 0x117422f845b027e) (w 0x186e0ad8155021e 0x17d22e6c5a30b99 0xb143ef493d8b46 0x250e2a089428fbf)))) (q (q (q (w 0x166c0f085fd05b1 0xb141b286191292 0x116c4a181550dbe 0x153c2c9810f08be) (w 0x15041e2861f080a 0x5dc0be88b88c3f 0x5f6442840a82ef 0x1d54442c215000d)) (q (w 0x157414e88b9847e 0x102c31e859b0d2e 0x13bc1b5833300f6 0x5441e281771292) (w 0x25420bbc10f0a82 0x186c0bb81610396 0x144430f853b071a 0x117422f845b0056))) (q (q (w 0x164c08783c50a82 0x5de44a84050a9e 0x254230dc151033d 0x164c4a6817709ce) (w 0x117c22d8405021e 0xf142a086430a9e 0x139e15f858082ef 0xdc30fc33505f9)) (q (w 0x1f8603e87e0912b 0x17a24a1c0b7033d 0x2a417d45e98b46 0x2536098895c9293) (w 0x5b24a8c2771139 0x1b0c0f5833704e2 0x5b6087803711fa 0x1bb2138c33702f9)))))))) (q (q (q (q (q (q (q (w 0x1b2247ec03711fa 0xcd417a495b924a 0x174e2e9819692c3 0x258e15a82af033d) (w 0x1b6245cc27b1172 0x19c24b2c335006e 0x259e32086718ce6 0x2302499c3351265)) (q (w 0x5ec0cf81610a92 0x25a627988f30396 0x1fdc4b5c5070485 0x86a4b7c2b912db) (w 0x49c003819f06ba 0x1a642d7421b825a 0x6d409b45e18bc2 0xb941888575046e))) (q (q (w 0x23224b8c4470032 0x1940b648c982f2 0x15d427683c30616 0x25d63ad860a92e7) (w 0x1cec4a08977887a 0x444b984870932 0x240408d813b001a 0x25c624f897092e7)) (q (w 0x1b640f8833b0ebd 0x3403289730d62 0x4ec49c81d50396 0x159c18c830d033e) (w 0x4fc24384a50932 0x4e23afc5490236 0x15d44b9c237036a 0xc1c4b8875f1056)))) (q (q (q (w 0xd8c464850f0a8e 0x14d41c6853702f2 0x117422f845b0a22 0x7b4467475f85d2) (w 0x43c31f8408919f 0x184c2e681708c7f 0x18641b449719282 0x16bc4bdc59b12f3)) (q (w 0xdc47e807d0166 0x10244bd863c91fb 0x1b244bec33500fa 0x1e4c1f788fd0db2) (w 0x43c015827704c2 0x23f6174813f02f2 0xc2418a803d00c9 0x184417a497f8032))) (q (q (w 0x5c419985cb1303 0x4ec006801100ca 0x7ac361897f088e 0xdc48086ff10b2) (w 0x1824c1c11b021e 0x3400889858226 0x1ac44bf84470276 0x1b64365885903e2)) (q (w 0x6640ea81cb1306 0x151c18388fd02c2 0x116c01585110a1e 0x232429882e908ba) (w 0x1d7c2c38179021e 0x43c49948fd827e 0x25cc41585729267 0xd740038019088e))))) (q (q (q (q (w 0x116c01588fd0a0a 0x23f60bc82e908ba 0x5c421e875b0b89 0x25ce36c873b006e) (w 0x24e419a897705e9 0xd6c183849f12e6 0x23f424385610a1e 0x4fc28881791192)) (q (w 0x161c08d82e908ba 0x6440541798ebe 0x23f600a823e9193 0x2324223813b0272) (w 0x143c2b08563020e 0x232644086b08273 0x17ec16c897383e2 0x81c12785eb0b4a))) (q (q (w 0x7540e982c50272 0x4fc0b086cb0332 0x25de006803c8273 0x10140308353115d) (w 0x25e21a9c1b7035e 0x1ac40f882d90f4a 0x39403c807b0226 0x1c10c826d057e)) (q (w 0x22be4bd860a8f4b 0x1b244bdc2f500fa 0x4fc4808335025e 0x1e9402e8352825f) (w 0x4e40ad895f025e 0x4fc202810f1202 0xe344bb83910b0e 0x5e4288853b0726)))) (q (q (q (w 0x116c22e82e90ebe 0x6d411f412f8056 0xd4e01b89708273 0x46c09f812f0db2) (w 0x67a097c75f0b0e 0x1e960918215114e 0x22ac41ec83d12f1 0x1e9437688a780fa)) (q (w 0x55409f86ff058a 0x192c21d497182a2 0x192e17a860b0b36 0x1ba4453c2c5114d) (w 0x1f82325c64b0df6 0x192a374c20910be 0x1e94325c335027e 0x144400389710436))) (q (q (w 0x55408d845d0056 0x1ba4376421b82a2 0x4a4096864b0dfe 0xe3409781550436) (w 0x1d7c2c381790a76 0x116c09f85110236 0x15c4298839a825f 0x102c20483c307de)) (q (w 0x1c3a0bcc50d0a0e 0x54446e821b8b0e 0xa7411e464b85d2 0x17fc42d82d7040e) (w 0x16c42d2859d0bd6 0x143a374c2c50b5a 0x1d523afc23d0ac6 0x8541098007111a)))))) (q (q (q (q (q (w 0x22c242fc02b0ebe 0x19cc307405d80ba 0x1724b8c5b3111b 0x101402b805d8226) (w 0x41a4bcc02b098a 0x152428782970522 0x1d603a821c8523 0xcd417a82090fbd)) (q (w 0x6fa10ec6b30d6a 0xc1c10e81fb008e 0x143c2b085630a8e 0xb340cf810700ea) (w 0x217c09f89790522 0x87602181be808f 0x11740aa8151008d 0xb6447785fe808f))) (q (q (w 0x25c40594291858a 0xcc03e82f50ac7 0x7c419d82910dbe 0xe3442f810f008e) (w 0x117429d83910726 0x116c0a8815505d2 0x25c405640478a22 0x1b7c19a807d05ea)) (q (w 0xcd448482f48fbf 0x1f7c16282550bea 0x1f7e3c98091021e 0x17242fc61706d1) (w 0x23be01584c5080a 0x23bc35981f10521 0x43c09f88a7066a 0x1b7c19a897a8523)))) (q (q (q (w 0x4fc3ef83950522 0x5440aa82e90056 0x1f7e19a863e8523 0x229e42d84f70f99) (w 0x18ec2d285eb0d46 0xcd4477c10f0812 0xa441f787de9213 0x4bc023827b0a62)) (q (w 0xba40a888dd0c96 0x21740488972808f 0xa4616282090ee2 0x90c0f8820710b9) (w 0x41c08980bf0d62 0x104070464b820a 0x7c404386b10226 0xe5404b8859000e))) (q (q (w 0x1b2415c864b0726 0xa4608789010522 0xa421cac9010d95 0x9dc4ae42919056) (w 0x129445183068c97 0xb623b8c82b0ae6 0x7842ce88598bfe 0x12417a81bf0c1a)) (q (w 0x151c1368307057e 0x257c3b885070ac2 0x14ec1c88393071a 0x237408783350a22) (w 0x11740ad82b305d2 0x2dc14d41bf88b6 0x12944b8c19f0ee3 0x14141ad8573060e))))) (q (q (q (q (w 0x18fa4b9c2b31056 0x14c44b9879307de 0x237412d826104ae 0xba4015815b037e) (w 0xfbc14841bf866a 0xe540ea81d311de 0xac09f81bf02c2 0x11c097833505d2)) (q (w 0xdc01986b0837f 0xdc2b1861e8523 0x158e3a7840a872b 0x112230fc2770ea5) (w 0x168c323463f8942 0x216c14e85f502f2 0x15d20bcc2070fb2 0x25a4185849d0362))) (q (q (w 0xd4a24ec4a50056 0x17d649c85a3823a 0x229424e86d90dda 0x151c2a48307033e) (w 0x14c413b82570a1e 0x8443af48ef827e 0x24e41a9811d0dda 0x161c36c895f0c7e)) (q (w 0x14443c988ef0a6e 0x117c22d802b027e 0xd4e0ad82e908ba 0x1bb418388a50be9) (w 0x14ec2c382770db2 0x23be1ad838d0a6a 0x143c2b084490be9 0x9dc12b86d90dda)))) (q (q (q (w 0x4fc29a853b0b0e 0xe441c983528beb 0x4fc28888ef0bea 0xd4e174845d08b6) (w 0x1f4455876f0165 0x1ec45a87d88beb 0x1ba43af80b3040e 0xb1401b85f50dda)) (q (w 0x161c37f86d9021e 0x17d609f85110a6e 0x9f4118882b0ae1 0x126418385470a1e) (w 0x1444298870f09da 0x5840e582e908be 0x6fc1a985f50056 0x116c22e812f008e))) (q (q (w 0x4be412885a808f 0x11c1a9c21b0a69 0x11e0df845b0a22 0x6fc023838d06a5) (w 0x16ba023c45b0a22 0xdc0b841bf8f66 0x17d613d88ca86a7 0x167e2cf860f1281)) (q (w 0x1c4a307c9010db9 0x1c0a023c177008e 0x16842f98255058a 0x1c0c04983870c56) (w 0x255411f4177827e 0x84413b89630c96 0x5dc015825582b6 0x17220bbc0470e5a))))))) (q (q (q (q (q (q (w 0x17262d985a18ce6 0x16b42f9c0370165 0x1ba643886230b4a 0xe1a3b7c8c70e05) (w 0x24c3bc88b58efe 0x166c2d785f28ef3 0x55436e83690c32 0x1f408787790e06)) (q (w 0x11c39681770de2 0x1de61d5853a82ef 0x24c1048253070d 0x231e1f888d484a7) (w 0x582465c8790dbd 0x1a5c42648b99172 0x235642385fd0b36 0x5dc02388c70e0d))) (q (q (w 0x23be48086d082ef 0x1f449cc7ab10e1 0x25ce05c830692ab 0x17fc4bcc6890b61) (w 0x25564aa870692f7 0x1b7c0aa89010d91 0x4fc37286ed10f2 0x2334469800692ff)) (q (w 0x260e0158277119b 0x1a41dd802f10d9 0xccc19d86b50226 0x16942d6863b0812) (w 0x21e443886ff0c46 0x72c087840507e2 0x17d40b081d503a6 0xac09f89830572)))) (q (q (q (w 0x5dc2c3895512fe 0xfc4473433b808e 0xae42fa88ee90db 0x25544bf833b0e52) (w 0x5dc015813f0b0e 0xd8c02388df008e 0x11e22d84050a22 0x5de18e82e91209)) (q (w 0xccc183817911b5 0x1c7427984ed0932 0xe3436786f51202 0x5dc17888f50726) (w 0x117422f802b027e 0x144429a8537008e 0x241a0bcc10f08b6 0x56c0bc833b8702))) (q (q (w 0x116c22f81cb02a2 0xdb4159857082f3 0x2512477c50f06db 0x160c0e484b50582) (w 0x169448c49058afe 0x67c0d089050d46 0x41c477853f0a92 0xc7419283f1020a)) (q (w 0x11441d582f10652 0xe0429a845d080a 0x58412d825704c2 0x116c29b802b02f2) (w 0x2454087851108be 0x25a4282836c8343 0x13cc18e82f086db 0x24541c0890b11df))))) (q (q (q (q (w 0x6840aa827b02f6 0x14dc22f802b027e 0x23720d0c45b0a22 0x10141d588dd85d2) (w 0x116c288853502f2 0x7c447b86ba920f 0xca418e820910ba 0xbc437b86e5021e)) (q (w 0xac09f8907074a 0x9ec0aa85350342 0x144429b817f02f6 0x23bc394417f88b6) (w 0xac0bd817f11ba 0x116c288853708be 0x67a0bdc1a102f2 0x151c2a48307093a))) (q (q (w 0xe34480850f0e3a 0x101436783ab05d2 0x117422f845b027e 0x5fe015816104ae) (w 0xc74480836d0e51 0x5fc1d286d105e2 0x4fc0bc81a102f6 0x11c22e845f0056)) (q (w 0x116c28885370a6a 0x165c31783ca82f3 0xcd431d85cf0816 0xa7c0f285a5032e) (w 0x1f6442e85eb054a 0x1bd41628209049e 0x161c38e854f027e 0x11c3718179021e)))) (q (q (q (w 0x5fe48086ce82f7 0x4fc0bd81a182aa 0x11c0bc85870e3a 0x5ec13d817e82f7) (w 0x5e42c3871d027e 0xa742fa417b808e 0x1a0bfc5fb05ae 0x81c3af87a50252)) (q (w 0x5fc2d285eb10b6 0xe3448086cf02a2 0x4fc43c82c50e2a 0x161c38e845d0056) (w 0x14ec0238179021e 0x5fe22d851102f6 0xac0bf88cd0de9 0x6820bfc17b008e))) (q (q (w 0x5e42c3871d027e 0x54402e41a1808e 0x7b40f886cf0d72 0x217417483910726) (w 0x1bd443c82090e2a 0x14ec0bf86e30342 0x144438e810f02f6 0x116c015813f080a)) (q (w 0x1760bc8587008e 0xde20bdc3f10e0d 0xc1a0bfc07b0786 0xde418881a187aa) (w 0xf9c0d0436d86f6 0x1c00b83770343 0xd541cd836d00da 0xac28882e9074a)))))) (q (q (q (q (q (w 0x240a0bdc3ef02f6 0xd543c9436d827e 0x14ec130836d05d2 0x55422d802b0a22) (w 0x21c43bf80b086db 0x67c16489570122 0x44c070438d82b6 0xf0c36182b30086)) (q (w 0x1024203807b066e 0x21cc2d6863b0166 0x1b6401b838d0723 0xe94481810f1226) (w 0x161c09f85110a62 0x5540bc805d02f6 0x43c1c8438d82b6 0x1b6401b81071286))) (q (q (w 0xbc419483251226 0xc9443b43918702 0x161c015839106da 0x5540bc805d02f6) (w 0x14ec12d826102b6 0xdb622d8511071a 0x1bdc1c6c9090e51 0x4fc1f5878d06aa)) (q (w 0xe460bd85870056 0x21e424ec9110dfd 0x161c09f8391021e 0x5e41b6805d02f6) (w 0x127624e86f68723 0x43c24e88790719 0x5ec1b68391074a 0x1740bc8587027e)))) (q (q (q (w 0x5e6304894080bb 0x5ee43886230b4a 0x1fcc0aa81511171 0x9540b0436d8056) (w 0x1f321c6c02b04ab 0xe24313859d0d52 0x24c36e854107e2 0xe340ad86d10d96)) (q (w 0x116c288853b074a 0x1b421c6c05d06da 0xba4420439190f2 0x9dc36583910056) (w 0x1b74321838d0a62 0xe3602e836d027e 0xbc4182805d0a99 0xb8c22543918056))) (q (q (w 0x164c19d8902893b 0x1c24e84ab09de 0x8dc1c8850f06b2 0x116c09f85110462) (w 0x1741b6845d08be 0x72c0ce8199080a 0xbc418e830102b6 0x13bc2c942318056)) (q (w 0x1c24e83918956 0x10141208597842a 0xbc418e83010fe6 0x4d41c845eb8a6e) (w 0xd642fac0070723 0xbc418e83010a1e 0x8c42f582350a6e 0x17420281990396))))) (q (q (q (q (w 0xac22d845f08ba 0x67402e854d0a22 0x8c601582f1060a 0x8d617483a51081) (w 0x8d2118c02b0462 0xcec0bb42358056 0x117c22d813f0a62 0x1a0bbc02b05e2)) (q (w 0xd64121833b8032 0x1fcc1bc837f0a1a 0x85419d837c8bd7 0x5dc11f82450a1a) (w 0xdb401587f30bd6 0x8d4118815b0396 0x91410a85f48bd7 0x165a2fac537047e))) (q (q (w 0x34c03245978466 0x1114277816d00d2 0x1c09d835906f6 0x90c08d89770722) (w 0x17d40bb85350b2e 0x4fc28885eb0786 0x1fcc22e845f08b6 0xe34202805d06da)) (q (w 0x56c0e581d50332 0xbc418e83010462 0x2c2069c02b046a 0xdc058416d92f6) (w 0xdb4069825482ef 0x12d42c040d38056 0x11e02387048463 0x7844a340d381a6)))) (q (q (q (w 0x1a5416d84090ab6 0x95648785fb0c76 0x21021b6c11d02e1 0x11a1c6c3a50056) (w 0x1dbc3964391846a 0x17ae01582f08b2f 0x165a2fac0b501b5 0x4fc02e839111fe)) (q (w 0x101426285928c4f 0xa9c12a475f80ba 0xfc43af86ff021e 0x165c2a086270dee) (w 0x117c22d813f0722 0x10c033425580ba 0xe361c685ea8c4f 0x38406d80411015))) (q (q (w 0x1dbe0ff80668ebf 0x220436383371111 0xdb4099873e8eff 0x1c31185a50b86) (w 0x143c1ac836f10e2 0x98c164854d033e 0xac09f853b0efe 0xdfa099c72d07e2)) (q (w 0x1ec39f877f85c6 0x16b42e180b306da 0x1c31183c30b4a 0xdc1ac887110da) (w 0x96c12b81071236 0x1d9404881330a62 0xca4192803707e2 0xac09f8511060a))))))))) (q (q (q (q (q (q (q (q (w 0x56c023845d08b6 0x9540aa86dd021e 0x11c1c6805d0e5a 0x100a099c047046a) (w 0x1e3211ac3250772 0x5ac46444038056 0xb6c205822f00b2 0x17f431e85e30166)) (q (w 0x1a6c2cd859d0b5e 0x43c1e1855d0d2e 0x98412d8403054e 0x24bc4af416b8a76) (w 0x13bc48144038a0a 0xb6c24381e1070e 0x188c34b85ff0ab6 0x16c42d2859b0b3a))) (q (q (w 0x24405685ad0b5e 0x14440b585310806 0xa9c087845d027e 0x101411a853f0a0a) (w 0x17ac18e8329060a 0x9540aa81330722 0x116c22f805d008e 0x37c02f80da82d7)) (q (w 0x66c14c828f0406 0x121c45b84ef0a9a 0x14fc2ae855b0786 0x15340cd84aa80bf) (w 0x259417a44ab89de 0x1aea2cec2e30956 0x112c0088065070e 0x102c02c89650956)))) (q (q (q (w 0x1c2ce837d0786 0xb6c01781e1012a 0x17f4305863d0162 0x16942cd86230b5e) (w 0x24402f86950d2e 0x16628282a7021e 0x41202fc079000d 0x96c1bc81070182)) (q (w 0x1ec02c84030a62 0xc14194831d02d6 0x141411a85eb0602 0x116c01584050a22) (w 0x11c02e845d08be 0x4cc12a815b02aa 0x214427740598722 0x17ec34a82db03c2))) (q (q (w 0x244082416b854e 0x1aec01b81130162 0xba4194832503d6 0x1a5c34c85af021e) (w 0x78427784870ab6 0x101402e859308b6 0x1504153845f063a 0xafc43886d10266)) (q (w 0x188c15382d705b6 0x164c087816b0d4a 0xc74174840500ba 0x8d6099845b08be) (w 0x1b541f8848f1209 0xdb21c8c5410da2 0xe444388725006e 0x171c2ad8487088e))))) (q (q (q (q (w 0x17fc34c86890d2e 0x1a8c2a082350bfa 0x5ac26286a50c46 0x116c228813f0b26) (w 0x174202845f08ba 0xa9c08782e9063a 0xfc436841338266 0xd6410c850e82d7)) (q (w 0x1b342d1870a846b 0x16411a800705c6 0x144409f82550266 0x166023845d0056) (w 0x20c099c0b500f1 0x100e1ac82190723 0x16606980590dc1 0x55412a88cb0dc9))) (q (q (w 0xba4069813f00b2 0x95613c860e80b3 0x80a22ec13f0b2d 0x1d2427988f31102) (w 0x56c12d826104aa 0x14dc378845d04f2 0xca417480590c86 0x144409f8325063a)) (q (w 0x34c02e845f08b6 0x17647a82f080b3 0x101c03d89230c8d 0x11c02c838c81a7) (w 0x1663db840a808f 0x170a101c6a50c11 0x161c27942558d4a 0x117605c80da871b)))) (q (q (q (w 0x1562255c8eb0451 0x88c27c45978912 0x191434a867f0aba 0x227c311862b0d4a) (w 0x88e1e2854110e2 0x143a2cdc3550735 0xaf214cc299052e 0x75402b428d851a)) (q (w 0x16760488386857b 0x13422d1c1eb05b5 0x1f3a2d2c57f0fce 0x9dc29b45b187e2) (w 0x40419489728b8f 0xbea2f1c789020a 0x183e0b985eb923e 0x5ba321c31d084d))) (q (q (w 0xd541bd46978b9a 0x1a9635286488dcb 0x2ca378c3a50a75 0x1e3601b81730b92) (w 0x1a23c9c03702e5 0x12bc2bf47a5809a 0x1f6634486a88f6f 0x14da3f3c3a90a71)) (q (w 0x210628884730b1a 0x1444237843108cd 0x2176421864c90a3 0x192a21ec43d0ab6) (w 0xe5a436c21111fa 0xe7243bc35b07ea 0x220628d809906ba 0x1952444c099000d)))))) (q (q (q (q (q (w 0x1ec41c347d78fae 0x22de34c8656913f 0x9ba3ebc7d708a5 0x130245cc0290056) (w 0x25d417d48c9864e 0x23363b582fa9197 0x19ba46ec43108c5 0x1e8c1c3466f8d12)) (q (w 0x23ae3ae84d08f47 0x18ac322865d08ad 0x23be25784528c57 0x1932479c4af09a1) (w 0x201c21b464d8d12 0x1f663ec8658900f 0xe0a351c7a10d45 0x19cc32d47a18c52))) (q (q (w 0x186645b86188cb7 0x10b245bc3fb0859 0x10ba47bc33f07f2 0x95432a48fd87c6) (w 0x23fe244855a84ab 0x9ba21ec4890879 0x193a480c39d08b6 0x11bc29d464f8ce6)) (q (w 0x19bc30646738a22 0x19be02681de8c1b 0x1ec2b88507047d 0x240e1b283690786) (w 0x1a1a483c15b04d5 0x1a1e28f855d1086 0x1da434148438a82 0x242e1f285709213)))) (q (q (q (w 0x166a488c79b0ead 0x34122459b8746 0x2dc06d49138016 0x2466249856e922b) (w 0x246e38e84af0e35 0xe1c21d86a50c45 0x1a960e687fe8c47 0x147a3ffc02108cd)) (q (w 0xc3421749099212 0x11b428b8466923f 0xd417f49238862 0x251e00f826e928b) (w 0x4124aac15f04dd 0x4d41204969809a 0x25fe199842c92ef 0x9ba4c1c1d704d5))) (q (q (w 0x261e108875303a6 0x262627d8549033e 0x1d4a4c5c519120d 0x1a0c28f498d8a32) (w 0x4e609c8240931f 0x1b0a457c8af05f5 0x143a4c8c1ed03d6 0x181c3024993851e)) (q (w 0x9a40ea81048c0b 0x4407046078596 0x265e0d78204932b 0x18245ec9871179) (w 0xbea4ccc01f0046 0x1612101c6550406 0x1a2432c46558fb2 0x1a261ee83788cb3))))) (q (q (q (q (w 0x11824cdc3ef0851 0x150421e499d8862 0x268621f856c933f 0x268e00881b70275) (w 0x187a15ec0230579 0x144c47a461f8a2a 0x1d614b807491eb 0x1bc22e3c5150b8d)) (q (w 0x9dc43646f18a26 0x255e28c895690db 0x257a2f1c1150bc5 0x173c0cb495f8a32) (w 0x65e2e881968b9f 0x83a2e8c5db041d 0x19ec27c420f8bba 0x177633f84f88bb7))) (q (q (w 0x176a27cc67d09f1 0x19142d445db8d32 0x16d632285b48b53 0x173a31ac6910c69) (w 0x1a4c33045cf8d22 0x65e34981968c8b 0x17422dec6810b79 0x18e42d345d18d02)) (q (w 0x16ae31c85aa8b4f 0x18c230ac6390c29 0x17e42dc46318c72 0x17e64ab82688b73) (w 0xb6a31cc3030ef9 0x3409d46618f3a 0xc3a33dc2410272 0x47421e467d8eb6)))) (q (q (q (w 0x19fe28c8466887b 0x24f4128468182aa 0x129c0dd85708d23 0xdfc18985050d27) (w 0x1a661ee878f06f2 0x175e29085d70455 0x1df6291881f05ad 0x90240fc1f10fa9)) (q (w 0x54c00349578252 0x1a4c2b649a59046 0x269e1bb83130d27 0x10e2448c89109b1) (w 0x26a611485e50c9e 0x10f427b8489023a 0x26ae2568580887b 0x1824d6c20704a1))) (q (q (w 0x8f24d7c1cd03b2 0x268c07049b1802a 0x10e24dac2451367 0x6fc1b549b78eb6) (w 0x43c0be41bf8166 0x129a0bec335006e 0xe9429c49b98372 0x6e409d49bb8a26)) (q (w 0x141c11e823f002a 0x19a4dec5750ae2 0x130423549bf8666 0x270e282839c9383) (w 0x2716058824d02e5 0x271e26b857d0811 0xab62e785f70559 0x22822fbc1ed05b5))))))) (q (q (q (q (q (q (w 0x22862a383ff06b6 0x1e24e4c5b70ced 0x8541ae89cb812e 0x27124e6c081016a) (w 0x271a4e2c5cd0b6e 0x90a4e3c6470cee 0x26b603d80a5135a 0x18f44e7c7b306cd)) (q (w 0x46c12149d1880e 0x10ec108807b13a7 0x275638586f306d2 0x115a4ebc1af0275) (w 0xdc0ba49d9828a 0xfac045837893b7 0x10041ff830693bb 0x2786020806a93bf))) (q (q (w 0x182127c4f7049d 0x1e0a4f1c04b0086 0x122421b47838f2a 0x23fa4f2c70b0e26) (w 0x1d6c4f249e78a82 0xb9a4f4c5270d0a 0x3841be83150026 0x8342ed49eb8116)) (q (w 0x150e2a1855c93db 0x16024f7c0a11111 0x9fa4f8c1c3038a 0x27ce12282430422) (w 0x70c0e0824f13e1 0x93e2e785d88387 0x19ba2e7c1a70921 0x18444a045d98596)))) (q (q (q (w 0x27d6293868d0cdf 0xa1c4fbc5d10ba5 0x150e1508542850f 0x7060e281c108a9) (w 0x1a3a0e2c64f0d15 0xae44f949f98b6e 0x173c2cc866293f7 0xb042a285828b9f)) (q (w 0x27fe4fc852693fb 0xb5a500c35506f9 0xb0416b4a03853a 0x281e2a88678940b) (w 0x9ca504c33705fd 0x2440bb4a0b82b6 0x27fe4ff80ac941b 0x283e05985c902e9))) (q (q (w 0x9ca508c6110d19 0x26cc4f94a1382be 0x285615f85829367 0x160250bc09f04e5) (w 0x196c3454a198a8a 0xd0c0334a1b8a4a 0x12b42734a1d809e 0x12d633484b489cf)) (q (w 0x1dc2334c48709e9 0xa845024a1f8a92 0x78c0f385d4940b 0x27ee04589fa9443) (w 0x288e25c815b08c5 0x289616c886b02e5 0xb5a513c9f50e21 0x151415647ad8f5a))))) (q (q (q (q (w 0x28ae4bd80b29453 0x28a2516c5490ae5 0x1db43c14a2983ce 0x28be16c85fb0f07) (w 0xbfa518c25502e5 0x10da519c5b3111a 0x75c0cf485d90ba 0x140c2a4846708c2)) (q (w 0x28d62ba85710936 0xb9a51bc04100cd 0x28e61bc837b0622 0x18a51dc003010a) (w 0x28f602783430226 0x280a432c8651099 0x1c4bc886d0bfe 0x24405080990162))) (q (q (w 0x28fe25c84689407 0xb5c08d829d0c95 0x25e42d085ff02e2 0x22f403d80b30b66) (w 0x9bc09f861f057e 0x15ba520c21104ee 0x290e0cf88930936 0x2906289809f1481)) (q (w 0x29162d9888d05f5 0xe6c0488a478162 0x29262898355074a 0x289c01b8a410de5) (w 0x292e2a088989483 0x20c61bc883106f5 0x293616c81670875 0x1c1247cc8f905ad)))) (q (q (q (w 0x293e01b8a271492 0xf14389858712dd 0xd9403d811b0786 0x17343d980b302e2) (w 0x2504309860b0b6e 0x9361268a4692df 0x29322cfc59f0c39 0x184c30586050eb6)) (q (w 0x1c2c4b7824d1282 0x290401b8a4f144e 0xdec1e180d2849b 0x34e1aa83a506ee) (w 0x4be3b68795025d 0x1db61aa83a506f1 0xfbc162812f02f1 0x1e543ab8712825f))) (q (q (w 0x28a42c141798c12 0x1e542a782d905ae 0x184c30481790c0a 0x5041f7821f1282) (w 0x934520812f058a 0x161c15c8802825f 0x5cc2e480b08283 0x9ac3a9813f0122)) (q (w 0x4fc13741798422 0x5e415f8a03144a 0x1bd40f6821104ee 0x29240bcc5130e3a) (w 0xb6c14e89d4849b 0x182c30287b30eb6 0x7b419a88550c26 0xdc12685838e1e)))))) (q (q (q (q (q (w 0x221a126ca27025e 0x2344a845c9866a 0x240405080070676 0x9dc378848101a6) (w 0x28ec2e486ff0422 0x5940bc8355074a 0xfbc2c180370a26 0x34e0978a27049a)) (q (w 0x1f742ff88831129 0x271416c417983da 0x17fc44182fe849b 0x34c0bc870e85ff) (w 0x181412640d3825e 0x4be0f684090c8e 0x221a0bcc3c5080d 0x1d3c204424d866e))) (q (q (w 0x142423345838166 0x43c06949018742 0x27160fc806692df 0x582431c86305b5) (w 0x2756233846103ae 0x90a42cc97910b1 0xb1451749798572 0x26c64d8823e9407)) (q (w 0x1a513c7b5080d 0x1ea42bf4a2986ba 0x13403347a9880e 0x241a51dc1f9145f) (w 0x258c11f49078596 0x25bc3834a418116 0x29260258060948f 0x2822526c3210981)))) (q (q (q (w 0x22c1214a098066 0x29461b28704949f 0x294e2e985bd0291 0x62a52ac31305cd) (w 0x93c0f94a578236 0x93e017818a83e7 0x9aa4a9c20712a5 0x10142c84a59829a)) (q (w 0x2976153855a94b7 0x102252fc07306c1 0x15a530c10d066e 0xfdc08080ff03b2) (w 0x176c3534057860a 0x12bc2a085a483b3 0x298e2c485388b4b 0x105a06ac0d500c5))) (q (q (w 0xf741bf440f881e 0x2996249856c882f 0x1ffa4aac51912a9 0x1d8431d47ff803e) (w 0x196c4774761880e 0x10da534c62914cf 0x5641344a6b890e 0x75c22f816294db)) (q (w 0xcd43f64a6f8056 0x29c62c385388fdb 0x1122539c4a10ae5 0x14da53ac4970262) (w 0x118a53bc51108e6 0x112253cc461008e 0x11e429b4a7b8862 0x11bc218844694fb))))) (q (q (q (q (w 0x1340e5806094ff 0x260e0ed89829503 0x254541c09b000d 0x2a1e1aa839c950b) (w 0x29f2544c15f10a1 0xccc2784a7d8b0e 0x11bc2188a789517 0x11bc29b4a8d8a22)) (q (w 0x1ec42294a8f8a22 0x124c3338a7c9523 0x2a2e2568a8a9527 0xe1a3fac3a30fe9) (w 0x72c0b14a958ed2 0x2a661ee8574952f 0x2532403c80706d1 0x21c4bb494d856a))) (q (q (w 0x2a760508a869537 0x36245fc087117d 0x1602075c0eb01e6 0xe1a54fc5410f36) (w 0xcc35b4aa18126 0xccc1a582f71547 0x46455180b0954b 0x24245504aa78212)) (q (w 0x12b415f87ca9553 0x2ab603e87c89557 0x143a557c5410e25 0x8241154ab18862) (w 0x2ad616282509567 0x176a21ec2a70879 0x5c1bc4ab78a82 0x85419d4ab986ee)))) (q (q (q (w 0x2aee1be8245047e 0x2af605880370d99 0x1fcc1bc4abf84f6 0xccc17b4ac18752) (w 0x1b3408480370856 0x2b0e13d8531157e 0x1ecc17d80ab06d1 0x2a84314888d0c4a)) (q (w 0x2b1e1b48704958b 0x24c1f882c50f09 0x27643664ac99542 0x1c3c239847f0e1a) (w 0x196c44682f5066a 0xb5449085809597 0x19e42fe86a70d2a 0x150410482a70bb6))) (q (q (w 0x12b454645fd858a 0x2b360ee81049243 0x2b3e29188730d05 0x1a123e3c7c71295) (w 0x82455bc523156e 0x2b4e33c898e95a3 0xe8c56acaa90e0d 0x1a34308896095af)) (q (w 0x1a56dc52315b3 0x2b7e0378add8112 0x2b862b9829d108d 0x121c24984370e15) (w 0x2b963ce8ae095c7 0x148c342875b15c5 0x18144234ae795ca 0x10da574c5230d1e)))))))) (q (q (q (q (q (q (q (w 0xa7457441c5838a 0x1482575c57115d3 0xccc17a41c5838a 0x71624481c495db) (w 0xb14430c67910c1 0x82421381090a82 0x4d41214aef854e 0x2b6c573870e95e3)) (q (w 0x2bce02a810495cf 0x27b257ac43b0e15 0x19e44724285850a 0x109a472c209054e) (w 0x190a4f6c2f50666 0xbc17d464387f2 0x148c50882fa95ef 0x2be619f83069423))) (q (q (w 0x41257dc3df0e09 0x150433c43238646 0x2426484838695fb 0x4da57fc5170739) (w 0xd1457c4b018372 0x8fc09a888495f3 0x11141be4885848a 0x2c164fa86cc9607)) (q (w 0x1532579c3fd15e5 0x1f243824b078532 0x154c3a687129613 0x154e243853f053a) (w 0x1c3c285847b0939 0x1c24478824313e6 0x28041d183c3019a 0x4d41aa82e306f6)))) (q (q (q (w 0x114c26582da9617 0xbec387870d0156 0x155423d847105ea 0x81c28585db0896) (w 0x32457b801a8aab 0x181434285550486 0x184434188210d1e 0x1b3409a85230d1a)) (q (w 0x18c35b401b93ea 0xbd417d83330066 0x384183896300aa 0x6c007801305c2) (w 0xf0c291868d0c22 0xda43e38709022a 0x1c585870514a2 0x1a3405a87b30f6a))) (q (q (w 0x1c1c28e85230d0a 0x21c003401b9552 0x6c037c06f0aab 0x1b3423d844e8037) (w 0x157c4fa870f090e 0xe8c1e1870911e2 0xb8c08d837b1402 0x1dcc3da80070452)) (q (w 0x1a1434680b50bd2 0xd5456f85230d1e 0x8241538aad0e0a 0x2aa4383801b0dc2) (w 0x1bcc56886e08037 0xbec51e8aa29617 0xdec41880cb001e 0x2aa4383835506f2))))) (q (q (q (q (w 0x6c38581c50e1e 0x148c34686110172 0x109a551c6f30e26 0x1c241fd8115154a) (w 0x1c1452887c70786 0x1c3c55487071546 0x2e400d870b038a 0x1a3430886850f66)) (q (w 0x2a8e37987130a46 0x10dc0558557108d 0x1c14528836905f6 0x1ecc347860515ae) (w 0x1a3430886850eb6 0x8044f04aa58a46 0xbec35b8917005e 0x1b3417a8333066e))) (q (q (w 0x2a8c5528709148e 0x1c2c0e2870f1552 0x1a3430880b90036 0x1bcc3898b0b0a46) (w 0x1c4c585806f1016 0x12bc50d84528037 0x18b2037c5170e1a 0x2b5c55c41c58d22)) (q (w 0x1a441aa8ad48d23 0x9fa348c00707ba 0x278611f82430252 0x15140f281e90559) (w 0x176c38787d505ae 0xb14103858b135a 0x1b34094824312da 0x27d415c83e5010e)))) (q (q (q (w 0x181449e87b306d2 0x148c370868f0d0a 0x1bcc382854f155a 0x1c00d86f30d22) (w 0x6941564691816a 0xb5c0e182851547 0x1e5416287d5154b 0x1a143418605127a)) (q (w 0x2ab456ac5230d1e 0x2c36087854f1617 0x70c10682091545 0x24f42ed879505ae) (w 0x1a3c34286830c0a 0x2b9c29f85230faa 0x836162854f07d6 0x1c124f0c7f313c1))) (q (q (w 0x1c240878b0d041a 0x6e379801b0d22 0x24c43883f10f09 0xd541f58ab88d23) (w 0x1c3488707074a 0xc341834785858a 0x2a8e214842f07fa 0x2ae4282856d022a)) (q (w 0x1c2c483a907ba 0x2b9c3c2870895cf 0x1a4409a8a468f0b 0x21c13d82430d9a) (w 0x1a4616282b91362 0x6fc0b484530291 0x65c2dd807d0fc2 0x101c15281c30aee)))))) (q (q (q (q (q (w 0xb5c16c88ab0a8a 0x20843ca86790c7a 0x1ecc302893d0bd2 0xb141b286210c2e) (w 0x1b8408781498412 0xcd438745458d22 0x14fc33c4ae785ea 0x62c2978186961b)) (q (w 0x4fc0b481e10d9a 0x15c416288d905b2 0x1d9c017829d161a 0x24f42db85e90166) (w 0x188430b811b0c0a 0x43c03e83690f82 0x1a4437081878412 0x1c1400385450786))) (q (q (w 0x2e400d87110f0a 0x20643b345458de6 0xa7415c86e100fa 0x1ec4ca82428f83) (w 0x94410483690dc2 0x18b4312893d0f66 0xe9c38380931542 0x15d416281151546)) (q (w 0x1c243e0858907ca 0x1bcc3c287050a8a 0x1c00d87110172 0x1e162c4882e8a8b) (w 0x26fa138c03304e1 0x190416c840b03c2 0x1f06309888d0c0a 0x19c38781f91485)))) (q (q (q (w 0x1f0417a8333066a 0x43c13886b7009e 0x32c0608307058a 0x1c243fb83c307da) (w 0x25bc36647c18f0a 0x1c1c04388850eaa 0x112406986cc9033 0x2064119852f04f6)) (q (w 0x15a40878ac90e0e 0x1e1438482b90a16 0x34e28382970f82 0x100407080e30735) (w 0x127c22583070026 0x14bc13d86cd148e 0x1c1c40c82330a62 0x1c24043850b1592))) (q (q (w 0x143414b87c10f0a 0xae406985730a02 0x1bcc2a280750a0e 0x1c00d87110172) (w 0x38e1a0842c81a7 0x8ce11685e90ca5 0xa5e1cd83250739 0x151628983a50735)) (q (w 0x14d23c2c3a70f85 0x17140ba47c18a22 0x206615c86e08f87 0x2a8431685e90ece) (w 0xea43444885853a 0x34e05a80d291b3 0x26561bc831106f5 0x21324dfcacb09f1))))) (q (q (q (q (w 0x8040354a438d42 0x102c47883330e1e 0x23c608782710d6e 0x150c161848903e5) (w 0x1dcc16b82db0abe 0x23c4323863d0c0a 0x9f40b2884b023e 0x1bcc10f8209054e)) (q (w 0x1c3a161c10f04e2 0x9ec366817d147a 0x30406582c30dc2 0x1c2c4ca8307001e) (w 0xf0c13886b705c6 0xdec087871306f2 0x1c4405c80d315be 0x5f638480070036))) (q (q (w 0xb6c0f08acb0321 0x23c432386410c0a 0xa9c425811d0d9a 0x5f412286e10412) (w 0xb8c007833b0e16 0xf0c06680cb0182 0x1c56f837906f6 0x1c44069810f0e26)) (q (w 0x5f638486f30036 0x4fc08d81e10315 0xa9c129822905b6 0x2afc37082538412) (w 0x2b2c01b853b0d9a 0xbc2f486050c52 0x2a8431685b70162 0xd543838093021e)))) (q (q (q (w 0x34c389817d09fe 0x1c24379801b0e22 0x17a4302825282fb 0x18b42db80b1005e) (w 0x258a129c0931542 0x1d540c681910396 0x1b82138cabf0252 0xdc366827104a6)) (q (w 0x2b2c08780b1005e 0x2a8431686290b6e 0x5f41d287070126 0x34c3848713000e) (w 0x2d4379801b0e22 0x291c0438af082fb 0xa744d8827b0d9a 0x81c10486e11016))) (q (q (w 0x1c4c2a086790aba 0xf1440b869f0c2e 0x1c1438987091296 0x5f400d87110de6) (w 0x12b4229425381a6 0x231c12942718e1a 0x1c4c384817d0e0a 0x1ab43e7417d81a6)) (q (w 0x94e3838383118a 0x1c3c1e18af915dd 0xb0e2a085fd11ca 0x150e22989810cb9) (w 0xfbc2a081d90f9d 0x1f6422941d98412 0x27922afc4af0ef6 0x15042af870d0ce6))))))) (q (q (q (q (q (w 0x19bc32e46418e26 0x11fc323c6cd13b2 0x196c35587ce8cdf 0x9ec0ec86e08eab) (w 0xfbc3aa89d90d9a 0x14f41d382529097 0xfbc2c6866f1096 0x1b840558abe84a7)) (q (w 0x22341b4820905f6 0x18a42db87b30bb6 0xe0c049862d0c4a 0xe9c1d487070e0a) (w 0x11cc42085350a82 0xfbc129870d0a22 0x2a9c21542538b1a 0x16dc3d98a510786))) (q (q (w 0x24c550862d0c4a 0x19be1d383a90e0e 0x1444425c4730a69 0x10b4060842491cb) (w 0x94c33780c18b1a 0x1a129c58d15f2 0x1b8405a8ac312ee 0x81c10483c300f6)) (q (w 0x2234528836913ca 0x16dc3d9875b0bb6 0x2a8431686250c52 0xea438387050126) (w 0x19be3898541074e 0xcc1998917084d 0x18a444682fb05ea 0x250436648f19542)))) (q (q (q (w 0x1c3432884770c22 0x14ec162855f0c82 0x150447887070a26 0x2942478c66f0e26) (w 0x190432883df102e 0x19bc47883c3058a 0x1f0623787c091e3 0xb6417c810912fd)) (q (w 0x194c32886050c22 0x14d4237803713ca 0x109a48bc1ed0a22 0x156408483330786) (w 0x19b434e82d909b2 0x194c3ad864f0c0a 0x1c4c385848913ca 0x1c141e189268ab3))) (q (q (w 0x10424e89ad01c2 0x2d40038135010e 0xa74084810b0d6e 0x181449e82d505b2) (w 0x28a34ec2c50a82 0x18dc08283f30702 0xa840848197016a 0x1c4c16a82d90552)) (q (w 0x28e0be840501a6 0x28c2ff888f0f25 0x4fc0b081d503a6 0x160425684b108c6) (w 0x10c434e86af0f9a 0x7b448b852f0ab2 0x1c3413d85110d9a 0xb14161855f0dc2))))) (q (q (q (w 0x94c387866f11e2 0x1c4c2a080b902fa 0x1bcc00d871101a6 0x28e049838a8037) (w 0x1aa443d83fb0e0e 0xfbc0b0c7130f9e 0x1bcc0be801b03a7 0xfec383401b81a6)) (q (w 0x150410485dc81a7 0xf0c0498ac282fb 0xe9c1d48a510e0e 0xa8603e87aa84a7) (w 0xea438387051542 0x47411942c3874e 0xa41cd4233861e 0x2be4060438b872e))) (w 0x11bc4f2870e8183 0x20844ec870d08e6 0xbec30586090eb6 0x258c6f3006e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(13,12215083142),(35,1121523314164293729),(43,68010157747887788702957702),(44,1445708812874547232),(46,633900564823228747904940826758),(47,63475173264295088192798852),(55,135804115427441),(58,100067639189659),(81,188022797295671),(94,1126021967399051411),(96,75264524615086170709885083),(105,15101321302),(106,66800826099900788803485832),(113,77379554490087314904318097),(117,1004423673317326988),(151,279803768797969800951595532296),(153,945853788350218387),(156,828761849185280148),(160,1139547611097309365),(164,3579082728198306701344),(176,1135030816121536567),(181,963862685744357416),(182,176473763921928),(187,153934379614230),(188,12987070831177568526368),(189,6510272553),(190,235303877402677),(191,972894631594008597),(195,76473745560019252697030709),(203,216057927548972),(208,139103053717710),(223,414377897109913608),(224,196819493986351),(225,1720545485649223727),(226,1544768760739938326),(233,138553566421047),(236,122603935555637),(249,33852062992223840661471248),(257,2940936),(262,9335011834544626524192),(263,1801471740409708595),(269,141304224751728),(270,8707709976289488437393),(273,563003285574426677),(280,115465919339359775612190766),(281,454892702778335252),(282,9224480046622218576019),(294,436900843049066504),(295,8560081976655523119113),(297,56498843144530608280429570965974196279),(298,2941225),(308,855785096552431766),(312,24026931430),(322,229252268515383),(323,2324532976258006761516),(326,1135011022027194523),(328,11275468809),(331,9076770979996205965462),(332,1108009767241474203),(336,23019036725),(342,4575067281746565644332),(345,16980091054),(350,113260906021007),(353,1121520016836452405),(383,21542600712),(391,195719848173609),(401,8191295734861366821014),(413,108312969494662),(425,162730472685604),(438,10920927384338228887560),(453,9076798002144061571207),(454,76473745654672370307825840),(456,959382181297438867),(458,508960086958538772),(460,999917878962077846),(463,3285287),(477,67707742001203571661652110),(513,117110270509203),(519,9335178524913900683425),(523,9335065929974743072916),(542,563012082606710825),(558,990912327162527892),(582,14020088513050473570349),(590,8560320698775009263749),(597,2287666510258040504352),(600,1135044010932879401),(602,1837530228068237358),(627,210022761488506),(636,28455157810),(673,7382818896),(674,9187478466036428849302),(681,117106243641405),(682,99515802730630),(684,5111731788788403760776276747993136),(687,67077793439806),(689,1265564827779727392),(705,3579091732647238598664),(715,14020088513050473963612),(716,224854020571180),(717,9076811516241478590614),(718,22952468567),(719,2793513),(720,3481897),(721,1441184868859117585),(722,4612194984565821653040),(723,3318029),(724,3514641),(725,3318037),(728,1720443783642538039),(730,3514649),(731,3547417),(732,3350821),(734,3252519),(735,8744711522236567945300),(739,1153058409375260853),(740,508960090515308552),(742,3547433),(743,37480832969650263864754220),(744,1787960941527597107),(745,217707194990636),(746,222105241501740),(747,544968543817842708),(748,8781474434586324025489),(749,27985395762),(752,2531609),(753,1013422079700615318),(755,169880721203220),(756,3547445),(757,2433032),(759,3137847),(761,153934379614228),(762,990895282853150867),(763,1441214007192395808),(764,8523251547150365327510),(766,68727060488245),(770,3547457),(771,8191183131675536392342),(774,3023177),(775,26391030841352),(776,3514697),(778,3318097),(780,2941269),(781,1040433780048076967),(783,1121500773102297238),(785,55531175968790),(787,7674638263316085088398),(789,23019184166),(792,3318109),(794,3187039),(796,77380587593326035388268757),(799,9335097462319832473764),(800,107603696226230212982874174),(801,68010194893611054185111712),(802,3219821),(803,11275132983),(805,1121499673590669476),(806,3449189),(807,3481957),(810,197369719930942),(812,3449191),(813,3481959),(816,66524480405536),(819,1153060609405583580),(820,9445818460806795624557),(824,3481969),(825,1121523316177961144),(828,27716960306),(829,68915560935102388437680265),(830,229254952820777),(831,8560329705973257527462),(832,8560329705973257527465),(835,563017031751532604),(836,9335065929974743187604),(840,76473745384423400672075831),(841,77380587633869427754893516),(843,1950085029682266148),(844,633901773527669425848832401556),(849,3137877),(850,105015844151461),(882,972895731307806868),(884,436896995362471956),(888,1121523864994226360),(934,1139548160517644476),(935,2892057),(936,101167217877125),(937,9076653869361651949718),(938,197370726563895),(939,210015110283326),(940,119311374647393),(941,3416421),(942,3023205),(943,8117414157133011886214),(944,3579091739247999451158),(945,154487692648470),(946,423386195876298760),(947,1387155418501275701),(948,3383639),(949,2810185),(950,1121517267924459668),(951,72845455256526777146785932),(952,1126004373065261234),(953,3416445),(954,1261030437799772177),(955,1071984270166614182),(956,75264709114053204440154296),(957,1720442135448969278),(958,66524614721568),(959,8449599696438547349637),(960,1396183508611162134),(961,1860038327311720470),(962,9187586557925178097814),(963,123710025089228),(964,15101321420),(965,117107988676740),(966,216195324652552212),(967,77380587570808037050065044),(968,1396149973036736534),(969,162730942472230),(970,3383679),(971,3137917),(972,846776246486589580),(973,3137657),(974,2629753),(975,2891897),(976,28454928471),(977,22884835350),(978,7674638264415596716168),(979,23690199127),(980,4501501003276764282912),(981,23019036692),(982,549490835746947104),(983,3121461),(984,2941271),(985,3416405),(986,3514721),(987,1720442135448969310),(988,3579091732649117876256),(989,2629941),(990,210015110414430),(991,3449173),(992,1153058409308528856),(993,1873523836016951304),(994,3579082728199984250900),(995,68727597703253),(996,8120868884),(997,210015110414398),(998,210014908956727),(999,210015110283319),(1000,69822771754588833749991559),(1001,3137857),(1002,66524614623264),(1003,25569378407),(1004,3137895),(1005,1112492474403037332),(1006,175925551824928),(1007,7584096350),(1008,1387155418165714980),(1009,175934678630432),(1010,210014103650355),(1011,9445854497301537136824),(1012,3023207),(1013,9445872508951536042172),(1014,544997683829129248),(1015,1153058408301527223),(1016,103366442524819),(1017,117110136283270),(1018,1013430876867567764),(1019,1153060609606779061),(1020,1720437186975481918),(1021,1139529467276443796),(1022,14832804046),(1023,9076843046387410083975),(1024,3416373),(1025,1153060609002676412),(1026,2793781),(1027,59380406591508),(1028,55531041751060),(1029,10402971780),(1030,8781695141206178586793),(1031,1139511873076895892),(1032,7010591510958125162646),(1033,1139527816062623925),(1034,34155880916661280966967316),(1035,3514709),(1036,16980090932),(1037,9445854497302006636713),(1038,1153060607593250925),(1039,544997681479811089),(1040,3383655),(1041,950360688727212182),(1042,210013029646387),(1043,9335052421375286984858),(1044,77380587521269540660576461),(1045,16980353230),(1046,3022969),(1047,1153060609606820021),(1048,8043753310768959438996),(1049,11843233067774922489876),(1050,28412044395926096535879700),(1051,27716862055),(1052,27716886631),(1053,77380587593332631719485609),(1054,20871553044),(1055,7932928714643804045462),(1056,1121528813870391480),(1057,68727597662268),(1058,1391681012522254396),(1059,175925887426592),(1060,270246217769025556),(1061,9445854497302611026136),(1062,208915598639164),(1063,208915598770236),(1064,1121523316177813670),(1065,138555311251642),(1066,22012362793),(1067,210021687181367),(1068,154485544845344),(1069,170427993702438),(1070,25569362021),(1071,27649548308),(1072,549473243426603040),(1073,209460992016416),(1074,563000535117430816),(1075,153938137612296),(1076,2531625),(1077,2629929),(1078,1121499673590669445),(1079,9076816018191502762162),(1080,22952026199),(1081,27716755543),(1082,83023128215684),(1083,9076811514592278274246),(1084,53332152868902),(1086,3137879),(1087,25703465047),(1088,972895730301067411),(1089,3449161),(1090,1139514615412727863),(1091,436900846270414856),(1092,968374535333134468),(1093,76171182117838041390874820),(1094,3481929),(1095,3449129),(1096,1337631218984419376),(1097,139100905971886),(1098,180327491051561),(1099,138555311210651),(1100,37783433305411993916112928),(1101,623994323909329235074650570885),(1102,828762948898160788),(1103,24092794902),(1104,16980336855),(1105,1126021967399051474),(1106,9335097462319832735908),(1107,1720545488266518566),(1108,828761849185075261),(1109,1396149973036736550),(1110,626464158473250091408106291333),(1111,5704417288),(1112,8191174119527472611470),(1113,7748447747163028619411),(1114,18858303510),(1115,9445746394417134698656),(1116,9076694401758298259591),(1117,22079570005),(1118,9076626847213997441172),(1119,12147925126),(1120,9224480046622017282231),(1121,9076816018191502762167),(1122,3514711),(1123,68725987008597),(1124,131957435981998),(1125,2924552),(1126,2809864),(1127,10920981453922841731110),(1128,74355948497810652302508182),(1129,1139511873076895877),(1130,563000534983172128),(1131,208915598770268),(1132,9335174021313602404500),(1133,9335160511064878760114),(1134,9076870068535266418854),(1135,77380440041898041254002900),(1136,1603340847750225961),(1137,1585329197751713824),(1138,1153058409979633880),(1139,436900847076171808),(1140,8855464076159572877366),(1141,1607847196761096240),(1142,2287666510258040471572),(1143,24025899111),(1145,1657386792527913008),(1146,1153058409375523029),(1147,77380144799408473029337248),(1148,4612235516959716245536),(1149,4612235516959112167456),(1150,9445746394416664912032),(1151,14020088513050473963580),(1152,609136625549340423124380074134),(1153,102768140539723291307712597),(1154,14093861973048133664812),(1155,9076838516946374115503),(1156,8120885270),(1157,1153060609606820028),(1158,12987016787982039646225),(1159,27716730967),(1160,68727597678654),(1161,846777897163235461),(1162,990895284665188500),(1164,9445872513900143747260),(1165,1080990368634101844),(1166,1153058409375654072),(1167,77379997225458082443272352),(1168,1121523316177100897),(1169,8892371100950437871782),(1170,68725651447861),(1172,68725986992181),(1173,228704928473108),(1174,116562259910788),(1175,138555311210669),(1176,75868175800576053846638739),(1177,7584096348),(1178,9076816018191838306482),(1179,633901471333153050184327233708),(1180,53332153114644),(1181,999903583431557270),(1182,3547447),(1183,887308094182588581),(1184,2687017),(1185,11678351515),(1186,180325276000273),(1187,74355727132375417770549383),(1188,22011977751),(1189,186925366124629),(1190,1031425482020004013),(1191,153941761589268),(1192,1121496924677243028),(1193,828761841332543509),(1194,8523224525002509566087),(1195,6789217068525546537093),(1196,819754093932625941),(1197,6641584539998488272936),(1198,846777897297813668),(1199,571996610207115187458072174742),(1200,22012633185),(1201,12685058222),(1202,1080956276055875593),(1203,3023201),(1204,8191210148874247389329),(1205,1130506872711053460),(1206,77380587498732848476881044),(1207,1026938924687958057),(1208,9224227824150016016556),(1209,13826097307),(1210,2924873),(1211,8449437547608159715461),(1212,1139510223473770644),(1213,2629913),(1214,4169401061504964796448),(1217,9076874545743393079471),(1218,792713258540826760),(1219,9076626847213997645974),(1220,76473819184913246393303190),(1221,8523251547150365376687),(1222,8523251547150365401238),(1223,3375225),(1224,131951059410985),(1225,9076816013242291151026),(1226,972894631594926228),(1227,1080961229026295973),(1228,6494006103054195196039),(1229,9445746396616224669791),(1230,9076870068535266418886),(1231,563012082606768164),(1232,77380587633865579531305157),(1233,125355601207437),(1234,63777626210742464689619076),(1235,42540427933789595742189732397735125202),(1236,3984951616472533581860),(1237,210022760923198),(1239,7047444454062500708488),(1240,846777897163571333),(1241,614087176374680818892150145172),(1242,564567155771016743521914978452),(1243,229255422976036),(1244,1080994217999302821),(1245,1153058408234655928),(1246,633901773084911518939671339176),(1247,9187527954497253335090),(1248,609139043400997661833436709030),(1249,9261373529272213880982),(1250,72845455265533976401526924),(1251,130568157919433757775233056),(1252,3023129),(1253,7933045805483725848723),(1254,14429888659),(1255,229254349103124),(1256,3579091739247865233428),(1257,846776247694557221),(1258,609136625549358428175966994566),(1259,1026918033095172228),(1260,196819494035497),(1261,162730942472228),(1262,1139529467276443829),(1263,14967038156),(1264,614082641722238621718240346245),(1265,6494033124651959386247),(1266,195729983045745),(1267,1711436585461653564),(1268,138553766912113),(1269,68916889244808477129744544),(1270,12102077544330180624544),(1271,118209782145156),(1272,210014908588079),(1273,9150431836806961201300),(1274,991273),(1275,2140065535520911245356),(1276,3088665),(1277,9335169511114757439652),(1278,25636356155),(1279,66522601144340),(1280,990910129817288852),(1281,423368604764078102),(1282,175930249535520),(1283,1860055372896378930),(1284,22012502033),(1285,74357461157846294518423702),(1286,153941761663008),(1287,1771072098454196092936),(1288,991240),(1289,74357461157846294518218887),(1290,210019539697758),(1291,9076766462650871070886),(1292,210014103388219),(1293,2941049),(1294,8892262985418631422092),(1295,1139515171947372722),(1296,222105241526313),(1297,74357830281905344559374511),(1298,2287612460464636952584),(1299,1932097572764876832),(1300,118211661054084),(1301,176473763905544),(1302,1139540462862303419),(1303,7674638264415596716172),(1304,1616818657256849416),(1305,18858246152),(1306,5192923330552536312854939442921660),(1307,7674638256168252850309),(1308,8412688192243149996164),(1309,8892267488468502978700),(1310,1085481319381696648),(1311,74357830281905342680260774),(1312,959367887847833774),(1313,237502900961340),(1314,2301960),(1315,1026920227353051177),(1316,6493974569610130817159),(1317,4612122919274463854624),(1318,131957436063918),(1319,959370086871089316),(1320,22818750556),(1321,3763397025106856575015),(1322,130307430326404),(1323,8560081976655522889765),(1324,74355948497810652570968233),(1325,141304157634657),(1326,1711436586065690677),(1327,981902380739747991),(1328,193520556818449),(1329,9335174032859279851704),(1330,9445872513900143747292),(1331,28522192999),(1332,23019266151),(1333,23892697189),(1334,7010591510958125006983),(1335,131404995559591),(1336,9335174032860353593528),(1337,9335178527112722612397),(1338,8892375604550803300525),(1339,1153058409979633848),(1340,75264709141079201391853665),(1341,1062977070912282788),(1342,9335174032860353700024),(1343,1121526065091354820),(1344,6457112614906776092808),(1345,100615448576132),(1346,12282159236),(1347,9076770979996407218326),(1348,9187519006128649724039),(1349,9445818463003670863953),(1350,1121527164602982497),(1351,1153058409308528824),(1352,23019241575),(1353,77380587629366377950445752),(1354,27716673558),(1355,1035925232349929606),(1356,9445872506202488479932),(1357,1031425481885761669),(1358,74356907868130567932797063),(1359,68727597809726),(1360,22951944247),(1362,69293757953132656281948184260509048864),(1363,153946728701974),(1364,8120885303),(1365,210022761488509),(1366,8120868917),(1367,2064507),(1368,9224480049372071608498),(1369,1387141674270367764),(1370,170427993702422),(1371,8389599282),(1372,990910679573217413),(1373,544758000333941088814342766726),(1374,153942902439958),(1375,10331298179301536694294),(1376,75263934296752865527898246),(1378,47834460512289),(1379,22818750484),(1380,6510272567),(1381,1914166746467278903),(1382,8818543570815791923350),(1383,8120967255),(1384,68727597359157),(1385,8188272690),(1386,558512877938835488),(1387,1013429227465154615),(1388,25300967521),(1389,8121098337),(1390,117107988775046),(1392,96723400747701294988714016),(1393,195730050261229),(1394,76473782525632616535089184),(1395,22013673569),(1396,103911969447968),(1397,77380587633858425456615456),(1398,2687185),(1401,8301967182757513920662),(1402,23892623396),(1403,2687113),(1404,132506252427473),(1405,15101304916),(1406,27716984882),(1407,8523368657784919343254),(1408,1067452079008948356),(1409,71637304411861567680061588),(1410,1376377),(1411,76171588009256407979933851),(1412,14228070420),(1413,558512879952125984),(1414,27718017074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695898,get4 s2695898 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695898 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3c4f288390c91 0x11f423b847f0e1a 0x10a2258c4b10d9a 0xfec38445dd87c6) (w 0x143c29f89be8c6f 0x1b8403a87090412 0x1bcc21989dd07f6 0xe941aa85130716)) (q (w 0x18da03ac01b0962 0x276432e8611112a 0x11e423e870f0d9a 0xe2c379870d00ea) (w 0x6c1d283550a26 0xbbc079839c80eb 0xd541d2838b00ea 0x25b203ac5130036))) (q (q (w 0x46c15c89b50a5e 0xf0c187843b0dc2 0xda41b2875b00f6 0x2b2c17a861d0c16) (w 0xfec0738709066a 0x11cc38784b10de6 0x11bc38584770d9a 0x1c22073c0750e0a)) (q (w 0xe6231bc3a712de 0x1f4119466f813a 0x1c2c31b86e10412 0xbbc073866e8c6f) (w 0x11dc36686370036 0x1bcc03a870508de 0x90c063857281cf 0x121c282850d0572)))) (q (q (q (w 0x10dc1c586e10236 0x1c2c31b830f0876 0x1092337c6cd0a26 0x16241d383e515da) (w 0x1c3c34ec9610e12 0x1fe2337c66f08f2 0x29c4387887b858a 0x5141f788a691e3)) (q (w 0x1d6c30886ab0cde 0x195c32e865b127a 0x19be36689d90cbe 0xae4481852d11e1) (w 0xda403e86e104f6 0x299c28986ab0c3a 0x14b623f870f07de 0x23bc32e86110d39))) (q (q (w 0x19bc23f870f0a5a 0x1d438280e70e1a 0x1d600d86f30962 0x1b84073c07d06d1) (w 0x1c22258c5131036 0x18442c4858715ce 0x195c3d984b10cba 0x43c1e181488963)) (q (w 0xe9c3708709030e 0x52628985351036 0x1c3c25784b108a5 0xe2a0a4c1490b0e) (w 0x61e2898355074a 0x61c38281490c8d 0x1b8415387668293 0x4ac57a44b19036))))) (q (q (q (q (w 0xa7411e852d8236 0x19e42ae86e1040e 0x12c4298854102fa 0x193c31085e9078a) (w 0x1b3440b869f0c3a 0x252c30b882113b2 0x19760be86e08963 0xe9c337c4b10e11)) (q (w 0x205c0be469d8a26 0x27620bec07d06d2 0xf1452886171042 0x157c38780c10e12) (w 0x61c3828541058a 0x1b34289838b06b6 0x14ec0be86e104f6 0x524389869d0a26))) (q (q (w 0x2762060c1870e0a 0x1c120a4c3ef0eaa 0x14ec37883a70cde 0x144c0ec86e104f6) (w 0x52606081490d9a 0x1c3c01782010315 0x46c366813f0d6e 0x115c504896105f6)) (q (w 0x208444687e113b2 0x188430b861d0bd2 0x1c24382807d06d2 0x114a337c3a7074a) (w 0x1c3c25782c50caa 0x19bc29a86558b0e 0x1bcc37083ef0a26 0x1a76162855e8cdf)))) (q (q (q (w 0x191a3aac5871035 0x1bcc33786551036 0x52438983ef0a26 0x1d400d86f30182) (w 0x57419584c08183 0x14d20a4c46708c2 0x57628983a70b1a 0x144c1ce80f30715)) (q (w 0x1d5438940f38a12 0x43412646478dc2 0xb401780390d6e 0x2741d083ef01ee) (w 0x1c1431b86cd02ae 0xbbc28980f3074a 0x3ce38484310a12 0x14d41c5858903a5))) (q (q (w 0x144c28480f3074e 0xe640ae814881e7 0xbbc2338027074e 0x1a8c3e7424d8a26) (w 0x1c142c387131296 0xe641aa83ef0a6a 0x112232ac513073a 0x46c389866f8926)) (q (w 0x17343d981711296 0xdc17d86130c16 0x19541d287050c6e 0x19562898467027e) (w 0x1c4c45282e50895 0x1ecc0b8894b0236 0x182c31b80370b9a 0xe9417a87050c26)))))) (q (q (q (q (q (w 0x18dc0a483988c6f 0x1c2432a870f066a 0x9c0ab86cd049a 0xbbc0798467027e) (w 0x1bcc03a80c10e1a 0x1d6289801b0002 0x133a013c0270739 0x1e82060c4370eba)) (q (w 0x74c2ac40f39596 0x7b416287130a82 0xbec3b58aa08293 0x74e13d86cd006e) (w 0x7b43ca88570ab1 0x11dc32086cd0c92 0x1b840e9853b0ce6 0x1c3c2a082c50bfa))) (q (q (w 0x1c242c4858d0e26 0x2792267c5111592 0x19e429a864908de 0x82428887130a82) (w 0xf0c1f58a508c6f 0x205c114829d0ae2 0x192432885e9161a 0x1c2c08e830f0ca6)) (q (w 0x14d423b846f0d9a 0x1b8431b82090a22 0x18de288853903a6 0x1c3a320c1150851) (w 0x1bcc26786371096 0x133e28880750e0e 0x88e11182c30e11 0x94c31bc3ef0f9d)))) (q (q (q (w 0x11dc237813a84a7 0x94c29b82410272 0x1ab41b4820700f6 0x16dc3d985db111a) (w 0x18b43128629118a 0x1b842a085111542 0x1c1438383ab0446 0xae40e989028447)) (q (w 0x1ecc38982c30dc2 0x1d643848aa10c4a 0x88e38387050446 0x2ad2129c10f157d) (w 0x94c37082c38412 0x18b429b893d0b6e 0xfc4438809301e6 0x144411183a90e12))) (q (q (w 0x2792079c0010e0e 0x1f3c38942238c9e 0x22343568ae70b0e 0xfc44388629118a) (w 0x6c03a80f30e0e 0xb62129c4cf0de6 0x2b1417a85810996 0x2314302888d0d5a)) (q (w 0x1504162862d0c52 0x1c14389870f1542 0x1c241d485890b1a 0x6c26780f304a6) (w 0x3ce37980750e0e 0x1c4c38785410d39 0x2a82129c5890b1a 0x188c38544cb94d2))))) (q (q (q (q (w 0x1404120811b0256 0x132c387847f0a6e 0x9ec049836900f6 0x18a432d89d90d9a) (w 0x18943d980e70dc2 0x94c1d487051542 0x8dc22444cb8e12 0x19461f78424899f)) (q (w 0x105c27f843f0a69 0x126417346558f1e 0x1ecc073469d8926 0x185c3b48aa08d47) (w 0x2c23aac36314a2 0x1d5457d47598066 0x10ba3aac7090786 0x16dc4468aa715da))) (q (q (w 0x24c550862d0c52 0x132c38482530eaa 0x1d407987070e1a 0x51443c44cb8de6) (w 0x1d761e18a508eab 0x1adc387820109e5 0xccc19b8335095a 0x2b2c279c2f508a6)) (q (w 0x21c4314888d0cb6 0x1d438387550d9a 0x132c079870d0de6 0x21c443e85b08eab) (w 0x21ea2d8c5870e26 0x1c3c438887d07e2 0x1c3426587550b62 0x1bcc03a870701e6)))) (q (q (q (w 0x3ce22b870c80eb 0x1c4408787c71615 0x2b92265c6f300ea 0xab45718209161a) (w 0xb5c0e18285034a 0x181449e875b0f2a 0x1f5434786850d06 0xfac2a782c50a46)) (q (w 0x43c20285910b2a 0x1c1437980750e22 0x82456941a58996 0xa1656787068387) (w 0x2adc21982070a1d 0x1c3c36684f308f6 0xbbc56c89f50e1a 0x2aa438383550742))) (q (q (w 0x1a0c41087c70e0a 0x132e291868d0c22 0x90c13f818109e5 0xb5c14e808b047e) (w 0x140428b870d058a 0x2aa438387c70e0a 0x1a0c410868f0c0a 0x1b84291868d0c22)) (q (w 0x1c440d2810f15a2 0x132a0c0c6f300ea 0x1e5431b8181112e 0x148c3838683013a) (w 0x6c38980b91552 0x1bcc03a8711034a 0xe2c10683b08303 0x141427d810f080a))))))) (q (q (q (q (q (q (w 0x1e6c3e6420d8e22 0x1c4429f820d07de 0x1fdc3d9875c841b 0x2ab429186e10d0a) (w 0xfac57544cb8e0a 0x6c087820d0996 0x1bcc03a8711034a 0x1d438882850302)) (q (w 0xb1455282d88303 0x2941f98782834b 0xf243178635034a 0x1ecc3ca8a5106d2) (w 0x1a143418605127a 0xd8c55685230d1e 0x1bc1c541a5858a 0x1c3c0d2870506aa))) (q (q (w 0x1c1c2a787090b16 0x13ec282838a80df 0xa1648f8574841b 0x10c1e4c1f5033d) (w 0x1adc025806300d2 0x2bb417d802f0066 0x1a3430889f50d9a 0x2dc1f9c1150a46)) (q (w 0x16c61ef83788997 0x1c440c084cb0e11 0x294200dc01b00ea 0x1c1203ac3c307be) (w 0x2aa438383a3034a 0x4020c0c4050de6 0xb5c05882bf0122 0x10435b810b0066)))) (q (q (q (w 0x18dc4e683f3000e 0x36c06c829d055e 0x18142db8795022a 0x148c383868f0d06) (w 0x1bcc00d81811552 0x1ec0458ac68303 0x1a1437087b30302 0x2b5c3828523155a)) (q (w 0x1ecc03a41818de6 0x60629181810d0a 0x1c343668a1b13b1 0xfce1ac8378834b) (w 0x696236847b0349 0x112a265c1bd0951 0xff4213462f8862 0xf9415c80da8c6b))) (q (q (w 0x16c23aac01b022a 0x18dc21345b186aa 0x16c452881150786 0x1ecc3ca861115da) (w 0x1a14341868d0e0e 0x1d5438985251552 0x2c222d8c1810de6 0x16c62d8807b0116)) (q (w 0x16c43828aad0dc1 0x10a4037878a8c6f 0xd541fd86891572 0xf7c2028aa10e0e) (w 0x18dc29186830ed2 0x27b2037c6f30302 0x1844037871303b2 0x1bcc0c085230d1a))))) (q (q (q (q (w 0x18dc1ef85b10dc2 0x14142b6406f822a 0x606184830d06ee 0x6041838357104d) (w 0x1c4c2fe870e83b3 0x7122d8c5890b1a 0x34c10480a30126 0x7161f786f3058a)) (q (w 0x18de1e183db14a1 0x1ecc31b8115085d 0x1c3a31bc0a30c4a 0x18dc069455f8abe) (w 0x16240b040d387de 0x372069c3ef01a6 0x7b45294161808a 0x454213463783d2))) (q (q (w 0x34c3aec3e30eab 0x34e379806f0e22 0x1d9e23989d90e19 0x1e860f8833909ad) (w 0x34c3c481150859 0x209e0dd84a88f9f 0x157e38985410abd 0x15620e9c1d30a75)) (q (w 0x11bc23b86cd03da 0x15043c481d31097 0x1c34288870f0e26 0x16c437082c50abe) (w 0x162437980d30b1a 0x74e03787110f9e 0xba418383b50ea9 0x524218824d13aa)))) (q (q (q (w 0x212c29d827b0d9a 0x1c34288870f0a82 0x16c437082c50abe 0x1e240e987070b1a) (w 0x1c443e785890e26 0x215e37980d300de 0x215c43cc3d30781 0x2754174830706b6)) (q (w 0x10c40e98707049a 0x14ec13d86cd0292 0x157c38685111096 0x1b842a082c50f12) (w 0x16342d887130e1e 0x1bcc06987cf0b12 0x34e03787110036 0x163416a81ed0e1d))) (q (q (w 0x36c1628429053a 0x1bcc1b4807b022a 0x181403787110036 0xbdc30587b30c26) (w 0x52601b80d30666 0x1c141ab8ac10cb9 0x1bcc17b86110292 0xdc1e9806f0e22)) (q (w 0xe2a0a4c0d30666 0x1dac17b41d386b6 0x5240e987071542 0x34c19986f3006e) (w 0x4fc235870c8293 0x1734410817313b2 0xd417c86130c12 0xc7438786b703de)))))) (q (q (q (q (q (w 0xc1c57c83410642 0x34c19986f30292 0x1c3442889e48293 0x20840b989d9027e) (w 0x182c30485cd0eb6 0x7bc01a82f90c26 0xd0418e870f0d6e 0x153c199830715f2)) (q (w 0x140c284887883a7 0x34c0e9801b0292 0x526379806f0e22 0x6c27d84ff10f1) (w 0x1c4437981d30292 0xbe20a4c0d300de 0xd0435b80351176 0xf741e88705060e))) (q (q (w 0x1a4a0e9c3330786 0x1c34428846b0a06 0x20840b989d9027e 0xbe430986090b9a) (w 0x1c3c35b81ef006a 0x2be41a08321063a 0x9362c48333060e 0xd6c38288850e0d)) (q (w 0x151c1e081d90ae2 0x1bcc0e9824d060a 0x1c4c2c480d30036 0x74e03787110292) (w 0x12bc4ec87e909a5 0xd0438786b703de 0xf04243830715f2 0xccc00d86f30ada)))) (q (q (q (w 0x76603787110b12 0x7bc4ec80351461 0x2be41a0870f0d6e 0x5140ec83d1060e) (w 0x13ec27f85110e1a 0x1bcc0a4871303a6 0x526069806f0e22 0x5240e9c31f0f0d)) (q (w 0x11fc29a414981a6 0x76603787110b1a 0x17f438983d10d25 0x88c27c424d8e1e) (w 0x11f4126853f0a8e 0x9ec37082090a6a 0x1bc38881d90e1e 0x14e40a486cd0de6))) (q (q (w 0x14ea111c06f0e22 0x157c13d870d08ee 0x16242d882c50dc2 0x1bcc0ec8223049b) (w 0x524366806f0e22 0xbe441c860883b3 0x88e23b870d0066 0x1adc12682f78a6a)) (q (w 0xc1c57c83410e1e 0x1bc38886f303b2 0x52436680d30666 0x76625785428293) (w 0xf06288824d8e1a 0x1c440a480d30666 0x21e457c44d380de 0x34c00d84d30e1e))))) (q (q (q (q (w 0x74c0a484ff09f6 0xf0429c414981a6 0x9ec0e286e083a7 0xccc037871103a6) (w 0x34c0a483450e1e 0x9241258782838b 0xc34185856d161a 0x27643868a7f13ca)) (q (w 0x17343ad882102e6 0xbe4309860b0c12 0x714366803503de 0x1bc38886f307de) (w 0x1c3c18683090666 0x5241a386b7068a 0x220c2ff41c581a6 0xd417f82da83a7))) (q (q (w 0x14d411186cd03da 0x15b42ba84fb053a 0x1c32111c4290212 0x20844f289d914fe) (w 0xbe430586090eb6 0xf0417b4249806a 0x924366424b8e1e 0x1bcc0e282230496)) (q (w 0xc2c199806f0e22 0xd14387830d0612 0x34c0a483470d6e 0x1c3453f8558838b) (w 0xb142a081f104a6 0x7142c484150e26 0xc341a3870f0d6e 0x34c0a48309068a)))) (q (q (q (w 0x34e03787110de6 0x18b43028ac5108d 0x1c141d387071542 0x45406d829d0752) (w 0x6c1b4807500f6 0x1c1c55086250f66 0xea438286f3074e 0x1be037871101a6)) (q (w 0x1c2203ac1ed09ad 0x34e379806f1592 0x13dc0f2863710b5 0xb142c08a1909ae) (w 0x132421b41498de6 0x88e08782d8838b 0x1c2c0e28605058a 0x19d40a484ad151a))) (q (q (w 0x24f430487950c22 0xbd4305875b0c26 0x1c2419a81d90e1a 0x1aa0a4c6f300de) (w 0x39a0e2c349008a 0xae43f542498b3e 0xf0c1e287130497 0xae4432871284a7)) (q (w 0x26ac54642f7853a 0x12c430b870d0f2a 0x1bc384894b0a82 0x1bcc06987070a26) (w 0x111c34882e485f3 0x50448c85030a0e 0xbdc17c87130926 0x14d4162810f04a6)))))))) (q (q (q (q (q (q (q (w 0x1c3c12486e1148e 0x23d438285130292 0x1c2437980d30e0e 0x1bc4382414180de) (w 0x1c1c370827d02fa 0x1c3c2c3871301a6 0x1fa0bec6f30292 0xb640598a210b56)) (q (w 0x1fe30285b7140a 0x27642c089210e19 0x1504162865f0d5e 0x5f452385870e26) (w 0x1bc38481650282 0x1bcc0a4870f01a6 0x19944ec823084a7 0x185c0cb88210f2a))) (q (q (w 0xb644a582a903c6 0x181403f8a0505ae 0x15040be821f04a6 0x161c38982c5021e) (w 0x1c240a4870f0282 0x1bcc01b816500de 0x1fc101876680ff 0x52438786f3006e)) (q (w 0x252c073864680ff 0xa9c430414188fe 0xb1408785410412 0x161c13d87130dc2) (w 0x1c2437988f50de2 0x11fc069870700de 0x524387807f0d9a 0x16dc03e886682fb)))) (q (q (q (w 0x5f438281410c42 0x1c2406987070a26 0x1b340a4870f00de 0x254c33c420380fe) (w 0x43c2a082d70166 0x9ec2c38713058a 0x1bcc10186e11036 0x16dc302861708fe)) (q (w 0x5f438281410c42 0x1c1c289807f0d9a 0x1c240a4870f01a6 0x14b40c8420380de) (w 0x1874327847f04f6 0x1adc100802f0282 0x4fc42d42318066 0x8243f0811b0316))) (q (q (w 0x1adc10082310dc2 0x17a4101802f0066 0x1c140a08621127a 0x1fc366847f02fa) (w 0x1c3c06987070a26 0x1bc38486f30292 0x1fc556871080ff 0x1f1c0878ad481a7)) (q (w 0x1c4403787090de6 0x2c12069c0d300fe 0x2ba44f0414188f6 0x34c382810f040e) (w 0x1c44379806f0e12 0xae4389414980fe 0x1c140a489e115fa 0x1df20bec07f01a6))))) (q (q (q (q (w 0x148c3884203853a 0x80c3a6423180fe 0x34c38286f3058a 0x1c24087807f0e22) (w 0x80e571850700de 0x1d6c1018afd0e25 0x5240be82310d0a 0x52603f8711131e)) (q (w 0x52400382151395 0x1c141aa801b0fe6 0x14b4582401b81a6 0x1a143ad807f0e22) (w 0x13c423a82708293 0x12442a78a5b09ea 0x48410085b90cc6 0x121c19986b70356))) (q (q (w 0x10dc17a8a090876 0x1fc03787090e16 0x1a143ad821f098a 0x4860b2868d0c22) (w 0x62c09f815701e5 0x282401786b70402 0x1bcc09081a51422 0x1bc384807f0e22)) (q (w 0x1a3430888210036 0x1fc3888b050292 0x263c03f87110a46 0x1c1a00dc07f0e22) (w 0x1c24379801b1592 0xfac570401b80de 0x181429f86f30926 0x43c0698705155e)))) (q (q (q (w 0x1c24291868f0386 0x1c4400d86e100de 0x2b92090c6f300fe 0x150438983eb14d6) (w 0x34c38281210e16 0x1d6c0e1853f021e 0x1bc38485230d0a 0x1fc388801b0dc2)) (q (w 0x2b6c387401b8de6 0x1c4403787090036 0xfac1bb401b80fe 0x1fe179839680df) (w 0xe6a069c2bf04e5 0x2c04223412186b6 0x5540c641498896 0x5f63f1827282af))) (q (q (w 0x1faa0d2c3330855 0x146c13942038b16 0x176c38382070463 0xafc2be85790706) (w 0x8942ed42538036 0x9c62c38536844b 0xdda13dc02b05e5 0x55413742f787ba)) (q (w 0xbfe239827085f3 0x4da1e0c5bd0295 0x21c43834415836e 0x4fc0aa80f28963) (w 0x45408240f38036 0x119c19382f1004a 0x114c386847108c6 0x81c28585db0aee)))))) (q (q (q (q (q (w 0x3cc1f7801b04e6 0x82c15281f289a7 0x2a42ed82d905ae 0x15dc25982530066) (w 0x1c3422982fb11de 0x1814342801b0a32 0x1a3430887690d1e 0x27d436680f30122)) (q (w 0x13e629186831042 0x51c19e86150b81 0xbec47784b30066 0x91c229845705ea) (w 0x184434188210036 0x125c464433d8d1a 0x11c423184670892 0x49c19e870d0862))) (q (q (w 0x134c16582c9033e 0x27d436680f309f2 0x1a1400d84b10e12 0xe1c04883831042) (w 0x1c1c29186830ed2 0x62c23a870e81e7 0x6c0aa81e1099a 0x8842a985da867b)) (q (w 0x2a408d833d05b6 0xbec21d8437005e 0x1814556870505ea 0x1b3434686110d1e) (w 0x148c342875b061e 0x148c3418769070e 0x29414482d68443 0xa7c105822b0bb6)))) (q (q (q (w 0x47c0a385bb032e 0x115c229843b038e 0x1c2c18782210e1a 0x1da4410838701e6) (w 0x1a0c30285e90eb6 0x91c291868f0d0a 0x27da079c7070036 0x91c14382d70506)) (q (w 0x94c16c42218036 0x83c1cf814703ce 0x6c1238221032a 0x176c4a481c7027e) (w 0x24422984570aee 0x208430883870706 0x1a0c34686050ed2 0x1c1c291868f0d0a))) (q (q (w 0x9d4582419581e6 0x3cc370821104de 0x6c0ca870d0a32 0x55458240f38122) (w 0x654386801b01e6 0x8d2079c7071212 0xcec0cf83070a96 0x1124223812705ba)) (q (w 0x230c18341958036 0x65424b8495033e 0x118c17482ef0972 0xd5428d84311246) (w 0x65600d815508ea 0x1adc21d820114ad 0x1a1401780330eb6 0x65438585231422))))) (q (q (q (q (w 0x1b3400d847502aa 0x153c2c8419593ea 0x121c0d584f10922 0x1c3c28e84370876) (w 0x13bc5718590841f 0x83c385814109e6 0xccc0a385bb0c8a 0xbd410084ad038e)) (q (w 0x184435b845308ae 0x1a34019875b1042 0x149c50886850d06 0x1c3c36681950e1a) (w 0xe8c3848adb13ea 0x3cc28e801b048e 0x9d4095889c81e7 0x1ec0cacb050283))) (q (q (w 0x148c34287b306d2 0x1c1455686e10036 0x23bc387420f81e6 0x6c108897884a7) (w 0x88405582fa8507 0x71c1418713140e 0x10ec22981ab0236 0x83c3858457086e)) (q (w 0x1a3c3028aad0dc2 0x184434188210eb6 0xda403d8a510d1a 0x1c1429186850f66) (w 0xcf416d420f81e6 0x2844366802f0156 0x1c4c2ab82f513ea 0x10ec21b811b0506)))) (q (q (q (w 0x1a3c3028aad0dc2 0x294434686110eb6 0x1a143d9836900f6 0x1c3407987050a46) (w 0x654385420f841e 0x1ecc1b4807b041e 0x2ab429186e10d0a 0x3ce00d80f30e0a)) (q (w 0x28a20cac2a705ad 0x145c1cc839b05de 0xbbc02587d0841f 0xf8c02280d88443) (w 0xa1e0e884c08507 0xacc25c81f709d9 0x146413542898aea 0x115c0b482fa867b))) (q (q (w 0xe7e28c88c082d3 0x24fa248c3a90a69 0x1124258c447036a 0x124c3f5856d0a06) (w 0x71c0a344cd8b0e 0x1a02269c45308ae 0x22c12044f38862 0x1ea227cc21104ee)) (q (w 0x28b2296c3c50a82 0x22ca29cc19f0566 0x67a2a1c359010a 0xb2c164889314e6) (w 0x6ec145819e8aa7 0x1c722abc5710ada 0x62a2acc07d07d6 0x157e01d812503f6))))))) (q (q (q (q (q (q (w 0x13ca2bbc4a30899 0xfc41c244f388e2 0x115c3d88388870b 0x1a406780648af3) (w 0x167e1e18842819f 0x2ca2d5c2751025 0x6322d8c52313f2 0x23720c6c1290016)) (q (w 0xc405945b982b6 0x1856098863e8b83 0x1302110c0390441 0xc4c1724637865e) (w 0x191e1f787b68c8b 0x19762a083f10afd 0xbc2331c151147d 0x19e62318665864e))) (q (q (w 0x9e429d46918d02 0xa7440e46f38a2a 0xc640de84a68ecf 0x1df61d586f28ed7) (w 0xdf23c1c37114fd 0xc7c21747878a0a 0x16e628c85b8863f 0x22da3d4c2170ee1)) (q (w 0x6417247b18696 0x112422383ed0f8f 0x1f3e48c85030aea 0x1a22142c3e10509) (w 0x143a3e8c3550746 0x132a3f0c0b90a9a 0xd542a244cb8632 0x1f8e2888a788a8b)))) (q (q (q (w 0x6023f4c519120d 0x144c3c241818616 0x1e162888ab08617 0x2a4a409c51b1539) (w 0x274110481b8b0e 0xa0e08c82828443 0x18e2331c4750cc5 0x11d4144463987aa)) (q (w 0x119427e84688513 0x11a623c84cc88cb 0x92a097c10f025d 0x1414581424b87ca) (w 0xfac2b8857512da 0x2952266c08b0572 0x15d4282837d0032 0x22c15c87f712da))) (q (q (w 0x1dac070481d87d6 0x212e123801a908f 0x215e28a82790a6d 0x216e24d81ff09e9) (w 0x382402c805045d 0x1fda430c9a3022a 0x1f3a3fbc54707b2 0x143a3e7c5870926)) (q (w 0xc4c2ba44338866 0x1fbe13b87ee90cf 0x11243e3c3110f8d 0x124c40d844710e3) (w 0x21f623f885690f7 0x2b2442c3ad0851 0x110c17347638ec6 0x24c05748938032))))) (q (q (q (q (w 0xcd419b86c2912f 0xc7e18f8428914b 0x10aa453c3e50ae5 0xbda45bc34507c6) (w 0x1d6c47048bb8746 0x230e08b80fe9183 0x23761a38341060d 0x23c634984a10ad9)) (q (w 0x14d2481c50906f9 0x1bca483c5130b0e 0x144c538491788fa 0x1c842c3871c9233) (w 0x24862c3887c923f 0x118a491c77704dd 0x249e218815508e2 0x2526392811d0da1))) (q (q (w 0x51a261c4c309dd 0x298a0a3c5d30b7a 0xcd426b44ef874e 0x254e1f885849297) (w 0xc3a433c31110cd 0x340c4464f8c9e 0x141c2b64961831e 0x6f40dd80e092df)) (q (w 0x232e465843692ff 0xbe24c0c27512b9 0x24c12842f98a32 0x4fc235498f8412) (w 0x26b601082f09357 0x11aa4dac11d02e9 0x1a5c34749bf85e2 0x272e0a288aa8d2f)))) (q (q (q (w 0x2ba4eac5410ef5 0x2786290868f0b6e 0xb92434c8690451 0x24fc22349e5802e) (w 0x24c501493f8892 0x10aa4f6c3f1021e 0xe9c17849f787be 0x22ee1aa88ba93f3)) (q (w 0x280e1ee83551571 0x27fa503c8230735 0x253c13949ff8122 0xa7c1528598929f) (w 0x1eee3dd82d49433 0x252c33b86050445 0x27c41183a09437 0x28b6280823c9453))) (q (q (w 0xb6a013c02b004d 0x20dc31d402b844e 0xfc425783350812 0x20de08d822e844f) (w 0x196421c816708a9 0xa744cf46598eb6 0xfc443f865c933f 0x1344167877a90ff)) (q (w 0x1dcc33586ab11fe 0x122432b88210cb6 0xb6a167c541095e 0x183442a4a2b9456) (w 0xb3e16788ee9463 0x28fe4ea87d305a9 0x414528c02505e5 0x5409b4a538732)))))) (q (q (q (q (q (w 0x28e1f880a294af 0xe4252dc20b0451 0xe461ac8219012a 0xdf2533c4c7153d) (w 0x7b426c4a6b87be 0x29c60f682d489b3 0x1eda539c02905e1 0x3d403047b78a82)) (q (w 0x656087819494f3 0x2a4e16382c10ba9 0x11623bfc0890efd 0x12bc22a4459827e) (w 0x22ac0b3822888ab 0x181449e85e905aa 0x22ae00782e482cf 0x102a099c2190265))) (q (q (w 0x42c40f440b8786 0x20be2c5882e903f 0x2a7615c83e51365 0x5d2247c48f0ab5) (w 0xafc54f4aa38062 0x15cc29f857e954b 0x92e2c5824a954f 0x2abe292890f0d05)) (q (w 0x284255ac037015d 0xe1c3e48abf814e 0x1f2629286830ed2 0x123a560c2c50b01) (w 0xf042e9448f8552 0x2b0e0af84668783 0x13ec29f8a1504d9 0x296e1518a5a942b)))) (q (q (q (w 0x1052562c02302c5 0x11b422344158022 0x2b2e2508136958f 0x9a2563c431158d) (w 0x45454e4ad18136 0x2b4e25c85d8953b 0x165256ac15b03f2 0x125c2244ad78936)) (q (w 0x8a223dc47b024e 0x11c4317422989ee 0xa7c15285d48c5f 0x2b6604a80068bab) (w 0x1bb256fc07d0dcd 0x4ac3174ae180fa 0xacc0fa80608c5f 0x10406c80e101de))) (q (q (w 0x36c021894295c7 0x26024a1c2b301c2 0xb240cf4ae58256 0x48c4c04ae78596) (w 0x2ba60da85749303 0x24561598915033d 0x232a568c15315a1 0x2afc4844aeb890e)) (q (w 0x2bbe4b18242957f 0x2042578c58f0855 0x23244934af58596 0xb52493c51909e6) (w 0x123454985810992 0x12362a082a70ab6 0x13262c5833f0855 0x156e573893b033d))))) (q (q (q (q (w 0x118c46482cb1599 0x23341c1493b8d02 0x258c5738a58919b 0x84428a823f0272) (w 0x11dc33c846694b3 0x2b3646484628cf3 0x135a44fc89f08a5 0x1f2438844d792ce)) (q (w 0x29a6534838292cf 0x2602471c10f11c5 0x26061658ae712c6 0x296404080871505) (w 0x260430f4a5992ce 0x217a4c0c96714b2 0x1624485485f952a 0x7f44d6818e9217))) (q (q (w 0x76c4648327033e 0x9a423b87770d02 0x145413782170a16 0x26064c086e094b3) (w 0x18fa54ac4771239 0x9d43774af9824e 0x26063e4898104f2 0x6a57dc4b908c5)) (q (w 0xd1c18349819302 0x18ae3158aa095fb 0xd92580c3fd0991 0xe44f143658f46) (w 0x278e2c58a648f47 0xb92584c4a1033d 0xfbc4664b0b8622 0x112c3228448919b)))) (q (q (q (w 0x2c3e26382f4961b 0x118a588c6050ced 0x942589c581095a 0x5c32242518bda) (w 0x67a2f6c44b0892 0x8fc12282130246 0x1e8e0fd87a28c8b 0x2c561e983e3060d)) (q (w 0x2c258bc2af0485 0x216601981f110b2 0x216258cc2e51115 0xf9432048598216) (w 0xf441f083069637 0x2c760aa8a5887c3 0x20f6162883d131d 0xe1a4c7c1550cf1))) (q (q (w 0xa8604889810542 0x1a8c386865711dd 0x26041c0870f163a 0xa8400d858d04f2) (w 0x20f438142a192ce 0xa861508708907b 0x1a58fc9811252 0x2c7c3894b219172)) (q (w 0x2c8e23e853a963f 0x12bc1f88a910705 0x2c9633887a09523 0x28aa593c34505c9) (w 0x1b14085803303e2 0xc1c1a283470e8e 0x10bc214831f07ee 0xb2c1394a2b875a))))))))) (q (q (q (q (q (q (q (q (w 0x249e0aa89271653 0x24941e181151455 0xa9c3e4838106c6 0x2c7c39a898100fa) (w 0x260449487c90e96 0x10ba515c7c90e96 0x14544c74b2b868a 0x28ac58f887c931f)) (q (w 0x11f442b487d8036 0x1c2c2448806965b 0x21f44c0807d0e1e 0x2cbe58f8a2b165a) (w 0x6a598c0b901b1 0x9e454a4b2f965e 0x114c5878806952b 0x20844468a950e8a))) (q (q (w 0x1cfc1b486170c3a 0x2cbc3a4883d165a 0x2c7c4c0887d00fa 0x144433c461d9456) (w 0x1f663ec87f88cf3 0x1fe62b9849f060d 0x249a1e4c1fb0791 0x2bec0cf48078a32)) (q (w 0x2b9c139850b042e 0xfc4150483d8a32 0x2436088890c90fb 0x259a493c2791639) (w 0x43c4be861d0436 0x86e4c082a110fa 0xa8633182b31469 0x259c00d89210e1d)))) (q (q (q (w 0x2a54386461d8c3a 0x86e00d821b12ce 0x1866073861911dd 0x86e30e89810436) (w 0x1cba30ec0290bc5 0x22c2331c731151e 0x21f625e832b065e 0x22c60ee83bb10a1)) (q (w 0x130417881d710a1 0x28ae4648a8892fb 0x20223bac10d0ee9 0xa741174a35823a) (w 0x5160a2862a961f 0x8ba315c1090859 0x1d9c4704b1d8bd2 0x17341a94767845e))) (q (q (w 0x25ae4d1896a86a7 0x22c258fc32b0ab5 0x2c7c26048b182b6 0xeea458cae71162) (w 0x2b2c22543bb83ba 0x196c4ec4acb888e 0x208422a45f18be2 0x27660e885b888ab)) (q (w 0x1464139815b12e1 0x67c1dd846692e3 0xeee10b82570eee 0x146449f856112e2) (w 0x129c2b949718862 0x17862f0822e894f 0x15d458fc49b033d 0x15c428185491446))))) (q (q (q (q (w 0x2cbe0ad82b2965b 0xbc23d2c1f90f49 0x2c04232883d0136 0x2cce159811502b6) (w 0x13b2491c5191245 0x1ea40cf4b358396 0xb142f889ca8f53 0x272e0eb8b348be3)) (q (w 0x13d259ac7d31049 0x21c453f4b37835e 0x1122438c4790862 0x112259bc93f166e) (w 0x15ca59cc93f035e 0x237a59dc54707b2 0x28d438548df8a2a 0x1f451a4b3d80fa))) (q (q (w 0x1524511819e946b 0x12e45994b3f8a06 0x1f3a599c2b30576 0x2b9c08247cf88f2) (w 0x2cce5998b2c9683 0x11b453d4b4387ca 0x2d165738a0a94f7 0x26a258ec29d1639)) (q (w 0x10e24d4c29d090e 0xff421248eb91d6 0x18c0e78204968f 0x2b9c2fc41cf80d6) (w 0x2b9c28583ba9693 0x42c50743bb9692 0x152458440318062 0x128457387a89613)))) (q (q (q (w 0xfb42b647a98ae6 0x140c49f4b4b893e 0x243c2d64b4d8ada 0x43c01b8582969f) (w 0xe5608783948b07 0x15d2349c30d0d25 0x2c2615985711612 0x160a349c6930ad9)) (q (w 0x25f25a8c73b066a 0x187625e88510c3a 0xacc0cf84a50ae9 0x2ca60ad8b2896a7) (w 0x2b9c0ad861d0b71 0x2d2c2b888f10566 0x25f230ec46f07ca 0x16e413984bd0136))) (q (q (w 0x11bc288815b0596 0x25f61728aca91e3 0x2b2e2508ae90c7d 0x1132457c037115d) (w 0x9243664ae9836a 0x7960f285d496ab 0x23c25abc3e51611 0x187630e8b570a0e)) (q (w 0x1d25aacb550dc1 0xeec5a24a319462 0x14642188acb1612 0x2b9c5058538968b) (w 0x18d42604a0b8a32 0x23b659a88ec8c6b 0xd82594c5191651 0xa6c03bc077077a)))))) (q (q (q (q (q (w 0x8aa14dc217073e 0xef610482c50f76 0x15402881dd137d 0x15628984ee80a3) (w 0x288a277c3a31405 0x69c2e747bb8a32 0x240628b89008b9f 0x281a4dfc51b1451)) (q (w 0x11e443d4a038a36 0x1460ea805090f7 0xa82503c5071429 0xae43f842a188ea) (w 0x2aec0008a54942b 0x15cc286837d088a 0x9141f5823f0a0e 0xb9a122c2b90116))) (q (q (w 0xc4c29e843f1572 0x15b41d484ff06ee 0x16243f384fb07ba 0x1336266881c8a7b) (w 0x1ea23d1c1130f45 0x44c57147a98566 0xbfe28882fe903b 0x88a511c8b91511)) (q (w 0x13f443d4a29857e 0xfbc513487b94fa 0xae41f289bc944f 0x25742208574937b) (w 0x266a55dc2b907ca 0x9dc4de499b8212 0x14dc55d8589137b 0x145449c86d30b12)))) (q (q (q (w 0x22be45786cb04ee 0x2d5445787ab1541 0x15d42a48b1e8f57 0x2ca457c2b30ae2) (w 0x1eaa49cc10b0066 0x146449d421b8436 0x141c13947ab82aa 0x86c4b3493b89f6)) (q (w 0x2a862f986da8437 0x25a657389690ab5 0xb5a0bec13f02f9 0x9dc40748ed91da) (w 0x86c5aa801b00f6 0x21844b64abb8e22 0x10aa430c3e50572 0xd04215496d822a))) (q (q (w 0x3844b588a695c7 0x162c15c83e5108e 0x161c472486190c2 0x1f44c08aba92d7) (w 0x85c1e4421b8436 0x19121e4c26b031e 0xfdc21446458572 0x1f2410d4abb87a2)) (q (w 0x13f4285826c8437 0x10c42588a7a89fb 0x2c7e28185708963 0x253a59ac29f0b9d) (w 0x142c43982bf0b5a 0xa743dd815b11da 0x43c28c8b2d115e 0x237c38f494f87e2))))) (q (q (q (q (w 0x253e1f5894e91bf 0x43c4a786e90d91 0x86c202838111be 0x8b427b89048dd3) (w 0x16b40f388010f2a 0x4740598a0f0b5e 0x1bbc36d873d006e 0x43c1f886e90b0e)) (q (w 0x2382374c4c508a2 0x1ae43ad834b0cd2 0x2cc0f081eb0b5e 0x1c5c08e8037141e) (w 0x19a638c86e30d9e 0x8b41b6820b0781 0x78c0f388010b42 0x2cc50785af0b66))) (q (q (w 0x1b4c3978037023a 0x4744008b0e8783 0x1b6c39e85af165a 0x14642488aa107ba) (w 0x1b9a1e0c4510782 0x19a41e086ef0922 0x1c5a1e0c5190436 0x22ba334c5191686)) (q (w 0x237e35e83eb15aa 0x19a446f83dd1665 0xe041e085190216 0x162c39a43c18436) (w 0xf0637483c10b0e 0x8b4470820b0b9d 0x16bc0f188010eb6 0x43c2e7c0b3141e)))) (q (q (q (w 0x1d9a334c11d006e 0x1ba608e88010eb6 0x2445a48199115d 0xf7437485af015e) (w 0xdc33487350b16 0x1c7c37786db0e7a 0x153c1e084730502 0xbfa1e0c4c50436)) (q (w 0xf061e0870104fa 0x88a3b3c0910ec5 0xa945108a931066 0x239a419c11d053e) (w 0x205441986310796 0x43c10d854f0e1e 0xfc45a883cb87e2 0x239e334873a9067))) (q (q (w 0x1b22419c8330d99 0x20ce41986ed072a 0x1624248494f8782 0x1d1c38e8733141f) (w 0x17141f286e89543 0x1c5c2c4803702ea 0x171256ac11d0e3e 0x47401b81750cfa)) (q (w 0x283c3974b0f83da 0x2a825a1c73d0e32 0x86c28c8b43161e 0x1b3c50786d296a3) (w 0x283c3734b558db6 0x2d545a886ef0dc6 0x14641e0821b129e 0xc7c0c08306929f))))))) (q (q (q (q (q (q (w 0x2d460848abb085e 0xf7437485af0166 0x1ccc01b83a90b12 0x2d6610d871d0e76) (w 0x1ba45adc5c513b5 0x7b4384858907ba 0x86c56a811d16b2 0xc1a56acb5903da)) (q (w 0x45455d831f050a 0x16d430182db053a 0xf745a84abb8166 0xf7401b8abb16a3) (w 0x1c6439783a90b12 0x86c5ac81ed15aa 0x2aee3668833090a 0x141449d8ab91509))) (q (q (w 0xb6c15f829d0ae2 0x4fc2da860305b2 0xdc0f6878d0166 0xea42c483dd16a2) (w 0x1b8c37686c90dce 0x253c4198abb0dde 0x1f923c6c3c10436 0x1e544e3822d098e)) (q (w 0x170c2e688011182 0x233a3f2c11d0b8a 0x65c2dd87e50296 0xa7c1528835058e) (w 0xfc40f6811d102a 0x14f41e586f88297 0x1bec36f86f504fa 0xf043c687010d96)))) (q (q (q (w 0x1e0c1d541978436 0xa7e4b5849308d2 0x101414f83950e1d 0x124443843c18702) (w 0x161c2498469053e 0x2ca14fc46f0a22 0x1e0e01b85bb948a 0x1bd438b85890c39)) (q (w 0x2d1412c88f08c3b 0x966237891d1612 0x46c231863f1161 0x1e4c0ba8091027e) (w 0x10c42d785c5015e 0x1e3601b846f0a22 0x17ae01b85eb02e9 0x2b9c54289710bf1))) (q (q (w 0x46c31f849d0fcb 0x10c41c0829d0bd6 0x1f922f5c10908de 0x112431f849d0ad6) (w 0x20042f5822f0236 0x1be41f582590f1a 0x1874084846f0862 0xe0410d81ed0f06)) (q (w 0xa7c550861d141e 0x144410d83810782 0x109a12cc19708de 0x96438843c18682) (w 0xe5437642598d9a 0x11bc507829f0dce 0x1bbc37186c90a22 0x65c10d838104b2))))) (q (q (q (q (w 0x96626b8408832f 0x135e04183590ff5 0x173e08e80370b9d 0x17ae204874f0159) (w 0x127430ec01506fd 0xdc2d8478385c6 0x1e3636681970b63 0x1d323f2c0911569)) (q (w 0x9b415d850715ae 0x147414085190bf2 0xacc24d8572902b 0x238439d48339692) (w 0x43c3c648358dda 0x22c60ad819e90e3 0x1ac408b834113ed 0x9b41f782bf103e))) (q (q (w 0x151c50386d9060e 0x15c424d84a50a0e 0xb62467c3dd1532 0x79654982d703ca) (w 0x15d438c84871181 0x6641f282bb1612 0x1cba460c7171692 0xfac0cc86e91612)) (q (w 0x136441a48e19692 0x10ac24d84a10666 0x281c13783ef12be 0x15c424385050a0e) (w 0x1a143ad8a99163e 0x1a2c33886830f2a 0x9ba41ac3dd0a32 0xa741158207165e)))) (q (q (q (w 0x17a434288e1106a 0x230428c81090d1e 0x230628e82810d0a 0x1c6413785070f51) (w 0x5d40b9811d027e 0x1c740cc81ed07ca 0x146438b858b1692 0x140c27487fe91c3)) (q (w 0x7fc003806100ce 0x165404480f51066 0xaec0cc80e101ba 0xfac40a84030086) (w 0x147414086bd1692 0x47439d44e98a32 0x81c283822d0f52 0x224003815f04de))) (q (q (w 0x664361804301c2 0x205620185191692 0x9bc28387a90e15 0x5d40b9811d027e) (w 0x17a42e6881503da 0x14645a481990d1e 0xf742c58b490576 0xa04084810b09d2)) (q (w 0x21c446088e10a3a 0x86c291868f0b9a 0xa04048878d0152 0x182054c1970a3a) (w 0x1ea40d984850ffe 0x13a6283850b0ae6 0x1c0af804b04de 0x20d4070858b0112)))))) (q (q (q (q (q (w 0x66420182bb0086 0x42c1ee8b490d66 0x24405486e30dce 0xa0410d852310e2) (w 0x1e3408481970a3a 0x22407040a98a32 0x2a455a48158082 0x65c291868f0b6e)) (q (w 0x9bc2c584e88153 0x1c0af804b119e 0xaec02180e10112 0x14745a484030332) (w 0x18a274c3dd0a32 0x3be05c80ef11ba 0x224017883381b2 0x24454280af0082))) (q (q (w 0x42c1ee86b109d2 0x21c405486cf0da6 0x1a0c3ca868f0b6e 0x1474140821b0a46) (w 0x6c3c68109032e 0xff402781048153 0x127c16e844c832f 0x1c7c23b877c89d3)) (q (w 0x1a023bec21b0702 0x1e3623b898f0052 0x6244b081b90279 0x16d43018222906b) (w 0x20d40f0810f015a 0x10c42b9826b057e 0x2443c685030a16 0xe0423b8279124e)))) (q (q (q (w 0xe1241ac1550a32 0x20d438848718ed2 0x1df6054877d07d6 0x1d9c13982bf11d9) (w 0x62a3b3c22b040e 0x7340cf4835850e 0x142c19e828b1183 0x249c0c4878d0362)) (q (w 0x6260aa847704f2 0x55428c83f10ecd 0x2a43be829d021e 0x1df643985de8ecf) (w 0x157c57347678ece 0xafc42c86bd150a 0x1e34048850b04d6 0x248413c8aa114b2))) (q (q (w 0xe043b3873508ee 0x2a40aa85190436 0xcd41f885ea8ecf 0x43c3768a590122) (w 0x1bbc373892104f2 0x2a40aa83810ece 0x162454a45eb8036 0x1a0459488c88ecf)) (q (w 0x15c458f850708c6 0x1a4242cc1550a32 0x118a348c1550a32 0xce451948cf949a) (w 0x23b649c88e18066 0x1e1a478c7670e21 0x211c07085730026 0x1e1e1ee81150112))))) (q (q (q (q (w 0x283a48ec0891039 0x1c0437a851108ee 0x2a410d85eb11e2 0x23c610d87048bd7) (w 0x23c428c83eb1659 0x2cc0f0824e929f 0x42c46f424f85b6 0x8bc08d824f021e)) (q (w 0x1a3c30285b70bd2 0x20f246fc1550a46 0x1024199883b13fe 0x1b9c08783f10f3e) (w 0x253c14e815511be 0x167442c479f91e2 0x1a0c3b488f107d6 0xec542483b8a46))) (q (q (w 0xacc0fa8b290316 0x93c087810b0d7a 0x8ac11782070236 0x16dc2f4883b053a) (w 0x554291868f0c0a 0x237e0f48a929077 0x43c4a7c3f10fd9 0x1e7c41d86e70dda)) (q (w 0x20de41b824e8f3f 0x14fc49d84e708c5 0x20f424d85730a06 0x207435e44e78a32) (w 0x2bc044810b005e 0x139c0488a85015a 0x23c4341879507d6 0x1a3c2db8acf02aa)))) (q (q (q (w 0x80456944e78a46 0x43c08586bd0566 0xa74117811b049e 0x18142db85e909ce) (w 0x1b840aa85230d1e 0x10c4096849c849f 0x1474127859489cf 0x93e05485eb0f3e)) (q (w 0x15c45808547060d 0x23241f281151006 0x24ec231868103b6 0x55428c8571163e) (w 0x140c3d5479f87ca 0x6e406e857301f2 0x7840c5813d036e 0x201c15f878705b2))) (q (q (w 0x4540aa851904e6 0x46c1938834827b 0x142c3bb822d0d02 0x1c1240ec155040e) (w 0xbc40e83e5027a 0x20dc14e879f0b16 0x86c05680b30122 0x1a3c2f486050b6e)) (q (w 0x1a4209ec1550a46 0x1e7c58f86810052 0x155a3cfc3e50702 0x2ca415f8b130a06) (w 0x2440aa851904e6 0x8ac10384f7070e 0x1e7e1f2879f053a 0x15cc0358503119d)))))))) (q (q (q (q (q (q (w 0x14640c581b9036e 0x1a41ac1fb02aa 0x157c41a80390806 0x2ca435b8ae702aa) (w 0x146410d870504e6 0x1a422afc3e502aa 0x1464285881d0ffe 0x2ca4159855e8d23)) (q (w 0x148c34785e90d22 0x4940ab455f8702 0x254003825d15ce 0x16742af46918136) (w 0x162c29186830ed2 0x4f4084810b0f3e 0x17a434187950ed2 0x2cca09ec5230d1e))) (q (q (w 0x157e1ee85190b16 0x3f418980c506f9 0x25bc34081dd0bc6 0x2ca4285850d0eee) (w 0x45415d82b315ce 0xf7442c83dd02aa 0xbc48e86b28b3b 0x254057810b000e)) (q (w 0x178e04889ff0136 0x207c00387a30d65 0x201c15f8ae70f0e 0x1bb40aa851904e6) (w 0xc4c17b479f8806 0x15cc3d584130f12 0x1e7c283850b0a1a 0x1a223cfc11507ba)))) (q (q (q (w 0x77420980fd018a 0x142c28687770f56 0xaec1598ae71416 0x55408a879f0ad6) (w 0x157c2f1859d07ba 0xf74291868f0b6e 0x86c09e86e30702 0x31612780a90bd6)) (q (w 0xddc55c8b5305cd 0x2ca416485570a0a 0x25ba09ec51904e6 0x4f4283850d134e) (w 0x4f628e83eb0b2a 0x1c35e83eb1239 0x2bc087810b005e 0x24404d8095015a))) (q (q (w 0xebc3828155027a 0x16dc28e821b0702 0x37209ec51f0d1e 0x614159804314f2) (w 0x9bc5948ae70306 0x93e0aa851904e6 0x3be020811501dd 0xf9408a824f0d6d)) (q (w 0x147c34785b71272 0x108403386b68aaf 0xb9c06e82f701ea 0x2b9c0d984a5037a) (w 0x27022afc1150a1a 0x1c029802500a2 0x14641c0855f020a 0x864285847502aa))))) (q (q (q (q (w 0x295417b8413022a 0x1e1c49c850d08e2 0x8ac14e85730ae2 0x11d42ab82070a0e) (w 0x16dc2f483e508e2 0x2422028c51f0d1e 0x1c1402885578122 0x14610d85eb0152)) (q (w 0x1e8c17b841312d1 0x229c2b8800714aa 0x100c08b83dd0f0e 0x61406480608807) (w 0x20440fa804d01fa 0x143420182b30596 0x11c423a824f0a0e 0x24720c2c11707ba))) (q (q (w 0x2540578007005e 0xf740c280910136 0xb5c46f82da815f 0x24e405786b2830b) (w 0x16dc10d80510dc6 0x17ac054851f0d1e 0x2a42388475027a 0xb9a028c5eb018a)) (q (w 0x64c2ea40a98612 0x6a057c1e5030a 0x82c115405180a2 0x4f604185f4818b) (w 0x1420c2c511141d 0x2b3442840519096 0x8bc0d182da8327 0x1da405141e5854a)))) (q (q (q (w 0x93e07987108147 0xc1a0a8c151115d 0xc9c1834403863a 0x186c16e846708c6) (w 0x14142a4854706fa 0x157e238843109f6 0x15ae01b81eb02e9 0xc1a2cec2dd060d)) (q (w 0x22ba2f1c5051696 0xa413445eb82b6 0x1c4455f80508beb 0x151c1ab88a28d13) (w 0x3c34846e387d6 0x19e42858903067a 0x9e40aa8a850136 0x6141c086f9124e))) (q (q (w 0xe163b4838508ee 0xe1404889270035 0x1d321c2c07b0702 0x10ec243811b0312) (w 0x140c2188b43086e 0x147437c89270f1a 0x61623b81850a22 0x142c01786910679)) (q (w 0x249c087878d0162 0x11dc1c0827902aa 0x238c37f41898d12 0x249c04881888cf3) (w 0x19240c283f10cf2 0xe041c285ad0c76 0x61634480510436 0xc74173800100b9)))))) (q (q (q (q (q (w 0x1264249838d1206 0xa8425c81f715f6 0x161c0a888af0512 0x144403d83eb030a) (w 0x546344847700a2 0x63c1e481e11451 0x2c4486802f0d72 0x43c2fd85ad0c76)) (q (w 0x1c5c439809107e2 0x1d9c0aa8927123e 0x54437a885704f2 0x144410d854f0702) (w 0x1a620a8c68908ee 0x6162c483a90f82 0x1c22015c02b02e9 0x1a24028807b030a))) (q (q (w 0x2cfc575856c8313 0xfac4578b430332 0x9f45aa829f006e 0x62417f858708e6) (w 0x144428e821b0702 0x17220c4c1510d12 0x1c3c05280a707e2 0x259420440a790e2)) (q (w 0x18ec2d6810f0162 0x1fea144c0a707e2 0x2d2428683bb0a66 0x44c4a181991652) (w 0xcdc19a85110d86 0x29420384090786 0x29c31d82890122 0xfc4202807b0702)))) (q (q (q (w 0x54434480510036 0x216c41e40518312 0x29844a086b10bd6 0x2af41e183330122) (w 0x18ec08784070812 0x9f443985ad0c12 0x14417f858708e6 0x544344818907e2)) (q (w 0x612028c84b11e2 0x2882053c3a912d6 0x54616d82d70582 0xaa05ec0bd060d) (w 0x2252015c6050b9a 0x43c0f6802b0c26 0x44c4a1402b806e 0xcd40f687b8830b))) (q (q (w 0x7b40f886b08313 0xa7e165893a8513 0xbb4235832f0059 0xa860258062805b) (w 0xbda17fc5990969 0xc7c183438585ce 0xa1614e828507ca 0xe361ea835706ed)) (q (w 0x124c1ddc46d0961 0x13fc286826a8793 0x12d619b86c08963 0x15b455c8a5506ed) (w 0x172643986488a67 0x9b409f80910af1 0x26a42b8457984d6 0x9cc49d820712de))))) (q (q (q (q (w 0x115c12a836c8c77 0x17862f080b28cf3 0x14ca344c371088d 0x14ae27d84ff0a56) (w 0xdc42ce854714c9 0x124c5468a7f096e 0x19f4342453392d6 0x18e41a283068ecf)) (q (w 0x1e1e1ee842f063e 0xdf23cfc50506ed 0x1af23d5c44d14ae 0x126418347b98686) (w 0x207631c878f100f 0xe161ee8ab90709 0x215422981e11515 0x1714305865702ea))) (q (q (w 0x47401b85670cfa 0x11a428184ce906b 0x124c532881b0fd6 0x14141c2446988f2) (w 0x206e28282f6899f 0x20de54c857114aa 0x179211cc239011a 0x19435845e58c9e)) (q (w 0x3c009832d0066 0x139452a84251196 0x1e3c20b833f090e 0xc1a327c3dd103a) (w 0xf7424c84e3168e 0x34454c483b8c72 0x193e3c3864f1076 0xdc0ba81eb0d6d)))) (q (w 0x3c009832d00ca 0xcfc2728a55084a 0x14d440e878f082e 0x4741d483dd0a56) (w 0xcb629e867d0b8a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(13,182),(19,9076770979996205637767),(21,508960087763918869),(22,609136323133350497794323972231),(24,216195324518236177),(35,1121523314164293729),(40,139103724535895),(42,1139547610023649464),(43,68010157747887788702957702),(44,1445708812874547232),(46,633900564823228747904940826758),(47,63475173264295088192798852),(55,1139529467276443844),(58,1657386792661942313),(59,117661972979867),(63,609136020754362200886062203014),(81,227055661408311),(83,9335174024612942618772),(84,125358352932996),(87,1819630178901860384),(94,9224371956932157210771),(96,508967238280978512),(98,1387141674538803220),(103,7674638250120938897544),(105,9076622340864584368191),(106,66800826099900788803485832),(113,77379554490087314904318097),(115,22817710133),(117,1004423673317326988),(119,8301732974134400450693),(121,1777785),(144,9076798003793396162710),(151,34155733495845922967724040),(153,945856537129287827),(156,828761849185280148),(158,990909028627644563),(160,1031424932129874068),(162,56630687752233),(163,2140065532221906550823),(164,70126147164355531113824388),(165,18777414496334716771898679978350608404),(168,1819630175344992288),(171,70126220762173494038659208),(174,1121528813937500375),(176,8117490733720645353617),(179,130868507639794965915516969),(180,1612468993418141733),(181,963862685744357416),(182,176473763921928),(187,153934379614230),(188,12987070831177568526368),(189,6510272553),(190,792355980832859729807645401120),(191,972894631594008597),(192,9445872495206566863053),(194,1139531663681945745),(195,1121518367436087431),(196,4169401061503286976544),(198,70124486754712069675851909),(201,5050929130352703849243490825650342),(202,1441220606745362485),(203,8301967182756507205777),(208,139103053717710),(210,9445746397716004733009),(223,414377897109913608),(224,196819493986351),(225,67078329917493),(226,8892253978219376681096),(231,594274089346039146732810502280),(233,2695489),(236,7584145488),(242,11807303344999421444116),(249,33852062992223840661471248),(257,9335137994716412084412),(262,1130525566757953671),(263,8523395679932774531204),(269,16979255381),(270,8707709976289488437393),(272,1040449722765156487),(273,175928370511920),(274,1878068118379864085),(275,508963389251969056),(276,1387176309222187044),(280,7932955736241568268438),(281,454892702778335252),(282,9224480046622218576019),(284,42540427879315699914566099890743976085),(290,139102516609205),(292,5704687657),(293,1139543212245655733),(294,15435964496),(295,2031833),(296,1873531533537984534),(297,24026939495),(298,2941225),(300,34156213124710336557350944),(308,855785096552431766),(312,9335174032860353724600),(317,126457663250599),(321,1013422626436186257),(322,77380587521267341636927549),(323,131957436039345),(324,92368641335345),(326,1135011022027194523),(328,11275468809),(331,9076770979996205965462),(332,1108009767241474203),(333,5071174397523272421231499501068471),(335,1130504123529347222),(336,7674566190327542120583),(342,4575067281746565644332),(345,16980091054),(350,113260906021007),(353,170427993726998),(359,68727060881509),(379,9335065929974743187652),(380,8523224525002509721750),(383,4132570628148563394604),(389,1121520016703504534),(391,195719848173609),(399,9445746396616225054880),(401,8191295734861366821014),(406,348491185613324431876251381978902487801897),(413,108312969494662),(414,8523251547150365376678),(425,238047019188260),(434,50583374045206),(438,10920927384338228887560),(450,76472970819351584565772492),(453,9076798002144061571207),(454,1139531116745236676),(456,14295687315),(458,62128916865044),(460,999917878962077846),(463,9224412492627606724791),(477,72846488535441619373424808),(478,270246217769156628),(480,68010268698602297288294545),(484,76473450461726243993059496),(485,626470199154258496734936506388),(496,139103322218702),(505,990910679572709523),(513,119860794851527),(517,1585388571379499040),(519,9335178524913900683425),(522,98967322140813),(537,9224480048822248685746),(542,563012082606710825),(554,227056735281190),(556,196823789453415),(558,990912327162527892),(562,1071984270166769830),(564,77380587629366377950445736),(573,1085493419445690537),(582,122115602805093649393524789),(583,1711436586065633325),(584,9445854497302006997205),(590,8560320698775009263749),(595,626473226597592430477972045996),(597,2287666510258040504352),(600,950363987329343654),(602,1035907085978312785),(609,596758434119235748101247860910),(612,76473450434700800018735264),(613,138554573168781),(614,140754468642997),(615,76473819383094722090934476),(617,1612450301720576040),(619,139102718173331),(620,1657386792527724585),(627,8560329707623531487365),(628,9335083949870810767524),(631,1139534415213011077),(633,1040457421293019305),(636,1121513417486016676),(638,1022421581367271574),(661,633901773859796389218060247225),(662,4612181467719021535264),(665,633901773859769369270167445601),(668,1139540462862188716),(670,1139547610023633080),(673,959366236768223379),(674,1121518367436087446),(681,76473782494107423842164917),(682,99515802730630),(683,10134429783),(684,9335133486711153532949),(685,8191178623127905370262),(687,5132071145447509560596275303620756),(689,1265564827779727392),(693,162730472669201),(699,8449626711987856973988),(700,609123930094064865856539312215),(705,436900846270488596),(715,14020088513050473963612),(716,224854020571180),(717,9076811516241478590614),(718,1031444175731146949),(719,121504424468540),(720,3481897),(721,1441184868859117585),(722,4612194984565821653040),(723,3318029),(724,3514641),(725,1139527815995498665),(728,66523205206036),(730,3514649),(731,3547417),(732,8781695141208258961583),(733,2147647496),(734,3252519),(735,8744711522236567945300),(736,1261030437799755793),(739,1153058409375260853),(740,23958659159),(742,3547433),(743,37480832933618717529735188),(744,1787960941527597107),(745,217707194990636),(746,222105442885678),(747,544968543817842708),(748,8781474434586324025489),(749,27985395762),(750,9445746397715736666272),(752,2213847999418753777672),(753,9445872502353728004302),(754,169881324920873),(755,169880721203220),(756,3547445),(757,77380587593332082769060007),(758,8560320698774942154901),(759,3137847),(760,56628540252201),(761,153934379614228),(762,7342659926432953974919),(763,1441214007192395808),(764,8523251547150365327510),(766,68727060488245),(770,3547457),(771,8191183131675536392342),(774,3023177),(775,26391030841352),(776,3514697),(778,9335097462319832539309),(780,62129319878709),(781,1040433780048076967),(782,8117540287062857785477),(783,1121500773102297238),(785,55531175968790),(787,7674638263316085088398),(789,9445746397715736690721),(791,1040457421158785193),(792,3318109),(794,594283460476730249893303926944),(795,131957435777167),(796,9445872508950864920789),(797,348491185552425198097301360226263233896484),(799,9335097462319832473764),(800,1153045214564942040),(801,68010194893611054185111712),(802,9334881263145949929620),(803,1720497661390233703),(805,1121499673590669476),(806,3449189),(807,348491185451045348006409466049463598227496),(808,9445746396616225063007),(810,42540427931310390674857142852433633428),(812,1042471547653755158164010311721),(813,3481959),(814,1720443784515035223),(816,66524480405536),(817,77380439942792452984569952),(818,131406002446470),(819,1153060609405583580),(820,37480832933642907590926356),(823,9335137996365948010660),(824,3481969),(825,1121523316177961144),(828,3800484171886341963784),(829,68915560935102388437680265),(830,229254952820777),(831,8560329705973257527462),(832,8560329705973257527465),(835,563017031751532604),(836,71335183677961896854233301),(840,70126220793698691430146184),(841,77380587633869427754893521),(843,1697883450549518372),(844,633901773527669425848832401556),(846,1139543212782297220),(849,27985092661),(850,105015844151461),(881,139103120875733),(882,972895731307806868),(884,1032519373351505834276999733268),(888,1121523864994226360),(889,1121523865061089449),(934,1139548160517644476),(935,2892057),(936,101167217877125),(937,9076653869361651949718),(938,1013431976714764496),(939,210015110283326),(940,153933775552529),(941,3416421),(942,1013431976446263501),(943,8117414157133011886214),(944,3579091739247999451158),(945,423386195876298772),(946,423386195876298760),(947,207264720265257),(948,3383639),(949,131957302001805),(950,1121517267924459668),(951,72845455256526777146785932),(952,1126004373065261234),(953,3416445),(954,1261061224729329681),(955,1071984270166614182),(956,75264709114053204440154296),(957,1720442135448969278),(958,20737433687),(959,1031445275444158597),(960,1396183508611162134),(961,70126147164368727669645445),(962,9224493560170953719986),(964,15101321420),(965,117107988676740),(966,75264155684703895750516887),(967,77380587570808037050065044),(968,1396149973036736534),(969,162730942472230),(970,3383679),(971,3137917),(972,846776246486589580),(973,3137657),(974,2629753),(975,1130524467246309572),(976,202317723713553),(977,95119098388615),(978,8892267488468502978696),(979,23690199127),(980,9335178527112722571438),(981,39216871107069651019518920144064970920),(982,549490835746947104),(983,3121461),(984,77380144799408473028952209),(985,3416405),(986,3514721),(987,1720443784716410974),(988,8892339564757392293904),(989,8892375605650314944687),(990,210015110414430),(991,3449173),(992,1153058409308528856),(993,1873523836016951304),(994,3579082728199984250900),(995,121510263562405),(996,8120885333),(997,210015110414398),(998,210014908956727),(999,9335174030110769184956),(1000,1139534415213011092),(1001,3137857),(1002,66524614623264),(1003,25569378407),(1004,1616854395545960510),(1005,1112492474403037332),(1006,175925551824928),(1007,7584096350),(1008,76171403451734880096239771),(1009,9187550532977523703905),(1010,153941761662996),(1011,9445854497301537136824),(1012,1040432681274720431),(1013,9445872508951536042172),(1014,544997683829129248),(1015,1153058408301519029),(1016,103366442524819),(1017,117110136283270),(1018,1013430876867567764),(1019,140754468692149),(1020,76473782494107425654292668),(1021,1139529467276443796),(1022,14832804046),(1023,9076843046387410083975),(1024,3416373),(1025,1153060609002676412),(1026,1535760461839237140),(1027,1139543212782469326),(1028,55531041751060),(1029,10402971780),(1030,8781695141206178586793),(1031,1139511873076895892),(1032,7010591510958125162646),(1033,7969961830873688367239),(1034,8117526762517664243845),(1035,3514709),(1036,16980090932),(1037,9335183028513058496708),(1038,633901773564526880251228831892),(1039,66528037290001),(1040,3383655),(1041,950360688727212182),(1042,210013029646387),(1043,1135039063399170237),(1044,77380587521269540660576461),(1045,16980353230),(1046,3022969),(1047,1139548160853287093),(1048,8043753310768959438996),(1049,557139514502138156813596590216),(1050,5192923332063693393648065203052585),(1051,5192923325111779774727307115593860),(1052,27716886631),(1054,72846340961463739788607638),(1055,7932928714643804045462),(1056,1121528813870391480),(1057,68727597662268),(1058,1391681012522254396),(1059,72544293960510362747142292),(1060,270246217769025556),(1061,55),(1062,208915598639164),(1063,208915598770236),(1064,1121523316177813670),(1065,138555311251642),(1066,22012362793),(1067,1153058409375260841),(1069,77380587593332631719485585),(1070,25569362021),(1071,47834460241940),(1072,76472970819332340091977876),(1073,209460992016416),(1074,563000535117430816),(1075,1153060606586691772),(1076,1337602078235050020),(1077,2629929),(1078,1121499673590669445),(1079,9076816018191502762162),(1081,27716755543),(1082,83023128215684),(1083,9076811514592278274246),(1084,9224385468831423414426),(1085,9335174030110769184952),(1086,8818584112558756855958),(1087,68726859505751),(1088,972895730301067411),(1089,3449161),(1090,633900261816965561004399952032),(1091,436900846270414856),(1092,968374535333134468),(1093,76171182117838041390874820),(1094,3481929),(1095,3449129),(1096,1337631218984419376),(1097,128106796458149),(1098,180327491051561),(1099,1261055728110698504),(1100,37783433305411993916112928),(1101,623994323909329235074650570885),(1102,828762948898160788),(1103,60480052453398),(1104,16980336855),(1106,131951059804241),(1107,1139548160517742780),(1108,828761849185075261),(1109,116561924366473),(1110,626464158473250091408106291333),(1111,1153060609002799278),(1112,1040433780786299047),(1113,7748447747163028619411),(1114,18858303510),(1115,9445818456959444689056),(1116,9076694401758298259591),(1117,1139534415213011140),(1118,9076626847213997441172),(1119,12147925126),(1120,105015844151468),(1121,8302034716959037333646),(1122,3514711),(1123,68725987008597),(1124,131957435981998),(1126,14965989384),(1128,74355948497810652302508182),(1129,1139511873076895877),(1130,563000534983172128),(1131,208915598770268),(1132,9335174021313602404500),(1133,9335160511064878760114),(1134,123709689569425),(1136,18858516497),(1138,1153058409979633880),(1139,594280132203997552582643228692),(1140,8855464076159572877366),(1141,4169459615997775708196),(1142,7583465489),(1143,24025899111),(1145,1657386792527913008),(1146,1153058409375523029),(1147,77380144799408473029337248),(1148,4612235516959716245536),(1149,4612235516959112167456),(1150,9445746394416664912032),(1151,14020088513050473963580),(1152,70126220933327874010955926),(1154,14093861973048133664812),(1155,9335174030110970544343),(1157,1139548161390158012),(1159,27716730967),(1160,68727597678654),(1161,846777897163235461),(1162,9335043388884110278804),(1163,1121522215793647785),(1164,9335174030109896794296),(1165,1080990368634101844),(1168,1139547611097129129),(1169,71939646596753318401589398),(1170,68725651447861),(1171,9187518997881305768086),(1172,68725986992181),(1173,228704928473108),(1174,116562259910788),(1175,138555311210669),(1176,75868175800576053846638739),(1177,7584096348),(1178,9076816018191838306482),(1179,633901471333153050184327233708),(1180,18790645777),(1181,1130507972356915350),(1182,3547447),(1183,71335183677961894102401192),(1184,2687017),(1186,180325276000273),(1187,74355727132375417770549383),(1188,8412679160296561352741),(1189,1657386792662081584),(1190,1031425482020004013),(1191,544997683829071904),(1192,1121496924677243028),(1193,1720435537305329726),(1194,8523224525002509566087),(1195,6789217068525546537093),(1196,819754093932625941),(1197,6641584539998488272936),(1198,846777897297813668),(1200,8560118009301034123397),(1201,12685058222),(1203,16643711061),(1204,8191178622027588354193),(1205,1139547611097522392),(1206,1153045214564942032),(1207,1153060608667254963),(1209,13826097307),(1210,2924873),(1211,8449437547608159715461),(1212,1139510223473770644),(1213,2629913),(1214,5132024103121443089840328007811204),(1215,1067474069577007252),(1216,92914571714612),(1217,9076874545743393079471),(1218,792713258540826760),(1219,9076626847213997645974),(1220,76473819184913246393303190),(1221,8523251547150365376687),(1222,8523251547150365401238),(1224,131951059410985),(1225,9076816013242291151026),(1226,972894631594926228),(1227,1080961229026295973),(1228,6494006103054195196039),(1229,9445746396616224137249),(1230,9076870068535266418886),(1231,851249056633888804),(1232,77380587633865579531305157),(1233,125355601207437),(1234,63777626210742464689619076),(1237,9076870067985174806567),(1238,117661570228361),(1239,7047444454062500708488),(1240,846777897163571333),(1241,614087176374680818892150145172),(1242,10920927384338698674184),(1243,229255422976036),(1244,1080994217999302821),(1245,1153058408234655928),(1246,633901773859710819173389476008),(1247,8191322751510926254246),(1249,9261373529272213880982),(1250,72845455265533976401526924),(1252,3023129),(1253,9445818463007429484711),(1254,14429888659),(1255,229254349103124),(1256,3579091739247865233428),(1257,846776247694557221),(1258,1720443784716410942),(1259,1026918033095172228),(1260,8560329707621518287023),(1261,162730942472228),(1262,1139529467276443829),(1263,14967038156),(1264,66521930039304),(1265,9335178533710396661980),(1266,116561924366485),(1267,1711436585461653564),(1268,138553766912113),(1269,68916889244808477129744544),(1270,53332152868912),(1271,118209782145156),(1272,210014908588079),(1273,9150431836806961201300),(1274,991273),(1275,9445746397715535364256),(1276,9187491977934352736390),(1277,9335169511114757439652),(1278,25636356155),(1280,990910129817288852),(1281,67103352950426848959185046),(1282,175930249535520),(1284,22012502033),(1286,153941761663008),(1287,9335174032859749687509),(1288,991240),(1289,74357461157846294518218887),(1290,139100570427539),(1291,9076766462650871070886),(1292,224854221955118),(1293,508967237542461488),(1294,8892262985418631422092),(1295,1139515171947372722),(1297,616568497025452864129841119367),(1298,2287612460464636952584),(1299,1932166842198753312),(1301,616566683931880379303698219143),(1302,1112492474403037348),(1303,7674638264415596716172),(1304,62129789599785),(1306,55531041890345),(1307,7674638256168252850309),(1308,8412688192243149996164),(1309,8892267488468502978700),(1310,1085481319381696648),(1311,4612194981814290841648),(1312,959367887847833774),(1313,237502900961340),(1315,1026920227353051177),(1316,6493974569610130817159),(1317,4612122919274463854624),(1318,131957436063918),(1319,959370086871089316),(1320,126457663250575),(1321,569519521424225365397653946518),(1322,130307430326404),(1325,1387177408666705956),(1326,1711436586065690677),(1327,981902380739747991),(1328,193520556818449),(1329,9335174032859279851704),(1330,9445872513900143747292),(1331,4612231016112022233150),(1332,62129319952471),(1333,1013427028241186964),(1334,7010591510958125006983),(1335,131404995559591),(1336,1441214007326769193),(1337,117661570228375),(1338,8892375604550803300525),(1339,1153058409979633848),(1341,1085497268072390820),(1342,9335174032860353700024),(1343,1121526065091354820),(1344,6457112614906776092808),(1345,100615448576132),(1346,12282159236),(1347,9076770979996407218326),(1348,9187519006128649724039),(1350,1121527164602982497),(1351,1153058409308528824),(1352,62129319977047),(1353,27112497196),(1354,1153058409308151977),(1355,1035925232349929606),(1356,9445872506202488479932),(1357,1031425481885761669),(1358,76473708702630277484445844),(1359,68727597809726),(1360,626472017671790775265550663764),(1361,1333091880732491793),(1362,105011750051950),(1363,115461750888668854173417566),(1364,8120885303),(1365,210022761488509),(1366,8120868917),(1367,8120942679),(1368,9224480049372071608498),(1369,1387141674270367764),(1371,8389599282),(1372,990910679573217413),(1375,8120885269),(1376,210014909087799),(1377,74357498236005667501957255),(1378,1035923583082487951),(1379,1085497268072390852),(1380,6510272567),(1381,77380587552798587014054061),(1383,8120967255),(1384,855785096552456327),(1388,100615448477828),(1389,8121098337),(1390,117107988775046),(1391,1008905279020638229),(1392,1080962874132307989),(1393,77379554490089513927573649),(1394,1031427681043259561),(1395,12819292332),(1396,8707894651363545030829),(1398,2687185),(1399,815249400767217812),(1400,623996742056098352915289866400),(1401,8301967182757513920662),(1402,828762948495548566),(1403,2687113),(1404,9335097462319832473769),(1405,74357830281905344559308966),(1406,1013429776953229457),(1407,8523368657784919343254),(1408,9335137992517053178016),(1409,71637304411861567680061588),(1410,1376377),(1411,76171588009256407979933851),(1412,1153060608197492910),(1413,121510263562372),(1414,8560320698774942154884),(1415,62129185398825),(1416,3023169),(1418,15101305038),(1419,842272648067317908),(1420,623994323909329235074583462020),(1421,1153060607929073880),(1422,1950162546057314324),(1424,74356280539203979342659716),(1425,9187586560124268249257),(1426,233653805105169),(1427,8892344070006422151300),(1428,1040432131183337622),(1429,77380144799410672119685280),(1432,990912325283381388),(1434,37480832969651913400655918),(1435,5192893616968946859784893688610984),(1436,71335183677961894102442152),(1437,139104060399804),(1438,125350030254121),(1439,626473529050466816413817823404),(1440,8191178622027588354190),(1443,9445746396616225063119),(1445,1153060609606852813),(1446,5192923327529889708908190853595304),(1447,18858360919),(1448,9445872500154570547233),(1450,626472017376354639708972285992),(1451,1153060608197533870),(1453,228701640138788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695898 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194c2828b1d081d 0x10e41c28425085e 0xf74243849909c6 0x17941174385823a) (w 0xe1454c829d081f 0x193c08e832d00f6 0x14f41ee852b0a6a 0x2334212432d8752)) (q (w 0xea41ee881d067e 0x105e4c889da870b 0x8e224cc33f168d 0x1ec2dd423987ba) (w 0xea45a88037070a 0x60426744e38daa 0x283a0c0c3dd0d26 0x195446c44e589f6))) (q (q (w 0xe322ddc3a907ba 0x206a1c6c5471342 0xf7454c8571087e 0x16742f182f6887f) (w 0x15c421f84e485ef 0x1b4a21fc3a907ba 0x13962918acf0ece 0x13962728acf0e5d)) (q (w 0x1b820f1c1e305b1 0x139627285e3899a 0x13c20f1c2c703c5 0x1024330833303c2) (w 0xfc42bf84ad021e 0x1a0c34687950f6a 0x299429f84930a46 0x13941f587eb053a)))) (q (q (q (w 0x15fe0fc819e89cb 0x139627289f50da5 0x1c3a2f2c79f0ae1 0x193e087894f09ca) (w 0x23cc24384831699 0x144398851d08a2 0x1a2c338867d0e5e 0xaec37385210d0a)) (q (w 0x139439981ed099a 0x1cc232ac64f0da6 0xfac32a469380a2 0x121c47986928cab) (w 0x87c369873303da 0x193c290868b0ce2 0x13342ba86e709ca 0x139632a864f07d6))) (q (q (w 0x193e1f588470e99 0xfac04582b91365 0xc3418484468cab 0x13323b3c34d0d27) (w 0x2b3c38447878b16 0x1fae08986548f3f 0x1a1440dc67d0e15 0x207636686e10a4e)) (q (w 0x2c023d5cae90f55 0x151c3d5859d022a 0x80c4f185030a0a 0x1e7c1ee881d0926) (w 0x1eae3cf858b099a 0x14743d5859509c9 0x1eae0458a9c89cb 0xe0a40ec09b04e5))))) (q (q (q (q (w 0x2bb407986518ca2 0x1a3430883dd0b16 0x1e7c29386830ed2 0x1a0c41082529077) (w 0x1c3441d82538a4e 0x193c28289ea9077 0x7bc5514847822a 0x21c6028883a90b3)) (q (w 0x44c08d856b0d79 0x1734028865513f6 0x147436985210d1e 0x1be22b5cacf1076) (w 0x16ae43885ab1552 0x90a2b5c56b159e 0x15aa32ac5731372 0x2ca23c3c8710f0e))) (q (q (w 0x57c40e48a3950a 0xae41ee8846903b 0x22c3c388710ad6 0x2c0c2b9456b90e2) (w 0x90a3c3c5070a1a 0x1392423c573088a 0x8fa272cacf0b56 0x11322d5c9f30f0e)) (q (w 0xae4423478785c6 0x232e15c8870908f 0x1474123827f0b56 0x15ac272887107ba) (w 0x1e1e09a87868b57 0x228e36582111145 0x2a1411a8a13000d 0x8440cf85490592)))) (q (q (q (w 0x10c436588a30a32 0x2a0a365c83b0ad6 0x2b9c08b8273027a 0x4fc37f85190422) (w 0xdc0ba817103da 0x1a3c2e686cb082e 0x46c09881350a4e 0x16ac465820313e6)) (q (w 0x139443883dd0a3a 0x21c4045883b0ad6 0x1ddc0e8818a827b 0x1c30d819f0ffe) (w 0x80e28082150426 0x13941ee855f108d 0x21c4095862f0406 0x4f423884e715f2))) (q (q (w 0x22c41d856b0862 0x29a436c413d90e2 0xe0436986d702d6 0x80e54886fe82d7) (w 0x2b2439881450da5 0x85601583948427 0x1ec24383eb0f1d 0x47433485c90872)) (q (w 0xe042a7873d075e 0x2cd421c44e5827a 0x17ec32482d70446 0x19e40a1811d121e) (w 0x18ea0a1c037021e 0x2440a182bf07d6 0x131408e810f0eca 0xdc33c813f0a9e)))))) (q (q (q (q (q (w 0x24ec2b844e787e2 0x3f401e80c902b2 0x7e43d28a371476 0x44c45782cb009a) (w 0x24435f855f87d6 0x221c3b28333066e 0x6c28a84e707e2 0x1314087803709ca)) (q (w 0x18ea272c6cd0e1a 0x4fc3b282bf0122 0x19e41f881430ab2 0x1cec4738515023a) (w 0x43c09e854f0e8e 0x50e1018215006e 0x1ce43a0802b0795 0x50e272816b0286))) (q (q (w 0x28dc41a84dd0ad9 0x1340fc881503be 0x2c4084810b0d7a 0x18ec0488a85116a) (w 0x145408e88af0596 0x19e409f813d0e6a 0x5d20efc03707d6 0x7b40fcc8ef04aa)) (q (w 0xf2e2408aa104ab 0x47428a803703be 0x1cbc36987350df2 0x4f410d81430e62) (w 0x208c3fd41438426 0x1ec3b2813f0122 0xdc2e783f10cf2 0x1b6c1d787010502)))) (q (q (q (w 0x153c26285870e7a 0x77e09e810f0702 0x5ac10ac2150e1d 0x77e0a1821303be) (w 0x43c3a0802b0295 0x1d0c39c86d70b0e 0x50c109813d03be 0x161c28a83ca8057)) (q (w 0x1cd437c811d006e 0xac398872f0da6 0x84c09e821b0286 0x2442af86b28057) (w 0x221c3b28333066e 0x4f4377858707e2 0x50e3648037021e 0x43c0a182270dd9))) (q (q (w 0xac37586e70dbe 0xd43e1402b8426 0x1b1408e867d03d6 0x14ac29a40358e7a) (w 0x1b520a1c3a90a7a 0x162c09e86db065a 0x2cc4cd83828297 0x19f403d85af0c4a)) (q (w 0xf741d484e3070a 0x17620efc0370b16 0x114c45781e1095a 0x171432b813f02ea) (w 0x47433e8679006a 0x5140ef873d0e02 0x4f42c5814b006e 0x14f201ac02b07ba))))) (q (q (q (q (w 0x101436d8b550a56 0x47412a414b87ba 0xdc09e873d0e8e 0x4f410d814b0286) (w 0xdc0fc414387ba 0x1b6c3a381ed023a 0x12040a185890e7a 0xd6015813d006a)) (q (w 0x14ac507832d0901 0x1d0c39c85890a7a 0xac1ee813d006a 0x1da41a28650806b) (w 0x2cc24c85ad060e 0xdc5a8838500f6 0x14ac50784810c72 0x1b242c483a90a7a))) (q (q (w 0xac1ee80350dde 0xd6266802b827a 0x221c19b87eb0d89 0xfc40a1c10f006e) (w 0xac2c387350db6 0xd20a5c13d006a 0x9120efc14b0b2a 0x51410181f984ee)) (q (w 0x80c0fc86f88407 0x52c0ef816b028a 0x844454414b8056 0x1bf40c4807b04ee) (w 0x7b44f6810f0b06 0x161c3a083f1066a 0x1d0c39886d7006a 0xae015813d0296)))) (q (q (q (w 0xac01a85890e21 0x1334028802b827a 0xac10f8050806b 0x4f40a186da8297) (w 0x1cd40a586ef07e2 0x161c01a4143827a 0xc4c32a414b8286 0xdfc282850d0e9a)) (q (w 0x91415c853113ba 0x1440b5c3eb0116 0x50c01a814b0056 0x29c11c8050806b) (w 0xac2c483a90a7a 0x5f43c940a7806a 0x16cc2da85a10c06 0x29c3d5414383da))) (q (q (w 0xae0158051006a 0x25da01ac27b04d1 0xe8c1cb40a7811a 0x1f4c2c0414b86aa) (w 0x6264c184f082fb 0x14ca0efc4b71339 0xff41e041f98b0e 0xff419184268407)) (q (w 0xe4c45c82f08427 0x118c233826f096e 0x13ec2808770844f 0x95658884d48473) (w 0xbf2140c3d10c81 0x221217ec68d0c22 0xf4428e81151142 0x6dc49f43238dc6))))))) (q (q (q (q (q (q (w 0xfec21541b78892 0x10c4458846a865b 0x38e1fc80e2870b 0x2c6a140c3f50501) (w 0x13ec4e143c187f6 0x84454282728797 0x12662ca857487a3 0x169435386590d51)) (q (w 0x133624487b7095e 0x138e2ce83db06ed 0x1e2272c08b0fe9 0x1e61ae82190132) (w 0x1ec2273c10f0fa9 0x163447244f1822e 0x1bdc10d86f48a57 0x156619c89448a67))) (q (q (w 0x112a191c3f70645 0x76c491455f88de 0x15ae0cc815b0bf2 0x168a2c1c1ed147d) (w 0x1ec45e45a58216 0x16ae05880b30122 0x55e13c847702ad 0x16ce4b081fd15cd)) (q (w 0x130e18083090985 0x64a0a4c4790291 0x124c53d419388de 0x173e1a3875c8b93) (w 0x213a2ecc3df06ed 0x180e28f86850ee6 0xbca30dc49f0899 0x74c16c431d863a)))) (q (q (q (w 0x74e08781ed112a 0x64a317c2bf0329 0x34418f41938a22 0x34441b42f785ee) (w 0xf7434c8181085e 0x18ee18084c08c73 0xf3e1fa83cf0851 0x19060f8810b05b5)) (q (w 0x13922e0c10b0b81 0x293457844e587be 0x18e61d186388ca3 0x130232ac09f12d1) (w 0x75e233846103ae 0x176232bc3a506f5 0x13dc34345d98752 0xfd41c545d78bae))) (q (q (w 0x143c1df83068717 0x209a32cc43105d2 0x1e1c4f9844b08da 0x10c40a082e3026a) (w 0x14141ab87f88283 0x8ec11b81a106fa 0x19a610d80510e3e 0x19e62a183590531)) (q (w 0xe1425e859d0cd1 0x14642a48547033e 0x15bc1ee85948cd3 0x119c23684410ae6) (w 0x19a411a800702be 0x8dc09881350862 0x9fe095827f0a32 0xdea1e8cae707a1))))) (q (q (q (q (w 0x168a1bdc9951126 0x16ec34c45a38222 0x6430e45bb8752 0x19a624a84468c3b) (w 0xffc090467d88f2 0x12ae15384aa8d33 0x16619b80590b45 0xd5400c80150cad)) (q (w 0x118419583968b47 0xcac1cc45178a2e 0x3b40354657864e 0xf6c59540ed80ca) (w 0x6b40d3866087b7 0x36414680e08d53 0x4c00b80e0851b 0x15cc281844d05ca))) (q (q (w 0x4861fa81208d67 0xcfe19f858d0849 0x292a2afc4310abd 0xb1451f46c987e2) (w 0x165e42e85968d97 0x28ea36bc343060d 0x158c49c46df8692 0x23244914337866e)) (q (w 0x18e22b1c3930ad6 0xf022b5c58909de 0x1b8e1d386398b12 0x10ba373c3fb0851) (w 0xfd446e46eb8232 0x13621fac429085e 0xf0c0d2460d8c1a 0x1bb62cf842a834b)))) (q (q (q (w 0x166e28d809f0b35 0x204a377c32914a1 0xf144e8474d85de 0x1de03b82988ebb) (w 0xc1a3b2c2990fc1 0xfa41bb44e389c6 0x27c28d83a08ee3 0x15cc26d85708f1f)) (q (w 0x143413283a08f4b 0x1e063c08ac08f57 0x41232ac1130ca9 0xbbc57f47b1813a) (w 0x86404c826e8f87 0x2243c547d58a36 0x61c43a85448fc3 0x1fd616e89de8fd7))) (q (q (w 0x1d623fcc3d71661 0x18445044759821a 0x280240ac5270d1a 0x1fac3b6482385c6) (w 0x1fae1aa83a51572 0x1302149c2931181 0xc54172483583b6 0x6c446048378026)) (q (w 0x6344a841b18516 0x4a40aa827508ee 0x5cc25689aa831b 0xbe241dc1ed00ea) (w 0x116450b4847813e 0x116604f839b0a1a 0x2176389813d0e09 0x22ca1afc35f10dd)))))) (q (q (q (q (q (w 0x21be108823f04c2 0x16e4438c1db04e5 0x19fa43ac51902b6 0xd7400284310cca) (w 0xa2c12d823e8ccb 0x8dc586428b8422 0xc218829b131a 0x1cc1ae83590a0a)) (q (w 0xa2c332846280e7 0x10c428c807100e6 0x1ce04c82f080e3 0x19fc2318273064e) (w 0x1c42878295000a 0xa2e28c84310422 0x1b44c6823b0bd9 0xa54145886f010a))) (q (q (w 0x1c42878299051e 0x1c610884310a32 0x11240dd80810485 0x10c40ad819f0262) (w 0x20d2145c0710422 0x67c11d8449092e 0x1b443a827304de 0x19fc19380710422)) (q (w 0x1464218828b08c6 0x11240dd82428537 0x1cc43a41bb8262 0xc9c14d81bb033e) (w 0x1c4145867f08c6 0x8442188519000a 0x4d42f6897680e3 0x67c1b0899280e7)))) (q (q (q (w 0x17b424b83050486 0x409a844905e2 0x1e9458584468517 0x130415c8493167e) (w 0x118c01482ed10ea 0x84428c815f0cfe 0x1c400384310c2a 0x4d42f689788537)) (q (w 0xa6e10884310536 0x1e5432e87c90e2d 0x14b2176c5230d06 0x1c7c39a83f1021e) (w 0x1cda176c70705da 0xa6c3a5872d159e 0xac40cf42ed85da 0xb840dd82430952))) (q (q (w 0xa2c22584490bda 0x16e40af8007026a 0x10c428c846308c2 0x6ea145c0710422) (w 0x84421881310bda 0x136c26e84248377 0xecc18182e5088e 0xa542878361076e)) (q (w 0x9dc13983ad05da 0x19fc45c80291192 0x844218851902be 0x1c14584ad00e2) (w 0xc9e0dd819f00e2 0xc1c1db83b30849 0x12dc26d84dd0a1e 0xbb41d684a9051e))))) (q (q (q (q (w 0x17b413b82e10486 0x4d4039844b0892 0x10c428c819f064e 0xa6c14584ad0422) (w 0x29cc33f40738376 0x1cc0ad84bd10ea 0x1ce14582110862 0xd5c2ce8669060d)) (q (w 0xa413982950a1e 0x67c108845f05e2 0x1cc21887bb14ea 0x1a3a145c4b70a32) (w 0x1a14dc52106a6 0xc9e0af82ed826a 0xc9c1a9c49d000d 0xa2c233832782be))) (q (q (w 0x1464039843100e2 0x1c09a83528517 0x10c4193846286a7 0xc9e28c807300e2) (w 0x19fc01488751191 0x844218835302be 0xa2c193807300e2 0x1c41a94073864e)) (q (w 0xbbc561428b8862 0x12dc25443278a32 0x90c22483070562 0x1c00b833b05c2) (w 0xbb422543538862 0x6ec0cf893506a6 0x1464233846102b6 0xc9c14580710422)))) (q (q (q (w 0x12a2176c43100e6 0x143c0ad8afb0ace 0xc1c49a835b033e 0x11242f682e10486) (w 0x6ec00381350896 0xa2c03882110a32 0xbb41748431064e 0x8ec03c407180e6)) (q (w 0x11c44fa86d880e7 0x1c4236846f0e8e 0x8ee1ad88da8377 0x4d418382e10c35) (w 0x42414e87988517 0x184c30282d905aa 0x1b6c0f6803705f6 0x2b9a16ac837160a))) (q (q (w 0xb5422682ed8262 0xc1c118849f057e 0x8ec14580070132 0x11bc10884310a32) (w 0xbbc038845b08e2 0x153216ac1bb05d2 0x204459850f0176 0x10c428c809906ba)) (q (w 0x2b9c50b40bb8422 0x4d40438243056a 0x84428c80bb000e 0xc0c177807108b6) (w 0x209c22640bb85aa 0x25dc4d8801706a7 0x14643ea8b21026a 0x116c23682110862)))))))) (q (q (q (q (q (q (q (w 0xad4573435980e2 0x46419a86d2876f 0xbec148803705ea 0xa46293868d0c22) (w 0x1b6c01b816d0bed 0x24406c81090522 0xed414e83b704e6 0x5c2878243077e)) (q (w 0xc1c226835b106e 0x8442188519026a 0x1c422d847108de 0x5e05d81bb05d2) (w 0xd7432c80730899 0x146400b800705ca 0xd6417782110862 0x90a00bc2d50176))) (q (q (w 0x11044138073917e 0x11b410880bb002e 0x5e16a82ef00e2 0x2ee14a880f0a99) (w 0x143c05d806d0aa9 0x9bc178830514be 0x844218833d1172 0x5c28c807108b6)) (q (w 0xa3c15c854c80db 0x1c09a80870486 0x2ee01482f1060a 0x5b611b82b906a5) (w 0x1b4434785cd13b5 0x90a0ddc7c90a4e 0x25405d429182da 0xbc41828a5f0a1e)))) (q (q (q (w 0x146410884310052 0x20414840bb802e 0x14178830105ca 0x45403040058006) (w 0x6cc0de87350d8a 0x1b6c1e881d311da 0x1c422d847108de 0xfdc46141d38a32)) (q (w 0x6f403242918172 0x215457383330366 0x23b434686bb0c22 0x74c3e486d10a3e) (w 0x1ec05d8273057e 0x21c00380250042 0x5c382806d000a 0x844238851908b6))) (q (q (w 0x6f6038846d0862 0x74e36889f50e55 0xa540e9821b0a99 0xb9418183610a1e) (w 0x9cc04381bd089a 0x1c1403680050176 0x11c428c845b002e 0x844038846d08de)) (q (w 0xedc12140058862 0x116c05d8273000a 0xbb4108851900e2 0x116c10880bb04e6) (w 0x1d1a002c51900e2 0x1438e87290f92 0x1c4237846d002e 0x9cc0148ad8800b))))) (q (q (q (q (w 0x84409a813115ce 0x1c171816c802f 0xa41788301012a 0x10c4165826b04e6) (w 0x116c28c80050422 0x1b64b1807108da 0x116c1088017149d 0x1b4002851900e2)) (q (w 0x110c53583ae802f 0x2ca036c24306f6 0xc5c18340bb8286 0x50e4118787076a) (w 0x196416e83e906f9 0x50c00380990a86 0xba41aa87f30a1e 0x1464002801705de))) (q (q (w 0x1532002c2110862 0xd5416e837d07ce 0xfac24c4017877e 0xe142a682bb0942) (w 0xe8c00b83070656 0x19e444083a1077e 0x11bc23680990a86 0xd54287800500e2)) (q (w 0x5e28c84310422 0x90c2b28317104d 0x50e41181350f0e 0x11ac118832b1069) (w 0x1464050815f0742 0x50e046814282db 0x50c0038085002d 0x14641aa850f02da)))) (q (q (q (w 0x1c423682110862 0xadc1214017800a 0x56c43841438262 0x84428c819f070a) (w 0x50c2a6416d800a 0x150c33c83bf02da 0x146411a80850422 0x1302042c0950862)) (q (w 0x90a0dec54d060a 0x74e1088131056a 0x153418181411505 0x844287808502da) (w 0x1c423785190862 0xa54147806c852b 0x143c00b807108de 0x74c28c84310422))) (q (q (w 0xc1c1f3837c80db 0xe140cf84bd0b3a 0x1b42a385490286 0x10c4108850f000a) (w 0x57c1e8406d8a32 0x4544fb41d3800e 0xc341bf83af01d6 0x163c41384cb07d2)) (q (w 0xa542748306852b 0xd5c2ce8237089a 0xa561f38572846f 0x8dc12181351505) (w 0x5b40cf8983097a 0x8442188519070a 0x14038846d08de 0x1b60368085002e)))))) (q (q (q (q (q (w 0x207211bc11b15dd 0x4d458b42d58a32 0x21410882d5000e 0x6760ce84c085db) (w 0xbb2177c1310aed 0xb74177806d15ce 0x26c0b642ed8862 0x1c0af846b033a)) (q (w 0x11b428c82ed011a 0xc04042800500e2 0x67621882dd05de 0x1b1c39b811913ed) (w 0x163c396881f12a6 0x1a0c3ca8a9f0e92 0x4f438342ed8a4e 0xae452742ed85da))) (q (q (w 0x14108824504fe 0x1c423780170e56 0x4244fb873484ff 0x1abc30282d90446) (w 0x163c3a585410b02 0x1b6c3a381ed04fe 0x20d4195832105da 0x12b42368471057e)) (q (w 0x10c428c815f08d6 0x1c42378017000a 0x1b200bc21105aa 0x50412184a10562) (w 0x1c04681350f0e 0x844218819d002e 0x5e042807108de 0x84404f89550aa9)))) (q (q (q (w 0x216050895480db 0x1b44bb8141800e 0x12b4552406d8422 0x14642358231033b) (w 0x1ca400282110862 0x11b400b871d0f92 0x8dc0b8422380e2 0xdc108813f02b6)) (q (w 0x285c12e822282e3 0x1ca4108851902e2 0x149434785cd0f92 0x11c436c80170e3a) (w 0x19420b8c07108da 0x57c1b3846b0786 0xfec5948087000e 0x2cc084810f0e66))) (q (q (w 0xdc0b8807b013e 0x844218851900da 0x1ca43a4800508de 0x1ecc34785b70f92) (w 0x11c436c85250d0a 0x1c423680170e3a 0x204583807880db 0xd7428783a10772)) (q (w 0x1f24394806d0132 0x84421885190e3a 0x5c002807108da 0xd743b2807880db) (w 0x9cc0ed896280f3 0x46c09f824308d6 0x146403c81bb0f26 0x1a3c2e681ed0422))))) (q (q (q (q (w 0x11c421880950a3e 0x5c6036800500e2 0x46c00380a10375 0x6ee108824112ee) (w 0x27c35d82b5039d 0x20dc00785f70212 0x4d4121844d053a 0xccc24382d5000e)) (q (w 0x11ac256807509a2 0x14640dd826104ba 0x5c00282110862 0x156430281ed0f92) (w 0x19c434686110d1e 0x1b4236851f0d16 0x6ee0b8807108e2 0x73e235883504e5))) (q (q (w 0x1c017813f005a 0x46c09a817502de 0x11b410884310a32 0x5b2016c00500e2) (w 0x90c0bac2af056a 0x5c40dd802d0447 0x84428f868f0b9a 0x17da016c06d03da)) (q (w 0x146403c4171853a 0x9ca03cc2110862 0x1c0af846b1556 0x14640ba8243026a) (w 0x1b7400282110862 0x1f2423886d100f2 0x1a0c3ca809f00e2 0x1f2401686d10a3e)))) (q (q (q (w 0x28da016c07108e2 0x258c00381d103ba 0xccc23582430136 0x42435c813f0236) (w 0x15643c989db1076 0x173430886710162 0x1a3c346868b0b6e 0x10c428c80370a3e)) (q (w 0x1b3c0f680050422 0x2440388471002e 0x46c1114079812a 0x147c34785cd13b6) (w 0xb436781ed00f2 0x11c403680170422 0x674139402d80e2 0x1b7445f815f08d6))) (q (q (w 0x844218851913ea 0xb40388471000a 0x1f2404f86d080db 0x16dc3f240798d9e) (w 0x2782058c5270d1e 0x1b40488079006e 0x1c4238802d00f6 0x4c40e9402d802e)) (q (w 0x1c42036c519026a 0xb6038846f005a 0x130425083010d65 0x43c39a83d107ca) (w 0x9cc0ed82b90212 0xdc05d40798422 0x57c03c846a8177 0x273404388bf00da))))))) (q (q (q (q (q (q (w 0x10c428c807b0176 0x11c436d80050422 0x86c395846d0e8e 0x5c237871f005a) (w 0xd74036407980e2 0xac42a482430a1e 0x146403c814302da 0x86c39582110862)) (q (w 0x11bc01680170e3e 0x86c395809f00e2 0x5c038846f0e3e 0xae4039406d805a) (w 0x284039c007026a 0x274a03cc02d0422 0x1ca40f689db0572 0x1c140bac07b0436))) (q (q (w 0x1a3c2e682110162 0x86c36840b18a4e 0x2c6058819d8d9e 0x1c4238846d00f2) (w 0x1e6036802d002e 0x11b403c80990161 0xb400b807108e2 0x18d4235407980da)) (q (w 0xccc09f8b2907ca 0x43c3c9883b0e46 0x2ec0f680370212 0x1c1410d81750e52) (w 0x17341088519075a 0x149c34586710d1e 0x219c17740b1833a 0xfe40b68307056e)))) (q (q (q (w 0xe841d885490826 0x8ec1ae88810a1e 0x5c03680790162 0x11b42378471000a) (w 0x10c4108802d00e2 0x57c0e740bb8a32 0x2c411d828b000e 0x1400b806d00f2)) (q (w 0x1c4236846f08e2 0x14642188211005a 0x3cc1cc416d8176 0x1e4058816d07f2) (w 0x11b42378017005a 0x1c423880050862 0x57c03940f380da 0x3cc1d8865708d6))) (q (q (w 0x1b403c80b102da 0x11bc2388005002e 0x844016807108da 0x1605d85190862) (w 0x1caa00bc59d088d 0x1dc2016c71f0436 0xc5453f406d8a1a 0x1f1c2e440718632)) (q (w 0x1ef2039c493158e 0xda203cc7570392 0x2dc08140b1900a 0x3ce1fd859a8177) (w 0x10fa0b6c117032d 0x11b40ef41758b12 0x6ee1ad838a832f 0x285a0e4c5890b75))))) (q (q (q (q (w 0xf541c641cf8a36 0x74e174851683a3 0x25a20efc4fb167d 0x10c40c942238226) (w 0x8de18984c28327 0x1d7a018c1eb0061 0x43419b427f8226 0x89e28c8226821b)) (q (w 0x38202cc11100b1 0x44620a828d036a 0x6d61e983f712d9 0xa2e1f282b901c1) (w 0xfca157c58b1531 0x11e40ae40838106 0x1c0c16786fa8563 0xbbe1a589c485db))) (q (q (w 0x38e0718afd085d 0xbd608c83e507e9 0x41419881db097d 0xa2a181c09d05d6) (w 0x273400388bf0082 0x83403f430d8232 0x1fe28284fb0602 0x67a106c29d1005)) (q (w 0xc56285821708f6 0x196c49e86ab0f01 0x1f7218cc2c50cbe 0x21520f8c10b03e2) (w 0x25d44a043378c1a 0x26c4aa433d861e 0x75a1acc00706a7 0x9d44ab436785e2)))) (q (q (q (w 0x2e443c437b8422 0x89e0aa8226870b 0x14ea1c5ca910e89 0x84441f438d84ee) (w 0x1e61f88078876b 0xbee01b888305f5 0x23f21dbc1ff0afd 0x218c24743b9822a)) (q (w 0x1e21e8c2a903ce 0x1f0203cc1e30fa6 0x12b451843d58b26 0x1a1f3c335151a) (w 0x10c3b743f392c2 0x966257825887eb 0x28ea1e7c3a3079d 0x13408981030192))) (q (q (w 0x11062c58828887f 0x1b82221c3d708b9 0x6b401f444d9252 0x6b63e18006807f) (w 0x1d7222dc4df1671 0x12b449b445d87e2 0xe161fb838488bf 0x11ae09e821b0e39)) (q (w 0x11b600f801d04d1 0xaac42781ab045d 0x112416e84a88357 0xaae23784310abe) (w 0x11c652e87af045d 0x11a2155c1370555 0x64593407380e6 0x95612a82da88f7)))))) (q (q (q (q (q (w 0x1ca247c1130221 0x17540a8407383f2 0xc54113415183c6 0x10c423787bb04f2) (w 0x57c2fa8a8883f3 0x12ac19d82bf044f 0x1437082070432 0x144451143158236)) (q (w 0xafc0be81948933 0x1264003809504da 0x112400c8541062a 0x144426d8531088e) (w 0x11bc21887e3095a 0x5f600286e1021e 0xdd41b789310469 0xc2404a82e5060e))) (q (q (w 0x112427a80190676 0x7e422d84b70a22 0x11bc21887e3000a 0xd7e1af8306862b) (w 0xb8c18389350755 0x12540cf835f000e 0x10142888315092e 0x10c43f184b70f76)) (q (w 0x6dc06f431588de 0xefc47c84870776 0xdbc2ce8ab10a7e 0xeac15f837506e2) (w 0xc9c544802904e6 0x1014288831502be 0x1f8c0fc82a7096e 0x1b84087846f0862)))) (q (q (q (w 0x1c5218ac17d000a 0x1a541ab87950cba 0x24d42a58a5d0a1e 0x125c183819f0a82) (w 0xc5453f867d090e 0x12dc3dd84ad0a22 0x24a423784310fc6 0x261218ac0050dc2)) (q (w 0xc241a787ff004a 0x112427a81b70676 0x67c4288497088e 0xc5410c821704ae) (w 0x1014288817d151e 0x7e422d84b70f76 0x1423784310fc6 0x1ec2f040258e26))) (q (q (w 0xd5c01b83d706f2 0x46c38a86d1002e 0xe6a00bc10f0892 0x8641ae878510a6) (w 0x5c19389ef0676 0x640cd892910fe 0x136c2238449127e 0xa9c01289170f82)) (q (w 0x1b8428884b70e26 0x10c43f184ad000a 0x7b412a401788de 0xb8c367871d066a) (w 0x5f61f386d0804b 0x226c171831714fd 0x1c23784310f06 0xc262188511046a))))) (q (q (q (q (w 0xc5600b840507a9 0x8d218bc78d124d 0x6642188511037a 0xd5e00282ab0336) (w 0x6641ab8a2b000d 0x1418b83ab0556 0x11bc21887e3080a 0x24fa155c315002e)) (q (w 0x18ec58c43578952 0x27bc003821910ea 0x1f8c15583a5064e 0xc5400b846f0862) (w 0x1d24494871c8557 0x43c2a088fa86bf 0xf561f386dc877f 0x1941af8289077e))) (q (q (w 0xe94260828703ba 0x1d9c03883150fc6 0x10c423784050602 0x3453f8487002e) (w 0xaac170855f025a 0xc041b380050dc2 0x5c23784310a22 0x1f8a038c2ab0002)) (q (w 0x4b623784310c6e 0x19218ac3210699 0x10c43f18315025a 0x92096c40508de) (w 0x43c1ea82a71252 0x226c3f184ad06be 0x3c0ab8449090e 0x10c4038888b0676)))) (q (q (q (w 0x4001801708de 0x5e00286e10556 0x245c2798563062d 0x11bc218827902aa) (w 0x1c65378562804b 0x1804338833509a9 0x17e408782bf05b2 0x1e14096838f0512)) (q (w 0x121c2b0820502af 0x3c00984490c7e 0x2a3c3f184ad0676 0x101433983ab064e) (w 0x94002897d0006 0xaae218846f002e 0x1054006899702ad 0x157c24384a10ac2))) (q (q (w 0x25f43d582ab14fe 0x75c0ad83010656 0x2a3c1d5807108ce 0x12b420285110ce6) (w 0x5c23784310fc6 0x15c2038c005004a 0x1ed412a829d0816 0xcd408784d50cea)) (q (w 0x265c096c12d0512 0x157c2438415001a 0x25f43f184ad14fe 0x11bc00b8025000a) (w 0x81409641578862 0x4c224863f090e 0xd740ab833b001e 0xe844be85310a0a))))))))) (q (q (q (q (q (q (q (q (w 0x98418086570656 0x144423381d702b6 0x9400b87e3095a 0x10c41938071000a) (w 0x2284183401388de 0x23240cc893f093e 0x10c43f1801305d2 0x14012801708de)) (q (w 0x4c1f3819c8027 0x195a009c017004a 0x4c387407184c2 0x940be40138036) (w 0x8d43c18006825b 0x66449f85610ad2 0xc9c1aa81d30982 0x1401283a511ea))) (q (q (w 0x55e288843108de 0x5c028812d0e51 0x1f8c0098157000a 0x6c00b846f0862) (w 0x161c49080728027 0x4e00d80170026 0x1449083c90f9d 0x8641ae8784802f)) (q (w 0x11bc21883270676 0x4b60fc891680e7 0xd9a0abc2610739 0x6e409b83010002) (w 0x144453f855f1116 0x1a6a0bec46f0862 0x21a20e9ca5d05f6 0x7b40e989db09ee)))) (q (q (q (w 0x11c20e9c6e1054e 0x2b8415381f98a82 0x7e2102c6e10e3a 0x1c4a0fcc2a700fa) (w 0x168c389820503a6 0x157c08d81b9026e 0x74e0028a7f090e 0x1c4c0e981f90d9d)) (q (w 0x168c08d84870dc2 0x1453f81b9026e 0xe9c14041d38abe 0x23b435e41f98b12) (w 0x1d9c03e8065040b 0x7740fc87330e2e 0xe7c0cf89d90b72 0x127c183854706b6))) (q (q (w 0x168c20a86e10862 0x29fc0dc8137001a 0xba4237855f000a 0x1f401841d383a6) (w 0xe9c36987170d7a 0xc403886728063 0x75c526832f00ca 0x119c230815b132e)) (q (w 0x4dc2d1800d03a6 0x157c08d84150372 0x1b84218851114fe 0x164a018c46f000a) (w 0xc1a032c23b0242 0x3b4102407185c2 0x1624399871700fa 0x2ce449f819b0a9a))))) (q (q (q (q (w 0x83c1ae83130a1e 0x1c172803d125a 0x1942ce883700e2 0xc9c3e0867304ae) (w 0x27c01880050dc2 0x144423082e908c6 0x183a01ec43108de 0x1b4c39981ed006e)) (q (w 0x118c09f803d074e 0xf623784310a22 0xf2a032c3a70e11 0x24fc03981991192) (w 0x1423784310892 0x1ce34c830680e3 0x19432b80710626 0x1444018809f007a))) (q (q (w 0x2c62018c01b0026 0xc2428783610006 0x2a2412b8305007b 0x23240c984c1037a) (w 0x16241ab81990336 0x11bc33984310a22 0x164a038c7c1000a 0x1c2076c72300a2)) (q (w 0xc2458c40718626 0x13040de8a890602 0x640cc819b1192 0x16240388449127e) (w 0x11bc3e0843101da 0x13dc52e4071800a 0x1a7c224822b090e 0x188440b811b0bd2)))) (q (q (q (w 0xa9c03e83690162 0x64e002817c8163 0x74e02885890e45 0xd5c0cd854d0079) (w 0x95c1788301060a 0x1c4231846102be 0x1f0433981d30326 0x1423784310a22)) (q (w 0x2a3c2118104807b 0x1c612b826504c6 0x66c1b0854d0a1e 0xc9417283570006) (w 0x5f418083050652 0x118400283a913f2 0x1444237846302be 0x24bc3c241938862))) (q (q (w 0xc04182836f06ae 0x10c4288805d02fa 0x198c12b83ab08de 0x10d422881930b26) (w 0x57c2308005007a 0x10c4288846f08c6 0xd84038878480bb 0x2c640cd8003037a)) (q (w 0xc14195832f06ae 0x119c0eb815b0602 0x1423784310a22 0xc4c1ab40718752) (w 0x1c44648199127e 0x14237843102fa 0xd5c189817c80e3 0x10c44648199127e)))))) (q (q (q (q (q (w 0xdbc287417d88de 0x66c05881bd0e2e 0x95c180888b06ae 0x5f423381d702b6) (w 0x17403885930cc6 0x10c421a851108a2 0x1b84389803d08de 0x6c0098031000a)) (q (w 0x1c5412486d080bb 0x17402887230752 0x143708031007a 0x5a018c01b0026) (w 0x124c4b584690d12 0x5e23784310b0e 0x2cdc25b848f069d 0x10c459c84ed0892))) (q (q (w 0xa640af805e807b 0x1eec0cf883d042e 0x1c072822680bb 0x14c41c8811101be) (w 0x11241dd81b7007a 0xb8c542805d092e 0xb741ba837106de 0x11bc00b84310a22)) (q (w 0x1ff201ec3a9000a 0x1af4089828d147a 0x297435086050b4a 0x125c20a8015001a) (w 0x29fc2af8149090e 0x1b4c1538541007a 0x10c400286e10752 0x8ba01ec0170e26)))) (q (q (q (w 0x297435085e915be 0x1b8438b82a70a82 0xc1c194819680bb 0x106c20683d30176) (w 0x17c08a828c80bf 0x540cf805d15ce 0x121c24b811b082a 0x29fc2af81490cfa)) (q (w 0x11bc3dd80050a22 0xf400b87130862 0x112423d8b36802b 0x454002828c80bb) (w 0x12544f28837002e 0x142c6805d092e 0x1e1202fc43108de 0x35a038c54b0766))) (q (q (w 0x1c41b0839f051e 0xc03b805f0836 0x67c4f282e5042e 0x20dc02e8497092a) (w 0x1428883a70b1a 0xe218846f0f76 0x10c438b846f0161 0x1c4c00a803d0006)) (q (w 0xe00286e1002e 0xc4001852b0e11 0x92001c0130036 0xe00d8003025a) (w 0x142c3408393062d 0x9e4288826b04d2 0x4e23b86f302aa 0x20d41958155137d))))) (q (q (q (q (w 0x9e400981db1192 0x14450d8728802b 0x129a00bc59301da 0x191411e8373035e) (w 0x7841d58593002e 0x1c00580da802f 0x26c04a80f10d22 0x6c413c850b05f2)) (q (w 0x1bcc20c84230026 0x6c400b847710ae 0xafc379885704f2 0x140c41a8301095a) (w 0x76c46486810a16 0x5423b80030026 0x63c00e8ad8802b 0xbe40aa801512c2))) (q (q (w 0x76c46486810a16 0x5613c84770026 0x2c84005800901ad 0x25407880e90d22) (w 0x11dc13c80130362 0x258456c40098a22 0x11dc0aa82790012 0x203449187770052)) (q (w 0x11dc13c8155002a 0x564ac83688013 0x2162004c0090035 0x10ba00bc1ef1122) (w 0x46c4cf4025868e 0x1b32018c951047e 0x220c42a403d887a 0x17632083390bfe)))) (q (q (q (w 0x24001803d0e15 0x84413b8030807b 0x17e1a988be8063 0x9dc36a82110062) (w 0x105c08c89ae8063 0xafc53885ff111e 0x268c14e89631316 0x254411f867b0236)) (q (w 0xc402f82770422 0xf437082770422 0xc6004801b0006 0x7b437485c51369) (w 0xf62c4803707ca 0x54400b85a7007d 0x42c19c864100b6 0x168435c85a90c02))) (q (q (w 0xe9c4da82f50b96 0x1f438a81ed006e 0x1b842c4811d007a 0xe9c1e0401780a2) (w 0x162400b8725007b 0x464071401780a2 0x1a8c2d789390d62 0xf9403e83a703f2)) (q (w 0x162400b86cf033a 0x1c4c00480030dc2 0x2400189bd0062 0xc438985890036) (w 0x1ba40f68b5a802f 0x15ac36887251292 0xac3f7807b0dc2 0x5c1d481c907ba))))))) (q (q (q (q (q (q (w 0xc01887130b12 0xd6200bc0090036 0x1fa44b1886d0fe2 0x1c3a015c2770422) (w 0x27bc0d64017802e 0xd541f584d71572 0xfac3b64031874a 0x16e52386e0807f)) (q (w 0x17e00482150d99 0x6c02f802b0dc1 0x1c624489b680bf 0x1cba03bc43d0da5) (w 0x1b8436980b1946a 0x1dc37040df8056 0x1c3c004801b0056 0x5c001805f0e5e))) (q (q (w 0x144018872280ef 0x37c38b80770e6e 0x17c001801b0056 0x1c5a004c009002e) (w 0x16cc5424017946a 0x1c22015c9270026 0x1c2a018c0091082 0x1c143668a350006)) (q (w 0x171c37085110922 0x2423987090b1a 0x382018c03104f2 0xc400d405f92c6) (w 0x1de3c58a388063 0x6a06fc3c3115d 0x11c0ab40e3952a 0x11e00d80310a22)))) (q (q (q (w 0x1cfc36e8a350e41 0x101c1f7865481cb 0x1ac4199863d10b6 0xdac08687c50f66) (w 0x28d4087807d01be 0x11941c98b2881bf 0x12e40ad80e98a16 0xc438580df0f76)) (q (w 0x171c37080e311ca 0xc00484730036 0x1eec25c80e881bf 0x172a074c5eb115e) (w 0x9841b683a1144e 0x1f8c2328509027e 0xf0c41584b705d2 0x1b3c087803701d2))) (q (q (w 0x144407280df0e32 0x38c47283a50062 0x6c2e386e114ee 0x37e001800908e6) (w 0x194c41e85b71419 0x77c2b684870872 0xfac2f588af0332 0x1b443928949021e)) (q (w 0x1b84018800300a2 0x2407184730b8e 0x10141d587130036 0xc400480df11ca) (w 0x396494870481bf 0x23940188707074a 0x6c2e386e101be 0x2412074c00908e6))))) (q (q (q (q (w 0x296c17f40ed8d4e 0x21fc1e880ed1002 0x15040878079023a 0x1e638583f10dc2) (w 0x114403c80e30d99 0x171c01884c50006 0x37c00d800908e6 0x1ff455c40df81d2)) (q (w 0x12dc174846481c7 0x8443f48a4081d3 0xc9c27083f281db 0xc400484730fc6) (w 0x6c13c87d501be 0xc494805a81e3 0x27c30f410d8062 0x8fa088c865057e))) (q (q (w 0x214088829d117e 0x256c08782770422 0xc41e2801b021a 0x8440c68140810b) (w 0x6c13c81550faa 0x211c28580f0821b 0xc4086844c81e3 0x1c2a042c707010a)) (q (w 0x43652386e1067a 0x2b72088c0310006 0x27c34c88310722 0xd54023874d01d2) (w 0x44436786f1074a 0x6c00484730a22 0xcf402d4085810a 0xc04287250da2)))) (q (q (q (w 0x11cc015405b8062 0x6c0aa82790012 0x6c13c815501e2 0x38c03b402b80b6) (w 0xd54023874d01d2 0x28d439086f1074a 0x6c2398a470dc2 0x161c39680030e7e)) (q (w 0x11e018800901be 0x1b7413c815501e1 0x6c015872d008e 0xae00480df0b0e) (w 0x37c023c5870e25 0x17ec317405b8012 0x6c01888730026 0x1e4366805b0056))) (q (q (w 0x24262800308a2 0xc4015821f00b6 0x101407683aa8007 0x6c13b853b0062) (w 0x1b8400484730a22 0xe01583810006 0x260ca87d30ead 0xdda009c3e50dd5)) (q (w 0x2b72015c355074a 0xb0a018c03f09ae 0xfbc04885850bde 0xfe1628397073a) (w 0x59a02dcb250c01 0x60421740778412 0x12242cb407987ba 0x77403340858a82)))))) (q (q (q (q (q (w 0x5da06fc2870982 0x24e04980a30b5a 0xd42012c1190049 0x28e4b980d90082) (w 0x18f2071c9630dc1 0x1e5c4f3407180e2 0xfec39240ed8f6e 0x4461ef808281e3)) (q (w 0x25e1ae80970735 0x14d2096c0910f21 0x190435a41418b12 0x12bc06041498dfe) (w 0x1bfc37e86fb11d2 0x122c08f88ea8183 0x144c43b411f83d2 0x55e1db8a3682a3))) (q (q (w 0xdda0adc65f11dd 0xfa401541678b3a 0x6842ce802a82ef 0x6064d886e082fb) (w 0x280416f87f9060d 0x63608987fd0082 0x1b820c7c08b0dc1 0xfe419f419389ca)) (q (w 0x6761a28440832f 0x4120d6c61f0dc1 0x18205fc107017e 0x2352030c1030362) (w 0x173c4b94107854e 0x17a0dbc16d0202 0x14142b9405f8116 0xeb4166858f0f1e)))) (q (q (q (w 0x29740d182288117 0x68e15286a905b6 0x200c0228a3b0565 0x162c58081b5060e) (w 0x6f61f281170696 0x74e45f804b0c4d 0x11406e81b100cd 0xfdc07d80f9060e)) (q (w 0x3e608b8203084e 0x14434188390e35 0xc1c45087150a42 0x45c10180f9068e) (w 0xeb207cc3e50e3a 0x22840da80fb8b12 0xa4c252808a83af 0xa840338021039a))) (q (q (w 0x37445f80f5016e 0xf9437082b90516 0x104c2c48045022e 0x614005808e83bb) (w 0x3d40338063039a 0x76c198408f816a 0x1c0c2830705d6 0x23c02080c3008a)) (q (w 0x230a047c0f5016a 0x195402786f5025a 0x4b60228043060e 0x37415981b1145d) (w 0x45c1d6808f025a 0x104c21083e5057e 0x148c347893d043e 0x2402047c5890e3e))))) (q (q (q (q (w 0x21f40af8005090a 0x27418183310442 0x13c1d6830d05d6 0x23c37081dd060e) (w 0x45c2c484210826 0x12c04e8105011f 0x228446e830d0856 0x6f41f2811707f6)) (q (w 0x1c6c00183ac825b 0x1c5438e83ef14d2 0x57c07d842a82bf 0xf9408b88dd01f7) (w 0x4b6370812d037a 0x1fdc0d8c42103ad 0x9fa096c6e1025a 0x45c07d41cd917e))) (q (q (w 0x1ec207dc1bd07ca 0x12c08b80fb07f6 0x10ac1fd815e81f7 0x45c07d81d7011e) (w 0x227a07dc1bd07ca 0x244028871b1236 0x237445082910e2a 0x87c0de804b01f6)) (q (w 0x13403040fb825a 0x10405182b30016 0x2f438f80071216 0x23744b985470646) (w 0xd1c21083410822 0x3ec0de83e5022e 0xf940d8842a80c3 0xc1a05ec061022e)))) (q (q (q (w 0x13402782b302c2 0x22b4183415f8206 0x1340278185033e 0x27c37a41618082) (w 0x41404883ad0586 0x2dc05a800702c2 0x6f405e808f02be 0x148c347893d01f6)) (q (w 0xf9421585890e3e 0x1860968061022e 0x1c540288a690e35 0x87c03083ef07f6) (w 0x1860de871d025a 0x16dc00288970de9 0x147c232868f090a 0xbc01c89ad003e))) (q (q (w 0xa2c0e6807b0542 0x29a438d80510572 0x1142c480df0e3e 0x237418387150026) (w 0x1c741f783f707f6 0xf940308203037a 0x2aa437a4051822e 0x12c3b581030aa6)) (q (w 0xae40e680dd1676 0x1c7c2a381bd0dc2 0x228438a84290b12 0x18421388dd0172) (w 0x23e028811707ca 0x87c07c8557036d 0x228438f8715011e 0x109c21488dd0b12)))))))) (q (q (q (q (q (q (w 0xf940de806100a2 0xad43704051822e 0x23e09186e080c3 0x1b8205ec23d0dc1) (w 0x1d4437040df8482 0x3ee3a986e081f3 0x1b82091c23f0dc1 0x90c370412d84ee)) (q (w 0x5863cc86e082bf 0x1b82043c0870dc1 0x23437040818102 0x4a609486e0811b) (w 0x1b820d8c2750dc1 0x4ac37041bd8422 0x4c609886e08257 0x9f209ac1350dc1))) (q (q (w 0x87c09b41cd843e 0x75e15b86e0826f 0x1b820edc80f0dc1 0x192c37041dd92ba) (w 0x7a645e86e083bf 0x1b820f7c8d30dc1 0x244c37041f992a2 0x4e609c86e0840b)) (q (w 0x1b82107c9870dc1 0x2734370421192ee 0x86633d86e0842b 0x1b82110c9f30dc1) (w 0x2904370422793d6 0x8be45f86e08453 0x1b8211dc94d0dc1 0x2274370423d9536)))) (q (q (q (w 0x90627c86e0847f 0x1b82121c24b0dc1 0x2624370424b945a 0x95e41786e084ab) (w 0x1b82130c21f15bd 0x87c5704263931a 0x9d63f886e084cb 0x1b8213bcae50dc1)) (q (w 0x914370427d8fb6 0x9fe43086e0848b 0x1b82140ca150dc1 0x1fbc37042878b56) (w 0x5ae0b586e08513 0x1b820a1c1430dc1 0x1437040a7814e 0xa2e14586e0800b))) (q (q (w 0x1b82146c3b50dc1 0xc34370428f86f6 0xa661c686e08527 0x1b8200ac21f0029) (w 0x74c370405f80be 0x1c7c001871a83a7 0x72c0ea8068843f 0x22da152c0e30232)) (q (w 0x1a7445d42ab822a 0x1c0a157c2af09de 0x1c8439b872d01e6 0x86e10d8712856b) (w 0x89a15bc50101bd 0x63c1f5864f0a0a 0xf6c18342279032 0xb36098815e8573))))) (q (q (q (q (w 0xa6216fc12d0489 0x1f449c42998a2a 0x10404380e085c3 0x5440dd82f281c3) (w 0x100a0a8c513074e 0x14141cb842500fe 0x6ee28d845880ff 0x542172c9c90f41)) (q (w 0x15d20a8c003060a 0x2b8a174c58b1032 0x219c26742f187fa 0xbce1ee85e50ae2) (w 0x38c13a8181000d 0x6c456881bd15ea 0x2a14043828e85f3 0xe4003428f85f2))) (q (q (w 0x63201dc6cd0076 0xb2c11840898112 0x1b920c6c0a102b2 0x5fc2ae400b8016) (w 0x9de13b86cc82ff 0x161c22485030add 0x178a17cc49308f2 0x8c05f42fb8b0e)) (q (w 0x6460c886cc817f 0x1b32095c12b0d99 0x2a4410f42ff9646 0xc0e54886fc8603) (w 0x20043b9817f1565 0xb040f3859882ff 0x78c50c82d705b6 0x404025880a85af)))) (q (q (q (w 0x5340714305820a 0xc260d881bd04d6 0x1ae2186c04d1589 0xc5635d86c50f92) (w 0x29b218bc51503d1 0xadc165833b0136 0x63c114839106fa 0xc8627f81bd07be)) (q (w 0x3400888330629 0x26c04a80070216 0x1a5a193c51d0212 0x4fc488852105a6) (w 0x181c13486cd07de 0xc9a169c1091022 0x46c57382d30b3e 0x4e4389829d01c6))) (q (q (w 0x6f40ed827d056e 0xa820edc51b0642 0x3f418380c3068e 0xe14133801f02da) (w 0x30e02584ff09f6 0x92c35288dd03a5 0x9a457382c900c2 0x8bc08583150186)) (q (w 0xc840ed8087150a 0x13ec27f851b070a 0xa820e9c51d0212 0x584003809b128e) (w 0x6f407c80610086 0x81407780d682c3 0x28ec38e40d78082 0x35c14e80e311fe)))))) (q (q (q (q (w 0x1c10880410e32 0x3ec04d8095045e 0x1a143b9816115ce 0x14438985410a46) (w 0x28ec39440ef837a 0x35c14e80e311fe 0x1c4c573854101f6 0x7bc07c80410e4a)) (q (w 0x5860de80870422 0x7e003801f0541 0x2b9c071804304ea 0x2a1407d826f041e) (w 0x148c342877302c2 0x3be0de80ef0f92 0x1c542804b0521 0x10a42c7828103de))) (q (q (w 0xc1c58a83ad07ee 0x3bc1a083470696 0x74c28e8109062a 0x4fc14d40ef8216) (w 0x46c184826b0d9a 0x8a406f81230596 0x74c0de80ef031e 0x1b3408d829a81df)) (q (w 0x2c843c789a503ba 0x4fc57380e301f2 0x85414680fb041e 0x74c077809f07f6) (w 0x43c35e40ef837a 0x74e087870882c3 0x1a944cc40ef81de 0x38c021800703be)))) (q (q (q (w 0x2b9c16480870102 0x6b418b826f041e 0x43c0de87350a2a 0x42c0b080ef0212) (w 0x34540826a83b7 0x37c0208ae701c6 0x145404381390246 0x76c0878735150a)) (q (w 0x4240de810b02c2 0x2c5405141db81de 0x28dc1778341068e 0x1c02680870082) (w 0x25404d81cb040b 0x10410c80628497 0x237414780870422 0x12c427d8385150a))) (q (w 0xb2c026824b04d6 0x21c06b4041837a 0x76c02080e3150a 0x46c31140418212) (w 0x21c10881f90d7e 0x26c04a86bb000e 0x10408586c5013e 0x10607781bd0122)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,127008962437172),(4,563003286044000309),(5,7969961830873553772677),(9,9445872500154570506385),(10,1531323934568792117),(11,8265096163674661756969),(13,182),(15,62870304553137550535000196),(18,9445746396616225038481),(19,9076770979996205637767),(21,1121517267924459716),(22,1139547059529613432),(24,9335174016365934321798),(26,69520835582720337681768598),(29,80274080735272),(30,1153060609539711191),(31,609131789255712101701691826229),(32,828762946883977249),(35,141303956250748),(40,1139534415011127380),(42,1139547610023649464),(43,68010157747887788702957702),(44,436899745416683537),(45,176479200460817),(46,62126433837073),(47,8117526754821082808372),(48,12684992564),(50,136903762042976),(54,972894631259308211),(55,1139529467276443844),(56,1589839395522650148),(57,9076770979995937505430),(58,1657386792661942313),(59,15975159623998408925225),(60,633901773527669425848832401568),(63,42540387359063845367267926364443574487),(64,10000425012),(65,120960776315027),(66,68727060865116),(67,10000310324),(68,968391031698628741),(69,23478135668742534894132509217665816678699086856366),(70,117107988668468),(71,95119098552372),(73,436896996302069792),(75,1108007568621101203),(81,594277717488728213050944028805),(83,8449568153646620778548),(84,125358352932996),(87,1819630178901860384),(88,8412724156710349348905),(93,999903583431557262),(94,846777896962129972),(95,8191210144475529781383),(96,72544035706072435863978038),(97,5010312300434159196386993158365319),(98,1387141674538803220),(103,7674638250120938897544),(105,9076622340864584368191),(106,66800826099900788803485832),(111,828760198978109492),(112,8117414157132810461236),(113,12685000756),(114,116556621946933),(115,22817710133),(116,8892375605649576943782),(117,1004423673317326988),(118,4612194981816908365884),(119,828762944870711329),(120,1026944425064693846),(121,123709488275639),(124,101166680678452),(125,9076653869361651695668),(131,563000534647611424),(134,125350835830825),(136,123709555384467),(143,508967237810823213),(144,9076811514592278274198),(145,846777896961998900),(148,92919806599220),(149,125905154768936),(150,136901614297140),(151,34155733495845922967724040),(152,125905692565556),(153,945856537129287827),(154,125905155432500),(155,774711505958502453),(156,828760199582089268),(158,139102516093015),(160,9335174032859749687512),(161,9335083923479846879284),(162,56630687752233),(163,2140065532221906550823),(164,11806997171149904248886),(165,9076811516241478590662),(168,136904298946775),(171,72845455315073572302602373),(173,28991955047),(174,1121528813937500375),(175,846774597487591476),(176,123154966257680),(179,69219120722233432773116110),(180,1612468993418141733),(181,77682819084269485421142068),(182,1013423728363749521),(184,1441255792191021088),(186,9335174023513430991036),(187,1121514519011107012),(188,12987070831177568526368),(189,6510272553),(190,76473745600618178522292430),(191,8458299659202765941071749430304821),(192,846777896961876020),(194,1139531663681945745),(195,1121518367436087431),(196,42540285934638239477430970187343331503),(198,968374537145409671),(199,14295408692),(200,8560118009300698333224),(201,123709488275508),(202,1441220606745362485),(203,75264524615085071064031439),(206,9335137992517187469517),(208,139103053717710),(209,940931155286215545139826630688),(210,9445746397711977652305),(213,14020912673427523215380),(214,1121500773102043188),(216,101717107875892),(218,140752589643984),(219,68010268680573601973452945),(221,886432171481282706975266553959),(222,12282388532),(223,414377897109913608),(224,196819493986351),(225,67078329917493),(226,8892253978219376681096),(228,9335174029560744943764),(230,101717040758837),(231,968378385771675814),(232,77380587557302186171629781),(233,1835041),(235,139100905906228),(236,7584145488),(237,1008907483882094625),(238,846777897297674292),(239,1121499673590530100),(241,175925014896672),(242,11807303344999421444116),(244,9076626847211917049908),(247,1139511873076502580),(248,175929444196369),(249,33852062992223840661471248),(252,1121496923536261172),(257,8302025743848468381841),(258,557126216871565249401096028212),(262,1153060609002676285),(263,9076626847213594787892),(265,68010194893606654997430422),(266,14429610036),(269,8322211925),(270,8707709976289488437393),(271,116556286443604),(272,9150431829659867054132),(273,999899734134145169),(274,1878068118379864085),(275,9335133490566223102004),(276,959367887646474292),(279,10000318516),(280,7932955736241568268438),(281,454892702778335252),(282,9224480046622218576019),(283,72846340956972236466946222),(284,135802438254779),(285,1031425482019938356),(286,1031425481684066356),(287,828762947757178932),(288,1121513417485877300),(289,1139543212245655604),(290,139102516609076),(292,5704687657),(294,15435964496),(295,2031833),(296,1873531533537984534),(297,16107118695),(298,76473819184913245789143092),(299,1139548160853286964),(300,34155954870293304623628320),(304,1008859098793811989),(305,8523251547150365147188),(306,1080925488924762133),(308,855785096552431766),(312,9335174032860353724600),(314,103366442246196),(315,1031427681042202664),(317,126457663250599),(318,1112492474402766900),(319,76472970819325192729428020),(320,139100570148916),(321,1013422626436186257),(322,77380587521267341636927549),(323,84633883999871247568863240),(324,1153058408301518900),(325,9335065899184054960180),(326,7932928714642998607924),(327,104465886945332),(328,1013430322749120654),(329,9335065929420423348276),(330,9335178530960543686844),(331,9076770979996205965462),(332,1121523865061089332),(335,1130504123529347222),(336,7674566190327542120583),(338,68009752050129702776537140),(341,1153054010859307213),(342,4575067281746565644332),(343,9335137992516717682876),(344,1121528813736173783),(345,16980091054),(346,9297717512285738139702),(348,633898146196763218805744320672),(350,113260906021007),(353,170427993726998),(358,8449455560357066211380),(359,68727060881509),(362,1040435979809603719),(363,1842148173012082720),(367,1139547609218080820),(368,153937332576273),(370,154488967905297),(372,9335137998564702781492),(374,9298185933927796760630),(375,72846082454832482526281868),(376,9445746396615620690065),(377,77380587534781988810170556),(378,9445872500154570563729),(379,42540427881791579993145869290943520917),(380,9335174030110768988324),(381,1139547611097374772),(382,25300697096),(383,9187586560124268249128),(384,7821959981337051586644),(385,8486321991167492415542),(386,8191210140627239051396),(389,1121520016703504534),(390,1035920284480315535),(391,195719848173609),(394,1117010369560313872),(395,9187307311654174359604),(396,197369719611414),(398,126457864577158),(399,9445746396616225054880),(401,1153060607929049209),(406,9445746396616157954208),(411,62129655382057),(434,50583374045206),(453,9298194909241214246999),(456,14295687315),(458,62128916865044),(460,999917878962077846),(476,1153045214162190541),(478,270246217769156628),(487,9445746396066402181280),(496,139103322218702),(506,8892267487368991350926),(513,119860794851527),(519,3726512548006781550612),(537,9224480048822248685746),(542,563012082606710825),(543,72845971923003323599675537),(545,986405429000274068),(554,227056735281190),(558,4612122915425703165972),(559,633901471333126026384050061423),(565,1139542655241158743),(566,855785096552194183),(582,122115602805093649393524789),(584,9445854497302006997205),(602,1035907085978312785),(612,76473450434700800018735264),(614,4612194981816908365865),(617,1612450301720576040),(619,139102718173331),(620,1657386792527724585),(625,69219305189674169868632270),(627,66526963548208),(632,9445818456959042117777),(638,1022421581367271574),(665,1139528367697477686),(668,1139540462862188716),(670,1139547610023633080),(674,1121518367436087446),(685,8191178623127905370262),(693,76473745650163272652611797),(700,609123930094064865856539312215),(705,4612194981814290841641),(718,1031444175731146949),(722,175925887311889),(728,66523205206036),(730,3514649),(731,3547417),(734,3252519),(735,8744711522236567945300),(736,153934379515921),(742,3547433),(744,1787960941527597107),(745,217707194990636),(747,4612231004563861577748),(748,1121520016569286852),(749,27985395762),(750,9445746397715736666272),(752,2213847999418753777672),(753,140754468642868),(755,169880721203220),(756,3547445),(760,56628540252201),(761,153934379614228),(763,1441214007192395808),(766,68727060488245),(769,68727597793340),(770,3547457),(776,3514697),(780,62129319878709),(782,990910679572848773),(787,7674638263316085088398),(789,9445746397715736690721),(792,3318109),(796,1139547610023657687),(799,9335097462319832473764),(801,68010194893611054185111712),(803,1720497661390233703),(806,3449189),(810,999917327058567313),(813,3481959),(816,66524480405536),(819,1153060609405583580),(823,9335137996365948010660),(824,3481969),(835,563017031751532604),(841,1044961022799651021),(844,1108005919353659542),(849,27985092661),(868,4612122918174616682528),(869,4612194981814156582960),(875,1085487370991141009),(879,8892253977669620867212),(881,139104932864215),(882,972895731307806868),(883,9445746396616225120416),(884,1032519373351505834276999733268),(886,633893310382759229058282627132),(887,15436669071),(888,1121523864994226360),(934,8523368657785120546951),(935,2892057),(938,1013431976714764496),(939,210015110283326),(940,153938137628689),(941,3416421),(944,3579091739247999451158),(945,423386195876298772),(948,3383639),(950,1121517267924459668),(953,3416445),(954,1261061224729329681),(956,75264709114053204440154296),(957,1720442135448969278),(958,20737433687),(959,1031445275444158597),(964,15101321420),(967,999917328870719671),(969,162730942472230),(970,3383679),(973,3137657),(974,2629753),(975,15033376855),(977,95119098388615),(979,23690199127),(980,9335178527112722571438),(982,549490835746947104),(985,3416405),(987,1720443784716410974),(988,8892339564757392293904),(990,210015110414430),(991,3449173),(996,8120885333),(997,210015110414398),(998,210014908956727),(999,9335174030110769184956),(1000,1139534415213011092),(1002,968375087236694163),(1003,25569378407),(1004,1616854395545960510),(1007,7584096350),(1008,14295408774),(1011,9445854497301537136824),(1013,1121518367771648213),(1014,544997683829129248),(1018,1031446924644491461),(1021,1139529467276443796),(1027,1139543212782469326),(1028,55531041751060),(1029,10402971780),(1033,7969961830873688367239),(1034,8120967185),(1036,16980090932),(1037,229263475646505),(1040,3383655),(1042,210013029646387),(1046,3022969),(1052,27716886631),(1057,68727597662268),(1058,1391681012522254396),(1060,270246217769025556),(1061,55),(1062,208915598639164),(1066,22012362793),(1068,1333127614860394513),(1070,68177841807444),(1071,47834460241940),(1074,563000535117430816),(1077,2629929),(1085,9335174030110769184952),(1087,68726859505751),(1090,633900261816965561004399952032),(1092,968374535333134468),(1094,3481929),(1100,37783433305411993916112928),(1104,16980336855),(1106,131951059804241),(1107,1139548160517742780),(1109,116561924366473),(1111,1153060609002799278),(1122,3514711),(1123,68725987008597),(1124,131957435981998),(1128,74355948497810652302508182),(1131,208915598770268),(1134,123709689569425),(1136,18858516497),(1143,24025899111),(1146,1153058409375523029),(1147,77380144799408473029337248),(1155,9335174030110970544343),(1160,68727597678654),(1162,9335043388884110278804),(1164,9335174030109896794296),(1165,1080990368634101844),(1170,68725651447861),(1172,68725986992181),(1173,228704928473108),(1177,7584096348),(1180,18790645777),(1181,1130507972356915350),(1182,3547447),(1184,2687017),(1189,1657386792662081584),(1203,16643711061),(1207,1153060608667254963),(1213,2629913),(1215,1067474069577007252),(1216,92914571714612),(1218,792713258540826760),(1224,131951059410985),(1245,1153058408234655928),(1253,9445818463007429484711),(1255,229254349103124),(1258,1720443784716410942),(1259,1026918033095172228),(1263,14967038156),(1268,138553766912113),(1271,118209782145156),(1272,210014908588079),(1274,991273),(1278,25636356155),(1281,67103352950426848959185046),(1282,175930249535520),(1287,9335174032859749687509),(1288,991240),(1294,8892262985418631422092),(1295,1139515171947372722),(1298,2287612460464636952584),(1306,55531041890345),(1308,8412688192243149996164),(1309,8892267488468502978700),(1313,237502900961340),(1316,6493974569610130817159),(1321,569519521424225365397653946518),(1322,130307430326404),(1326,1711436586065690677),(1328,193520556818449),(1329,9335174032859279851704),(1330,9445872513900143747292),(1331,4612231016112022233150),(1332,62129319952471),(1342,9335174032860353700024),(1346,12282159236),(1347,9076770979996407218326),(1352,62129319977047),(1353,27112497196),(1355,1035925232349929606),(1363,115461750888668854173417566),(1364,8120885303),(1366,8120868917),(1367,8120942679),(1369,1387141674270367764),(1371,8389599282),(1372,990910679573217413),(1375,8120885269),(1380,6510272567),(1381,77380587552798587014054061),(1389,8121098337),(1395,12819292332),(1398,2687185),(1401,8301967182757513920662),(1403,2687113),(1408,9335137992517053178016),(1412,1153060608197492910),(1415,62129185398825),(1416,3023169),(1418,15101305038),(1428,1040432131183337622),(1438,125350030254121),(1440,8191178622027588354190),(1445,1153060609606852813),(1447,18858360919),(1451,1153060608197533870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695898 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x77c35f811b1011 0x63c071823b0d72 0xc5c1078ae700f6 0x42c3628515035a) (w 0x1a031c04101de 0x2b9c07180f904ea 0x4cc10240d78596 0xa3c27f8163152e)) (q (w 0x35c07d826304d2 0xa9413e40d7845e 0x3ec134846d0186 0x189c4eb80bc8187) (w 0x2b9c071823b0f46 0xa4446e80c30596 0x18c06b80010096 0x4240de81db0082))) (q (q (w 0x8c418681048083 0x126c1744063813e 0xbac19840bd87ca 0x8bc19984ad00a6) (w 0x25fc26c84d1060e 0x22840f68487094a 0x118c002848480a7 0x4b40d8877b0e1a)) (q (w 0x140c12d825f057e 0x1e3c464879b0a7e 0x2f41fd81990a0a 0x20b402940c38082) (w 0x1b3408480c3114e 0x1041f288190362 0x6cc045405387f6 0xa8402580210c4e)))) (q (q (q (w 0xa4c021842b084e 0x228402986c511ba 0x4b408483fb0326 0x6641f288190216) (w 0x14e02080bd0336 0x1b14016818f0309 0x63c0a182268117 0x1443e487068187)) (q (w 0x22e045831500a3 0x42c020812d00a6 0x2f4061819907ca 0x2f438781bd0212) (w 0x1b0c1fd806280a7 0x18e3a3846b0e52 0x26c1fd80bf0461 0x6f413f822f0116))) (q (q (w 0x18fa045c19907ca 0x1409885030906 0x30c029808b0f52 0x4240de8199017a) (w 0x42c020812d0362 0x1e54553405387ca 0x148c1838683093e 0x88c25783ef07ee)) (q (w 0xf9418a802d02da 0x127c14a408b95ce 0x2bcc0ac83071276 0x22c0c78443122a) (w 0x1c3404d83e51032 0x22e0de8ae705aa 0x89c18a80510059 0x6f416a80630116))))) (q (q (q (q (w 0x44405405195ce 0x8bc145822101b6 0x156a031c3e51032 0x26c02883fb031a) (w 0x201a028c1bd00c6 0x95c1748b010a8e 0x6c4084805300a2 0xf940858041025a)) (q (w 0x195402180d880a3 0x2e40038057010e 0xfec10a809f07a6 0x88c03080e080a7) (w 0x38400f4057860a 0x1e240228a3b01c6 0x9cc0b68b1500ae 0x37200fc34b037a))) (q (q (w 0xfd450e80f5162a 0x2b9c071804303fe 0x67a02bc34b0596 0xfd411c80451476) (w 0xc14025801f0f12 0xd2c0708007150a 0x1143c4401f80ae 0x18e21f804d05de)) (q (w 0x55a043c34b01c6 0x5b40278a850176 0xd2c1f18b150f12 0x2d404080da8117) (w 0x21c045801f803e 0xc1a02bc6c500ae 0x18a040c09b02da 0xd2c03080e315ce)))) (q (q (q (w 0x40c12e80fe80c7 0x2040ab8006810f 0x21c57380b5016e 0xfbc183804f07ea) (w 0x1a0c16887950eae 0x1c4c2a085230d0e 0x7c1e183d307c6 0x15c028834b00c6)) (q (w 0x424020812d0216 0x2b9c024805e803f 0x7c35b40578596 0x133439e401f8216) (w 0x27d43a3874b0e86 0x9cc27f837d0b3a 0x3dc59480670396 0xa0c02b805f01d6))) (q (q (w 0x6d41f78307008a 0x63c36681bd0856 0x163c08483df05e2 0x1040d8812d00a2) (w 0x12c0434057803e 0xc1c00380b907ee 0xbc402b83470146 0x4241ef818f0722)) (q (w 0x104096801f0b1e 0x12c029405780a2 0x2e41fb8885010e 0xcb41d64053825a) (w 0x14c1838025068e 0x882012c12d162a 0xeb40338655035e 0x10b406680cb018e)))))) (q (q (q (q (q (w 0x13c1788341010e 0x6c4084802507fa 0x4b4028801f0b1e 0x1afa012c0570082) (w 0x180a029c6c1000a 0x24443de82d1098e 0x2154199842b07de 0x1e542c78109162a)) (q (w 0x148434686110d06 0x6c436680510d8e 0x94362801f0d86 0x15e020812d0216) (w 0xf0c1688a6711ad 0x424199842b0dda 0x12bc244805280bf 0xff402f807509b2))) (q (q (w 0x1a2c3b9867100ae 0x1b0c36385210d0a 0x7c2c780250d8a 0x6c4366812d00a2) (w 0x43c384810b0082 0x1bdc09e8532803f 0x10628d80d2804b 0x582028c21b10b9)) (q (w 0x231c10d40538216 0x17e22e821a80af 0x178a031c1170405 0xe94018406782d6) (w 0x1fe27d807e8103 0xd9421b85510449 0x22340b486cd1302 0x10ec42f86290cb6)))) (q (q (q (w 0x86c1c386250eb6 0x22e23f86cc810f 0x1b32051c1fb0d99 0x49436640b583fa) (w 0x23e04786cc816f 0x1b3205dc47d0d99 0x9e436640bd88ea 0x30e10086cc817f)) (q (w 0x1b32063c1f70d99 0x60c36640cb83ea 0xe601c86cc819b 0x1b32069c1290d99) (w 0x53436640d78362 0x36e0a786cc81b3 0x1b3206ec1550d99 0x54c36640e1824e))) (q (q (w 0x3be0c586cc81d7 0x4ea07ac16502c5 0x59409b40f782ca 0x3fe0b2848081f7) (w 0x3ea081c1650399 0x45e223844b0372 0x1f9a092c2a70bad 0x27c40f941278b1a)) (q (w 0x37405e80ee8253 0x3ac00341338186 0x145427e8269046a 0x31c0cf4137817e) (w 0xa9c559413b816a 0x536045815c827b 0x177447b8151060d 0x65a0a7c3a70b1a))))) (q (q (q (q (w 0xfec38a4153874e 0x3ac542826882ab 0x2a1c14b803482af 0x1b9201ac51b06aa) (w 0xb740bb415985c6 0x170c0b9416193be 0x59608e840e82c7 0x15141f787d911dd)) (q (w 0x2464081808a82d3 0x25bc0c6416b920e 0xb9c1888313115e 0x11e41aa800100de) (w 0x1be2000c587120e 0x2a1a014c029007e 0x3c00540218042 0x7600e80208017))) (q (q (w 0xbe2010c45502c5 0x8b439b829d0236 0xfe104813d0456 0x312037c12b047d) (w 0x22c13840c58546 0xe601c8a488257 0x58e16384b30f95 0xbf200cc01901f5)) (q (w 0xf3c15c40338066 0x77207dc3a311ee 0x284146408f811e 0x23a0b6c0d701d6) (w 0xc1a047c0d703ae 0x28c0354173809e 0x3d2021c1130086 0x184166406b83aa)))) (q (q (q (w 0x4c4250821c80c3 0x8c03540a39032 0x79c15486608047 0x1de153807680d7) (w 0xc1c00380450071 0x1a201cc1130112 0x1a608981c502e6 0x1a2044caad0e09)) (q (w 0x1a606181c50dae 0x10610380411049 0x100406486df060d 0xb2c026865501fa) (w 0x44c04f82b30576 0x10045a0404d9142 0x27c1a1804f07ea 0xc126404f8226))) (q (q (w 0x3263878711066a 0x3d630285e903c9 0x1ad4017811300d1 0x6a034c9390166) (w 0x22c13880fd817e 0x32438881318a26 0x30c027803882e7 0x22c48340398722)) (q (w 0x14c42480c08187 0x33405f80cf114a 0x23d44dd80a90dde 0x2742c9859d150e) (w 0x1f8400e840107fe 0x1fac2898003080a 0xac1d283551572 0xf0c153876d00f6))))))) (q (q (q (q (q (q (w 0x743ef8748803b 0x761e187eb07de 0x74029c3c50e09 0x5cc38981730e22) (w 0x27607e86f0803b 0x5fc35340c18116 0x30402940cd8f9a 0x234200ec01d0e22)) (q (w 0x74389405395ce 0x474385401d82e6 0x167408780370bc2 0x1db420083ff00f6) (w 0x1c1415387eb0056 0xf0c00e83c50e22 0x7b419a8258819f 0x5de001870c82e7))) (q (q (w 0x6422341838e22 0x124c53285030cde 0x1ec3b687048033 0x62e38881858786) (w 0x1d6c3fa830f0e75 0x43c01b80b30b5e 0xf0c3f5802b072a 0x64c1ca871c8327)) (q (w 0x62e388801d0316 0x62c387807d0729 0x1e54020418b803a 0xc3c05080270c92) (w 0xfbc00387030466 0xe9455c80830be2 0x144c39083550fd6 0x161c374892a804f)))) (q (q (q (w 0x60c0c58185004e 0xf0c00e80cf0e22 0x60008030804f 0x1cfc3f587f50055) (w 0x2018c3c30e42 0x21ec38c4001874a 0x1060b58103074a 0x29944e5809f053d)) (q (w 0x438c85bf08f2 0xc42c388af0082 0x33c388818b098a 0x9e01383c3003a) (w 0x662c384790031 0x161c45781990e16 0x9c51a87130786 0x7406787110316))) (q (q (w 0x3ec06882ae803b 0x9e39787190fa2 0xb9c03d820d02c9 0xac1d2876d1572) (w 0x22bc0cc801906aa 0x5540ce40318b0e 0x5441d38153060e 0x9c1c080310e2e)) (q (w 0x161c45781990032 0x23d40ae8716804f 0x9e2c380270116 0x40c0be83251025) (w 0x23d44dd80ff03a2 0x1cba018c3a50006 0xc42c480418fea 0x1fac015876d0fc2))))) (q (q (q (q (w 0x1d458882d68063 0x1ae419c810b1236 0x1c5c1d3858905ea 0xc600180310e3a) (w 0x10d42b58b0f0e65 0x216443580ae8107 0x162417a86b90216 0x20c38e8717074e)) (q (w 0x1cba018c031023a 0x27bc01440838ad6 0x12bc08f8a9302d2 0x1fd42b580830e66) (w 0xe943b68ab90fc2 0x144c1aa87eb0056 0x7c2014c0030e1a 0x1bd438e891b00b6))) (q (q (w 0x162417a80bf0d72 0xa438b83a700aa 0x18c401380310006 0xf0c2a783cd0c66) (w 0xac40784027803a 0x1ec0b283810082 0xa9c3f5802b0eda 0xc1c1a283b88053)) (q (w 0xc60a9858d02a2 0xa402ac717074e 0x1be42a080cc8053 0x1bc41f7815d017e) (w 0xa9c1aa87eb074a 0xa601480550116 0x1cc439980ed0081 0xfbc38982a70006)))) (q (q (q (w 0xae3f5802b07f6 0x45404f821314a5 0x160c37a8155057e 0xa9c00183810bfa) (w 0xc72020c71d074e 0x280c213839901d6 0x55405f8115013e 0xc1c085fd0dea)) (q (w 0x1c7438b8041074e 0x1c4c014802b043e 0x9e00e83c3004e 0xb8200cc0190161) (w 0x74384402985ca 0x15c43028170803b 0xccc03a807f0cee 0xae21484250212))) (q (q (w 0x1692020c6e30039 0xc202ac5c112f6 0x1a4a018c3a70786 0x9ec2018a030a5e) (w 0x4841cc85090c86 0x144c001809f0616 0xfec1d384270852 0x1f402a86b480b7)) (q (w 0x15403e83bc80ab 0x16c0a888dd1322 0xfec1d38427054e 0x19ac41081ba80ab) (w 0x1b2c03a82bf0df6 0x1ce40f684af0b06 0x9940b2405b8e76 0x16a03fc2a7087a)))))) (q (q (q (q (q (w 0xccc153800300aa 0x1fc1fd83a7084e 0x1c4c1e18031022a 0x9e00e80270082) (w 0x280c1cc864304f5 0xfec00180bf013e 0xa435a4031874e 0x6a014c15111ba)) (q (w 0x7401381150062 0x140c565401d8786 0x126c397856d08f2 0x662c38019146a) (w 0xabc2c580d101f5 0x132418340278fa2 0x162c1fd81150556 0xb644bd85f28063))) (q (q (w 0x15647082e08083 0x5aa00ec01d0e21 0x36413440018002 0x2114559405380a6) (w 0xe6450803880b7 0x13e28d804f00e5 0x1e3c28680230461 0x6840b340238dde)) (q (w 0x1ce1aa82970d32 0x1c22011c0230209 0x1fe38883a70192 0x14d2041c09f0045) (w 0x7449940af8176 0xafc01a40b18e1e 0x20201ac00302d2 0x1ca01ac0350142)))) (q (q (q (w 0x56c49e82c30122 0x2fc0a086f90e62 0x144c00182ff0176 0x24418c88ee80e7) (w 0x20625782c502d2 0x20437c80bf0069 0xc039856b0e62 0x50405d856a806b)) (q (w 0xd439940738a26 0x9841b5403580e6 0x46414240738e2e 0x206115836b0d72) (w 0x20403e82f50d71 0x7c403981510b12 0x20e42fd85df0c2e 0x4c35a40738412))) (q (q (w 0x162425780550052 0x5dc03986f90dea 0x298c3844013806a 0x742898013017e) (w 0x4e388807f0162 0x1c4400986390e65 0x942009c0b100fe 0xb1402d817f014a)) (q (w 0xa9c1048541020e 0x56201ac3550053 0x1074377800b01aa 0x61c0038149083e) (w 0x25c30287eb0296 0xa9c2ae86a107f6 0x2fc2c980350a82 0x144c00182ff015e))))) (q (q (q (q (w 0x1cc407986fc8017 0x1be405f89ba80ab 0x3cc176405b8b26 0x2c01a805500b6) (w 0x1bfa005c7130006 0x2c399802901e6 0x1c4400e83550e26 0x2e00980b100fe)) (q (w 0x1c6a01ac0850e71 0x249437a4055924a 0xbfc05f805b8bfa 0x6ec00a86f480e7) (w 0x1edc4ea83ef057e 0x1a6c41087950f7e 0x213425785fd0d2a 0xc0398035054e))) (q (q (w 0x1fc00e87130a26 0x5600587110026 0x5401ac9250e39 0x2c0098713003a) (w 0x4e05f82fe8017 0x25c00387e102b1 0x1fc2898161030e 0x3cc08140158e22)) (q (w 0x5407f853b0e12 0x2c058807f0a26 0x6fa00ac7110006 0xaa039c3330c56) (w 0xc1c083e502aa 0x273c336402b8b12 0xfec01b807300ea 0x5dc25785890056)))) (q (q (q (w 0x1cc03e802a80e7 0x1c4400e8177095e 0x5438481510e1e 0x1c4403f80b10016) (w 0x27c08a80228057 0xa9c2c182bf02aa 0x24941c0805500b6 0xac38980350006)) (q (w 0x2c058801d0e12 0x290a005c0150e22 0x5616282a700ee 0x20843ca86470375) (w 0x8dc4554023895e 0x125c0708191089e 0x1cba015c199016a 0x1343e74017802e))) (q (q (w 0x1c4c01486f8806b 0x13623c809c8053 0x273c45085af00d1 0x4ac05f86f500fa) (w 0x134425810f0a26 0x2b9c04f805280ab 0xc38180bf0056 0x15407284790a26)) (q (w 0xfa015c04d1096 0x1c4a01fc2b10bce 0x2fc0958053924a 0x1c5c130803f0df2) (w 0xac4289804d0056 0x22642be87d68057 0xa9c2a08865109a 0x151201fc70d0e26)))))))) (q (q (q (q (q (q (q (w 0x1bc4081809f02c2 0x1ae2026c02b08f2 0x1c1201ac07d006a 0xd405985af0d46) (w 0xa7401b810f00b2 0x144c53e81030f9e 0xfa01ac04d0056 0xd60018035021e)) (q (w 0x12ec17087b909d5 0xf644e783070b5e 0x124c00c82b307da 0x1c5c23c85870f9e) (w 0x1c5c13080530562 0xac158804d006a 0x1c1449487128033 0xa2015c0c10262))) (q (q (w 0x1bc4061815d017e 0xa60458355074a 0xd601580650185 0x1c4c492814d0e2d) (w 0xa60158029006a 0x1c441d280010015 0xc00e803e8003 0xae0008711021e)) (q (w 0xa400c8b3d0e09 0x2c388802b003a 0x40c09386f88057 0xc3c079872e806b) (w 0x5434d864d006a 0x438982a7109a 0x2c3888513003a 0x1c4400580290032)))) (q (q (q (w 0x5a000c02b003a 0x161c0148019007a 0x249427886b8802b 0x169400b83a70b1a) (w 0xa9c42686a10c0a 0xac00080150e26 0x1c4400580290032 0x128c18d4001803a)) (q (w 0x1d3c530400b8092 0x25ec3ba40158eb2 0xe2c3a440178b4a 0x4a00cc0030e5a) (w 0x14f438240138a2a 0x5dc5488708803b 0x2c2406580ee8053 0xa4383402b8176))) (q (q (w 0x1c12014c0010e22 0xa438740358436 0xbcc06880788053 0x111401d802a807b) (w 0x10bc5a585d906a2 0x13ec27f8667063e 0x2d5c05780d101b6 0x16241f2803d02ea)) (q (w 0x7243f083a909ae 0x5d40e882f68057 0x3fc1d4858907ca 0xc0818515141e) (w 0x1c4c01581c90a7a 0x86c38287110052 0x1c1a015c0010e0e 0x17f4015403b8002))))) (q (q (q (q (w 0x4c1678724807b 0xc00087270dee 0xccc0ec40138e22 0x29a408a83ef084e) (w 0xf7c0098177007f 0x1c4401483a9007a 0x1b413940138056 0xc1c2ce813f0093)) (q (w 0x122010c3f70042 0x2e415e83510b3a 0x40408281b7084e 0x45454282130042) (w 0x7b41538583057e 0x10f4392877f006e 0x1c9c37b851507be 0xc01483a90002))) (q (q (w 0x4c015803d0e22 0x2b9c297846c8043 0x11400581170542 0xc1c2ce8509085e) (w 0x12c14884e311ba 0x26c02e86c100c6 0x1ce43bf8007022a 0xea408883df0dfa)) (q (w 0xf438880030052 0x4c015843d054e 0xea41ef803e8017 0x1c4401480210016) (w 0x5da005c7050e1e 0x1c3c388800b0c32 0x145405f85368017 0x2c009c08b0036)))) (q (q (q (w 0x2c02380218e22 0x1df411540298e22 0x1d8c048826d040e 0x69c094402b87e2) (w 0x1dcc35682db14ba 0x18b431288c50c0a 0x15041538389002a 0x561f880090582)) (q (w 0x67c05b800f0321 0x36409b837d0276 0x9a4283850d042e 0x1ec00a809104da) (w 0x241e182bf0056 0x22c26283f10d92 0xa415380bf0a2a 0xec388800b0036))) (q (q (w 0x2c010858d0e12 0x22c00087790e22 0x145400580210b1a 0x74c388801b017e) (w 0x2c38880210b1a 0x182c23c881a8003 0x1c244a0858d0922 0x6c28a80010016)) (q (w 0xec000817b0e22 0x600082490e0a 0x2004c3550ff5 0x2005c70f15b6) (w 0x2c384400f84a6 0x564fa80008017 0x1c143e8874d0fc1 0x1c3412780e70e26)))))) (q (q (q (q (q (w 0x1ecc005851d0036 0x1c1c000851f0d0a 0x4541ef86e68043 0x428e858f0746) (w 0xf1a014c7070a9e 0x39c382402b8c62 0x2c01080290077 0x428f86850f66)) (q (w 0x4028800f801e 0x1814015848c8043 0x1f2434187950d1e 0x428f86850ee6) (w 0x840008405024a 0x2005c00f0016 0x3c0058021957e 0x224000400b8e1e))) (q (q (w 0x1b0425a8032801f 0x149c39887450072 0x135c00340298002 0x1adc09983eb0c3a) (w 0x1c2440a874d005e 0x428e824f1422 0x6c00587130052 0x2a014c707001e)) (q (w 0xd8c15a8027804e 0xc2015c247080a 0x41f0858b0646 0x2c05e80dd01d2) (w 0x195457b8042805f 0xb84363834b07f6 0x2c015802f0e42 0x1a34308868f0b6e)))) (q (q (q (w 0xa438680010a4e 0x402887070036 0x73a005c00113ea 0x3741038195057e) (w 0x150438687070bb6 0x148c34786050d0a 0x2c00d87090002 0x3cc01d4029802a)) (q (w 0x429186850f66 0xa6014801b0e0e 0x1d52015c79f0001 0x93c576838307de) (w 0x1a0c3b4851d0056 0xf0c291868d0c22 0xa400082a71086 0xb1c273400b8016))) (q (q (w 0x27f2014c0010382 0xd541cd814707de 0x1c1c382851b08ae 0xa400d824f01ce) (w 0x43c05680f50122 0x1ecc34785b70a3a 0x1a0c3ca88210d0a 0xa642580010a3e)) (q (w 0x1c1c38980270e09 0x1ecc014870901ce 0x4005851f0d0a 0x1c1c0048712804f) (w 0x428e800f049e 0x134a004c02700f6 0x3140d585d30b7a 0x208434785e9027a))))) (q (q (q (q (w 0x1dcc341879502c6 0x3e000851f0d0a 0x2ac10581a3028d 0x284455b81c308ae) (w 0x240b18541001e 0x1dcc34785e90c0a 0x1a0c3ca88210d0a 0x26000800b0a3e)) (q (w 0x51a007c0250e05 0x115c06281c70356 0x2aa4028802108a6 0x1dcc34785e90012) (w 0x147c34188210d0a 0x20a000c0010016 0x54000400987f6 0x2e57381ce8003))) (q (q (w 0xbea00ac0010bc5 0xb7c37f40218002 0x41f88a69028a 0xcd401b812e804b) (w 0x9c16f86fc804f 0xc1f880250e82 0x63c03740258002 0x6c4fa800101ae)) (q (w 0x2a140f440278e22 0x6f40538001031e 0x9c00d8515025a 0x86c38340278002) (w 0xae00080de8053 0x48a017c00101f1 0x40af40318002 0xe6000818e8067)))) (q (q (q (w 0x6f201dc0010119 0x409a403d8002 0x10e0008818807f 0x7a2023c0010359) (w 0x40f740498002 0x13600080e28097 0x4e2029c00103f1 0x410a40558002)) (q (w 0x16e00085d080b3 0x8a202ec0010559 0x40c040638002 0x1a6000823a80cb) (w 0x902036c0010479 0x412140738002 0x1de000825480eb 0xa1a03cc0010501))) (q (q (w 0x4144407d8002 0x19e000806680ff 0x12040c0010285 0x414c40058002) (w 0x226000822e8107 0x4b2046c0010489 0x406940978002 0x7e000801e813b)) (q (w 0x9da050c00101ad 0x403740a58002 0x23e000808e80df 0x28a053c00102d9) (w 0x403040a38002 0x18603a874a8003 0x1c1203ac1a900b9 0xb2c0ab40ab804e))))))) (q (q (q (q (q (q (w 0xf4036804d0112 0x6c05280a100de 0x1be03a816e809b 0x17203ac9f50099) (w 0x287c0cf405d8582 0xf402c8007031a 0x11451d8538814b 0x44c051834907da)) (q (w 0x6c04f8493009e 0x1340f081eb0d8a 0x1ec040800a808b 0xf45128041027e) (w 0x13400d8037003e 0xcc01f80a48017 0x16d42f9807b0102 0x73c09f87930b96))) (q (q (w 0x10c022800b057e 0x13401e80270762 0x1d1c3a5801b003e 0x2b9c004403380ea) (w 0x16c403d8001022a 0x6c00f8005007a 0x1d1a000c033009a 0x6019800100c2)) (q (w 0x4fc0b781a900b9 0x78c16c82bf039e 0x148434786050b9a 0x6c00f803d0cc2) (w 0x8a019c04d03da 0x5cc15f866b0af6 0x1cd41d8800b1296 0x1d2c0f6801f004e)))) (q (q (q (w 0xcc3a184af009a 0x8e000801b000a 0x2c15f81150011 0x14019874b0046) (w 0x13400081ed0036 0x174c02d8ab68003 0x1814502806b03c6 0x13400f85230d1e)) (q (w 0x1c44000801b048e 0x11c0348ae68003 0x6c04b809f000b 0x12000c7070002) (w 0x2002c01b012e 0x1a000c0ab12ce 0x1404d809500da 0x6c0008097007a))) (q (q (w 0xec04e802a8003 0x1c0178ae6800b 0xf404f805904da 0x2605380a10a36) (w 0x2e000801b021a 0x8e03c804b000d 0x2e383800b0e11 0x12c0118ae702ad)) (q (w 0x2440244023811e 0x274444402780f6 0x29c04480530092 0x9aa015c51301fa) (w 0x28e2017c0d90596 0xb2c13440338072 0x2a1403180a101b2 0x1c4a01dc03d000a))))) (q (q (q (q (w 0xe0400780a10046 0xb4050808c8047 0x1d2c380800b0702 0x8e005884b0046) (w 0x622016c79f0015 0xdfc27f8a550152 0x1b241e183af06f2 0x18c01880c7053a)) (q (w 0x2c1c080050072 0xfe00080a1007a 0xfc38f87a702f1 0xb43a38701021e) (w 0x212c011854f0b22 0x2a011c00b07e2 0xb2c031403f9592 0xf428a8579007a))) (q (q (w 0xc1f887030e8a 0x2c07e808d01fa 0x4aa020c023007e 0x1c4c38e86f50a2a) (w 0xe04014803f0082 0x10601180fd0016 0x1600080050065 0x14a4063845f10fd)) (q (w 0x1404002806300aa 0x22c2a780fd09fe 0x6a002c0010072 0x6a017c063005e) (w 0x3f4002802f007a 0x104011870f0016 0xbe02b86f4800b 0xf1402f80270ec1)))) (q (q (q (w 0x1454013c70507e2 0x2c07e810f005e 0x8c020803f000a 0x8e0168710800b) (w 0xb608780930015 0x25c01b8b4f00f9 0x43c1f887030a2a 0xcc01080248067)) (q (w 0x8c002800b005a 0x7544c286b68043 0x5c15f826b0396 0x2443d68011001a) (w 0x154024829d01ee 0xe403980630062 0x6c01e8515012e 0x1400583f1021e))) (q (q (w 0x401085410046 0x145404b8026800b 0x2c564810f005e 0x14011800b006a) (w 0x360078700800b 0x541f887ed0e95 0x142628595003e 0x2c1c0803f001a)) (q (w 0x34557871e801b 0x3600583f10436 0x3e000854f13d1 0x1c42008c0010e15) (w 0x360068005001e 0x40018a910e71 0xe040338018801f 0x3400284c50016)))))) (q (q (q (q (w 0x1fc18140158002 0x1c420440178006 0x1bf403983350236 0xfc4007810f1522) (w 0x3400a803f0006 0xc02007c00b000a 0x14006851d0052 0x56007800b0702)) (q (w 0xe0401f83ab002d 0x164c007800d0016 0x1426280150a9e 0x4fc22b40058e12) (w 0x25c01e809104de 0x10ca005c8210a2a 0x2643ea807701ba 0x23c032800706ba))) (q (q (w 0xf428d80a1014e 0x2438140078002 0x1e0218006801b 0x1c1c4fa80090035) (w 0x1c4408a814e801f 0x1c1c007800507f6 0x28400d400f8e1e 0x1c1401d801a802b)) (q (w 0x1c4400a800f0f92 0x4a00ac71113ea 0x4e00280150b1a 0x21c4a0800b0c11) (w 0xc3868011001e 0x25c09387050026 0x6c00a8515000a 0x1c006400b8e1e)))) (q (q (q (w 0x17340374007848e 0x73c290813f0d1e 0x17dc16c82bf0582 0x2c00381ed03c6) (w 0x1e7400d801f007a 0x27a400540078e22 0x4003800d8a9e 0x21408a81a4801f)) (q (w 0x122400483fb066e 0x153c2c7800f0e7a 0x1314002801b000e 0xaa003c0010016) (w 0xe9c00d808301fe 0x131400280070006 0x1e38380010016 0x26000800d00a2))) (q (w 0x1c42005c2cf0015 0x7438940098012 0x25c00380050436 0x1c2c005801b0012) (w 0x24001870d0002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  intro h12 h14 h15 h28 h32 h33 h36 h44 h52 h58 h59 h63 h64 h78 h96 h100 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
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
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u39 := (R u37 (R u33 Z1878 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u79 := (R u33 (R Z3967 u15 15) 33)
  have u17 := (R u33 Z3989 33)
  have u81 := (R u33 Z3991 33)
  have u53 := (R u33 Z4091 33)
  have u117 := (R u33 Z4092 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have good : Claims4 f s2695898 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z1227,(R u79 Z2426 79),Z3617⟩,⟨(R u78 Z491 78),(R (R Z1446 u76 76) u96 96),(R Z2696 u100 100),Z3854⟩,⟨(R u79 Z773 79),(R u101 Z1889 101),(R u121 Z2938 121),Z4062⟩,⟨Z1030,Z2170,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z1030⟩⟩,⟨⟨(R u65 Z118 65),Z1293,Z2478,Z3715⟩,⟨Z558,(R u32 Z1504 32),Z2797,Z3879⟩,⟨(R (R Z904 u2 2) u17 17),(R u101 Z1987 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4122⟩,⟨Z1076,Z2222,Z3337,Z1076⟩⟩,⟨⟨(R u78 Z284 78),(R Z1338 u122 122),Z2580,Z3761⟩,⟨(R u78 Z701 78),(R u63 (R u32 Z1557 32) 63),(R (R Z2856 u117 117) u127 127),Z3911⟩,⟨Z941,Z2046,(R u63 (R u57 Z3106 57) 63),Z4150⟩,⟨(R u21 Z1130 21),Z2325,Z3505,(R u21 Z1130 21)⟩⟩,⟨⟨Z400,Z1375,Z2641,Z3811⟩,⟨(R u78 Z723 78),Z1757,Z2894,(R u33 Z4036 33)⟩,⟨(R Z983 u81 81),(R Z2112 u97 97),Z3186,(R Z983 u81 81)⟩,⟨Z1182,Z2369,Z3564,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u57 Z1239 57),(R (R Z2460 u44 44) u64 64),Z3652⟩,⟨(R u78 Z503 78),(R u21 Z1462 21),Z2764,Z3861⟩,⟨Z777,(R u101 Z1932 101),(R u121 Z2942 121),(R u33 Z4085 33)⟩,⟨Z1037,(R (R (R Z2195 u35 35) u44 44) u59 59),Z3302,Z1037⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1310 u28 28) u58 58),Z2484,Z3721⟩,⟨(R u12 Z570 12),(R u32 Z1515 32),(R Z2803 u117 117),Z3883⟩,⟨Z923,(R u101 Z1997 101),Z3084,Z4129⟩,⟨(R u21 Z1081 21),Z2261,Z3397,(R u21 Z1081 21)⟩⟩,⟨⟨(R u78 Z293 78),Z1352,(R Z2589 u122 122),Z3775⟩,⟨(R u78 Z705 78),(R u79 Z1591 79),Z2863,Z4017⟩,⟨(R (R Z959 u3 3) u17 17),Z2053,(R u121 Z3138 121),Z4163⟩,⟨(R u21 Z1144 21),(R (R (R Z2353 u14 14) u38 38) u45 45),Z3512,(R u21 Z1144 21)⟩⟩,⟨⟨Z404,Z1388,Z2645,Z3825⟩,⟨(R u79 Z756 79),Z1808,Z2902,Z4042⟩,⟨Z992,(R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58),Z3198,Z992⟩,⟨(R u32 Z1197 32),(R u78 Z2373 78),Z3570,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z1265 121),Z2466,Z3658⟩,⟨Z512,(R u85 Z1484 85),(R (R Z2777 u38 38) u53 53),Z3866⟩,⟨(R u32 Z797 32),(R u101 Z1936 101),(R u121 Z3027 121),(R u33 Z4097 33)⟩,⟨Z1041,Z2201,(R (R Z3313 u96 96) u127 127),Z1041⟩⟩,⟨⟨(R u12 Z158 12),Z1315,(R u121 Z2516 121),Z3747⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1533,(R u63 Z2815 63),Z3900⟩,⟨Z927,Z2009,Z3097,Z4134⟩,⟨(R u85 Z1104 85),(R (R Z2275 u76 76) u100 100),Z3434,(R u85 Z1104 85)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1364 u28 28) u59 59),Z2594,Z3782⟩,⟨(R u78 Z709 78),(R u32 Z1609 32),(R (R Z2881 u52 52) u64 64),Z4024⟩,⟨Z969,(R Z2060 u100 100),Z3166,Z969⟩,⟨(R u85 Z1159 85),Z2358,Z3519,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z441 65),Z1392,Z2677,Z3829⟩,⟨(R u79 Z762 79),(R (R Z1813 u97 97) u100 100),Z2909,Z4048⟩,⟨(R (R Z1013 u28 28) u52 52),Z2154,(R Z3207 u122 122),(R (R Z1013 u28 28) u52 52)⟩,⟨(R u32 Z1202 32),(R u63 Z2388 63),Z3577,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u121 Z1277 121),Z2473,Z3708⟩,⟨Z554,(R u85 Z1493 85),Z2793,Z3875⟩,⟨(R u78 Z818 78),(R u101 Z1941 101),(R u121 Z3040 121),Z4116⟩,⟨(R u85 Z1060 85),Z2218,Z3328,(R u85 Z1060 85)⟩⟩,⟨⟨Z173,Z1326,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3756⟩,⟨(R u79 (R u78 Z648 78) 79),(R u78 Z1545 78),Z2839,Z3907⟩,⟨(R Z931 u81 81),(R u36 Z2030 36),(R Z3101 u122 122),Z4141⟩,⟨(R u85 Z1109 85),(R u101 Z2316 101),Z3496,(R u85 Z1109 85)⟩⟩,⟨⟨Z372,Z1370,(R (R (R Z2619 u35 35) u52 52) u59 59),Z3787⟩,⟨(R u78 Z719 78),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z2885 u52 52) u64 64),Z4030⟩,⟨Z979,(R u121 Z2100 121),(R (R Z3179 u58 58) u64 64),Z979⟩,⟨(R u85 Z1169 85),(R u78 Z2365 78),Z3545,(R u85 Z1169 85)⟩⟩,⟨⟨Z455,Z1429,Z2684,Z3833⟩,⟨(R u79 Z766 79),(R (R u36 (R (R Z1841 u34 34) u35 35) 36) u52 52),(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59),Z4056⟩,⟨Z1017,(R Z2166 u122 122),(R u63 Z3226 63),Z1017⟩,⟨Z1218,Z2413,Z3613,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1229 u96 96),(R Z2429 u127 127),Z3618⟩,⟨(R u78 Z492 78),(R u21 Z1452 21),(R Z2698 u100 100),Z3858⟩,⟨(R u79 Z774 79),(R u101 Z1891 101),(R u121 Z2939 121),Z4063⟩,⟨Z1033,(R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z1033⟩⟩,⟨⟨(R u65 Z126 65),Z1294,Z2480,Z3716⟩,⟨(R Z562 u76 76),Z1507,Z2798,Z3880⟩,⟨Z920,(R u101 Z1988 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4124⟩,⟨(R u21 Z1077 21),Z2250,Z3339,(R u21 Z1077 21)⟩⟩,⟨⟨(R u78 Z287 78),(R Z1339 u122 122),Z2583,Z3762⟩,⟨(R u78 Z702 78),(R u32 Z1558 32),(R (R Z2858 u117 117) u127 127),Z3914⟩,⟨Z943,Z2047,(R u57 Z3112 57),Z4151⟩,⟨(R u21 Z1131 21),Z2329,Z3508,(R u21 Z1131 21)⟩⟩,⟨⟨Z401,Z1378,Z2642,Z3817⟩,⟨(R u79 Z751 79),Z1758,Z2897,Z4039⟩,⟨(R Z985 u81 81),Z2117,Z3188,(R Z985 u81 81)⟩,⟨(R u32 Z1187 32),(R u78 Z2370 78),Z3566,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1242 57),(R (R Z2461 u44 44) u64 64),Z3653⟩,⟨(R u78 Z504 78),(R u85 Z1475 85),Z2766,Z3862⟩,⟨(R u32 (R u12 Z794 12) 32),(R u101 Z1933 101),(R u121 Z2943 121),(R u33 Z4087 33)⟩,⟨Z1038,(R (R (R Z2196 u35 35) u41 41) u59 59),Z3304,Z1038⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1311 u28 28) u58 58),Z2485,Z3722⟩,⟨(R u12 Z576 12),Z1518,(R Z2804 u117 117),Z3884⟩,⟨Z924,(R u101 Z1998 101),Z3088,Z4130⟩,⟨(R u21 Z1083 21),(R (R Z2271 u76 76) u100 100),Z3418,(R u21 Z1083 21)⟩⟩,⟨⟨(R u79 Z331 79),Z1355,(R Z2591 u122 122),Z3776⟩,⟨(R u78 Z706 78),(R u79 Z1596 79),Z2869,Z4018⟩,⟨(R (R Z962 u3 3) u17 17),Z2057,(R u121 Z3150 121),Z4165⟩,⟨(R u85 Z1156 85),(R (R (R Z2354 u14 14) u38 38) u45 45),Z3514,(R u85 Z1156 85)⟩⟩,⟨⟨Z405,Z1389,Z2646,Z3826⟩,⟨(R u79 Z757 79),Z1809,Z2906,Z4043⟩,⟨Z1001,(R (R (R Z2143 u34 34) u44 44) u58 58),Z3199,Z1001⟩,⟨(R u32 Z1199 32),(R u78 Z2374 78),Z3572,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z1268 121),Z2467,Z3660⟩,⟨(R u12 Z522 12),(R u85 Z1487 85),Z2790,Z3868⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1937 101),(R u121 Z3028 121),(R u33 Z4099 33)⟩,⟨(R u21 Z1044 21),Z2205,(R (R Z3314 u96 96) u127 127),(R u21 Z1044 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1316,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3749⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R u78 Z1536 78),(R u63 Z2824 63),Z3901⟩,⟨Z928,Z2011,Z3098,Z4137⟩,⟨(R u85 Z1106 85),(R u101 Z2307 101),Z3436,(R u85 Z1106 85)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z1365 u28 28) u59 59),(R (R (R (R Z2615 u35 35) u49 49) u52 52) u59 59),Z3783⟩,⟨(R u78 Z712 78),(R u32 Z1614 32),(R Z2882 u52 52),Z4025⟩,⟨Z970,(R Z2062 u100 100),Z3167,Z970⟩,⟨(R u85 Z1166 85),(R u78 Z2359 78),Z3521,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z447 65),Z1393,Z2678,Z3830⟩,⟨(R u79 Z763 79),(R (R Z1814 u97 97) u100 100),Z2910,(R u33 Z4051 33)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2156,(R Z3209 u122 122),(R (R Z1014 u28 28) u52 52)⟩,⟨Z1205,(R (R (R Z2404 u15 15) u39 39) u45 45),Z3578,Z1205⟩⟩⟩,⟨⟨⟨Z87,(R u121 Z1280 121),Z2474,Z3710⟩,⟨(R u79 Z555 79),Z1496,Z2794,Z3876⟩,⟨Z883,Z1957,(R u121 Z3041 121),Z4117⟩,⟨(R u85 Z1062 85),Z2219,Z3331,(R u85 Z1062 85)⟩⟩,⟨⟨Z179,Z1328,(R (R (R (R Z2565 u34 34) u49 49) u52 52) u58 58),Z3758⟩,⟨(R u78 Z650 78),(R u78 Z1546 78),Z2842,Z3908⟩,⟨(R Z932 u81 81),Z2031,(R Z3102 u122 122),Z4144⟩,⟨(R u85 Z1111 85),(R u101 Z2317 101),Z3500,(R u85 Z1111 85)⟩⟩,⟨⟨Z379,Z1372,Z2630,Z3789⟩,⟨(R u78 Z720 78),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2887,Z4031⟩,⟨Z980,(R u121 Z2102 121),(R (R Z3180 u58 58) u64 64),Z980⟩,⟨(R u85 Z1170 85),Z2366,Z3557,(R u85 Z1170 85)⟩⟩,⟨⟨Z459,Z1435,Z2686,Z3835⟩,⟨(R u79 Z770 79),(R (R (R u36 (R (R Z1842 u34 34) u35 35) 36) u44 44) u52 52),(R u121 Z2935 121),Z4057⟩,⟨Z1020,(R Z2167 u122 122),(R u63 Z3227 63),Z1020⟩,⟨Z1220,(R u79 Z2415 79),Z3614,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1230 u96 96),Z2435,Z3619⟩,⟨Z495,(R u21 Z1456 21),(R Z2699 u100 100),Z3859⟩,⟨(R u79 Z775 79),(R u101 Z1895 101),(R u121 Z2940 121),(R u33 Z4081 33)⟩,⟨Z1035,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z1035⟩⟩,⟨⟨(R u65 Z127 65),Z1296,Z2482,Z3718⟩,⟨(R u12 Z566 12),(R u32 Z1511 32),Z2799,Z3881⟩,⟨Z921,(R u101 Z1995 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4125⟩,⟨(R u21 Z1078 21),Z2252,Z3341,(R u21 Z1078 21)⟩⟩,⟨⟨(R u78 Z288 78),(R Z1340 u122 122),Z2586,Z3763⟩,⟨(R u78 Z703 78),(R u63 (R u32 Z1560 32) 63),Z2859,Z3915⟩,⟨Z945,Z2051,(R u63 (R u57 Z3118 57) 63),Z4152⟩,⟨(R u21 Z1133 21),Z2341,Z3509,(R u21 Z1133 21)⟩⟩,⟨⟨Z402,Z1381,Z2643,Z3820⟩,⟨(R u79 Z753 79),(R (R Z1760 u97 97) u100 100),Z2898,Z4040⟩,⟨Z989,(R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58),Z3192,Z989⟩,⟨(R u32 Z1191 32),(R u78 Z2371 78),Z3568,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z1248 57),Z2462,Z3654⟩,⟨Z505,(R u85 Z1481 85),Z2768,Z3863⟩,⟨(R u12 Z795 12),(R u101 Z1934 101),(R u121 Z2944 121),(R u33 Z4089 33)⟩,⟨Z1039,Z2198,Z3307,Z1039⟩⟩,⟨⟨Z139,(R (R Z1312 u28 28) u58 58),Z2486,Z3724⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),(R Z1525 u14 14),Z2806,Z3885⟩,⟨Z925,(R u101 Z1999 101),Z3095,Z4131⟩,⟨(R u21 Z1085 21),(R (R Z2273 u76 76) u100 100),Z3432,(R u21 Z1085 21)⟩⟩,⟨⟨(R u79 Z334 79),Z1358,(R Z2592 u122 122),Z3778⟩,⟨(R u78 Z707 78),(R (R Z1601 u96 96) u127 127),Z2875,(R u33 Z4020 33)⟩,⟨Z967,(R Z2058 u100 100),(R (R Z3155 u117 117) u127 127),Z967⟩,⟨(R u85 Z1157 85),(R (R Z2355 u14 14) u38 38),Z3515,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z434 65),Z1390,Z2674,Z3827⟩,⟨(R u79 Z759 79),Z1810,Z2907,Z4046⟩,⟨(R Z1010 u28 28),Z2144,(R Z3205 u122 122),(R Z1010 u28 28)⟩,⟨(R u32 Z1200 32),(R u78 Z2375 78),Z3574,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u121 Z1271 121),Z2469,Z3694⟩,⟨(R u79 Z550 79),(R u85 Z1488 85),Z2791,Z3873⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1938 101),(R u121 Z3029 121),Z4114⟩,⟨(R u21 Z1046 21),Z2211,(R (R Z3315 u96 96) u127 127),(R u21 Z1046 21)⟩⟩,⟨⟨(R u36 Z160 36),Z1319,Z2541,Z3750⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1543 78),(R (R Z2829 u39 39) u53 53),Z3902⟩,⟨Z929,(R u36 Z2028 36),(R Z3099 u122 122),Z4138⟩,⟨(R u85 Z1107 85),(R u101 Z2310 101),Z3437,(R u85 Z1107 85)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1366 u28 28) u59 59),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3784⟩,⟨(R u78 Z715 78),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2883 u64 64),Z4026⟩,⟨Z971,(R u121 Z2093 121),Z3168,Z971⟩,⟨(R u85 Z1167 85),Z2361,Z3524,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z449 65),Z1422,Z2680,Z3831⟩,⟨(R u79 Z764 79),(R (R (R u36 (R (R Z1839 u34 34) u35 35) 36) u44 44) u52 52),Z2911,Z4054⟩,⟨(R (R Z1015 u28 28) u52 52),Z2158,(R Z3210 u122 122),(R (R Z1015 u28 28) u52 52)⟩,⟨Z1214,Z2409,Z3579,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1282 u81 81),Z2475,Z3712⟩,⟨(R u79 Z556 79),Z1500,Z2795,Z3877⟩,⟨Z898,(R u101 Z1985 101),Z3052,Z4120⟩,⟨(R u85 Z1066 85),Z2220,Z3333,(R u85 Z1066 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z1336 u122 122),(R (R (R Z2567 u34 34) u52 52) u58 58),Z3759⟩,⟨(R u78 Z651 78),(R Z1548 u96 96),Z2851,Z3909⟩,⟨(R Z934 u81 81),(R (R Z2035 u38 38) u39 39),(R Z3104 u122 122),Z4145⟩,⟨(R u85 Z1112 85),(R u101 Z2320 101),Z3501,(R u85 Z1112 85)⟩⟩,⟨⟨Z389,Z1373,Z2636,Z3791⟩,⟨(R u78 Z721 78),Z1755,Z2888,Z4032⟩,⟨Z981,(R u121 Z2106 121),(R (R Z3181 u58 58) u64 64),Z981⟩,⟨(R u85 Z1171 85),Z2367,Z3559,(R u85 Z1171 85)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z1441 u76 76) u96 96),Z2688,Z3839⟩,⟨(R u79 Z771 79),(R (R (R u36 (R Z1843 u35 35) 36) u44 44) u52 52),(R u121 Z2936 121),Z4058⟩,⟨Z1021,(R Z2168 u122 122),(R u63 Z3231 63),Z1021⟩,⟨Z1221,(R u79 Z2417 79),Z3615,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1235,(R (R Z2458 u44 44) u64 64),Z3620⟩,⟨(R u78 Z502 78),(R u21 Z1458 21),Z2753,Z3860⟩,⟨(R u79 Z776 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2941 121),(R u33 Z4083 33)⟩,⟨Z1036,(R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59),Z3301,Z1036⟩⟩,⟨⟨(R u65 Z128 65),Z1305,Z2483,Z3719⟩,⟨(R u12 Z567 12),(R u32 Z1513 32),(R Z2802 u117 117),Z3882⟩,⟨Z922,(R u101 Z1996 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4126⟩,⟨(R u21 Z1080 21),Z2255,Z3378,(R u21 Z1080 21)⟩⟩,⟨⟨Z289,Z1341,(R Z2588 u122 122),Z3764⟩,⟨(R u78 Z704 78),(R u63 (R u32 Z1562 32) 63),Z2862,Z3916⟩,⟨(R (R Z957 u3 3) u17 17),Z2052,(R u121 Z3137 121),Z4162⟩,⟨(R u21 Z1142 21),(R (R (R Z2351 u14 14) u38 38) u45 45),Z3510,(R u21 Z1142 21)⟩⟩,⟨⟨Z403,Z1385,Z2644,Z3823⟩,⟨(R u79 Z754 79),(R (R Z1761 u97 97) u100 100),Z2900,Z4041⟩,⟨Z990,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3193,Z990⟩,⟨(R u32 Z1193 32),Z2372,Z3569,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1256 u9 9) u17 17),Z2465,Z3656⟩,⟨(R Z509 u76 76),(R u85 Z1482 85),Z2771,Z3864⟩,⟨(R u32 (R u12 Z796 12) 32),(R u101 Z1935 101),(R (R u121 Z2945 121) u122 122),(R u33 Z4095 33)⟩,⟨Z1040,Z2200,(R (R Z3312 u96 96) u127 127),Z1040⟩⟩,⟨⟨Z141,(R (R Z1314 u28 28) u58 58),Z2487,Z3742⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u78 Z1532 78),(R u63 Z2811 63),Z3886⟩,⟨Z926,(R u101 Z2000 101),Z3096,Z4133⟩,⟨(R u85 Z1103 85),(R (R Z2274 u76 76) u100 100),Z3433,(R u85 Z1103 85)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1363 u28 28) u59 59),(R Z2593 u122 122),Z3780⟩,⟨(R u78 Z708 78),(R u32 Z1608 32),(R (R Z2880 u52 52) u64 64),Z4023⟩,⟨Z968,(R Z2059 u100 100),Z3158,Z968⟩,⟨(R u85 Z1158 85),Z2356,Z3517,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z437 65),Z1391,Z2675,Z3828⟩,⟨(R u79 Z761 79),Z1811,Z2908,Z4047⟩,⟨(R (R Z1011 u28 28) u52 52),Z2145,(R Z3206 u122 122),(R (R Z1011 u28 28) u52 52)⟩,⟨Z1201,Z2382,Z3575,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u121 Z1274 121),Z2471,Z3707⟩,⟨(R u79 Z551 79),(R u85 Z1490 85),Z2792,Z3874⟩,⟨(R u79 Z812 79),(R u101 Z1939 101),(R u121 Z3039 121),Z4115⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2217,Z3318,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1325,(R (R (R (R Z2562 u34 34) u49 49) u52 52) u58 58),Z3752⟩,⟨(R u79 (R u78 Z647 78) 79),Z1544,Z2838,(R u33 Z3904 33)⟩,⟨(R Z930 u81 81),(R u36 Z2029 36),(R Z3100 u122 122),Z4139⟩,⟨(R u85 Z1108 85),(R u101 Z2313 101),Z3439,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1369,(R (R (R (R Z2618 u35 35) u49 49) u52 52) u59 59),Z3786⟩,⟨(R u78 Z718 78),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R Z2884 u52 52) u64 64),Z4027⟩,⟨Z972,(R u121 Z2096 121),Z3178,Z972⟩,⟨(R u85 Z1168 85),(R u78 Z2362 78),Z3525,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z450 65),Z1424,Z2682,Z3832⟩,⟨(R u79 Z765 79),(R (R u36 (R (R Z1840 u34 34) u35 35) 36) u44 44),(R u57 Z2925 57),Z4055⟩,⟨Z1016,(R Z2164 u122 122),(R u63 Z3225 63),Z1016⟩,⟨Z1215,(R u79 Z2412 79),Z3598,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1288,Z2477,Z3713⟩,⟨(R u79 Z557 79),(R u32 Z1501 32),Z2796,Z3878⟩,⟨Z901,(R u101 Z1986 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4121⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2221,Z3335,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R (R (R (R Z272 u2 2) u5 5) u14 14) u38 38),(R Z1337 u122 122),Z2579,Z3760⟩,⟨(R u78 Z698 78),Z1553,(R (R Z2854 u117 117) u127 127),Z3910⟩,⟨Z936,Z2045,Z3105,Z4146⟩,⟨Z1128,(R u101 Z2322 101),Z3503,Z1128⟩⟩,⟨⟨Z393,Z1374,Z2639,Z3792⟩,⟨(R u78 Z722 78),Z1756,Z2889,Z4034⟩,⟨Z982,(R u121 Z2109 121),(R (R Z3184 u58 58) u64 64),Z982⟩,⟨Z1180,(R u78 Z2368 78),Z3563,Z1180⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u14 14),(R (R Z1445 u76 76) u96 96),Z2691,Z3840⟩,⟨(R u79 Z772 79),(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),(R u121 Z2937 121),Z4061⟩,⟨Z1023,(R Z2169 u122 122),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z1023⟩,⟨Z1224,(R u79 Z2421 79),Z3616,Z1224⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
