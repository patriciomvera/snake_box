import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2614025 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 876579) (lf 57349) (lf 57349)) (lf 11342749833) (lf 6107619411) (lf 69827243663455)) (node (node (lf 110512261111943) (lf 116561655005256) (lf 110512261111943) (lf 110512261111943)) (lf 99517749035156) (lf 6376087635) (lf 3440925)) (node (lf 117110136283269) (lf 11953868503918561476612) (lf 53332689952801) (lf 3293515)) (node (lf 14899429518) (lf 5436448837) (lf 110620845065368920025317422) (lf 3416479))) (node (node (node (lf 1409359877) (lf 117659019165736) (lf 1409359877) (lf 1409359877)) (lf 4094009381) (lf 121510599237781) (lf 2089185)) (node (node (lf 112161729912964) (lf 138552693194836) (lf 112161729912964) (lf 112161729912964)) (lf 2039991) (lf 53332555816989) (lf 3506473)) (node (lf 10268893319) (lf 56629748359175) (lf 129757540286628) (lf 3539287)) (node (lf 1859747) (lf 13758931085) (lf 62129454063665) (lf 10200776728))) (node (node (node (lf 7231862348606289805445) (lf 15772057652) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452263) (lf 118211661586583) (lf 3293443)) (node (node (lf 1812111379) (lf 131956831289446) (lf 1812111379) (lf 1812111379)) (lf 8254906427) (lf 139103322218709) (lf 3359031)) (node (lf 1261021641035644936) (lf 8486430125394151096454) (lf 57731273269289) (lf 3228003)) (node (lf 25841275035655) (lf 14966972615) (lf 679987) (lf 138548666662936))) (node (node (node (lf 1122313) (lf 138550679928886) (lf 1122313) (lf 1122313)) (lf 12148170899) (lf 123709622493385) (lf 3227925)) (node (node (lf 46732801122323) (lf 139654889193596) (lf 46732801122323) (lf 46732801122323)) (lf 69823216672815) (lf 12913288357382577635406) (lf 3227973)) (node (lf 14698373275) (lf 936859236700815496) (lf 16980517101) (lf 3375473)) (node (lf 8486285992611741450374) (lf 62128917192721) (lf 16980598971) (lf 17046683676)))) (node (node (node (node (lf 1106053) (lf 16107462768) (lf 1106053) (lf 1106053)) (lf 10994736881380318609442) (lf 14295916691) (lf 1720444884831944766)) (node (node (lf 110511187370117) (lf 13422649416) (lf 110511187370117) (lf 110511187370117)) (lf 34638307581975) (lf 14967087323) (lf 3244321)) (node (lf 1237015) (lf 117111478853765) (lf 12986944728738600452128) (lf 3359055)) (node (lf 53328528777241) (lf 6241755205) (lf 140203773452495) (lf 3539325))) (node (node (node (lf 2483200005) (lf 131952670539816) (lf 2483200005) (lf 2483200005)) (lf 7315234829) (lf 972894631594852500) (lf 2072801)) (node (node (lf 11745222791) (lf 14362173526) (lf 11745222791) (lf 11745222791)) (lf 1482905) (lf 68725987057749) (lf 3244331)) (node (lf 118209782145171) (lf 98531217785703672605851654) (lf 13208364209916567371814) (lf 3490139)) (node (lf 29140078338053) (lf 8707854109071898083468) (lf 13577312605488510795824) (lf 98966247473176))) (node (node (node (lf 2617434119) (lf 139650057355316) (lf 2617434119) (lf 2617434119)) (lf 26941055115281) (lf 999917878962077846) (lf 3449251)) (node (node (lf 10403094675) (lf 16107044971) (lf 10403094675) (lf 10403094675)) (lf 16845856923) (lf 1135030266232520908) (lf 3506487)) (node (lf 10268893321) (lf 40136939708425) (lf 876643) (lf 3408231)) (node (lf 56627600613383) (lf 16040714383) (lf 1859795) (lf 12080021532))) (node (node (node (lf 22541666164741) (lf 14362001475) (lf 22541666164741) (lf 22541666164741)) (lf 6863008549520194945170) (lf 119311307448473) (lf 3375385)) (node (lf 29138736029701) (lf 581699) (lf 15101321431) (lf 3293511)) (node (lf 33537051025429) (lf 745549) (lf 16980484269) (lf 3482023)) (node (lf 22542605918217) (lf 123709085573265) (lf 9372081034554964132026) (lf 12080930868)))) (node (node (node (node (lf 1204359) (lf 16912769148) (lf 1204359) (lf 1204359)) (lf 1925293) (lf 51132995624981) (lf 17114816735)) (node (node (lf 110512261243017) (lf 138551887888456) (lf 110512261243017) (lf 110512261243017)) (lf 1396149973036613654) (lf 16846151899) (lf 3227941)) (node (lf 47830433718279) (lf 13758931077) (lf 15101272273) (lf 3473749)) (node (lf 1297089471455658000) (lf 7315496973) (lf 8855513644349823500462) (lf 3441023))) (node (node (node (lf 10000343173) (lf 100067638165556) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 52232641470535) (lf 1974497)) (node (node (lf 82209907429036952849055752) (lf 139652339056726) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1384601) (lf 68725987057693) (lf 3178801)) (node (lf 118209782145159) (lf 113812943986823) (lf 131407143297191) (lf 3318163)) (node (lf 12148088997) (lf 7449731143) (lf 16175194321) (lf 116558433779736))) (node (node (node (lf 11208302727) (lf 116560447045686) (lf 11208302727) (lf 11208302727)) (lf 11216124826914795126800) (lf 136903762043093) (lf 3178761)) (node (node (lf 12013756563) (lf 16913358972) (lf 12013756563) (lf 12013756563)) (lf 68723570860061) (lf 69825498701915) (lf 3277117)) (node (lf 972861642219094152) (lf 12101532526851584983048) (lf 1925347) (lf 3539303)) (node (lf 88859811120685952352403462) (lf 62128917192783) (lf 2040025) (lf 14227767324))) (node (node (node (lf 40133852274697) (lf 16107044931) (lf 40133852274697) (lf 40133852274697)) (lf 11363464594523139899412) (lf 136903761928345) (lf 3490073)) (node (lf 46732801187861) (lf 1630403) (lf 17114587355) (lf 3424585)) (node (lf 51131384602653) (lf 1679555) (lf 69826572574823) (lf 3424627)) (node (lf 57727112224777) (lf 132506252353737) (lf 1711436586065690716) (lf 1597603)))) (node (node (node (node (lf 1597587) (lf 100066832859176) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 1531274456545771540) (lf 2089213)) (node (node (lf 9887797121270329483268) (lf 126458065109076) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1499317) (lf 9224371956933029675162) (lf 3375401)) (node (lf 10256777027746147745798) (lf 47834058006599) (lf 1892579) (lf 3408215)) (node (lf 811043) (lf 15906513101) (lf 62129856946257) (lf 83572547584016))) (node (node (node (lf 11074117765) (lf 117659824472116) (lf 11074117765) (lf 11074117765)) (lf 4228243495) (lf 1540282755446358038) (lf 3195139)) (node (node (lf 114358941237388) (lf 16644833376) (lf 114358941237388) (lf 114358941237388)) (lf 1531963) (lf 105180088500219139439820828) (lf 3424565)) (node (lf 13745439023113) (lf 127008023109831) (lf 130857387475110) (lf 3473761)) (node (lf 12148056197) (lf 100949364644900102929432590) (lf 1007699) (lf 10201423896))) (node (node (node (lf 11208417415) (lf 12214689846) (lf 11208417415) (lf 11208417415)) (lf 3557187603) (lf 123709622509721) (lf 3457297)) (node (node (lf 15944596496403) (lf 138554572243056) (lf 15944596496403) (lf 15944596496403)) (lf 68723570745373) (lf 69825364451415) (lf 3309887)) (node (lf 1270064576834273307) (lf 110514274869385) (lf 68727060930605) (lf 3162479)) (node (lf 127005875364007) (lf 62128917192781) (lf 8389615675) (lf 876572))) (node (node (node (lf 84122371432583) (lf 16912449603) (lf 84122371432583) (lf 84122371432583)) (lf 11363464594523139899412) (lf 1794139) (lf 3277083)) (node (lf 117108257235091) (lf 46734412161093) (lf 17114587343) (lf 3162443)) (node (lf 85837127663781805736230924) (lf 1794255) (lf 69826572574767) (lf 3187075)) (node (lf 10920940892388331929608) (lf 1728595) (lf 1711436585126035516) (lf 15033172003))))) (node (node (node (node (node (lf 286725) (lf 1925155) (lf 286725) (lf 286725)) (lf 92919873962120) (lf 5839151123) (lf 69826438225983)) (node (node (lf 84122371432581) (lf 117661166649416) (lf 84122371432581) (lf 84122371432581)) (lf 1499191) (lf 6376087579) (lf 3490077)) (node (lf 810731505810817156) (lf 117111747322053) (lf 1585320401457348688) (lf 3342667)) (node (lf 14899396750) (lf 6241787981) (lf 110621361574202983892762670) (lf 3441021))) (node (node (node (lf 2483101701) (lf 123156577386536) (lf 2483101701) (lf 2483101701)) (lf 3020201997) (lf 121510330671253) (lf 16980582641)) (node (node (lf 9731956871) (lf 139652204838996) (lf 9731956871) (lf 9731956871)) (lf 16711606441) (lf 68725718605909) (lf 3522857)) (node (lf 14429659287) (lf 56630687948871) (lf 15839297700) (lf 3359067)) (node (lf 1351717) (lf 15906611405) (lf 13577312605488510992464) (lf 10200834072))) (node (node (node (lf 1105927) (lf 131953475846196) (lf 1105927) (lf 1105927)) (lf 16040452239) (lf 999917878962176198) (lf 3326211)) (node (node (lf 1812127763) (lf 16644882534) (lf 1812127763) (lf 1812127763)) (lf 8254873627) (lf 139103053717709) (lf 3408183)) (node (lf 1261025489527685128) (lf 8486466157489704943750) (lf 62129453998121) (lf 3309923)) (node (lf 56628003282983) (lf 16040714439) (lf 1666398938913718322) (lf 139648178307096))) (node (node (node (lf 22541666164743) (lf 139650191573046) (lf 22541666164743) (lf 22541666164743)) (lf 12550856883) (lf 136904298930389) (lf 3277077)) (node (lf 15944596496389) (lf 1432179320012849198) (lf 123710025195735) (lf 3342661)) (node (lf 119859250946194) (lf 972888033719779464) (lf 16175177933) (lf 3408241)) (node (lf 8486322024707295297670) (lf 123709085573321) (lf 17114816731) (lf 11274616867)))) (node (node (node (node (lf 1204357) (lf 2031651) (lf 1204357) (lf 1204357)) (lf 1433773) (lf 14698602707) (lf 1720444884026638398)) (node (node (lf 110512261111941) (lf 15772221512) (lf 110512261111941) (lf 110512261111941)) (lf 1396149973036711974) (lf 14832853203) (lf 3277089)) (node (lf 30238247673875) (lf 13490495621) (lf 1585320401457250336) (lf 3375445)) (node (lf 53328528777233) (lf 7315497029) (lf 140203773452463) (lf 3359103))) (node (node (node (lf 4630683653) (lf 16644374568) (lf 4630683653) (lf 4630683653)) (lf 11611185293) (lf 990909030104334484) (lf 16712081633)) (node (node (lf 13892706439) (lf 131955757547606) (lf 13892706439) (lf 13892706439)) (lf 2039989) (lf 53332555767837) (lf 3260715)) (node (lf 12282159239) (lf 98531217821735768159698950) (lf 13208337187768711561254) (lf 3178845)) (node (lf 10773096719422698307588) (lf 6376005711) (lf 13577312605488242360368) (lf 100065759117336))) (node (node (node (lf 4764917767) (lf 12214362166) (lf 4764917767) (lf 4764917767)) (lf 62125695672361) (lf 999917328870719638) (lf 3514795)) (node (node (lf 12013707411) (lf 2031723) (lf 12013707411) (lf 12013707411)) (lf 137451504287898) (lf 1135030266232471756) (lf 3522871)) (node (lf 14563877015) (lf 44535120437257) (lf 1007723) (lf 3424615)) (node (lf 56628540203047) (lf 1712209) (lf 1859763) (lf 12214255644))) (node (node (node (lf 40133852209157) (lf 15033172035) (lf 40133852209157) (lf 40133852209157)) (lf 1482805) (lf 136903762026649) (lf 3408153)) (node (lf 46730922074117) (lf 680003) (lf 15101321423) (lf 3342663)) (node (lf 18143888187405) (lf 745551) (lf 15906480301) (lf 3506545)) (node (lf 57727112241189) (lf 123709085556937) (lf 2072701) (lf 12214255651)))) (node (node (node (node (lf 1335431) (lf 17046683683) (lf 1335431) (lf 1335431)) (lf 1532079) (lf 46734814781461) (lf 140204511707358)) (node (node (lf 6198790635083801870468) (lf 139651399532616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12282388647) (lf 14967070875) (lf 3309861)) (node (lf 47832447000599) (lf 14295801989) (lf 1013431976714764496) (lf 3490133)) (node (lf 303139) (lf 100344827939109294114897932) (lf 9372026984762365821102) (lf 3473791))) (node (node (node (lf 11074084997) (lf 12080144436) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 52232641470487) (lf 1144052860462170336)) (node (node (lf 79724123619464) (lf 126458870415456) (lf 79724123619464) (lf 79724123619464)) (lf 2039977) (lf 68725718556749) (lf 3309873)) (node (lf 7896026202252887867526) (lf 127008023060679) (lf 130857387704518) (lf 3375457)) (node (lf 11342749829) (lf 5302181903) (lf 16175177937) (lf 117657945423896))) (node (node (node (lf 13355786375) (lf 117659958689846) (lf 13355786375) (lf 13355786375)) (lf 1466419) (lf 119311441764505) (lf 3178765)) (node (node (lf 14161240211) (lf 17046683755) (lf 14161240211) (lf 14161240211)) (lf 33538661785629) (lf 53332690001999) (lf 3309885)) (node (lf 1269787) (lf 12101532530700077023240) (lf 2056427) (lf 3178861)) (node (lf 127005338443943) (lf 53331750412305) (lf 2056315) (lf 14362001436))) (node (node (node (lf 40134926016521) (lf 16107724912) (lf 40134926016521) (lf 40134926016521)) (lf 1387141674136125476) (lf 9150593986187843240136) (lf 3522841)) (node (lf 46732801122309) (lf 1728707) (lf 140202699579599) (lf 3457353)) (node (lf 51129237020685) (lf 1794253) (lf 62129856897103) (lf 3506547)) (node (lf 10920688686960707141640) (lf 132505178546321) (lf 1711436586065690684) (lf 13422362659)))) (node (node (node (node (lf 873787397950718084) (lf 11274838056) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 1531270608053633044) (lf 17114800369)) (node (node (lf 112709673787525) (lf 14227955796) (lf 112709673787525) (lf 112709673787525)) (lf 16711606453) (lf 1810525) (lf 3408169)) (node (lf 10256777044238822162438) (lf 56630151028807) (lf 15839543492) (lf 3424599)) (node (lf 1351843) (lf 14027432077) (lf 62129856946225) (lf 100065222246416))) (node (node (node (lf 11074183301) (lf 123157382692916) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 1540278906820018198) (lf 3227907)) (node (node (lf 114358941237384) (lf 138553498501216) (lf 114358941237384) (lf 114358941237384)) (lf 4228358203) (lf 123709890978005) (lf 3473717)) (node (lf 18143619751945) (lf 118211393151111) (lf 1071983720075411622) (lf 3490145)) (node (lf 6641602578041397330052) (lf 14027448519) (lf 1007667) (lf 15771828248))) (node (node (node (lf 13355901063) (lf 15772074038) (lf 13355901063) (lf 13355901063)) (lf 3959873587) (lf 136903762043081) (lf 3358995)) (node (node (lf 29138736029715) (lf 139654083887216) (lf 29138736029715) (lf 29138736029715)) (lf 11658617006051033448476) (lf 69825364418639) (lf 3350935)) (node (lf 1270064576834265106) (lf 119310502125705) (lf 62129722466349) (lf 3211631)) (node (lf 127005338427527) (lf 62128917192777) (lf 8523833435) (lf 16107044892))) (node (node (node (lf 92918464454791) (lf 16913031292) (lf 92918464454791) (lf 92918464454791)) (lf 1387141674136010772) (lf 6376104027) (lf 3293467)) (node (lf 117110136283283) (lf 42336097181701) (lf 9371954918371161194702) (lf 3195211)) (node (lf 10335993998) (lf 1794243) (lf 69826438291535) (lf 3219847)) (node (lf 10920940892388331913224) (lf 5839167571) (lf 16980484317) (lf 15033720928))))) (node (node (node (node (node (lf 155655) (lf 1925283) (lf 155655) (lf 155655)) (lf 483373) (lf 14430150867) (lf 1720444884832075870)) (node (node (lf 92918464454789) (lf 123158724870216) (lf 92918464454789) (lf 92918464454789)) (lf 34638307680295) (lf 8255135771) (lf 3522845)) (node (lf 954846693886673028) (lf 13758963909) (lf 12986944728738600452128) (lf 3457357)) (node (lf 122056126677134) (lf 7315529805) (lf 140203907735783) (lf 3473789))) (node (node (node (lf 4630585349) (lf 126455112319016) (lf 4630585349) (lf 4630585349)) (lf 7315234853) (lf 990910679573217476) (lf 2072825)) (node (node (lf 11745239183) (lf 123159664394326) (lf 11745239183) (lf 11745239183)) (lf 16711606425) (lf 68725718605853) (lf 3162411)) (node (lf 118207768879239) (lf 56630687883271) (lf 1892455) (lf 3391835)) (node (lf 29140078370853) (lf 14832738445) (lf 13577312605488510992432) (lf 10939990040))) (node (node (node (lf 1543577607) (lf 16644472884) (lf 1543577607) (lf 1543577607)) (lf 26941189333009) (lf 999917878962176150) (lf 3350935)) (node (node (lf 82814444134824463330082835) (lf 138553901154406) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 94905178124558541550665754) (lf 1008927827197329612) (lf 3424567)) (node (lf 1261025489527668744) (lf 1646665) (lf 893035) (lf 3342691)) (node (lf 30239321546759) (lf 13893165199) (lf 2056419) (lf 286748))) (node (node (node (lf 40133852209159) (lf 13422362691) (lf 40133852209159) (lf 40133852209159)) (lf 12282388627) (lf 123709622493337) (lf 3277079)) (node (lf 29139004497941) (lf 1432213954964701230) (lf 15101321435) (lf 3211591)) (node (lf 18143888236565) (lf 972891882211819656) (lf 16175177901) (lf 3441009)) (node (lf 1384489) (lf 132505178595529) (lf 17114816699) (lf 11275624488)))) (node (node (node (node (lf 1335429) (lf 2031779) (lf 1335429) (lf 1335429)) (lf 1417379) (lf 14430134419) (lf 14093884496544365527102)) (node (node (lf 110511187435657) (lf 131954818023496) (lf 110511187435657) (lf 110511187435657)) (lf 1396149973036711958) (lf 16846135515) (lf 3293473)) (node (lf 47830433718291) (lf 14295867589) (lf 1585320401323032608) (lf 3391829)) (node (lf 53328528744465) (lf 5167947789) (lf 131407143362735) (lf 3383707))) (node (node (node (lf 4630814725) (lf 138549740404776) (lf 4630814725) (lf 4630814725)) (lf 15906218149) (lf 990910679573102740) (lf 2040049)) (node (node (lf 13892968591) (lf 16644751446) (lf 13892968591) (lf 13892968591)) (lf 16711590057) (lf 68725987057741) (lf 3309867)) (node (lf 14429642887) (lf 118211393167559) (lf 13208364209916567142438) (lf 3244381)) (node (lf 10773132750418740527108) (lf 7449747535) (lf 13577312604388730732592) (lf 10201096216))) (node (node (node (lf 4765048839) (lf 13087719478) (lf 4765048839) (lf 4765048839)) (lf 62125695639569) (lf 123709622509781) (lf 3547567)) (node (node (lf 10403111059) (lf 2031851) (lf 10403111059) (lf 10403111059)) (lf 33539064504349) (lf 1826911) (lf 3391803)) (node (lf 10268876937) (lf 12101532530700077023300) (lf 1941739) (lf 3457383)) (node (lf 56628540137479) (lf 53331750412361) (lf 1728691) (lf 548892))) (node (node (node (lf 40134925950981) (lf 15435874371) (lf 40134925950981) (lf 40134925950981)) (lf 33538661834789) (lf 136904298930377) (lf 3424537)) (node (lf 46732801155093) (lf 811075) (lf 140202699612375) (lf 3375433)) (node (lf 33537319477269) (lf 12175328519692063703106) (lf 9298240007368015970476) (lf 3359091)) (node (lf 26940786663433) (lf 132505178579145) (lf 68727732019261) (lf 12215148598)))) (node (node (node (node (lf 1597575) (lf 17046986878) (lf 1597575) (lf 1597575)) (lf 1925295) (lf 51132995510293) (lf 17114833145)) (node (node (lf 7379454313395251101828) (lf 117661971955796) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12282290327) (lf 14698569883) (lf 3227943)) (node (lf 47832446984211) (lf 7822338331541218279556) (lf 1859683) (lf 3539285)) (node (lf 319523) (lf 14027432133) (lf 9372022478413690945710) (lf 3506559))) (node (node (node (lf 13221568645) (lf 109963242962996) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 52232641372183) (lf 3162371)) (node (node (lf 936828446616682632) (lf 15033262176) (lf 936828446616682632) (lf 936828446616682632)) (lf 2039961) (lf 68725718556701) (lf 3375413)) (node (lf 1253401) (lf 118210990497927) (lf 130857387704486) (lf 3408225)) (node (lf 12148121765) (lf 7449862223) (lf 132507124990160) (lf 123155503644696))) (node (node (node (lf 11208351879) (lf 123157516910646) (lf 11208351879) (lf 11208351879)) (lf 3691421747) (lf 123709622509769) (lf 3244301)) (node (node (lf 7748434236364146507923) (lf 17047576702) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723570810925) (lf 69825498701911) (lf 3211583)) (node (lf 1270046982634954770) (lf 12101532530700077006856) (lf 1941613) (lf 3309933)) (node (lf 127005875314855) (lf 53331750395977) (lf 8523849851) (lf 15033171996))) (node (node (node (lf 40134926082057) (lf 2031683) (lf 40134926082057) (lf 40134926082057)) (lf 1387141674136125460) (lf 9150562459341049888920) (lf 3195163)) (node (lf 83417800140907063963435012) (lf 1859779) (lf 14967038159) (lf 3490121)) (node (lf 85837127537679366701088780) (lf 1925325) (lf 62129856897071) (lf 3252619)) (node (lf 10920940892388331929636) (lf 8855446076609906966728) (lf 1711436586065559612) (lf 14227767331)))) (node (node (node (node (lf 1089541) (lf 109962437656616) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 12544200348022960848916) (lf 2089209)) (node (node (lf 112711552868493) (lf 131955623329876) (lf 112711552868493) (lf 112711552868493)) (lf 1499305) (lf 53332555817045) (lf 3424553)) (node (lf 10268893331) (lf 56630687899719) (lf 15839543460) (lf 3473751)) (node (lf 1368227) (lf 14832738501) (lf 62129856716849) (lf 16644177936))) (node (node (node (lf 13221666949) (lf 126455917625396) (lf 13221666949) (lf 13221666949)) (lf 7449600047) (lf 1540282755446259734) (lf 3252619)) (node (node (lf 114358941221000) (lf 139653010145376) (lf 114358941221000) (lf 114358941221000)) (lf 8254890043) (lf 139103053766869) (lf 3506485)) (node (lf 10330320810210796666888) (lf 127008023044231) (lf 62129454243913) (lf 3514795)) (node (lf 1368103) (lf 14966989007) (lf 811091) (lf 131951596797976))) (node (node (node (lf 13356032135) (lf 131953610063926) (lf 13356032135) (lf 13356032135)) (lf 3691405331) (lf 119311441666201) (lf 3490067)) (node (node (lf 46730922074131) (lf 16913465468) (lf 46730922074131) (lf 46730922074131)) (lf 11658900734477227884572) (lf 12913153249393756520526) (lf 3547567)) (node (lf 12550627475) (lf 972891882211819716) (lf 13429734148749316948012) (lf 3285391)) (node (lf 127005875298439) (lf 53331750363153) (lf 8523833403) (lf 2031644))) (node (node (node (lf 110510650499207) (lf 17046683715) (lf 110510650499207) (lf 110510650499207)) (lf 12148170917) (lf 6241869907) (lf 3326235)) (node (lf 117108257235077) (lf 46734143692805) (lf 1843297) (lf 3244363)) (node (lf 122056126677134) (lf 1053962173398220994) (lf 69826438291503) (lf 3375485)) (node (lf 11342766245) (lf 6107603027) (lf 139105000063196) (lf 15435874339))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107044899) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483375) (lf 14698586323) (lf 1720444884832075838)) (node (node (lf 110510650499205) (lf 126457259802696) (lf 110510650499205) (lf 110510650499205)) (lf 34638307680279) (lf 104576584825608357357961242) (lf 3211553)) (node (lf 954862087049461892) (lf 14295834821) (lf 1585320401457348640) (lf 3490125)) (node (lf 18143888220177) (lf 5436448781) (lf 132507192058063) (lf 3506557))) (node (node (node (lf 2483134469) (lf 11275165736) (lf 2483134469) (lf 2483134469)) (lf 7315365933) (lf 990910679573217428) (lf 2072817)) (node (node (lf 13892722831) (lf 126458199326806) (lf 13892722831) (lf 13892722831)) (lf 1482921) (lf 53332555767885) (lf 3195179)) (node (lf 14429642899) (lf 98530627489893313900199942) (lf 13208364209916567371846) (lf 3440987)) (node (lf 29139809902597) (lf 15906480269) (lf 111225344864161882050265136) (lf 92369177608216))) (node (node (node (lf 4764803079) (lf 138550545711156) (lf 4764803079) (lf 4764803079)) (lf 62125695688745) (lf 972895731106496662) (lf 3416479)) (node (node (lf 10134659219) (lf 139653412798566) (lf 10134659219) (lf 10134659219)) (lf 12550824091) (lf 1135030266232520916) (lf 3473719)) (node (lf 10268893333) (lf 44535120453701) (lf 909419) (lf 3359079)) (node (lf 56628540153895) (lf 16040845519) (lf 2056403) (lf 11274616860))) (node (node (node (lf 40134925950983) (lf 14227767363) (lf 40134925950983) (lf 40134925950983)) (lf 12550824083) (lf 136903762026697) (lf 3326231)) (node (lf 46731190542357) (lf 565315) (lf 123710025162959) (lf 3227975)) (node (lf 33537319477275) (lf 972891882211803272) (lf 16980484301) (lf 3457393)) (node (lf 26940786663461) (lf 114912858284177) (lf 16846119099) (lf 12080021539)))) (node (node (node (node (lf 1597573) (lf 16912449571) (lf 1597573) (lf 1597573)) (lf 1532077) (lf 1744981) (lf 17114816751)) (node (node (lf 110512261177481) (lf 16644636744) (lf 110512261177481) (lf 110512261177481)) (lf 1396146124410372118) (lf 14832853147) (lf 3178789)) (node (lf 30238247673863) (lf 117111747289221) (lf 15101321433) (lf 3424597)) (node (lf 1297054836503805968) (lf 7315628109) (lf 9372026984762366017742) (lf 3408255))) (node (node (node (lf 9463472261) (lf 139649252048936) (lf 9463472261) (lf 9463472261)) (lf 15906218125) (lf 1761367) (lf 2040033)) (node (node (lf 44531361882121) (lf 138552827412566) (lf 44531361882121) (lf 44531361882121)) (lf 16711590041) (lf 53332555702301) (lf 3326251)) (node (lf 14429905047) (lf 127007486189767) (lf 127008828350631) (lf 3211615)) (node (lf 11611218085) (lf 6375989319) (lf 16175194349) (lf 109961363914776))) (node (node (node (lf 10134560903) (lf 109963377180726) (lf 10134560903) (lf 10134560903)) (lf 11215841098488869093392) (lf 119311441764553) (lf 3383707)) (node (node (lf 12013723795) (lf 16912449643) (lf 12013723795) (lf 12013723795)) (lf 68723570860085) (lf 53332690034775) (lf 3178813)) (node (lf 14563877001) (lf 12101424440460528091144) (lf 1958123) (lf 3506535)) (node (lf 88859811084653856798556166) (lf 62127843434569) (lf 137454121795762) (lf 13422362652))) (node (node (node (lf 22541666230281) (lf 15436636262) (lf 22541666230281) (lf 22541666230281)) (lf 33538661834773) (lf 136904298930329) (lf 3473689)) (node (lf 29139004465157) (lf 1614019) (lf 14967070935) (lf 3408201)) (node (lf 51129505521685) (lf 1695949) (lf 1957999) (lf 3391859)) (node (lf 26940786647049) (lf 123709085556881) (lf 68726792364093) (lf 548899)))) (node (node (node (node (lf 1335443) (lf 98967321215016) (lf 1335443) (lf 1335443)) (lf 1053944579064430754) (lf 1531274456545771588) (lf 17114833137)) (node (node (lf 7379454317793297612932) (lf 123159530176596) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 100617260679318) (lf 16846119067) (lf 3309863)) (node (lf 47832446984199) (lf 1630279) (lf 13060772241828601151522) (lf 3359063)) (node (lf 417827) (lf 14832771277) (lf 1974385) (lf 3539327))) (node (node (node (lf 10000375941) (lf 116560312827956) (lf 10000375941) (lf 10000375941)) (lf 7449485359) (lf 1540282755446358086) (lf 3187075)) (node (node (lf 936828446616682632) (lf 131956428636256) (lf 936828446616682632) (lf 936828446616682632)) (lf 1116992775226982552) (lf 68725718491165) (lf 3391797)) (node (lf 18143619768341) (lf 127007083520135) (lf 127008761233574) (lf 3440993)) (node (lf 11611185285) (lf 7449731087) (lf 1007715) (lf 126454038577176))) (node (node (node (lf 13355835527) (lf 126456051843126) (lf 13355835527) (lf 13355835527)) (lf 3959857203) (lf 136904298930391) (lf 3326221)) (node (node (lf 1220629) (lf 16644964464) (lf 1220629) (lf 1220629)) (lf 68723570810909) (lf 69825498701903) (lf 3277119)) (node (lf 1270064574820999186) (lf 119310502125765) (lf 68727060930637) (lf 3342701)) (node (lf 127004935774343) (lf 62127843418185) (lf 8389615707) (lf 15435874332))) (node (node (node (lf 79791760533807327459983364) (lf 2031811) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1387137825643986964) (lf 9150593986187708924056) (lf 3244315)) (node (lf 83418980840616371454885892) (lf 1613893) (lf 17114587351) (lf 3539273)) (node (lf 85837127663781805736280084) (lf 1695939) (lf 69826572574799) (lf 3449251)) (node (lf 10920940888539839889416) (lf 8855378520966094717072) (lf 14020088513050138345532) (lf 14362001443)))) (node (node (node (node (lf 872488965) (lf 116559507521576) (lf 872488965) (lf 872488965)) (lf 7315267629) (lf 1531274456545656852) (lf 2089201)) (node (node (lf 94567664820356) (lf 16644735060) (lf 94567664820356) (lf 94567664820356)) (lf 1499289) (lf 68725987057755) (lf 3457321)) (node (lf 118207768879251) (lf 47833655336967) (lf 15168209060) (lf 3490135)) (node (lf 1466531) (lf 15906480325) (lf 62129722499121) (lf 139647641436176))) (node (node (node (lf 13221798021) (lf 12080472116) (lf 13221798021) (lf 13221798021)) (lf 11745419407) (lf 119311441748119) (lf 3260675)) (node (node (lf 1204243) (lf 15435915366) (lf 1204243) (lf 1204243)) (lf 4228341787) (lf 123709890928845) (lf 3522869)) (node (lf 1261025489527685140) (lf 7896134315035445444742) (lf 62129454243881) (lf 3539297)) (node (lf 30239724216359) (lf 16040730831) (lf 811059) (lf 16644243480))) (node (node (node (lf 7305658333200028598407) (lf 16644489270) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12550840499) (lf 136903762043033) (lf 3178773)) (node (node (lf 29139004465171) (lf 17047683198) (lf 29139004465171) (lf 29139004465171)) (lf 69823216705591) (lf 12913288357932669026382) (lf 3178821)) (node (lf 14698111123) (lf 7969930299079227113608) (lf 13429788191944845393964) (lf 3342703)) (node (lf 6715398561535624495238) (lf 62127843385361) (lf 16980599003) (lf 16912449564))) (node (node (node (lf 110511187370119) (lf 17047249022) (lf 110511187370119) (lf 110511187370119)) (lf 12148056213) (lf 6241869851) (lf 3375389)) (node (lf 117110136316053) (lf 11953832472922519257092) (lf 53332690051105) (lf 3260747)) (node (lf 14899429526) (lf 1679437) (lf 69826438094895) (lf 3391869)) (node (lf 11342766217) (lf 5704933395) (lf 2089087) (lf 15436374118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10da471c31d086d 0x1cda472c32309a6 0x19b633688e78eee 0x175430448e98a0e) (w 0x23b61fd843891d7 0x23be2f885b9082d 0x10f2478c5b90c11 0x23ce334864f0e2e)) (q (w 0x95447ac0ed04e9 0x23e63c6871691ef 0x23f621e88fb8dda 0x19a447fc78d0d81) (w 0x4fc481c28d1203 0x1e043bf490584aa 0xa2a484c735120f 0x6ac10482e1037e))) (q (q (w 0x18dc31e868f0d52 0x242e00386350c76 0x181a486c113027d 0x23e4334490f8ae2) (w 0x18242dd828c9223 0x192c3c886c91227 0x245638d871f0c92 0xa3248bc5c10871)) (q (w 0xfec20c491984aa 0x247609184449237 0x1df448fc78d0f15 0x139c19684489243) (w 0x40418484289247 0x249e4838762924b 0x9d2494c5a30be2 0x18bc45d492b81ca)))) (q (q (q (w 0x20da497c625125b 0x24c6422883508ce 0x24ce23584711101 0x24cc4478469113d) (w 0x1ebc23387b09267 0x1c2a499c9330f7e 0x1a0249ac7170f1a 0x5e449bc6b90eee)) (q (w 0x24e6169827184e2 0x24ee30e862511c1 0x20aa49ec77b0df5 0x1cca158c2b50562) (w 0x25063c5893f8f1a 0x1db42e149438a16 0x15542d3476d8c9e 0x251e3bb86b8928b))) (q (q (w 0x23744a4c61911bd 0x1da438e494b9276 0x23fc35a494d8e9a 0x25463c0870c929f) (w 0xc1c1b149538e6a 0x24fe49f871692ab 0x1cea4abc3330a6d 0xb0c0ad473b8e7a)) (q (w 0xccc22342c3890a 0x1e9c15987be890b 0x1ddc38749598562 0x5e420e868112b7) (w 0x257e2dc860492bb 0x1de43674961886e 0xc0e181842492c7 0x19d24b2c3350891))))) (q (q (q (q (w 0x11fc28246758ef6 0x95413b447f8906 0x25a63c6876092cf 0x1c02341c64b0d05) (w 0x8241b686ad0e62 0x25b6065801a92d7 0xece1d983b712c1 0x1aba1dbc3350035)) (q (w 0x2472357c2090c8a 0xe541b2491d89ee 0x1914333496186c6 0x25be3c086b68ccf) (w 0x21de40688770035 0x1c4c4b8c73d0d79 0x25d620d827712e7 0x25de22e84711159))) (q (q (w 0x25dc447845f1105 0x25e64a9850c92ef 0x107a4bdc335088d 0x1cf4389497992f2) (w 0xede17883b692fb 0x1d1a4bfc4e90891 0x177c24c49818f1a 0x26162e0841a9307)) (q (w 0x1e2a356c6ad0411 0xe741be478b92d2 0x23c421c49698912 0x26262588178930f) (w 0xaac0ef821304d1 0x6a4c5c19d0566 0x12342e780cf0626 0x109c214839d06fa)))) (q (q (q (w 0x147a4c6c88b033a 0x31c00d803d0076 0x10140ce8445131a 0x263e4a38782931b) (w 0x12c416b85f504ea 0x263c2fa499181ca 0xe8c1ce851a9327 0x2656445848906fa)) (q (w 0x173c248830d06f9 0x109401e801b0196 0x10144c68995084e 0xbc4445833f1102) (w 0x222e297805d033a 0x22ba4c6c4b10be9 0x10a24cac2d70c4a 0x2340a84997860e))) (q (q (w 0x68c2aa851c9333 0x109a4cdc2730bf2 0x17a24b4c42912d2 0x85410984910c22) (w 0xe541cc851a842b 0x1ea414d87aa872b 0xa9415788308c23 0xc3421242af8c22)) (q (w 0x267630e88a28c23 0x1a6a4cfc9690889 0x13ea4d0c6b70f02 0x5ec1e084938926) (w 0xc1c28f44fb8306 0x9ca4d2c1a31347 0x269e16b84b11326 0x269c30e85d50f85)))))) (q (q (q (q (q (w 0x26963d48255134a 0x26944d3c6250f81 0x135430987c2934b 0x26ae15087aa9353) (w 0x170413a49a5934a 0x1e8415589a4935b 0xf44b649a58a5e 0x18942648425084e)) (q (w 0x25b60ce84fd0b9e 0x26a638b89a9086d 0x193c35a877d1335 0x18943e084b11352) (w 0xfe415087ab04aa 0x17418b82f112da 0x266e16b89a692db 0x26a606380c90309))) (q (q (w 0x1094213803d0036 0x25b42e386250992 0xcfc1bc83c50782 0x67427e82f1085e) (w 0x6a4b6c99b00ba 0x109c222803d018e 0x10142468491084a 0x33c065899e9337)) (q (w 0x173c149c2931316 0xce4202837d1336 0x674178896d0f66 0x1eec297853100ba) (w 0xa4a298c7a9134a 0x189410a4293880a 0x18424b6c19d03be 0xa844b646118986)))) (q (q (q (w 0x84c2f4496d83ca 0x77c312899f8c3a 0x173c4b68445052a 0x256420281e50526) (w 0x14c41b78373067e 0x14bc02e819d05e2 0x77a298c9a50f76 0x1d6a4b6c19d133e)) (q (w 0x267e2c0836d127a 0x1472298c5310f41 0x1ddc38d49a58346 0x26c621b8791135f) (w 0x1bc2298c2ab0a61 0x26d639b89b38eee 0x26e628589b786a6 0x1e44362c7770d89))) (q (q (w 0x18ea4dec28b1377 0x1c35489bf8eea 0x155417b851a9383 0x18dc36f83009387) (w 0x15b24e2c36d0df2 0x271e28d851f045a 0x27263b287770d39 0x26fc37e49cb83ea)) (q (w 0x17d24dfc36d000e 0x17d24e6c6470efe 0x274628689cf9212 0x274e32786c1051d) (w 0x9ca4eac313138d 0x18743e149d784aa 0x14c62e8853093b3 0x146a2e8c4d5086d))))) (q (q (q (q (w 0x270c2f849db8aaa 0x193c385877d082e 0x13542ea84370e2e 0x1bba4eec4a907f6) (w 0x27624efc70d0f02 0xc5c3d887c113ba 0x2776298852f0c4a 0x146a4f0c4ab0f41)) (q (w 0x95414549e38ace 0x190e322864293cb 0x17a2131c2630b9d 0x11044c585cf092e) (w 0x1740c08183019a 0x1e5439d85028883 0x76430e84408c8b 0x1eec2978213047e))) (q (q (w 0x1eee4ee86250f66 0x6743dd82a103bd 0x18123ddc2b300ba 0x1e4428185f10b32) (w 0x193c32487330efa 0x12a421b87170e36 0x1f0c3e084d50baa 0x262e1fd861d0c4a)) (q (w 0x1b2438fc73d0e3d 0x18dc36f82fe93bb 0x27a61b686f913cf 0x17c2066c0cd0265) (w 0x18744ed87c30baa 0x1e9c2a1834d05ee 0x14bc18b87c10566 0x1bc439a86470efe)))) (q (q (q (w 0xf6c28187370c92 0x1eec266862d0f7a 0x262c3d941338c4a 0x1ef409987af0666) (w 0xc5c29887b10c5a 0x4ce29887b113c2 0x1062298c5df0b9d 0x147a3ddc4ab01e2)) (q (w 0x68c13b498b85ee 0x2786484850c93b7 0x141a4f5c1e512b1 0x1e0c2f849ed92a6) (w 0x27be20c870f0c92 0x14324f8c3fb086d 0x3b448d49f387b6 0x27de4e7850693eb))) (q (q (w 0x1f424fcc93f0a0d 0x179410b49fb8962 0x27764ee828e8bcb 0x27f60898255087a) (w 0x1cf437a49ff89aa 0x280e07287e09403 0x514339c64d0ce5 0x281e1f0850a940b)) (q (w 0x1e0a504c3cb0a19 0x17c420f8a0b92b6 0x147428f855505ee 0x17d42dc8418941b) (w 0x192c3c18713141f 0x1c4e35c86bd0c92 0x18ee31e863b000d 0x106231ec1a31419))))))) (q (q (q (q (q (q (w 0x1e0c2e086490e1e 0x1c3e38985f504ea 0xd3a508c2a110c5 0x214a509c41f13be) (w 0x68c2914a158542 0x18f413b4a178aaa 0x17c43c186490d72 0x106449a85d09433)) (q (w 0x170420c4a1b87f6 0x287635b870d04ee 0x2122474c8e90289 0x1bc0a14a1f8556) (w 0x288e1fc84449443 0x1572512c38b0be1 0xdb437c86370ea6 0x1a76473869c944f))) (q (q (w 0x7e4351c64d0d45 0x1b2e32686ca91cf 0x28a61ed854306a5 0x6243e54a2b80ea) (w 0x259e0768966945b 0x284a326c64d0d7d 0x270410446bf87b6 0x133439b85029383)) (q (w 0x1ae44b34a138c92 0x17c43c187cb0c92 0x6ec01f851b0aaa 0x67415081df0416) (w 0x283416b81fd0346 0x7f62ea80ed0e1e 0xd4c3788a130881 0x150c03a8213047e)))) (q (q (q (w 0x210c40b81df07b6 0x210431682b30542 0x67418b81fd106a 0x17ac099852f00ba) (w 0x7f625483330bfe 0x17a4109829b03bd 0x103413083730b9e 0x147401f801b062a)) (q (w 0x1740ce82f10a36 0x125c09381848883 0x84c11f82150bd2 0x17fc2f5819d03be) (w 0x103413085cf0536 0x67428f81b90036 0x82c316856c830b 0x8561cf829b03be))) (q (q (w 0xbc42a682ad030a 0x17ac297805d033a 0xdd4220418583fa 0x147401f81b1062a) (w 0x17fc0fe81850a36 0xccc207852f05e2 0x26d428641858bd6 0xdd430e844083fb)) (q (w 0x147401f81b1062a 0x236a1bac2f10a36 0x1d451484418c5a 0x1bbc30e8893105e) (w 0x174c2f8877f0c8e 0x6c20682610b9e 0x67418b82f10372 0x147a35cc55500ba))))) (q (q (q (q (w 0x153415686b9042a 0x17ac02e819d06ea 0x147c0d18a1c842b 0x1afc37782f70c8e) (w 0x3b431688db1452 0x224c417884900ea 0x3b450e43758952 0x107c0d1898a8d73)) (q (w 0x1ae6076870d0d72 0x16ec35fc71304e9 0xacc30e83749317 0x14bc18b8185042a) (w 0x12a4199840f0266 0x8563548208830b 0x17c21bac5bf0515 0x1c2c3be84190b72))) (q (q (w 0x16ec2e089ee8d53 0x1bf637e836c9427 0x1d9a50ec5b90be9 0x28be39c87678ed2) (w 0x19aa518c1890fc1 0x9da519c6b70f02 0x191c35b870d130a 0x261625587c68e1b)) (q (w 0x9da386c70d0ddd 0x1da43794a3581da 0x9a251cc66f146f 0x19b428640d181a2) (w 0x1e0435c4a3b828a 0x28f60d3890a8d73 0x28fe14889010285 0x105a520c9510cd5)))) (q (q (q (w 0x18d40034a43894e 0x39c3ef46378c6e 0x291e25587de948b 0x28f2524c62d11b1) (w 0xb7c085810f0442 0xa2c14788f712ce 0x193c32386c10d6e 0x28a412a86ed0dde)) (q (w 0xaac416884700ea 0x22440de83170566 0x21e440788cf0666 0xa8449d88611492) (w 0x61609981850c4a 0x4fa525c1890fbd 0x193c3348a4b148a 0x2184089843b0e2e))) (q (q (w 0x4cc14d83fb062e 0x1a7a14dc185115e 0x2916337869f8ed2 0x18d600389e70c69) (w 0x44c48689110875 0x1ae438c49e787f6 0x27f44f3843b09fe 0xc5c15088610226)) (q (w 0x22bc1fd852f037a 0xa6c42380ed030a 0x624283429b8266 0x279e4ee843a8d73) (w 0x28d24fec11304aa 0x17c450987890c9a 0x293630e88629427 0x12a407689fd1436)))))) (q (q (q (q (q (w 0x154c2f24a4f87f6 0x1064520813e8bcb 0x294e30e8a1e94a3 0x160416d89630eb1) (w 0x151411e83ad0b32 0x23ac30282270576 0x1e4428185f50be2 0x193c32487330efa)) (q (w 0x174407387170e36 0x294c2ea84d51436 0xfec2548525062e 0x13c62788612875b) (w 0xa8452746498bc6 0xeb60de8317075a 0x175438789950fa5 0x12a4076861d1162))) (q (q (w 0x1c6e0998185075a 0xeb438d82ab1071 0x61609981850536 0xb8a14dc10f0285) (w 0x18940c243ad8daa 0x1c6e1fd85d0830b 0x1f6a3acc5bb0c09 0x28cc13b496381ca)) (q (w 0xb7c1258a3c932b 0x7e40fb810b021e 0x1b04350828f0516 0x1bb437a864f0c96) (w 0x95403a85431452 0x28f612a828e8c97 0x141a527c4050889 0x17041474a538e66)))) (q (q (q (w 0xc4c28f4a558876 0x29662e0843a94af 0x2956360871714a9 0x214252dc9ff1339) (w 0x20dc52d8a5d8542 0xc5c0de81330556 0x18b444e4a5b830a 0x26743258a5c94bf)) (q (w 0x226c43387f5062e 0x4cc0de8a5f1102 0x225419982ab106e 0x207a433c18514b6) (w 0x614433889b8566 0x1f6432587da90cf 0x18b43e387c50f9a 0x26760de83170566))) (q (q (w 0x18b4416864b11b1 0x233c40788790566 0xc5c12a899d1322 0x266c4b6464b837a) (w 0x25b615982930b9e 0x674178864b10b6 0x192e202845100ba 0x17542e788d10525)) (q (w 0x1014445864b0ba6 0xbc4199833908a2 0x614099852f00ba 0x2182149c8670c4a) (w 0x1f4a325c8af13fe 0x175412a89ff1322 0x4cc31282930c96 0x1e6a468c317037a))))) (q (q (q (q (w 0xd3c03080710176 0x271c42782f707b6 0xdbc1e283bb065e 0x1bb42cb885b062e) (w 0x155416b85f290b7 0xcfc183851b0f96 0x174178877d10b6 0x219c31281330a5e)) (q (w 0x17044c887ca90b7 0x175418b87170ba2 0x193c42d499b90a6 0x189432585d51336) (w 0x234418b81bd0266 0x18b442e42938526 0x17d2149c8d10526 0x1dfc325c2750b76))) (q (q (w 0x2932327c6470d6e 0x25c413a477f8526 0xf6c449485b8ce2 0x22c439a83330a1a) (w 0x16e435b89fd0c8e 0x39416b899104ea 0x6f43f08255062e 0x12c43f046478266)) (q (w 0x24ec46d8a310c8e 0xa4c3bf861d0c5a 0x4240c142938266 0x10f449f850a8c8f) (w 0x1dfe51c81428d6f 0x10b2468c2a10525 0xc1c1b349718626 0x267618384249337)))) (q (q (q (w 0x27f641084d5105d 0x99620482650b9d 0x10f24ffc4b10f91 0x1bcc3b4871d0c8e) (w 0x212442184d51456 0x20d440b861d0c5a 0x4cc18b88d11072 0xce41e283c10556)) (q (w 0x3340c14647865e 0x17432381d50302 0x33619c83c50782 0x35c323ca050e7d) (w 0x1d426689690a0e 0xa8c14a8817088a 0xbc419f8451080a 0x12c44b6884100ba))) (q (q (w 0x211c42087c90312 0x1014228888b11a2 0x14bc178819d067e 0x61415586250266) (w 0x33602e8867019a 0x143403083cb1335 0x12c433487330286 0x29543e4878d0312)) (q (w 0x20c441c88470226 0x4cc18b81bd0526 0x119c19982ab0c4a 0x3361508867019a) (w 0x4ce3c386bd0c95 0x286a066c2b50199 0xfd20c2c0f10956 0xa4e05d80b30736)))))))) (q (q (q (q (q (q (q (w 0x1b04151c78d0d31 0xb5c07886be8a5f 0xb2416385ce8d7f 0x156416a85f28d83) (w 0x1f2649f85028de7 0x21061b6893d0e5d 0x1c5c4f844e189c2 0xaac41d47178f1a)) (q (w 0x222e4a7827490cf 0x147c468c39f0a39 0x25a61dd8512927b 0x3344b6c62f1179) (w 0x28164e481f893e3 0x10a250dc03306cd 0x18744f84a4d880a 0x1afe25a86be93e3))) (q (q (w 0x246c52aca0b0be9 0x296e16b80f1096a 0x7e452fca450289 0x7e2530c0750a86) (w 0x149a531c54300ea 0x246a532c43b0b7a 0xd4a533c0e7096a 0x295420c4a6987be)) (q (w 0x29ae2ea84b514ab 0x1812536c0a50175 0x12d420c4a6f8ae2 0x18143c585aa94e3) (w 0x29d63bb879094e7 0xd5253bc5190a6d 0x139c2214a7993be 0x102c271844294f7)))) (q (q (q (w 0x4a6094887694fb 0x24d647689350831 0x1bd637a873d0e9d 0x164a535c0e714d5) (w 0x15f44b54a7f8786 0x146429a4a818af6 0x2a163bb87649507 0x16aa543c74b0b4a)) (q (w 0x2a1c2944a898ec2 0x2a2e25a85f4950f 0x1d2a546ca0b0bed 0x17545394a7594ea) (w 0x1d363b4874c94e7 0x14ea151c2a30e8d 0x2a143784747862e 0xf7c1aa85ad0de3))) (q (q (w 0xc5c29b4a8580e6 0x11345274a8f837a 0x22ac18e888c9523 0x2a5602985369527) (w 0x16b207fc0ff0851 0xd5254bc5f1124e 0xe9c0504a9987be 0x190e32180069537)) (q (w 0xd5254bc5d5152d 0x9343cf4a9d80e6 0xc742964a9f91b6 0x2a8e05180ba9543) (w 0x15c42d586f106a5 0xcdc1b24aa587be 0x2aa62b885a4954f 0x1e663cc824d0f79))))) (q (q (q (q (w 0x41600880090209 0x146a3a5c7770e95 0x29c2555c563060a 0x14642994aad81e2) (w 0x24d61fd8934955f 0x181a558c0350851 0x67c1344ab38baa 0x154e2a985e884d3)) (q (w 0x163a2cac54f0b29 0xbc41a1458f8a9e 0x16462a785908687 0xcfa1a0c2f10681) (w 0xbbc18a433f85e2 0x17a622a8922862b 0x78a0efc19d03bd 0x6740f041e3833a))) (q (q (w 0x7862a78592833b 0x6ea2b6c54d0ad9 0xb1c06841bb8336 0xb1e2a78a7e81a3) (w 0x15722a7c5450abd 0x6540e8455d8a8a 0x73e0ca81ce83a3 0xbfa180c2e70601)) (q (w 0xba419342ff85ce 0xcae174832a864f 0x160a194c2e90651 0x151c2c0455f8a8e) (w 0x145e2a485168b03 0x6b20d5c1930355 0x136c1d941ad8326 0x160e1268a848767)))) (q (q (q (w 0x2a922c9c5471501 0x64c48549238a7a 0x190632080069217 0x1a31cc639000d) (w 0x196c06240078c7e 0x31632e80c48c7f 0x82232dc6a50411 0x1aac104465d8d4e)) (q (w 0xb1636682c48413 0xdb2352c6f906d9 0x1bfc1b646a78df6 0x1b36380836c8d57) (w 0xe4a1b6c70306d9 0x1c141c946f98e0e 0xee638483b88727 0x121a37dc723090d))) (q (q (w 0x1ca424346ff8e4a 0x121e39384868e03 0x145a381c7410a2d 0x1d0c28b47058e8a) (w 0x1c1e3b785c28a2f 0x170a384c7710b85 0x1e3431f45c38ee6 0xee63c683b88c7f)) (q (w 0xb1237dc78d0df5 0x1e0437f42c58f02 0x1c1e3c087068dff 0xe4a32cc7690cb1) (w 0x1ddc38443938ed2 0x19c639e86708e13 0x1be2062c73d0189 0x1cf438046f98e7a)))))) (q (q (q (q (q (w 0x1a1636e86848e03 0x1a9232dc7790cb5 0x1dec31c46a58ef2 0x19763bd865c8c73) (w 0x1982353c77b0d4d 0x1dd434846618eea 0x1a563ba86948d23 0x1b9a36ec7750dc1)) (q (w 0x1dd438146e18eea 0x1e3ae80068dcf 0x1aaa104c75d0411 0x1cc433d46ab8eba) (w 0x1a36398868c8cf7 0x1902374c7310dd1 0x1cc436646418e62 0x19f636d867c8d9b))) (q (q (w 0x6a32bc6db0cad 0xbcc00d437786ee 0xbbe177801a85e7 0x6a178c2f10035) (w 0xdc400d42f585ea 0xdee1bd801a86e3 0x6a36dc87b0035 0x21cc00d470390fe)) (q (w 0x1c96426801a8e47 0xdf200dc86f0035 0x1fc41be40198032 0x3e007837c8e4f) (w 0x1c9a00ac01506f9 0x67c068437d900a 0x67e0d082f481a3 0x145a17ac1990e09)))) (q (q (q (w 0x66437345178332 0x1b6e40886da8dcf 0x1c8a381c8150e05 0x1fb439247059012) (w 0x6e3ff801a8e47 0x27022c1c5430b05 0x69c392c25904ae 0x266a393c27b04ea)) (q (w 0x6443b472987e2 0x1cc6466800f002a 0x1cf63cb86cb0519 0x10f4201831f0c75) (w 0x15c441e47418872 0xf2c05e47439086 0xffc1fe89be8e8b 0x1da61ed83548ebb))) (q (q (w 0x1dbe25580e712f1 0x1dc60a28a41083d 0xd523b9c4ab01ce 0x133422541fd83fa) (w 0x1c3e4c5870e8eeb 0x1dde0e181c91381 0xdb23bcc10b0c75 0x55a3bdc3d107b2)) (q (w 0x38c0a241578186 0x103409380d48f03 0x21c03e887681ab 0x46c00386648f1b) (w 0x1b343aa854e8237 0x1d5612e828c8ccb 0xa6442f47f18216 0x201626885068fff))))) (q (q (q (q (w 0x13b4398449d893a 0x198e00386629013 0x14aa402c4a11009 0xcc41af4811838e) (w 0xc0e2618302902b 0x213627a84ef0e61 0xa3a437c0d90c81 0x543814873838a)) (q (w 0x2a8a381c8d5001e 0xf64286487b80fa 0x1de6087877890ff 0x244a4b2c12d12c9) (w 0x1cfc39986cb123e 0x262e254850c9227 0x1b5a4dfc6cf05b5 0x270615d82e50412))) (q (q (w 0x25ea53fc54b0be1 0x13d4224497b825a 0x2a162ec85f49503 0x4b443b42d185a2) (w 0x4c40944aa5824e 0x8d411b86068253 0x8d411b860a956b 0x94432d86b0956f)) (q (w 0x96c16f828a9573 0x101422784449577 0x29fe2a28a7e957b 0x2afe0ca819303ed) (w 0x14aa07bc66301ed 0x3ac0a246638096 0x1243314ac180d2 0x2b0e03a81f68cc7)))) (q (q (q (w 0x1812562c3cd0df9 0x1822563c54b0a8e 0xccc2994ac98bba 0x2b36202842a9597) (w 0xd4a567c07506a5 0x1d40a24ad1879a 0xa6e031829a95a7 0x121256ac02903ed)) (q (w 0x7e256bc405089e 0x7ea56cc66f0d3e 0x2b760a28adb948a 0x42418b84cd0891) (w 0x2b862ee860695bf 0x2b8e214839d0991 0x1602572c01905e1 0x26d41aa45818ebe))) (q (q (w 0x2b9e2e286128ebf 0x111a094c1290889 0x112a098c3350262 0x26dc2864ae9880a) (w 0x2bae0e4852a936f 0x1122576c3fd082d 0xd52577caa5109a 0x7da578c66f146e)) (q (w 0xb843564af3838e 0x42418b844895eb 0x2be6199836495ef 0x2bee1f283ed0e61) (w 0x27da57ec3790991 0x1b2c3a84aff8baa 0x135c26886cc9603 0x135c26886fc9607))))))) (q (q (q (q (q (q (w 0x235400c8702960b 0x101422884268e07 0x2916522814291ab 0x12a42834b0783f2) (w 0x2c2e372832a9613 0x514586c66d0a15 0x1d7e3af8502961f 0x2b96196833515c9)) (q (w 0x2492588c0fb05e1 0x13d42214b13880a 0x9040ef4b15865a 0x107a58bc5370a66) (w 0xd41ae4b1992a6 0x3ec2144b1b86ca 0x141c4a98418963b 0x2c8620682f2963f))) (q (q (w 0x2c8e28389410c09 0x2e2592c5d50c09 0xefc0f04b27814a 0x2cae0738a709653) (w 0xc9a596c3170885 0x7341474b2f809a 0x85432087791663 0xd344324b338d5a)) (q (w 0x2e259ac2e905ce 0x110a017c0bb005e 0x27c429a4b3789da 0x2ce62ff89f18a66) (w 0x131a59dc3db0a05 0x142a263c4cb06e6 0x175449444cb87ba 0x13042164b3d8ae2)))) (q (q (q (w 0x248e18e8922967f 0x2a525a0c0530681 0x16e421c4a9580a2 0x141c49f84389687) (w 0xb5c2dc89f6927f 0x141c39a8951155a 0x195c3bd4b458952 0x2d2603f82f2968f)) (q (w 0x2d2e22283c10681 0x2d362b9831b0a4d 0x14325a7c5710c15 0x17e2517c5ab145e) (w 0x33429a49e193c2 0x146428d40cd8a66 0xbdc5a9c55516a3 0x2d5e202844696ab))) (q (q (w 0x2d6623383070859 0x18125adc5190199 0x4443214b5d8aee 0x1bf41b68741021a) (w 0xc641d983b896bf 0xece48f88f90aee 0x14aa1dcc94d0a4d 0x1e2c2d1494d929a)) (q (w 0x2d8620284248f17 0x248a5b1c4611339 0x1c454c492380e2 0x23e44c08a6496cb) (w 0x2d9e376835294cb 0x133c49fc401127d 0x24242fc4b69893e 0x2dae256855713e6))))) (q (q (q (q (w 0x120623d84810831 0x173a5b6c1130875 0x95413a4b6f8a32 0x109401e842696e3) (w 0x2dd6185851e96e7 0x105a3b9c1890ee5 0x39409f4b7792a2 0x39c255841e96f3)) (q (w 0x2df62b78b5a96f7 0x9d243cc62510f1 0xcbc299497392e6 0x114c48e4b7f8b12) (w 0x139c4b4491d880a 0x2e06078827492d3 0x111a5c1c22d0375 0x11125c2c4450782))) (q (q (w 0x1ad413a4b8788a2 0x10a25c5c76d1713 0x109a1cec427073a 0x15bc2934ae395c6) (w 0x2e3e38f85c2971b 0x9da5c8c4bf0859 0x16c2224b938c9a 0xcec2244b958886)) (q (w 0x11445ca433b825a 0x102c00a4b97880a 0x25842238449077a 0x14402c845b06ca) (w 0x2e66096844a92c3 0x14e25cdc56b0375 0x23ec5b64b9d8ade 0x113c18148fb86a2)))) (q (q (q (w 0x6345034303880a 0x2e8616b8274973f 0x2e8e24a848f084d 0x25925d2c33706c5) (w 0x9545d0496589d2 0x2e9e117856c9743 0x147a5d4c409132d 0xc1c1ae4bab8a32)) (q (w 0x2ebe3178874975b 0x149c3a78a011669 0x26443e64b358a7a 0x1eb441985d504aa) (w 0x187415a82ab10fa 0x1f365d7886b1096 0x212e53b8961162d 0x212a4b0c40d0909))) (q (q (w 0x2cd2425c5190666 0x219417682e90ae2 0x250e4a1860a966b 0x2eb23e6c7cd10f1) (w 0xd7a43cc32d07ca 0xd042214baf877a 0x1f363e688749763 0x11125b0c30716c1)) (q (w 0x146a5d9c40b09de 0x2e0c28d4bb58b92 0x2ede2e48b838a3e 0x276a152c2a510e9) (w 0x3e45d449db81ae 0x2eee26084249773 0xb2a152c2a50f99 0x245c147415d82ba)))))) (q (q (q (q (q (w 0x111419e8b208597 0x11ec1b64b218892 0xb844b54bbd871e 0xfc0dd4bbf85be) (w 0x2f0e2ea8b229783 0x525a6c53d1699 0x2ef25e2c3e307d6 0x9d42f980290c86)) (q (w 0x9d2014c2730bea 0x102c59b47258e4a 0x175416b898c966f 0x2ef616a85f4931b) (w 0x6aa5e3c56b0a41 0x1904348811710e6 0x16425e4c6ad042a 0x1f125e5c2430792))) (q (q (w 0xf6c4db4bcd81e2 0x2f3e3388144936f 0x2b0a5e8c5710a51 0x2c4a561c193032a) (w 0x133421c4b13889e 0x2a0e0ec8a8297a7 0x10e25eac12f0895 0x1bc0a2495f92be)) (q (w 0x2f66089828e97af 0x265a4eec9dd0871 0x202a5edc405089e 0x14645654bdd8556) (w 0x2f7e0c58a069597 0xc525f0c9bb0c0d 0x26042944be3873e 0x42418b877497cb)))) (q (q (q (w 0xfe41478a2b0a06 0x1c1c47f8a010e76 0x2afc34d86990d42 0x65c0ca854300ea) (w 0x29ba3bac3db0332 0x6545ec4abf899a 0x2df43fe4bd9832e 0x2f425f3c60514de)) (q (w 0x18120ccc199032a 0x14325e8c5d509aa 0x12a448d4be98962 0x2fb60c3814497d7) (w 0x1f125f7c3c3067d 0x64c3e2c27701ca 0x65c5ee87e712de 0x2fce183842a97e3))) (q (q (w 0x2ce20ccc1990ff9 0x2f3413b4bf58b0a 0x2f743f38193032e 0x129e253887e979b) (w 0x1f9c0c981970f89 0x2fc4361419797ba 0xad43f587a317b2 0x171c21547c58542)) (q (w 0x1f163e2880a90ff 0x6625ecc7890be9 0x18741b188130666 0x2b0c03087f3060e) (w 0x201c0c9819503ee 0x1f143fb84510c5a 0x1aec34f86b51302 0xa5453b4193832e))))) (q (q (q (q (w 0x1ff456b83331096 0x64c2a1853f0fe6 0x1f143fb880303ca 0x1f8a0c9c62d100e) (w 0x1e8a0c9c1930566 0x1c3a0c9c193056a 0x1b7458241958952 0x107c5f3877505fe)) (q (w 0xa843d187eb01da 0x12a42f88557056a 0x204c40787f90baa 0xc30e86250c5e) (w 0x1f143fb88010fde 0x64c3fa862d100e 0x1ad448f8bdd0fce 0x19343c486bd12fa))) (q (q (w 0x1fd2001c2b30fc6 0xe0018193179a 0x202a0c9c11f12c1 0xa943d640038006) (w 0x6661768516832f 0xbd214ac2ed0dcd 0xe9c5d342a585da 0xbd62028b8685db)) (q (w 0x2d8228bc45512c9 0x11a45dc46e7889e 0x64e22e81928eeb 0x21e2394c4610e51) (w 0x151433247a3889e 0x1dbe0c4876e8ccb 0xeca3d6c36f15f9 0x1e721d9c3cf09b6)))) (q (q (q (w 0x21da3e2c82b011e 0x21ba3f1c82b0102 0xa523f3c00301c6 0x8f415d82150b26) (w 0x17c44758605044e 0x1c1c37f879514fe 0x23b438c871f120e 0x1f3412e81150182)) (q (w 0x30600183fb0506 0x89c11e82bb0429 0x29fc2f888eb0c0a 0x1c6438f89070f2a) (w 0x18dc18f81170876 0xa0c3e6865f0cc2 0xaec57a45938006 0x29fc2f888eb044e))) (q (q (w 0x1c6438f89070f2a 0x89c10a465f8006 0x1e3c3be8ac70be2 0xaec17087070eda) (w 0x1c02330c003050e 0x9bc1b680f502d2 0x1e54483870714fe 0xa9433086090f1e)) (q (w 0x197c21b8319063a 0x44c31d86410c86 0x164c14187cd022e 0x5a40aa40f58006) (w 0x15742bb86cd090e 0xaec170865b0ea6 0x17c44758605044e 0x241c3ca867b14fe))))))))) (q (q (q (q (q (q (q (q (w 0x1c6438f89af0cbe 0x1f3406080f511da 0xbe417e83fb0506 0xa943b640c18006) (w 0xc7408a82870c86 0x10dc21c88eb063e 0xa0c3e688f9123e 0x30420c40f58006)) (q (w 0x3d43be870b0bea 0xa92060c3fb05fa 0xb8411385c30d5e 0x17d418e82870576) (w 0x10e44758ac70be2 0x23e448f8787086e 0x30420b870b12fa 0x105a060c00307f6))) (q (q (w 0xc31a40f594f2 0x23fc47c82ca82d3 0x100c086843a84df 0x24444764593863a) (w 0x282c53845c3827e 0x18d62dd85c10bea 0x8d41bac3750a51 0xc74293465f846e)) (q (w 0x1bfe08981408cc3 0x41a380c10d0871 0x137a083c0110012 0x10ea26fc6a70e5e) (w 0x404588472f863a 0x1fbe205844a8fd7 0x1fce08a825d051d 0x173a3fac21b0359)))) (q (q (q (w 0x162c309460f8c1e 0x8cc11d85aa8fef 0x1ff62dc8b5c8ff3 0x168c2d5821f0cc9) (w 0xa2c02481189003 0x14c2244119851a 0x49c5904803809e 0x201e00b800b09d2)) (q (w 0x202e2ed84d90c09 0x25aa407c6eb0651 0x204e00184d909b6 0x10aa437c25711e9) (w 0xe0c28348798b92 0xc39348f58a16 0x1dde00187768e4f 0x1a31bc0030c6d))) (q (q (w 0xc31c40078006 0x1d76001875c8c73 0x18ea321c0030c85 0xc320463b8006) (w 0x1ab600186ac8c83 0x852357c0030d5d 0xc32d42158006 0x1976001865c8cb7)) (q (w 0x1d02104c0030411 0xc08d47418006 0x2586001896a8237 0x3da4b2c0031571) (w 0xc4e040f78006 0x1de6001877892d7 0x2d7a4e0c0031665 0xc5df4a0b8006))))) (q (q (q (q (w 0x1c96001872494e3 0x2f22014c0030051 0x114c45640038006 0x11ac3d944538f7e) (w 0xbfa229c45308a2 0x73a235c02d0dba 0x16d255cc6410d2e 0x18dc3284ac3845a)) (q (w 0x2b5e1ed85aa8ca3 0xdb22e1c1130b85 0x16fc2944af58c86 0x1b2c57ec981051e) (w 0xb845f089e49623 0x1f422bec1cb0afa 0x1afa599c0ed01ca 0x58a5aeca5b0b76))) (q (q (w 0x12e2069c0d3092a 0x112224ac6a50e56 0x1bf2352cb210682 0x192a5afc4d3099e) (w 0x241c4b784b501e2 0xe8c1cc85128c97 0x2e1e17c8af496c3 0xa323a3c1bd0e8d)) (q (w 0x7ea5d3c2550226 0x17429949c99392 0x1b841944bb98a6a 0xa5437e43298dfa) (w 0x2f2619e8b98977f 0x3062ea84d50181 0x243a5e6c1c713c9 0x3b40a0490f8baa)))) (q (q (q (w 0x2e5c2028bb097bb 0x2f862ac89609763 0x10f25f3c11304dd 0x190c4074bf18226) (w 0x14745e0851a901f 0x15442a682111783 0x153608a84388423 0x154601e80c905e1)) (q (w 0x1baa5fbc63b1609 0x194403b4bf98c86 0x1946348821480ef 0x2fee2eb84a30be1) (w 0x25825fec07503f5 0xacc1084bff8aea 0x135428142118556 0x19a2601c3db1803))) (q (q (w 0x245c39e4c0594ca 0x26c4537473d922a 0x16f43a58660922b 0x15c453789150f22) (w 0x191c4f94915863a 0x301e076870e9363 0x852604c0570681 0x13545f84c0b8ef2)) (q (w 0x30360978abc97e3 0x1812607c25704e5 0x2b3a2bdc4d70af6 0x128c5764c11862e) (w 0x1d4e32d875295db 0x4fa609c0dd0281 0x1d41aa4c158ef2 0x8540e2863a982f)))))) (q (q (q (q (q (w 0x142c24f877a9833 0x4443214c1b8a0e 0xb3c2f94c1d821a 0x30864b08c1f8bb2) (w 0x29ba611c5790429 0x12c435c4c258baa 0xeac1d7834c8d73 0x2a460978a908757)) (q (w 0x14a2613c5710a59 0x15c45378c298b6e 0x8e411e85289857 0x89e11385ac985b) (w 0x5f2617c5cd0895 0x3cc31d4c3180ae 0x84610888cc9867 0x233603181110281))) (q (q (w 0x2c9261ac1170c85 0x30de26d84370762 0x7dc0fd823303a1 0x1be03781fa83a3) (w 0x7da61cc0630281 0x168c4644c3b809a 0x7dc3fa81f8987b 0x941a489e88feb)) (q (w 0x120421d8141075e 0x106420d838911da 0x824368434987f6 0xc641b646d185ba) (w 0x310612d86ac987f 0x310e17e831915e9 0x2b5215ec2bd0ed9 0x15243b640218042)))) (q (q (q (w 0x1a4c3fa4ad58a96 0x91612282148d27 0x18241d885db06d9 0x3c43d0460b8c16) (w 0x2b2616f8ac8988b 0x311e12a81a51215 0xa92624c5690a41 0x28c02f42a58c86)) (q (w 0x177415d860880bf 0xb7410e81f49897 0x16145574c4d8512 0x31460cc876c989f) (w 0x314e12582470429 0x315625984a30df9 0x148a122c2490489 0xb3c60742498ac2))) (q (q (w 0x106c1c48168981f 0xc7c6214c578832 0x11c61d4c4385f2 0x12402281f69877) (w 0x14a261dcc3b0876 0xb4c13d4c598eee 0x4540624c5b834a 0x14642c28534818b)) (q (w 0xc7c033835098bb 0x31860e3852c98bf 0x1806300857118a1 0x6ea3aac1150ea9) (w 0x84410b4c518ad2 0x275610889d4842f 0x3a4e3c211138d 0x84400a400f8422))))) (q (q (q (q (w 0x661088018802b 0x212a572c21115c9 0x8445e2484b8422 0x2f163488c528423) (w 0x912631c25b0ed9 0x18ec03b81ed1576 0x62c2864077832e 0x91612d82bc83db)) (q (w 0x318a112c2250359 0x196c4df42bd8bb2 0x137e53884de937f 0x2aee00780190e45) (w 0x3c00c80150035 0x48405581828037 0x20c407687aa8157 0x319618f843a98c7))) (q (q (w 0x319e3de80ed1085 0x1f52632c11718c9 0xb462b4c69896a 0x31ae1cc836098af) (w 0x315e20d8c5704ed 0x2aea622c0ed1889 0x15d42d54abb802a 0x31be11c81ce98db)) (q (w 0xd423aac7f30eaa 0xbf45c34c7185fa 0x3740758642970f 0x27a617389e898e7) (w 0x169263ac5790c0d 0x19741d64c778af2 0x6ae11081aa875b 0x2a3263cc3830699)))) (q (q (q (w 0x2a3655684b505ae 0x1efa63dc2c70a69 0x1da263ec7dd01ce 0x1e546154c7f8056) (w 0x320638e871f0e9a 0x18145becb7d1079 0x48443b4c8394de 0xfbc398411d823a)) (q (w 0x25345b6412187d2 0x2536275873087d3 0x2544338871f0691 0x1f721a4c6c30d92) (w 0xc645b34c85896a 0x12ac3ee4c878766 0x30625480c09913 0x2f8a63bcab518ed))) (q (q (w 0xf628f851d007a 0x134c1e883230d6d 0x2f862ab8be08647 0x181a5f1c05b1861) (w 0x14e44614c318476 0x322e012841a8a73 0x271a578caf10285 0x28dc1a94c8d862a)) (q (w 0xa9c1598844991f 0x158c1828522854f 0x324e03281409923 0x32560c18bcb0c25) (w 0x325e0d9830b0a45 0x1f723b2c9470ec9 0x6f41474c998d7e 0x2dde5bb878e9937))))))) (q (q (q (q (q (q (w 0x15c418e8a6516cd 0x12cc251896096cf 0x327e16b87dc993b 0x8e44b54ca191ba) (w 0x15763a9855c92d7 0x1d4e1ed87c911c5 0x17545e8859913dd 0x1cd428184a907f6)) (q (w 0x10643858951123e 0x168a3e4c4a907f6 0x16dc1dc4ca396aa 0xee648a831d11c6) (w 0x1f22652c57109aa 0xf8428647c989aa 0x6244f64ca7831a 0x140a4f6c7bb0956))) (q (q (w 0x25ca4a9c41912a6 0x9543ee8aad05ae 0x3b41fd829d10be 0xacc4f588dd054e) (w 0x2e7618b8b9c9953 0x315e4b7895118ad 0x168a655c0a70175 0x135445c4cad8de2)) (q (w 0x32be2f5894b0c52 0x18a445c4cb19952 0x1f72654cca91967 0x32d61fd89ed93da) (w 0x27ac65889ed1951 0x14ea4f6c2a707f6 0x8843684ca9867e 0x1d842d14cb18576)))) (q (q (q (w 0xee62b883b8996f 0x311a65cc669027d 0x1b2c1228c47834e 0x1eea122c7150e16) (w 0xa941224cbb92fa 0x193413a8277034e 0x279a122c2550e2a 0x9ca152c1c5063e)) (q (w 0x2f3416f8c47189a 0x95436586a30c9a 0x1dc4be8c8a989b 0x9dc0fa81f70d7a) (w 0x1a6c5e682df188e 0x9540cb8c570d86 0x15c19f4077838e 0x2a660398a9898af))) (q (q (w 0x2c5a645c0731451 0x90453b4bef97de 0x32fe3b38ad6997b 0x2f5a510c18d1441) (w 0x281c3368bd7831a 0x6f453b4a07831a 0x1a546294cc1862e 0x502661c1d103f6)) (q (w 0xb9c5c34adb95b6 0x331662d8726970f 0x20c2663c2a11031 0x2162418c2ab0542) (w 0x11b44274cc98542 0x28cc0a04ccb90aa 0x1e9c238881c999b 0x333e31287dc88e3))))) (q (q (q (q (w 0x24d402581150489 0x3c43dd84ab030a 0x252c6578ccf07f6 0x27b441581970bd6) (w 0xa7c42f82a9108a 0x189465986250f7e 0x45c0e289dc830b 0x146c628851e848b)) (q (w 0x333e15487be98a3 0x334618581b90a3d 0x211202cc0590a6d 0x232c0c24ccf999e) (w 0x1e5c61541858c4a 0x1b3c626875119a7 0x1dc07880f30c6e 0x95412289dd022a))) (q (q (w 0xa7c422885f038e 0x1efc0cb83fb0552 0x1de46589ed1056 0x9164c0891f1855) (w 0x189c46b85eb00ed 0x1dc29f895880ef 0x189c4a58caf11ae 0x1de0c286250bd6)) (q (w 0x235c45c853d1949 0xfec31386291296 0x1dc0c286250bd6 0x61663d853680ef) (w 0x1f72367c13518f9 0x170e2e189ed8312 0x32bc45c8cb51089 0x1b3c2e14c2b8c4a)))) (q (q (q (w 0x1dc615829910be 0x189431488b9195e 0x259c0d588f680ef 0x170e519827a8357) (w 0x278a367c53d1185 0x6f45ce49e3860a 0x1a6c38c8c3a973b 0x313660e813e9857)) (q (w 0x31ee5e689bb169d 0x3142652c0630285 0x33560048cb5862a 0x28a20acc48302b1) (w 0x15dc544406780ce 0x3182544c3cf0766 0x15cc5ff4cd79302 0x33660d2827297ff))) (q (q (w 0x32a2152c1170549 0x2a605680a90486 0x5a23aec2eb0eb9 0x11445d8416985ce) (w 0x203e174880e9763 0x2a62062c25d0189 0x12d431a4a998a86 0xca617483288c6b)) (q (w 0x2f82621c2e91885 0x151c5ff4be18a8a 0x2a611f80a897ff 0x24520e5c1cb0cbd) (w 0x143aa465f8a7a 0xee629e83b8800b 0x182a3aac3cf190d 0x100c062460b85d2)))))) (q (q (q (q (q (w 0x192e16b864a818b 0x1bfa305cac70c15 0xfec58f46ff80ea 0x321e1dd8532922b) (w 0x32a62a185411181 0x25324a7c94f1799 0x15c4407494d89ca 0x2c042954cdb8aee)) (q (w 0x33764e986689603 0x279a66fc1a704ed 0xfa608983e90b7e 0x309e18e81c7184d) (w 0x33860a1806106c1 0x2ce628c85891671 0x1262671c7670d8d 0x3c0cf4ce582c2))) (q (q (w 0x4fa673c0150032 0xec5ac48f391e6 0x268c28d8c510bf6 0x101c39845fb860e) (w 0x85c19785e104c6 0x278c4068a830a66 0xc1c28d89a3045a 0x1d6413b42638a32)) (q (w 0x1cfc399864d123e 0x2a0e15088548eb3 0x4fa5acc5eb125d 0x18544314ce98cda) (w 0xf6c5168b0f09aa 0xa8442e884f00ea 0x29745ac85fb0c46 0x26ac03b8cc70a32)))) (q (q (q (w 0x2d412182c68bf7 0x1d6428583cb06c2 0x15bc0d180330072 0xc1c13189a318a2) (w 0x98e46f8519108a 0x185603a83db161d 0x227c30a8263111d 0x281c3ce861900ee)) (q (w 0x189c46b882b195e 0x98e2fd87bf10be 0x295c3acc03b0859 0x27b41314a078626) (w 0x1f72131c5fb0f7e 0x32ca516c79d030e 0x191a131c5fb04c6 0x95c13b45fb80ea))) (q (q (w 0x6243e346479986 0x1934351864694bb 0x2d6605381828c8f 0x14644d14caf89d6) (w 0x60c1de80ba9987 0xc342904ceb814e 0x130c3984ced8ace 0x1d942d14cef897a)) (q (w 0x323e647866e8ecb 0x98c14e82b310bd 0x33c612c827484c7 0x136420085db090d) (w 0xb3416986ac890f 0x33d612b827499e7 0x9bc5cecb9d12bd 0x44c47c891f17e2))))) (q (q (q (q (w 0xacc6594cf789aa 0x27b409f4cb389fa 0x33e665988b90226 0x22e467c8cf70cd1) (w 0x17ac159894b1966 0xa0c15b4cb384c6 0x1efc31282631966 0x6417742638c4a)) (q (w 0xc4c186837d002a 0xba41758436856f 0x32ce07287dc85d3 0x444652426384c6) (w 0x98e1318844994b 0x294a67cc1a50005 0xa843e54a5389aa 0x98e312826299f7))) (q (q (w 0x33e267ec543182d 0x33e614187cd04aa 0x10e2586cb0d0285 0x340626c8cff8802) (w 0x16b42d5855b1845 0x156e37e8c5307ae 0x2b122a6c4030a99 0x23d647a850b100a)) (q (w 0x2b1631282630f7d 0x308e17081bf13c9 0x217a05ac0a30169 0x45c4394d0396e2) (w 0x1824219860090e7 0xb7c2ee8ae1051a 0x21cc48f8c470c82 0x1abc2c0443384aa)))) (q (q (q (w 0x37c07786408b03 0x7ec4d0827a8c03 0x18063008cf29a0b 0x265a683c2b50f85) (w 0x2ed62b08307176a 0x342625e84070849 0x28ce09f8a3316e1 0x624072885b027d)) (q (w 0x60a42dc2550226 0x294675817b0926 0x124e0898a2082f7 0x342e3ce8071111d) (w 0x1742686c4070b9d 0x323c0a245d18b82 0x170e2e18144991f 0xd4a65cc26f1971))) (q (q (w 0x16f4580477f8efe 0x14da4f3c9e7051e 0x17044f34b019936 0x233466243e987d2) (w 0x44c1f44c9b81ca 0xfa2662c1c707d3 0x40a687c1c7063a 0x222c5d34d11818e)) (q (w 0x26564ca86fe9117 0x221a1bec37d05e5 0x32a6654888d0a7e 0x1eda687c5411a1d) (w 0x1432689c7d70312 0x345e1ea8d15895e 0x213a486c1891219 0xb041714d198226)))))))) (q (q (q (q (q (q (q (w 0xee2160cb4f14de 0x10921dcc65f0b72 0x1f6a32fc30708d2 0x71c1224b4f8312) (w 0x34561ec8d149a37 0x30d268ec0691839 0x1e0261ac2e90a9a 0x2b1c469478180d2)) (q (w 0x34861258a709a3f 0x16b40fd82f7142d 0x285e1268073153a 0x1482344c63b0d11) (w 0x6dc2904a9d8b92 0x141c250877a9a47 0x151c61e4d258a16 0x941804c3d8a8a))) (q (q (w 0x2c02693c353069a 0x2de2580c317086a 0x36c3214b798226 0xf9c6554d2981d2) (w 0x34ae18383609957 0xbca696cac50f6d 0x6844d14d2f801e 0x13341dc4d318336)) (q (w 0xd9c029835c9a67 0x4ae09582969a6b 0x34de08883250879 0x2992380c4030e01) (w 0xd9a69cc111064a 0x9340374d3b8402 0x14d402e833e80df 0x7740954d3d8a66)))) (q (q (q (w 0x1ac632d86b08257 0x30f646483db1879 0x2aba664ccc91195 0xadc21245878b0e) (w 0x34fe1fc844a955f 0x4fa6a0c9ad0831 0xb5c4fb4d4381da 0x35160c489f78962)) (q (w 0xdbc1f685951585 0x6fc60c4ac38416 0x2ffc5f286b49833 0x231c13981c70a7e) (w 0x9542918b510346 0x139425d851297cb 0x351e2a18ad689cb 0x3a460c8779051d))) (q (q (w 0x77a6a4c25501b6 0x352e29a853300ba 0x12d413a898f0bed 0x2ab22fbc2d701e2) (w 0xa5a4b9c0f112e6 0xa744154aad80ba 0x1dc4564d4d8542 0x514012841e9a9f)) (q (w 0x254439f867301d6 0xc1c2914d518e6a 0x355616b885a9aa7 0x7360e6832507d1) (w 0x31720aec5e102b9 0x1092192cc4f00ba 0x33621f4c2b7097e 0x943ae45e185aa))))) (q (q (q (q (w 0x51420f8419008a 0xbcc2214c5d827e 0xf7c50b4cd985e2 0x1abc3ab854e942f) (w 0x1d5e26a83b88a9f 0x355e20084d911c5 0x2942445c2551115 0x31e26acc4b507f6)) (q (w 0x210426e4c798712 0x3860708c3289bb 0x132a420c3ff0831 0x263c4c644cb8316) (w 0x2fa61ed8be89867 0x24f2596c4cd1659 0x14742b681a10336 0x5c0068876927b))) (q (q (w 0x83449e4d5b8026 0x93a0d0c1a10336 0x165c0d0420d8d62 0x24f658c85028d63) (w 0x1ac635886251019 0x23ba570c2df15c1 0x149a477c2f90aae 0x68258cc529165e)) (q (w 0x25fa0d0cd5b0c4a 0x17d24bfc4590246 0x12cc4774b2f8946 0x374075864091df) (w 0x35760e287f49ab7 0x135c6afcbe10be1 0x9040f04d6189a2 0x10a26b1c5370a66)))) (q (q (q (w 0x14fc68d4d6588a2 0x1b2c3a68cd29a37 0x1d45ee4cd38d8e 0x359e226842497bb) (w 0x271a6b4c4a90a05 0xdc40cf85970bd6 0x1b6a6b5c6b105de 0xaac1598d6b18a2)) (q (w 0x1ac635882ef033e 0x21da330c5710cc1 0x13ac05546b18d62 0x1b6e2718b9489d7) (w 0x2c92628c5e31a19 0x100415e4d6b8aee 0x35be07e84289adb 0x29526b8c0db0c71))) (q (q (w 0x1c4c13c85bb0b82 0x1c4e2db85f484f3 0x23844b9c2d712e5 0x7ea52ac07707f6) (w 0x12b42864a45948a 0x2c326bac3d51ae7 0xce42c34b0d80ea 0x35de50f88de8b0f)) (q (w 0x175c1838be51421 0x15542ab85590b6e 0xb442fc85f511b6 0x9ec32687890c5a) (w 0x20bc43e80e505ae 0x126c3e181a30fc2 0x71c51e487d9276 0x3940c48a3a947b)))))) (q (q (q (q (q (w 0xf6c03a849b0fc2 0x21f4449862d11b6 0x18bc45e87c3105e 0x2e4c37b487d91be) (w 0x109406b82f70ed2 0x1d40d1840511aa 0x9544ca4b938a86 0x2e4c4588a03132b)) (q (w 0x22f443e81a304aa 0x1f0c41788df0c5e 0x1d62501c8df1422 0xc1c5db4759807e) (w 0x1d663ac899d1727 0x1d644498a030881 0x110646f826b10fa 0x25bc13d82d71275))) (q (q (w 0x3940c481450cd6 0x68c3f087c300ea 0x224c31788bd105e 0x110646f844108ce) (w 0x279a3accb93132d 0x110243ec1c7063a 0x1ada220c8df056a 0x110249dc4d3079a)) (q (w 0x3592220c8df0566 0x49c5d9499d880a 0xfc01d8d6493cf 0x11046bb4a03880a) (w 0x2ebc22444419146 0x12241e082b69727 0xf062028b21088e 0x14ce29983c70885)))) (q (q (q (w 0xf1e1e183c70891 0x50a579c07515e5 0x2c5a024c0650092 0xce453d405980b2) (w 0x39416b827a94f7 0x2c762048b1c975f 0xca25dbc2cf1831 0x15642fc4be5875e)) (q (w 0xe041804d6585b2 0x35e627782b69aef 0x2a32184c3091add 0x27c2546c5bb0b82) (w 0x32c17849f18a32 0x135457f4d6f8076 0x2b94196800e95ff 0x35ee0638bda95cb))) (q (q (w 0x23e45f38a8f0879 0xc345c84a8f8226 0x2f9e2bb8c9c9723 0x211a6bec0750ee5) (w 0x334c1654d7f8c4a 0x36060e3853f1902 0x2c84096812719b1 0x360e004810299b3)) (q (w 0xdd6365874b06e9 0x3616399891f1905 0x35fc2ea84a90a06 0x36146014d8787b6) (w 0x36126c4cd7f0baa 0x14b26c2cd7f0baa 0x150451586f58dea 0x24d626a89349b17))))) (q (q (q (q (w 0x361428183cb1759 0x24562548914975b 0x1df24e7c9cf0a05 0x3062588c7891622) (w 0x17ec4f94d8d84b6 0x43c0e28cdc8bf7 0x13826c7c5c10536 0x187442244e187a2)) (q (w 0x2fc466082ca9b23 0x44c26a8d81107a 0x1c7c3ca8c828597 0x1c7e26a8d7f0baa) (w 0x109c19480d71199 0x1e5c24d84ad0ffa 0x100418b86cb175a 0x2fc4165883707f2))) (q (q (w 0x19a438f88ed0872 0x210c6c0883d19ee 0x35fc41f83450c5a 0x212426a82b3102e) (w 0x1ea441881131b22 0x282a165c845056a 0x305c37f871f0056 0x19a437684ad093e)) (q (w 0x36241ed85430eaa 0x20cc316884319ee 0x212426a8d7f107e 0x343c41e80751b22) (w 0x205c15a87a91062 0xb2c41a88450566 0xb7c17089be8597 0xca409b82908653)))) (q (q (q (w 0x17d458481c70ab2 0x3614365883d0be2 0x1e5c3c7884b120e 0x210c6c38c83106a) (w 0x175441f80e70c5a 0xacc40b82a11afe 0x212441882b50f52 0x211416588391b22)) (q (w 0xf6c2a1875e8653 0x18b441a884300ea 0x20dc4ce82f717b6 0xacc40b80d70652) (w 0xb2c41c82b50f52 0x106441b4329908a 0x14a418b85bd175a 0x1d0c0e3853f18c2))) (q (q (w 0x1d2c41a884b107a 0x1e3c3c883db12a2 0x210c6c28c830a06 0x35fc2ea83290c5a) (w 0x20c415988170542 0xb2c41c8d911092 0xc5c6304329908a 0x26fe27a8d78933b)) (q (w 0x2f024ffc9ff1afd 0x2eb6494820b0aaa 0xf0c0f083db0a86 0x210c41a8b170ade) (w 0x18b4425851916b6 0x133466c80090542 0x20e44ff83290fd2 0x175415988170596))))))) (q (q (q (q (q (q (w 0x21146bf8d911092 0x1e5c1ba87908597 0x92c2d243758c0e 0xf643c28a710ece) (w 0xb845f08b3d0be2 0x1d0c29f837505be 0x20f40e3862d1086 0xca426884d70596)) (q (w 0xacc418881713fe 0x21242ea883f1066 0xb2e4228d7f1b22 0x2112194c73d11d5) (w 0x1c7c476473d8c5a 0x116c41c84d50226 0x1c7e42288351262 0x17544878b7d0c0d))) (q (q (w 0x35745c347439afe 0x26cc3f88c1705fa 0x1e5c3c886cb0d46 0x2c1453886910e86) (w 0x20cc2f885570ab2 0x150c1ed85d5107e 0x13446bf84a900ea 0x24a23f4cd8709ae)) (q (w 0xb7c170860317c2 0x1fa43be891f0e86 0x12a46c384d109ae 0xf6c6bf85d51066) (w 0x16b23a1c8170a86 0x1d845f087e98496 0x33dc16f82e114e2 0x12b424f883d0652)))) (q (q (q (w 0x36243ab81130eaa 0x20dc228883909aa 0xf6c2a180750e86 0x20c440b87a90e3e) (w 0x20fc41982b3056a 0x21146bf8d911092 0xb2e39e88430596 0x154a38fc5430fd1)) (q (w 0x125e36085cf092e 0x1cf637f8a411235 0x2114165862f1075 0x111424885ce8597) (w 0x173a248c0c70196 0x10a424683c1019e 0x14642028491084e 0xf062b18b50819f))) (q (q (w 0x33a42864743856e 0x1fa600580ce8f53 0x19603580650c75 0xc966278325067d) (w 0x2e1a40bc3970991 0x110a418c3210636 0x271a419c451080a 0x198c59848358b92)) (q (w 0x20de09189988cc7 0x16f422183170a4d 0xccc65e483987f2 0x2d222c7c58f03c2) (w 0xbe452140898112 0xd54023832a9077 0xf34281483d869a 0x187c2ca483f89ae))))) (q (q (q (q (w 0xcf422345958b6a 0x212607e8ab09087 0x111418b84cd1371 0x31c178491b888e) (w 0x24c64198b9705ea 0x2c9411e8c4b05c5 0x1b3436c85d50c12 0x26660088d828c13)) (q (w 0x126621285510931 0x3522a8cb0511e9 0x35dc1a840d582be 0x28c05c48f586a6) (w 0x2dcc49888d48173 0x63a498c40508a2 0xe9428949b980e6 0x17544fb49ff8736))) (q (q (w 0x26b64d687ba93ef 0x254439f864d01e2 0x114c2134a418e6a 0x14dc1ac8baa9487) (w 0x7fe28c81ff0402 0xea21acc0e91ae1 0xbba04dc30f0136 0x1c12187c51f14ae)) (q (w 0xc3c0dc87058d62 0x14c62058530861f 0xc460dc83110a41 0x52558c1b5178d) (w 0x31222c4c58918a2 0x3c431a4b31836a 0xadc28d46358d7e 0x23725a4c56b0d7f)))) (q (q (q (w 0x211644f88451932 0x10a25becd4f113d 0x2eaa5e3c4071332 0x146415b86bf1736) (w 0xe9c1d08b509737 0x2fb60728bec8743 0xa3a5f8c5c118c9 0x184a624c28d18de)) (q (w 0x174e2e985b7171a 0x2e36475823d1649 0x312e25d84bf0e61 0x35ba548c4e91521) (w 0x102c36d419b8336 0x153e2a2854e8db7 0x1982299c3390a65 0xb5c31a46618a7a))) (q (q (w 0x16062a385808c6b 0x2bca49dc3191275 0xba43a04af38a82 0x1d0629e8b6685d3) (w 0x21f25b3c1131971 0x39c6ac487d8a82 0x156e2a1855a989f 0x211a304cac70c11)) (q (w 0x1f2a628c7c101da 0xc141e04c658c6a 0x2a3654689728783 0x1c1a637c00f0e09) (w 0x1f825dfcad5177e 0x11ec2fa4a5594aa 0x26bc21c4c838bae 0x29bc5918791026e)))))) (q (q (q (q (q (w 0x24aa09bc4d50ae2 0x14644ab492b85ae 0x10e41d784de92af 0x23fc47c8b6d174e) (w 0x2f9421c4c998226 0x5025f2c11316da 0x1f3a65cc06901d6 0x120426e4cbd8312)) (q (w 0x330643c851e89bb 0x8f611c823d0a59 0x2d42674c2b31059 0x13f44974d4f8746) (w 0x71c2b883749ab3 0x298c29782909abb 0x1cbc4888bdc9adf 0xa84430472f87f6))) (q (q (w 0x2aa629f8aa89223 0x2d8a6b8c0e50fbd 0x20da6bbc4070976 0x356446e483788ba) (w 0x35e630e88dc9ab3 0x23726bfc2b50f81 0x246464d83856a 0x14646b18b1706de)) (q (w 0x5040f48966991b 0x277439086730c9a 0x314408989dd91da 0xfec26a8d830f82) (w 0x9544168d591176 0x3b44ee4847908e 0x277612a83fb0226 0x2c5a628cd7911c1)))) (q (q (q (w 0x211c6284d79867e 0x3602423c8dd0556 0x2442628c11309aa 0x190a423c8dd108e) (w 0x1d5c4484d81834e 0xacc46e4d83918a 0x31ac28d4847908e 0x2d7c6924c6b860a)) (q (w 0x3de07b863b0c86 0x2e1a6accd591175 0x107c20c83fd07fe 0x291e52388a09b0b) (w 0xdb453886670231 0x4662e083fd07fe 0x512333c07511d1 0x35ca474c13f1a3a))) (q (q (w 0x134c267836d0ef6 0x70c2944c1b9836 0xc645684d1d8aea 0x23e452c828c95a3) (w 0x4245114a5991fe 0x1a7634e806e9447 0x273639a85b91399 0x17c2192cb390649)) (q (w 0xe8c4e34b5596aa 0xf342854d738a36 0x8cc11b852c9b0f 0x140c1c285f09b13) (w 0x10245f94385895a 0x364e1f9887a9b23 0x34fa38fc5590e3d 0x8bc54d4d3f862e))))) (q (q (q (q (w 0x365603583549537 0x1692649c10f1925 0x8326cbc5f3043a 0x8362d185ab043e) (w 0x302210fc0a30305 0xef405545ab878a 0x2ec059839b07ea 0xb2a055c0a300f2)) (q (w 0x3c45d042a98552 0x28961c48a24877b 0x2a5a02ec05d06c5 0xb7c1624a97895a) (w 0x21ca162c5dd04b6 0x31d45134ba197e2 0x23ac30383b512c2 0x23c43fe8a70876b))) (q (q (w 0x202627988088ffb 0x210a14cc2990595 0x9746c64bf1824a 0x1eec2dc89d09813) (w 0x143439a895105ae 0x211c4504d8d8952 0xaac1654d99915e 0x9544c887da9b37)) (q (w 0x236c2ea82a110ba 0x367631288d90c3a 0x1ef26cfc4a90831 0xad431788b71b3a) (w 0x3b40ca4d9d9b36 0xa3c56a896a832b 0x44c5d382d5126a 0xfec254825516e2)))) (q (q (q (w 0x1c2c38a864d0d96 0x1f2a49ac0ed17d6 0x36724b5c555151a 0x19a42494a8d8c5a) (w 0x2b5626a811304de 0x9542ea89910f9d 0x36762c289f097d7 0x2ef62f0898f1779)) (q (w 0xa846d0c62f10a9 0x3696150884e9b47 0x24526d3c92b0fa5 0x30cc5d7491589aa) (w 0x36a654688d69867 0x27ea6d5c33106b9 0x2b9422549fb8952 0x36be01883769b5b))) (q (q (w 0x36c6316861d03c1 0x2eac28e830d0ad9 0x1f2a6d9c1bb0a32 0x218c2ea84d51a8a) (w 0x36d643082cb0c3a 0x2aea6dbcc6510a1 0xad43d54b499692 0x214c42a8db51b73)) (q (w 0x210a6dac2ab0c5e 0x2e6a421c33d00b2 0x33c55d82b7163a 0x210c29987ed0e46) (w 0x33e28c82b3080a 0x14640678a0314ad 0x16bc0668854819f 0x183a501c5190c56)))))))))) (q (q (q (q (q (q (w 0x83c6a581e104d2 0x280c2b682ab0416 0x14741cf8abb0816 0x2c5c19c800b1756) (w 0x36d415985190012 0x36d419c8db08c1f 0xacc28c8009162e 0x1cc4e485a49577)) (q (w 0x90c05b879b049a 0xcc0d1856f1576 0x21742a185550072 0x36d4425884f1032) (w 0x2f04501856d0732 0x6e428c82b3036e 0x3346d0460f8c1e 0x1c8a307c5190c1e))) (q (q (w 0x14d442a81db100e 0x36d428c80cd1a96 0x6ea0edc60f0566 0x17541638a0d0416) (w 0x218c6468c630952 0x187415582b510aa 0x218428c85970c5e 0x33c42882b31096)) (q (w 0x14d60ed860f1b6a 0x183e40c8d7d0f95 0xbdc3078c65055d 0x18ac2d788550a36) (w 0x21440ed853510ba 0x36d4425884f019e 0x1894159851910c2 0x76e1558ac4819f)))) (q (q (q (w 0x2152157c2690a61 0x30ac32345318c56 0x68c20d871512a2 0xfec28d851d05ee) (w 0xaac1658c6312d6 0xfec42c85190a4a 0x1eac03a885110a6 0x206442e854308de)) (q (w 0x118c22b85311996 0x189443080cf10aa 0x14c602d818288df 0x21841568c650595) (w 0x215423188510c4a 0x9ca156c46f019e 0x1e4432689af0ba2 0x2d22237cbd10f2e))) (q (q (w 0x14d63f685e50bc6 0x83c5a482691a19 0x35e400880091b66 0x189406784670a6a) (w 0x2ce42ff8d9d0566 0x146415680cd0b16 0x189443082cb1b6e 0x16be4ef841e8a6b)) (q (w 0x33c29a84511b6d 0x14d631288610596 0x1e3c483898d0f95 0x1464066856f17a2) (w 0x218429a88630596 0x36c22e8c2ad0c4a 0xfc105831506de 0x284a01fc51b1782))))) (q (q (q (q (w 0x28340d1803f0aaa 0x1eac42884a918c6 0x214c22f845b08a2 0x14d443185d50ba2) (w 0x189443080cf0596 0xacc28c82ad019a 0x328c3b440cf8556 0x3342b783db0a86)) (q (w 0xc4c6a742ad8a32 0xc5628c8a0713aa 0xfd229ac56d1781 0x2ddc5e843f5877e) (w 0x28dc3b382ac8ba3 0x33e15080ce855b 0x2f42307c9f90879 0x24ec37e46478f16))) (q (q (w 0x1c8e06d813900ca 0x112a3c5c8e91835 0x1fb619c879b89ea 0x4245868b2d0efd) (w 0xf6c3bfc0751236 0x23b40258cda90a7 0x1c6e26a871b17a2 0xebc580825d101d)) (q (w 0x2a3c4668cb916da 0x1c54385867311f2 0x1f3429283490836 0xd2608983fb0506) (w 0xd961b285b11651 0x29dc58b824100a2 0x90628c80cf0506 0x32622d8c2f71755)))) (q (q (q (w 0x19a40d284b30946 0x1f345ee89950e7a 0x1dc42383fb0506 0x22c239ec0ed0226) (w 0xaac165825514aa 0x24ac3f0480f819e 0x216668380cf04aa 0x1d4476ca310289)) (q (w 0x18ac45e8d0701da 0x216435e86711126 0x1e7c1ef85a69237 0x6ec01980b7153e) (w 0x15541cf83991756 0x90c29a8bc10742 0x323416385430416 0x1aec3b3891b11b6))) (q (q (w 0x14644f8856f10b2 0x103c06782830bd6 0xe7e0f2826b1126 0x32d4381800b055d) (w 0x84c2c68bc10ace 0x3352005c5190416 0xb1c0f08b1706de 0x27c400586230a32)) (q (w 0x203c20780cf0506 0x9ac0f2839f11c2 0x84e159882e8017 0xd92005ca1f0016) (w 0x212c4ab81ff03a6 0x2c22d833313e2 0x2e0678283101e 0x7fe13080fb0501)))))) (q (q (q (q (w 0x2c45184411985 0xd962678cfe855f 0x15542d186f119f9 0x27c428e856f1a0e) (w 0x150c00584410a32 0x22f4157889307b6 0x84c17b88db0c5e 0x114421242af8c5a)) (q (w 0xabc5d5439f880a 0x32da005c00b0882 0x33c0668a8f0ade 0x127c2eb89ce819b) (w 0x105c015871a855f 0x23e448f895b0a9a 0x33621d0c77d0f06 0x1bcc610441789ee))) (q (q (w 0xfec25483a08b1b 0xe8606084d50f92 0x1c122d3c6391615 0xad43da46f1824a) (w 0xb1c12047038c5e 0x146406782831a96 0xa3460482908483 0x160a38dc2830f9a)) (q (w 0x1bc459045838bde 0x1f3416a8bb68de3 0x47c590479f8506 0x48c54046f18de2) (w 0xc341fa8aa2901f 0x29cc2aa879916a2 0x15bc27e84d50c8e 0x10bc5ad8bef152a)))) (q (q (q (w 0x14640678283068a 0x1e9c2a183db0b2e 0xfd638189eb056a 0x16262c483731735) (w 0xaac6d9820f04d2 0x17ac1fa800b1672 0x2d6c5f780090022 0x146421789eb0e06)) (q (w 0x165c0678283068a 0x191e4c687a087eb 0x2c5e8878f120e 0x1ef415583250596) (w 0x15bc0ed87c107ea 0x10bc1a282b516b6 0x76e15a87b10e06 0x1f04060861d0015))) (q (w 0x1c0c06781db00ee 0x13d441940c1856a 0x251428e41db8672 0x9dc3b481a303de) (w 0x1c443268a370ece 0x150c1ed841f0e2a 0x64b 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3456759799952514301659015063176339587286056964),(2,93702598165064096694992915),(3,1805979735667294212),(5,139654688727166),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1035947774888738918),(16,10920940888539839766533),(20,34714098371530974360876913147404806476809793323014),(23,114358941237381),(30,1017930077441392789),(31,5050911797983006587791789622886565),(36,10330505465492771381255),(44,8523413684433464918167),(46,7969898771130975584391),(47,7305658333200229924999),(50,14647043593583743614985),(51,99136086609449551411879943),(55,89464680084040120937947153),(59,16979255381),(68,7785431311701242953865),(77,71334740884036637108084869),(84,8523413693230765957263),(85,8855446071658547388551),(90,936828446482432135),(92,114358941220999),(96,1121523306647330840),(98,15827698258648691277843),(102,338959623495737376574341707448278770647065),(103,16711999542),(104,100067639189659),(105,14161494171),(106,986406527840714899),(112,14647097636781151133702),(122,257519336601526065335468851208),(123,263407994123709836569747424195309331632810708187529220),(127,7969952822025031950489),(130,116558434312327),(131,116560313360519),(140,3456788386828657865528419853499010030175092760),(141,25994340335139282386731012),(142,136349710737540),(144,1117016417277452433),(148,74961592143371466979074180),(149,127005875388551),(152,7969961829224622252167),(153,15790975927630359339028),(155,21103969166862767283573406774688161813),(171,1270064574820999191),(172,1270067325613342747),(174,139100771729555),(180,2804229396311381688324),(189,76775054650740512065200264),(194,9372026980363782176934),(201,1040449724912705683),(202,4612122914324513988633),(203,548888),(204,27112816739),(205,896314743211597958),(206,1035923583082487942),(207,124804368744580),(208,1966243),(213,762659318920820336917485920260),(214,1315079681447600132),(221,810742502202318980),(229,108210298305266000844955695),(230,3837386685925652897799),(231,10847144907794660253702),(232,6004321182859828938078344638955526),(237,1121523315238412495),(239,819750800968704134),(240,1144046262788145326),(241,1035927981531652230),(246,12986944727638283100177),(254,257520848017045989605989679112),(255,117110136406163),(260,1806001728584532012),(262,61146779990770191806619566153929130000),(264,1013429776953188487),(265,139654687866920),(266,1783483730447679532),(267,102266259734690),(271,122055858200711),(274,1315111018065862660),(275,111225344837124888237309997),(286,13208337187766832455727),(288,628948804444721795970134032552),(290,124826276857169123925016614),(292,139104395755684),(305,9335092931777203462169),(306,1126024165952250003),(308,837769598330101906),(311,15237433991081509568534),(312,1866130252360779871084523250941964),(316,37782326446705681499455508),(329,72543814246074256494542984),(330,26643054691),(332,1499188),(333,10330424401798990340103),(337,2941225),(338,26297162171439285639913479),(339,1384500),(340,1253428),(342,1052324297547748966473299992584),(343,4612122919274396909628),(344,1253416),(347,119861063303365),(350,15237573608719084118071),(352,945882304302671851153596530734),(353,155039394127890),(354,15385156547615750807578),(355,1144046262788087982),(357,1474612),(360,1711436584052023325),(372,119998505593084561550655492),(374,138554573168781),(375,887298196832829572),(376,896305396087570564),(377,950348591616016516),(378,1121518367436087446),(383,1459208065542299652),(384,1459212463857246212),(385,1139528917520589001),(388,7969952822025367265413),(391,72543888064565304504762502),(392,1062973770632175749),(394,9298240004068273201285),(401,34155954870289456265691158),(402,2520138033342661242759828670297984099707854868),(403,12027664488512367419398),(404,38388006882169101574660118),(405,12027736550504854511622),(413,999917878962151559),(415,963883583378350214),(416,1035941177416278150),(417,1035945575865442438),(420,314458459875978909359810695155145951617044),(428,14499438108649850052614),(434,1540284404982276118),(438,15053020595190753755202),(440,923326993851793540),(442,314473646274736963220564008998),(443,932334193106534532),(445,986377388634980484),(446,65894242622850078675615876),(450,114860939934234693262360653),(457,128452353245149422426816524),(458,15168315597),(462,972894631594926228),(463,1121517267924459716),(464,943348697942427512466863464503),(469,12101532538946816909380),(470,3910993502292410744876),(473,15237582624165011775561),(474,4259615217133407014786686021479049996014141484),(475,7933005284632488460420),(476,4685981958111276752969),(478,11363757346091440709661),(480,132506654974153),(483,1076479072627450006),(500,68010121106633660036661453),(523,9408879927867479441540),(537,37728467801991923714147593660138508100020136460292),(544,139649050722388),(553,119311306506264),(565,1787970838340345893),(567,2576175537922622588514282166984740),(568,9187455922190305001496),(575,12986944727088527310875),(576,1531276106215890964),(578,8523368657784919367830),(579,15495837029652341907482),(584,68312389455026564260602003),(585,84628386433217748785111057),(586,2150173130585465956269840052797468),(587,9372081020809457844379),(588,340319257460493890709275695937201821098118),(590,12987079838376621940768),(595,12987016787981436035104),(611,138553499295956),(613,12986944728737324965905),(622,56494339993990114379708428226505752596),(623,17614218290707897049534109230584750124),(624,20937633108370245921905885530626293826),(626,1013430327178862800),(629,123708950913159),(632,140204511707355),(637,9371954913422083276942),(651,123709488177287),(663,2548009),(664,122059146510471),(665,8523413694331284504783),(666,76171182090802696644034728),(668,1117023562760503398),(678,1540282755446136851),(679,4575283464424686731308),(680,65803925514002631188444720421774032925),(681,1144052860663316666),(685,539068416266718458408634578121970246172713),(686,33853944816841031409844268),(687,13503584176538181550126),(694,1135039063399170220),(701,14093884496543895789647),(702,4686022490505305563183),(704,33854018585804027250196524),(705,309519165407172379869230473233),(707,132506655056079),(708,347127729631527538818538724415571527524484),(710,4237311749177297981555786200275051154778791982),(711,9372026984761090752713),(712,1080995317645164718),(713,12618036865012607426579),(714,8892393619497860841646),(723,252565762797351157964002607108),(725,126457260597391),(727,1481734860644581396),(728,15503491141),(737,18135842811238431282331656),(744,2576175537922622611041627830632516),(745,108208269694853647229050950),(752,11363757328498919055401),(754,1148555905367113890),(756,1013428127551529110),(763,37783433354946639397535773),(765,279803768724151291762180300820),(768,262463237855265752723526688774),(772,63473212974262819592171896764212158518),(773,123324527485173324740878398),(775,29319919527919614054105110),(776,1139529467276443853),(778,279803768797938268057018507284),(794,68725181423645),(795,1751936540138848260),(796,1769950938648330244),(797,1787965337157812228),(798,68308921043734713537437716),(799,124824616366432827151122451),(800,1823994134176776196),(801,1842008532686258180),(802,1724931989905834064),(803,114853561245614057963560984),(804,17114710235),(805,1878069769794920477),(806,3547445),(807,15385147558008749203476),(808,1319612968828518444),(811,3350797),(812,3481873),(813,1751958533056086060),(814,1769972931565568044),(815,990909030104375449),(816,108203546837467422681391177),(817,886458763716739102561779728391),(818,37480722203628425615786028),(819,240188780772654411993527296020),(822,2892057),(824,3514649),(825,3547417),(826,3219739),(829,3318043),(830,3350811),(833,3514653),(834,3547421),(836,1301576577401798660),(838,3318049),(840,3252517),(841,1000345016090395721732169203716),(842,3252519),(846,106691873013548586677510161),(847,3481897),(849,3547433),(850,4503229787095005882048728666259588),(851,14499618272979467206722),(852,15200680126069894455316),(853,14794766178158820032578),(854,1819512527466643500),(855,1842030525603495980),(856,80273342496881),(859,29319919505397767626555414),(860,12987070831177568067609),(863,1062973771504853198),(864,124258908332187),(866,3449143),(869,3547447),(870,14942340130748496445506),(871,1117019159009239113),(872,37480611392548597035008028),(877,1013430327178879111),(878,3252549),(880,3252551),(883,120960709206217),(884,3318087),(888,594281042514392541241344729220),(889,14020088513050473570349),(890,12138453053641413148710),(892,129661279064764051601522700),(893,124826092304153396034289690),(894,14610298737421724516418),(895,84628017435285879810891796),(896,1540282755445891091),(897,16710893592),(898,131951194325124),(899,1878068121400131634),(900,1896082519909613618),(902,12138340443856163864596),(903,4612100396326377136148),(905,1711436584522055740),(907,1860038328989687878),(909,767554863178799545422083964932),(911,111225787599515054718165033),(913,1182071540036068061029989426087454395779424265),(914,51177427936563469212387987540404125700),(915,51177427936563469212387987541813526534),(916,1085491219550249096),(919,255041945365640239257001074710),(920,136354073264332),(925,3514721),(926,2150173128771892709854917366718489),(928,314470925933311839435676106760),(929,8892371094902989766861),(930,79723989368913),(931,1071983720074371111),(933,3449191),(934,3481959),(937,279805582297442758076450619465),(938,38387564205347329960124424),(939,4685981958111478079561),(940,65289853477487868126593156),(942,32039670540121858879045636),(943,257520848090887012944982867976),(946,11400596804790783901776),(947,3481969),(948,99136086640987943144554504),(950,1860053722890649650),(951,3579051200253008257049),(952,27808430103891370167140360),(953,3579051193653321211912),(954,117111478493331),(955,2150190453584585897409895756611588),(956,14647012062339038109700),(957,123314603042287727034376258),(959,35893517124223765827742313507539124249),(960,10330361346456203501573),(965,3925312291963820732886496538083328540830539796),(966,1117003218305556617),(973,968389382498730134),(975,2535563662182935433296210846433284),(977,1085485721992159433),(980,29319845686869884097708052),(982,138553499295951),(989,12544222866021097578525),(994,1117003217700716560),(996,38388006967742993730805780),(998,1491011),(1009,9150490364358582894632),(1011,14942159953224739758086),(1012,69823546729544850930417811),(1013,7859209291242790887558),(1014,1040449725517127830),(1015,999919528229519510),(1016,1396149973036507155),(1017,1396163716931960851),(1018,732948758678933967724783665156),(1019,1148555359436914863),(1020,13577312602188096593959),(1022,519972560441801814625563555334750055358508),(1023,16644481078),(1024,61147003104704681136571173945312116802),(1025,999917878961578119),(1026,12987079838376621506589),(1027,1040455223477985427),(1028,1148554259388358860),(1029,1720444884026613847),(1031,972895730905170073),(1032,108202698242201285109932073),(1033,2576128491667288936085707345477676),(1034,65289669037080275546341511),(1035,1135030266232520913),(1048,262474421489152474352848510994),(1049,1121518367436087494),(1050,1135039061654339780),(1051,968384431072116881),(1052,886432171481282662989499785299),(1053,12544222866021097775177),(1054,6653437518339196800118881595760708),(1055,12987079838376689000521),(1056,1531274456545263635),(1057,571996610428615742775113351303),(1058,1135043459767762994),(1059,138546787311701),(1060,7969952822022145908869),(1061,9187518998432269648040),(1062,136354408882380),(1065,35893517124226486169167424648781234201),(1069,29319661129369800717606937),(1075,136904230830132),(1079,11363577188362718978073),(1081,11437373169107428777991),(1083,136349240836228),(1084,1022438075987951764),(1085,114362699358343),(1086,31133049917338539434254358),(1087,1130524467044843668),(1093,26296424243129542303227924),(1101,136903425425448),(1126,10330568516986596392967),(1128,124258572869796),(1130,1121517267924459668),(1137,12618036868861838114889),(1138,12618036870511105556559),(1139,15975348768584749072392),(1140,1012719580152844817852717539348),(1141,1720444885033271358),(1142,84634178886520367722168328),(1143,114860497212371975625351241),(1144,1720444882952806462),(1145,28412966809682178847457300),(1146,812186592599899355134134648836),(1147,11363577188362450542617),(1148,3383639),(1149,2109586025132282222282367259844616),(1150,1481735960290443286),(1151,3383607),(1152,2547993),(1153,1265545583842967574),(1154,18740379584583234373206036),(1155,3416445),(1156,3121505),(1157,3456788386828252150479121184780894575161032708),(1158,84628386433217747979804692),(1159,14093884498193834369086),(1160,138555176222774),(1161,13023973324872827199510),(1162,38388006895679902000087060),(1163,1540282755446104086),(1164,1396149973036736534),(1166,140202162692249),(1167,3383679),(1168,3137917),(1169,314470925933311835585707712529),(1170,7969952822025367494789),(1171,3121521),(1172,309521886228302930912586989648),(1173,11363757328498918924313),(1174,138555176222816),(1175,16711123040),(1176,9187478468785342161058),(1177,119302649348120),(1178,37782510923167361879416857),(1179,2531613),(1180,1866112920293351043608965686657036),(1181,3579060206902842753046),(1182,29319919527918515213860884),(1183,29319919527921814218211350),(1184,3137889),(1185,38387453493361538668937248),(1187,3449141),(1188,16980574334),(1189,1032316),(1190,136354543165644),(1191,11400551742402673942569),(1192,3416405),(1193,29319919527918515348176916),(1194,972894630990889096),(1195,127008023060646),(1196,327704),(1197,3449173),(1198,1866192158128120523177374324523020),(1199,115465033918161135642271766),(1200,262470492037476332793191841836),(1201,1080925486777049109),(1202,33853833920188962826453008),(1203,11363577185613537116185),(1204,8302025743849005637831),(1206,139654687866976),(1207,3416373),(1208,990910679572709509),(1209,4612068869479248314397),(1210,25692699239112873404039188),(1211,119307279974472),(1212,29319845709414273399390228),(1213,972895731106521223),(1214,3514709),(1215,123709488152729),(1216,3383655),(1217,9335052421375286984858),(1218,756658069954011176),(1219,115465033918152339079282710),(1220,703187724824897537175839735820),(1221,12987070831176964505632),(1222,14020097521897922011165),(1223,3121461),(1224,37783433305389451108917273),(1225,1391681012522254396),(1226,215423631761244696245591810068),(1227,972894631594893460),(1228,98966248267911),(1229,972894631460675720),(1230,108206203155103788065808425),(1231,2271904730338006202848682145497134),(1232,2531625),(1233,124259109773476),(1234,15839543333),(1235,136899399221272),(1236,122055791108238),(1237,136899398647832),(1238,841892317581220102634742194196),(1239,3449175),(1240,279803768724151286813908172808),(1241,3449161),(1242,2892105),(1243,279805884528888644087987830792),(1244,87045352421553790716674057),(1245,3137847),(1246,1724912745834758182),(1247,122609976647877),(1248,3456759802610970293228846808983953707041439748),(1249,15167496261),(1250,262470492258846274375257702404),(1251,1135039062660972740),(1253,13614165527149926465572),(1254,1589839394113216572),(1256,37783433305410893599178784),(1257,1860016886029533206),(1259,1387141674270367780),(1260,136899399237656),(1261,1387199404939059250),(1262,28412966877248819520938009),(1263,2793801),(1264,37782916796576829731733536),(1265,139103389196489),(1266,1396149973036736550),(1267,120411020517523),(1268,32039854985043498058162180),(1269,1384472),(1270,136345951674393),(1271,37783433354950489835978772),(1273,12987016787981905764384),(1274,12544200349122673680409),(1275,38388006895683748143300637),(1277,116556621946973),(1278,9371909852130196578344),(1279,1013431976446238861),(1280,3514697),(1282,13614165527149926465544),(1283,1017934476562047109),(1284,1585381974309830688),(1285,465523892125557326400555437718122614956036),(1286,68310359903299754909147156),(1287,114860497212360430753120276),(1288,139654687866934),(1290,136903559659574),(1291,911223011752229737491532685329),(1292,4584134092311321270224813182828564),(1293,7969930299079092641925),(1294,1711436584052219964),(1296,10330613552982870114321),(1297,999917878961135639),(1298,1711436586065436741),(1299,277331515939624790701357154348),(1300,99136086609449551411879944),(1301,99136086609449551411879961),(1302,136349105791001),(1303,279807698175895011507852148768),(1305,18135916674775919785852948),(1306,11363577184513824161817),(1307,3481929),(1308,2695449),(1309,29319845686869884097691656),(1310,11437445226701668032534),(1311,18740379517029239962648584),(1312,13023838211936069525533),(1313,8117526774611486359576),(1314,257506036793989633953746829320),(1315,1135023662652203101),(1316,138555176222832),(1317,1134975282328117273),(1318,972895731307806868),(1319,999917878962200726),(1320,27808430166941764950343700),(1321,15200689127221835259936),(1323,124259109470341),(1324,15237402456538739040278),(1325,4612235505416387600413),(1326,756658066396815385),(1327,1337586683192967176),(1328,279796513545776008663348224020),(1329,89464679944432381115809817),(1330,124825649627337670324174870),(1331,12544348967910376710169),(1332,99136086640974748803276808),(1333,38388006841633956014825497),(1334,114360954527880),(1335,14093884496544566927454),(1336,2576128490155799620174094440783916),(1337,314474553079809160784370073648),(1338,3137895),(1339,15503769766),(1340,12581147876616525348872),(1341,8523409190731657134287),(1342,1013430327178879174),(1343,208915598762076),(1345,136904230830134),(1346,1711436584052031547),(1347,279807698323500495343442067494),(1348,38387564205347329960124464),(1349,14020088513048594579485),(1350,2039920),(1352,123709488275639),(1353,8855401035659521876039),(1354,127008760733831),(1355,2576175538829722858170914072797232),(1356,12101573059248096878609),(1357,15905955972),(1358,129756533653668),(1360,108202919607636519171989542),(1362,136353871487108),(1363,8523368653936024158343),(1364,111225861386506744732450857),(1365,132506319429833),(1366,896316943107276935),(1367,8117549295912521187534),(1368,1017926228882399405),(1369,1720444885033402430),(1370,1720444884831576111),(1371,1720444882952527919),(1372,252559716987521837668862312452),(1374,999917329072070806),(1375,14094316844858177626215),(1376,10330559509787811454981),(1377,76775681912113108325081253),(1378,1139537711398584407),(1379,210015244607582),(1380,1720444882952609847),(1381,130857387614409),(1382,990910129817288852),(1383,99135754491495030974652441),(1384,99135754568063921825587208),(1385,10330505466592283009044),(1386,314466089639593433929370247185),(1387,111225344864159682557190192),(1388,10367538570177045381128),(1389,257506036793989630105254789128),(1390,257506036793989633953746812936),(1391,972895723387936791),(1392,1720444884026351671),(1393,76170591758970140204089492),(1394,8043748802220925706402),(1395,140203706310878),(1396,999917329072046230),(1397,108202698242201285109817351),(1398,1531292598890307652),(1399,9150557956290641444996),(1400,257515709381282286892631638024),(1401,89464311009554755215458329),(1402,262470492037476332790507159556),(1403,999917878961037335),(1404,8523368657784785150088),(1405,1117025213370474697),(1406,1022632168259496368033604354070),(1407,38388006895682650913603616),(1409,122408425186410819356295234),(1410,119688342092277903713206338),(1411,257506036793998641153001570312),(1412,12987070831177568526368),(1414,240188780329932554224498057238),(1415,29319919473846178935898120),(1416,115154243070420634778779670),(1417,968391031363379333),(1418,972895731106570441),(1419,8523413684433464918150),(1420,7261909808262209505806627541467208),(1421,972891882211819653),(1422,972894630655205523),(1423,29319919527918515347783700),(1425,38387896273767753061204000),(1426,1720444885033402462),(1427,114360954527884),(1429,12544348966810663755801),(1431,14020088513048997437500),(1432,1139534963693494445),(1433,116551789518869),(1434,7379269648765816537155),(1435,1148538315999994054),(1437,12987016787982040137801),(1438,314474553079800153585719410768),(1439,9335065929974743072916),(1440,1035941177416278153),(1441,1540298698834763798),(1442,37782510954692559136620573),(1443,81304430810679363213336642),(1445,569517707998579934010404946054),(1446,13208377720165357969481),(1447,1080925489729904665),(1448,15839584452),(1449,15503753325),(1450,14020565896260846583877),(1451,972895731307823254),(1452,122059683446929),(1453,136905171460193),(1454,562997787881807901),(1455,119687567288493311217205314),(1456,1067476821644869837),(1457,1013430876733325513),(1458,99136086640974748669124625),(1459,28412966742131483441569812),(1460,4612122917624860639254),(1461,37783101264009320020279328),(1463,137454457340082),(1464,1387141674270367764),(1465,990910679573217413),(1466,124258304163973),(1468,84628017354219986402648089),(1469,12544222866020157857817),(1470,139104865665236),(1471,1148544913740783817),(1472,11363577188362316300317),(1473,1017921280006226052),(1474,972895731106570390),(1475,262470492295739760873408970758),(1476,1855516035382657044),(1477,36875853429412795251048468),(1478,1720444885033271343),(1479,1544801748974714930),(1480,1013428677710028948),(1481,534855084371945943980223676552),(1482,999917878962176135),(1483,1121518367436087431),(1484,999917328870719623),(1486,7748727289401961281181636551303190),(1487,12987016787982039588881),(1488,103374594950229797806350343),(1489,986407079945396372),(1490,8523368650087397916807),(1491,11437373172956055117849),(1492,972894630990479507),(1493,15503753380),(1494,307645170876271197853706570218694704332880),(1495,11363757328497979400217),(1496,75264118773201901591314632),(1497,120411020517526),(1498,9335137987568781041812),(1500,130857387704455),(1501,9335065929974743187652),(1502,37783433282871452972195881),(1503,69294386217543248529812264674453372978),(1504,1062973768954380456),(1505,38388006954232195318513696),(1506,10810300992229699100713),(1507,66196658576715274691739783),(1508,1040453574143393927),(1509,131957436235919),(1510,11437445230550093045801),(1511,1932061834005872648),(1513,1540353673946349590),(1514,999917328870719671),(1515,10330613552982870097937),(1516,1945623766688825404),(1517,118211795820692),(1518,84627943648308485461057558),(1519,12987016787982039621649),(1520,309519165997544756919495245870),(1521,122059146608775),(1522,465523892287816603229916375061739807645702),(1523,172884213875458018691234231915361341915180),(1524,106390084321065883868069917),(1525,495214403721047781613299474457),(1526,10330415388002196004872),(1527,591805162583386717836973244550),(1528,8523368657784918974599),(1529,990909030104375444),(1530,1148554810352263394),(1531,2576128492272046993798198600974340),(1532,1472713363241877508),(1533,1711436585126027349),(1534,89464347903039054343864345),(1535,279808000370424893023302664236),(1536,12987079838376689066064),(1537,106390158108042179981795401),(1538,84931097580054907558871062),(1539,4612100396326377136153),(1541,2150098843603716468584700197396484),(1542,999917329072070839),(1543,1387177408666705956),(1544,99139259480959275338375193),(1545,10330559500991047294984),(1546,983009018435182895615164186628),(1547,99135754491495030840434713),(1548,2150098843603716459575852614696964),(1549,8276094665860639745236720230613024),(1550,15089828501747556081668),(1551,1711436585125765173),(1553,11437553313092724973609),(1554,14093884498193834369118),(1555,7261417109033268289162141384499241),(1556,13208422760010325221414),(1558,13208337187768711503919),(1559,999917328065257622),(1560,14093884496541143916583),(1561,38388006895661207014055961),(1562,123625283051928447866822660),(1563,115465033918169381509677135),(1564,10330361342607443001351),(1565,846840451219166216171825692679),(1566,13577884560991651110985),(1567,1010191111911895880212456988738),(1568,14905446623357811671084),(1569,262470492369558262365773406226),(1570,83568588398613),(1571,421971238626495623837783361260723659489286),(1572,767611684168060962188527058950),(1573,1117016417478811854),(1574,1012719580152844812904445411332),(1575,37782141979249549630447638),(1576,314470925933356879279032705049),(1577,14610330271413866733609),(1578,119688268305299409180672066),(1579,963883583378350223),(1580,3991983132392807325053001755931206494487461892),(1581,11363433064927097757716),(1582,56497869158019043824780075127055523860),(1583,99135754523020228232028167),(1584,108202919607636518030991401),(1587,8855247886883912065045),(1588,1008875042450939989),(1589,1017926229218082952),(1590,111225344837137533896097839),(1591,8855419053362740609158),(1592,99135754514013029111234565),(1593,15089819494548301324294),(1594,14093884496544566591535),(1595,945897415875457571913424764975),(1596,12101532537847171063878),(1597,314470925933343354736255344681),(1598,136349643087893),(1599,812122821762973230237036380165),(1600,103670075013913113367658534),(1601,1711436584253612092),(1602,136347831214165),(1603,1071983720075501775),(1604,136345952165973),(1605,99136086609449551411879953),(1606,5152356033651396646854040734843048),(1607,257515709381291294091886362632),(1608,132504910110884),(1609,10330505474288394600455),(1610,9408965509455546138774),(1611,129755862343813),(1613,419274401176599498545831742355587631128601),(1614,2535563671855448907461402672087084),(1615,136347830951989),(1616,138555108597813),(1618,10330568516987066195975),(1619,12987016787981905371153),(1620,1080990367828746281),(1621,113812943544456),(1622,12138466567739165966416),(1623,123708950888593),(1624,37480611401557445557133340),(1625,136342998818837),(1628,10330559509787341668357),(1629,15827743311141397766173),(1630,900773256620154905),(1631,128452537793668148296753200),(1632,990909029164548244),(1633,127007888842916),(1634,31435871731111196889522201),(1635,136900472389672),(1636,876598),(1638,1391626030229389320),(1639,16643424280),(1640,124258304303237),(1641,93998668456996079970009126),(1643,124825649627337669183201321),(1644,8523395679932774629508),(1646,1265541735216627734),(1647,11363433067675876753413),(1648,693309293558915852772340604950),(1649,3023159),(1650,9224371956933029675195),(1651,124809201172684),(1652,138555176222760),(1653,113809520992392),(1654,1139534964834541732),(1655,1139547059999383758),(1656,1387141674135879699),(1657,14905446626656480772125),(1658,1387141674538803220),(1659,124830113842983000930181145),(1660,421967749017621098016838501415330152333316),(1661,16710549532),(1662,99136086532888357612363801),(1664,1540300897656692758),(1665,11364311342172256772116),(1666,257509664014224383754369138696),(1667,139654687866904),(1668,1139531116745236676),(1669,1117002668414541833),(1671,3800421132487614603289),(1672,810731505945059460),(1673,1035911484024823841),(1674,12987016787980898795549),(1675,12986944719391476154397),(1676,7379517332449589927959),(1677,124826276857168573564903465),(1678,108203030288100962167283753),(1679,210023767433310),(1680,172882219891435472147105185094641662697513),(1681,1062973770028130437),(1682,8276094662233603991441753449431069),(1683,812186592599899358982828531782),(1684,15089733919008555704326),(1685,959381083329708168),(1686,9334863232799689334808),(1687,65894242622850079749456006),(1688,14295834787),(1689,8227819876156455968841),(1690,972891882211803271),(1691,12618036868861837647879),(1692,124825649627337670323806215),(1693,7969930299079092674725),(1694,8781690634858846077128),(1695,999917324843245639),(1696,102770058275970783923052564),(1697,10330559516384881221654),(1698,37783433305411991298613273),(1699,111225344864155832655675433),(1700,540419908405385789073630399235132445892629),(1702,1499176),(1704,13023815693936053395461),(1705,129756667912356),(1706,37782510923150869070585881),(1707,12618144960200965808201),(1708,16912449632),(1709,14942245541958624911366),(1710,314473646385417427662821318697),(1711,63140865403075485556377005533702864942),(1712,517250301749862841985589687369971832143918),(1713,9372026980363782439110),(1714,14020088508101261893661),(1715,8302025743299115630788),(1716,12987070831177568526416),(1717,14093884498193834295375),(1718,124826203002631686776643639),(1719,2292093043198753985496359578574870),(1720,1134975279375261717),(1721,1135039062661112004),(1722,12987070831176427577376),(1723,123709756711113),(1725,968391031363133587),(1726,29319587400947447055491097),(1727,138555176222744),(1728,123615100264526885496700934),(1729,623991300413729154540505931863),(1730,841831266642862133021270769670),(1731,12986944728737727979552),(1732,13208337187766832341039),(1733,2292184663154700393794776561139737),(1734,37782510914157413711216669),(1735,3062407236757427003399),(1736,990909029499961491),(1737,132504641216647),(1738,99135754491495030840303621),(1739,7708226811039982178460666365280301),(1740,138552828133500),(1741,2039860),(1743,12544348973407935283220),(1745,16710893622),(1746,136902620020790),(1747,93095183879787230118952985),(1748,1966192),(1749,7969930302377963323527),(1750,549711271832923659125763883158),(1751,7637681711578803675270),(1752,136905238364334),(1753,623994323872363664041674342532),(1756,136901411913752)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc541fac20b1b65 0x131c3d684531b62 0x1c0c5ad84fd13d6 0x1e6615586250182) (w 0x17542548bad058d 0x15bc28c87c1191a 0xa0c31287b10f7a 0x150c1ed8345019e)) (q (w 0x1c0c5ad89eb0f4e 0xad43de861d0016 0xadc24882ee858f 0x235450388430a66) (w 0xa0c2298405073e 0xbbe28c89eb019e 0x1e6417782ab058d 0xad406087b30f4a))) (q (q (w 0xbdc2e840c18c5a 0x15545ad8b510ade 0x33c1fd83a10be2 0x187400585d5151a) (w 0xad431287c10952 0x212c3d942c78e06 0x1ebc4f58283058e 0xb1e15a80cf0182)) (q (w 0xc545a8822d1b65 0x24cc15583071986 0x165c31282c70f62 0xad406087af151a) (w 0x23445d540c193d6 0xbbe54a8aa6858f 0x27ba1d0c315082d 0x34ba20bc4b501ce)))) (q (q (q (w 0x12461f583e30422 0x14ce19b8a9506c5 0x294a1bec00f06f9 0x5463745d199ee) (w 0x1e6626688328e07 0x250a381c0190e05 0x1e9658286fd0aee 0x16619c8059078d)) (q (w 0x2b42163c519058d 0xf1e269831911fa 0xdf20e7c10f039d 0x128449f437d802a) (w 0x116c44844cf899e 0x15dc5f048439b32 0x2b046398c149097 0x216614187cd0536))) (q (q (w 0x234640e845b1041 0x210e42184671121 0x50247ec4890e05 0x1c0a48dc6c90ce2) (w 0x2f7249fc4bd0986 0x30643bc828f1202 0x95414187cd042a 0xe6450d81ba9203)) (q (w 0x14d45e08305058e 0x187415982410416 0x14643128d9b04d6 0xfac38142418c5a) (w 0x10641c48be4858f 0x21cc24088b512ea 0x9544ee893507f6 0x1ad447c88ff01da))))) (q (q (q (q (w 0xfae4b386bd12fa 0x14d612084671135 0x14d449a82b31045 0x210c23680c1019e) (w 0x366c1a286250482 0x90422d87d30a6b 0x1e245aa841e9137 0x9dc35e864d12fa)) (q (w 0x33c12a8a0d0346 0x225428c80ed0952 0x22946cd80c108ce 0x904421845b08da) (w 0x1f4a4a1c3450c4a 0xd224a2c24108b6 0x22d45d5851905ee 0x3b41f589350346))) (q (q (w 0x3040678d9b0a4a 0x1894120884308da 0x1f444a2889b068a 0xfaa1a4c24108ce) (w 0xa3c0a0889703d2 0x14940898535121a 0x23fc072846708da 0x24ac35e86710d6a)) (q (w 0x90442182550692 0x33c6cd83450c4a 0x16e46cf41e98182 0x7a445288951286) (w 0x39449586bd12fa 0x119c22d88430692 0x9541a2824108da 0x189406080cf1b36)))) (q (q (q (w 0x19e4161899083d3 0x42c087801f000e 0x51409f898902ee 0x12c435e86710d06) (w 0xa0c3e6892b05ae 0x366c07280cf04aa 0x1432120c0c10312 0x1cec0a2841f0696)) (q (w 0x2244060867112fa 0x33a21a4c62503d2 0x7a444880c100ea 0x16c43b943eb8c4a) (w 0x1af44b381a307d6 0x90445084ab0692 0x39431280cf0312 0x225a1a4cd9b0182))) (q (q (w 0x2d4c2fb43eb8c5e 0x25cc20f85b905ee 0x25f407283eb096a 0xd24496892b0d7a) (w 0x33c6cd82550c4a 0x15dc53843498182 0x189430d83a088db 0x13bc35f43a18ff6)) (q (w 0x146418a855519b2 0x1e2416b85970be6 0x76c2ea87fb0c9a 0x24b449583a10016) (w 0x366c06782550c4a 0x18b445b41db8182 0xd2431788a503b6 0x118c22888a483b7)))))) (q (q (q (q (q (w 0x22ba0edc34903b6 0xe860ed86250482 0xacc41685430efd 0x1144060818907b6) (w 0x9040f48891080a 0xe841208a490c4a 0x76e312834903b6 0x36c21a4c6250fbd)) (q (w 0x2d6c18a805907ea 0x9ac06782830a32 0xacc31686251b36 0x19b4653405988a2) (w 0xfc28e431597ae 0x14640f48d9b04d6 0xe8602c87d0807f 0x68c2aa876504ed))) (q (q (w 0xc9417b8bab16a2 0x33c12a83db0a86 0x3b45ad856f0a32 0xc962548d9b0182) (w 0xfc2ea85551431 0x146406782550016 0x366c06080ed16b6 0x2fd43ed400b8952)) (q (w 0x7941d083250016 0x2e28c80590692 0x2c01fc2b30f8d 0x2e0ed81e90f9e) (w 0x76c005862f0fa9 0x2c0ed87d28017 0x17cc4c78b708017 0x6141e1858880b3)))) (q (q (q (w 0x83c134820b14ee 0x9ac31280091b66 0x7a45f780111b36 0xa0c28c800b085e) (w 0x9043e74011819e 0x76e0f4862f110a 0x1c8a120c2b31039 0x50c09f89f3095a)) (q (w 0xa3c36486710e76 0x207c5ad8011037a 0x2da449a82b3104e 0x366c12a82830f9a) (w 0x76c2cb80cf0226 0x208a134c0c10016 0x9a4192c2b30c5e 0x100c0ac863e84d3))) (q (q (w 0x26540d38cf905d2 0x8543568d490cf6 0x6fc47c82830f9a 0x95408988ff051e) (w 0xd2631788b482b3 0x35b425c43a1987a 0x190c39681991836 0x155c06d863b0c82)) (q (w 0x307c51981a70bea 0xb3c60785d910de 0x178443983a102b2 0x23fc3b3873f1256) (w 0x19bc339896f120e 0x150c0a1866b0cd2 0x14940ed826900ea 0x44c12a82830f9a))))) (q (q (q (q (w 0x165c06780c10016 0xc6424a41db9b36 0xc0447a84010ed2 0x18dc0cc86df057a) (w 0x17d42ab80db0c82 0x21bc60f8b71034e 0x5641678c0f0bb2 0x23fc51b85e110e6)) (q (w 0x19a4337896f120e 0x95414187cd0cd6 0xc02134c54300ea 0x1d9c54c85ad0716) (w 0x9341ef8543146e 0x17d42ab84b88743 0x6441d08785183e 0x24a21d0c5d9059e))) (q (q (w 0x157c37e84ad0aae 0x10041d083db078e 0x1cb40cc86df057a 0x190431b86870eb6) (w 0x21cc16f83590c76 0xa0c3e688ff174e 0x2f742a1807504aa 0x1bfc07480db0226)) (q (w 0xaf62ec820704d2 0xf1c24f89c50ed1 0x10e40cc8b8e8743 0xc7c2008c830c82) (w 0x1b7c39588f50972 0x167c0fc43c78bea 0x18dc18f81c5159e 0x17d42ab83a1078e)))) (q (q (q (w 0x1df434c86ed183e 0x1f3416785d9057a 0x150c03a82550506 0x3a406d811317ba) (w 0x23d215ec2690dfe 0x314c36e863b063e 0x306434c86ed03f2 0x1d414187cd02b2)) (q (w 0x26845fe43a18a86 0x150c12581a50bc2 0x394666892a878f 0x2f7406d83a087eb) (w 0x9a415e86ff01d2 0x44c03a83f5078e 0x13fc494426984aa 0x2c06083db019a))) (q (q (w 0x151c28c834903b6 0x150c13485450a96 0x2c06080cf0a4a 0xfc066c1db1b36) (w 0xfe06081db0312 0xc92134c92b0fa9 0x16201fc0cd007e 0x221202cc0e505ae)) (q (w 0x7a4060862f197a 0x1b1a01fc03f03b6 0x440de828f055a 0x366c12a81e500ea) (w 0x3042cb80cf0226 0x10bc6cc81e91122 0xfc4968b5b0016 0x189401f8ce90c4a))))))) (q (q (q (q (q (q (w 0x17840ac400b951a 0x852008c2551256 0x1f342f08b711a92 0x111201fc2550506) (w 0x1242060c40d024e 0x35dc5b183670812 0x34ec64840cd860e 0x1f22067c3ed060a)) (q (w 0x175425483fb026e 0x12f424c8426826f 0x13bc67241598bbe 0x9544c841db8816) (w 0x2f8c1a141e98596 0x119c09b881e855b 0x209440e847111a2 0x191461241378016))) (q (q (w 0xc840768d84857b 0x6241038d8905b6 0x2b5c4c58ca7049e 0x1d2c3b3873b0bea) (w 0x1e4c3ca8951120e 0x17542b8878f0f22 0x135c29e8b3d0ab2 0x81e1ed84a9057a)) (q (w 0x81c4878a71198d 0x134458186b30da6 0x15642ab82bd09ae 0x207c3d384a9167a) (w 0xf6c410845108be 0x206c09b87570a7a 0x208c0058825104e 0x4de31688290c5e)))) (q (q (q (w 0xb7455a8189145d 0x181c15d86d30d5a 0x1c4455a8cbe840f 0xbe43b7841f0da2) (w 0x3b41ed82070d9a 0x1f1a103c6070576 0x209c40d820705a6 0x29bc268857b0a7a)) (q (w 0x20942b8862f1046 0x81e31688290016 0x1f1c0c48a4113e5 0x20a43178823040e) (w 0x207c09b8d9b0c5a 0x208422f87a708a2 0x209431788230eae 0x81e31688290016))) (q (q (w 0x8843fc81890da1 0x9dc13a85290a1a 0x19344c087670e6a 0x1c54385871112a2) (w 0xaac16580ed0832 0x16ec2db85b90bba 0x4dc2b88827040e 0x114440f83db0a7a)) (q (w 0x1d5c410845f0f4e 0x2c412862f1046 0x207c4c2862d1052 0x208c3ab882108a2) (w 0x20a400588250c5e 0x297428642078c5a 0x81c3ca873b130a 0x114422f881f0f4e))))) (q (q (q (q (w 0x20943ab83db1042 0x20a431788230016 0x1dc40f42078c5a 0x81c40e88d108ce) (w 0x1f1a09bc137105a 0x81e15582cb0c6a 0x4de09b861d105d 0x25643178a5d1045)) (q (w 0x93e39d84a68443 0x7a2155c9bf1261 0x2ec43d386b11626 0x1eb409181271032) (w 0x10144988b95025e 0x2c8c26689fd05ea 0x17ac3f287c70962 0x2c41285711046))) (q (q (w 0x1874110882f0baa 0x207c31688290c5e 0x20b209bc137040e 0x2c8a09bc1370c4a) (w 0xc4c52641e98b72 0x8b46618590840f 0x2d62105c56d0416 0x3a40a0422189f2)) (q (w 0x4dc41542bb80d6 0xcb422e880e826f 0x23ac538860885b7 0xc9618b8d2685bb) (w 0x18ea1a4c0ed18b9 0x4440868b5f003e 0x4fc0a286b91312 0x4cc33587350d06)))) (q (q (q (w 0xe8625880e50c9e 0xf1e1ec855713c1 0x2632130c2610595 0xd52205cc251242) (w 0x80a1aaca2507ae 0x1e24507440d84fe 0x1a140bc445f8e2a 0xb2a238c4b508be)) (q (w 0x9ac08142818502 0x3ee07d82ca8207 0xb2a080c1010595 0x9f4165427f84fe) (w 0x97e12f82ca84fb 0xb2a0d8c1b10595 0x6e416541b5836a 0x6ee13581ba8373))) (q (q (w 0xb2a068c26b01a1 0x1ffc16540ff81fe 0x126649282ca8923 0xb2a24fcb130595) (w 0x9ac08344b98fd6 0x13e61358c66820f 0x98a27fccd10595 0x9ac696426384d6)) (q (w 0x152e1358b828a6b 0x34422afc26b1589 0x2c74165458984d6 0x16c613588448b23) (w 0xb2a188c3110595 0x2ac4165430f861e 0x17761358bc68b77 0xb2a2fbc26b1331)))))) (q (q (q (q (q (w 0x7fc16546079662 0x9ae135875883ff 0x2262165c40d0595 0x2e02206c89f0016) (w 0x43c61c460984aa 0x19ee28c8b748c8b 0x1a0e0fc874706a5 0x2fb2358c1a504f5)) (q (w 0x308c60546d380e2 0x14a236fc255051e 0x311a391c4190b7a 0x1874458472b85be) (w 0x1a44e082df0e5b 0x7d40fb824b048e 0x21a44548a8d0a7e 0x42c4f286bb0d3e))) (q (q (w 0x95435a88ff051e 0xacc41081c71b36 0x7d650a800b114e 0x43c0fa872b0e59) (w 0x23fc4f2828f0216 0x95443488a90d6a 0x208450a81c71b36 0x369c00588a70566)) (q (w 0x366c12a8625115e 0x246c14741f5942a 0x259c254863c8e5b 0x276c4cb463d81da) (w 0x3a466f47479346 0x279416f86de8eb3 0x2bcc36fc1a7034a 0x1ad435d88ff0d3e)))) (q (q (q (w 0x1d962ea89908eb7 0x10362068077114d 0xb1a3b7c835132d 0x101455742c787c6) (w 0x17244cb43e3889a 0xd9c02984b9061e 0x2a72029c59106ba 0x404020842905da)) (q (w 0x1dce2c888770372 0x2dfa3bfcad3111d 0x110e19984430b92 0x8962ac86510449) (w 0x19464568bdb111d 0x1e244c684f711bd 0x22b412a892b0c9a 0x1f1e68d87328f4f))) (q (q (w 0xd7c3e4c04f16ad 0x3ec24f8877066a 0xc0c1cb88dd0f4e 0x108c456888f089e) (w 0x1944211c8ad109a 0xe5c39846518fba 0xcb437387a78912 0x25c23f2c44f06c6)) (q (w 0x35ec2f447eb81fa 0x1b9c25f84bb0032 0xd7c4018dae8bd3 0x139c2028307132e) (w 0x68438182c715ca 0x1b9c25f84bb08aa 0x312c3d184bb8bd2 0x12ee37384bb0c56))))) (q (q (q (q (w 0x23e41378b9d0879 0x1dc42345e9923e 0x1fee2c78aca80ef 0x35023ffc2d71515) (w 0x462407c96f12a2 0x46620c841f0716 0x7d60fa82b50f65 0x1d34614438b915a)) (q (w 0x30a240cc6c706ea 0x20645e6481b97fe 0x1b5c1724819838e 0x8bc02042098412) (w 0x2182020c1b70a42 0x340a0dbc7cb05ae 0x11a44cd422f853e 0x20763ba8d310112))) (q (q (w 0x69c2df8d1d0e49 0x1c9613d8275034a 0x193a40fc24718d9 0xdf2410c2d70962) (w 0x146c1b183990776 0x101c2e48469060e 0x20743ba8d310112 0x84440a87028113)) (q (w 0x197c1838d77097e 0xc243ba870500fe 0x5f2108c4690112 0x15c3818489091e) (w 0x1dd438283bb00b6 0x197c1cb84690612 0x1c1403f83630112 0x22423483090eea)))) (q (q (q (w 0xf840f6417d860e 0x1fc0be836683db 0xc2418387750e0a 0xbc20bec08908d2) (w 0xeee1b3835d00fe 0x67c1b180910a95 0x3fc3ba8d3105e2 0x11a40448309060e)) (q (w 0x123c19a82ac8123 0x545d283630912 0x197c1cb809100fe 0x22418483bb07ca) (w 0x34c4183877508d2 0x158435f407f82fa 0x354a044c4c919ce 0xc404985b30402))) (q (q (w 0xf940448407132e 0xd741cb83f107e6 0x24603f830706c6 0xc1c1818d090111) (w 0x16cc29140938f46 0xc401d836701ff 0x111201dcbdb060e 0x2f6c03f803b0b12)) (q (w 0x68c619403b880a 0x13dc220417d9922 0x1324648840f02fa 0x5f625d80930912) (w 0x186c56180cf0375 0x5f445c40cf9922 0x33c3df88dd0fba 0x205c64883670066)))))))) (q (q (q (q (q (q (q (w 0x24c01d84890992 0x1fc18384bb0666 0xf041a1403b8122 0x18c43d6409386de) (w 0xec04880cf8686 0x265c0cd8b6e82fb 0x312c0448407091a 0x244049817d065e)) (q (w 0xf0c2da40938076 0x34242b08cef15f6 0x24e04883070126 0x24c6618249019d) (w 0x24e01d8091060e 0xd0c31586230f59 0x24401d80930016 0x2aac39484c88077))) (q (q (w 0x2ed413585c90102 0x242fb85dd132e 0xee03f83070076 0x17242048a070205) (w 0xc1c01d8425085a 0xf946d5403b80fe 0xfc40444091802a 0xddc179835d084a)) (q (w 0x164469882f106e2 0x34d2044c3070076 0x1262048c09107da 0x222049c4ff0b92) (w 0xec04983070122 0x24613f85228113 0x624286866d1219 0x1f743df88b910be)))) (q (q (q (w 0x242067c07f0716 0xdec69a89970b66 0xec2c88d310126 0xee0448407060e) (w 0xdf2044c4d5161d 0xa5a048c409080e 0x1461b08051009e 0xc1c028805b1559)) (q (w 0x237a028c9a30b96 0x24e56a805b8c3e 0xd8402b8a9b016d 0x71c049879d00fa) (w 0xd1449982a71056 0x22b423088b9081e 0x230c1838523089e 0x119c42f80091986))) (q (q (w 0xa02004c0510076 0x240ff88770202 0x268c2e5803b08ce 0x1f72004c30701fe) (w 0x135402d40518962 0x22e422788ad00af 0x24e01d846708c2 0x1cfc18b867319c1)) (q (w 0x62425885070c1e 0x14e205bc8ad0226 0x1f7207fc1bd038e 0x217c4998093016e) (w 0x22e422783070532 0x103c01d846708c2 0x6345044093868a 0x1e7451086730e7e))))) (q (q (q (q (w 0x6c4415809307e6 0xa6442f81130012 0x119c45c844f115a 0x103c1a2893308c2) (w 0x119c45c80510076 0x2372004c03b08c2 0x119c00480938c4e 0x35143ee40098076)) (q (w 0x237c2ea80b789aa 0xd14499861f02fb 0x22b423088b9081e 0x119c31388dd089e) (w 0x16a004c0090076 0x21ec43b403b95fe 0x281c0048d77058e 0xc1c21285c90812))) (q (q (w 0x61c3ce88b908c2 0x66e03f87bf0fba 0x246bb82c7005d 0x22e40cd8c4b014e) (w 0x1efc3ee81870f3a 0x26a45d4402f80fe 0xbc05d807d0e0a 0x12fc625894d014e)) (q (w 0x1f740c3879d0336 0x22e42308d77058e 0xbe03f87bf0012 0x1f647c891f12bd) (w 0x1fc3df89ed005d 0x29e266817e805f 0x9ec0cdc24719e5 0x190c36681a715ba)))) (q (q (q (w 0x349469b83d10942 0x14fc0538b0f0a0e 0x23e44b788cb10ea 0x19cc39f8d150cd2) (w 0x208446e82631186 0x39403081450cd6 0x2244a440a78f7e 0x32405387c507c2)) (q (w 0xc40818589017e 0x514335882111ba 0x1f740728061005e 0x1fc3df800911ae) (w 0x1c1424d8d908113 0x1f14040808b194e 0x235c03f87bf026e 0x13544a440818012))) (q (q (w 0x2fcc24d85070117 0x16b2053c02f0812 0x93425084d30cca 0x67e1f08ca7173e) (w 0x29c0cf878d0f39 0x2240408c5b0a7e 0x19bc3b3896f10ea 0x230c339873f1a2a)) (q (w 0x19ac41088dd04c6 0x394030802f028a 0x1efc00488d70fba 0x5cc653408180fe) (w 0x16840f940898162 0x217c6c781c51876 0x14340ff82990346 0x1842048bf30936)))))) (q (q (q (q (q (w 0x23e4040800911ae 0x3294337869f0cd2 0x29e017807f0f7e 0x1e741f0824d0111) (w 0x19640538705010e 0x3dc0218ca50cde 0x232c43a840f1a2a 0x2446b8061005e)) (q (w 0x38c06c80d70102 0x21e03f87bf0fba 0x50c044c1130921 0xbc043873f0ce6) (w 0x20403f87bf00c2 0x96c12586ae810f 0xa3c583836d046a 0x14fc0e38323147e))) (q (q (w 0xd6c2c840a78226 0x13fc54a8877162e 0x133c05388c30a32 0x21d4183885f0226) (w 0x23fc0f280811196 0x19cc39f8d150cd2 0x1efc0308087028a 0x235c01787dd00fe)) (q (w 0x21e04082990012 0x21c053c2a7026d 0x2e1447e40818102 0x246a983a3157a) (w 0x21e22784050dce 0x10141a284230889 0x21a058c8ad089e 0x20ac3f180c70402)))) (q (q (q (w 0x2044568bdb0062 0x7dc0de8296810f 0x2084291869b0346 0x33bc39888dd0746) (w 0x14fc0948b850912 0x121405888c310be 0xc1c2c880c70196 0x1fc3df800911ae)) (q (w 0x101437387dd00c2 0x2f6c01880d7089e 0x21e0438081115a 0x4c4401865110bd) (w 0x113c01880870e0a 0x22b45ed86e7080a 0x1efc00483450102 0x2b6409e408180fe))) (q (q (w 0x14a043c113038e 0xc1c69880310206 0x35dc163846100fe 0x2c604088b90012) (w 0x2c45c88b3f0edd 0x22e40048461060e 0x2f3c09940b18102 0x1efc0728061005e)) (q (w 0xb5c212849b00fe 0x1f742048bbb11ba 0x118418380b10b22 0x3da040c0811172) (w 0x24343c08d1501b2 0x21a058c6690e66 0x18e43f3824b00d2 0xb9436a86d90cba))))) (q (q (q (q (w 0x1fcc2df825b185a 0x23fc4c08291051e 0x21e0e3853f0162 0x2f6c24f80fb0e09) (w 0x314404340b18012 0x35ca043c53f039a 0x1dca065c8c30a32 0xd7c2608c4b0662)) (q (w 0xc1c0048d77058e 0x21da07bc4610102 0xb2c080842100ba 0x268c2e5828103fe) (w 0x17604083070362 0xcd41e58299019d 0x108443b836300a6 0xa040ff80d70202))) (q (q (w 0x20400483071a62 0x1242029c0f70936 0x1e7439f86730926 0xbc1e583e70a1a) (w 0x1efc02e882b0936 0x33e07b88b900fe 0x14fc081ccc50921 0xd8418b832f1186)) (q (w 0x2f6c67788ad019e 0x14c0da827f0ada 0x1efc00488d7060e 0x174415808100fe) (w 0x9f44d140538746 0xc5c08140cf8b96 0x4a646b853f0207 0xf9c286869d0f39)))) (q (q (q (w 0x33bc09483610796 0x235c45c853f0936 0x184c5e580b28253 0xf9c3d380a10c66) (w 0x1cfc351806f0f3a 0x126c1e583970a1a 0x235c45c88c30a7e 0x28408183608143)) (q (w 0x2f6c29f88ad0252 0x6e40da827f1186 0x148c2e285190346 0xc1c06780530a36) (w 0x1fc3df800911ae 0x20ac07b8081005e 0x15c45e1405380ba 0x44c043405d89aa))) (q (q (w 0x20ac465887510be 0xa6415380878f7e 0x9fc3ee8cc31186 0x22b403f802f081e) (w 0x2446b80530dce 0x103c14c80868143 0x1b9c456802f00fe 0x2446b88c300a6)) (q (w 0xefc04840878fba 0xcdc5dc836118d6 0x241838d31061e 0x6c44d140b38812) (w 0x2fcc43c80b3010e 0x14c04083070142 0x22e423080cc810f 0x2046988053010e))))))) (q (q (q (q (q (q (w 0x35dc163836680a7 0x2418388b908c2 0x174c5ec40878102 0x4f403187250c9a) (w 0x232c43a8abd0212 0x22b43a484f70a7e 0x208439a866b0f16 0x20ac43a88cb01ca)) (q (w 0xd7c59b88168143 0xccc05088c28167 0x22b422780b3062e 0x232c43a882b0f16) (w 0x1cd4335849b09fa 0x28646e80e51042 0x162464b820b09e1 0xe5c40b8abd091a))) (q (q (w 0x2f6c22783670fca 0x204004807f060e 0x21c27e87ad00a6 0x3361e383a08167) (w 0x28406680b31159 0x21d400488d7060e 0xbc465807f0f7e 0x237404380530102)) (q (w 0x34a2050c7dd0936 0x282059c8e9194a 0x28602988dd193e 0x309445684cd1819) (w 0x2dc442f80cb00ba 0x1e243be864d123e 0x1f7407282d7131a 0xc1c24d80a111be)))) (q (q (q (w 0x1fc3df800911ae 0x23740438053005e 0x1f7416b80cc80bb 0x235c46587bf10ea) (w 0x24017805111ba 0x1b9c456805311ba 0x17603f808700ba 0x3492050c05111b9)) (q (w 0x91c39f80cb8d5e 0x2b7433982d3059a 0x1a40d387810b86 0x232c43a882b0a7e) (w 0x2522066c7bf01d2 0xc5c21b85b914de 0x1cfc28583cb1a56 0x19a433988f9123e))) (q (q (w 0x235c0438081005e 0x14c13188c30012 0x33e03f87bf00ba 0x33c5bc829d10bd) (w 0x98c46187dd019a 0x14c04387bf00ba 0x1fc00488d7005e 0x22e02e80870116)) (q (w 0x33bc19685891725 0x22b45ed86e7089e 0x1fc183801d0116 0x22e02e80530102) (w 0x113c677832d06c5 0x17404083070dce 0x23e426a895e8103 0x313469240cd923e))))) (q (q (q (q (w 0x39430c88df09aa 0x14c01788cb10ea 0x1fc3df808b00ba 0x235c0438081115a) (w 0x1f7439986690012 0x12bc1c88174819f 0x1a143b386fd0b52 0x1cfc39c8ab711ca)) (q (w 0xb043bd85b90586 0x15c44058a6f1a4a 0x19e430c88df09aa 0x1904003863b0db2) (w 0x4440868113183a 0x1f207bc8cb10ea 0x252403ec4d50ae2 0xbc3ee80e501ee))) (q (q (w 0x2446b80870116 0x17402982631186 0x204456807f0f7e 0xbe067891f11f2) (w 0x30a2040c3db1ad1 0xf541a640878ff2 0x8cc614408b85f2 0x2d7403b40cf956a)) (q (w 0x11c0798bf881ef 0x107c3b4883d07fe 0xf6c17c883b0116 0x107c1c08c5c8117) (w 0x16e455f883881e7 0x2bdc29641038ae2 0x4c636f89668253 0x6e398800b0035)))) (q (q (q (w 0x1ec209ec4e30e61 0x321a0b9cb33188a 0x40c20c419f877e 0x80608988f2839b) (w 0x23fc48f8c3113c9 0xdcc1fb420b85c2 0x1d5c3de423386f2 0x9ae2eb8b2e8493)) (q (w 0x9f6085810f0c6d 0x294214ec9fb148d 0x297c57942a78b82 0x1de42a842ad80ea) (w 0x51409f8d1700d6 0x4da160c6710e76 0xde426241b18362 0x7a458f42c786de))) (q (q (w 0x47c092887683d3 0x496017889e823f 0x4da165c7870bf1 0x133453942b38566) (w 0x309453a8c6085cb 0x1ffa178c5710a7e 0x187445e43098baa 0x346c35a43238c5e)) (q (w 0xcbe03f884e865b 0x17e200dc3e90035 0x2b92198c2d70962 0xcd4202830302b2) (w 0x155c2568b3c82b3 0xd0e1e88326866f 0xd3643b862d0e09 0x572131c13504c5)))))) (q (q (q (q (q (w 0x179c0ed415d84ce 0x99e27a833a83b7 0x1da19dca6700ed 0xdbc3a1435b922a) (w 0xd86279844286bb 0x1bc21b3ca5b00ed 0x15142ae43718342 0xdee29f881e86f3)) (q (w 0x267a0d0c1a1061d 0x1514513430f8a8e 0x33e11b80ce86fb 0x89211bc5791095) (w 0x313c03b42258a8a 0x8be15a822e8743 0x1ff21d1c1a719f1 0xfec65d42eb85d6))) (q (q (w 0x1dc2ea87ff0f0e 0x23e04781368777 0x4da042c085026d 0x74c09b407b80f6) (w 0x75e0eb813683a7 0x4da0eac1d5026d 0x6cc09b41af835e 0x4de10181368367)) (q (w 0x6720efc1e503bd 0x7940dd419d83ca 0x2560f280948377 0xb7204bc1e5012d) (w 0x15141da41e5958e 0xb7627b8ae88407 0x6ea1dac1b10a3d 0x8b628d851f045a)))) (q (q (q (w 0x156a1e0c2b510ed 0x36431d82c5090e 0x1f34071816d02ca 0x1a1c0c841658506) (w 0x2ae21acc0e506b2 0x136026831d0576 0x3a40a0802304ed 0x356c42086408577)) (q (w 0x112c1ab84448787 0x11fc1a5816886af 0x114003867902b6 0xf4c04c40078186) (w 0x1c58282050a0a 0x2dec3dd838d0eba 0x23dc32986bd12fa 0x11408d86370c76))) (q (q (w 0x2904407866b028a 0x23da003c0c301da 0x1c08d8179126e 0x203c3358145008a) (w 0x2572003c0c301da 0x9400f82710b82 0x251c4d6401f8046 0x1c0bb868112b6)) (q (w 0x203c3358145003e 0x308c0d5400781da 0x19fc34088ff128e 0xb34362890a803f) (w 0x15fc306402385a6 0x2dec1c68349160a 0x27940de8136804b 0x9438a86cb1846))))) (q (q (q (q (w 0x1840d180230f22 0xb8431d80ed028a 0x92011c64119e6 0x1ad435e891f12fa) (w 0x940118276804b 0x18ec3208cf305c2 0x1832011c25501da 0x1b2c48f89e50476)) (q (w 0x120c1a487150e16 0x5d40ad836b06d2 0x19dc076801f0046 0xb34169821505c2) (w 0x2640578504803f 0x1432011c655160a 0x1cd40ba8023070e 0x106438a89510d0a))) (q (q (w 0x51400f85b90586 0x7e33b82d301da 0x25bc47f890b04ed 0x1a3c00f866b0cd2) (w 0x43c12a877904fa 0xb4c16680ed0216 0x112200fc189000e 0x1eda011c12312ee)) (q (w 0x4f2012c00b056a 0x10146b3404589ce 0x119465987be815f 0xc3428c851f0362) (w 0xdcc1ae88d70a86 0x4f62318461111e 0x50403080bd1a15 0x44c13b86bd0ce2)))) (q (q (q (w 0x217c09e815b84aa 0x12fc05788ad1a9a 0xbb41ca84650f7e 0x150c28f81b10346) (w 0x223c1b9835d11ae 0x146428d856708c2 0x235a09ec463061a 0x4f436781698c62)) (q (w 0x4f62318461111e 0x29c40bccd4d10bd 0x241c3c986f31566 0x136c26c87490e9a) (w 0x17541dc86610ae2 0x18a431088dd11be 0x145446188751196 0x1e746858a688357))) (q (q (w 0xdbc0d586be8363 0x2bc456837306fe 0x118444784bf061a 0x118c1d3863111ae) (w 0x81608981788357 0x5fa0d8c1b1111d 0x31c31088df1a66 0x102421580c78192)) (q (w 0x1ec2b1834d11ae 0xfbc05e83a9010a 0x12fc18680af115a 0x2162318461111e) (w 0x1d546ab80cf0b19 0x188446f85d51246 0xdfc2aa856711ba 0x1d0211dc8751196))))))))) (q (q (q (q (q (q (q (q (w 0xea2138c8c3040a 0x23e4461823b0a22 0x1bb4483891f1302 0x230c18e81b10dde) (w 0xb0e685879d111e 0x12fc1d481ab014d 0xb0c05341ab861a 0xdcc0d581210736)) (q (w 0x22b423287bf027a 0x118425f830d015e 0x6ae231863111ae 0xf7c310827111bd) (w 0x214447879d1a16 0x235c0d5856705da 0x2bc45684610c62 0x11943df84bf061a))) (q (q (w 0x1242042c4631186 0x223c23287bf1a1e 0x6ae23188c308c2 0x17dc44780c70699) (w 0x2bc456822d10f2 0xcc0188cc0818f 0x11940d580c7017a 0x2bc45688c308c2)) (q (w 0x8ec14c403188c6 0x241c47c8981123e 0x1e740d886ef0dda 0xe6417688d70062) (w 0x1d418e813d0ac6 0x214687885f0c52 0x118444784650f7e 0xc3405788ad1186)))) (q (q (q (w 0x1ba018c463097e 0x1bdc29186a30346 0x4f40b4879d0362 0x11943df8085063a) (w 0x22b44618461111e 0x118c25f830d015e 0x6ec0d5406f8062 0x26c1d4809d0a46)) (q (w 0x214018806f07de 0x12fc18680af115a 0x2b84409403188c6 0x2e41a6406f91be) (w 0x85c12f82810202 0xbb459381ff101a 0x18a428c85bb0a42 0x1d9c50b879d07de))) (q (q (w 0x1a7c1b9835d11ae 0x50c3378a37027a 0xc414c885f0226 0x12fc18680af115a) (w 0x1efc230888f00ea 0x1ba042c46308ca 0xc5c29d856f0c42 0x6f41fc843b0872)) (q (w 0x7dc215824b048e 0x2140d1827f148a 0x21d4465813d06fe 0xdcc1ae88d70a32) (w 0x1a7c334891f11f2 0x217c08981430cde 0x2bc45680310532 0x223c03a84bf061a))))) (q (q (q (q (w 0x118c23287bf08c2 0x44c1fa87dc80df 0x1d4456808584aa 0x143c0bf409b8f7e) (w 0x298204ec5530592 0x232c15c8c531966 0x85c2b58d22818f 0xd3400e863b018e)) (q (w 0xc340de81dd03b2 0xd7446b8875101a 0x31e28c826506e6 0x19ac4b7892b0fb9) (w 0x173421580d7028a 0x274063829704a6 0x1d40848111021a 0x1184447809b10be))) (q (q (w 0x1efc037826311ba 0xc3405788ad08ca 0x118c1b98031097e 0x282c21888f48137) (w 0x25bc03a8759177e 0x27637e86dd11f2 0x31d411a8239160d 0x1b3404e82570d5a)) (q (w 0x247c51b86f31a02 0x19a4337890711f2 0x1d5404d81430cd6 0xdfc31088df0baa) (w 0x21d4465813d081e 0xdcc1ae88d70a4a 0x2374230888f00ea 0x22b423287bf04c6)))) (q (q (q (w 0xc425f830d015e 0x56a037c06f08c6 0x68c6a6885f1966 0xed428f856705da) (w 0xdbc03786bf072a 0xc3405788ad08c2 0x118c23287bf097e 0xc428c837306ba)) (q (w 0xc5c18088fa80df 0x75c32185370dc6 0xfe420482f30086 0x4ec07480db0856) (w 0x20340ad840f01ae 0x5e44478875115a 0x159c17681a30366 0x1afc1ca83b50a3e))) (q (q (w 0xd74186837f06de 0x2f204dc51906e6 0x119423085f7012e 0x173409582f2812f) (w 0x203443f842b04ca 0x27404b8a2c813b 0x4f4037809b0a32 0x2bc23287bf08c2)) (q (w 0xc423184bf061a 0x148411581ba812f 0x26c28c8097074e 0x11943df803100de) (w 0x2bc2308463027a 0x148204bc4bf061a 0x1c9a01cc3a70072 0x1d9c4668c5b18ee)))))) (q (q (q (q (q (w 0x1e14339864d123e 0x17542f987890efa 0x39416b862111be 0x15543ee88751196) (w 0x146404b80390752 0x26c1b9835d11ae 0x2374230813d00de 0x22b423287bf04c6)) (q (w 0x118c25f830d015e 0x48451640398062 0x1bc1b98039012f 0xe623184650f7e) (w 0x237401c808510bd 0x26c03a88ad04c6 0x2bc09e803100de 0x118444784bf061a))) (q (q (w 0xe623184650f7e 0x1f740c380b90f39 0x2163df80fb069a 0x27621585cd0501) (w 0x1e72042c1010109 0x2a543ee8187016a 0x27420481b9069a 0x159c17680850856)) (q (w 0x1efc037837306ba 0xc401c851908ca 0x21625f830d08c6 0x13e0c1804f0175) (w 0x28c0898439099a 0x1bfc0b78164813b 0x1c744d786730ece 0x10c04e87210e32)))) (q (q (q (w 0x10e1fc840905e6 0x1d54021827f0855 0x1f7404f862111be 0x235c456880d1196) (w 0x26c03a837306ba 0x1184447813d00de 0x217c2dd84650f7e 0xc4405784630532)) (q (w 0x148425f83a90072 0xc340188519010a 0xdcc3df806f012e 0xd3201cc46308ca) (w 0x163c1df82ef1636 0x10e1998acb0a32 0x1be0c9845d0bfe 0x11e023804b0281))) (q (q (w 0x26043c487131021 0x184a042c6b50c9a 0x25e4c08c610ade 0x295a04dcb4b16ad) (w 0x1f2204ec5190366 0x2dcc2c4409f866a 0x43c1d78326815f 0x111c18b82f0816b)) (q (w 0x10145cb812d099a 0x247c081876c818f 0xc5c3cc41039302 0x4ae0c980428243) (w 0x4ee4248b590129 0x112409ec5ab0305 0x26e202809a82b7 0x33d20b2c2b51171))))) (q (q (q (q (w 0xebc21c4169859e 0x36041b641938876 0x6ae5f08557181e 0x34120ddcccd04f5) (w 0xd320ecc069034e 0x3e00780150032 0x170420087591415 0x6bc28e401591c6)) (q (w 0x87411340198ad2 0x34009834c83bb 0x28746cf400d802e 0x4e2548951120e) (w 0x1ed200bc1891a29 0x4b402f416582ca 0x17e19e81d700f6 0x168a03dc3011079))) (q (q (w 0xc8403341d78e8a 0x171c18b809680cf 0x28f408484450892 0x67611f819c812f) (w 0x2f74531810b0f3d 0x8743bc8c52843b 0x87614187cd17ba 0x2e62113c51913c5)) (q (w 0x2e52115c705076e 0x34382822b08ee 0x9741ff876c8457 0x8d61e7871e845b) (w 0x77a11dc1c71035 0x255c28c85330b16 0x1fd211fc3051596 0x8413e81390d1e)))) (q (q (q (w 0x15602a819c8043 0x5209cc2cf1509 0x3a00ac07515a2 0x49c1a6419d897a) (w 0x16ac2988340824f 0x97607e820684a7 0x2b32131c0fd0781 0x17841bc4265856e)) (q (w 0x15e41238d4684e3 0x9d4658827684fb 0x9fe59a886c84eb 0xada15cc35d0e61) (w 0x2bba161cbb3170a 0xc0c5b9884d02b2 0xbc4474159889e 0xd32177c6cf0593))) (q (q (w 0xc0e20280f917e2 0x16242fb86e70135 0x34155839e8623 0x161c15c42ab8936) (w 0xcf6644889e8573 0x114446a8b730621 0x217a188c00b080a 0x2bc21343419522)) (q (w 0xd260e3875a815f 0x24b21a5c29d112d 0xa761a5829d18d2 0x92c0d289cb1551) (w 0x14fc0e3881914e2 0x334c51e434b8ae2 0xda616a86b086bb 0xa7631282ab0539))))))) (q (q (q (q (q (q (w 0x2f5436e8a370649 0x5142668b050cde 0x1d42a183db0c2a 0x21d4465802f111e) (w 0x66a155c405081e 0x185456e85c31606 0x66e072818900ea 0x1f7407281890555)) (q (w 0x28dc03d42ab8f7e 0x19bc36e86e1038e 0x135c58281a70dbe 0x18540cd81450d92) (w 0x1d42a183db0582 0x21d4465802f111e 0x217c0728189081e 0x235c3ee84af0556))) (q (q (w 0x1efc45c842f0c4e 0xb4180407b853a 0x27940e789188337 0x200434b85710c06) (w 0x20020e7c4d71606 0x73e26b81cf0af2 0x1bf417085770419 0x19cc09f87790f4a)) (q (w 0x2b2439f806b00e2 0xf6c0e7850b161e 0x9ec0cd834e80d7 0x8c43378cf3146e) (w 0x5740328217028a 0x1b741a68317017e 0x2c0c5828bc90896 0x624202840f099a)))) (q (q (q (w 0x85a038c00d01ca 0xa4c1a680a502ba 0x342c02f80bf99d6 0x640388b0f00c2) (w 0xbbc04e8519154a 0x1dac3ca86bd00d6 0x21d446582c10d92 0xf6c07281890bd6)) (q (w 0x22e4017888f11ae 0x12bc6a6885f001a 0x189c45c87dd0942 0x34202815880d7) (w 0x1efc03d806a80e3 0xcf42f5894b053a 0x23aa035c29d1172 0x247c3798b2508da))) (q (q (w 0x175439a8733120e 0x66c074827680f7 0x1ac05041598602 0x1a92035c29d1172) (w 0x2bc2fb844912d2 0x101424d8b73084e 0x12d444f844d0976 0x1ac31488dd0fba)) (q (w 0x139c1f141cf801a 0x227c24d829389c6 0x73c31488dd096a 0x36520e7c06b0fba) (w 0x5a44b0429d85fa 0x2b6c33581a512de 0xaae03a80ed17ba 0xc0634f8a370d05))))) (q (q (q (q (w 0x5a2192c57917cd 0x167c4b0858d131e 0xcf62ea82470496 0x69c2f78cf10c85) (w 0x7ec2d28c9d0382 0x1d9c1b4816914c6 0x19ac337896f0d3e 0xdb42a1807501da)) (q (w 0x227a0e0c4b30946 0x18bc0e7436b990a 0x73e158806b80d6 0x99c4df825315dd) (w 0x1fc217813508a6 0x3e4181834d061a 0x114c5218b73084a 0x126c217889f080a))) (q (q (w 0x22e4644806b026a 0x235c11b8c6084a7 0x18c418b82df0be6 0x26043c48449179a) (w 0x1ad4326829311fe 0x150442f85d516e2 0x1884461829f11be 0x35c07e8303023e)) (q (w 0x116409a81970936 0x223c25282d7039e 0x237425a889f0976 0x290c129806b0c52) (w 0x10bc25a889f080a 0x18a446e81350936 0xad43ee825300d6 0x2bc161406b80d6)))) (q (q (q (w 0x2be44f8405084a 0x3544339801f027d 0x6405f401f8e7e 0x17c0068519013a) (w 0x4fc3ce80610212 0x1cfc33986d3028a 0x2bc227888f13e6 0x3940c4806b113e)) (q (w 0x22e43df87dd11ae 0x60421f86c080bf 0x74c1e482170306 0x2b2c00c8d63109a) (w 0xccc28c822712ae 0x7a00cc477001a 0x2be200fc0e50312 0x1e7444783cb011e))) (q (q (w 0x7c65389f30a1a 0x17fc02f840f0032 0x232c035842f1292 0x1f740c488d710ea) (w 0x223a00cc7bf1172 0x1cd444f89f30dce 0x237416b8821032a 0x62446b806b0032)) (q (w 0x1efc3ee80e51172 0x1b4c106401982f2 0x1d3c0e5867315c2 0x1cfc364876b0f2a) (w 0x17e4f982c1145e 0x15c4038888f07b6 0x62443a88cb00d6 0x227c177894b01ca)))))) (q (q (q (q (q (w 0x1c62f588c311ae 0x85c047c15d0699 0x78c09b81af0366 0xf2c05d80a50146) (w 0x1434447879d0f8a 0x10bc00f89f3194e 0x62443a88cb00d6 0x2764a4800d0506)) (q (w 0x1f740bc88d700e2 0x1c600c88b90f7e 0x2d345ff808712c1 0x17642ac89810ece) (w 0x1ccc39c85b70bae 0x27cc5b589d113c2 0x21d4465888f07b6 0x1ac44f82ef0dce))) (q (q (w 0x235c16b88c30312 0x2642418b46810f 0xf84111802702ee 0x2d1413c868507b2) (w 0x21c22f8d8d08e2 0x6403888dd05ae 0x235c43a88cb00d6 0x1f7407288b90312)) (q (w 0x15c402f40198f7e 0x223c1ed80e50312 0x237c01788751196 0xbbc461806b0c32) (w 0x9e3ee817911ae 0x9c44f809d02f1 0x1f7446b88b90f7e 0x1ea4084879a804f)))) (q (q (q (w 0x624035888f07b6 0x113c58a405f81ca 0x24fc19c840500be 0x1fec447405f91ae) (w 0x10bc2ff801f13e6 0x235c43a88cb00d6 0xb1c0bc89490312 0x22e4013805f113e)) (q (w 0x9e00c87bf0fba 0x193c39a89f30591 0x17e16b80e50312 0x6401384c711ba) (w 0x22e43df806b0fba 0x9d4478401991ae 0x1ccc105864d123e 0x254c28185b90e7e))) (q (q (w 0xe5c05e402784aa 0x21e4e986a880e3 0x2761ff83fd1061 0x189c46e876500b5) (w 0x22e40bc82550fba 0x2dc200cc0190f7e 0xb5410a40af9326 0x2fe3bc80bb859e)) (q (w 0x141c28683fd09c1 0x254439f8419094e 0x1d7208fc66b0ce6 0x107c286802d0702) (w 0x254439f89670832 0x3b4335867312de 0x4de2fd888e805b 0x1f740c480e5005e))))) (q (q (q (q (w 0x6445c87bf00d6 0x363c20c415d91ae 0x2164335802d12a2 0x143426b8b050ef6) (w 0x7c25388050a0e 0x350a00fc18901da 0x3b440780070cd6 0x93c4f440078312)) (q (w 0x7a429484d70e9e 0x230c2b8853f0eee 0x28d43ac81a31756 0x16f41ff83fd05ee) (w 0x254420c841f0b82 0xd1443a88cb12de 0x227c0768189026e 0x5d2016c2cd05a6))) (q (q (w 0x30c38a80990d0a 0x1dec08d80f30cae 0x141c286806309ae 0x350c0a284a7100a) (w 0xb433587351582 0x3b418a800705a6 0x21d444f801f0312 0x2524217806b1196)) (q (w 0x22e446b863511ba 0x2b7c281402d913e 0x1bbc39a8bdd1456 0x1f7204cc3db0cd6) (w 0x643df815d005a 0x19ac4108092805b 0x644478075028a 0x39445c8189005a)))) (q (q (q (w 0x663ee802f0f7e 0xda42f88d7506f9 0x19cc4b789070e7e 0x51426884d70cd6) (w 0x30e2ea80750cce 0x1a7c09c896503f1 0x150436186c7120e 0x2ef40e38a3d0afa)) (q (w 0x24a079c5d504aa 0xb400c889f0c6a 0xe0426b837c8033 0x17c4584850d093a) (w 0x2544483873f083e 0xb62ea866b0ce6 0xd0200cc0190fb9 0x1ac46f85d5015e))) (q (q (w 0x237416b87bf01ca 0x1f7431080190c52 0xc846c240938032 0x26044ad8527169a) (w 0x4de31a87dc8237 0x227c00c862911ba 0x16bc14e40198126 0xbf41e1409385fa)) (q (w 0x82c4be86ad083e 0x57607686b50d7a 0x1d6420c83ff1201 0x19a44b789510416) (w 0x5de12a80ed0cd6 0x1d64623852f0439 0x324c085815d12ce 0xb3c12a817717ba)))))))) (q (q (q (q (q (w 0x1754076870f05aa 0x173402a829682bb 0x2ea02ac5ab17aa 0x259c20f8a2508d6) (w 0x25bc4a889070416 0x1c3c2ea866b0cd2 0x3410b417781da 0x6ce00685e4835f)) (q (w 0xdda0e5c00d05e5 0x3425c41cf801a 0x78e00687e883a7 0x227a006c00d1b59) (w 0xac400c420d8c6a 0x71c5028d46842f 0x2aba10ec5430ae2 0x10145c28bb3127e))) (q (q (w 0x227c2298123044f 0x8de2178019026a 0x34820f1c1e30699 0x28bc26884d705f2) (w 0x150c1ed81e912f2 0x25f40338d84849f 0x203c35e883f0dde 0x94e07886091482)) (q (w 0xdfc2d587ef001d 0x1334581818316b2 0x1f1c28142798246 0x1e741298cf304f2) (w 0x2064170824f0316 0x232c03588c30ae2 0x3c42a183db10ea 0x2792127c019111e)))) (q (q (q (w 0x361440081c50c06 0x1d8c4be84d10116 0x140c41f86c30dde 0x1824520880f0d7a) (w 0x22e078854307b6 0xbe420f89df1079 0x3c467989610dd2 0x9f2129c2cd05a6)) (q (w 0x94a13ccc2319c6 0xbaa129c4d109ae 0xbe439983fd123e 0x94c49e850312a6) (w 0x150c1ed808b05a6 0x93a045c27901e2 0x1ac217808b0a4a 0x17ac44788751196))) (q (q (w 0x15602a81828117 0x22c127c29f10bd 0x235c45c82370032 0x22e3ee82171292) (w 0x2ecc11780d715c5 0x1e2432682d70246 0x22e446e87dd131a 0x6409a8453080a)) (q (w 0x23743ee820d085e 0x237c48e8018846f 0x2374106823704a7 0x168a045c7dd0116) (w 0x1d840ba88010722 0x31843a889810d0a 0x8c0bf831702a6 0x10bc26684d109ae))))) (q (q (q (q (w 0x5d609185710a7e 0x5d60ba87c70a11 0x1d840eb8c5b0231 0xdc365864d12a2) (w 0xd343a887491302 0x5fc18b80c918c2 0x10bc26684d70046 0x4d443a88cb00d6)) (q (w 0x48c2b8853f01e2 0xde0c5879d0032 0x5fc2ef848f0bf9 0x153c1bf884d001e) (w 0x1d8462d85a30aaa 0x41c01b8d1b0d6a 0x62c3ce8837011a 0xb7c09182db02ea))) (q (q (w 0xa7c42f881905c2 0xd1400c887500d6 0x1f74078840f0bd6 0x24e201bc5710a7e) (w 0xd2c5388229034a 0x15c429f881904aa 0xd7c3a5899c820f 0x1cc430283050f22)) (q (w 0x46623c84d10bb6 0x41c62d85010659 0x206416d811914e2 0x1e74046829f10be) (w 0xf2c1e883d907c2 0x232c0358571006e 0x3c400c845d10ea 0x230c4a4853f0fba)))) (q (w 0x22c10b812511ae 0x133401140379172 0x1bc01b4023885e 0x17ac4a580190116) (w 0x6f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,3456759799952514301659015063176339587286056964),(2,93702598165064096694992915),(3,172881056634402428091192182589973971836953),(4,16174981321),(5,2040039),(6,67103426737417438858125462),(7,14631420108),(8,562197647966791730944219014152751562432537),(9,15385147560759206051860),(10,2096699366778591360436673902787746598918488887900959481881),(11,12987016787980898770969),(12,136353871495221),(13,68010121106633660036661350),(15,11601929382713601223570680656017342478768379502617),(16,49183545378065376905500901325257498645),(17,968382781804240968),(18,16710942744),(19,1416266117774925925607621287934462437745721364),(20,34714098371530974360876913147404806476809793323014),(22,382498484449146446817419844271948442107924),(23,16644743369),(24,1035951623917707469),(27,9335169525961050480693),(28,123709622493389),(29,614091101878303315932358344736),(30,1017930077441392789),(31,422001312795365075836505977658005979996185),(32,8338811121961370976389),(33,76775645023134608787054738),(34,1117016417613045964),(35,1261046930004410375),(36,10330505465492771381255),(38,3122222758188621402443607571442206877851762706),(39,999913476217487495),(40,136347831246941),(41,136353737678900),(42,69521425950593787916107817),(43,1117025205249368151),(44,37783433354930146722947097),(45,16644972670),(46,138555109843145),(47,5030564981945451101153590360907801),(50,14647043593583743614985),(51,99136086636484343516962823),(53,14429167669),(56,995408227322658952),(59,8322211925),(61,480499806122379202895107205605555138125877),(62,124826276857168573766492182),(63,14295834777),(64,106390084321065885277790281),(66,6267574083974059259697620790468649),(67,2535568623313374490487256109989908),(68,1116940539833557015),(69,9150666047630238875701),(71,139100771369092),(72,117112150016204),(73,257519336601517054284701794309),(74,7379346223155702169641),(75,562197982910791166730115368522131565879337),(76,566265752073325664485457096058300203868185),(77,69521204589672051367919750),(78,32040334631918460255920197),(79,7969961830873889316999),(80,138555108892765),(83,426024),(84,8523413693230765957263),(85,8855446071658547388551),(87,37783433282875301598502932),(88,968391031362994228),(89,1012719580152844824450391343129),(90,807165620775448065564695797783),(91,614056647492556891740342493209),(92,114358941220999),(93,14610384314609596538926),(95,20771337532983820924986807285862031364),(96,122060287959187),(97,1416267479901314601242658790228177182959804436),(98,15827698258648691277843),(99,338957130970386370385866672938974374715433),(101,479136350120297425260026634645980542402589),(102,15237582622516415488022),(103,115465624213968196416708655),(104,100067571884085),(105,14161494171),(106,986406527840714899),(112,14647097636781151133702),(121,11602063195353064818028668317261488729654487547912),(122,257519336601526065335468851208),(123,47834460495901),(125,117107988783156),(127,9150657026126594252839),(128,117107988668468),(129,68625776815223275488471412700712026162),(130,116558434312327),(141,4694869029538426329627972780038147470241898516),(142,136349710737540),(143,382498318052243203178644266159446566371348),(144,1121514519010205767),(146,16644644948),(147,118207634522244),(148,7261652348774667575209982240800791),(149,76775645023134608787054745),(152,422001312835929902599890839002511841738777),(153,15790975927630359339028),(155,136347831148597),(156,1711436584052023349),(157,302206635302352791247641266026019063644201),(158,1035949973509300374),(171,1270064574820999191),(172,802278235844432060472678039577),(173,8486502191785355837590),(174,1416267480067650642405833175146784003360890905),(178,15033171992),(180,1387177408666705940),(185,116558433525781),(187,46691709527481883548038675808165208089),(188,16643440680),(189,76775054650740512065200264),(190,76775939693592798105608217),(194,9372026980363782176934),(201,1540278906820091926),(202,4612122914324513988633),(203,548888),(204,27112816739),(205,1459212463857246245),(206,1139532216055480524),(207,127008761323727),(208,8855455086004157857844),(213,28135300469020532069232304747031250388287192449030),(214,1315079681447600132),(215,12483674284),(216,812163626551371777302206136345),(217,140204578291884),(218,11611185204),(219,1135007165749575733),(220,11074052148),(221,18135842811234582790307848),(224,210280582807755157899431849677662980640835914019708953),(229,116008275722372),(230,4259929673765351157598919558655926341462564884),(231,113809252466820),(232,6004321182859828938078344638955526),(233,959376132037197876),(234,127005875298344),(236,257509664014224383753630941189),(237,120960977658043),(238,13577312602188096708653),(239,819750800901324841),(240,1144046262788145326),(241,69823546729544850930188420),(242,63473212974262819592171896764212158508),(244,314470019017617731374547206164),(246,12987016787981905403921),(250,16711860310),(254,257520848017045989605989679112),(255,117108995416116),(256,28412966809694823700963348),(257,519972560685230348484112524615078029770796),(258,1116940539028250647),(259,972895731307413637),(260,4649056922773817245740),(261,15237582629110666403887),(262,1117009264209469469),(264,1080987619922878617),(265,139654687866920),(266,1783483730447679532),(267,136353870684200),(270,2576145825246059492003441606467592),(271,122055858200711),(272,140201625305233),(274,309519165997400627436425879556),(275,9335133483969287987350),(277,41210936202301509376813571558035570820),(278,15237560097920403300371),(279,1387192801896603668),(281,1080984321119551632),(282,111225787599514504962351145),(285,3992000828238961710162485757533312834561474601),(286,13208337187766832455727),(287,631419243471588511509235810345),(288,136902620020776),(290,124826276857169123925016614),(292,594257162724064806676216750104),(295,16644251702),(297,1117010919383089205),(302,972895731307454597),(303,12550823988),(304,12013690932),(305,959350843269857414),(306,8117549295362765340820),(307,118761685901447),(308,93095552814674201868124185),(309,1711436583985127484),(311,15237433991081509568534),(312,51177813416251232398275582572271878185),(314,6247289199093316013143160040685588),(316,314470925711887846411140980777),(319,8486403063658440163395),(320,97867541938228),(330,26643054691),(332,1499188),(333,10330424401798990340103),(334,99135754514016877603397637),(337,2941225),(338,26297162171439285639913479),(339,27808430027330176501858324),(340,1253428),(341,766327098550569943836119378045585869701912228927627272214),(342,255037713018322819097787834388),(343,4612122919274396909628),(344,1253416),(345,2039848),(347,119861063303365),(348,9150670555078358393045),(349,93097618525725993520513029),(350,314474553079777631738687881296),(352,583945645280939089262663028902021004730388),(354,15385156547615750807578),(356,16644743240),(357,1927609367239819324),(360,1711436584052023325),(366,1148536116775272598),(370,552159645528247352746706599984),(372,119998505593084561550655492),(374,138554573168781),(376,314474553079777630087809523753),(378,1121518367436087446),(383,1459208065542299652),(384,70620065061555931141512658512138018824),(388,14020097521897116704797),(391,277332120254960645426268094510),(392,9187469458837173633077),(394,34155733486817281222803473),(401,16711139424),(402,21104030014093996422269803700605632556),(403,12027664488512367419398),(404,38388006882169101574660118),(405,12027736550504854511622),(407,959366786456289334),(408,14020088505352818434077),(411,314474553079782138637051363405),(413,1531271707766267929),(414,11602063196714194022013864154711089604795820220436),(415,963883583378350214),(417,807171061347527756911074664454),(420,51344007465686460214930986561232511001),(422,9798992004),(426,7708127775836839348035373819830280),(427,8191322758109136986262),(428,237704436774320158508234964998),(429,4685909891720541372436),(430,21103786602893413600555629978323304470),(432,9408879927867479810249),(434,1540284404982276118),(435,549486988999696413),(436,11363757328498583478292),(437,136353669947485),(438,15053020595190753755202),(440,72544072572557683256926340),(442,314473646274736963220564008998),(445,13577312601638340780073),(450,114860939934234693262360653),(453,1753174),(457,128452353245149422426816524),(462,972894631594926228),(464,3210116292387920879638),(465,51509734987502575441508606129801043986),(469,12101532538946816909380),(470,3910993502292410744876),(473,15237582624165011775561),(476,4685981958111276752969),(477,4685909891720541544477),(478,11363757346091440709661),(481,1002834193910409017964586123268),(501,136903425523796),(506,37780887443024900887068680),(517,314474553079777631738687561757),(518,1139537163924963430),(523,37783433354946641343520793),(537,37728467801991923714147593660138508100020136460292),(544,139649050722388),(553,119311306506264),(567,2576175537922622588514282166984740),(576,1531276106215890964),(584,16643440692),(586,2150173130585465956269840052797468),(587,9372081020809457844379),(605,123709488275657),(611,138553499295956),(613,12986944728737324965905),(622,56494339993990114379708428226505752596),(623,17614218290707897049534109230584750124),(626,1013430327178862800),(629,123708950913159),(636,8855121764102300934165),(637,9371954913422083276942),(639,124258303909940),(651,123709488177287),(664,122059146510471),(666,9334737104521325355032),(678,1540282755446136851),(685,539068416266718458408634578121970246172713),(687,1139537709519003701),(694,1135039063399170220),(701,14093884496543895789647),(702,4686022490505305563183),(704,33854018585804027250196524),(705,309519165407172379869230473233),(713,12618036865012607426579),(714,8892393619497860841646),(723,252565762797351157964002607108),(728,1135043459766722610),(733,1017926228882333748),(737,18135842811238431282331656),(744,571966685123701180777510469657),(756,124830113842981351662739478),(768,262463237855265752723526688774),(771,1139534963693428788),(772,11363577188362450542621),(773,123324527485173324740878398),(776,1139529467276443853),(778,279803768797938268057018507284),(794,68725181423645),(796,1769950938648330244),(797,1787965337157812228),(798,6247541744605904787867051430944793),(799,124824616366432827151122451),(800,1823994134176776196),(801,1842008532686258180),(802,10330424401798520537095),(803,114853561245614057963560984),(804,17114710235),(805,1878069769794920477),(806,3547445),(813,1751958533056086060),(816,108203546837467422681391177),(817,886458763716739102561779728391),(819,240188780772654411993527296020),(825,3547417),(826,3219739),(829,127007083233413),(830,3350811),(836,1301576577401798660),(838,3318049),(840,3252517),(841,1000345016090395721732169203716),(842,3252519),(847,3481897),(849,3547433),(851,14499618272979467206722),(853,14794766178158820032578),(854,1819512527466643500),(855,1842030525603495980),(859,29319919505397767626555414),(860,12987070831177568067609),(864,124258908332187),(869,3547447),(870,14942340130748496445506),(871,1117019159009239113),(872,37480611392548597035008028),(873,10330505473189151449105),(877,1013430327178879111),(878,3252549),(879,51510160965148391471071185977613787161),(880,3252551),(884,3318087),(889,14020088513050473570349),(890,12138453053641413148710),(892,129661279064764051601522700),(893,124826092304153396034289690),(894,14610298737421724516418),(895,84628017435285879810891796),(896,1540282755445891091),(898,131951194325124),(899,1878068121400131634),(900,1896082519909613618),(902,12138340443856163864596),(903,4612100396326377136148),(907,1860038328989687878),(909,767554863178799545422083964932),(911,111225787599515054718165033),(913,7261944470583309496451026114625556),(915,51177427936563469212387987541813526534),(917,421971238626495625348940635779010127872006),(918,16624574865259053319356424),(919,255041945365640239257001074710),(920,136354073264332),(925,3514721),(926,2150173128771892709854917366718489),(931,762639376478555297911597867058),(934,3481959),(937,279805582297442758076450619465),(938,38387564205347329960124424),(939,4685981958111478079561),(940,11363433067675876794373),(942,32039670540121858879045636),(943,257520848090887012944982867976),(946,38388006895661207953580057),(947,3481969),(948,99136086640987943144554504),(950,1860053722890649650),(952,27808430103891370167140360),(955,2150190453584585897409895756611588),(956,14647012062339038109700),(957,123314603042287727034376258),(959,84633957858827069777190932),(960,10330361346456203501573),(982,138553499295951),(989,12544222866021097578525),(998,1491011),(1011,14942159953224739758086),(1013,990910679572750469),(1014,1040449725517127830),(1016,1396149973036507155),(1017,1396163716931960851),(1018,732948758678933967724783665156),(1019,1148555359436914863),(1021,9372026980363044241609),(1024,61147003104704681136571173945312116802),(1026,12987079838376621506589),(1027,1040455223477985427),(1028,1148554259388358860),(1031,15384998935372755279892),(1033,2576128491667288936085707345477676),(1035,1135030266232520913),(1036,314470019275912664308439752745),(1040,15385147560757058314260),(1049,1121518367436087494),(1055,12987079838376689000521),(1060,7969952822022145908869),(1062,136354408882380),(1065,35893517124226486169167424648781234201),(1069,29319661129369800717606937),(1075,136904230830132),(1081,11437373169107428777991),(1083,136349240836228),(1086,31133049917338539434254358),(1087,1130524467044843668),(1093,26296424243129542303227924),(1126,10330568516986596392967),(1130,1121517267924459668),(1139,15975348768584749072392),(1141,1720444885033271358),(1142,84634178886520367722168328),(1143,114860497212371975625351241),(1145,28412966809682178847457300),(1146,812186592599899355134134648836),(1148,3383639),(1151,3383607),(1153,1265545583842967574),(1154,18740379584583234373206036),(1155,3416445),(1156,3121505),(1159,14093884498193834369086),(1160,138555176222774),(1161,13023973324872827199510),(1163,1540282755446104086),(1167,3383679),(1171,3121521),(1172,309521886228302930912586989648),(1173,11363757328498918924313),(1174,138555176222816),(1175,16711123040),(1181,3579060206902842753046),(1183,1139542661952872654),(1184,3137889),(1189,1032316),(1190,136354543165644),(1191,11400551742402673942569),(1192,3416405),(1193,29319919527918515348176916),(1194,972894630990889096),(1195,127008023060646),(1196,327704),(1197,3449173),(1200,262470492037476332793191841836),(1201,1080925486777049109),(1203,11363577185613537116185),(1206,139654687866976),(1207,3416373),(1213,972895731106521223),(1214,3514709),(1215,123709488152729),(1216,3383655),(1217,9335052421375286984858),(1219,115465033918152339079282710),(1222,14020097521897922011165),(1223,3121461),(1230,108206203155103788065808425),(1232,2531625),(1234,15839543333),(1235,136899399221272),(1237,136899398647832),(1240,279803768724151286813908172808),(1241,3449161),(1242,2892105),(1243,279805884528888644087987830792),(1244,87045352421553790716674057),(1245,3137847),(1246,1724912745834758182),(1247,122609976647877),(1248,3456759802610970293228846808983953707041439748),(1249,15167496261),(1251,1135039062660972740),(1254,1589839394113216572),(1256,37783433305410893599178784),(1259,1387141674270367780),(1260,136899399237656),(1267,120411020517523),(1270,136345951674393),(1271,37783433354950489835978772),(1273,12987016787981905764384),(1274,12544200349122673680409),(1275,38388006895683748143300637),(1279,1013431976446238861),(1280,3514697),(1282,13614165527149926465544),(1285,465523892125557326400555437718122614956036),(1288,139654687866934),(1291,911223011752229737491532685329),(1297,999917878961135639),(1298,1711436586065436741),(1300,99136086609449551411879944),(1301,99136086609449551411879961),(1303,279807698175895011507852148768),(1307,3481929),(1308,2695449),(1309,29319845686869884097691656),(1310,11437445226701668032534),(1313,8117526774611486359576),(1314,257506036793989633953746829320),(1317,1134975282328117273),(1319,999917878962200726),(1320,27808430166941764950343700),(1323,124259109470341),(1324,15237402456538739040278),(1329,89464679944432381115809817),(1330,124825649627337670324174870),(1333,38388006841633956014825497),(1334,114360954527880),(1336,2576128490155799620174094440783916),(1337,314474553079809160784370073648),(1340,12581147876616525348872),(1341,8523409190731657134287),(1342,1013430327178879174),(1343,208915598762076),(1345,136904230830134),(1347,279807698323500495343442067494),(1348,38387564205347329960124464),(1350,2039920),(1353,8855401035659521876039),(1355,2576175538829722858170914072797232),(1358,129756533653668),(1360,108202919607636519171989542),(1362,136353871487108),(1364,111225861386506744732450857),(1369,1720444885033402430),(1370,1720444884831576111),(1374,999917329072070806),(1380,1720444882952609847),(1381,130857387614409),(1382,990910129817288852),(1383,99135754491495030974652441),(1389,257506036793989630105254789128),(1392,1720444884026351671),(1393,76170591758970140204089492),(1395,140203706310878),(1397,108202698242201285109817351),(1398,1531292598890307652),(1399,9150557956290641444996),(1400,257515709381282286892631638024),(1401,89464311009554755215458329),(1402,262470492037476332790507159556),(1406,1022632168259496368033604354070),(1407,38388006895682650913603616),(1409,122408425186410819356295234),(1410,119688342092277903713206338),(1414,240188780329932554224498057238),(1416,115154243070420634778779670),(1418,972895731106570441),(1420,7261909808262209505806627541467208),(1426,1720444885033402462),(1429,12544348966810663755801),(1433,116551789518869),(1435,1148538315999994054),(1437,12987016787982040137801),(1438,314474553079800153585719410768),(1440,1035941177416278153),(1441,1540298698834763798),(1447,1080925489729904665),(1451,972895731307823254),(1452,122059683446929),(1455,119687567288493311217205314),(1456,1067476821644869837),(1458,99136086640974748669124625),(1459,28412966742131483441569812),(1464,1387141674270367764),(1468,84628017354219986402648089),(1470,139104865665236),(1475,262470492295739760873408970758),(1476,1855516035382657044),(1477,36875853429412795251048468),(1478,1720444885033271343),(1480,1013428677710028948),(1483,1121518367436087431),(1488,103374594950229797806350343),(1489,986407079945396372),(1491,11437373172956055117849),(1495,11363757328497979400217),(1502,37783433282871452972195881),(1506,10810300992229699100713),(1508,1040453574143393927),(1509,131957436235919),(1510,11437445230550093045801),(1513,1540353673946349590),(1515,10330613552982870097937),(1517,118211795820692),(1518,84627943648308485461057558),(1519,12987016787982039621649),(1520,309519165997544756919495245870),(1524,106390084321065883868069917),(1525,495214403721047781613299474457),(1528,8523368657784918974599),(1531,2576128492272046993798198600974340),(1533,1711436585126027349),(1534,89464347903039054343864345),(1535,279808000370424893023302664236),(1536,12987079838376689066064),(1537,106390158108042179981795401),(1538,84931097580054907558871062),(1539,4612100396326377136153),(1544,99139259480959275338375193),(1545,10330559500991047294984),(1547,99135754491495030840434713),(1548,2150098843603716459575852614696964),(1550,15089828501747556081668),(1551,1711436585125765173),(1554,14093884498193834369118),(1555,7261417109033268289162141384499241),(1559,999917328065257622),(1561,38388006895661207014055961),(1562,123625283051928447866822660),(1563,115465033918169381509677135),(1566,13577884560991651110985),(1567,1010191111911895880212456988738),(1568,14905446623357811671084),(1569,262470492369558262365773406226),(1571,421971238626495623837783361260723659489286),(1572,767611684168060962188527058950),(1573,1117016417478811854),(1576,314470925933356879279032705049),(1577,14610330271413866733609),(1578,119688268305299409180672066),(1579,963883583378350223),(1580,3991983132392807325053001755931206494487461892),(1581,11363433064927097757716),(1583,99135754523020228232028167),(1584,108202919607636518030991401),(1592,99135754514013029111234565),(1594,14093884496544566591535),(1595,945897415875457571913424764975),(1596,12101532537847171063878),(1597,314470925933343354736255344681),(1598,136349643087893),(1599,812122821762973230237036380165),(1600,103670075013913113367658534),(1605,99136086609449551411879953),(1607,257515709381291294091886362632),(1610,9408965509455546138774),(1613,419274401176599498545831742355587631128601),(1614,2535563671855448907461402672087084),(1615,136347830951989),(1616,138555108597813),(1620,1080990367828746281),(1621,113812943544456),(1622,12138466567739165966416),(1623,123708950888593),(1625,136342998818837),(1628,10330559509787341668357),(1634,31435871731111196889522201),(1636,876598),(1639,16643424280),(1641,93998668456996079970009126),(1643,124825649627337669183201321),(1646,1265541735216627734),(1653,113809520992392),(1654,1139534964834541732),(1655,1139547059999383758),(1657,14905446626656480772125),(1661,16710549532),(1662,99136086532888357612363801),(1664,1540300897656692758),(1667,139654687866904),(1671,3800421132487614603289),(1673,1035911484024823841),(1675,12986944719391476154397),(1676,7379517332449589927959),(1677,124826276857168573564903465),(1679,210023767433310),(1682,8276094662233603991441753449431069),(1692,124825649627337670323806215),(1694,8781690634858846077128),(1695,999917324843245639),(1702,1499176),(1706,37782510923150869070585881),(1708,16912449632),(1709,14942245541958624911366),(1710,314473646385417427662821318697),(1711,63140865403075485556377005533702864942),(1712,517250301749862841985589687369971832143918),(1713,9372026980363782439110),(1714,14020088508101261893661),(1717,14093884498193834295375),(1719,2292093043198753985496359578574870),(1720,1134975279375261717),(1722,12987070831176427577376),(1726,29319587400947447055491097),(1727,138555176222744),(1729,623991300413729154540505931863),(1730,841831266642862133021270769670),(1731,12986944728737727979552),(1733,2292184663154700393794776561139737),(1737,132504641216647),(1739,7708226811039982178460666365280301),(1740,138552828133500),(1741,2039860),(1745,16710893622),(1746,136902620020790),(1748,1966192),(1756,136901411913752)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614025 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5c14f8c6110bd 0x260448f8c250046 0x644c685710efa 0x8ea011c53f068a) (w 0x4e42fa826b06fe 0x25c3c488091aca 0x1b0c3a486b50c9a 0x1fc44f864b0c12)) (q (w 0x21d4035829f10be 0x14fc16b801908ba 0x230c10b802311be 0x4aa011c8d70fba) (w 0x8fa037c01908ba 0xd8459b8731053e 0x8c199821700de 0x22c22e803711ba))) (q (q (w 0x4f2011c8b90032 0x3094266897f0246 0x17542fa877d123e 0x1ac461862111be) (w 0xde00c862911ba 0x9745c8804506e1 0xef45b8889f01ae 0x93c16b801908b2)) (q (w 0x17542fa87890c9a 0xb5c01b862111be 0x235c035862911ba 0xde01187dd0032) (w 0xa7c32683bd10bd 0x188446f83090f12 0x227c00c862911ba 0x1f7401180370976)))) (q (q (q (w 0x4d42298a4e8047 0x213400c8123085e 0x227c22984050c22 0xde2178019026a) (w 0x54457787ad1681 0x35c12e839d1486 0x1e24326812316e2 0xdc46e82d7131a)) (q (w 0x10bc44f840508a6 0x22e43ee8019026a 0xc6c3ae403790be 0xbe42de86630a56) (w 0x25f420f87bb05fa 0x182436187490d7a 0x1160788255101e 0x11431382d711b9))) (q (q (w 0xdc10b81c70a82 0x8c3ee88cb00d6 0x230c42f88b9111e 0x2372037c253006f) (w 0x150402282d70c2e 0x1bc44f8217038e 0x1ac461803711be 0x223c01187dd1196)) (q (w 0x8a01bc85f1172 0x9740f140458c4e 0x4d42298bf10572 0x8c00c8405085e) (w 0xdc02288dd041a 0x18c400c829f0fba 0x182444f40378046 0x26343c4864d0012))))) (q (q (q (q (w 0x217c02288dd05ae 0x22e401b80230fba 0x187c00c829f11be 0x18c401140198046) (w 0x250441f40198032 0xcdc58140238af6 0x15c412683e114e6 0x1d9c50b40378a7e)) (q (w 0x1cdc39c86a31366 0x23bc4b040458e7e 0x1be4a889070272 0xc02045c2cf17c1) (w 0x23651787390ade 0x6204bcae10d59 0x16f408d40f18566 0xc24535877d0f06))) (q (q (w 0x14f42b880ed05ae 0x4660c489b0820f 0x46e3d881730fa2 0xdec12381c31409) (w 0x220403a811a8247 0x206208dc7b1113a 0x4ae12a834904ea 0x1f642b8812319f6)) (q (w 0x1d41ed800b1a26 0x9fc65485eb0312 0x1d44d8800b07b6 0x4f6228811b01da) (w 0x5740b9c2a110ad 0x5d600588bf118a 0x624467812b1221 0x5d409185711362)))) (q (q (q (w 0x4ae03a83db01da 0x1c3c01184d10115 0x4ac2ea82bd167a 0x1d409e81750246) (w 0x114408d8ca901da 0x22e00583db04fe 0x91c09189b9145d 0xf6c38782cf12c2)) (q (w 0x9fc31a86a70d0e 0x8c19b85710f72 0x2cf42ac84d10baa 0x8e3db83db057a) (w 0xc8403381c90de9 0xcdc582802301c2 0x18943e08023857a 0x22c3dc87b70ae2))) (q (q (w 0x2c65483db04fe 0x3692033c4510236 0x222443287cf003e 0x10bc22887af0236) (w 0x33c0fc401f80ce 0x247c34f80678386 0x19a433789611302 0xb3416984d709a2)) (q (w 0x1c333814505f2 0x1f6c03a81891afa 0x230443888c9111a 0x1e217800b1952) (w 0x14141ff832117ed 0x28dc39f8419159e 0x19ac337867312a2 0x1d43b8814505f2)))))) (q (q (q (q (q (w 0x16f4575408b8126 0x25444c084191b0a 0xd1c3358669079a 0x1d43b881450116) (w 0x1ef427c80068117 0x1e228811b003e 0x15200fca79083d 0x27456740cf899a)) (q (w 0x19bc4a88a370832 0x27603a801f0cd6 0x193436581c70261 0x14b41518a628263) (w 0x107c6c283470392 0xb9402a413d879e 0x1a340848191049a 0x2743568bdd028a))) (q (q (w 0x41c2b880750246 0x22140ae88551166 0xb5416788b510d6 0xcf202ac0ed0e1e) (w 0x3b420c813d07fa 0x41e1e783d70ae2 0x2f746128109019d 0x1c543858673123e)) (q (w 0x57442a8055020e 0x22cc45b86251176 0x21ac45a8885112e 0x115c22880070f6a) (w 0x23b2003c00b1952 0x3b403a83db013a 0x234c46d88931146 0x1c3e188c7117a)))) (q (q (q (w 0x2c03580f11952 0x1e00c845708a2 0x1a02ac5ff0645 0x140a003c0190c3a) (w 0x28dc39f8a2b0242 0x33e1ed866f0ce6 0x26fc0608267039d 0x81c21488d5127e)) (q (w 0x89c084814101ae 0x41e2028075019e 0x36143bc89030c89 0x254417c86fd04ea) (w 0x7c26b84d112de 0x95401380990126 0x231c42b889904f2 0x1d451d8189117e))) (q (q (w 0x228a013c7cd07b6 0x15c42b989511b0a 0x28ac6c586ef0a8e 0x4240878449062e) (w 0x1d412a81c70e5a 0x2f7451184188243 0x214404c809d12a2 0x2761ed81211992)) (q (w 0x48612a82751799 0xfe4090895310a1 0x30f40848317088e 0x26cc3b381411456) (w 0x1ce436586730c9a 0x1334281873f0e6e 0x6240138123013a 0xa841ed80751476))))) (q (q (q (q (w 0x46c07685eb0016 0x18640058ca9020e 0x1cb40848226804f 0x217204ec255038e) (w 0x1d404e81078542 0x2764b1800b1182 0x2c4608b4f0115 0x22e07688c910e2)) (q (w 0x2274045861911b5 0x9c0058ca9013a 0x28ac4da8502804f 0x2d5c17a8317099a) (w 0x2e5c093408b87b6 0x10a417b875f099a 0x4240a080d7040e 0xf6c03a80cf0116))) (q (q (w 0x22e0058ca9080a 0x2760058175118d 0x1ddc5ff831b1b15 0x241c53f816900de) (w 0x9dc0d283ff07fa 0x25bc4a884190b82 0x4ac470406f81da 0xbe404e812300de)) (q (w 0x3b4049801f05ce 0x2c654811b0132 0x18741ed802700ea 0x1d6405f401f8116) (w 0xd245b8857d01e6 0x41c2ea807504aa 0x2c46080c3031a 0x1be4b188c910e2)))) (q (q (q (w 0x2364037861d11b5 0x89a00fc027003e 0x4241ae4027825e 0x31c356809b1606) (w 0x71c13c881905be 0xcdc2b887b9032e 0x26ac1ed800b0f6e 0x32a43e18b3d0ab2)) (q (w 0x1ef41ed800b0f6e 0x187400f86250f82 0x65c2b8802280df 0x27641ed87b70f72) (w 0x1ec431287c10016 0x32a400f87bd00de 0x64005806b01e2 0x90400c401f800e))) (q (q (w 0x26744194023803e 0x24fc36384f50e9a 0x89c0848311147a 0x15c40118ca9000e) (w 0x223400c800b110e 0x9c427406f803e 0x9e00f800700de 0x1c543a887970399)) (q (w 0x3b4150884f0262 0x1c03580271102 0x221c44488650f5e 0x8c654801f111a) (w 0x224a003c0190016 0x1e00f80070c32 0x224c6d28beb1121 0x7c003861d0f5e))))))) (q (q (q (q (q (q (w 0xd2413440078032 0x22cc45a886b04aa 0x24b445e8a830016 0x18bc00c401f8c4a) (w 0x3c400c8007003e 0x1c543a88722803f 0x5ca011c131038e 0x18bc3da40278016)) (q (w 0x64003801f00df 0x7c3178884803f 0x1c02a8019000e 0xad400c40078032) (w 0x263c1de4007800e 0x40c3be401f8612 0x24ac4c7833080ab 0x135c28a8b188117))) (q (q (w 0x1b1c66987470e9a 0x15c412a8345147a 0x1de204cc53f038e 0x85437480990eb2) (w 0x1f3412a8c5b0d5a 0x206417082df0506 0x2af204cc53f0ae2 0x346c51e84cd0212)) (q (w 0x2643ef409b91fe 0x116c20288cf085e 0x2c462809b0d6a 0x3b401140999ae2) (w 0x15c429f80991142 0x189447088c5119e 0xa0c3e68da90016 0x1c00c806b134e)))) (q (q (q (w 0x26600c892f01e2 0x95446387650fad 0x1b7c5818cd2813b 0x17c413b86ad0aae) (w 0x1df435a82df14fe 0x26c40c8bbd0afa 0x1f3412a85710baa 0x2fe29f81c70506)) (q (w 0x148c2aa808b0fc1 0x27405f8441060e 0x22e12a800b081e 0xf0c31d822d0e15) (w 0x357a04ec2830f9a 0x19343b6878907fa 0xa5404e87590d6a 0x15dc2bc80bb0d5a))) (q (q (w 0x17545de82830f9a 0x1d7204ec2cf04aa 0x24a44f783d107b2 0xd344f3800e817f) (w 0x1554291830b060a 0x172458a897b017e 0x259c3ac863d0346 0x2c0a05fc25508b6)) (q (w 0x2c94356841f144a 0x247c105897d0f12 0x1f3435a86bd0c9a 0x31d2061c5d50506) (w 0x1b2c05d879705c2 0x7ac0a086df0ef2 0x259c3ac80bf03e2 0xa0c3e6809d0186))))) (q (q (q (q (w 0xb3c12a85d5177a 0xd140bb8645032a 0x231c44c800b117e 0x2c446b0409d8016) (w 0x1d6436f877919a6 0xa0c3e6825504ee 0x15c440c82df038e 0x15f405780bb0a7e)) (q (w 0x43c19340c38baa 0x247c51e8c610af6 0x30c35a88ff1302 0x15c429f80bb0dc2) (w 0x30e2ea80af0afa 0x30c2a4805514fd 0x14fc12a842f0baa 0x1cec240850280ab))) (q (q (w 0x1b242cc8be112a2 0x95451e80870d86 0x15cc0e382830f9a 0x253c3ac40c38aea) (w 0x2ec06187790412 0xa0c3e682550aea 0x30e0ca82d5059e 0x1b0c03189510785)) (q (w 0x1ab43bc8a3d0e5a 0xa0c3e682550176 0x31e16a82cf038e 0x1cb42f68063017d) (w 0x14fc0e38255010e 0xd1422d805511a6 0x17b45434087832a 0x21c08780bf0b6e)))) (q (q (q (w 0x9543ac80c7048e 0x154469853f038e 0x21e0ca834508b6 0x1af44c0897d0e45) (w 0x228c06180870d6a 0x71c29f805511a6 0x36a422d808b013a 0x2f6c5994055868a)) (q (w 0x64035805501ae 0x15604c80f1000e 0x1edc04d877d0c8d 0x1dec19b40878016) (w 0xd0a045c4d11606 0x1ccc51e85090096 0x22c68d82f119a6 0x21c3d8801f031e))) (q (q (w 0x1abc34686e9006e 0x2ef42be82df0d5a 0x14fc2b885d51032 0x1ee43db87c3038e) (w 0x2c035842f00aa 0x1c1a28da90032 0xa0c3e680f104aa 0x1ad413440378132)) (q (w 0x12ec45988bd0136 0x22ca025c2550016 0x8a02ac00b0c5e 0x3b414187cd116a) (w 0x25b429f85710c5e 0x36a4025805507d6 0x1ac04c803700de 0x8e00380f10032)))))) (q (q (q (q (q (w 0x316201bc6251221 0x9640d281a70e92 0x30cc41085bf04ae 0xa843e687cb0eca) (w 0x15c46648bdb01ae 0x28446d480270a7e 0x21440db8194804f 0xdc01385eb0542)) (q (w 0x640118da31356 0x6430e80f1000e 0x643168019056a 0x230c2af80a0800f) (w 0x22b446f88d70eae 0x29c200cc007111e 0x222c35a85590766 0x129425b892b00b2))) (q (q (w 0x8e12a85d501ca 0x7841218531067d 0x9e0cf8d3d1ac6 0x1f74011c2d70045) (w 0x6445c862911ba 0x1efc46b88df111e 0x21d44658007115a 0x6c451c86d2806f)) (q (w 0x230c18e86cf0f3a 0x12e4478007115a 0x5e202ac33b0fb9 0x1d5c45c4037806e) (w 0x22b42af86291186 0x57c43b4059800e 0x5fc00e80a30e62 0x42460e8183195e)))) (q (q (q (w 0x30140a0406b90ea 0x12dc025836d00d6 0xc74465887501ca 0x223c00388ad1186) (w 0xe0c6568c7880d7 0x2d841d4406f871e 0xc418683ef13fe 0x103c24a804b00d6)) (q (w 0x22e424d88cb10ea 0x69c386829c8063 0x43460e83cb170e 0x3b439785130222) (w 0xdb4018889f08ea 0x22e4266847b00de 0x1d5c2b8831d0772 0x126c46588751186))) (q (q (w 0x22b402c88dd0eaa 0x223c03a80070a86 0x307c00840318f7e 0x1bbc376864d120e) (w 0xe241c18cfd0dee 0xa5405d4011871e 0x1b2c3268707007e 0x1c8438c82e105be)) (q (w 0x136423e8d010652 0x44c0118011092a 0x1d542ea82550e7a 0x317a008c0750a86) (w 0x69c0cd863b146e 0x5040dd82590cde 0xb5c072807507ea 0x26840e8403f8dba))))) (q (q (q (q (w 0x44460e81a7175e 0x1bf41b68695007e 0x1f7403a84a5096e 0x1d542928011081e) (w 0x235c2a1807511be 0x21d44658007115a 0xaac2bc81c08023 0x128c259854317ba)) (q (w 0x2e1c2c181d88097 0x12c088810d183a 0x128c1b680ed049a 0x12cc03a85430eaa) (w 0x327412381c08097 0x25bc0b48369064a 0x1dfa035c0ed0cd6 0x1a2c025806b0322))) (q (q (w 0xd9c25984a30d56 0x64008889f01da 0x175446588750062 0x237c02c88dd0eaa) (w 0x1c46b8543115a 0x1efc447803700ea 0x23740178b7c8023 0x1741b54019800e)) (q (w 0x26ec55940318bd6 0xc400c4037974e 0xe439840118022 0x17ac02e40198036) (w 0x2df402c82c88037 0x237c46b800711ba 0x285c64d81908063 0x2e9c42f8d4d0166)))) (q (q (q (w 0x232c43a85790c06 0x22b446f888f11ae 0x270c2d1404b800e 0x1e0c4d983df16ca) (w 0x16628c87850ece 0x2ebc01f81a71839 0x23d201fc0b30322 0x1415d8065009a)) (q (w 0x95408982e1051e 0x16401f8d4d10be 0x22b443a804b1566 0x223c46188d711be) (w 0x1a8c33986cb000e 0x1df448f87890c9a 0x1e143b387831366 0xb8a01fc6dd0d2a))) (q (q (w 0x282c0748b7102d2 0x1aac36b8b8d11d6 0x6441ef834e8097 0x56402680650092) (w 0xa3c0028c491256 0x9540898ba705c2 0xfc2a18d4d10be 0x193433986cb0096)) (q (w 0x26cc48f88f90f12 0x1b7434a836d0f06 0x21d4355868b0dfa 0x223c3be83b31196) (w 0x1c45688d711be 0x1cec60187bf081e 0xc42ea85f50f0e 0x223c46b801111be)))))))) (q (q (q (q (q (q (q (w 0x50a002c007115a 0xc7c21a872706b2 0x1d450b8acf0e3e 0x180c5d3885f1a9a) (w 0x232c43a8c770b46 0x235c1eb85570baa 0x1c45688df111e 0x36c1118002807f)) (q (w 0xb844eb82df01d2 0xe4c12a80af174e 0x271c6a682f710be 0x22b446588750a86) (w 0x1b2c3c285eb000e 0x17542fa87890c9a 0xf5c2ab837f11be 0xe28c888f11ae))) (q (q (w 0x353442f81130bd1 0x1c9a024c8df115a 0x2b3c38f831f1966 0xc63b803f0092) (w 0x19cc36588cb10ea 0x247c3c4864d0d46 0x1d9c3c189b30efa 0x1e1c39d8c030f0a)) (q (w 0x22b446f85d50bea 0x235c1eb8557000e 0x1efc4618005111e 0x227a001c0110062) (w 0x256c001800593ea 0x1c45685f50f06 0xc42ea80110f7e 0x6fc6b7400391be)))) (q (q (q (w 0xfe123811305c2 0x204c5388579006d 0xde16a82cf09b6 0xe0018c9f0061) (w 0xb5401b8d6b03c9 0x7cc0348642806f 0x9b40c281d5119a 0x8e442f876d04b2)) (q (w 0xdc1188ab5052a 0x258437e836d0406 0x146461b81390bea 0x1a8c47c891f0f0e) (w 0x1c54385897d0ce6 0xfec4f784190ab2 0x21d400d889f01da 0x1c45687bf1196))) (q (q (w 0xc42ea88d70022 0xa01bc8c311be 0x27ba024c0310036 0x12444f80ed07f6) (w 0x22b400180370aae 0x235c00887bf000e 0xe46f80310baa 0x18e40aa81a9175d)) (q (w 0xb8c1d686d50cea 0x2e3415f81130222 0x1bec680870111d6 0x1df432688f9123e) (w 0x175446588750f12 0x1c456840109b2 0x12664f85f4806f 0x175400887bf006e))))) (q (q (q (q (w 0xe00188df0062 0x6ac13981e71551 0x16fc11e885f1a9a 0x1984550890f0226) (w 0x34e453287670b26 0x193447c8981123e 0x17d43c4877d0f0a 0x15c42ea88cb10ea)) (q (w 0x136418e85250d9e 0x22b444783b909b6 0xde3df8c9f000e 0x1e0c4ad801b0009) (w 0x1efc0248007115a 0xc400180370baa 0xe46b88df0022 0xc002c5ff1295))) (q (q (w 0x6e31088b88023 0xc6001801100a2 0x1f7201bc0391721 0x4445c88d700be) (w 0xc31087bf0062 0xc603889e8007 0x327c3df80310022 0x23cc45640038022)) (q (w 0x185c46f4011800e 0x3940c4801109aa 0x22b431488b90fba 0x4600187bf000e) (w 0x23742ea80b70f7d 0x22b4461831d0022 0xa008c88f000e 0x44018c8b90c62)))) (q (q (q (w 0x46001861f11be 0x157c46e817d0f7d 0x187c0088007115a 0x18c445c40118006) (w 0x4600180110093 0x1c45687bf040a 0x13631380028097 0x23e451b8b5f0029)) (q (w 0x19a4337863b12de 0x5140d383d50cd6 0xb5c0c485c3191e 0x1f742a08075063a) (w 0x1c45688cb10ea 0x1efc659888f0f7e 0x12c02688dd1186 0x1efc008810d0222))) (q (q (w 0xea008c007115a 0xc16b84b10312 0x1c456855f11ba 0x12400887dd0f7e) (w 0x2400140118006 0xeec02d40098022 0x1c44f88ad0fba 0xe01880030012)) (q (w 0x1cac12740098562 0x10e44c382730806 0x193447c891f122e 0xc7c39f87330d96) (w 0x237c26a86b70a16 0x22b400188cb10ea 0x186444783db000e 0x4646b88dd0012)))))) (q (q (q (q (q (w 0x5627d83c518ad 0x9bc2a68ac91831 0x69c5c488f9123e 0xc626a8255034a) (w 0x1da4125838914e1 0x156c174806d03f6 0xa346808ac91806 0x1a7c51b87670e76)) (q (w 0x1af447f88f9123e 0xc413d86b50d76 0x135412a85430632 0x1934018827a8077) (w 0x135401d843d0e42 0x300c0b787dc8063 0x1b463f403b8e66 0x28dc3b3855b05d2))) (q (q (w 0x2b2439589d70d76 0x247c1468d010a9a 0xc7c01d88ff11f2 0x135412a85430632) (w 0xc14f885f0062 0x21d44658007115a 0x10f447c803a8097 0x217c01884d50096)) (q (w 0x22b44478003053e 0x235c43a88cb000e 0xbc00480111296 0x189c00388dd16fa) (w 0x242459d401191ba 0x2a2018c4b1131a 0x17d201dc7f70b8a 0x1ccc48388f91686)))) (q (q (q (w 0x1c7a025cb3b0e6a 0x11ba026c6f3124e 0xc643aa8a8903de 0x12b40268a710aee) (w 0x1754194804b055e 0x1662a183db09aa 0x1d8c0518a170f39 0x60c382869b0dde)) (q (w 0x3e40a380fd1042 0x223c2a1800301ae 0x2340f6405d91ae 0xf6c039824d0316) (w 0x314099405f8a86 0xdfc5af863b01be 0x1b041fc8091054a 0x33ac01d8153035e))) (q (q (w 0x12c412a818302fe 0xe9405e403b899a 0x1eb424588170122 0xec0a587eb0852) (w 0x13f400e83130082 0x1c201dc5190bd6 0x1cc415b887f074a 0x1024068815f0b9e)) (q (w 0x474382817f19d6 0x232c43a80ab0076 0x16c4266805d0006 0x1e742f5885f04aa) (w 0x14643ee84b100be 0x1c456888f09fa 0x12c4025803b91ae 0x95443e88c30fba))))) (q (q (q (q (w 0xa7c42f805911be 0x22b446b888f0006 0x10643a88cb000e 0x2e8c382840915c5) (w 0x5fc03c80598106 0x12c02f84cd0f3a 0x12c40a78149029a 0x17ac3ee85b10082)) (q (w 0x21f446188d70a32 0xc14f885f04aa 0x13f400388ad111e 0x492020c0090022) (w 0x44020804b826e 0x17cc1c282708083 0x17e3be86b50e66 0xc3c2c084ad1779))) (q (q (w 0x3341b2843d0762 0xb8416f805f11f2 0x16c12a85d50652 0x21f402b859710ea) (w 0xc14f885f04aa 0x12c00388ad111e 0x4600880090082 0xf6c28189cd0ea5)) (q (w 0x150c0228bde8083 0x1c45684d5111e 0x78428c853a808b 0x2ac0bd8ceb03be) (w 0x230c14f84fd002a 0x235c45688df0eae 0x1f74022879d111e 0xc00880090212)))) (q (q (q (w 0x5646b800711be 0x10a424d82f70ebd 0x20c0e54057884e 0x1143ee405f80f2) (w 0x15c204805f0f3a 0x54030814f029a 0x2df400188df09aa 0xf6c00388ad11ba)) (q (w 0x2444788d70a86 0x237431388dd0c32 0x1c46e8b7d005e 0x55c162878e802b) (w 0x29c44b0867d11d6 0x155c54b404586da 0x1cc1268755008a 0xf6c26a82af0a86))) (q (q (w 0x18e4036875480af 0x63c2568687008a 0x45c08a850b1802 0x11626a854307b6) (w 0x1ec48384ad0be9 0x13402b80450e6a 0x175413c8031055e 0xe8a022c3db09aa)) (q (w 0x7ec01481bf0bb2 0x1a8c326890703f2 0x322c37b86ef0d96 0x45412a84d3086a) (w 0x9340398543022e 0x15bc28c83008053 0x10451787391186 0xf6c258818b0996))))))) (q (q (q (q (q (q (w 0x93444780730a86 0x232c43a80290fba 0x223c001829f10be 0xa600388ad11ae) (w 0x147c382815f056d 0x2b9c4eb81a314ae 0x150c4618bcb010a 0x162026c8d7111e)) (q (w 0x174026803b029e 0x217c27e80030962 0x1f7405184cd0bd6 0x133421a817f0306) (w 0x424014879d0442 0xc00388ad053e 0x190c61f84368053 0x17e407785b90aae))) (q (q (w 0x241c41088f90bea 0x12c459d87350e66 0xa43ee83db055e 0x45c08a88cb10ea) (w 0xa7c42f88d7111e 0xa600388ad0006 0xabc3998c430e2d 0x3d417c8b5f0102)) (q (w 0x35c070815100c2 0x11cc1fd84a90e1e 0x11446f8029113e 0x21d446b83db0a86) (w 0x2408481351196 0xa7c42f8117022a 0x223c00a80030022 0xa627e8007115a)))) (q (q (q (w 0x247c4eb8ac9188d 0x1e243be86cb0c9a 0x13542ea80510bea 0x454465887511be) (w 0xc14f885f022e 0xa430f8007115a 0x4600a80110012 0x46008804b0029)) (q (w 0x12bc250893b0d99 0x21d43ee817119e6 0xac413c80111196 0xc14f885f11ae) (w 0x237c00388ad111e 0x9dc07786d0802b 0x15340ee8c190746 0x23e4137876705be))) (q (q (w 0x1ce448986cb0c9a 0x95426a873f0e66 0xa400a8c028053 0x22b400888cb10ea) (w 0x9e42a183db000e 0x217c15888df11ae 0x564478003053e 0x13f400a85eb0c65)) (q (w 0x1b341d98732802b 0x33cc25784a10a16 0x1f741ed84d502e2 0x9e400888cb10ea) (w 0x223c15888df11ae 0x22b4001829f10be 0xa243054029800e 0x1d7c0fb8a2905f6))))) (q (q (q (q (w 0x1ab41d1864100da 0x1d9c56481dd0d5e 0x1b2c351891f1366 0x1cfc39987370e72) (w 0x150c1ed84d51806 0xa408b811504f2 0x232c43a88d7002a 0x22b446f888f0022)) (q (w 0xa7c42f82b1000e 0x4465086270006 0xbc0088c9f000a 0x327c00388dd16fa) (w 0x3e413140058022 0x2940b081ae8023 0x2d640c1817f0e62 0x22e41088002802b))) (q (q (w 0x150c6134029800a 0x139410f8232805f 0xee18682b7129a 0x1b3410a84db1591) (w 0xfe45c58199052a 0x1294017803b084a 0x17cc37985f50aae 0x260448f820b0f12)) (q (w 0x13ac35a864d1896 0x21d406b8011045e 0x217c2ea82551196 0x3dc44f846505ae) (w 0x235c31488dd0012 0x22e400388ad111e 0x2a72008c003000a 0x25442480350066)))) (q (q (q (w 0x1cc200ac56d002a 0x5fc5d180d30276 0x18a400a820f02a2 0xdc4a6846502a2) (w 0x312c01d842c802b 0x1194008801509d6 0x22e400180f7113e 0x1c4568009000a)) (q (w 0x6a008c8df0fba 0x460088015800a 0x275c5b880df0865 0x1e243be86cb0c9a) (w 0xb5c3f5849b0bea 0x1c45688cb10ea 0x119400e85d50012 0x1f7400180051172))) (q (q (w 0x1445c862911ba 0x217c12a811d0b62 0x1445c86290006 0x2400a88de8013) (w 0x122004c01111ae 0xc14f8009000a 0x84400f889e8013 0x2400288b90006)) (q (w 0x23740148b7c8023 0x237c00480070022 0xa7c00140098fba 0x22e4318800910be) (w 0x2742001c015000a 0x9da002c2d70962 0x1f3a004c2730c02 0x1f6c3eb87e10eae)))))) (q (q (q (q (q (w 0x1f468c87ae8023 0xc444140158eae 0x7e45588b10fa6 0x231c46d80411125) (w 0x4416b84b113ee 0xc0058007003e 0x220c1ed80048053 0x13542ea88ab0fa6)) (q (w 0x1645888af003e 0x13540148d8311b1 0x1c00280030016 0x23846aa8a10803f) (w 0x14008801f0f86 0x7e001800b000e 0x1cfc3398b7902e5 0x1d5c1ed85350a16))) (q (q (w 0x1c0fa84d50016 0x80408340298006 0x23043de8a9301ca 0x7d426a800b0052) (w 0x344a014c003000e 0x4401481890492 0xc005800703ea 0x213c3348b788053)) (q (w 0xa843d78189002a 0xa40058887111a 0x2c00381f50022 0x343c15940158006) (w 0x231c3e1889310c6 0x1c0fa800b002a 0x5600182a10006 0x22cc1598d0f1505)))) (q (q (q (w 0x7d400a8165110a 0x56001800b000e 0x1f4c3d981890009 0x7e00a801e800b) (w 0x1ef43d787570f85 0x4400f81891a26 0xc0058007000a 0x8c0574005802a)) (q (w 0x2a0c2ea82d701ca 0x22d445287d5125a 0x22dc44288bd10d6 0x1c00a800502ca) (w 0x1600182b50006 0xa008c61d0005 0x4400240158542 0x7e003838a800b))) (q (q (w 0x84a011c2b50f41 0x2de433488ff147a 0x218c00588c70226 0xa403f87c28053) (w 0xa603b84d51146 0x247c39f8d1f0195 0x241433486730472 0x2de416682d316ce)) (q (w 0xbe072885b0226 0xbc43086250005 0x1fc29a402f8f9a 0xc0058007081a) (w 0xce15a87b88063 0xb8416f8c5b0195 0x346c63d86b50e66 0x3bc61a8d24806b))))) (q (q (q (q (w 0x320401a8733051e 0xcc6838d1b19a6 0x71c29f82550f9a 0x35fc001803112b2) (w 0x1eaa018c0030052 0xd140188851065e 0xc014802f00ee 0xa66d48005003e)) (q (w 0x21cc3f983a30011 0x334c35a82e105be 0x9540e38d1b18f6 0x13544ac8db90a7e) (w 0x946d480331a0e 0x7c3e680290312 0x2600a80110006 0xb5c6aa8aff10c5))) (q (q (w 0x135420540298962 0xa40128d07005f 0x240018da90c3a 0x446834029803e) (w 0x6240128da9005e 0x2400f80030052 0x18743f04009802a 0xacc00587d718a2)) (q (w 0xa008c7db19f6 0x1f4c00180110046 0xaca004c009000e 0x19a4008c8ff147a) (w 0x56089800b1166 0x14fc662831712a9 0x1dc44b82b308ce 0x1ad200fc00b1166)))) (q (q (q (w 0x18400f892b0022 0x95408980150282 0x2a0c00588b301ca 0x59445b88a50faa) (w 0xc00380050012 0x143178002800b 0x165c5468002800b 0x6241604003800a)) (q (w 0x1812002c2830f9a 0x2f22003c57709ae 0x1a240c84009899a 0x565e4834c8023) (w 0x20145818d870d99 0x130c0ce401f9a2e 0xf2427a81828047 0x10a012cacb0ff6))) (q (q (w 0xaa2014c455100e 0x26fc00a402f8006 0xd8a00ac4050626 0xc1c0588335013e) (w 0x214a018c00308a2 0x101431688d91496 0x1504496802f0f82 0x2c46280311122)) (q (w 0xc646e84510566 0x29a019c101040d 0x247c04b40358006 0x2bcc15686990fce) (w 0x4b4426844a8077 0x10142e581a119da 0x1dac40040418006 0x26c400284d1095e))))))))) (q (q (q (q (q (q (q (w 0x10414080d70c2a 0xc8401d81a303fe 0x92c6c583170636 0x21d4465821d038e) (w 0x150c1ed81230ae2 0x235c46187dd00ea 0x223c31488b90c4e 0xd401787bf00a6)) (q (w 0xa62002c0030062 0x27b4002403b8006 0xec42f86291172 0x16018802f0f7e) (w 0x6bc0b180ad0301 0x10ac30384bd0046 0xa0400a884d04be 0x146420281ff19da))) (q (q (w 0x33bc13240238006 0x260c0af80148083 0x33bc0208acd09de 0x8c0dc8aa50fda) (w 0x21da00ac003080a 0x3ec08086150012 0x235c202801501ae 0x22e4029888f0c4e)) (q (w 0x144f680030c52 0xbc3df86291172 0x366c4a58031006a 0x22458640058006) (w 0x2600183db09aa 0x235c3ee81891296 0x18a445c80350c4e 0x2374029888f115a)))) (q (q (q (w 0xc002802f0f7e 0x560018d9a800b 0xc6674005800a 0xc613080d48047) (w 0x10600181b914ad 0xa4414681bf1881 0xce00180328087 0x1162748aa502b5)) (q (w 0x1ae2025c3df15e1 0x1a8439d8d75160a 0x5143c080210ef2 0x62403a82830f9a) (w 0x860018541038e 0x86c1ee86b304a1 0x2bcc0fc850d003e 0x247c34f873f00ce))) (q (q (w 0x19a433786731302 0x62403a82830f9a 0x50a00fc541038e 0x62403a801f0042) (w 0x1446b805b0962 0x223c01187dd1196 0x7e001803500a6 0xac3f386a30d25)) (q (w 0x28ec0fe873f0642 0x7c1ed89f3136e 0xa0c3e681c70a82 0x14c01a888f00ea) (w 0x1425880230312 0x184a00fc0030fba 0xae42c285e309da 0x74c018834c8043))))) (q (q (q (q (w 0x13bc5528bc90896 0x146420282b90082 0x1c2d3402b8006 0x38c339891f0536) (w 0x26c439f873301b2 0x235c2a189f3136e 0xa0c3e685d50056 0x14c01a888f00ea)) (q (w 0x1425880230312 0x22b400f88c30fba 0x42416e40078006 0x1cfc18b86730286) (w 0x235c2a189f3136e 0x230c00388df0042 0x140c484b1003e 0xd4029888f00ea))) (q (q (w 0xc45687dd0046 0x14942268044800f 0x22e4226803300a6 0x7e00188ad000e) (w 0x109c36d81d314f9 0x230c53d8c4b0032 0x1c45c844d003e 0x1e00188ad080a)) (q (w 0x1240c484b10ba1 0x1c68788c30fba 0x8c01a8053111e 0x7e02d8003000a) (w 0x12a004c1890011 0x137c0214021830e 0xae14187cd0d9a 0x92c2b689a51489)))) (q (q (q (w 0x17a4680802b0432 0x19a41eb88ff11f2 0x1d54089814315e2 0x271c17b854300ea) (w 0x1be416540318a32 0x2bd2019c55707ae 0x23fc47c8ba11a02 0x305a021c2830f9a)) (q (w 0x1bb42fc8bfd0b3e 0xcc021877d0d32 0x38c0b5816f02da 0x1d43aa811301b2) (w 0xf5c01540338a86 0x17a451b8d01182e 0x19bc12588ff11f2 0xcc37f8adb0cd2))) (q (q (w 0x150c03a87550226 0x21dc01380b88067 0x68c28e82ed03fe 0x843ce80310066) (w 0x17ac02089c705ee 0x230c28c842f1196 0x44c2ff85431a1e 0x22e403a8037129a)) (q (w 0x7c46b80050012 0x14c44780070fba 0x860018023006a 0x261c38d82fb0055) (w 0xfe45e940279a02 0x12fc1f780190a26 0x661b783730072 0xbec2d1860305d1)))))) (q (q (q (q (q (w 0xb7c5388be10ab6 0x1f3467e871f004e 0x1d43aa803f0506 0x9e0898d010a86) (w 0x253401383cb009d 0x285c3ce80a30032 0x247c34f8a370ece 0x19a433788ff11f2)) (q (w 0x3ec08086ff10ee 0x2445c802101ae 0x235c2a18d0f1196 0x1f7401a8005003e) (w 0x14c003888f0226 0x6a004c0030046 0x50c339873f17d2 0x1400f88d700ea))) (q (q (w 0x223c08987dd006a 0x237c0118053000e 0x6a002c0030012 0x2446f80050312) (w 0xc24880230fba 0x3041a64005802a 0x260018866800f 0x4a00cc8ff15f9)) (q (w 0x12ac335802d05b2 0x76c0d740138312 0x16542b18565001e 0x32ac53681df12ae) (w 0x1843ce8d9307e6 0x131c0c4814517ae 0x4d444f8c7d0c4e 0x13f446b80230fba)))) (q (q (q (w 0x237401a8013000a 0x22b43e688d70c4e 0x31f43ee818906b6 0x1444f8023026a) (w 0x4c3bf8034801f 0x235c007862711ba 0x1444f8c7d0312 0x1f3401187dd026a)) (q (w 0x22b408983a0801f 0x235c007805a8027 0x4fc1538cdc801f 0xc14426822a8037) (w 0xc002851f09fe 0x13f42e585cd04c2 0x7e0018597026a 0x5c1938cd70e65))) (q (q (w 0x1de431c8b050dca 0x6c26b810b021e 0x15c40e3853f03d2 0x232c00e867b1186) (w 0x1444f84ab068a 0x15c40f440178312 0x940bf88c3099a 0x5c552834d0192)) (q (w 0x165c00f8281020a 0x22b430c88df0312 0x227c63e87dd0956 0x5e0018135000a) (w 0x294051808f035d 0x15c40f484cd0306 0x6e455280251186 0x186446f8017036a))))) (q (q (q (q (w 0x165c03b88dd115a 0x12ac18a879d0312 0x1444f8c7d0fba 0x217c0078035026a) (w 0x5e00187cd0046 0x165c27e85ff0c65 0xd5c2dd401b8bd6 0x2b9c2e381b3001a)) (q (w 0x255c5e58c950c92 0x60c05280a303be 0x47c27b813f0212 0x165c217801b11be) (w 0x1f3446580170312 0x12ac63e83150f3a 0xd4002889f0fba 0xc0078023026a))) (q (q (w 0x8c3ee81890026 0x3642f8005113e 0x1f7463e84ab0231 0x8c09a803500ea) (w 0x344478005113e 0x7d2006c015001e 0xc140400f80ee 0x5e00182608027)) (q (w 0x1fd200dc0030359 0xc112401f8006 0x3400488b88007 0x19040328c708013) (w 0x327435682150636 0x8e31880088043 0x36a2012c62111bd 0x5442f40238046)))) (q (q (q (w 0xffc17e89c0804f 0x2cac20f8d650b82 0xae25a8951120e 0xb664e8be11b2d) (w 0x2400686291ab1 0xce0858c128063 0xa60058029111d 0x1efa01bc62f113d)) (q (w 0x230a01cc02f0c5e 0x2d4296403f8c5e 0x15c44c082450032 0x19041ff841c8083) (w 0x10e031806905fe 0x10c00f801d000d 0x1a3c02086990e16 0x196c2ab86e30dd6))) (q (q (w 0x35942f886af0d5a 0xb8416f842f0f9a 0x232c2ea81c706ea 0x31f428b84e908aa) (w 0x15c43ee84b5026a 0x223c01a80390a7e 0x2401b80310046 0x26040944007800a)) (q (w 0x13a4003877d1622 0x15c40e3888f08aa 0xd400480230a7e 0xfa003c0090c5e) (w 0x8c2cb80070052 0xaa003c0090bfe 0x2bcc34d87dd18fa 0x232c01187cd0346))))))) (q (q (q (q (q (q (w 0x30bc00940298f7e 0x145418b8029007a 0x64294852d0212 0xd1400288ff1302) (w 0xbc0e380230a86 0x3ac010841e8027 0x1a4400d800105fa 0x2bcc531824b18a6)) (q (w 0x1a64376870b0066 0x1efc03a80130cd2 0x1f34465802f09d2 0x15c40e38005006e) (w 0xfc6ae82e105be 0xc42ea80070a86 0x18bc01180350012 0x24c60c40018012))) (q (q (w 0x12d42f88d650b32 0x150c3e687dd18fa 0xbc3df88cb0046 0x31f426e40138016) (w 0x256c4d9835105f2 0x150c00687cd0f06 0x1efc03a88cb0046 0x12d41684019805e)) (q (w 0x6400dc0130fba 0x15bc2bb853b062e 0x10bc3f88ab311d6 0x2401b80230baa) (w 0x14640038031000a 0x4005802f0f7e 0xd40de891f11fe 0x29ac0b38a508043)))) (q (q (q (w 0x31f41ff863f096a 0x175401a80130fba 0x1c01787bf0062 0x2c0028009006e) (w 0x84142828905be 0x66438440138002 0x5041a88d5b0826 0x1e243c186731366)) (q (w 0x15bc29d83170026 0x150c01885d50f9a 0xdc28c85250046 0x1efc03a80050012) (w 0x1c000800b005e 0xa2401a81c5037a 0x2b3a009c021050a 0x23bc26e83cf075e))) (q (q (w 0x19ac3378951146e 0xa603a85430282 0x15643b684110be1 0x3746ad8c190332) (w 0xae0e2802901d6 0x50c50b80e70021 0x1d9c01981411972 0x1e1433986a31366)) (q (w 0x181401587890f06 0xb7c14482850026 0x343e681c50042 0x150c01885d5085e) (w 0xdc46585250046 0x1efc03a80050012 0xd4000800b005e 0xa72008c91f000e))))) (q (q (q (q (w 0x1a8c51b8a630b3a 0xbf420d87150e22 0x15642f840138a86 0x190431d86ad18aa) (w 0x4e07580128043 0x84372832b0031 0x170412d80130c72 0xa441458577021e)) (q (w 0x1fc455988eb18ea 0x175401a842f0f9a 0x232c29280310046 0x4005802f0f7e) (w 0x140048037000e 0x66008891f11fe 0x2f2424b80170699 0x2a941fc817f002f))) (q (q (w 0x4e005801d0026 0xae085810f0041 0x1064531824b1939 0x19ac33789510d3e) (w 0x170463e80750282 0x8c3e6802b051e 0xae01787bf1196 0x298c01ccbc5003d)) (q (w 0x4c01587890d46 0x17542f585ff0aee 0x146401185430062 0x1d400280371196) (w 0x1c01a802f0f7e 0x24000800b09d2 0xb8416f801111fe 0x314c47340138032)))) (q (q (q (w 0x1db420d82950e2a 0xf41fc8016807b 0x2a94014817f050e 0x1f3400e82fd01d6) (w 0x150c2f5842f0bfe 0xdc46585190a4a 0xbc3df8075000a 0x13a40068007006a)) (q (w 0x4400480010016 0x4c302801905be 0x8c01885d5123e 0x7dc00185a2802f) (w 0x1bdc50086a30ed6 0xac1e783af06a6 0x2401b8543002e 0xbc3df8075000a))) (q (q (w 0x40058007006a 0xb8416f801111fe 0x247c00986050032 0xe01180310baa) (w 0xa741d583d709b9 0x1a4400f82fd01d6 0x256c4d98a6318a6 0xc3c487830d46)) (q (w 0x6416f80130c0a 0x343e6891f0022 0x150c01885d5085e 0x2401b88cb0046) (w 0xbc3df8075000a 0x1c01a80010016 0x46005801a8007 0x107c57683cf0059)))))) (q (q (q (q (w 0x4e17e80eb053a 0x4c60c82350041 0x5e0df81c50a86 0x3ac1a88d3f0835) (w 0xf3c608401985fa 0x1c1c1fc875d0896 0x42400c86410332 0x1e5c3c786cb051a)) (q (w 0x1d42a185d51566 0x4400b825b05be 0x232c29287cd038a 0xcc3b0870b09d2) (w 0x1df437683550cd2 0x2401b85d50006 0x1efc03a8031000a 0x150c000800b005e))) (q (q (w 0x4601a8023000e 0x2b3c5c38415008d 0x16745fd85f1182e 0x150c2ea85770b36) (w 0x150c0098038802f 0x4e531824700ea 0x96c16f89bd15c1 0x4453180170026)) (q (w 0x1bb438587610066 0xc3be86690d32 0x232c01787bf00ea 0xdc00380010016) (w 0x1401a80310baa 0x600480230f9a 0xe6cc800f16f9 0x152003c005006d)))) (q (q (q (w 0x15bc07f400b8e16 0x29641488ab3062e 0x44c00588ff123e 0xc456802f0f7e) (w 0x240008035000e 0x105c3ee400f800a 0x23e40c98d0117c2 0x44c1fd85d50f9a)) (q (w 0xc456802f0f7e 0x240008023000e 0x3c17082df000a 0x22b401787bf0016) (w 0x18bc0048001000e 0x9445c40018012 0x9c00a800d0002 0x76))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h44 h58 h59 h64 h78 h79 h92 h96 h114 h116 h122 h123 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u128 (R u96 (R u92 Z1639 92) 96) 128)
  have u94 := (R u128 (R u96 (R u92 Z1645 92) 96) 128)
  have u88 := (R u128 (R u96 (R u92 Z1650 92) 96) 128)
  have u80 := (R u128 (R u96 (R u92 Z1651 92) 96) 128)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4005,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u92 Z1029 92),(R u57 Z2076 57),Z3225⟩,⟨⟨Z177,Z4103,Z177,Z177⟩,(R (R Z1339 u94 94) u122 122),(R u37 Z2287 37),Z3454⟩,⟨Z505,(R Z1737 u50 50),Z2444,Z3668⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R u37 Z1906 37),Z2829,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4024,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1081 21),Z2156,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4122,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u96 (R u92 Z1427 92) 96),Z2333,Z3514⟩,⟨(R u79 Z543 79),Z1775,(R (R u114 Z2592 114) u122 122),Z3724⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1938 101),Z2878,(R Z3918 u78 78)⟩⟩,⟨⟨⟨Z87,Z4045,Z87,Z87⟩,(R u85 Z1168 85),Z2211,Z3325⟩,⟨⟨(R u1 Z411 1),Z4150,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1462 21),Z2367,Z3572⟩,⟨(R (R Z589 u28 28) u44 44),Z1814,Z2657,Z3769⟩,⟨Z942,(R u101 Z1995 101),(R u57 Z2928 57),Z3938⟩⟩,⟨⟨⟨Z141,Z4063,Z141,Z141⟩,(R u121 Z1271 121),Z2260,Z3415⟩,⟨⟨Z469,Z4167,Z469,Z469⟩,Z1571,(R Z2408 u15 15),Z3635⟩,⟨(R u79 Z660 79),(R Z1867 u116 116),(R u114 Z2790 114),Z3826⟩,⟨Z985,Z2031,(R u121 Z3138 121),(R Z3960 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4010,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u121 Z2100 121),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z182,Z4108,Z182,Z182⟩,Z1358,(R u101 Z2304 101),Z3471⟩,⟨Z512,Z1753,(R Z2459 u64 64),Z3680⟩,⟨Z790,(R u37 Z1910 37),Z2849,Z3879⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4030,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1086 21),(R Z2167 u122 122),(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R u79 Z343 79),Z4127,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u96 (R u92 Z1432 92) 96),Z2341,Z3521⟩,⟨Z554,Z1788,(R Z2616 u59 59),Z3739⟩,⟨Z900,Z1957,(R Z2883 u64 64),Z3923⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4049,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1194,(R Z2221 u123 123),Z3333⟩,⟨⟨(R u65 Z437 65),Z4154,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1493 85),(R Z2379 u78 78),Z3578⟩,⟨(R u92 Z599 92),Z1822,(R u37 (R u21 Z2719 21) 37),Z3786⟩,⟨Z946,(R u101 Z2000 101),(R u121 Z2942 121),(R Z3944 u78 78)⟩⟩,⟨⟨⟨Z155,Z4083,Z155,Z155⟩,Z1282,Z2264,Z3432⟩,⟨Z473,(R u37 (R u1 Z1672 1) 37),(R u79 Z2415 79),Z3649⟩,⟨Z677,(R u37 Z1875 37),(R u114 Z2797 114),Z3830⟩,⟨Z992,Z2046,Z3155,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4014,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1064 85),Z2124,(R u128 Z3240 128)⟩,⟨⟨Z187,Z4112,Z187,Z187⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2316 101),Z3491⟩,⟨Z521,(R u114 Z1757 114),(R u128 Z2478 128),Z3712⟩,⟨(R (R Z801 u15 15) u32 32),(R u37 Z1915 37),Z2855,Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4034,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,Z2181,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨Z379,Z4132,Z379,Z379⟩,(R u96 (R u92 Z1437 92) 96),Z2345,Z3545⟩,⟨Z558,Z1798,Z2639,Z3756⟩,⟨(R u114 Z924 114),(R u37 Z1970 37),(R u128 Z2893 128),Z3929⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4054,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1206 u32 32),Z2252,Z3351⟩,⟨⟨(R u65 Z449 65),Z4159,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1510,Z2385,Z3602⟩,⟨(R Z613 u80 80),(R Z1842 u44 44),(R u101 (R u85 Z2745 85) 101),Z3792⟩,⟨Z962,Z2019,(R u128 (R u92 Z3097 92) 128),(R Z3950 u78 78)⟩⟩,⟨⟨⟨Z159,Z4095,Z159,Z159⟩,(R Z1309 u28 28),Z2269,Z3437⟩,⟨Z478,(R u101 (R u65 Z1698 65) 101),(R u79 Z2424 79),Z3654⟩,⟨Z687,(R u101 Z1890 101),Z2811,Z3837⟩,⟨Z1005,Z2054,(R (R Z3179 u58 58) u64 64),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4018,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,(R (R Z2140 u44 44) u58 58),(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R Z270 u5 5),Z4117,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u96 (R u92 Z1421 92) 96),Z2325,Z3508⟩,⟨(R Z534 u15 15),Z1770,(R u121 (R u114 Z2516 114) 121),Z3718⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1934 101),Z2862,Z3895⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4040,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1140 21),(R (R Z2193 u44 44) u59 59),Z3319⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4138 u60 60),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,Z1447,Z2351,Z3566⟩,⟨Z567,Z1808,(R (R Z2645 u116 116) u123 123),Z3761⟩,⟨(R u114 Z929 114),Z1983,(R u57 Z2924 57),Z3934⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4059,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1245 57),Z2256,Z3395⟩,⟨⟨Z460,Z4163,Z460,Z460⟩,Z1520,Z2394,Z3611⟩,⟨(R (R Z642 u5 5) u15 15),Z1848,Z2768,Z3818⟩,⟨Z980,Z2025,(R u57 Z3112 57),(R Z3955 u78 78)⟩⟩,⟨⟨⟨Z172,Z4099,Z172,Z172⟩,(R Z1313 u58 58),Z2276,Z3446⟩,⟨Z489,Z1723,(R u79 Z2428 79),Z3661⟩,⟨Z697,(R u101 Z1895 101),Z2815,Z3866⟩,⟨(R Z1014 u28 28),Z2064,(R (R Z3184 u58 58) u64 64),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4006,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1038 u88 88) u116 116),(R u57 Z2080 57),Z3231⟩,⟨⟨Z178,Z4104,Z178,Z178⟩,Z1341,(R u37 Z2291 37),Z3456⟩,⟨(R Z506 u78 78),Z1749,(R (R Z2456 u44 44) u64 64),Z3670⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R u37 Z1907 37),Z2832,Z3876⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4025,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1082 21),Z2161,(R u128 Z3301 128)⟩,⟨⟨(R u79 Z331 79),Z4123,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u92 Z1429 92),Z2335,Z3515⟩,⟨(R u79 Z545 79),Z1782,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3733⟩,⟨Z883,(R u101 Z1939 101),(R Z2880 u64 64),Z3920⟩⟩,⟨⟨⟨Z88,Z4046,Z88,Z88⟩,(R u85 Z1171 85),(R Z2217 u123 123),Z3327⟩,⟨⟨(R u1 Z417 1),(R Z4151 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1467 21),Z2372,Z3574⟩,⟨(R (R Z590 u28 28) u44 44),Z1817,Z2666,Z3773⟩,⟨Z943,(R u101 Z1996 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3939⟩⟩,⟨⟨⟨Z149,Z4064,Z149,Z149⟩,(R u121 Z1274 121),Z2261,Z3417⟩,⟨Z470,(R (R Z1574 u15 15) u32 32),Z2409,Z3641⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1868 u116 116),(R u114 Z2791 114),Z3827⟩,⟨Z988,Z2042,(R u121 Z3143 121),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4011 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1060 85),(R u121 Z2102 121),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z183,Z4109,Z183,Z183⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2307 101),Z3472⟩,⟨Z515,(R u114 Z1754 114),(R (R Z2460 u44 44) u64 64),Z3707⟩,⟨Z792,(R u37 Z1911 37),Z2850,Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4031 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1108 85),(R Z2168 u122 122),(R u128 Z3307 128)⟩,⟨⟨(R u79 Z344 79),Z4129,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u96 (R u92 Z1433 92) 96),Z2342,Z3522⟩,⟨(R u79 Z555 79),Z1791,(R Z2618 u59 59),Z3742⟩,⟨(R Z906 u50 50),(R u37 Z1960 37),(R Z2884 u64 64),Z3924⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4051,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1195,(R Z2222 u123 123),Z3337⟩,⟨⟨(R u65 Z440 65),(R Z4156 u60 60),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1496 u94 94) u95 95),(R Z2381 u78 78),Z3579⟩,⟨(R u92 Z601 92),Z1831,(R u37 (R u21 Z2720 21) 37),Z3787⟩,⟨Z954,Z2011,(R u121 Z2943 121),(R Z3945 u78 78)⟩⟩,⟨⟨⟨Z156,Z4085,Z156,Z156⟩,Z1288,Z2265,Z3433⟩,⟨Z474,(R u37 (R u1 Z1677 1) 37),(R u79 Z2417 79),Z3651⟩,⟨Z682,(R u37 Z1879 37),(R u114 Z2798 114),Z3831⟩,⟨Z993,Z2048,Z3158,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4015,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1066 85),Z2126,(R (R Z3263 u95 95) u123 123)⟩,⟨⟨Z188,Z4113,Z188,Z188⟩,(R u92 Z1369 92),(R u101 Z2317 101),Z3495⟩,⟨Z522,(R u114 Z1758 114),(R Z2483 u80 80),Z3713⟩,⟨(R u21 (R u1 Z836 1) 21),Z1931,Z2856,Z3884⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4036,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1130 21),Z2183,(R u128 Z3311 128)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4134,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R u96 (R u92 Z1438 92) 96),Z2346,Z3550⟩,⟨Z562,Z1799,(R (R Z2641 u116 116) u123 123),Z3758⟩,⟨(R u114 Z925 114),(R u37 Z1971 37),(R u128 Z2899 128),Z3930⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4055,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1235,Z2253,Z3372⟩,⟨⟨(R u65 Z450 65),Z4160,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1517,Z2387,Z3603⟩,⟨Z618,(R Z1843 u44 44),(R u101 (R u85 Z2746 85) 101),Z3810⟩,⟨Z969,Z2020,Z3105,(R Z3951 u78 78)⟩⟩,⟨⟨⟨Z160,Z4096,Z160,Z160⟩,(R (R Z1310 u28 28) u58 58),Z2270,Z3439⟩,⟨Z479,(R u101 (R u65 Z1703 65) 101),Z2425,Z3656⟩,⟨Z689,(R u101 Z1891 101),Z2812,Z3840⟩,⟨(R Z1010 u28 28),Z2056,(R (R Z3180 u58 58) u64 64),Z3993⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4020,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1077 21),(R (R Z2141 u44 44) u58 58),(R u128 Z3295 128)⟩,⟨⟨Z286,Z4118,Z286,Z286⟩,(R u92 Z1424 92),Z2329,Z3509⟩,⟨(R Z538 u15 15),Z1771,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3719⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1935 101),Z2863,Z3902⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4041,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1142 21),(R (R Z2194 u44 44) u59 59),Z3321⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4139,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,(R u21 Z1449 21),Z2356,Z3568⟩,⟨Z576,Z1809,(R Z2646 u123 123),Z3762⟩,⟨Z930,(R u101 Z1985 101),(R u57 Z2925 57),Z3935⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4060,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1248 57),Z2257,Z3401⟩,⟨⟨Z462,Z4164,Z462,Z462⟩,(R Z1521 u32 32),Z2399,Z3613⟩,⟨(R (R Z644 u5 5) u15 15),Z1853,Z2769,Z3820⟩,⟨Z981,Z2028,(R u57 Z3117 57),(R Z3957 u78 78)⟩⟩,⟨⟨⟨Z173,Z4100,Z173,Z173⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2278 37),Z3447⟩,⟨Z495,Z1725,Z2429,Z3663⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u101 Z1898 101),Z2823,Z3868⟩,⟨(R Z1015 u28 28),(R u57 Z2067 57),(R u128 Z3198 128),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4008,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1046 21),(R u121 Z2093 121),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z179,Z4105,Z179,Z179⟩,Z1352,(R u37 Z2296 37),Z3458⟩,⟨(R Z507 u78 78),(R u114 Z1750 114),(R Z2457 u44 44),Z3675⟩,⟨(R (R u79 Z776 79) u95 95),(R u37 Z1908 37),Z2837,Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4027,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1083 21),(R Z2164 u122 122),(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨(R u79 Z334 79),Z4124,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u92 Z1430 92),Z2339,Z3517⟩,⟨Z547,Z1785,Z2594,Z3735⟩,⟨Z894,(R u101 Z1940 101),(R Z2881 u64 64),Z3921⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4047 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1188,(R Z2219 u123 123),Z3328⟩,⟨⟨Z429,Z4152,Z429,Z429⟩,Z1470,(R Z2377 u78 78),Z3575⟩,⟨(R (R Z591 u28 28) u44 44),Z1818,(R u37 (R u21 Z2710 21) 37),Z3774⟩,⟨Z944,(R u101 Z1997 101),(R u121 Z2939 121),(R Z3941 u78 78)⟩⟩,⟨⟨⟨Z150,Z4079,Z150,Z150⟩,(R u121 Z1277 121),Z2262,Z3427⟩,⟨Z471,(R (R Z1577 u15 15) u32 32),(R u79 Z2412 79),Z3644⟩,⟨Z672,(R Z1869 u116 116),(R u114 Z2792 114),Z3828⟩,⟨Z989,Z2043,(R u121 Z3144 121),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4012 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1061 85),(R u121 Z2106 121),(R Z3237 u59 59)⟩,⟨⟨Z185,Z4110,Z185,Z185⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2310 101),Z3473⟩,⟨Z516,(R u114 Z1755 114),(R (R Z2461 u44 44) u64 64),Z3708⟩,⟨Z795,(R u37 Z1912 37),Z2851,Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4032,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1109 85),(R Z2169 u122 122),(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R u79 Z346 79),(R Z4130 u60 60),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u92 Z1435 92),Z2343,Z3524⟩,⟨(R u79 Z556 79),Z1796,(R Z2619 u59 59),Z3745⟩,⟨(R Z908 u50 50),(R u37 Z1961 37),(R Z2885 u64 64),Z3926⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4052,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1201,Z2250,Z3339⟩,⟨⟨(R u65 Z443 65),(R Z4157 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1506,Z2382,Z3591⟩,⟨(R u92 Z605 92),(R Z1839 u44 44),(R u101 (R u85 Z2736 85) 101),Z3789⟩,⟨Z956,Z2016,(R u121 Z2944 121),(R Z3947 u78 78)⟩⟩,⟨⟨⟨Z157,Z4089,Z157,Z157⟩,Z1293,Z2266,Z3434⟩,⟨Z475,(R u37 (R u1 Z1678 1) 37),Z2420,Z3652⟩,⟨Z683,(R u37 (R Z1888 u5 5) 37),Z2803,Z3833⟩,⟨Z995,Z2049,Z3167,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4016,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1068 85),Z2135,(R u128 Z3291 128)⟩,⟨⟨Z190,Z4114,Z190,Z190⟩,(R u92 Z1375 92),(R u101 Z2320 101),Z3501⟩,⟨Z528,Z1760,Z2488,Z3715⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1932 101),Z2858,Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4038,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1131 21),Z2188,Z3317⟩,⟨⟨(R Z401 u80 80),Z4135,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 (R u92 Z1439 92) 96),Z2348,Z3563⟩,⟨Z565,Z1800,(R (R Z2642 u116 116) u123 123),Z3759⟩,⟨(R u114 Z927 114),(R u37 Z1972 37),(R (R Z2908 u88 88) u116 116),Z3931⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4056,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1239 57),Z2254,Z3375⟩,⟨⟨Z455,Z4161,Z455,Z455⟩,Z1518,Z2388,Z3608⟩,⟨(R (R Z639 u5 5) u15 15),(R Z1844 u44 44),Z2753,Z3816⟩,⟨Z971,Z2022,(R u57 Z3106 57),(R Z3952 u78 78)⟩⟩,⟨⟨⟨Z161,(R Z4097 u60 60),Z161,Z161⟩,(R (R Z1311 u28 28) u58 58),Z2273,Z3443⟩,⟨Z480,(R u101 (R u65 Z1704 65) 101),(R u79 Z2426 79),Z3658⟩,⟨Z693,(R u101 Z1892 101),Z2813,Z3854⟩,⟨(R Z1011 u28 28),Z2058,(R (R Z3181 u58 58) u64 64),Z3995⟩⟩⟩,⟨⟨⟨⟨Z35,Z4022,Z35,Z35⟩,(R u21 Z1078 21),(R Z2142 u58 58),(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨Z289,Z4120,Z289,Z289⟩,(R u96 (R u92 Z1425 92) 96),Z2330,Z3510⟩,⟨(R u79 Z539 79),Z1773,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3721⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1936 101),Z2869,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4043,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1144 21),(R (R Z2195 u44 44) u59 59),Z3322⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4140,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,(R u21 Z1456 21),Z2361,Z3569⟩,⟨(R Z586 u28 28),Z1811,Z2653,Z3763⟩,⟨Z936,(R u101 Z1986 101),(R u57 Z2926 57),Z3936⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4061,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1251 57),Z2258,Z3408⟩,⟨⟨Z463,(R Z4165 u60 60),Z463,Z463⟩,(R Z1524 u32 32),(R Z2404 u15 15),Z3620⟩,⟨(R u79 Z656 79),(R Z1865 u116 116),(R Z2776 u50 50),Z3823⟩,⟨Z982,Z2029,(R u57 Z3118 57),(R (R Z3958 u60 60) u78 78)⟩⟩,⟨⟨⟨Z174,Z4101,Z174,Z174⟩,(R u92 Z1316 92),(R u37 Z2281 37),Z3449⟩,⟨Z500,Z1727,Z2435,Z3665⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 (R Z1904 u69 69) 101),Z2824,Z3873⟩,⟨(R u92 Z1017 92),(R u57 Z2070 57),(R (R Z3209 u94 94) u122 122),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4009,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1050 21),(R u121 Z2096 121),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z180,Z4107,Z180,Z180⟩,Z1353,Z2299,Z3470⟩,⟨(R Z510 u78 78),(R u114 Z1752 114),(R (R Z2458 u44 44) u64 64),Z3677⟩,⟨Z788,(R u37 Z1909 37),Z2838,Z3878⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4028,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1085 21),(R Z2166 u122 122),(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨(R u79 Z335 79),Z4126,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u96 (R u92 Z1431 92) 96),Z2340,Z3519⟩,⟨(R u79 Z551 79),Z1787,(R Z2615 u59 59),Z3737⟩,⟨Z897,(R u101 Z1941 101),Z2882,Z3922⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4048,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1189,(R Z2220 u123 123),Z3331⟩,⟨⟨(R u65 Z434 65),Z4153,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1490 85),(R Z2378 u78 78),Z3577⟩,⟨(R u92 Z594 92),Z1819,(R u37 (R u21 Z2716 21) 37),Z3784⟩,⟨Z945,(R u101 Z1998 101),(R u121 Z2940 121),(R Z3943 u78 78)⟩⟩,⟨⟨⟨Z151,Z4081,Z151,Z151⟩,(R u121 Z1280 121),Z2263,Z3430⟩,⟨Z472,(R u37 (R u1 Z1666 1) 37),Z2413,Z3645⟩,⟨Z674,(R Z1870 u116 116),(R u114 Z2796 114),Z3829⟩,⟨Z990,Z2044,(R u121 Z3150 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4013,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1062 85),Z2117,(R u128 Z3239 128)⟩,⟨⟨Z186,(R Z4111 u60 60),Z186,Z186⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2311 101),Z3488⟩,⟨Z520,Z1756,(R u128 Z2467 128),Z3710⟩,⟨(R (R Z798 u15 15) u32 32),(R u37 Z1913 37),Z2853,Z3882⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4033,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1112 85),Z2170,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨Z366,Z4131,Z366,Z366⟩,(R u92 Z1436 92),Z2344,Z3525⟩,⟨(R u79 Z557 79),Z1797,Z2636,Z3752⟩,⟨(R u114 Z922 114),(R u37 Z1969 37),(R u128 Z2887 128),Z3928⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4053,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1203 u32 32),Z2251,Z3341⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1507,Z2383,Z3598⟩,⟨(R u92 Z611 92),(R Z1840 u44 44),(R u101 (R u85 Z2742 85) 101),Z3791⟩,⟨Z959,Z2017,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3949 u78 78)⟩⟩,⟨⟨⟨Z158,Z4090,Z158,Z158⟩,Z1294,Z2268,Z3436⟩,⟨Z476,(R u101 (R u65 Z1692 65) 101),(R u79 Z2421 79),Z3653⟩,⟨Z684,(R u101 Z1889 101),Z2806,Z3835⟩,⟨Z1001,Z2052,Z3178,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4017,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2138 u44 44) u58 58),(R u128 Z3292 128)⟩,⟨⟨Z191,Z4115,Z191,Z191⟩,(R (R Z1393 u95 95) u123 123),(R u101 Z2322 101),Z3505⟩,⟨Z532,Z1765,(R Z2511 u50 50),Z3716⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1933 101),Z2859,Z3886⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4039,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1133 21),(R (R Z2191 u44 44) u59 59),Z3318⟩,⟨⟨(R Z402 u88 88),Z4137,(R Z402 u88 88),(R Z402 u88 88)⟩,(R u92 Z1444 92),Z2349,Z3564⟩,⟨Z566,Z1801,(R (R Z2644 u116 116) u123 123),Z3760⟩,⟨(R u114 Z928 114),(R u37 Z1974 37),(R u57 Z2923 57),Z3933⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4058,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1242 57),Z2255,Z3380⟩,⟨⟨Z459,(R Z4162 u60 60),Z459,Z459⟩,Z1519,Z2390,Z3610⟩,⟨(R (R Z640 u5 5) u15 15),Z1846,Z2767,Z3817⟩,⟨Z972,Z2023,(R u57 Z3111 57),(R Z3954 u78 78)⟩⟩,⟨⟨⟨Z163,(R Z4098 u60 60),Z163,Z163⟩,(R (R Z1312 u28 28) u58 58),Z2275,Z3445⟩,⟨Z484,Z1712,(R u79 Z2427 79),Z3660⟩,⟨Z694,(R u101 Z1894 101),Z2814,Z3861⟩,⟨(R Z1013 u28 28),Z2060,(R Z3183 u58 58),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4023,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1080 21),(R (R Z2143 u44 44) u58 58),(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R Z4121 u60 60),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,(R u96 (R u92 Z1426 92) 96),Z2332,Z3512⟩,⟨Z542,Z1774,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3722⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1937 101),Z2875,Z3917⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4044,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1167 85),Z2200,Z3323⟩,⟨⟨Z406,Z4148,Z406,Z406⟩,(R u21 Z1461 21),Z2366,Z3570⟩,⟨(R (R Z588 u28 28) u44 44),Z1813,Z2654,Z3764⟩,⟨Z941,(R u101 Z1987 101),(R u57 Z2927 57),(R Z3937 u60 60)⟩⟩,⟨⟨⟨Z139,(R Z4062 u60 60),Z139,Z139⟩,(R u121 Z1268 121),Z2259,Z3412⟩,⟨⟨Z465,(R Z4166 u60 60),Z465,Z465⟩,Z1566,(R Z2406 u15 15),Z3632⟩,⟨(R u79 Z657 79),Z1866,(R Z2778 u50 50),Z3825⟩,⟨Z983,Z2030,(R u121 Z3137 121),(R Z3959 u78 78)⟩⟩,⟨⟨⟨Z176,Z4102,Z176,Z176⟩,(R u92 Z1328 92),(R u37 Z2285 37),Z3451⟩,⟨Z501,(R Z1735 u50 50),Z2439,Z3666⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),Z1905,Z2826,Z3874⟩,⟨(R u92 Z1023 92),(R u57 Z2074 57),Z3211,Z4004⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
