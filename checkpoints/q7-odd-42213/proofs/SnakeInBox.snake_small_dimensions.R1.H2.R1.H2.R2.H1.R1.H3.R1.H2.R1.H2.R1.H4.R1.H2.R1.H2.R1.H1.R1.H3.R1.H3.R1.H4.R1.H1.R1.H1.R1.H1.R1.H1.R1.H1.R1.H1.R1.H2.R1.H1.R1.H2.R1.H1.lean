import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2740301 : Store4 := (node (node (node (node (node (lf 57349) (lf 132504104607919) (lf 8523604059) (lf 3178801)) (node (lf 110511187435657) (lf 8523358271) (lf 9076870067985174806694) (lf 3359079)) (node (lf 14429642899) (lf 1044949476249731208) (lf 62129722499121) (lf 14429642899)) (node (lf 1324083581899038726) (lf 123709085524113) (lf 141304358887615) (lf 1324083581899038726))) (node (node (lf 13221568645) (lf 12550824083) (lf 1144036915530088654) (lf 3178821)) (node (lf 113261375774854) (lf 1613893) (lf 62129722662989) (lf 3482023)) (node (lf 120407060603027) (lf 15906513101) (lf 811091) (lf 120407060603027)) (node (lf 385069) (lf 1720468) (lf 141304224686305) (lf 385069))) (node (node (lf 9597689991) (lf 1581225) (lf 194620404039779) (lf 3244363)) (node (lf 12013723795) (lf 47834058006599) (lf 139104127590573) (lf 3383707)) (node (lf 1288081174635429902) (lf 14966989007) (lf 17114783959) (lf 1288081174635429902)) (node (lf 15906218125) (lf 1794139) (lf 3383707) (lf 15906218125))) (node (node (lf 40134925950981) (lf 4362510365) (lf 1062977070778040516) (lf 3293533)) (node (lf 10268876933) (lf 127007486173319) (lf 13503584177088541343790) (lf 1753174)) (node (lf 55528088969221) (lf 53331750363153) (lf 16846119099) (lf 55528088969221)) (node (lf 1450033) (lf 68725987057693) (lf 3522847) (lf 1450033)))) (node (node (node (lf 1204359) (lf 106114751766673) (lf 8523604047) (lf 3506485)) (node (lf 7379454317793767399558) (lf 140200686117051) (lf 132506789404873) (lf 3178861)) (node (lf 1261021641035644936) (lf 181425459019852) (lf 1657386792661942320) (lf 1261021641035644936)) (node (lf 127004935774343) (lf 8855378520966094717072) (lf 9445881521099734106334) (lf 127004935774343))) (node (node (lf 13221666949) (lf 1387137825643986964) (lf 193520556818524) (lf 3211591)) (node (lf 7674638247921714299016) (lf 1459208065542299652) (lf 62129722466349) (lf 3252619)) (node (lf 1286173) (lf 15906480269) (lf 2056439) (lf 1286173)) (node (lf 1532079) (lf 1761367) (lf 1157564758318907584) (lf 1532079))) (node (node (lf 11208351879) (lf 483355) (lf 59930162274341) (lf 3359055)) (node (lf 15944596496403) (lf 56629748359175) (lf 1135039063399170220) (lf 3506559)) (node (lf 106113677893777) (lf 16040845519) (lf 2023639) (lf 106113677893777)) (node (lf 4228259887) (lf 6241869851) (lf 3457297) (lf 4228259887))) (node (node (lf 40134926082057) (lf 8389140509) (lf 1062977070777794724) (lf 3408225)) (node (lf 12147925125) (lf 1035945575865442438) (lf 132507192058031) (lf 1867876)) (node (lf 125905692598437) (lf 123709085573321) (lf 1711436586065690716) (lf 125905692598437)) (node (lf 62126769446959) (lf 1826911) (lf 3375401) (lf 62126769446959)))) (node (node (node (lf 2483101701) (lf 132504104607889) (lf 140202833862871) (lf 3350935)) (node (lf 112710479126669) (lf 17114325179) (lf 128108474212521) (lf 3244399)) (node (lf 153933305790472) (lf 14631420108) (lf 141303419347153) (lf 153933305790472)) (node (lf 1384489) (lf 1761491) (lf 9445881518900173848766) (lf 1384489))) (node (node (lf 1006706695) (lf 1564839) (lf 140752589668560) (lf 3375433)) (node (lf 1204243) (lf 15369576645) (lf 13429788191944442740780) (lf 3375485)) (node (lf 6241361941) (lf 6376005711) (lf 2056419) (lf 6241361941)) (node (lf 7315267629) (lf 1540282755446259734) (lf 3195139) (lf 7315267629))) (node (node (lf 7305658333200028598407) (lf 16845856923) (lf 13134568224772871192612) (lf 3424599)) (node (lf 29138736029701) (lf 12027736550504854511622) (lf 62129856897103) (lf 1277980)) (node (lf 123708011454609) (lf 1712209) (lf 8389615675) (lf 123708011454609)) (node (lf 7449468967) (lf 14967070875) (lf 3375385) (lf 7449468967))) (node (node (lf 110510650499207) (lf 8388976669) (lf 1612349146651181094) (lf 3514795)) (node (lf 47830433718291) (lf 1477224663142154248) (lf 140203773452495) (lf 2080894)) (node (lf 125906229436549) (lf 123709085573265) (lf 16980590828) (lf 125906229436549)) (node (lf 62126769446957) (lf 53332690001999) (lf 3506473) (lf 62126769446957)))) (node (node (node (lf 4630814725) (lf 1482931) (lf 1008928926708973774) (lf 3473729)) (node (lf 9961593105863934074886) (lf 4362592305) (lf 1080992019110232232) (lf 3375473)) (node (lf 1946378259) (lf 7315529805) (lf 9445818464106941382832) (lf 1946378259)) (node (lf 1333091880732508168) (lf 14430134419) (lf 141304359002305) (lf 1333091880732508168))) (node (node (lf 1543626759) (lf 1107989973884518550) (lf 1153045214564843680) (lf 3490121)) (node (lf 10134659219) (lf 13758931077) (lf 139104396091597) (lf 3473789)) (node (lf 86321998758028) (lf 5302181903) (lf 1859763) (lf 86321998758028)) (node (lf 11879686285) (lf 1108007568553951382) (lf 3293443) (lf 11879686285))) (node (node (lf 40133852209159) (lf 8389140539) (lf 125909316706469) (lf 3359067)) (node (lf 10537312403) (lf 127008023060679) (lf 69826438291535) (lf 1572928)) (node (lf 1351717) (lf 53331750395977) (lf 16980599003) (lf 1351717)) (node (lf 16040468655) (lf 53332555816989) (lf 3490073) (lf 16040468655))) (node (node (lf 110510650499205) (lf 4362592315) (lf 9076870068535266394278) (lf 3391845)) (node (lf 5838659603) (lf 936859236700815496) (lf 1080995317645164718) (lf 5838659603)) (node (lf 1026919682631049348) (lf 132506252353741) (lf 1720444884832075838) (lf 1026919682631049348)) (node (lf 62126769446929) (lf 6510338127) (lf 3244331) (lf 62126769446929))))) (node (node (node (node (lf 141838207991812) (lf 132503030849681) (lf 69825364418639) (lf 3211569)) (node (lf 110512261177481) (lf 8523341883) (lf 132506789404901) (lf 3424615)) (node (lf 14429642887) (lf 647245) (lf 1657386792662171728) (lf 14429642887)) (node (lf 1324114368627269638) (lf 132505178546321) (lf 140204578824415) (lf 1324114368627269638))) (node (node (lf 11074117765) (lf 1482805) (lf 1843297) (lf 3227973)) (node (lf 1187857) (lf 55530505183301) (lf 62129722662957) (lf 3506545)) (node (lf 120409073885339) (lf 14027432077) (lf 811059) (lf 120409073885339)) (node (lf 163831125229612) (lf 14094467220) (lf 141304224686273) (lf 163831125229612))) (node (node (lf 10134560903) (lf 1581209) (lf 15504023779) (lf 3260747)) (node (lf 14161207443) (lf 56630151028807) (lf 130307497500845) (lf 3408255)) (node (lf 1288081174635397134) (lf 16040730831) (lf 2089207) (lf 1288081174635397134)) (node (lf 1062946280693858444) (lf 6376104027) (lf 3178761) (lf 1062946280693858444))) (node (node (lf 22541666230281) (lf 8389140533) (lf 1062977070778040484) (lf 3342685)) (node (lf 12147957909) (lf 127008023044231) (lf 13503584176538181550126) (lf 139652339056726)) (node (lf 55528894341157) (lf 62127843385361) (lf 1144052860663316666) (lf 55528894341157)) (node (lf 35737416622121) (lf 12839492374438441861196) (lf 3309861) (lf 35737416622121)))) (node (node (node (lf 9798992004) (lf 132504104607917) (lf 123710025195735) (lf 3522869)) (node (lf 7379454317793767399556) (lf 12953575599) (lf 132506789404841) (lf 3309933)) (node (lf 1261021641035644936) (lf 1695949) (lf 1657386792527724592) (lf 1261021641035644936)) (node (lf 15503581351) (lf 1728595) (lf 9445881521099734106302) (lf 15503581351))) (node (node (lf 13221798021) (lf 12148056213) (lf 1585320401457348688) (lf 3227975)) (node (lf 7674638256168252850316) (lf 1459221259950268420) (lf 68726792429645) (lf 3449251)) (node (lf 1946378261) (lf 1062963875027648652) (lf 2023651) (lf 1946378261)) (node (lf 12483674284) (lf 1540282755446358086) (lf 1157563658807279808) (lf 12483674284))) (node (node (lf 13355835527) (lf 1007675) (lf 1603340847750594628) (lf 3178833)) (node (lf 29138736029715) (lf 56630687948871) (lf 1135037413527748780) (lf 3539327)) (node (lf 123705863938193) (lf 14966972559) (lf 2056315) (lf 123705863938193)) (node (lf 3288719375) (lf 6376087635) (lf 3522833) (lf 3288719375))) (node (node (lf 79791760605864921497911300) (lf 3557138461) (lf 1892455) (lf 3440993)) (node (lf 6641530511650192507012) (lf 1646665) (lf 140203907735759) (lf 1884262)) (node (lf 125906229469349) (lf 132505178595529) (lf 140754468946156) (lf 125906229469349)) (node (lf 35737416605737) (lf 53332690034775) (lf 3408169) (lf 35737416605737)))) (node (node (node (lf 4630585349) (lf 1466419) (lf 140202833862863) (lf 3375425)) (node (lf 112711552966797) (lf 17114325167) (lf 1080992019110461640) (lf 3285391)) (node (lf 153933305774088) (lf 1679437) (lf 9445818464107210014896) (lf 153933305774088)) (node (lf 26940786663461) (lf 1794259) (lf 9408965512754617893054) (lf 26940786663461))) (node (node (lf 1543577607) (lf 1564823) (lf 123709957996704) (lf 3408201)) (node (lf 1543675923) (lf 13490495621) (lf 139104396091621) (lf 3391869)) (node (lf 6241361933) (lf 7449747535) (lf 2056403) (lf 6241361933)) (node (lf 7315234853) (lf 12617996332616565440534) (lf 3227907) (lf 7315234853))) (node (node (lf 1122313) (lf 1126004372998078618) (lf 1603340847750348836) (lf 3473751)) (node (lf 10182728842672787832836) (lf 118211393167559) (lf 62129856897071) (lf 138548935098396)) (node (lf 864779649611399312) (lf 53331750412361) (lf 8523833435) (lf 864779649611399312)) (node (lf 4228243471) (lf 16846119067) (lf 3408153) (lf 4228243471))) (node (node (lf 110511187370119) (lf 11658900736126495326236) (lf 1612345298024710182) (lf 3539297)) (node (lf 1677910023) (lf 1477224663142137864) (lf 140203773452463) (lf 1677910023)) (node (lf 810742502202318980) (lf 123709085556937) (lf 17181941996) (lf 810742502202318980)) (node (lf 35737416572945) (lf 69825498701911) (lf 3522857) (lf 35737416572945)))) (node (node (node (lf 9463472261) (lf 12148170899) (lf 1144037465621479638) (lf 3506497)) (node (lf 96216999387271) (lf 175926223028272) (lf 1080992018976014504) (lf 3408241)) (node (lf 6107144219) (lf 6241755205) (lf 1007715) (lf 6107144219)) (node (lf 1333091880732491784) (lf 14698569875) (lf 141304358904033) (lf 1333091880732491784))) (node (node (lf 2617434119) (lf 1581237) (lf 140752589553824) (lf 3539273)) (node (lf 10403094675) (lf 15369543813) (lf 139104396091565) (lf 3506557)) (node (lf 87971467526284) (lf 7449731087) (lf 1728691) (lf 87971467526284)) (node (lf 15906250925) (lf 1108003719927611542) (lf 3326211) (lf 15906250925))) (node (node (lf 13745036271621) (lf 3959857181) (lf 130307766132901) (lf 3391835)) (node (lf 12147925139) (lf 118210990497927) (lf 69826438291503) (lf 123158724870216)) (node (lf 55528357437477) (lf 62127843418185) (lf 16980598971) (lf 55528357437477)) (node (lf 16040583343) (lf 68725718605853) (lf 3522841) (lf 16040583343))) (node (node (lf 110511187370117) (lf 69823350956091) (lf 8781695141208057757862) (lf 3424613)) (node (lf 5838659591) (lf 8560226109437932765320) (lf 1144046262788145326) (lf 5838659591)) (node (lf 1368103) (lf 123709085556881) (lf 1720444884831944766) (lf 1368103)) (node (lf 91880723694654925561987088) (lf 8523620447) (lf 3260715) (lf 91880723694654925561987088))))) (node (node (node (node (lf 1106053) (lf 97318390276241) (lf 6376054863) (lf 3375413)) (node (lf 110512261243017) (lf 8523341871) (lf 128108608659657) (lf 3457383)) (node (lf 963853893275631750) (lf 745549) (lf 1657386792662171696) (lf 963853893275631750)) (node (lf 127005338443943) (lf 132506252353681) (lf 140204578824383) (lf 127005338443943))) (node (node (lf 13221601413) (lf 3557187605) (lf 53332690051153) (lf 3293509)) (node (lf 10035389090457605734408) (lf 42336097181701) (lf 68727060930637) (lf 3539313)) (node (lf 119857237680274) (lf 15906480325) (lf 679987) (lf 119857237680274)) (node (lf 1433773) (lf 14094467220) (lf 141304224555201) (lf 1433773))) (node (node (lf 11208302727) (lf 1384601) (lf 15436906723) (lf 3293515)) (node (lf 7748434236364146507923) (lf 56630687899719) (lf 139104127393965) (lf 3441023)) (node (lf 88521223381137) (lf 14966972615) (lf 16577781975) (lf 88521223381137)) (node (lf 1433647) (lf 6241869907) (lf 3211535) (lf 1433647))) (node (node (lf 40133852274697) (lf 4362444829) (lf 1044961022799544484) (lf 3318163)) (node (lf 10537312389) (lf 963883583378350214) (lf 140203907735783) (lf 1835104)) (node (lf 55528894275589) (lf 62128917192721) (lf 2072701) (lf 55528894275589)) (node (lf 62125695688745) (lf 12839366271999406604316) (lf 3211559) (lf 62125695688745)))) (node (node (node (lf 1089541) (lf 132503030833297) (lf 140202833862875) (lf 3178813)) (node (lf 86321394720901) (lf 17114341567) (lf 128108608430249) (lf 3342701)) (node (lf 153933305790484) (lf 1794253) (lf 141303419363565) (lf 153933305790484)) (node (lf 15503515783) (lf 6107619411) (lf 9445881521099733975230) (lf 15503515783))) (node (node (lf 7231862348606289805445) (lf 99517749035156) (lf 193520556818512) (lf 3293511)) (node (lf 7674638256168252850312) (lf 13758963909) (lf 13429734148748914294828) (lf 3187075)) (node (lf 6241361947) (lf 1695823) (lf 2023635) (lf 6241361947)) (node (lf 3288703013) (lf 1540282755446358038) (lf 3162371) (lf 3288703013))) (node (node (lf 13355901063) (lf 16845889723) (lf 1603340847750594596) (lf 3359063)) (node (lf 15944596496389) (lf 56630687883271) (lf 1957999) (lf 1179664)) (node (lf 123708011454621) (lf 16040714383) (lf 8523849851) (lf 123708011454621)) (node (lf 7449485359) (lf 104576584825608357357961242) (lf 3178773) (lf 7449485359))) (node (node (lf 84122371432583) (lf 8389042221) (lf 61029808136231) (lf 3473761)) (node (lf 1237015) (lf 1477224663142154308) (lf 140203907735727) (lf 1966192)) (node (lf 125905424130181) (lf 114912858284177) (lf 140754468946156) (lf 125905424130181)) (node (lf 62125695672361) (lf 69825498701915) (lf 3424553) (lf 62125695672361)))) (node (node (node (lf 2483200005) (lf 3959857203) (lf 140202699612375) (lf 3408193)) (node (lf 918828892453707908) (lf 1144019871287689390) (lf 1080992019110461608) (lf 3309935)) (node (lf 720660063086346376) (lf 5436448837) (lf 8892402629997261095088) (lf 720660063086346376)) (node (lf 1333091880732508196) (lf 1728659) (lf 141304359002353) (lf 1333091880732508196))) (node (node (lf 2617319431) (lf 1368215) (lf 140752589668512) (lf 3424585)) (node (lf 1812111379) (lf 125907571875973) (lf 132507057823949) (lf 3416479)) (node (lf 87971467575444) (lf 5436465167) (lf 2056371) (lf 87971467575444)) (node (lf 892973) (lf 1108007568553951430) (lf 3252619) (lf 892973))) (node (node (lf 13745036271623) (lf 4362559541) (lf 128108474425541) (lf 3490135)) (node (lf 10182836931262867980292) (lf 127007486189767) (lf 69826572574799) (lf 1376296)) (node (lf 1008911880453062808) (lf 62127843434569) (lf 8523833403) (lf 1008911880453062808)) (node (lf 7449600047) (lf 1126021967331868826) (lf 3424537) (lf 7449600047))) (node (node (lf 110512261111943) (lf 11658900732827557789724) (lf 131407143297191) (lf 3162467)) (node (lf 5838675991) (lf 128107132035209) (lf 131407143362735) (lf 5838675991)) (node (lf 1026915284316102788) (lf 132505178579145) (lf 2089087) (lf 1026915284316102788)) (node (lf 62126769446953) (lf 6510338135) (lf 3162411) (lf 62126769446953)))) (node (node (node (lf 10000343173) (lf 1532083) (lf 1144037465621479630) (lf 3522881)) (node (lf 113811198713999) (lf 17248559265) (lf 1941613) (lf 3441009)) (node (lf 10404369013426366930962) (lf 7315628109) (lf 1007699) (lf 10404369013426366930962)) (node (lf 15637749925) (lf 14161584277) (lf 141304358904001) (lf 15637749925))) (node (node (lf 4764917767) (lf 1482921) (lf 1859683) (lf 3162443)) (node (lf 12013707411) (lf 1026932878649892996) (lf 132507057627309) (lf 3539325)) (node (lf 1288081172219478030) (lf 100949364644900102929432590) (lf 1126035161941164210) (lf 1288081172219478030)) (node (lf 11611185293) (lf 1108007568553853078) (lf 3350935) (lf 11611185293))) (node (node (lf 22541666164741) (lf 8389091381) (lf 128108474179749) (lf 3178845)) (node (lf 86321931657349) (lf 127007083520135) (lf 69826438094895) (lf 1638472)) (node (lf 29139809902597) (lf 62128917192781) (lf 17114816731) (lf 29139809902597)) (node (lf 16040452239) (lf 68725987057741) (lf 3326235) (lf 16040452239))) (node (node (lf 110512261111941) (lf 4362592303) (lf 9076843046387410583718) (lf 3506533)) (node (lf 10268893331) (lf 1044945627757707400) (lf 1974385) (lf 10268893331)) (node (lf 56628003282983) (lf 132505178579089) (lf 1720444884026638398) (lf 56628003282983)) (node (lf 91882494582086001678942224) (lf 69825364451415) (lf 3309867) (lf 91882494582086001678942224))))) (node (node (node (node (lf 1204357) (lf 132503030833321) (lf 8523604055) (lf 3391797)) (node (lf 7379454317793297612932) (lf 12953575611) (lf 128108608659625) (lf 3506535)) (node (lf 1253401) (lf 745551) (lf 13577312605488510795824) (lf 1253401)) (node (lf 15503532199) (lf 8855446076609906966728) (lf 140203773386943) (lf 15503532199))) (node (node (lf 11074183301) (lf 3557072917) (lf 1585320401457348688) (lf 3342661)) (node (lf 7674566190327676371080) (lf 55530236715013) (lf 68727060930605) (lf 3391859)) (node (lf 119859250946194) (lf 13758931085) (lf 1666398938913718322) (lf 119859250946194)) (node (lf 1532077) (lf 1605780) (lf 141303419248833) (lf 1532077))) (node (node (lf 13355786375) (lf 105565197238424) (lf 1876069) (lf 3342667)) (node (lf 1220629) (lf 47833655336967) (lf 1080994217999302828) (lf 3473791)) (node (lf 123705863938201) (lf 16040714439) (lf 2023655) (lf 123705863938201)) (node (lf 3288719399) (lf 8255152219) (lf 3293455) (lf 3288719399))) (node (node (lf 40134926016521) (lf 8389140525) (lf 1062975421309026468) (lf 3375457)) (node (lf 12147990677) (lf 1035941177416278150) (lf 132507192058063) (lf 138553498501216)) (node (lf 10773348927599370608644) (lf 101553901283135817486237712) (lf 8389501021) (lf 10773348927599370608644)) (node (lf 35737416622097) (lf 12839492372788972978204) (lf 3227943) (lf 35737416622097)))) (node (node (node (lf 1409359877) (lf 132503030800529) (lf 123710025162959) (lf 3277117)) (node (lf 95118293082253) (lf 140200686117039) (lf 132506789388489) (lf 3211631)) (node (lf 1261021641035644936) (lf 1794255) (lf 141303419347177) (lf 1261021641035644936)) (node (lf 1035923583082487942) (lf 5839151123) (lf 9445881521099197104318) (lf 1035923583082487942))) (node (node (lf 1105927) (lf 1466535) (lf 193520556802128) (lf 3342663)) (node (lf 7674638256168252833928) (lf 125907840344261) (lf 13429788193594314162220) (lf 3219847)) (node (lf 1946329101) (lf 5436465223) (lf 2023603) (lf 1946329101)) (node (lf 401453) (lf 1540278906820018198) (lf 3187075) (lf 401453))) (node (node (lf 13356032135) (lf 12550824091) (lf 1603336999258325028) (lf 3408215)) (node (lf 29139004497941) (lf 12027736546106405347334) (lf 69826572574823) (lf 1245208)) (node (lf 123708011454617) (lf 8781650092566125265038) (lf 8389615707) (lf 123708011454617)) (node (lf 4228243495) (lf 16846151899) (lf 3277077) (lf 4228243495))) (node (node (lf 92918464454791) (lf 8389042205) (lf 1612349146651181126) (lf 3490145)) (node (lf 1677910035) (lf 1477220814650114056) (lf 132507191861423) (lf 2064508)) (node (lf 125906229502117) (lf 132506252353743) (lf 17181942010) (lf 125906229502117)) (node (lf 35737416605713) (lf 6510338139) (lf 3457321) (lf 35737416605713)))) (node (node (node (lf 4630683653) (lf 3557187603) (lf 140202699579599) (lf 3440961)) (node (lf 1171471) (lf 1581121) (lf 1049465172316979368) (lf 3342703)) (node (lf 1269787) (lf 6241787981) (lf 9445818464107209818288) (lf 1269787)) (node (lf 1333088032240467976) (lf 14698602707) (lf 141304359002337) (lf 1333088032240467976))) (node (node (lf 4764803079) (lf 12819259543) (lf 1153045214564843680) (lf 3457353)) (node (lf 1812127763) (lf 15369609413) (lf 132507057823917) (lf 3441021)) (node (lf 87971467575436) (lf 7449731143) (lf 1859795) (lf 87971467575436)) (node (lf 11879686309) (lf 999917328870719638) (lf 3260675) (lf 11879686309))) (node (node (lf 22541666164743) (lf 4362559517) (lf 130307497681093) (lf 3539287)) (node (lf 10268876947) (lf 113812943986823) (lf 69826572574767) (lf 1474612)) (node (lf 1008911880453030032) (lf 62128917192783) (lf 17114833147) (lf 1008911880453030032)) (node (lf 12819243183) (lf 68725987057755) (lf 3473689) (lf 12819243183))) (node (node (lf 92918464454789) (lf 1564735) (lf 9076870068535266394310) (lf 3375461)) (node (lf 47830433718279) (lf 1044949476249747652) (lf 140203773255855) (lf 47830433718279)) (node (lf 1026919682362613892) (lf 114912724066449) (lf 1720444884832075870) (lf 1026919682362613892)) (node (lf 62125695639569) (lf 69825498701903) (lf 3195179) (lf 62125695639569)))) (node (node (node (lf 11074084997) (lf 1466515) (lf 1144037465621446862) (lf 3547567)) (node (lf 113811198697607) (lf 1153027620231053472) (lf 68727060930661) (lf 3457393)) (node (lf 102814874558611) (lf 14027432133) (lf 1007667) (lf 102814874558611)) (node (lf 8560081976655523119240) (lf 1720516) (lf 141304358772929) (lf 8560081976655523119240))) (node (node (lf 4765048839) (lf 1482905) (lf 6913040483) (lf 3195211)) (node (lf 14161191059) (lf 1630279) (lf 139104127590605) (lf 3359103)) (node (lf 1288081174635429910) (lf 14027448519) (lf 17114783975) (lf 1288081174635429910)) (node (lf 15906218149) (lf 9076798001593970114710) (lf 3547567) (lf 15906218149))) (node (node (lf 40133852209157) (lf 4362510381) (lf 130307497435301) (lf 3277149)) (node (lf 10537345173) (lf 127008023109831) (lf 13503521126143398363182) (lf 123159664394326)) (node (lf 55528894308389) (lf 62128917192777) (lf 17114816699) (lf 55528894308389)) (node (lf 8781505959783715618958) (lf 53332555702301) (lf 3359007) (lf 8781505959783715618958))) (node (node (lf 92919001391241) (lf 69823350956079) (lf 9076870068535266164902) (lf 3539301)) (node (lf 10268893319) (lf 1044949476249747592) (lf 62129856946225) (lf 10268893319)) (node (lf 56627600613383) (lf 132506252353737) (lf 141304358887647) (lf 56627600613383)) (node (lf 106114751783057) (lf 6376087639) (lf 3326251) (lf 106114751783057))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeaa379c2c50755 0x19aa37ac2cb07e2 0x10a437bc5d50d56 0x1bee2a6857a8df3) (w 0xa26144828f0355 0x10ea147c51d0af5 0x1ad433c46fd8b3e 0xec237fc69b0cf3)) (q (w 0x17062e885c10c9a 0x1c0e1fa87018222 0xed2382c3f50761 0x1932383c541082e) (w 0x1ad435947098d82 0x10a42b486690d67 0x1c3625583dd0e17 0x14be297853908f1))) (q (q (w 0xe8425980290579 0xe4c2ac856b073e 0xeb438485d08a73 0x194388c1110e1f) (w 0x1c5629283ac8e27 0x15aa38bc5330741 0x1b0435f47198aae 0xedc29683bc8e37)) (q (w 0x3a415983a2876f 0x1a6a38ec533077b 0x140c2b4871f8d66 0x1c1607a87048e43) (w 0x1c8e2ab85990add 0x15ba392c6af0c7d 0x1b0433347278aae 0x10b4395c6bf0e53)))) (q (q (q (w 0x1cbe2cb87268e5b 0x1bbc37885990db1 0x1a1435086528e63 0x1cd624884608e67) (w 0xeac326c7290c99 0x19be338866e8e53 0x1ce621687378c36 0x15da39dc2d90775)) (q (w 0x1cfe1d5873d8a3a 0x184a3a0c2ad073d 0xab41d347438d82 0x1d1e1bf843a8e8b) (w 0x1a623a4c49d0ae1 0x12cc2b9474b8d82 0x17f433286448e9b 0x2a3a7c1a30612))) (q (q (w 0xcec39f475181b6 0xb6c005433b8672 0x68c2de85fe8e7f 0x1d4e1c883a08bff) (w 0xa6a3aac55b0355 0x6dc0d5475784ee 0x1d6e35a86068eb3 0xe9a3aec4b90ae5)) (q (w 0x1d86156875f81b2 0x1afa3b1c2910355 0x1d9614d87438e86 0x1a023b3c49d0ae5) (w 0x1dae33b87698d82 0x68a3b6c5530af5 0x1d2c35f45fd8bfa 0xf523a5c5090d7f))))) (q (q (q (q (w 0x1ada3b7c39b0242 0x3a43a847718d56 0x1dce01383a68ea3 0x185a3bac3910771) (w 0x11923bbc5ed0d56 0xe541cf47798562 0xc24392868e8ef7 0x1df613f872589be)) (q (w 0x1b14328c6ab0ca1 0xa6a3c0c3ab0eff 0x1aac31a47838502 0xbc43c3c66b0f0b) (w 0x16223c5c42d0f13 0x1aa42d9478d8aae 0x13223c7c0030bf2 0x1e462308465037e))) (q (q (w 0x1a742f6c6ab0bd9 0x1e561f983aa8f27 0x113a3cbc4bf08c1 0x1cac2bd479982be) (w 0xa041fd842d0f37 0x16ee2de85ba8f3b 0x14f22dec21b0189 0x19c432a479f843a)) (q (w 0x1e860af81948cab 0x10ba394c7290851 0x12f418847a386be 0x1e9628c8513067e) (w 0x1c0a3d3c55f0355 0x19c431c470381ea 0x176a3d4c5f10c73 0x1eae08985db8b7e)))) (q (q (q (w 0xa3d6c3650859 0x44a2d9c5b50b66 0x18c08845b58df2 0x1ebe03482ee8df3) (w 0x17ca3d8c5ff0d2d 0x6140d545f38b7e 0x1ece1af82f0830b 0x16fc30547b580d2)) (q (w 0x1e3e3c781a28b7f 0xbb23dbc787085d 0x17e40d147b986be 0x1eee13b85928bf3) (w 0xc223dec51d0ad1 0x1a8434f46418c82 0x142c3dfc66d0d3f 0x1edc3d947c1885e))) (q (q (w 0x1ad42e947c386be 0x19e431946078c0e 0x1f1e0fa87a08f8b 0x175c31bc6a10c6d) (w 0x4ea3e5c1130f93 0x185c14d47cd811a 0x1a43e587b28f9f 0x44c37b842e8f67)) (q (w 0x1f4628f857a8f97 0x16b62d785ad0005 0x175c2d7c6a10bdd 0x1f5607683b08fa7) (w 0x185c2eac6ab0ba9 0x1f6614d810d0faf 0x4323edc21d04a5 0x155c2c547dd818e)))))) (q (q (q (q (q (w 0x1f8628f85768fbf 0x75426f827b0f61 0x8a23f1c5770af6 0xe823f2c1130c0e) (w 0xaec23247e7818e 0x1f5e3eb81108fd3 0x44a3f5c0690221 0x57c0cb47ed81a2)) (q (w 0x1fc602980ac8fdf 0x1fce1d8864d0859 0xe9a3e4c7c90221 0x31c1d247f58576) (w 0x1fe603487ee8fef 0x14f23fdc533073d 0x19ca3fec395043e 0x1b042f447ab8f56))) (q (q (w 0x1ffe1ca83a08bd3 0x14f2400c49f0ad1 0x1412128c251049e 0x79435fc5770d7e) (w 0xa841d3480389ae 0x201e24e8504900b 0x17bc35085d70221 0xe8a404c1990bdf)) (q (w 0xa042bd480b8722 0x148c226480d880e 0x19ec407c2290a47 0x1adc30f86ab0c16) (w 0x1f4c089460b8d7a 0x662408c0690332 0x101c1d8481380d2 0x14842374815858a)))) (q (q (q (w 0xd8c1784817875e 0x206e26785769033 0x15da40ec38105f1 0x1aac362474b8e96) (w 0x6940d38294903f 0x1c0028104834b 0x208627981aa800f 0xeea3b8c7710cf5)) (q (w 0x208e2a481010732 0x2a412c3910775 0xd1c27d48278202 0x136426d874e9053) (w 0x20b629084729057 0x1a72417c44308f1 0x1a0c28288318d56 0x1bfc282483388e2))) (q (q (w 0x20de28d846e906b 0x19ea41cc3730875 0x207c341467b8d56 0x1d2e2a6874a903f) (w 0x10e2342c6a10d09 0x10d241dc36f081e 0x17a4340483d8816 0x1a0615f84808bd3)) (q (w 0x20c431a483f899a 0x1d62418c50b0c6b 0x11c23e41d783ae 0x15a438f850a8eb3) (w 0x1204298858a8e3f 0xa8417948418a7e 0x21161b182f29087 0x1c7a2ddc5bb0005))))) (q (q (q (q (w 0x19c179471f8a9a 0xa4e1498762908f 0xbc23b1c7430af9 0x133c28488498c6a) (w 0x10fc238484b86c6 0x213e2678504909b 0x4ea30ec61f0c39 0x10fc23948518046)) (q (w 0x152c2b84473858a 0x20343bf83ac90a7 0x162a42ac54d080e 0x207c2be48578f4e) (w 0x1a0e355868290b3 0x1aae25a82af08c1 0x178242dc44308ed 0x153440645e18c3e))) (q (q (w 0x163427687a690bb 0xa043b244ed8b22 0x14c4233476590ba 0x164242fc56b10bb) (w 0x5d22c7c58f0a52 0x20522c8c023037a 0x100c19d481581ea 0x16e62dc80028677)) (q (w 0xa2d8c5b10005 0x17d40d140038b6e 0x17d62fb81a28b6f 0xc220d1c5fb0345) (w 0x18fc18445f78c7a 0x18f632183088bf7 0xc2231fc6450611 0x192419e43098c8e)))) (q (q (q (w 0x190e32c83cc867b 0x11021e6c65b0799 0x1a9c29344418cea 0x177e36085de8a4f) (w 0x190a19ec6c10679 0x1ad41e646438d82 0x149e35a8526879b 0x17622e4c6a10b91)) (q (w 0x187c2e545d98ce2 0x16de35685b68b97 0x11022fbc6ad0bed 0x1abc2d844418d5a) (w 0x17d635785f48b63 0x179a2fdc6af0bf5 0x1aa431145e78d52 0x188e354862a8c3f))) (q (q (w 0x68a001c6930005 0x1a4c31e41a38d26 0x171e33285c68c57 0x18b2312c6650c49) (w 0x1994330462d8cca 0x16e633285b88c7b 0x177231fc6650c7d 0xc3429c45dd8c22)) (q (w 0x18460af880e8a73 0x2a229c15f08a5 0xe841d383950566 0x98413186d28c8b) (w 0x3fc07e800a8c8f 0x19662a3847c8c93 0x14cc2b7465b830e 0xe8a332c3a10cc3))))))) (q (q (q (q (q (q (w 0xb1c2d946718542 0x19d61d683b1071e 0x101620283ff0c7d 0xdbe209836f0861) (w 0x14be272848b0a5d 0xd940cd87930a15 0x1b72349c1f700c6 0x1a8615f82d90f6a)) (q (w 0x1acc226851b0ad1 0xd7c17946a78cf2 0x1ab63db82f28d53 0x1d52357c1bf098d) (w 0x1ad62b9856f0376 0x1b060be817f0f1d 0x6aa369c5570b19 0x1db2104c20903fe))) (q (q (w 0xd74184475587da 0x1284281476d86ae 0x1ede06681128f27 0x10a2407c7490a15) (w 0xfa42c4486187de 0x176c3524863899a 0x219e038800a90cb 0x824366486980f2)) (q (w 0x18fc34584b090d7 0x21be395842890db 0xc42438c3ed0851 0x5641164873882a) (w 0x68c3074875818e 0x66a13ac2750347 0x17b42ea811310ea 0xe00185ce8c1f)))) (q (q (q (w 0xaf22e7c3d910e1 0x39c1d048718056 0x1c1e169870690eb 0xed405d80e90e7d) (w 0xc4420a83d50742 0x155c1c887070e82 0x1e0c36c48778a82 0xe8243cc61d0476)) (q (w 0xeec081800b01d2 0xe4422286a11046 0x40c00546a18a92 0xb4c43dc8230776) (w 0x14f42ac871d0622 0x1d0443c863b0d42 0x15241c8835f0dba 0x21e433946a18432))) (q (q (w 0x1bc435083fb085a 0x1a7440746a18dc2 0x1b74034835f0c1e 0x864350855710ee) (w 0x3242dc46a18dc2 0x10fc267846e8e3b 0x21de224850a901f 0x15ea43cc5990da5)) (q (w 0x3cc08842838506 0x1c6c2e8487d80ae 0x1b2c2f0813e90ff 0x220e11d86d89103) (w 0x1a86350888583ea 0xaf2443c49f0895 0x4ec1d28327004a 0xe4443a432781ce))))) (q (q (q (q (w 0x222e2a085929113 0x1b42446c3fb0de1 0x112a447c3e11112 0x2c21f80db0ce2) (w 0xef416c82db0dd6 0x150437846718722 0xe441f483b507f6 0x14c08448918dc2)) (q (w 0xab41d182f9018e 0xeec20a80ed0622 0x1bc42a08707076a 0x1f061af87c09127) (w 0x146c269817d1065 0x19c4448842a9067 0x1a6c35186790cde 0x219a448c6e10a16))) (q (q (w 0xab41d182f901b6 0xb641da84150622 0x1b342ff88330dd6 0xef41a883650eda) (w 0x22441c887070a82 0x1bc444486d104e2 0x15a42a7854d0496 0x209a125c49f0dc2)) (q (w 0x151443d42718206 0xd4444984cf0dd6 0x1a7c338850b0a0a 0x1adc35c85db0cf6) (w 0x1b741de824b0d7a 0x127c37083910f82 0x221435086ef0dd2 0x1a8437086ef111e)))) (q (q (q (w 0x7240e685788497 0x19c606381128393 0x192a350c2190459 0xed23e0c3670bee) (w 0x12ba16cc54505b2 0x16ec31344af8362 0x5c413c2a90c4f 0x219e2ca878c9067)) (q (w 0x1a82001c00301a9 0x71c42640d582b2 0xc64257487b839a 0x221621f844a8633) (w 0xd9a447c3530c81 0x1a32182c307060a 0x15ea1b3c4af0bfe 0x112a257c27b0aaa))) (q (q (w 0xa844054891863a 0x9e412481409127 0x21f643e85b30bf2 0x15da44ac06905e1) (w 0x225e1fb842d0666 0x44a44cc35305e1 0x1740cd489b80d2 0xe4439d489d82c2)) (q (w 0x44c3e9819a8e77 0x224e0638892913f 0x44c0cd80c701a9 0xe4407383a481ab) (w 0x228e13b857a9143 0x3562ed85f301a9 0x15e2452c69109bd 0x12ec38c48a78aaa)))))) (q (q (q (q (q (w 0x22ae2ca87269153 0x12b631f868b0959 0x17f2345c69709bd 0x11e234bc1e303d6) (w 0xbca456c4e90316 0x15ea3c3c42d0f0e 0x1b42457c6130e36 0x222437048b184d2)) (q (w 0x1ddc0cc48b39162 0x22cc36c47778536 0x152413883b89167 0xb6c08183ba916b) (w 0x36c1d048b78a92 0xef445b800b1173 0xab417c48bb8722 0x1054021831106ea))) (q (q (w 0x150438383b50776 0x163245ec2db0722 0x155c2ca88a90526 0x22fe1c883be9153) (w 0x22323c4c789085d 0x92c37683e91152 0x1b842a488b30dde 0x22a645586ee911b)) (q (w 0x1d3c32e825707cd 0x5ec0cb48c18bee 0x18ec0d285f30472 0x56401582ef02ea) (w 0x39c450822d0542 0xd4c46083d90da2 0xefc15f878b062e 0x22a410c85490322)))) (q (q (q (w 0x1b640f581e30dda 0x92413a41a58722 0xa042ef813f025a 0x4b607681110ba2) (w 0xa842ed86711015 0x9d621687870ce6 0x1074116830b10e1 0xf6436880e71142)) (q (w 0xc5c1a988c10782 0x86421181a504ea 0x1bc40f181eb025a 0x1b7403486ed1152) (w 0x1f3a096c2230db2 0x4b4034860f0502 0x22a437882190dba 0x262096c6d90dda))) (q (q (w 0x16c443e85c50672 0x1ab43c482a7007a 0x44408980b30bc2 0x1a421486730bb6) (w 0xce6257874e834b 0xa3c09c81170c85 0x1c6c11682810b22 0x4ac32141398aa6)) (q (w 0x44c38d8281051e 0x4ae2a980690bb6 0xce409581390da1 0x31c0d2835306b2) (w 0x44c0f981e303d6 0x199c2ed80d50e36 0x1bc409684290ce6 0x64410c888d1152))))) (q (q (q (q (w 0x1b6412586ed0dc2 0x1b7403486e91166 0x4ae38d857c81ab 0x15c2096c7630535) (w 0x22ec37041398ab6 0xa2427640d581aa 0x8ec06a41a58b3a 0x804144885681ab)) (q (w 0x1202125c59d0416 0x1dc422544af85be 0x183e25583150ad2 0xb62321c5af0335) (w 0x13342bb42d98722 0x1d8e27383108ce3 0x1dc61b583750621 0x18fa3e7c86f0df5))) (q (q (w 0x199a42bc3f707da 0xe441cf412b8256 0x21c6150878690df 0x10a243ec49f0a15) (w 0x8040d5488d87c2 0xafc1df42018416 0x22ee37b842c9167 0x230e06388c18226)) (q (w 0x10aa169c2d30621 0x36c1d1442b8f7e 0x231e1cc800a918b 0x1cae214872b0aed) (w 0x4ea464c54d0aed 0x12e438c48cb8122 0xfec140812c919b 0x164429d822c919f)))) (q (q (q (w 0x21ee43d829a8b23 0x234615184ab0895 0x1382469c3250579 0xfe421644e18d1e) (w 0x235620a83b48d1f 0x10b246bc2b102e9 0x6c04a48d986c2 0x1c8200dc0ab015a)) (q (w 0x1afa46dc4cf0a9a 0xba235fc4cf0a9a 0x16842b548dd868a 0x14fc272824a91bf) (w 0x212e162884a8497 0xeb23acc0450eb1 0x19341d648e18a3a 0x1f7a472c42911c7))) (q (q (w 0xd9428548e78b32 0x23ae039800a91d3 0xeec1dc834505cd 0x23be267857c91db) (w 0x10ba478c28107f6 0x2392479c5090f7e 0xacc46b48f58a3a 0x20b641686f291af)) (q (w 0x23de25b816f08c5 0x10b247cc3510159 0x110c23148fb87ea 0x23fe38483ac91fb) (w 0x23fa46bc8d7074d 0x10b43ce86670a3a 0x24060f0850491ff 0x16ea3cdc79b0851)))))))) (q (q (q (q (q (q (q (w 0x19d4481c0f101ee 0xcf2482c6410612 0x1c2426a82c10676 0x1ccc237433b8e36) (w 0x221a399c3b1067b 0xac41cf4887887e 0x212e032884a920f 0x205a484c0651089)) (q (w 0xbc240bc7090ed2 0x40c412490b8c62 0x243e21f844c921b 0xf5c1f5838d11c9) (w 0xe7c01483a09223 0x2456067810c9227 0xe9a48bc37f0861 0x10da48cc0e50566))) (q (q (w 0x13942c44385870a 0x104c2c744378a7e 0xeea48dc4eb0b13 0x6fc0b9491d8a8a) (w 0x248615883a6923f 0xeea1d1c2b10745 0x66a491c3b9068a 0x7cc14d49258bd6)) (q (w 0x24a631b82ee924f 0xee2495c3910769 0x140a1dac3b5009a 0xaf2496c44b0dfe) (w 0x1d02497c4b30972 0x37c1d049318722 0xc0249ac3911267 0x674116493786d6)))) (q (q (q (w 0x24e60718920833b 0x132249dc4110861 0xe541d1493d8382 0x25062d2856e927f) (w 0x250e1a083430b1d 0x25161cf85330ad5 0xed218fc31f0642 0x7d42844947872e)) (q (w 0x252e396857c9293 0x125a4a6c091015d 0xfd421444978322 0x2546158886e929f) (w 0xee24a9c2770471 0x247c2304955872e 0x24fa48fc53708ca 0x1d5c11c495781ae))) (q (q (w 0x256e2d0874c92b3 0x15aa4aec5490471 0x257e2ab84b30b2a 0x60a4b0c30d0839) (w 0x6f40b949638bce 0xe6c09080c4837b 0xe6e03c82f88243 0xedc1dc82e3118d)) (q (w 0x14fc23b48c78a8a 0x1cee2a2873a92cb 0x5ca3cfc5470f3d 0x110c32d49678056) (w 0x25ae2d1857292d3 0x16f209cc1390355 0xc424b6c39501b6 0x23524b7c36906e6))))) (q (q (q (q (w 0x119a1cbc541072e 0x121c4b444c38986 0x7741a684f891ab 0x25c619782ce92d3) (w 0x1c0a4b9c49f0899 0x25de0348975858a 0x20ba4bcc71b051d 0x1cf41d6482f8316)) (q (w 0x25ee03181128e7b 0x1f7a4bec3910745 0x11c23efc4e50a7e 0xfcc2bb485990b2) (w 0xd843c5497f8a9a 0x260e07683be9303 0x196c23c834705c9 0x261e1c583a0930b))) (q (q (w 0x262619481c1098d 0x15c44c5c5330749 0x263e1a0843a931b 0x1e524c8c31707cd) (w 0x264e44b832f0a3a 0x239a417c547105d 0x1cf2473c543051a 0x131a41fc3b1107e)) (q (w 0x12ec2b949958376 0x266640f881a932f 0xc6249ec3291279 0x16543ef43198a02) (w 0x1d762d1875c8fbf 0x24321b7c59b06dd 0xc5c307490d8a92 0xcee201833a8c1f)))) (q (q (q (w 0x22a47fc3f311fd 0x107a044c089000a 0x11fa045c41b061e 0x22e220dc47b0a56) (w 0xd5419d441f872a 0x1b5404186cc8677 0x1b5403a800a88f7 0x14ae21f879888ff)) (q (w 0x199238ec0cd0e39 0x262409d479981ce 0xaa24cdc5731173 0x8a24cec6410c3e) (w 0x15c0cb499f82ca 0x166c1c249a182fe 0x268e1928572870b 0xeba4d2c3810875))) (q (q (w 0x269e162838f01e2 0x10fc237c2c508dd 0x155c2a1853c9353 0x44405988329357) (w 0x3c41d649ad8226 0xdfc0a6843a935f 0xb141d749b18b4e 0x26d63a883a09367)) (q (w 0x1b8a4dbc1d109c5 0x1b42371c3fb07ea 0x19341d849b987c2 0x236e24f88da8c9b) (w 0x208629f88210901 0x14224c7c98f0869 0x18424ddc1c703a2 0x1cb440d49bd8cf2)))))) (q (q (q (q (q (w 0x10c02383b6937f 0xe6e159839a876f 0x27062a983fd0aed 0xffe07a83ff0759) (w 0xe924e1c62f059d 0x3d408849c58a6e 0x10b418b8428938f 0x272e1a9874e9393)) (q (w 0x197a4e6c9c90611 0x197e4c8862b8c56 0xe609f80390281 0x2ce05980b5027d) (w 0xb1c26f85b30d21 0x137e3798795066e 0x7be3e081ef0e9d 0x1a4621f84cf10b1))) (q (q (w 0x1ae03585ad0b85 0x6062fc85e70301 0xc222e1c35f0a11 0x52414f47958b76) (w 0x273e0af822890b3 0xf924e8c1c10275 0x19021f2c5f70cba 0x164a4e9c3f107d6)) (q (w 0xc8421949d58526 0x27660bd868093af 0x276e20380f50759 0x66a4eec48308f1) (w 0x13c23b49df82be 0x188c16749e188f2 0x14fc2c546238c82 0x210e034884293c7)))) (q (q (q (w 0x1f524e1c5bb1385 0x151c2408239057e 0x279624f85048fab 0x259e231896708c1) (w 0x2a4f3c38f0a4d 0x244a014c0290176 0x97c2ff49e98722 0xa3c37949eb84aa)) (q (w 0x1dda4f6c7090e36 0x99c3a7477780d2 0x20b6162882c93df 0x66a4f8c0f50e01) (w 0x1b040ca49f380d2 0x1c243b4882c832b 0x20b6269874e8d83 0x17a63d085e91099))) (q (q (w 0x199c28d876908dd 0x133c1af842d137e 0x64c23849f587e6 0x64e33c8683121e) (w 0x1a0c379852108dd 0xfcc4bf86c50ca2 0x27de1fd89be92ff 0xd7c4fcc3f3084d)) (q (w 0x112c3e282ec93f7 0x128c250874e8897 0x1e063c0881a8f8b 0x1b14290868308dd) (w 0xb14267881b0f02 0x1e063d587a288df 0x1eae21f815f12e5 0x15da4b9c0cb0f29))))) (q (q (q (q (w 0xaa24fec3f709b2 0x6bc3c749ff81a2 0xe341fe83aa835f 0x7ac0cd478f858a) (w 0xc6c217415b82b6 0x10ba0f5c35905e6 0x22461ac82a31122 0x17c02c85b10c05)) (q (w 0x1a4179460383fa 0xe061c084329403 0x1db2501c7150451 0x2816214842d07ae) (w 0x17e2503c25d0e9d 0x153440d4a0989ae 0x28362cf858e9417 0x283e13f827b0bf9))) (q (q (w 0x11c23fac0e50fe9 0x17340694a118a36 0x75423840d38b5a 0x71c0c141cf839e) (w 0x66a2e6c1970336 0xfc0cb4a1380c6 0x68e0d18272942b 0x11f250bc9630bf1)) (q (w 0x540cd4a19831a 0x17942e64015801e 0xa0e2aa82829437 0x7940cc81d10a0d) (w 0x139422189648a0f 0x150c11c45558906 0x7b40f285f892cb 0x9e413e85f8943b)))) (q (q (q (w 0x287e01b8a1484f3 0xebc01d8033032d 0x8c0de43af943e 0xa3443c41bd88ce) (w 0x13944f148798a86 0x110c27289dc943f 0xa342c649dd8a7e 0x120c2304a218a86)) (q (w 0x289626081729447 0x59a511c4431445 0x7d428541b38366 0xca44e884c6944f) (w 0x17f24e8c13b0ae2 0x2452514c25504be 0xc8417d4a2b81ea 0xf362a783cc945b))) (q (q (w 0x122c27282070a25 0xa2c14381aa840f 0x28be26b85048517 0xb2518c31705d9) (w 0x1efc284402d927a 0x215607a8854927b 0xdc61b8837b0621 0xcee19d82c11215)) (q (w 0x6aa41bc4cf106d 0x724517490b8982 0x6b60d68504945f 0xfc41ab82cb0fe5) (w 0x28d61fa88e49467 0xcce28583330a09 0x28de20684130621 0x203a51cc2d70621))))))) (q (q (q (q (q (q (w 0xb2c3994a3b858a 0xad423447338806 0xad4016849102da 0x181c086402d82da) (w 0x1bcc28d833c947b 0x10ba19ec46f058a 0x16cc13c4a3f86ca 0x290e1bc843a9483)) (q (w 0x1e5616682cb0f29 0x11e231ac6350a05 0x1b92522c4cd087a 0x1b6439885a507e6) (w 0x79c0964a478aca 0x23a60fc88e89493 0x1bc2477c28111dd 0x292e1f4840710f2))) (q (q (w 0x43219ec4cf0679 0x1efc2164a4d81ea 0x19541d54a4f8a06 0x2116033884494a3) (w 0x155c2c583490da5 0x170e34f85c28da7 0x294e3d686f712f5 0x43a3b3c7670c21)) (q (w 0x139c28c4a558c0e 0x156c18887710402 0x1184157856d0ab2 0x15b624284430966) (w 0x28962308a2508c9 0xad615a817108c9 0x81a52bc4f308f1 0x61452b42078976)))) (q (q (q (w 0x1e5a0c2c53f0356 0x12ec0d54797855e 0x156c456857314af 0x1b7252cc56f0a62) (w 0x6dc2314a5b8912 0x15642b841b792ce 0x23f624188fc92cf 0x28a241ac835121d)) (q (w 0x193c1d74a5d8b72 0x156c48543af8bd6 0x297e02b81109217 0x15ca530c0691181) (w 0x2982485c56f1216 0x12745134a6186be 0x1bfe37f8a2694c7 0x23ea532c1e91451))) (q (q (w 0x1aa239bc7830e6e 0x5600780150f52 0x1ea613e896304f1 0xcaa268c4d11059) (w 0x12fc15783770122 0x97c01a87a8905b 0x17cc14d87c70336 0x258e0af81f50c3a)) (q (w 0x22b23e6c0dd0f99 0x6c41b348ad8a8e 0xd9e1c683fe8363 0xb21ffc54313a9) (w 0xd5419d402d80fa 0x275607a8a348677 0x15bc2b9855b14ad 0x295e16b82fa946b))))) (q (q (q (q (w 0x8e2533c5590add 0xbfa294c5290a6a 0x226c36a4a6980e6 0x25660bd89589137) (w 0x8a2271c7b109c5 0x274c39447b182ba 0x16cc2dd862f12e2 0x25c626b812c8c5f)) (q (w 0x16543ef82070525 0x1f7e298856e840f 0x1c3a535c62d059d 0x2962536ca4d01ea) (w 0x12262448a598a8e 0xa3c2bb88970ef9 0x147433986cb1392 0x1df60af87e48aef))) (q (q (w 0x1d9a3f2c5a10dc9 0x29323b3c75b0cf2 0x91a44bc7670ba6 0x1c3c0864a6f852e) (w 0x3c451e82288e1f 0x25c42fe4a3d842e 0x3c43874971941e 0x97c4b8470f871e)) (q (w 0x1704086497184aa 0x25c653289708b83 0x29324dec75b1379 0x29c647d86730bb6) (w 0x235a01ac0350305 0x118451281bf004e 0xc420c1c2b10ef2 0x156c3cf88d78726)))) (q (q (q (w 0x20bc23b81ab05aa 0x1de40df87970a8e 0x121422182b108c2 0x110c242818294e7) (w 0x24f649e842c8307 0x16fc38d87e10451 0x1ffa53ac6730cce 0x1d9c2e947ff81b2)) (q (w 0x6c253bc0690226 0x1fbc0f58215038e 0x16bc31b86730452 0x175c2ed875b137a) (w 0x1a4089889f0ba6 0xa3436941b182be 0x29e637b810c8da7 0x296c52c4a7b885a))) (q (q (w 0x6c637685650362 0x144c29c82b70ec5 0x120c2598461036e 0x1ba20dbc4430ada) (w 0x1b5c37681b70362 0x280a0d8c6d50d9e 0x174c2e8875b0e12 0x57c07a810d0a27)) (q (w 0x20a22b6c3f50dd2 0xd4417d80a703ba 0x7c0118a75085a 0x1de451284cd02b2) (w 0x1b5c24282b114e6 0x15ba011c6f10886 0x1de451280271316 0x298436e84850562)))))) (q (q (q (q (q (w 0x1b5436b856d0886 0x6c60d883f50d9e 0x135c2f280350f41 0x16c42f989bd09fe) (w 0x174339866914ea 0x57c460842d00ae 0x128c1418272806b 0x193c32a89bd0d92)) (q (w 0xe3431783ab07b2 0x16ec4e1860d0eda 0x159402b805d0b5a 0xd5c1ae870f14c2) (w 0x174c28089bc83bb 0xd40ee8113113e 0xd638786e902be 0x1b7401a829d0045))) (q (q (w 0x166436b846b14c2 0x15943988a530d9a 0x168c37686d5148e 0x1b3c53786d90362) (w 0x289401388508047 0x110c24282b10ef2 0xaec3b987e8804f 0x6c62d28488806b)) (q (w 0x1b743b385d31135 0x1b5c4ad86e90362 0x1ba20d8c5a50daa 0x7fc35a41dd8ece) (w 0x127442f4273853e 0x227c28582a102b2 0x1a40fb8363108a 0xa3c13b82728913)))) (q (q (q (w 0x54420380f5075a 0x1c8c37884890d9a 0x18dc2e8871b0e12 0x174c0ee85d70d3e) (w 0x1b7437286d90b4a 0x29342e981dd0306 0x1b5436b81b10dda 0x8c36c86e50b4a)) (q (w 0x1db2011ca6f0d9e 0x264c21641838b76 0x7760c581aa8363 0x283c244ca650535) (w 0x13fe0ae85cc89af 0x140604680e50275 0x15b622184850ef1 0x119a306c3410159))) (q (q (w 0x2382317c4bf056e 0x20fa35ac80d080e 0x4342e887090e36 0xfd42ab80f50de2) (w 0x61c2a387df0ade 0x1dce1e4876c8ec7 0xeb427e838d0aed 0x1b6437885a907e6)) (q (w 0x67c1568994907f 0x564041848d05f6 0x8a436686dd11aa 0xd441b2835f057e) (w 0xfd447d87050e2a 0x155c10385710dda 0x176c3848673107e 0x1d8c07a810d0ba2))))) (q (q (q (q (w 0x20e011818708d6 0x20c30485d91499 0x15da041c6d70dca 0xeb4216838d06be) (w 0xc42103c67307e6 0x15de29985590e82 0x1d8e0c385471309 0x1cbc2a5880d0de1)) (q (w 0x29342e8871b0ade 0x21461ad8502908b 0x1742422c8450db1 0x101c5268a6d12f2) (w 0x165c378885f8502 0x90404186d9108a 0x5b43f440238046 0x9942fe40838886))) (q (q (w 0x1284428484584ae 0x17f2428c9c10612 0x237a44dc25b04d6 0x1d0625c87410a66) (w 0x135e26b81a11451 0x241a011c0230d9d 0x2a46ac5a50cc2 0x13d424048df81b2)) (q (w 0x152c33887d491c3 0x1c6c45185310a6a 0x1992338c54b0e12 0x66a451c023018e) (w 0xadc188497983e6 0x264e0c58a34930b 0x1cf433a83371149 0x14dc32d48a58762)))) (q (q (q (w 0x123432283a105ba 0x1641638700932b 0x1c2438d86b49407 0x16e426b86130d6b) (w 0x1b7420380f51406 0x31c36c86ed132a 0x91c01180cb01a2 0x15c23f2c8a30fca)) (q (w 0x14cc29b84790a1a 0x122c2a381870742 0x15d421185a9018e 0x1d5413f84de8a1b) (w 0xd4c482838d1382 0xe2c07a871089bf 0x1c4636e83a100d2 0xcdc08880571385))) (q (q (w 0x20fc1d8873d0bb6 0x108c2ba87090e36 0xc144c8483f87e6 0x15c2d6864b0cba) (w 0x44437c8429085a 0x159441f85d10cce 0x108c2d484fd07e6 0x1c4417580f50aea)) (q (w 0x33c063846b0daa 0x14341f980cb01a2 0x137e1f984de860b 0x8c45183050fc9) (w 0x14362d88a1a860b 0x192e38489870759 0x172e05285cb0ce5 0x197603488050d51))))))))) (q (q (q (q (q (q (q (q (w 0x13d40ff809d03bd 0x259c09c83110316 0x197436e80271172 0x4ec048808f0516) (w 0x18c437c86cd0292 0x1b5407a864b0ba2 0x291c37286ed0482 0x228c2d285a30da2)) (q (w 0x31c0678305052e 0x3dc52f40278046 0x7fe07b8a0283bf 0x1cf41d681d5051d) (w 0x9c36b4305914a 0x13d6113819a804f 0x192e08885d70b5e 0x19bc0f584df0859))) (q (q (w 0xc1226fc3f30c72 0x1eba182c7090e36 0x1744088465d8542 0x1cbc3784711860a) (w 0x20fe01386e50fcb 0x1bc2451c5970cc9 0x75440348a5804e 0xfd447188fa900f)) (q (w 0xe2c376835f01ea 0x8c41f80c70742 0x1604003896491c7 0x196c23c82dd0016) (w 0xe8429d8537072a 0x1c9c29f8187091a 0x28a402b85b8800f 0x176c14d811104fa)))) (q (q (q (w 0x15c325448d8c3a 0x1c1447d83571386 0x3d424686570ce6 0xea400386d503ea) (w 0x32c06880c708d6 0x1b6447186dd0dda 0x20fc45280230e46 0x8e45586f0800f)) (q (w 0x13d2003c007004e 0x22ec08840278be6 0x13d600386d6891b 0x16061f484cd149d) (w 0xaf40128021014d 0x196e1c683ac8c97 0x12a4504483f87fa 0x28741ad850b0a12))) (q (q (w 0x3ec33a44a98c82 0x173c44748a58b66 0x1b3a447c9c9085a 0x5c00a44f589ea) (w 0x7d41af8736802b 0x238e13086d08e6f 0x10ca4c3c4f501be 0x12041a889850692)) (q (w 0x1d6402382f30936 0x3fc0c6811500a6 0xe9c15082eb0a8e 0x96012813a8eb3) (w 0xd8c26686a31291 0x1d6436684810c72 0x4540c6806d008e 0x151c324800b0daa))))) (q (q (q (q (w 0x51c01282450a6e 0xe841ca83930da2 0x1b9413086ed074e 0x142012c98709ea) (w 0x1204188834d869a 0xab403980ff031a 0xe4c36e864505ba 0x151c1d083a70a6e)) (q (w 0x9627a8025130e 0x1ce170834d0901 0x9407fc2430db1 0xc42012c6d709ea) (w 0x10ec4c7853906f2 0x1b621a6c5a10e8e 0xd340a3814f11c6 0x1a2a012c4f5004a))) (q (q (w 0x9437245398bfe 0xaf41cf40258dae 0x1d1e1c983a08d17 0xe7a369c5430da5) (w 0x1dc41a747598726 0x234c277809f05ae 0xe7c48983110016 0x15bc3a685330ab2)) (q (w 0x1d744b587ff146a 0x28ac0af8512813f 0x6dc07a80cf0dd2 0x90c36a82230d9e) (w 0x22c04f86d10482 0x1bc41f984230752 0x4960928252813f 0x6de36680650db9)))) (q (q (q (w 0x1c02129c3930a79 0x12fc1884513858a 0x245430389ce8ee3 0x1c2438a4607819e) (w 0x3d42e88607122b 0x24542e846079456 0x1f263e482f0922b 0x14a24c3c2a108a5)) (q (w 0x103421b499181da 0x265603489c6886f 0x26c0544a038dba 0x584153844e8137) (w 0x1a2e489868a9413 0x3aa1b4c3690861 0xdcc2184a1b8172 0x2896299868a86e7))) (q (q (w 0x291e2b9856f0972 0x14cc34589a3073d 0x234c3fd49a38ade 0x1fee07485730ade) (w 0x234e2b7831f1449 0x1dc64c287711289 0x24960fb80631249 0x1a5a4a2c40713e1)) (q (w 0xf7c2174a258c7e 0xa6a52cc35914a7 0x19c4bc4a5f83c6 0x31c4c5497982b2) (w 0x297a3b3c7670ad6 0x80c0d5498b84fe 0x11bc28e833c94bf 0x11be1ae8a52867b)))))) (q (q (q (q (q (w 0x19d633a80f91149 0xc9e19385910275 0x240a2c8c62b07cd 0x1743db48a580ba) (w 0x294e02e87ec8f6f 0x6c638d87090361 0xe9a532c833139d 0x110c24c4a6d81be)) (q (w 0x12740ac846708d2 0x211c285819b0542 0x11a617581f700ce 0x10b421483d90ed9) (w 0x211e26789c08933 0xc02142c2850af9 0x21615880850922 0x11cc2fd81d109c1))) (q (q (w 0x32c2dd44739352 0xac417d44e181a2 0x7a40c045fb8922 0x29be24887789353) (w 0x1bca3d7c2c50f5d 0x1c2440684070a3a 0xb1432e46f38e36 0x1c7638e88448cbb)) (q (w 0x29ce180804705ed 0xec253ac0cb0e1d 0x26ba53ec0f7059a 0x52c1c049af871e) (w 0x284e0fb8a128703 0x8b2143c2870fb5 0x1b62357c5710d5e 0x9dc4c847db8b46)))) (q (q (q (w 0x27b42b783b102f6 0xb1433b87090d82 0x1b0c40646c187ea 0x12742b587670a96) (w 0x1b04227890f0542 0x57c21f87270de2 0x243a2b5c6d50dd6 0x1bb41af87490dfe)) (q (w 0x57c36e85570b2a 0x1b5c37486d50dd6 0x19de37986768d83 0x263237fc5330ae1) (w 0x127413086d101be 0x19dc227890f0542 0x57c2b586c10de2 0x1b5437586d7087e))) (q (q (w 0x3fc37286dd0dd2 0x19de4bb86ce8ad7 0x1bac37286d50ad6 0x16dc300456b8dba) (w 0x29720fec1fd0c03 0x1a44a246c1838a 0x26362d08a468ecf 0x14cc345830b0841)) (q (w 0x234c533856f0862 0x234e4c6856a8d17 0x1bc44c6c4070679 0x15ac46986ed0e5e) (w 0x19da2b5c6dd0dd6 0x15ac37286d5047e 0x234e1a983388cef 0x19de36e86770dd5))))) (q (q (q (q (w 0x15ae2b587fb0cc9 0x18fc50788530af1 0xd6c1aa849d0946 0x1b1c4a485051382) (w 0x28ec3b486850d32 0x1bb437881f5099e 0x1ba436a86eb0db2 0x16942d085970dba)) (q (w 0x27a2b5c6770ad6 0x15ba04fc6d70e4e 0xe922bcc6670ce2 0x15bc04e85330c96) (w 0x51428b84b90622 0x197c36683c10406 0x10a41a8835306c2 0x13a42bc842d1392))) (q (q (w 0x1b4406f8993146a 0x1b5c1f9856504c2 0x1c9c37886dd09ea 0x27e2b5809f0db2) (w 0x3d442f80cd0e21 0x176c38482068af3 0x15e2103c1110ba2 0xfcc11f86cf00d2)) (q (w 0x8ec36c88ab0de2 0x1b4427e86d508d6 0x1b742b5809f0f32 0x15e639b86ec813f) (w 0x133430e875713c5 0xfd447d893d0ce6 0x15e4378464b8aae 0x1bb41af81f50c96)))) (q (q (q (w 0x192e12184f48af3 0x192c36a85791105 0x27c36a85790db2 0x27e36e86e50ad6) (w 0x19b434f8749144d 0xd7c47d86f10aae 0x1b5437285650e62 0x15d411d85a88af3)) (q (w 0x16a22bcc6ed0af2 0x192e27a85750486 0x1cc447d89630ce5 0xd7c2bc86d70c96) (w 0x15ac23585650dda 0x1b7436a86e90dca 0x28240694579813e 0x146c2df8679139e))) (q (q (w 0x19a407d80f90a3e 0x23ec47f879d0ce6 0x634036807281a7 0xe541c9800b0622) (w 0x24415e83a5138a 0x514280813b0c92 0x1b7406983610d9a 0x4a42a381070dd2)) (q (w 0x154c19c406d81be 0x1b427a40d38fc6 0x1b542b588e30446 0x1a407a820680db) (w 0x1e1a07cc1450d9e 0x1b341b08067100a 0x11ac073832701f2 0xfcc36e86d50ad6))))))) (q (q (q (q (q (q (w 0x1c6c4c580d280cf 0xa8c16080d38c3a 0x1e1c3c586730cce 0x199a07cc3f3085a) (w 0x2112069c67301a6 0x78c46940fb9316 0x56c52c842d0b9e 0x1c6c2f6866f0336)) (q (w 0xc9e30986170c36 0x34c2e7863f01f5 0xfcc07c835306b2 0x58426f40d384ca) (w 0x186c19387090e36 0x34c03483f30c26 0x1b3c034820701e2 0x11ac03386d1047e))) (q (q (w 0x1b5437486dd0ad6 0x1bc403686d70de2 0x15e427e85950fb6 0x66a033c6e5013e) (w 0x7d43548a270892 0x1a7c31b85af06be 0xea4393868a80db 0x1ad42e8409f80ce)) (q (w 0x1b3c36c80ed0222 0x186c4ac881281a7 0x7d42eb85d90b5e 0x8642a380d31406) (w 0x1b6436e86cf00d2 0x1bc436a85a10dda 0x19c04f85a50b2e 0x9411f856b09ea)))) (q (q (q (w 0x19e2b580670846 0x22b423b87a50355 0x278c298855d0abe 0xa342ce84e50496) (w 0x34e2088774813f 0x8e207cc4e710b5 0x169453340fb809e 0x81e2068a2082c3)) (q (w 0xa7c36681e11095 0x1b74376828b04e6 0x130436786eb0de2 0x14cc483857312b6) (w 0x169411d84f50aae 0x263c2bb42739282 0x9cc11d84f50ad6 0x9ce2d282411282))) (q (q (w 0x235436e80650a25 0x1b3c11d84f50dd6 0x90444b86d4864f 0x1b442d286d7019e) (w 0x292c19386e9029a 0x54436686cf01ea 0x2a139c23b04e6 0x24c445b82d31046)) (q (w 0x16941c889e91346 0x66a193c6e102c2 0x57c03487ef038e 0xc9e13983268893) (w 0x27a445a840f0ee1 0x16940b086e10722 0x49a0b0c273064e 0x120205dc1370176))))) (q (q (q (q (w 0x582093c44303ba 0x15fc1ea41378486 0x13240c2824f0e4e 0xadc22f819f0376) (w 0x157429e852f008e 0x62423c89850726 0x58622184870a7e 0x118c0b4821d0309)) (q (w 0x157429e848702c2 0x26141c9853f0886 0x30420a88c682c3 0x14f40b0800b05ca) (w 0x110c4c283930aba 0xac429f84870106 0x444007810c8107 0x15c42ab85a88183))) (q (q (w 0x64c36241618ae6 0x282c26786bf0d86 0x27720c2c49f087e 0xe7a027c555009e) (w 0xf5c1844189930a 0x79c0f487c08327 0x87c08080c483bb 0xd8c23441e78732)) (q (w 0x93e1ae8792843b 0x1c2440b88630761 0x26cc1e5847284e7 0x19e4384876911a2) (w 0x1f242e985d10662 0xb1421f87010222 0x41605c8104864f 0xcc6162835f0fe5)))) (q (q (q (w 0x28c21e5c4b311f9 0xb9c1df445f8636 0x163c29984eb08d3 0xb9a239c5410b1a) (w 0x18040fd44c9867e 0x19e4291899e83f7 0x227a0b2c1650eb6 0x45c09a44df83ea)) (q (w 0x144e10c89aa822f 0xb7c29e83d30621 0x5c4350451b8886 0x25b41ca82508a3f) (w 0x175c0fa86428a47 0x1b7450186ed00d2 0x94a297c4850906 0x251437882538aba))) (q (q (w 0xafc37086dd00d2 0x118c192856d0622 0x1b54123821908ca 0x1192192c1070886) (w 0x7843b286f10106 0x61c02382e1033e 0x110c27a86ef0ec6 0x8f437086d9020e)) (q (w 0x24a42eb40838ada 0x1b7450182a100d2 0x1b5419282d508ca 0xafc37084430106) (w 0x26dc0d985048107 0xbbc2f186950032 0x18dc34f84051026 0x1c044a283550b5e)))))) (q (q (q (q (q (w 0x1f242eb81f506b6 0x1bb4297822300d2 0x1b5412386dd1406 0x20c24384850906) (w 0x41c23584470db2 0x20e15f86e101ea 0xbea0d9c59714cd 0x6fc1908173003e)) (q (w 0x16c200fc79108c2 0x73c43d42e18196 0xd1c28a41cf887e 0x10162f7819a864b) (w 0xd642b5c3dd085d 0x15e6034848c8aef 0x11822bfc2df01f1 0xfd419845b1896a))) (q (q (w 0xfc41a987f28663 0x1a42f787ee8c03 0x190e22186588bdf 0x10a2325c3951189) (w 0xc5415546658dc6 0x19de20589548ce3 0x1f1206ec0dd0229 0x2134453850502fa)) (q (w 0x10243b4871b0d3e 0x4b430986190802 0x10060fa82810536 0x22ea204c00501d5) (w 0x10e2342c6f906ca 0x7b428544399286 0x14f41e985628d17 0x88406243d384a2)))) (q (q (q (w 0xee41e7853c818b 0x15fa05ec0b9017a 0x12d451142218a8a 0x29e421743cf930a) (w 0xe5c4a382e68aff 0x1a560b68a6e85cf 0x13e2aa804f05c9 0x15f61fd82810af9)) (q (w 0x23aa350c3fb0859 0xc2c4b046e380f6 0x1c9e2a088668e23 0x1c9a39bc21110b1) (w 0x882393c4eb082e 0x165446642218906 0xbcc01b82d08eaf 0x15040d2403785da))) (q (q (w 0xb46171891c834b 0x1d7a176c5a31469 0xfbc3a7475f8562 0x1dc61fd84288ec7) (w 0xf52204c0090811 0x202a014c39f0052 0x9f44f743d58576 0x1a3a3c9c2590536)) (q (w 0x76c27d47a586a6 0xacc138873a8f8b 0x23bc40f880e8fc7 0xb8606882e08ff7) (w 0xcaa0d8c3f30361 0x3cc52041bd837a 0x3cc2d9432b81de 0x52c4d2480581de))))) (q (q (q (q (w 0x151c16e8a18903f 0x8d611a85bc9097 0x20bc0edc1db0471 0xb922dec5470316) (w 0x20a408083110d56 0x196423c8239068e 0x1e9c12685610012 0x110c10c83950a7a)) (q (w 0x69e0d381a90a8e 0x9440d380db0469 0x69e2218547072a 0x5bc11ac0db0459) (w 0x69c10c818b0356 0x118c25b87c484a3 0x14f40d5822b0b0a 0x2e405f85bd0472))) (q (q (w 0x19641a381a70432 0x151c221825108f2 0x118e0b7822c84a3 0x6ac2de80c31369) (w 0x240d3825108c6 0x16c418840c38432 0x93429e8393130a 0x11d4172804d0472)) (q (w 0x22b447b81ab0432 0x69e27385470886 0x9360c681710015 0x934128c7e90015) (w 0x69c23e824d831a 0x69e2a384430186 0x946005817104a1 0x30c221824d08f1)))) (q (q (q (w 0xe74232424d8a8e 0xa4c29e816f08c6 0x16f411c88290b0a 0x9440c68659009a) (w 0x151c06182190886 0xad400542e5849a 0x93417281a71096 0x9420d3c0c30886)) (q (w 0x2862061c4430186 0x30c126c54705c6 0x1b62061c443034e 0x1b8436786d50a5e) (w 0x20c36741a7890e 0x69e0ac81a68107 0x20c061823f0476 0x20e2a3823f0476))) (q (q (w 0x25b428d82b70749 0x1d441ea800b0202 0x151c04182e30722 0xb9641180838432) (w 0x25741a485830f89 0x40c0c683bf0902 0x3a41ea439d8a8e 0x11d4172800a88eb)) (q (w 0x151c1c8853d073a 0x30c24182190886 0x62c0ed42e58106 0x8642a381ab024e) (w 0x86429184630106 0x49e221854701b6 0x69e10c81a70459 0x30c09380fd05ca)))))))) (q (q (q (q (q (q (q (w 0x30a07ec0db0476 0x130a093c2e5034e 0x8fc09341a782de 0xa4c09241278476) (w 0x8640d484fb0abe 0x1bc442a86ee824b 0xe2c37086cf0db2 0x8ac31785630a7a)) (q (w 0x120409288210476 0x38c073800b031a 0x8642a3812701d2 0xb9404180c30906) (w 0x69c186830b01fa 0x4b2071c443056e 0x7d4092c281080e 0x1b8436a86ed0de2))) (q (q (w 0x120426684870906 0x30c17280830886 0x8ec36c8547031a 0x13c412983108187) (w 0x20c0c684810186 0x151c221821901c6 0x2c074851e8107 0x1e0a041c0fd0106)) (q (w 0x261423040c38fae 0x35c070800a81c7 0x1edc0ef85b281af 0x3f60a5838481c3) (w 0x272a069c54101a5 0x2724214842d07ae 0x69e21e8680824f 0x6a637d81d51191)))) (q (q (q (w 0x1f320eac5990da5 0x157410341db828a 0x3e624180f8840f 0x1cca04fc543013d) (w 0xb04300425389b2 0xc360658a3c85cb 0x7ba1c2c3170cbd 0x64410e41dd83ba)) (q (w 0x1584091828683df 0x166c2ae84368247 0x48610f8120843b 0xa1e2a1829309d9) (w 0x1524004810108d1 0xe762a688008013 0x119221bc5a10ae5 0x5b60b682bb138a))) (q (q (w 0xaee178867105dd 0xaea03dc07b01b9 0xe4c48340dd8c4e 0x176c33981b085df) (w 0x28b4230443d8ba2 0x274c24c4465855e 0xc2d985bb08d3 0x14cc29d86ae88eb)) (q (w 0x11e607383a10e8a 0x16d223ec2d705fd 0x2294089448780d2 0x1db42b544c3821a) (w 0x28141f883eb0612 0x70419484ca89db 0xca61f981a88383 0x11c2265c59b122d))))) (q (q (q (q (w 0x2262238c4d302fa 0x83452f44d38582 0xa041fd879a841b 0x146e2ed86f889f7) (w 0x6c228fc7431315 0x6c6309861b0cde 0xfd4291c64d129d 0xd4c160878a8a5f)) (q (w 0xfac1c687288a7b 0xcc607a83308ac3 0x81a2b1c483013d 0x1e9c3cf42078b3e) (w 0x155c2d5456b8356 0x16161a9842c8b07 0x3d44d780c10f29 0x63a2ccc3f50e0a))) (q (q (w 0x3d41d8418f8482 0x129e253868a8b57 0x163200bc0171339 0x15e22d8c53f0aba) (w 0x23405445b587ea 0x16f620b8872811b 0x206a168c2d10015 0x39446f4601906e)) (q (w 0x239428e879a8c4f 0x1dbc39f462f87e6 0x10d2326c55d082a 0x261c1d34659829a) (w 0x23ac08a465f8ace 0xb5c17b407b80f6 0x8f611e86d6822b 0x279a11dc23b0dad)))) (q (q (q (w 0x19dc1694671842e 0x1a062a481011046 0x25ca345c9c90b21 0x262c51446ab81a2) (w 0xe1e1a183868d5f 0x1aa2206c40d0b61 0xa9c06881650c66 0x31c32f42a780be)) (q (w 0x57c33c86a7137a 0x18ce401874e8b63 0x197e48c87ff0015 0x10ea369c9af01c1) (w 0xfac385437b86f6 0x99c2ff454f8a9e 0xb4613882d08e67 0x1dbe3ff87439226))) (q (q (w 0x1dba276c5bb09d9 0x1ce43c1476f8722 0x35436b473987f6 0xfe01f87a881ab) (w 0x121a2dac0f50b69 0xb7c20d479b87f6 0x174437c441b89ce 0x86e10d823489cf)) (q (w 0x281a11ac3eb0cb5 0x13c42c443eb84da 0x29c0dc80948b13 0x52c1bd40a7815a) (w 0x39e07386d6815b 0x252a095c12b0851 0x29544e7414b89ba 0xdee305839c8373)))))) (q (q (q (q (q (w 0xc5622983150a15 0x28fa0dcc0690371 0x249226ec97b0dee 0xb1c15d460b937a) (w 0xc444b7847c8577 0x128c0b1883488fb 0xa41d0416383e2 0x1dcc09540298ab2)) (q (w 0x4fc12485ff1296 0x1b2c0f481f10bc2 0xa041fd88f1119e 0x261443741f1899e) (w 0x196e06f87448493 0x1bde0a482111299 0x1dce02f80d1021d 0x6b625181ad0899))) (q (q (w 0x1b5a251c5510ce1 0xf5c2b045519112 0xc3c20a82e68ac3 0x1e7e2d1899685cf) (w 0x3aa116c22d0dad 0x36c36b40eb8446 0x3a607486d681b7 0x1b5a115c22b0dad)) (q (w 0x86436b423f847e 0x5ae0b586d68433 0x1b5a0b7c16f0dad 0x88c123417182e2) (w 0x5ce1118172848f 0x5e20bbc22302ed 0x21d436b41798446 0x107e20f86d68f4f)))) (q (q (q (w 0x1b5a1dec3bd0dad 0x88c48f47a99272 0x1e663cc86d68f8b 0x1b5a3a8c7510dad) (w 0x88c00342b5856a 0x961118024800f 0x13d20cec19d0dad 0x88c50d44f58446)) (q (w 0x7e111801e8f9b 0x1b5a325c64b0dad 0x20c36b45138a26 0x94612886d68107) (w 0x1b5a0dec2230379 0x88c204446388c6 0x102645086d68447 0x1b5a23cc4790dad))) (q (q (w 0x2764178421b8436 0x11243a742f18332 0x1a43c044ad895a 0x1e0606887b08daf) (w 0x104c146859f0871 0x164c2c1858e8827 0x228c37744398a7e 0x1ec645886d88b07)) (q (w 0xc423ebc2690db1 0xffa3f4c7450e8e 0x1ec42c143ff899a 0x13c441a86ea8f63) (w 0x67424a4821899a 0x104024847d0902 0xb5c0ac8821069e 0x14dc4b78311045a))))) (q (q (q (q (w 0x197c3a3852d0a76 0x1b340fc82630742 0x28dc36c87b10702 0x2484374849f0e8a) (w 0x1fa2024c5830dda 0x167c3a28a3706d2 0x57c30540498092 0x7e62a088be833b)) (q (w 0xe8405c83b50015 0x10442a0839113d2 0x96439940b981a6 0xda648c88de869f) (w 0x1b4a1dac3910e0d 0x184c30b87090baa 0x173c4e4833888fb 0x176c21e871b0ce6))) (q (q (w 0xce64c582650ba2 0x1bb22c1c0c90e1d 0x201c2ff460b9156 0x126414d82570ae2) (w 0x155c132860b03ea 0x19cc378888d0dde 0x175c2ed83390d3e 0xce62c1847d01c2)) (q (w 0x11f600589190da1 0x2a305c9310d01 0x182c1c888b713d2 0x27a4497886e8c17) (w 0x261221bc60b086e 0xe4443789230cee 0x1a062f9850c8cef 0xabc25a848f08c1)))) (q (q (q (w 0xb5c06b8920855f 0xac44ab86e305f2 0x12fc32380fe81af 0xc4411f81bd14da) (w 0x14dc158808501ae 0x9bc36840858726 0x29b407fc6ef01af 0xcfc18844b58562)) (q (w 0x1cd417e83210c8f 0xe4c29b82b10922 0x1b4e04289570dc6 0x14dc17e87970c8d) (w 0xc4419085708c8f 0x1b62190c3930a66 0x1cce38d824311e2 0x164c3988277124d))) (q (q (w 0x187439986f10f1a 0x7dc28586a50d32 0x1b9437686eb0d9a 0xd0437f849d0daa) (w 0x1214190834306da 0x12d42b28647091e 0x1b8c299852d0562 0xe4c042896f06a2)) (q (w 0x241c3d486d312ae 0xe5401a80ea810b 0xac41cf83a70a6e 0xc4201ac48f010a) (w 0x2c1578075126e 0x1ffc29b83930f8a 0x123c158839f0fea 0xdac08a4035806a))))))) (q (q (q (q (q (q (w 0x192c00541158622 0x29ca157c2b1006a 0xef208ac11506ea 0xaba15ac2b50a6e) (w 0xd415a82b1022a 0xbf201ac2ef091e 0x295a08ac2db076e 0x8e2157c00b00ea)) (q (w 0xad617d80450086 0xad4026c04d01f5 0xad61fa86e081f7 0xbf6384871b0e79) (w 0x1e4038875f0015 0xdae1b28a708643 0x12143778a0b0dd5 0x29cc1f485a50de2))) (q (q (w 0x1b94219898f0dfa 0x4242e8871b06d6 0xac406380e50016 0x1b3402980350dda) (w 0x254437080f50ebe 0xe9c04286cf0642 0xdac37043758562 0x3940058115076f)) (q (w 0x1b943af8921018e 0xdd44b7834105ea 0x1b3c01a86ed0562 0xc3c19086cd010a) (w 0x1e5c00f8778822b 0x25ea00fc0350562 0x7dc1b2850b10ca 0xfa435f86f0861f)))) (q (q (q (w 0xc3c37284330dfa 0x6f424e84bf0dde 0x7c24282f50dd6 0x11c06386cf0562) (w 0x1bb40fb800b00ea 0x39423f83210d9a 0x248407380350ebe 0x1d64188401f810a)) (q (w 0x7e08a82b1003e 0x7e00f8537120d 0x21432f8075048d 0x56407a8404822b) (w 0x45407383a6848f 0xfd424641158562 0x1b3c4be86e101ea 0x1bb41b28053010a))) (q (q (w 0x1b940a486cd006a 0xbd608a801f029a 0xbd40638951076d 0x5340a486e50d9a) (w 0xd43768115003e 0x1e5200fc0850d9e 0xd9c38a847b0f02 0x3d41fa870306d6)) (q (w 0x79444d411580a6 0x3ac058811485eb 0x1744384875b003a 0x1bac2ed867308de) (w 0x174c13786ef000e 0x1b4406780530226 0x1b3c01a86ed003e 0x24fc0054115810a))))) (q (q (q (q (w 0x1d636a807500fa 0xf641f8886d0a15 0xd9451f87ad03ee 0x1f443486cc80fb) (w 0x45403a826b127e 0x11bc2eb869f088e 0x44c13785db0ce6 0x7c36880cf00a6)) (q (w 0x21436780350dda 0x1f613086d880eb 0x28fa08ac23d0da9 0xd94098812f0b96) (w 0x4cc2e480a4825f 0x4bc08984dd0bae 0x11d2052c1f506ca 0x17c407b866f08de))) (q (q (w 0x137c0cd8405019a 0x7d4367821b02b2 0x1c400580b10db2 0x45405286cd00f2) (w 0x7c36880530db2 0xd437680850d9e 0x1d411d407980ea 0x2544370407580f2)) (q (w 0x42203ac07500f3 0x249c30b85d501ea 0x241c296823904ee 0x1b3410c823b0db2) (w 0x2c0388043008a 0x31c00e80eb08fe 0x7c02980850d9e 0x1d4372860b0dc2)))) (q (q (q (w 0x76158877b1242 0x1b9200fc46f08d1 0xd9c268404387ea 0x95c0b0849d0a0a) (w 0x9a4132846f0dde 0x176c384869f0ce6 0x7d421185d10bae 0x652022c6ed0db2)) (q (w 0x17c4132816704ae 0x19bc00f407583ea 0x3842dc85e300ea 0x1edc08684c301e2) (w 0x8ec36a86d9008a 0x15b401786eb047a 0x36c11586d10016 0x111c06380e701d2))) (q (q (w 0x254437080850d9e 0x1e4a00fc0350dda 0x116c2b886ef1222 0x272413b835101f6) (w 0x1874333829b085a 0xfd41d686570e12 0x7d429982b11466 0x14b41c5823b0db2)) (q (w 0x1b544a886e10dd6 0x5c400580350dda 0xe8c1ca853b045a 0x254437080f5003e) (w 0x235a022c0850d9e 0x278417d84650686 0xac4242825105ba 0x29ba03ac3950a5a)))))) (q (q (q (q (q (w 0x271403a804502d6 0x74158801f0746 0x1bbc11d87d6803f 0x1b4423388d7097e) (w 0x39c115875105ae 0x241c49082f90a6e 0x7c37282ef12de 0x1bba00fc01d0562)) (q (w 0x10844eb404584c6 0x11436c814d0dfa 0x6f425f82e90446 0xa7403e40758616) (w 0xd1423e84330862 0xe5403a88d705ae 0x21448389210a6e 0x121417c860b003e))) (q (q (w 0xbbc4b783010922 0x1d6158801d0dca 0x29626181df09c1 0x1662066c38d13a9) (w 0x147439440f786ce 0xafc37783f50e16 0x1fcc02b818281f7 0x4be07a83f50e06)) (q (w 0x3940b686d5061a 0x1b443af800b001a 0xb7407d83e107ae 0x564232849d057e) (w 0x12142b6879108c2 0x1bb400e82b10886 0x1b8400f86ef006a 0x214367807512a2)))) (q (q (q (w 0x19bc06084ec801b 0xb436a40fb8bb2 0xb34005812f01ca 0x2444375802f0002) (w 0xd437686ef01ea 0x3404286cf00ea 0xb63af89510dc2 0x17043f9800f0305)) (q (w 0x3e1fa80f50e06 0xf7425287bd13a9 0x30448a8228825f 0x3c097879501a2) (w 0x1b4401680fb0d76 0x24441fa86eb04de 0x3401a86ed01ea 0x2143678075061a))) (q (q (w 0x7c4a886e10dde 0x3ee53e80fa8267 0x4cc30286090e12 0x1bbc01a86ed061a) (w 0x3d400686eb003e 0x1d41fa80850d9e 0x3ea099c9510dc2 0x26e429140fb8caa)) (q (w 0x1bac37782cd005a 0x21436780f5001a 0x2544370807507ea 0x1b541a885fa805b) (w 0xafc068815d14e2 0x1904016800f0b66 0x7407d86bb025e 0x28cc48883f5003e))))) (q (q (q (q (w 0xd437686ef01ea 0x1b3c03a89510dc2 0x4cc00686eb010a 0x214367801f14ea) (w 0x2544370807507ea 0x3e06885c0801b 0xafc2fd835114f5 0x1d4068801d001e)) (q (w 0x3d404286cf003e 0x1b3a007c0850d9e 0x1bc2016c08501ea 0x1c6c0d187230506) (w 0x17440f281ed0db2 0x5743f6889f09be 0x4a400786d500ba 0xd437680d10aca))) (q (q (w 0x214367800d003e 0x19cc2ff8498801f 0x176c135825b03ca 0x1740ae87b7113e) (w 0x4be36780d10daa 0x1b64099c7230de1 0xeac28e82611036 0x10b41a885fb057e)) (q (w 0x176c384871b0ce6 0x1bb403a801d0ba2 0x7c00386eb006a 0x28ac04286cf001a) (w 0x1b3c00786d1025e 0xd4376801f00ea 0x1e403a83f5010a 0x1c241f9873c801f)))) (q (q (q (w 0x27042c840798e36 0x199c32a89c90d92 0x133c17e83ad11ca 0xaba097ca3307e6) (w 0x59e15884910d2a 0x1a34282825f0961 0x59c36a80a503ea 0x1b341a8882d0622)) (q (w 0x111c4e487ad085a 0xd437680750aca 0x3400f89510dc2 0x199c2e880850d9e) (w 0x1eec09f41678d32 0x14b40b385e1099a 0xf041e485570cae 0x1bc407b83a3138a))) (q (q (w 0x28cc4e480c7070a 0x29344a788fb03e2 0x4a43af80f507ea 0x1bb403a85650562) (w 0x3400386eb006a 0x199c2e889510dc2 0x214367801f0db2 0x3de00f86d911c6)) (q (w 0x59e24c89030219 0x33c43c86f107e6 0x1b3c007800d003e 0x1d44a886e1010a) (w 0x199c2e880350dda 0x3d4097416b81ee 0x10b41ab8385071a 0x1c8c37883f30852)))))))))) (q (q (q (q (w 0x159433380f702d6 0x1bac01a86ed00ea 0x1b3c006801f000e 0x3de4a886e1010a) (w 0xd741d180c714e1 0x26bc1d687950716 0x3c11a83f50e0a 0x1bac01a86ed00ea)) (q (w 0x2544370800d000e 0x1b3c00f80f70e12 0x254437080f5010a 0x1b8207bc0850d9e) (w 0xe8a016c951005a 0xeb4086838b018e 0x10b433985db005a 0x16ec01a86ed0eda))) (q (q (w 0x1bac53e800f135e 0x3dc1f4800d000e 0x7c03a89510dc2 0x1c241b380850d9e) (w 0x21436789510dc2 0x1b440678166800f 0x4be391800c805b 0x293413c80cb0b65)) (q (w 0x77c0fa829b04be 0xf0418841678db2 0x1594094882d0b22 0x1b542fd8345005a) (w 0x3c00e812f02ce 0x1744309800d003e 0x1eb436689c90852 0x199c216835706a2)))) (w 0x1b8404286cf000e 0x1bb407b83e912a2 0x3dc0458075006a 0x1e03a842312a2)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1918587496001439842308),(3,1876169),(4,69521425950599287018160275),(6,16913309897),(10,34155733401252737667211269),(11,3320765255824928448533),(13,515044718053547161499015979150),(15,15369576500),(17,16980516990),(18,1139537705760907317),(19,15975119085003753037832),(20,1139532766213980294),(26,16175112393),(27,812187196989031197201966637124),(28,1288081174635429895),(31,3763455582348647956519),(33,15033163863),(34,16911966261),(36,1148549861475950740),(38,1107994922492248199),(39,77077913371533560258347208),(51,1139536063473451095),(53,21762140573662811898560516),(54,1052283189273656539128162230280),(57,609136323133350497794323972231),(60,15237582622516415488022),(61,60754426100887967289737362),(62,12885336093),(65,15504023604),(68,900812294652559497),(70,62870636581019528467644549),(77,62870636662084321626095751),(79,1148550411701772481),(82,15090697708022389874713),(83,515044717463179285298995593348),(86,1153045213423575185),(89,1288081174635388947),(92,17114603735),(93,8043618173639522951308),(94,74357276821027540949966995),(96,153933305790469),(97,4685765755087962161160),(98,7748474768760792842387),(102,436899747497435161),(105,140202833797270),(106,8412152194057900466201),(107,10470006837),(109,10000425012),(110,812118891610239722694845186052),(112,119996218165268932454457362),(113,8707908163813708087502),(115,10537312308),(116,10000310324),(117,5756068780064155664437),(124,9076883578784258318534),(125,71282386854972152440712402337454538770),(126,9408924968812025192593),(127,16912711733),(130,963853893275656326),(138,426024),(139,87971467526171),(144,986374640124461203),(145,120409476784285),(146,572017631654584368),(147,871547570167862399491385966636),(149,4685968444013859799102),(150,4685968442362645954608),(153,16980123774),(155,16980385985),(156,139104060031148),(165,38386973864497126689980463),(173,10920927390935567114248),(176,1139542662959595712),(177,34156213151735781605679149),(178,15385071001762416197637),(183,125905692565556),(184,125905155432500),(185,774711505958502453),(187,1026913085091250229),(188,1026915284114505781),(192,2140029502325107515398),(194,38388006967746293205286953),(196,125908712833230),(199,1035934028845604998),(201,15053106167432971141196),(206,279807093602106553326165458961),(209,4575080792545045086236),(210,9408924967162288283820),(211,9076870067981147463751),(212,1720444885033271343),(214,111234309995293603084910637),(215,2140043014222024589316),(216,1445725305884565583),(217,140204712927451),(219,109960826658825),(220,250085952787434856848308748308),(224,138554371768461),(228,1720444884831576111),(231,13209309965288424874031),(234,140204712779969),(235,105015844151461),(237,86321931624581),(238,2271852729299684337516471925555249),(239,1261055727171215367),(243,118207835963539),(245,12987985061900783788040),(247,7464738912278952045497303785873425),(252,1148539965200187542),(253,19344953156848290564997136),(254,33852062992223840661471248),(255,423386198627786759),(256,132504104681649),(259,140202833830081),(260,106115355779217),(262,132503634845841),(268,1466420),(270,1148550411634614491),(272,1085494519158989007),(273,702645114753835061),(277,11074183220),(278,97867541938228),(282,1540284404982276118),(285,1581108),(287,1253428),(291,6087817383882764001288),(292,125908712874190),(293,1148550411634352305),(294,1044962122311327879),(295,13577312605488041173069),(297,4685936919365754150934),(312,14429642884),(313,8377269068686499480202566817071126),(314,64983341896018968130560008),(321,210015244501051),(322,1720444884026638383),(323,1153061708514443436),(324,140200686117036),(325,12953575596),(327,1720444882952806462),(329,17114325164),(339,279807093602304729303834894341),(346,14362091615),(349,812186592452338913339179589636),(360,1040449725516628100),(361,981902929958609095),(364,127008492937417),(368,1769943792292634630),(370,436896997912944662),(371,9408947489558740263112),(374,139104395731118),(376,446499651826177397732060062507843207897096),(378,14905478147455557378077),(386,8376949636931804880066891426742276),(388,224306412503116),(390,391842307055493139),(394,7464808181607925262507409217552425),(396,1639378441399312433),(399,140754468610253),(402,72846488539933675336818864),(403,20937876512142583823452369075241664520),(404,14093884498192760496175),(405,2398360480549699772420),(408,4169428084752130842649),(409,1657386792527716400),(412,982953711112097327789247799321),(413,4685981949314176983048),(414,4685981958111276752969),(422,139104395993248),(423,224858517020718),(435,188022595969049),(436,110511455903878),(439,140203907621071),(440,123709689569425),(441,1153045214564819145),(445,2576175538829722844657364599341076),(448,1013431975439212689),(450,4575211414528773963804),(451,8855513638850856059080),(459,140202431144134),(461,936859236700397701),(462,14020097521898996146268),(471,15348082927576656674823),(474,140202162643145),(485,1139543212379906212),(486,126035128804232467466305562),(487,8892371100950639263949),(489,76776087812551869449257115),(490,125908510998661),(498,3542193746400837730332),(501,4612091385279905439790),(511,1148555358832525423),(512,38387564232377725293699113),(514,1771072098453726347272),(516,118210654609460),(518,9445881510652964200638),(521,1148541613930717344),(525,8892375605649576943782),(527,1204276),(533,1661881595122647120),(539,139104395993303),(540,631421964366411451708906930366),(542,1265581320789745743),(544,213861857525859),(548,89464237222577361268318233),(549,32644723813294625893433412),(553,13134568224770857803817),(559,1477231810236194886),(561,1031422182813761588),(568,13208377720165357707305),(569,42540468476322859470383818767812706438),(572,9335133490565417771060),(579,29319919527911915526496276),(580,14906410425564845817909),(587,1049465172316979241),(593,126035128822244115048996883),(595,13577366650331427348521),(596,8032745365302539670057424236527657),(598,3300662753995469857954343727406486902555353113),(599,74357719596934553157623974),(612,1035942826683719814),(613,1148550411231936713),(617,12101501009351378804744),(619,14906410433264648462389),(624,1842001386330562566),(625,38085258954455229361668140),(627,1855505588142915601),(634,1139537709519003701),(637,572024229395660865),(639,732949363068061302342146899973),(640,87971467501701),(643,911213333594141958286417928200),(646,732891332378140449311146688516),(649,1148557008368713780),(653,1950081180317696017),(655,1724948480633724969),(657,3579091739247999762454),(659,1878068121400131634),(660,138001461330070),(661,13134545706772720951337),(663,436899747228860438),(668,33854018585804027250196524),(670,3579091736498683846664),(679,4612172460519632625751),(680,14429691956),(682,1148550411634647238),(688,563003285842878534),(689,1148550411634647233),(693,9408879933364702134444),(699,1585335794821341257),(700,29319919473868719998050326),(702,1720444884026662977),(703,3579082725447514112020),(704,8818548032079724814416),(705,423386195674996755),(706,1585320401457242185),(708,9445881510652964102334),(711,1153061708313116862),(712,4575211414528572620828),(725,1540282755446259737),(726,213856219611140),(727,3481897),(728,15385147566807593689129),(729,218254266122244),(730,3579060207452598640665),(731,213858904293420),(732,222652312633348),(734,140202699579596),(735,3547445),(736,3468379737509561810964),(737,15680241429890661425200),(739,3318031),(742,89471357796387604540751878),(743,1585336894333083677),(746,3449113),(748,3514649),(749,3547417),(750,3350811),(751,3383583),(752,3547423),(755,3252519),(756,33249260523574189116170278),(758,3449129),(759,30528070408617471045214230),(761,3547433),(762,216057927548972),(763,213861052039244),(764,217707194990636),(766,222105241501740),(767,224854020571180),(768,115465624213973144219402310),(769,18610672678221916912980718385530798089),(771,30528845324997551448104985),(774,67405252188283597323616392),(775,4612235513113841639501),(776,107605761626495690282967060),(782,3547457),(783,3252549),(785,30830929165428868883472390),(786,3318085),(787,10537312390),(789,191870819483724),(790,3318087),(791,4685909894469454905366),(793,172883715414952168080658009878034727141417),(794,1481746407194722384),(795,3481929),(796,3514697),(798,3318109),(799,222657145061452),(800,217709342736460),(801,1044962122512515238),(802,13490094214),(804,10268893316),(806,77077101642721328830324868),(808,3449175),(810,3514711),(812,1153045214564720797),(813,112713432015001),(814,99139185689483229163495449),(815,13490167942),(816,17181941971),(818,1585406721173233756),(823,3514721),(824,15385134050510213914643),(826,14648255077280830267396),(827,1108011417515778198),(828,3416421),(829,3449189),(832,1072086903142334644633506725892),(833,3449191),(834,34155733495824480477560849),(837,871547267936407506831356313628),(839,193520556703823),(840,38387564200851427920691238),(841,34156139337704901708029969),(843,1819489987478298665),(847,3481969),(848,193522570109008),(851,15385147566807594008612),(852,12101573072442572177416),(853,27203708975707365537128454),(854,3579082725450735714312),(855,14906410433261427138601),(857,3416445),(858,1860056470931382294),(864,6456653188912388292612),(875,34155733486834874482630676),(889,15237582618667453587521),(890,12618036870511105556559),(891,72845455400660107969831048),(892,1261030437330010129),(893,1720444885033271358),(896,3468379737509561810952),(897,436896997308571656),(898,1540284404713701401),(899,1148536116574019785),(900,3383639),(901,4612235516962065334364),(902,4612235513113774637133),(903,423386195406520339),(904,139653010940109),(905,28412966863747914364272657),(906,1540282755446104086),(907,2056340),(908,140754603188460),(909,3383679),(910,2398283911109697249286),(911,38388006967749041380261936),(912,37783433377478385121067088),(914,33854018585810625662386222),(915,1148557009375387855),(917,4686022494356415168604),(918,210562987049040),(919,17114833121),(920,141295700901952),(923,9445818439365110767761),(924,572010484359241776),(925,127008023060630),(927,968384434159108228),(928,1139543211977056457),(929,127008023134354),(930,13758963860),(932,16980590701),(933,38388006967750141026107440),(934,140754468872421),(935,3320765255823988736044),(937,1761428),(938,1720444883154198590),(939,140204713058509),(941,3416373),(942,139104395829441),(944,112713432014995),(945,29319956358351318570876972),(946,572025877991792688),(947,4685864848026679713817),(948,3383655),(949,2941285),(950,1837530776884428881),(951,15503909021),(952,193522570109020),(953,10330505473188882989061),(954,135254830145686),(955,22065294563946132607909913),(958,30527332525343722908581896),(959,3137879),(960,11363433067675876794373),(961,175930383802416),(962,3449161),(963,3579091732649990455304),(964,3579082725450735730696),(965,3579091732649990471688),(967,12618144960200965808201),(969,96718677660555613882032176),(970,31133160660864922755940356),(972,140754468184116),(973,38386973855486076594102292),(974,572024229395562561),(975,139104395731117),(976,10920927384338698674214),(977,1585329197751697481),(978,193520556695625),(979,14094147636),(981,107599010140683813456879657),(983,99135717629532080812924953),(985,34155733401264832295149588),(986,99136086609449551411879961),(988,12101573072442572193860),(991,3023201),(992,33853243727977340482420752),(993,4169401060404648001544),(995,89464680070542517336350758),(996,2951807853050911178760),(997,3579082725447514095624),(998,5756068781163868618805),(999,4686035998008270356542),(1000,1720444882952634419),(1001,2433305),(1002,6937173413731375992848760355668055),(1004,2398355979149095649300),(1005,141304224686144),(1006,153941627314198),(1007,17181941987),(1008,1720444884026638387),(1009,127008023060677),(1010,16980385918),(1011,1720341),(1012,13826072724),(1013,1261048030589820950),(1015,10920927384338228887560),(1016,7674638256168252850185),(1017,3579091736498750930966),(1019,14094467093),(1020,89464237222577360865640473),(1021,38387564200851427920756801),(1022,137455464104083),(1023,1286291),(1024,14020088513050473963612),(1025,38387896287284599256899625),(1026,218254736023556),(1028,1771072099553237975048),(1029,14430011540),(1030,1720444884831887425),(1031,13208440776058035019846),(1032,2693440830086247030804),(1033,10920801280799883444249),(1034,12618144960200697258009),(1035,15237506057473788264470),(1036,12101573059248230899720),(1037,14093884496544566927454),(1038,8301940165559205372040),(1039,1153045213155139729),(1042,135254360244374),(1043,2804229396311381688324),(1045,38387490413869084560539692),(1048,1481746407060275248),(1049,2804229396311583113222),(1050,34156213174254881670037540),(1052,1153045213423935648),(1053,9445818456958974943392),(1054,1153045214363574432),(1055,1540300897656692758),(1056,77380661366797577248817318),(1057,12101951365465422241817),(1058,222105711263773),(1059,14093884491596093415511),(1060,1661872247864344584),(1062,1612349146651205670),(1063,13577375657532561612848),(1064,67798376576661560934468366874886914121),(1066,4686035992509906690073),(1067,1824027674583752780),(1070,1130533264211607716),(1072,193520556802139),(1074,3023129),(1076,110510717673609),(1077,106115355779088),(1078,37480722248671019093557292),(1080,7268454065887834087432),(1083,111225344823614089892069413),(1084,140204712902849),(1086,13577366650332836921392),(1087,3137817),(1088,1724930338490368022),(1090,1603340847884836932),(1091,13134644792563942072388),(1093,9408965508355497582782),(1095,119696643221686665119080477),(1096,107607384908447333017559113),(1097,14428971029),(1098,12101424440460527869977),(1102,10920927381589449711621),(1103,1771072098453726330888),(1108,17114734716),(1109,17114833137),(1111,1445725307562344510),(1112,10470006849),(1113,9076798001593969721415),(1114,122060220809348),(1115,118211594494087),(1116,8855504633847335854228),(1118,1148550410560675975),(1120,3579091732646768836616),(1121,5497566634811716739080),(1124,1720444885033402462),(1125,923325895078477969),(1127,572017632325673008),(1128,13134644785966536564809),(1131,14161658060),(1132,1585320401457192977),(1133,38388006967746293205270608),(1134,1035950524204638342),(1136,74357461319989076585472166),(1137,10469515317),(1138,3579091739247999860758),(1139,140204713033921),(1140,13577312604388260847633),(1142,74357424376962982666748038),(1145,4169459609949858037808),(1146,4538335942979625869334),(1148,6493974569610265034833),(1149,193520556761168),(1152,1657421977235603564),(1154,6936816844380297962602180143947780),(1156,12101573059248096747537),(1157,140754468774062),(1158,14430027911),(1159,1603340847884836900),(1160,563003285842878486),(1161,1720453),(1163,1153054010859307209),(1164,13490167941),(1165,9445881516150522241214),(1169,1108003719927685270),(1173,135254830145734),(1174,34156213174253781957345348),(1176,14430085321),(1177,14094147737),(1178,14429692057),(1181,1153061707440644304),(1189,4685968444013859700798),(1191,193520556802135),(1192,15369691337),(1193,1107983376009314367),(1197,139104396026081),(1198,968378385436033174),(1199,140204713058533),(1202,1148522370530853014),(1203,16980476123),(1204,131957436235919),(1205,139104396083393),(1207,123709689569481),(1208,14905541230838709493813),(1210,3800466176181677531144),(1211,3800466176181677662233),(1212,10921215625711107514385),(1215,38388006954235494054682697),(1216,3579091728801498013704),(1217,9076798001593970114583),(1218,125908712800453),(1220,131957302001805),(1221,1441221704109383721),(1222,572019281995948105),(1223,140752589545632),(1225,1153060609002889383),(1226,1261055729318830105),(1227,140754468872365),(1228,13245334269153927553118),(1229,77380587588826829847502996),(1230,3320765255824928448516),(1232,10920936384940078211079),(1235,12618036865012607426579),(1236,279794096063107692975280676870),(1237,1148557008368713906),(1238,84627611602420354080899078),(1239,1540282755445891091),(1240,1085491218744877213),(1245,1657386790648406055),(1246,15385071001762416369684),(1247,38387896287281850679541840),(1249,30830486416546749686530052),(1250,15235317908),(1251,153937466564616),(1252,193520556818509),(1254,15054128484548451450958),(1255,11363649242107862130708),(1256,76473782543651415709163668),(1258,436899747228958745),(1261,1540300897388216345),(1263,10920927384338698674184),(1266,13577366650333441073200),(1268,1761413),(1269,224854490390574),(1272,423386198426460168),(1273,10920801280799883427865),(1274,4685981958111478079561),(1275,4686022496006085288016),(1276,12987079838376689066064),(1277,106390158108042179981795401),(1278,14093884496543895789647),(1279,97925795618181276881854485),(1280,12101424440460393652249),(1281,1261117852665323545),(1285,14093884498193834369118),(1286,9408911458013143376062),(1287,1819524072808636460),(1288,1612356293946564646),(1289,10920981420936351916049),(1290,10920792269752002215943),(1291,3763397025106856566790),(1294,1783487578738401321),(1295,9445881521099398504638),(1296,1153061709118423233),(1298,27203708975713964821717033),(1300,222105711321134),(1303,115465993148859566883962927),(1305,4169428084752130891798),(1306,140754468872366),(1307,140202833862860),(1308,981896882443313287),(1309,108203546837467422882717769),(1313,1153054010859167904),(1314,9076843046383383339107),(1316,38387453479834795660140561),(1318,153937466564628),(1319,4169459615997507649616),(1320,1932095923027591238),(1321,1261037035473543173),(1324,1585320400316342301),(1325,132506789404744),(1328,34155733495842073737371668),(1329,13577871053489693007913),(1330,51177326549277879107529656045695811590),(1331,17181941979),(1332,8560226109437932413063),(1333,14942322109752514502662),(1334,13154623641),(1336,436896997979660308),(1339,633901768398776420845589045268),(1342,12618036868861837647879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2740301,get4 s2740301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2740301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e2007c59b1235 0xd7c4a5401d83a2 0x7240e38a10805b 0x2160ee879280eb) (w 0xefa045c8650225 0x3de2a483990202 0xc2c00d809d0355 0x4c25088268037)) (q (w 0x203a009c44f089a 0x204033409d9332 0x16e4357406780fe 0x1e943b1407f94a6) (w 0xcf43754081824e 0x1fa080c6e10de2 0x18742ed85f31342 0x4be5338418824f))) (q (q (w 0x44c23685c30bad 0x7d403487b31022 0x5ae24e8a4e82cf 0x19020b6c8810af5) (w 0xcfc28c411b8236 0x1554272804f0496 0xb4a027c4830b3a 0xb6c1c889310052)) (q (w 0x60e4c589ea8053 0x1ba20cac20b0385 0x1bb437786eb030a 0x166c49d41bd8de2) (w 0x7262a48952838f 0xb9a0eec30b079d 0xdf437b41ed8a82 0x261cc800883e3)))) (q (q (q (w 0x14f205ec0bf0179 0x73403a40bf87e2 0x86e1eb854e80eb 0x100211cc4a10629) (w 0x81436a423d899e 0x94624586d4840b 0x1b52120c2410da9 0x1dc36a420f841e)) (q (w 0x1be03786d480ef 0x1b52122c2450da9 0x5a436a4187830e 0x67e0cf86d482d3) (w 0x5ca0bac19102e9 0x6440bb41738322 0x2260c8808882ef 0x125212dc1910935))) (q (q (w 0x644043426b8322 0x64627e81ee810f 0x6ba0f7c3d710c1 0x11244ef825d0076) (w 0x8a201dc0690ff2 0x46068810f0022 0x1bb40b0835f14c5 0x1d320d7c2970dca)) (q (w 0x1a1c30042798fb6 0xb142d5429d8d92 0xda2157c6dd0dc2 0xac61c883a1116e) (w 0xe4415c80e50749 0x1b340db88188573 0xa2450642db8dba 0x205c37883e9099a))))) (q (q (q (q (w 0xb1407a88150b56 0x6406e42898e12 0x269c409819b02fe 0x1a416286510bda) (w 0x27c206ec7850f5e 0x87c00542dd87d2 0x6ac08f800a85cf 0x13fa174c18b031a)) (q (w 0x179c33a800100c2 0x18624f85b08003 0x85e06582170451 0xbbe48c864d072d) (w 0x1f32062c11f0189 0xe44476411f9226 0x14241ad886c85f3 0x1e8217dc4cf109e))) (q (q (w 0x7460f289e503a2 0xbf625384e30a05 0x38a187c3f314f9 0x110c241822112ce) (w 0x261440540e38966 0xc860bd85ee862b 0x12f40e183230a2d 0xd164cb82868647)) (q (w 0xd962c4840d0621 0x145a1b5c14d053d 0xc421bac379097a 0xe5e41d883d1486) (w 0xe6610384130621 0xe8e41c8a370869 0x5a404782050385 0xcac2dc848882d3)))) (q (q (q (w 0x8161ab868e8387 0x1d5c18884150689 0x5a2195c5950e4e 0x13340d341698982) (w 0x69e127845f1122 0x127426083ff0a05 0x63400543458aae 0xef62bb8080876f)) (q (w 0xd7c4dd825d142d 0x16b21e7c2c7058a 0x18842db84410946 0x65c0f2815d0556) (w 0x1a41e787f91026 0xb1c162835f094e 0x97428382fc82bb 0x134c162815d094a))) (q (q (w 0xd7c03487b51402 0x167c056839882bb 0xa449540ad829a 0xa62a089310b7a) (w 0x2a155c0650c05 0x117a03bc06f00ee 0x3942c882711166 0x23217ec3910252)) (q (w 0x1dc138849d1202 0xd1c07b83bf0ae2 0x13342ab83910a82 0x2440ec80a8868f) (w 0x2418884f900ee 0x70a004c969068e 0x36440540a981de 0xb8c3dc800b0542)))))) (q (q (q (q (q (w 0xe4413883bf057e 0x259417182e68387 0x61c2a08271077e 0x1cfc3b082d283b3) (w 0xf52173c91905de 0x167c32c434781ca 0x50405b811c8733 0x168c39b40b78286)) (q (w 0x84c0e487d0823b 0xd640c183088393 0xa143a7418387da 0x135401642859056) (w 0x178405b43cf87ee 0xa1409686cb0396 0x252a05bc1a109b6 0x4b61fb835309b2))) (q (q (w 0x1ba425981690271 0x27ac507814a82d3 0xd4c331863d04be 0x52e2c883e707ee) (w 0x236412f825503f9 0x1b2430e866f0536 0x6861f687550d96 0x1b340db836104e9)) (q (w 0x73c0b441cb8dba 0x1b140e2861d0d06 0x13f43aa81a10d96 0x13a414a852882d3) (w 0x15c428a82710ab6 0xc4425c837d0572 0x1bac12881870836 0x72c107828102d2)))) (q (q (q (w 0x22ac37883c107da 0x24d436786dd052e 0x28c26d81fc82d3 0x72c4a5825f04aa) (w 0x1b3c14083fb0e72 0x22ac37884fd126a 0x7160e685388343 0x1ce44a5825f04aa)) (q (w 0xd640d083fb0502 0x1b740b4814b0606 0x1bc427e81290aca 0x27aa0a5c2b11156) (w 0x19cc30e848904fa 0x1bb4331863d040a 0x4a42b2859107ce 0x9c40fc41698296))) (q (q (w 0x117c17e82bf07aa 0x15c20d0c3030a82 0x68431c86a3068a 0x1b742ab86ed0aca) (w 0x68618985bd0052 0x13340fc82370b25 0x112c49689ab057e 0xe443748445087e)) (q (w 0x7f637585570a82 0x1e1434f866f034d 0x185c30c861b0cf2 0x1a8c12741a78c2a) (w 0x7a401b84e30c72 0xa6c12f862d04aa 0x83e181835f0912 0x14050808d02ad))))) (q (q (q (q (w 0x274426380210376 0x13cc07285711016 0x222c0ec84f1070e 0x61c0d3820f04ee) (w 0x68437481fd08d6 0xe4421182970752 0xc742de85570a82 0xd7c0b483130636)) (q (w 0x1bc401486ed0dba 0x67a010c9350296 0x1ff44d5822f00ee 0x1314249844502f2) (w 0xa6c2b881e1097e 0x1d2444240778aae 0x8a414c8876811b 0x84c04682a10fee))) (q (q (w 0x155c37484451356 0x1bac37686dd06be 0x23425f8160811b 0x108c14b82b900ee) (w 0x1de01485410722 0x2601483430011 0x5042e381e90131 0x9dc244829b0072)) (q (w 0x16f418880090b26 0x18742ab854100ee 0x19e433985bf0bc2 0x10b4336869f0cd2) (w 0x28c37686dd06be 0x24d436780290396 0x7a4271816a8013 0xa6c12f82550ae2)))) (q (q (q (w 0x19cc30e86f10aae 0x87c1684077885a 0x2360c3827112ba 0x16f418884f10871) (w 0x1dc13b808d0572 0x108c14b800908d6 0xa436e835f0722 0xf0c1e486ed0de2)) (q (w 0x52c01083070782 0x1b741fd802c8013 0x8614086eb099e 0x19ac3168785006d) (w 0xd7c1fd86a112e2 0xea41e785910636 0x8423586dd0252 0x52c14085650dda))) (q (q (w 0xd2c20e40218012 0xb8c03781c300a2 0x202c31380e50206 0x18b401b81870542) (w 0x18743c2854509ae 0x26fc339866b0dd6 0xfb42a9842d0396 0xd7c01083070782)) (q (w 0x1b3c21183a90dba 0x15d40a586ed126a 0x2647182b10012 0x254418884450179) (w 0x3ac17c89231262 0x861c887cd0446 0xbbc1b487450621 0xb61c888bd0e0e))))))) (q (q (q (q (q (q (w 0xc42004c0090089 0x19ca01bc22103ba 0x1a4530842d004e 0x1bb436e81f506be) (w 0x1ce2037c8ab0052 0xf9c1a9863d0d2e 0xd643c340778b22 0x1f7c23b408d8636)) (q (w 0x1dda050c5a904b6 0x7614088cf003a 0x17cc2f080390b99 0x15f401cc5e50d96) (w 0x740f181c50bea 0x1ba40af80a109fa 0x1a414b86eb0846 0x95412f82810dba))) (q (q (w 0x62c48540a18de2 0xdc22185a90902 0x151421182970142 0xd2416f806f0dd6) (w 0xc1c1e083c9083a 0x108c12a808d00ee 0xfa403786f10dd6 0x1b7403482630dde)) (q (w 0x28636882b10012 0xc6c18e88311401 0xfbc1fc81f50b22 0x22ac03786ed084a) (w 0x1b7413186ef0012 0x28e37580a105b2 0x2f60fa835f0e71 0x17d42be815f0071)))) (q (q (q (w 0xdc0f181c50dd2 0xf2405e86ed003a 0x23403b83070782 0xfec140825f04aa) (w 0x1a413180a30de2 0x1bac05082d90dba 0xc6c3c3401d8012 0x1fa01cc077070a)) (q (w 0x3cc077861d0bb6 0xf243aa816d0d96 0x95409680390aa6 0x210a01cc0690502) (w 0x31c013880b0c76 0x1bb421281f502ce 0x98c37788ab00de 0xe2013c00900d2))) (q (q (w 0x1b7401386f107f6 0xac400e82630012 0x238a004c2610da2 0x2600486cf126a) (w 0x10b4336869f035d 0x76376835f0846 0x19e4366869b11d1 0x127445c8453028a)) (q (w 0x1ba2013c6ed088e 0x19dc1f482bf0ff6 0x152413888b5121a 0x2e437889e90722) (w 0x1dbc01cc6eb0dda 0x27a43ff84370016 0x2602280090dca 0x238a037c11f0741))))) (q (q (q (q (w 0x1bc06940098012 0x8740f6406f8722 0xdbc1bf83790622 0x17cc01d4077838e) (w 0x15e433980d10196 0x1fe1b088d91182 0x266a046c3fb14c1 0x2862b989890176)) (q (w 0x28e16182c90d55 0xd7c2b7854b13ed 0x2ee37286dd0dda 0x1bac16f818b11c1) (w 0x242c25f83110176 0x15cc533854904f2 0x1faa05dc7df0562 0x176c1a0833f1306))) (q (q (w 0x243c24b867f0a32 0x264c25740d388d6 0xc4427780d30dd6 0xe44176875d0402) (w 0x12743ef8a670a92 0x1b742b7855b0ae6 0x282069c6e90562 0x1bb434986cd0292)) (q (w 0x2ec374815f01a6 0x15cc2b7849d0ab6 0x2436c86e514ce 0x2ee00482788143) (w 0x2ec069c08d0dd9 0x1b7205dc0070dba 0x1f8c01040eb94ee 0x863a9839f1226)))) (q (q (q (w 0x33c05d86e901d6 0x1b942a480a10da2 0x1b72050c3910d9e 0x1a8205dc2b101a6) (w 0xa8435486370cda 0x1a405d80c71016 0x1bb415886dd06be 0x2843ed86cf0dca)) (q (w 0x23436e40bb8012 0x215c17a408d800e 0x33c0348a61113e 0x15241c8802081a7) (w 0x8406986dc8043 0x33c04686e902be 0x1b441ef86cf0da2 0x2843ed86ed0176))) (q (q (w 0x1b62050c6e50012 0x34e00480bb8482 0x3ae31383d50015 0x2436c80a10481) (w 0x28600486d90266 0x202a08fc3fb0dc9 0x31c034835f10e2 0x236003808d0dba)) (q (w 0x293c40284d50c81 0x1b741af82a70af2 0x52428082710e76 0x57c37586930d9a) (w 0x2343748185093e 0xf7400486d9023e 0x1bbc1f086d107ae 0x1b3c05080d30dda)))))) (q (q (q (q (q (w 0x1cb44fe408d8dca 0x6dc4c0411f86a6 0x1b72099c6dd0d9a 0x18c03f41419232) (w 0x52410888f880c7 0x12c02381330f16 0x11e15f86dd00d2 0x115422b84c90649)) (q (w 0xf4c1008037062a 0x79c06281211016 0x11c00580d9043e 0x1c1a38271077e) (w 0x140201bc5490722 0x18c36680478292 0x1b4437480090db2 0x1b440a086ef07c2))) (q (q (w 0x1dd2025c6ef07c2 0x1b6401b804b04e2 0x15d41f086d10012 0x152404680d307f6) (w 0x28437786e50d9e 0x9741368284806f 0x138408985d10e36 0x1a42a6811f0612)) (q (w 0x120c221824c8097 0x1fe017804b0dd6 0x115c1a483410a29 0xf4c100831508aa) (w 0x79c06281211016 0x1fc00580d9043e 0x1c1a386dd04e2 0x1bbc2a485750722)))) (q (q (q (w 0x1b34031814080ff 0x21fc0e440c5808e 0x1e92099c77d0226 0x143418485f10cde) (w 0x4cc06880cb09c2 0xbc02586eb031a 0x1832025c06902be 0x364090841d0696)) (q (w 0x844025800b010e 0xbac03186cd0292 0x1b9436782710aea 0x1cfc09082d28097) (w 0x1b741dd88b706d2 0x1ba406282710096 0x152401b871100fe 0xf5c1ee80090db2))) (q (q (w 0x15d41c883e10da2 0x1bbc04680d307f6 0xde37286cf0142 0x21f428181cd0101) (w 0x1a7c339826d04ba 0x127c1af85d70bb6 0xc2427081128097 0x18ec07983f90bb6)) (q (w 0x1a43da87c90f16 0x12c374406386be 0x3b408187eb01d6 0x12e37680f703f2) (w 0x17cc18a803b0dd1 0x19cc06380d10196 0x105c2168a610af2 0xafc02583e9082a))))) (q (q (q (q (w 0xee376835f00c6 0x174c07687dd0e89 0x1ba403088250622 0x3417383b505de) (w 0x1bb42a0803b0dba 0x1b441eb83dd0dde 0x11ca01dc6ef07c2 0x158c0fc8535009a)) (q (w 0xd1c14682711442 0x12e016859d0a82 0x12f415c81770329 0x157427583110126) (w 0x12c1468a210b1e 0xc52025c59d034a 0xb436e80691186 0x1a02031c3e10da2))) (q (q (w 0x1e2c33980f30146 0x344034842d0af2 0x1ba40af88c10196 0x1a41eb83dd00c6) (w 0xf84368802d0dba 0x2ac020808680c7 0x84402381f10122 0xd441b086cd0292)) (q (w 0x16f420a841700c6 0x2436c804b07d2 0x34c01d802d0dba 0x1bc41f086d10d9e) (w 0x1b9405086ef006e 0xe4448988b4806f 0x102c20782488077 0xe441a388b48083)))) (q (q (q (w 0xee020803a808f 0x1bc01b404b806e 0x18e208859f0cb2 0x1b64037c13701fd) (w 0x142203fc0370012 0x1a40fb83630116 0x16bc31b82f08103 0x20426681130bae)) (q (w 0x20603481f706c6 0xe441d080e51169 0x6143b786ea810f 0x12c374808707d2) (w 0x4dc37786f100fe 0x1bb401b80090db2 0x2436c806301a6 0x5341cb404b806e))) (q (q (w 0x1b6402585a700fe 0x1b6412180370012 0xf4418840098012 0x1f2a01bc9230772) (w 0x1b7436681b706c2 0x97413685f88097 0x1c4448c88b480c7 0x17c054407f8722)) (q (w 0x15fc12f81130066 0x1e8c339861d0bb6 0x1b6436e86ed06be 0x1f0a019c0090dca) (w 0xf602c8111007a 0x16e4244827d1451 0xcc06880cb007a 0x1e8c339861d0bb6)))))))) (q (q (q (q (q (q (q (w 0x1b9436c86dd0dda 0xac436840338012 0x1b640198261007b 0x22a2019c6cf0482) (w 0x3bc155405984de 0xa6c0868113039a 0x4ac339861d0bb6 0xa041fd877104be)) (q (w 0x21e36e84fd0012 0xaac2fc88050221 0x18742ed8783039a 0x97c12a812b0ce6) (w 0x32c14083fb0ee2 0x1b64004808701a2 0x21e36e84fd0dca 0x21c378832b0089))) (q (q (w 0x1b3c12080330db2 0xcc03e803c8067 0x1b5c36e40338482 0x1b440678021007b) (w 0xcc37286cf0012 0x224c35640878dda 0x1b741af8069007a 0xcc37286cf0012)) (q (w 0xf604382b10dda 0x16433987710de1 0x1b7403481130bb6 0x1b9401e80330012) (w 0x1b4401086cf019e 0x22ac3cd86f08043 0x15a42bb84ac80b3 0x16bc339826d04ba)))) (q (q (q (w 0x174c2eb85db0d66 0x121c08983ed07ee 0x1cda043c54d00d2 0x21c378859d051a) (w 0x1b7402c86ef0096 0xcc37286cf0012 0x12e010803d09fa 0x24641b481e70015)) (q (w 0x22dc03f8549006e 0x246413840378722 0x1b64025802d006e 0x1bc2016c021007a) (w 0x10bc45583530306 0x98c30d86730dde 0x121c08985d90bb6 0xac400486dd00d2))) (q (q (w 0xcc37286cf005a 0xe443f38021007a 0xb602080468043 0x1ba40af849f06f5) (w 0x2413786d1005a 0x1bb401081370dde 0x35a004c3910fce 0x1bc4208859f0cb2)) (q (w 0x8409b86ef0012 0x1bba004c6d90176 0xce09b802d84de 0x169c1cb814d00dd) (w 0x2601086d90012 0xb4401c403791c6 0x1d4c4f487ff0c4e 0xdc00480210722))))) (q (q (q (q (w 0x8621b8020806f 0x8437782630011 0x1b641218009806e 0x24d4004402191c6) (w 0x1d40cc40098042 0x2634375402182fa 0xe60db810a806f 0x4dc37589f50dc9)) (q (w 0xf600486e109ea 0xc7418b863508bd 0x2401b86e08083 0xd7c2da40378dba) (w 0x2437686e1008f 0x202025c6cf0dba 0x54436886cd019e 0x16637286d9029a))) (q (q (w 0x9742fc84070001 0x1c24351850704da 0x18ec31886390be6 0xc7418d831705e6) (w 0x637880090dc2 0x17f431282bb0b71 0x9b414181a90196 0x18dc364810f0ee6)) (q (w 0x195c32986550bb6 0xff41e280f513b6 0xcec137800107ca 0x1b84223846b00d2) (w 0x12c37686f10012 0x1b6401e86ef006e 0x1b7405d86ed0de2 0x1dac3d540378d9e)))) (q (q (q (w 0xf74319404b9476 0x1be2a683f307ae 0x1134428817b1489 0x19e434f86c90ff2) (w 0x193c32986550be6 0x200c2ff89db0cae 0x41f283fd078a 0x12c375854700de)) (q (w 0x127c137825d04da 0xdc374825b02be 0xf4377854d0676 0x1b3c36e80bb00d2) (w 0x2437086f10dda 0xc6c49640018db2 0xde2c88385063a 0xa7428e86550de9))) (q (q (w 0x12e1f982cb013a 0x1d6c38d87e1139d 0x190407085d30ba2 0xdc06783df0e1e) (w 0x11c40d1407587e6 0x1a0c34f81ad042a 0x1b1436386790a4e 0xf141ec88470d86)) (q (w 0x12c12080750aa6 0x1b9426786e9087e 0x13d409b86eb000e 0x1b8437886cf0dde) (w 0x3203ac6d90012 0xc5c496407f8aca 0x100c04e40818636 0xfaa043c54d0596)))))) (q (q (q (q (q (w 0xf0c040883503ca 0x127c21f808702be 0x133c03f86e9037a 0x159400486e10dd6) (w 0x2852043c6f10dda 0x1b82045c2cf00ae 0xfa404580090b56 0x1b342fa83810c52)) (q (w 0x193c34d8a1303a2 0x57c17580610bd6 0x1bc372826f0da2 0x1bc424f825d04da) (w 0x114a030c0090dc2 0x188433c89bd13fe 0x200c46485b70d86 0x18418184d50806))) (q (q (w 0x1ba424f825d04da 0x2ec043846b00fe 0x417580750a9a 0x1b8437886ed0d9e) (w 0x18ac1f140018012 0x1041e1840300c3 0x1b744fa82c5067a 0x202020c4cf0dc2)) (q (w 0xfcc030406f863a 0x98401b40618786 0x21340e78180806f 0x18742938683042a) (w 0x1b2c36186c5059a 0x154c1e28847013a 0x1bc0b18061006e 0x2942030c4cf087e)))) (q (q (q (w 0x100c04e829d0a3a 0x4c0cd406f8596 0x5fc2f986790ce2 0x211c2f486cb0d86) (w 0xdc0fa815f0aa6 0x1ba421f806f00c2 0x133c02082eb000e 0x1b8437784f50dd6)) (q (w 0x413186f10012 0x14744ea40018dda 0x66a01bc3f31036 0x243c4fc80130632) (w 0x19e433789a1042e 0x1b0c36485f30b7e 0x2ec0af80370d96 0x12c21f85f70d12))) (q (q (w 0x1b9436e80070dd2 0x1b8437786d9026e 0x10ac12740138012 0x334372403786ba) (w 0x1ba401b8013026e 0x1b9436e83f3000e 0x1b3c36c8137007a 0x13d437584cf0002)) (q (w 0x1bb400486e10dde 0x263436e40138de2 0x1bc437784f50dd6 0xde00486e10dda) (w 0x8f409289a90d21 0x101c32f802f0502 0x58c12a82610da2 0x1bc426780070dd2))))) (q (q (q (q (w 0x2437084f50dd6 0x4c37686ef006e 0xde20386e08027 0x29201ec0090de2) (w 0xc240d486cb0bb6 0x2ec034833b0e9e 0x1bb437886e1007a 0x9b412e80090dba)) (q (w 0xeda01ec0130d9e 0x16cc28084810162 0xa9436684cd0a8e 0x64439082bf058e) (w 0x90425488951402 0x17cc1ad830304ba 0x1a7c35b87850d7a 0x27ec372814d0d72))) (q (q (w 0x12942b486bb0cde 0x1b7437686f10a9a 0x9bc36880090dc2 0x436786eb0886) (w 0x114c0fd40418026 0xa8c38f8a2f1212 0x19ec34f80410dd2 0x1adc35c871b0f0a)) (q (w 0x12941ad85690d62 0x15343768001007a 0x1b3c36e86d90de2 0xf6009826d04ba) (w 0x344154861f00c5 0x904308845303a2 0x17cc2df867b0d3e 0x200435e86b70d72)))) (q (q (q (w 0x1b3c00686e9093e 0xbac378854d0aca 0x10600986ed0002 0x34429083af0b65) (w 0x18442268217143a 0x974120815f0472 0x1b84367800d0dd2 0x16fc35985650012)) (q (w 0x1a7c35b867b0d7a 0x10425285690d72 0x153437686d9007a 0xf600080130de2) (w 0x1ac4020c70906cd 0xf32025c0090dc2 0x43c32780c7022e 0x1a41c680f506ce))) (q (q (w 0x174433389fb00b2 0x1b442a382410082 0xe74374826f0886 0x436786dd0096) (w 0x1bac36c80130dda 0x1b8401e86f107fa 0x12c40040418012 0x15342b2800d0dd2)) (q (w 0x4367803d0082 0xf637686f10026 0x1b74004898d0dc1 0x183c00c899c8083) (w 0x10fc46d8887121e 0x159400686e9093e 0x282c20182eb0a9a 0x1ac435b871b0cf6))))))) (q (q (q (q (q (q (w 0x1ba200cc0090dc2 0x64025c39d001a 0x4c01e80410aca 0x6637686f10002) (w 0x211c36186b30095 0x1b8401e80410032 0x4c2b280010012 0x4c13186ed0de2)) (q (w 0x21e42c088e68003 0x1b941af8719093a 0x1bbc39886dd026e 0x1b6400085750dda) (w 0x6600482b48027 0x1b841af85b50481 0x1b7437686cf0012 0xb041aa8848807b))) (q (q (w 0x1a40f083e50666 0x9040a6829f0626 0xf4372859f06ca 0xa3413785670da2) (w 0x1b7436c86ed0dc2 0x1bac00986cf0012 0x89c4f9403d8002 0x1a42ed85f3021e)) (q (w 0x162c2af886a8083 0x141428584cd06c6 0x78407a80410d4a 0xa341208567053e) (w 0x1b94368859f029a 0x1b8401e83d707b6 0x2436e86d90dda 0x1bac29f80130d9e)))) (q (q (q (w 0x2b4366403d8002 0x4443e9850c8097 0x1b8202cc06903fe 0x1b441cc80090086) (w 0x10e00083e904de 0x1e1434f815d0481 0x19a4335866d0be6 0x1b941af84270ce6)) (q (w 0x42ba86ed0dc2 0x18636780090dba 0x1ba42d781910095 0x1a408781b90bae) (w 0x162025c6dd0dda 0x12c06880cb044e 0x18ec32b86a50e2a 0xa7c0f080f50082))) (q (q (w 0x1842cf8241029a 0x1b84021826f0da2 0xa3436780090dba 0xf400986d90002) (w 0x1b8419886e48027 0x1b7437686cf0012 0xdc410487f0807b 0x174401c810b02a2)) (q (w 0x1b4406780f5102e 0x1b7400486e1058a 0x150c2c6855f040e 0xa342cf858f099a) (w 0x163c4b486590db2 0x167c146846b0d9e 0x1b640008013007a 0x5441b8843a8073))))) (q (q (q (q (w 0xabc329863705b6 0x167c103803907d2 0x1b8416286cf007a 0x1b7437680130012) (w 0x293a009c6d90002 0x101201cc33706ae 0x188c3a7805703ca 0x13843b640398072)) (q (w 0x1c0c3f985c100ae 0xf5c1ee80f50072 0x6424f86cf05d6 0x1ba4136825d02be) (w 0x1b64009800d0482 0x1bac27a86ef0dda 0x253a01cc0090dc2 0x57c01c86a70cd2))) (q (q (w 0x34374849f0482 0x13d437780130db2 0x1bb400486e10dd6 0x1b3424f819c8073) (w 0x9040a886e9018e 0x1b3c1d1800d0092 0x13d437780130dda 0x167c00486e10dd6)) (q (w 0x1b6400080390dca 0xf647a870a8073 0x4dc43c81d5025d 0x1b642ba86ef0e62) (w 0x5944ce88868083 0x127c08685d30cf2 0x19f444240439466 0x10c065801701f6)))) (q (q (q (w 0x3d41fa8a33093e 0xbac37083d707ba 0x1bb42b2800d0dd2 0x400980390082) (w 0x35a006c0090d9e 0x1b942cf83a3029a 0x4c02086d9001a 0x902006c0090002)) (q (w 0x237415682f704d6 0x127c01e4017946e 0x2437080070dd2 0x1b8402080f50dda) (w 0x400680190012 0x63a006c0130d9e 0x163c188852909ee 0x167c14683731442))) (q (q (w 0x88c0828017040e 0xe8c024896f029a 0x34372859f040e 0x11ac0098009000e) (w 0x3600086d90072 0x1bac009c4f50089 0x5e00680090dc2 0x1bb400483310dc1)) (q (w 0x89408640398dba 0x195c32785db0a4e 0x16441e383c5046a 0xf61308a33087e) (w 0x1e542ed85bf0021 0x14941c6838f0ce6 0xf429188e50852 0x26bc474806a8023)))))) (q (q (q (q (q (w 0x1a7c3e381110182 0xb342ed85f30e12 0x19cc333866d08da 0xd744e48a4f0fe6) (w 0x1b8400c80110942 0x1ba417586ed0012 0x1b8407a8039000e 0x1b3c00b82630012)) (q (w 0x1cbc3724011801a 0x3402280010022 0x3609181aa8003 0x1b3c37589770175) (w 0x4600486dd0dc2 0xa3442083210dd1 0x1bc42ce804f09ca 0x1c2438a8781060a))) (q (q (w 0x174c2e882bf0eb6 0x2ec03487eb0e06 0x13f436e801108d6 0x1b3c07a86d90002) (w 0x4600486e107ea 0x1b3200bc3f50c0d 0x243c08e867f0a36 0x25ac3cf849d0516)) (q (w 0x1c542558a648073 0x1c24295890f14fa 0x174c2e8875b0cf2 0x1c34184403d82be) (w 0x2444378854d04a6 0x23c14587370b3a 0xe0c1088149015e 0x1be405280530d9a)))) (q (q (q (w 0xe4377803d0222 0x57c18680170da2 0x1bac01a86e9087e 0x1b3c07a86d90002) (w 0xbac00486e107ea 0x1c9200bc0bb0022 0x10f438d80790652 0x13a400640398ba2)) (q (w 0xc4404781c10a2a 0x5240f8832d015e 0x1b3418483830422 0x44437c80a500a6) (w 0xd4374870d0072 0x153413789110da2 0x296c377809f0de2 0x2ec00b846b09ea))) (q (q (w 0x13f41fa801105d6 0x1b8407a86d90002 0x1c02006c6cf0012 0x1b741628069080e) (w 0x2437080f50176 0xa341b540118d9e 0x42d380110de2 0x1bbc375826f0da2)) (q (w 0x3437286d9026e 0x1b3414484e68023 0x1bac00882110416 0x1b8407a86d90002) (w 0x3437286cf0012 0x1b92008c0bb0dba 0x5e36c800d0066 0x120c321823106d5))))) (q (q (q (q (w 0x234437440338b4e 0x1e0448285210066 0x1c2438a8367075a 0xafc160875b0cf2) (w 0x44438085d30ba2 0x4dc37780f50002 0x1a436c800d0dca 0x4436786dd0176)) (q (w 0x1bc420380170da2 0x285a019c0090dc2 0x1fbc22482c704da 0x1c242d7825d0762) (w 0xe603485d10bae 0x169c019828d053d 0x5c368814d0002 0xce00686e50db2))) (q (q (w 0x1ba41c580f90311 0x1c0401c8713057e 0x1bc409186f9080e 0x844100824b0d9a) (w 0x151c00b86d10066 0x2ec034801108d6 0x1b8407a80010dba 0x4dc37786cf0012)) (q (w 0x4636c800d0dca 0x400b89b10da1 0x4436c800d0dca 0x4fc0e98098801b) (w 0x27242c883c9027a 0x98c1fa82e50a5e 0xb842f086670b8a 0x170432b870900ca)))) (q (q (q (w 0x984382870303fe 0x1bac16280f507ea 0x1b9400486dd0dc2 0x1b8400986cf001a) (w 0x1f92008c00d0012 0x1b843778011080e 0x1b0451a40138012 0x1c042e0805f0196)) (q (w 0x1b3c00680f503fe 0xb1400080110b42 0x1b8437784f50dd6 0x4600986dd0012) (w 0x42009c65d10b9 0x245a008c00d04c6 0x2401b40178b42 0x6426586e48067))) (q (q (w 0x41f480330de2 0x238c00640198022 0xe14384883e8067 0x293431785d1087a) (w 0xde07a8a710502 0x17e450784db1491 0xe602d85b30b72 0x340198129006d)) (q (w 0x8c00486e10d9e 0x42201bc6ef0002 0x1b0c2ed86710072 0x15bc2a5880d0d96) (w 0xbc07a825f04aa 0x28dc00586cd0de2 0x1d0448c87ff103e 0xdc37280170b42))))))))) (q (q (q (q (q (q (q (w 0x1bac01a86e9087e 0x2437086ef09ea 0x44367800d0002 0x3413180330032) (w 0x138411a89cc802f 0x10f416687090ce6 0x44438085d10bb6 0xde02a80388067)) (q (w 0xc3c4e488330a55 0x49c32b86730cfe 0x50a01cc0cb02be 0x29f401886570bc2) (w 0x97c12a803700d6 0xe407a82810066 0x6417584f50dd6 0xd437480cb01a2))) (q (q (w 0x1bc40008011002e 0x3436780090dc2 0x15ba008c00d008a 0x1b9402287170b42) (w 0x31c00680010022 0x22ac0004011802e 0x600680450022 0x1d14006ca370995)) (q (w 0x1b6412180008023 0x6629c872a802f 0x1b7437680bd0de1 0x7d4457829a8063) (w 0xc412240338a9a 0x5a018c0170002 0x914000403584c2 0xd840f98738806f)))) (q (q (q (w 0x235c039800a8073 0xaf41d289c5072a 0x5cc17483cb00ce 0x4d409d8649011e) (w 0x1b340a288cb03b6 0x1b7437885470072 0x37c37080370062 0x2400b82630dde)) (q (w 0xc600080350da2 0xe143c7877f0ea9 0x4b4333866511f6 0xc437582810de6) (w 0x5c36e803504c6 0xc600486e10de2 0x16a4288850f14d1 0x2c330857105ae))) (q (q (w 0x246432d853311ae 0x1bbc36889330ffe 0x108c000826304c2 0xc60188017052e) (w 0x1b8436e83f50039 0x11400b80370012 0x22ac022401d802e 0x7401ac0170062)) (q (w 0xa840138570803b 0x98436880df14da 0xdc13186ef0aae 0xc400080070dd2) (w 0x5a003c01d002e 0xd4003401791c6 0xc7c1b88388800f 0x1bba00ec43b131e))))) (q (q (q (q (w 0x101c0808033004a 0x1b7400380370502 0x1b6400486e10de2 0x2637680010486) (w 0x1142cb81b30039 0x90c36c8017028e 0x1c37280010012 0x40a7807c8013)) (q (w 0xb200ec0070dca 0x24368801d069a 0x11200ec0070dca 0x2412186d9069a) (w 0x1c372801d028e 0x4dc36c40098002 0x192403d401d8dde 0x51c48c87ff01be))) (q (q (w 0x1b940008009002e 0xdb41884001800e 0x263458428800f 0x5e1ee83590f11) (w 0x18fa012c3f7023d 0x29642e788570b0a 0x1e1bb8006804f 0x2112016c3dd0325)) (q (w 0x411f4027804e 0xce00081148063 0x39c3d3853b0459 0x1c5c2b840358002) (w 0xf601886ce806f 0x72c1a8820d0a29 0x4e427783fb0f3a 0x11742a5855b0622)))) (q (q (q (w 0x259c231822d056e 0x1b6407384090ae2 0x257c37884b3007a 0x410c801f0dde) (w 0x8341a8801a8083 0x156c15b879d0622 0x15c4405854b0ab2 0x1b344af86f10966)) (q (w 0xcc01881550072 0x7c36e86d90846 0x118c020895f0de2 0x6e00086ef0432) (w 0x16bc3398021004d 0x175c2ed87690e36 0x31c00d40218ba2 0x10436880210226))) (q (q (w 0x257c07186f10dd6 0x1b6401980690dde 0x400f86dd007a 0x133c09888f28037) (w 0x861af81f502ce 0x1b4401080830dd5 0x108c2ba85a90f32 0x7c36e86ed0db2)) (q (w 0x11641d240218002 0x31c10c89ab045a 0x1b741c886eb02ce 0x1bc40418001003e) (w 0x1bbc00d86ed0042 0x401e80330db2 0x6c01d86e48037 0x86000823a8037)))))) (q (q (q (q (q (w 0x39c01b401b8036 0x1c7408940278002 0x19cc30e85db1316 0xfcc0ff8339111e) (w 0x9c368802300d2 0x400f86dd0966 0xde02386ec8047 0x1b3c00f86dd0046)) (q (w 0x1bbc00d86e10062 0x8e00080330db2 0x1bbc011895b0dc9 0x14140da82fa8073) (w 0x37426783fd0d3a 0x111c04186eb067a 0x4034833b03ea 0x7c36e801b0dc2))) (q (q (w 0xe437680310d9e 0x1f9400086d90066 0x8e37780230dca 0x90401b829704f1) (w 0x1b8401181370dca 0x1b3c377801f0dba 0x6e000801b0062 0x9642ee80b7069d)) (q (w 0x13ec1ee83d7005a 0x942a683fb0502 0x1b7404186eb0a9a 0x7c01d86e50036) (w 0x6c37082690002 0x96451287928047 0x18640f581ef0f4a 0x17c42d786390cde)))) (q (q (q (w 0x9c44b2817b032e 0x1a401a815902e2 0x7c01e86dd0066 0xa4c00d803b0dca) (w 0x4073821908c6 0x8c378801b1162 0x8ec36c40238dc2 0x8e0008023006f)) (q (w 0x1a404189750dd5 0x1b74011803d0066 0xca01cc001003e 0x8c162803d0ece) (w 0x20c375801f0dba 0x18dc009403b8002 0x26542e885d704e6 0x5bc25b82c501ea))) (q (q (w 0x150c16e859b050e 0xcc034803b0de2 0x1b7401182c5007a 0x1b9404186eb003e) (w 0x8b2009c0010072 0x9a436880e7048e 0x6c00986ed03ea 0x1b7401980690432)) (q (w 0x401e801f0046 0x1e9a009c001006e 0xd3c184401b8002 0x942b0801709b6) (w 0x1534162806912fe 0x7e000822c802f 0x36a011c00101cd 0x407440258002))))) (q (q (q (q (w 0xe6000822a806f 0x107a01dc0010431 0x400140418002 0x10e00080d48007) (w 0x1542022c0010f31 0x428940478002 0x600084788097 0x2a027c1f50f05)) (q (w 0xca012c025006e 0x4c01886cf0086 0xac0ba40378dca 0x15600986e88057) (w 0x9c01a84bb02e9 0xaa02cc0131232 0x9c01a83a70976 0x38432040278026))) (q (q (w 0x17e2004c9c90012 0x22015c27f04f6 0x1c6c2ea866f0eaa 0x184c30b861b0362) (w 0x160c12b85f91316 0x994015826507e6 0x9a004c3f30672 0x1bbc00486d10046)) (q (w 0xf436c86ed006e 0x26b422840278066 0x16cc1d5805d0a42 0x26bc216832f02b2) (w 0x1d3c00f85f903be 0x176c33c86510cde 0x1b241eb82590ace 0x1f3c36586c30d8a)))) (q (q (q (w 0x99c1f9870d0df6 0x8c01d82810a9a 0xbac37482690da2 0x147c0d4402b8026) (w 0xd3c016801880b7 0x1a400b80bf04b2 0x99c02d802b0dba 0x1b6401b854d07e6)) (q (w 0x840138033007a 0x11400486d0802f 0x1b64019803d0dde 0x15d400b84fd0b52) (w 0xd5c3a54009806e 0x99c12c874f09aa 0x1b640fa870d0436 0xcc02a849f1006))) (q (q (w 0x153400b803707e6 0x2637280210012 0x1bba00bc0250c89 0x663708009086e) (w 0x9a4013c0210db1 0x1b8400c80470da2 0x21a404d40198dda 0x140a98203012a)) (q (w 0x10ec51a89970082 0xdfc2d08741002e 0x1413486ee800b 0xe2c42a40058da2) (w 0x1402c801b0dde 0x2435a85d11406 0x8436c80f5020e 0x1bb400c803d0066))))))) (q (q (q (q (q (q (w 0xe440208742800b 0x1ba4019823d0dd6 0x1b643708013000a 0x8f437540198042) (w 0x14019801d0dd2 0xeca00dc0130012 0xa3c44e81191386 0x1c2438d85ed027e)) (q (w 0x135430986170bbe 0xa0407a8125009e 0x140fa8019080e 0x1b44017801b08d6) (w 0x13f41758001002e 0x1bbc01886cf0dd2 0x140198009003a 0x3d406140018026))) (q (q (w 0x436e80690032 0xc4367803303ea 0x60028009003a 0x6400281f50ec9) (w 0x601380330002 0x22a437640058de2 0x23ec19a87c08013 0xf742f08667027a)) (q (w 0xeb44ea86570e12 0x10c1fa80f51222 0xe3c05a80130066 0x1be452680c10006) (w 0x3d4002800903be 0x4c019803d0086 0x27241978084802f 0x1c1412c88fb03de)))) (q (q (q (w 0x176c384861b0ce6 0xfd400b85d10bb2 0x14004803d0086 0x22c409480130066) (w 0x9c37280050012 0x5e01180108013 0xc8a006c2ad0019 0xe451b8587041a)) (q (w 0x13426582910526 0x94038800d103a 0xe8c00b81530022 0xec01e81070b36) (w 0xa5c00480050a86 0x2636e80270dda 0x7bc1de81e30f25 0x186c339815b04b2))) (q (q (w 0x17642ed83590b5e 0x271c2da80bf0bae 0x10c03486e90dde 0x22ac37280130066) (w 0x9c0028009007a 0x7841ba400d8dda 0x1bac07a83268023 0x1ba445586ef00d2)) (q (w 0x5e00080130066 0x62c40480110ad5 0x14c429987d502f6 0x163c50f831107d2) (w 0x139401d859b001e 0x1b32007c033043a 0x8c07e801f12f2 0x1bbc01d88b10066))))) (q (q (q (q (w 0x14401240119156 0x22400f817b0466 0x78410681d71012 0x50c1ba82bf012e) (w 0x441f48a3705ba 0x3c13b82910526 0x175c2ef87090b5e 0x139407a89c70ba2)) (q (w 0xbac03b86e1002e 0x2401e8069020e 0xec00680050b36 0x2637680270066) (w 0x1b6c36f80290dcd 0x3601980130086 0xacc1568a390015 0x21a400382ff0602))) (q (q (w 0x9ac02587fd0726 0xcc2a18557088a 0x6fc0ba40078026 0xcc01a89190ae2) (w 0x272408d400b8026 0x19bc070813f040a 0x186c06485df0baa 0xa6c3ec86130c2e)) (q (w 0xcc07a83f503ea 0x202401f8702801f 0x4601980f504ca 0xe6c21c834b014d) (w 0xc2c16a84f106da 0x21141ab8a6a802f 0x1fa40638a710b82 0x440298057002e)))) (q (q (q (w 0x554007827704fa 0x1a14366800708d6 0xa5c27e83f501ea 0x1b44372810703ea) (w 0x1bbc01985570016 0x2401e8005001a 0x10140ac801e800f 0x1b72005c03303ea)) (q (w 0x177c0594007800e 0xa6c3ec86130006 0x3d41fa800903ea 0x3601980130086) (w 0x23ea007c34f0ed9 0x9f4007887d0f7e 0x2c02b805d001a 0x9a401d81f501ea))) (q (q (w 0x2424f80430436 0x1b4401180130066 0xf400386e904d2 0x1bba003c6e50026) (w 0x3600086f10e5e 0x8c458400f800e 0x3c27e86f10092 0x1b7400080070012)) (q (w 0x4c02186e48003 0x4c400140078066 0x44c3d180f1002a 0x175c33681df0222) (w 0x1a400481f500da 0x15437280330002 0x1b82001c03d000e 0x1600180050172)))))) (w 0xec01180f50015 0x1a4002800d1162 0xc0008009007a 0x270066))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h27 h28 h30 h44 h52 h58 h59 h64 h79 h92 h106 h108 h110 h122 h124 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3978 u60 60) u79 79) u124 124)
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u91 := (R (R (R Z4062 u27 27) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2740301 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1217,(R u15 Z2398 15),Z3545⟩,⟨Z185,(R u15 Z1563 15),Z2646,Z3784⟩,⟨(R u91 Z554 91),(R Z1870 u108 108),Z2875,(R u91 Z554 91)⟩,⟨(R (R Z957 u17 17) u27 27),Z2055,Z3246,(R (R Z957 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1280 121),(R Z2434 u79 79),Z3632⟩,⟨(R (R Z352 u69 69) u79 79),Z1712,Z2765,Z3830⟩,⟨Z651,(R u101 Z1934 101),(R u57 Z2926 57),Z651⟩,⟨(R u21 Z1044 21),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3304,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z115 65),(R u92 (R u91 Z1425 91) 92),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3665⟩,⟨(R u65 Z446 65),Z1770,Z2797,Z3881⟩,⟨(R (R u15 Z748 15) u16 16),(R u101 Z1986 101),(R u121 Z3037 121),(R (R u15 Z748 15) u16 16)⟩,⟨(R u85 Z1112 85),Z2276,Z3341,(R u85 Z1112 85)⟩⟩,⟨⟨Z157,(R u30 Z1512 30),(R Z2588 u122 122),Z3747⟩,⟨(R u106 Z500 106),Z1810,(R Z2830 u53 53),(R (R Z4130 u60 60) u124 124)⟩,⟨Z899,Z2029,(R u121 Z3150 121),Z899⟩,⟨Z1182,Z2345,Z3467,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1222,(R u15 Z2402 15),Z3569⟩,⟨Z192,Z1583,Z2679,Z3810⟩,⟨(R (R Z586 u16 16) u28 28),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2884 u52 52) u64 64),(R (R Z586 u16 16) u28 28)⟩,⟨Z972,Z2060,Z3258,Z972⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1312 u28 28) u58 58),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3644⟩,⟨Z402,(R (R Z1734 u33 33) u42 42),Z2769,Z3854⟩,⟨Z671,(R u101 Z1941 101),(R u121 Z2935 121),Z671⟩,⟨(R u85 Z1066 85),Z2170,(R Z3315 u124 124),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u30 (R u21 Z1455 21) 30),Z2560,Z3680⟩,⟨Z460,Z1775,(R Z2803 u117 117),Z3885⟩,⟨Z817,(R u101 Z1998 101),(R u121 (R u91 Z3041 91) 121),Z817⟩,⟨(R u21 Z1131 21),(R u37 Z2285 37),Z3395,(R u21 Z1131 21)⟩⟩,⟨⟨Z161,(R u30 Z1516 30),(R Z2593 u122 122),Z3759⟩,⟨(R u106 Z505 106),(R Z1817 u97 97),Z2839,(R (R Z4145 u60 60) u124 124)⟩,⟨Z922,Z2042,(R (R Z3179 u58 58) u64 64),Z922⟩,⟨Z1191,Z2382,Z3508,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1228,Z2414,Z3613⟩,⟨Z288,(R u91 Z1592 91),Z2689,Z3821⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2899,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z989,(R u121 (R u106 Z2093 106) 121),Z3262,Z989⟩⟩,⟨⟨(R u1 Z89 1),(R u92 (R u91 Z1372 91) 92),(R (R Z2482 u108 108) u110 110),Z3652⟩,⟨Z406,(R u106 Z1752 106),(R Z2778 u53 53),Z3873⟩,⟨(R u30 Z690 30),(R u37 Z1960 37),(R u121 Z2939 121),(R u30 Z690 30)⟩,⟨(R u21 Z1080 21),(R (R Z2195 u44 44) u59 59),Z3319,(R u21 Z1080 21)⟩⟩,⟨⟨Z139,(R u85 Z1493 85),(R Z2566 u58 58),Z3719⟩,⟨Z473,(R Z1791 u33 33),Z2812,(R (R Z3958 u60 60) u124 124)⟩,⟨Z823,Z2011,(R u57 Z3112 57),Z823⟩,⟨(R u21 Z1142 21),(R u101 Z2317 101),Z3432,(R u21 Z1142 21)⟩⟩,⟨⟨Z174,(R u30 Z1520 30),(R (R Z2616 u52 52) u59 59),Z3763⟩,⟨Z516,(R (R Z1843 u44 44) u52 52),Z2849,(R (R Z4166 u60 60) u124 124)⟩,⟨Z929,Z2046,(R (R (R Z3209 u94 94) u110 110) u122 122),Z929⟩,⟨Z1197,Z2387,Z3514,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 (R u91 Z1265 91) 121),(R Z2430 u79 79),Z3617⟩,⟨(R Z323 u5 5),(R u30 Z1608 30),(R Z2698 u124 124),Z3826⟩,⟨(R u15 Z619 15),(R u37 Z1908 37),Z2910,(R u15 Z619 15)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u121 Z2106 121),Z3294,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z99 1),(R u91 Z1393 91),(R Z2486 u108 108),Z3658⟩,⟨(R u65 Z434 65),(R u106 Z1756 106),Z2793,Z3877⟩,⟨(R (R Z722 u94 94) u110 110),(R u37 Z1971 37),(R u121 Z2943 121),(R (R Z722 u94 94) u110 110)⟩,⟨(R u85 Z1105 85),(R Z2219 u108 108),Z3325,(R u85 Z1105 85)⟩⟩,⟨⟨Z150,(R u30 Z1504 30),Z2577,Z3733⟩,⟨(R u106 Z492 106),Z1799,Z2823,(R (R Z4076 u60 60) u124 124)⟩,⟨Z883,Z2022,(R u121 Z3137 121),Z883⟩,⟨(R u85 Z1159 85),Z2333,Z3437,(R u85 Z1159 85)⟩⟩,⟨⟨Z180,(R u15 Z1556 15),Z2642,Z3776⟩,⟨(R u15 Z525 15),(R Z1866 u108 108),(R Z2855 u117 117),(R u15 Z525 15)⟩,⟨(R Z934 u81 81),Z2051,(R (R Z3233 u59 59) u64 64),(R Z934 u81 81)⟩,⟨Z1202,(R u15 Z2391 15),Z3521,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1218,Z2399,Z3546⟩,⟨Z186,(R u15 Z1569 15),Z2674,Z3787⟩,⟨(R u91 Z558 91),(R u37 Z1873 37),(R (R Z2880 u52 52) u64 64),(R u91 Z558 91)⟩,⟨(R (R Z962 u17 17) u27 27),Z2056,Z3251,(R (R Z962 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z67 65),Z1288,Z2435,Z3635⟩,⟨Z353,Z1724,Z2766,Z3831⟩,⟨Z654,(R u101 Z1935 101),(R u57 Z2927 57),Z654⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3305,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z116 65),(R u92 (R u91 Z1426 91) 92),(R u121 Z2516 121),Z3666⟩,⟨(R u65 Z447 65),Z1771,Z2798,Z3882⟩,⟨(R (R u15 Z749 15) u16 16),(R u101 Z1987 101),(R u121 (R u91 Z3038 91) 121),(R (R u15 Z749 15) u16 16)⟩,⟨(R Z1128 u94 94),(R u37 Z2278 37),Z3351,(R Z1128 u94 94)⟩⟩,⟨⟨Z158,(R u30 Z1513 30),(R Z2589 u122 122),Z3749⟩,⟨(R u106 Z501 106),Z1811,(R Z2832 u53 53),Z4132⟩,⟨Z901,Z2030,(R Z3155 u117 117),Z901⟩,⟨Z1187,(R Z2350 u42 42),Z3495,Z1187⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1223,Z2409,Z3570⟩,⟨Z193,(R u91 Z1584 91),Z2680,Z3816⟩,⟨(R (R Z587 u16 16) u44 44),(R u101 Z1889 101),(R (R Z2885 u52 52) u64 64),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z980 91),Z2064,Z3259,(R u91 Z980 91)⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1328 92),(R (R Z2459 u16 16) u64 64),Z3645⟩,⟨Z403,(R (R Z1737 u33 33) u42 42),Z2770,Z3861⟩,⟨(R u30 Z677 30),(R Z1957 u110 110),(R u121 Z2936 121),(R u30 Z677 30)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2191 u44 44) u59 59),(R Z3316 u124 124),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z127 65),(R u30 (R u21 Z1456 21) 30),(R (R Z2562 u52 52) u58 58),Z3689⟩,⟨Z462,Z1782,(R Z2804 u117 117),Z3886⟩,⟨Z818,(R u101 Z1999 101),Z3105,Z818⟩,⟨(R u21 Z1132 21),(R u37 Z2287 37),Z3399,(R u21 Z1132 21)⟩⟩,⟨⟨Z164,(R u30 Z1517 30),Z2594,Z3760⟩,⟨Z506,Z1818,Z2840,(R (R Z4151 u60 60) u124 124)⟩,⟨Z924,Z2043,(R (R Z3205 u110 110) u122 122),Z924⟩,⟨Z1193,Z2383,Z3509,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1235,Z2416,Z3614⟩,⟨Z293,(R u91 Z1597 91),(R Z2694 u124 124),Z3823⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1905,Z2907,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z990,(R u121 (R u106 Z2096 106) 121),Z3263,Z990⟩⟩,⟨⟨(R u1 Z90 1),(R u92 (R u91 Z1373 91) 92),(R (R Z2483 u108 108) u110 110),Z3653⟩,⟨(R u1 Z408 1),(R u106 Z1753 106),Z2790,Z3874⟩,⟨(R u30 Z691 30),(R u37 Z1961 37),(R u121 Z2940 121),(R u30 Z691 30)⟩,⟨(R u21 Z1083 21),(R Z2196 u59 59),Z3321,(R u21 Z1083 21)⟩⟩,⟨⟨Z141,(R Z1496 u94 94),(R (R Z2567 u52 52) u58 58),Z3721⟩,⟨(R Z481 u42 42),Z1796,Z2813,Z3959⟩,⟨(R Z824 u79 79),Z2016,(R u57 Z3117 57),(R Z824 u79 79)⟩,⟨(R u21 Z1143 21),(R u101 Z2322 101),Z3433,(R u21 Z1143 21)⟩⟩,⟨⟨Z176,(R u30 Z1524 30),(R (R Z2618 u52 52) u59 59),Z3764⟩,⟨(R u15 Z517 15),(R (R Z1844 u44 44) u52 52),Z2850,(R u15 Z517 15)⟩,⟨(R Z930 u81 81),Z2048,(R (R (R Z3210 u94 94) u110 110) u122 122),(R Z930 u81 81)⟩,⟨Z1199,Z2388,Z3515,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z1271 121),(R Z2431 u79 79),Z3618⟩,⟨Z332,(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2699 u124 124),Z3827⟩,⟨(R u15 Z622 15),(R u37 Z1910 37),(R u57 Z2923 57),(R u15 Z622 15)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u121 Z2109 121),Z3298,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z102 1),(R u92 (R u91 Z1421 91) 92),(R (R Z2487 u108 108) u110 110),Z3660⟩,⟨(R u65 Z437 65),(R u106 Z1758 106),Z2794,Z3878⟩,⟨(R (R Z723 u94 94) u110 110),(R u37 Z1974 37),(R u121 Z2944 121),(R (R Z723 u94 94) u110 110)⟩,⟨(R u85 Z1106 85),(R Z2220 u108 108),Z3327,(R u85 Z1106 85)⟩⟩,⟨⟨Z152,(R u30 Z1506 30),Z2580,Z3735⟩,⟨(R u106 Z495 106),Z1800,Z2824,Z4105⟩,⟨Z896,Z2023,(R u121 Z3138 121),Z896⟩,⟨(R u85 Z1170 85),Z2339,Z3439,(R u85 Z1170 85)⟩⟩,⟨⟨Z182,Z1557,Z2643,Z3778⟩,⟨(R u15 Z530 15),Z1867,(R Z2856 u117 117),(R u15 Z530 15)⟩,⟨Z936,Z2052,(R (R Z3234 u59 59) u64 64),Z936⟩,⟨Z1203,(R u15 Z2392 15),Z3522,Z1203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1220,(R u15 Z2400 15),Z3563⟩,⟨Z187,(R u15 Z1573 15),Z2676,Z3789⟩,⟨(R Z560 u79 79),(R u37 Z1875 37),(R (R Z2881 u52 52) u64 64),(R Z560 u79 79)⟩,⟨Z969,Z2057,Z3252,Z969⟩⟩,⟨⟨(R u65 Z68 65),(R u30 Z1294 30),Z2437,Z3639⟩,⟨(R Z379 u16 16),Z1725,Z2767,Z3832⟩,⟨(R (R Z666 u69 69) u79 79),(R u101 Z1937 101),(R u57 Z2928 57),(R (R Z666 u69 69) u79 79)⟩,⟨(R u85 Z1060 85),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3306,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u92 (R u91 Z1428 91) 92),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3668⟩,⟨Z455,Z1773,Z2799,Z3883⟩,⟨Z814,(R u101 Z1995 101),(R u121 Z3039 121),Z814⟩,⟨Z1129,(R u37 Z2281 37),Z3384,Z1129⟩⟩,⟨⟨Z159,(R u30 Z1514 30),(R Z2591 u122 122),Z3756⟩,⟨(R u106 Z503 106),(R Z1813 u97 97),Z2837,(R (R Z4138 u60 60) u124 124)⟩,⟨Z903,Z2031,Z3158,Z903⟩,⟨Z1189,(R Z2351 u42 42),Z3500,Z1189⟩⟩⟩,⟨⟨⟨Z35,Z1224,Z2411,Z3598⟩,⟨Z284,(R u91 Z1586 91),Z2683,Z3817⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u101 Z1891 101),Z2887,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u91 Z982 91),(R u57 Z2076 57),Z3260,(R u91 Z982 91)⟩⟩,⟨⟨Z87,(R (R Z1339 u94 94) u122 122),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3649⟩,⟨Z404,(R u106 Z1749 106),(R Z2776 u53 53),Z3866⟩,⟨(R u30 Z681 30),Z1958,(R u121 Z2937 121),(R u30 Z681 30)⟩,⟨(R u21 Z1077 21),(R (R Z2193 u44 44) u59 59),Z3317,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1488 85),(R (R Z2563 u52 52) u58 58),Z3716⟩,⟨Z470,Z1785,Z2806,(R (R Z3915 u60 60) u124 124)⟩,⟨Z819,(R u101 Z2000 101),(R u57 Z3106 57),Z819⟩,⟨(R u21 Z1133 21),Z2299,Z3412,(R u21 Z1133 21)⟩⟩,⟨⟨Z172,(R u30 Z1518 30),Z2613,Z3761⟩,⟨Z512,(R (R Z1839 u44 44) u52 52),Z2841,(R (R Z4162 u60 60) u124 124)⟩,⟨Z925,Z2044,(R (R Z3206 u94 94) u122 122),Z925⟩,⟨Z1195,Z2385,Z3510,Z1195⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1242 57),Z2420,Z3615⟩,⟨(R Z298 u69 69),(R Z1603 u79 79),(R Z2695 u124 124),Z3824⟩,⟨(R Z613 u108 108),(R u37 Z1906 37),Z2908,(R Z613 u108 108)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u121 (R u106 Z2100 106) 121),Z3292,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z91 1),(R u92 (R u91 Z1375 91) 92),(R (R Z2484 u108 108) u110 110),Z3654⟩,⟨(R u1 Z411 1),Z1754,Z2791,Z3875⟩,⟨(R (R Z720 u94 94) u110 110),(R u37 Z1962 37),(R u121 Z2941 121),(R (R Z720 u94 94) u110 110)⟩,⟨(R u30 (R u21 Z1085 21) 30),(R Z2217 u108 108),Z3322,(R u30 (R u21 Z1085 21) 30)⟩⟩,⟨⟨Z146,(R u30 Z1501 30),Z2570,Z3722⟩,⟨(R Z484 u42 42),Z1797,Z2814,(R (R Z4031 u60 60) u124 124)⟩,⟨(R Z826 u79 79),Z2017,(R u57 Z3118 57),(R Z826 u79 79)⟩,⟨(R u21 Z1144 21),(R Z2325 u110 110),Z3434,(R u21 Z1144 21)⟩⟩,⟨⟨Z177,(R u30 Z1525 30),Z2639,Z3765⟩,⟨(R u15 Z519 15),Z1863,Z2851,(R u15 Z519 15)⟩,⟨(R Z932 u81 81),Z2049,Z3211,(R Z932 u81 81)⟩,⟨Z1200,(R u15 Z2389 15),Z3517,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 (R u91 Z1274 91) 121),(R Z2432 u79 79),Z3619⟩,⟨Z336,(R u92 Z1651 92),Z2753,Z3828⟩,⟨(R Z643 u5 5),(R u37 Z1913 37),(R u57 Z2924 57),(R Z643 u5 5)⟩,⟨(R u92 Z1030 92),(R u106 Z2152 106),Z3299,(R u92 Z1030 92)⟩⟩,⟨⟨(R u1 Z103 1),(R u92 (R u91 Z1422 91) 92),Z2488,Z3661⟩,⟨(R u65 Z440 65),(R Z1761 u97 97),Z2795,Z3879⟩,⟨(R (R u15 Z746 15) u16 16),Z1983,(R (R u121 Z2945 121) u122 122),(R (R u15 Z746 15) u16 16)⟩,⟨(R u85 Z1108 85),(R Z2221 u108 108),Z3328,(R u85 Z1108 85)⟩⟩,⟨⟨Z155,(R u30 Z1507 30),Z2583,Z3742⟩,⟨Z496,Z1801,Z2826,(R (R Z4111 u60 60) u124 124)⟩,⟨Z897,Z2025,(R u121 Z3143 121),Z897⟩,⟨(R u85 Z1171 85),Z2343,Z3449,(R u85 Z1171 85)⟩⟩,⟨⟨Z183,(R u15 Z1561 15),Z2644,Z3782⟩,⟨(R u91 Z541 91),(R Z1868 u108 108),Z2859,(R u91 Z541 91)⟩,⟨Z943,Z2053,(R (R Z3236 u59 59) u64 64),Z943⟩,⟨Z1205,Z2394,Z3524,Z1205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1221,(R u15 Z2401 15),Z3564⟩,⟨Z191,(R u91 Z1580 91),Z2677,Z3791⟩,⟨Z565,(R u37 Z1879 37),(R Z2882 u52 52),Z565⟩,⟨(R u91 Z971 91),Z2058,Z3257,(R u91 Z971 91)⟩⟩,⟨⟨(R u65 Z69 65),(R u30 Z1305 30),(R (R Z2456 u44 44) u64 64),Z3641⟩,⟨Z401,Z1728,Z2768,Z3835⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1938 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1062 85),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3310,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R u92 Z1446 92) u124 124),Z2541,Z3670⟩,⟨Z459,Z1774,(R Z2802 u117 117),Z3884⟩,⟨Z816,(R u101 Z1996 101),(R u121 (R u91 Z3040 91) 121),Z816⟩,⟨(R u21 Z1130 21),(R u37 Z2284 37),Z3388,(R u21 Z1130 21)⟩⟩,⟨⟨Z160,(R u30 Z1515 30),(R Z2592 u122 122),Z3758⟩,⟨(R u106 Z504 106),(R Z1814 u97 97),Z2838,Z4139⟩,⟨(R Z908 u17 17),Z2034,(R u30 Z3178 30),(R Z908 u17 17)⟩,⟨Z1190,(R Z2354 u42 42),Z3501,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1227,Z2413,Z3602⟩,⟨Z287,Z1588,Z2685,Z3820⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1895 101),Z2896,(R (R Z589 u28 28) u44 44)⟩,⟨(R Z985 u81 81),(R u57 Z2080 57),Z3261,(R Z985 u81 81)⟩⟩,⟨⟨Z88,(R u92 (R u91 Z1369 91) 92),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3651⟩,⟨Z405,Z1750,(R Z2777 u53 53),Z3868⟩,⟨(R u30 Z688 30),(R u37 Z1959 37),(R u121 Z2938 121),(R u30 Z688 30)⟩,⟨(R u30 (R u21 Z1078 21) 30),(R (R Z2194 u44 44) u59 59),Z3318,(R u30 (R u21 Z1078 21) 30)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1490 85),(R (R Z2565 u52 52) u58 58),Z3718⟩,⟨Z471,(R Z1788 u33 33),Z2811,(R (R Z3937 u60 60) u124 124)⟩,⟨Z822,Z2009,(R u57 Z3111 57),Z822⟩,⟨(R u21 Z1140 21),(R u101 Z2316 101),Z3417,(R u21 Z1140 21)⟩⟩,⟨⟨Z173,(R u30 Z1519 30),(R (R Z2615 u52 52) u59 59),Z3762⟩,⟨(R u15 Z513 15),(R (R Z1842 u44 44) u52 52),Z2842,(R (R Z4165 u60 60) u124 124)⟩,⟨Z927,Z2045,(R (R (R Z3207 u94 94) u110 110) u122 122),Z927⟩,⟨Z1196,(R u15 Z2386 15),Z3512,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1245 57),Z2425,Z3616⟩,⟨Z300,Z1606,(R Z2697 u124 124),Z3825⟩,⟨Z618,(R u37 Z1907 37),Z2909,Z618⟩,⟨(R (R Z1013 u28 28) u52 52),(R u121 Z2102 121),Z3293,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z92 1),(R u91 Z1379 91),(R Z2485 u110 110),Z3656⟩,⟨(R u1 Z417 1),(R u106 Z1755 106),Z2792,Z3876⟩,⟨(R (R Z721 u94 94) u110 110),(R u37 Z1970 37),(R u121 Z2942 121),(R (R Z721 u94 94) u110 110)⟩,⟨(R u85 Z1103 85),(R Z2218 u108 108),Z3323,(R u85 Z1103 85)⟩⟩,⟨⟨Z149,(R u30 Z1503 30),Z2573,Z3724⟩,⟨(R u106 Z489 106),Z1798,Z2815,(R (R Z4047 u60 60) u124 124)⟩,⟨(R Z828 u79 79),Z2019,(R u121 Z3132 121),(R Z828 u79 79)⟩,⟨(R u85 Z1157 85),Z2332,Z3436,(R u85 Z1157 85)⟩⟩,⟨⟨Z179,Z1553,Z2641,Z3775⟩,⟨Z521,(R Z1865 u108 108),Z2852,Z521⟩,⟨(R Z933 u81 81),Z2050,(R (R Z3232 u59 59) u64 64),(R Z933 u81 81)⟩,⟨Z1201,Z2390,Z3519,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 (R u91 Z1277 91) 121),(R Z2433 u79 79),Z3620⟩,⟨Z345,(R Z1656 u94 94),Z2764,Z3829⟩,⟨Z650,(R u101 Z1932 101),(R u57 Z2925 57),Z650⟩,⟨Z1038,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3300,Z1038⟩⟩,⟨⟨(R u1 Z104 1),(R u92 (R u91 Z1423 91) 92),(R u57 Z2490 57),Z3663⟩,⟨(R u65 Z441 65),Z1765,Z2796,Z3880⟩,⟨(R (R u15 Z747 15) u16 16),(R u101 Z1985 101),(R u121 Z3036 121),(R (R u15 Z747 15) u16 16)⟩,⟨(R u85 Z1109 85),Z2222,Z3339,(R u85 Z1109 85)⟩⟩,⟨⟨Z156,(R u30 Z1511 30),Z2586,Z3746⟩,⟨(R u106 Z498 106),Z1808,(R Z2829 u53 53),Z4124⟩,⟨Z898,Z2028,(R u121 Z3144 121),Z898⟩,⟨Z1180,Z2344,Z3460,Z1180⟩⟩,⟨⟨Z184,Z1562,Z2645,Z3783⟩,⟨(R u91 Z546 91),(R Z1869 u108 108),Z2863,(R u91 Z546 91)⟩,⟨Z946,Z2054,Z3245,Z946⟩,⟨Z1216,(R u15 Z2395 15),Z3525,Z1216⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
