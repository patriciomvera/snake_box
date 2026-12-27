import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2755936 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3959857203) (lf 1008925627905638600) (lf 3178833)) (node (lf 918828892453707908) (lf 139101174472877) (lf 9371954918371161194702) (lf 16644177936)) (node (lf 12953329821) (lf 7822338331541218279556) (lf 15973843120) (lf 13422362691)) (node (lf 876591) (lf 16040730831) (lf 3522833) (lf 876591))) (node (node (lf 9463472261) (lf 103366241058964) (lf 53332555817045) (lf 3277149)) (node (lf 7674638256168252833928) (lf 106115691372719) (lf 59930162520101) (lf 1490979)) (node (lf 55528357437477) (lf 44535120453641) (lf 2089191) (lf 139652204838996)) (node (lf 7315234829) (lf 12396644407632502292496) (lf 3309863) (lf 7315234829))) (node (node (lf 11208302727) (lf 1116994424628740264) (lf 105181121517887267174711324) (lf 3457383)) (node (lf 5838659591) (lf 106115557171377) (lf 13208337187768711561254) (lf 11275165736)) (node (lf 8412490009117514285188) (lf 1695949) (lf 14020088513050138345532) (lf 16913465468)) (node (lf 7449600047) (lf 6107619411) (lf 3375413) (lf 7449600047))) (node (node (lf 92918464454791) (lf 68723839311917) (lf 139103053652125) (lf 3375485)) (node (lf 51131384569869) (lf 42336097181701) (lf 15906676941) (lf 14362787926)) (node (lf 10920940892388331929636) (lf 14832771277) (lf 3187075) (lf 10920940892388331929636)) (node (lf 11215841098488869093392) (lf 120960574849172) (lf 3547567) (lf 11215841098488869093392)))) (node (node (node (lf 1204359) (lf 33538661834789) (lf 1794139) (lf 3391829)) (node (lf 11745239183) (lf 139100905971869) (lf 193520556818524) (lf 98966515908636)) (node (lf 15101075617) (lf 47834058006599) (lf 15839396016) (lf 2031683)) (node (lf 1532077) (lf 16040845519) (lf 3473689) (lf 1532077))) (node (node (lf 11074117765) (lf 855785096552431766) (lf 51133398294557) (lf 3440993)) (node (lf 84672462880915) (lf 17114341567) (lf 13134568226422340206628) (lf 14228414548)) (node (lf 55528894341157) (lf 12101532530700077023240) (lf 16711884985) (lf 16644833376)) (node (lf 15906250925) (lf 123709085573265) (lf 3424553) (lf 15906250925))) (node (node (lf 7305658333200028598407) (lf 12685107355) (lf 139103053766869) (lf 3244397)) (node (lf 2293782) (lf 869299194305118384) (lf 57731139051561) (lf 12080144436)) (node (lf 56627600613383) (lf 1794255) (lf 16980476092) (lf 56627600613383)) (node (lf 12819226791) (lf 1531274456545771588) (lf 3506485) (lf 12819226791))) (node (node (lf 110510650499205) (lf 68723570810909) (lf 69825498701915) (lf 3506557)) (node (lf 103914386186381) (lf 55531042086981) (lf 9298226494919463764140) (lf 1491051)) (node (lf 97318121824421) (lf 13758931085) (lf 3260675) (lf 97318121824421)) (node (lf 106114751783057) (lf 1540282755446358086) (lf 3375433) (lf 106114751783057)))) (node (node (node (lf 1597587) (lf 1387141674136125476) (lf 6241869851) (lf 3539285)) (node (lf 44533509398537) (lf 9298010295745849426076) (lf 1013431976714764496) (lf 116558702215196)) (node (lf 303139) (lf 56630687883271) (lf 811091) (lf 126457259802696)) (node (lf 1053944579064430754) (lf 53331750412361) (lf 3293467) (lf 1053944579064430754))) (node (node (lf 13221798021) (lf 106115288719529) (lf 53332555767837) (lf 3375461)) (node (lf 99516339626117) (lf 17114325167) (lf 15369535652) (lf 2031779)) (node (lf 99517413531813) (lf 119310502109321) (lf 8389615675) (lf 16644866148)) (node (lf 15906349229) (lf 15101206733) (lf 3195179) (lf 15906349229))) (node (node (lf 4899020807) (lf 35738222026781) (lf 139103322218709) (lf 3285391)) (node (lf 1269787) (lf 869298094524989600) (lf 1941739) (lf 126455917625396)) (node (lf 96218610196615) (lf 5436448837) (lf 2089087) (lf 96218610196615)) (node (lf 8781505959783715618958) (lf 186923151433796) (lf 3309887) (lf 8781505959783715618958))) (node (node (lf 1155085) (lf 139101174472891) (lf 69825364451415) (lf 3408255)) (node (lf 8117414157133615890572) (lf 97926681115943859833552900) (lf 13503516619794991923246) (lf 17047142526)) (node (lf 101716705222793) (lf 6376005711) (lf 3416479) (lf 101716705222793)) (node (lf 97318390276241) (lf 999917878962077846) (lf 3490121) (lf 97318390276241)))) (node (node (node (lf 2483101701) (lf 101716973625493) (lf 14967087323) (lf 3473751)) (node (lf 7674566190327676371080) (lf 1432179870104240174) (lf 1013431976446263456) (lf 126454307012636)) (node (lf 1368227) (lf 8486466157489772093634) (lf 2089209) (lf 117661971955796)) (node (lf 7315267629) (lf 53331750395921) (lf 3522845) (lf 7315267629))) (node (node (lf 2617434119) (lf 136902151184565) (lf 68725718556749) (lf 3539301)) (node (lf 810733704834072708) (lf 175926223028284) (lf 61029942616135) (lf 109962437656616)) (node (lf 125905424130181) (lf 972888033719779464) (lf 68727732019293) (lf 138553901154406)) (node (lf 4228259887) (lf 14027399313) (lf 3326251) (lf 4228259887))) (node (node (lf 2751602697) (lf 35738221977645) (lf 139103322218653) (lf 3252619)) (node (lf 12550643867) (lf 1630403) (lf 68726792429613) (lf 1491011)) (node (lf 8486285992611741450374) (lf 7315497029) (lf 1720444884831944766) (lf 8486285992611741450374)) (node (lf 35737416622097) (lf 121510330671253) (lf 3440961) (lf 35737416622097))) (node (node (lf 9887797121270329483268) (lf 106115557138605) (lf 15101321423) (lf 3539327)) (node (lf 999903581619568782) (lf 117111478853765) (lf 17114718383) (lf 123158187999296)) (node (lf 828755251310133384) (lf 7449862223) (lf 3383707) (lf 828755251310133384)) (node (lf 11879686289) (lf 123709622493385) (lf 3244363) (lf 11879686289))))) (node (node (node (node (lf 1106053) (lf 3557187603) (lf 1117015867454570708) (lf 3211601)) (node (lf 1216014783430647814) (lf 139101174472861) (lf 1843297) (lf 138548129792016)) (node (lf 15100813469) (lf 8412634141899923931268) (lf 130857723101360) (lf 14228676692)) (node (lf 876603) (lf 14027448463) (lf 3375385) (lf 876603))) (node (node (lf 10000343173) (lf 846777897163456660) (lf 68725987057755) (lf 3318163)) (node (lf 1204243) (lf 12953575607) (lf 57731139018789) (lf 1491107)) (node (lf 29139809902597) (lf 12101532530700077023300) (lf 2089143) (lf 16644751446)) (node (lf 11879686309) (lf 123709085573321) (lf 3326247) (lf 11879686309))) (node (node (lf 13355786375) (lf 1116998273120764072) (lf 123709890978005) (lf 3506535)) (node (lf 12282159251) (lf 106115557171361) (lf 57731273498697) (lf 16644374568)) (node (lf 8412526040113556504708) (lf 1679555) (lf 1711436585126035516) (lf 17047683198)) (node (lf 11879702695) (lf 5839151123) (lf 3391797) (lf 11879702695))) (node (node (lf 110510650499207) (lf 68723839311901) (lf 9298167940976811278492) (lf 3391869)) (node (lf 1279055281468424204) (lf 55531042054213) (lf 15906676909) (lf 15033876576)) (node (lf 10920940888539839889416) (lf 15906513101) (lf 3195139) (lf 10920940888539839889416)) (node (lf 11215908654132681342992) (lf 990910679573102740) (lf 3178821) (lf 11215908654132681342992)))) (node (node (node (lf 1335431) (lf 1387141674136125476) (lf 6376104027) (lf 3424597)) (node (lf 13892722831) (lf 139100905906333) (lf 193520556818512) (lf 12215091228)) (node (lf 123705863938193) (lf 56630687899719) (lf 1007715) (lf 2031811)) (node (lf 1433763) (lf 14966972559) (lf 3490073) (lf 1433763))) (node (node (lf 13221601413) (lf 106115288719541) (lf 68725718605853) (lf 3490145)) (node (lf 99516339626131) (lf 12819325111) (lf 13134550210374361710628) (lf 15302156388)) (node (lf 55528357404677) (lf 12101532530700077006856) (lf 16711876792) (lf 139653010145376)) (node (lf 12684992677) (lf 14027448465) (lf 3457321) (lf 12684992677))) (node (node (lf 1122313) (lf 104466222637210) (lf 121510733455517) (lf 3309933)) (node (lf 18790662152) (lf 869299194305118368) (lf 893035) (lf 109963242962996)) (node (lf 10846892702916925472774) (lf 1794243) (lf 16980345020) (lf 10846892702916925472774)) (node (lf 16040452263) (lf 186923151433810) (lf 3522869) (lf 16040452263))) (node (node (lf 110512261111941) (lf 68723570745373) (lf 53332690001999) (lf 3539325)) (node (lf 103914654638229) (lf 55531042021381) (lf 1957999) (lf 1925302)) (node (lf 101716705222821) (lf 15906611405) (lf 3293443) (lf 101716705222821)) (node (lf 12953460911) (lf 1540282755446358038) (lf 3408201) (lf 12953460911)))) (node (node (node (lf 873787397950718084) (lf 169328817643556) (lf 6376087635) (lf 3359063)) (node (lf 10035389090457605750796) (lf 1564735) (lf 8302034753247350751392) (lf 117658213859356)) (node (lf 319523) (lf 127007486189767) (lf 811059) (lf 13422649416)) (node (lf 1417261) (lf 53331750412305) (lf 3391773) (lf 1417261))) (node (node (lf 1105927) (lf 136902151184567) (lf 68725987057741) (lf 3391845)) (node (lf 117108525670533) (lf 1581121) (lf 129757741613220) (lf 98967321215016)) (node (lf 125905692598437) (lf 119311039013001) (lf 8523833435) (lf 139653278580836)) (node (lf 15906218125) (lf 14027432081) (lf 3244331) (lf 15906218125))) (node (node (lf 1140924421) (lf 68723839311931) (lf 123709890928797) (lf 3342703)) (node (lf 1270046982634954770) (lf 565315) (lf 1958123) (lf 16644472884)) (node (lf 100616656707719) (lf 6241787981) (lf 69826438225983) (lf 100616656707719)) (node (lf 1450033) (lf 121510599237829) (lf 3350935) (lf 1450033))) (node (node (lf 15944059559941) (lf 103916399665309) (lf 69825364418639) (lf 3441023)) (node (lf 855771900466610318) (lf 117111747322053) (lf 16040911055) (lf 109964048269376)) (node (lf 6789194545579406164104) (lf 7449747535) (lf 3449251) (lf 6789194545579406164104)) (node (lf 11879686313) (lf 119311441764553) (lf 3539273) (lf 11879686313)))) (node (node (node (lf 4630585349) (lf 103366442524836) (lf 14967070875) (lf 3490135)) (node (lf 7674638247921714299016) (lf 1432213954964701230) (lf 1013430876934635680) (lf 16644276252)) (node (lf 1351717) (lf 8486466157489704943750) (lf 2040039) (lf 15772319828)) (node (lf 3020201997) (lf 53331750363153) (lf 3227941) (lf 3020201997))) (node (node (lf 4764917767) (lf 136901614280873) (lf 51132995575837) (lf 3359079)) (node (lf 954848892909928580) (lf 1441187619047702576) (lf 61029808136231) (lf 117659019165736)) (node (lf 125906229502117) (lf 972891882211819656) (lf 1711436586065690716) (lf 139653412798566)) (node (lf 7449485359) (lf 15101206673) (lf 3178801) (lf 7449485359))) (node (node (lf 4899086345) (lf 35738221977629) (lf 139103053717709) (lf 3449251)) (node (lf 14698127515) (lf 1613893) (lf 13429720636300764741676) (lf 1597622)) (node (lf 8486322024707295297670) (lf 7315628109) (lf 1720444884026638398) (lf 8486322024707295297670)) (node (lf 35737416605737) (lf 120960776315076) (lf 3473729) (lf 35737416605737))) (node (node (lf 86321394720901) (lf 106115557138589) (lf 17114603743) (lf 98965710602256)) (node (lf 999903581619536014) (lf 125907571875973) (lf 16040714415) (lf 126456722931776)) (node (lf 828759099802173576) (lf 7449731087) (lf 3244301) (lf 828759099802173576)) (node (lf 12953460905) (lf 136904298930389) (lf 3260747) (lf 12953460905))))) (node (node (node (node (lf 1335429) (lf 11289668610479358230546) (lf 1117012018962530504) (lf 3293521)) (node (lf 9731956871) (lf 103915996946589) (lf 1585320401457348688) (lf 139647641436176)) (node (lf 12953329809) (lf 8412670172895966150788) (lf 130857723101360) (lf 15301640259)) (node (lf 10994736881380318609442) (lf 14966972615) (lf 3408153) (lf 10994736881380318609442))) (node (node (lf 11074084997) (lf 12819308727) (lf 53332555816989) (lf 3375457)) (node (lf 10134659219) (lf 140200686117047) (lf 59930162274341) (lf 1597603)) (node (lf 55528894308389) (lf 12101424440460528091144) (lf 1892535) (lf 139652339056726)) (node (lf 12685025453) (lf 14027448521) (lf 3375401) (lf 12685025453))) (node (node (lf 13355835527) (lf 4228358203) (lf 139103322218715) (lf 3539303)) (node (lf 12282159239) (lf 106115288670369) (lf 57731273498665) (lf 139649252048936)) (node (lf 1368103) (lf 1794253) (lf 139104127525053) (lf 1368103)) (node (lf 12819243183) (lf 1744981) (lf 3424565) (lf 12819243183))) (node (node (lf 110512261111943) (lf 33538661785629) (lf 1826911) (lf 3416479)) (node (lf 1279072875734867994) (lf 46734143692805) (lf 16980484301) (lf 15302312036)) (node (lf 10920940892388331929608) (lf 14832738501) (lf 3227907) (lf 10920940892388331929608)) (node (lf 106114751783081) (lf 1761367) (lf 3227973) (lf 106114751783081)))) (node (node (node (lf 1597575) (lf 169328817643570) (lf 6241869907) (lf 3473749)) (node (lf 11745222791) (lf 7084401006900703232156) (lf 193520556802128) (lf 13087506460)) (node (lf 123708011454621) (lf 47833655336967) (lf 1007699) (lf 123158724870216)) (node (lf 1532079) (lf 16040714383) (lf 3522841) (lf 1532079))) (node (node (lf 11074183301) (lf 101717107974313) (lf 53332555767885) (lf 3514795)) (node (lf 117108525670547) (lf 12819292335) (lf 15839568068) (lf 1925283)) (node (lf 55528894275589) (lf 114912455614601) (lf 8523849851) (lf 126459138850916)) (node (lf 11611185293) (lf 123709085556937) (lf 3522857) (lf 11611185293))) (node (node (lf 1140924423) (lf 1548349) (lf 139103053766813) (lf 3342701)) (node (lf 18790662152) (lf 869299194305052832) (lf 909419) (lf 123157382692916)) (node (lf 10847144907794593103878) (lf 1053962173398220994) (lf 139104060407996) (lf 10847144907794593103878)) (node (lf 16040583343) (lf 186922681647172) (lf 3211583) (lf 16040583343))) (node (node (lf 110512261177481) (lf 106115557187765) (lf 69825498701911) (lf 3359103)) (node (lf 8117288054694580748428) (lf 97926090784102505085681668) (lf 69826438291535) (lf 2031798)) (node (lf 97318121808009) (lf 1695823) (lf 3326211) (lf 97318121808009)) (node (lf 11879702673) (lf 1540278906820018198) (lf 3424585) (lf 11879702673)))) (node (node (node (lf 1089541) (lf 103916265447589) (lf 6376087579) (lf 3408215)) (node (lf 10035389090457605750792) (lf 69823350956091) (lf 1013431976714764448) (lf 123155772080156)) (node (lf 417827) (lf 113812943986823) (lf 679987) (lf 16644636744)) (node (lf 3288703013) (lf 53331750395977) (lf 3440925) (lf 3288703013))) (node (node (lf 1543577607) (lf 136901614297257) (lf 53332555702301) (lf 3457381)) (node (lf 117110136348821) (lf 1441187619047702576) (lf 129757741613220) (lf 12215189544)) (node (lf 99517145063557) (lf 972891882211819716) (lf 8523833403) (lf 15435915366)) (node (lf 1433647) (lf 15101206729) (lf 3260715) (lf 1433647))) (node (node (lf 2751537157) (lf 33539064504349) (lf 139103322218701) (lf 3482023)) (node (lf 1270064576834265106) (lf 581699) (lf 1941613) (lf 139650057355316)) (node (lf 100617059360903) (lf 7315529805) (lf 1720444884832075870) (lf 100617059360903)) (node (lf 35737416622121) (lf 121510599237781) (lf 3375425) (lf 35737416622121))) (node (node (lf 24740957921293) (lf 139100906021045) (lf 15101321435) (lf 3473791)) (node (lf 999887088542466190) (lf 125907840344261) (lf 16040911023) (lf 116561118134336)) (node (lf 828759099802173604) (lf 6375989319) (lf 3514795) (lf 828759099802173604)) (node (lf 106114751766673) (lf 123709622509769) (lf 3162443) (lf 106114751766673)))) (node (node (node (lf 2483134469) (lf 103366442524820) (lf 122060556427418) (lf 3539287)) (node (lf 7674638256168252850316) (lf 106115691405495) (lf 6913040483) (lf 139648446742556)) (node (lf 29140078370853) (lf 1646665) (lf 2040023) (lf 16644735060)) (node (lf 7315234853) (lf 12396644407632502292552) (lf 3309861) (lf 7315234853))) (node (node (lf 4765048839) (lf 136902151184553) (lf 68725718556701) (lf 3408231)) (node (lf 1237015) (lf 175926223028272) (lf 13208364209916567371846) (lf 125355600674856)) (node (lf 125906229436549) (lf 972891882211803272) (lf 1711436586065690684) (lf 2031723)) (node (lf 7449468967) (lf 5839167571) (lf 3211569) (lf 7449468967))) (node (node (lf 40134926016521) (lf 68723839311925) (lf 121510330736797) (lf 3187075)) (node (lf 12550627475) (lf 46734412161093) (lf 13429788191944845393964) (lf 13423263816)) (node (lf 1384489) (lf 7315496973) (lf 140203706269886) (lf 1384489)) (node (lf 35737416605713) (lf 120960776315028) (lf 3506497) (lf 35737416605713))) (node (node (lf 95118293082253) (lf 139101174472885) (lf 17114587355) (lf 12214992912)) (node (lf 999903581216882830) (lf 125908377247941) (lf 9372022478413690945710) (lf 16644571200)) (node (lf 828759099802157192) (lf 14027448519) (lf 3293455) (lf 828759099802157192)) (node (lf 11879653521) (lf 136903762026697) (lf 3293515) (lf 11879653521))))) (node (node (node (node (lf 1597573) (lf 1482805) (lf 1117015867454570696) (lf 3375445)) (node (lf 96216999387271) (lf 139100905971885) (lf 1585320401457348688) (lf 10940022812)) (node (lf 15100813457) (lf 1630279) (lf 15973613744) (lf 15435874371)) (node (lf 1433773) (lf 16040714439) (lf 3424537) (lf 1433773))) (node (node (lf 13221568645) (lf 12416639127) (lf 68725718605909) (lf 3408225)) (node (lf 10403094675) (lf 12953575599) (lf 13134568226422340206660) (lf 13423108168)) (node (lf 55528088969221) (lf 12101532526851584983048) (lf 1761463) (lf 126458870415456)) (node (lf 11879686285) (lf 15101206735) (lf 3408169) (lf 11879686285))) (node (node (lf 13356032135) (lf 12819341499) (lf 123709890977949) (lf 3178861)) (node (lf 18790662152) (lf 7121298999747529801888) (lf 57731273269289) (lf 12215287860)) (node (lf 56628003282983) (lf 1695939) (lf 16980476124) (lf 56628003282983)) (node (lf 16040468655) (lf 1531274456545771588) (lf 3473717) (lf 16040468655))) (node (node (lf 92918464454789) (lf 68723570810925) (lf 53332690034775) (lf 3441021)) (node (lf 1279072875734867980) (lf 55530236715013) (lf 16980484269) (lf 15436529766)) (node (lf 10920940892388331913224) (lf 15906480325) (lf 3252619) (lf 10920940892388331913224)) (node (lf 11879702697) (lf 52232641372183) (lf 3342661) (lf 11879702697)))) (node (node (node (lf 1335443) (lf 169328347856932) (lf 8255152219) (lf 3490133)) (node (lf 26939175837705) (lf 9298023808194401632412) (lf 123710025212065) (lf 109961632350236)) (node (lf 123708011454609) (lf 56630687948871) (lf 1007667) (lf 125357748158536)) (node (lf 1532067) (lf 1712209) (lf 3244315) (lf 1532067))) (node (node (lf 13221666949) (lf 136901614297269) (lf 68725987057749) (lf 3539297)) (node (lf 117110136283283) (lf 17114325175) (lf 15839568036) (lf 2031651)) (node (lf 88255274378863047984037892) (lf 119311039013061) (lf 8389615707) (lf 15301697636)) (node (lf 15906218149) (lf 14027432137) (lf 3162411) (lf 15906218149))) (node (node (lf 2751537159) (lf 35738222026805) (lf 123709890928845) (lf 3244399)) (node (lf 2293768) (lf 869299194036617376) (lf 1007723) (lf 125356405981236)) (node (lf 100617059377319) (lf 1679437) (lf 139104060407996) (lf 100617059377319)) (node (lf 16040452239) (lf 1531274456545771588) (lf 3277119) (lf 16040452239))) (node (node (lf 756683911430455428) (lf 106115557187741) (lf 69825498701903) (lf 3383707)) (node (lf 8117414157133615939732) (lf 97926681079912863791333380) (lf 69826438291503) (lf 16912924796)) (node (lf 101716168319113) (lf 5436465223) (lf 3350935) (lf 101716168319113)) (node (lf 106114751766697) (lf 1540282755446259734) (lf 3457353) (lf 106114751766697)))) (node (node (node (lf 872488965) (lf 103916265447573) (lf 104576584825608357357961242) (lf 3424599)) (node (lf 10035389090457605734408) (lf 69823350956079) (lf 1013431976714698912) (lf 125354795368476)) (node (lf 1351843) (lf 127007083520135) (lf 1666398938913718322) (lf 139651399532616)) (node (lf 4094042157) (lf 44535388905489) (lf 3490077) (lf 4094042157))) (node (node (lf 4764803079) (lf 106115288703145) (lf 68725987057693) (lf 3506533)) (node (lf 117110136283269) (lf 1441187619047702576) (lf 1892455) (lf 11274838056)) (node (lf 125906229469349) (lf 936859236700815496) (lf 2072701) (lf 16644882534)) (node (lf 3288719399) (lf 123709085524113) (lf 3309867) (lf 3288719399))) (node (node (lf 4899020805) (lf 68723570860085) (lf 123709890863261) (lf 3359091)) (node (lf 10537361555) (lf 1614019) (lf 68726792429645) (lf 12886392896)) (node (lf 127005875298439) (lf 6241755205) (lf 1720444884832075838) (lf 127005875298439)) (node (lf 26941189333009) (lf 119311307415701) (lf 3408193) (lf 26941189333009))) (node (node (lf 42333143965709) (lf 139100906021021) (lf 123710025162959) (lf 3506559)) (node (lf 999903581619568790) (lf 125908377215173) (lf 17114718415) (lf 117660629778496)) (node (lf 792726454291169416) (lf 7449731143) (lf 3547567) (lf 792726454291169416)) (node (lf 12953460909) (lf 136903762043081) (lf 3195211) (lf 12953460909)))) (node (node (node (lf 4630814725) (lf 101167217803412) (lf 1810525) (lf 3359067)) (node (lf 7674638256168252850312) (lf 12953575611) (lf 1876069) (lf 12080930868)) (node (lf 24741763391493) (lf 40136939708425) (lf 2039991) (lf 138552693194836)) (node (lf 7315365933) (lf 12396576851988690042896) (lf 3227943) (lf 7315365933))) (node (node (lf 10134560903) (lf 864792845495992488) (lf 68725718491165) (lf 3424615)) (node (lf 5838659603) (lf 175926223011888) (lf 13208364209916567371814) (lf 126455112319016)) (node (lf 6641602578041397330052) (lf 12175328519692063703106) (lf 1711436586065559612) (lf 2031851)) (node (lf 4228243471) (lf 6107603027) (lf 3277107) (lf 4228243471))) (node (node (lf 4899282953) (lf 35738221912093) (lf 139103053717661) (lf 3219847)) (node (lf 1286173) (lf 55530505183301) (lf 16980484325) (lf 14228570196)) (node (lf 22542605918217) (lf 14027432133) (lf 3162371) (lf 22542605918217)) (node (lf 35737416572945) (lf 118761551593620) (lf 3522881) (lf 35737416572945))) (node (node (lf 112710479126669) (lf 106115557073053) (lf 17114587343) (lf 125353990062096)) (node (lf 10805813393) (lf 125908377182341) (lf 15973843152) (lf 139650862661696)) (node (lf 483373) (lf 14966989007) (lf 3457297) (lf 483373)) (node (lf 12953460881) (lf 136904298930377) (lf 3342667) (lf 12953460881))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfa23a2c30b07d1 0x18a23a3c30f08d6 0x12243a4c5870cb6 0x2c409a82228e97) (w 0x1d3e29685588e9b 0x15623a8c3bd07d5 0x199431947538a1a 0x15e430983ee8c67)) (q (w 0x1d5e06687558b06 0x198a3acc66f0c25 0x1d76313875b8cca 0x10cc3afc4890a76) (w 0xbc181476189ae 0x151c1ed83dd09be 0x1d963ac85828ec7 0x14541f5476787d6))) (q (q (w 0x1dae1de83ca8ed3 0xf7a3b6c66f0cd9 0x8323b7c0b705f2 0x1dce28a877184b6) (w 0xa9e14f82a70321 0x1bd23bac49d0979 0x1dde37e86f307fa 0x181a2c9c6650b25)) (q (w 0x1bf23bcc6130cde 0x175a3bdc7290212 0x9f42a5477d8cca 0x1e0633786248eff) (w 0x1e1624587838cda 0x145a3c3c7790799 0x171228bc5790cae 0x8ec29546578cb6)))) (q (q (q (w 0x190432a86188f13 0x1e3633286088f17 0x137c256478f8c4e 0x184a3c9c2f70f23) (w 0x18b431547818f02 0x170a3cac5dd0c57 0x196c30547978efa 0x39c1e785950f33)) (q (w 0x1e6e17983da8b2b 0x17521e4c3bd0791 0xed419d479d8cde 0x176432b82128f3f) (w 0x105420884868f43 0x10560f781908823 0x126a3d1c2f307c5 0x155414d47a5876a))) (q (q (w 0x153a3d3c50f0402 0x15d42cb47a989be 0x16dc31185fc8b2f 0x8723d5c185067e) (w 0x15bc2dc47ad815e 0x54c11445b9830a 0xa242a547af8546 0x1ece22f83dc8f63)) (q (w 0x4a3dac6650b85 0x153a385c6b10e16 0x17223dbc46109ca 0x83c3dcc60f0c5a) (w 0x18323dec3cd0f77 0xf343dfc6350caa 0x53c11447c18956 0x19b63ce866c8f87))))) (q (q (q (q (w 0x183a3cec797057d 0x7ec0be47c58c5a 0x45c08c81788f8f 0x1f2e26a854e8f93) (w 0x15623e6c66f0c75 0x137c27f47cf8a66 0x1f4e28a83cc8fa3 0x1ec22dbc5b70309)) (q (w 0xe1c27e47d588b2 0x1f661b384fe8faf 0xe1420c83650699 0x14223edc4990936) (w 0x39a3eec4e703e6 0x7ec0bd47df886e 0x195e32b86668fc3 0x1e8a3f1c4370a7d))) (q (q (w 0x74c15f47e588ba 0x1fa626a85028fcf 0xae43bec77d0cc5 0x16a432d85d88fd7) (w 0x106e20d84808fdb 0xcf23f7c2f70961 0x832179c2f3075e 0x196c30b47f18a2a)) (q (w 0x1fce1f486730c2f 0x18a42f6c65b0bd9 0x1fde24587f58652 0x16cc3fcc6590ac9) (w 0xa1c0c847fb8002 0x16a632d85a88ffb 0x17e23fec2750ff9 0x1fe619f80010ff2)))) (q (q (q (w 0x17e23aec75d0a7d 0x11b41f447ff8cb2 0x182433285ea9003 0x9dc14581909007) (w 0x201609284aa8517 0x15b2403c7830ab1 0xb6c256456d8ade 0x20263ac86608adf)) (q (w 0x87230dc62d0c35 0x4940b0480b8156 0x15e43128488901b 0x20461f4880f8c26) (w 0x141a409c4310795 0x14b429f4815871e 0x206614e82ca902f 0x206e24487950571))) (q (q (w 0x12b240ec78f0911 0x1e5c15c481f89c2 0x1d742444797841a 0x141c0d484fe8ebb) (w 0x14f2410c4ff09d2 0x97415f88238efa 0x17c631685f0904b 0x15c4413c585019d)) (q (w 0x16362bb858c9053 0x161c067482b819e 0xafc416c5d90ae6 0xb3c13f82a6905f) (w 0xf1a418c10105a2 0x1e64333483385c6 0xb6c29d83d10f33 0x20d625784b109aa)))))) (q (q (q (q (q (w 0x183c29f850d0795 0x17242b985750cce 0x159400045758b8a 0x182c1e545658ace) (w 0x83433385150ae6 0x14aa2b3c5750a7e 0x1de440045738466 0x33a2e2c3bd0796)) (q (w 0xe3c27f460b8e96 0x141c1b184e88c1f 0x17c067474b8a02 0x20e606c80f6906f) (w 0x1b7241dc25d0acd 0x140a41ec6e505c6 0x15dc2d6483f871e 0x15de2bb85ca8b5b))) (q (q (w 0x86a2e5c7fb0309 0x8bc10f47fb8276 0x15d62ba820c845f 0x20ec12e88418a1e) (w 0x16ce2d981849077 0x129a421c7990795 0x17c19348458a16 0x17e62fc833e908f)) (q (w 0x642424c26d0321 0x1a12425c28504e6 0x143429f484d8736 0x15c43048663078e) (w 0x214606d841c909f 0x12c067485388fa 0x215e26f84ae90ab 0x19962e186650b09)))) (q (q (q (w 0x17ba42cc1ab0439 0x216e2c485ef8caa 0x123242ec8030799 0x143c2ac47498e92) (w 0x21863c6858490bf 0x157e2b0855f0001 0x184c2bc85830191 0x15e42c180cc8ac3)) (q (w 0x1d642e045798c26 0x16ae32a85aa90c7 0x1d941f648658b12 0x219e21884888ecb) (w 0x21861e588610191 0x17642c3c65b0b0d 0x11b4407880090d3 0x21ae1de8800901f))) (q (q (w 0x21b637b82330dc1 0x21be0678665041d 0x12c2438c057019d 0x21a4066487385fe) (w 0x17c0664875857e 0x494264816290ef 0x834287853e90f3 0x15c42e1866310f7)) (q (w 0x170e0e987e88ae3 0x272331c85b0199 0xbfc1f147e983f2 0x21f602f887890b7) (w 0x1aee35d846d0d89 0x2b443fc0d70151 0x20ae415862e9103 0x21ee33485c910f5))))) (q (q (q (q (w 0x1692441c4310b89 0x9a42ba45a58cde 0x22160ef82be8aeb 0x1822424c2791091) (w 0x582304c3cd1052 0x98c15f48298b5a 0x15d621e8574910f 0x12a2444c66f0c61)) (q (w 0x1402445c20f0a26 0x5921b1c50706c6 0x144425e488d80be 0x7a4424488f87da) (w 0x1daa448c2cf0596 0x6a42a44893887a 0x22560f582ce8353 0xf2a44bc089013d))) (q (q (w 0x200c1954899887a 0x1d443bc83ca9007 0x9bc13f81908ef3 0x22760fb81909137) (w 0x14fa44fc1f705a1 0x86a421c43d1086 0xb420c4c1890282 0xb438548a1821a)) (q (w 0x228e10e821b014a 0x1eaa452c1ad01e1 0xcf2453c4ed09de 0xffc29548a9876a) (w 0xb44150889a9157 0x226c40c48ad859e 0x22b40fb81eb0322 0x227e13c889e9033)))) (q (q (q (w 0x22b622a83ad0935 0xf3c2a0c7990a81 0x22be17484d7079f 0x129a458c62d0c6d) (w 0x7dc15347bf8f7e 0x1902459c2cb05a2 0xe9c24c46418caa 0x16962d2863a916b)) (q (w 0xb3a31ac6550c69 0x9e442482a70386 0xb440fa82a68c77 0x2240e848b78596) (w 0x18ec15381e91173 0x18ee45b82791092 0xb4414e82a11139 0x364125489d8596))) (q (q (w 0x22f626f85489177 0x141a309c8890c25 0x15b40004889876a 0x22fe04480fa8adb) (w 0xa3a460c085013d 0x4f410f48c3831a 0x231e24e84be918b 0xc9a42cc859043d)) (q (w 0x17842ef48c990ba 0x232e1dd80a08bbf 0x1302014c02901e1 0x162a466c30b093a) (w 0xa9c16748b19162 0x196c31f48cf8212 0x64415088948c7f 0x12b232dc28104e2))))))) (q (q (q (q (q (q (w 0x64244ac4e105ea 0xa42468c28104e2 0x1de2148c187031a 0x98c3454779877a) (w 0x1ffc2f248d38dde 0x13f23ffc2ef067e 0xb6418d44fd89a6 0xc6616c83188637)) (q (w 0xc02182c2d70609 0xb5c181430185ae 0x56e08c815a8607 0x13a20acc11902b1) (w 0x45c0a044d189a2 0x4fe08b813e8283 0x1f5a0a1c1170285 0x132c26e44d389a6))) (q (q (w 0x136e26584da89bb 0x5320a5c1130295 0x45410241138226 0x53616982f0822b) (w 0xbb2102c2d305dd 0x133427842ed85a6 0x446088812e85df 0x2332097c0c50f5d)) (q (w 0xa1c0d442f18986 0x13a616b87da8353 0x22da0c4c18f0311 0x10e4457418f820a) (w 0x1d8e1a5876289e3 0x18ea3d7c4cd114d 0x15ac000463b820a 0x158e2b180008ad7)))) (q (q (q (w 0x612000c5690001 0x16c40c245698b5e 0x6162da81848b5f 0xcfa08ac5bf0229) (w 0x17dc19f45b18bea 0x16fe2fd833e8b6b 0xcfa2fac5fd067d 0x187c20b433f8bfe)) (q (w 0x19542bf44178cde 0x162e316858a8aff 0x16022ccc5e10b31 0x19742b445818bc2) (w 0x16c632e85b08ad3 0x16ba2b1c65f0ac5 0x197c2da45af8cbe 0x166e32c859a8b6b))) (q (q (w 0x17922cfc6590b3d 0x194400045e18cb2 0x61632881848003 0x15f22dfc6510b7d) (w 0x188c2c8457d8c46 0x179631186048b23 0x17d22b5c6230ad5 0x174c2d145f58c46)) (q (w 0xd1e1a380128b47 0x4a16bc2d70025 0xd0c00942d985b2 0xd2e1a580128687) (w 0x4a2e9c7030025 0x1a3400945f78db6 0x46008834c8027 0xd322fdc6a50699))))) (q (q (q (q (w 0x341a64007800e 0xd3635685fa801b 0x174a097c231025d 0x1a8c2fb45d38d52) (w 0x4e34380128bef 0x222a1a2c3450ec5 0x8042e545fb824a 0x83409185fd8406)) (q (w 0xbdc19e45ff8426 0x443854605876a 0x187e39f8007001a 0x1b42311c137043d) (w 0x1592316c6cb0616 0xfac1f783c3061a 0x195609a821e8ca3 0x196612e82630d11))) (q (q (w 0x197617580730b29 0x86a32fc2a1059d 0x6260c4866f805a 0x1ed43c687d30419) (w 0x159e42085668d0f 0x172e0a381490b95 0x6420c4c1890439 0x1f3a0f4c1f503d2)) (q (w 0x1e0c24441f588d2 0x1a9629386ec8d1b 0x1f2a356c4690911 0xaa437846db883e) (w 0x109435647038546 0xda61b480808d5b 0x117c3b1c0b507b9 0x1f4e22d879a8f9f)))) (q (q (q (w 0x28233ac6750aa9 0x2302034c07b00d2 0xaa416647d780c6 0x2106267853a8fb7) (w 0x1c2a445c5310a7d 0x155a3ebc0690fae 0x1412453c1b90376 0x191c26e48af89d6)) (q (w 0x16ea45bc4cb0b62 0x18020f1c1e30ad2 0x18061cf85b18b62 0x872460c19909b9) (w 0xab445c48cd8456 0x210626588409173 0x222a46ac1970a85 0x128428b488b84a6))) (q (q (w 0xee01d84c091af 0x231e0dd81b7118d 0x12f246cc055019d 0x236e1ba837986f2) (w 0xea46ec27d1199 0x1274253403b8072 0x237e1c885f8894f 0x2386115827d0435)) (q (w 0x1932471c4e7054d 0x239626588c10b72 0x239e26784cd0aa9 0x23a614a85350ab1) (w 0xca2475c3b90a05 0xdcc2aa48ed80be 0xae2477c46f0916 0x14e446b48f1852a)))))) (q (q (q (q (q (w 0x2116422853c91af 0x502479c3910651 0x66446a48f589ce 0x23de2c580c891ab) (w 0x2196067886502cd 0x19f247cc50b11dd 0x7fc34248fb83fe 0x155e29a85568d0b)) (q (w 0x136a47ec4e70a91 0xbba47fc5f50c96 0x238c28446538ca6 0x94c47848e3859a) (w 0x7540ed85b691e3 0x8ac15182c89203 0x24162ef88f09207 0x241e2ea876d0ab1))) (q (q (w 0x1c8a3ebc0ff0fad 0xa6a484c6ed0a4e 0x93440b45cf8b9e 0x24363c683cc9217) (w 0xae23fac7f50919 0x241c15c490f905a 0x122a488c251120f 0x17c30549139056)) (q (w 0x23a647487aa8c17 0x156a1dfc3bf078d 0x19b42ad49158eda 0xb9c1934917857a) (w 0x9ec05a88cc9233 0x246e20f854a919b 0x22ba471c10511c5 0x41416648af89aa)))) (q (q (q (w 0xee4471491d83fe 0xebc30f48e383fe 0xd94181491f874a 0x205a490c3dd07be) (w 0x1a343a747eb8fd6 0x248e28e89088d1b 0x33a492c51f0db9 0x20b415e48b19162)) (q (w 0x6443fe88fc924f 0x24a6296875c91fb 0xae2495c0070605 0x11a42fa48239046) (w 0x2454312446988de 0x24b628b8606922b 0x152a497c7950911 0x7344244931842e))) (q (q (w 0x4140c7863b1122 0x224621784888c77 0x1222499c3990919 0x7ac0c84935886e) (w 0x45c10d41f783ee 0x2d405b8012926f 0x24e60f6809c8027 0x4a49dc77d057d)) (q (w 0xee419d4013815e 0x9c19a493d80c6 0xc1419a40278676 0x250605783de927f) (w 0x12243c7c78f0795 0x19be337821c9287 0x107c21887b10d15 0x12243c185548f63))))) (q (q (q (q (w 0x251629685548f07 0x251e272845b0a8d 0x25260f680890139 0x252e05a884b0439) (w 0x24244a6c51f0dc1 0x248c4a6494f9246 0x19bc47a821a9247 0xd9c18148f58a92)) (q (w 0x236e46d848a92a3 0x254e31b87c5078d 0x12f24aac053019d 0x236c4abc37306de) (w 0x27c010809c91b7 0x256e0ee82be92b3 0x14aa4aec25d0a79 0xe6c245495f87fa))) (q (q (w 0x27c010808092c3 0xe8c24c4021813a 0xc6a4b1c479013b 0x137c2a34965870a) (w 0x196e32d889c92cf 0xf3e2858511079d 0x142244ec4d50969 0x1e041f5496989c2)) (q (w 0x139c2a747818912 0x157c2f1820492d7 0x138c09d84ae92db 0x20fe26a883e92df) (w 0x8a24b8c30b07dd 0x117c2a54973828a 0x12224bbc28312eb 0x3042b64807900e)))) (q (q (q (w 0x17e419f8651017e 0xfbc3c584bc8ca3 0x25ee16d83da92f3 0x3924bec2e30f81) (w 0xbdc1ed497f81a2 0x223a4c1c3f91303 0x1422447c7590f9a 0x1efc1e64985876a)) (q (w 0x1fee14287fa930f 0xafa4c4c0b11189 0x126246ac26111aa 0x104c1e5498b876a) (w 0x23dc2e444138816 0xf6c01783dc91ef 0x219e2368866931b 0x15724c7c7b90419))) (q (q (w 0xbe41f1499189f2 0xeec24b43e38166 0x12641c180fa9327 0x26560d7813e8707) (w 0x265e09b82370445 0x15724ccc2f707bd 0x24fa27bc4f708fe 0x20a431c455d804e)) (q (w 0x145c2e0820c9053 0x266e11c821c927f 0x12624cec5a702cd 0xec424d499f820e) (w 0x268e08184949343 0x8562a48215095d 0x124a4d2c2690419 0xd7c1ed49a788f2)))))))) (q (q (q (q (q (q (q (w 0x267e23d899e86bf 0x8722adc7850ab5 0x1fc05049a98a52 0x13ec28043b38766) (w 0x12c44ca84ac9357 0x26b627184b4932b 0x188a4d7c22d0439 0xf5c25849b1845a)) (q (w 0x26ce12e82b887af 0xcd401383670609 0x1c00885d2936b 0x86a2e9c71b001a) (w 0xc3c435471b826e 0x10560f28414936f 0xcf41c380430635 0xf6418249b9866a))) (q (q (w 0x102c19f43d9805e 0xc409f440b86b6 0x12bc25681ab1377 0x13040de814a937b) (w 0xa2c2a6414b897a 0x213e217884e837b 0x32054c0af0151 0x5ca1d6c3a3075a)) (q (w 0x8324dfc02d0046 0x9a43f145fd8bfa 0x113c3cd47e38a5a 0x10dc131875c8f37) (w 0x1640ef89269383 0x1abe28f86ae924f 0x33a4e1c2ad0451 0x1abc35049c580b2)))) (q (q (q (w 0x1abe053824a8d43 0x15524e3c3670601 0x272e29689c988da 0xf824e6c42f0ed5) (w 0x9343e549cf85ee 0xf4e1e984ac8f97 0x11024e8c37f0935 0xfe424d49d386a6)) (q (w 0x143440049d5876a 0xf2a477c8ef06de 0x1f9c4c249d78f72 0x276621785668fcf) (w 0x14224edc0310601 0xf624eec4e50762 0xfe430243d986ca 0x277e11686548c0b))) (q (q (w 0x102a1afc36106bd 0x11241a2440b8996 0x1b0c0368680868b 0x1b0c032870a93c3) (w 0x1084216833e93c7 0x201624e880493cb 0x83a4bac28912e9 0x200c1e349e7825a)) (q (w 0x25b2401c3bd05c6 0x7e4284496d8d42 0x1ee410949e989ce 0x107c12683cb0f73) (w 0x1d424f5c5470a92 0x179432549ed8ac2 0x192e1b3854e8bcb 0x1b5a40ac4eb1029))))) (q (q (q (q (w 0xd944ed49ef8a3e 0x137c4b384ad095e 0xf0c05f83ec93b7 0xed420249f18616) (w 0x22624f9c495092e 0x143c28a853f0f32 0x27de18584bc93eb 0xa1c2a749f9893a)) (q (w 0xfe424849fb89ce 0x2fc1f549fd876a 0x2fc18787f893ff 0x1fe6350875107d2) (w 0x122500c30b07d9 0x73e0e784fb0632 0x125a18cc9d10929 0x8a24e8c3b108ae))) (q (q (w 0x17ea501c2a30462 0x11c42aa4a058c66 0x41c07a45338a66 0x11c423987aa81eb) (w 0x8041064a078d42 0x122c1a984889413 0x1ebe35087ae9417 0x172a2ffc6a10bfd)) (q (w 0x1a842af45cb8d42 0x635080008abf 0x15b22b1c6a10ac5 0x1a842b2456d8d42) (w 0x15ae350856a8acb 0x16e22dbc6a10b6d 0x1a842d945b98d42 0x15a635085688b67)))) (q (q (q (w 0x6122d7c6a10b5d 0x1a8447441858d42 0x1eae35087aa91d3 0x78a480c6a11201) (w 0x1a8447241e38d42 0x1946350865091cb 0x14222fec6a10bf9 0xe443d546a1871e)) (q (w 0x283e28d86e6941b 0x16fc3104a118a3e 0x193a310c9d30b7f 0xddc18682ef0aca) (w 0x1eaa177c7451002 0x1372327c60103ba 0x127440284a906b2 0x68c28149d3824a))) (q (q (w 0x15ac2ce4a13835e 0x147c3774a158222 0x286628c86f0942f 0x10844a14a1b8a3e) (w 0x12744be442188ce 0x146428d873a92fb 0x13941d784fe943b 0x28862b6833e943f)) (q (w 0x288e1c883090645 0xf3a450c89b1141 0x84628982110942 0x192a1e7c4df0a11) (w 0x49410744a186ca 0x5ec01281748c97 0x6cc0d880f0804b 0x61c0c6828c8367)))))) (q (q (q (q (q (w 0x6160c285ce831b 0x17e22e7c22d0435 0x2882512c46b08ce 0x2dc1f04a2785ba) (w 0x28ae09282129453 0x1baa414c8290951 0x194a375c73f0a3e 0x9642dc46538b72)) (q (w 0x1d4c3a2473f849e 0x24b23a9c7590eda 0x98c44c843d13ea 0x80410185ca925b) (w 0x28be217883a945b 0x259a518c4ef0b65 0xfe43cf4a3388a2 0x28de17587f8946b))) (q (q (w 0x1d645004a39879a 0x28f608d817c9477 0x28fe0a5856b0b41 0x84a520c4230f5d) (w 0x14444fb4a438236 0x19cc30b863f0e8a 0xafa4fbc46d1396 0x1e64419492f925e)) (q (w 0x1fb40b347998a76 0xb8c1e64833857e 0x291e15182ce948b 0x28f2524c04b02f5) (w 0x28f619584ab0096 0x1552525c2010415 0x1a1a526c46f09da 0x109c1df4a4f85c6)))) (q (q (q (w 0x11c41f443bf85c6 0x294e18583c114a3 0x1302323c5690c8d 0x76c0b34a558b96) (w 0x16c41d041218242 0x16c606188808743 0x1232440c473067d 0x295e1ca832b06ae)) (q (w 0x15c02885630b79 0xa542ab456383c2 0x33c02a856a8aaf 0xcae02f832a94b3) (w 0x296e05f80c10ad9 0x101252ec231059d 0xede24b8495076e 0x297e14b82950b6d))) (q (q (w 0x17fa52ec2a314b9 0x216a530c213023a 0x142c25f40b38166 0x142e1aa8542897f) (w 0x32a42dc4331265 0xfb2499c04f0182 0x298e52d856d0622 0x133c0c181150a2d)) (q (w 0x60e2078516822b 0xde63fc830f06f1 0x11cc1f483771289 0x4541bc85f886ef) (w 0x1d641de80010aca 0xed420140018f9a 0x264a08ac339066e 0x136429e437988f6))))) (q (q (q (q (w 0x59c0db8112881f 0xb405d411382c6 0x2792267c8dd11c2 0xf40b14a6594b6) (w 0x299e0ed85b2807b 0x1ffa298c5310a79 0x32c1ba801b063e 0xd5c3a8841307da)) (q (w 0xc7e1de83cb079a 0xdd6109819f09b9 0x84a209c64d09b9 0x297a26ec2590252) (w 0x9842074a698242 0x14c61298530881f 0x29ae17283091441 0x29b608e82590425))) (q (q (w 0xdd609283750bf5 0x1562024c0850091 0x1b5a537c535048a 0x17e2538c68b0506) (w 0x292a539c439084e 0xd5c4b64a4b84ae 0x20a1abc3cb079a 0x9f445e4083837e)) (q (w 0xdd63268374837f 0x29ae16e830d14d5 0x58a01ec0370079 0xf41f68039006a) (w 0xe61048516806b 0xf608e82650425 0x13a20c8c6eb0321 0x1bac15342658dd6)))) (q (q (q (w 0x13a63758830854f 0xa2a28bc6eb0e95 0x1bac425428b8dd6 0x20c637588488e97) (w 0x2082424c6eb1135 0x1bac45948218dd6 0x63e375818e9097 0x234244dc6eb119d)) (q (w 0x1bac3fe48b38dd6 0x1e37580068ffb 0x320f4c6eb03d1 0x1bac008400d8dd6) (w 0x233e37588e28023 0x24aa468c6eb11f9 0x1bac4a548e38dd6 0x18ee375863a91fb))) (q (q (w 0x196a0fbc6eb03ed 0x1bac40c465b8dd6 0x105637584149033 0x6f21d6c6eb0759) (w 0x1bac45041bd8dd6 0x67e0cf84da8dd7 0x17da450c0c50451 0xeb4495c0070022)) (q (w 0x252e0838992875b 0x29d60fd889f1135 0x1a5608081090d29 0x1052099c1331359) (w 0x26b616882cb053a 0x9c445984150cbd 0xac44c8465f935a 0x264624e84a88563))))))) (q (q (q (q (q (q (w 0x150a4d6c03b0295 0xdc1f64a7784ba 0x82e287820a806f 0x29e612782590b6d) (w 0x87a105c20b0a7d 0x12742554a7b822e 0x29fe145854a94fb 0x642540c04d0199)) (q (w 0x173a541c1e703e6 0xaac0c84a85826e 0x12740a54a87855a 0x14240e387fc9513) (w 0x13941d78a1f0a92 0x2a3609885ce9517 0x24aa547c01f06ad 0xa740c84a91801a))) (q (q (w 0x28de51b86e4853b 0x2222549c1090dc5 0x228254ac1fb1372 0x92c0c84a9782a6) (w 0x2a6e54387c29533 0x2a7e1438a9d8ffa 0x31c0a781e71491 0x2a86084865e9493)) (q (w 0x226a0f7c1ef054d 0x10561408271082a 0x289a14ec2a10539 0x46450142a185ca) (w 0x289e1d384969407 0x20e654388390321 0x13a215bc8a7056d 0x40c40c4aa383f6)))) (q (q (q (w 0x27740e38a1e9033 0x50c0ba4aa58516 0x10f41348540954f 0x8bc35845419132) (w 0x1c2a117c1170d3e 0x1b4a061c0c50186 0x2a6c3a54aa98a3e 0x1954061821d10b2)) (q (w 0x1d2c546422f845e 0x30c11482ad150e 0x2ac058870b02a6 0x1e3a117c6b1045e) (w 0x19561de88670862 0x2a72496c52d1259 0x24b43a0821d10b2 0x30c2928737093a))) (q (q (w 0x277c4d887310d62 0x210a496c69b077a 0x1652421c52d04c6 0x165621d82e900ee) (w 0x9d40a78a83137d 0x1ac4061866f0ffa 0x26fe1de88430e82 0x29c54387c31531)) (q (w 0x19bc2e780bb0262 0x1ac41e289bf153e 0xef434d88430e82 0x1d0a117c22f125a) (w 0x147c117892d8a46 0x9ec3a680c2845f 0x86c098829c937f 0x2ac38581530452))))) (q (q (q (q (w 0x9ec3a689bf043a 0x8bc28f86b10dfa 0x14fc296892c937f 0x1f1433489af049a) (w 0x23743a0843d1132 0x1ca43bd8a7493bf 0x1d0421e877908da 0x29429184cf0e86)) (q (w 0x277c35883c5017a 0x133e1de86fd0d36 0x9e4418829d0f85 0x92c053870a84f3) (w 0x1f0c114819102a6 0x19bc2e78131053a 0x1a6c4ef84cf04f2 0x147c1de86b10dfa))) (q (q (w 0x8be554822f137e 0x15aa13cc1e70049 0x8b436944cf802a 0x8be11785cf846a) (w 0x1f024dfc8430d35 0x187a4efc21b0236 0x27441d38a75888e 0x5ea546c499092a)) (q (w 0xaea54cc1e702a2 0x11e430f42bb83b2 0x2a763ea87409537 0x1412513c479144d) (w 0x15140f38aa989f6 0x11f430f4aab8ffa 0x2ab6218886088fb 0x1c6a557c22f0dd9)))) (q (q (q (w 0x5e40be81c30ffa 0x1c6e29087368387 0x70a4a9c9530955 0x27e20e1c1370f92) (w 0x13ac307478b8f16 0x183e18589f90646 0x146c42284d50dce 0x19a437782e3049a)) (q (w 0x1f143e685ef0c6a 0xb8c1e686070c1a 0x8bc10d86dd077a 0x1f2611786e5155e) (w 0x46c1de897d0dcd 0x1f2411786dd0a36 0x1f2611786e5155e 0x18440be858d10a9))) (q (q (w 0x25f41e68a830236 0xb8c1de89df04ea 0x146c373849d0d46 0x25f6200852a90ab) (w 0x1f24557822f10a9 0x8bc372822f0dba 0x12bc01789c68f93 0x4dc311802f8962)) (q (w 0xbc10f4855878a 0x1f2642a87c8938f 0x224242acaaf1156 0x1e3e21783bd0f1e) (w 0x1bbc37189df88da 0x2ace1dc88969563 0x286c42a822f1561 0xc1c0a54ab1955e)))))) (q (q (q (q (q (w 0xe3c4f283370b46 0xf3424588db05b6 0x1d643c686410c4a 0x22da19bc6150c32) (w 0xbac3e089870256 0x10b419b89b70ff2 0x12741de842108da 0x146c37389430257)) (q (w 0x202c2fb803300ca 0x195434582890e9a 0x1b640ae83bd0dca 0x1bc4371846d0a6e) (w 0x8bc42a8ab10a32 0x1e0219bcaaf0f92 0x1a2a2d1c3bd08da 0x25b242ac5f70156))) (q (q (w 0x39c1e8807700e6 0x189c06085990f1a 0x11b443387810c5e 0x1b641de86f10cfa) (w 0x28c10d824d0862 0xf1442a80df0176 0x1b445586e30c46 0x70c28c806500d6)) (q (w 0xcdc24f81371562 0x2abc11787c9063a 0x226c0d582d080db 0x1efc1e340738212) (w 0x8bc03686c68387 0xcde06d861e80db 0x8bc036823b0dd9 0xf1e20f896680db)))) (q (q (q (w 0x268a1e8c5ef0651 0x1b4363462388b2 0x147c378406d845e 0x1ac405e8a9e845f) (w 0xe9c5554781845a 0x1f2622b8a748f7f 0x215627082f50969 0x265a23ec47f08f9)) (q (w 0x139c15348b7805e 0x9f41648549126e 0x25b611d89ef03f6 0xcbe284832f0959) (w 0xb8c1de87871401 0x11cc531840a8f0f 0x4b446b87510406 0x1f044c386150c0e))) (q (q (w 0x12741de890d079a 0x45403589e291af 0xfb453183070146 0x28e384815d07ca) (w 0x1d6c10984a512b9 0x97430e86150aee 0x1d440518880894b 0x235c16d82eb094a)) (q (w 0xf1441d84f1084e 0x1b412e8709077a 0x22043fc40a38a5a 0x109c0968a5b1103) (w 0xec41d84f10f82 0xef448686150c7a 0x14b4036825d0e12 0x220201dc49d0e86))))) (q (q (q (q (w 0x30452d84a5084e 0xec17582e91076 0x1c2403683bd0146 0x1bb201dc7430a5a) (w 0x129639b80a38a4a 0xa5c15b403b8076 0x137409685fd056f 0x19c430885770426)) (q (w 0x13c61e686870bae 0x161406080510195 0xef41718a4f09e2 0xcf41be831a9103) (w 0xe4303437d8672 0x227201cc3cd0f82 0x1d6c343895d05b6 0x18542bb8a4304ba))) (q (q (w 0x12d244ec25d0c3a 0xa8209cc13905f6 0x1f1418f44b588e6 0x17042e487590b16) (w 0x1a1c2c280ca863f 0xafa46bc01f0032 0x1d123cac48d0f2a 0x1d6451c478b8f16)) (q (w 0x33c2c285830f1a 0x574216812b0096 0x27b406083bd0842 0x832095c94308da) (w 0x18f42bb89ad0a26 0x24361e686870c22 0x265e21c84270f55 0x2072323c64709b5)))) (q (q (q (w 0x187a40ec8130862 0xec430f49a3874e 0x126c24a831908ea 0x27b24dbc31d080a) (w 0x1cda4f2c465017a 0xec38a4a398a4a 0xf9441d841f136e 0x210c34d8103078a)) (q (w 0xee0368743077a 0x2a1c0b581690451 0x21542708133130a 0x279401d873105ea) (w 0x11d423c861f0dda 0x26dc38a86b113e6 0x107c421869b0206 0x1b43a183bd1076))) (q (q (w 0x1bb201dc3c507ca 0x1ca401d81698a46 0x1bf451786fd0e82 0x28e201dc74100da) (w 0x26820b5c3e90616 0x11d423c861f0f92 0x9a44c744e1951a 0x297437648559132)) (q (w 0x20fa44cc1fb0212 0x272c29d848509d6 0x1d0a41fc52d08da 0x19a441f898f82d2) (w 0x1db43c686270f8a 0x10bc1de83cb0c0e 0x7ec3a088990e52 0x226628f803b8076))))))))) (q (q (q (q (q (q (q (q (w 0xa84539859f1219 0x27c41f480c108e6 0x5741de830b1402 0x2274507842700da) (w 0x97441d88810dca 0x1b5c036852d0db2 0x1e92440c8990076 0x20ec20f86dd07fe)) (q (w 0xec03688810dae 0x220644c86f11132 0x262a44ec5190075 0x2274440490d87fe) (w 0x2276421868a9103 0x40c1de88990de2 0x226436b48819102 0x220601d85191102))) (q (q (w 0x127430784d5130d 0x261e50b803a8c1f 0x36c07648819102 0x262e51786e281db) (w 0x1b5c44c888100da 0x11b409548819132 0x22044c3412b877a 0x22660e685169103)) (q (w 0x84451e84d50d41 0x15dc21e82690a82 0x183431a85ef0c22 0x2262108c2e3079a) (w 0x43437582cf030e 0x1bae28d86988d43 0x46608b811902e9 0xef429682110dd5)))) (q (q (q (w 0x183c50e823d03f6 0x14ac20081190d42 0x8f41f283c503f6 0x181c3e6831d093e) (w 0xb8c1e6860d0bde 0x1b401d8881077a 0x183e28f86e28423 0x8f4350c9251156)) (q (w 0x846108803b1102 0x22040fd883f1435 0x189c303876d0076 0xf2c3e286690f1a) (w 0x8461de8211085e 0x1bae0fd81191545 0x12ba44cc51f0dc9 0x1a2c2a084d500e6))) (q (q (w 0x46429683bd0dd6 0x14ac200806d03f6 0xf1418e88990a3e 0xec440823d07ca) (w 0x22ac36e42118422 0x84435046eb8dc6 0x286c01d8881047a 0x7ec41f42118076)) (q (w 0x1e3431386070eda 0x10bc1e587c50cd2 0x22041088a1b077a 0x288201dc9870076) (w 0xf2a108c311061e 0x964088483f8852 0x13c2440c20d041e 0xe6289850f0072))))) (q (q (q (q (w 0x161430a80370195 0x280451c40378182 0xcde19b80f6930f 0x26de029856b14bd) (w 0xf341e582eb14c9 0x299424449e5877a 0x1e342bb862713ce 0x245a4f2c9e50c22)) (q (w 0xcec38a49e783b2 0x12c183838f0642 0x189c067886b0916 0x181c3c6858d0eb2) (w 0xf9424184030c22 0x115430f4321878a 0xe0430f433b888a 0x21ae3ac816a8703))) (q (q (w 0xef417183cd0c0e 0x2a1c1c680fa943b 0x137c1d387dd09fe 0x1a6c4eb87709443) (w 0x26aa3b8c41f08b2 0x22f413b828b1506 0x1184226861f09be 0x187c55287b684ef)) (q (w 0x13844f9840508ea 0x40c22c86b1144e 0xec1f283c508b3 0xaec2dc44618e52) (w 0x177426e8a0914be 0x96c2c2858b0f6a 0x33c0298a5a8577 0xcfc2fa82bb0192)))) (q (q (q (w 0x11cc12d83bd0b2a 0x25fc07a44e188e2 0x2f4308808b0b32 0x115443083cb0c3e) (w 0x41c1db841f088a 0xf1423284e10d02 0x96c38483bd07ca 0x149427e40f58d36)) (q (w 0x10140c68a1f076f 0xec4272849b0a9e 0x27cc51384750c3e 0x1f7454347b78a46) (w 0x166407280d101ee 0x187c3088479074e 0x107c22284550796 0xef41f283c50f6e))) (q (q (w 0x209a068c69b0d62 0x96c171868700b6 0x296c15d89548f6f 0x96c2ca833f0bea) (w 0x92420e42bb877a 0xeda146c54b051a 0xede50f89dd03ce 0xedc30f84750519)) (q (w 0xa361da87dd0a46 0x23c15aca5f0569 0x166406784dd01ce 0x15ac2ef858d0aee) (w 0x96c1e5865d0c22 0xa341b682ba811f 0x1c54047841f0852 0x34408386810f6e)))))) (q (q (q (q (q (w 0x27b405e80bf0182 0xef4291874301ea 0xacc384803b040e 0x1a6c036825b0e52) (w 0x17bc511428d88c2 0xf3401c860d13ca 0x27b406083bd05c6 0x4ac51c403988da)) (q (w 0xec29b80390e2a 0x1bb4146806d0e12 0xede2728546851b 0xa36376828d1259) (w 0x165634d86551259 0x235c2f089870409 0x84c2fc86870eb2 0xc7c21d85850b06))) (q (q (w 0x1c241de88610192 0x84a102c69b04b6 0x1ed43c68687151e 0x1ede4b387308cbb) (w 0x163a46bc28d0076 0x39400b80d50aca 0x16342cc80cf01ce 0x1dc41e582010c22)) (q (w 0x2fc06088d7083e 0xef42398471040a 0x1b412d828d0e12 0x148c3a184610d36) (w 0x5e37687290076 0x39c00c819b1429 0x15dc2cc80cf0426 0x107c1e586110b1a)))) (q (q (q (w 0x27b405f80c10f6e 0xec0ae83bd002e 0x1b412d828d0e12 0x24b200bc4610d36) (w 0x9dc3db419b88da 0x1654102c7310d62 0xec376828d002e 0xec1188aa0802f)) (q (w 0x1bb400b86fd0d62 0x13d418d42778e52 0x137c45989b509f6 0x7ec28482c90a0e) (w 0x121c1c7839b0e2a 0x204c218878d0c4e 0x41408086810d36 0xf941e2812f0546))) (q (q (w 0x1ac4118865f077a 0xf9424184030336 0xa36376812f878a 0xec00b86fd04ee) (w 0x118632084bc84ef 0x20f225ec51f0dcd 0x1e341e683cb078e 0x13cc042892a878f)) (q (w 0x141c04f89dd088a 0x19f408381fd1326 0xc9c1c7804b00b6 0x2fc1f382a10646) (w 0x16142f580370192 0x147c36c86e3078e 0xec13b83bd097a 0xc74238847308ca))))) (q (q (q (q (w 0xef42b08a00806f 0x144c24e888089e7 0x15ac2ce85a10296 0x1f342f7832700ae) (w 0x1844303860d0aee 0x1b620a5c2a1079a 0x3040a545618a3e 0xdc18584f3017e)) (q (w 0x1584036815d077a 0xde238847304ee 0xfa430a851f078d 0xc7401b8a110616) (w 0xde13b803b077a 0x5c442b89dd0609 0x1e7c013833502de 0x290c42b414b876a))) (q (q (w 0x138430886e50aee 0x107c33e825b0796 0x188c24881070d16 0xed41de8465121a) (w 0x5c428344e187fe 0xf3416d833d1372 0x13841f486150f1a 0xed41ff814b060e)) (q (w 0x12dc37186eb0dba 0xef41f283c51422 0xdc25bc51f0ac2 0xde01d827700da) (w 0x137c42b811b13d5 0xef428f80390dca 0xec13b856100da 0x259c3724039806e)))) (q (q (q (w 0x146c25e812b09c3 0x158429b851f0dba 0x9dc01c8943083e 0xef401b846d0076) (w 0xb2a01bc2771436 0x404274803983de 0x72c13c8aa68077 0x142416484df1166)) (q (w 0x1f740fd82a70a0e 0x121c28f838f0d46 0x10c4409878d0c4e 0x4ae2368207077a) (w 0x1a8a0f7c51f0d15 0xee05e803b1406 0xa0c01d891b0ef1 0x27bc236812b03de))) (q (q (w 0x8f436b403b9436 0xb42095c51f0076 0xe608484150072 0xe40f7c51f0d45) (w 0x27bc036812b0c1e 0x8f411a86d68073 0xb8c3de40398072 0x1eec1e5406d824a)) (q (w 0x9e620f89428257 0x147c53888bd0dc9 0x158645e88f489e7 0x1d644b38a370799) (w 0x107c21680c10f1a 0x250c4f685850b06 0x233c33e89c50842 0x1a8c35a86d9077a))))))) (q (q (q (q (q (q (w 0x1b428987c08b1f 0x16762bc875080db 0x1b609282e300d9 0x12644b184450759) (w 0xeb654988ad092a 0x18522d0c06d0db9 0xc2c1de83e9078e 0x15e450043c78dba)) (q (w 0x11cc23882a08c47 0x30405f88c9078e 0x1b74185805f0c46 0xf1e02f86228543) (w 0xef440e8a710b1d 0x147c28d86e708da 0xa044dd458f8072 0x137c45e84ad095e))) (q (q (w 0x220c27946238dca 0x163c36e85a10616 0xe41de86e70d6a 0x1582279c51f0a36) (w 0x147c363823904fa 0x258a279c4f30072 0x11d454845619526 0x22b42b083ad0b1f)) (q (w 0x1b641de82a0875b 0x2a4c1ff83ac8543 0x146c37186e70542 0xe435a84f30a3e) (w 0x18d42fd40398a3e 0xa86308860d0aee 0x15dc01ec03d0bfd 0x286a1d6c0c10c22)))) (q (q (q (w 0x8cc36340398072 0x13542fd44f38472 0x18542a785770c66 0x1de41f5841f0c3a) (w 0x13c5304561877a 0x84a18fc59d063e 0x93430e85a18aee 0x158609285610ea2)) (q (w 0x17fe10987cb0bf5 0x1ba201cc03913dd 0xe601c87718a3e 0x1b8c3dbc3ff0db9) (w 0x1ef633280ca8f77 0xcbe26f81fb065d 0x1f2e28f823d0d69 0x1b1a440c51f0d69))) (q (q (w 0x147c440803b12da 0xe450884c50f96 0x13143e5852b0f76 0x147c01c8a110986) (w 0x8e428f86228073 0x81c311403b847a 0x6fc372462382ba 0x6fe28f86230d8e)) (q (w 0x1b94295832f13b5 0xec28f83c50d6a 0x147c36b8039037e 0xee04681908073) (w 0x26ec18082810941 0x137c25684af0062 0xbec09e84b08063 0x131445e8730837f))))) (q (q (q (q (w 0xc0602c886485f7 0xcbe0e981ff0d02 0x18cc1e586db0bf5 0x2712250c7b50f1a) (w 0x1a04257c6110b1a 0x1a6c3bd81051026 0x1bb2311c3bd0202 0x1b6e31182cb0546)) (q (w 0x1bb2290c5210e85 0x1dec32f48838462 0x4be44186ed025e 0x22b636180390d62) (w 0x233e232841f13e5 0x240a46bc0390145 0x6a647081410352 0x235e01c88d70e6d))) (q (q (w 0xcbc45e81250e61 0x188c15182cd0da6 0xe40ae86db0482 0x6a2197c03905f6) (w 0x8ac337815d117a 0xcbc01c81a98dda 0xcbe46b8039115a 0xef455683ad1025)) (q (w 0xc7e2b0831e875b 0x1d643e2883f0ff1 0xbac17485c10b92 0x127409287c10426) (w 0xed41e74561877a 0x1f1446c8356879f 0x19742c2803d0b92 0xc7c06080bf0ac2)))) (q (q (q (w 0x1ac445981b5077a 0x1cf4384824d0da6 0xc7e13e82830d36 0x131439881f7079d) (w 0x4944f543578d62 0xf3c4f987310a8a 0xef41f283c503ee 0x9f436982710d62)) (q (w 0xd5c311831f08ca 0x22cc0da83ad0e52 0xa0c34d86d30d62 0x1cf4384824d04fa) (w 0x1c5446b832f04e2 0xa34394431f8072 0xe43588883082a 0xe4197831f0d86))) (q (q (w 0xc7e3328212851b 0xc2036c4c900d9 0xef4036873102ba 0xf14146831d0da6) (w 0x11e41c140318072 0xc409786c280db 0x6a2018c0390d62 0x4be01c803104fa)) (q (w 0x12920d4c137116d 0x9dc0d487310986 0xc741e2812f0d86 0x1cf4018827d051a) (w 0x128c10940318072 0x187430a85770d0e 0xc401c86fc825f 0xe628d80a28063)))))) (q (q (q (q (q (w 0x225a0d4c51b0a41 0x217c107427783da 0x18d45318374851b 0x184430682030aee) (w 0xba417583cb0256 0xef4092849d0f82 0x1314373412b898a 0x135420f83cb0542)) (q (w 0x147c37285490a96 0x1b1a150c039077a 0xa86150832f8a3e 0x18d41abc4c51321) (w 0x27ac2e384d506eb 0x13fa1c1c1250426 0xe0c37343ad89f6 0xe428f86e5077a))) (q (q (w 0x236a150c2a1049a 0x17e431286190c82 0xef42b280010ff2 0x49c17587c08707) (w 0x30405f842d0706 0xef44f684211286 0x217a1c1c49d098a 0xa8419744158cda)) (q (w 0x172c48088288543 0x83c12782030ad6 0x18e42bb821314da 0x107c2a784d506ae) (w 0x1f0417585370256 0x49430a8035093a 0xef401884a10b4e 0xd6384873d098a)))) (q (q (q (w 0x64c0b08a8712e5 0x296c32689d31182 0x3242628125017a 0x1c2415985370486) (w 0xba417580310d62 0x131424e83bd0f82 0x162c369812506ae 0x171c2e485ab0c6a)) (q (w 0xd412681250426 0x1b4c39880390e6e 0xd615086ed0542 0x4ae26f89bd1179) (w 0x11342a64035806a 0x834431874682c3 0x1b0a0c9c3bd13ca 0xd601a82a19102))) (q (q (w 0x1136101820114a9 0x15642aa82950f5d 0xfa406084b48943 0xfb653583bd07da) (w 0xe8c251c4790921 0x12d62c289c4894b 0x1486060804f0b39 0x20ba2a7c2010f55)) (q (w 0x10543cb456180be 0xae0158368882b 0xde21b4c4c51009 0x6644724379820e) (w 0x1ce08b80728b3b 0x27d22e5c2310cbd 0xb4c3ff460d887a 0x84616a821085a7))))) (q (q (q (q (w 0x10820e7c4f5039d 0xfec29542d58782 0x13d626189f88843 0x1fe20e5c1cb039d) (w 0xc1c19a41cf877a 0x250a32ec2db0c47 0x9e43d4465f8f62 0xe0c37283bd0512)) (q (w 0x81c374846d0db2 0x9e440e868a84f3 0x11b428d86e7077a 0x1d64528800084f3) (w 0x30430382eb05d2 0xf2c0e18307017e 0x107c26a89b510c2 0xef41e2854b0a92))) (q (q (w 0x163c24846db893a 0xeb454844a5894a 0x1ff425284450a8a 0x81c1da8a8b0db6) (w 0x131437286a30db2 0x137c10a458f8dca 0x1b8c3dd858f1156 0x1b7428d86e704f2)) (q (w 0x11d42228490842b 0x286c28f821484f3 0x232210ac881006a 0x131c4ed831d107a) (w 0x147c28d86e70616 0x17c18e83bd078a 0x141a10ac2151102 0x13c227dc3a509f6)))) (q (q (q (w 0x64c0e7850f05d6 0x250c21682d5025e 0x11b44f680c1077a 0x152c12684e10327) (w 0x250c20f851b097a 0xdc36c83bd08da 0x12dc16ac0310dd2 0xc411a86c70dd2)) (q (w 0x183c28f82d4846b 0x10b624186a085ab 0x8d421682d5065d 0x197a11aca1b042a) (w 0x183c23683bd0a3e 0x8d411d842d1436 0x16c0674235842a 0xdc2618a1085ab))) (q (q (w 0x276c37240378062 0xc741e280370a3e 0xde10a82350ee2 0x130210ac3750b8d) (w 0xdc0b442358422 0x29e40c9873686eb 0xbac0da856b0a4a 0x1ac4384820514fe)) (q (w 0xf3432a869b0dda 0xdc39e80170642 0xc42368943083e 0x27b405f80c1077a) (w 0xdc1ba874308da 0x28a0c9c0370e52 0x10a415d4375806e 0x3440838681011e)))))))) (q (q (q (q (q (q (q (w 0x2f405f80c1061e 0x3d409789ed07d2 0x5c1598709077a 0x96c39b873d0dda) (w 0xf9401a84590d36 0xdc3698031078a 0x22f412480fc811f 0x187c061838d0712)) (q (w 0x115409c84ff1506 0x259c26f83cf088a 0x1ac4543808f0e62 0x64c37683b50fba) (w 0x263c01b86d3006a 0x2a6a047c03706ea 0x291410240d188ea 0x11b432a83210d36))) (q (q (w 0xd41de8729125a 0x3d601b808f0e2a 0xc400b84c31471 0x1a0200bc0370e7a) (w 0x28842c6810705aa 0x34430f80bd0c22 0x111422a88610ed6 0x5c3988967083e)) (q (w 0xd435883bd01ea 0x1bb401b808f0e2a 0xac453f4035806e 0x1cf41c18a38811f) (w 0xd437682070e12 0x203a07ac03708da 0x3f61de83c90cba 0x247c07e841f0a99)))) (q (q (q (w 0xd401b828902c2 0x2714340412f89be 0x18bc1dc858d0273 0x1a6c218886701fa) (w 0x3d43988321025e 0x160a07ac03708da 0x1c5402f80cf10d6 0x11b437683bd01ea)) (q (w 0xf141f28403006e 0x3d601b87430e52 0x278c3858a9914fd 0x107c144874d1016) (w 0xef432a89430d36 0xd4116846d0d62 0x26c207ec0370d86 0x28743988137005e))) (q (q (w 0x1d0c23683c50e2a 0x1b0c07e8035006e 0x1bb43a1872901ea 0x14dc54e402f806e) (w 0x163446c800081eb 0x152207ec6110c0e 0x70c4a484d50ffa 0x41c4f482db0056)) (q (w 0x1641838681022a 0x1d6406783e90096 0xf2c30886070b1a 0x3d41da86b1077a) (w 0xf941e28037006a 0x186427684608057 0x15b40e78211067e 0x10a407e83cd05d6))))) (q (q (q (q (w 0x1274262802b0876 0x1cf41de85250e6e 0x148437682070e12 0x1a6c4f680bf0d86) (w 0xd4017874301ea 0x1abc05d402b806e 0x1f0c4d7866f11a2 0x8b435880bd0f02)) (q (w 0x163452487fc81fb 0xfac20f861d0a96 0xdc35883bd0ef2 0x3f208ac035045a) (w 0x2a743ee8115150e 0x1ac41e285370056 0xbc1da86ed006a 0x57c4a9402b806e))) (q (q (w 0x131400084c105d2 0x1cdc46c80cf093a 0x181c292858d0f9a 0x2fc06083e70c22) (w 0x1c241de88610796 0x1b0c3768035040e 0x1d415a4001806e 0x15fc2ee809701c2)) (q (w 0x77c06785890b16 0x180c340839d00b2 0x125c2da85f5020e 0x1c2439e841f0876) (w 0xc7400086c30906 0x11c42398465076a 0xc401580f50d36 0xdc01a802f0e86)))) (q (q (q (w 0x9601280c28003 0x1ff454f814f03ce 0x2342015c22d0d62 0x2ec3e180a70496) (w 0xac4d7866f1146 0x8b43ee8a87152e 0x1ac41e280f50002 0xed401a80370dda)) (q (w 0x1ff445e4001805e 0xf3c26f84ff038e 0x1ac41da80010e62 0x60178035006e) (w 0x5c015c8370d85 0xef452286110b1a 0xdc00087150dda 0xc61de816a802f))) (q (q (w 0x131c4f883ed064d 0x11c451c805f0616 0x16243ac85ef0062 0x1cf4361802b0b06) (w 0x1c5437687430e12 0xcea000c0370002 0x1ac454289670f7e 0xd400b87310002)) (q (w 0x601780370dda 0x5e54388bf1071 0x601b81690001 0x83a015c7b50519) (w 0x1db4015402f8246 0xae2015c5d50bae 0x107c4014031882a 0xde0818496806b)))))) (q (q (q (q (q (w 0x34203ac3a9092d 0x34424b40e18762 0xe8c4d340f58206 0x4563fe854a81fb) (w 0x17ec52b824f0b39 0x18cc2f7862f0426 0x16242c681d50f6a 0x4be06788650b0a)) (q (w 0x57e02f81250992 0x58602f812510dd 0x4be092805f025d 0x4943da86330bfd) (w 0x64e3b380c882d7 0x83a015c02b0579 0x70e10180bf11ee 0x297c53c879d14d9))) (q (q (w 0x70c015856b052e 0xae02a804f08da 0x64e1e180bf0325 0x17f20e7c7550191) (w 0x81626e8213025a 0x2812107ca5f0061 0x297c15c42118f6a 0x92605687b2845b)) (q (w 0xc5c06280630091 0x8cc210404982ae 0x55e0b5882680c7 0x11e4125c08b01f5) (w 0x111422a85d28513 0x3ec1bf809e851b 0x147c38e42b18116 0x112422d861e856b)))) (q (q (q (w 0x7160e281908577 0x1622183c04b1059 0x6ac0c8431787a2 0x94412f85b68643) (w 0x84c0ca82be8677 0x117c53f437584b2 0x3400882d686ff 0xd3617f82fd069a)) (q (w 0x1d5a1c1c8e307c1 0xbba186c051061a 0xf0429981f5052e 0xbbe23683910ca2) (w 0x2142186c0c10619 0x268c07a438d88be 0xae414a8900873b 0x1ab446f43a3857e))) (q (q (w 0x2621d4ca0b0916 0x13ec15d43c9810a 0x9c40fb88b312ce 0xf6a1e7c6b1117a) (w 0x1da410643d18892 0x16142c187b50eb2 0xaec2a289aa87cf 0x1ac413881f71166)) (q (w 0x53c01287c287d7 0x7dc45982a30462 0x322012c6b104e2 0x12c55943e787ce) (w 0x16144e280cf0d02 0xf3c39884c502d6 0x1ed401e43ed8d86 0x100e02f80cf0b0a))))) (q (q (q (q (w 0x13140b584b50d01 0xf3c1f68731020a 0xf9c06084030e2a 0x93439e870907d6) (w 0x9c40fb82830d36 0x1b0c35888b3036a 0x231c2ce4025804a 0x84432583010402)) (q (w 0xf3c17d8731024a 0x121c1cd83990e2a 0x16343da87cd0c5e 0x14dc4e285850b06) (w 0x12d217dc41f0d86 0x14441f443cf82d6 0xfb60e9880c87d7 0xac4079841b01f5))) (q (q (w 0xbec1e742b18112 0x1bb4151891d0d02 0x1b0c0518737098a 0x16c38a42fb88da) (w 0x25441ed43cf8d02 0xf9a20ac547131a 0xc5c0674429849a 0x19f416182b0862f)) (q (w 0x33c4e2895f0096 0x1724201858b0dba 0x7dc0da80bd0182 0x22cc2148213054e) (w 0xf94126828104e2 0x1ba435186d90906 0x19f2201c6f108da 0xa9c2c2891d138a)))) (q (q (q (w 0x152426a84e70422 0x147c351868b0806 0x226444084c5024a 0x4ae09589771422) (w 0xbc617885a510f1 0x96c18fc31f019d 0x137c1e989668807 0x1056294841487a7)) (q (w 0x14aa214c6630651 0xf544cd442d8472 0x27bc13e842d0a96 0x10c600880b8885b) (w 0x10c20b5c45102d5 0xd141d88383000e 0xb0c4ea849b0632 0x23b2141c4510506))) (q (q (w 0x2aa218cc4f5102a 0x10c613888b303ee 0x2384115866f0281 0x24c4114443b84fa) (w 0x49c17384aa888b 0x2a1c061844488ab 0x22cc2a544458d62 0xaa615484f688b3)) (q (w 0xd142a384e50705 0x29605280b88707 0x152a230c1250805 0x1052141c4510506) (w 0x128a243c42108a2 0x11441c184a3874e 0x12d622889308707 0x8225bc3a70861))))))) (q (q (q (q (q (q (w 0x1232010c18703da 0xaf225ec395086a 0x64c52c44f183aa 0x148617c8a2889ef) (w 0x642278c29709e1 0x24dc34f452983da 0x11062df84408a9b 0x122a2c7c05514b5)) (q (w 0x16963b6875911de 0xafa010c0890041 0xc0a2dfc25f03b6 0x157c2f1430380f6) (w 0xc2c4bd83268abf 0x14444d683ee8ba7 0xcfa288c7450616 0x29342fc45e3872a))) (q (q (w 0x144428683c10b3e 0x239c3e687590e8a 0x6c0a645118eda 0x211a191c3290646) (w 0xfe43e945fb8616 0xcf402183348bfb 0x180e08489d48bff 0x18661d283af000d)) (q (w 0xfba32ac0571231 0x27fa1f7c0c10622 0x27c451f43c38786 0x21c42b5465d8616) (w 0x1bea331c5b70cbf 0x1a8639b87270256 0xbea357c51902d1 0x1bb43a1819b004a)))) (q (q (q (w 0x27ba012c7310dfa 0x9635780250256 0x94095c60f0e51 0x1b4a012c6af0d42) (w 0x9601282fb865e 0xcbe3ac87cd0cb9 0x122c02880570c4a 0x16ea32ec30b0fee)) (q (w 0xa5414b81e10ad2 0x12a415c82bf0252 0x151c2a584d5049a 0x18943188489083e) (w 0xe541cd85110baa 0x1b1424e84c30cba 0x1b0435e86b70d76 0x151a094c3e50d7e))) (q (q (w 0x4bc372451188be 0x14dc0974569898e 0x17a4193412f898e 0x297c2f38753029a) (w 0x48c08e8a5b0ad6 0x30402f84c70616 0x3a42a545bb817e 0xab4044894901e6)) (q (w 0x1a8622f80ff14fe 0x19fc2dd84030d2e 0xe3c1ca839b017a 0x1ccc23687f70eae) (w 0x4bc38286ab0e5e 0xc2c263805f0ad2 0x1cb2097c0010a6e 0x14dc094812f02be))))) (q (q (q (q (w 0x4a601286af0256 0x1184347845f02ad 0x29e4107412f898a 0x70c0ea81db0ad6) (w 0x1c4c09780550056 0x1c5c23681250e02 0xc443ab402b8e1a 0x11b401580c1009e)) (q (w 0x1c3438a85190e2e 0x4a438786b90e22 0x1ab43d7402b804a 0x18bc27a82950242) (w 0x16343e687530b56 0x13e06785830b12 0x2f433d86a10d12 0x1d5c1c783950736))) (q (q (w 0x146436a846d0fee 0x1314364869f0da6 0x1b1c36586b300be 0x1b4436786cd0c5a) (w 0x2672012c0250056 0x4940b581df00ba 0x1b0a015c7310d02 0x7ac18c4129890e)) (q (w 0x5ac22c85eb0c7a 0x114435887310dfa 0x22e2097c4c70616 0x13d453f81d309d6) (w 0x18f434d814502ce 0x1184178802b0b4e 0x1bb4097812502d6 0x17c24386b10e62)))) (q (q (q (w 0x942288129098e 0xac24387368057 0x121c38a402b804a 0x174a015c0250056) (w 0x17c06785890bde 0x1b2c35983fb098a 0xac36986d10d9e 0xbba012c02508a2)) (q (w 0x18cc3ac876d08aa 0x2fc06785850b06 0x27a421d86fd0eae 0xe3c1ca839b0d02) (w 0x148c0cd87430fee 0x1274262805f0dda 0x1c2439e87310d86 0xae012830b0e52))) (q (q (w 0xe5436c804f0d15 0xc2c263846d0fee 0x25d450d851f00be 0x10b4440860f004a) (w 0xac44c80250056 0x1ab41c888e88057 0x1774317812109e2 0x16341ca876d0b56)) (q (w 0x244c2c185890b16 0x148c39d846d019e 0x1cd4383842d0dce 0x1a64393872d0992) (w 0x1afc39b805f12ea 0x1eaa015c02b004a 0x249438a404f852a 0x13dc534402b8056)))))) (q (q (q (q (q (w 0x17a42c685ad0ea6 0x1d5c06084c50be6 0x1c2a094c05f0616 0x28a422280af02aa) (w 0x4a42fd82db07c2 0x27ec262873d0e12 0x148c3a186b1022a 0xaf42a984f48253)) (q (w 0x17cc2f485df0f9a 0xcec52d8874825f 0xb7c17385f5067e 0x1a040ef812f0bf6) (w 0x119423984711296 0x10ec3a186fd0252 0x6d402f86ed0a46 0xac22889fb022a))) (q (q (w 0x1a6c358873d0e12 0x1cc4262802512ea 0x4a638a87370d86 0xfec21084b50705) (w 0x9601580250252 0x2dc462402b8072 0x4be3f883ca8253 0x51621b82690eb9)) (q (w 0xfaa03cc35d00f1 0x7da0abc95706e2 0x212c44d815f84da 0x147c36f416b913e) (w 0x11444ea8024841f 0x1c74119865a804b 0x962e58039004a 0xa3445e84df096d)))) (q (q (q (w 0x28cc0128967004a 0x18c3584025804a 0x424012426d8d52 0x18c391402584da) (w 0x9601285270e32 0x1c8a031c2e3094d 0x149c01280010a3e 0xfd423b809c804b)) (q (w 0x9b62258852813b 0xa360ed82611065 0xef403186130e89 0x4f609e887280c7) (w 0xcfa06ec0dd051d 0x764300428f8846 0x1b8400086de83b3 0xb8e1cd87f685b7))) (q (q (w 0x25e2177c5190e41 0x17c432a42f189d6 0x1dcc50043198c86 0x16142c187b50eb2) (w 0x9ec05d43718192 0x4660fd81188177 0x1f8a08bc1170fdd 0x9f42a6427b8cae)) (q (w 0x8f445543838d3e 0xfd6221849487d7 0x107c21b801307c1 0x12cc0d588a48027) (w 0x1d6c10541ab8366 0x6e414d41b38f6a 0x127426288da8417 0xf8621f87aa8537))))) (q (q (q (q (w 0xcbe02b8051065d 0xcf217ec2fd103d 0x137c0de433d8c32 0x100e22789a0837b) (w 0x782216c2690425 0x15ac2de80c11502 0xae40dc85b70b5e 0x6e40c241e1857e)) (q (w 0x124a0c2c2bf0572 0x6240fb443b87f2 0x5361a8814c8313 0x10ea1a8c44b07b9) (w 0x14542a0443b88a6 0x65410944458a1e 0xd242314455832e 0x11b449443498682))) (q (q (w 0x7360e6819088b3 0x2e2230c62b0c6d 0x6c40e640b98006 0x73612385090a0e) (w 0x11de27f81eb09f9 0xb3224ac105059d 0x11dc28444a79092 0x212c0f5884888ef)) (q (w 0x25a2259c4e90202 0x22cc45e44b5875e 0x1442b241eb83d6 0x138c25644b780ae) (w 0x13a63a387aa89c7 0xa6227bc1070925 0x70453787ab04c2 0x17442968559128a)))) (q (q (q (w 0x2405c45418bea 0x2e622580ec8013 0x512076c4b70bf1 0x1d6c422454d8a5a) (w 0xdbc0ab45538c66 0xdbe23685a482af 0x69612381a50389 0x15d20e2c01b05d9)) (q (w 0xd3425642ed8c1a 0x1c7400087228ab3 0x15d60ef88868ad3 0x150c0dc83550f55) (w 0x235444582bf0572 0x236449985648a87 0x122c2118a0c8b4b 0x25122d3ca0b0912))) (q (q (w 0xf322ddc74f0382 0x113c30f43cd8f72 0x36407c45bd8886 0x1e60d080788b97) (w 0x1e6a0d0c1070511 0x8f43e3428987f2 0x174e26385fa8ba3 0xbb20e6c1a50399)) (q (w 0x133432942ed84d2 0x5e07f8016899b 0x1882180c1df0601 0x6040ec435386a6) (w 0x76602f832e8303 0x193a197c7b51455 0x239c2a041818302 0x150e42085428a83)))))))))) (q (q (q (q (w 0x125e2418695092d 0xda222c44510a9 0x256a01bc44708ea 0x1f6441045e984c2) (w 0x17c60c388c28bd7 0x24e22fdc0ad07b9 0x534193460d8776 0x11d41fa414d8652)) (q (w 0xf1e1de83c6864f 0xfd61de885d0ba5 0x10720a6c55f0299 0x260a223c0db088e) (w 0xbac30444438886 0x18bc1b7455f80aa 0x1d02304c5830b1a 0x10e41d0460f942e))) (q (q (w 0x163c0674613884e 0x11b42dd458f8192 0x163c2f381c48c33 0x10e43cc41c5819e) (w 0xc2447945e789ae 0x18b60b889848c43 0x1db427f84eb0aad 0xae441185d509aa)) (q (w 0x13fe14a82530a5a 0x22a2294c1f90a51 0x155e1b2836b0c5a 0x23a43d589050cf1) (w 0x76c49d840e8c5b 0x19b4278463784c2 0x13c433686188c87 0x1774315836e8c9f)))) (q (q (q (w 0x47c14646538baa 0x98c21b8794823f 0xe4418487f6851b 0x2042316c62d0613) (w 0x189232ac4670782 0x1f43f441d983b2 0x106e20d80f28cb7 0x61233dc3910915)) (q (w 0x14ea0c2c88b11aa 0x1216219848506aa 0xb3a0adc04102b5 0x6220afc2cb02be) (w 0x6260fd827d03d6 0x2a5233fc83105f5 0x9f417d4689876a 0x12a41ac81c484fb))) (q (q (w 0xf5c11141c58956 0x3e4074894887af 0x17ca074c08901fe 0xa9c0af40f98b02) (w 0x2ea0afc239113e 0x24dc53d852b07fa 0x57c00780050d4e 0xc8205dc2fb0472)) (q (w 0xccc3f085d10392 0xb3c1688247039a 0x8f40fd81190a56 0x156c23686e08233) (w 0x13ac38182930546 0xe3c15381b10a02 0xfdc16782d1039a 0x15f8a56))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(3,119860593524869),(4,98966516703367),(6,119860593524871),(8,119860593524883),(9,64382531833381105919860829),(11,67102135271651103778979985),(16,7674764365205163180177),(18,139103321989303),(19,972891882211819653),(20,66497856797758229383905413),(21,9335079439123485098071),(23,1387137825644027909),(24,4685896368825488080949),(26,547200933162082224655479414792),(27,123709756670109),(28,231),(29,837764099563708551),(30,6247244621162532862840330309050374),(36,1040442027123286151),(39,21103644591356310488466182758950354988),(49,267426484357436314166170918985),(52,62871559003799854209179781),(54,8302007724501015724182),(57,1013416031379914917),(58,8302034753246746378385),(60,1207024624592855044),(65,1216014784571498502),(71,9408979010358152020125),(78,1013428127551529120),(81,2031847),(82,810733704968315012),(84,959366236768223379),(89,8449599696438547423365),(92,8080633258976881049740),(93,1121502420825342004),(97,136351724003460),(104,136354543165644),(110,76169411036720840517574803),(112,136354543165649),(116,67103057689934427164221585),(118,262470492037476336642019180553),(122,9150598491436335333533),(124,2695441),(126,8302025743848468717728),(136,10773348923201055662084),(137,732949363142068955020605325318),(138,1139531664151920802),(139,125908377215139),(140,1121506821087240352),(143,37782769078483210838540293),(144,89464348029149190027550728),(148,1031441425005715589),(149,1835104),(151,12545173129390964834357),(153,125907236135081),(156,153948272066601),(158,125908377051269),(159,810742502202318980),(160,1026915284316102788),(161,1026919682631049348),(162,4612235510914549719069),(165,626465669925704055467770585257),(166,446467747392665424327541270107945043017732),(171,108211478896886720404004943),(172,1035923583082487942),(173,1035927981531652233),(175,616554895207826983567012135009),(176,454903698096013353),(180,2089208),(181,8301904129064598519968),(192,17614096561584327188257083269163991089),(193,15237452008780970213426),(194,940931148571600694065830043708),(196,9334921797192333533346),(198,864795044384989340),(199,869298094524874897),(200,102266259734690),(201,6308945939),(205,1116993319412162647),(207,1639370194458083389),(208,1013423728363749521),(210,105016045478050),(212,1892478),(213,69219120623130597913763988),(217,15385147558008749203492),(222,9335083946569658286237),(223,125907571744901),(225,47832312872979),(226,484608615584889536316999137505187291537444),(229,72241213829253783685759111),(231,51682885550102),(236,874017103607259134218629300233),(240,3568500365629886830938179358595844207177515012),(241,32038895664264827462058000),(244,869296994543485073),(245,1139536612759576738),(247,2039971),(250,1720444883154198590),(251,106115355779234),(258,6247244631740855199448113017634822),(261,1432213954964701233),(263,16711843924),(264,15385071003414905135145),(266,11400574282943886073892),(278,122113314269300151913250860),(279,17047691390),(282,487301963811353673864738312059618219671556),(292,1139529467276009619),(293,8191286718314249896081),(306,8302007725051375820960),(310,140202431127709),(315,936844940499099784),(316,1139534415481471184),(317,11400659863431165681693),(318,139101174472756),(321,626466576952128180761667248308),(324,123709353992393),(325,1139514621251829917),(326,4612122911576070422557),(327,1010196854899879905402200621122),(328,1135011022027219100),(333,108211847827263496127111209),(334,869299743725289634),(336,1376296),(339,106115691282594),(340,17114456257),(344,42207532655818064223487422742362464392),(346,14228578388),(347,115464222261428487545389103),(349,1139547059999383758),(361,262473514794756239832910438404),(362,18791079953),(363,887298196832829572),(364,896305396087570564),(365,139102583947446),(369,31435650401709160040374280),(374,68725181423645),(375,136903425769556),(376,591766774650192435390859231254),(377,972894631259349128),(381,1474612),(382,15369674957),(384,468410098126192657),(385,68916298890444174362026125),(386,1026937276964839556),(387,2629769),(388,31435650401716857226207240),(390,51682885574663),(395,468418346611163144),(396,13245230674814941315077),(397,1035945575865442438),(399,32988905897992),(401,6653432566578965862614287772098630),(403,1013430327178862752),(405,12101532530700077006889),(407,1878056573977665577),(411,614085362469514625425823998102),(413,14905446628856040898589),(414,8043753304170949574789),(415,15053020595190753755202),(417,923326993851793540),(418,1139531116745236680),(419,932334193106534532),(420,1135030266232430748),(421,986377388634980484),(422,1031444175731146949),(424,986407079945412756),(425,2515281262251981731508037960089628),(427,13134568225872583925796),(431,118761551700173),(433,15973589168),(436,13134545706772720951337),(439,15238595941778422685775),(440,31133049917344037193621526),(442,1441321209911746605),(443,115465033918169381509677135),(444,140202833838225),(446,69521204585161854402232454),(447,1139527815391363229),(448,1117024113858846924),(449,1139516820946182196),(454,1139532766214004893),(462,9150598491437006422173),(464,262472305868950137102397882384),(465,122113314269300151913250857),(468,8032705751221024315005589015511069),(470,129756332417199),(473,7563957791726800871560),(475,16980345037),(479,12544348975607361216585),(481,188022797295635),(483,3800421139085892329494),(484,7674566190327542120583),(486,3136315825087490465828),(487,136352864796681),(488,1139531116745236676),(489,139103590621397),(491,69219010019235597269770404),(492,125359158239381),(496,20771337599841348607198328976205774877),(497,8117540287063193264261),(499,423386197755600918),(501,1121520015763841193),(502,89467041267314542250369062),(503,1540287703718486023),(506,3800421139085892550697),(513,1013428677710028960),(517,15053034108739421585474),(519,14020088513049668362285),(520,1585320401255923739),(521,1837536825003573292),(522,76473745596115678272225465),(523,124826092304153396034289690),(525,5152286703870634715870868393869454),(528,136904298897592),(532,3837283095438648590344),(534,1387177408263913501),(536,76473265890690621108625570),(541,68010268667072701447536797),(544,2515281262251981731506388558430236),(545,1031448024424554697),(546,4612172453921891459101),(547,123709958086813),(550,3991977687542609296293890848427492571015880708),(554,169328347848749),(556,4686035998008136097852),(560,2924897),(564,122408425186410819356295234),(571,9372008965414309183681),(574,140204377366732),(578,114860939934234693262360653),(579,9335174022963675177160),(586,869299194036617361),(587,8302034753246813757468),(592,63473212966837899587181743815665393708),(593,123709823844559),(594,68010194893607205693104310),(595,58337681351883070110957725),(599,22884458513),(601,106115221438621),(602,125907840344240),(603,1787969188669833225),(606,1585320400316342301),(607,13208422760010325221414),(614,4095636594410358423596),(615,1824030971037630470),(616,1135037413527748780),(617,1144045712428294318),(621,1639370194458083372),(622,1387164214929825837),(624,139102986354788),(625,15369535661),(628,3813571725788089097428966604677465285943738412),(632,1441221704109383721),(633,136902151184436),(634,13208364209366677250121),(635,8302034753247350751377),(637,113812943798447),(638,1144045712428351662),(639,936818549870567483),(645,14020088496555651866684),(648,139104060350621),(651,1135037963283333292),(656,990909029500231813),(660,102266460979345),(664,1711436585125814331),(665,1720444884026613847),(672,7748194943147316844747545991725117),(673,63144820480369490933441471402446692412),(678,4686035998008270037021),(679,2150158270771006118239079124811820),(681,126035128867289459990233148),(683,68010231787093703643308201),(684,1062975420772294862),(686,68916741666351189388239046),(687,454910297111863301),(688,328798510952874025),(689,1480779323962796200058799742124041),(690,1787965337157812228),(691,563000536660934709),(692,139104865665236),(693,1823994134176776196),(694,1842008532686258180),(695,15839567941),(696,1878069770264739893),(697,136903694753975),(698,11806479192864413949969),(699,3547445),(700,23018520584),(702,3318031),(703,3481873),(707,3449113),(709,3514649),(710,3547417),(711,1842126185061433385),(712,3318043),(713,3416349),(714,9150409305060163641429),(715,3514653),(716,3547421),(717,3252517),(718,4575283464424686755886),(719,3252519),(720,238048294379556),(721,4685909894469455093782),(722,14647975850254233051154),(723,58488567378209363114513462012817031212),(724,3449129),(725,3481897),(726,3547433),(727,1769972931565568044),(728,117110270566547),(729,1783483730447679532),(730,14499618272979467206722),(731,1819512527466643500),(732,1842030525603495980),(733,1720444885033271343),(734,1117016417478811854),(735,1441187617906696221),(737,130855843242033),(738,4685909894469455093830),(741,8191210155471317213326),(743,101717107875892),(745,12101528030948740333609),(751,3547457),(752,3252549),(753,1010191112170163810792387452994),(754,2990417),(755,37783433323421443952320585),(756,1441220604597739537),(757,1135037963283595461),(758,3449161),(759,3481929),(760,1135012671898640540),(762,14942340130748496445506),(763,100065357119620),(764,14610298737421724516418),(765,990910679572783251),(766,1139534415078727881),(767,972891882211803271),(768,262470492148165809933201719312),(769,1013430876733251777),(770,1031448024021803144),(772,1265581320789745743),(773,436900847076057129),(774,8301823051074750234764),(775,2064508),(777,2535563672762438451610998977085456),(779,3449175),(780,14093884498192760496175),(781,3514711),(783,136354073264332),(784,99135754568063921825587208),(785,972891882211803207),(789,3514721),(790,778601280548268835945539371031308234553186499368843575304),(793,3416421),(794,3481957),(795,4612235513111626752041),(797,869295895300292753),(799,3449191),(800,3481959),(801,1724948480633724969),(803,32947139744644019507281964),(805,1387164214124494889),(807,38388006895679900658032681),(808,56826646987983072070380302455825514500),(809,1445725305884565583),(810,436899747497435206),(811,3121461),(812,810733703222796349),(813,7674624745370176069774),(814,17282053276058650089243089998583447592),(815,14943123747737004294150),(817,5679337154376127658742291181486086),(818,2531609),(822,3137857),(823,103366442524805),(826,1909596069181636702),(829,1585320401457242185),(831,869298643609600052),(834,1144020420103487504),(835,1878047778421571637),(836,569520428118585570021531459753),(838,4686035998008270356542),(850,2031831),(854,1585336894333083677),(885,1121497474499608648),(897,12953575550),(901,136349240836228),(909,17114792038),(927,15089914069593136472110),(930,12618036868861838114889),(931,12618036870511105556559),(932,154487894016080),(933,851279847053607069),(935,1720444885033271358),(936,1540282755446382614),(937,124826276812127629019258942),(939,423386198426435592),(940,3383639),(941,3416445),(942,4612235510914550038588),(943,4612235516962065334364),(944,4612235513113774637133),(945,990910679572979869),(946,1265559329550417942),(949,186923151450197),(950,3383679),(951,972894630990749829),(953,1387154319325175837),(954,13208364209916567396422),(955,977386677893398592),(957,136350247157824),(958,3121473),(959,139102986444981),(961,4686022494356415168604),(962,210562987049040),(963,3800484190580992712726),(964,136903694655657),(965,272378244514577835265767391305),(966,3416405),(967,563003286044205141),(968,16980418756),(969,139103590588617),(975,1013428676904665224),(976,176475643224100),(977,8117540287063462060180),(978,1013430876934578336),(979,945882303675396962261567692846),(982,959370087072440467),(983,314470321470415540720478142508),(986,3416373),(987,1121520016837492808),(989,1121515616441466952),(990,20736819208),(992,31435797993682746101760036),(994,3514709),(996,1117016417478754461),(997,136902151184424),(998,3383655),(999,1139529467276206237),(1000,139104194699472),(1001,1139529467276402889),(1002,139103321890973),(1003,74961075566961964667256977),(1005,1148524020469465248),(1007,10478313637150787346444),(1008,869295894495019144),(1010,7969952819276588228756),(1011,11806979180394720010300),(1013,4686035995257544884284),(1014,2629929),(1015,125908377215140),(1017,1724930340168548422),(1018,31435650392705809278091272),(1019,31435650401713008532832264),(1021,1031425481885720733),(1022,1139514621721690274),(1024,12618144956902162448454),(1027,4686022487209388245054),(1028,3121495),(1030,89464348029142593159110694),(1032,3579091739247999860806),(1035,1711437685778513980),(1036,8301904129064732737693),(1037,3579091739246523301948),(1040,1135037963283595468),(1041,4612235516959917588540),(1042,4612235516959917514800),(1043,3407880),(1045,2891784),(1050,8449347444825528172629),(1052,549700692219197857197966205078),(1053,563000536660975669),(1054,1026930678417760325),(1057,4686035991410395062301),(1060,869298643609600157),(1062,9371594577066536345673),(1063,15385147560759206117436),(1066,4612068869479248314397),(1067,16980418724),(1068,101167217877140),(1069,1585335794821341201),(1072,50583239802902),(1074,468400752277356552),(1076,2629913),(1078,1121513967375269952),(1083,153936527171606),(1085,1927609366165815349),(1086,10920927395334150496294),(1087,86321730322579),(1090,1441187618913329169),(1091,1441220604597764125),(1092,130856984846512),(1093,1711436584052072507),(1094,10920940906132697063462),(1095,124825649627337670324174870),(1096,1585335794821480533),(1097,1531292598621872157),(1098,15369609417),(1100,16711975012),(1101,8301904129064263057570),(1102,55011880748642502686949441),(1104,855785096552431751),(1107,1720444884831576111),(1108,1013428676904648840),(1109,136904298799288),(1111,114361021358189),(1112,2924552),(1113,1139516821281816738),(1114,1013431976446255264),(1117,104466222637213),(1118,16980418748),(1125,8301827554674377588872),(1126,959372835784401053),(1127,74961702814827057358037085),(1129,1135007172125007933),(1132,18790817797),(1133,108211847831768195333365839),(1134,1139516820879220884),(1140,519972560299795235629690440237428496515116),(1141,1071986467176579217),(1144,1441221708136063035),(1148,14094897809208564785231),(1149,106115087343632),(1150,7859141737249185743005),(1151,269902968788186869195566759980),(1152,14905446628855839596585),(1153,869298094457921712),(1155,4686022485558174400572),(1156,2031702),(1157,1711471770773463132),(1158,1121520017173192864),(1159,35738289143816),(1160,38387896201692564689477661),(1161,53332622835720),(1162,1589840494832894014),(1163,4685968442362645954608),(1166,106115624304785),(1167,136354073288905),(1168,8412688192242478907524),(1169,2039894),(1170,16711745608),(1171,35738288988177),(1174,16644497534),(1175,3579091739246523285552),(1177,153937466695687),(1178,1585335794821480477),(1182,972888033719361671),(1183,4501446951832616607794),(1184,972894630655205523),(1186,1720444885033402462),(1187,16980287693),(1189,123709958094993),(1190,16711860310),(1191,86),(1196,7674638256168252850309),(1197,1441187618913361937),(1198,14020088513050138124341),(1199,136903493492920),(1200,1585320401457192977),(1201,1013428677307343008),(1202,1035950524204638342),(1203,16980418780),(1205,139102986404013),(1207,15369412781),(1208,12618036868861838041110),(1210,139102516584605),(1211,139102516682909),(1214,9187487472685860585656),(1216,1031445275444158665),(1218,129757473218736),(1220,1031425481885589637),(1221,8264961068879242076213),(1222,120960776315013),(1223,2031742),(1226,1031432078888337540),(1227,2535563671855448907461402672087084),(1228,1031443076219478164),(1231,1148541614534819985),(1234,1387177408264028189),(1236,1121515616844816532),(1241,1441220604597878837),(1243,21103644531931259114139731069113540614),(1247,74959156772283884069601345),(1248,4612235510914549817373),(1249,828762948495523990),(1250,18790817809),(1251,8449563658843489476772),(1252,14093884496544365551703),(1253,14093884498193632993367),(1254,1531292599292977237),(1255,1031445275242733716),(1256,1013431975707672733),(1258,1013430876733251744),(1260,563003285440004149),(1262,139103322087600),(1263,572025878663061589),(1264,1117003217700716560),(1267,38387453479834795660140561),(1270,51682885672982),(1271,16711680064),(1272,1540287703248609299),(1275,314474552969101674194794111049),(1278,1013431976714739913),(1283,2576128491667288936085707345477676),(1284,169328817692725),(1285,193520556818509),(1287,16711598182),(1288,2039910),(1289,130855843766437),(1291,16913473660),(1292,16711598206),(1293,2039934),(1298,119687567288493311217205314),(1300,990909029164687493),(1302,2150190453584401461496005454520324),(1303,563003285440045109),(1304,119688342114800850189107244),(1305,139103590686933),(1306,1013427027637223560),(1308,16644497510),(1309,15237474523479968129046),(1312,21104030009139818081447655068085469228),(1315,869295895434625184),(1317,1387177408666705956),(1318,14093884496543895789647),(1319,15385039467770274086965),(1321,12618144960200965808201),(1323,106397573658627413568462856),(1325,1842020080779714564),(1327,14905541226988472623148),(1331,119687567144357779625852969),(1337,119688268305299409180672066),(1339,14020088505352482988085),(1340,14905446628856040955950),(1342,13134550211474074664996),(1343,1139531663682060445),(1346,1031427681043259561),(1347,105015642783906),(1348,886453928013460645695354896390),(1352,119860593524918),(1353,106115087212640),(1364,1062963875161702575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755936,get4 s2755936 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755936 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c64348846d0a99 0x12bc4e641b193b2 0x146439286850d8a 0x9bc30781b105de) (w 0xa7c165824d04e2 0x257c08c815f03ee 0x57e0f7852b07ee 0x13e442487030599)) (q (w 0x11144e5868b0de2 0x142428384d509d6 0x271433e88fb0772 0x16343b686a30d6a) (w 0xef44e686110c0e 0x8cc08c82b310da 0x6c416d860e8363 0x57c11986df0466))) (q (q (w 0x1fbc01689948363 0x7261fe82f71332 0x7120e6c2070dca 0x71624e84c50db2) (w 0x203402c845503c5 0x272425d84ef02c6 0x18c43ac876d1002 0x16342d68577038a)) (q (w 0x1ba426281250566 0x58e10085150a1e 0x12ec28085ab07d9 0x272426a858909d6) (w 0x19e44008357038a 0x14540b1861d0c72 0x58e26281250a1e 0x172431a858b0389)))) (q (q (q (w 0xf140b1864b0b8e 0x146437881cd024a 0x4640af82330362 0x8cc35a8a110176) (w 0x21b405d811902be 0x147405d815f0566 0x269433280ce8177 0x2ee05d89248233)) (q (w 0x22a20afc36b08ed 0xed413289650086 0xfa41b286228087 0x181c4b187591522) (w 0x126c20f83bd0796 0x146c0af8a9082c7 0x243420c83b5013a 0x113c0b186de813b))) (q (q (w 0x258c548415f8936 0x106404e886d02be 0x2434455849b08ca 0xacc37187bb076a) (w 0x2ec28f8a1b0aa2 0x2ee3de89a4813b 0x122204ec09d1249 0x1b9c236835708c2)) (q (w 0xacc09286e310da 0x257c0e6851f0a3a 0x147c28d85190de2 0x135420f84510d6a) (w 0x257c16185490a96 0x57e28f851d05b6 0x16344e281050cf9 0x1a4a0b1c9cd0c22))))) (q (q (q (q (w 0x147437041b18202 0x2a4c0b186de838b 0x183c35a81c502c7 0x57c28f82070392) (w 0x1b820e2c09d124a 0x24940af860f02c6 0x8542164163813a 0x4344c2868b09aa)) (q (w 0x14740b141c9824a 0x1ebc26641638d6a 0x58e28f8162839b 0x11b42a681010d15) (w 0x1b9c43681c90dc6 0x1bc416282b30dca 0x8cc28e851b0a32 0x8cc37786b512be))) (q (q (w 0x57c0e2816312be 0x1b820afc925013a 0x9a4549843708b2 0x1bac4ef86de82c7) (w 0x147c11e81630362 0x58e11e851d12be 0x257c0d8c51d05b5 0x58c307823d0a3e)) (q (w 0x286c492815f013a 0x58e275851682bf 0x183c28f89df1525 0x8e44af851f0dbe) (w 0xb6c28f85190de2 0xbec11c895f0a3e 0x2740af892507ca 0x9ec216409d9246)))) (q (q (q (w 0x71623a844682bf 0xcd20e4c44f0f45 0xe2c07941e3862a 0x8ac17d41ef81ee) (w 0x8ae1b584d0842b 0xfe020803f0451 0xbea0e4c3f90391 0x9dc4594233919a)) (q (w 0x55404381d08473 0x5562e68298810f 0x136a11ec19d0425 0x91e1aa839f0bca) (w 0x552132c4331481 0x29e41d141558b5e 0x6cc313426f89e2 0x143c4ae427b8912))) (q (q (w 0xb0e1e185a4853f 0x16e2162c46d1431 0xa7c106426184c2 0xb463da8212853f) (w 0x193c3b084230c59 0xbbe236852d08b2 0xc5602f832f104d 0x221c4ae84eb0b85)) (q (w 0x257426a87e68643 0x1ed42bb85d70cd6 0x1a2a197c25d0a5a 0x16c48943339382) (w 0x169c52b846886ab 0xdae02f831e86cb 0xe2e4d9866d0e9d 0x183a0c2c66b0309)))))) (q (q (q (q (q (w 0x21ea1cfc001139a 0x69c04043a38c56 0x1222040c09f0132 0x29c16b4099922a) (w 0x29e1ed898d083a 0xbea0d3c09d0de5 0x11e427e423b8476 0x259451a81711112)) (q (w 0x27540758009031a 0x63622883dd0a96 0x259c45484e50609 0x123c00180650a8e) (w 0x52c1c280430636 0x22ac28d851d031a 0x2092021c3ff0f12 0x11d4006414b8a5a))) (q (q (w 0x14240e384d2831b 0x63417a83670bd6 0x146c03288a90f3e 0x27402183b507fe) (w 0x11d400840438a32 0x13f41b3818b05ae 0x9c0b88889130a 0x10c4b2879f066a)) (q (w 0x22ac1da85190a36 0x2222013c3ff0a3a 0xe141c4879f02e2 0x9e1ff88ab004e) (w 0x71c0c384d11309 0xed42ae882109a6 0x9e01389248087 0x12420b8c78905f5)))) (q (q (q (w 0x14ac1da80430aae 0x20d20c5c3ff0a36 0x1244109841f0236 0x9741da832f0316) (w 0x9c28c8a170a5a 0x62e50d892507fe 0x27bc0c5851f0361 0xffc0b8892507d6)) (q (w 0x1e9a0b8c20f124a 0x22242e68a0709d6 0x19f40e985af00ee 0x41c443819501ce) (w 0x177c2cc876d085a 0x198437486e10d16 0x14fc14b820d0cd6 0x19643f584ff065e))) (q (q (w 0xbec1da852d0db2 0x1e2420f84530dae 0x286c1f5890d13fa 0x5c428e83ff0a3e) (w 0x27f20c5c027124a 0x62c50b818d88a2 0x9e492802702e2 0x25620b8c45f07c5)) (q (w 0x4c17d418b8a52 0x65633782fa8027 0xbea125c47f0495 0x27c407640b5816a) (w 0xb5e211865481db 0x145410081b909d1 0xdd421189b3057e 0x15c43ac85dd041a))))) (q (q (q (q (w 0x16142c1858b0f6a 0x10cc2b8420184ba 0x832100c5850402 0xafc0dc83750a9e) (w 0x108c3ae42f58572 0xa1417d43058a5e 0x4c609882fa850b 0xbea10dc21b05f5)) (q (w 0x87417d421f843e 0x88611082fa843b 0xbea111c22305f5 0x2ac17d40b18162) (w 0x2be05782fa8157 0xbea10bc21705f5 0x86417d40b7816e 0x8de11b82fa8433))) (q (q (w 0xbea09ac13505f5 0x9d417d427384e6 0x4de09b82fa84eb 0x90a09dc13b05f5) (w 0x81c1204243840e 0x8fe103823e8483 0x50a09fc207027d 0xa1c17d4143840e)) (q (w 0xe163a582fa850f 0xbea1c4c85905f5 0x81c14843eb8ffa 0xfb63e782fa8523) (w 0xbea1fbc8dd05f5 0x1dbc17d441d9206 0x113e47e82fa888f 0xbea22ac7d505f5)))) (q (q (q (w 0x1fec17d44618c76 0x123e3bf82fa88ff 0xbea255c98905f5 0x26a417d40a98152) (w 0x12ee4ba82fa895f 0xbea268ca2905f5 0x271c17d44d3950a 0x6fe0df82fa89d3)) (q (w 0xbea141c2070505 0x4f417d4115822a 0x5ae0b582fa827b 0xbea052c2070149) (w 0x1eb417d44f99282 0x143e4b782fa89ff 0xbea004c2070011 0xf5c17d41298252))) (q (q (w 0xf5e29082fa840f 0xbea0c4c18905f5 0x47410942fb8ec6 0x153e20a852a8a43) (w 0xb0a130c25304c1 0x17542ec87590b0e 0xae42df8a5e8aaf 0x11b42fa85f90aae)) (q (w 0x15922adc435084a 0xa542d989330326 0xae42df84f111b2 0x11b42ad86530c12) (w 0x1ab450588e88ab7 0x1634304876d0c5e 0x157627885bf0b06 0x2214300829b0e35))))))) (q (q (q (q (q (q (w 0x1cc4015824d063a 0x1c2439e89670a96 0x10941f2856902ba 0x12242458a0b083e) (w 0x18bc3a189350e82 0x160c2c6855d0f9a 0x1c2439e85570b4a 0x14344e0402b8326)) (q (w 0x1ed43ad829e8aaf 0x157608189d0853f 0x2934219842311fd 0x1606296853f0a7a) (w 0x4ba000c0010c1d 0x4fa097c7b50f1a 0x12b41ef802d035e 0x1d6c2c041af8962))) (q (q (w 0xf7e2ea85d70eda 0x14fc4ae835b09b5 0x18ac1b244db84ba 0x136c33386690bda) (w 0x9bc47885b90c9a 0xdac08e83df09e2 0x131c12e852d00be 0x13c42df804e86cb)) (q (w 0xbfc268404f8572 0x426084816a85ff 0x5ae23184df0ab1 0x1c8c1348459131d) (w 0x257c3a087290d36 0xfc41da87ef02de 0x2664011806f014a 0xe940b584190892)))) (q (q (q (w 0xcd41b083b50772 0x29620f82f70672 0x43c4cc802300dd 0xbdc4b286890932) (w 0x26621b0c605076a 0x5b409f40238046 0xf7e28e86a486d7 0x140c33584d514ed)) (q (w 0x4fc216816d0aee 0xe1c1b08a130dfa 0xc6c19680230692 0x29420f82f706fa) (w 0x1d0408d869b07be 0x1ca422c81a882db 0x9a40b683130b7a 0x1a6c052841f0e82))) (q (q (w 0x140a0b6c3df0e46 0xe1c1be8a1306d6 0xaec01c891f005a 0x5b41e8899909be) (w 0x12c41ef80a505ee 0x9c0d7416d85ee 0xd22013c2f7063a 0xcb41c380270fa2)) (q (w 0x5b428d837d0636 0x9e17b80a507be 0xf6c01380091331 0xe940f1402785ee) (w 0x257c38540a5801a 0x1fbc1dc806f02de 0x2b416c8339066a 0x112c05281171332))))) (q (q (q (q (w 0xbdc013898108ba 0x1bc011833c80df 0xbdc01389810896 0x8c05a89988047) (w 0xf6c1da816a804f 0xb641a18347066a 0xbdc01184f9022e 0xebc2ff4027804e)) (q (w 0xbdc013806f814a 0x2712013c023037e 0x1ca434086c30e92 0x1fbc09b821912be) (w 0x107c2ff838f0772 0x110c1a5899907b6 0x8c27c81bf004e 0x221a011c2f7022e))) (q (q (w 0x22bc3af402783a6 0x1d7a052c52d0f06 0x5ae496852d08da 0xfe4394841f0e46) (w 0x5aa0b6c3f307fa 0xfcc39184ad09aa 0xfe41fe872905ee 0x2d44e7416b8046)) (q (w 0x1ca40b584370d36 0x12b426a816d07f2 0x1bb417b802307fa 0xfaa0b5c02307fa) (w 0x1e443a0416d875a 0xff417b816b0353 0x70c267416b8046 0x16dc09f875907de)))) (q (q (q (w 0x7ec31281c1099a 0x201c3c1825704ce 0x1c2422c80a50912 0x11b4296811b0e7a) (w 0x6be30f836d123e 0x247c0d781a30149 0x51434d844b08ba 0x107c3a1852d08da)) (q (w 0x1c8c1fc872902d2 0x1e4c3a0816b07e6 0x2963f7802307fa 0x216c2d887d70d01) (w 0x292c34d81810dda 0x150c3358577085a 0xafc24681d3071e 0x175c313846b08ce))) (q (q (w 0x1ddc12e81b304f6 0x1d043f7811b014a 0xf1418e841f0f26 0xfe4394873d0e12) (w 0x8c1f983fd0e46 0x216c0c040a582d6 0x1f5c2bb86811496 0x12342a185b10cd6)) (q (w 0x189c2358467057e 0xc740d9827b0bae 0x68e12e873d0e12 0x9744d9820b057d) (w 0x5ac12e87a0835f 0xc7401183c50eee 0x14c432b8a4a8367 0x6cc4ad81af11fe)))))) (q (q (q (q (q (w 0x17342d887d70d02 0x127c235846d0b6a 0x108c12e873d0e12 0xf143bb81a30866) (w 0xfcc391816b063a 0x8c1fc83fd0e52 0x14c41c988fe835f 0x15dc315866b0916)) (q (w 0x5fe0bf8a4b0b92 0x122c0c0c181057d 0x17243da862b0bae 0x18ba0d9c25d0426) (w 0x6cc1c9848b0b42 0x1f5a0bfc25d02fe 0x5fc34089cf015a 0x68c2118433035e))) (q (q (w 0x1c8c39e8709093e 0xff439480a507e6 0xf143bb816b07f2 0x2892056c31d0046) (w 0x18ac2b2848b10b6 0xc7c2e4804d00a6 0xe3c1dc86810426 0x70c12e873d0e12)) (q (w 0x1ca41e2831d0eee 0xfcc1fe872307f2 0x1bb20bfc16b0046 0x5aa0d1c02307fa) (w 0x15dc0c241af85a2 0x1a6c21b815f085a 0x175c15f81d3015a 0x9740bf81a3035e)))) (q (q (q (w 0xc743bb816b0e7a 0xfe41fe8729078a 0xff417b81a90046 0x24b2056c11b0046) (w 0xb3c075869b02be 0x1bb414e82310592 0xfe43948117139e 0x2944b387410236)) (q (w 0x4cc0b5802307fa 0x8e05681fb05ee 0x5ac17b84e3027d 0xb44e740238046) (w 0x8e3f780a50046 0xf2016c5870b1d 0x74109403d828e 0x762c987b501c6))) (q (q (w 0x882052c3b50875 0x2c407840ad8276 0x6dc25f40e380f6 0x24415f40eb914e) (w 0x1e62bd80788123 0x1c8a03ac47900e9 0x141208bc71512e2 0x15ac137411b89ca)) (q (w 0x184385413391b2 0xc8a09dc2a100ce 0x4fe2fc83a10bc2 0xc7a0afc4d30541) (w 0x7a424a405580aa 0x5f60be82a082d7 0xa820bfc1fb0541 0xf640374137826e))))) (q (q (q (q (w 0x5e4150406f8892 0x6163f082a082f3 0xfc068807f0791 0x21432d8a87002e) (w 0x3420d1c3bb0d62 0x3a4044860d00fe 0x35c05580ee80ff 0x21604280f281df)) (q (w 0x20d4c51f0bed 0x277c00041af9126 0x6261c181888367 0x203ac10700e9) (w 0x130c03141b79122 0x78e3c7800080c7 0x191a0c5c0050315 0x130c3c541e98996))) (q (q (w 0x82e235830883f7 0xa7a075c1bb01d5 0x10bc30941bb84ba 0x9be29682b68433) (w 0xa820b6c54502d9 0x7cc15041f183e2 0x4c609882a083e7 0xa820f2c1e50541)) (q (w 0x8dc15042318462 0x7f60fe82a0846f 0xa820f3c1e70541 0x184150406780ce) (w 0x19603282a080c3 0xa8209ac1350541 0x53c150429d8b9e 0x5460a882a0829f)))) (q (q (q (w 0xa82035c06b0541 0x54c150416f82de 0x8ee11d82a082a7 0xa820bac1750541) (w 0x5ec150417382e6 0x5de0bb82a082f7 0x5020acc15d02b1 0x574121414182ba)) (q (w 0x9060ae82408487 0x8020aec15d047d 0x1324177420184ba 0xa7e11882ce847f) (w 0x17a411642a182fe 0xade11d852a845b 0x232a0d4c1a90e15 0x42e03d81fd0216))) (q (q (w 0x1dd20c2c2310309 0x79c0c842d189da 0x10bc53b42d983e6 0x3400381a885df) (w 0x7c0a640078022 0x27c444681670292 0x17c18586170b52 0xa7a006c5ed0ba6)) (q (w 0x1940d44011854a 0x6b40a1414980d6 0x11402381770136 0xc1dc893d03fa) (w 0x36401d81a88007 0xee07b80fb01ae 0x2822022c137043d 0xd6c0f4404784ae)))))))) (q (q (q (q (q (q (q (w 0x80c51682348137 0x13642138539127e 0x18d43e283570796 0x17042e385c90f9a) (w 0x1f0410982e905d6 0xef424e84c5024a 0x1d9449940fb8002 0xfba0a6c0c10622)) (q (w 0x54c0c2416788da 0x4c40be423580ca 0x95e0a880410322 0xa7e37a80250dbd) (w 0x129a152c10d13a1 0x95c0ba410d821a 0xba6201800684af 0x1942087c10f148d))) (q (q (w 0x1d1428a83c1005e 0xc9c23c8006805f 0xa1c098821a85d7 0x166c3244287853a) (w 0x10340c141118222 0x44608884da8307 0x6a217bc08b000d 0x1600780050016)) (q (w 0x3fc03e81f10141 0x2c401482208017 0xa614280ac801f 0x213c445835903d1) (w 0x9743ad842f05de 0x17c310802e815b 0x7c602d856283d3 0x27a177c449000d)))) (q (q (q (w 0x27e07f83b305ee 0xeac00342f783fa 0xc260fe83b3013e 0x22ca188c4090b69) (w 0x7040aa4313829e 0x70606c81ee82ab 0xdd200fc01f05a5 0xc22169c5df0aee)) (q (w 0xbd2191c04b01fe 0x16142c587b50bba 0xcb628e86ec85eb 0xb5406783230d01) (w 0x84c26e801e8647 0x236a00fc7b50d0e 0x18bc322867911f2 0x140de87308673))) (q (q (w 0x278417b8680837b 0x163409942f7923e 0x35c0d4433d8bbe 0x271443488848687) (w 0x4461728110868f 0xd52183c3070571 0x1f2c29543498736 0x99e13385208697)) (q (w 0xd561b4805f1161 0xd661c887851499 0x1c5434083cf05c5 0x9601286ec85c7) (w 0xd6e00282311031 0x8c411483130591 0x112c0034313800a 0xa8c120436188ba))))) (q (q (q (q (w 0x906002818f123a 0x1412081050471 0x64600281908473 0xa2a120c005054d) (w 0x141c2428b800a 0xda6002867e854f 0x63a1b5c0051091 0x1444d418f800a)) (q (w 0xe0e00288b286fb 0x113a1c2c00507d5 0x140fb4387800a 0xe460028a8683ef) (w 0x20e21d6c0051031 0x1453f43af800a 0x5e00280168793 0xdfa1ecc0050861))) (q (q (w 0x1408a437f800a 0x7ae00281ea822b 0x14a20d2c0050349 0x1425943db800a) (w 0x29e00280a687d7 0x4221f7c00508c1 0x140b64109800a 0x23e002808e82db)) (q (w 0xea0b5c00502d5 0x14086403b800a 0xb6600282d8821b 0x592002c00504ad) (w 0x3ac0b24257945a 0x56c0be40eb828e 0x16ac43e414782ea 0xb9c0cb8589145a)))) (q (q (q (w 0xc7c43280cf02c2 0x56e02f812506aa 0x31a0b0c1f9002d 0x3640c840c7879e) (w 0x1ca408180a481b3 0x13da052c46508da 0x96c1f3416581a2 0x160c28a8a3a832f)) (q (w 0xf7c0e7872286ab 0xaa44a3861e87e3 0xd141f8846d0e86 0x1c8c0128729080e) (w 0x1732154c6fd07be 0x17c14c83090622 0xa6606580470096 0x1c2c0f7808701b1))) (q (q (w 0x22c32d89590186 0xa6434040878756 0x258430c874f149a 0x189433b8101090a) (w 0x1a6c2c685770eb6 0x187430a87590c36 0x1c242368117028a 0x1d0429686fd0e7a)) (q (w 0x1c8c39b830b0552 0x3d206cc71507be 0x2ea08bc341074e 0x1c8c1e780c706aa) (w 0x32a063c3df0e2a 0x8c402f80bb06aa 0x1c8c06381ff021e 0x1eba05dc3df0e2a)))))) (q (q (q (q (q (w 0x99c5298329072e 0x1d6444785ef008e 0x16142c185890f6a 0x131c02f830b0196) (w 0x145c24e82f0818f 0x3d423282fd0e62 0x1a6c229830b092e 0x32e38a8737098e)) (q (w 0x1c8c38480c70d01 0x1d0439b83df0e2a 0x247413f80ca818f 0xd6c06381ff0776) (w 0x1bb415180bb0d36 0x1d0437e80d90e52 0x1c8c39b830b0552 0x5a43a1871507be))) (q (q (w 0x168c49640bb8146 0xf7c3918001085e 0xf2c4678750818f 0x16142c1878d0eb2) (w 0x1ca43bd82a110ee 0xef437682a3018e 0x1bf439180bb0e3a 0xc4a05dc3df0e2a)) (q (w 0xdac16340c782fe 0x116449640cb8202 0x1a6c13480d9886e 0x53c06387410196) (w 0x2f40bf82310452 0x1bf405d86ed0546 0x259a087c3df0e46 0x1a0448e83d90576)))) (q (q (q (w 0x1cc41c7839b09be 0x1cf4384815b062e 0xc2c37e86ed0546 0x131c02f83df0e46) (w 0xa6638a8737021e 0x1d642f78a2503d1 0x160c2c485650f6a 0x33c09183950b0a)) (q (w 0xc2c134831f062e 0x5a154c4c700be 0xdac13f80890836 0x13ac0ff891d010e) (w 0x1d0c23689f705c6 0x1c8c18584830546 0x16c429181010e2a 0x1cf438482a90d36))) (q (q (w 0x1c5426383df0e46 0x12140f4427f8e6e 0x1d6c3ac85ef0c5e 0x160c2c4858d0f6a) (w 0x1d020f4c4c70b0a 0x2f4087829904fe 0x2ec37680bf0182 0x14941ef86fd0e46)) (q (w 0x1f34226410f8dda 0x160c2898123023a 0x17c16a8119063e 0x13f208cc269098e) (w 0x2474148836306f2 0x16f44a580d103fe 0x1a6c08c86810342 0x943a0873d0e12))))) (q (q (q (q (w 0xf7c39187370616 0xa9419b41198e2a 0x1f34168802e84ff 0x18e431885770eb2) (w 0x49423b84d50952 0xec417e8731093a 0x11ec0688743069e 0x114c08b827f08ca)) (q (w 0x1cdc18584c70232 0x1c54391873d0e12 0x1dec150852507be 0xa8c05e810f0e52) (w 0xbe37e80bb0dda 0x1bb421785c51259 0xf7c391830b0002 0x15dc01e84c0821f))) (q (q (w 0x4bc30885130c7a 0x9a421e81af10aa 0x126a01ec001077a 0x1a6c3e4827f01c2) (w 0x1b415084c7007a 0xc2c08787290ef6 0x1c5439e87090e6e 0x1bb415180c1017a)) (q (w 0x1c7437e87230176 0x14941ef802f080a 0x1ac0c2402f8dda 0xe0c061803d829e) (w 0x1ae37e82a3018e 0x93403580d90e81 0xa8c1ef87230592 0x1a6c37e823102fe)))) (q (q (q (w 0x6a2035c6ed005e 0x1ac2d880cb007a 0x8d4118817f0546 0xf6376802f0dfa) (w 0xf7c38e85950e45 0xb1c485874280d7 0x19a403581010022 0x4217839f0f8a)) (q (w 0x5fc118803d0e3a 0x1bb415183df0e46 0x167410840118dfa 0x16141cc81d704aa) (w 0x27144898865063e 0xc7a01ec12500b2 0x247411c824d0096 0x66c01e406b8772))) (q (q (w 0xa8c3a0806b0d02 0xf609283df0e46 0xd5c2d280790fbd 0x18d42c5859700b2) (w 0x171c2e4831f00aa 0x4940e1842d04d2 0x1c8c384803d00d7 0x1bb401786fd07be)) (q (w 0xf60088737098a 0x13ac26a88eb0d01 0x162c4e58357138a 0x171c2e4876d0c6a) (w 0xf7c39182130b82 0x404166824d024a 0x7dc16088ba80db 0x24b205dc2a300f3))))))) (q (q (q (q (q (q (w 0xa8c1f580bb00da 0x25dc3a080230e62 0x8c398803d0d36 0x1cdc376802f0dfa) (w 0x104419f403d8022 0x39c123835d01ca 0x111403582690b1e 0x1e343138599085e)) (q (w 0x15dc133858d138a 0x1d643a380010c22 0x1ae1de839f0c0e 0x272c20484850f5d) (w 0x1f6c3a184810a5a 0x3cc232808906d6 0x30c06b81ef01ee 0x1ac34d80690fae))) (q (q (w 0x1a041dc81ff020a 0x19a44e28267008e 0x16342bb876d0c4e 0x1844303878d0f8a) (w 0xf438e8001073e 0x1cf438487370022 0x1bb4151802f063a 0xf7c39184830dfa)) (q (w 0x16f2008c6ed0a4a 0xf630183f912c6 0x16344c281ff0271 0x6bc222861109aa) (w 0x1c8c1de80250e82 0x13ec30f406987be 0x93407d8731096a 0x1cf438482cd021a)))) (q (q (q (w 0xdc03c83df0e46 0xed4034869b075a 0xf438e82a30542 0x44394877b1472) (w 0x4637e802f0dda 0x1404284835f0701 0x1dcc3a2402f868a 0x16142c187b50eb2)) (q (w 0xb4c52f8752807b 0x12dc1d4862f0c4a 0x11b401e80cf0cbe 0xf61b880bf0182) (w 0x1bb439e8709125a 0xf7c39187150022 0x72c0b7885680d3 0x53c04681d10452))) (q (q (w 0x6f406181a9055a 0x117c124849f0166 0xc0c1e8406b8ad2 0x4ec04f80a10766) (w 0xb8c32e80ff071e 0x1ac39884c3093a 0x1c8c38a830b0e12 0x1ae37685690492)) (q (w 0xa2c036c2ab1175 0x1bb403581e705b2 0x23a035c72308da 0x1ac3a1894708fa) (w 0x1ae3a0856908be 0x296c02b8201019d 0xd64219833f07ce 0x974296846d08b2))))) (q (q (q (q (w 0x1c24100832280f3 0xf7c38a87230e7a 0x9b400880690d36 0x1c7416b80790e86) (w 0x1a434d806b145e 0x1ca4203873d0e12 0x1c8c39b830b0022 0x1ae051871507be)) (q (w 0x1872046c3530c15 0x2fc0468a53067a 0x11b418687570fee 0x131c105830b0002) (w 0x1a4496808d80be 0x1c2401c87370dda 0x1c5400887230e7a 0x1a6035872907be))) (q (q (w 0x1cf418a8365131d 0x44034872904ba 0x1cdc384871500d6 0x35400e40698146) (w 0x11c414a85910ad6 0x148c1ba874314be 0x162c37687b50bba 0x243c06080bf0b0a)) (q (w 0x1c2412d837105aa 0xe439b87150e7a 0x252c34083cf0e46 0xf7c2b4845108ca) (w 0xe7200ec01100d2 0x7434d838d0aba 0x1a41ef856908a2 0xfa200ec74108ca)))) (q (q (q (w 0x160c3da87590ee6 0x46c068406b8b0a 0x7f44a5827709fa 0x12c08383bb00ea) (w 0x1ac16a80cf0d02 0x4434d86ed0a46 0xc2c034856908a2 0x1c8c3a080390e6e)) (q (w 0x1d600e871507be 0x27e068838d0c3d 0xf2408b81e713ba 0x1a42b4845100ea) (w 0x33a03ac3df0e82 0xf7c391869b00d6 0xedc04f40a38022 0x17c0518451022e))) (q (q (w 0x1cdc185801d00ea 0x1c8c3a080390ad2 0x7603483df0e2a 0x205c137837507c1) (w 0x1d6c12e847108e6 0x162c2ee85830eda 0x1d62c287b5008e 0x1bb439e8709125a)) (q (w 0x741ef87230d36 0x165c073409f8022 0x11cc2fc843f10f6 0x24b4051c25d08e2) (w 0x7f425b80a100e2 0x2fc02581070776 0xb5406480cf0d02 0x1c5439e8709013e)))))) (q (q (q (q (q (w 0x1c8c34d86ed00d2 0x1c6008801d07be 0xafc20581990b71 0x205c29e88f104de) (w 0x162c3ad876d0bba 0x11cc06785850b06 0x1c8c39e87090a5a 0x4400e825d07be)) (q (w 0x9dc06183ae813f 0xf3c08583bb0016 0x148c3a1809f0096 0x1c408184650dda) (w 0x17c04f407180d2 0x1c64c780710e2a 0x17741ba82050135 0x162c3da85710376))) (q (q (w 0x26e12e80cf0b0a 0xc344838297052a 0x1c5439e8709013f 0x74038852d04ba) (w 0x2861ef87230022 0x293c109819d0221 0x1ed43ad81bb0d0e 0x2844c740b384ba)) (q (w 0x14b412e809e8143 0x14f44578944813f 0x297c169866b0cf2 0x1c240c989070ad6) (w 0x144038825d0e7a 0x7f403483bb00ae 0x1c54050805f079e 0x4429683df0e46)))) (q (q (q (w 0x11d400b4051803a 0x92c2de840480af 0x41c1bc899f055e 0x1c8c1f386ed017a) (w 0x4400e825d07be 0x2841e783bb00e2 0x7603480510e86 0x28a028c18d0ad1)) (q (w 0x296c2b2833f00ee 0x33c239847100a6 0x1a605f80c100ea 0x594040808b0b79) (w 0xbe40348681020e 0x1c741fc88a905e6 0x12c1da82ed0192 0x1443a08075019e))) (q (q (w 0x74232846d0e52 0x4434d87090e7a 0x1a64c783df0e46 0x117c052808f0e85) (w 0x119439187410ad2 0x161400f8a5e80e3 0xbd200fc0cf121e 0x6c1e6407584ba)) (q (w 0x1d40648a5b0032 0x17d41de825d003e 0x1c7441d8439067e 0x1ca41da81030876) (w 0x1c24236847108e6 0x119418e87230e7a 0xf7c00e806900e2 0x60200cc98f0022))))) (q (q (q (q (w 0x122c505836f0d5a 0x17243da862b0bae 0xa5c14a82050b82 0x24b400dc25b0062) (w 0x1c242b480230e62 0x30400e831d0e7a 0x1a6c00c81970dda 0x7e1ef87230022)) (q (w 0x1d0421b83a31269 0x4412d8019003e 0x17f4068401f8d36 0xf7c2b4805180a2) (w 0x1a600f8729003a 0x175c33583211289 0x17043da85770eda 0x1c740118731040a))) (q (q (w 0x14b4018829705da 0xed439e87090e86 0x1d0400e801f0e52 0x641f380c100d2) (w 0x1c8c008869b04b6 0xbda00fc16907be 0x4cc04884410812 0x122c505848906de)) (q (w 0x162c31585d7019e 0x8142e085c90f6a 0xf9c01880c1052e 0x7c06f873d0e12) (w 0x15a401187310002 0x1d040088193003a 0x1a600c83df0e46 0x12e439f84130951)))) (q (q (q (w 0x14cc1f4820909de 0x122422083c10306 0x18cc3ac876d0c5e 0xe642c285830b1a) (w 0x448980cf0726 0x1f5a038c259093a 0xe3c340807583fa 0x1cc400c891300e2)) (q (w 0x16c4034801d0046 0x7c384873d01be 0xe439b86ed0ad2 0x441ef87230e82) (w 0x7d44db82f680e3 0x282c24484410812 0x1d643b6862f02ce 0x1c242c1858d0c12))) (q (q (w 0x20600080df0e7a 0x16cc52f84ef13cd 0x23e02985650ad6 0x23c34083b900e9) (w 0x1c404080c90182 0x96400c8193003a 0x1cf42d88069049e 0x1bb42b4801f0e12)) (q (w 0x1c8c3a080390e6e 0xf6a038c01107be 0x1a041dc87d700da 0x1c409284c50602) (w 0x1bb4034824d0b62 0x8c3988737003e 0xe4008801d0ad2 0xe64c783df0e82))))))))) (q (q (q (q (q (q (q (q (w 0x1ca41da85fd01e9 0x1d042b4845f0072 0xe600f801d07be 0x25141b7840f0399) (w 0x15dc3b6862b0cd6 0x1d8410285c10b92 0xe2c2968297052a 0xc1439e87090e86)) (q (w 0x97400c83e70182 0x8c39883df0e46 0xe40088a2f0e3a 0x8f2034c169003a) (w 0x7742eb814b0f6a 0x15942b585b3045a 0x15a029c25d00a6 0x1a041da82f70016))) (q (q (w 0x68c29281588017 0x9dc00582430452 0x26c02580530d02 0xf9c0c980bd0182) (w 0xed4159873d0e12 0x40c1ef8723003a 0x1bb40348729003e 0xc414a82970526)) (q (w 0x4400c803904ba 0xe0a005c1690e86 0x4616582cf03ca 0x1fda00cc7f30aa9) (w 0x1e0a00ec30b098e 0xe6c00e401f899a 0x155c408403180ba 0x4940564039886e)))) (q (q (q (w 0x9ec31381b903b6 0x10bc0db881b125e 0x15a2025c00104ba 0xf4373405788a2) (w 0x17636c86e90dba 0x440c782810481 0x48c02a40118f96 0x1a601186e480ab)) (q (w 0x1fd2036c0c50351 0x178a038c433072a 0x17c00e82d70b1e 0x3600685d880eb) (w 0xd62040c9230015 0x61c0a3408f88de 0x832039c07306fa 0x4743da85ab04ae))) (q (q (w 0xc0402a85850b12 0x17c26381df05aa 0x46082801080ab 0x11b400883490cf9) (w 0x2c37786e30dae 0x1f2c1f540118102 0x2c28f80108123 0xc9426f856e8023)) (q (w 0x18a426185ed0dca 0x16c1cd89610fee 0x28650c800a80b7 0x2c00880a38a3e) (w 0x4404e89ee8023 0x9e400340118016 0x10543e983b50946 0x2961fd845112ce))))) (q (q (q (q (w 0x4450b829f0842 0x24434540118016 0x14b437182c5028a 0x1b5c005851f0102) (w 0x46008800b0a3e 0x4600880a30015 0x2c1a583fb041d 0x46005801113de)) (q (w 0xd2c200851b00e5 0x27418e83df078a 0x147c0bf800b0f96 0x147c00886d70016) (w 0xdd40f840118016 0x160c2e082bd019e 0x1ce23687530baa 0x3cc03380610685))) (q (q (w 0x22403982930562 0x64c05e867d01fe 0x15441ef81cf0692 0xf4345830b08da) (w 0x1b8c005851b0dce 0x4436c80810dd2 0x117c1e481e7036a 0x1b9c36c803d0d16)) (q (w 0x2c00886e90a36 0x5da01ec0810dc6 0x61c0f381510286 0x9241bf81490352) (w 0x6a030c02302e2 0x18434581970182 0x1b741fe80230dca 0x20436c846d007a)))) (q (q (q (w 0x2c00886e30dd2 0x2c36f86ef1432 0x26c0c980528037 0x6a401980030cfa) (w 0x8c1f185fb0292 0xa5403c86dd07fa 0xc14345841f052e 0x11b42a684590716)) (q (w 0x146c37380810db2 0x4412e800b0dd2 0x1b8c36f801b1432 0x11442a340038016) (w 0x153c1da84a48037 0x114400d896709ca 0xba200dc00b07f6 0x114c08181c50946))) (q (q (w 0x19f403582d48067 0x126c248810708ca 0x16141698662807b 0x15c43358297052a) (w 0x14e12e88170fd6 0xec40038475014d 0xf74251803d0012 0x2fc0608053083e)) (q (w 0x1ba436c830b06e2 0x782004c0330d16 0x4b42b885d70b0a 0x1374023841f0406) (w 0xcbc25289a50426 0x1b741da80690512 0x146c37386d90012 0x974019868b0dd2)))))) (q (q (q (q (q (w 0x44040801b142e 0x2c1fd85190de2 0x2c28f80030dbe 0x444c580008007) (w 0xddc076401b8102 0x161430a8671019e 0x10e429683bd0166 0xf6000883b084e)) (q (w 0x11e36e87bb0f49 0x1ba43458103007a 0x210c41d841f0dce 0x28bc1de800b0a36) (w 0x1b6400880810002 0x2c50c80030036 0x1e2001c00b0a3e 0x2a008c30b05ae))) (q (q (w 0x107c270401b941e 0x131c36c860b02b6 0x1bbc00d80030dd2 0x1d201ec08108da) (w 0xc2c04786e903d2 0xc01e852d0036 0xf6040846d0db2 0x2c01e809d0dad)) (q (w 0x11444b38282807b 0x1b8c16d83fb0842 0x14e00583df0dae 0xe3c1fd8a930931) (w 0x1d5c21486df08ca 0xc2c263805f078e 0x22d400340618dc6 0xfec201832705d6)))) (q (q (q (w 0x1dac0ab8a7280cf 0x15943c687590f9a 0xc5c17285850b06 0x19c36f83f5019e) (w 0x18405f80c11526 0xc2c263805f0db2 0x20400186e30dd2 0x1bbc00d86d70016)) (q (w 0x1be2029c03d00a6 0x274379815d1156 0xc005803d00a6 0x1ba4008808c807b) (w 0xc7436c805d0dce 0x421086de8023 0x2202ec6e300a7 0x6c02e86e307f6))) (q (q (w 0xacc0ae851b0022 0x2c0408003007a 0x27c23982188013 0x1b7c02a8567062e) (w 0x131c02f86d90012 0x17412e86e90616 0x57428d80110036 0x2c04080030566)) (q (w 0x257c36f4009807a 0x204236804b0dba 0xacc0ae80090016 0x243758003007a) (w 0xc01e82b302ba 0xfac34540038016 0xe00180a08013 0x146438b80230e65))))) (q (q (q (q (w 0x2c28f80028023 0x2e08180668007 0x11cc276830f0031 0x6e1e9852a8033) (w 0xc6a01ec963000d 0x5aa025c3350bfe 0x63c13882810482 0x11a433d85f480ab)) (q (w 0xbba02ec4bd0d5a 0x10cc147406188b6 0x105c1e180d280d3 0x1d6423383c10a5e) (w 0x3f40e2800680d7 0x40c22983f90392 0x1d60e384fc80e7 0x196c1c881c10321))) (q (q (w 0x6a203cc08b0756 0x1f403d8391010a 0x1ee2d880db0172 0x12041a681ab002d) (w 0x13a03dc07b06c2 0xfb2027c05d0676 0x12f4027405d8006 0x18bc19c80eb0d5a)) (q (w 0x1f343b685ab0bba 0x160c2c4858b0b1a 0x28cc394404f898e 0xbc13a82d880fb) (w 0xc01184df117a 0xf7c0118483080e 0x2063a0807d0e82 0x11b4015882b0751)))) (q (q (q (w 0x21602f87090e7a 0x137c288869b131e 0xf7c39180230e2a 0x1f404086fd0e82) (w 0x7ac017407d8e82 0x94203802309be 0xf7c3a0802300fa 0x6a017ca17004b)) (q (w 0x1fba00dc0030476 0x9203ec003026e 0x22f200dc02f0036 0x1422040c00304ea) (w 0x7433e838f07b6 0x11b4373805f0062 0x147c36e80810dc6 0x28cc28d84df0046))) (q (q (w 0x941ef894d0036 0x6e0128a1b005e 0x1a200ec0030211 0x2bc10f402584c2) (w 0x1040d4402f8006 0x1060be8175027a 0x5d40bc81a5007d 0xfe0018153053a)) (q (w 0x20600182150211 0x4dc017817f0081 0xfc38540418006 0xa740af802f0252) (w 0x22600186ed026e 0xe4403c81ed010d 0x2d4014887f00f6 0x13ac34d80bd01fe))))))) (q (q (q (q (q (q (w 0x27dc042875705c6 0xf94263855108da 0x1cdc185801b0906 0x17c48486ed0a4a) (w 0xc01187150112 0xbfc01d4079931e 0x1ee001810308a6 0x34403d82ff0185)) (q (w 0xa422982fd0722 0x1e439486ed016a 0x342ba407b8006 0x142a006c4c703be) (w 0x11c41d0875b087e 0x1d5c214858508e6 0xb842e94085819a 0x15ac5298157027e))) (q (q (w 0x24043ac87cd0bde 0xc5c2c18589052a 0x304067890f0ac2 0x98c0068085017e) (w 0xf1424f807b0d36 0x17c384873d0036 0x24241858089098e 0x149439b80230e2a)) (q (w 0x1bb449680790dda 0x10dc236860a80f3 0x1ec040872880f7 0x1c5448480890036) (w 0x1bf4119869b0046 0x24b400186ed00f2 0x1db42a040798dda 0x1c449a86250eba)))) (q (q (q (w 0x14b4236808f05ae 0x1e2042c4370616 0xadc03c40878a3a 0x21c37040898006) (w 0x9cc0f38004810f 0xa32002c003054e 0x51c0e981fd109a 0x1cac002869d0be2)) (q (w 0x14dc24f85190022 0xfec103851b0036 0xbc0d482b30112 0x1e411d813d026e) (w 0x1434540118006 0x44185846d0072 0x6a437386dd0dc6 0xbc103813d07f6))) (q (q (w 0x4dc11d807d0112 0x1e428d80870036 0x47c52f40058006 0xcfc52d8261120e) (w 0x1c43ab84ef0bea 0x11b44fb808f05ae 0x14b4263830b00be 0x41c006867c8023)) (q (w 0x1b8c00580670d16 0x1ba436c83c50022 0x1b7450c851b0dce 0x21c00d849f0046) (w 0x22002c079000a 0x14640d386f100f6 0x13cc00d80230082 0x1404380790dae))))) (q (q (q (q (w 0x1084371400d8006 0x1436b84f3001a 0x1e2002c00300f2 0x143a002c0050a3e) (w 0x67c29f400d8006 0x6c4377401b8a76 0x1b840d98a188047 0x1bb400286df065a)) (q (w 0x4dc11d84e8805f 0x25f201cc003000a 0x10600184f30a3a 0x1a0a038c0011299) (w 0xa1203cc00307de 0xc10d407b8006 0x21e001821e80fb 0x13ca044c0030439))) (q (q (w 0xc10a408d8006 0x2460018220811f 0x2d204dc0030445 0xc057409f8006) (w 0x28e00182168143 0x9f2053c003016d 0xc15340ad8006 0x2ce0018368815f)) (q (w 0xe1205ac0030711 0xc1fb40b78006 0x2ee001841c8173 0xe1a05ec003088d) (w 0xc0ca40c58006 0x326001847e818f 0x12aa065c00308a9 0xc05440cf8006)))) (q (q (q (w 0x34e00184ae8153 0x123a06ac0030975 0xc0df40d78006 0x36e001811481b3) (w 0x13fa009c0030025 0xc1eb40e18006 0x39e001818881cb 0xbea075c0030465)) (q (w 0xc05540ed8006 0x2c600180b08157 0x5b2071c00301c5 0xc11d40f38006) (w 0x3de001813681eb 0x4d207dc003046d 0xc07740fd8006 0x3fe001829c81df))) (q (q (w 0x57a080c0030261 0xc02241058006 0x4260018286808b 0x3a014c0030051) (w 0x23400e40038006 0x27418e8040801f 0x2c605881a88083 0x72085c0f51155)) (q (w 0x42c01c40fb81f6 0xcfc213801a8073 0xdc01e401b8c9a 0x11c1da84570206) (w 0x1b8c08187bb0dba 0x296c2bc89f0806f 0x2024529403d8ada 0xb7401e833f0036)))))) (q (q (q (q (q (w 0x640a683f505ca 0x6602f83bd0a5a 0x1ba436c889d006e 0x6e28d86e7077a) (w 0x6c007c00f0dad 0x1b8437786ed0072 0x1b7c24f832d05b6 0x6e01786e3000a)) (q (w 0x6c37885190dd9 0x183c03885688037 0x1442b871e805f 0x149c00d403781ee) (w 0x1401b802f007b 0x6c00282b4805f 0x1ca40d9892c806f 0x6c28f801b0e46))) (q (q (w 0x6a2023c037007a 0x3fc02280cf0156 0x148c00d40458036 0x11434d88430e86) (w 0x3dc39183bd007e 0xf4017801b020a 0xbe0238039006e 0x5fc059814f02e9)) (q (w 0x3dc00286f5006f 0xbc00d810501fe 0xde07f8036807f 0x1bf2022c1b30dfd) (w 0x3dc0828047806e 0x112059c02f0036 0x1bdc37c80b30a32 0x6c08280f7006e)))) (q (q (q (w 0xde01e803f005e 0x41407b8039008d 0xbe01b802f0036 0x1c8a01bc0050e39) (w 0x6c28f8039807a 0xfe0d98728807b 0xea022c03d006e 0x34401d40478206)) (q (w 0x89c06c8895001a 0x36081801b044a 0x2ac34081f90fad 0xa4c1c88029124e) (w 0x62014c02f0036 0x66000802f093e 0x30c023889501a1 0x3401480cf0192))) (q (q (w 0x1c2400c8715076a 0x1cf400d85250e6e 0x41de8045137e 0x6c4968037007a) (w 0x3637e801b0a3e 0x23c01c801d007d 0x1438e801b001a 0x6c28f801b125a)) (q (w 0x38406381a8800b 0x28405381a8801b 0x6e07e80868033 0x2dc006401d814e) (w 0xe44114814f02a6 0x20a006c0ff0212 0xa604b8093009a 0x6a405380fd0135))))) (q (q (q (q (w 0x2ac058402f81c2 0x270a01cc089006f 0x228201dc0ff029e 0x15a201ec0ff02a6) (w 0x30c4a783e5001a 0x15a407f800d803a 0x1d04376894f07ca 0xf741988012807f)) (q (w 0x53c07f817b00ca 0xf72009c41f03ce 0x116420f8013080e 0x27c0628089049a) (w 0x4e07f894f07ca 0x4c022c1b30e39 0x1bf437689c10d36 0x253c236803f0a5a))) (q (q (w 0xfe07a852a8027 0x7ec320850d0ce9 0x7f428384eb09ea 0x197402d838f0cfa) (w 0x127436e84c30616 0x28444af86d90dca 0x3d42368a170a3e 0x83c0098005129e)) (q (w 0x4c4a783e500e2 0x8ac1d28aa8808f 0x2d449081e706c2 0x7404f80c501da) (w 0xccc07a83fd000a 0x27da026c5370a3e 0x1b740f384c302c6 0x284406280b50dca)))) (q (q (q (w 0x27c29b80f50a3e 0x14b4026805b800a 0x147c199404d88da 0x27bc296846d009a) (w 0x11e0238013129e 0x253c28f81b30dbd 0x4e0098047009b 0x17e2023c4e70281)) (q (w 0x299a032ca0b0b4a 0x6d440d892f052a 0x11b412680b70ab6 0x11b4015896b0107) (w 0x502043c7090e7a 0x21e002808701ca 0x76c12f855b125d 0x944518409388da))) (q (q (w 0x107c04bc81b0132 0x24c236802b010e 0x16ca043c7090e7a 0x21c04cc297052a) (w 0xac04180910126 0x1c2423680d50d36 0x75448b40838e7a 0x109412887af0b66)) (q (w 0x25c23684350ab6 0x264043c09308da 0x27c34d802b0126 0x1cf4384846d0106) (w 0x25e29a89108107 0x161c31581f500c9 0x17642ee86530eda 0x25c2d984f10baa)))))))) (q (q (q (q (q (q (w 0x264049846d0326 0x1c24236802b0126 0x20c51c402b8e7a 0x101c02e4065929e) (w 0x1bb4015869b00ca 0x1bf44a783e50e82 0x253c000871d0026 0x185c16185b28057)) (q (w 0x19e433982530b1a 0x11b402ec74f120e 0x1892032c52d0c6e 0x1ebc132848900d6) (w 0x272c51c806b88da 0x1bb431b87610e12 0x14b423687311382 0x12439b4083800a))) (q (q (w 0x5414d86810352 0x122c2b580690726 0x18ac49983c30912 0x19dc2c686170c7e) (w 0x16c404186790ce6 0xa5452f85b90b22 0x18dc39e870900ca 0x1cc44e0869b0dda)) (q (w 0x56002852d08da 0x7a024c6430b75 0x82c129826100d2 0x17c2648011047e) (w 0x18dc02480150e2a 0x11b4384873d0e62 0x1bf4002894f0a5a 0x253c022802b0026)))) (q (q (q (w 0x28c037854a802b 0x15240238090803f 0xf7403083a501e6 0x62015c005017a) (w 0x1bbc4af802b003e 0x7e00283fd0a3e 0x197c2d28a5f010d 0xc340c98093009e)) (q (w 0x1ba4373868b00be 0x147c23686d90dba 0x7c50b851b01aa 0x27bc00a8013129e) (w 0x94483401f802a 0x1e0a012c52d0d1a 0x16e42c8806900d6 0xdb4012829514be))) (q (q (w 0xd443b08637000e 0x1b9c06f809f0fca 0x1b6419986e50dd2 0x1423680490a5a) (w 0x253c28d83fd0a3e 0x1ba400886e6800f 0x1c28f86d90dba 0x5428d8013129e)) (q (w 0x1e00a89ef003e 0x1e003804d0029 0x1d0405680e70175 0x4600386ed011e) (w 0x1a34122826b02a9 0x1a6c21b84590f06 0x14b439e86ed01d6 0x1c159846d0022))))) (q (q (q (q (w 0x78c38e4011929e 0x464a7846d0022 0x2b406b83d501a5 0x4e1a5851f0dde) (w 0x5606b83d50171 0x1b9c01880550cf9 0x1e200fc46d0dde 0x5423687390062)) (q (w 0x23428d801f0ae6 0x1c4107809d0026 0x253c003801107ca 0x24d40ec80848027) (w 0x1b9424e84c30d16 0x147c508805b0db2 0x274002831d08da 0x3ac0428696802b))) (q (q (w 0x1c1439686e5098e 0x2200fc00500be 0x146c36c86e7010a 0x132428f805f011a) (w 0x146c04e8015003e 0x1c00880130082 0x1ca003c12b129e 0x1b401d4009813e)) (q (w 0x4600e80c50b62 0x4e00288990e61 0x1bb200ac0ff0dd9 0xf943078569001a) (w 0x22404f869a801b 0x2a200fc24d04c6 0x640d480b501ba 0x5ca00cc01d005e)))) (q (q (q (w 0xe4408081f3060e 0x640a9803d0526 0x7400f80110186 0x3415985370dda) (w 0xe2008c94f002a 0x6c0614019807a 0x6401b80af0076 0x1ec03e4019807a)) (q (w 0x1bb400c83910202 0x4438e83bd137e 0x364a78015001a 0x1c00680fb0df9) (w 0x2440d68140801b 0x1404f80f10006 0xdcc1bd80948007 0x10fc19f8a070aaa))) (q (q (w 0x1d6c2bf853f0856 0x17542eb85db0eda 0x14b402c81df0aea 0x592008c5b904c6) (w 0x9c4ac40158512 0x68433580c30bbe 0x107c2de88170116 0x443408107002a)) (q (w 0x561498297052a 0x11cc2ec802d0815 0x241c41187eb0572 0x66131852d129e) (w 0x14b41318637002a 0x24028869b0e82 0xf9400983b507f2 0x1c2439e800d129e)))))) (q (q (q (q (w 0x1bb400380810dfa 0x7b44ee80208013 0x5606583bb020e 0x16cc2b281270601) (w 0x1fb42df401b852a 0xc3400d401d8242 0x4c264894f0326 0xcac07c80288037)) (q (w 0x281c1cb82df00ee 0x297c2be801b08e6 0x77c4938295003a 0x6d434d80150d02) (w 0xf9402b80db0196 0x1bf4384873d129e 0x132437680070102 0x2438a805f0026))) (q (q (w 0xeec03f4015801a 0x2bc15683470d02 0x40c2298003049a 0xe04086fd0d36) (w 0x18cc2d58a7d0225 0x16142c4812705ce 0x64c18685a50aca 0x6e2cf805f0992)) (q (w 0x161406680bf0b49 0x281c26b82df0aa6 0xa5c14a85b30036 0x18dc00182630032) (w 0x17c00a87410a5a 0x4c00487150992 0x1c2439e800d129e 0x1bb400380810dfa)))) (w 0x14b4024805c8007 0x5843eb40098002 0x5607180ef0186 0x6e05782ad01d1)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8322211925),(1,16644743295),(2,229),(3,1835135),(4,21103644601262551217884751200491241513),(5,136904298897565),(6,16644038696),(7,136904298643520),(8,1416267478904190715932635179187650135259848721),(9,100),(10,41210571109020891575477311808413606033),(11,8191178622027387027601),(12,38388006756056217380266013),(13,8191291221365665013905),(17,136903426228348),(25,123709555384477),(26,547200933162082224655479414792),(31,16711876648),(33,5152356030628971475908617729310921),(37,69521204585165703364550852),(41,9187491959790799650903),(49,32644797613789417134792777),(51,136904298897568),(58,1144045712428351665),(64,15101075639),(82,1139547610023633081),(97,136351724003460),(122,16711622696),(125,15101075496),(133,136904298799144),(180,2089208),(197,7674683292164526555269),(279,17047691390),(324,123709353992393),(396,13245230674814941315077),(415,15053020595190753755202),(456,12819292332),(464,262472305868950137102397882384),(479,12544348975607361216585),(506,3800421139085892550697),(579,9335174022963675177160),(592,63473212966837899587181743815665393708),(594,68010194893607205693104310),(687,454910297111863301),(693,1823994134176776196),(719,3252519),(741,8191210155471317213326),(755,37783433323421443952320585),(757,1135037963283595461),(764,14610298737421724516418),(781,3514711),(795,4612235513111626752041),(813,7674624745370176069774),(958,3121473),(963,3800484190580992712726),(966,3416405),(987,1121520016837492808),(996,1117016417478754461),(1035,1711437685778513980),(1054,1026930678417760325),(1072,50583239802902),(1090,1441187618913329169),(1109,136904298799288),(1129,1135007172125007933),(1171,35738288988177),(1191,86),(1218,129757473218736),(1227,2535563671855448907461402672087084),(1247,74959156772283884069601345),(1270,51682885672982),(1288,2039910),(1291,16913473660),(1325,1842020080779714564),(1327,14905541226988472623148),(1348,886453928013460645695354896390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755936 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x5c2e5818b0185 0x1f24045865b0722 0x24232801b002a 0x1c2439e89270d02) (w 0x41de89bf0206 0x1c1da80810dfa 0x2fc2af856a802b 0x218200bc3bd0182)) (q (w 0x5c4f68473132e 0xef414b829514be 0x253c000852d0c6e 0xe8401a40178026) (w 0x132402f85e70926 0x11c438a84050776 0x54340846508e6 0x40c00b89270012))) (q (q (w 0xef429689bf0c6e 0x1bf4001871d0002 0x1cf438486ed0102 0x4c0038483001a) (w 0x14a000c94f07ca 0x1b72001c51f01ea 0x147c50886df0f0e 0x19dc1df84a08013)) (q (w 0x136430a861b0f1a 0x18c1de85e707d2 0x284436f86dd0616 0x147c36c894f0026) (w 0x1edc003400d8a5a 0x296c18c8a88802b 0x17e419f80c10b3e 0x1ba4004830b0986)))) (q (q (q (w 0xef400a85e71422 0x3423984710dbe 0x1b6401f83fb0216 0x4001852d0a3e) (w 0x1b5c0098007129e 0x1c000851f01f6 0x205c3be88848007 0x1294083841f0cfa)) (q (w 0x29450b88d300ce 0x22ac1da80330512 0x1c00083fb0006 0x3600284868013) (w 0x6414b82950021 0x2c083868b0cfa 0x14b4374863700ce 0x4c004800d142e))) (q (q (w 0xc0038001129e 0x401180098db2 0x17ac03a89848017 0x10c1a0804b06ce) (w 0xffc1da800b0a6e 0x146c4a783e50aa2 0x1400480070002 0x1b9c41e83f48017)) (q (w 0x2400586df0dba 0xc000851b129e 0x4003800f000a 0x1d0c000c0010a3e) (w 0x6000822e8007 0x2001c1690005 0x30a32 0x0))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h12 h15 h16 h27 h28 h44 h58 h59 h64 h79 h116 h120 h122 h123 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755936 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1242 57),(R Z2271 u76 76),Z3689⟩,⟨(R Z298 u69 69),Z1541,Z2429,(R Z3915 u60 60)⟩,⟨(R u79 Z806 79),Z1760,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4079⟩,⟨(R u21 Z1052 21),(R u101 Z1987 101),Z3399,(R u21 Z1052 21)⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1339 u89 89) u122 122),Z2330,Z3746⟩,⟨Z405,Z1584,Z2548,(R Z3985 u27 27)⟩,⟨Z896,Z1825,(R u123 (R u121 Z3036 121) 123),Z4123⟩,⟨(R u21 Z1086 21),(R Z2035 u56 56),Z3505,(R u21 Z1086 21)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1444 u76 76),Z2354,Z3789⟩,⟨(R u12 Z521 12),Z1643,(R Z2618 u59 59),Z4028⟩,⟨Z932,(R u101 Z1889 101),(R Z3183 u58 58),(R Z4165 u60 60)⟩,⟨(R u21 Z1144 21),(R u57 Z2076 57),Z3563,(R u21 Z1144 21)⟩⟩,⟨⟨Z173,Z1515,Z2375,Z3873⟩,⟨Z691,Z1725,(R u120 Z2791 120),(R Z4055 u27 27)⟩,⟨(R Z1011 u28 28),(R u101 Z1933 101),Z3318,(R Z1011 u28 28)⟩,⟨(R Z1205 u56 56),(R (R Z2168 u105 105) u122 122),Z3620,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1293,Z2276,Z3708⟩,⟨(R u79 Z334 79),Z1545,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3944⟩,⟨(R u79 Z813 79),Z1770,(R (R u120 (R Z2911 u116 116) 120) u128 128),(R Z4097 u60 60)⟩,⟨(R u85 Z1062 85),(R u101 Z1998 101),Z3436,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1388 u89 89),Z2336,Z3760⟩,⟨(R (R Z455 u89 89) u105 105),(R u79 Z1589 79),(R Z2563 u58 58),Z3996⟩,⟨Z901,(R Z1843 u44 44),(R u123 Z3088 123),(R Z4138 u60 60)⟩,⟨(R u85 Z1106 85),Z2046,Z3510,(R u85 Z1106 85)⟩⟩,⟨⟨Z139,(R u85 Z1481 85),Z2361,Z3813⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R Z1654 u128 128),Z2663,Z4036⟩,⟨Z946,(R u101 Z1895 101),(R (R (R Z3206 u122 122) u125 125) u128 128),Z946⟩,⟨(R u85 Z1166 85),(R (R Z2139 u10 10) u44 44),Z3569,(R u85 Z1166 85)⟩⟩,⟨⟨Z180,Z1519,Z2385,Z3878⟩,⟨Z705,Z1729,Z2804,(R Z4059 u27 27)⟩,⟨Z1016,(R u101 Z1938 101),Z3323,Z1016⟩,⟨Z1216,(R (R Z2191 u44 44) u59 59),Z3652,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1313 u10 10) u58 58),(R u37 Z2285 37),Z3715⟩,⟨Z372,Z1551,(R Z2482 u128 128),Z3950⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,(R u57 Z2926 57),Z4107⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2016,Z3447,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1425,Z2342,Z3775⟩,⟨Z502,(R u79 Z1599 79),(R (R (R Z2591 u113 113) u116 116) u122 122),(R Z4012 u60 60)⟩,⟨Z920,Z1859,(R u57 Z3112 57),(R Z4145 u60 60)⟩,⟨(R u85 Z1111 85),(R u120 Z2051 120),Z3519,(R u85 Z1111 85)⟩⟩,⟨⟨(R u12 Z150 12),Z1503,Z2367,Z3823⟩,⟨Z618,(R Z1658 u128 128),(R u101 (R u85 Z2736 85) 101),Z4043⟩,⟨Z968,(R u37 Z1906 37),Z3211,Z968⟩,⟨Z1180,(R (R (R Z2143 u10 10) u44 44) u58 58),Z3611,Z1180⟩⟩,⟨⟨Z247,Z1530,Z2394,Z3882⟩,⟨Z723,Z1737,(R Z2829 u56 56),(R Z4064 u27 27)⟩,⟨Z1032,(R u37 Z1960 37),Z3331,Z1032⟩,⟨Z1220,(R Z2218 u105 105),Z3658,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1328,(R u101 Z2304 101),Z3721⟩,⟨Z401,(R (R Z1574 u15 15) u27 27),(R Z2486 u128 128),Z3954⟩,⟨(R u85 (R u65 Z868 65) 85),Z1812,(R u123 (R u121 Z3026 121) 123),Z4114⟩,⟨(R u21 Z1080 21),Z2026,Z3458,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1433,Z2346,Z3783⟩,⟨(R Z506 u76 76),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2600,Z4022⟩,⟨Z925,(R Z1868 u116 116),Z3166,Z4152⟩,⟨(R u21 Z1131 21),(R u120 Z2056 120),Z3525,(R u21 Z1131 21)⟩⟩,⟨⟨(R u12 Z158 12),Z1511,Z2371,Z3854⟩,⟨(R u79 Z647 79),(R u101 (R u65 Z1698 65) 101),Z2771,(R Z4051 u27 27)⟩,⟨Z985,(R u37 Z1911 37),(R (R Z3234 u59 59) u64 64),Z985⟩,⟨Z1190,Z2161,Z3616,Z1190⟩⟩,⟨⟨(R Z270 u5 5),Z1537,(R u79 Z2417 79),Z3886⟩,⟨(R u79 Z774 79),Z1753,(R u120 Z2841 120),Z4070⟩,⟨(R Z1039 u116 116),(R u37 Z1972 37),Z3341,(R Z1039 u116 116)⟩,⟨(R u120 Z1224 120),Z2260,Z3665,(R u120 Z1224 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1245 57),(R Z2272 u76 76),Z3690⟩,⟨(R (R Z326 u5 5) u15 15),Z1542,Z2435,Z3916⟩,⟨(R u79 Z807 79),Z1761,(R u120 (R Z2908 u116 116) 120),Z4082⟩,⟨(R u21 Z1057 21),(R u101 Z1988 101),Z3432,(R u21 Z1057 21)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1340 u122 122),Z2332,Z3756⟩,⟨Z406,(R u79 Z1585 79),Z2557,(R Z3986 u27 27)⟩,⟨Z897,(R Z1839 u44 44),(R u123 (R u121 Z3038 121) 123),(R Z4130 u60 60)⟩,⟨(R u85 Z1103 85),Z2042,Z3506,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1446 u76 76),Z2356,Z3791⟩,⟨(R u79 Z550 79),Z1644,Z2650,(R Z4031 u60 60)⟩,⟨Z934,(R u101 Z1890 101),(R (R Z3184 u58 58) u64 64),(R Z4166 u60 60)⟩,⟨(R u85 Z1156 85),(R u57 Z2080 57),Z3564,(R u85 Z1156 85)⟩⟩,⟨⟨Z174,Z1516,Z2379,Z3874⟩,⟨(R (R Z692 u10 10) u16 16),Z1726,(R u120 Z2792 120),(R Z4056 u27 27)⟩,⟨(R Z1013 u28 28),(R u101 Z1934 101),Z3319,(R Z1013 u28 28)⟩,⟨(R Z1206 u56 56),(R Z2169 u122 122),Z3632,(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1310 u28 28) u58 58),(R u37 Z2278 37),Z3710⟩,⟨(R u79 Z335 79),Z1546,(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z3945 u27 27)⟩,⟨Z818,Z1773,(R u57 Z2923 57),(R Z4098 u60 60)⟩,⟨(R u85 Z1065 85),(R u101 Z1999 101),Z3437,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1421,Z2339,Z3762⟩,⟨Z491,(R u79 Z1591 79),(R Z2565 u58 58),Z4002⟩,⟨Z902,(R Z1844 u44 44),(R (R (R Z3104 u116 116) u122 122) u128 128),Z4140⟩,⟨(R u85 Z1107 85),(R u120 Z2047 120),Z3512,(R u85 Z1107 85)⟩⟩,⟨⟨Z141,(R (R Z1496 u89 89) u125 125),Z2362,Z3816⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R Z1655 u128 128),(R u37 (R u21 Z2710 21) 37),Z4038⟩,⟨(R Z957 u27 27),(R u101 Z1898 101),(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z957 u27 27)⟩,⟨(R u85 Z1168 85),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3570,(R u85 Z1168 85)⟩⟩,⟨⟨Z183,Z1520,Z2387,Z3879⟩,⟨Z709,Z1732,Z2806,(R Z4060 u27 27)⟩,⟨Z1026,(R u101 Z1939 101),Z3325,Z1026⟩,⟨(R u120 Z1217 120),(R (R Z2193 u44 44) u59 59),Z3653,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z1314 u10 10) u28 28) u58 58),(R u37 Z2287 37),Z3716⟩,⟨(R Z377 u16 16),Z1553,Z2483,Z3951⟩,⟨(R u21 (R u1 Z842 1) 21),Z1797,(R u57 Z2927 57),Z4108⟩,⟨Z1076,Z2020,Z3452,Z1076⟩⟩,⟨⟨Z88,Z1427,Z2343,Z3776⟩,⟨Z503,Z1606,(R (R Z2592 u113 113) u122 122),Z4017⟩,⟨Z922,Z1862,(R u57 Z3117 57),Z4147⟩,⟨(R u85 Z1112 85),(R u120 Z2053 120),Z3521,(R u85 Z1112 85)⟩⟩,⟨⟨(R u12 Z152 12),Z1504,Z2368,Z3825⟩,⟨(R (R Z639 u5 5) u15 15),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2742 85) 101),(R Z4047 u60 60)⟩,⟨Z970,(R u37 Z1907 37),Z3231,Z970⟩,⟨Z1182,Z2154,Z3613,Z1182⟩⟩,⟨⟨Z258,Z1532,Z2399,Z3883⟩,⟨(R u79 Z771 79),Z1749,(R u120 Z2838 120),Z4067⟩,⟨Z1036,(R u37 Z1961 37),Z3333,Z1036⟩,⟨(R u120 Z1221 120),Z2251,Z3660,(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1336 u89 89) u122 122),(R u101 Z2317 101),Z3722⟩,⟨Z402,(R (R Z1579 u15 15) u27 27),(R Z2487 u128 128),(R Z3958 u60 60)⟩,⟨Z883,Z1817,(R u123 (R u121 Z3027 121) 123),Z4119⟩,⟨(R u21 Z1082 21),Z2029,Z3491,(R u21 Z1082 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1435,Z2347,Z3784⟩,⟨(R Z507 u76 76),(R (R Z1630 u16 16) u64 64),Z2613,Z4024⟩,⟨Z927,(R Z1869 u116 116),(R (R Z3179 u58 58) u64 64),Z4153⟩,⟨(R u21 Z1133 21),(R u120 Z2057 120),Z3545,(R u21 Z1133 21)⟩⟩,⟨⟨(R u12 Z159 12),Z1512,Z2372,Z3861⟩,⟨(R u79 Z648 79),Z1712,(R Z2776 u56 56),(R Z4052 u27 27)⟩,⟨Z988,(R u37 Z1913 37),(R (R Z3236 u59 59) u64 64),Z988⟩,⟨Z1193,(R (R Z2164 u105 105) u122 122),Z3617,Z1193⟩⟩,⟨⟨Z284,Z1538,(R u79 Z2418 79),Z3901⟩,⟨(R u79 Z775 79),Z1754,(R u120 Z2842 120),Z4072⟩,⟨(R Z1040 u116 116),(R u37 Z1974 37),Z3375,(R Z1040 u116 116)⟩,⟨(R u120 Z1226 120),Z2261,Z3666,(R u120 Z1226 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1256 u27 27),(R Z2273 u76 76),Z3694⟩,⟨(R u79 Z331 79),Z1543,(R (R Z2456 u44 44) u64 64),Z3917⟩,⟨(R u79 Z811 79),Z1763,(R (R u120 Z2909 120) u128 128),Z4087⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),Z3433,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z64 65),(R u123 Z1374 123),Z2333,Z3758⟩,⟨(R u65 Z434 65),Z1586,Z2560,Z3992⟩,⟨Z898,(R Z1840 u44 44),(R u123 (R u121 Z3040 121) 123),Z4132⟩,⟨(R u85 Z1104 85),(R u120 Z2043 120),Z3508,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1449 21),Z2358,Z3792⟩,⟨(R u79 Z555 79),Z1649,Z2651,Z4033⟩,⟨Z936,(R u101 Z1891 101),Z3204,Z936⟩,⟨(R u85 Z1157 85),Z2117,Z3566,(R u85 Z1157 85)⟩⟩,⟨⟨Z177,Z1517,Z2382,Z3875⟩,⟨(R (R Z694 u10 10) u16 16),Z1727,(R u120 Z2793 120),(R Z4057 u27 27)⟩,⟨(R Z1014 u28 28),(R u101 Z1936 101),Z3321,(R Z1014 u28 28)⟩,⟨Z1213,Z2170,Z3635,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1311 u10 10) u28 28) u58 58),(R u37 Z2281 37),Z3712⟩,⟨(R u79 Z343 79),Z1547,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3948⟩,⟨Z819,Z1774,(R u57 Z2924 57),Z4105⟩,⟨(R u85 Z1066 85),(R u101 Z2000 101),Z3439,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1422,Z2340,Z3763⟩,⟨Z492,(R u79 Z1596 79),(R (R (R Z2588 u113 113) u116 116) u122 122),Z4008⟩,⟨Z903,Z1851,(R u57 Z3106 57),Z4141⟩,⟨(R u85 Z1108 85),Z2048,Z3515,(R u85 Z1108 85)⟩⟩,⟨⟨(R u12 Z146 12),Z1500,Z2365,Z3817⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z1656 u128 128),(R u37 (R u21 Z2716 21) 37),Z4041⟩,⟨(R Z962 u27 27),(R u101 (R Z1904 u69 69) 101),(R (R Z3209 u122 122) u125 125),(R Z962 u27 27)⟩,⟨(R u85 Z1170 85),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3608,(R u85 Z1170 85)⟩⟩,⟨⟨Z186,Z1527,Z2388,Z3880⟩,⟨Z719,Z1734,Z2823,(R (R Z4062 u27 27) u60 60)⟩,⟨Z1027,Z1958,Z3327,Z1027⟩,⟨(R u120 Z1218 120),(R (R Z2194 u44 44) u59 59),Z3654,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨Z35,Z1325,(R u37 Z2291 37),Z3718⟩,⟨(R Z378 u16 16),Z1557,(R Z2484 u128 128),Z3952⟩,⟨(R u21 (R u1 Z847 1) 21),Z1798,(R u57 Z2928 57),(R Z4111 u60 60)⟩,⟨(R u21 Z1077 21),Z2022,Z3454,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1429,Z2344,Z3780⟩,⟨Z504,(R (R Z1627 u16 16) u28 28),(R (R Z2593 u116 116) u122 122),(R Z4018 u27 27)⟩,⟨Z923,(R Z1865 u116 116),(R u57 Z3118 57),Z4148⟩,⟨Z1129,(R u120 Z2054 120),Z3522,Z1129⟩⟩,⟨⟨(R u12 Z155 12),Z1506,Z2369,Z3830⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 (R u1 Z1672 1) 37),Z2753,Z4049⟩,⟨Z979,(R u37 Z1908 37),(R (R Z3232 u59 59) u64 64),Z979⟩,⟨Z1187,Z2156,Z3614,Z1187⟩⟩,⟨⟨Z261,Z1533,(R u79 Z2412 79),Z3884⟩,⟨(R u79 Z772 79),Z1750,(R u120 Z2839 120),Z4068⟩,⟨(R Z1037 u116 116),(R u37 Z1969 37),Z3337,(R Z1037 u116 116)⟩,⟨Z1222,Z2254,Z3661,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1337 u89 89) u122 122),(R (R Z2325 u105 105) u125 125),Z3724⟩,⟨Z403,Z1580,(R u57 Z2490 57),Z3960⟩,⟨Z894,Z1818,(R u123 (R u121 Z3028 121) 123),(R Z4121 u60 60)⟩,⟨(R u21 Z1083 21),(R Z2032 u56 56),Z3495,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1438,Z2348,Z3786⟩,⟨Z512,(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2615 u59 59),Z4026⟩,⟨Z929,(R Z1870 u116 116),(R (R Z3180 u58 58) u64 64),(R Z4156 u60 60)⟩,⟨(R u21 Z1142 21),(R u57 Z2067 57),Z3546,(R u21 Z1142 21)⟩⟩,⟨⟨Z160,Z1513,Z2373,Z3866⟩,⟨(R u79 Z656 79),Z1723,(R Z2777 u56 56),(R Z4053 u27 27)⟩,⟨Z989,(R u37 Z1915 37),(R (R Z3261 u125 125) u128 128),Z989⟩,⟨Z1196,(R (R Z2166 u105 105) u122 122),Z3618,Z1196⟩⟩,⟨⟨Z287,Z1539,(R u79 Z2424 79),(R Z3902 u27 27)⟩,⟨(R u79 Z776 79),Z1755,Z2858,(R Z4076 u60 60)⟩,⟨(R Z1041 u116 116),(R u101 Z1985 101),Z3388,(R Z1041 u116 116)⟩,⟨(R u120 Z1227 120),Z2263,Z3668,(R u120 Z1227 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1288,(R Z2274 u76 76),Z3707⟩,⟨Z332,Z1544,(R (R Z2457 u16 16) u44 44),Z3942⟩,⟨(R u79 Z812 79),Z1765,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4089⟩,⟨(R u85 Z1060 85),(R u101 Z1996 101),Z3434,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u123 Z1377 123),Z2335,Z3759⟩,⟨(R u65 Z437 65),(R u79 Z1587 79),(R Z2562 u58 58),Z3994⟩,⟨Z899,(R Z1842 u44 44),(R u123 (R u121 Z3041 121) 123),Z4134⟩,⟨(R u85 Z1105 85),(R u120 Z2045 120),Z3509,(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1475 85),Z2359,Z3810⟩,⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),Z1653,Z2657,(R Z4034 u27 27)⟩,⟨Z943,(R u101 Z1894 101),(R (R (R Z3205 u122 122) u125 125) u128 128),Z943⟩,⟨(R u85 Z1159 85),(R (R Z2138 u44 44) u58 58),Z3568,(R u85 Z1159 85)⟩⟩,⟨⟨Z179,Z1518,Z2383,Z3876⟩,⟨(R (R Z697 u10 10) u16 16),Z1728,(R u120 Z2794 120),(R Z4058 u27 27)⟩,⟨(R Z1015 u28 28),(R u101 Z1937 101),Z3322,(R Z1015 u28 28)⟩,⟨(R u120 Z1215 120),Z2188,Z3641,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1312 u10 10) u28 28) u58 58),(R u37 Z2284 37),Z3713⟩,⟨Z365,Z1550,Z2465,Z3949⟩,⟨Z823,Z1782,(R u57 Z2925 57),Z4106⟩,⟨(R u85 Z1069 85),Z2011,Z3445,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1424,Z2341,Z3764⟩,⟨Z495,(R u79 Z1598 79),(R (R (R Z2589 u113 113) u116 116) u122 122),(R Z4011 u60 60)⟩,⟨Z906,Z1855,(R u57 Z3111 57),Z4142⟩,⟨(R u85 Z1109 85),(R u120 Z2049 120),Z3517,(R u85 Z1109 85)⟩⟩,⟨⟨(R u12 Z149 12),Z1501,Z2366,Z3821⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R Z1657 u128 128),(R u37 (R u21 Z2720 21) 37),Z4042⟩,⟨Z967,Z1905,(R (R Z3210 u122 122) u128 128),Z967⟩,⟨(R u85 Z1171 85),(R (R Z2142 u10 10) u58 58),Z3610,(R u85 Z1171 85)⟩⟩,⟨⟨(R Z188 u76 76),Z1529,Z2390,Z3881⟩,⟨Z720,Z1735,Z2824,(R Z4063 u27 27)⟩,⟨Z1029,(R u37 Z1959 37),Z3328,Z1029⟩,⟨Z1219,(R (R Z2195 u44 44) u59 59),Z3656,Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1326,Z2299,Z3719⟩,⟨(R Z379 u16 16),Z1562,(R Z2485 u128 128),Z3953⟩,⟨(R u85 (R u65 Z862 65) 85),Z1801,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4113⟩,⟨(R u21 Z1078 21),Z2024,Z3456,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1431,Z2345,Z3782⟩,⟨Z505,(R (R Z1628 u28 28) u64 64),Z2594,Z4020⟩,⟨Z924,(R Z1867 u116 116),Z3158,(R Z4151 u60 60)⟩,⟨(R u21 Z1130 21),Z2055,Z3524,(R u21 Z1130 21)⟩⟩,⟨⟨(R u12 Z156 12),Z1507,Z2370,Z3833⟩,⟨(R u79 Z645 79),(R u101 (R u65 Z1692 65) 101),Z2770,(R Z4050 u27 27)⟩,⟨Z982,(R u37 Z1910 37),(R (R Z3233 u59 59) u64 64),Z982⟩,⟨Z1188,Z2158,Z3615,Z1188⟩⟩,⟨⟨Z262,Z1536,Z2413,Z3885⟩,⟨(R u79 Z773 79),Z1752,(R u120 Z2840 120),Z4069⟩,⟨(R Z1038 u116 116),(R u37 Z1970 37),Z3339,(R Z1038 u116 116)⟩,⟨(R u120 Z1223 120),Z2257,Z3663,(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1338 u89 89) u122 122),Z2329,Z3733⟩,⟨Z404,(R u79 Z1582 79),Z2541,Z3984⟩,⟨Z895,Z1822,(R u123 (R u121 Z3029 121) 123),Z4122⟩,⟨(R u21 Z1085 21),(R Z2034 u56 56),Z3501,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1441 u76 76),Z2349,Z3787⟩,⟨(R u12 Z516 12),(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2616 u59 59),Z4027⟩,⟨Z930,(R u37 (R Z1888 u5 5) 37),(R (R Z3181 u58 58) u64 64),(R Z4157 u60 60)⟩,⟨(R u21 Z1143 21),(R u57 Z2070 57),Z3559,(R u21 Z1143 21)⟩⟩,⟨⟨(R u12 Z161 12),Z1514,Z2374,Z3868⟩,⟨Z671,Z1724,(R u120 Z2790 120),(R Z4054 u27 27)⟩,⟨Z992,(R u101 Z1932 101),Z3317,Z992⟩,⟨Z1199,(R (R Z2167 u105 105) u122 122),Z3619,Z1199⟩⟩,⟨⟨Z288,Z1540,(R u79 Z2428 79),Z3910⟩,⟨(R u79 Z805 79),Z1758,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4078⟩,⟨(R u21 Z1046 21),(R u101 Z1986 101),Z3395,(R u21 Z1046 21)⟩,⟨(R u120 Z1228 120),Z2266,Z3670,(R u120 Z1228 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
