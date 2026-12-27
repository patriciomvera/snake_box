import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2695898 : Store4 := (node (node (node (node (node (lf 57349) (lf 1941677) (lf 119311441649815) (lf 3293443)) (node (lf 11745239183) (lf 29140413874196) (lf 14967038159) (lf 3293521)) (node (lf 10268893319) (lf 12819325111) (lf 1941613) (lf 105565330604086)) (node (lf 125905692598437) (lf 14966989007) (lf 2056419) (lf 125905692598437))) (node (node (lf 11074084997) (lf 16040452239) (lf 136903762026649) (lf 3195163)) (node (lf 3422740499) (lf 1107989974220161190) (lf 6913040483) (lf 3342701)) (node (lf 18143619768329) (lf 125908377247941) (lf 139104396091597) (lf 136352327729216)) (node (lf 56628540203047) (lf 12396644407632502292496) (lf 140754200477928) (lf 56628540203047))) (node (node (lf 11208302727) (lf 106114751783081) (lf 68725718605909) (lf 3260715)) (node (lf 10182836929063844724740) (lf 16845856923) (lf 1062975421309026468) (lf 131951059927056)) (node (lf 1794203) (lf 647245) (lf 132507191861423) (lf 138552693194836)) (node (lf 1384489) (lf 5839151123) (lf 8389607532) (lf 1384489))) (node (node (lf 9740061028098481635332) (lf 1466419) (lf 123709890928845) (lf 3260741)) (node (lf 14295670933) (lf 2072749) (lf 9076870068535266164902) (lf 1376296)) (node (lf 53330676293657) (lf 14832771277) (lf 9445818464107210014896) (lf 138555109113976)) (node (lf 163831125229612) (lf 121510599237829) (lf 141304224686273) (lf 163831125229612)))) (node (node (node (lf 1204357) (lf 7449485359) (lf 9076798002144061571222) (lf 3178761)) (node (lf 26940249612297) (lf 34638307680295) (lf 6510313552) (lf 3195229)) (node (lf 118207768879239) (lf 35738356162593) (lf 68727060930637) (lf 123157516910646)) (node (lf 125906229502117) (lf 16040714439) (lf 1859763) (lf 125906229502117))) (node (node (lf 11074183301) (lf 62125695688745) (lf 1117012018962530456) (lf 3178789)) (node (lf 14161207443) (lf 9076653868811560468630) (lf 59930162520101) (lf 3285391)) (node (lf 17593863946248) (lf 116561924366468) (lf 1135039063399170220) (lf 1835104)) (node (lf 10847144912193109417990) (lf 132505178595473) (lf 2056315) (lf 10847144912193109417990))) (node (node (lf 11208417415) (lf 132504104607919) (lf 68725718556749) (lf 3211569)) (node (lf 117108257235091) (lf 1532085) (lf 61029808136231) (lf 1245208)) (node (lf 1810587) (lf 1695949) (lf 1974385) (lf 131955757547606)) (node (lf 26940786647049) (lf 14295916691) (lf 16980599021) (lf 26940786647049))) (node (node (lf 84122371432581) (lf 3959873587) (lf 15101305037) (lf 3227975)) (node (lf 47830433718291) (lf 4362592315) (lf 128108608659625) (lf 126455112319016)) (node (lf 29140078370853) (lf 15906480325) (lf 9445818463007429755056) (lf 29140078370853)) (node (lf 1417261) (lf 972894631594852500) (lf 141303956119745) (lf 1417261)))) (node (node (node (lf 1409359877) (lf 11879702695) (lf 123709622509781) (lf 3178773)) (node (lf 936828446616682632) (lf 34088551858214) (lf 141302345490649) (lf 3342685)) (node (lf 118209782145171) (lf 4362469408) (lf 68726792429613) (lf 136351656640566)) (node (lf 1026915284316102788) (lf 8781650092566125265038) (lf 16712130775) (lf 1026915284316102788))) (node (node (lf 1543577607) (lf 62125695672361) (lf 549489738181656602) (lf 3162407)) (node (lf 1220629) (lf 3959840795) (lf 59380406698020) (lf 3187075)) (node (lf 118757524684948) (lf 56630687883271) (lf 7584211023) (lf 2031736)) (node (lf 127005875314855) (lf 132506252353681) (lf 1007707) (lf 127005875314855))) (node (node (lf 1122313) (lf 132503030833321) (lf 12839492372788973043788) (lf 3309875)) (node (lf 10268876933) (lf 1581237) (lf 60480052314150) (lf 125354526933016)) (node (lf 104463940632718) (lf 1679437) (lf 62129789829168) (lf 131956428636256)) (node (lf 26391030824968) (lf 1744981) (lf 999534) (lf 26391030824968))) (node (node (lf 756683911430455428) (lf 12148170899) (lf 16980353237) (lf 3195211)) (node (lf 47832446984211) (lf 4228341815) (lf 136905372803301) (lf 105565196386356)) (node (lf 55528088969221) (lf 1695823) (lf 811091) (lf 55528088969221)) (node (lf 7315234853) (lf 47834326425623) (lf 1157563658807279808) (lf 7315234853)))) (node (node (node (lf 2483200005) (lf 11745419407) (lf 123709622509721) (lf 3227927)) (node (lf 1543675923) (lf 105015642841255) (lf 1153045214564942032) (lf 3342691)) (node (lf 118209782145159) (lf 55531042086981) (lf 13429788191944442740780) (lf 117660629778496)) (node (lf 56628003282983) (lf 62128917192781) (lf 16577650871) (lf 56628003282983))) (node (node (lf 4764917767) (lf 62126769446953) (lf 9224371956933029675162) (lf 3326247)) (node (lf 29138736029701) (lf 12819325107) (lf 128108474179749) (lf 1179664)) (node (lf 155035032051730) (lf 118211393151111) (lf 7449731119) (lf 125358553464916)) (node (lf 127005338427527) (lf 5839167571) (lf 16846119099) (lf 127005338427527))) (node (node (lf 22541666164741) (lf 106114751733905) (lf 15101305051) (lf 3350935)) (node (lf 117108257235077) (lf 2072769) (lf 9076870068535266394310) (lf 138548666662936)) (node (lf 122058542596238) (lf 6241755205) (lf 141303419363505) (lf 131956697071716)) (node (lf 1044931881915957384) (lf 50583239802900) (lf 141304224751857) (lf 1044931881915957384))) (node (node (lf 13758505101) (lf 1482805) (lf 123710025162959) (lf 3342667)) (node (lf 10256777044238822162438) (lf 12953575611) (lf 1080992019110461608) (lf 123157382692916)) (node (lf 10773348923201055662084) (lf 5302181903) (lf 2056439) (lf 10773348923201055662084)) (node (lf 1417381) (lf 5839044630) (lf 3195139) (lf 1417381))))) (node (node (node (node (lf 155653) (lf 1433647) (lf 122609976533143) (lf 3318163)) (node (lf 13892722831) (lf 3557064724) (lf 1008928926708973774) (lf 3342673)) (node (lf 12282175639) (lf 12819292335) (lf 68727060930661) (lf 1490998)) (node (lf 99517145063557) (lf 16040730831) (lf 2056403) (lf 99517145063557))) (node (node (lf 13221568645) (lf 8781505959783715618958) (lf 136904298930329) (lf 3277083)) (node (lf 5570224147) (lf 1107989974220161174) (lf 194620404039779) (lf 3162479)) (node (lf 18143619751945) (lf 117111747289221) (lf 139104127590605) (lf 138551351017536)) (node (lf 56628540137479) (lf 12396716465226540220432) (lf 140754200477912) (lf 56628540137479))) (node (node (lf 13355786375) (lf 97318524493969) (lf 53332555767885) (lf 3309867)) (node (lf 10182981044251920580612) (lf 12953542837) (lf 1892455) (lf 136349106503696)) (node (lf 10403094669) (lf 745549) (lf 131407143362735) (lf 123159664394326)) (node (lf 26940786663461) (lf 12470404365078758055954) (lf 8389607516) (lf 26940786663461))) (node (node (lf 84122371432583) (lf 3691421747) (lf 139103322218709) (lf 3342661)) (node (lf 117110136283269) (lf 1135012671697354924) (lf 9076870067985174806694) (lf 116559507521576)) (node (lf 53330676293649) (lf 15906513101) (lf 8892402629997261095088) (lf 53330676293649)) (node (lf 1433773) (lf 119311307415701) (lf 141304224555201) (lf 1433773)))) (node (node (node (lf 1204359) (lf 4228243495) (lf 9076770979996205891734) (lf 3211529)) (node (lf 44532435656713) (lf 34638307680279) (lf 6510313504) (lf 3244381)) (node (lf 118209782161559) (lf 4362584112) (lf 68727060930605) (lf 125356540198966)) (node (lf 125905692565637) (lf 13893165199) (lf 1728691) (lf 125905692565637))) (node (node (lf 13221666949) (lf 35737416622097) (lf 1117015867454570648) (lf 3227941)) (node (lf 12013756563) (lf 1531963) (lf 55531981545509) (lf 3309935)) (node (lf 17593863929864) (lf 125358017388676) (lf 1957999) (lf 1867876)) (node (lf 100617059377319) (lf 132506252353741) (lf 1024123) (lf 100617059377319))) (node (node (lf 13355901063) (lf 132503030849681) (lf 12839366271999406669900) (lf 3244337)) (node (lf 12147925139) (lf 16980074677) (lf 60480052543558) (lf 116558433779736)) (node (lf 120956615032972) (lf 1794253) (lf 62129856946225) (lf 138552827412566)) (node (lf 26391030841380) (lf 14698602707) (lf 141304224653533) (lf 26391030841380))) (node (node (lf 92918464454789) (lf 3691405331) (lf 16980386013) (lf 3293511)) (node (lf 30238247673863) (lf 35738356211759) (lf 136905372803303) (lf 131952670539816)) (node (lf 55528357437477) (lf 13758931085) (lf 1007715) (lf 55528357437477)) (node (lf 3288703013) (lf 990909030104334484) (lf 141303419248833) (lf 3288703013)))) (node (node (node (lf 2483101701) (lf 12819243183) (lf 136903762043093) (lf 3227925)) (node (lf 936845489248256140) (lf 34088551858198) (lf 9445746397716005191888) (lf 3318163)) (node (lf 12282159239) (lf 17248559295) (lf 13429788193594314358860) (lf 138550679928886)) (node (lf 1026919682631049348) (lf 1712209) (lf 16712130743) (lf 1026919682631049348))) (node (node (lf 2617319431) (lf 35737416605713) (lf 14832853203) (lf 3211559)) (node (lf 29138736029715) (lf 1564859) (lf 55531914428452) (lf 3219847)) (node (lf 972861642219094152) (lf 1468220762757849094) (lf 7584210991) (lf 2064508)) (node (lf 127004935774343) (lf 1080987069898670284) (lf 1007675) (lf 127004935774343))) (node (node (lf 13745036271623) (lf 106114751766673) (lf 12839492374438441812044) (lf 3211583)) (node (lf 12147957909) (lf 16980123829) (lf 128108608413863) (lf 126454038577176)) (node (lf 122056126677134) (lf 5436448837) (lf 62129789599792) (lf 136354475212896)) (node (lf 1044931881915957412) (lf 51132995624981) (lf 8188182590) (lf 1044931881915957412))) (node (node (lf 756688309476966532) (lf 12550856883) (lf 16980353229) (lf 3244363)) (node (lf 47832446984199) (lf 4228309039) (lf 132506789388457) (lf 1474612)) (node (lf 29140078338053) (lf 5436465223) (lf 811059) (lf 29140078338053)) (node (lf 486415151055273996) (lf 5839142982) (lf 1157561459784024256) (lf 486415151055273996)))) (node (node (node (lf 4630683653) (lf 16040452263) (lf 136903762043033) (lf 3277079)) (node (lf 1812111379) (lf 100617327796375) (lf 1153045214564909264) (lf 3178861)) (node (lf 1253401) (lf 55531042021381) (lf 139104396091621) (lf 123158187999296)) (node (lf 30239321546759) (lf 53331750395921) (lf 2039929) (lf 30239321546759))) (node (node (lf 4765048839) (lf 62125695639569) (lf 1810525) (lf 3162411)) (node (lf 46730922074117) (lf 12819325083) (lf 1062977070778040516) (lf 116557896908816)) (node (lf 155037179789339) (lf 127008023044231) (lf 13503521126143398363182) (lf 126458065109076)) (node (lf 127005875298439) (lf 6107603027) (lf 138555311210682) (lf 127005875298439))) (node (node (lf 22541666230281) (lf 132504104607913) (lf 139103053766869) (lf 3178821)) (node (lf 117110136316053) (lf 1482925) (lf 9076870068535266394278) (lf 98967321215016)) (node (lf 999903581216882830) (lf 7315497029) (lf 132507057856721) (lf 138553766936676)) (node (lf 1044931881915941000) (lf 46734747664404) (lf 141304224751841) (lf 1044931881915941000))) (node (node (lf 918828891648401540) (lf 29140480991253) (lf 15101321431) (lf 3178833)) (node (lf 10268893331) (lf 106115691372719) (lf 1117020816129425576) (lf 126455917625396)) (node (lf 10773348927599370608644) (lf 7449731087) (lf 2023651) (lf 10773348927599370608644)) (node (lf 11611185293) (lf 119311441748167) (lf 3227907) (lf 11611185293))))) (node (node (node (node (lf 141838207991812) (lf 3288719399) (lf 9076798002144061571270) (lf 3326211)) (node (lf 11745222791) (lf 99517749035156) (lf 1843297) (lf 3162451)) (node (lf 14429659287) (lf 864796144299327662) (lf 62129722662989) (lf 116560447045686)) (node (lf 125906229469349) (lf 14027448463) (lf 2056371) (lf 125906229469349))) (node (node (lf 11074117765) (lf 1450033) (lf 1117015867454570708) (lf 3211553)) (node (lf 3025491222364862709779) (lf 1107986125593821334) (lf 15504023779) (lf 3211631)) (node (lf 17593863946260) (lf 125907840311429) (lf 139104127590573) (lf 1736788)) (node (lf 10846928735012546469894) (lf 132506252353743) (lf 136905708339416) (lf 10846928735012546469894))) (node (node (lf 11208351879) (lf 132503030849705) (lf 68725987057749) (lf 3326251)) (node (lf 10182981059645083369476) (lf 1581243) (lf 61029808365639) (lf 100065759117336)) (node (lf 1269909) (lf 745551) (lf 131957436039342) (lf 125358687682646)) (node (lf 22542605918217) (lf 14430150867) (lf 8389492828) (lf 22542605918217))) (node (node (lf 92918464454791) (lf 3959857203) (lf 15101305045) (lf 3162439)) (node (lf 1237015) (lf 1564735) (lf 132506789404901) (lf 123156577386536)) (node (lf 1297071879269580816) (lf 14027432077) (lf 9445818464107209818288) (lf 1297071879269580816)) (node (lf 1532077) (lf 990910679573217476) (lf 141303956250849) (lf 1532077)))) (node (node (node (lf 9798992004) (lf 7449468967) (lf 9076798002144061472918) (lf 3293449)) (node (lf 2951695233922430500872) (lf 30239992635415) (lf 6510215200) (lf 3277149)) (node (lf 12282159251) (lf 4362584096) (lf 62129722466349) (lf 126456051843126)) (node (lf 125906229436549) (lf 16040845519) (lf 1126035161941164210) (lf 125906229436549))) (node (node (lf 13221798021) (lf 62126769446959) (lf 6241869907) (lf 3309861)) (node (lf 14161240211) (lf 4228341811) (lf 59930162274341) (lf 3342703)) (node (lf 84122707067016) (lf 1630279) (lf 7584211047) (lf 1884262)) (node (lf 127005338443943) (lf 123709085556881) (lf 8389615707) (lf 127005338443943))) (node (node (lf 13356032135) (lf 106114751766697) (lf 12839492374438441861204) (lf 3162419)) (node (lf 14295408787) (lf 2072763) (lf 60480052543526) (lf 117657945423896)) (node (lf 10403111055) (lf 1794255) (lf 62129856716849) (lf 125359358771296)) (node (lf 22542538801160) (lf 14430134419) (lf 1153060609606910172) (lf 22542538801160))) (node (node (lf 92919001325701) (lf 11289668611578937106450) (lf 139103053717709) (lf 3342663)) (node (lf 47830433718279) (lf 4362592311) (lf 132506789404841) (lf 138549740404776)) (node (lf 29139809902597) (lf 15906611405) (lf 1007699) (lf 29139809902597)) (node (lf 7315267629) (lf 990910679573102740) (lf 1157563659344281824) (lf 7315267629)))) (node (node (node (lf 4630585349) (lf 16040468655) (lf 119311441764505) (lf 3277077)) (node (lf 936845489248256136) (lf 30239925518358) (lf 1013431976714764496) (lf 3162467)) (node (lf 14429642887) (lf 140750441922736) (lf 13429734148748914294828) (lf 1572928)) (node (lf 1368103) (lf 62128917192783) (lf 16577781975) (lf 1368103))) (node (node (lf 4764803079) (lf 62126769446957) (lf 14967070875) (lf 3227943)) (node (lf 46730922074131) (lf 1532059) (lf 59380406452260) (lf 83572547584016)) (node (lf 118757524684936) (lf 1468229558850871302) (lf 7449927759) (lf 117661971955796)) (node (lf 100617059360903) (lf 1080978823360118928) (lf 16980599003) (lf 100617059360903))) (node (node (lf 22541666164743) (lf 132504104607917) (lf 123709890978005) (lf 3277119)) (node (lf 14295441557) (lf 1581229) (lf 127008828350631) (lf 131951596797976)) (node (lf 122058542629014) (lf 6241787981) (lf 62129655382064) (lf 138553498501216)) (node (lf 8560081976655523119240) (lf 51132995510293) (lf 999486) (lf 8560081976655523119240))) (node (node (lf 9731940485) (lf 12282388627) (lf 123710025195735) (lf 3260747)) (node (lf 10256632912558071889926) (lf 11732417495893935570990) (lf 136904835899561) (lf 116560312827956)) (node (lf 55528894341157) (lf 7449747535) (lf 679987) (lf 55528894341157)) (node (lf 11879686309) (lf 5839142934) (lf 3162371) (lf 11879686309)))) (node (node (node (lf 4630814725) (lf 12819226767) (lf 136904298930389) (lf 3293463)) (node (lf 5570207763) (lf 135802505322663) (lf 1153045214430691536) (lf 3195245)) (node (lf 18143619768341) (lf 1459212463857246212) (lf 132507057823949) (lf 125357211287616)) (node (lf 56628540153895) (lf 62127843418129) (lf 141303956185305) (lf 56628540153895))) (node (node (lf 2582715319200744800263) (lf 62126769446929) (lf 53332555817045) (lf 3195179)) (node (lf 46732801155093) (lf 16845889723) (lf 1062977070778040484) (lf 117657408552976)) (node (lf 1269907) (lf 117661570228358) (lf 132507192058063) (lf 131955623329876)) (node (lf 819750800968704134) (lf 5704933395) (lf 2072701) (lf 819750800968704134))) (node (node (lf 9739988966106397196292) (lf 132503030800529) (lf 14832853205) (lf 3195205)) (node (lf 12147925125) (lf 16980025517) (lf 8781695141208057757862) (lf 100066832859176)) (node (lf 35736342700049) (lf 7315628109) (lf 132507057660081) (lf 138553901154406)) (node (lf 385069) (lf 50583239688212) (lf 141304224751809) (lf 385069))) (node (node (lf 9731956871) (lf 3557179428) (lf 15101321423) (lf 3211601)) (node (lf 100615582834835) (lf 12953575607) (lf 1117024664621465768) (lf 131953475846196)) (node (lf 99517413531813) (lf 495439944778039310) (lf 2023635) (lf 99517413531813)) (node (lf 15906218149) (lf 119311441748119) (lf 3252619) (lf 15906218149))))) (node (node (node (node (lf 1106053) (lf 4228259887) (lf 8191327264458147414166) (lf 3350935)) (node (lf 13892968591) (lf 1499191) (lf 53332555735073) (lf 3178845)) (node (lf 100615582834823) (lf 1581121) (lf 62129722662957) (lf 117659958689846)) (node (lf 125905424130181) (lf 14966972615) (lf 1859795) (lf 125905424130181))) (node (node (lf 13221601413) (lf 35737416622121) (lf 1008925627905638552) (lf 3244321)) (node (lf 10134659219) (lf 1107989974220062870) (lf 1876069) (lf 3244399)) (node (lf 13745371906056) (lf 125908377182341) (lf 1080994217999302828) (lf 1753174)) (node (lf 10847144907794660253702) (lf 123709085573265) (lf 140754200363224) (lf 10847144907794660253702))) (node (node (lf 13355835527) (lf 106114751783057) (lf 68725987057741) (lf 3178801)) (node (lf 10268876947) (lf 16980123835) (lf 56631493189671) (lf 105563317338136)) (node (lf 1269901) (lf 181425459019852) (lf 131407076245678) (lf 126458199326806)) (node (lf 26940786663433) (lf 14698586323) (lf 141304224768237) (lf 26940786663433))) (node (node (lf 92919001325703) (lf 3557187603) (lf 139103322218701) (lf 3211591)) (node (lf 30238247673875) (lf 35738356244535) (lf 136904835916005) (lf 125355600674856)) (node (lf 1351717) (lf 14832738501) (lf 9445818464106941382832) (lf 1351717)) (node (lf 12483674284) (lf 990910679573217428) (lf 141303956250817) (lf 12483674284)))) (node (node (node (lf 1089541) (lf 7449600047) (lf 9076798001593970114710) (lf 3326217)) (node (lf 792713258540826760) (lf 34638307581975) (lf 53332488618016) (lf 3293533)) (node (lf 14429642899) (lf 35738289045536) (lf 68726792429645) (lf 131953610063926)) (node (lf 810742502202318980) (lf 16040714383) (lf 16712130791) (lf 810742502202318980))) (node (node (lf 1105927) (lf 35737416605737) (lf 8255152219) (lf 3326245)) (node (lf 7748434236364146507923) (lf 4228341787) (lf 59380406698052) (lf 3252619)) (node (lf 972861642219094152) (lf 56630687948871) (lf 62129856897103) (lf 1966192)) (node (lf 100616656707719) (lf 132505178579089) (lf 8389615675) (lf 100616656707719))) (node (node (lf 7305658333200028598407) (lf 97318390276241) (lf 12839492374438441861196) (lf 3227955)) (node (lf 117110136283283) (lf 12953493677) (lf 56631426072614) (lf 123155503644696)) (node (lf 14966546583) (lf 14631420108) (lf 62129789829200) (lf 126458870415456)) (node (lf 26391030841352) (lf 981902380739747986) (lf 8255299647) (lf 26391030841352))) (node (node (lf 92919001391241) (lf 12282405043) (lf 14832804045) (lf 3162443)) (node (lf 47832447000599) (lf 4362592303) (lf 136904835915945) (lf 100067638165556)) (node (lf 55528894308389) (lf 15906480269) (lf 1007667) (lf 55528894308389)) (node (lf 3020201997) (lf 1761367) (lf 1157563659344281792) (lf 3020201997)))) (node (node (node (lf 4630618117) (lf 12819226791) (lf 136904298930391) (lf 3211543)) (node (lf 936845489248239752) (lf 34088551759894) (lf 1153045214564942040) (lf 3309923)) (node (lf 14429905047) (lf 1613893) (lf 13429788193594314162220) (lf 116561118134336)) (node (lf 30239724216359) (lf 53331750412305) (lf 16577781943) (lf 30239724216359))) (node (node (lf 2617434119) (lf 35737416572945) (lf 16846119067) (lf 3309863)) (node (lf 46732801122323) (lf 2056379) (lf 130307766132933) (lf 100065222246416)) (node (lf 118757524668552) (lf 127008023109831) (lf 7449927727) (lf 123159530176596)) (node (lf 127005875364007) (lf 1728595) (lf 16980598971) (lf 127005875364007))) (node (node (lf 13745036271621) (lf 132503030833297) (lf 139103322218715) (lf 3326271)) (node (lf 99516071190661) (lf 16980123821) (lf 131407143297191) (lf 136349643374616)) (node (lf 122058542629006) (lf 7315529805) (lf 132507192107217) (lf 126459138850916)) (node (lf 1044928033423917192) (lf 50583239802948) (lf 901182) (lf 1044928033423917192))) (node (node (lf 11611021453) (lf 837769598330101906) (lf 15101321435) (lf 3293515)) (node (lf 10256777027746147745798) (lf 106115691405495) (lf 136905372803241) (lf 117659824472116)) (node (lf 55528894275589) (lf 7449731143) (lf 67076786634802) (lf 55528894275589)) (node (lf 1450157) (lf 47834259308566) (lf 3187075) (lf 1450157)))) (node (node (node (lf 10000343173) (lf 16040583343) (lf 123709622493337) (lf 3326231)) (node (lf 1812127763) (lf 855784546461073558) (lf 1859683) (lf 3309933)) (node (lf 13745439023113) (lf 1459221259950268420) (lf 132507057823917) (lf 126456722931776)) (node (lf 56627600613383) (lf 62128917192721) (lf 1153058410315186392) (lf 56627600613383))) (node (node (lf 10134560903) (lf 91882494649641645491191824) (lf 68725987057755) (lf 3244331)) (node (lf 46732801122309) (lf 12550824091) (lf 1044961022799544484) (lf 123154966773776)) (node (lf 1532059) (lf 126457663250566) (lf 132507192058031) (lf 136353669906516)) (node (lf 1035923583082487942) (lf 6107619411) (lf 68727664902236) (lf 1035923583082487942))) (node (node (lf 9740061023700435124228) (lf 132504104607889) (lf 16980353243) (lf 3227973)) (node (lf 14295408773) (lf 2072757) (lf 9076843046387410583718) (lf 105564391079976)) (node (lf 53328528744465) (lf 14027432133) (lf 9445818464107210014928) (lf 138554572243056)) (node (lf 483373) (lf 119311307530437) (lf 141304224686305) (lf 483373))) (node (node (lf 96216999387271) (lf 3557179412) (lf 14967070935) (lf 3260753)) (node (lf 118207768879251) (lf 12953575599) (lf 1117024664621449384) (lf 138550545711156)) (node (lf 95119098552453) (lf 14027448519) (lf 2023603) (lf 95119098552453)) (node (lf 1417357) (lf 122610110881991) (lf 3260675) (lf 1417357))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x323b1c32f07e5 0xa9a3b2c06300d2 0x49214fc29f0afe 0x9bc15142a7817a) (w 0x1da62d585d48ecf 0x17523b5c3b907e9 0xdac03d476d8ada 0x1dbe05e827e80f7)) (q (w 0x164002477184c6 0x65c148477380aa 0x18fc0bc81e105e6 0x17ec2fb85fd0c52) (w 0x136a3bac0050bea 0xcaa3bbc57f0b12 0xf941f3851b0056 0x1de61e385b50b9a))) (q (q (w 0xd3a3bdc56f0525 0x1dfe23e877d88ee 0x323c0c57507e9 0xf9c0158783819a) (w 0x160c1f3478587ca 0x98c14947878b9a 0x1e2e1dc83d88f13 0x1e3607d81010019)) (q (w 0x101e203857d0819 0x79a206c5790b99 0x132a17cc2f905fe 0x108439242ff8942) (w 0x1e4636487310f1f 0x1b2439884230e51 0x1e5635986708f27 0x1e5e394841f0e49)))) (q (q (q (w 0x1e6639484190e4d 0x17423cdc5990545 0x11ec204479d8b56 0x1e862b685d08f3f) (w 0x16ac2e947a387e6 0x1e9e17685d48f4b 0x1acc31047a98b56 0x93612681e68c43)) (q (w 0x1bca3d5c2630501 0x18723d6c72501b6 0x1a4c33b46038c06 0x18760f083470c86) (w 0x1cc439385910b45 0x1ec62c985a28f5f 0xde61bc837b0f45 0x19160f086070c89))) (q (q (w 0x13a3d9c1af053d 0x15cc25947b5835e 0x186635786188f6f 0xf9a3dcc52d0bad) (w 0x11bc1a747bb88e2 0x181c30f47bd88ba 0x79a3dfc0f50c3f 0x106c39347c183ea)) (q (w 0x13823e2c7310f87 0xa7a3e3c1b10b2e 0x11ec20347c98356 0x1f362d885d48f97) (w 0x1f3e2be858b0549 0x323e8c56f0ba9 0x119c24947d3818e 0x1f5622f834e88cf))))) (q (q (q (q (w 0x7823ebc57507b5 0x1db41fa46438c86 0x41c07e800c8fb3 0x1f6e19b872681fb) (w 0xa0a3eec7bd0f09 0xbb418647df82de 0x1f8e131827e8fc3 0x3643f2c0c90019)) (q (w 0x1fa606887d28fcf 0x17023f5c5ab0b85 0xf143ee47ed8b56 0x1fc617682908fdf) (w 0x120a3f9c0d1026d 0x5441c38435886a 0x16e42c647f582b2 0x1fe62ba827e8fef))) (q (q (w 0x1a923fdc0a70019 0x1e5629d83470f2a 0x1fc63f8856f0f4d 0x14a23fec6af0bf5) (w 0x1ffe25d84bf03fa 0x79a400c5bb0b19 0x19ca401c2cb05ba 0x1ff61a380050ffa)) (q (w 0x1744402c2ef0a75 0x732403c5ab0ed2 0xc9c3ff4809803a 0x2036131827c9017) (w 0xa12407c6af0ce5 0x117c21c481184de 0x16dc2c6445f8282 0x205613182909027)))) (q (q (q (w 0x205e16682e103cd 0x205a3eac4730fa9 0x5bc25948198432 0x54c15d83049037) (w 0x181c302430582b2 0x181e13880ae8c0b 0x20761eb8571095d 0xa1418081f903cd)) (q (w 0x3240fc26f0ece 0x1632410c0dd0196 0xc1c2f8482384e6 0x5bc0e54825890a) (w 0x20a613981e6904f 0x4e2415c3b907e5 0x16fa04dc3d90136 0xbb440a41398b56))) (q (q (w 0x20be0b784b4905b 0xc3a418c4130b3d 0x3bc1fc48338472 0x20de3f88702906b) (w 0x142c2e048398e2a 0x20dc41a87009077 0x20fe16a82f8907b 0xe7c2464841862a)) (q (w 0x21162c785a09087 0x18fc0f0484789a6 0x142fd85fd1093 0x17f42fd80049097) (w 0x213e0f285ba909b 0x1cba09fc13f02a9 0x20ca428c72b0a06 0x1cbc0b0883385da)))))) (q (q (q (q (q (w 0x214e37087150e06 0x63a3fbc3cb0fed 0x19143564855805a 0x2166280856290af) (w 0x1b8242dc35b0b7d 0x584186485d8362 0x218641482a290bf 0x11143f54863836e)) (q (w 0x219e42e870290cb 0x9cc434c2bd0b19 0x21ae0db81e710c6 0x1eaa436c1ad03cd) (w 0x179c38a486f817a 0x21ce1b4832890e3 0x2f443ac56f04fd 0x15ac25748778b86))) (q (q (w 0x19ce339834690f3 0x79a161c2c303cd 0xca243dc2db0592 0x8e4413487d805a) (w 0x1cbc379872b10ff 0x20cc38148818dc2 0xa02419c6e10e5e 0x9bc3798883817a)) (q (w 0x22160b3826110a6 0xa8c443c2e5061d 0x1c5437082390b1e 0x1c540b0888510a6) (w 0x1ca442c5d90bba 0x100444240738042 0x1b24423858f0b4a 0x211c2ec872f09a6)))) (q (q (q (w 0x9c440981e6910b 0x21bc379417d82fa 0x340be82718e06 0x59c26a804d0b1e) (w 0x9c20bec1ad0362 0x22140d8817d0306 0x163c0b385a507f6 0x1cba0bec6c909a6)) (q (w 0x6b440b42718bb2 0x22162ee85a09027 0x163415f82b902b5 0x2ac13b415b8b6e) (w 0x17dc304805e8157 0x1ae2444c0050bea 0x1524429488b873e 0x223629284bc90a7))) (q (q (w 0x6dc0f387671102 0x6542c7815b10a6 0x16920adc7150a92 0x5f426a815b07f6) (w 0x134c3648813110a 0x20ca0adc8190b1e 0xffc2d2417d822e 0x15240be888702b6)) (q (w 0x221438a823902c2 0x1b842c784d30d92 0x17642d0415b9026 0x134c2c7872f02fb) (w 0x17d4002415b82b6 0x56c39943fb8bee 0x109c2d2415b90ca 0x17d607283f887ff))))) (q (q (q (q (w 0x134c242858f07fd 0xbd20adc15b07a2 0x19c435983ff8ca6 0x5041a745f7868e) (w 0x14ec17488569033 0x20ce2e885d5041e 0x1dcc429c0b90255 0x18fc2fe85fb000a)) (q (w 0x17ee0b086f303c2 0x1c122fec37f0679 0x104c393463f8fe2 0x98c14a47738e4a) (w 0x56e0ad87249103 0x2216236845b069d 0x1db417482ef0bf5 0x17ee07680e907e6))) (q (q (w 0xedc2fd81e910d5 0x135419683f307f2 0xcb42fa81b10dc2 0x221e2ee87148bf7) (w 0x163c20987270bf6 0x1694364884702b6 0x1c9a2fdc4d30b1e 0x1342388785078a)) (q (w 0x56c0ca832d107a 0x1b2442385dd0bf6 0x1c0441a87188f0b 0x17ec3c28413106e) (w 0x17743648195065a 0x20e22fdc15b108e 0x17740ca8803036e 0x12fa2fdc8470bf6)))) (q (q (q (w 0x15d41fb4785864e 0xcdc20987ee9073 0xb400647ef809a 0x223e0b781cc907b) (w 0xf14209804d0fb9 0x1fbe3f7815a8fbb 0x1f6c448c04d0679 0xcb436487ef106a)) (q (w 0x15bc2e147ef8e06 0x224244ac27f1127 0xbf43fa47dd8fba 0xcb41fc87da9123) (w 0xcf41c5889101ca 0x16942098485009a 0x1fbc0ad84d30b1e 0x95e12b80928fb7))) (q (q (w 0xfb23edc7db0e29 0x17ec39947ef864e 0x160c427886a9123 0x21ae057800c909f) (w 0x163244bc7eb1121 0x201a44cc3c904ea 0xd1c33886b30d4a 0x20942a483710986)) (q (w 0x224444b8447087e 0x4f405745fb8bf6 0x9d4412c0cd100f 0x17ec3ed48918792) (w 0x56e0ad87dd108e 0xf3a2fdc5010271 0x106c2d240ad815a 0x56c269858f0fb7))))))) (q (q (q (q (q (q (w 0x211e03480908fbb 0x1cca44bc3cf0b19 0x4b244dc1b7102e 0x10842d2489d81ca) (w 0x228642a84ba913f 0x20de44d8195106d 0x163c41b88870b41 0x225a41bc73309a6)) (q (w 0x54c3fa813d0532 0x1632427c38b109e 0xaec05585bb015a 0xcf2055c7f502a6) (w 0x215c29d40ad870e 0xd341c3884e8577 0x227c2d2841b067a 0x1354269804d0b1e))) (q (q (w 0x20dc2de815b090a 0xd341c580aa909f 0x227c2d2841b067a 0x2ae13c8485009a) (w 0xe1c02687db0679 0x134c2c7884f0156 0x20dc2de815b09aa 0x213e1e284088157)) (q (w 0x56c269858f113d 0x9de13b8800912f 0xafe16082bf0b19 0xafc0ab82b910d1) (w 0x40c07d83cf04ee 0x106c19e834d0716 0x1342c788970b4a 0x16f40ad84d509a6)))) (q (q (q (w 0x55e0558279106e 0x55c02684030159 0x1d442340ab8156 0x55e15a82e2815b) (w 0x1bd413bc32d1055 0x163c269815b113e 0x2ae05587dd0dee 0x1c6215ac2cf0585)) (q (w 0x2ac13b82b985a2 0xb4438b42778fba 0x134c055889f04ee 0x18fa13bc15b0b1e) (w 0x9dc43d8195036e 0x163c26980ab113e 0x17ec2b1415b82b6 0x84418385bd0be2))) (q (q (w 0xdfc13b815b088a 0x135c24287dd067a 0x21ec41b804d09a6 0xb540f340ab8156) (w 0x40c151415b858a 0x134c055884484ef 0xb0618b83ec8157 0x12c2161c37f0929)) (q (w 0xb3e14082c58ae6 0x132a171c4130b49 0x252201c3f70ae2 0x14b42e844d58102) (w 0x18fe20e85a28bf7 0x163c27585e50b41 0x139c25284de8deb 0xbec0f346f78b1e))))) (q (q (q (q (w 0x11e420247dd85ee 0xf2c23a84049003 0x211e1e6840a906f 0x1ae2434c1110019) (w 0x1284266489780b6 0x1976359865c9137 0x228e025804d0549 0x1872452c3890a89)) (q (w 0x136a453c5350a6e 0x8414248a9894a 0x132a455c0d7026e 0xbec0ad48ad8a5a) (w 0x9240ad48af862a 0x1542459c8af1163 0x11ec24d48b58a5a 0xe9423c849a916f))) (q (q (w 0x22ee234849c9173 0x138a45ec5030b81 0x230629588bf865a 0x230e20584d30549) (w 0x7e09a801f0261 0x23162c784e70b49 0x1794463c4eb0b4d 0x232e04082229193)) (q (w 0x213a466c1b70541 0x84c3e0484f8822 0x233e06d83e88f83 0x12468c3630939) (w 0x2040ac46058c0a 0x23560c6828491a7 0x9bc3b382170549 0x235e2cb88cc842f)))) (q (q (q (w 0xa1246cc5970ecd 0xb9414f48db83f2 0x237e2eb88dd832a 0x238611c82370d81) (w 0xc0c14f821902b1 0x2396108829e91c7 0x207a473c4a1099d 0x8ec35c481f842e)) (q (w 0xbe418a48e98e5e 0x23ae23183e685f3 0x23b616b82c703cd 0xc52477c4a509b1) (w 0xfa2472c2fb11ca 0xbf414f48f18046 0x23d6081813091e7 0xc7c1a3880f0cbd))) (q (q (w 0x17342c084c0901f 0x1ee013807a91ef 0x20c247cc5930ecd 0x164c2d048318b22) (w 0xb8e2c882e291f7 0x218a13bc59304ed 0x180400248638b2e 0x17e62fc80048c03)) (q (w 0x782002c5ff0009 0x18f40f045ff8c76 0x78632081e08c77 0x9b231ec64f04d9) (w 0x193413646418ca2 0x1936337834684db 0xd1a327c671068d 0x19dc1a346518cea)))))) (q (q (q (q (q (w 0xd1e33c83468cdf 0x128a1e1c6850785 0x1a5c25146718d32 0x128e34a84a28ceb) (w 0x1992318c6b10c61 0x1ac435146658d62 0x17fe35885fe8cef 0x1932136c6b104d9)) (q (w 0x1ac41e1464d8d62 0x128e35884a28787 0x1a7233cc6b30d11 0x1acc2fc46858d66) (w 0x18ee359863a8bf3 0x184a327c6b30c9d 0x1abc31546138d5e 0x18d635786348c57))) (q (q (w 0x19a232fc6af0cbd 0x1abc31e46698d5e 0x198635486608c7b 0x1233fc6a90cfd) (w 0x1aa40f040058d52 0x1946354865083c3 0x19aa306c6930c19 0x1a4c340466b8d26)) (q (w 0x1a26349868e8d03 0x19ba300c6930c01 0x196432b466f8d26 0x18be32c862e8caf) (w 0x183a31cc6590c71 0x218c14f460f8cb2 0xd2e1a587788cb3 0x9f2167c16f059d)))) (q (q (q (w 0x212a347c16f0f6e 0x5b4349c26704ca 0x64234ac28304fe 0x1a5e14288db0042) (w 0x137a162c2c504f9 0x1a760d886998b2e 0x1a8e29688df1135 0xda4293c2010a4d)) (q (w 0x118c354c78707da 0x7b41ad861c8d5f 0x1bea358c4b10966 0xc3a359c6fd0a5a) (w 0x60c14246fb847a 0x149e29385cc8ef3 0x9f23dbc3c90019 0xbec18a486382de))) (q (q (w 0x23f618b83ea91bf 0x23fe45e856f10c5 0xc72480c2610525 0x12bc32681710cb6) (w 0x8e418849038962 0xef41dd87fc920b 0x24261cc848e920f 0x168a485c7d704fd)) (q (w 0x212a486c5910826 0x79a487c199033e 0x2132129c253048e 0xe641a3491181ce) (w 0x24562468913872a 0x245e0e7828f024d 0xa5a48cc5b10ba1 0xd3a48dc127038e))))) (q (q (q (q (w 0x39c3fe491d8106 0x9a6134884a923f 0xe541cc890707b1 0x26c2184921890e) (w 0x188c48983bb0b62 0x248204dc1e10c8a 0x188e02c80550246 0x18042e786750aed)) (q (w 0xa2405a8551120e 0x640f8819d0336 0x188c0e881cf122e 0x121c1ca83990136) (w 0x117a04dc2f105e6 0xa262da847f0796 0x3e422fc0050c35 0xf6408e82928c47))) (q (q (w 0x121c2ea876d0ade 0x19bc34f8518920f 0x2d40758604922f 0x248609581290176) (w 0x248e07380b50249 0x248402c80550c09 0x248e48a89219246 0x2496073826b0525)) (q (w 0xa8a493c5b30ba9 0x1664137811705fa 0x24ae21e848a9253 0x24b625581a90395) (w 0x2422497c5750525 0x1430a49098886 0x12c40b8831c9263 0x1a1c2284933895e)))) (q (q (q (w 0x11fc1a749358c9a 0x128445649378902 0x24e62568554915b 0xa5249dc56f0521) (w 0x66c134493d8336 0x246c14b82930176 0x16cc17a4269924a 0x24fe03b808e9237)) (q (w 0x250638e89290e15 0x2442491c92b1245 0x250e14a891181d6 0xa2c13580c5024d) (w 0x184c0e681711286 0xa2e222813884d7 0x1ce4309c5ab1179 0x140c14549458e82))) (q (q (w 0x1c8c38e87170517 0x251e16f823905a2 0x241a4a4c5030b89 0x250422284890136) (w 0x26e39983070516 0x241e49189290e25 0xf641eb80bb063d 0x248433189150776)) (q (w 0x123c1cc828b1282 0xb7c04d8907088a 0x240a04dc307128e 0x1c921ddc56b0b5a) (w 0x584188409b8136 0x1c72483c7231207 0x111424581610516 0x240c38b4907920e)))))))) (q (q (q (q (q (q (q (w 0xb7c4a3809b120e 0x12bc2b588bc8137 0xf1407083eb062e 0x140c2e2843b0a06) (w 0x26c16f872b0e66 0xe641dd88bc8137 0xe662818555072a 0xae21ddc5af0b85)) (q (w 0xa2c1cc42b98472 0x26c3a2874b0572 0x454006409b85be 0x46443442b9821e) (w 0x1924178863a8733 0x9a60f6823f04d2 0x171610382090ba5 0x21a610382090bad))) (q (q (w 0x732483c64f0cf9 0x248602a8129006e 0x8fc28b86850c91 0x24a60f683571247) (w 0x2506326869b0a2d 0x25024a3c0590399 0x24ec2e2494183da 0x174249dc207040a)) (q (w 0x252e2b584a10a76 0x8fc0ef81eb0d62 0x253632786490d4a 0x253e11f85ff0c8d) (w 0x1cca4a8c01b0969 0x241c1d1495385be 0x145e0f68516920f 0x6c18e86050cc5)))) (q (q (q (w 0x232e18188ca92ab 0x255e09481c70529 0x21224acc01b0255 0xa5a4adc2ad0c7a) (w 0x15da103c207040a 0x257e29d895d8942 0x207628783191039 0x254a498c9310189)) (q (w 0xe426749618fd6 0x824102889a92c7 0x16405d812a92cb 0x25a625084b092cf) (w 0x18124acc05912b1 0x5c409581290132 0xdc4b1496b8392 0x15cc49484b092c7))) (q (q (w 0x4a44ab82070392 0xd4e1a9831c840f 0x12ba4b6c3570a2d 0x5c44a8496f8942) (w 0xfec4b5894692a3 0x1c8a4a3c69b0d42 0xe8a401c2b51006 0x12d24b8c3450686)) (q (w 0x11424b9c35906ba 0x1944426868d016a 0x2741e149758ce6 0xfea04ec3d3085a) (w 0xddc228803d016a 0x14ec1a0834506f6 0x49c04e85770942 0x3943b3403d8cee))))) (q (q (q (q (w 0x174417282ad007a 0x191c2d986790baa 0x5c411f894f0c92 0x16640f581c90386) (w 0x7b4491403d90d2 0x166408b82a886f7 0x2942fc43d384de 0x8fc4a78649055e)) (q (w 0x29421e813a855f 0x188432e85f9063a 0xabc0ef82f50ca6 0x16402a81230242) (w 0xb941e98195039a 0x15cc2b585710baa 0x25cc1bd84b1096a 0x21a404d815f007a))) (q (q (w 0x256c1ba895e807b 0x19dc04e85d50ba2 0x4ac32385b30132 0x72411f894f0252) (w 0x276434827903d6 0x1a9421e865d06a5 0x17441ba853b129a 0x12c425a856b12b2)) (q (w 0x21a4494809d12d2 0x200a04ec48d06aa 0x4a40728599042e 0x39c2fc40a580b6) (w 0x4a4324813b81d6 0x7ac0e48171047e 0x256448f8956855f 0x250425884b50ae6)))) (q (q (q (w 0x12ba1a9c92112e6 0x9ac2b983d504d2 0x7240938297052a 0x7ac11f864b0386) (w 0x5c411f86490276 0x197418e413b83d6 0xc7211fc53b0d4a 0xd14228868d0cc2)) (q (w 0x49c4a883d5047e 0x7320e3c295038e 0x17440e38121051e 0x12d42b9856b0baa) (w 0x25cc1bd89690962 0x4ee49d815f0276 0x174435383750a75 0x39c2b58959109a))) (q (q (w 0x25a425884b51242 0x24ec49482af040e 0x24cc1ea84ae838f 0x1ab44b6894b040f) (w 0x70c4b589470cc6 0xa3c3e6423f86aa 0x8fe11f81cd06a6 0x9a638982d30e01)) (q (w 0x26c13c813b007a 0x71c04e403d92c2 0x294134409d891a 0x294075823e814b) (w 0xe5c094812b0132 0x21a4246809d00b6 0xf601e89610136 0x1a8204ec35d1281)))))) (q (q (q (q (q (w 0x4ee28b80a58c8a 0x1742062c43d0189 0x18741ba82070ad6 0x191430a8663018a) (w 0xc34174813b03c2 0x5c4094812b0132 0x8bc11382790392 0x3160b0848d06aa)) (q (w 0x4ec04e82e90f99 0x25a42b58832838f 0x12c20e3c1c70962 0x1744174856b0276) (w 0xd540e383750bae 0x258404d848d018a 0xf4117822702c2 0x26e1748926807b))) (q (q (w 0x258a062c35d095d 0xf141f541c78942 0x81e28085cc8393 0x174211fc2d10e29) (w 0x1702134c48d06ea 0xba4186426b8a22 0xc76134861d055f 0x10fc223823f02c2)) (q (w 0xd4e2d5826b0b8a 0x17021bdc4a90aed 0xd4c01e43d390f2 0xaa201ec72b12c2) (w 0x640e64353836e 0x2d405183d8896b 0x5c402c81d08a2f 0x8fc01e83108c2b)))) (q (q (q (w 0x188616f8722807b 0xf416881610e29 0x191e17285d4807b 0x24a324c5b30ba5) (w 0xe42325c0830752 0x20c1d4853d066e 0x1a7c28a43918902 0xf439346618cde)) (q (w 0x89c1178642807b 0x14fc0db84da8cef 0x200e04d861c8d4b 0x1742180c30103cd) (w 0x1d404948798a56 0xfa41b3832a923f 0x14fc270492187ce 0xf1420983e69247))) (q (q (w 0x24ce222848a9253 0x1cca1cdc39b091d 0x9240f3448f85a6 0x10ec09c424984aa) (w 0x24ee125809284ab 0x137c26c821b0379 0x226c0e18550837b 0xf3400649418962)) (q (w 0x92c0408092928f 0x233618188cc8127 0x25024a5c07d011d 0x324a0c4a10a5a) (w 0x684148494d80ea 0x24440d18294929f 0x68e32188490c02 0x12341ba83730995))))) (q (q (q (q (w 0x194035800c92a3 0x2566119831092af 0xf7618d80bb07b9 0x11844afc455069d) (w 0x164420d85a292c3 0x17fc34d851492d7 0x1430d80f48bff 0x25b6296879c800b)) (q (w 0x15424b9c5db0b45 0x177c2e649778a06 0x25ee020800c92f3 0x25f6211859312e5) (w 0x17324bfc46307d9 0x92446f49818a36 0x32124c2c711da 0x4143cf4983827a))) (q (q (w 0x6d414f479f8832 0x86c26b81be930b 0x17841244987809a 0x178604081508493) (w 0x324c4c5dd0b45 0x17642d1406380c6 0x42c3e7840a9317 0x7c4bd8134931b)) (q (w 0x10241c3833e92f7 0x16441e6840b131f 0x264e08081349323 0x12e601684b90321) (w 0x2656098803f026d 0xc7a4cbc1050261 0x6424ccc3fb0cb6 0x266e142819191b6)))) (q (q (q (w 0x12f24cec3770669 0x16824cfc51f0312 0x136a4d0c58f09d6 0x12f24d1c4d90156) (w 0x13c42d049a5894a 0x344034812c934f 0x139c25284ba80d3 0x204108808e9353)) (q (w 0x26b6089800c9357 0xf1420549af821a 0x26ce0dd86f69363 0x268a4d3c5d9134d) (w 0x26d62c784e7094a 0x16862c784e70b41 0xdf24dbc5310ba1 0x10344d3437d86f2))) (q (q (w 0x236c25c440d8a36 0x26e610881be8973 0x26c24ddc0dd11a9 0x53c0a549bd8232) (w 0x26fe07783f6829f 0xa4a4e0c4a50b19 0xac1f349c385da 0x1b43f949c587ca)) (q (w 0x27260b08124938f 0xb0a4e5c22102b1 0xe140ac42c388f2 0x273e2ca840a939b) (w 0x102a4e8c62b02f1 0x10224e9c409070e 0x4b24eac5910826 0x163c2cf49d780de))))))) (q (q (q (q (q (q (w 0xf9c1b383e893b3 0x276e11b830e87d3 0x277611282e50629 0x10224ecc4e713b1) (w 0x104c4efc4050096 0x103a4f0c591078a 0x17942cf49e3822a 0x12f24f2c591082e)) (q (w 0x6743f849e78a36 0x27a60af88428fe3 0x1eea19cc339081d 0x11941f349eb81aa) (w 0x27be29687a493db 0xc2a4f8c3c907cd 0x160c2e649f385da 0x27d61af836307ca))) (q (q (w 0x3bc4fbc2631385 0x10e622c843893f3 0x154a4fdc4ef0b49 0x34c09849fd8472) (w 0xebc03c809693ff 0x15062a085609403 0xc42501c3cb0811 0x16641544a0582c6)) (q (w 0x136026833e940f 0xa92504c46307c9 0x36c1424a0b8362 0x104021898c941b) (w 0x164c44f498d8b32 0x2846275817c941f 0x63a509c6350351 0x61440841fb83f6)))) (q (q (q (w 0x285e3c08294942b 0x101c204833b128d 0x8542a249478b2a 0x936120824c842b) (w 0x205c29f82450ac1 0x28662cb82a08ac3 0x1872411c5971045 0x167a50dc2f105e6)) (q (w 0x7e442a4a1d883a 0x287e25e88558976 0x132c267820d0349 0x288e252869c9443) (w 0x1812512c1210919 0x181a513c0b7017e 0xa4a067c3c9019e 0x79a303c0ef0f02))) (q (q (w 0x17341008a298566 0x1a4e349827e9457 0x4c2516c101025d 0x740024a2f884a) (w 0x9fc141826304ce 0x13a45114a3187aa 0xa5401d83f69447 0xdcc19a4a3381e6)) (q (w 0x28de17687d8946b 0x233a51cc2e504ed 0x10ec3f54a3b8842 0x1de251fc3eb147b) (w 0x6dc4544a4181c6 0x12c628084b09153 0xfd2521c6690d4d 0x16c09547a18f42))))) (q (q (q (q (w 0x29162c5828480b7 0x1e2a523c60f00b9 0x6b44914a49888a 0x136c1c4833c9247) (w 0x41c033812c9497 0x293e08e83f8949b 0x227a528ca4b0d39 0x169a529c58f09d6)) (q (w 0x164c2d24a558846 0x17c307891294af 0xb0605882c094b3 0x1356037824309a9) (w 0x15da52dc3810939 0xd542284a5d8b62 0x297e0b0848a88a3 0x9a41b9856d07e5))) (q (q (w 0x22a62cb88a894c3 0x16241fc88c10f41 0x165c14f82a101ca 0x14841d585689183) (w 0xf1420888ea94c7 0x27561e289d494cb 0x23324d1c58f1345 0xd844fa48cd8b2e)) (q (w 0x27062c789c093eb 0x10324dec5991379 0x13b4491440d8bb2 0xd2e22d834a9247) (w 0x264222dc4491039 0x165c461481d8016 0x158627685609187 0x137626e857b09c1)))) (q (q (q (w 0x1eaa053c0a7108d 0x110c1a344e182de 0x128440d4847887a 0x264644b86c89037) (w 0x732533c1770501 0x1daa534c19f00aa 0x13dc0be4a6b81de 0x233c25c8a0c94db)) (q (w 0x36c2d1857d0afe 0xd9c43e44b98842 0x103425d84bd06cf 0x13dc47d487d8a36) (w 0x29be2148496919f 0x174430085330c85 0xa042b7826704ca 0x49a538c507095a))) (q (q (w 0x3a41fa4a7381de 0x19c0d781d694eb 0x1ff619787fc94ef 0x29e63b583f301d2) (w 0xf5a53dc505095d 0x18144cc83470882 0x112442d83d694fb 0xfec30880c094ff)) (q (w 0x2a060f5817a8183 0x2832541c0ef142d 0x320c8c0db0322 0xe7c3974a8581f6) (w 0x296e52d8496950f 0x2a261d584690931 0x26da545c42d0911 0x10445044a8d8ada)))))) (q (q (q (q (q (w 0x154c0f689169413 0x5744ac4a8f8a9e 0x8740ff8a289523 0x7fe0aa81530296) (w 0xa4c148803701ed 0xfc021840681ef 0x1dee3bd85d2843b 0x1dba514c66d0669)) (q (w 0xe9c1a7476f84ca 0x161c1f54a93875a 0x12341aa848a952b 0x16442ec859e86ab) (w 0x2a6627a8a56952f 0x76254dc5911315 0x233a54ec067035e 0x18dc0d34a9f8bb2))) (q (q (w 0x19443464aa18c02 0x8cc30e445188a2 0x1ddc1524233920e 0x6c427484da9547) (w 0xfec3044aa5894a 0x5e4300862c954f 0x2aae03781349553 0x2ab642486350349)) (q (w 0x2052557c41712e5 0xa020d0c1a105e6 0x840e94ab182de 0x16142e64ab383b2) (w 0x42410e812e956b 0x15f408582a2843b 0x1a1c2254ab78b16 0x6455446878c9a)))) (q (q (q (w 0x302554c27d04fe 0x82429d40c18132 0xa8c0d588289573 0x2352414c593053e) (w 0x165c5054abb81ae 0x98c07782929417 0x2afe2cb8aa4957b 0xcd2560c0430679)) (q (w 0x278a561c6730cd2 0xcf427149e38676 0x2b1e0ce8814958b 0x18724bbc52d12ed) (w 0x1814514450b8a16 0xaa419685f49453 0x2b262cb84e30beb 0x12f2565c02b0651))) (q (q (w 0xf042bb48a19142 0x2b3e05887e2959b 0xfd2568c0d10259 0x1f441484ad381e2) (w 0x3bc49789be95ab 0x2b5e20b833c925f 0x2712504c3c51411 0x102256cc463078a)) (q (w 0x99c48744098f9e 0x111443b4adb84ca 0x2a9e553805c95bb 0x212256fc161061d) (w 0x11042df4ae18c56 0x2dc0024ae38b5a 0x27ae2be89ea95cb 0x20b2573c2ed0bad))))) (q (q (q (q (w 0xbb44f74ae9833a 0x2bb621f88a695d7 0x4c2577c1670505 0x141430e4af181aa) (w 0x7c4a34af38a0e 0x11c19f4947820a 0x2bde203815915eb 0x2be605c80b30345)) (q (w 0x63a57dc9111091 0x2e45334afd8052 0x2c06132827c95ff 0x732581c5350ba1) (w 0x8bc0e84b058992 0x4344124b0782d6 0x49a412c3c904ea 0x12ca584c0e9016a))) (q (q (w 0x239a585c1710636 0x242a0cfc19f0662 0xba432448e7817a 0xdcc54683f2961b) (w 0x2c462988552961f 0x2132589c20b039d 0xc2a0cdc8490336 0x3b43024b158472)) (q (w 0x16bc2e04b1781d2 0x14661ab85189633 0x1946328868d089d 0x1a360d3863b0c65) (w 0x2c6e17782e90c85 0xd1a53fc3b914fd 0x37c3f74b1d86ee 0x2c7e2b584cc8fdf)))) (q (q (q (w 0x2b42590c52d0bf6 0x111c1cd4ad180da 0x20540e1827c8737 0x117c07b41c38616) (w 0x117e0b7880c81ef 0x276a403c275100d 0xddc2a949db82c6 0x199c51a83351647)) (q (w 0xfcc07480ed0bf2 0x49a592c3b90ed6 0x73a593c05501da 0x2ca619a80350076) (w 0xd1c3338b1707ee 0x57437d4b2b8c9e 0xfcc01c80c0965b 0x24b2597c3b90ed6))) (q (q (w 0x16c448c85770a66 0x17e432786390142 0xe459486670cda 0x199c5878b228ccf) (w 0x740e8466787e6 0xddc3ce844e925b 0x2ca63008b1a9647 0xfda598c11d0621)) (q (w 0x2cce58b86050662 0x2cd632082ad0615 0xf5a158c2b10861 0x190a062c319018a) (w 0x89c11786010136 0x10bc2bb4b37833e 0x1a4459a844f1673 0x29e259acb330c02))))))))) (q (q (q (q (q (q (q (q (w 0x3a43b54b3b8772 0x67c2208b3a967b 0x2d061bb879c967f 0x11f41a74b4387e6) (w 0xc6c59e8b36968b 0x2cd259bc3b907b6 0x2cf659e8b358772 0x113a5a3c691089d)) (q (w 0xd1419a4b49868a 0x12b42e04b4b889e 0x190c0d485af039a 0x3b42fc86010c66) (w 0x8bc18d8b09024e 0x2d2c41545af844e 0x3b458b866d0d22 0xf641ed8359024e))) (q (q (w 0x2c2459a4b4b8772 0xf641ed835904f2 0xec424e4b098772 0x177c5848b35912e) (w 0x10ec59b8b3f0e66 0x10a418d83d906b2 0xf4408d859b07de 0x12841dc83db0e52)) (q (w 0x2cfc59e4b09833e 0x67c584872f0472 0xf641ac82790942 0x2c261dc83db0636) (w 0x1ccc5a585df1669 0x1ca41dc83d90876 0xee45a18b2a966b 0x2cae220831b06b2)))) (q (q (q (w 0x11dc23e8079069d 0x1441d88495012e 0x89411b85af0d72 0xf6421d8b351656) (w 0x166c1f784290636 0xf6c39483d10236 0x8e459245af8772 0xc6c58485af0e5e)) (q (w 0xfca2d7c3b907b6 0x240c59b848d146a 0x4940768b170cda 0xee41ed831b02c2) (w 0x16be37085af1613 0x1804598809b0ced 0x2ec3b58b2581da 0x19ca2d7c5af016a))) (q (q (w 0xd542458373087a 0x2cae1dc848d07e6 0x2cd60b080ed109a 0x16be53585af0dc1) (w 0x190259bc2d10e45 0x16b42bb856f0562 0x2cec16f8b370882 0x128458580c50c02)) (q (w 0x3a42d782790772 0x2c4a062c76b01da 0x16cc17a812110d2 0x4862e885d7091a) (w 0x1902158c5bd089e 0xbf43b342ad855a 0x16bc15845ad8b2e 0x2c5c34883d906b2))))) (q (q (q (q (w 0xdcc1a285f90ca6 0xf6c18d8a2906ee 0x3143b580e901da 0x1c8a158c3b907e6) (w 0x16b63ae87130b5a 0x28a41bb82b10f3a 0xfcc2d783db0636 0x3b407480e50772)) (q (w 0x6a2158c0c50ed6 0x21a60e681d1040a 0x11a622c8469069d 0xb7c2d68b411451) (w 0x3b406282b10176 0x1dac1f980e501d2 0x211a062c5af0772 0x15409342b1962e))) (q (q (w 0x732585cb170c0a 0x29ac0624b138076 0x16bc16886de818b 0x11ac53740c5818a) (w 0x2662537c5e30b5f 0xd6459dc0ed01d2 0x2cfe18485d6967b 0x259c0e681d10992)) (q (w 0x2d2e4cc8015003a 0x81431a822f1091 0x740e6886903a2 0x3bc04d8b3d002a) (w 0xd645a54b4d81da 0xd1458c844e9697 0x19ac28a83350c76 0x8e411786790d0a)))) (q (q (q (w 0x58410286330c6e 0x259c0e6886903a2 0x2d2c59e8015003a 0xf641ed83590e2a) (w 0x3a407783b907e6 0x4e233cc76b01da 0x29f422483d706b6 0x73c0ee81a88d0b)) (q (w 0x29f64348a8102f6 0x1c54592c0e91649 0x1dac06286790176 0xc1c3ce8b368cf3) (w 0x2d3e47987129697 0xddc1a3863910d1 0x2d3c2208b4b0992 0x5400e81cd032a))) (q (q (w 0xf6c1ac82d3167a 0x3b407780e507b2 0x2d2e1dc83f30ed6 0xcbc16c8685166d) (w 0x1804319862d14fa 0x2d2c05d811f0bf2 0x3a40768679060e 0xee43b583f301de)) (q (w 0x32062c0c504f2 0x2a040e74679831a 0xd644cc4685839a 0x31606286e09503) (w 0x4aa59bc0151331 0x132414b4b4b802a 0x1f7c378477b8ef6 0x24642648826969f)))))) (q (q (q (q (q (w 0x2d3c04d86770c82 0x10bc51484a10aee 0x2d3e300844f068a 0x11045a8cb41068d) (w 0x3b40778b4f16a7 0x1a441ec83db06b2 0x3a41dc83f31616 0xf6c3b58b3d0ed6)) (q (w 0x1bc2585c3b907b2 0x13242eb4b4f8506 0x2d3c1f98309169a 0xee41ed83d90ed6) (w 0x744b381cd03a2 0xf6c585831b002a 0x2c943784b0b8772 0x1dac58580bd0176))) (q (q (w 0xb6437f4b0b818a 0x1dac59e87df164b 0x2d361dc83d907b6 0x2d34220835916a1) (w 0x1dac58b83d907b6 0x1faa5a6c3b907e6 0x1e7222dc45b16a6 0x116c3428a7d0992)) (q (w 0x2d3405e811f164a 0x17e430086330c5a 0x3b407480ef162e 0x116e1dc83f30ed6) (w 0x21a2316c2831649 0x18e43ce8b4d8992 0x7341dc83f316a6 0x2d46197861c969f)))) (q (q (q (w 0xd6400e8b4f0c59 0x2ec02c83d907b6 0x3bc0768b0b08b6 0x116e06283b90ed6) (w 0x482316c6010c81 0x2c2451a837701de 0x29e433688470ca6 0x3a458b85f9167a)) (q (w 0xf6c3b583f301da 0xee41ec8443087a 0x2a3c31c8b4c8243 0x1bc231cc1cd068e) (w 0x259c0b0864185b2 0xf6422286ff0242 0x47459541218772 0x3b409080bb109a))) (q (q (w 0x21a2090c76b01d2 0x18cc53c8373144a 0x5bc58b85f9108e 0x3b407480ef0636) (w 0x10f41ed83f30ed6 0xee405e83d90886 0x289600e82828dff 0xf6c22186ff1676)) (q (w 0x1dac09080bd07b2 0x486062845b0772 0x2c7222dc1750505 0x2c6c2ea85d7085e) (w 0x116c58b86010dff 0x3a41ac80bd0636 0x289459e4a7981da 0xf6c36f8a79151f))))) (q (q (q (q (w 0xfcc36d80bd07b2 0x484062876b0772 0x110416c86ec9613 0x1b6c05e8b0907b2) (w 0x1bb606283b90242 0xd643768b23068d 0x2c5c34883f307b2 0x1b6c05e83db0636)) (q (w 0x484062876b0772 0xf641ed876b151e 0x3141dc86db017a 0x21d42e846ed8242) (w 0x2c5c423837710eb 0xf641f983db0636 0x2f4376876b0772 0x2a3e09080c50db6))) (q (q (w 0x1f441bb820f0bed 0x220c2b782650ba2 0x2cec095801d02c2 0x3a40768a8f166e) (w 0x10f43b583f301de 0xf641ed83590dda 0x31409086db017a 0x199c29d40c58772)) (q (w 0xcd433586ab0cee 0x1405085770942 0x175448c87a705de 0xd141f980390136) (w 0x3141dc842f0e2a 0x48618d83590ed6 0x9bc15185970e59 0x199e0b581ca8bef)))) (q (q (q (w 0x18dc37f86770352 0x17dc38146db8136 0xcbc2eb82e505da 0x39438a865106ee) (w 0x1dac1dc83f306b2 0x2844ae83348bef 0xd1c33986050cd2 0xe43ce85ab06ee)) (q (w 0x1bb42fb86f28ddb 0xfcc1ec83590242 0xee41ed831b0ed6 0x17de16987548243) (w 0x1bb2247c48f0de5 0x48424786ed8882 0xf641ac83f30ed6 0x4861dc83db0636))) (q (q (w 0x246419a84c50aed 0x113c247c345085e 0x197c332868b089f 0x266418f80a10cb6) (w 0xee41f9803906b2 0x2c1456146658ed6 0xddc4078015003a 0x2d42345c4410f3a)) (q (w 0x212431e81a9091e 0x175a0d4c63b0c66 0x6a417687f1133a 0x26c11786770cd6) (w 0x7440e682050e2a 0x19940018015003a 0xee41f9803906b2 0xe41ac868b0ed6))))))) (q (q (q (q (q (q (w 0x6a63b583b907e6 0xcd42bb866b0ce9 0x2662332c345085e 0x1a2e59b819d1012) (w 0xee41ec81a907b5 0x131c34241a98242 0x10bc33185770c5e 0x2664407831f0142)) (q (w 0x1c4a342c03906b2 0xad616982b511ca 0xad42f185eb0ebd 0x8ec1d042b58bee) (w 0x1bca11dc1d10c72 0x193433d823b056a 0x740e684c91232 0xe41ac80e50d0a))) (q (q (w 0xee41f9832f0ed6 0x15dc26289188477 0x2cdc40780a1085e 0xd64197823b002a) (w 0x1dac1dc83f30072 0x18c43178a7c8477 0xad618f865b0cc6 0x1bcc18382d30b59)) (q (w 0x8ee3b580e50476 0x199456183770bad 0x740e6828f051a 0x3c43458b371332) (w 0xfcc11d83590072 0xcd211dc76b0772 0x203c334801d160a 0xe43ce83770ce6)))) (q (q (q (w 0xd643b583b907e6 0x203a146c23b0882 0x110414680151682 0xf6c1ac81a90476) (w 0x4841dc83f307b2 0xddc59f848c8243 0x26c113861d06e6 0xcbc0cc861c8353)) (q (w 0xa3650988488477 0x2b0c1bb85d705de 0x2c1c0d481cf0476 0x732169c6210136) (w 0xbc4147864302d6 0x211c1bb85d705e6 0xb4c07886050c02 0x1dac1dc83f30072))) (q (q (w 0x6a20b5c445087a 0x281402e41a9845e 0xb4e19788470c1e 0x174307860d0db5) (w 0x12342eb816305de 0xb4c561837306ee 0xfcc01c86210352 0x111421e876b0772)) (q (w 0x199c42442d382d6 0x22417982f1051e 0xdcc1bb848d0bae 0x2a9c302884d108e) (w 0xe40b582d301e2 0x1bcc3b583b907e6 0x226062831b06b2 0x203c30f800301e9))))) (q (q (q (q (w 0xa3c2eb416b908e 0x2b0c00e8377039a 0x3c43458b371332 0xd640b542d38072) (w 0x291c331416b887a 0x24b215ac31f056a 0x12340b182b5002a 0x6a40b5876306e6)) (q (w 0xd6421e82d30072 0x5ae3b583b907e6 0x11140b586210de1 0x2c92044c0c50112) (w 0x22604482d1088a 0x4820b5c2fd0cb1 0xee41ec83db0112 0x2c8446e87b88113))) (q (q (w 0x6a60dd84de8243 0x15e42d486470545 0xb4e00884b4856b 0x46008801903a1) (w 0x8e411788571571 0xddc1068b2f0022 0x1fc417685d715aa 0x12d604d83b907e6)) (q (w 0x4433b860301e9 0x12d406080390132 0x22406287150136 0x1dac1dc83f30072) (w 0x153a044c27905a2 0xa0a060c37306ee 0x2fc57244b582d2 0x17de2d883468b5b)))) (q (q (q (w 0x183e2eb85d506ee 0x1230fc1ed03a1 0x1dac1dc83f30072 0xc0618183008c43) (w 0xddc328462f8cb2 0x18c62ea85d70b62 0x3c43d5816f1331 0xd643b583f30072)) (q (w 0x18e61dc83d907b6 0x2b92326c16d0505 0x1dac1dc83f30072 0x224379465b817e) (w 0x1eac0b686388113 0x198e133827e8c73 0x188631c864d0c42 0x188231cc5330bad))) (q (q (w 0xbc4493464d8cb6 0x98c0b487748cb7 0x117c32d827d0ccb 0x2fc05b864d04c6) (w 0xfcc01c80c50c42 0x226044876b0772 0x13a062c16f0cc9 0xddc337462180fa)) (q (w 0x15bc3e885d1055a 0x19361bb8a28855b 0x2122332c3730919 0x19ca114c2310452) (w 0x1ca2333c4490882 0xd045a4467b88d6 0xf6454083da8d0b 0x2fc0b687aa8d17)))))) (q (q (q (q (q (w 0x146c57788f68db7 0x1dd601a8b128dff 0xfdc01b80310399 0x16d41a747758eea) (w 0x203e2f588b29013 0x73a0fdc02503f5 0x12ea42bc19500a2 0x177c38748dd8b02)) (q (w 0x139425d48e58e12 0x24b6292818e91ef 0xcd247bc4a511ed 0x264002495d8cd6) (w 0x267611c85549333 0x1e92044c1c10111 0xd1a502c20d0416 0xf5c05a83191666))) (q (q (w 0xf761dc83dd07b2 0x28ca509c0bd07b1 0x291e5138a3384c6 0x13cc0c0851f0979) (w 0x23b412688de94fb 0x2f436248df858e 0x291a377c6ef1503 0x12b40bc4a478772)) (q (w 0x181401a83f6951f 0x58405a8b170252 0x15bc13e43f78772 0x2aa40f5830a9573) (w 0x4340064ae584fa 0x1b3c05e86f895df 0xfde05d83f6960b 0x53440b8243011d)))) (q (q (q (w 0x23a583c0750296 0x14c0944b098102 0x41e08387b280a7 0x1ece122825103cd) (w 0x2360f781eb0119 0xfdc58b8b4b07b5 0xe42d641ef8772 0x7fa585c3f307ef)) (q (w 0x5d413e41ff827a 0x122c0f788469627 0x20404841ef82c2 0x2c8e1378a0a963b) (w 0x1b22592c0890dc1 0x6c450c4b2b94d6 0xa7c181887a965f 0x37400681af0226))) (q (q (w 0x178c46f40cb8196 0x2cde18087c891bf 0x2cee03381010259 0x1bca0ffc0fb03fd) (w 0x93417c4b3d847e 0x9362f182d7058e 0x18da163c20d034d 0x83416bc1a712ba)) (q (w 0x175c56a83770992 0xfcc01c808905da 0x1de217cc76b0772 0x2ec302477984de) (w 0xb7c36c495d816a 0x2d2616f875c967f 0xb7c3ad4b4d9646 0x1cb40818b22969f))))) (q (q (q (q (w 0x186433385c296a3 0xfcc01c85ab01ea 0xcbc30cc76b0772 0x1c0c16f8b510e66) (w 0x26408d83b907e6 0x28543814b518ed6 0x2c925aac72b16a7 0x1bb44a94b5196a2)) (q (w 0xee41f98b550636 0x2d443c583db06b2 0x34c592876b0772 0xd1c05d8b168ddb) (w 0x16ac53f86190882 0xee41ed809907ae 0xfcc3ce83770ed6 0x27425746198772))) (q (q (w 0x2cc435184a1091e 0x18b45a7866d065e 0x2c8c05d895d1692 0x39404d8a15167e) (w 0x2c41eb83f30072 0x1dac1dc83db0132 0x12be16f8712813b 0x18643768b25013a)) (q (w 0xf542e1409d967a 0x15dc05082ac8b87 0x1e2c2208ac3098a 0x1e7453f83770b86) (w 0xee41f980390b56 0x29741ee42ad8ed6 0x2d345a7832f0942 0x266425783b9142a)))) (q (q (q (w 0xf54058803901ca 0x1dac1dc83f30036 0x2c9404c801b0c5a 0xee41f980390136) (w 0x2741568b3d0ed6 0x1a6c28981f287bb 0x13142bb826d12b6 0xc242d889190bf6)) (q (w 0x4ac318865105de 0x5c5a6832f167e 0xee400a831b003a 0x113a00bc3590136) (w 0x1814316866d0d22 0xee41f980390136 0x2c9400b870283e7 0x1bb407283b907e6))) (q (q (w 0xf743c5835903e6 0x27459e876b055a 0x17ec2d88650802f 0x3a436441f3865e) (w 0x5e376876b002e 0x4aa136cb350009 0x9b400a86c902c2 0xf7400b86c901d2)) (q (w 0xfcc01c86ed013a 0xbe459e876b0772 0x2a9200bc6f3167a 0x2762cb8a23114a) (w 0xfcc0f781610cc9 0x155c26e41ef8772 0xab6058812c84db 0xc2a1eec1f104f9)))))))) (q (q (q (q (q (q (q (w 0x20ec58d85d30a96 0x1b22227c5ab0b82 0xe9424c44af817a 0x4fc0f345138bbe) (w 0x177c391413f8602 0x1714185454b8bd6 0x17ac12d88408b87 0x7c400e8a8e8c33)) (q (w 0x1542316c5c10506 0xc0c40b46318a66 0x272a332c5890552 0x1a7426d88a50606) (w 0x2fc42686668d37 0x1a8e1ed83d7016e 0xf54333862b0c59 0x1e741bb86a30b56))) (q (q (w 0x1fac1dc83f30072 0x18b600b80890ed6 0x6c438f88df0eb9 0xfcc05e83f68ccf) (w 0x5c1dc876b07b6 0xe408d8a3087ef 0x1c52376c3b907e6 0x1bb43b545e38bc6)) (q (w 0x2372376c3f7002e 0x1c8e4c084f30a36 0x29e40748a250d15 0x1e2e01c83d50772) (w 0xfcc00b80391462 0x22ca46ec76b0772 0x1c5446f875f0a96 0x29c40608a288a97)))) (q (q (q (w 0x1c7c511871d0636 0xcb400b86c701d2 0x1dac1dc83f30072 0x16cc0f486448183) (w 0x175430781e70a66 0xb9417b82fb0bae 0x7cc33380c1053e 0x12141ac83d50a96)) (q (w 0xee41f9876b01ca 0x1bb41fb862d11ba 0x7ce16c87328183 0x19c00642f78e2a) (w 0x152e3c586ce85f7 0xe42a581ef1461 0xbdc3b583b907e6 0x304376801707ee))) (q (q (w 0x175a060c7030c5a 0xdcc1bb855313ba 0x284c585876a83df 0x5c06083b907b2) (w 0x175a060c0890dc2 0x1a8a163c815058e 0x1244399872f03de 0x340ff824d0c32)) (q (w 0x4c41568b3b00da 0x28c41ed80b10e2a 0x20ac17c876b01ca 0x5c1dc8a330236) (w 0x29ba0f7c43b0182 0xddc35141ff87a2 0xd443bf43f78f3a 0x1a1436c865103fe))))) (q (q (q (q (w 0x19b4348848f07ee 0x166c1f783db148e 0x12141dc8a3304c6 0x1dac3638a311056) (w 0x28cc0f78a6b05f2 0x7be06080170772 0x21240b2808d04f9 0xde417982f1091a)) (q (w 0x110c423860f06e6 0x236313882b04c6 0x1840468a2f1609 0x291c42683fb0c12) (w 0x3c43f180b1017e 0x29ac17c876b01ca 0x166c1f783d103de 0xee451982790112))) (q (q (w 0x1cca030c0c1002e 0x2265178715049a 0x22436382d90db1 0x3943f580b107a2) (w 0x284c1ec82f90ed6 0xee42cd83ef00c2 0x5e59280c1002e 0x137a030c24102b5)) (q (w 0x136a044c4ef1496 0x108c098408d914a 0x236c59b887a8183 0x7be1378779135e) (w 0x7ba0ffc0e50ed5 0x762065c6f30196 0xe240f382511582 0x1ddc34e821f114a)))) (q (q (q (w 0x9cc2c4829f09de 0x21120f7c593054a 0x604446424d89de 0xbe600b873084a3) (w 0x19421b9c53f09b5 0x11f428943798632 0x123e2ef898087ef 0x34c0608b3b1509)) (q (w 0x169a2a5c423138e 0x183e27b86098bca 0xbe230cc9951509 0x58c245454b8a96) (w 0x1c544eb86278d72 0x11143b582d101ca 0x1ccc069854b0e52 0x2cec54281308a97))) (q (q (w 0x149c46885cc8c5b 0x199e2968ae68ca3 0x18122a5c2df0a95 0x57435c46858662) (w 0x32c59587028d47 0x1ea438a454b8a96 0x1c7e2c789fa8ddb 0x12fc25e802b10e5)) (q (w 0x142e284850a8ebf 0x1bca3bfc0070325 0x8342e9454b8a96 0x21ce19487fe8f17) (w 0x183a468c46b092d 0xbbc2e148dd8846 0x108c30c80c08b87 0x3403389928183)))))) (q (q (q (q (q (w 0x108c4e380c1018e 0x186611686308183 0x18c630985e50e5d 0x1b544a9c7710e1d) (w 0xbe4318873292b7 0x257629584dc8c63 0xfe20f7c1b103dd 0xbec09a4993865e)) (q (w 0x271c3168103018e 0xb944f7462d8846 0x18c6318872a938f 0x1294044c1b10111) (w 0x1e4c52b49cb8b26 0x1a1426849dd89ea 0xa844c98195068e 0x271c13f826104ce))) (q (q (w 0x272c007872d0a5a 0x1cbc0868113001a 0x2f42c980e507de 0x152c43b84410892) (w 0x1346242801713ba 0x152c26889f70e05 0xc5c1ed44d181ca 0x744854685897e)) (q (w 0x264c1a38b331397 0x59c34284a50e1a 0x110413f828304ce 0x1b1437788770892) (w 0x20a618088289327 0x60415185890d09 0x2f41dc813f138e 0x27439688e30a96)))) (q (q (q (w 0x5c397879311c6 0x124427a8a570b26 0x13d42f2848514ae 0x1cbc575872c813b) (w 0x60621188c50e06 0x9e41dc89f71325 0xbb40798ae48d0b 0x9e405b86ef04c6)) (q (w 0x264e3f187028ddf 0x7040c086850dde 0x6062a584f5094e 0x179431884d1013a) (w 0xe8a04ec73305f2 0x219439444d182c6 0x1ae204ec09d0c63 0x274399468593ae))) (q (q (w 0x27763e4815a813b 0x110622484410c39 0x27417c85e90e29 0x27ee27a85a48c3b) (w 0xf6a30ec61d0e51 0x741ed44ab8956 0x289604e8714942b 0xf624eec2fd13b9)) (q (w 0xfbc1e88a2f0162 0x1d8422284850772 0x7fc00b861d0dae 0x1d842228a12945f) (w 0x5c2a58a2f0772 0x40c36447618c3a 0x284c4ee8a249427 0x1a1454384889427))))) (q (q (q (q (w 0x179c52484450162 0x28be30e8761144a 0x11141cf81650915 0x3cc2fc86250912) (w 0x292405b80bf0ed6 0x1cbc0ff8a2f0d8a 0x2742a584451426 0x1d8451285e70c3a)) (q (w 0x2f4524409d8e66 0x18742a5809d0e66 0x5961d58328813b 0x127230ec3030551) (w 0x164c04446258756 0xbe404e88ce8113 0x1c544fc87028ec3 0xbe446e854b0d92))) (q (q (w 0x13d447d47618ec2 0x30430986d4919f 0x237431686d091bb 0x27417c88cf0ec2) (w 0x1b4606082f88c5b 0x1b144fb86130ddd 0x1f8c2a581c10daa 0x1c542a586d10d8a)) (q (w 0x1b62316c7610c5a 0x30617c862d0182 0x1cbc316c6130e55 0x27417c88cf0ec2) (w 0x152c30989528da3 0x23760a0814a8ddf 0x1bbc3b881810e15 0x1c020c0c54b05f2)))) (q (q (q (w 0x1d8436881810ee2 0x18c4399854b0182 0x6064fc87088183 0x2102060c0c10e65) (w 0x186060809d00c2 0x169a04ec24d0e59 0x3063c9872b09ea 0x2572368c3310ff9)) (q (w 0x285434546ef865a 0x58c37d47618502 0xf6c1bc83d88df7 0xf5e1dc83d686f3) (w 0x211c163c763058d 0xbb40e083b907ae 0x3cc2fc8633144e 0x152c05b80bf0ed6))) (q (q (w 0xee4163834687af 0x17ca163c54b0382 0x2b840bc47fd8a92 0xf6418d82b092a7) (w 0x2d1a158c3b907b6 0xf6c1ec831b162e 0xde41a080bd0772 0x1842de80bd0ed6)) (q (w 0x17521a0c3b90a96 0xc6c300845b1636 0x3a405e83b907b6 0x1dac1a085b101da) (w 0x2f415843418a96 0xde61ca848c8563 0xb1a158c1610562 0xbb41eb83190f9a))))))) (q (q (q (q (q (q (w 0x2fc3008637144e 0x1e9a163c54b016e 0x18de4c083d78b52 0xb3440b87b30a81) (w 0x214a4aec4f30a36 0xac4092405780ae 0x79a158c0bd02c2 0xaa42c4827306e6)) (q (w 0x1ca2509c5970602 0x18417c8a158bb6 0x28be0b18842944b 0x9c6030827105f1) (w 0x29da518c1ef0e59 0x4d42ce8a9d03ea 0xfbc5184a3380ce 0x28e42eb4a3185f2))) (q (q (w 0x2b44526800d04ea 0x31c519800c9473 0x14b44148ad11472 0x1c0c36482f91462) (w 0x18417c85d90e5e 0x26d2414c76b01ca 0x93c1218193114a 0x6cc0ec81d7009e)) (q (w 0x2b44006872d00fa 0x1bc555859d0cce 0x1bec34286b9018e 0xbe42ec827904e2) (w 0x28943b580e500c2 0x1b2441482ed0a96 0xbe403085dd0e2a 0xf6c5a5868a809f)))) (q (q (q (w 0x3b413883b90562 0x2f40b0812501d2 0x13e2a58a25009e 0xbe4027888700c1) (w 0x75e4918816809f 0x29b42be857f015d 0x108c0068751027a 0xab4098806d00ce)) (q (w 0x1dac07286c90162 0x152c05e82f900c2 0x129c2bc865084e3 0x3042d187290cf6) (w 0x5c13885490f26 0x2f4027806105f2 0x211c31340c18a96 0x3940798a2713ae))) (q (q (w 0x2a7c381876b0ec6 0xee4126872f0e5a 0x2c4027806105f2 0x18da138c0c10a96) (w 0xb1c395895d0faa 0x2a7c362876b01e6 0xbe403082710daa 0x3042a580bd009e)) (q (w 0x28bc0ff868484e3 0x1b2413880c10162 0x1cba060c54b017a 0x18417c8703153e) (w 0x152c06087e280c3 0x1ec4381406180c2 0x8d455640c18f26 0x233c1a0872a83ff))))) (q (q (q (q (w 0x304381804f05f2 0x30602782f9002e 0x31c006807d0f69 0x1bc196868515a2) (w 0x39451786b91056 0x164c2d184270ed6 0xbe41f783d10e06 0x3042428061009e)) (q (w 0x304333809c8183 0x18602782f900c2 0x1d8204ec16d0189 0x1d32060c0f101e6) (w 0xc12062c74f0b42 0x3c62a1838d071e 0x87c11087f50ded 0x1c52138c5450436))) (q (q (w 0x39409042ad85b2 0x164c381412187ea 0x3c607882708563 0x1494446883d0975) (w 0xe340a9813f027a 0x12942738543071e 0x86c37b42718206 0x9c61388545067a)) (q (w 0x26cc14f83031149 0x9c608182710376 0x21a40e886350451 0x12ec49684be8453) (w 0x12602484de858f 0x17ea046c08d09bd 0x13ac39843058ad6 0x5bc05e82828683)))) (q (q (q (w 0x16760db88168ad7 0xcf231bc53f102d 0xfdc26e8a130226 0xb8431b8817036e) (w 0xd0442287308c6f 0x1a162cb8aa28683 0xd061a085d90e61 0x1cb4345cae90e05)) (q (w 0x163ba80048def 0x9dc37dc26104f9 0x15ac36482e10602 0xab437b872b02de) (w 0x26621a0c6f30682 0xd0439846f792c6 0x7d60fa85688683 0x13c428d857b143d))) (q (q (w 0x12f21a0c341134e 0x1bba0fac8a103ea 0xd043984569832a 0xc040ac43418dc2) (w 0x1d86081812e8ddf 0x209a3dac4e51349 0x8e41f98a290076 0x2ba437b876a9053)) (q (w 0x2f405f872d0942 0x1caa37bc72b055a 0xe54588482b8fbe 0x1ca4414c2391052) (w 0xee4261872b0e5e 0x1bdc05b80bf055a 0x1c0a37bc3411056 0x1b244be865107ae)))))) (q (q (q (q (q (w 0xab41a0846b017a 0x121441580bd0f26 0xfd21ebc6e10dee 0x2f42d6c3b90b5a) (w 0xfcc19885ac8ca3 0x2fc1dc845f1052 0x1cbc50a80bd016e 0xd04415872b055a)) (q (w 0x17321ebc6e107ae 0x2282239c52308e6 0x1daa2d6c5cd0b02 0x3061dc82630182) (w 0x23ec27381210e59 0xee439780c10e06 0xcc41f940c1894e 0xd0406083d68def))) (q (q (w 0x20a601c83f28183 0x139c39686f70ca1 0x1bde1dc828711f6 0x8e437b89f30e05) (w 0x1bde37082ad0e5e 0x302415c09d04f9 0x3061eb83410dee 0x26d237bc2391205)) (q (w 0x9c44da40f181e2 0x1cbc1f787b90e5a 0x9dc130827e84e3 0x1bdc364827105ca) (w 0x1cb2138c2ad0e5e 0x1dac56380e501e2 0x9c4078c70305da 0xab418383ef0dc2)))) (q (q (q (w 0xd5c48b42718bb6 0x176c138872884ef 0x194441483f484e3 0xfbc07882870772) (w 0x1b842ed82ad060e 0x3042ed872904e2 0x4a2060c34107ae 0x30437940f180aa)) (q (w 0x17341b185268183 0xd060db861c84e3 0x22321dcc329058d 0x7e426043d783f2) (w 0x19460b4827c8c3b 0x165c1808353102d 0xd062cb834086a7 0x21c04282211589))) (q (q (w 0x21e1378a40810b 0x2aea110c591155d 0x104456c476b84de 0x21162ef8a629053) (w 0x4ea352c5970d49 0x1664204413b83da 0x211e23d89468813 0x21243ec4f110f9)) (q (w 0x161415a40858432 0x19962bd8664856b 0x169c25b89c50655 0x10742be83e506d2) (w 0x18fc2bc84630b9a 0x106442344b78bb6 0x233e2c78a10908f 0x21f64d3857b10f9))))) (q (q (q (q (w 0x1cb2060c2df0181 0xdfc26c49038f72 0x9de13b85529247 0x18606080610559) (w 0x3060d885970d35 0x1a6e298852d1451 0x4fe18088d3027d 0x1cc2469ca430a75)) (q (w 0xe9c24c406180c2 0x251e2ec88c6925b 0x1824aec5430679 0x16241514061802e) (w 0x21543da457b8af6 0xb942eb4855894a 0x162429582a9134b 0xcb407284df09ba))) (q (q (w 0x26ce2cb83f307ea 0x28462ef851b0ac1 0xa0250ac1df1551 0x12d458d4a1f84ce) (w 0x287c56f8601096b 0x492512c05900aa 0x2c6c1854a2781d2 0x16451281690c02)) (q (w 0x584513823900aa 0xa0c0bb8692944b 0x10b41f9445b88b6 0x289e335866f146a) (w 0x10b4518c0ed07e9 0xe54513c66f144e 0x28d658d830c9467 0x296c4fa88090a4d)))) (q (q (q (w 0x173251cc463093a 0x28940954a438b6a 0x146c42a4a2582c2 0x11b41a7485589ca) (w 0x3341e487ba948f 0x292e25b87289493 0xc9c3c2802907d9 0x19dc58d830e8053)) (q (w 0x2302526c6010136 0x230640b81b70606 0x205a52ec2d90dbd 0x394531c62f03c6) (w 0x29b6530848c94d7 0x1e82537c0610e49 0x79a34dc3f90d36 0x5b44344a71836e))) (q (q (w 0x29de466881690d3 0x1bcc535878104fd 0x534549809094d7 0x1c0a0a6c14b0282) (w 0x20c0ac4a6b94d6 0x10a424e4a7988fa 0x5641c0809494ff 0x12c34e4a858106)) (q (w 0x64a044c4ef0112 0x64e0e98ab303fa 0x2942109c21303cd 0xfaa528c1b10b2e) (w 0x2c6a547c32301be 0x1ac5834a9d846a 0x13743bb85f49547 0x1db42e882e50a56)))))))))) (q (q (q (q (w 0x6c42cb89b30ada 0x26ce2c08a2a8beb 0x116a514c0351451 0x2a741884aa585de) (w 0x2aae3008a9d861a 0x2862557c26504fd 0x14ac17284e30b12 0xfe43d0876d065a)) (q (w 0xfca55dc59707ea 0x175c3b6852b117e 0x2b0e1e08aa0917f 0x20d450b85690f41) (w 0x2b163f186f28ad3 0xbcc5614a6b94d6 0x3bc3038a1707ea 0xa0c0f583109587))) (q (q (w 0x15a6077856895a3 0xa5456cc03b07f1 0x2a4c1da4ae181e6 0x1372572c35f06fe) (w 0x15742ab81d51582 0x155e27684990a26 0x14f41a787b31089 0x16042db85b509b6)) (q (w 0x138a2aec4ed0af2 0x2b94436834f0706 0x211624c82e106be 0x144c2ab877f0679) (w 0x9b6276849904da 0x160c2da884507d5 0x126413882cd0b02 0xb36381859708c6)))) (q (q (w 0x3022abc37f069d 0x12945118a510096 0x18dc38540c189d2 0xb3406087028eff) (w 0x10ac23886a88183 0x44c2fe42cd87de 0x91429f8a130ace 0x13b40eb881705c2)) (w 0xebc1b10b2e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1764772674006149489202814628544516),(8,26391030702085),(11,8120885333),(15,118757524684933),(20,70126147164368727669645445),(30,8412530502476195242009),(36,74357498236005667501695111),(38,126457663250599),(39,141298586280021),(41,144128933447737351),(43,238708374114541573),(45,184665178586120209),(48,16979255381),(49,689131017068421252),(52,84122707042437),(57,756695457309204614),(61,108313439240333),(66,9076838540038198648975),(67,959367338091946117),(68,75264155684703895750516887),(70,74357793388417197140197542),(73,1085481871150817420),(77,532539),(78,17531453764973553806098438),(82,200664764760108),(83,9076770979995400183955),(85,1121523314164293729),(86,936832844864536709),(96,348491185430757985735795599921803424858166),(98,9445854485198653915232),(101,12282306612),(103,959366236768223379),(120,184665178586136583),(123,212944427136656475319624056836),(126,100615582834820),(131,855784545856987271),(144,824220861128695890),(156,8389492828),(157,37480832969660160073408558),(159,999899734134145169),(166,68010194600840240605266056),(167,1004423673317326988),(171,1135012671294636187),(173,1581230),(178,8892344070006422151300),(181,1040437629076996246),(190,1139547611433148648),(192,67706560945655461406220313),(200,68916630846258663591714948),(201,71637415128336662732808358),(205,143617668984422448746939432964),(207,463926292795170823),(208,56628540252207),(209,2089231806845254059076751080964100),(212,74357498236005667501957255),(222,609136625549358428175966994566),(225,2398355982999265624105),(227,56631627014151),(228,990910129817288852),(235,77380587593332082366406825),(240,220455974060076),(247,9187518997881305768086),(249,1581180),(250,5192893616968946859784893688610984),(253,98967322140813),(255,2292073234949162710815533139550214),(259,1153060609606778989),(265,105015844151468),(266,131957436039345),(267,1107986125795221654),(270,8191327264454321799303),(272,139104932864215),(276,279805278626961644643747430406),(281,2271852729299684337512623165022254),(285,2089311044680134223620899460161575),(287,1482816),(292,139104395731127),(294,140754200354985),(296,9335097462319832473769),(297,106115355779217),(298,14832083052),(299,8892267487367984693388),(308,67076719501344),(309,68727664844845),(310,191585055290438824690051937197822895054649760182247590),(312,77380587633869427754893521),(315,2515298598551167508531403343396908),(324,16980336855),(325,563012082607071317),(326,30829748465705265861550086),(335,104465886920854),(339,382835107532316694),(342,2072640),(343,4362559520),(344,16712130614),(346,16845824150),(348,14429642884),(349,33854018585804027250196524),(351,1108009767241474203),(352,990910679572062229),(353,8302025743849005637831),(354,59380406329380),(355,626467786025566774630070681732),(358,42540427928837835252988799720271020119),(359,486444288650321940),(361,22542538678277),(363,30830486412029407640477702),(369,136904768676053),(379,1015872),(380,16643711061),(381,761192459464155268),(383,60480052568134),(384,12819292332),(386,7584145507),(398,302086689357514684409487654944),(412,74357129229057803783684231),(416,1040432131183337622),(419,224306412503116),(421,9445872508950864920789),(425,9335092933428216430742),(426,6510190624),(435,121510263562405),(441,74357830281905344559308966),(444,62128917176352),(445,4501496501875354517541),(446,495443793135919174),(456,1085494518219399313),(460,118209782145156),(461,563003284902903825),(476,5132024103121443089840328007811204),(477,8389361723),(481,14351972260597132320786),(489,68726725320772),(491,1139538264443338925),(494,59926940893229),(500,972894631594926228),(507,1139543211977179343),(509,213856219611140),(511,14462535618802949210158),(513,495452589698629654),(515,999917878962077846),(516,8191327264456335212694),(518,1139547611097506012),(538,1008928926440472731),(540,9224385468831423414426),(544,37782363340203724858834988),(551,222109738344513),(552,37480131907821365780660300),(557,454892702509727750),(559,55529028624425),(563,77380587521269540660576461),(564,15101305038),(569,1153060609606852813),(583,9335178533710396661980),(593,213861857525859),(597,3726688205987186515988),(599,83568588398613),(600,130298906689572),(602,14905261980171270168596),(603,139104932864213),(604,77380439983340797851664537),(616,831929559901757939104627564577),(618,936844941103145105),(622,1071984270166769830),(624,454893802491289620),(645,37783101318059662709833774),(649,9335137992517187502287),(651,414377896640176147),(652,13429788191944442781740),(659,77380587633869427754893516),(672,77380144848956864486310063),(677,92914571714612),(683,119860794851527),(686,76473819441644816385253542),(688,9445872508952005894313),(692,1044962112981884953),(693,454910295165706265),(701,124807321936022),(718,139103724560551),(720,140754200355045),(726,5192923327529889708908190853595304),(727,633901773822803818579901448344),(737,8187813935),(738,8187682863),(752,855780146803818641),(753,141304224555072),(762,1044962119425269847),(763,224308627095628),(764,216055242866692),(765,8188207207),(767,33853944789819433645621292),(768,222652312633348),(769,3318039),(770,224851335888900),(771,47832917008409),(772,1121528813937500376),(774,3318025),(775,1121528813467664553),(777,8389533797),(778,454889953395154949),(780,62129655259183),(782,1062975421309026477),(783,490917101146767368),(784,7305658333200229924999),(785,3173083187703512612868),(786,9445818456959310561485),(787,79171347513409),(789,3252517),(790,15301845105),(791,127005875339414),(792,15033409621),(794,3252519),(795,626470506219363905931711266999),(796,7583809583),(797,216057927548972),(798,14646976032994075500562),(799,1153058410315129045),(800,139100301033524),(801,222105241501740),(802,224854020571180),(803,1564794),(804,7382483003),(805,1085481321462112396),(806,4095636590559383044100),(807,216060075294796),(808,29140413947945),(811,3350847),(812,1040435979809554582),(813,483383),(814,3219781),(815,3252549),(816,33853944789827131569438764),(817,3556933651),(818,1139535512576770198),(819,62129319714871),(820,3252551),(821,3318087),(823,222657145061452),(824,224307217989731),(825,217709342736460),(826,222108194734179),(827,1819489987478298665),(828,1031423831544316038),(829,16980353120),(831,3285329),(832,3318097),(834,8781695141205171814550),(835,3542193746401240399948),(836,3318109),(837,819711761392771113),(838,30829748429675369062522886),(839,55529901039657),(841,1955562061586669551620),(842,1955562061588078952454),(843,8412530547011919970441),(844,8560329705973257527462),(845,4169355985921775812612),(846,8560329705973257527465),(849,79169199546393),(850,8892375605650314944687),(855,633901773527669425848832401556),(856,250093509938992619872183500836),(857,1080990366486618164),(872,31133160660864922755940356),(877,382836208453361669),(886,12885925943),(887,999899734134145166),(890,136905372786913),(891,508960088569225241),(893,12012920868),(895,633901773564567414845756317716),(911,136904701575337),(913,77380587593330983257538729),(943,8560320698774942154901),(944,972878135094837384),(945,56630687973455),(946,84122438606985),(947,1107989974220185750),(948,1024062),(949,1031424932129742981),(950,679998),(951,46733204037657),(952,46732935602201),(953,136903760986196),(954,391858250309730311),(955,1071984270166614182),(956,824258248953725061),(957,463909798443147286),(958,123710025089228),(959,42041724001886446640382990445313818678),(960,5838888982),(961,117107988676740),(962,8560320698775009263749),(963,77380587570808037050065044),(964,34088551882774),(965,67074370428967),(966,10268893316),(967,136903761535060),(968,119305065365528),(969,119305065463832),(970,33854018585810625662386222),(971,119307280056404),(972,119307280056406),(973,968378385771675798),(974,1024110),(975,1108009217821393049),(976,7382687766),(977,7382687814),(978,8389509182),(979,8187813943),(980,8389140535),(981,30240126828564),(982,84122639433780),(983,140751984853078),(984,140754200232119),(985,132503634845865),(986,1085497268072390820),(987,117112149426308),(988,7584145470),(989,1139529467276443796),(990,14832804046),(991,15089679859869974413318),(992,105015844151461),(993,136903761535062),(994,119307280253014),(995,8781695141206178586793),(996,855784546259771542),(997,1013428677844189334),(998,745534),(999,116010759012502),(1000,507955),(1001,84122639843460),(1002,16980353230),(1003,46733808001044),(1004,5838979094),(1005,1121531562716487833),(1006,106115691372716),(1007,55528894308372),(1008,4362526752),(1009,3691421716),(1010,959350843269759108),(1011,117108257235078),(1012,10268876934),(1013,1024092),(1014,1024108),(1015,1031445275444158597),(1016,56629211357225),(1017,118757524570245),(1018,8265105224756295286926),(1019,9076816018191838306482),(1020,5570469908),(1021,83023128215684),(1022,1157561458710020209),(1023,76171182117838041390874820),(1024,74357239914028594649227462),(1025,3320765255824458498092),(1026,110620845065366719391342655),(1027,945856537129287827),(1028,139105066926284),(1029,623994323909329235074650570885),(1030,3691421732),(1031,132506252222647),(1032,100617461989524),(1033,139103724445863),(1034,34088551882790),(1035,2072750),(1036,13826097307),(1037,463926291520200745),(1038,9187514495383337353363),(1039,1107986125795016852),(1040,12147925126),(1041,9224412492627606724791),(1042,14295687315),(1043,454892702644117542),(1044,1139534415213011077),(1045,17531453764978501876858886),(1046,35737819324454),(1047,486444289657053225),(1048,1153058409375523029),(1049,4501510013223724130348),(1050,47833453879321),(1051,9076811514592278274246),(1052,47833453846550),(1053,68727664943149),(1054,108312969494662),(1055,1581247),(1056,17181450416),(1057,62128916791313),(1059,127008694263961),(1060,217707194990636),(1061,2140029502323630850052),(1062,218254266122244),(1063,9076811516241478590614),(1064,131956697178221),(1065,238708374114467845),(1066,9335137995816191819944),(1067,91818415226921),(1068,8892402627796626964589),(1069,563017029805252677),(1070,127005875298344),(1071,53330676531225),(1072,9076653868811292082326),(1073,55528894382121),(1074,8389402709),(1075,127004800630824),(1076,727939572700690847966047551493),(1077,63475173264295088192798852),(1079,382836208453320729),(1080,141303956250688),(1081,623994323909329235074583462020),(1082,7382409236),(1083,563000536660877337),(1084,1958010),(1085,1482926),(1086,1139547611097506004),(1087,4169419059958408093734),(1088,30240126844950),(1089,382835108740366361),(1090,139103053717710),(1091,141304224751680),(1092,1475820599486753849348),(1093,79172421296209),(1094,9335097462319832473764),(1095,454892702174330888),(1096,117110270509203),(1097,8389361715),(1098,68725651185684),(1099,79167588868105),(1100,9224480046622218576019),(1101,60480052568102),(1102,84122572750871),(1103,1121531562716471449),(1104,71335183677961894102401192),(1105,1107994922022486151),(1106,131957435981998),(1107,4095641104608263618604),(1108,8781695141208258961583),(1109,972877037260972165),(1110,62129320009798),(1111,140750441865392),(1112,16174817457),(1113,140753663172791),(1114,62129655570480),(1115,1153045214162247888),(1116,9445818456959042117839),(1117,1153045214162190541),(1118,68727664943205),(1119,9076838540034976702526),(1120,139103724560471),(1121,576949881743031782161245421718),(1122,136904701681880),(1123,1153058409979633880),(1124,1121528813870391512),(1125,8781474434586324025489),(1126,127005875388591),(1127,139104932995303),(1128,1153060607929073880),(1129,12064675088394053337134),(1130,1031423832416747653),(1131,1040435979809603759),(1132,1040435979809628310),(1133,99517749108884),(1134,120960977109132),(1135,1139534413736370345),(1136,1080943079768596521),(1137,122058073038998),(1138,9482765964655509372982),(1139,46733808017433),(1140,131951059410985),(1141,9335065929974743187604),(1142,16980123822),(1143,9076870068535266418886),(1144,7969952822021810364549),(1145,106115154362518),(1146,118759537975444),(1147,1085497268072390852),(1148,1121500773102297238),(1149,140754200363191),(1150,990909030103941189),(1151,563012082606710825),(1152,98410451886102),(1153,15435964478),(1154,62126769381408),(1155,4132476041012858945552),(1156,508960089911697440),(1157,46733808017428),(1158,140754200223957),(1159,31131979875570177766735876),(1160,1787959290313760772),(1161,1837530776884428881),(1162,1837530776884428832),(1163,37480722248671019093557292),(1164,901211),(1165,11732683208822041788462),(1166,119860458823823),(1167,936845489248256133),(1168,8412688192243149996164),(1169,74357719601440902302277839),(1170,34088551653395),(1171,507963),(1172,1121517267924459668),(1173,53332421550112),(1174,9445746397716005118097),(1175,391851654649405465),(1176,3099287203109908037636),(1177,68725986992160),(1178,4575211414528975290444),(1179,14967038156),(1180,4169419068205819101221),(1181,8892267488467496321164),(1182,247725470047715335),(1183,792728651904958600),(1184,508966138433806377),(1185,14646962519995230396420),(1186,1135032464650936404),(1187,1139547611097522392),(1188,68727060865116),(1189,792713258406576263),(1190,80274080768134),(1191,463904850171019311),(1192,463924644199129120),(1193,30225285519868054475153412),(1194,3099395315889445421062),(1195,92918531629193),(1196,35737148063761),(1197,8855256894083166806069),(1198,8818584116408188526726),(1199,1013431426489106636),(1200,123709890928846),(1201,56631425687559),(1202,56631627227183),(1203,382828510462550021),(1204,59380540940324),(1205,140754200223897),(1206,8389533799),(1207,59380540940356),(1208,1513271053555212304),(1209,1139547611433017560),(1210,2515249074903823188992562502352900),(1211,563012082741321776),(1212,9335178533710866424028),(1213,972869339001831570),(1214,1139547610023387289),(1215,9335065929974743072916),(1216,9445872513900143747292),(1217,10402971780),(1218,855784546259615879),(1219,131404995559591),(1220,1139547611432943809),(1221,1139547611433148632),(1222,7969961814377993674887),(1223,609136020532996765652402487430),(1224,83572547723273),(1225,12214247444),(1226,118757524668551),(1227,118761685459092),(1228,1992356458997481521156),(1229,8412530547011919970436),(1230,508966136890007593),(1231,8892375604550803300525),(1232,140754200436967),(1233,9187550532977523703905),(1234,1564782),(1235,1139547611433148645),(1236,1121526065091354820),(1237,788221753742688392),(1238,100615448576132),(1239,12282159236),(1240,9076770979996407218326),(1241,9445872501254350430382),(1242,1121527164602982497),(1243,8188207183),(1244,1035925232349929606),(1245,125906229543045),(1246,7969961830873688367239),(1247,391858252256043033),(1248,9224493560170953719986),(1249,35737819299862),(1250,990910679573217413),(1251,105011749986407),(1252,436884899660742676),(1253,382835107867820037),(1254,999914030134444182),(1255,8523368657784919343254),(1256,14647165178680061501444),(1257,9076770979996205965462),(1258,1121518367436087446),(1259,761192459732680849),(1260,1153058409308528856),(1261,436884902143926289),(1262,106115154387094),(1263,9076798002144061571207),(1264,1121518367436087431),(1265,9076838537839242788999),(1266,1121528813937500375),(1267,9335137996365948010660),(1268,62128916733969),(1269,1139546509908025497),(1270,1013428677710069908),(1271,68727060881470),(1272,990910679572709523),(1273,4362526768),(1274,9445872495206566863053),(1275,35737819324438),(1276,391848905400557593),(1277,1121531562515169449),(1278,508967236401635369),(1279,118759403757718),(1280,1085480221950484616),(1281,9076798003793396162710),(1282,8388993063),(1283,7932955736241568268438),(1284,1139534415213011140),(1285,1040432131183288470),(1286,959366238378950809),(1287,1121523864859762841),(1288,9335137995816192188585),(1289,72846340961463739788607638),(1290,30225322444884697820577798),(1291,47832447107094),(1292,1040435979809603750),(1293,3320765255824324354092),(1294,9445854497302006997205),(1295,29139474219027),(1296,88859848212345678522023942),(1297,1040457421293019305),(1298,279803768539647828825739567124),(1299,1002762262861044451125259501593),(1300,3763487110841554247684),(1301,9445872513898734149806),(1302,972861642084778119),(1303,62128917061649),(1304,47834258939911),(1305,8214655694758992505046707118637081),(1306,222105711247392),(1307,47833118334998),(1308,77380587588826834210062549),(1309,9187437930889862357145),(1310,1810557),(1311,959382182505382013),(1312,959366238378991749),(1313,1153060608667255003),(1314,116010624778388),(1315,1139532216391082190),(1316,139102718173331),(1317,139104932765792),(1318,19646668066881388645761028),(1319,391851652703002645),(1321,1121528813870293145),(1322,1153058409375604889),(1323,136904768684215),(1324,2292152472784079615701248995540996),(1325,1153045214430691535),(1326,139099495727144),(1327,53332488495129),(1328,436896998047211552),(1329,139103724560534),(1330,1139534415213011092),(1331,454892702778163205),(1332,463893304023654407),(1333,1139537711398051860),(1334,53332153065504),(1335,16980279383),(1336,1040433780786299047),(1337,391843405828882440),(1338,47834258939923),(1339,139103724560562),(1340,1013423728363749521),(1341,508962289807368260),(1342,1085493419445690537),(1343,633900261816956550506476077208),(1344,6715299436706505596949),(1345,47832447107097),(1346,7637807827212045525128),(1347,131947905556497),(1348,1153054010859307213),(1349,53332421533776),(1350,7583981647),(1351,990909030104408197),(1352,35737148006417),(1353,123709689569425),(1354,1022438075987951764),(1355,9335174030110970544343),(1356,1121522215793647785),(1357,1139547611097399511),(1358,222108932644896),(1359,1139547611097129129),(1360,30829305680793252013326340),(1361,76472675419209087589687429),(1362,3726535071503281717254),(1363,885524789128048197636),(1364,30225101070441715888963590),(1365,4169256912227531800580),(1366,17531416839961858464342022),(1367,3959857172),(1368,454892702778335252),(1369,1044931881915957381),(1370,1153060608667254963),(1371,968389931113570457),(1372,8254824484),(1373,1040432130377310230),(1374,391847256133115929),(1375,1071983720276615337),(1376,117661570228361),(1377,30830818381361840832692228),(1378,12080046100),(1379,463904850171043881),(1380,589329282504707861550000816215),(1381,116561924366485),(1382,549493036447842323),(1383,9999671349),(1384,292763115857379348),(1385,47834259185683),(1386,4161200166),(1387,9187491977934352736390),(1388,47831373234183),(1389,31131795439656287464644612),(1390,563003285439946777),(1391,436884902143983641),(1392,47832447205383),(1393,68726725238869),(1395,7382507575),(1396,463906499438485545),(1397,563012082741026871),(1398,309518561313305554164793163820),(1399,100615448477828),(1400,118761551241366),(1401,34156176249234388490338350),(1402,126457663250575),(1403,69521425955105635424518294),(1404,2089231806845364757556692634509333),(1405,17531453733450004876681220),(1406,810742502202318997),(1407,454892702778204165),(1408,3959857188),(1409,8188125263),(1412,792729751416569992),(1414,7382507579),(1415,62128246104143),(1417,55528894382125),(1418,62126769553449),(1419,1842020078028251140),(1420,8389492795),(1421,222105711403052),(1422,936844939492425864),(1423,67627347927078),(1424,7584145446),(1427,391835709247488007),(1428,2398360480549229871108),(1430,508942496181723153),(1431,1040435979809603753),(1436,441403896880578610),(1438,524340),(1440,8389255239),(1441,68725315878991),(1442,123710025187532),(1449,1031423831812767798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695898,get4 s2695898 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695898 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16142d488791591 0x17f62d486470b02 0xfac0a7858b0551 0xc042e6836906de) (w 0x11dc1a782e10bfa 0x1c0c433859708fa 0x118c0e083ef0182 0x14ac3d140c18162)) (q (w 0x17f65118abf065a 0x9b2060c0c114d5 0x148417083f70efa 0xfbc231855d0b9a) (w 0x30606088131422 0x75c136c5fd0599 0x2c41f780c10e12 0x9c424c40c194d6))) (q (q (w 0x1a3c53b86dc83af 0x9c453b870a84e3 0x160c2c283eb062e 0x1c0a0ebc46303ae) (w 0x1cba166c58514ee 0x1b722aec715133a 0x5bc16245fd8c6e 0x156c3bf85fd058b)) (q (w 0x126440485cd0a02 0x21542318a8907ee 0x6dc0728aba8ab7 0xb8436e88170c5e) (w 0x53c1a9870a8bfb 0xfac18b836b04e2 0xb842c185851012 0x8a2138c47d08c6)))) (q (q (q (w 0x3b408f809b02de 0xfd4380870f0e16 0xfac0a783b70c5e 0x1734293836906de) (w 0xb8426185fd04e2 0x2c40eb80b108c6 0x12641c9855c83af 0x173428084630bfa)) (q (w 0xd3a114c463059a 0x11cc1a742718642 0x11dc13883eb0b06 0x2c4114846308fa) (w 0xdac0a741d783ae 0x160c40482b507d6 0x1c2c18b868e8453 0x17342c1822907d6))) (q (q (w 0x11dc2fe834f0a42 0xfbc2ad846308fa 0x75c42a8a6b0162 0x306060872914d6) (w 0xd9455a814f0681 0xd3c40b8a7f06c6 0xfbc2d7847d08ee 0x304382873708d6)) (q (w 0x30653580b100c2 0x12341aa8a331539 0x1214136414f94be 0x53e0b0814e83af) (w 0x75c114c7010e1e 0x9140c941d78986 0x158440b88130a36 0x29ac05881d709da))))) (q (q (q (q (w 0x230411441938182 0x20bc38541d78986 0x1e1c18b85010a36 0x230436e842b07da) (w 0x75c24283ef08e2 0x30453580b10326 0x30446087048183 0x47455540c180c2)) (q (w 0x64e05980b901da 0x44c0868aa30019 0x1ae440b81e3027e 0xfd41db88eb0922) (w 0x2c4235811d02ba 0x4a401a83f883af 0x2cc05c81930c02 0x1c540eb872f153a))) (q (q (w 0x29ac06085f30e06 0x44c4ae84de83af 0x233447185890eee 0x32114c597036e) (w 0x9d408983eb064e 0x205c46688e30b16 0x13fc114881684db 0x162c53b422984da)) (q (w 0x8a424887bb04db 0x17cc23580b107de 0x75c060870314d6 0x177c39441d794de) (w 0x205a0ebc0c103ae 0x1eea114c58706e6 0x165c0d882290856 0x8a6276848507de)))) (q (q (q (w 0xfe43d083771451 0x47e05980b9023e 0x17cc05882290e05 0x17d43824229890a) (w 0x17cc03084ed0452 0x9b41f34229890a 0x11c424283ef0856 0x2932136c7030162)) (q (w 0x394076862f03d2 0x1b8c0b0811f0252 0x8a413687050e2e 0x130c03080c103ae) (w 0xb6453580b30172 0x1e8402a864c8183 0x1bca08fc12907f2 0x3b407840c18182))) (q (q (w 0x75e0778a3681e3 0x20d43d08ae10c99 0x2cc05c826301de 0x30653580c10986) (w 0x3bc50b8ad91585 0x30606086f28453 0xcb4295886709b9 0x13bc0e083f90f42)) (q (w 0x3940f7870284db 0x304136c3ef04da 0x10744ec86ae859b 0x29ac05887290bb6) (w 0x107439443538182 0xd4e0608353128e 0x2cc05c8161023d 0x47e26186e10e2a)))))) (q (q (q (q (q (w 0x47c38a81930e5d 0x64e0f1862e823f 0xd4c166811f14d5 0x29bc16c80c1119e) (w 0x3bc4fb82ac8183 0x19da060c6f30182 0x47e188830d05d2 0x1b22166c3bf07e9)) (q (w 0x184406143538182 0x6413e40c387f6 0x266434d43658186 0xede1e08ad286df) (w 0x30c4cc83c107e9 0x124604c80c287f7 0x148617981971029 0x1d822adc0d506a5))) (q (q (w 0xe34241455d8046 0x5440ac84e30282 0x205c18080850fea 0x15862cb866505c2) (w 0x322d7c07d0121 0x107c09845f58046 0x4da2adc3530ab6 0xf244bf800d0046)) (q (w 0xd4c20f80d511d6 0x156e2ad83530202 0x1ca22fec0f31279 0xeac1a7455b8ab6) (w 0x127452d834b0c23 0xd2e2ef841f08c6 0x1f7c34780b111f9 0x1a3c16082828c6f)))) (q (q (q (w 0x191e28d87b48583 0x1e02326c55b14dd 0xa0c00d87751332 0x218c0b7868f0aea) (w 0x40c0db85608d37 0xcc1b74561902e 0x7440e582670022 0x4611c827d0506)) (q (w 0xa521b7c4b90b4d 0xa8225cc263033a 0x12e2354c57d0b16 0x10d40ac44b981de) (w 0x10d60408a8502a2 0x10844f584211311 0x1b8e37d82a88d5f 0x260439185b504e1))) (q (q (w 0x9c42da89808df7 0x26d44d4853d07c2 0xdba391c9470a36 0x12c44bc436f8842) (w 0x18dc43185830ae6 0x1bfa258c16f08c6 0xfaa37fc3eb0162 0x79a260c4c115fa)) (q (w 0x16dc12887b30a82 0x946279851b0b02 0x1bea2a0c6350d4d 0x107c52d425184a2) (w 0x1bee21087b08b6f 0xca23b0c4210b4d 0x1802163c2c70692 0x99c00d86770eea))))) (q (q (q (q (w 0x1a3c141857504ca 0x1b8233bc16f10c6 0xb6438e477588be 0x1df65898aac8eef) (w 0xfea3bfc1c70aea 0x1f7c4aa801b0166 0x206c0cf896906b6 0x67e03086e102de)) (q (w 0x14fc18187f509c5 0x16743328817010a 0x1b741a985970206 0x167613c83ef0dd2) (w 0x1cb41a9811b0d35 0x9e43ba819f0b3a 0xb7c379419f8e56 0x89e113830e8b3b))) (q (q (w 0xcd20cfc19f0b39 0x1324106837711a6 0x175c3e8829107e6 0x28dc17680f30eda) (w 0x4ec13d896881e7 0x89a09dc31108b6 0xbc4415420d85de 0x89e13185fd076e)) (q (w 0x9f42fe89270139 0x89e13183b7044e 0xc441c982250ac9 0x1e340ac4665891a) (w 0xe141c083a90d6a 0x1adc3c682a8870b 0x205c108824b0d6a 0x5840b183850aca)))) (q (q (q (w 0x1e9c172852b0cca 0xc9c13885d50ba2 0x15e428d8ab50dfe 0x26042da85a90b06) (w 0xab423882df0de6 0x1dda0cfc729033e 0x140452e8641058a 0x13640dc833c870b)) (q (w 0x1ba40dcc4ff09b6 0x1bac36f85fb11da 0x18dc3bb44ff87de 0x1acc0dc88ec8acb) (w 0x14ac27f85650de2 0x16042c185a90ba2 0xfbc1c285cd0af2 0x6e60cf82df0b36))) (q (q (w 0x160c52e85650c81 0x6e416f83490a4e 0x6c00241b9833e 0x15d41338781023a) (w 0x1a3c0b788630506 0x11c40dc4005844e 0x1d6433b86fc8037 0x246433741b98472)) (q (w 0xe161888a9d0a9a 0xe1437582df0371 0xc44246835514c2 0x1bcc002872a8373) (w 0x6c16f86e10372 0xedc0614005833e 0x1ee448d85fa8037 0x6e608188f28187))))))) (q (q (q (q (q (q (w 0x4821c2c5a9040d 0x13fe2fd81218ada 0x2862293ca870d81 0x674590454d8376) (w 0x298434083a28acb 0xc3424683551636 0xe8e188822f046e 0x18c04845a98dd6)) (q (w 0x51c2418381015a 0xc0444881510282 0x89c3878103027e 0xb8440b86fd0102) (w 0x58c36a86c105be 0xfbc37585a902c2 0x1b82031c2ad033e 0xe0603182ad120a))) (q (q (w 0x14b445a85190aa5 0x1cb42b087028907 0x1914350848307de 0x129c2de801102d2) (w 0x1417789f30136 0x58437082390616 0x1bcc15680630702 0x13fc369400585be)) (q (w 0x1436282df06a6 0x584370823913e6 0x1615680630702 0x22d2008c1e10ca9) (w 0x16b2031c5fb070a 0x130c45a850109fa 0x160c10341e18b36 0x1d3a103c637058a)))) (q (q (q (w 0x81c3a6855b03c2 0x8e416f82e10df2 0x67c3a882d90e36 0x1623880050dca) (w 0x25c20cfc7650869 0x164429405780ae 0x14bc19782fe83c3 0x122c2688488840f)) (q (w 0x1ee410580c2858b 0x83c29d40c39642 0x15b43b683818ba2 0x17ec0908702870b) (w 0xab41d186e08243 0x1214002859b0ffa 0x10d21d1c2ad060e 0xc040cf44838496))) (q (q (w 0x78c12581031122 0x1ae407988170e06 0xab41d1816307de 0x142cd85f3090a) (w 0x1ff41568307090a 0xc1c24280050b36 0x5843644005855a 0x1615683a3000a)) (q (w 0x205a0cfc52d1231 0x3cc38a43a389aa 0x25c2079c54905b2 0x186c31d867f12b2) (w 0x131441944d18c2e 0x2640508ad10aee 0xbbc01c84d101ea 0x1f3448c83f507e6))))) (q (q (q (q (w 0x26c49a83bf0b62 0x29b42a4811b0e2a 0x16741aa848b091a 0x3cc16c80610b7a) (w 0x1ae406a89d68133 0x1c540b187030206 0x1407980990143 0xe8c35c409985b2)) (q (w 0x264002872f073e 0xd9204cc48d0726 0x1bcc13187e315c2 0x46c1db806105be) (w 0x1416c80990142 0x2e405986048133 0x26416c86c68143 0xe142a081a681e7))) (q (q (w 0x7043d083770992 0xfe401d83f5000a 0x17ec16b40f581de 0xec2b680f5151a) (w 0x285c1fc83f50416 0x3bc00281c10c0e 0xb7c1a940f381e6 0xfcc26486d301eb)) (q (w 0xbb456a876d0bae 0x3cc0eb809901e6 0x69e04c86c881e7 0x4a41e080b91111) (w 0xfe419883f5024a 0xefc05c89748417 0xd5424583f5024a 0x17e433f805685af)))) (q (q (q (w 0x99417a86530caa 0x131407680e90aee 0x24641fa83f3041e 0x11441df842f0f9a) (w 0x1234245835514da 0x3cc0d385bd00c2 0x194c48c864e80af 0x15c1ca80c30a5a)) (q (w 0x1bcc079848d06aa 0x2641a9872c80af 0xd416b405780ae 0x82c09483f9072e) (w 0x25442284099891a 0x158a079c571077e 0x4ec39584f30a36 0x13141888577044a))) (q (q (w 0x1f3448c82ef0a56 0xfc407683930136 0x70404c8451085e 0x184197848d06aa) (w 0x69c002848b0b7a 0x10bc2fd40058e5e 0x1d8c1f9800508a2 0xd5403085bd01e6)) (q (w 0x15c379848b091a 0x1f344028918800b 0x53c51386ab08a2 0x122c1aa800514da) (w 0x1842de8057091a 0xab2002c2df034e 0x160d3800502c2 0xecc1b1835f0975)))))) (q (q (q (q (q (w 0x1b84258872a80af 0x3ce00287288133 0x243a0a7c6c90696 0x26437941a785d2) (w 0x8dc35c409981e6 0x8de30e84c08417 0x16d411b83f704e1 0x146c24785810b06)) (q (w 0xb7c07984630132 0xd3c2808a428133 0x12741c989f50a9e 0x1b2429685b7083e) (w 0x4211bc4630e5e 0x30c0cc85b30462 0x12e459085fb00c6 0x118c11b872f0de6))) (q (q (w 0x1b8407980990e5a 0x4616f80f30bc6 0x133448c8b0d0475 0x25042838505115a) (w 0x1cbc39584a10a5a 0x18e00880990dc2 0xe84188808b03a1 0x193c48b867d03e2)) (q (w 0x22d44fe8357161e 0x1cbc29682391232 0x16f403184a70dc2 0x1cb40088099000a) (w 0x19f459683a08023 0x1414337864f1636 0x18e2a885530a0e 0x1cba045c8df0e05)))) (q (q (q (w 0xab41a582ed0f72 0x4c204cc6c901e6 0x41c061c01f0fca 0xb9420f87030206) (w 0x8c63dc870e820f 0x7c09a80c905f5 0x8c420f810311ea 0x8d445a40c9820e)) (q (w 0x24641988aad15e6 0x14b445682071136 0x1b22083c2ef05d2 0x4404c814f0192) (w 0x1dec497409981e6 0x1df2064c0ef05da 0xbfc2e883310ade 0x53e17782e91136))) (q (q (w 0x13241fc877f07e5 0x71c074884a8463 0x1f443ec85371626 0x1f4457f85d70136) (w 0xf045898b28846f 0x4ea11dc3f50f02 0x474259896906b6 0x15dc58d845b02ea)) (q (w 0x8ec07483f10c02 0x173c11884cf0662 0xba425080c9029e 0x2e4552413b85de) (w 0x152409dc13b0002 0x7042ce85bd046e 0x1cac0088099055a 0x3b419883f8829f))))) (q (q (q (q (w 0x8c61e08a7482eb 0x8dc06481070275 0x1cba09dc1c10b7a 0x41e06481c1020e) (w 0x7fa11bc2df0df9 0x1924198806312ca 0x81c45689191136 0x4ec08382370a5a)) (q (w 0x1cac06481c1000a 0x441568099029e 0x3b4198840280c7 0x118c128848e820f) (w 0x143445a413b8bbe 0x2ab431982350c9e 0x4ec397414f834a 0x7fe29687a0834b))) (q (q (w 0x69607980ef034a 0x3cc0d2808b0e29 0x22e00880630132 0x22d20d2c2651429) (w 0x15cc554823507ba 0x14b40d2814f099a 0x8b413b8618829f 0x2464197814f03ba)) (q (w 0xc14265414f8a5a 0x41c0ff80e9029e 0x16f44fc872f0a5a 0x3cc09d84a70382) (w 0x264045801100c6 0x41e5a986f281e7 0x41c070c0e10de5 0x4403180f30192)))) (q (q (q (w 0x193439680990116 0x1cc2002c2df000a 0x221c39840118ec2 0x1cc2008c0050022) (w 0x117c3794063800a 0x1bca045c72b0dc2 0x26639686e115d2 0x283c38140118022)) (q (w 0x1c0a008c01100c6 0x176421087b10116 0x4600884fb09f2 0x732045c0990559) (w 0x4a407286e3032a 0x205c0b0816f0606 0x434089894c8133 0xc0c0408435011e))) (q (q (w 0x1444c888170496 0x1cc42c983ef0132 0x26639486c9000a 0x2cc05c8507034d) (w 0x28944b485d7104e 0x26439782390a5a 0x1cb40b7808b0e06 0x44364872b0dc2)) (q (w 0x4637982ad0e52 0x4400284b70e61 0x17d2008c0f505be 0x29241f68137132a) (w 0x44210847101aa 0x14f4477401180c6 0x22e3fc83d880c7 0x66a04cc5d90e45)))))))) (q (q (q (q (q (q (q (w 0x273424a40c9832e 0x228c19e40f388fa 0x137c152853d0802 0x3244a140f589b6) (w 0x32613180b30172 0x138a083c457092d 0x41a09dc4a514e2 0x11ec468410788ea)) (q (w 0x65e17e879a829f 0xd1a00dc01b07f5 0xd4267419b887e 0x6960e381290066) (w 0x69e115822d120d 0x71e38380610e09 0x12fa0eec0170e31 0x87c34241ff89ce))) (q (q (w 0x81e0f181b70cb2 0x1ec2115c59b0f21 0x1cda116c4230bca 0x1a1a11ac061000a) (w 0xfa4195423786ba 0x2dc05f80f68477 0xef41ec40f784c6 0xfb213bc0b704a3)) (q (w 0xd8424b42d788ca 0xbfe22a849685f7 0x28c202dc15d00b5 0x2cc2258601077e) (w 0xc1634480b9017a 0x28e2198c033024d 0x45c09f434b8822 0x106408287ca827f)))) (q (q (q (w 0x2d405d860086b7 0x136410d8544816b 0x140c167421b89be 0xb5e20f82d6859f) (w 0x23521afc47513bd 0xf2415f436184de 0x14c43ce4363819e 0xdde449886286cb)) (q (w 0x8ee210823b1475 0x12ea031c33700c5 0x91c0ad439f8a3a 0xe8e23f8a02848f) (w 0x155a1d9c56f1179 0x125c24d845508c2 0x13641c684048783 0xe3420343dd8b2a))) (q (q (w 0x1240de43e98712 0x165419b88008093 0xfde230862487e3 0x52a1fdc1ed0621) (w 0x13c42d3415782ae 0x11d450144038bca 0xe942f28492885f 0x7fe25281fe88a3)) (q (w 0x4c216bc0d505ad 0x8c3db44558842 0xb5c4ca813707ce 0x3fc205402388ca) (w 0x115e27a8a548817 0x116e08480ff0019 0x1c7a231c3af0125 0x2294342448f8836))))) (q (q (q (q (w 0x1842249c401040e 0x176c1a543a5874a 0x127423a83a48697 0x45c42743a5892e) (w 0xe2c57a449b8b32 0x22e41fb895e893b 0x17ac1d2c411074a 0x22d40f589688963)) (q (w 0xcec4de44b38a0e 0x13062f388c68973 0x2102262c3af069d 0x91c45744d19162) (w 0x18e2ca806289ab 0x13ee08b8599081d 0x164420983c50809 0x162c14d840e880b))) (q (q (w 0x18e2728062881f 0x1da21c0c3810ba9 0xcec4e7450585ca 0x14360b087e08a0f) (w 0x166413a81110549 0x36606c88f08a33 0x1e0a297c0d5025d 0x1fec4ea453b81be)) (q (w 0xc8449b454193c2 0x154608a85068a9f 0x2372230c461069d 0xc9c0e4455388ba) (w 0x27142a089288ab7 0x276a2a0c3c50826 0xdac194456185da 0x34c3644027804e)))) (q (q (q (w 0x41409a436b8de6 0xacc0fb82128ac7 0x2e400987aa83ef 0x45c505421390a6) (w 0x114c1a1844c8adb 0x113610f82a88687 0x114e2cb81b71152 0x2a615980a911b1)) (q (w 0x1632088c1110679 0x12942cb80a9056e 0x80425e40a984de 0x6dc0f381898312) (w 0x114a100c0a9094a 0xe240c481e70222 0x2a4100869909b6 0x9bc25285970016))) (q (q (w 0x6343af88d48017 0x44625281888153 0x165c0dd88a30d31 0x2c006826f094a) (w 0x2a613784a50152 0xf1c138839f069d 0x12c15482bd0b1a 0x79c13784d7067a)) (q (w 0x2a425286a5133e 0x19e20c4c53d0b2e 0x1e1400642018376 0x8060dd82010567) (w 0x1294005818909be 0xaca0c4c5970152 0x136a159c00d031a 0x2a400584a50402)))))) (q (q (q (q (q (w 0x114c45242018b2e 0xacc0dd86990096 0x2a4005826f094a 0x2a610081890402) (w 0x6262cb833b0351 0xd3c165853d0a51 0x3441e8325097a 0x19e425f41a9894a)) (q (w 0x4440f387f70352 0x165c26f84d9036e 0x2a40c4800b04de 0x172429441a9894a) (w 0x79c2c681b706e6 0xc941a787f70796 0x340c684bf097a 0x2c13785970222))) (q (q (w 0x6a419b84a50312 0x1464006400b8152 0x50423b81528153 0x63600b87268223) (w 0x9bc0d4c3030541 0x21ec00584d30b2e 0x4ec0db844c8403 0x804137859703ce)) (q (w 0x4ec16e85ba8277 0x22640678363086e 0x33e08684a50b2e 0xace2dd834d0a89) (w 0x269215ec0050e4d 0x165c0dd84e30a56 0x9bc2a68201094a 0x3407183608403)))) (q (q (q (w 0x4ea067c0cf0402 0x1c9c08b82c905b6 0x1cc40678725002e 0x1f02005c00b09ce) (w 0xd9c32340cf84e6 0xc3209dc51b11ee 0x83c3ce4201823a 0x17744b5420f8ed2)) (q (w 0xb2e2c887da8593 0x65a16ec47b0935 0xf2c1af4197822e 0xd7e1e6840a864b) (w 0xf721b0c41f0a5d 0x36c11d4363866e 0xd9e0598a1e8477 0x3d2015c02b0ab9))) (q (q (w 0x69c11940f58b2e 0x7ec0fc8156834f 0x116423b849883f3 0x8ce00586f283f7) (w 0xdce2fb86ad0701 0xe7e3f681f11019 0x77639081dd0e2d 0x1cac22f822d0e05)) (q (w 0x8b637084230806 0x15fc455836b1335 0x8b437985a30806 0x183c2f284230236) (w 0x290411d422d8846 0x1ebc2a584570e4a 0x168c2bf857d0b36 0xd6a1b5c6f30846))))) (q (q (q (q (w 0x13d439588ad065a 0x1cb42a587270596 0x179439784230e3e 0x36c01142cb8e4a) (w 0xb2e37984230596 0x16ac46288510b81 0x23e43b5878c878f 0x25dc17287030e56)) (q (w 0xf1c39689ef15d6 0x1cbc16586e10472 0x176c2f287150e66 0xb2e37984230bd2) (w 0x16ac2e982ed047d 0x18439787330a5a 0xdbc3968725045a 0x1ebc1b587030b1e))) (q (q (w 0x108c16587b10b46 0x27c2116c6f30b36 0x13c44f2423f819a 0xdae17687148597) (w 0xbee23d82fb116d 0x1cea1b7c3b11275 0x1e721e3c061000a 0x2a5425f437586ea)) (q (w 0x79a1e5c187064e 0xf762c4827314fa 0x22da17fc47705fd 0x86a17dc2fb0aae) (w 0x50421c440b867a 0x10de26487a08283 0x1fd207ac1b101e9 0x21410f833d0096)))) (q (q (q (w 0x21ca042c8a50712 0x86c0de8349000e 0x26d42528085094a 0x5b4302408589ce) (w 0x8ec2c58190837b 0x845224191918a 0xc4206cc0db01b2 0x14443f640db845e)) (q (w 0xe2641c82928477 0x4ba1f6c32307d9 0x145457144398eca 0x1fb2226c6a1068e) (w 0x1dc12b445387f6 0x12241ab85be80ef 0xd6442d4257888e 0xd66002873286af))) (q (q (w 0x119a22bc2d31261 0x15f440f44598bbe 0x6e570801a88cf 0x91e0ad82471611) (w 0x12260a385e102b5 0x141a24cc5070019 0x9bc506449b8212 0x1cbc2f384d089a7)) (q (w 0x138e16886f289af 0x502283c3171035 0x95c50d414188ee 0x14462d5839f0ed2) (w 0x2442297c2f3129d 0x99c56642138426 0x10401f829e8a97 0x1d1c00b873a8a9b))))))) (q (q (q (q (q (q (w 0x1576407872e8aaf 0x1cbc12486310e65 0x40c0b545838aba 0x5bc330416b85aa) (w 0x6540e781cd03d6 0x40c096829f00a2 0x1b843f58447087e 0x138c2d58b030fda)) (q (w 0x5ac12487330e5a 0x3542ae87290e5e 0x160c39288b30626 0x40c4ee416b8e5e) (w 0x1fc111416b82d6 0x994052407f836a 0x2963f6827f0a2a 0xa0a0dac5390f39))) (q (q (w 0x19820e7c7ed03e2 0x6d60e780a5036a 0x2cbc39688a70ba1 0x9940da816f0dc2) (w 0x1fb413f828304c2 0x10fc22382fd039e 0x1ca416c87330b56 0x6ac11141b58aba)) (q (w 0x1e740ad80810a56 0xe1229cc15f0d72 0x12a413d8577034a 0x2cbc0d2872c84f7) (w 0x9ec13e82610ae6 0x10ac1cc879a84f7 0xf2c130800d047e 0x1cac0f884f304fa)))) (q (q (q (w 0x10ec3f6827b0cc2 0x1aac05884450e4a 0xd1c302802f0cde 0xbf412d853904d2) (w 0x1ca4223843f0b56 0x1cbc2ae82d90e66 0x6d405980b909ae 0x1caa0f8c16b0d92)) (q (w 0x2094006855b111e 0x3c40948727006e 0xd1c302802f00aa 0x1312130c6e104d2) (w 0x56c04985530c96 0x56a13dc25f00ea 0x14ac13d800d00fe 0x1ae43ce882504be))) (q (q (w 0x2cc0f8826102be 0x16ac0da80b10172 0x111c222843f0e4a 0xb6439982fd0876) (w 0x1b242ae87290e5e 0x1fac399407f82d6 0x1fc0dac2d902d7 0xf1c3a3407f89c6)) (q (w 0x8d611a874283e3 0xffa12fc44715d9 0x179c2a242618c76 0x12f4190852884f7) (w 0x63c27384a503fe 0x4ee09d840c870b 0x5620b2c02d02c9 0x26409d43c78096))))) (q (q (q (q (w 0x1a941ee80f48133 0x1e7207ac4a509ce 0x139c4d1813b8a56 0x26a21e5c733094a) (w 0xa4405832706da 0x2aa21b6c4e7094a 0x7ba1eec27f0166 0x14a445040898112)) (q (w 0x288c249808887ff 0x139c25281b11532 0x10ae4c38492881b 0x171c4e083fd0c5d) (w 0x20f425e888d07fb 0x231421381890b42 0x2c1dc8009090a 0x129427383cb081a))) (q (q (w 0x26a429283fc8773 0xd241c6840f0772 0x109c21584df0436 0x12142c788c50b42) (w 0xf2c27384a51346 0xb1a1dcc703081a 0x81c44685450316 0xee420681030c5e)) (q (w 0x139c25289a30016 0x320c5c7030796 0x171c2e588990052 0xd8c2a281e31142) (w 0x104c4188189078a 0x1294273800b081a 0xd4c39340298b1e 0xa400583cb040f)))) (q (q (q (w 0x12944d1818b141e 0x26438183cb09ce 0x2a7c42a40298796 0x3d454c40998016) (w 0x62e20d8a5681eb 0x63c1a480070815 0x26a40ff87ff03fa 0x1e27384a50b1e)) (q (w 0x7fe14d829902b1 0xa662d085e90e51 0x231414dc4170e51 0x17021b1c029058f) (w 0x7fc2c643b98ade 0x240f283cf0b76 0xe2c1c3832907fe 0x2b5c0038349069a))) (q (q (w 0x6ec26c800b083a 0x12942c784e709b6 0x3162f880c4870f 0x231425384c3070e) (w 0x7fc4e043878532 0x79400482b3079e 0xe341c783ff10e6 0x86c0db8349069a)) (q (w 0x139c252858f09be 0xffa0f2c41d0016 0x22940f188a106d2 0x139c252800703ca) (w 0x130c1c380c50016 0xd8c14c88c5094e 0x1d0a003c7030052 0x108c507872500c2)))))) (q (q (q (q (q (w 0xd8c4628007040e 0x1c0c014800b09ce 0xafc0dd886a800f 0x1a940f38a1304e6) (w 0x147c0fc84bc818b 0xf7c19389af018a 0x12942c783e307c2 0x2c14c84e70132)) (q (w 0x26a428085c0818b 0x26439985ab018a 0x26a428087ec818b 0x7d20f2c0990e66) (w 0x55a0b2c4bd02ca 0x2b2c01380990016 0x17940b2851f0a3a 0x9e25284e70016))) (q (q (w 0x2662dc84331381 0x2641e782b71045 0xca41398009004e 0x59428f851d03ce) (w 0x1a9400584170bca 0x79439484a509ce 0x1c4628299018a 0x1032003c0290e06)) (q (w 0x1e381800701ea 0x162434e84010111 0x6c42c782a1053e 0x7dc004c4ef14ae) (w 0x76401f8aee8017 0x282c0d8800b1566 0x87c452869d0b12 0x2bba004c4ef0012)))) (q (q (q (w 0x13bc0d8800b1566 0x243e386850096 0x2638184ef0362 0x1b82005c8ff0dc1) (w 0x2c447a40278012 0x2261dc827e8053 0x1c004800b0e55 0xb9458a87148133)) (q (w 0xb44137887b11ae 0x1c0c04c86f30dc2 0x2f439240998012 0x53a062c6f30fbe) (w 0x176c0628745082e 0x1b24370897d06a6 0x1c0c4be8009000e 0x1ccc16f80990e66))) (q (q (w 0xd2c39340c58132 0x26439980c50022 0xb0204cc009000e 0x10ec1bb40c582de) (w 0x233443d40c5818a 0x26439740f584de 0x53e1cc84988133 0xe640a782751185)) (q (w 0x1ccc47f872a82af 0x796238892882cb 0x163c1af80ab0a31 0x340dd87ce8157) (w 0x2ac00f814f829e 0x2ae381841b0216 0x53e0a783cd02ad 0x291a055c0ab0d91))))) (q (q (q (q (w 0x1c941e289c513a6 0x53e2c785a5029e 0x5940abc03d0de5 0x163c1d1814f07de) (w 0xf42b586f2829f 0x1c0c0a7872b007b 0x1c05583ef0e5e 0xfbc01e414f804e)) (q (w 0x1cac01380070156 0x53c2098725000e 0x1c92013c703022e 0x1c9c0b280610022) (w 0x9c3978009000e 0x1bca004c0090dc2 0x26381800901ea 0x2600480990e51))) (q (q (w 0x9e00486f50e51 0xaea01ec2070e65 0x1e741358b0104d2 0x16ac0b0820d02de) (w 0x268400440998de6 0x53e3de89c48157 0x6242ac8ab30019 0x9c00484eb1346)) (q (w 0x59638185190156 0x6ee00488710155 0x1c0c00484eb0315 0x2b740ab418b8e4e) (w 0x15b42c4816482af 0x1b820b2c7030362 0x1c9c0b286c902ae 0x55e01380070316)))) (q (q (q (w 0x13ac39382e30e49 0x1cca0abc1570012 0x2405581658bb2 0x9b40abc1570157) (w 0x11141bb86e08317 0x294c081872503de 0x55c1f787030d92 0x2ac003872b0012)) (q (w 0x2643704157804e 0x9e439581570316 0x9c2a480070986 0x1e05581bb0012) (w 0x1c37980f50e05 0xf1420983e4800f 0xd3c3de83ec8013 0x292406f800c804f))) (q (q (w 0x227c364409983ca 0x2ae39284ef0b1e 0x1c9c055804f0499 0xa4401b80f6809f) (w 0x1b22055c2630526 0x168a027c04f091e 0x1e4c39485e90b1e 0xdac00340f58b36)) (q (w 0x98c0e140f781ea 0x108c2c7897282af 0x3dc0ab80068317 0x6c446486ea8363) (w 0x13c36487290846 0x3448088aa8363 0x27fc07280fb0202 0x108c00381b10de6))))))))) (q (q (q (q (q (q (q (q (w 0x40636480f70e52 0x23143098b150dcd 0x62c39981010846 0x13c36480f70e52) (w 0x2b1207ac0f50e2a 0x41409880b105a2 0x1cca07bc41b000e 0x262439941018592)) (q (w 0x62e38a858f0456 0x1ccc4c480610f89 0x1c542c7859b0316 0xa1c2c780848317) (w 0x3dc242804f000e 0x3d426b85490b7a 0x214145872a810b 0x3d4210878f09ae))) (q (q (w 0x3d2042c18b0e2a 0x231439584d70516 0x64406c813681ef 0x135c00586f30f5a) (w 0x1c94462804f0e56 0x1c540c5808501ee 0xcdc24084048017 0x3660f18384810b)) (q (w 0x55a005c00b0d91 0x1ea400340f785da 0x34c379418b8016 0x6c622287248323) (w 0x2a0ddc5610d75 0x3d44da852b15ce 0x1cca005c72b000e 0x138437940f58316)))) (q (q (q (w 0x265c058800701a6 0x34e02786e10016 0x34c3938a6f01e9 0x70c00887268387) (w 0x129c02780f501a6 0x29bc3e1800b8016 0x62c00584210e66 0x1d41da400b8d92)) (q (w 0xfa2008c8190296 0x1bca024c3370092 0x1ea459e404f90f6 0x14c428540d3800e) (w 0x62e2ce873281eb 0x1dc43b940d381a6 0x2c08d82790182 0x18020e1c00701a6))) (q (q (w 0x154400641e592ce 0x70c1e289c503df 0x34c13c80c10e4e 0x70c524800b0236) (w 0x2312060c72508e2 0x2ac437041f58386 0x70c131872b0e3e 0x34c06081f5017a)) (q (w 0x1c52060c0070016 0x25842a041c389ae 0x53a0fac3c507e2 0x2161e28413010a) (w 0x2a0a7c0c10e65 0x53c0fbc0d315ba 0x248406681ee83f3 0x23142098085078a))))) (q (q (q (q (w 0x14340fc87170826 0x9ea0fcc00b000e 0x27641b6804901b2 0x163c25284e7136a) (w 0x34c13c8007050e 0x104c38f84c10182 0xf1405381ee8093 0x29c19d8782814f)) (q (w 0x104c1e2858f1242 0x1c92024c0850092 0x53c0fc804903ee 0x21620b88c88093) (w 0x2143b889450e79 0x34c060800b000e 0x21423d81f4810b 0x1241638729082e))) (q (q (w 0x1c2b480498e4e 0x34c3ba800b09de 0x139c2b44085800e 0x1c00580490e56) (w 0x3244244007810a 0x2e13186510fc6 0x1cb2024c47b0e89 0x1ccc003808592da)) (q (w 0xf5409c40a78e5e 0x1c0a060c3d304fe 0x119411f40c985ba 0x140c1d980c081a7) (w 0x3662c888368183 0x10120a7c27107c9 0x220a0f7c4170782 0x2f42b985710956)))) (q (q (q (w 0x7de2298b1a83eb 0x7241918553069d 0x11420fcc7bd00ea 0xeac22c41ff88f2) (w 0x86e47c86f2840f 0xa7a10fc43f0915 0x184c1ee422b92f6 0x8fe2d5883b04ca)) (q (w 0xc442e081eb1571 0xb6c379424d87f6 0x9ee14286f284db 0x1bca142c7670de5) (w 0x35c37940dd81ba 0x38e07186f281af 0x1bca0c1c1830de5 0x614379426f84de))) (q (q (w 0x63e13c818e830b 0x1bca145c81f0de5 0x236c37942919022 0x85e10b86f28533) (w 0x1bca159c8d50de5 0x26ec37942b78d2e 0x21e04386f28577 0x1bca15fc8d90de5)) (q (w 0x1de437942c19042 0xb2626986f2858f 0xf2168c4670de5 0x1f5c533403d84f2) (w 0x15d444142798636 0x5600a801307b6 0xb6e39f80070e75 0xa0a16fc911024d)))))) (q (q (q (q (q (w 0x2bea18dc0bf1396 0xa5613182950a42 0xa5204ec2f10139 0x5b40b4881505e2) (w 0x84410c809482db 0xf140a74295809e 0x107c01143238822 0xca621f86608047)) (q (w 0x5a40e581ed0fd9 0x1d2c16e87128693 0x1cca1a9c7410eaa 0x10bc138406180c2) (w 0xf142088a0913a6 0xd8e2bf827a86bf 0x4c409a80c70ec9 0x5a60b4861e86d3))) (q (q (w 0x7421b5c35d0a29 0x5bc1b5436d80aa 0x77e0ef8b011632 0x2a0c41a84370451) (w 0xc321b5c0b901de 0x3bc17a41f783ee 0xdcc1df865707ea 0x7b418e42f58f2a)) (q (w 0x170c1888447087e 0x16ac3f585c102c2 0xee01d8aac83db 0x203218ec2ef0c71) (w 0x17cc55a41eb83d6 0xd0600388170682 0xcfa055c0bd0155 0x164420b80d9064a)))) (q (q (q (w 0x17141028b1e81b3 0x1c1a680d8840b 0x205401b878881b3 0x2fe05f8278806f) (w 0x1cb213cc47d1259 0xd363988325800e 0x2a821b9c3831245 0x1e2c40a4377806e)) (q (w 0x180408f42f385e6 0x255c370438383c2 0x7e606f81f8870b 0xdd61ba853506f9) (w 0xdf638280170e0d 0x175a1c3ca690705 0x27f41ca866f096a 0x2f42968443087a))) (q (q (w 0x3e4001805e871b 0x87c33781f680bf 0x1b820fbc1630736 0x61437041db83b6) (w 0xe3e4458526830b 0x1b821cdc9fb0dc1 0x21426b406780ce 0x3fc40e43b3800e)) (q (w 0x1c9a1dac41b000e 0x4061d980610202 0x40439286af0e65 0x135c003872d12da) (w 0x8e06a80228203 0x4ac07380eb1111 0x8bc32240e7824a 0x834186831105d2))))) (q (q (q (q (w 0xc3600c8490845f 0x6ac02743b3806e 0x1aea1dcc26f0542 0xf0635e86c3002e) (w 0x9bc2a682990601 0xf3610b804e8797 0x35c096802106c6 0x201c00640d78206)) (q (w 0x64409682d10796 0x261206bc0d70206 0xd8c181883d0226 0x384027882507d6) (w 0x2c72168c57d08ca 0x1aec54980750042 0x1b2400b815d001a 0xf2e086811301ae))) (q (q (w 0x84012814d0781 0xf2c366800d02ba 0x166c06b8113021a 0x1da418481ca829b) (w 0x1f2414f86e1032a 0x72c51e814c8397 0x1ccc02781670602 0x9bc2ce83630532)) (q (w 0xb442be85790282 0xeb42d7414d8b32 0x29e40a8834f0286 0x15e40a0829d0082) (w 0xc020a1c07d0afa 0x50c14f81cb84da 0xb04364815d0782 0xb440a680dd135e)))) (q (q (q (w 0x50e2cd80d70b32 0x13c45e80930e91 0x1d43a287330b56 0x9bc06e82b30b3a) (w 0x5344d783cc829b 0x17ba0a6c725002e 0x10a423b84970b3a 0xeb41d8834f08d2)) (q (w 0x166c1e0814d074e 0x35c364815d0286 0x225c0e6414d860e 0x8440068025011e) (w 0x1b8403981950432 0x59c08983b90542 0x209413d828b0606 0x1b240a680e1009e))) (q (q (w 0x960a180d704de 0x94039c1170799 0x58435f40258286 0x58c36741438d6a) (w 0x1664039414d82ba 0x84415b808e80e7 0x1cdc02780870102 0x1d418082a1002e)) (q (w 0x26bc06e82b304da 0x1cda043c26f079a 0xd8c00b802d147e 0x23e2be89af01ba) (w 0xadc14f82110869 0x9b41638301009e 0x59e13780dd0566 0xc0c006854d0869))))))) (q (q (q (q (q (q (w 0x1d4402788250496 0x1d3c00b84ff0e6e 0x1d5404781670b2e 0x5843a18087046a) (w 0x5340a180730d92 0xf32012c02501ae 0x21e3a980738b26 0x21c0b080730dad)) (q (w 0xa82039c0d7004a 0xc0402780211356 0x8614c827b00ea 0x1b5c160800d0b26) (w 0x374010408784de 0x5843a989af0b26 0x1cc089810d010e 0x35c137814d0286))) (q (q (w 0x11a40084021804a 0x247c1b783a7075a 0x3404080dd00ea 0x43408982110023) (w 0x1d415b8090804b 0x2a4c06580dd0566 0x1aa42bc8141135e 0xc0c04080250542)) (q (w 0x96010804f04de 0x1ce35180d70d91 0x201c0084025804a 0x32c2be81bf1372) (w 0x72c14282bf053e 0x153414a40118582 0x44454981cb053e 0x94039801100fa)))) (q (q (q (w 0x140e340118042 0x151c2af40218e0e 0x9a410f8802804b 0x21e0a6814280e7) (w 0x182047c10d100d 0x37c01340919266 0x32e41f8488804f 0x3d206bc2090409)) (q (w 0x16ac2e140dd8a66 0x446197837481eb 0x69200ac0bb0029 0x13dc37040bb8942) (w 0x50e12786e08283 0x1b820a6c17f0dc1 0x96437041678482 0x69612d86e082ff))) (q (q (w 0x1b820e3c4f50dc1 0x13b437041cb89d2 0x81612e86e0839b 0x1b82104c2450dc1) (w 0x1bc37042118486 0x1b603686e080df 0x1b82035c06b0dc1 0x60c370406580ca)) (q (w 0x6ae0d586e08307 0x1b820d6c1ad0dc1 0x61c37041b38366 0x6be0d786e0830f) (w 0x1b820e9c1d30dc1 0x75437041d983b2 0x6fe0e081be83ab 0x13f20c7c1c1031d))))) (q (q (q (q (w 0x70427c42358382 0x1c60e080708483 0x63a0b4c1690fd9 0x70625f84bb03fa) (w 0x7f62cb885d09bd 0x90e0a084230c11 0xbf414f81ab02b5 0x2a4451a4245822e)) (q (w 0x982127c15d0497 0x3c41c14259839e 0x9762f2863e84b7 0x2e409380130501) (w 0x21740e681d48027 0x1b405441d5840a 0xa2e0d7800c8153 0x164c2bd829f1132))) (q (q (w 0x2d41288600852b 0xf642ba8ab084a3 0x98c055827e8533 0xace1e28a8e853b) (w 0x7fa15bc14113c9 0x11ec39a41ff882e 0xcf40258658857f 0xa7a025c1fd0fba)) (q (w 0x2202163c1af135e 0x15c407789bf098e 0xcbe00b872485a3 0xa941728589117d) (w 0x217455d80e5053e 0x14392433d8b2e 0x74e0c381d286c7 0x4660d78119053d)))) (q (q (q (w 0x4d4098898d0fa5 0x49a00fc01f0216 0xb2201ac0350072 0x263c4d841af8306) (w 0x101c24e81588593 0x26c419688ac86df 0x14d422043758b22 0xb261e282c8874f)) (q (w 0x26c21d6cae70e11 0x2a201fc03f0086 0x19c3f4404390ba 0x762054c131026a) (w 0x33e14f82a5019e 0xa4209ac1ab03cd 0x7340ec4185830a 0x6f41a341e790ba))) (q (q (w 0x6f628585091602 0x5f2148c35d0bfd 0x1944a5417d8282 0xbbc29b87a48773) (w 0xf2e453879c8783 0x2d12016c02d031d 0x3217fc3f705fe 0xa2a033c06700da)) (q (w 0x2ce2067c0cf029a 0x84c092414d885a 0xa2e18c8a7a8427 0x59e18a816702b5) (w 0x30639780c10e55 0x3ee09b80fb00cd 0x73410481ad03b1 0x19408a86208413)))))) (q (q (q (q (q (w 0x227218ac33b0366 0x6540d988810fd2 0x6fe10c81be8367 0x6fa10cc1c50f55) (w 0x110c18f4045808a 0x9dc13383db1562 0x2de00180b7077a 0xa120dfc31f07b5)) (q (w 0x98c32842778216 0xc66271871c850b 0x2a16fc2df1091 0xce2173c2eb05ce) (w 0x50c49f42eb822a 0x1ac4c1814a8287 0x2804237807900ca 0x1e41dc4065840a))) (q (q (w 0x7e60fc834f001a 0xc7e24e83c7067d 0x156a19cc9111101 0xb9c0ab433b81be) (w 0xb9e13881c882af 0x122c22282890e65 0x2a7415643b9869e 0x19bc24584450e66)) (q (w 0x1cbc48483b906e2 0x12321dcc7251256 0x54018884314b2 0x2f4153892b0256) (w 0x1c521e3c7250e5e 0x19bc04b817f153a 0xe3c1ca806f00f2 0x1b24495848d0726)))) (q (q (q (w 0xd44392872f078e 0x42c09640978772 0x280448e809482ff 0xc421cac205012b) (w 0x26c2468355034e 0x1bc1028a008137 0xdc41cb834f0d72 0xb6438a82890136)) (q (w 0x123424584450e66 0x69e49585490d92 0xe5c14483950d71 0x12341c985490136) (w 0x39c1cb86728623 0x1c5403f87030426 0xd5424687330622 0x4ac02880151266))) (q (q (w 0x1c9449581a7017a 0xd3a00ac0970a92 0x81450080950752 0x4641818a2a812b) (w 0x1a43e9817e812f 0x3440bf406980de 0xa8c13a8067001a 0x25a073c5990232)) (q (w 0x25e0828069056a 0x25c38182ed0539 0x2542f983ef0876 0x1bc43287330512) (w 0x166c18381630d72 0x1f40a14097890a 0x41407380690602 0x2ac045406980de))))) (q (q (q (q (w 0x25c034870305da 0x1b241f781630d72 0x1c5422281f280d3 0x1a438a81b500fb) (w 0x1dc43814069802a 0x1a40b08715048a 0x4fa00ac725002a 0x15c05640698902)) (q (w 0x4fc0c780810902 0xe3c25e83d7102e 0x14b445a89fd0a02 0x1c0c397872d0472) (w 0x166c00a82350d92 0x5244d94057890a 0x12740ac81530606 0xa241a7848109f6))) (q (q (w 0x161c36a870f0216 0x13ea045c58108e6 0xd3c2658481065a 0x1c0c39682890a5a) (w 0x161c24f84730116 0xc1c2f980570b02 0x1cba02bc4850b36 0x584495822f122a)) (q (w 0xd3a02bc01500ae 0x148c292828900d2 0x1ccc02b82ac80d3 0x2b6c13e405790ca) (w 0x5bc25980bf1136 0x1cbc396872b0a5a 0x4fa02bc01500ae 0xd043ea848105c2)))) (q (q (q (w 0x1c5451786b900d2 0x45c16c872f090a 0x1a4432873280d3 0x2da02bc0570e06) (w 0x174553860b0cba 0xd9c0b0838280bb 0x28bc0e8803300ba 0x2fc0b7823910fe)) (q (w 0x1cac0608733055a 0x15e00a80570e5e 0x12040a38463069d 0xc0c040813f02a2) (w 0xa2408b881705c2 0x1dc24086ee80bb 0x1a608b83a90106 0x58c24683970135))) (q (q (w 0x1dc02e86b880ef 0x10f4399807f0e2a 0x189a03bc549088a 0x1dc432873300ba) (w 0x1c54124816a80bb 0x15c381807700ba 0x17607b807c80af 0x17407b81b50e29)) (q (w 0x17fa02bc01500ae 0x1c9202ec65110c6 0x9cc09a407780ae 0x1f6151829f03d2) (w 0xb9414f81ab102d 0x1cc4003890280ff 0x20c08b807e8107 0x106c2b1407f8e5e)))))))) (q (q (q (q (q (q (q (w 0x19c2b1408380de 0x19bc54e408b876a 0x584221843d06f2 0x1b2404186b8812f) (w 0x1cc438187e102c6 0x1fe397807f012e 0x1fc398859102f9 0x81403481f880ff)) (q (w 0x1dcc2cf4069904a 0x1fc1f785d90282 0x1c92041c7310b22 0xdd4395407f80fe) (w 0x1c19081150e5a 0x71c17140978826 0x26439780970656 0xf140048413138a))) (q (q (w 0x10ec398808300fe 0x20e0a08a9680ff 0xc1c24285f11219 0x1ccc03f87310362) (w 0x504171409780fe 0xb9403e8b1a8137 0x1cc404d872480fb 0x218204bc445012e)) (q (w 0x25c39940ad8602 0x314395407f80fe 0x104c240847f04e2 0x1cc439285410012) (w 0x25e21d807f088a 0x7a05bc0d50da5 0x24a4392401f8836 0xb8a05fc43b0162)))) (q (q (q (w 0x242a780070482 0x1fc392843b0a82 0x42c00f40c18e62 0x1b22073c703003f) (w 0x1cbc57480e7071a 0xd34398807f0182 0x279c01684ba8183 0x22016c9810b02)) (q (w 0x2fc3ef41198a0e 0x2205fc07f0e62 0x1d043ad85410a9e 0x21f439c41358876) (w 0x30409a8a9b0826 0x2fe05f80970e62 0x1764278851b0059 0x205c0f1872b005b))) (q (q (w 0x1f7a09ac7330876 0x1a2a09ac135095e 0x4d420d85d90f62 0x2ba400f87128287) (w 0x30405f81350286 0x1fc04b8731069a 0x1d341d2873880ff 0xd3c15f8206812f)) (q (w 0x1cdc06c841703fe 0xb404b83ef0232 0x25e2ec881703c6 0x50441889e50e6d) (w 0x1c39685d9012e 0x2fe2a7874c812f 0xeb2060c34b0e99 0x1d4429683750732))))) (q (q (q (q (w 0x27142a7834b0182 0xf142a080090826 0x25c39280070e5a 0x12204bc07f0876) (w 0x1261f780bf0596 0xc5c024881b0e59 0x2600385410012 0x3641a783ab1175)) (q (w 0x105c024c1ff0bca 0x24060c737017f 0x2404d80c08013 0x1d3c4b687508013) (w 0x150423d8733000e 0x45c0798af68183 0x27bc38282bf05ca 0x105c00383ef15d6))) (q (q (w 0x30416d87370e7a 0x10ec04b87330012 0x1fc394400980fe 0x9204bc22100ff) (w 0xebc03c851d0126 0x1e620d808a804b 0x12620b843b0091 0x101c161804d0811)) (q (w 0x11ec20b8007022e 0x2a0402d86b6809b 0x2a4c47089f30d8a 0x105c24a804d01b2) (w 0x2421d804908f6 0x2c44c9404980fe 0xd6c161833f043a 0x7c20b800708f6)))) (q (q (q (w 0x7e03f80490876 0x2fc4ad8aeb0e05 0x1dc43864049809a 0x1c02680490da6) (w 0x1fc20b801f0116 0x10ec00480970e66 0x2a24289834e8013 0x1cc200fc5df08f6)) (q (w 0x15240e180098012 0x1362a481c28093 0x12405380090559 0x1261f787728013) (w 0x32004c0090e61 0x55203fc53b0ab6 0x22e087813d107e 0x24e03a806b048d))) (q (q (w 0x33409e80cb0295 0x2fe2ca89e2812f 0x30623a84790645 0xcdc006821503a5) (w 0x7f40c4851909b6 0x72c2cc84a510ba 0x1e603c87308197 0x11ec1ad82c3063d)) (q (w 0x25c00640cd85ca 0xd3c22e80930572 0x3ce10888168127 0xb8409f848103f2) (w 0x145c07c410f8512 0xa9c54e80310c06 0x46605e81610256 0x281a034c28900d1)))))) (q (q (q (q (q (w 0x127427d858b008a 0x4d623d813e808b 0x274c1d18885029d 0x1140ac4143878a) (w 0x116c03387f2808b 0x56a07fc0a901fe 0x51e25284e50d4a 0x462024c0490e61)) (q (w 0x1b2439681198cce 0x124397800707de 0x68a024c7310012 0x52613189250ede) (w 0x1cc420b80490e51 0x21dc3994049855a 0x104c00487250d92 0x112024c0490e62))) (q (q (w 0x4540a14045822e 0x50e39885910132 0x264395811506e9 0x1cbc003872d0286) (w 0x46438a40998e62 0xfbc04c87251312 0x1b2402485910012 0x1cbc39880070e5a)) (q (w 0x4561cd872a8133 0x2663988099014d 0x25cc39989490229 0x24394872f0b22) (w 0x12604c80490e62 0x29e23c84610181 0x45623d82e506dd 0x287412080a703dd)))) (q (q (q (w 0x3642c880070bd2 0x1c5457480c8814f 0x1c3968729014e 0x2641108728814f) (w 0x225439940d98e62 0x29c39280bd01b2 0x12404c80090d92 0x1e603c80498e62)) (q (w 0x39a04cc2fb06b5 0x1c54003872d15d2 0x1cc402480790202 0x1e627882e28093) (w 0x1c9456e817d0e65 0x269c39940a78b22 0x1e42c8872515ba 0x1e4165872880f3))) (q (q (w 0x2b7439940798d92 0x26c05340d98e4a 0x29c14d8082814f 0x21dc15b87368107) (w 0x29c04d80830e66 0x2a6c02440838d92 0x240b587310826 0x1c9405e82988137)) (q (w 0x12404180790e56 0x1b2404d80090e62 0x16444c5816a80f3 0x1cc402480790836) (w 0x20fc0b340098012 0x78c2a1804a8093 0x165c42e808d09b6 0x19d2025c4a50396))))) (q (q (q (q (w 0x83c1304079860a 0x72c26d40838ed2 0x68a046c4a510ba 0x57c029409b8a96) (w 0x1fac11b85c080a7 0x217450940a78b56 0x2cc0b7838681cf 0x17b4024410182c2)) (q (w 0x52c16a807a8093 0x1ee09e83c907d6 0x40c41280670259 0xc0c241411981aa) (w 0x3f406984388287 0x35416b841f0056 0x52e37d87248057 0x48209bc067026d))) (q (q (w 0x1c9c17b832503ae 0x4da090c0090e62 0x1e443648a4901aa 0x24090872700c2) (w 0x3ee07d80a8826f 0x4dc36c80d50842 0x1bdc090c7310242 0x1c3209bc72905ee)) (q (w 0x53e00389f711ea 0x10840a780e508a9 0x1cc400386d3016e 0x1c0c06a88f4816f) (w 0x48405b8ae90d92 0x1c9c030879105ee 0x18439281370012 0x1c9205bc0090e4e)))) (q (q (q (w 0x1cba090c72700c2 0x35407d40b7816e 0x2dc25b8732826f 0x1c9c03087250e62) (w 0x2439340b78012 0x54621f83ba829f 0x20d400982cd0da1 0x556118826301de)) (q (w 0x1cbc05b896d0699 0x56601186c8816f 0x25206cc0d90e51 0x1ae03580750aa6) (w 0x136398804d016d 0x76c0a180cf0159 0x125a03ac385040a 0x13204ac46505fe))) (q (q (w 0x23ec381814f13f2 0x33e39880b70282 0x50e02687e10e05 0x1340a181610301) (w 0x53c05b80cf0bca 0x59406741438e62 0xa520afc731016e 0xa8c3008585001e)) (q (w 0x1b441fc400f80fa 0x87c4e480b90166 0x3a03ec48b088e 0x1f407280e901da) (w 0x1cc40a183250b26 0x1340af885f05ca 0x57c56e8725029e 0x1cc406785e50e52))))))) (q (q (q (q (q (w 0x37c035400f816e 0x3644128075135e 0x46c004800f010e 0x17942ec804d0282) (w 0x50c2c980b7019e 0x107404a400f8e62 0x1ccc525872480d7 0xb84016407580c2)) (q (w 0xb605b873108e2 0x1caa043c0f50d29 0x1e72016c00f005a 0x111c58b83470a6a) (w 0x1f4245821f03c2 0x1f7a03ec1610e66 0x1341a6802d0202 0xd34007807d001e))) (q (q (w 0xe1a016c04d029e 0x1794035407d86ce 0x1cc401680b70e52 0x1c5c56e8060805b) (w 0x152426b814f005a 0x1c92035c731016e 0x53c03581610122 0x7ec1a7406b805a)) (q (w 0xb43924025804a 0xec42788024805b 0x1ae439585e504f2 0x1cc43ef80070e52) (w 0x10ec02d806b016e 0x13400780bd112a 0x3e0a7802d00c2 0x3c3c881370d91)))) (q (q (q (w 0x3c36440258e4a 0xd343f88024805b 0x52c381406b809a 0x2dc035802d0bb2) (w 0x132035c7330e62 0x13c4395409581ee 0xb40628703141e 0x2dc398806b012a)) (q (w 0x1c94012800f0f22 0x1c9c4328060801f 0x26394800f0012 0x1cc401680f70485) (w 0x3e0268009016e 0x100c39580290fbd 0x90c211800f0e06 0x2405b8731005a))) (q (q (w 0x3e1b587e28013 0x96424868d0671 0x9fa014c0370d19 0x2a2c1e1402d8402) (w 0x5e431484a30aee 0x1ae2cb808c809b 0x43a025c0cb0095 0x196c005408d904a)) (q (w 0x6dc09d82228017 0x20617e815b0102 0x14ea04ac1f10eb9 0xb7a05bca650972) (w 0x254c14140cb955e 0xec26640cf8ede 0x21a4426403b8996 0x3b411f40d98c6a))))) (q (q (q (w 0x16ac41d82cd0106 0x2de20880b681bf 0x4d2080c2610ed1 0xc1434f410f85c2) (w 0x4de58c81df06ba 0x1fb458d835d0609 0x4ee3b487eb02d2 0x1664414839906bd)) (q (w 0x7e144801e8287 0x15c39d414b88d6 0x15c3a0414f8012 0x121c026415f8012) (w 0x20343f580b90166 0xe7c13185ab0fc6 0x22e045800c809b 0x22a0b1c6a70701))) (q (w 0xcec0e0854f017e 0x18c25284e50f7a 0x12c438a4063878a 0x2fe2f584d08117) (w 0x5960e78aaf0201 0xeea0b3c20302b5 0xb4cb19046e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,139102516093015),(3,2040039),(4,983093),(5,247727119650856985),(7,391843407708094489),(8,100609676443681),(9,238718269719232517),(10,7933054781343073214504),(11,8120885333),(13,26297235877348036661387268),(15,1139543211977179351),(16,1139528365683712054),(17,15101239449),(18,16948833462204113462208488191410880516),(19,981903480318443653),(20,2068959301668795535373010177687591),(21,1013427026428895377),(22,2398355981899552464919),(26,39034340671495),(27,34088551882759),(29,272377942098461814094416937000),(30,1040449171868319797),(31,9076770979996406718599),(33,69823399006939383589814312),(34,8486502191233922162729),(36,9298276037813631197224),(37,8855477612801542250536),(38,170158133145896636136859655869987947814937),(39,1425460),(41,436862909226819591),(43,7933054781343073476661),(45,292756517445337105),(46,277331514832676017345067860009),(47,5639163528149804608873601035214854),(48,8322211925),(49,596756922851213214126017257513),(50,8892290022958508941352),(51,84122438541352),(52,76473450389659853459169320),(53,1071983720276615208),(54,84121834528808),(55,84122371432488),(56,648593671881523241),(57,309521885637853974523158036512),(58,136897519943767),(59,968390476238168117),(60,16949685432359187976228232936479203349),(61,8117526765265638023312),(62,31132238170519606145581081),(63,8449599695888791519366),(64,8523265057399021641853),(65,562985141686157356),(66,15436062833),(67,37781330178401716209352710),(68,68726724927508),(69,1085491219684565056),(70,9335020892327188242472),(71,115461003051155),(72,53332153114656),(73,532378599793585396015099330600),(74,1035945570361876582),(75,8117526765265772241041),(76,9445746395516713492633),(77,1360485669730347099899032106072221965416079364),(78,19042611039491840274481158),(80,1842001386330562566),(82,309518863433985395795408814100),(83,563002736019931214),(84,118757524684840),(85,3173222820734921252885),(86,1107986125325435030),(90,1824004580007124998),(91,9335092956520443977911),(93,463926289104052231),(95,16175079617),(96,8449622218285445210325),(97,972894627769270406),(98,7969952775289411379241),(100,123709488275510),(101,136189424285800350985589161988),(102,69521536653585026550800447),(103,2028451426191809965570451338067972),(105,123709555384467),(107,6912614447),(108,982955220793479184595938246662),(109,35737148137504),(110,4612194986215491715130),(111,2535581002411609716897239322132505),(112,14295408692),(113,117107988668468),(115,72846340961463739788476456),(120,391835709717291015),(121,139100100370472),(122,8389140527),(123,35737819324457),(125,118757524668456),(126,100615582834820),(127,118761685458984),(128,4611974280693001076780),(131,9445872500154771898583),(135,1139534415212765329),(136,68726389661775),(138,8486515702584237539391),(140,117110270533672),(143,222105711222816),(144,14363033724),(154,1013428125940678801),(155,20771459301727517779307730661254832149),(156,8389492828),(157,2535538911240536488067275751071752),(159,999917327058567313),(160,136905372803112),(161,9335083949321189236919),(163,1085494519158808759),(164,2089298657723180152904231963271172),(165,139104395993303),(166,53882311630898),(167,8486470664381356843061),(168,68725987041339),(170,3800421134136882143257),(171,292764215905951769),(172,15101239320),(173,1581230),(175,9298127403626053509173),(177,1783492530165039182),(178,4611974278493910712340),(179,1581103),(180,4612118413475276505147),(182,2029380561430840123417),(186,56630687506439),(193,90718635196456),(194,1031424929914322984),(195,125905155432488),(197,1015860),(198,14362288213),(200,10268876852),(201,127005875363990),(203,118210453495986),(205,15053106167432971141196),(207,7584145499),(208,56628540252207),(210,132504104607784),(212,1107986125593895078),(213,100617059360808),(214,127005338427432),(215,7859137218253643218984),(217,69821627984390967299317800),(220,106115154362521),(221,64078381538763922316124201),(222,20771479616322655425964912011175411718),(223,97926681120450758465191940),(225,16711024704),(228,990910129817288852),(230,132506789404712),(231,68723033874452),(234,72846303851792363083071528),(235,47833118335001),(236,1044931881714384936),(238,1117010369560707136),(242,122406875367138913148878854),(243,8892371075659052679208),(245,30240126935085),(246,68725986828313),(250,454917993894682649),(251,563003284970283025),(260,1085494515534463016),(261,79169199677481),(262,35737282355232),(263,1024047),(267,1107986125392363572),(268,2029380561430907093001),(269,1121500773102043188),(275,47832447229993),(276,3763527634443584086020),(277,7969849224387309518994),(278,136904298405940),(280,5838675987),(281,127008962437172),(285,8389435437),(290,118210453495848),(293,1819489985733271569),(294,562985691106353184),(295,222105711091729),(296,14942277077601376845828),(297,106115355779217),(298,14832083052),(299,68727664812109),(300,309504354959009894547738443796),(301,26296534892061089178263570),(302,1121531563320549589),(303,37783027504065619404734508),(304,2361467000100808409132),(308,67076719501344),(309,68727664844845),(310,1417268),(311,12282388532),(312,1031444175731146949),(315,9076766462650870865972),(317,97867541938228),(322,30240126902313),(324,16980336855),(325,508962289807433805),(326,30829748465705265861550086),(328,33853944789828779494457388),(334,387356301359243317),(335,104465886920854),(342,2072640),(343,4362559520),(344,16712130614),(345,990910129817362565),(349,125906027847732),(350,139102583955577),(352,10000318516),(354,101553901355201108239810625),(355,855784543575113768),(356,74357424381469331945603206),(358,6107619350),(359,4612194980714175078420),(360,3800475183379724541977),(361,22542538678277),(363,123709353918617),(366,123709488275639),(371,69219120722232883017269396),(373,9076798001593970188423),(377,67073900716079),(378,152464945488043152055492079712333046595609),(379,1015872),(380,16643711061),(384,12819292332),(386,1002760449472315026431040233493),(390,3099219650765100589062),(394,1040449721154461736),(396,125351036977204),(397,5704687621),(398,7583834159),(404,2535578531972177098388667116388396),(407,14228070487),(408,175654130839355399),(413,1031445275377049733),(414,127005874642984),(417,1567320846489067604),(419,224306412503116),(420,562979093499682854),(425,9297717512285738139702),(427,68727664648261),(428,117106310848599),(429,123709488152729),(432,1013427024415604872),(433,139096341798996),(434,8389533775),(436,118757524684945),(438,216195324518277127),(439,8486502191785355755670),(441,9076843046387410673871),(443,2068959300762027352157247196250116),(445,4501496501875354517541),(446,963886880704634934),(450,80274080735272),(452,391851654649405462),(456,1085494518219399313),(463,68723168157741),(465,1108005919353659542),(467,309518561313287535367029112876),(473,207992666979528472166138044437),(475,5838921747),(477,8389361723),(480,68726389481519),(485,4612149938672131063852),(544,37782363340203724858834988),(550,1010196855121254340687550840876),(551,222109738344513),(555,25389360857959355314749446),(559,55529028624425),(589,8523368657784918974599),(604,8523368657785120546951),(618,140750441865361),(622,1071984270166769830),(625,1581108),(639,100612898086999),(642,1564797),(643,887265758219247657),(646,53330676473881),(648,4612122917074501034037),(656,30240126918697),(663,56628540227631),(677,549493036447866899),(679,1031446924644491461),(683,1035945576267456614),(685,8449599695888791535749),(686,123708011634800),(690,62129319632937),(738,8187682863),(766,391843407506776071),(767,33853944789819433645621292),(768,222652312633348),(769,3318039),(774,3318025),(777,8389533797),(778,454889953395154949),(785,3173083187703512612868),(789,3252517),(790,15301845105),(797,216057927548972),(798,14646976032994075500562),(801,222105241501740),(802,224854020571180),(813,483383),(815,3252549),(817,3556933651),(820,3252551),(821,3318087),(823,222657145061452),(824,224307217989731),(825,217709342736460),(829,16980353120),(832,3318097),(836,3318109),(841,1955562061586669551620),(856,250093509938992619872183500836),(877,382836208453361669),(886,12885925943),(948,1024062),(950,679998),(960,5838888982),(964,34088551882774),(966,10268893316),(969,119305065463832),(970,33854018585810625662386222),(971,119307280056404),(972,119307280056406),(974,1024110),(975,1108009217821393049),(978,8389509182),(980,8389140535),(984,140754200232119),(988,7584145470),(990,14832804046),(991,15089679859869974413318),(1009,3691421716),(1011,117108257235078),(1013,1024092),(1014,1024108),(1015,1031445275444158597),(1017,118757524570245),(1030,3691421732),(1034,34088551882790),(1035,2072750),(1042,14295687315),(1043,454892702644117542),(1046,35737819324454),(1053,68727664943149),(1057,62128916791313),(1059,127008694263961),(1060,217707194990636),(1062,218254266122244),(1067,91818415226921),(1068,8892402627796626964589),(1070,127005875298344),(1075,127004800630824),(1079,382836208453320729),(1082,7382409236),(1088,30240126844950),(1092,1475820599486753849348),(1098,68725651185684),(1101,60480052568102),(1125,8781474434586324025489),(1126,127005875388591),(1138,9482765964655509372982),(1139,46733808017433),(1140,131951059410985),(1149,140754200363191),(1151,563012082606710825),(1154,62126769381408),(1155,4132476041012858945552),(1157,46733808017428),(1161,1837530776884428881),(1179,14967038156),(1180,4169419068205819101221),(1201,56631425687559),(1203,382828510462550021),(1206,8389533799),(1207,59380540940356),(1218,855784546259615879),(1225,12214247444),(1227,118761685459092),(1238,100615448576132),(1239,12282159236),(1243,8188207183),(1249,35737819299862),(1251,105011749986407),(1256,14647165178680061501444),(1257,9076770979996205965462),(1263,9076798002144061571207),(1268,62128916733969),(1270,1013428677710069908),(1271,68727060881470),(1273,4362526768),(1275,35737819324438),(1276,391848905400557593),(1282,8388993063),(1283,7932955736241568268438),(1284,1139534415213011140),(1296,88859848212345678522023942),(1302,972861642084778119),(1319,391851652703002645),(1327,53332488495129),(1329,139103724560534),(1330,1139534415213011092),(1334,53332153065504),(1337,391843405828882440),(1350,7583981647),(1352,35737148006417),(1358,222108932644896),(1367,3959857172),(1371,968389931113570457),(1374,391847256133115929),(1376,117661570228361),(1379,463904850171043881),(1383,9999671349),(1384,292763115857379348),(1391,436884902143983641),(1396,463906499438485545),(1400,118761551241366),(1404,2089231806845364757556692634509333),(1408,3959857188),(1409,8188125263),(1414,7382507579),(1420,8389492795),(1421,222105711403052),(1423,67627347927078),(1427,391835709247488007),(1430,508942496181723153),(1440,8389255239),(1441,68725315878991)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695898 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2be20b5c38503a9 0xbbc56f417984c6 0xb44e140d781ae 0x1c4a016c26305da) (w 0xb8407340218042 0x2ae17680aa82fb 0xa4a0bfc1eb13e5 0x98c1788b010766)) (q (w 0x62629a844c8303 0x203401b80ab0619 0x2ae17689f70fc6 0x16ac2e28a05104d) (w 0x341818984831f 0x2094238833b102e 0x69e1bb88148347 0xa02018c0310255))) (q (q (w 0xc409241b186f6 0x494095805f0063 0x1ae035872a80bf 0x1c94381808d0d71) (w 0x16c4489408d8e66 0x6b440b8712836b 0x3cc46541b790ba 0x1c1c3a586bd102e)) (q (w 0x14ac39681b7011a 0x17440da848c81e7 0x2f40798b0d0c8a 0x1834301884300be) (w 0x3ce0b0850d153a 0xa617680291059 0x19ba035c06b0e05 0x15541a1839d0862)))) (q (q (q (w 0x173c2bb81b103ea 0x2cb413380a3013e 0x183402f80f9047a 0xc409285310c06) (w 0x17e295872d00d6 0x1c9438180b70e51 0xa0a04fc3530e4e 0x16c42ea83091272)) (q (w 0x7d4145866f0742 0x574035809f11ce 0x1cb4295853100be 0x180c33180f880bf) (w 0xa402f887480d7 0x191432186830d22 0x69a014c0f3155e 0x27c396405f85da))) (q (q (w 0x2cc02f80bd01e6 0xbdc18e80290172 0x1c0c08b817c8053 0x1cb439381cd0e66) (w 0x7a02fc50d0e5e 0x1cbc39987290cf6 0xbdc014805f0e4e 0xa601e8094803f)) (q (w 0x7e004801f07de 0x1c5201ec17f0559 0x3202fc703048a 0x9d400a846d0566) (w 0x12045038729069e 0x45c18081350512 0x2a4435c8315027e 0x1c0c00481e900be))))) (q (q (q (q (w 0x7c396803d10ce 0x7e00480290e66 0x7e00f80f70559 0xf6381811714c5) (w 0x16c35c810f0e05 0xf202dc729017a 0xa4399872d003e 0x864539401f8012)) (q (w 0x96a014c0ef1102 0xd8a01ec1610462 0x1dc004409580c2 0x584421808c80ef) (w 0x2361e882ad0a1a 0x494018806b0c85 0xc60b08aaf15a2 0x156c2a782eb0019))) (q (q (w 0x92a035c3c504e2 0x1ac39580bb0c02 0x1a414481c90d72 0x1cbc2cc8471011e) (w 0x2e405883c50e06 0x58406b80310166 0xab4046850d07de 0xc60048015003e)) (q (w 0xc409082bd0011 0x1cac08b81a28063 0x1f40b780770e06 0xab400f8ae902c2) (w 0xf439340698062 0xc601882ad00d2 0xcca016c02d0559 0x15cc01d8a210a6a)))) (q (q (q (w 0xc00080f90026 0x18cc321866b0c06 0x133a000caaf0c76 0xe01a89630662) (w 0x9fc2b982670c02 0x655786430002 0xc3118889024d 0xa0c2b9826702e6)) (q (w 0x4568815d04fe 0xab41f7802d0003 0x1ca453287248007 0x7c01880030162) (w 0x14dc17785d68007 0x743b683da805b 0xbb40bf886f0292 0x400ec0bd005a))) (q (q (w 0xfbc0168003017a 0x1c9a001c01f055a 0xee004803586c6 0x2f400e802d0001) (w 0x24001803b002e 0x1caa000c01f055a 0xe39287030286 0x1c9400185071411)) (q (w 0x16c1568ae90e52 0xd4001c2ad15d2 0x4001818d0012 0x6004801f0062) (w 0x14dc0cc8b1f0ba1 0x600087328007 0x1c9c38a82451325 0x7e309804c803b)))))) (q (q (q (q (q (w 0x1cbc03283910125 0x1ae40198129003e 0xbc07580531102 0x1cb438a8015004a) (w 0xbcc32d839f0e4e 0x2c400080090b56 0x7e00e80b9017a 0x7c012c05f0e4d)) (q (w 0xb65578258803f 0x19cc30989d11601 0x20ec4db80df04c2 0xb405c85ab04ae) (w 0x29b2018c20f0ed2 0xbd2019cb41149e 0xc4019879502a2 0x1e743b48257005a))) (q (q (w 0x16ac00f800f041e 0x3e00081ed0002 0x98c29781790fc5 0x3c012865b073e) (w 0x7e00081ed0002 0x2841a3843f0fd5 0x1da412b8155005a 0x5d4581820f03da)) (q (w 0x111c0cd40258b56 0x3c012801e8063 0x22c392400f8002 0x10444f6401f8e4e) (w 0x1c943948035878a 0x2c405e800f0e4e 0x12c316401d803a 0x152439687150e06)))) (q (q (q (w 0x1c6a025c7e30077 0x1574381404d82ce 0x59402680538e2a 0xea025c04b0fc6) (w 0x7402580b90452 0x1c5201dc001001e 0x136394804b817e 0x1cba02dc0530e51)) (q (w 0xee007803b009a 0xe7c17880130135 0x2af407782d10342 0x25ba009c5ab04c6) (w 0x16a026c3570a1e 0x7401d896d0026 0xcd2009c00f0002 0xefc16683f301da))) (q (q (w 0xc6c067401d868a 0x1a2400e844b017a 0x113c41d85090cd6 0x3d43f586130fda) (w 0x26b201dc96d0b56 0x5ac073872b030e 0x2c6c35c81e90476 0x1da41828825049e)) (q (w 0x1cbc3818725039a 0xd744fc803b0e5a 0x2400b87eb0fda 0x1a4400e844a80bf) (w 0x2abc0e786450cda 0xd7407a801700be 0x4c00487eb0fda 0x2c6a02fc001001e))))) (q (q (q (q (w 0xb343b4811d049a 0xd7408880a7060a 0x2400b87eb0fda 0x5dc0ba869280cb) (w 0x2abc0e782830bfe 0x1fac3f6835d0782 0x3c02f803b00ca 0x1c9201dc0010026)) (q (w 0x2f40588727006a 0xd600787290076 0xa0c25680f5019d 0xc6c0e780891216) (w 0x1c9416e899280bf 0xd401d805f0e4e 0x3c39480010026 0x1c9c0ab80c8801f))) (q (q (w 0x277c2ca80848027 0x1fbc06080d3001a 0x119439780c50e56 0x10441e28013003e) (w 0x400783d10e4e 0x2941b284408027 0x2abc14180f502de 0x2f444a8449039e)) (q (w 0x32c0e2816c803f 0x404299879c806b 0x2abc0e7805b0077 0x148401a886e80b7) (w 0x16c05e81cf0db6 0x4c39280bd003e 0x4e000800f090a 0x7e55781cf0075)))) (q (q (q (w 0x63c11d8b010201 0x2c4016403582de 0x1da400187bd05ce 0x1cb4022848108fe) (w 0x1cbc01a872b00c6 0xe38a870305fa 0x10fc0de802f00fd 0x4041dd8b190876)) (q (w 0x59c2d589b71076 0x23fc00f872b0166 0x1c9c38188250006 0xe39481ed0e2a) (w 0x1da005c5210015 0x1c9c394800b0006 0xe00780010026 0x152c300805901b1))) (q (q (w 0x191442489ef0ce2 0x21c557802d0c86 0x83c2d5883b164e 0x2c9c0e780868027) (w 0xb345a180a6803f 0x47c02e811d0aea 0x4e1678012805f 0xee48281230275)) (q (w 0x532022ca8d1685 0x5a4284819f00f2 0x121413283bb1632 0x1160048045002e) (w 0x7e014801f00a5 0x4dc1ae8305005d 0x16ac3f585c101ea 0x1214397801f0096))))))) (q (q (q (q (q (q (w 0x3c0018009002e 0xa4009401f8002 0x23fc02280828027 0x121401d85ab1076) (w 0x17f404e880c8053 0x2cc0148263157a 0x3c001801f0026 0x19a400e40138002)) (q (w 0xcc12b81630f2a 0x16ac107879d004a 0x1ae41298080803b 0x20ec08089e90556) (w 0x1c54381802d003a 0xf400587690e5a 0x4c394820f004a 0x3c00085ab0006))) (q (q (w 0xe01180018d92 0x1cb439388470001 0x1b43f9400b8e52 0x3e00080a901fa) (w 0x6e2009c0ff0001 0xc394401d90ba 0x2c00b8725003f 0x46438340258012)) (q (w 0x10c09940298002 0x1f9c381802d8216 0xa420a83c50936 0x1f9c01640298002) (w 0x1c0a016c4150972 0x9fa014c029067a 0x408d827d061a 0xf443c48037005f)))) (q (q (q (w 0xa601482ed04c6 0x6a009c4150025 0x9f400c80010236 0xf4400cc26304fe) (w 0x6c19e87008037 0xc4c2b3401b8052 0x2b041c5837f0446 0x82429f81ad09ba)) (q (w 0x6940e683ef02b6 0x12142cd80490036 0x130c0128009000a 0xa438a401b8036) (w 0x14f41b988588067 0x1ec21d87bd0272 0x4f4057857f0b12 0x19c037878d0792))) (q (q (w 0x3540d281cd00da 0x6cc0ec403b8002 0x6940e680010076 0x242cd80490066) (w 0x16f42618025090a 0x4c3a5403b8066 0xec00d800105b2 0xb438040338066)) (q (w 0x74383402d8e32 0xa400d8033005a 0x4e00080130002 0x2a407d80d10f19) (w 0x166c212801b8002 0x130c01284850012 0x130c01280150026 0x2009c0090026))))) (q (q (q (q (w 0x64381401d8232 0xcbc393801d07a2 0x2bc200cc7270012 0x760008415020a) (w 0x5400c40258032 0xba00ac0250012 0x27dc01b829d04c6 0xa600c83ef05da)) (q (w 0x1ee447281070131 0x41423d836f05ca 0xa438987090832 0x5400580130002) (w 0xa72014c01907de 0x41423d836f05ca 0x1c5c380871b0832 0x9400980010052))) (q (q (w 0x9600c83ef002a 0x106421d80cd0ed1 0x46c05587090fd6 0x641f780130002) (w 0x4e01280150e2a 0x6c20c82d90ea9 0x1faa012c0190002 0x1cdc3ce865b074e)) (q (w 0xe7c00d8419082a 0x98c000852f004a 0x5400c83ef0016 0x106400d400b8026) (w 0x400580150e12 0x1e64007400b8032 0xfbc00a80010016 0x6ec38b400b8032)))) (q (q (q (w 0x2ba438b400f8e0a 0x2c0a780570e0a 0x30a009c01d0012 0x41400083c50936) (w 0xda2009c0130002 0x4c02b800f020a 0x3e004800b0002 0x2c38480f70e35)) (q (w 0x1c1407b87168027 0x4c007841500ae 0x3e004800b0002 0xb2401f80d51459) (w 0x4e00085990216 0xe8c41280270019 0xf144e980130972 0x3c2cc80010216))) (q (q (w 0x1da007c72900ee 0x3c0008013882a 0xfbc000800f0f32 0x3c20c8996801f) (w 0x5140a940158002 0x4241ad847b008e 0x5406380d1001a 0x2a007c001001e)) (q (w 0x2b3c1f340158aca 0x661e2873308e2 0x1d743aa8115158d 0x4082800b02be) (w 0x66007801905b2 0x105420c815f0ea9 0x3c00c82d90002 0x4e41a885fe8033)))))) (q (q (q (q (q (w 0x120423f8031069e 0xb94178836f0c8a 0xa14563845f1606 0x4142d5800b0a42) (w 0x76396801b8002 0xd441f285ff04a9 0x11fc49b874d04e2 0xbc41b7847b0902)) (q (w 0xa14563845f05ca 0x4082800b0a42 0x62200ec01d078a 0x24dc3ce873706a2) (w 0xbc41b7864508f6 0xa14563845f05ca 0x4082800b0a42 0xa603b8798804b))) (q (q (w 0x5400d801d0049 0xa200ac0190e5a 0x54000841507de 0x25c03840158e06) (w 0x4bc01387bd001a 0x1f9c08283a313a6 0x420a83c50936 0x542ca800b001e)) (q (w 0x54423872900ee 0x4c11540158002 0x4085819704ea 0x1ca400a800f05fa) (w 0x3c17e8ab70f3e 0x3e00080150b32 0x3c39382270015 0x4e004800f0042)))) (q (q (q (w 0x2d0c01c87bf0061 0x15d4133878107e6 0xba421f80dd00ba 0x1e743f587ed04ae) (w 0x46c10785ab0ed2 0x2aba00ac00b0002 0x66000811b0302 0x1442007c00f0e4d)) (q (w 0xa3c16683f91682 0x21243f1884d05a6 0x14843b48019076e 0x2c13185fd050a) (w 0x4c00f83d1001e 0xcbc00740138e06 0x4e00480130033 0x3a00dc5ed09a9))) (q (q (w 0x1ca200ec00906b2 0x3c0098287002a 0x82c1854015803a 0xd8402082a905ca) (w 0x34015857d0b16 0x34c19383e701fa 0x4c06a82d708ca 0x400a841f0016)) (q (w 0x420f80c50e56 0x5600a801d0016 0x1fac08883490651 0x6e439681950fda) (w 0x1cbc2d58257028e 0x3c00580130e2a 0x7400a8001094e 0x215c096401d8e52))))) (q (q (q (q (w 0x1c5447481030372 0x406a800b0026 0x1c52000c0150a92 0x14009859b0036) (w 0x42a48009001e 0x1caa000c015003a 0x4c1438733006a 0x2c004800f000a)) (q (w 0x60018001002a 0x600080190011 0x40c5400389c6 0x138c004c6ed000b) (w 0xc38a400b8002 0x4e0008456801f 0x612005c00b0e05 0x1fb200ac00101c2))) (q (q (w 0x83415787eb0522 0x4400cc0db094e 0x6e2a48001000a 0x6c396896d0e5d) (w 0x1400580150466 0x427187150002 0x3bc0ce8296802b 0x7600a87248037)) (q (w 0x9ea00fc0170e09 0x413640218002 0x9e00080e2804b 0x5ea014c00104dd) (w 0x410d402b8002 0xbe000804e805b 0x18f2018c001042d 0x415d40338002)))) (q (q (q (w 0xde00082c0806b 0x64201cc0010459 0x40c1403b8002 0x460008010807b) (w 0x6ba01fc0010309 0x418c40418002 0x600082768087 0xe636480390e61)) (q (w 0xbc01b8303058d 0x2c01f8029006a 0xef422481be806f 0xfe05a860104a2) (w 0x2c2cc85050001 0x129c01f40018d92 0x2c0088018807f 0xdb401f4019806e))) (q (q (w 0x197c01580190472 0x259c42486430c56 0x406d82af041a 0x2c00e8011094e) (w 0xc02000c005006e 0x66016800b004a 0x2a000c0010e4d 0xbe400040198032)) (q (w 0xd40064001803a 0xa400c8113021a 0x60058001001b 0x541f7800303b9) (w 0x9405640018002 0x562cc81170062 0x2c00080198e4e 0x6600c800a8003)))))))) (q (q (q (q (q (w 0x6005800d0001 0xf4010400d8e56 0x6ac0d4401d804e 0x97c34082c48043) (w 0x14d411d82571636 0x16ac3b4879d05d2 0x64c3964025801a 0x1c0c020802f01fa)) (q (w 0xcf4048873a804f 0x1b24013801f0022 0xa7a00fc715004a 0x3f401781ab0a0a) (w 0x24439f40258082 0x1c4400886d7004a 0x64002801f0e42 0xc0c14f401f8012))) (q (q (w 0x744d7802f0356 0x10fc483401d8052 0x9a452f848d03ee 0x1c542d5816104ae) (w 0x1c0a00fc005003e 0x1c0a010c02f0042 0x7c15880210052 0x36c039401f8012)) (q (w 0x862d58257041e 0x1ea401080110e05 0xc002801f0e2a 0xbc4668756803f) (w 0x4385802909fe 0x7c00c80090c26 0xe3948003000a 0x18542bb83bf0d61)))) (q (q (q (w 0x26300803302e2 0x7e000801d0e15 0x1cca010c03b0261 0x963d480030296) (w 0x5601280150e05 0x54012c04b0005 0x8940f340158e4e 0x44094830f00a2)) (q (w 0xa8417282a501ca 0x9e014859710ba 0x1c9200ac0150e5d 0x5400180170046) (w 0xe400140238d92 0x75c00a40238046 0x15da016c7030057 0x21241df82310066))) (q (q (w 0x7600e802c805f 0x1341e0802f0795 0x9c15785570942 0x9ac00e837d0022) (w 0xfbc00285ab0056 0x8c012800d002a 0x13243d2401d8e62 0xbb40778389052e)) (q (w 0x2543994023802a 0xa013c015004b 0x1e5c010402d82b2 0x540018017090a) (w 0x1b2c3d4837d0206 0x9c00b83ef005a 0x8c40044021802a 0x16ac00684a10222))))) (q (q (q (q (w 0x263218849002a 0x213402c80130255 0x3c4424828d0462 0x8341578009002e) (w 0x16ac135801101e2 0x1c0c0158015001a 0x7401380210056 0x182004c731001e)) (q (w 0x3a40f2400f8ed2 0x15405a401381da 0x2c6c0098129024a 0x5403085ab04d6) (w 0x166c01c400d801a 0x1d2009c0090006 0x8c396401d890a 0x50447d80070e06))) (q (q (w 0x2400e80130bca 0x240e18003002a 0x1c00d872c803b 0xbb400a801d0012) (w 0x22009c7030026 0x1e4a009c0130386 0x6e2cd8003090a 0x74008800d001d)) (q (w 0x1c942f287b10036 0x242c9800304ba 0x240e180150026 0x9400c40038e5e) (w 0x1c0c17687690013 0x5c00f8738801b 0x400682870032 0x241400480030c26)))) (q (q (w 0x10c001800d0022 0x184c001400d8002 0x26398800d0012 0x226c0ca89c70541) (w 0x242c980290a5a 0x1cac00280030016 0x24003872d0002 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h47 h52 h58 h59 h63 h64 h78 h80 h92 h94 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695898 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u94 (R u85 Z1111 85) 94),Z2205,Z3325⟩,⟨(R u79 Z334 79),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2426 79),Z3694⟩,⟨(R u79 Z543 79),(R u79 Z1591 79),Z2753,Z4050⟩,⟨Z922,(R u101 Z1986 101),(R u121 Z2939 121),Z922⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1171 85),Z2265,Z3443⟩,⟨(R u1 Z420 1),(R Z1389 u92 92),(R u57 Z2490 57),Z3817⟩,⟨Z570,Z1755,Z2793,Z4076⟩,⟨Z954,(R Z2033 u36 36),(R (R Z3100 u92 92) u122 122),Z954⟩⟩,⟨⟨(R u65 Z117 65),Z1213,Z2335,Z3522⟩,⟨(R Z480 u14 14),(R u85 Z1493 85),(R Z2592 u122 122),Z3914⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1873 37),Z2842,Z4122⟩,⟨Z989,(R u57 Z2080 57),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z989⟩⟩,⟨⟨(R Z165 u36 36),Z1235,Z2366,Z3637⟩,⟨(R u78 Z504 78),(R u94 (R u78 Z1546 78) 94),Z2645,(R (R Z4022 u36 36) u100 100)⟩,⟨Z796,(R u101 Z1933 101),Z2907,Z4165⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2154,Z3305,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1133 21),Z2219,Z3351⟩,⟨Z370,Z1352,(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3743⟩,⟨Z547,Z1614,Z2767,Z4056⟩,⟨Z927,(R u101 Z1996 101),(R u121 Z2943 121),Z927⟩⟩,⟨⟨(R u65 Z69 65),Z1189,(R Z2273 u100 100),Z3488⟩,⟨(R u65 Z447 65),Z1393,Z2548,Z3823⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1760 u97 97) u100 100),(R Z2803 u117 117),(R (R Z4105 u36 36) u100 100)⟩,⟨(R Z962 u17 17),Z2047,Z3105,(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z128 65),Z1217,Z2346,Z3546⟩,⟨Z489,(R u94 (R u78 Z1532 78) 94),Z2613,(R (R Z3928 u36 36) u100 100)⟩,⟨(R u94 (R u78 Z707 78) 94),(R u101 Z1889 101),Z2859,Z4129⟩,⟨Z1001,(R u121 Z2100 121),(R u94 Z3193 94),Z1001⟩⟩,⟨⟨Z178,(R u57 Z1248 57),(R u78 Z2370 78),Z3645⟩,⟨Z516,(R u63 Z1557 63),Z2677,Z4027⟩,⟨Z894,(R u101 Z1937 101),Z2911,Z894⟩,⟨Z1076,(R Z2167 u122 122),Z3309,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1156 85),Z2250,Z3412⟩,⟨(R Z401 u80 80),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2467,Z3749⟩,⟨Z554,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2771,Z4062⟩,⟨(R Z932 u81 81),Z2009,(R u121 Z3028 121),(R Z932 u81 81)⟩⟩,⟨⟨(R u1 Z90 1),Z1195,(R (R Z2299 u47 47) u173 173),Z3498⟩,⟨Z459,(R u21 Z1464 21),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3866⟩,⟨(R (R Z614 u80 80) u92 92),Z1785,(R u63 Z2814 63),(R (R Z4111 u36 36) u100 100)⟩,⟨Z971,Z2057,(R u63 (R u57 Z3117 57) 63),Z971⟩⟩,⟨⟨Z141,Z1221,(R Z2354 u14 14),Z3560⟩,⟨(R u78 Z496 78),(R u94 (R u78 Z1538 78) 94),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3932⟩,⟨(R (R u79 Z771 79) u80 80),Z1905,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4137⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2117,(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R Z190 u100 100),(R u121 Z1271 121),(R u78 Z2374 78),Z3663⟩,⟨Z528,(R u63 Z1566 63),Z2684,Z4035⟩,⟨Z899,Z1958,(R u57 Z2926 57),Z899⟩,⟨(R u21 Z1083 21),Z2185,(R Z3314 u127 127),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1167 85),Z2256,Z3425⟩,⟨(R u1 Z408 1),Z1378,(R Z2485 u80 80),Z3774⟩,⟨Z558,Z1729,(R Z2778 u53 53),Z4069⟩,⟨Z943,Z2025,(R u121 Z3041 121),Z943⟩⟩,⟨⟨(R u1 Z103 1),Z1200,Z2325,Z3506⟩,⟨Z473,(R u85 Z1484 85),Z2583,(R (R Z3906 u36 36) u100 100)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1809,(R u63 Z2826 63),Z4116⟩,⟨Z981,(R u57 Z2067 57),(R u121 Z3150 121),Z981⟩⟩,⟨⟨Z155,Z1225,(R u78 Z2359 78),Z3613⟩,⟨Z500,(R u94 (R u78 Z1542 78) 94),Z2641,Z3938⟩,⟨(R (R u79 Z775 79) u80 80),(R u37 Z1910 37),Z2894,Z4144⟩,⟨(R Z1040 u92 92),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3301,(R Z1040 u92 92)⟩⟩,⟨⟨(R u78 Z288 78),Z1288,Z2413,Z3670⟩,⟨(R Z538 u15 15),(R u79 Z1582 79),(R Z2696 u100 100),Z4041⟩,⟨(R Z906 u17 17),(R u37 Z1971 37),(R u121 Z2935 121),(R Z906 u17 17)⟩,⟨(R u94 (R u85 Z1107 85) 94),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3319,(R u94 (R u85 Z1107 85) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1129,Z2214,Z3326⟩,⟨(R u79 Z335 79),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2429 u127 127),Z3696⟩,⟨(R u79 Z544 79),(R u79 Z1596 79),Z2764,(R (R Z4053 u36 36) u100 100)⟩,⟨Z923,(R u101 Z1987 101),(R u121 Z2940 121),Z923⟩⟩,⟨⟨(R u65 Z65 65),Z1180,Z2268,Z3446⟩,⟨(R u1 Z421 1),(R Z1390 u92 92),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3818⟩,⟨Z576,Z1756,Z2796,Z4077⟩,⟨Z956,(R Z2034 u36 36),(R (R Z3101 u92 92) u122 122),Z956⟩⟩,⟨⟨(R u65 Z118 65),Z1214,Z2340,Z3524⟩,⟨(R Z481 u14 14),(R u94 Z1527 94),Z2594,Z3915⟩,⟨(R u78 Z702 78),(R u37 Z1875 37),Z2851,Z4124⟩,⟨Z990,(R Z2086 u33 33),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z990⟩⟩,⟨⟨Z172,(R u57 Z1239 57),Z2367,Z3641⟩,⟨Z505,(R u94 Z1548 94),Z2646,Z4023⟩,⟨Z797,(R u101 Z1934 101),Z2908,Z797⟩,⟨(R u85 Z1060 85),Z2158,Z3306,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1140 21),Z2220,Z3352⟩,⟨Z371,Z1353,(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3745⟩,⟨Z548,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2768,Z4057⟩,⟨Z928,(R u101 Z1997 101),(R u121 Z2944 121),Z928⟩⟩,⟨⟨(R u65 Z70 65),Z1190,(R Z2274 u100 100),Z3491⟩,⟨(R u65 Z449 65),Z1447,Z2551,Z3824⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1761 u97 97) u100 100),Z2806,(R (R Z4106 u36 36) u100 100)⟩,⟨Z967,Z2051,(R u63 (R u57 Z3106 57) 63),Z967⟩⟩,⟨⟨(R u65 Z129 65),Z1218,(R Z2351 u14 14),Z3547⟩,⟨(R u78 Z491 78),(R u94 Z1533 94),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3929⟩,⟨(R (R u78 Z719 78) u80 80),(R u101 Z1891 101),Z2863,Z4131⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u121 Z2102 121),Z3198,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z179,(R u57 Z1251 57),(R u78 Z2371 78),Z3649⟩,⟨Z520,Z1558,Z2678,Z4030⟩,⟨Z896,(R u101 Z1938 101),(R u57 Z2923 57),Z896⟩,⟨(R u21 Z1077 21),(R Z2168 u122 122),Z3310,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1157 85),Z2252,Z3415⟩,⟨(R Z403 u80 80),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2482,Z3756⟩,⟨(R u79 Z555 79),(R u94 Z1636 94),(R Z2774 u53 53),Z4063⟩,⟨(R Z934 u81 81),Z2011,(R u121 Z3029 121),(R Z934 u81 81)⟩⟩,⟨⟨(R u1 Z91 1),Z1196,(R u101 Z2307 101),Z3500⟩,⟨Z462,(R u94 (R u85 Z1475 85) 94),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3868⟩,⟨(R Z615 u92 92),(R (R Z1787 u33 33) u36 36),(R u63 Z2815 63),(R (R Z4112 u36 36) u100 100)⟩,⟨Z972,(R Z2058 u100 100),(R u63 (R u57 Z3118 57) 63),Z972⟩⟩,⟨⟨Z146,Z1222,(R Z2355 u14 14),Z3608⟩,⟨(R u78 Z497 78),(R u94 Z1539 94),Z2630,Z3933⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 Z1906 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4138⟩,⟨(R Z1037 u92 92),Z2124,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R Z1037 u92 92)⟩⟩,⟨⟨(R Z191 u100 100),(R u121 Z1274 121),(R u78 Z2375 78),Z3665⟩,⟨Z532,(R u63 Z1571 63),Z2686,(R (R Z4038 u36 36) u100 100)⟩,⟨Z900,(R u37 Z1959 37),(R u57 Z2927 57),Z900⟩,⟨(R (R Z1102 u30 30) u150 150),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),(R Z3315 u127 127),(R (R Z1102 u30 30) u150 150)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1168 85),Z2259,Z3427⟩,⟨(R u1 Z411 1),Z1381,(R Z2486 u80 80),Z3810⟩,⟨Z565,Z1732,Z2790,Z4070⟩,⟨Z944,Z2026,Z3052,Z944⟩⟩,⟨⟨(R u1 Z104 1),Z1201,Z2329,Z3517⟩,⟨Z474,(R u85 Z1487 85),(R Z2588 u122 122),Z3907⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1811,(R Z2829 u53 53),Z4117⟩,⟨Z982,(R u57 Z2070 57),(R (R Z3155 u117 117) u127 127),Z982⟩⟩,⟨⟨Z158,Z1226,Z2361,Z3632⟩,⟨Z501,(R u94 (R u78 Z1543 78) 94),Z2642,Z4017⟩,⟨(R u79 Z776 79),(R u37 Z1911 37),Z2897,Z4146⟩,⟨(R Z1041 u92 92),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3302,(R Z1041 u92 92)⟩⟩,⟨⟨(R Z296 u69 69),Z1296,(R u79 Z2415 79),Z3689⟩,⟨(R u79 Z539 79),Z1584,(R Z2697 u100 100),Z4043⟩,⟨(R Z908 u17 17),(R u37 Z1974 37),(R u121 Z2936 121),(R Z908 u17 17)⟩,⟨(R u85 Z1108 85),Z2198,Z3321,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1130 21),Z2217,Z3327⟩,⟨(R u79 Z343 79),(R (R Z1338 u92 92) u122 122),Z2435,Z3697⟩,⟨(R u79 Z545 79),(R Z1601 u127 127),Z2765,Z4054⟩,⟨Z924,(R u101 Z1988 101),(R u121 Z2941 121),Z924⟩⟩,⟨⟨(R u65 Z67 65),Z1182,(R Z2270 u100 100),Z3470⟩,⟨(R Z429 u137 137),(R Z1391 u92 92),(R u121 Z2516 121),Z3820⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1757,Z2797,(R (R Z4103 u36 36) u100 100)⟩,⟨(R Z957 u17 17),Z2045,(R (R Z3102 u92 92) u122 122),(R Z957 u17 17)⟩⟩,⟨⟨(R u65 Z126 65),Z1215,Z2341,Z3525⟩,⟨(R Z484 u14 14),(R u94 (R u78 Z1529 78) 94),Z2606,Z3924⟩,⟨(R u94 (R u78 Z703 78) 94),(R u37 Z1879 37),(R (R Z2856 u117 117) u127 127),Z4125⟩,⟨Z992,(R u121 Z2093 121),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z992⟩⟩,⟨⟨Z173,(R u57 Z1242 57),(R u78 Z2368 78),Z3642⟩,⟨Z512,Z1553,Z2674,Z4025⟩,⟨(R (R Z798 u14 14) u15 15),(R u101 Z1935 101),Z2909,(R (R Z798 u14 14) u15 15)⟩,⟨(R u85 Z1062 85),(R Z2164 u122 122),Z3307,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1142 21),Z2221,Z3357⟩,⟨(R Z376 u136 136),Z1355,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3746⟩,⟨(R u79 Z550 79),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2769,Z4058⟩,⟨Z929,(R u101 Z1998 101),(R (R u121 Z2945 121) u122 122),Z929⟩⟩,⟨⟨(R u65 Z71 65),Z1191,(R u37 Z2281 37),Z3495⟩,⟨(R u65 Z450 65),(R u21 Z1458 21),Z2560,Z3825⟩,⟨(R (R Z612 u80 80) u92 92),Z1765,(R u63 Z2811 63),(R (R Z4107 u36 36) u100 100)⟩,⟨Z969,Z2052,(R u57 Z3111 57),Z969⟩⟩,⟨⟨(R u65 Z130 65),Z1219,(R Z2352 u14 14),Z3553⟩,⟨(R u78 Z492 78),(R u94 (R u78 Z1536 78) 94),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3930⟩,⟨(R u79 Z761 79),(R u101 Z1895 101),Z2869,Z4133⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u121 Z2106 121),(R Z3205 u122 122),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z181,(R Z1256 u17 17),Z2372,Z3651⟩,⟨Z521,(R u63 Z1560 63),Z2680,Z4032⟩,⟨Z897,(R u101 Z1939 101),(R u57 Z2924 57),Z897⟩,⟨(R u21 Z1080 21),(R Z2169 u122 122),(R Z3311 u127 127),(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1159 85),Z2253,Z3417⟩,⟨(R Z404 u80 80),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2483 u80 80),Z3765⟩,⟨(R u79 Z556 79),(R (R Z1657 u80 80) u92 92),(R Z2776 u53 53),(R (R Z4067 u36 36) u100 100)⟩,⟨Z936,Z2019,(R u121 Z3039 121),Z936⟩⟩,⟨⟨(R u1 Z92 1),Z1197,(R u101 Z2317 101),Z3501⟩,⟨Z463,(R u94 (R u85 Z1481 85) 94),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3895⟩,⟨(R (R Z616 u80 80) u92 92),(R (R Z1788 u33 33) u36 36),(R u63 Z2823 63),Z4114⟩,⟨Z979,(R Z2060 u100 100),(R u121 Z3137 121),Z979⟩⟩,⟨⟨Z149,Z1223,Z2356,Z3610⟩,⟨(R u78 Z498 78),(R u94 (R u78 Z1540 78) 94),Z2636,Z3936⟩,⟨(R (R u79 Z773 79) u80 80),(R u37 Z1907 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4139⟩,⟨Z1038,Z2135,(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191),Z1038⟩⟩,⟨⟨(R u78 Z284 78),(R u121 Z1277 121),Z2409,Z3666⟩,⟨(R Z533 u15 15),(R Z1574 u15 15),Z2688,Z4039⟩,⟨Z901,(R u37 Z1961 37),(R u57 Z2928 57),Z901⟩,⟨(R u85 Z1103 85),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3317,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1169 85),Z2261,Z3428⟩,⟨(R u1 Z415 1),Z1385,(R Z2487 u80 80),Z3811⟩,⟨Z566,(R (R Z1734 u33 33) u36 36),Z2791,Z4071⟩,⟨Z945,Z2027,Z3095,Z945⟩⟩,⟨⟨(R Z113 u131 131),Z1202,Z2330,Z3519⟩,⟨Z475,(R u85 Z1488 85),(R Z2589 u122 122),Z3908⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R Z1813 u97 97) u100 100),Z2838,Z4120⟩,⟨(R Z983 u81 81),(R u57 Z2074 57),Z3158,(R Z983 u81 81)⟩⟩,⟨⟨(R Z163 u36 36),Z1227,(R u78 Z2362 78),Z3633⟩,⟨(R u78 Z502 78),(R u94 Z1544 94),Z2643,Z4018⟩,⟨Z794,(R u37 Z1913 37),Z2901,Z4152⟩,⟨(R u21 Z1044 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3303,(R u21 Z1044 21)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u79 Z2417 79),Z3690⟩,⟨Z541,(R u79 Z1585 79),(R Z2698 u100 100),Z4046⟩,⟨Z920,(R (R Z1983 u47 47) u167 167),(R u121 Z2937 121),Z920⟩,⟨(R u85 Z1109 85),Z2200,Z3322,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1131 21),Z2218,Z3328⟩,⟨(R u79 Z346 79),Z1341,Z2450,Z3742⟩,⟨Z546,Z1606,Z2766,Z4055⟩,⟨Z925,(R u101 Z1995 101),(R u121 Z2942 121),Z925⟩⟩,⟨⟨(R u65 Z68 65),Z1187,(R Z2271 u100 100),Z3471⟩,⟨(R u65 Z434 65),(R Z1392 u92 92),Z2541,Z3821⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1758,(R Z2802 u117 117),(R (R Z4104 u36 36) u100 100)⟩,⟨(R Z959 u17 17),Z2046,(R (R Z3104 u92 92) u122 122),(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z127 65),Z1216,Z2343,Z3545⟩,⟨(R u78 Z486 78),(R u94 Z1530 94),Z2610,Z3925⟩,⟨(R u94 (R u78 Z705 78) 94),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2858 u117 117) u127 127),Z4126⟩,⟨Z995,(R u121 Z2096 121),Z3186,Z995⟩⟩,⟨⟨Z175,(R u57 Z1245 57),Z2369,Z3644⟩,⟨Z515,Z1554,Z2675,Z4026⟩,⟨Z883,(R u101 Z1936 101),Z2910,Z883⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2166 u122 122),Z3308,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1144 21),Z2222,Z3359⟩,⟨(R Z400 u80 80),Z1358,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3747⟩,⟨(R u79 Z551 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2770,Z4061⟩,⟨(R Z930 u81 81),(R u101 Z2000 101),(R u121 Z3027 121),(R Z930 u81 81)⟩⟩,⟨⟨Z88,Z1193,(R u37 Z2284 37),Z3496⟩,⟨Z455,(R u21 Z1461 21),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3854⟩,⟨(R Z613 u80 80),Z1782,Z2812,(R (R Z4110 u36 36) u100 100)⟩,⟨Z970,Z2053,(R u57 Z3112 57),Z970⟩⟩,⟨⟨Z139,Z1220,(R Z2353 u14 14),Z3557⟩,⟨Z495,(R u94 Z1537 94),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3931⟩,⟨(R u79 Z763 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4134⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z2112 u97 97),(R u63 Z3226 63),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z184,(R u121 Z1265 121),(R u78 Z2373 78),Z3661⟩,⟨Z522,(R u63 Z1562 63),Z2682,Z4034⟩,⟨Z898,(R u101 Z1941 101),(R u57 Z2925 57),Z898⟩,⟨(R u21 Z1082 21),Z2170,(R Z3312 u127 127),(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u85 Z1166 85),Z2255,Z3424⟩,⟨(R Z405 u80 80),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2484 u80 80),Z3773⟩,⟨(R u79 Z557 79),Z1712,(R Z2777 u53 53),Z4068⟩,⟨Z941,Z2020,(R u121 Z3040 121),Z941⟩⟩,⟨⟨(R u1 Z102 1),Z1199,(R u101 Z2322 101),Z3505⟩,⟨Z469,(R u94 (R u85 Z1482 85) 94),Z2579,Z3902⟩,⟨(R (R Z617 u80 80) u92 92),Z1808,(R u63 Z2824 63),Z4115⟩,⟨Z980,Z2064,(R u121 Z3138 121),Z980⟩⟩,⟨⟨Z152,Z1224,Z2358,Z3612⟩,⟨Z499,(R u94 Z1541 94),Z2639,Z3937⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 Z1908 37),Z2888,Z4141⟩,⟨(R Z1039 u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191),(R Z1039 u92 92)⟩⟩,⟨⟨(R u78 Z287 78),(R Z1282 u81 81),(R u79 Z2412 79),Z3668⟩,⟨(R Z534 u15 15),Z1580,Z2691,Z4040⟩,⟨Z903,(R u37 Z1970 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z903⟩,⟨(R u94 (R u85 Z1104 85) 94),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3318,(R u94 (R u85 Z1104 85) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1170 85),Z2262,Z3430⟩,⟨(R u1 Z417 1),(R Z1388 u92 92),Z2488,Z3816⟩,⟨Z567,(R (R Z1735 u33 33) u36 36),Z2792,Z4072⟩,⟨Z946,Z2031,(R Z3099 u122 122),Z946⟩⟩,⟨⟨(R u65 Z116 65),Z1206,Z2332,Z3521⟩,⟨Z479,(R u85 Z1490 85),(R Z2591 u122 122),Z3909⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R Z1814 u97 97) u100 100),Z2839,Z4121⟩,⟨(R Z985 u81 81),(R u57 Z2076 57),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z985 u81 81)⟩⟩,⟨⟨(R Z164 u36 36),Z1228,(R u78 Z2365 78),Z3635⟩,⟨(R u78 Z503 78),(R u94 (R u78 Z1545 78) 94),Z2644,Z4019⟩,⟨Z795,(R u101 Z1932 101),Z2906,Z4163⟩,⟨(R u21 Z1046 21),Z2145,Z3304,(R u21 Z1046 21)⟩⟩,⟨⟨Z332,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u79 Z2421 79),Z3692⟩,⟨Z542,(R u79 Z1587 79),(R Z2699 u100 100),Z4048⟩,⟨Z921,(R u101 Z1985 101),(R u121 Z2938 121),Z921⟩,⟨(R u94 (R u85 Z1110 85) 94),Z2201,Z3323,(R u94 (R u85 Z1110 85) 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
