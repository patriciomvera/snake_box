import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2695528 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125357211287616) (lf 155653) (lf 155653)) (lf 15906218125) (lf 62128917192777) (lf 3326211)) (node (node (lf 5167521805) (lf 16644866148) (lf 5167521805) (lf 5167521805)) (lf 12617949332) (lf 139103322218709) (lf 3342663)) (node (lf 10067542152) (lf 106115691421857) (lf 128108608659625) (lf 3449251)) (node (lf 1368103) (lf 1477224663142137864) (lf 1657386792661942320) (lf 15301640227))) (node (node (node (lf 2483200005) (lf 15302418532) (lf 2483200005) (lf 2483200005)) (lf 8781505959783715618958) (lf 132505178546321) (lf 3440925)) (node (lf 7674566190327676371080) (lf 12819341499) (lf 6376054815) (lf 3490133)) (node (lf 6241624097) (lf 1614019) (lf 136904835670185) (lf 13087408144)) (node (lf 127004935774343) (lf 1794255) (lf 811059) (lf 11274838056))) (node (node (node (lf 2617434119) (lf 15772221512) (lf 2617434119) (lf 2617434119)) (lf 106114751783081) (lf 121510330671253) (lf 3506473)) (node (lf 46732801122309) (lf 139101174472885) (lf 1153045214564942032) (lf 3514795)) (node (lf 53330676293649) (lf 125907571875973) (lf 13429734148749316948012) (lf 548894)) (node (lf 97318121808009) (lf 14832738501) (lf 139104127525053) (lf 13087703092))) (node (node (node (lf 9740205138888510980100) (lf 14362173526) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3691421747) (lf 14967087323) (lf 3408183)) (node (lf 47832446984199) (lf 4228309023) (lf 129757943210180) (lf 3309933)) (node (lf 29139809902597) (lf 118211393167559) (lf 7584210991) (lf 12080930868)) (node (lf 1532067) (lf 16040730831) (lf 141304224751809) (lf 116560447045686)))) (node (node (node (node (lf 1335429) (lf 131954281152576) (lf 1335429) (lf 1335429)) (lf 7449485359) (lf 123709085573321) (lf 3482023)) (node (node (lf 43432789811215) (lf 131956831289446) (lf 43432789811215) (lf 43432789811215)) (lf 1499191) (lf 1135030266232520908) (lf 3457353)) (node (lf 2080595987) (lf 141300197728417) (lf 136904835915977) (lf 3359103)) (node (lf 56628540153895) (lf 1044949476249747652) (lf 141303419347121) (lf 1925155))) (node (node (node (lf 11074084997) (lf 16107044931) (lf 11074084997) (lf 11074084997)) (lf 62125695688745) (lf 5839167571) (lf 3440927)) (node (lf 1543675923) (lf 1548349) (lf 122610177982670) (lf 3424599)) (node (lf 86441664369572614550798350) (lf 55530505183301) (lf 9150634525732254580904) (lf 125353990062096)) (node (lf 8486322024707295297670) (lf 1053962173398220994) (lf 2040023) (lf 117659019165736))) (node (node (node (lf 13355786375) (lf 117661971955796) (lf 13355786375) (lf 13355786375)) (lf 132504104607919) (lf 120960574849172) (lf 3244331)) (node (lf 12147925125) (lf 1135012671898730668) (lf 1153045214430625952) (lf 3391845)) (node (lf 123708011454609) (lf 8412634141899923931268) (lf 139104396091597) (lf 14362001438)) (node (lf 1044931881915957412) (lf 15906480269) (lf 139104060407996) (lf 123157382692916))) (node (node (node (lf 13490004103) (lf 16913186902) (lf 13490004103) (lf 13490004103)) (lf 3691405331) (lf 1810525) (lf 3522871)) (node (lf 14429642899) (lf 105565935583406) (lf 1062977070777794724) (lf 3342703)) (node (lf 55528894275589) (lf 127007083520135) (lf 132507192058063) (lf 12886237248)) (node (lf 7315267629) (lf 13893165199) (lf 141303956250849) (lf 126456051843126)))) (node (node (node (node (lf 1597575) (lf 13423370312) (lf 1597575) (lf 1597575)) (lf 91277957943850287122137102) (lf 123709085573265) (lf 3178761)) (node (node (lf 113261375783055) (lf 16108052592) (lf 113261375783055) (lf 113261375783055)) (lf 1396146124410372118) (lf 6510338135) (lf 3244363)) (node (lf 12483518610) (lf 1153027620231151776) (lf 132506789388489) (lf 3473791)) (node (lf 88858040197222780681601030) (lf 1044949476249747592) (lf 8892402629997261095088) (lf 16107462768))) (node (node (node (lf 13221601413) (lf 2064451) (lf 13221601413) (lf 13221601413)) (lf 62125695672361) (lf 5839151123) (lf 3227941)) (node (lf 10403111059) (lf 35738221977645) (lf 1585320401457348640) (lf 3359067)) (node (lf 4362346527) (lf 55531042086981) (lf 909419) (lf 16644177936)) (node (lf 26940786647049) (lf 6241755205) (lf 1761463) (lf 11275165736))) (node (node (node (lf 13356032135) (lf 14227955796) (lf 13356032135) (lf 13356032135)) (lf 132504104607917) (lf 1540282755446358086) (lf 3178801)) (node (lf 954862087049461892) (lf 35738356211759) (lf 1603340847750594628) (lf 3539301)) (node (lf 319523) (lf 56630151028807) (lf 8855504637150434525356) (lf 876574)) (node (lf 10994736881380318609442) (lf 7449747535) (lf 7449862207) (lf 15772057652))) (node (node (node (lf 13490004101) (lf 15772418144) (lf 13490004101) (lf 13490004101)) (lf 11363464594523139899412) (lf 53332555767885) (lf 3440961)) (node (lf 963870385950048390) (lf 35738221944865) (lf 1612349146651181094) (lf 3457393)) (node (lf 99517145063557) (lf 1646665) (lf 1974385) (lf 13422362659)) (node (lf 7315365933) (lf 53331750412361) (lf 1157563658807279808) (lf 16644489270)))) (node (node (node (node (lf 1089541) (lf 14362894422) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 132506252353741) (lf 3522835)) (node (node (lf 26939175854089) (lf 2064619) (lf 26939175854089) (lf 26939175854089)) (lf 4228358203) (lf 6376087639) (lf 3375445)) (node (lf 6241345557) (lf 565315) (lf 128108474212521) (lf 9663963152)) (node (lf 96218610196615) (lf 1679555) (lf 1007715) (lf 2064547))) (node (node (node (lf 1105927) (lf 123158724870216) (lf 1105927) (lf 1105927)) (lf 62126769446953) (lf 1531274456545771540) (lf 3375401)) (node (lf 5704425491) (lf 106115557187765) (lf 123710025212065) (lf 3408225)) (node (lf 53330676293663) (lf 117111747322053) (lf 1958123) (lf 11274616862)) (node (lf 1333091880732508168) (lf 14027432133) (lf 1007675) (lf 16912810024))) (node (node (node (lf 22541129293829) (lf 16913170516) (lf 22541129293829) (lf 22541129293829)) (lf 7084346957107568115856) (lf 12617996332616565440534) (lf 3473717)) (node (lf 47832446984211) (lf 4362592287) (lf 130307766132933) (lf 3457383)) (node (lf 1368227) (lf 56630687948871) (lf 7584211047) (lf 2064414)) (node (lf 1925293) (lf 7449731087) (lf 210014103650366) (lf 105565330604086))) (node (node (node (lf 13490266249) (lf 126459138850916) (lf 13490266249) (lf 13490266249)) (lf 11363464594523139899412) (lf 123709890978005) (lf 3547567)) (node (lf 10805747849) (lf 11806208975238779502624) (lf 1071984270166769830) (lf 3359091)) (node (lf 125906229436549) (lf 44535120437257) (lf 62129722499121) (lf 14362001443)) (node (lf 12684992677) (lf 62127843418185) (lf 3195139) (lf 109964048269376))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126456722931776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 53331750363153) (lf 3350935)) (node (node (lf 112161729912964) (lf 16913301604) (lf 112161729912964) (lf 112161729912964)) (lf 12148048020) (lf 139103322218701) (lf 3375433)) (node (lf 10738647176) (lf 106115691323553) (lf 136905372803303) (lf 3187075)) (node (lf 30239724216359) (lf 128107132035271) (lf 1657386792527724592) (lf 15302156388))) (node (node (node (lf 4630683653) (lf 15435874371) (lf 4630683653) (lf 4630683653)) (lf 1450033) (lf 132506252353681) (lf 3490077)) (node (lf 7674638247921714299016) (lf 12685107355) (lf 123710025195735) (lf 3539285)) (node (lf 10478164998020239933460) (lf 1630403) (lf 9150666052579048063176) (lf 116557896908816)) (node (lf 100617059360903) (lf 1925327) (lf 679987) (lf 13087604776))) (node (node (node (lf 4764917767) (lf 131954818023496) (lf 4764917767) (lf 4764917767)) (lf 97318524493969) (lf 14765695172) (lf 3522857)) (node (lf 12147925139) (lf 139101174472877) (lf 1013431976714698912) (lf 3539297)) (node (lf 12953329809) (lf 125908377247941) (lf 13429720636300764741676) (lf 1597470)) (node (lf 128104447385737) (lf 15906480325) (lf 140754468831452) (lf 109963242962996))) (node (node (node (lf 9731907719) (lf 15772336214) (lf 9731907719) (lf 9731907719)) (lf 3959857203) (lf 14832853147) (lf 3424567)) (node (lf 10256632915856606773254) (lf 4228243487) (lf 129757943210148) (lf 3342701)) (node (lf 55528894308389) (lf 113812943986823) (lf 7449927759) (lf 12214255651)) (node (lf 1053944579064430754) (lf 14027448463) (lf 141304224686305) (lf 117659958689846)))) (node (node (node (node (lf 1597573) (lf 16644571200) (lf 1597573) (lf 1597573)) (lf 7449468967) (lf 132505178595529) (lf 3514795)) (node (node (lf 9961593097067841052678) (lf 16644882534) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 34638307581975) (lf 1826911) (lf 3490121)) (node (lf 3959676955) (lf 141300197630113) (lf 136904835915945) (lf 3383707)) (node (lf 56627600613383) (lf 936859236700815496) (lf 141303419117745) (lf 1335403))) (node (node (node (lf 13221568645) (lf 16107724912) (lf 13221568645) (lf 13221568645)) (lf 62126769446959) (lf 6107603027) (lf 3490079)) (node (lf 82814444134824463330082835) (lf 35738222026805) (lf 1843297) (lf 3473751)) (node (lf 86441664369572614550765582) (lf 55531042054213) (lf 9150666052579047833768) (lf 126453501706256)) (node (lf 1384489) (lf 1679437) (lf 2039991) (lf 123156577386536))) (node (node (node (lf 13355835527) (lf 123159530176596) (lf 13355835527) (lf 13355835527)) (lf 106114751766697) (lf 120960574849172) (lf 3309867)) (node (lf 14295408773) (lf 1564735) (lf 6913040483) (lf 3424613)) (node (lf 123158188531856) (lf 8412670172895966150788) (lf 139104396091565) (lf 15033171998)) (node (lf 1044928033423917192) (lf 1695823) (lf 1153060608667254972) (lf 125356405981236))) (node (node (node (lf 110512261111943) (lf 125359358771296) (lf 110512261111943) (lf 110512261111943)) (lf 1482805) (lf 53332555817045) (lf 3391803)) (node (lf 12282159239) (lf 105015844192430) (lf 1892455) (lf 3375473)) (node (lf 88255274378863047984037892) (lf 118211393151111) (lf 132507192058031) (lf 1597475)) (node (lf 4094009381) (lf 16040845519) (lf 141303956250817) (lf 12214689846)))) (node (node (node (node (lf 1335443) (lf 14227767363) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 132505178595473) (lf 3244303)) (node (node (lf 113261375774854) (lf 2031723) (lf 113261375774854) (lf 113261375774854)) (lf 1396149973036613654) (lf 53332690001951) (lf 3293515)) (node (lf 14631002258) (lf 1153027620231053472) (lf 132506789388457) (lf 3506559)) (node (lf 88859811084653856798556166) (lf 1044949476249731208) (lf 9445818464107209818288) (lf 2031651))) (node (node (node (lf 11074183301) (lf 2064579) (lf 11074183301) (lf 11074183301)) (lf 35737416605713) (lf 6107586579) (lf 3211559)) (node (lf 84672462880915) (lf 4362575925) (lf 12986944728738600452128) (lf 3391835)) (node (lf 6509830175) (lf 55531042021381) (lf 876643) (lf 16912613392)) (node (lf 10920688686960707141640) (lf 7315497029) (lf 17249018089) (lf 15771959336))) (node (node (node (lf 7305658333200028598407) (lf 15772319828) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751733905) (lf 1540282755446358038) (lf 3375413)) (node (lf 1237015) (lf 35738356211743) (lf 1603340847750594596) (lf 3359079)) (node (lf 417827) (lf 56630687899719) (lf 9298240007368015970476) (lf 1925150)) (node (lf 1433773) (lf 6375989319) (lf 210014909087838) (lf 131953475846196))) (node (node (node (lf 11342585993) (lf 131956428636256) (lf 11342585993) (lf 11342585993)) (lf 1387141674136125476) (lf 6510321749) (lf 3473729)) (node (lf 10805764245) (lf 11806208975238779502624) (lf 1612345298024710182) (lf 3482023)) (node (lf 125906229469349) (lf 44535120453701) (lf 62129856946257) (lf 13423108168)) (node (lf 11879686309) (lf 62127843434569) (lf 1157561459784024256) (lf 16912924726)))) (node (node (node (node (lf 1409359877) (lf 15033172035) (lf 1409359877) (lf 1409359877)) (lf 16040452263) (lf 123709085556881) (lf 3211543)) (node (node (lf 97317584773257) (lf 16644964464) (lf 97317584773257) (lf 97317584773257)) (lf 8254890043) (lf 52232909938719) (lf 3391829)) (node (lf 6241624091) (lf 581699) (lf 136905372803273) (lf 10939924496)) (node (lf 127005338443943) (lf 1794253) (lf 1007699) (lf 98967321215016))) (node (node (node (lf 4764803079) (lf 125357748158536) (lf 4764803079) (lf 4764803079)) (lf 62125695639569) (lf 1531270608053633044) (lf 3408169)) (node (lf 3556941829) (lf 139101174472891) (lf 123710025113761) (lf 3440993)) (node (lf 4362346513) (lf 125907840344261) (lf 1941613) (lf 12080021534)) (node (lf 1333091880732491784) (lf 14832771277) (lf 8255135803) (lf 100067638165556))) (node (node (node (lf 40134925950981) (lf 123159664394326) (lf 40134925950981) (lf 40134925950981)) (lf 8855301943827497320616) (lf 122060220711062) (lf 3506485)) (node (lf 30238650327047) (lf 4228341815) (lf 130307766132901) (lf 3506535)) (node (lf 1351717) (lf 56630687883271) (lf 62129856897103) (lf 11274616867)) (node (lf 1433763) (lf 100949364644900102929432590) (lf 1720442135247568958) (lf 12214362166))) (node (node (node (lf 7379454313395251101828) (lf 15301697636) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1387141674136010772) (lf 139103322218715) (lf 3178821)) (node (lf 87970997764232) (lf 1441187619047604256) (lf 132506789404901) (lf 3391859)) (node (lf 6641602578041397330052) (lf 1477224663142154308) (lf 1657386792662171728) (lf 14362632278)) (node (lf 15906218149) (lf 44535388905489) (lf 3227907) (lf 116561118134336))))) (node (node (node (node (node (lf 1106053) (lf 12885778496) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 62127843385361) (lf 3416479)) (node (node (lf 17043571204103) (lf 15435915366) (lf 17043571204103) (lf 17043571204103)) (lf 103366241058964) (lf 139103053717709) (lf 3408201)) (node (lf 10738630792) (lf 141300197744817) (lf 132506789404873) (lf 3219847)) (node (lf 56628003282983) (lf 114912455614601) (lf 132507057856721) (lf 15435874339))) (node (node (node (lf 4630814725) (lf 15436636262) (lf 4630814725) (lf 4630814725)) (lf 35737416622121) (lf 8855378520966094717072) (lf 3522845)) (node (lf 7674638256168252850312) (lf 12819325083) (lf 123710025162959) (lf 3359063)) (node (lf 10478164998020239884300) (lf 1613893) (lf 9150666052579048063144) (lf 117657408552976)) (node (lf 8486322024707362447522) (lf 1794243) (lf 1666398938913718322) (lf 109962437656616))) (node (node (node (lf 4765048839) (lf 16644636744) (lf 4765048839) (lf 4765048839)) (lf 132503030849705) (lf 14765695124) (lf 3162411)) (node (lf 14295408787) (lf 139100905971885) (lf 1153045214564941984) (lf 3342691)) (node (lf 15100813457) (lf 125908377182341) (lf 139104396091621) (lf 13422362654)) (node (lf 128104984289417) (lf 13758931085) (lf 140754468831420) (lf 116560312827956))) (node (node (node (lf 110510650499207) (lf 131955757547606) (lf 110510650499207) (lf 110510650499207)) (lf 3557187603) (lf 14967070875) (lf 3473719)) (node (lf 10256777031044682629126) (lf 106115691405495) (lf 127558718357668) (lf 3211631)) (node (lf 55528088969221) (lf 127008023060679) (lf 7449927727) (lf 12215148598)) (node (lf 3288703013) (lf 14966972615) (lf 141304224686273) (lf 123157516910646)))) (node (node (node (node (lf 1204359) (lf 16913006656) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 114912858284177) (lf 3547567)) (node (node (lf 96216999387271) (lf 16913317990) (lf 96216999387271) (lf 96216999387271)) (lf 1396149973036711974) (lf 6510338139) (lf 3162443)) (node (lf 6107160603) (lf 869299194305052832) (lf 128108608430249) (lf 3408255)) (node (lf 56628540203047) (lf 8560226109437932765320) (lf 9445818464107210014928) (lf 1925283))) (node (node (node (lf 10000375941) (lf 2031683) (lf 10000375941) (lf 10000375941)) (lf 35737416605737) (lf 5704933395) (lf 3522847)) (node (lf 10134659219) (lf 4362575931) (lf 1585320401457348688) (lf 3490135)) (node (lf 1318945) (lf 46734143692805) (lf 9150666052578913616040) (lf 15771762704)) (node (lf 22542605918217) (lf 6241787981) (lf 1892567) (lf 125355600674856))) (node (node (node (lf 11208417415) (lf 125358553464916) (lf 11208417415) (lf 11208417415)) (lf 132503030833321) (lf 1761367) (lf 3326251)) (node (lf 14295670933) (lf 35738356244535) (lf 106993846205060452603936802) (lf 3457381)) (node (lf 1335331) (lf 1630279) (lf 139104127590605) (lf 15301640222)) (node (lf 1044931881915957384) (lf 5436465223) (lf 8255299647) (lf 126455917625396))) (node (node (node (lf 9731907717) (lf 126458870415456) (lf 9731907717) (lf 9731907717)) (lf 33538661834789) (lf 6510321755) (lf 3375425)) (node (lf 14429642887) (lf 1581121) (lf 61029808365607) (lf 3408241)) (node (lf 99517413531813) (lf 8486430125394151096454) (lf 132507191861423) (lf 1335363)) (node (lf 3020201997) (lf 14966972559) (lf 141303956119745) (lf 15772074038)))) (node (node (node (node (lf 1597587) (lf 14228676692) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 123709085556937) (lf 3391763)) (node (node (lf 1187857) (lf 2031851) (lf 1187857) (lf 1187857)) (lf 11437260579116744491030) (lf 6510338127) (lf 3342667)) (node (lf 14631256219) (lf 1153027620096835744) (lf 136904835899593) (lf 3539327)) (node (lf 88859811120685952352403462) (lf 12175328519692063703106) (lf 9445818464106941382832) (lf 2031779))) (node (node (node (lf 13221666949) (lf 116561655005256) (lf 13221666949) (lf 13221666949)) (lf 62126769446957) (lf 1744981) (lf 3227943)) (node (lf 1220629) (lf 4362575917) (lf 1585320401457250336) (lf 3318163)) (node (lf 35736342749201) (lf 97926090784102505085681668) (lf 1007723) (lf 286750)) (node (lf 1333091880732508196) (lf 5167947789) (lf 17181909224) (lf 131952670539816))) (node (node (node (lf 1122313) (lf 131955623329876) (lf 1122313) (lf 1122313)) (lf 132504104607913) (lf 1540278906820018198) (lf 3391797)) (node (lf 30238650327059) (lf 4362592311) (lf 1603336999258325028) (lf 3408231)) (node (lf 811043) (lf 47833655336967) (lf 9298226494919463764140) (lf 16107044894)) (node (lf 1417379) (lf 7449731143) (lf 210014909087806) (lf 16644472884))) (node (node (node (lf 13490069641) (lf 16644833376) (lf 13490069641) (lf 13490069641)) (lf 1387141674136125460) (lf 6510321741) (lf 3506497)) (node (lf 10134659209) (lf 1441187619047702576) (lf 1612349146650951718) (lf 3506545)) (node (lf 125905424130181) (lf 40136939708425) (lf 62129856946225) (lf 14227767331)) (node (lf 11879686285) (lf 62128917192783) (lf 3162371) (lf 12885450816)))) (node (node (node (node (lf 2483101701) (lf 15033983072) (lf 2483101701) (lf 2483101701)) (lf 12819226767) (lf 132506252353737) (lf 3375389)) (node (node (lf 114910844690577) (lf 16913399920) (lf 114910844690577) (lf 114910844690577)) (lf 8254906427) (lf 6376087583) (lf 3424597)) (node (lf 4093911061) (lf 680003) (lf 136905372803241) (lf 100065222246416)) (node (lf 100616656707719) (lf 1925325) (lf 1007667) (lf 100066832859176))) (node (node (node (lf 1543626759) (lf 126457259802696) (lf 1543626759) (lf 1543626759)) (lf 62126769446929) (lf 12544200348022960848916) (lf 3424553)) (node (lf 5704425477) (lf 139100906021045) (lf 141302345474209) (lf 3473761)) (node (lf 6509830161) (lf 125908377215173) (lf 62129722662989) (lf 12214255646)) (node (lf 92919941079177) (lf 15906513101) (lf 141304224653501) (lf 105565196386356))) (node (node (node (lf 40134926016521) (lf 125358687682646) (lf 40134926016521) (lf 40134926016521)) (lf 8855234388183685070992) (lf 6376104027) (lf 3522869)) (node (lf 47830836371463) (lf 4228341791) (lf 128108474179749) (lf 3539303)) (node (lf 29140078370853) (lf 98531217785703672605851654) (lf 62129856897071) (lf 11275624488)) (node (lf 1532079) (lf 14027448519) (lf 141304224751857) (lf 13087719478))) (node (node (node (lf 1140957189) (lf 15772450916) (lf 1140957189) (lf 1140957189)) (lf 103915996881045) (lf 139103053766869) (lf 3227973)) (node (lf 87970997764232) (lf 1441187618913386528) (lf 136904835916005) (lf 3539315)) (node (lf 8412490009117514285188) (lf 1477220814650114056) (lf 1657386792662171696) (lf 15033172003)) (node (lf 12684992653) (lf 62128917192781) (lf 3252619) (lf 117660629778496))))) (node (node (node (node (node (lf 1204357) (lf 15772155968) (lf 1204357) (lf 1204357)) (lf 4228259887) (lf 62128917192721) (lf 3449251)) (node (node (lf 25840603766799) (lf 15772467302) (lf 25840603766799) (lf 25840603766799)) (lf 103366241058964) (lf 1008927827197329612) (lf 3424585)) (node (lf 1269787) (lf 106115557105825) (lf 132506789404841) (lf 3416479)) (node (lf 30239321546759) (lf 128106595131529) (lf 132507057856689) (lf 15436374118))) (node (node (node (lf 10000343173) (lf 1925187) (lf 10000343173) (lf 10000343173)) (lf 26941189333009) (lf 8855446076609906966672) (lf 3359007)) (node (lf 7674638256168252833928) (lf 104466222637210) (lf 123160269373646) (lf 3408215)) (node (lf 86441664369572614550798358) (lf 46734412161093) (lf 8855486620552901755048) (lf 123154966773776)) (node (lf 8486285992611741450374) (lf 1925339) (lf 2040039) (lf 116559507521576))) (node (node (node (lf 10134560903) (lf 16913072200) (lf 10134560903) (lf 10134560903)) (lf 106114751783057) (lf 14295793812) (lf 3195179)) (node (lf 117110136283283) (lf 864795044787683500) (lf 1153045214564843680) (lf 3375461)) (node (lf 15101075617) (lf 7822338331541218279556) (lf 132507057823917) (lf 14227767326)) (node (lf 792726454291169416) (lf 15906611405) (lf 140754468700348) (lf 117659824472116))) (node (node (node (lf 11342520455) (lf 16644751446) (lf 11342520455) (lf 11342520455)) (lf 3959873587) (lf 122060556427418) (lf 3506487)) (node (lf 12282159251) (lf 106115691372719) (lf 129757741613220) (lf 3244399)) (node (lf 55528894341157) (lf 118210990497927) (lf 110620845065368920025317422) (lf 12885426211)) (node (lf 4094042157) (lf 16040714439) (lf 141304224555201) (lf 125356540198966)))) (node (node (node (node (lf 1335431) (lf 13422362691) (lf 1335431) (lf 1335431)) (lf 7449468943) (lf 132506252353743) (lf 3383707)) (node (node (lf 113809185431687) (lf 16107044971) (lf 113809185431687) (lf 113809185431687)) (lf 1396149973036711958) (lf 53332690001999) (lf 3195211)) (node (lf 6107127827) (lf 1153027620231151792) (lf 136905372803301) (lf 3441023)) (node (lf 56628540137479) (lf 1044945627757707400) (lf 9445818464107210014896) (lf 16107044899))) (node (node (node (lf 11074117765) (lf 2031811) (lf 11074117765) (lf 11074117765)) (lf 26941055115281) (lf 6107619411) (lf 3178789)) (node (lf 10403094675) (lf 4094124085) (lf 12986944728738600452128) (lf 3539287)) (node (lf 2214846481) (lf 55530236715013) (lf 893035) (lf 131951059927056)) (node (lf 26940786663433) (lf 7315529805) (lf 1892535) (lf 126455112319016))) (node (node (node (lf 13355901063) (lf 126458065109076) (lf 13355901063) (lf 13355901063)) (lf 106114751766673) (lf 52232641372183) (lf 3457327)) (node (lf 117110136283269) (lf 4362592315) (lf 1876069) (lf 3506533)) (node (lf 303139) (lf 47834058006599) (lf 139104127590573) (lf 15435874334)) (node (lf 1044931881915941000) (lf 6376005711) (lf 8255168575) (lf 12080472116))) (node (node (node (lf 11342520453) (lf 15033262176) (lf 11342520453) (lf 11342520453)) (lf 33538661720085) (lf 6241869909) (lf 3408193)) (node (lf 14429905047) (lf 35738356260913) (lf 1612349146651181126) (lf 3441009)) (node (lf 125905692598437) (lf 8486466157489704943750) (lf 1076488969238724782) (lf 1597603)) (node (lf 7315234853) (lf 1712209) (lf 141303419248833) (lf 131953610063926)))) (node (node (node (node (lf 873787397950718084) (lf 14362001475) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040468655) (lf 132505178579145) (lf 3490067)) (node (node (lf 18143082831881) (lf 2064491) (lf 18143082831881) (lf 18143082831881)) (lf 104465886920854) (lf 6510338079) (lf 3359055)) (node (lf 4093861909) (lf 1597507) (lf 136904835899561) (lf 9663922192)) (node (lf 100617059377319) (lf 1695949) (lf 9445818463007429755056) (lf 2064419))) (node (node (node (lf 13221798021) (lf 117661166649416) (lf 13221798021) (lf 13221798021)) (lf 35737416572945) (lf 1531274456545771588) (lf 3309863)) (node (lf 3556941843) (lf 4094074925) (lf 1585320401323032608) (lf 3375457)) (node (lf 53328528793617) (lf 97926681079912863791333380) (lf 1941739) (lf 1335326)) (node (lf 1333088032240467976) (lf 7315628109) (lf 1007707) (lf 16644374568))) (node (node (node (lf 40134925950983) (lf 16644735060) (lf 40134925950983) (lf 40134925950983)) (lf 132503030800529) (lf 1540282755446259734) (lf 3424565)) (node (lf 47830836371475) (lf 4362592303) (lf 1603340847750348836) (lf 3424615)) (node (lf 1351843) (lf 56629748359175) (lf 1957999) (lf 2031646)) (node (lf 1532077) (lf 5302181903) (lf 210014908956734) (lf 16912908340))) (node (node (node (lf 110512261177481) (lf 16913268832) (lf 110512261177481) (lf 110512261177481)) (lf 1387137825643986964) (lf 6241820749) (lf 3522881)) (node (lf 10805764233) (lf 1441187619047702560) (lf 13208364209366475784230) (lf 3539313)) (node (lf 125906229502117) (lf 44535120453641) (lf 62129856716849) (lf 14228414548)) (node (lf 15906250925) (lf 53331750395977) (lf 3187075) (lf 13087801408)))) (node (node (node (node (lf 4630585349) (lf 15301640259) (lf 4630585349) (lf 4630585349)) (lf 16040583343) (lf 123709085524113) (lf 3391773)) (node (node (lf 6493974569610265067656) (lf 2064632) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 94905178124558541550665754) (lf 6376054863) (lf 3473749)) (node (lf 6241394709) (lf 811075) (lf 132506789159081) (lf 9664225296)) (node (lf 127005875314855) (lf 1695939) (lf 811091) (lf 105564391079976))) (node (node (node (lf 4764852231) (lf 13422649416) (lf 4764852231) (lf 4764852231)) (lf 91882494649641645491191824) (lf 1531274456545656852) (lf 3457321)) (node (lf 5704687637) (lf 106115557138605) (lf 141302345375905) (lf 3490145)) (node (lf 6510092321) (lf 117111478853765) (lf 62129722662957) (lf 12885426206)) (node (lf 128104447402149) (lf 14027432077) (lf 141304224522429) (lf 12080144436))) (node (node (node (lf 9740061023700435124228) (lf 126458199326806) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8855301943827497320592) (lf 104576584825608357357961242) (lf 3359031)) (node (lf 47832447049751) (lf 4228309039) (lf 130307497435301) (lf 3178861)) (node (lf 55528357437477) (lf 98531217821735768159698950) (lf 7584211023) (lf 12080021539)) (node (lf 1925295) (lf 14966989007) (lf 141304224751841) (lf 109963377180726))) (node (node (node (lf 3020038157) (lf 131956697071716) (lf 3020038157) (lf 3020038157)) (lf 12617949348) (lf 123709890928845) (lf 3162439)) (node (lf 10738647188) (lf 106115691421873) (lf 128108608659657) (lf 3252619)) (node (lf 8412526040113556504708) (lf 1477224663142154248) (lf 13577312605488510795824) (lf 15033720928)) (node (lf 15906349229) (lf 53331750395921) (lf 3293443) (lf 123158187999296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x228609882d305ed 0x1aea451c35308a1 0x10a422948a58e02 0x22a62cd85d6914f) (w 0x1bb4455c7070d91 0x22be38586a4915b 0x168414848b18d06 0x182c36c866709e6)) (q (w 0x115c35586ad0c12 0x197a304c3530312 0x60c14648b38e16 0x19240b581d105be) (w 0x17ec2fb85fd0c5e 0x1752317c0030bea 0x23c05148b58ab2 0xd22047c3a90106))) (q (q (w 0x110c2228545006a 0x2bc08840a38b86 0x175c2ce828e916f 0x182c38786671173) (w 0x22ee35486ad0c0e 0xa3a45ec5a308a5 0x10e245fc0df04c2 0x1c2c38448c18852)) (q (w 0x10a406f84549187 0x128445d8452918b 0x116a463c42901be 0x111a464c4a506c2) (w 0x176a465c0cf067e 0x1c242ec48cd8b32 0x15143e548cf8c1e 0x1ffa468c7d30fae)))) (q (q (q (w 0x2032469c5e10bbe 0x235646988770bda 0x132c27748d78b6a 0x236e383861e91b3) (w 0x16d246ec0cd0889 0x23862ef88df8a42 0x1f0c3e4879b0fae 0x233c33648e38faa)) (q (w 0x1a62473c2f311cb 0x13ba474c6a50e16 0x1c0431048cd919a 0x9c409288eb8cae) (w 0x23b6383866e84e3 0x1c14347461f8c3e 0x23be0a3874a8d1f 0x1c24478c70b0d6d))) (q (q (w 0x10ea47ac4b511e7 0x169247bc45111d2 0x175a37cc60f0df2 0x23e6336860f0e12) (w 0x12ca32bc7010cad 0x12d247dc6050d72 0xd9c02948fd8d6e 0x1b6437986aa91ff)) (q (w 0x240e45986529203 0x1352482c8df0fbd 0x1c1c34d49078b3e 0x2002485c6b91213) (w 0x24363cf880b0a2e 0x1144478c8f10d49 0x233e46786b6921f 0x19d4488c6c10d7d))))) (q (q (q (q (w 0xbe448ac4b51227 0x24664768654922f 0x9da47dc8fb0d35 0x1c0434e491b8036) (w 0x49421e86210d3b 0x182c32d8276923b 0x166c2e9491f8d42 0x12da491c4511243)) (q (w 0x249634d86050d72 0xbf219cc3390885 0xd9c22d4927922a 0x24ae16a85d69253) (w 0xbea496c70b0cd9 0x24be384860f0cda 0x186c07149318baa 0x24ce459866c81c7))) (q (q (w 0xbcc338865704f5 0x24de28d85b4926b 0x78a072c61b01c9 0x95418a461b8496) (w 0x24ee32f828c9273 0x1f0a49ec41d0991 0x1baa49fc835019a 0x250e36989418e16)) (q (w 0x25163ea80cd10ad 0x4024a3c93305f5 0x182c3114949819a 0x216406687d68c47) (w 0x1f4c06688549297 0x192c35a8692929b 0xa024a7c1d1072a 0xf644914951818e)))) (q (q (q (w 0x954187492387ae 0x25561b3801692a7 0x171a4abc2c10b8d 0x256e23489598552) (w 0x19360e886030c99 0xa5a4aec8a908a1 0x168426a495f833a 0x258e48a82fa92c3)) (q (w 0xbea4b2c5590bb1 0x1afe35f860b0cea 0x259e1c783b90721 0x19524b4c1f303c5) (w 0x20bc00b496b8e0e 0x15242e5482f8f2a 0x1a84360865a92db 0x25c648f843a92df))) (q (q (w 0x1bcc34f497384c2 0x135421d89758d9a 0x25e60cb829692ef 0x17624bdc92d0e11) (w 0x246417e492f925e 0x25fe492843e92fb 0x2552350c6c10d41 0x51c3fe49558646)) (q (w 0x9540e7498190b6 0x183c38489649307 0x5640e549858d8e 0x14ec2e5498782ae) (w 0x262e25189289313 0x1b1c4c6c70b0da5 0x26462db85d6931f 0x175a4c9c5450b19)))))) (q (q (q (q (q (w 0x263c27949958b3a 0x265e24184c0931f 0x7424ccc5a30875 0x2504384464b8c96) (w 0x266e2ec85811283 0xf9423083c10751 0x9da4cec4c70992 0x1c2432a85d70b3a)) (q (w 0x13ba4cfc60f0c0a 0x132c2ac860f0da6 0x268e45484529343 0x1c2630786a50e12) (w 0x1d0e39b8743002d 0x7324d2c5b10ec9 0xbda4d3c51f04aa 0x25f413d49a99266))) (q (q (w 0xbda4bec1630472 0x181433789ab85aa 0x26b613082750caa 0xacc43485e10ff9) (w 0x26c609e84b2935f 0xa324d9c0750205 0x26a414649b585aa 0x1c1c31d49a985aa)) (q (w 0x1c0433846558caa 0xf0c2a949b78c7a 0x26ee19e84e49373 0x26f6159813f1351) (w 0x1a944dfc49108a1 0x168c13a49c18c1e 0xe5434786e49387 0x2572347c2d70ace)))) (q (q (q (w 0x181c305870f0d5a 0x124414686630cce 0x1c04354460b85aa 0x11444e2c70f12bb) (w 0x16742d1892b138f 0xbea305c4910c16 0x1a1a4e4c13905b2 0x273635d89cb8e02)) (q (w 0x198a4e7c4b506fe 0xa34331c70f0e02 0x1a1c1bf49d18bae 0x274e35d805d0c0e) (w 0x19244eac6ff0bf5 0x7ec2a949d78006 0x78a4ecc4e109ca 0x1c0431e49db858a))) (q (q (w 0x276e15e89da93bb 0xe5400189d50d21 0x277e01281b693ab 0x1a424f0c26104e5) (w 0x166426949e38dfe 0x279e4e0869893cb 0x27a634d87070d09 0x1adc49dc60f1275)) (q (w 0x27b62a684e293d7 0xa324f7c5a10519 0x58c26a49f184c2 0x27d647985d693e7) (w 0x26e2300c6030c01 0x73c27281f70b12 0x13422c4c17309c6 0x1a6c36484370b3e))))) (q (q (q (q (w 0x244425646038c0a 0x1b2636086ac8c0b 0x58c0da49b98cce 0x27e616a89f093ef) (w 0x27ee23980bf0871 0x1a9430789fd8d32 0x12c448982f693ff 0x243e48784b09403)) (q (w 0x280e400832b0ff1 0x1142502c90b0961 0x246417b4a078852 0x115a505c2751413) (w 0x26e41484a0d9372 0x1a2e360868a941f 0x6e41bf86418c82 0x12d2508c2390802))) (q (q (w 0xcac21b4a13880e 0x17f42fd8002942b 0x10a44f384388bf7 0x864109830e8bfb) (w 0x16541de855493cf 0x125c3a44a178b1e 0x34c1494a198922 0x1f0c19587ca9437)) (q (w 0x287e32686e8943b 0x28863f3832b0fbd 0x190a452c8a50c79 0x183433446438c1a) (w 0x78a511c28d0cd3 0x183432e4a258336 0x275e4eb81d08cbb 0xe52324c64903a1)))) (q (q (q (w 0xae40f146918d22 0x1bc637986f0944f 0xcac1bd4a298d7a 0x28b645586849457) (w 0x18ea517c23913ed 0x183437b4a319156 0x6d2306c6770b06 0x181e33886070c7a)) (q (w 0xa0231ec0330501 0x1bcc3444a3383f2 0x28d64f4843a8d13 0x26a251bc59d1255) (w 0x153c2714a398552 0x28f623984b09477 0x17d62fb85f50005 0x10e22fbc4730bf9))) (q (q (w 0xd342fe4a3f88e6 0x18fe379863e8bfb 0x1152520c429137d 0x1adc51e4a43941e) (w 0x12444df86a50c1e 0xa4a522c4290c1f 0x12444874a4785a6 0x23b6476869a9493)) (q (w 0x8342b382cf143d 0x1a9250fc5d30bae 0xd14272492d925a 0x293624484489497) (w 0x12d2527c163036d 0x112a528c45711e2 0x12443d44a53868a 0x11cc09f8a4894ab))))))) (q (q (q (q (q (q (w 0x17de05f85f694af 0x18e252cc6831455 0x197e32f8a5b8e16 0x10e252ec2e1118d) (w 0x28241394a5f816a 0x298609984b09413 0x1152531c0790209 0x289a532c2951372)) (q (w 0x7741644a27857e 0x240c13a4a6783a6 0x29ae192844a94d3 0x175a536c70b0d8d) (w 0x134a537c4a105b2 0x29ce13b8a718b42 0x29d617080df14c9 0x115453bc59f09dd))) (q (q (w 0xc441238a2694f3 0x136c13f4a7b8626 0x171253ec5b50b8a 0x15642e94a7f83ee) (w 0x42c086894e9503 0x2a16380870e9507 0xba60e981d705d1 0x9fa4f4c9e90701)) (q (w 0x23a421c463d8c7a 0x22645134a87914e 0x14544004a278582 0x240422a4a898ff2) (w 0x5f413f4a8b89ea 0x1c1c36a4a8d83ae 0x158c2b2894e951f 0x2a4e2cf84f29523)))) (q (q (q (w 0x1bba458c8b106f9 0x1b5c2be8a958e02 0x2a663758580952f 0x115254bca9709e1) (w 0x10a41a988c111d2 0x414014828291d3 0x168c22c4a9b8192 0x2a7633286ab052a)) (q (w 0x132c27986d90de6 0x143c3fc880106a6 0x167414a4a9f8a36 0x1bcc38786650bb6) (w 0x2a8636b86d90e02 0x13c41a984cb1511 0x20242ac8aa109ea 0xb8406f84a1153e))) (q (q (w 0x2a7e456857c9513 0x168436086db09e5 0x156427746ad8d5a 0x2a9606988e89547) (w 0x2992553c59909dd 0x2a72356c4550d5a 0x299617080df0942 0x2a7624184150991)) (q (w 0x117a550caa109e1 0x1c043654aa9821a 0x210428d88908d97 0x25d64ba84d09557) (w 0x1872556c53b0b89 0x2aa409186b10e16 0x1b5a554c42f021a 0x1bcc36c4a85950a))))) (q (q (q (q (w 0x1a6e547869a8db3 0xdc42148a1d0875 0x103c25284c6951f 0x1b4e52d86d2955f) (w 0x275a52dc0871505 0x42c0848085010e 0x21609781270256 0x2ac643484a10eb1)) (q (w 0x3fa366c6f30d99 0x16d2559c103004e 0x2a543434ab58a06 0x2a5610983128d0f) (w 0xc5255bc4690b8d 0x9440f14ab983ee 0xc4418a82e505ce 0x2af654984549577))) (q (q (w 0x171255fc2e503c5 0x15644274ac18a8a 0x29b43524ac390aa 0xd4c195845509aa) (w 0x8544b44a6d8996 0x2b16066844692d3 0x20a563c3bd0991 0x180400143c98792)) (q (w 0x49403f8a828c03 0x116a564c12f0246 0x87c2c94acb8946 0xe02566c2490626) (w 0xd4c3564acf80ba 0x1fbc06f875495a3 0x2b560bc828295a7 0x10ec21b8119024d)))) (q (q (q (w 0x1c2c38086990c52 0xcac22986a50d52 0x156447346a58852 0x1604343837e8d53) (w 0x13c2343c4050ab2 0x28cc14148e78996 0x1c00280f09467 0x7ec241855095af)) (q (w 0x9fc2e285c714fa 0x2b6e51a837c95b3 0x2b7625082d90d51 0x2b7e0c082cb052d) (w 0x1cbe11c82370e5d 0xbe233bc6790ced 0x84c14b4ae185b2 0xd4c26584f295c7))) (q (q (w 0x2b9e4e2845295cb 0x2a2e2ac83531515 0xa0c223833d02f9 0x1ccc11d889c95d3) (w 0x1c8c11d885495d7 0x1074282839095db 0x2bc654285d895df 0xbe236bc7010dad)) (q (w 0xa244d247018262 0x2bce2408444934b 0x78a57ac48b0989 0xc4a57bc2c30576) (w 0x2a1a57cc2e715c6 0xac2234a878852 0x2bf6065810515f7 0x2bd2316c6790c59)))))) (q (q (q (q (q (w 0xda45774af588d2 0xe544f1867c95df 0x120446e467d866e 0x2bfe29b85c293c7) (w 0x2c063ac80df0fe5 0x1fa2581c2c10501 0x220a582c74f01be 0x692583c8470656)) (q (w 0x14e42b741a582b2 0xdbe191836e8adf 0xd2a1b6c32306d9 0xc841a3434b8642) (w 0xd261908348868f 0x69a0d4c1590351 0x14dc2a841a782b2 0x154e29b85528aa3))) (q (q (w 0x5f22aac5370aa9 0x55c0bd417d82ae 0x5fe0ab817e82f7 0x24da4b4c15712d1) (w 0x14bc2a14b098bd2 0x150629785408a87 0x6520c8c1510321 0x5440c9419582a2)) (q (w 0xcde18c83368327 0xd721afc31b06bd 0xc6419a435d8636 0x159e2988566866b) (w 0x5aa266c5330999 0x37c523416b829e 0x29fe1628a7e948f 0x2a324cec3211339)))) (q (q (q (w 0xe940514a8d83c2 0x248e24f89228147 0x2a4224dc49b1551 0x440474a918a62) (w 0x18be0a7862e811f 0xa2ffc5ff0005 0x185405540038bf2 0x185630b80aa8bf3)) (q (w 0x742055c6190155 0x191c0e846178c8a 0x846327821083a3 0xe5214fc66b053d) (w 0x1a4c1ca46198d1a 0xe5634a83948c8b 0x117a1edc69707b5 0x1acc22f46478d62))) (q (q (w 0x133636284cc88bf 0x1692327c6fb0b49 0x1c2c31345a58dfa 0xf6e38583da8c4f) (w 0x17e2323c70b0c8d 0x1c1c14f45f98e0e 0x117e383845e853f 0x842327c7070c9d)) (q (w 0x1b0431542118de6 0x185636086148c57 0x2aa312c6790c49 0x1c0c33f40ab8cf2) (w 0x185e38186168cd7 0xa30cc7030c31 0x1c140e840038e0a 0x18c637f863083a3))))) (q (q (q (q (w 0x17fa31ac6ff0c69 0x1ad432245ff8d6a 0xe7e1cf80168c8b 0x5a190c321002d) (w 0xc5c00b46798ed6 0xc8e1918016862f 0x5a1ccc399002d 0x1e8c00b43a5874a)) (q (w 0x1a3641080168cff 0x5a349c811002d 0x1fdc00b4695902a 0x1ac641980168d2f) (w 0x5a359c82b002d 0x1f7400b46b59032 0x1b1641280168d83 0x5a379c81d002d))) (q (q (w 0x1c8400b46fb8f82 0x5600a83a8802f 0xea237ec76f0751 0x441d4400b8016) (w 0xea63c686fc8023 0xc5a0a6c14d0cf1 0x55426643178eda 0x19e63ae867e899b)) (q (w 0x1a4a33fc7830d19 0x1ddc34a468d8ee6 0x1a563b486968d27 0x1aca34bc7990d61) (w 0x1dec35a46b18f22 0x1ad63b286c08d67 0x1bca360c7870d89 0x1d8437d46c58efe)))) (q (q (q (w 0x5e38d80168de7 0x1622051c39b0145 0x1404745898a2e 0x1bee0b18a72811f) (w 0x1bf60b1896104e5 0x275a37fc06915dd 0x2a22381c26504c6 0x16ac40187d90312)) (q (w 0xa40be47058b4e 0x1bf2383c2831466 0x20ba37ec96b1156 0x22540058011002a) (w 0x10741a083928e17 0x39c190471b8a22 0x39c417472181d6 0x29c4139476981d6))) (q (q (w 0xb4c06f828e8ed7 0x1e36334828e8edf 0x5cc14147a38e2a 0x15440ff85c68f83) (w 0x107428f83908fbb 0x7a41d9894e8fef 0x204626984d50a5e 0x20563e183530f99)) (q (w 0x115c21883550bf5 0x15643e6481988a6 0x5c4141481d8fa6 0x1f763ee85c29043) (w 0x1f72412c40f0981 0x4aa415c4430786 0x4ac044812714b6 0x98453488be9067)))))))) (q (q (q (q (q (q (q (w 0x229a52dc2d312c3 0x93c55f4a699176 0x29c618a8311048e 0x91c539c2e70625) (w 0x12ca538ca7115ee 0x87404f4aa988d2 0xcc13f4abf842a 0x8540f18a8d951a)) (q (w 0x2c0c18a831114fe 0xcd633d833495df 0x2756216842b13a9 0x1352585c4010701) (w 0x2d42cf828702b6 0x1542586c43f086e 0x22ac5864b0f83f6 0xf1c5874b0d9212))) (q (q (w 0x2c3e2e285c704fe 0x25ac484899904e9 0x6140c589d69333 0x2bbe1608aee8317) (w 0x78a546ca8d0501 0x1d1a127c24f048e 0x6242784b1185c2 0x2642589c4cb0ab2)) (q (w 0xff41ca4b15891a 0x15dc2ec4b1787ea 0x2c660c488e68aef 0x2c6e2c085d10969) (w 0x15f258ec23905f9 0x6d258fc52f0a62 0x1cc2590c151029e 0x2c8e3ca8895049e)))) (q (q (q (w 0x2c6e36186f71635 0x150e32286e10a85 0x123458a88f30961 0x9a414746e188d6) (w 0x2c96235843691e7 0x2622593c48d0961 0x22a421c4b2988d2 0x1ae435b89091186)) (q (w 0x1540dd4b2b8962 0x2c9e2368b26965b 0xf140414b17962e 0x2cbe0c484f2878b) (w 0x2cc617084970bb1 0xce2599c3630715 0x132c5514b35890a 0x2ce62ce828c966f))) (q (q (w 0x175a59dc1870521 0x18b409342dd85ba 0x19a446188b8967b 0x111259fc6c30d6e) (w 0x8242ea4b41816a 0x1b7c2a04b43840e 0xebc30cc619168b 0x18625a3c52f03d2)) (q (w 0x2d260f486198a5e 0x8fe11f86170ca1 0x1502328c2db0519 0x99c3284b4b83d2) (w 0x2d3629984d28ca3 0x56429c821b13b5 0x2d462d084f2969f 0x13ca5a9c2070519))))) (q (q (q (q (w 0x8144734b558086 0x1045aa42098412 0x2d5e01184d496ab 0x13425acc3af1695) (w 0xfc43484b5b8996 0x2d7e160827e96bb 0x2d8629a85310ba5 0xb3c5b1c5b90bad)) (q (w 0x2d9e1db84d096cb 0x170a5b4c4cb16a9 0xf442e94b6b8a76 0x2d325b6c495096a) (w 0xdc1904b4d8a5e 0x2dc62a5817c96df 0x19fa5b9c021036d 0x2dd600580150022))) (q (q (w 0x2dde1608799144d 0x116a5b7c15716dd 0x159a5bcc34d0916 0x14cc26846e78dce) (w 0x16e42ea4b7b8a5e 0x111c1e0848896fb 0x2e0600a832296ff 0x192a374c6e90acd)) (q (w 0x1aca5c1c225045a 0x218c00a800b0022 0x2e1e173830e970b 0x273625a89cd0701) (w 0x2e2617d89b70371 0x232c0638a3315d1 0x2e2e33b82f695d3 0xbda5c6c47310ad)))) (q (q (q (w 0x2d944a748f991f2 0x230c51b828e96cb 0x28de17d866d1166 0x6da5c7c6d30371) (w 0x132c0c484d51462 0x2c641ea84f29463 0x129a5c8c1890996 0xf041a44b93872e)) (q (w 0x31c5cac445088e 0xe842444b97800e 0x2e6e2a585c49733 0x1b725cec1e313b6) (w 0x12343484b9f8cd2 0x99c4e84ba1892a 0x242421d49d18b72 0x2c962158b249747))) (q (q (w 0xbca49dc93b0c71 0x22ac5bd49b7936e 0x244e48984b0974b 0x132c0c48b8f09e5) (w 0x94412481e2974f 0x2ea60ab827e84a3 0x2e061b083671701 0x2eae33688b3051d)) (q (w 0xe425d6ca290965 0xd2c1c74baf80ca 0x259c2134bb192ce 0xac1c449678722) (w 0xb5451b4bb38722 0xb540c48b88946f 0xb6424b892e9713 0x2ede4858438976b)))))) (q (q (q (q (q (w 0x2ab25dcc9110961 0xb644974aad8552 0x18f45b8827e9777 0xf0c1a44b718b8a) (w 0x1b3c3508436977b 0xb440c6828c977f 0x2f0e0c782909783 0x203a5e2c15b0505)) (q (w 0x2f1e18d831906f6 0x2f2628d85eb0b69 0x12ca51ec13f1479 0x34c14b4bcb87fe) (w 0x10242634bcd8302 0x1c40648104979f 0x2f4e2508a8697a3 0x112a5eac5e30b85))) (q (q (w 0x15142e14bd78902 0x344006807a97b3 0x2f6e55980ff0206 0xaec57b825114e5) (w 0x1c4c2ec4bdd9576 0x1a1e1a9868697bf 0x114a5f0c353139d 0x2f8e25886b7115e)) (q (w 0x2f9635586d9166d 0x2f725f3c1a3052d 0x1b40824bdd8bca 0x2b8611e8ae097d3) (w 0x2fae16c849712c9 0x2fb62c08a29096d 0x5f25b8cb71161d 0x4125f7c03709ba)))) (q (q (q (w 0xa1a5f8c0ff008e 0xac01b81050612 0x17d433d833697e7 0x19ee519817c866f) (w 0x16e44a74bf58506 0x17642eb83d50ac2 0x2fde45788c308a2 0x2a1a5fcca931145)) (q (w 0x2fc5434bfb81be 0x2f7a5ffc47317fb 0x2f7e45185590d92 0x300609c84930969) (w 0x115a601c3ef0b25 0x27d42584c0586a6 0x30262af85d2980f 0x1862605c587061d))) (q (q (w 0x248c1ed4c0d83de 0x230c457855f069e 0x248e48084ee87b7 0x25042bd4c0f88ae) (w 0x2fbe5198bee9283 0x3046265832b12ed 0x29e2609c33d0885 0x25a253cc8af131a)) (q (w 0xfbc2c04c1585ca 0x305660a827e982f 0x49a60cc68306fd 0x2a142ea4c1b8236) (w 0x307e4ba843a983b 0x10fa0a4c14914e1 0x132c2694a718656 0x5440a9828c9843))))) (q (q (q (q (w 0x309613082749847 0x1312613c2d5051d 0xd42224c298bda 0x1b642794c2b8886) (w 0x51c6144c2d8cca 0x128445d84589853 0x30c60578316985f 0x30ce24882d51175)) (q (w 0x14744118b2f0f41 0xdec20088290a06 0x1a2418f83190636 0x30ac6184c358db2) (w 0x17da618c463088a 0x177c4184c378636 0x28f62488a3c9873 0x4e440d85df0989))) (q (q (w 0x1abc3168127025a 0x1d0406f84a108b2 0x41c18e831b1062 0x30ee16a846308ca) (w 0x1efa61ec5e112ad 0x206c4188c3d0bee 0x1fd461888131852 0xc6c2d488171876)) (q (w 0x30c623184650fb6 0x284a61dc96f04e9 0x4cc5f14c3d826e 0x20b261fc0df0926) (w 0x4fc4d54c319862 0x1aba620c2b31357 0xc6c6174b3d967a 0x1162617c0df063a)))) (q (q (q (w 0x128418e831b167a 0x540058316967b 0x9d2621c40f062f 0xa8c08a4c45817e) (w 0xc7c18c89f2988f 0x312e0fd817a9893 0x10ea626c0790201 0xc6418e8c4f817e)) (q (w 0xc7c18d8b2e98a3 0x310e20c8c42965f 0xa3a629c33d088d 0x2a8c4114c558596) (w 0x1e363c686ae9547 0x1c4c17d85770969 0x22bc36486770d6e 0x15de52084910d5e))) (q (q (w 0x44a62bc67705f9 0x10442634c599862 0x95428b855098b7 0x1b4262ec30f0b6a) (w 0xe1c03d4c5f8cba 0x40462e84470136 0x178418783110b6a 0x51c188409b878e)) (q (w 0x75c152809b090e 0x178405880af000e 0x51c07f409b878e 0x171404d8114854b) (w 0x292204dc5e10b8e 0x11a409f831d0636 0x3186098874098bb 0x2fc13a88eb0245))))))) (q (q (q (q (q (q (w 0xa043df82610566 0x206c240881318c2 0x2bc083846918ba 0x20a409f857691d7) (w 0x177c2ee88131036 0xc6c47585c7088a 0x16a440b82d5015e 0x9d204dc09b0fea)) (q (w 0x6ea2bbc6f90ca6 0x311c04d48eb8c76 0x20b461887db18b2 0x11141e084468137) (w 0x2dfe5bf84449863 0xbda04dc09b1061 0x4e42584bab9756 0x316611b82fa988f))) (q (q (w 0x16d2621c8271885 0x2a142774c5d8bda 0xc7c18d8559116a 0x318e165831298c3) (w 0x2cf2632c2610c9d 0xf0c2a84b3d85c2 0xdae1b5845a98cf 0x31a6169813905f5)) (q (w 0x13ba635c62b0ccd 0x1fd42ac82d515e2 0xc6c2ee85e11052 0x17744184c6d863e) (w 0x31c62a284e298df 0x27b64f6834709c9 0x31ce26888ad0af5 0x1d0263ac50f0b69)))) (q (q (q (w 0xa8c0884c7781be 0x31ee231811298f3 0x132423283df0951 0x4b459e4465898a) (w 0x37c40d810708ca 0x3463d88170e82 0x26d2232c81b1872 0x31ee36e8b3d8cd2)) (q (w 0x156463084f70b3a 0xb540c4831f0636 0x26c2d4846498c3 0xcf4270409b8fb6) (w 0x31f60c4860a88cb 0x31fe18e831b137d 0x1b242d488170136 0x14843d08b2f0db6))) (q (q (w 0x169c41187db0b6a 0x1b6c36489be9903 0x320e18e831b165e 0x1c7c41482570b29) (w 0xfbc20184010aae 0xc6418d837b09de 0x1a2436c8c35063e 0x320c3d08c7f0d56)) (q (w 0x16a440b8c81101e 0x26c2d388230fb6 0x20c42f087f4986b 0x12442ac85d905aa) (w 0x31bc41489bf138a 0x26c61a831d0636 0x16a440b85a71046 0x19c0e6409b8fb6))))) (q (q (q (q (w 0x26e04d882c938b 0x131261ac369071d 0xa3a63fc1470bce 0x172a635c12718d6) (w 0xcec1c54c81958e 0x446214c83882a 0x3a406180b29887 0x23244c58010990b)) (q (w 0xc5e00883169317 0x310e20788271885 0xdaa18bc827062d 0x209e252836b81da) (w 0x262a38dc0710e35 0x1a407683671906 0x320e05a80fc9317 0xbea643c4a308cd))) (q (q (w 0x10ea644c2d30262 0x129418b4c3b9876 0xee42214c8b8946 0x140c59788228773) (w 0xc6c2d38aa2991b 0x2a8e4c6882d063e 0x1fd2647c261184d 0x29943a04c6198c2)) (q (w 0x324e18d81891923 0x325611e84050b01 0x5140a3871f0fea 0x122c63b8458992f) (w 0x237c4078c97098e 0x16a440b8c930f42 0x13bc36d86d90d92 0xc7c18e831b0ab2)))) (q (q (q (w 0x2a8c375882d0fb6 0x2a8c2d388229547 0x324440b4aa3905a 0x2cbc0c486d90b52) (w 0x208c2da851d0f42 0xc6c5518829156a 0x154a551c82d0fb6 0x30e4551455383fe)) (q (w 0x250c2bf4aa3905a 0x1c7c11d8559165e 0xc5c62184111052 0x1f6c2e184670a76) (w 0x20b42ef83ef0136 0x2cbc02e8b8e8137 0x20a4407871f0476 0xc5c62184090822))) (q (q (w 0x208c0c4809b08f6 0x20b43ed88310b4e 0xb84617409b9546 0x26c64588170e82) (w 0x2684341409b8fb6 0x1b6c3458bc6862f 0xc6c1b884ef0e3f 0x169c4118559063e)) (q (w 0x1d0446f880e8e83 0x26c3d08aa307de 0x14742da49a1905a 0x1e844d08829171f) (w 0x20b461c882d0136 0xfbc3a0882c8137 0x10644148415101e 0x318204dcaa30136)))))) (q (q (q (q (q (w 0x31243df8b710582 0x2cbc41886d51156 0x14543d08823103e 0x1d063ed85210a12) (w 0x1d042b885a70a4d 0x1c7c59749a18356 0x1f6c4d084fd1046 0x206c3a0880f0802)) (q (w 0xc5c5e3471f8136 0x1d0440784010636 0x145c40f809b1036 0x1c7c3d0850b1046) (w 0x8e42c043178b6a 0xc5c2f088308e3f 0x169c63688228e83 0x15c43a085f10922))) (q (q (w 0x1f6c18b809b1036 0xc5c2d48816862f 0x1d0647a85d8862f 0x24da40fc0790e0d) (w 0xc5c41489a18bba 0x124445148319062 0x1b6c36485a9102e 0x140c3d08823191a)) (q (w 0xc742f585b50a3a 0x20a404d881b0fb6 0x203e418880f062e 0xc6c2d4860b102d) (w 0x203c3fa809b1036 0x1f6c28188230312 0xc5c414851d0f42 0xc5c63788288137)))) (q (q (q (w 0x163a04dc09b0b6a 0x20b218bc59707c2 0x6ac294409b8136 0x1f6e09f82f68c17) (w 0x116c03483df0715 0xac08247f581da 0x208e0d081ca901f 0x2e4a414c13f1415)) (q (w 0x312c27048318736 0x10741c94aa389ca 0x2e4e0cf81ca965f 0x40a5e3c0c518a5) (w 0x30e60758c2f80d2 0x310e04d85ab1059 0x2daa624c1451905 0x110a5b5c4d108d2))) (q (q (w 0x3341414c4b8902 0xac01a810098c3 0x31be0668b0298db 0xa0a63bc23705e5) (w 0x40a641c1730186 0x207c0804c8b80f2 0x2ecc1e1834a903f 0x22f41484bb38712)) (q (w 0x2c00a8692991b 0x1a4a648c8530022 0x9fa649c0c30192 0x90430d4c9782e6) (w 0x66c12281cc8c37 0xd4220834a9933 0x27ec0998a048883 0x6b41be4a0588e6))))) (q (q (q (q (w 0xe5264dcae506a6 0x253a1dbc3b708ba 0x5ea22ec2db05be 0x11ec6434c9d806e) (w 0x102420a8010990f 0xcc01381c6882b 0x1c0e3818274993f 0x12d2650c0c5088d)) (q (w 0x28ca651c403026e 0x11fc19c4ca58192 0x38459d816a8673 0x192c32485ff0c62) (w 0x26d432f8b20994f 0x2c82654c78f0472 0xd4c11c84f30da6 0x13f428787850f1e))) (q (q (w 0x229a655c15502a2 0x22fc06f86670d92 0x32be2f08796995b 0x26d4658c5ab0ec5) (w 0x32ce0a981510cd2 0x1c6420080750ee1 0x32cc3618a13096a 0x124408080ff025a)) (q (w 0x1c64039875a9967 0x32ca65ac23d0472 0x16a43bc8767016a 0x32bc3cb85dd0f1e) (w 0x1df42ef87969967 0xb4c4a34cb39966 0x22946004947948e 0x1c643ad84070366)))) (q (q (q (w 0x39c0a6806d00de 0x53c0a889470ec6 0x1cd409c804700aa 0x1de40778762829b) (w 0x125c09c814d146e 0x177c2ee877d0f1e 0x53606987350f2e 0x32d43c785dd0f2d)) (q (w 0x5366578767029a 0x22cc33682b305ed 0x4b40a882d30526 0x1cd40a681051962) (w 0x536657876701a6 0x1d8a452cbb90cb5 0x5442d582811472 0x177c3be813902a6))) (q (q (w 0x1d7c39a8caf0ece 0x2d46598797029a 0x251e2148a6c829b 0xd4c572890108ad) (w 0x22bc35b8a3c9473 0x2b52523c491114e 0x125c51c4a6d8192 0x5441a984f295ab)) (q (w 0x33c4104bb982aa 0x32be19584d49803 0x2c82659c155029e 0x3244104cb58476) (w 0x5c401381ca9043 0x108c0a280a4996f 0x32ee2d587929973 0x1e4a490c92108a5))))))))) (q (q (q (q (q (q (q (q (w 0x146c3c74cbd8b52 0x13c45dc85590ee2 0x1dd265fc15502a2 0x278c3c087711966) (w 0x1d9a660c50f0a36 0x330456c82c1136a 0x1b7436a86691156 0x16d42d38785197e)) (q (w 0x1e240a981510bbe 0x32ec3b18cbd0ef2 0x2b6606f87348f13 0x17123c4c7890f25) (w 0x28e265ec4830aa2 0x5442d387850922 0x283e50784529473 0xdfc3ba80551291))) (q (q (w 0x34c36d868b1456 0x28e457283530802 0x1dc43c087850f1e 0x148428b850b0a3a) (w 0x1de43c4877d02a2 0x4aa4a4c5b50b52 0x1c6406f84930132 0xb2c09681430e6a)) (q (w 0x1d8c160830f062a 0x88c3c4877d1976 0x1e145dc87708133 0x8e43c785030a36) (w 0x6dc59080990ece 0x199c31f86d90c56 0x1d6c0a781510cca 0xa4204cc5b51292)))) (q (q (q (w 0x54404c873595b2 0x26665d876302a6 0x2643bcc5a90ef1 0x17843c940998f26) (w 0x1e4c2ee878e8efb 0x199436c84f10ab2 0x5540a98151136a 0x1e4a3bec77d0ece)) (q (w 0x1d8c3be87850b4e 0x1d9a04cc0991976 0x5442f085dd1952 0x2bc4278477d82a6) (w 0x25261e183468f13 0x325a04cc0990f2d 0x1540804a398572 0x2bc632e827295b3))) (q (q (w 0xc3a4c4c2a91311 0x12442564ca98552 0x1b3c3508c4e9983 0x2643af8cb30656) (w 0x308c2e78a06989f 0x1b6c334864f0d92 0xd4c5dc86dd0daa 0x313c3c084fd0f0a)) (q (w 0x10a43c9815502a6 0xb2c1118ca88b9f 0x19746118b2104e6 0x53c0a986690c86) (w 0x32fa627c0990ebe 0x1d6c3c28c4f0dba 0x173c3b885210a12 0xd4c2fb45cf8f26))))) (q (q (q (q (w 0x1e4c2e785b4989f 0x9da2e7ccbb0ec6 0x27e4330896b017e 0x1d9c0a7815302a2) (w 0x173e04c875f0b9e 0x32c2654ccab0ee1 0x9da2e7c7930b9e 0x1d7c0a78153029a)) (q (w 0x27e4658414d8132 0x5440a686531166 0x17843b380990ebe 0x5363cb87930b9e) (w 0x173e3cb85e10b69 0x19844b582b304e5 0x5442d58763136a 0x2643af814f02a6))) (q (q (w 0x29aa2e7c5cf0ece 0x14546544a6b816a 0xc942234ca98b9e 0x22ac13b84d5016a) (w 0x2b9436e86d50cba 0x142c3b887810f0a 0x54c0a885210a2e 0x2643af8155029e)) (q (w 0x32ae0a687750b9e 0x54c0a886690e69 0x1cd2658c5ab0ec6 0x2d413b86531166) (w 0x1b4426a8325088e 0x53c0a981511962 0x1d8c0a6877502aa 0x26604c875f0b56)))) (q (q (q (w 0x1c640a6c1430625 0x2c8465a82cb0446 0x1b7433486431846 0x1e143b887671772) (w 0x13f428a8ca90f1e 0x1df404c87810a1e 0x16ac3b18cab0eb6 0x132204cc7970b9e)) (q (w 0x16dc327414f87be 0x26604c879282a3 0x2db41e6859b137d 0x5560fb855082a7) (w 0x1de22e7c96f0871 0x17ac5c740998132 0x1cd6159827a8e33 0x4123adc1430629))) (q (q (w 0xf842b7475f80de 0xd1a3b1c58f0b2e 0x10642cb4767806e 0x120c64047718a92) (w 0x51421184c68eeb 0x1df6111858e8ef3 0x88c3c0c2a90629 0x1e3e5428a808f0b)) (q (w 0x133204cc0990f25 0xf04220431f863e 0x13362bc8b588883 0xee23c9c0cd1925) (w 0x17745ec43b98776 0x2c862838c988f2f 0x28a1dbc52f076d 0x4c57440a388fa)))))) (q (q (q (q (q (w 0x15e62bc8b4695d3 0x2ed22a1c52f0a85 0xd45f94b478272 0x5262f3814896b3) (w 0xf6a5c7c3971731 0x2ec21edc3f3093e 0x20ba5ccc38f006a 0xe525dac7b700d6)) (q (w 0x27ca5dcc46b08e2 0x2d544eb49f38996 0x9cc10382990152 0x27c414881b504ee) (w 0x98433486430cba 0x9ca14cc0990312 0x197414c81b503ce 0x79e0c482610c86))) (q (q (w 0x824106893b0369 0x17fa104cb190312 0xa440118b550152 0x22ac459827709aa) (w 0x98431d863912d6 0x58c26582890136 0x79a14cc0990312 0x26c130865d1236)) (q (w 0x15d45a541e78512 0x1b4426a84d30766 0xa640db81b503ce 0x62432586170dbe) (w 0x58c13082090996 0x82604c8b190a62 0xa662dd84330b49 0xcd2219c3b30c31)))) (q (q (q (w 0xa642d285f50856 0x7a410484330b76 0x134c1ba83b30aea 0x26c0f386d109aa) (w 0x2c642988b910512 0x13cc0db803b036a 0x79e04c84cb0312 0x10da14cc16904ed)) (q (w 0x10a4195833593d2 0xcde04c83368867 0xaa421c896f04f5 0x16962e185c508d2) (w 0x14743cf87050e7d 0x16ee2d488d70ffa 0x135230bc69b15c9 0x1a2436687059936))) (q (q (w 0x285434c869f131a 0x1ff246bc4cb0852 0x16ea48dc8d70b52 0x1fec501891b08e6) (w 0x140c401851d0f3e 0x146c3fc850f1002 0x246e1e185ca8b77 0x3345628bef18c1)) (q (w 0x16ee28e85bb1277 0x25be45988af1919 0x138427183c10ecd 0x16d23b3c5450f2e) (w 0x13522ddc5dd0b76 0x13c23cbc27718be 0x13741a449d793de 0x2b1461889e9806e))))) (q (q (q (q (w 0xd4c27749ef819a 0x2dd25a5c4cb1407 0x140684b7590fa 0xd4c22a4b91801a) (w 0xca429e84d097df 0x9a41484bf38b3e 0x3245f44c2381b2 0x3a406180fe97d3)) (q (w 0x33433d8c6098bf 0x32060a381048cf7 0x2932646c49110cd 0x3341cc83a50642) (w 0x23c422b4a4d82ae 0x128417089a291e3 0x320c5cb4c9381be 0x326e06682809933))) (q (q (w 0x7340e388df13dd 0x41444f83070612 0xb0406681bf0386 0x271452641bf9936) (w 0x4124f7c2c11802 0x2e5a0e0c3070382 0x5cc0e689ef00f2 0x259a4f7c0cd0382)) (q (w 0x2dfc50b83a106de 0x2e5c074821b0336 0x16d444a882f03c6 0x4040a18309009a) (w 0x7044f781bd020a 0x3340ab8173037e 0x326c15c82c1057e 0x6f606682831802)))) (q (q (q (w 0x6fe099813d0e2d 0x13120e0c1ef0a81 0x166c604414f829e 0x86e47a8a8083df) (w 0x1506026805108b5 0x11e023804908b5 0x134c1d9853f129d 0xa4a1d9c09909aa)) (q (w 0x174a47ac2e101be 0xd724b3c5b70932 0x1044005435d8d02 0x153c2e146818836) (w 0xeb425849ef8fba 0x26450f43ad896a 0x21604c8084942f 0x2b2250fc0991505))) (q (q (w 0x2645484a4d8132 0x62e04c818a9507 0x17d2408c0991021 0x26400145f58132) (w 0x275604c89d48007 0x17ea300c0990c01 0x2642ff45fb8132 0x192e04c864a8bff)) (q (w 0x1932419c0991065 0x264324464d8132 0x74604c81d08c93 0x2d9240cc0991031) (w 0x2644a74a918132 0x2b2604c8b82929f 0x2fda11fc099047d 0x26422e4b658132))))))) (q (q (q (q (q (q (w 0x1c0e04c870288bb 0x21e204cc099194d 0x1fa25c1c50b0a2e 0x177442a4b978b4e) (w 0x34c2294bf790b2 0x265409c8a0a9813 0x64a653c2d9092e 0x1802654c5ff0c6e)) (q (w 0x2dc0938129007a 0xf441ca80bb0232 0x14c425884b5075a 0x19d4488866d0c4e) (w 0x17fc31b8190807b 0x114a08cc0a916aa 0x11a4222412981ba 0x244462884b11026))) (q (q (w 0x19bc33a803d1212 0x2c5465380b505ee 0x125c16c85d90272 0x21740b187a8807b) (w 0x148403c81ce87a3 0x314603981c68c6f 0x226a653c181038d 0x146428988450802)) (q (w 0xf45c587149957 0x1e2201ec13905b2 0x18425c5c4cb0ab2 0x18d40c84cb18bea) (w 0x127c2ec41918c92 0x32d6200899a9967 0x1b1265dc4010b01 0x21c400a800b0022)))) (q (q (q (w 0x32fe30083948d8b 0xcc40548043079a 0x114445384ad0046 0x25744888439086e) (w 0x1c3438787131212 0x2b221e6c4910852 0xb3617b82fd059a 0x330e1f8834f06f5)) (q (w 0x246a662c5450b2d 0x58c13b491b8782 0x73401481c8998f 0x332e0a384c89993) (w 0x38a512c1591449 0x77416340e38006 0x24cc4504ccd83a6 0x3112499c2d3051e))) (q (q (w 0xc9c65f4c458566 0xac01a8104999f 0x32c2254cd1868e 0x33c2244cd3867e) (w 0x335629b85c4819f 0xc1617f83051132 0x41266bc0df0d59 0x6e266cc103015a)) (q (w 0x11a4474465f8cbe 0x33762d587ec99b7 0x32fa66fc18913e1 0x1192670c0d901c2) (w 0x17ac63a44658a6e 0x178444c4ce3912a 0x170a673c89519cb 0x1192674c899090e))))) (q (q (q (q (w 0x14542da44658a2a 0x33b62d08a0299d7 0x1a6432e898d04ea 0x10a405f84390d46) (w 0x120467588531082 0x170c2348cd50552 0x181437a4cef8a6e 0x2102678ccbb0802)) (q (w 0x121c2488cf108ca 0xe9c1d1839d0d8a 0x170c2ac8cef08d2 0x16a45c244658a6e) (w 0x335416087d108ca 0xe8c1ce82231132 0x339c6718891074e 0x822232c87d112a))) (q (q (w 0x337c13982db03e2 0x2634459896b04c2 0x18ec45584d30c72 0x3352104c4cb02c6) (w 0xcac46b4ce38bc2 0xe9c1ce8ce899cf 0x2ddc1884ce98a6e 0x16d449d8ce9028e)) (q (w 0xc160ef830519ca 0x77c44c8b7719a9 0xc16182889496ef 0x3202465c8cb0cf5) (w 0x16ac44a4ce98196 0x33d610481b499e7 0x58c67987ed0312 0x119411183050fa2)))) (q (q (q (w 0x32c08243058f66 0x21042488cf088cb 0xe7424088df0d8a 0x170c23483a70746) (w 0xe8e2d488630a6e 0x14840818aa51081 0x121c05f8c5d038a 0xc1c1d3839d10a6)) (q (w 0x1f4429b85c308d2 0x16a44318ce316ee 0xc1444c88950bc2 0x22442ac82230746) (w 0x226444a85e104aa 0xd4c1bd4305860a 0xe8e32a81ba873b 0x229a1aec60106b9))) (q (q (w 0x169c44a43a781a6 0xc161828887090f 0x19562718c9d09c1 0x3fa552c0d908a5) (w 0x3140804b77818a 0x4e451b4c9d81d2 0x1a4251bc49101be 0x338e2fd846f08ee)) (q (w 0xa32678c1ad1369 0xbd2679c8c3132a 0x12046154cf78566 0x33ee16c875299f3) (w 0x180267ec04f06dd 0x7c42694cff81ae 0x22a445141eb83d6 0x19b4680c8af1186)))))) (q (q (q (q (q (w 0x246648c82f49a07 0x21c42ac8b470ea5 0x88c2ee85df1122 0xc142438887100e) (w 0x341644c88950b6a 0x33d2164c2c904fd 0xe4267ac18902c6 0x5841394d0780ea)) (q (w 0x342e19589f29a13 0x2fe2072c00301c9 0x32c40304bf986a6 0xd6c0708abc80c3) (w 0x2d465a8828c957b 0x19a40a28a1b0205 0x2e9c57280550dba 0x16ac3f6818905aa))) (q (q (w 0x9643d988070446 0x2aac1a9850f10fa 0xc140ec825b0ae2 0x121c4438d0503be) (w 0x286e63e8cdc84b3 0x2aac1a9825910e2 0x77c0ec825b0ae2 0x121c44387b31a0a)) (q (w 0x218a0ecc305100e 0x7660ec81df8b52 0x120442984291429 0x177c57f846904b3) (w 0x1bac65d88711132 0x280c36a898d1212 0x132c29088410446 0x22442ac851710fa)))) (q (q (q (w 0x221c68281d90a3a 0x76644a81df090e 0x96e457898d17f1 0x1f42182cce50b69) (w 0xbdc15482b31936 0x176438a813f0cee 0x201c2d587ed05aa 0x169c4438559060a)) (q (w 0x218c24885dd1122 0x16d42ef88710b52 0x2bfe4888a3c890f 0x32c62ec8bf98e26) (w 0x214c2d587ed05aa 0x221c2ac8305100e 0x12442ee88910b4e 0x177c43885a910c6))) (q (q (w 0x280a182c4870b6a 0x86c35b8599131a 0x12442ac8401096a 0xc161828898890f) (w 0x2cdc20086050db5 0x1474420889106a6 0x3396248830511be 0x263412d8b131555)) (q (w 0x58c0c482730ca6 0xc142488ce50f66 0x1a844604ce584c2 0x214c05f82750cb6) (w 0x11a467288710902 0x170c15485a7110e 0x9842d488630a6e 0xb043e885ab0fda))))) (q (q (q (q (w 0x1812429c5e119aa 0x21c436d84910802 0x15641a98cef09ea 0x1ecc44888410312) (w 0xc1428b850f0a2a 0x181629b85c308d2 0x218c302885310f9 0x221c2d585a90fda)) (q (w 0x335416087d10b4e 0xd4c59b46058bc2 0x1816302889890a7 0x21c2460c4011981) (w 0x242448888c104b2 0x11a45a586d50db6 0x14dc2e181df0ab2 0x145c43e850b110e))) (q (q (w 0x147444885211082 0x280a0efc899060a 0x28b41bd42599286 0x33ec2ec494389a2) (w 0x28b625a86b71186 0x156451684970ea5 0x1814403813f0802 0x22440ef85df10e2)) (q (w 0x221c29088410a3a 0x226418287b30a16 0x181450d880683bf 0x2aac431835303be) (w 0xc144488503110e 0x8dc5d38cdc8ea7 0x21c4211872d00ba 0x201c43183530ea6)))) (q (q (q (w 0x221c55581df0c0a 0xc14287887d0a06 0x14dc44885390b26 0x22620ecc5a903b2) (w 0x76644881d90bba 0x253a29bc91305f9 0x1cb629f85398a7a 0x1e8a3a9c98d1625)) (q (w 0x271c54047b3917a 0x224615482f490e3 0x1b7444c8b0f0cee 0xb5467a8b130fa2) (w 0x16cc2d588870fda 0x8e42b883050b4e 0x77c302880703b2 0x1b5c50147d190fa))) (q (q (w 0x2a04438870f0b3e 0x40a438c3530ab2 0x224466a487d80c6 0x13d436e88990cee) (w 0x218c16a818906a6 0x16cc2d585a90fda 0x145444388410ab2 0x8e418287d109fa)) (q (w 0x77c302880703b2 0x77e0b1827283b3 0x10ea025c04b06d9 0x62c27943058656) (w 0x57c11681ba89fb 0x59419984d48c0b 0xf3c2af85808fa3 0x19240c385fa8fdb)))))))) (q (q (q (q (q (q (q (w 0x18ce0e88632830f 0xf3e1e783d306f5 0x192a0c9c6330325 0x22d21e9c2d7059e) (w 0x76444a4633954e 0x201e2cc84f083b3 0x12d2420c5591502 0x62412d4863962e)) (q (w 0x37c45e876e910f 0x3842fd48918926 0x22660c78abc912b 0x12b2489c0cb0201) (w 0xcac58649c78802 0x241e19589069437 0x192a516c14118b1 0x2af63228aab82be))) (q (q (w 0x180208ec11d05e9 0x2d9c21b4b1781c2 0x8140ca4b678662 0xcda0cac1b70376) (w 0x160a102c01f06ea 0x230c5b04375847a 0xac40b3827a9983 0x33762f1893c99ab)) (q (w 0x165a672c0690d2d 0xcda677c5450a22 0x8141a9818913be 0xcb41a78cbe840b) (w 0xb042f3831493bf 0xd640c2894e99f7 0xa6e14d86f89a0b 0x2b7e4208adf12c9)))) (q (q (q (w 0x2dca686c0bd19c5 0x840dd4b738036 0x51438b4d0f8036 0x344e19383949a23) (w 0x33ea113c2270c91 0x34c1524d15828e 0x574158827a9a2f 0xb762dc82dc9a33)) (q (w 0x175c1ea85b70729 0xb6c5b14d1b8bb2 0x9840ae862e96c7 0x8bc1134d1d82c6) (w 0x10ec1d88336844f 0x344c21b422f8872 0xa3414e86f8866f 0xc9c1aa89de853b))) (q (q (w 0x9b613686f893bf 0x344e0ae82b704f5 0x13d230ac0d90c29 0x17460c48cdf0ba2) (w 0x347e1aa805706f9 0x1d42690c18909e9 0x3ac34b47518942 0x3496250873a9a47)) (q (w 0x23ca686c0b91a19 0x7c0db48f381b2 0x349e6118601004a 0x78a694c54f02f5) (w 0x76404741e383b2 0x26760ec899c811f 0x27622c4c1d90b11 0x7644b449d983b2))))) (q (q (q (q (w 0x2aee0ec8aba92d3 0x276a57bc1d915ed 0x76453d49db83b2 0x2e0ec800a94f7) (w 0x93a577c1d915dd 0x764008424f83b2 0x560ec80148023 0x9425cec1d91739)) (q (w 0x7645ee425183b2 0x2e060ec8b8097bb 0x5224c5c1d91315 0x76460a414983b2) (w 0x186e0ec861a982b 0x1a0220ac1d90829 0x764512468183b2 0x6bc328822683b3))) (q (q (w 0x18662185fb00c2 0xa6a0d7c2670539 0x2a4071422784ce 0x8e42c1429b9886) (w 0x19465d48aee853b 0x5435a4a258582 0x128439e4aef8016 0x2aae2ff8aaa9a57)) (q (w 0x2c00a80110d81 0x2ae08480aa9a5b 0x2cba697c9091429 0x13a2698c0790a3e) (w 0x151e289816f0a8e 0x34ce00580150cf1 0x186c2e38a391979 0xb0467d893914fe)))) (q (q (q (w 0xc44172861a9273 0x186c5394cbd862a 0x29ce65e82bb15ee 0x192a67dc50109c9) (w 0x1fda69ac2ab0562 0xd5422a47f780f2 0x34de0ab828288ab 0x115269cc4cb09a9)) (q (w 0x1cc082445581c2 0x257e075895e9a77 0x109a691cd230fe5 0x34f61c7838b0a3e) (w 0x9ca055c2650155 0x34ca69fc2b102ce 0x445774d338022 0x350617281e295df))) (q (q (w 0x2bda6a1c333197d 0x24e265eccbd15f2 0x180419b49398bce 0x186c0e743379a1a) (w 0x35160b98a390a32 0xcda6a3c4a10e95 0x350219bc0bd0172 0x2ea449c42e785ce)) (q (w 0x66403381c69753 0x5fa6a4c61b1a83 0x352e0e381cd0a26 0x1752667c32d199d) (w 0x166445a4d4d8ac2 0x8540e34a039406 0x180468d4d4f93b6 0x354e18f81509aa3)))))) (q (q (q (q (q (w 0x22ac48484cb16cd 0x355e5a182f49aab 0x11426acc5610af9 0x354a6adc3531162) (w 0xcb41958ccf0c02 0x2fbc4808ae49aa7 0x12842d587569abb 0x23644808bee9abf)) (q (w 0x35861b887cd102a 0x1da26b1ca290b01 0x2b646ad48219042 0x222c62688450656) (w 0x220421488210b5e 0x16ac05a8d5f0f82 0x357e2d587d495b3 0x4cc3ab4ad995b2))) (q (q (w 0x359e581889e9acb 0x30826b4c2d90ead 0x2f146084d6b9156 0x1f044408c4d108a) (w 0x10a441085af1116 0x28f42398bb6978b 0x353a6b6c429176f 0x26142694d4f84fa)) (q (w 0x171c29d85e31136 0x2c3a4c2c4cb0b92 0x26141928d31097a 0x30444bb88451916) (w 0x9fc440815b0996 0x128444f8d4f192e 0x257c0ce82cb0eae 0x16bc417888b00ce)))) (q (q (q (w 0x10a441080c90186 0x20866b688750f2a 0x11dc19880811239 0x2b644108bc4923b) (w 0x257e667843a9043 0x20ba410c5ab1041 0x359c05680eb0192 0xb9c4bc49859016)) (q (w 0x20ba15fc2bf144e 0x78c0ce82a7015e 0x5b41738979052e 0x261415f863d04fe) (w 0x16ac3ca880b1ace 0x1c4c42040af9042 0xafe35586c90db2 0x2a3a410c90912bd))) (q (q (w 0x2cda4afc7cb0c2e 0x2bc6af49858d36 0x289e2398a86815f 0x8545da80ad052d) (w 0x146465b81c90396 0x65c0b987c10356 0x22044228c9713b6 0x28ea056c795113e)) (q (w 0x30fc3ab416f82de 0x2a3e21184c89477 0xab424c85610a71 0x229c64a8583056a) (w 0x22bc1ed86f105f2 0x1a8c34c869f0cee 0x4ec2148a15080a 0x164a29cc2d5047a))))) (q (q (q (q (w 0x10044924ad98ada 0x19c4174925942a 0x1ae46aa8d1a976b 0x1b8424883cd1492) (w 0x11cc21482d5147a 0x2d9c68d4bc5827e 0x166430089091156 0x29242eb80bd0d72)) (q (w 0x28f43708491079a 0x11cc21482d51ada 0x3640708b67827e 0x30cc4534a47948e) (w 0xb4c4634cb78922 0x8d41ec8a1e9a9f 0xbe409581270bb2 0x1b2433b862d0e26))) (q (q (w 0x4c425088a70d5e 0x14f430186a687b3 0x12841ec88a70662 0x1fc46a7875687b3) (w 0x24e60a389388c07 0x353e405879510ea 0x357e096847317c5 0x2a1c6b3c0b50501)) (q (w 0x202c23982c10922 0x1d5a6a7c89f1a9e 0x180c6a78d6f81be 0xcda6a7c0af0fe2) (w 0xd3c60c43378932 0x178c5ec4d7187b6 0x2a9e2ac8aa69ae7 0x325a6bac4a10ead)))) (q (q (q (w 0x72c0e7821313b6 0x5cc03c8519192f 0x35e62f485b49aef 0x324c3ac4d7b8a3a) (w 0x10ec34c88af1186 0x34326bec429016a 0x285421d84551966 0x1b6448486c90e22)) (q (w 0x156459b86d50db6 0xa0a659c2d506a6 0x35f62678b071afa 0x251c6bfc5a71119) (w 0x35f40ad88471602 0x35f66a780af0fe6 0x360603780670d2d 0x360428b85890b69))) (q (q (w 0x353c6be88831906 0x360e1a583929afb 0x84c5cc80510351 0x148431b81cb0506) (w 0x360a31bc5a700f2 0x360e5d8839707ba 0x25dc25f83250725 0x22346b684cb10ee)) (q (w 0xc2c05a880d1106 0x13c0e6881f0206 0x2ec46c1836f00a2 0x162431b815b02e2) (w 0x148403c85a70b6a 0x10a422684351afa 0x121a2c4cd4f015e 0x1f643f78d7d827e))))))) (q (q (q (q (q (q (w 0x36163ef87e90fca 0x1ffc439832b1965 0x32ce214883910da 0x200c239813f1249) (w 0x2cdc60649259112 0x2c9426a84d11986 0x22ac6aa86890db2 0x228c35386ab1212)) (q (w 0xcac49284cb06a6 0x2592492c4910852 0x4fc16a86e1079a 0x1fe4421883d08e6) (w 0x36146598491124a 0x261421d43cd8136 0x1fa451087ef06a6 0x1302492c4290fbe))) (q (q (w 0xe5c1cd83bd0952 0x1d524c2c7dd0b86 0x1d3c3a28353166e 0x263446189251926) (w 0x11a421c8699115e 0x177c6bd85a7130a 0x16d2592c429089a 0xf34606c51d0bba)) (q (w 0x2c942d3827f0582 0x1bda1e6c283016a 0x4ec64a82f90cee 0x350411182430e52) (w 0x276c5c182d50ab2 0x16d443f88010552 0x177c6bd8939161e 0x208c43c4cb38f06)))) (q (q (q (w 0x4fc40048239706 0xd4c13f82c11492 0x32cc43584731046 0x30c064867f00ce) (w 0xf3441d87e70506 0x6c67143cd8852 0x281c1be8a15079e 0x1b3c457868b0d42)) (q (w 0x135406c80e10d8e 0x132c1a98c11128e 0x13521e7c32b0852 0x30fc3a2468b977e) (w 0x2efe4858a149047 0x2302659c473147a 0x338e50a890b9216 0x1b1c4c6811915c9))) (q (q (w 0x30444a384d5017a 0x26c21487e90996 0x14e439541198656 0x40408280d3028a) (w 0x261444481c308d2 0x11342ef8d7b0b6a 0x14e4659886c8a73 0x10a408c83cf1006)) (q (w 0x56c057809b0356 0x80c1608d4f0b4e 0x55c2c4828113b6 0x34c1ec87448233) (w 0x210c0e184690202 0x177c6bd85b5130a 0x18021ecc44d1072 0x243c05e80b906b6))))) (q (q (q (q (w 0x11cc09f8d6d178a 0x1fe416a83d90922 0x80c08c87df107a 0xa0415482c113b6) (w 0x55c04d84290b4e 0x2bc6a78589079a 0x222423988c08233 0x11cc41143d990da)) (q (w 0x30fc3a745399072 0x30443f4886d08e6 0x1f7a411c5a70852 0x2d459288230a72) (w 0xf340ad84290232 0x4660578d4f0b12 0x29e439486eb1929 0x40408280d3028a))) (q (q (w 0x16d443f81c30ab2 0x14e61a985df1af6 0x14e4394ca5710d5 0x10a414082c11002) (w 0x14e62d3887906a6 0x208e2ef8d7b161d 0x21ac2398c3f0e99 0x1f9c29c827d1046)) (q (w 0x10a41e681191076 0x4662c48d4f015e 0x325a1e6c5bd09c5 0x27b229cc173130e) (w 0x145c0b9853900de 0x16246a784350232 0x1bac60b83928233 0x15644bb898d064a)))) (q (q (q (w 0x21b443984cb166e 0x17742ef8429148a 0x16f4307886a8b7b 0x40c11180b5025a) (w 0x14402781cd103e 0x2ec46c1834d06de 0x18dc2ef815b02e2 0x1e42d385390b6a)) (q (w 0x10d42c481190a42 0x353c0578429089a 0x162611e8adc8233 0x2d2a2dec66918a9) (w 0x7942be460f9202 0x138c01a89489047 0x5cc480c28309ca 0xd6c0c786ac9293))) (q (q (w 0x29165cf88e693db 0x4fc5b380e117c5 0x124421484730172 0xfd41ac8a5094af) (w 0xcec2a94b25891e 0x6342784b6789c6 0x22c45f7455d8aba 0x2f163e187cd102a)) (q (w 0x10da60bc1190fad 0x1a6c21b497592ea 0x1f2c50e8b3708d2 0x303428b87d3130a) (w 0x1f34214844d0b6a 0x23842ef85a7102a 0x72c28e87d28d37 0x56c0c080550ae6)))))) (q (q (q (q (q (w 0x35745e2837b09a2 0x287426589471ac2 0x1f0c3ea84290f96 0x305a470c8150f9a) (w 0x1a6e08c87d50d36 0x22ac34485a711c1 0x1f5445386a70d56 0x46434d87c90922)) (q (w 0x28546618bb891c3 0x1aac30089090d12 0x228c6ad801d0d4e 0xeca4a3c429079e) (w 0x37c39d4a158b32 0x4643dd88e1178b 0x2e6408048e1815e 0x2904453834d01a6))) (q (q (w 0xb544b2870f12ba 0x17843e987bd0922 0x169c2da8c0d0f9a 0x10d4470852100f2) (w 0x305c05787bb0faa 0x238608c869b0f92 0x1ef416a8bf912c9 0x30343e685e10fa6)) (q (w 0x145c24885a70b6a 0x2bc3dd87d511c2 0x46434d87c9182e 0x4665b58436815f) (w 0x10ea34dc4f91115 0x29743ab48e1803e 0x11541aa88b09483 0x1b6438988cc9163)))) (q (q (q (w 0x158c22886ab0d92 0x1fba5b5c359093e 0x2fe62d587e51af6 0x267260bc5171291) (w 0x34c43fb8147083a 0x325e56b8c6c98ab 0x19a436c8ced051d 0x32ce5f786af0d56)) (q (w 0x355a661c16912e5 0x33540b4870305ae 0x1c34351865d04f6 0x1c0e21d89990cde) (w 0x1fca4ccc22b1ab1 0x231c3ac4ced8b56 0xdba463cced05aa 0x353e1c7839307ba))) (q (q (w 0x1a626aac55709f1 0x9b621d897704da 0x24ca463c8c7113d 0x1fcc13087591602) (w 0x35664b58c449aaf 0x98416a828f0cc2 0x16ac1598d569ab7 0x353a6abc89f015e)) (q (w 0x3ac0ba83411726 0xd0603c85190ed2 0x228a623c493188d 0x2fc6b6460f8c1e) (w 0x17f62fe8b989ac3 0x6a26c2cd61015d 0x73c0e58d878426 0x362e2808b929b13))))) (q (q (q (q (w 0x36361f782230b01 0x15641a98a791831 0x36462af894e9b1f 0x231e46388d5113d) (w 0x248a4ffc9ff114d 0x21c41a988a30b32 0x364e2ac84911247 0x10a42488a050eb1)) (q (w 0x2b7a463c8c7015e 0x1aac36486d90e26 0x27ec20188fa9b2b 0x23ee09681430e62) (w 0x31564228c5510e9 0x2e4a6cbc21d0625 0x26e43b74b9382b6 0xacc61d476f918a))) (q (q (w 0x355e6ab880c9373 0x40c05a805515b5 0xe9a6ccc147054a 0x30a415288af0916) (w 0x134423480b50d8e 0x132c2148975183e 0x14742858888874f 0x366e6bd886a9853)) (q (w 0x20ea6cec15b04f1 0x145c2da4d9f91be 0x2fba6cfcd9f1b43 0x366436d80d30d92) (w 0x220c583835310a6 0x22742858517111a 0x211c2148d7b18ba 0x169c627888c960f)))) (q (q (q (w 0x2c1c43b88df108e 0x355c46380af11be 0xd6465f48c7913e 0x2fc0574b0786b6) (w 0x133c2d785229aaf 0x368e46388750bc6 0x2a164298a8512c9 0x17646aac34d1aa9)) (q (w 0x1a6445788c308a2 0x222c0cf80bf0876 0x1d5c25082d9150a 0x178c405889b1b46) (w 0x2bc21488750bce 0x2a16422832b118e 0x368e3ab84931409 0x2bc5428da58852))) (q (q (w 0x369e5028756950b 0x98419584291371 0x28d651a8b0a9373 0x2a146d4ca410fe1) (w 0xd4c6ca8450950b 0x36ae2d7888a9b2b 0x222a6cac89b1b2a 0x1b246c5871312ca)) (q (w 0x1da4453806f02ea 0x128416c8d9501a6 0x178c405889b0eae 0x21d26c5c4290bce) (w 0x362e4228d8b1b4a 0x1a24317801d06f9 0x1a7c15882ab0cd2 0x25cc21d8c3b0d46)))))))))) (q (q (q (q (q (w 0x16dc438401d84c2 0x36400e8ccf0932 0x15645b58cb301c2 0x25ce16a842906a6) (w 0x36a26d2cd6110e9 0x2bc46388811b16 0x2e4c1d94a85950a 0x16dc2af85610a1a)) (q (w 0xb742ec888b0b32 0x22ac389896514de 0x128441686a70d92 0xacc2c44b9385b2) (w 0x4b40a2888b0e62 0x229c0698c8b0b5e 0x2bc3ab84a11726 0x180c2c4c89b00f2))) (q (q (w 0x231c2f385e31016 0x2e4e6d188748c07 0x180e05784290c06 0xd046c5cd5b0fe1) (w 0x23da1a0c44d01a6 0x128447bc34d064a 0x12fc3ab83910726 0x202c1a080bf1916)) (q (w 0x146403c84290bce 0x8bc012843a8683 0x8be4b5890904ee 0x180c44083411725) (w 0x2a1446380af0852 0x12fe23589de8683 0x1c32301c3311a85 0xccc661415182a2)))) (q (q (q (w 0x1e363c688a6950b 0x202c2f3849110e9 0x167413687029727 0x9b613286030b42) (w 0xe54324853d1331 0x197414c86010bf6 0x30ec35182b10556 0x356437686030876)) (q (w 0x168413c426d84da 0x120c385429992ee 0xf84385460388f6 0x1c0e6b787f087c3) (w 0xd6e0c7835b1485 0x21142c4cd310b11 0x10ec3f883250656 0x1a9c3348909191e))) (q (q (w 0x2bc21488a70d5e 0x266643a8d751aae 0x11a41958c551309 0x242405f8a870876) (w 0x266440588a70d4e 0x231c0578429089a 0x21d46ba84cf0682 0x11441a98daa9333)) (q (w 0x10ec34c88af18ab 0x3542661c4290656 0x230c14c845102d2 0x1a8c34c865d115e) (w 0x20b405784290876 0xa6419285888533 0x35c39882b3123a 0x4b40a282d901ba))))) (q (q (q (w 0x330c4228c8b0eae 0xa6606980af0852 0x230c3008d1b140d 0x194c1988333115e) (w 0x3641598c451876 0x1fc413082d501c2 0x20b405784290532 0x355c4cc88751aea)) (q (w 0x51c65e87028533 0x266406982991016 0xd043ca88c710ea 0x35d45ff80ae8533) (w 0x239c44545898532 0x16540c0819f0aae 0x226c12a89a70a3e 0x12bc03c83ef080e))) (q (w 0x23ec4c686b9108a 0x11cc39886991212 0x32f4096814313f6 0x35bc3ca84290fe2) (w 0x16240698d851016 0x231c0578d750532 0x2998682 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(14,79327752194349377004516106192074576607163804987572230),(30,436884902009806879),(35,122060220211335),(37,1035941177416278159),(48,51509734950363467347167499435592695812),(66,47522051017481406482645614443572109316),(71,539804728798110070748749037703),(76,28317776298909169624835092882556359134184931999748),(77,1491011),(81,9445872508950864896200),(85,130869245478019520685834259),(86,9150409318808890933320),(87,761166616981053492),(103,990909029164687493),(113,19949268407121976427069444),(114,25994340227052891329839108),(140,7221379695507295692267161215713348),(142,11806208975237974073365),(148,12617996332616565121031),(164,9335065917328345809041),(166,1153027620231053457),(167,1153045214430617760),(168,1724932539460239410),(169,945892588104166460805685567520),(170,1080994217999302833),(181,10773348923201055662084),(183,1139538264442904745),(189,810742502202318980),(190,1026915284316102788),(191,1026919682631049348),(195,17613609726801645310645872814238875652),(197,2150190453584585897409895756611588),(200,262460819745340580137078677510),(201,262474118076930293647676858374),(202,732949363068065805943653335046),(210,1035927981531660455),(211,1035923583082487942),(212,1035927981531652230),(215,124833028297934009629335590),(222,1008923427472842921),(223,9664471073),(224,1639371844329504805),(232,1769972931565568044),(236,1040433780048076967),(239,11363649245956354228265),(241,102266259734690),(243,59488956659663841706005026728650768388),(245,1603336999258267693),(247,1720437186371412047),(258,3300650502334818356729546271938602494918279174),(260,10957829906074121445417),(264,128452426897000134244352014),(269,36876406926330942429200416),(275,15237452002731642806327),(279,567607605098280528745254893184366885879814),(287,277330607695589446404865884176),(295,869296994543485073),(296,1085473625552068770),(300,13614192578988086059081),(301,15237474527328594370598),(310,10323037390634055758059607120224242288054914662406),(312,227799103071384261606997393420),(332,9150346227177858195541),(333,1992383480595245744132),(334,13577312604387119996969),(335,126035017979635242799349786),(338,123708011364500),(351,1544796801508032550),(356,9298023806544798646436),(358,1000352269719158943043713048608),(366,210013029621791),(371,869299743725289634),(372,12886466733),(386,12544240880419607224340),(395,9445818463007429746864),(399,224307217989731),(400,887298196832829572),(401,896305396087570564),(410,27808430166968156451012616),(411,462801633210464800051949072153440669573126),(412,123709353992393),(416,9482743439510144213077),(419,954875284611965060),(420,1026932878649892996),(421,1026937276964839556),(429,31133049957870936080433159),(430,252563344724350999821138575364),(431,12027736550504854511622),(437,122060220784775),(438,1035941177416278150),(439,1035945575865442438),(442,13577312604387119996945),(458,15053020595190753755202),(460,923326993851793540),(462,12101528030949210136644),(463,932334193106534532),(465,1391638675888308232),(466,986377388634980484),(467,5050877122661600113738641914372164),(468,119860593524899),(470,1585320401457225760),(473,484580867991042345405566264820243863289892),(475,15053034108739421585474),(476,14295900365),(482,108313439215748),(484,130303671771268),(486,9482765992151152566436),(487,2150190464163756914859354909761572),(488,8412679160296561352741),(489,1819512527936544812),(492,871582331692595727583322742857),(493,1860048774350102601),(496,1117024113858846924),(522,1013429776953188487),(537,30528771538038851413549064),(544,125359158239381),(554,12617964804669790674951),(558,262470492037476332793527459884),(559,126035018123768025208995866),(562,117108726890629),(579,4169428084752130842656),(589,302085178237183191116620750868),(607,17614238568164834107939210088591933458),(614,200118431785009),(638,487301963791058876397327476192998517260292),(667,29319919527907518755242016),(668,9335097462316812542088),(672,122060220457095),(673,32946918338680239438708780),(675,1085493417432424617),(680,1080994217999302828),(681,1135039063399170237),(682,1135037413527748780),(686,13208377720165357772847),(691,13503521126143398363182),(695,131407076245678),(699,36875853429412795251048468),(700,4021795576570601553969),(722,633901773379451379886420426772),(733,9335174030108285902912),(734,1950163645703274518),(743,1391662868097286164),(744,886458763679809570224178896937),(762,1751936540138848260),(763,436896998315573301),(764,126033542186047456325828627),(765,1787965337157812228),(766,315819923800879297103840978877958595452948),(767,1823994134176776196),(768,1842008532686258180),(769,1139547060267884750),(770,10920927390935567114248),(771,1445681871416770596),(772,31133308234815862091358230),(773,9150634525732254580777),(774,1445717610041311280),(775,33249260523596731722121289),(778,1062178850868946647605405974547),(779,12581143384562709635110),(780,33853944744784538091667500),(781,869296994543542434),(783,2629917),(785,3514653),(786,3547421),(787,3383583),(789,3514655),(790,3547423),(791,3456759802112509794809503356636015011421011972),(792,3252517),(793,115465624150921100168577086),(794,3252519),(795,616563056158162221608379687076),(798,12617949317),(799,3481897),(800,2695465),(801,3547433),(802,14942340130748496445506),(803,124826092304153396034289690),(804,1783483730447679532),(805,1819512527466643500),(806,1842030525603495980),(807,1878068121400131634),(808,633901773084789921749530902688),(810,8707908163810620702888),(811,3449141),(814,3547445),(815,1400645875143065608),(817,3137847),(820,3547447),(821,3187015),(827,3547457),(828,756685010740740136),(829,1026937825176912004),(830,2150183033198643116711202311913476),(831,1026900988382969956),(832,1013429776952729733),(835,34155954825245761330094088),(836,3481929),(837,30528992921485734199197732),(838,900800198816596040),(839,18611443550928946813736404135912677439),(840,14610298737421724516418),(841,954843394345042004),(842,864771401797632064),(843,138548264091780),(845,9150657044827889516646),(846,3449173),(848,3514709),(850,2048756128993477216217928395120662),(852,279805582186631672750512930848),(854,255041945254946268964603609110),(856,1080944183911415920),(857,963850593599782998),(858,819735405523927094),(863,1589806406750830624),(864,1035908187637710950),(866,1008926177124515936),(868,3514711),(869,3449189),(870,3481957),(873,2941225),(875,3449191),(876,3481959),(880,436899197338763296),(883,14610325770565971460142),(884,15053047628335000698926),(888,3481969),(889,810728206269186100),(892,1860053722890649650),(893,107605761626495690282967060),(894,15385039458423552778281),(895,1085494518890438791),(896,11806208975238779502623),(898,59490174161313684644864531690544463913),(899,1026920232118288521),(900,1860038328989499414),(901,136354073264332),(908,136905372475561),(909,1085493419378811013),(911,13577312605486631624745),(912,887309742778802308),(916,564568361449772499232023429185),(918,2292182188181463838263381710028846),(919,1080943079768596521),(922,1387144422915080212),(928,4058720597062372016160),(929,80273342496798),(936,7181426775),(937,15237519568273609777193),(941,1153027620096835729),(943,92919471177861),(945,77380144848956866029813934),(947,76473745654669071571648712),(948,136351724003460),(949,107605761626495690752827428),(951,26297272838398426908868639),(952,77380587593332632860598448),(954,9445872500153832145056),(956,1153054010859307153),(958,9445818464107210014769),(960,1153027619291398205),(962,1153027618216845361),(964,4058747620860099018790),(966,28412966877252667945926678),(967,1616859344019447902),(969,99515802632276),(971,30528992813381748808515604),(977,1724912745834758166),(985,115767265224433358701256726),(992,125906229469332),(1000,13134536697925339521029),(1005,1441205211435089980),(1006,9445872508401713119436),(1014,1657386791655301168),(1018,7933032307332180639879),(1019,1085491218744918185),(1027,1612356293946564646),(1031,108312633966725),(1032,59152694578462176571797440854736879652),(1034,8486403092793753395252),(1036,983027757818548728225922727940),(1038,1080990366486618164),(1039,1026931228106997908),(1040,567608602120696846113410996416178353750022),(1041,13577312605488510509093),(1042,9445818456959444811983),(1043,123709488226439),(1044,29318849481640505531318292),(1045,77380587588831782213746901),(1047,136349240836228),(1048,15034212557),(1049,389300641935232441916208542080817074192401),(1056,14094924823110016024614),(1065,13208377720165559361609),(1073,1010265461698437987236542169120),(1080,4501514517374181236809),(1086,87970997739655),(1091,124825391327875845084078121),(1096,103374594995273491332653087),(1098,119989097627488584571437060),(1100,13209409044479287418887),(1104,1441187618913443871),(1105,12618036868861838114889),(1106,1391665617480417312),(1107,1540282755446382614),(1108,210013029818430),(1109,3416421),(1110,3023205),(1111,3383639),(1112,26297162171446432800768007),(1113,3383607),(1114,1720442135448969278),(1115,12483518613),(1116,14094708639879789994006),(1117,1544786353395785750),(1118,1540282755446104086),(1119,11437373172956055117855),(1120,12987016787981905879113),(1121,3383679),(1122,12617964806318856790047),(1123,1135000021944164437),(1124,1013428127551529110),(1125,1026937826519195816),(1126,115465624137406452391788606),(1127,194071185047614),(1128,1067452075250319412),(1129,1157564209166024768),(1130,141303955062848),(1131,255046176864326375480163336233),(1132,1612349146651205702),(1133,3416349),(1134,14765695157),(1135,140754200109225),(1136,12544168821172140580869),(1137,810700714317086760),(1138,176478999003198),(1140,31133234447846165530722324),(1141,1873523836016951304),(1142,2793793),(1143,106113677393950),(1144,1589822351347335190),(1145,1396163717401862163),(1146,1396163716931960863),(1147,60151327966379042438529044),(1148,4501428928088392564768),(1149,41209982773031909401830207721055002677),(1150,1855536379099480096),(1151,64987179143083960426365063),(1152,8560320691077555593380),(1153,2548021),(1154,9445854462113405796406),(1155,13134536690778379984932),(1156,3416405),(1157,12581188418360295743561),(1158,1049444273005002792),(1159,29319919527919614859722784),(1160,3514721),(1161,117108055801989),(1162,1445708813008764960),(1163,240188780329896536974230421536),(1164,1391648023146627120),(1165,1153060606586691772),(1167,1535756613347213332),(1168,14094852763866106617878),(1169,34156213151731934791614537),(1170,39881505392317426991495610716043788308),(1171,29319919473864323226796064),(1172,999917328266346631),(1173,1720442134173589559),(1174,2810177),(1175,4058707070319363227680),(1176,4501500985682430394400),(1177,2398346975799809400854),(1178,160950945671151468505186172948),(1179,140754200436937),(1180,9335065917328211648674),(1181,128107400306856),(1182,9445818456959310438560),(1183,900801844728102964),(1184,1724940787072729168),(1185,32644723813294625893433412),(1186,136349441753140),(1187,9683596973185151192461162452858590204446229282822),(1188,8560320691077555593385),(1189,138548465008692),(1190,1080945831702069300),(1191,262470492037476332793191841836),(1192,117110606307475),(1193,9445818439365111021737),(1194,7933005284632488460420),(1195,1153060607593291957),(1196,140754468700221),(1197,140754467659837),(1198,3449175),(1199,4624835079179773564950567679475732),(1200,26296424243129542303277076),(1201,29319919473864323361013792),(1202,1720437186975481918),(1203,210014103625815),(1204,105015844151461),(1205,3416373),(1206,9445872508950931939516),(1207,15237433991081509568534),(1208,25692699239112873404039188),(1209,1260136400556393587523692786761980898278023188),(1210,32644723813301223768604740),(1211,30528992889958886600376340),(1212,855784546259771542),(1213,3137857),(1214,279804976653788186213557207060),(1215,29319845709414273399390228),(1216,963858837386477632),(1217,8892375584755768656008),(1218,77380587588826834210095318),(1219,127554691555464),(1220,1153060607592603709),(1221,1031448024156020871),(1222,3383655),(1223,1607841698397339686),(1224,210013029883966),(1225,77380587593335931865440464),(1226,210013029646387),(1227,9445872500154973159629),(1229,4169459608299785142320),(1230,9445746390018014355616),(1231,126045754128802428943106068),(1232,139104932995273),(1233,14094852755069543628822),(1234,14429905059),(1236,2398346975799809458208),(1237,1441205211435073591),(1238,2398346975800010735636),(1239,9482747967847440818229),(1240,12986944728738600452113),(1241,110511657238673),(1242,1396151622304153638),(1243,10957658747848140128288),(1244,250090185208498724755414097940),(1245,1044961021927170212),(1246,3578961114515559039014),(1247,1540284404713799750),(1248,1860039978257104966),(1249,1387154318989631508),(1250,1044931881915957383),(1251,12987016787982040137801),(1252,1441205211434975263),(1253,3449161),(1254,29319919473868721810046984),(1255,29319919473868721944264712),(1256,423372453793161254),(1257,13023761644146005450769),(1258,262468981064678267941168398340),(1259,108210298332287599078989862),(1260,9298240004618901356740),(1261,1139514621721690274),(1262,3449129),(1263,2150158273491421285300415744196626),(1264,1387141674270367780),(1265,139103322153141),(1266,1603349094557589540),(1267,1153027620096827559),(1268,1049450876786745509),(1269,1589804757013643302),(1270,31133049957874784706674695),(1271,9445872508401176117421),(1272,1396149973036736550),(1273,13134545706772720951337),(1274,194071990353982),(1275,10920927384338698674214),(1276,1396151622304178214),(1277,1531277205324841013),(1278,1855536378495516725),(1279,29319919505400517211103254),(1280,29319919527907518889558048),(1281,945894393044345652582124429374),(1282,3579091735399373381663),(1283,1540282755446382662),(1284,19647332235247982129479712),(1285,19647332235247982129446932),(1286,1400671166997774358),(1287,28412966863738020437475350),(1288,279803768023161519357078847496),(1289,12987016787982039646225),(1290,484582529668026324083056306060420844994596),(1291,7748182559818357853107012967604268),(1292,14362091615),(1293,126037453485803870320500809),(1294,8412616116498780954676),(1295,262466865186185465618499887131),(1296,8412616117598292582454),(1297,1950092727203282982),(1298,77380587534764394274947232),(1299,3579091736499086082068),(1300,3023201),(1301,12101519022650443767878),(1302,11806353092076256960529),(1303,89464680070542517336350758),(1304,31133566403654604560826376),(1305,12148121748),(1306,279803768465937424721494835208),(1307,3579060199205053530143),(1308,1031430430090764457),(1309,9150021960307166560311),(1310,1585320400987529281),(1311,1531277205324840980),(1312,136345281011767),(1313,26297162157928486757777430),(1314,1400679964164792358),(1315,262473817284506097866183811127),(1316,3579082729299630407712),(1317,1044961021926867077),(1318,386578382959305069783817540949021254909969),(1319,10920927384338228887560),(1320,29319919505397767626555414),(1321,1031445275242299525),(1322,963862685744357416),(1323,2150185511194673953719777780752405),(1324,15200572027033648439366),(1325,26296534923593984560586772),(1326,47834460512287),(1327,1531305793096949842),(1328,1585320401457348639),(1329,110512261300372),(1330,15643230826159879274527),(1331,138551351550127),(1332,3468379745758382317590),(1333,120960573808661),(1334,15369412741),(1335,1720442133703827487),(1336,12544240884268099248148),(1337,77380587377132908953485472),(1338,26297162157928486757777439),(1339,1612349146651058246),(1340,15237506057473788264470),(1341,77378373754332164943773841),(1342,9445872513349582291125),(1343,1153060604975915181),(1344,1720442135448969310),(1345,33551491928950896100589612),(1346,30528513261087326856183813),(1347,3468402264857574031380),(1348,5050896929399812685400708760256543),(1349,34155954825250710810312726),(1350,1026924081684324520),(1351,9445818456959310102673),(1352,63472786966907651102848931733105393708),(1353,1612345297018077222),(1354,9445602264932722991264),(1355,34156213174254881468710950),(1356,1855545176266244144),(1357,12148015237),(1358,9445872500153832251552),(1359,1607847196761096240),(1360,272377942098623948079652716566),(1361,8560320682280120287364),(1362,12617996332616565317651),(1363,1612356294147891270),(1364,12987503176741796053024),(1365,17614319630945720442027993338986151940),(1366,140754467790909),(1367,9445818456958974943392),(1368,16913186911),(1369,10738647173),(1370,140754200436967),(1371,140754468438109),(1372,9445800424966467199136),(1373,77380144655277889642840224),(1374,17614319690372888063741565640026431525),(1375,7047444454062500708488),(1376,1153060609002873020),(1377,1080990368634101844),(1378,14295793845),(1379,9445800442560800989344),(1380,14905446628855839596585),(1381,1013430327111630998),(1382,77380144848943669407244448),(1383,12101424440460393652241),(1384,255041945254959779763485720598),(1385,1080963973643952151),(1386,255046177048793809617839972374),(1387,117659959222405),(1388,77380144848943670346776751),(1389,25692699261640218597556232),(1390,279805581928377254618262143007),(1391,115465624466195064988426334),(1392,96718234826097955610812433),(1393,855784546394038422),(1394,13208332683068834390054),(1395,1724930340168548374),(1396,959377233696587923),(1397,1135039057156775977),(1398,8855391997672062066729),(1399,981897982156128310),(1400,1950091627557437476),(1401,139103322153108),(1402,1153045210403168349),(1403,1139516821281816738),(1404,9445602261084432236694),(1405,117107921592453),(1406,14295498885),(1407,1932097572295057473),(1408,138550679625751),(1409,139101174407316),(1410,1035927976699158551),(1411,2150190460839210870385628521054212),(1412,136905372737737),(1413,12101573072442572177416),(1414,126037453485803870320500804),(1415,9445872508401712857269),(1416,116553870204983),(1417,13208377720165559099433),(1418,210013231210558),(1419,123615875086332472095555588),(1420,13208364209366676987945),(1421,130568157919433757775233056),(1422,11806425149670160670752),(1423,202317723689008),(1424,1085494515534733448),(1425,1116998822943662096),(1426,34155954870289456265691158),(1427,193520556793888),(1428,1153060605445120093),(1429,29319919527918514005606420),(1430,1333140809469730852),(1431,8892375602350102446216),(1432,1720435537305067551),(1433,7674777890300112208007),(1434,139102516781257),(1435,1612350795918647366),(1436,1396183508611162150),(1437,11437229051169969717255),(1438,1950094376470724646),(1439,1589822349669490710),(1440,14765694997),(1441,210014908588079),(1442,1747458235386396716),(1443,495449289687171103),(1444,33853944744784538091667505),(1445,13208364209366677250121),(1446,195720251220004),(1447,1139542110049312935),(1448,108210298300744259745538086),(1449,11437229051170506792998),(1450,1612345298024325127),(1451,13134536697922051022853),(1452,1157533419083047045),(1453,1603340847884836932),(1454,980480551227314684194674253890),(1455,139101174407332),(1456,25636462686),(1457,210013029621815),(1458,562165247648998981496703378317034425663532),(1459,623994323909329221329681359012),(1460,1612345298225651719),(1461,463918595878543422),(1462,14094897806459651350560),(1463,108312969494662),(1464,9445872501801958678696),(1465,1333088032240345093),(1466,1026940575633997924),(1467,117108727005331),(1468,118207567093831),(1469,195720251220036),(1470,210014103388219),(1471,1135030266031153300),(1472,65894390187793823386845316),(1473,1121524411662123108),(1474,981902380337037398),(1475,9445602263833748308143),(1476,31132238179530654026563592),(1477,4169428086951623770150),(1478,136353669718109),(1479,138553499295951),(1480,116560313360519),(1481,9482766000938252165184),(1482,1026937826451816580),(1483,136901412306998),(1484,70126110207819738898407560),(1485,1153060609002537133),(1486,77380587593307341140115618),(1487,2941239),(1488,14610298741271156064322),(1489,1878047779361161236),(1490,229255355867204),(1491,31133566412661804285370376),(1492,76472859994756558921998496),(1493,19647332235249081641074710),(1494,13614134027244725207072),(1495,8560226109437932347527),(1496,70126110207819738898301060),(1497,71637415128354257066598598),(1498,1116985626119446660),(1499,3579060210201981886484),(1500,123314344747336099095494722),(1501,4058707070318423572511),(1502,1067478469435760772),(1503,13023856230184547663945),(1504,11437445232199360462895),(1505,11437445226701466550279),(1506,810695765373911063),(1507,125908377215123),(1508,136905372541121),(1509,106389051217826614702506001),(1510,104465885880343),(1511,9445746397715132653728),(1512,110513066606725),(1513,3394592769461463466004),(1514,1139543212715417820),(1515,1139534415078654100),(1516,1153060609002873052),(1517,64080447947945132722143376),(1518,9335137974922383736992),(1519,34155954856778657585242174),(1520,255044968012293734397047472136),(1521,29319919527919614859411478),(1522,1544796801508089926),(1523,855784546259615879),(1524,99516540919941),(1525,14093821435703349223455),(1526,34156213124709237045723168),(1527,12618036865013211799574),(1528,10738630791),(1529,13134590742770001485897),(1530,1026920232118288516),(1531,1157562007659872340),(1532,1121489223464779830),(1533,28413151353713248679747604),(1534,3468402264857574285334),(1536,117110136447109),(1537,9445818464107209556049),(1538,12618036868861838041110),(1539,4501442454832206561312),(1540,1540314091997552722),(1541,77380144853461012930085052),(1542,139104932995241),(1543,33249260510085932839911446),(1544,31133566480230643780583444),(1545,125908847075529),(1546,7121303503347090104497),(1547,9187509989583680348329),(1548,1855527031841275912),(1549,708130115659372115452030607382),(1550,197370525368382),(1551,32644723813297375276466196),(1552,1603340847884836900),(1553,1396163716931960851),(1554,1387141674270367764),(1555,1396151622304153622),(1556,1121524411662205030),(1557,14765695109),(1558,1400676115538296870),(1559,110511657238663),(1560,14295867540),(1561,12654903331561725681686),(1562,8560329692229227577479),(1563,436896998315548725),(1564,110513200824455),(1565,25692699239116721896177684),(1566,12987016787982039638033),(1567,3579082729299630284831),(1568,1441205211435032629),(1569,67),(1570,1387155418836803634),(1571,12986944727638753157151),(1572,1013392389262344213),(1573,139103322153156),(1574,110512261218452),(1575,3800466176182483230773),(1576,792726454291169425),(1577,125908377215124),(1578,103372307986321769069428809),(1579,1950094376806252576),(1580,11806208975237504303121),(1581,9445746397715132317841),(1582,136904768757953),(1583,118209648001171),(1584,14295670948),(1585,1153027619291398207),(1586,15385134050509878386741),(1587,1080994217999245484),(1588,11806353092075787255839),(1589,232751467765222564116929134614),(1590,13221675141),(1591,139102516682933),(1592,1139543212447015076),(1593,34156213174253781957345348),(1594,140754200436965),(1595,96716463925156081215733777),(1596,12684845202),(1597,1616828004045307942),(1598,31133418915278655752429609),(1599,1139534415682830529),(1600,123708011348104),(1601,125906229469331),(1602,118209647952019),(1603,1139534415481462938),(1604,1441187618577842207),(1605,110512261300374),(1606,136353803935839),(1607,1396151622304178198),(1608,981901280825409620),(1609,1720563079982800927),(1610,13577312605486161862673),(1611,117660966109317),(1612,959376683940782227),(1613,14295728309),(1614,118211795378312),(1615,792726454291046533),(1616,14295793811),(1617,12986944728737324982289),(1618,12148121733),(1619,792726454156722215),(1620,252559716987521837668862312452),(1621,9150634525178538500177),(1622,28412966877252667945951263),(1623,13134536697925339783204),(1624,33249039131138801390854206),(1625,272377941692741541310297989142),(1626,34156213124710336087703600),(1627,3579060210200840953878),(1628,8892344050210917433480),(1629,13577312605487772540976),(1631,262470492037476332790507159556),(1632,27716837470),(1634,77380587593332633129058480),(1635,11363649242107862130708),(1636,1044931881915957381),(1637,1153045214430625985),(1638,105565801316527),(1639,2150158272886700121074969509773318),(1640,954875284611965088),(1641,120960574890117),(1642,11363649248705133256724),(1643,255041945254946268964603609119),(1644,10738622600),(1645,66796951954847347794690068),(1646,9335137992517053128864),(1647,11437445230550093045801),(1648,2150158273491163044391432973639684),(1649,279804977834523940813695238217),(1650,1135017616814973060),(1651,31133566511758590756855849),(1652,1013427027099844741),(1653,140754200338633),(1654,16913473590),(1655,77380587593330982452273328),(1656,93694149344588813329276937),(1657,15238406772449782194214),(1658,3800484172986658979881),(1659,1441187619047645232),(1660,139103322153093),(1661,1040457421158686884),(1662,1035945575865442455),(1663,123615875086319277955923972),(1664,15237474527328594370622),(1665,11843273617766036873278),(1666,144296839210555928168030771995941166981159),(1667,1044949476249747601),(1668,11363464594523139940357),(1669,107598198429891477224464425),(1670,32039965697034236815646726),(1671,1333091880732368901),(1672,123705862897680),(1673,1387137825308483604),(1674,1139534413736353968),(1675,123708011347991),(1676,11363487112520941248532),(1678,421967748591690496340153399992239440052228),(1679,12101455965657785245703),(1680,13208364209364596613161),(1681,1134990129024237622),(1682,98962422554676),(1683,67963069564367755959508250516208795654),(1684,76473302878739515617616004),(1685,100061934182454),(1686,1035947774888738918),(1687,15385039471619370270793),(1688,1085491218744901801),(1689,981897982156013608),(1690,14905446628856040955950),(1691,12148039828),(1692,1603338098971279396),(1693,92919471177873),(1694,4543769844176793034921651578470536),(1695,11363649248705133297709),(1696,792729753027379335),(1698,69218419633349396719222920),(1699,123151745540183),(1700,58337533773424132162338951),(1701,596741507091464576815783280772),(1702,1720442135448633391),(1703,70126184003803232857030790),(1705,4649849670566590557038436692010579754137829382),(1706,1044962118283944007),(1707,761166616981053461),(1708,1878047778220187698),(1709,382841706145816598),(1710,31133566489237843035340822),(1711,48662843331225323368497174),(1712,436896998315532341),(1713,1589832798251384880),(1714,16643792929),(1715,12617949205),(1716,16643530815),(1717,1878060425154437156),(1718,436896998315532308),(1719,136345280765975),(1720,4169356017811707207688),(1721,1139543212245655772),(1722,16643776599),(1723,9335083936124767641762),(1724,136905372795105),(1725,136905372737705),(1726,4169428084752130842689),(1727,16913473638),(1728,138549807693961),(1729,70126110207823037634510980),(1730,6235476931806482833473),(1731,1035927981732978822),(1732,70126183859670450447646854),(1733,9150404762425725722646),(1734,1657439573716639854),(1735,34155954825249611298553864),(1736,2292187139941215088357867306467372),(1737,4169428084752130916425),(1738,614090801786909416705135099977),(1739,9445602257236141539471),(1740,557131353883623602728353710148),(1741,9187564041573220778080),(1742,11363937476332505939988),(1743,1153058405146722376),(1744,140754200338601),(1746,9150593914710929186869),(1747,9150021961406543970357),(1749,16644497510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695528,get4 s2695528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36ac2c4c2d912c9 0x2a1c2348bd91136 0x229c3648713017e 0x1aa2381c7570fe2) (w 0x222c39882b3047a 0x322c2d7812d028a 0x1aa644d8d95108a 0x222c22883531089)) (q (w 0xf9c2b488af0fee 0x103c21c858d0d32 0x11ec241870b017e 0x144c2a28d7308d2) (w 0x1d5c21482d90d52 0x21d43f8870301a6 0x98416a878c8d53 0x22046ba86a91ade))) (q (q (w 0x231c1a080af0532 0x2fc2e78c448d53 0x48460d45cf88d2 0x156458388cc8e07) (w 0x56c0128cfb1116 0x2f6444d870304f2 0x10ec1d8846f064a 0x10a405f80ab150e)) (q (w 0x98414c8881105a 0x197431682e1015e 0x1b6435389090d5e 0x229c36487130d56) (w 0xd0453987f101be 0x202c3ca81470eae 0x231c43a86a91aea 0x1c0e2348bfc804b)))) (q (q (q (w 0x29cc3f880df004a 0x202c6ba81470eae 0x231c05788750d52 0x3614012c3410f2a) (w 0x226c12a8cc48d53 0x12bc1f78cab080e 0x1cc448484930d72 0x50c4fd84730eae)) (q (w 0x1e542148a73025a 0x1d5c2498bfa91cf 0x239c3f880bf08e6 0x220401286a91016) (w 0xd0446380af0532 0xa662a685c2804b 0x9542a582e7061d 0x231c2ef8d468683))) (q (q (w 0x16ac01246a9804a 0xd3c2db8cce91cf 0x322c503892b1072 0x194c09688af1186) (w 0xacc6228c3b1416 0x34c07080d91aae 0x1f9413082d514d2 0x235440d86a911ce)) (q (w 0x942ef80af0852 0x239e24886a9918e 0x1f620a0c1411425 0x289c354491d8b56) (w 0x502473cd5711ce 0x506203823d1ac6 0x2474354cd850d51 0x266646380250bc2))))) (q (q (q (q (w 0x1cfa4d3c6eb0af5 0x178447380df0d52 0x1aa64cc88c7004a 0x1fa2473cc0d1085) (w 0x156449149998b56 0x284e2d389989247 0xdf41bd83fb00bd 0x18043428611072a)) (q (w 0x745428d590bea 0x761308c43199e 0x356c07080d9089e 0x6ac214849f0932) (w 0x16d21becd57015e 0x13b44fc43fb9852 0x19a4389864f0bb6 0x1abc35386c90b6e))) (q (q (w 0xd4c5b58a07003a 0x1e3407080d907f6 0x98416a88e706fa 0x6ac21488df17f2) (w 0x1aa44638025015e 0x180418f401d9aae 0x15dc196832b07f7 0x358400e444f9876)) (q (w 0x237c41e401d815e 0x145c49287e689db 0xdc42b885ab0b6a 0x1aa40128a1309d6) (w 0x2412327c01d1aae 0x1aa401288e78b56 0x2e0c2da464f8c9e 0x10a41be89231372)))) (q (q (q (w 0x2bc6ab86a9004a 0x367a1bec64f003a 0x356c07080d904da 0x94214849f0932) (w 0x2bc00e8d570d52 0xdf432782890136 0x13b62d384ec920b 0x13b44b28d590e19)) (q (w 0x743548025120a 0x193c16a80af04c2 0x22ac08c401d86fa 0x2fbc35381199212) (w 0xdf6265832b0852 0x1b54515857311b1 0x132c60f81190d0a 0x256c13a41198656))) (q (q (w 0x15ec51484b489db 0x1f9428b8c5c8ae7 0x4642d587e70fb2 0xd4c5fc8429017e) (w 0x2662327c8e71426 0x1aa432785a7189e 0x193e35488e7015e 0x23661a985f7015d)) (q (w 0x1d3c473c49313fd 0x2bc21488d9160a 0x236632782890b4e 0x237c3a280df11cd) (w 0x2b9c59848e78852 0x239a482c49101be 0x193c35480af11b2 0x1d1406f8bd291b3)))))) (q (q (q (q (q (w 0x20e44c280bf08d2 0x367c46f8c0d099e 0x2ac41048e7889a 0x2dac35786a708de) (w 0xb8446288e913da 0x37c1be482181be 0x23166bd8d9b0e96 0x34c06f8d990e95)) (q (w 0xd4c214837d0656 0x37c66d8984924b 0x2494435874d017e 0x1d2a462c44d118a) (w 0x145c62e80bf1042 0x2bc3548429118a 0x2432410c3531886 0x2fc40485b50232))) (q (q (w 0x10a441087ff1af6 0x236447383530356 0x1ffe05786a90c9e 0x1d3c4c284a10e05) (w 0x16d46bd8517160a 0x2bc22687ff10da 0x193c14486a90b4e 0x241439c464f91b2)) (q (w 0x16d428d87b50ab2 0x79a354c4290f4a 0x194c1998703931a 0x132c10482770f2e) (w 0x10e23ffc26102c6 0x196c10286a108e2 0x98421482751876 0x20860b08d1c840b)))) (q (q (q (w 0xaa41878223036a 0x26fc16582db040a 0x198431d86a719be 0x10a406c80e1045e) (w 0x8163ff818904c2 0x1aa40c48a0f017e 0x98462184290922 0x1cb419883a68d53)) (q (w 0x16e40f58359129e 0x9d459b855d0b6e 0x19744c686f90d9a 0x10e435186990d3e) (w 0x1eb423484cb017e 0x2c2467587b5130a 0x10a422687a50f56 0x7ae35482611886))) (q (q (w 0xb6c0f281610c5d 0x15466f81b9036e 0x8bc08186610c76 0x36406f80e111de) (w 0x624130842901a6 0xec433e41e58ffe 0x8bc21c843b0002 0x19841ac84991212)) (q (w 0xd6c1488a43141e 0x310c21487ff03ca 0xd6a000c18904c2 0x2fc00041e581c2) (w 0x632786a903d6 0xdf419580d31b31 0x1ce20f5c3530852 0x13b4474435b81be))))) (q (q (q (q (w 0xd6c53c8653017e 0x1eb428787b50ab2 0x9843d58c5d03d6 0x174422841eb86a6) (w 0xd6e45988af131a 0xdf613a895b0871 0xd6c3298699017e 0x41a98c4f03d6)) (q (w 0x6130864f0852 0x2c120f5c5a70f5d 0xcac4b843a78b4e 0x169c43643b182c6) (w 0x114c57a843889db 0x194c32d88af0d42 0x16f418845d18852 0x9d41be82a90d46))) (q (q (w 0x10a40a383a70ba2 0x2fc27682610512 0x22bc4ef89be874f 0x30ec22786530b6e) (w 0x10ea227c42904ea 0x1a844df8439097e 0x10a4329865b115e 0x19a41138820897f)) (q (w 0x1142113c6a30d32 0x89c4fd44ed8d92 0x9dc0b08601063e 0x364070844f097e) (w 0x289c21482610762 0xe9c0f580bf0922 0xc7e0008c430c9e 0x11a40b1891f0871)))) (q (q (q (w 0x33ac3ee80bf10f2 0x20f40a38a9d1612 0x9840f585a710da 0x196c35089fa874f) (w 0x5841fd8226889f 0x1a8c32e827504ee 0x9da113c9fb04c2 0x10a41138163089e)) (q (w 0x289c07080d904c2 0xe9c0f580bf0922 0x193c2148001063e 0x1a8447040019886) (w 0x6d40db865b00c2 0x337c16d882104ee 0x310c11786610c76 0x1863ff818904c2))) (q (q (w 0x10e20f5c5a71005 0x24242fc82750236 0x364611866112d6 0x1cfa113c2610852) (w 0x89c030835314ea 0x7ac0f28189017e 0x10a413080010f3e 0x34c56f40018c9e)) (q (w 0x22bc4c688c308a6 0x3042113c9fd03d7 0x2efc256431f82c6 0xfee2018ace874f) (w 0x113e214890b0871 0x12fe281850f10f1 0x1fba2dec0011425 0x34122fcc7e70a1e))))))) (q (q (q (q (q (q (w 0x21044b385d30b72 0xcc43f7853f0ab2 0x58c4f9851b09a6 0x132c248879d0fbe) (w 0x16dc08686468cfb 0x19f2354c0d7160e 0x263446186cd0b56 0x27ec2fb86990d3e)) (q (w 0x19f62da864f0852 0x1be63ef85150fcd 0x313c2da867d0b56 0x19f62de80011886) (w 0x26142a885c11571 0x2c2428a8a9d0b4a 0x1f7c37c8163028e 0x16d42d5879d0fca))) (q (q (w 0x13ba462c429089a 0x242436c837d0b42 0x1abc35386ab0cba 0xdf4695845086fb) (w 0xc7c62e85f90ab2 0xd4c214879d0fca 0x2fc33e85ab118a 0x2474000864f0b7a)) (q (w 0x190c38140018002 0x58c26986d10d8e 0x6ba18fc2610996 0xbac187437d9166) (w 0x15440e981d703ee 0xf1c2da85150a36 0xa042e385c50f86 0x19a447a873a878f)))) (q (q (q (w 0x1f4c0c48b130dba 0x145428d879b0f96 0x1eec3e687c30b6a 0x169c2d583c70582) (w 0xf1e000864f016a 0x16f61608a7d16e1 0x146c34c87530fa5 0x1f343e185b50872)) (q (w 0x2dc43e5879b0f76 0x171c23485ab0b4e 0x33ac53e87c28cfb 0x1f22381c4290cfa) (w 0x10e42348473130a 0x207427886d51212 0x16d43e5851b0996 0x1f343e1818919d6))) (q (q (w 0x1c0c160879b0f76 0x11341e385a70b56 0xf1e000864f0852 0x1c12381c42919c5) (w 0x1aac45586890db2 0x28744df84cb0d4e 0x10a43cd87c90f96 0x235a382c35306e2)) (q (w 0x1d4e1b887cb143a 0x364c5458d170f91 0x1d4c26788d1118b 0x1f343dd84690312) (w 0xa042e285c70f36 0x23662d585a70852 0x1f2c3828d171ab9 0x234432a47058852))))) (q (q (q (q (w 0x133c62e87c91b26 0x143c46287d291c3 0x1eec0c4870511c2 0xb0c160879b0f9a) (w 0x10a42d385ab11b2 0x1e6c46b87cc8e0b 0xdc45b887cb143a 0x23665e28a8a918b)) (q (w 0x1f343dd88d10312 0x234626785c50f36 0x1fbc56981890d59 0x29f446846ad8f6a) (w 0x10a42e38469118a 0x1f4a462c5ab0b4e 0x257c470850f11b2 0x1e6c3e687bb0312))) (q (q (w 0x16ac46282c30582 0xf1c38280b50b4e 0x6000864f0852 0x1f640c48a890e7d) (w 0x169c2da88030b56 0x6000864f0f3e 0x283c06c80bf00c1 0x241439f43c783ca)) (q (w 0x16ac40187d90ab2 0x178446988090b4e 0x621480010bba 0xcac1d885a112ed) (w 0xc6466743b182c6 0x1284170878c8c9f 0x197436686fa8e0b 0x1bea3c6c6a30d3e)))) (q (q (q (w 0x172c32e88ab0a76 0x114c23486af0d4e 0x10e2462c429150e 0x197413d478d8f1a) (w 0x231445382a90d5e 0x262437d48c582c6 0xcac60f48d184f6 0x176a470c87b11b3)) (q (w 0x1c3422984f10516 0xa02473c6a70daa 0x11a4160890914be 0x1fac63287cf12ae) (w 0x10a429a85330b56 0x10a424888e70bc2 0x221429985310a6a 0x23a62d587eb0b4e))) (q (q (w 0x10a4632875111cd 0x1d4629985310a6a 0x51c49c8a7d0ca1 0x1f3c473c2c10bc2) (w 0x1fac474886f0ea2 0x20142d385ab110a 0x1f0a000c0010f16 0x1d463e487d31612)) (q (w 0x16522ddc5bb0f79 0x2fc1d847bd8ad2 0x1c1606f87048fa7 0x23ea474c4291b4d) (w 0x98438248fb88e6 0x190c59681029217 0x10e446286a301a6 0x7dc2e58469017e)))))) (q (q (q (q (q (w 0x10a4188831505ce 0x524398823b02c6 0x51c3ca8bdd1136 0x247e2d787f0921b) (w 0x2adc54349259476 0x1f541608b03016a 0x16bc3f880df1216 0x1d5a49cc7570942)) (q (w 0x24e444549579216 0x15844a749398002 0x15842af8a1492b7 0x257e16e85d90bae) (w 0x10a42f3892510e9 0x179c43a888b08e6 0x1392492c0011272 0x1fc249cc4e11a52))) (q (q (w 0x51c3ca8bdd1216 0x17f24b8c8750eae 0x17f658180b501f2 0x261a4dcc403095d) (w 0x7224c3c77300f2 0x5cc0b7861b03b2 0x46c30a416f9472 0x2fc21c822f04ea)) (q (w 0x46e48482610852 0xccc19886a90ead 0x11cc4bb8699150e 0x124405f89fb0bee) (w 0x310c214816312e2 0x132c44980250f6e 0x186e1a68bb08c2b 0x51c23485fd10e9)))) (q (q (q (w 0x18543ea86510b8e 0x22044498025086a 0x79a2fec8451582 0x22ac31f86d90fa2) (w 0x58c26586610cca 0x185444046a984c2 0x185642285fd0a22 0x2e724efc429187d)) (q (w 0x1d5c4ef87f1170e 0x9440a3846910ea 0x1f5454686510b8e 0x1e542fe85110c2a) (w 0x17f64498025108a 0x281230ac7151081 0x243443a46518852 0x224c01287b70ca2))) (q (q (w 0x255c3f887570942 0xb9c2a785c48ca3 0x21d40a3854f8622 0x1e54328888111d2) (w 0x255c3f887570942 0xb842d08aa08ca3 0x1d5c38280df0942 0x224c01287b70312)) (q (w 0x1c162fe889b0ab2 0xa5c0a189e704b9 0x5dc173830f0622 0x2d7c0648769161e) (w 0x1fc2474c7951606 0x19443ea88e90e0a 0x249444980250bfa 0x9841e345fd8002))))) (q (q (q (q (w 0x943db84290312 0x89c3f843c79126 0x179c43a8429078e 0x2102113c5e51136) (w 0x1d5a1e3c98d1186 0x19462ac8429120a 0x7ac05a8699147d 0x1f5432887f11606)) (q (w 0x179444d8429044e 0x17f45c985e710ea 0x2932113c9250002 0x12bc398875707fe) (w 0x1fc45ee812d0286 0xd6410286250d72 0x17dc54386a31212 0x25c4248847313f6))) (q (q (w 0x2fc3ca8c430852 0x81644980250f6e 0x18432988b31845 0x62413081e504ea) (w 0x2c1c27b40618852 0x1b642d082630316 0x11bc68982750156 0x6435786ab08ee)) (q (w 0x1da44538a870ba2 0x21d40a38af901a6 0x1fc43ab84a1140a 0x81444d855900c2) (w 0x80c05f8c430852 0x249444980250f6e 0x1f543ca8af70552 0x62e00082270582)))) (q (q (q (w 0x179c5c98da710e9 0x421487d50316 0x29320c5c2270582 0x1fc2102c1250102) (w 0x89e3ca8abb12ae 0x51c43a849111f5 0x128465643ff8852 0x1e5417387570fe2)) (q (w 0x13a444044f78596 0x11a419a8433064a 0x2c8c2e5805d080a 0x13dc0eb81f303ee) (w 0xc54113889b0a56 0x13ac21483ff0622 0x1eda0fbc1ab06e2 0x24940fb8227804a))) (q (q (w 0x7de00088930316 0xcac2e3846911ad 0x1d5c06f8cb2866b 0xc4460a82cb0fe2) (w 0x364c43a81471a2a 0x10a4560889b0ab2 0x1eda19ac3351102 0x7dc3ea8335015e)) (q (w 0x4449818b124a 0x2be41ad87f083ef 0x363c1bf80d30d06 0x2c8c44d805d080a) (w 0x10a427b83130492 0x89c3ea83ff06a6 0xb0c15d82c115ee 0x224c0c5892503ee)))))))) (q (q (q (q (q (q (q (w 0x21d20fbc0010f2a 0x17942f3889b1b26 0x2494000842903ee 0x2ca437d418b8316) (w 0x25ac48488ab0872 0x89e20e8cee83ef 0x5400580110d19 0xffe20587bc866b)) (q (w 0x6000818b1015 0x165c228834d1765 0x24d40fb82230d4e 0x4c416c80bf0566) (w 0x58c20e87570942 0x10d42d387d510ea 0x1f520c5c0010852 0x40c585a71ac2))) (q (q (w 0x1a8c32e87348317 0x169c42244338872 0x21120c5c18b09d3 0x220227bc5030a0a) (w 0x13dc0c585038b4e 0x24c03a8cb88317 0x88c11b83ff0e62 0xb6405f8131126a)) (q (w 0x21d437f8757199a 0x1f5415484f705da 0x169c3ea81631ac2 0x35b443540938002) (w 0x62c049850289ef 0xd344e0409389d2 0x178c6d287d48317 0x24e00080930bba)))) (q (q (q (w 0x3692274cd610001 0x1aa466f45038bc6 0x2fc3c645d185aa 0x17142e3853b08d2) (w 0x240c66f45f78bba 0x98416a8c450bfb 0x16ac2fb88790fce 0x17de04980010852)) (q (w 0x43df87cf148d 0x1d443e585ab0f76 0x17de2b885f70ca3 0x196429d86cd1841) (w 0x1aa60b1827b0b4a 0x1d3a37dc56d0b19 0x1aa237fc7e91216 0x1bfe21486ff017e))) (q (q (w 0x1984333896b0235 0x98416a81e519be 0x26c37f88790fce 0x24c00084290b56) (w 0x46e2fb82a90bba 0xbdc2fbc97b1329 0x1c1616a89a90dff 0x46e2b8811b0ca1)) (q (w 0x2c1c23785b70935 0x4c4462845101ae 0xcc43ab84a10566 0x7dc4bb86a70666) (w 0x441688930852 0x126e05f84cb02c6 0x24d2328c5030001 0x51416c8731046e))))) (q (q (q (q (w 0x11a466e8757025a 0x9ec32d86a10872 0x58c00088450852 0x126c27488750552) (w 0x2204049888b0ca2 0x1f5405f811b0faa 0x7e427140938236 0x17742a28ac10caa)) (q (w 0x7e6049811b8a1e 0x138a24dc4e90fa9 0x21d4113865503e6 0x126c42285110a8a) (w 0x1d5a049c09303f2 0x24a24dc2b314b6 0x40fc87d50a06 0x1eac274879a8127))) (q (q (w 0x24c3db87a51612 0x7e61a98c7c8127 0x24c281c4290fa5 0xd6c3298c448ca3) (w 0x169c43c835306b7 0x16ac32887e704c2 0x194604980010852 0x22ac2fa8b4509a1)) (q (w 0x1b5407080d908ee 0x57c0b28ae51aba 0x1d4c1e784cb0312 0x16ac3dd8ab50f9a) (w 0x1f3c3df87cb143a 0xdc42b884290ca2 0x1f221e7c5dd0126 0x46c1e7465183f2)))) (q (q (q (w 0xd4c3b78738879f 0x1e741308ab50f5e 0x1e6c2ee80010b56 0x21e7c093079e) (w 0x1cd61e787d51b4a 0x13f23a8c4fb09c5 0x26343a8888b06a6 0x1a640ad815d02c2)) (q (w 0x168413282630b4a 0x10a423485cf0872 0x1514000882d1126 0x2f642f185031102) (w 0x2fc2f185031102 0xf3c3db87350faa 0x16ac3f740938126 0xf3e376857c84cb))) (q (q (w 0x13f644485d104c9 0x1f92281c4290865 0x11cc43685d10b56 0x140e00081630a06) (w 0x169c2818d6110d5 0x2281c0bf0002 0x14ec1e744fd89fa 0x1aa20fbc5cb03ee)) (q (w 0x10a42ac81f70552 0x10ca0fbc0010472 0x107c39543cf82c6 0x25f4096813b0992) (w 0x11a40fb883d0566 0x421484fd079e 0xf3e2d587e683ef 0x21ec43c82b300c2)))))) (q (q (q (q (q (w 0x404985a703ee 0x2b1c3ee40618a06 0x2a7c61041f78b86 0x18605f80608867) (w 0x16dc45988f304d9 0x31142bb8b6b0ca6 0x1e7413082d503ca 0x1ebc26582b30b56)) (q (w 0x1ec400084290b4e 0x2fc3d687b50f42 0x19b2030c09300c2 0x272416c82b116ca) (w 0x1d2a0f2c491007a 0x21ac159897d0262 0x404984e910e6 0x3642136c0610bbe))) (q (q (w 0x2fc13642b18ac2 0x13f66b087aa84db 0x403085df04da 0x9b6378829c80c3) (w 0x384117866f19ed 0x98416a8d5b01b2 0x8e42d587df045f 0x10a46218ceb1086)) (q (w 0x24c03084cf0002 0x140c67587a48a07 0x198c4b2450380c2 0x2fc281457799be) (w 0x16961d785428a07 0x8e42d5822f0fc9 0x13a443987ab1036 0x177c26780010852)))) (q (q (q (w 0x173e2ac8b96845f 0x6cc045809705f5 0x22cc31f82110cda 0x15840c189f90cca) (w 0x17fc2fd8d350c26 0x9bc045c2d50472 0x140c05f822e812f 0x6d2030c09300c2)) (q (w 0x22642ae87d11556 0x22ac4ee88f30367 0x22cc457898d035e 0xbd4336866f0ce2) (w 0x62426582390852 0x1c542d08b3c835f 0xb540c485d90f12 0x1f3400085ab0f76))) (q (q (w 0x2074692879b0b4e 0x18603080930b4e 0x1cea108cd6d0001 0xef43ee422f94ba) (w 0xa8615082c684df 0x253a137c26f0b85 0xb1e32e83db1a32 0x169c4368d471245)) (q (w 0x2c7c12c88848a07 0xd6a12cc5310a66 0x22243f7835304c2 0x984622435b8852) (w 0x24622e8c9990abb 0x26642e882b305aa 0x248c4b98d2a8ba3 0xd6c11c82590ba2))))) (q (q (q (q (w 0xec42d385ab1886 0x29621adc0010852 0xec61a783f307b6 0x1e721adc0bf06b5) (w 0x4644b985d18b56 0x10a42d387af06a6 0xd6c3da87a10f62 0x21ca08cc0bf0002)) (q (w 0x4642ef80011ac2 0xb3c16b82c686b7 0x32ec4cd86f70dd6 0xb1e20084910472) (w 0x32ec1638cc10dd5 0x1d3a163c4910472 0xb1c29881e50b4e 0x364c227847108d6))) (q (q (w 0x10a40008239186e 0xb1e4b3894e83cb 0x177c21481e50a05 0xf6c2af8a9883cb) (w 0x2fc0f2444f87e6 0x177c27e811906b6 0x1bd208cc0010232 0x2c2a0f2ccbb15fe)) (q (w 0xd6e00d8d0f0c82 0x4642d5822f0f75 0x282a030c09300c2 0x4c417a81198bee) (w 0x1d5c25082d90566 0x1edc000889b0472 0x2fc03080930faa 0x9d2049c0610faa)))) (q (q (q (w 0x8be13082d51232 0x1dc2018c0310789 0x178c11343c58bc6 0x11ae18e89d4844f) (w 0xd72071cc4301c5 0x2dc055435d8636 0x11c624b8c3c8157 0xd0227ec52f0e59)) (q (w 0x3844f643418bca 0x17de28787668a07 0x35c20b7c50102dd 0x58c0f3461387e6) (w 0x19065b08a1683cf 0xeca354c12f1065 0xc646a943b3969a 0x7fc49b85508633))) (q (q (w 0x136461583490b8e 0x170c22183c30b6a 0x2ea20ffc5df0902 0xd341c446f58582) (w 0x308c0d9472d864a 0x22bc4c6837d0d9a 0x1a6434f86690c86 0x132c0c484290d46)) (q (w 0x10a430b83048367 0x185e1698cd686fb 0x259c2be82cf09f9 0x19dc46186f105ea) (w 0x1a8c34c869f0796 0x120c101843915de 0x8e42ac846908f6 0x1fbc4c282a913b6))))))) (q (q (q (q (q (q (w 0x33ac5848b710df2 0x8443f285df0b6a 0x1d943ef85a70fd2 0x26c0008429089a) (w 0x1d4e6b6886c8e6b 0x21ca33ec26b0cf9 0x35b4437886b035e 0x10a43a9867d0552)) (q (w 0xeda0d7c00105aa 0x10ec33486431a4e 0x6cc36e8a970872 0x10e447682f4876f) (w 0x1d523b3c8890472 0x19a44c688f51626 0x10a421c86a30d32 0x29743a6476f8312))) (q (q (w 0x261423487670ede 0x11340d7867d0552 0x6be00082d50852 0x2c4c2ac83b71715) (w 0x140c43788730472 0x10a42658d6d16d6 0x1d4c27b818905aa 0x6be00081af0bbe)) (q (w 0x1e2438a85a11445 0x6ba1dbc55912ca 0x1cd42d389a119d6 0x6be03085ab0136) (w 0x177c52e8d6d0e95 0x16ac0008735035e 0x29743a241af80c2 0x6bc03085ab0e6a)))) (q (q (q (w 0x13de52e8738835f 0x2b6a0d7c1af0ba2 0x96a33ec3711442 0x6b41be47358302) (w 0x1ca20d6c4291822 0x2edc3f247298852 0x1d9e00084290b56 0x17dc2fc81ad0cf9)) (q (w 0xdc421484350ae2 0x34ac49141ad86a6 0x1fa40d687ef0cfb 0x177c2d585a70b6a) (w 0x21aa0d6c4290ece 0xdf4394476783f2 0x169c3a9818906a6 0xdc400084350bee))) (q (q (w 0x2ee402d860086fb 0x10a41958703146a 0x15f42d285808e07 0x48421f869f0de2) (w 0x169617a82fb056a 0x16962d28ba30cdd 0x1ca643981f91111 0x21e407080d90e05)) (q (w 0xc12381c1f9196e 0x1c0c435886d0366 0x8e4214844f04b2 0x4fc35f41b38e52) (w 0x8e416a81f907b2 0x16921ecc0010e52 0x2a2c24c80d90c9e 0x6242818bdf0ab2))))) (q (q (q (q (w 0x96426783d910da 0x1ca411c81b3089e 0x310c214837d0b4e 0x6ce00081ad05aa) (w 0x236426b85a119e1 0x16c3008395075e 0x19a41958adb06f6 0x1a7c36686890d46)) (q (w 0xbd4000437d860a 0x228c58284528a07 0xdf41a9872a8b4b 0x122c24c849f0ef2) (w 0x2dec28182370b4a 0x22bc36688f308aa 0x1a6434f86770cd2 0x10a419583050d46))) (q (q (w 0xaa400082d50512 0xd4c30b874c86fb 0x16d41be84bf0312 0x4621842916e2) (w 0x6b40d985a70bbe 0xdf61b884350bee 0xdc42d385270b69 0x12fe1be81b30bbe)) (q (w 0x140e44483530d59 0xc6421d45a58512 0x3644618909132a 0x29a4336866f01c2) (w 0x113c491825905ea 0xc6616a84290b4a 0x10ea12cc259111d 0x23cc22a82590c9e)))) (q (q (q (w 0x19bc45988af1212 0x127c21482f50cda 0x96616a83190932 0xaa412c82390a05) (w 0xdf425f85a714fa 0xa2416a81b30bbe 0x6b60008429035a 0x6bc0d684f70ba2)) (q (w 0x20fc00e41ad80c2 0x15b42ca41af8a42 0x1fac00e41b38816 0xc66437801c84b3) (w 0x9621bec7cf015d 0x6b412cc0010b56 0x16d42ef83188933 0x6b400081af09d2))) (q (q (w 0x124440e8cb08633 0xc6447185a7181a 0x6ac000849905aa 0x21bc0574319835a) (w 0x2be41f80ae8933 0x8442da85df0931 0x40d7831904d6 0x14cc4704319835a)) (q (w 0x7225fc01d0a5e 0xc1434f86cd16f6 0x1fba274c4290656 0x145c25f45038bee) (w 0x1c345b044bf8852 0x1f3c4378c650922 0x10a400e85350a66 0x9660d682590002)))))) (q (q (q (q (q (w 0x12fc12c85df0b69 0x96600081ad0632 0x72274c4e90001 0xdc44a484e910f6) (w 0x96400084bf086a 0x16220d6c1ad0632 0x22fc33182598942 0x263431f81e68633)) (q (w 0x17140aa8314897f 0x13a633682f282ab 0x24a18cc2d50631 0x14d60d68893004a) (w 0x10a43fb88f71a61 0x6b410888748b13 0xd3403483908423 0x30c0648451105e))) (q (q (w 0x34c34c881f115e 0x16562148a870872 0x2424228872d0875 0xbcc336866f115e) (w 0x5141548731046e 0x16542348cdd0b8e 0x178c29a80010852 0x16240d687b7083a)) (q (w 0x1a2c1d581c08b2b 0xe2c192834b12ea 0xd342fa80690dbe 0x32422887d1105e) (w 0x207c45786cd0186 0x35c06e86990d3e 0x10d4543843901a6 0x706267882d0852)))) (q (q (q (w 0x4a422987d119fd 0x19b433788af1156 0xaa4398823705e6 0x33742e38395028a) (w 0x704234847708de 0x141444584cb16d6 0x4c42c487b70b2a 0x133c3ab84a105b2)) (q (w 0x441688930852 0x178c2b88535035a 0x2b02094c211083a 0x7062c6821713b6) (w 0x220411385450a22 0x6b43ca841d0252 0x4a610885e30a6a 0x1a644578d7518a9))) (q (q (w 0x21143f88429060a 0x2b8a182c1ad0252 0x103c2b6859312d2 0x11ec1a3870b09ce) (w 0x276c15e8bd90906 0x151453687691582 0x178c09483051102 0x1fc429a8795086a)) (q (w 0xd72094c211035a 0xac2108c55f0ab2 0xbe42ec82ad056a 0x11dc23786770e26) (w 0x114c54386af0d92 0xccc10842b18852 0x22bc48484510876 0x19b433780dd01ae))))) (q (q (q (q (w 0x8e449782fb0562 0x20b444984290f6e 0x224c012813105b2 0xdc4094889b0002) (w 0x36aa108c1ad0eae 0x8e449782b18ab2 0x226c10880ad0f6e 0x4c416c83710252)) (q (w 0x6b429a87f10eae 0x6b43ab84a10002 0x10a44918daa815b 0x21143f881291136) (w 0x6b46ba81ad015a 0x276a056c1ad1482 0x106448d858d0ad6 0x1d442708179068e))) (q (q (w 0x4a62a285e309f6 0xd34179892d08b1 0xdc398838b046e 0x2a6c14182a9028a) (w 0x1edc03880c90c7a 0x84630f8122835b 0xc1631d899f0c71 0xd1e08284410715)) (q (w 0x329a08cc11905ed 0x16dc4a7435d8446 0x4140698d5e8757 0x50438e80750202) (w 0x10a43f487ef0ab2 0x1cbc5c4443b8922 0x3fc02a8075025a 0x2974069874f0202)))) (q (q (q (w 0x2d421d84f7196e 0x10ee00089a10b4e 0x11de3f28a5d0e95 0x10ee2d580ad0876) (w 0x339a273c6fd0c75 0x1f7c3f487e708e6 0x20fc52b883a8a6b 0x221452b88788b13)) (q (w 0x310c29a858903f2 0x10d42fb85a70002 0x38419589468b13 0x1e943d7879d0f5a) (w 0x310c05485890f62 0x10d42fb85a70922 0x465b85348b13 0x14d465b879c8a6b))) (q (q (w 0x10d42d385f70b12 0x8e40f245358002 0x43ef87ef0b9e 0xede0c483b683cb) (w 0x29743a285a707b1 0x13dc3ce41e583ca 0xbea0f2c53503ca 0x79423b411d823a)) (q (w 0x796056843b0b56 0xb6416e8ac905f1 0x230c02180e30bfe 0x1adc5248be30cee) (w 0x4fc23982a90d86 0xa0405e80b9147a 0x2b405a84290512 0x4248882d1126))))))))) (q (q (q (q (q (q (q (q (w 0x10ee4598cf287b3 0x19dc1568ac90239 0x11cc2ff86c31402 0x124405e8a3d027e) (w 0xb5453480a901c2 0x404983d90fe2 0x20b43db88750922 0x2f605681e51126)) (q (w 0xd4c35c8d2f10f1 0x796214890f0962 0xbea1ecc2bd1519 0x2b5c0be4477925a) (w 0x1c1c1418a330202 0x15c45845358b56 0x3434697866e8b13 0x113429a4595823a))) (q (q (w 0x14d603080ad016a 0x29a22d2c18915a1 0xa2404d8429066e 0x17e433e86f8866f) (w 0x177c2da85ab1332 0x624303811c8b9f 0x1e94421883d0472 0x1cbc34345d185aa)) (q (w 0x514688874f15a6 0x37c08080ff00aa 0x115419b45f581a6 0x19b433788af1212) (w 0x34b411c83cb023a 0x17d42d288851112 0x13dc16a80b50852 0x11ec24185cf0ba2)))) (q (q (q (w 0xa0c0ad84db0b86 0x16d467585f70b4e 0x10d429a84cf0b56 0x177c05680b50852) (w 0x1860308001017a 0x24ba08ec2d50aed 0x34c0d643378ac2 0xa0c519881f02fa)) (q (w 0x1d5c250813105b2 0x2d42148845083a 0x40568093017a 0x1c1c08041ad80c2) (w 0x4c416c86a501a6 0x2d40d687570942 0x405680931102 0x16242ca41ad80c2))) (q (q (w 0x1156195842905aa 0x4c416c847718a9 0x11543f887570942 0x20b444984290762) (w 0x1edc11c80ad1102 0x207a1d8c00100c2 0xbec33688af1812 0x1d5c250813105b2)) (q (w 0x226c11c83b1108a 0x2d42148001035a 0x2b403080930f6e 0xec60a38a24835b) (w 0x1aac33486d916a1 0x10740e044558d5e 0x1e544228511044e 0x103c2c941c18a8a))))) (q (q (q (q (w 0xbcc6b982230c06 0x155c2a282810552 0x19dc36c8713119a 0x228c35786ab0d92) (w 0xdc4094888b06a6 0x4c425082d90382 0x2b405a8429086a 0x1d5c0d68795017a)) (q (w 0x4a6000809300c2 0x4c40d6cadd1b55 0x29743f882810552 0x4094889b0472) (w 0x1d5c3db80ad016a 0x1992049c09300c2 0x201c45a41298de2 0x24bc15887f08383))) (q (q (w 0x128416c8a5d0262 0x179c40582390eae 0x24c2f1889b0f6e 0x2b2030c061017a) (w 0x24e030837d017e 0x5c46c18cfd1761 0x35dc2d581010c6e 0x2bc69b85a700f2)) (q (w 0x9ac21a844d035e 0x24c05680b500c2 0x11cc0f240ad8002 0x169c24c8491027e) (w 0x10d41b8894904d6 0x18404980ad0002 0xd4c1958942815f 0x223c442887b0802)))) (q (q (q (w 0x74297853310de 0x2bc28585170a3a 0x2be0008061015a 0x2d2c1958ba50da9) (w 0x74298888510f6 0x237c60b85a7015a 0x10d400080af0bbe 0xa02000c0610126)) (q (w 0x94030401d93b6 0xc8a000c0011126 0x276c2e3402586d2 0x24e0698c8e80c3) (w 0x22a42e98b6d0d1d 0x1b0c38a83ad16c2 0x2342056c31d0b36 0x2be0b1896b1156))) (q (q (w 0x2f61e983370c95 0x12d20d7cd630969 0x120c648415382a6 0x13fc4dd41e588f6) (w 0x33240fd817e8563 0xacc08c43378392 0x11f4242870a86fb 0x11de23488a48853)) (q (w 0xf4a24cc3f90af5 0x5d452544db846a 0xab415a864a82eb 0xbdc26d82fc89ef) (w 0xe5429e849889b7 0xadc325449992ce 0x2fcc348450b855e 0xf6c2298819085e)))))) (q (q (q (q (q (w 0x1262299c8af0922 0x58c3b544998c9a 0xc6c18e84508a6b 0x20641ea86e68637) (w 0x22a21eac4571242 0xf544908453041a 0x58c0ae8098841b 0x30cc33189a28133)) (q (w 0x57624882d5191e 0x83645788c30419 0x8e415a82ad0179 0x98404c40bd89b6) (w 0x206204cc2890136 0x2a9206ec5fb01ba 0x2c9c5ae43d58862 0x284226dc3ad096a))) (q (q (w 0xd5402b84570082 0x8e011835a8b13 0x2a404b813f122d 0x28dc011844f01c2) (w 0x310c11c82d502ba 0x27c2011c4010922 0x253a04bc2df0306 0x8e449340a988ea)) (q (w 0x4c43ab435b8802 0x169657b85c68b2b 0x2ed22e7c2a51015 0x1c5464945d180de) (w 0x2d424d87f08ba7 0x27a24dc5af15e6 0x179c2e3408d811a 0x171c15489608beb)))) (q (q (q (w 0x1fc42f3875705c2 0x16bc300c0b51016 0x126c2e7849b0902 0xacc499449b8faa) (w 0x34c3f8875704c2 0x180224dc49b0b5e 0x16bc24d8af30902 0x38459d449b8faa)) (q (w 0x126e24d88748b9f 0x541d483211895 0x1064008800b0c03 0x24f4264814f0146) (w 0x1bf230bc5e30902 0x9ea057c0af14d6 0x1ba230fc6fd14d6 0x2ec2ff46378c9a))) (q (q (w 0x169c24d463b816e 0x18ee31d850a8937 0x215a331c0970b9e 0x77a33ec0010936) (w 0x169c33e468b9232 0x1a3e13081de8cfb 0x198408b896b198d 0x10a42d2411798d6)) (q (w 0x95403c83ff1642 0xffe40587950f6e 0x1edc03c850d039d 0xc5410c8af68d4b) (w 0x6cc21446ad8626 0x40402684450352 0xbac0eb817e8367 0xaa40cc8ac1061e))))) (q (q (q (q (w 0x3140658205105e 0x21c04481b3016a 0x199c46d862b0256 0xb8406f82950cc2) (w 0x224c13587f104c2 0x1cc40c08757039e 0x147c0e686ad0286 0x21e3ca825500f2)) (q (w 0x2bdc044c3410b89 0x1e40e68087032e 0x310c3db851f04aa 0x1112043c80b0f2a) (w 0x2f9a0d9c82f018a 0x171c1a0caf70602 0x2f7466987690366 0xc1c56c46bf8f2a))) (q (q (w 0xa5a36fcaf70b82 0x44c00680e7034e 0x9241288303054e 0x14ec6b5411397ba) (w 0xc0e49d85b4854f 0x25ba373c47d0885 0x2ec0f346e98312 0x25ac31f86d9198e)) (q (w 0x1be613086610cca 0x11a42e08c03095d 0x1c0c1a988f08e07 0x10a4043856d108a) (w 0x21e445849108d2 0x112a383cb4112c1 0x1da404381c7006e 0x25e406980f701e6)))) (q (q (q (w 0xbb40d58a73032e 0x94416182e715ee 0x1d5c09987950576 0x88439a8844810f) (w 0x1c0c1f1840b0d6e 0x2bdc214856d0dbe 0x8863ca82bb04a2 0x1aac12d8bcd08ad)) (q (w 0x100c1bf86890d06 0x1afc422835300ba 0x2f740a187310442 0xb9c09980870f6e) (w 0x222c24887950586 0x1e5404440878eae 0x44c23e85c68113 0xc3c5cd82e68227))) (q (q (w 0x1e5404380890226 0x199c4888702810f 0x124417088bf0e0e 0x1d5c099891f0552) (w 0x2bdc2b582bb04a2 0x60419b40898f2a 0x163c3348545052a 0x10a425785690d86)) (q (w 0x100c2e3850708d2 0x1fc4398826101be 0xc5442285af0286 0x141c4a983ff0596) (w 0xbb413581ab04aa 0x1d5c04481330922 0x74405d8d128113 0x83c2b386e50006))))))) (q (q (q (q (q (q (w 0xf5c01f859b0bb6 0x1c54095845708a6 0x42c4b5862b0d92 0x198433386690212) (w 0xb8406f88bf18d6 0x4cc48f800384c2 0x20b4449849109d6 0x1d5c04487b70ae2)) (q (w 0x22606f86e8807f 0x7642c78545066d 0xd4c3d241098a0e 0x22bc06f84570112) (w 0x37c50688be8113 0x4cc001411385c2 0x96c32940038922 0x4ae130818903be))) (q (q (w 0x74645988af1121 0x7660e981d705d5 0x110a107c2b30fb1 0x8862e18c2b177a) (w 0x1e94089c3530225 0x2243a2425b8e72 0x9840ef812b0ca6 0x221400187ae8113)) (q (w 0x44c41d40038e9e 0x302c2e241138e9a 0x96c04481128257 0x2262268a190006) (w 0x1c0c38e83ef13a5 0xc4c2b681430dbe 0x94457b813306a6 0x1d943f4879d0fbe)))) (q (q (q (w 0xaec044873d15de 0x310c2b8812b0552 0x1982095c44d1432 0x337c0b185c5054e) (w 0x22412d81130552 0xe2268a190006 0x1b0c05a86250409 0x104c38184470e3a)) (q (w 0x2b34101821f0692 0xc0417f8af715fa 0x11a462182a90b82 0x2bbc1e587eb0eca) (w 0x24dc11084850146 0x1c72044c5ab0266 0x1b3c0a189111372 0x14ec2c38c21062a))) (q (q (w 0x58c09980890b8a 0x1f9c3f4879d0fbe 0x4ac16580030e7a 0x310c2b8844d1432) (w 0x28c2da85ab0b4e 0x24dc110848508d2 0x22637c8cde8007 0x331a001c11b0005)) (q (w 0x1b44321865d16e6 0x9840b1831f1842 0x168c4df41138312 0x1b1c32e88af03be) (w 0x1642fd412b8da2 0x7a416d8649047e 0x6dc61185cf012e 0x33d437c811313e2))))) (q (q (q (q (w 0x26c13081890412 0x77a02cc1630512 0x7a61308113155a 0x96e57286d3149d) (w 0x290c148859f1859 0xbae0a38616854f 0x12044ac8481015d 0x2bdc1288ad885ff)) (q (w 0x62457243018576 0x2f5c01b8c60863f 0x13521bfc0cd0cf6 0x2d7a1ebc165065e) (w 0x12044c243e382ae 0x236031808c87ff 0x51c0a7444b874a 0xc822b4c4810acf))) (q (q (w 0xc40628247011a 0x27bc2228c2b15ee 0x109438586e70b8e 0x51c2b384c90772) (w 0x1162018c7950902 0x1f0a046c5db0b36 0x9ba2c3c7a50226 0x12045ec46bf8902)) (q (w 0x1b7432e81e88dbf 0x1ba60a38bdc8dcb 0x7a2381c24915ed 0xacc0ef45fd8bfa) (w 0x50c5ee47078f5e 0xb3410184f68e5b 0x11a4236864500c2 0x12d425883ad07e2)))) (q (q (q (w 0x13dc166472f827e 0xfdc23a84b6859b 0x1d3611282fa8e6b 0x6ea166c2cd05a2) (w 0x16c26b83810af2 0xca468f85ff02ca 0x4cc39e42d18c8a 0x15e6099873e8703)) (q (w 0x37c45d87b31345 0x1adc623475185c2 0xb5c3a641d183a2 0x12c416589f48e9b) (w 0x2c9c3224753861e 0x53205ec3ad017a 0x1d96173814d848e 0x7ae540859b03d5))) (q (q (w 0x1dae438859b1245 0xf1a3b7cab71181 0x98c16347718312 0x14d40ef853d0aea) (w 0x1d42131c2310452 0x14d63a582c78942 0x35e40c80d701b9 0x376090811f04f5)) (q (w 0x47e02d832f1615 0x15d618d83d5162d 0x11d423683950a66 0xc6c46083db023e) (w 0xc6e4618b61115e 0xe561fe84750959 0x54e46188af02a5 0x1d2e15a822d05f9)))))) (q (q (q (q (q (w 0x2bda171c2e30bb1 0x29418a8313043a 0x1e2612980730286 0x59c2d08b570535) (w 0x19040218d3f19aa 0x10bc2db845308a2 0xa6e09f85788087 0xcf403c85190725)) (q (w 0x56462880168af3 0x4c004800f02ae 0x168606c8894802f 0x14e23c6c13f1005) (w 0x230c0f545398a32 0xcf4012838e83d7 0x55c0ba8079178e 0x22a44df40258562))) (q (q (w 0xdbc59a801082eb 0x15e4373838f07ba 0x1f0a158c33d00f2 0x1eec3e687cb063e) (w 0x166c451436f8f36 0x230c4578a6f0942 0x38e21880e28f43 0xe223d9c5e707fd)) (q (w 0x1d82024c3930092 0xebc30c476187c6 0x2a1bdcb5b06f6 0x280a1d7c40b082e) (w 0x18662ac898d1186 0x220444581130fa9 0x1e6c001879e8f7b 0x21123cfc7ab0f6e)))) (q (q (q (w 0x179440547bf8b6a 0x16d43de47cb8bba 0x1eda3e7c7cb0f3e 0x1dac40447bd8f7a) (w 0x234c24887cf0fa7 0x1ef42da85e11006 0x1ef42da85e10ff2 0x77c103863a8f7b)) (q (w 0x15c66f89f7198e 0x96c33486430cba 0xc7c0c482610dba 0x22043db888b0faa) (w 0x1b96372831e8f9f 0x310c3df85b50f9d 0x226c5c9876a8f9f 0x1fde3e588451116))) (q (q (w 0x124440187d30ff1 0x1fdc46985e10fa7 0x14bc3e747f78f96 0x77a297c7f70f7a) (w 0x226a3deccc70c76 0x1fc424880870ed6 0x21d444587d51016 0x1fdc3df852f0b6a)) (q (w 0xb541598a00810f 0x14be3d58a55027e 0x28223dfc1130ecd 0x58c3e7c2b3027e) (w 0xb543df886d10f2 0x1efe22682610a5e 0x1f343e481f90f35 0x20ea3dfc7bf0fef))))) (q (q (q (q (w 0x11a43df883d0b0e 0x222a2c3c0870442 0x21d442287b703f2 0x1d9e37287668f7f) (w 0xb543c681631411 0x14bc3b3886d10f2 0x1fdc176844d04c2 0x1f0c16a85fc8ecf)) (q (w 0x17f641e883b0f4a 0x171423482a90ece 0x21c2c3853b0442 0x29543b587b48443) (w 0x161e22687ab0f5e 0x1ca44358209145d 0x22a394c18903f2 0x113c11781bb00b6))) (q (q (w 0x1d4418280e101b2 0xb540ae80230472 0x21e4444849102c6 0x310c394886d110a) (w 0x8c32887cc8047 0x124408e40238b0e 0x20e43d287c31086 0x1efc2ee8023107a)) (q (w 0x38a011c0870442 0x228c22b8b6900b6 0x1e8468082ef0376 0x4ac32188af131a) (w 0xd4c0b186d10d8e 0x2d2462b408b8922 0x183c23686af0ac6 0x1dac1a98a49137e)))) (q (q (q (w 0x110a071c13f0922 0x38c2d1827308ee 0x58c62182b3027e 0x308419283290922) (w 0x132c0b1808b09aa 0x22043db888b0faa 0x204208ec875108a 0x10bc29b82cf05ae)) (q (w 0x38c09f83cb0232 0x111c1078aef016a 0x14ec2e18469090a 0x177405183250652) (w 0x22c3f784d51842 0x132c0b184910ed6 0x1eec3ce87df0fce 0x4742d587e50fd2))) (q (q (w 0x21c1768c430046 0x200440280588047 0x1e7c2b880031006 0x8c29385290bba) (w 0x21b4372886a810f 0x149c2ee879f010e 0x1e92043c0230a52 0x20f441d883f00b2)) (q (w 0x8c2938571010e 0x1b64532873a80b3 0x1e6c40a836f0312 0x14a42d580590f9a) (w 0xc3dd40598046 0x17742d587d90fca 0x8c294852700b2 0x10bc0a88b148007)))))))) (q (q (q (q (q (q (w 0xca41e58ce080b3 0x134c5ad8d3302d2 0x132c3d8853b0a92 0x1134234852e810f) (w 0x1b1c02c80870b86 0x132c16a815d1a02 0x1eac3d78a550f5a 0x24aa043c261089a)) (q (w 0x196446186cd13ca 0x98429d87070ca6 0x1e34500411982c6 0x170c2e284690552) (w 0xb54248811905da 0x27e208cc1f910f2 0x21ac0c4831f173e 0x310c043811910da))) (q (q (w 0x1e6c40a8c7c810f 0x28c04387cd0f92 0x8c29485270bba 0x149c2ee85fd0006) (w 0x21e00180230a52 0xf2c29b842f1691 0x83c577813f01c6 0x14ec2e18469090a)) (q (w 0x22c4f98c210652 0x1e743ef81630922 0x17e43f287e90f76 0x28c2b88c43010e) (w 0x14a429385dd0b56 0xe00182ed0046 0x1eda011c4910ed5 0x7fc405408783fe)))) (q (q (q (w 0x8dc02e88ea8117 0x2204398816305fe 0x21c04581ff0bc6 0x21e1758617028a) (w 0x6ec4f983790e3d 0x263432188ab0dd6 0x8e442986dd0daa 0x202c44d81630ab2)) (q (w 0xffc2ef88810f6e 0xc043844d0f66 0x21c0ff888a810f 0x7fc42240878006) (w 0x1f52043c003010e 0xe001808703fe 0x170429b856d0ef9 0x4fc06784690852))) (q (q (w 0x2dbc0f1863d0552 0x1465283d918c2 0x202c248867b000e 0x21d43ca852918de) (w 0x21e00183030006 0x226c6378d7d1015 0xc0c001408b90ea 0xc043808b019f)) (q (w 0xdc2df8448810f 0x33433d8c610502 0x1112043c0870006 0x22e06682810b7e) (w 0x222a071c3f11521 0xc0458087019e 0x21c0678844810f 0xa043c0030116))))) (q (q (q (q (w 0x1f52001c08713c6 0xb543e7403f807e 0x2bc35c408784c2 0xdcc27381948117) (w 0x1a9a067c16306aa 0x2bc405640af815e 0xddc06741198b46 0x18d40578119137e)) (q (w 0x22c59384b509b6 0x22e159849102c6 0x230c19480431521 0x197445586fd115e) (w 0x8b436186b90d6e 0x14dc25883cb044a 0xf404584690852 0x1244449882d0566))) (q (q (w 0x58c043857109d6 0x4fc42288810faa 0x1edc001803f1016 0x19dc4ac82f6807f) (w 0x1812021c2d50d86 0x27744df8a9106ee 0x2b41f888af1186 0xeb433686710cee)) (q (w 0x10c3978b27096a 0x4fc2b880610406 0x2c5416840438922 0x230c4e580d9059a) (w 0x2cfc33b86431156 0x1b0c35c86b70d76 0x11a421484b10796 0x224c41682d50086)))) (q (q (q (w 0x247c248813f0f2a 0x22042758c6f1016 0x2114001803f0f6e 0x43c2368646807f) (w 0x17ec2e684fd0862 0xbec2c4811f053a 0x22bc4e586f10c92 0x158415a82ad0cee)) (q (w 0x1b0c35b86bb0d7a 0x4fc25a81af06b6 0x8e422784910802 0x226c4408893105a) (w 0x230406e84b48087 0x5d2043c4910802 0x21c35b88af1186 0x27dc0c084f9069a))) (q (q (w 0x155c0b186430cba 0xeca045c491196a 0x175c58a85990b72 0x158404586d10e2a) (w 0x58c2278491196a 0x1cc40a68af68117 0x1b0c58d813d0ede 0x2b616584010f2a)) (q (w 0x22ac3f8828b0a65 0x16c35c86b70b5e 0x19744fb81bb010e 0x58c04580ad0c86) (w 0x22e449882d0faa 0x1edc0218c6f1015 0x98c154875a815b 0x197445588c307b6)))))) (w 0x20b436186b90d6e 0x8ec39882231126 0x15f 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,76473044619837028145889367),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,96768365977616),(14,1139510223205318804),(17,508963389251969097),(18,8560329707623531749545),(24,633901773822871374223512240321),(30,436884902009806879),(31,42540427928838137484394156635911364695),(33,614090803446877688709513748521),(35,122060220211335),(36,1044949476249731207),(37,1035941177416278159),(44,3615998737644545097778),(48,9445872497403442348194),(66,47522051017481406482645614443572109316),(67,871602879114419097631304622116),(68,3800484176835083935785),(69,191585055368484627236860703640249677931147017150922793),(70,945889557230314663231896403990),(71,539804728798110070748749037703),(73,1396198901975277621),(75,1396146124611772457),(76,421967749017621098016838501415330152333316),(77,1491011),(81,9445872508950864896200),(84,2150175606465544500002193808932908),(85,15975249692141054771219),(86,42041865998559805582676822312532762697),(87,480521242418745688434877327714081894178857),(94,479170744036687511012234322928332928524320),(107,983027757818548728225922801668),(113,4259586628761719716190369500337443752410202156),(114,25994340227052891329839108),(132,42540427911506070350592978073182109865),(137,3984960646211910934569),(139,3467903368067434568561540783340409361973633046),(141,9335174030110768922792),(148,3023159),(160,4169459609949992132625),(164,9335065917328345809041),(167,1153045214430617760),(169,124834577819939200553312288),(170,633901773527669414302416601248),(174,3579060199205053571094),(181,10773348923201055662084),(183,76473081517817778801025186),(189,810742502202318980),(190,1026915284316102788),(191,1026919682631049348),(195,17613609726801645310645872814238875652),(197,1860096054021251154),(200,262460819745340580137078677510),(201,262474118076930293647676858374),(210,1035927981531660455),(211,1035923583082487942),(212,1035927981531652230),(214,5030490701915357144668595395231775),(215,34156213124710336557350944),(217,1117013668162224260),(222,1008923427472842921),(223,9664471073),(224,115465624150921100168511526),(232,3579082729298489434143),(236,12819284141),(239,11363649245956354228265),(241,102266259734690),(242,9335065932723455115348),(243,7261835529744121302002566739337220),(244,762648444786766013192722620457),(245,15237834825745218388055),(247,1720437186371412047),(251,77380587588826834210095264),(252,31133418915280305019871273),(255,139104932864213),(258,386578382959305066761281567925472438943761),(260,10957829906074121445417),(262,8376912495708016590183997720674308),(264,11843224059474746753044),(269,36876406926330942429200416),(275,9335137994716411928752),(279,2398346975800010866708),(287,277330607695589446404865884176),(295,869296994543485073),(296,1085473625552068770),(300,14093821435702678134815),(301,255046176679795866753950859272),(306,136905304703030),(310,15680241428790008881193),(311,9445872508401713119441),(312,227799103071384261606997393420),(332,1153060608197492941),(333,12885696545),(335,126035017979635242799349786),(336,864796144500637868),(338,123708011364500),(339,31133049903827740552118294),(344,626467786062473783474191409321),(351,1544796801508032550),(355,5838921759),(356,9298023806544798646436),(366,210013029621791),(369,1720435537103675423),(371,869299743725289634),(372,12886466733),(373,1139543211977121985),(384,5192923329041194462796328870584482),(385,1153058408100176040),(395,9445818463007429746864),(396,34155954825241363753639967),(397,4605588504079753819790371658942382851819495465),(399,108202661339699891323461673),(400,887298196832829572),(401,896305396087570564),(410,981897982156275784),(411,71637415128336662732808358),(412,123709353992393),(416,626455997522892332621903347847),(419,68916926115773679280586888),(420,1026932878649892996),(421,1026937276964839556),(430,761198506106298407),(431,12027736550504854511622),(437,122060220784775),(438,1035941177416278150),(442,13577312604387119996945),(445,3969979114415132469726511787332345683778224172),(446,3468280653921592279060),(447,9335079445721427386536),(448,100062068129825),(458,1585329197751713869),(460,923326993851793540),(462,12101528030949210136644),(463,932334193106534532),(465,1391638675888308232),(466,986377388634980484),(467,250093207855174734044971270217),(468,119860593524899),(469,304565289076457720656460890156),(471,1085487370991116421),(472,77380587534781987266404520),(475,4169428083101185531945),(476,14295900365),(482,9335137996365679403184),(483,1860048775423967270),(484,130303671771268),(486,9482765992151152566436),(487,136904499298358),(488,8412679160296561352741),(489,1819512527936544812),(490,1540282755446136851),(491,13134536697924534214661),(493,1860048774350102601),(496,1117024113858846924),(497,139101174407331),(509,12101501001654058950673),(522,1013429776953188487),(532,1139547059999383758),(537,34156213174254881670037540),(541,1860038327311720486),(544,125359158239381),(549,4442283510990026350577335271522436),(551,508954591950872624),(554,12654930343813439741990),(558,262470492037476332793527459884),(559,126035018123768025208995866),(562,117108726890629),(565,32039670540121858879045636),(568,1585329197751197713),(579,4169428084752130842656),(588,34897455082217745690162754203988483545722649952300),(589,9335092949921024442455),(607,8621046651157975999391358970568708),(614,200118431785009),(621,980554900497293909559706402848),(628,15200409884801336999968),(630,1932095923027591238),(635,1819512527936528430),(638,279807395833728110513388732462),(641,626472923960237088608437010486),(645,1819512527668027438),(666,123151745474615),(668,9335083936124767641736),(672,122060220457095),(673,32946918338680239438708780),(675,1085493417432424617),(679,633901773121683409897084174496),(680,1080994217999302828),(681,1135039063399170237),(682,1135037413527748780),(686,1387155418836820021),(691,1153045214430617793),(692,9445872500154369171649),(695,131407076245678),(697,34156213174251582665654304),(698,123625283051928447866822660),(699,34155954856764911877791785),(700,1031441426616492201),(714,16643530785),(720,14647106643980540108804),(722,9445872497404247654562),(733,9335174030108284944436),(734,9445872513347166314664),(743,11437373169107428777991),(744,136350784438409),(745,1945743061351325727),(762,1139534415548391612),(763,9335174030110769184968),(765,1787965337157812228),(767,1823994134176776196),(768,626465669999495538111417467012),(769,1139547060267884750),(770,10920927390935567114248),(771,1445681871416770596),(772,31133308234815862091358230),(773,9150634525732254580777),(774,1445717610041311280),(777,508954591950872584),(778,15939599230480971186214),(779,1139543211977121952),(780,15237519568272670400574),(781,70126110207819734737518663),(783,8458527442285725207711897794977828),(785,3514653),(786,3547421),(787,3383583),(789,3514655),(790,3547423),(791,3456759802112509794809503356636015011421011972),(792,3252517),(793,115465624150921100168577086),(795,277332120402588641210264829996),(797,32038969464754120205443078),(799,3481897),(800,945823066384058867567972327468),(801,3547433),(802,14942340130748496445506),(804,1783483730447679532),(805,1819512527466643500),(806,1842030525603495980),(807,262470492295739760873408970758),(810,8707908163810620702888),(811,3449141),(814,3547445),(815,1400645875143065608),(817,51509734987504993514517775320814526485),(820,3547447),(821,3187015),(827,3547457),(828,756685010740740136),(830,1139537711398125655),(831,1026900988382969956),(832,1013429776952729733),(835,34155954825245761330094088),(836,3481929),(837,250083535267882063511752671273),(838,900800198816596040),(839,11363649245956488470569),(840,14610298737421724516418),(841,954843394345042004),(842,864771401797632064),(843,138548264091780),(845,9150657044827889516646),(846,3449173),(848,3514709),(850,9150625502586591281192),(852,47522051017484428944849675546907557905),(854,77380587377129060528570528),(856,1080944183911415920),(857,963850593599782998),(858,819735405523927094),(863,77380587588826834210037969),(864,1035908187637710950),(866,1008926177124515936),(868,3514711),(869,3449189),(870,3481957),(873,2941225),(875,3449191),(876,3481959),(879,9445872508951536083157),(880,436899197338763296),(882,5192923287328272520182489311256617),(883,139102919499972),(884,9335137992515241042082),(888,3481969),(889,810728206269186100),(890,9335065917328211648672),(892,11474338740137988890665),(893,77380144848956864553672879),(895,3468280653922062196768),(896,11806208975238779502623),(897,9335137974922786513058),(898,3468280652822214918176),(900,1860038328989499414),(901,136354073264332),(908,136905372475561),(909,1085493419378811013),(911,13577312605486631624745),(912,887309742778802308),(918,9335137974922383736977),(922,1585320400316342304),(928,4058720597062372016160),(929,80273342496798),(933,1441187617906696224),(934,1441187618040913952),(936,51682885427231),(937,5192774760215999110610611526664224),(943,92919471177861),(944,139101174259764),(945,77380144848956866029813934),(946,77378373722803669688402065),(948,136351724003460),(949,508963389050642505),(952,15237519568273140015145),(954,9445872500153832145056),(956,1153054010859307153),(960,1153027619291398205),(962,1153027618216845361),(964,77380587444692400922181777),(967,1616859344019447902),(969,99515802632276),(971,30528992813381748808515604),(976,15237474523479364083743),(977,1724912745834758166),(990,6247244631740855145399419461246982),(992,125906229469332),(997,141304224686144),(999,3578961118363849736228),(1000,13134536697925339521029),(1001,72544035579977141976752192),(1005,1441205211435089980),(1006,9445872508401713119436),(1014,1657386791655301168),(1018,7933032307332180639879),(1023,31133566480215799031472148),(1027,1612356293946564646),(1031,108312633966725),(1040,51509734935509093791522631834990166022),(1041,13577312605488510509093),(1042,9445818456959444811983),(1043,123709488226439),(1044,29318849481640505531318292),(1045,77380587588831782213746901),(1047,136349240836228),(1048,15034212557),(1056,14094924823110016024614),(1065,13208377720165559361609),(1073,1010265461698437987236542169120),(1086,87970997739655),(1091,124825391327875845084078121),(1104,1441187618913443871),(1107,1540282755446382614),(1108,210013029818430),(1109,3416421),(1110,3023205),(1111,3383639),(1113,3383607),(1114,1720442135448969278),(1115,12483518613),(1116,14094708639879789994006),(1118,1540282755446104086),(1120,12987016787981905879113),(1121,3383679),(1123,1135000021944164437),(1124,1013428127551529110),(1125,1026937826519195816),(1127,194071185047614),(1130,141303955062848),(1134,14765695157),(1135,140754200109225),(1138,176478999003198),(1139,9335174021312259989666),(1143,106113677393950),(1148,4501428928088392564768),(1150,1855536379099480096),(1151,64987179143083960426365063),(1152,8560320691077555593380),(1154,4058720593214215479327),(1155,13134536690778379984932),(1156,3416405),(1160,3514721),(1161,117108055801989),(1162,1445708813008764960),(1166,136902083084342),(1167,16644890678),(1168,14094852763866106617878),(1172,999917328266346631),(1173,1720442134173589559),(1175,4058707070319363227680),(1176,4501500985682430394400),(1179,140754200436937),(1180,76473118411307575420452996),(1182,9445818456959310438560),(1183,900801844728102964),(1184,1724940787072729168),(1186,136349441753140),(1189,138548465008692),(1190,1080945831702069300),(1191,262470492037476332793191841836),(1192,117110606307475),(1194,7933005284632488460420),(1197,2292187139941215097370564656316460),(1198,3449175),(1199,520010609593181159958193216609740877234207),(1201,29319919473864323361013792),(1202,1720437186975481918),(1205,3416373),(1206,9445872508950931939516),(1207,15237433991081509568534),(1215,29319845709414273399390228),(1216,963858837386477632),(1217,8892375584755768656008),(1219,127554691555400),(1220,1153060607592603709),(1221,1031448024156020871),(1222,3383655),(1223,1607841698397339686),(1224,210013029883966),(1225,77380587593335931865440464),(1226,210013029646387),(1227,9445872500154973159629),(1228,136904633532470),(1229,4169459608299785142320),(1230,9445746390018014355616),(1232,139104932995273),(1233,14094852755069543628822),(1234,14429905059),(1235,1855545176266473552),(1236,2398346975799809458208),(1237,1441205211435073591),(1238,2398346975800010735636),(1239,9482747967847440818229),(1240,12986944728738600452113),(1241,110511657238673),(1242,1396151622304153638),(1243,10957658747848140128288),(1246,3578961114515559039014),(1249,1387154318989631508),(1250,1044931881915957383),(1251,12987016787982040137801),(1252,1441205211434975263),(1253,3449161),(1254,29319919473868721810046984),(1255,29319919473868721944264712),(1256,423372453793161254),(1259,108210298332287599078989862),(1260,9298240004618901356740),(1261,1139514621721690274),(1262,3449129),(1264,1387141674270367780),(1265,139103322153141),(1268,1049450876786745509),(1269,1589804757013643302),(1272,1396149973036736550),(1273,13134545706772720951337),(1276,1396151622304178214),(1277,1531277205324841013),(1280,29319919527907518889558048),(1284,19647332235247982129479712),(1285,19647332235247982129446932),(1292,14362091615),(1293,126037453485803870320500809),(1295,262466865186185465618499887131),(1298,77380587534764394274947232),(1301,12101519022650443767878),(1302,11806353092076256960529),(1304,31133566403654604560826376),(1305,12148121748),(1314,1400679964164792358),(1320,29319919505397767626555414),(1321,1031445275242299525),(1328,1585320401457348639),(1329,110512261300372),(1330,15643230826159879274527),(1331,138551351550127),(1332,3468379745758382317590),(1334,15369412741),(1336,12544240884268099248148),(1337,77380587377132908953485472),(1339,1612349146651058246),(1341,77378373754332164943773841),(1342,9445872513349582291125),(1343,1153060604975915181),(1344,1720442135448969310),(1345,33551491928950896100589612),(1350,1026924081684324520),(1351,9445818456959310102673),(1352,63472786966907651102848931733105393708),(1353,1612345297018077222),(1354,9445602264932722991264),(1357,12148015237),(1358,9445872500153832251552),(1361,8560320682280120287364),(1363,1612356294147891270),(1364,12987503176741796053024),(1366,140754467790909),(1367,9445818456958974943392),(1368,16913186911),(1369,10738647173),(1370,140754200436967),(1374,17614319690372888063741565640026431525),(1375,7047444454062500708488),(1376,1153060609002873020),(1377,1080990368634101844),(1378,14295793845),(1381,1013430327111630998),(1385,1080963973643952151),(1386,255046177048793809617839972374),(1387,117659959222405),(1388,77380144848943670346776751),(1390,279805581928377254618262143007),(1391,115465624466195064988426334),(1392,96718234826097955610812433),(1396,959377233696587923),(1397,1135039057156775977),(1398,8855391997672062066729),(1401,139103322153108),(1403,1139516821281816738),(1404,9445602261084432236694),(1405,117107921592453),(1406,14295498885),(1408,138550679625751),(1409,139101174407316),(1412,136905372737737),(1413,12101573072442572177416),(1414,126037453485803870320500804),(1415,9445872508401712857269),(1416,116553870204983),(1417,13208377720165559099433),(1418,210013231210558),(1420,13208364209366676987945),(1422,11806425149670160670752),(1426,34155954870289456265691158),(1427,193520556793888),(1429,29319919527918514005606420),(1431,8892375602350102446216),(1432,1720435537305067551),(1433,7674777890300112208007),(1434,139102516781257),(1435,1612350795918647366),(1436,1396183508611162150),(1438,1950094376470724646),(1441,210014908588079),(1443,495449289687171103),(1445,13208364209366677250121),(1446,195720251220004),(1447,1139542110049312935),(1449,11437229051170506792998),(1450,1612345298024325127),(1452,1157533419083047045),(1453,1603340847884836932),(1455,139101174407332),(1457,210013029621815),(1459,623994323909329221329681359012),(1461,463918595878543422),(1463,108312969494662),(1464,9445872501801958678696),(1466,1026940575633997924),(1467,117108727005331),(1468,118207567093831),(1470,210014103388219),(1471,1135030266031153300),(1472,65894390187793823386845316),(1474,981902380337037398),(1477,4169428086951623770150),(1478,136353669718109),(1479,138553499295951),(1480,116560313360519),(1482,1026937826451816580),(1484,70126110207819738898407560),(1485,1153060609002537133),(1487,2941239),(1488,14610298741271156064322),(1491,31133566412661804285370376),(1493,19647332235249081641074710),(1494,13614134027244725207072),(1495,8560226109437932347527),(1496,70126110207819738898301060),(1501,4058707070318423572511),(1502,1067478469435760772),(1504,11437445232199360462895),(1505,11437445226701466550279),(1507,125908377215123),(1508,136905372541121),(1509,106389051217826614702506001),(1511,9445746397715132653728),(1512,110513066606725),(1514,1139543212715417820),(1516,1153060609002873052),(1517,64080447947945132722143376),(1518,9335137974922383736992),(1520,255044968012293734397047472136),(1521,29319919527919614859411478),(1522,1544796801508089926),(1524,99516540919941),(1525,14093821435703349223455),(1526,34156213124709237045723168),(1528,10738630791),(1529,13134590742770001485897),(1530,1026920232118288516),(1531,1157562007659872340),(1536,117110136447109),(1538,12618036868861838041110),(1539,4501442454832206561312),(1542,139104932995241),(1543,33249260510085932839911446),(1545,125908847075529),(1548,1855527031841275912),(1550,197370525368382),(1552,1603340847884836900),(1553,1396163716931960851),(1554,1387141674270367764),(1555,1396151622304153622),(1557,14765695109),(1559,110511657238663),(1560,14295867540),(1561,12654903331561725681686),(1562,8560329692229227577479),(1564,110513200824455),(1568,1441205211435032629),(1569,67),(1572,1013392389262344213),(1573,139103322153156),(1574,110512261218452),(1577,125908377215124),(1580,11806208975237504303121),(1581,9445746397715132317841),(1582,136904768757953),(1583,118209648001171),(1584,14295670948),(1585,1153027619291398207),(1587,1080994217999245484),(1588,11806353092075787255839),(1590,13221675141),(1591,139102516682933),(1592,1139543212447015076),(1593,34156213174253781957345348),(1594,140754200436965),(1595,96716463925156081215733777),(1596,12684845202),(1597,1616828004045307942),(1599,1139534415682830529),(1600,123708011348104),(1601,125906229469331),(1602,118209647952019),(1603,1139534415481462938),(1604,1441187618577842207),(1606,136353803935839),(1607,1396151622304178198),(1608,981901280825409620),(1609,1720563079982800927),(1610,13577312605486161862673),(1611,117660966109317),(1612,959376683940782227),(1613,14295728309),(1614,118211795378312),(1615,792726454291046533),(1616,14295793811),(1617,12986944728737324982289),(1620,252559716987521837668862312452),(1623,13134536697925339783204),(1627,3579060210200840953878),(1629,13577312605487772540976),(1631,262470492037476332790507159556),(1635,11363649242107862130708),(1637,1153045214430625985),(1640,954875284611965088),(1641,120960574890117),(1644,10738622600),(1647,11437445230550093045801),(1648,2150158273491163044391432973639684),(1650,1135017616814973060),(1652,1013427027099844741),(1653,140754200338633),(1654,16913473590),(1658,3800484172986658979881),(1660,139103322153093),(1661,1040457421158686884),(1664,15237474527328594370622),(1665,11843273617766036873278),(1667,1044949476249747601),(1668,11363464594523139940357),(1669,107598198429891477224464425),(1673,1387137825308483604),(1674,1139534413736353968),(1680,13208364209364596613161),(1681,1134990129024237622),(1686,1035947774888738918),(1692,1603338098971279396),(1693,92919471177873),(1694,4543769844176793034921651578470536),(1695,11363649248705133297709),(1696,792729753027379335),(1698,69218419633349396719222920),(1700,58337533773424132162338951),(1701,596741507091464576815783280772),(1702,1720442135448633391),(1703,70126184003803232857030790),(1706,1044962118283944007),(1714,16643792929),(1715,12617949205),(1716,16643530815),(1719,136345280765975),(1721,1139543212245655772),(1723,9335083936124767641762),(1724,136905372795105),(1725,136905372737705),(1727,16913473638),(1728,138549807693961),(1731,1035927981732978822),(1732,70126183859670450447646854),(1733,9150404762425725722646),(1734,1657439573716639854),(1739,9445602257236141539471),(1742,11363937476332505939988),(1744,140754200338601),(1749,16644497510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695528 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c0578d650969 0x220424880ad0faa 0x10c405889b0802 0xc01f852d0f6e) (w 0x17ca01fc84510ea 0x244418d404398de 0x196432d86890d9a 0x198a045c4910ca6)) (q (w 0x77c66386c30cd2 0x1fc4130808b010e 0x224c41688750b5e 0x22043ea81631136) (w 0x21143db80030086 0x16dc5484043807e 0x19dc461874d0c82 0x1adc194834f010f))) (q (q (w 0x12d44e689cf0d86 0x21c35b408b8922 0x13dc17b40878d86 0x35c3ab40ad8e9a) (w 0xf4c056866d115e 0x21c26d8b270c8a 0x57c04583f107ee 0x1edc09f849102ca)) (q (w 0x2be41688931102 0x12d4593822501c5 0x24440dd86050e6a 0x19c433a88c313ba) (w 0x2b2067c13f0cda 0x21c593864507a6 0x124404583f107ee 0x2bc067874b027e)))) (q (q (q (w 0x1edc4408893105a 0x30ca043c13f0922 0xab432483d50b42 0x1d2c05682f70bfe) (w 0x22e09f84910e9a 0x83448885a109b5 0x1fc4045866d0cea 0x16c02b8d690b5e)) (q (w 0x224c41684eb010e 0xc09f84910f6e 0x10c2b887cb108a 0x257a01fc875007e) (w 0x169c01f40439322 0x126c1bf803f8006 0xe001803f0956 0x2dac541832906f5))) (q (q (w 0xd4c5b188a90bb2 0x340436386830ed6 0xca41978ce0807f 0x1b5c5a5856306f6) (w 0x1b1c69f803f0e1e 0x1dac68086530d06 0x124416a815d00b2 0xfe265835304c2)) (q (w 0x10e202bc0711225 0xacc01e40599386 0x22e0c18186810f 0x2b643b85e91139) (w 0x2be159803d0e79 0x18fc0da815b09c5 0x35e000889e819f 0x31e206ec2191529))))) (q (q (q (q (w 0x38e2e380b18162 0xe6c1d080a30849 0x1074609826e821f 0x215c087c47b021e) (w 0xa8c45b81008233 0x38c22d83850b8e 0x38e23d84c1190e 0xaa429d860d05f9)) (q (w 0x219411e85c70b86 0xfbc262812d01c6 0x11ec260841d0002 0x12ac0718980823b) (w 0x408e847b098a 0x4740718724823b 0x423d84c1083e 0x116c006836c81c7))) (q (q (w 0x171c15180b10222 0x170c2c285b4801b 0x16b4006411190ce 0x1094088800d990e) (w 0xe84000814501c6 0x11ec26084c50736 0x11ec1d0800c81c7 0x44615188b6801b)) (q (w 0x47623d8af308ce 0x257438988a908b1 0xd4c09386290c56 0x41c17084a101be) (w 0x169c23387e1109e 0x212441a88570b56 0x342e3811d0e8e 0x38c23d84c5025a)))) (q (q (q (w 0x1e9c1368672801b 0x1fec626823d05fa 0x44463f8723025a 0xfbc26284670162) (w 0x38c20f810f10aa 0xaa4260800d083a 0x11ec2e1853b0b8e 0x2c62f3800d8946)) (q (w 0x38e2a582c30b95 0x2c605885ab10cd 0x1e5408c876515ed 0xb0c0a385ab0992) (w 0x179c05880010b8e 0xbac01840b188f6 0x1dda018c5e710ae 0xc42083c77b0002))) (q (q (w 0x2d7c160817705ce 0x4464558b5a821f 0x164a08cc32b16b5 0x12945e7411d87ce) (w 0x4ae4d2877a823f 0x53624085ab10ad 0x2bdc57c80ef10cd 0x51c2d585e70a9e)) (q (w 0x534000812b0002 0x53600a80d08257 0x3bc08f80ff1566 0x44334151828e) (w 0x16ac0c3c85702eb 0x12040588a9d02a2 0x51c2f3812b144a 0x336400480d08257)))))) (q (q (q (q (q (w 0x1e45318a730dea 0x51c2f384810256 0x42d88b848257 0x2c1908c4b1922) (w 0x4ac0a783a9002a 0x2c42f38c39153a 0x3bc254412b828e 0x10943ba8af715f2)) (q (w 0x179c262814f0992 0x1ba409581470162 0x464840b18292 0x26940834151970a) (w 0xc2058c0b1032b 0x4ac2d580b1086a 0x2c62d581748063 0x654539810f0761))) (q (q (w 0x51c2f380310902 0x19f4343884e821f 0x1e9c576872300ba 0x5d6000883510aa) (w 0x43c0ba80b11091 0x1ba42f38a730292 0x4ac0188481032a 0x2f6a058c4ab028e)) (q (w 0x52408780b101de 0xc4240819514e6 0xc62f381470256 0x2c6068807b0209) (w 0x222c3f887ff1101 0x14ac27287b70faa 0x213c67a87e0821f 0x21343d38aed0f8a)))) (q (q (q (w 0xcc272810f0257 0x1f520a4c52b016a 0x1394095810f017e 0x14ac0a481050052) (w 0x2c40058aaf0b5a 0x33445ed80ed01d2 0x51c01885e70b52 0x170a058c47b0906)) (q (w 0x332c648810f877a 0x51c26284a3029e 0x2fc612412b8bce 0x16a4087870a8293) (w 0x1314251814f1996 0x2c40bac5e7028e 0x83e2088602832b 0x51c26384a50c05))) (q (q (w 0x2c2110c5e70b52 0x5d421a85a9041e 0x652058c1750442 0x12040f284a518b6) (w 0x5d605881470bce 0x1a0464880110c01 0xee421241958836 0x128c0ca812b0c2e)) (q (w 0x5d466584c5029e 0x2c60a385e70162 0x97430184a518b5 0x2b0418885c7042a) (w 0x34541d882c114fe 0x179c2d481470162 0x106c64f80828163 0x2bdc3c486ad157e))))) (q (q (q (q (w 0xc4c00b81050586 0x2541298073062a 0x5200bc1470bce 0x34407a836d1596) (w 0xbac6a581091722 0x3740ee81d30dea 0x179c1208313043e 0x53204ac1470162)) (q (w 0x1094665848108f6 0x5c0a386f5012a 0x332a04ac5e70162 0x179c04a8483021e) (w 0x2fc4b58c24812b 0x98414786930cc2 0x3a435a86f315e6 0x25407f8bf101a6))) (q (q (w 0xc5415486f50062 0x179c12083130596 0x1d7a04ac1470162 0x90406e8095193e) (w 0x25605881470bce 0x16a43ba879515ed 0x25438581470bce 0x2562f3800d0b52)) (q (w 0x142c2ff842d0155 0x15fc37b8625040a 0x6340c785c50a76 0x34c2d6888b0ab2) (w 0x4bc44d889308b6 0x14ec2ac857e8157 0x34667d85c51116 0x2ac06881290529)))) (q (q (q (w 0x1cc43ab889b04c2 0x34c04d88570fe2 0xc43ea82cb08b6 0xf2c00b86f50b52) (w 0x53c2408cd108d2 0xc54111831107de 0x2abc1cb80b102aa 0x12940a384c707ba)) (q (w 0xcc05a85e7012a 0x2bdc1cf80190ebe 0x116c07480ed0162 0x51c2f384c707ba) (w 0x71a00bc095094a 0x1d7c019824101ba 0x1e541cf801700de 0xf7422d80ed01d2))) (q (q (w 0x2c404a84a5098e 0x5e2f385a9028e 0x47c0068a9d0e15 0x179c2d48147002e) (w 0x2561f68090802f 0x2ae0eb81dd04b9 0x2c63f180010fc1 0x8dc02e89b70375)) (q (w 0x37611c8bba81a3 0x3d62c084050e4d 0x41a084c50f1545 0xb22083c1ff0b52) (w 0x43e0f0815703aa 0x7246c4807304bd 0x5640ab800f03aa 0x84654411f83b6))))))) (q (q (q (q (q (q (w 0x337c5cf831e8257 0x35ec01f877e829b 0x1db416a814d0eba 0x16ac35a414f8f16) (w 0x3c004801302eb 0x24dc2ee8798832b 0x1e4a0a7c14f0ee6 0x3c141810f0002)) (q (w 0x43e2d4877b02ae 0x1dec34a814f0329 0x3c08786f30b52 0x1e1a0a7c0130012) (w 0x1e540a781bb8b4e 0x138c2a28798829f 0x55c0a787830a1e 0xfc33f414f8f2a))) (q (q (w 0x148428b877f0d1a 0x13ac3c5811f020e 0x1e6414485a90ef6 0x1bcc3b68695032a) (w 0x240078795021e 0x70201fc14f0026 0x199433486d90e2a 0xfc33c818919be)) (q (w 0x1a542ac819505aa 0x24007810f0de6 0x1e540a787910026 0x318201fc7950376) (w 0x30c41a4410782ae 0x63c1ab84f4821f 0x53e2f08798823f 0x55e1b88521130d)))) (q (q (q (w 0x19a43bd86c90ba5 0x19e466f85a90cce 0xb8400780090026 0x53e0a7803e8377) (w 0x19fc3c88be508ad 0x147406f84a106a6 0x16a42da877b0a2e 0x6ec0ab868d029e)) (q (w 0x1cdc00780090026 0x3c0098009105e 0x55e1ee836c829f 0x4c0a78195105d) (w 0x1e620a7c00f0012 0x53e01f814f0ec2 0x1b020cac0230d81 0x169c3ca41bb829e))) (q (q (w 0x2df20e4c14f0f0e 0x12fc32c41d585b6 0x237a0edc2610ca6 0xb842bb41e18bda) (w 0x3c00481ba841f 0x4c43a140098026 0x6ee2d4882e8027 0xd7a10fc5a90e15)) (q (w 0x1b6430a42218cd6 0x1e8a112c6650cd2 0x54434b422d84c2 0xe941cc839f0376) (w 0x9840ba425d8392 0x2c4c35a4175998e 0x26342d385ab0d82 0x24e20bac1750ca6))))) (q (q (q (q (w 0x1a5c0ba8b750a2a 0xc8412e8447016a 0xe641cf81ab04d6 0xcd441781c9074a) (w 0x7241cc839f074a 0x148403c838e82eb 0xc840ba86790e16 0xe7c1d283350646)) (q (w 0x5420bac1c90732 0x6ec1908697158a 0x7241cc839f074a 0x6520bac1750de6) (w 0x6ec5c281750b4e 0x7241d28399073e 0x2e14000869682eb 0xe941cc839f0376))) (q (q (w 0x312c36241958392 0xc841d2869702ea 0x1a4c0e48399073e 0x111a0bac82f032a) (w 0x32435941958196 0x18c35941bb8186 0x1bc359425d80da 0x27a4223425f80ce)) (q (w 0x241c21b42639862 0x2b12136c9091156 0x7ec3b1410f821e 0xa9a0f9c1d303e6) (w 0x116a137c18906a6 0x31d214ec3e707d6 0xcfc0ca42a78bd2 0x27cc0c4898e832b)))) (q (q (q (w 0xcbc0ed42c98996 0x77e13081df0592 0x115436c8a9308b1 0x12843dc818914ca) (w 0x220a164c35301be 0x252c36b87c110a6 0x96418c870f0fae 0xb641648d7b113a)) (q (w 0x9660ff88471afe 0x30ac22384bd101d 0x7fc12c8cec859b 0x156411e892e84b3) (w 0x169c584888d113a 0x2ac439982d504b2 0x51c0a2880d0eb2 0x113421a81ff025a))) (q (q (w 0x6e43698d2084b3 0xa9c44e8aeb0ab2 0xd4c0c4825b1106 0x1ee442385a7111a) (w 0x1a5c6c0806900c6 0x2acc02a80c51296 0x7fc12c810301fe 0x33ac4414259886a)) (q (w 0xb2414788470df2 0x96e17082610f72 0x1b6436487110119 0xd4c42985590db6) (w 0x35ec4238883113a 0xb8412d81e11b42 0x223406987591562 0x16a443485a704b2)))))) (q (q (q (q (q (w 0x252c255880d11aa 0x1d62046c1ff086a 0xb541308a0b0262 0x252c04682b3016a) (w 0x21a2046c1ff086a 0x220c44687b9029a 0x2ad46bd85a9108e 0x22740568937054e)) (q (w 0x1d620f0c1ff0956 0x7842d488690632 0x7fc2d3888d05aa 0x237a0f0c1ff19da) (w 0x30041a48a63097a 0x1f046188445158a 0x7fc0f0894b0fae 0x33c33942c9886a))) (q (q (w 0x2fd40c482d505ea 0x22343f982a90aa6 0xa042d98c31059a 0x10d44a585a70b56) (w 0xc0c05682390bd2 0x1ee425581e10fae 0x1f5a056c1ff0592 0x145c141875904b6)) (q (w 0x34c1c38b9504c6 0x964223888d1902 0x1fcc57e85a7011a 0x16ac62e814710d2) (w 0x2b440688d50b52 0x3162046c4ab03fe 0xf7c21340ad826a 0x2e041b0800a819f)))) (q (q (q (w 0x96660e8b1883c3 0xe4a12dc145151d 0x287c09342c98776 0xb3e16a8b8a859b) (w 0x19a40c48b3904b1 0xeda12ccb190dba 0xb5412c42d185aa 0x16ac3a887ba85af)) (q (w 0x1cec2d487c70942 0x253c193843685d7 0x230c45a8b7d0b36 0x8ac35c86b71212) (w 0x1b845f684b7046a 0x10042ac8741092a 0xbf63188ba085df 0xbfe33486d713ad))) (q (q (w 0x26c2182c24b02fd 0x99c0454319880e 0x6dc14585d68117 0x1c5417f870e8637) (w 0x17ac55a42ff8baa 0x92457b8ac08653 0x263446186328493 0x2d545e1432f8ab2)) (q (w 0x125c16c85d8866b 0x9262f28248869f 0x12b21abc1e108b5 0x20a1adc49507e2) (w 0xf1c35b41fd83fa 0x73418281ca86bf 0xdb61708740860b 0x2bea1b7c64f086d))))) (q (q (q (q (w 0x44437643738196 0x82e105864a8223 0x15f21bbc2d51459 0x54a088c5590222) (w 0x5d435841538922 0x5dc162828482eb 0x314065839e82ef 0xdee163874686f3)) (q (w 0x35da0f2c48103c9 0xf8c473437f8392 0x5be0e4816e870b 0x2b02012c5190049) (w 0x17942d243a98bca 0x5660ac86ac875b 0x79a1d8c5310c6d 0x179418041e784c2))) (q (q (w 0xd0600783408603 0x43a012c0250561 0xcac136410f819a 0x816097820484db) (w 0x2f2021cb4d0085 0x2c0ba40bd827e 0xdb624b836c8563 0xece42e80011099)) (q (w 0xa1a0dacb530369 0x6c3cb42878192 0x27840db81db003e 0x132c13081890412) (w 0x4423401b82c6 0x4ec62c43b7906a 0xf4e0a28d3a877b 0x29a21eac2b31755)))) (q (q (q (w 0x1d643f98b0105c2 0x16a44348ab10b56 0xf8e04683d990b2 0x2cba1f3c55904b1) (w 0x11e460943eb933a 0xffe1f1889e87e3 0x227a208c2891601 0x3392216c88d0b4e)) (q (w 0x1824423443780e2 0x112621684110f72 0x20345e488411139 0x227c3dc81890892) (w 0x1b2438986ab0db2 0x32dc2168411114e 0x12441ff88770822 0x227a208c3ff10ee))) (q (q (w 0x231c20887f30b56 0x39c6914411912e 0x108412b85908893 0x15545c7856f0296) (w 0x43c61888dd14c6 0x3184533816d02e2 0x6f428e87c10502 0x237a12bc5a707c6)) (q (w 0x121c42344558be2 0x4fc12b889d08aa 0x6f42d3880d111a 0x104442c83e310ee) (w 0x78a22ac89f04af 0x254451982a314ce 0xc2464d44578166 0x227c18180ff08cf)))))))) (q (q (q (q (q (q (q (w 0x11de22a841110b2 0x115444f84670605 0x1fca233c41110b2 0x2fc434b44498892) (w 0x35fa23ccae917a2 0x17ac44e84910ed6 0x211c44f830311aa 0x2164176846708f2)) (q (w 0x742233c4550822 0x112446e875908d2 0x21dc07f810506e6 0x227c208885907c6) (w 0x1b4031869683a3 0xd961b28d0688f3 0x121e07680e90d2d 0x19b445082a90501))) (q (q (w 0xb4e16982931166 0x34c16981890859 0x21a422a87b90eb2 0x2032169c449090e) (w 0x121c434846703a2 0x33407f810506e6 0xffe1ff887683a3 0x4046268ae9086d)) (q (w 0x11e40a5442d819a 0x12ac3cc82ed08ae 0x33408081d107fe 0x1ec2308046886f) (w 0x2374562802b16fe 0x12ac0a1847710d2 0x33408081d107fe 0x1ec21b880c80f7)))) (q (q (q (w 0x3604080407b885a 0x10b403d80cd1932 0x31845b7844680f7 0x3343f980e701d6) (w 0xdc14141d180f6 0x1ec0668ac5090e 0x10b456b82d2885b 0xa2403d80cd101a)) (q (w 0xc0c44f41d183a2 0x21a4562848716b2 0x1ec06681d108ce 0x10b412b886880f7) (w 0x1ee066807b113e 0x21a40e8c5a9113d 0x1ee03d88590822 0x20a12bc0ed185d))) (q (q (w 0xb8445c42d3877e 0x10b650c84b0877f 0x10a21bc511068d 0x26ca224c8ab1186) (w 0xda45d744558286 0xf5e2cf83d686d3 0xb6409c8497180d 0x19d4488815288af)) (q (w 0x8041e441538cda 0x253c22e8d4c8403 0xbae17587d48793 0x292025c3e90095) (w 0x74c1238abf05a6 0x2d450c8b2a848f 0x33442484730596 0xb4e42d87490266))))) (q (q (q (q (w 0xb4e169838500f5 0xb4c53d85e100f5 0xc42169c77b0286 0x942233c2c10bc2) (w 0x1bd4128c249151a 0x11de0a382c11a2a 0x94612a82c104a1 0x4b41658d671655)) (q (w 0x11dc42d83151432 0x17941608251061e 0xc0c43344798ef6 0x11a42f284791092) (w 0x11e616085e50b8e 0x11e4243cc0d10cd 0x126e2f1899288f3 0x60c33486430369))) (q (q (w 0x6d618085c48307 0xc0623d84831709 0x216a254c2c105d5 0x259443485df1432) (w 0xe4225ec2d50e22 0x6041a681cd1b1a 0x1b6437884f1166e 0x1e446f8521097a)) (q (w 0x156416a82590f52 0xb6c14f44bd8996 0x265a133c5b904ce 0x7bc22e429f8bc6) (w 0x2a9c54041ef9152 0x33e40628174897f 0x9a404544c195e6 0x88c3c0801a8117)))) (q (q (q (w 0x1be44f8426999ea 0x6c154830f0596 0x13560c48cf50446 0x16f442344db8f4a) (w 0xca441e84db05d6 0x16d4287883b0a3a 0x210c2d587df0bd6 0x1ed426a88888653)) (q (w 0x33ac46f850910fe 0x227226acbc90b6a 0x2f243f784d50bc2 0x29f458744d58652) (w 0x227426dc2c10bc2 0xca45e484d505d6 0x104442c43298b56 0x94418a44d590d2))) (q (q (w 0xc944f944e78582 0x86610c81a889e3 0x12445f1859b180d 0x317c12b817489eb) (w 0xd8c1c444f997a2 0x30c0748c4c8a13 0x14a6194889a8a4f 0xbaa296c49714c1)) (q (w 0xf8c43b452f80f6 0x14de000885a8a67 0x10422a5c8cf0961 0x25ac30f44118002) (w 0xb0403d454f82c6 0xacc01e874880f7 0xb0616c80d0807b 0x20321f5c41d07d5)))))) (q (q (q (q (q (w 0xa122a9c5eb0bba 0x58c3cb40c7818e 0x2dc072455584c2 0x863e78a0b0042) (w 0x20a2072cc5d10b5 0x5d22b7c0bf135e 0x14dc425457f81da 0xa3c04582928a6f)) (q (w 0x1322045c2890136 0x1ef2149c4810d7e 0x19a432e81830b9e 0x58c13082890136) (w 0xa0614082ea8307 0x9b61fd826d0d09 0x125c1708133180d 0x4001884c87f7))) (q (q (w 0xdee1bd88488b0f 0x160c26983fd1579 0x24ac5b184fd0b32 0x230c45586f1162a) (w 0x19cc29885610abe 0xbec497866d0cde 0xb5411c82890136 0x20a2c1c13f0a63)) (q (w 0x20e05280a103ea 0x28600a80110561 0x1ff20fac55f0e81 0x282158c7fb0002) (w 0x20da2c4c47d090a 0x7fc2d488350002 0x177c46f85a587c6 0x16a415845b387c6)))) (q (q (q (w 0x17841ec45bd901a 0x10ca1ecc5bd11be 0x10ce11a853f02ce 0x12f22deca4513f1) (w 0x16a42d580b10002 0x15c42d988df0be2 0x353a2e5c3d905da 0x7cc27145cd867e)) (q (w 0x174e2d3850f0caa 0x176a2ebc5a90f51 0xe6c3ee45db9506 0x1ce416385d68bf3) (w 0x27c22ebc5ab0f3a 0xc0c17545fd8cd2 0xccc0b487968607 0x17e623e85f88667))) (q (q (w 0xc42300c55906d9 0x1fd2302c3130e06 0x175c3db460d86c2 0x14fc41184d28baf) (w 0x183e46e82ea89a7 0x160214fc419053d 0x181230ac5611686 0x1794071461f8bca)) (q (w 0x5b60b682ea81c7 0xbaa13fc27f05d5 0xae417542838506 0x33606682ea8573) (w 0xbaa142c28505d5 0x32417540c38186 0x5c60b882ea8193 0xbaa15ec2bd05d5))))) (q (q (q (q (w 0x5e4175417382e6 0x5ee135817a82f3 0xbaa0bfc26b02fd 0xb14175427d84fa) (w 0x18a656282ea858b 0xbaa318ca7f05d5 0x276c17546339466 0x18de54d82ea8c6b)) (q (w 0xbaa31ecb0f05d5 0x2c0c1754641961a 0x191e5a782ea8c87 0xbaa327cb7105d5) (w 0x278c1754651990a 0x198e64182ea8cab 0xbaa335cc6105d5 0x317c17541bd837a))) (q (q (w 0x19e65f482ea8ce3 0x2e4233dcc9905d5 0x29b4175468184d6 0x1a166a282ea8d07) (w 0xbaa343c26b1a95 0x2404175437f86fe 0xe161c282ea8d1b 0x46a0b7c16f05d5)) (q (w 0x326c175411b84d6 0xa8613582a08d27 0x19f200ec01d05d5 0x9ac19b467d84d6) (w 0x1a9e46582ea866f 0xbaa29cc53905d5 0x9ac084406180c2 0x41e08382ea8213)))) (q (q (q (w 0xbaa087c10f05d5 0x9ac18246ab97ea 0x5de0bb82ea860b 0xbaa143c28705d5) (w 0x139c17544f989f2 0x11de23b82ea89cf 0xbaa23cc47905d5 0xb4c17541bb8376)) (q (w 0x119e23382ea85a7 0xbaa063c0c705d5 0x149c175425184a2 0x1ee03d82ea8a4f) (w 0xbaa26dc4db05d5 0x9ac2e942eb9436 0x215c2d3884e84d7 0x24f421b83908ba7))) (q (q (w 0x10de0a3841d0bde 0x2082356c68117e1 0x25044b246b185b6 0x1314264848b07de) (w 0x2cc43a446bb8ab2 0x64c1558a088d7b 0x312413b419390c2 0x64c2ac86bd10b6)) (q (w 0x34c02081c702b6 0xb544fc8c8f0302 0x6ac46188b304c2 0xc4434419380e6) (w 0x43a442ab90b6 0x442f46bd8e8e 0x118c08a46bf8ba6 0x118e32f8290822b))))))) (q (q (q (q (q (q (w 0x1c2a32fc491078d 0x294a360c4610776 0x16b444546c58196 0x42369c5a90d93) (w 0x3b41b388c91596 0x3140a784430642 0x111419c86d319a6 0x14a629488088673)) (q (w 0x74619c848103a1 0x78623d848303c1 0xa9c41a831f0b0d 0x1e9c2d488491612) (w 0x1b942c343399af6 0x178c58482a7106a 0x1be44fc46e58f4e 0x35ec37246e98312))) (q (q (w 0x1ba43fd46e590ae 0x21343728849002e 0x215c6bd87a70236 0x265424587788237) (w 0xb541de89b50e46 0x1b6433b86690e22 0x11dc19c87fb0dba 0x35ec3d381890236)) (q (w 0x46e2f1877710ae 0x163a19cc4db10ad 0x303c0c08557066e 0xef606f8ad4866f) (w 0x2e2a23bc1450cf1 0x14ba33cc49705c2 0x16c443346e58c86 0x1bd63f886f38822)))) (q (q (q (w 0x1664b5890900b1 0x1bf655786030991 0x3f603480ed01f9 0x821eac26107a9) (w 0x864d48bab031e 0x111c01981fb02f5 0xf9a381c4e509c2 0x177c43443e785aa)) (q (w 0x22cc4fc82828e0f 0x1f8c0c481b90c72 0x8dc2d3885f0b56 0x118a31cc7a900aa) (w 0x62443282610476 0x1f8c153828301a6 0x18e43fe82ab054a 0x1bc12e87a90e4a))) (q (q (w 0x216c02a80270052 0x1e00385a710be 0xaac12ecad71565 0xa9625587fd1302) (w 0x16f2231c51709c9 0x1f8c2ac822f06ba 0xacc231885d0b56 0x2d401980350376)) (q (w 0x35ec43282a5000a 0x2b5a01ac5a710be 0xd41aec1010b56 0x118e2d587e2806b) (w 0xa9c4328239045e 0x118a117c0b50566 0x2124117885d0ffe 0xd7405a80cb0376))))) (q (q (q (q (w 0x217c15280350f52 0x28c201ac0050b4e 0xa0c42483d10656 0x217c2d587e3088e) (w 0xa401380550b4e 0x20dc03787a90056 0xd4003885d00e2 0x7c4f940078956)) (q (w 0x76c31f86cd036e 0x624159868f0cb2 0x217c3d483d108c6 0xf4a00fc85d0b4e) (w 0x19743928275016a 0x46408886d1047a 0x11ac21e40278656 0x2fc32d83330d42))) (q (q (w 0x11a418083cb0aba 0x218429d853d0b86 0x64c392402b84c2 0x88c11e82f10cba) (w 0x44401386d10d8e 0x63c0c6802b0232 0xcac2ac85bd0866 0x21a404685df1092)) (q (w 0x21942d587e304c2 0x132c00f85b31af6 0x219c2d3885f10ba 0x22d45be83aa803f) (w 0x8d41f983f91186 0x44463986c70456 0x1564265832b0232 0x21a42ef863c804f)))) (q (q (q (w 0x32ba015cd7b0552 0x1c940ad8c95115a 0x16cc26583d30506 0x21942d3885f0ab2) (w 0x4c410840359af6 0x2d43a488a1143e 0xc0410183cb006a 0x18f42e1863508d2)) (q (w 0x14f429f88690bbe 0x1dec43080270a76 0x21742d3885f102e 0xac6bd88650b66) (w 0x234424402785aa 0x1a9c5ca4027804e 0x1564432402b819a 0x169c42f85e904b2))) (q (q (w 0x19dc1118700806b 0x103c35185930e92 0x170c2348301087a 0x1c9433b8c768223) (w 0x132412d86d1025a 0x14ec2c285c10232 0x4c427441198552 0x164c3a488b30446)) (q (w 0xc042d1840f136a 0xaa408c85c30222 0x21940c482d50c9e 0xb5c2ab832b07ce) (w 0x20dc434885d0f52 0x16d41f388651612 0x212435580b5006a 0xb5401387a90056)))))) (q (q (q (q (q (w 0x217400385a710be 0x7e433801f08c6 0x1ea2013c38510d1 0x5a4235402b84d2) (w 0x47c21e827917e6 0x263434e86570d96 0xf2c102861d0c42 0x80c0fb84690602)) (q (w 0x1c9418a82a915ee 0x2fc66c8073038a 0x1ab43a4832b0d66 0x1564434808d1092) (w 0xac2d98d7b10ca 0x1dec430802704c2 0x1c2d3885f102e 0x1f8c2f6898110ba))) (q (q (w 0x7c3fe80e50556 0x6e200fc8670956 0x25ac31f82750f0a 0xb8466f86610cca) (w 0x1acc66c80550e92 0x21243568261017e 0x624434808d070a 0xaac0a385ed0fc6)) (q (w 0x1c25585a710be 0x201a003c7a910ce 0xbfc013c59d18f6 0x21942ac802b85aa) (w 0x16ac3f18189054e 0x201a01ac5a710be 0x39633282ff0db2 0x44616a89f90ab2)))) (q (q (q (w 0xd63fe80350f51 0x4660c482d505fd 0x219c00f80070069 0x145c38385b4800f) (w 0x1e433801f000e 0x3342da82630505 0x4fc16a82ee803f 0x169c42f881710c2)) (q (w 0x2194003885b006b 0x217208fc867090e 0x47c41b85cb06fe 0x10d443385a710be) (w 0x216c239848710ca 0x11cc42d411f800e 0xb542b74193800e 0x216c433883711be))) (q (q (w 0x47c01a8261000e 0x216c24388650326 0x21a43fe8867000e 0x1c01e885a806b) (w 0x35040b98b94807b 0x40412180f115ae 0x52c066867b04be 0x19ec00e825f020a)) (q (w 0x1dec1b8803d019a 0x212414487fd000e 0x217200ec869006a 0x20dc2908025097a) (w 0x21246068865003a 0x169c42f8869006a 0x118c00ec7fd10ce 0x2aa42e1403590ce))))) (q (q (q (q (w 0x24442bd853b0266 0x259438887130de2 0x169c42f85590802 0x216c50c88df106e) (w 0x17843a482e1000e 0x219c2d587e3006a 0xd46068864806b 0x9aa01ac86910ce)) (q (w 0x337c37c885d0a8a 0x1ea42d3885f08f2 0x47e43385e1006a 0x1564203823b1335) (w 0x6de2ee8c748327 0x1ff41bb843b0cd9 0x216c0c98865023e 0xd43d48189000e))) (q (q (w 0x6ee43385a710be 0xcac25886410d71 0x6dc424846910ba 0x24dc18185c7106e) (w 0x219438285dd0552 0x50c3fe82d1010e 0x62417081bb0e4a 0x1ea443385a710be)) (q (w 0x216c24b812d006a 0x6ee4338463000e 0x1ea424b80dd0ff9 0x169c42f8559006a) (w 0x376003885b10ce 0x6ee3a481bb10d1 0x29c206ec0dd0e91 0x1f6c05a866f1212)))) (q (q (q (w 0x18dc15486ab08e6 0x16ac3f1864f05aa 0xd418188490376 0x24dc0db885d106e) (w 0x219c01e88690bba 0xf6432800710b6 0x1c42d813f01b9 0x78a01ec03d05da)) (q (w 0xc5431882150156 0x119c23c84a905a6 0xd43bd86430bc2 0x219c01e87fd0376) (w 0xb2c30240ab90d2 0x17840dd877b023e 0x1ff443485ab0fc6 0x337a01ec867007a))) (q (q (w 0x1d2206ec18901ca 0x21942ac80dd05c2 0x217c2d587e3007a 0x219c01a87a90b4e) (w 0x60432f40358156 0x2ae0438756807b 0x2a2072c3bb0911 0x2eb42c040a988da)) (q (w 0x8ec08fc5590922 0x222c398813d036f 0xd43db88751136 0x105459980a08377) (w 0x304c19e83f108fe 0x6545e3817500d2 0x76e2068b32838b 0x392108c4ff1869))))))))) (q (q (q (q (q (q (q (q (w 0x116c1c5858908c2 0x1a407683670c1a 0x40c04e81cc81cb 0xeec0278051084e) (w 0x942bc838f171e 0x71407280690a32 0x304c0ca8bc702ea 0x16244ec4025867a)) (q (w 0xeec19e838307ba 0x162444f404f9826 0x85420681ba842b 0xfbc027838f0a2a) (w 0x394034821108d2 0x6545e38175038a 0x96012833d1826 0x13e203813d096d))) (q (q (w 0xe2c28a83630429 0x5d403480250726 0x304c0ca833d178e 0xe240348322804b) (w 0x1e408440e58726 0x724191882f071e 0x65419e8629178e 0x1a1a0ddc0250a22)) (q (w 0x1c0c2a388df0b16 0x2f1c0ca80e50c52 0x1a41c780510392 0x227c19e80250a22) (w 0xeec0dd801108fa 0x1444072840b1826 0x72419e8bc7032a 0x102c2844025804a)))) (q (q (q (w 0x105c02440e58022 0x62434d404981ca 0x1bec31a40e58302 0xb1c3ab41bb8b7e) (w 0x19603281da8423 0x76e45788c31241 0x22bc4c68a7708a1 0x856247855b06b2)) (q (w 0x2482115c64d10c5 0x22bc46184910ab2 0x96624b82dc845f 0xbd2022c0450321) (w 0x64611a857d03e2 0x25b211ac2b31359 0x17e4050425f8906 0x120401285670c2e))) (q (q (w 0x9a62f38147153a 0x51c2f386bb0ba5 0xa96000800684d7 0x1af429d82e104d5) (w 0xbb449e85290b86 0xa940a383710bce 0x8b44b2426b84d2 0x37c08d85290672)) (q (w 0x131c35e848b05c2 0x174c13581e50812 0x179c17682691092 0x5c152814706e2) (w 0x9a60ec830e845b 0x9ae4228c0510cd 0x1262155c5e70ad1 0x1c4410184d303aa))))) (q (q (q (q (w 0x1b6457b88ab0dd6 0x132c0aa86d5131a 0xa2404d84cf1696 0x5562ac83cb072e) (w 0x36842eb8b1101b9 0x21542ac8155109a 0x1ddc2e988510236 0xa9401a8187106a)) (q (w 0x8b42f38017028e 0x169c69641558556 0x46c2e941d58e16 0x35cc00142ab8002) (w 0x1c00081e50556 0x61a169c155045a 0xb4c0a38d7b0c2e 0xb5e251870a85a7))) (q (q (w 0x17d2169c01705a5 0x55400b82a503ca 0x1aec1278c6285bb 0x7240fb854d084a) (w 0x14ec0a384c910aa 0x5c15281e50b86 0x55411685d30bce 0xaec00b82a505a6)) (q (w 0x31422541f785ba 0x7f4050824f15e6 0x132436283b9084a 0xaec57b81f70526) (w 0x51c15281e505ba 0x55416981c9002e 0xdea0aac22d0bce 0x5c1528643019a)))) (q (q (q (w 0x5c4142415582aa 0x760aa801c83cb 0xb1c35e81ff0ead 0x12042e3401d803a) (w 0xac41f3885483ef 0xc15585870ba6 0xdc40aa80070002 0x222a003c01d0bae)) (q (w 0x8042e4401d8c32 0x29404f841b03fa 0x7f63c78b36813f 0x1d603980750005) (w 0x80607689291089 0x15644c688c30381 0x219c3b5888a8383 0x55401887e2845b))) (q (q (w 0xa9620283748527 0xc8415c81150ca1 0x18a430781070502 0x12a42444107819a) (w 0x51c02384610502 0x3340768bf10202 0xaae30786290782 0x175a15cc3af0715)) (q (w 0x5c29742d3839e 0xe4426e834a85bb 0x116c00283df0c1a 0x34f2177c06901da) (w 0x1429c834b0c1a 0x21d2178c06906ce 0xc0601a82ff8b52 0xc02181c1730bad)))))) (q (q (q (q (q (w 0xa0a16ec03505ba 0x179427343018186 0xcce06186428647 0x13e20bcc179050d) (w 0x2ec2143c7610646 0x260c342817112aa 0x149c03c851f0392 0x1ec24b87528673)) (q (w 0x7942bf8c4c867b 0xbc4418845a83cb 0x324079817512aa 0x6f414381e50286) (w 0x14bc19984a90392 0x4cc30041e58956 0x10040b7888b0eae 0x1d5a0b7c89b108a))) (q (q (w 0xbac35c84ad092e 0x10043f8816f1102 0x215c44d88450b62 0x6f429784a90b52) (w 0xd416e81e50956 0x6f42d48b8c82df 0xb7401a816f0956 0x11cc1fd86f482df)) (q (w 0x144c2e881ce83cb 0xe9a0b9c66302e6 0x1cc424b859b0806 0x4b40a18757067a) (w 0xbb429787cb0646 0x9540b988810f2a 0x11cc25581bd10ae 0xce42d48857108a)))) (q (q (q (w 0x12ac0de803502de 0x1f2c560416f85ba 0x242405c836e82e7 0x166c35c855f1656) (w 0x794296836d0dc2 0x125c44984730266 0x211437a82e10802 0xccc417803909f2)) (q (w 0x215c1d4889b02f2 0x1b2201cc7570d26 0x1cc43f882e10326 0x125c01c81430b62) (w 0xb741d4889b0eae 0xd4440816f0bae 0x95c338882e8073 0x5e606182808173))) (q (q (w 0x41a01cc0390a5d 0x1ec01c41078556 0x6f606486e48073 0x73e195840312fd) (w 0x23fc2d685b10349 0x255441882ef0122 0x3b40e788450402 0x30c4178473027a)) (q (w 0x1e5416e84ab016a 0x1cc401a810710ae 0x133c0de817d03a6 0x20ba048c16f0072) (w 0x40209ec0e901da 0x9fc01a813d0122 0xcac1364091837a 0x194445b8280839f))))) (q (q (q (q (w 0x73c4228069105e 0x56c0be81d70122 0x215c23985d704fe 0x133c01a81bd020e) (w 0x1cc416e816f0072 0xc8c44d409180f6 0x125c256852f0802 0x1ec32086b90eae)) (q (w 0x50c05c88450656 0x41c42b84730122 0xd43ca8039037a 0xe601a85a905ba) (w 0x350203dc14310f9 0x18b404240918482 0x212c24987468173 0x5be1c283e2820f))) (q (q (w 0x5bc06bc0d71289 0x14ba0b7c6e50072 0x1b9406b857109b6 0x61c29740d78072) (w 0x6f60668039089a 0x6f20e7c4110071 0xdc437280d70652 0x328c68086b681af)) (q (w 0xc3c3a387230596 0x179419182510286 0x12444a6852f0952 0x35c49f814f0046) (w 0x5bc37280cd1096 0xe601c84110072 0x174a033c0670bad 0x1b9406681cf0072)))) (q (q (q (w 0x98413785d68073 0x53e01187e881af 0x1b1c060898d03cd 0x30668587ff0412) (w 0x10440b7c5a90069 0x175c1078758837b 0x19e43ac41cf8072 0x1e40ca83050302)) (q (w 0x124401c81cf0a42 0x8c42380251106 0x223401a85eb113a 0x16a426a85330b4e) (w 0x73c19441e599da 0x169c446837111be 0x1fcc29980350922 0x73e2d481e50b56))) (q (q (w 0x227438c8b0101ad 0x1fcc0e788470046 0xe444685330b56 0x35e2d480350b4e) (w 0xca44448ad304dd 0xe413080350b4e 0xb840118744839f 0x79601c855901ba)) (q (w 0x263412786eb01e9 0xc4469082230576 0x20e447783530626 0x37416582e103ca) (w 0x73c2d380090ab2 0xe401a80030a1e 0x17842d585b50bae 0x3762d4808d01ae))))))) (q (q (q (q (q (q (w 0x37407ac2c70e9d 0x3762d480350b4e 0xd220e7c82b0b85 0x92c13441e5992e) (w 0x35220f3c5c10aa2 0xb0c15d8af702fe 0x32c1bc81e70b8a 0x162424281e5088e)) (q (w 0xe46068da1039e 0x16ac2d485a70012 0x1f92004c0d70bc2 0x143c3ef87ef029e) (w 0x169c004800301ba 0x16ac04685a9006a 0xe06b85e10b6a 0xe2c38e83ef036d))) (q (q (w 0x1ad4034836300ca 0x262d387e91942 0x50c48883190e39 0xe1c4f981050d9e) (w 0x11a401c83250882 0xe0400440dd8fce 0x1f943f4849101ba 0x16ac04680350b4e)) (q (w 0xdc419481950b6a 0x2cd405088df0bae 0x940e784690bf2 0x16a42f080031792) (w 0xd7c259400981ae 0x28641c581bf07de 0x5d4034836300ca 0xdc419481951942)))) (q (q (q (w 0x11a42fc8b350142 0x16a45e48025039e 0x237c2eb80090312 0x19606b85e10006) (w 0x34c1488a190449 0x19422083870202 0x73c1b883290b6a 0x9842d48bc9004a)) (q (w 0x175c00481890072 0x35c2f0800311be 0x3760c186dc80cb 0x194435886f1626) (w 0x2342d480350072 0x175c1b88329004a 0x35c2f0800311be 0xfa41a340658012))) (q (q (w 0x50c03a840d0106 0x60c36183190e56 0x221443688790922 0x284234800900ca) (w 0xca42fc81cf0bae 0x9446f8195166a 0x23400183711792 0x16a401a85a70072)) (q (w 0x194a001c0d70bc2 0x21342eb81e90ee2 0x8c41a8ceb07b2 0xd401c82ed0922) (w 0x212c2e985e10b52 0x35c2d587e102aa 0xc7a004c1bd0006 0xef2032c5d701ba))))) (q (q (q (q (w 0x1d1c08380df066e 0x132c032851d04aa 0xdc41a985f7109a 0x212c004832910aa) (w 0x174c2d587e102aa 0x35c2f0800310a2 0x6f401c85a9006a 0x1f9c01287de8007)) (q (w 0x1962d880348013 0x110402440838922 0x1261d6851f08fa 0xe40e9817f0121) (w 0x2862d887f08123 0x1f2c05140d78006 0x71c26e89c481bb 0x15642eb899b0446))) (q (q (w 0xb8406e889b0aee 0xe4176839b0692 0x21d442284030eae 0xc3988103028e) (w 0x41e24580ed00f6 0x227c2148443094e 0x51c06b83e500a2 0x16b444580ed0206)) (q (w 0x41c37341b78006 0x227c02983ed094e 0xc0768103028e 0x170c18485c880a7) (w 0x15641e389a6820f 0x41c29d85451136 0x1b0a0e7c4430692 0x1d5c17084b30bfa)))) (q (q (q (w 0xc01c88450806 0x6040e784690302 0x6dc418889f00a6 0x222c09680d70916) (w 0x21d442284030b5a 0xc3988103028e 0x175a029c0ed00f6 0x137c0c481b78396)) (q (w 0xf0c5de81cf09b2 0x227c2148443020e 0x14c2a0836b092e 0x1cc443a88450806) (w 0x35c001888b0eae 0x40c0a3807b0b5a 0x60433c405381da 0x12404a889b11fe))) (q (q (w 0x2204080807b0122 0x21d43ab889f004a 0x255422d8103028e 0xc076800f193a) (w 0x3c04485d6801f 0x222c3ab888105c2 0xe42d68053004a 0x171a007c0d70006)) (q (w 0x4c438b40498852 0x30c00940538276 0x1b438b40138192 0x39c09887430276) (w 0x4b407f8bf1020a 0x40c031805280db 0x4b4036801301d6 0x1074288849a8027)))))) (q (q (q (q (q (w 0x18e2f1825e80a7 0x20ba036c1c90641 0xfe01f807b8006 0x42435a86e90cfd) (w 0x75460685ab0bae 0xe7c03681750e16 0x1a5c01f8399074a 0x1b4314807b0d2a)) (q (w 0x1ee28f85d680db 0xe94036821f02a1 0xfc1cf83990d2e 0x1b61ef86c0807f) (w 0x35a2044c5a70d49 0x87412340918b4e 0x35e09a8ae0812b 0x6ea084c5e50369))) (q (q (w 0x58404c41518b82 0x6d618e81ee8133 0x175a0ddc51d0bad 0x5b42eb41cb849a) (w 0x73e12985d682db 0x175a0eac2550bad 0x14842eb41e58a2e 0x7a628985d683cf)) (q (w 0x175a0f7c5010bad 0x141c2eb42018a32 0x87628685d68413 0x175a10fc2450bad) (w 0x1cc2eb42418486 0x1de03b85d680e7 0x175a03cc0790bad 0x1ac2eb406f80de)))) (q (q (q (w 0x5c60b885d680d7 0x175a0cbc1970bad 0x66c2eb41998332 0x6860d085d68337) (w 0x175a0cfc19f0bad 0x6742eb41c38386 0x71e0e385d6833b 0x6920e6c1cd0bad)) (q (w 0x6ac0d341a58356 0x5f60d5817c834f 0x14aa0bdc1ab02f5 0x6ac29242438356) (w 0x13840fd817a8357 0x7540e6424589ca 0x1fe401287fa848f 0x6ec6bc424b9002))) (q (q (w 0x93e03c81b6849b 0x9462d380031005 0x72e0e5821f03c5 0x94e38986db097d) (w 0xe5c3ca83571089 0x142e642558742 0x1e403d839084af 0x9b625282d684bf)) (q (w 0x54008800b007d 0x460378ce88017 0x336408180eb007d 0x9be0738b76802b) (w 0x9bc00a8067007d 0x19c00740118022 0x9be0398102801f 0x19aa143c0c5007d))))) (q (q (q (q (w 0x1cc0a542ab82e2 0x244a15dc10101fe 0xd1422342c780de 0x3e002800e85af) (w 0x230c4b28b79065d 0xbae1a2862885bb 0x309a00ac4650029 0x6ec2da42ef81a6)) (q (w 0xa12182c5dd05e3 0x19b2184c0c902e2 0xc0c141431185ba 0x16ac29a87e48627) (w 0xb4c6c381b6863b 0x3ac073803e863f 0x3ae1fc854281cf 0x732190c31d10e9))) (q (q (w 0x6da0cfc19f0412 0x98c0e3420982b6 0x70c180803e8647 0x4420e1c06700de) (w 0xf7408e41118312 0x1ec0ce8246823b 0xb0c134406b80d6 0x120c23d800a848f)) (q (w 0xb0e252882484d3 0x1fec0aa80310fc1 0x164c30581ca865f 0x262c01f41cb8b1a) (w 0x2abc00543338e36 0x460a38010866f 0xce6033806f007d 0x5b6162816d04fd)))) (q (q (q (w 0xc7a162c32110b5 0x10da028c1b700a2 0x1ec03c814707d6 0xd1e01c87d8867b) (w 0x2a1a5c42106c9 0x5fc0e3435788fa 0xd7e065803e86bb 0x6fc0398c9d020a)) (q (w 0x3346184363825a 0xd9e0cb8af686cb 0xb8e54182e3129d 0x8a62b082291975) (w 0x1d044ad849503e9 0xdb62d480aa83eb 0x169c1b7c0870e9d 0x84c0d243758156))) (q (q (w 0x9840c489bc8427 0xb060b182c086f7 0xb54459809305b9 0x1b543868ade8127) (w 0x131420c826c86ff 0xa821c0c5e30dfa 0xb0c00542a185d2 0xb0e2f1829f001a)) (q (w 0xb0c136854917a9 0xe162a485c28707 0x3be06980ef1b15 0xdf2137c14504dd) (w 0x1d5c16c81310916 0x2fc579885686fb 0x27c3984387816a 0xbd464a812d0446)))))))) (q (q (q (q (q (q (w 0x156433686eb05ee 0x222c16a80930096 0x11c2d687f108b6 0x16c467c884501da) (w 0xacc42b81d10982 0xe0c1c3837d1136 0xacc4d680a0808f 0x3fc34081568097)) (q (w 0x130c398841f0b5a 0x116c025812d0276 0xdf4023843501de 0x16a443a8469070e) (w 0x12e2d4889f06da 0x27e08989890035 0x1161e3804504a5 0x2f6207fc1e70b69))) (q (q (w 0x81c022413b8f96 0x1adc48885b90a7e 0x86c2b981af0e82 0x1fc2022c559096a) (w 0xa1a018c1550062 0x215c2228c2b001e 0x6be234847302af 0x81e43a804b1016)) (q (w 0x1d5c107c497041d 0x86e44585b10fe2 0x21d4103889b0b5a 0x1f2c2348bd8840f) (w 0x132c2aa87f0850f 0x16b4192888b0b62 0x215c2228443016a 0xa1c440847308d2)))) (q (q (q (w 0x202c44f8207035e 0x227a0d7c8750096 0x202c0d78017802e 0x112025c5a90096) (w 0x10a20d7c4970c02 0x4ec0f48545062e 0x4ee17687cb03aa 0x72414b8367061d)) (q (w 0xa1e018889e840f 0x2bda0f1c1c903c5 0x72431a42f58392 0xd9e0e48720862f) (w 0xb9a1b6c1c917b9 0x7241d642e78392 0xe1e0e4872c86fb 0x922030c1c900c1))) (q (q (w 0x7241bc42498392 0x4260e4810886f3 0x7821c4c1c90c3d 0x7240a841e18392) (w 0xe3e0e4895482a3 0x2cc20e4c1c90395 0x222c3f888c30ab2 0x12cc2d685b10d6e)) (q (w 0x1d5c1b1889b092e 0x202c0258857001e 0x72e44d88450802 0x7b40da82fd02d5) (w 0x5ae1308279024a 0xabc0da84950791 0x166c215816b056e 0x189448488c30872))))) (q (q (q (q (w 0x1b0c35c86b70cba 0x25fc25b832d064e 0x1fc46b280bf0802 0x226c41688930096) (w 0x1bcc267884510ea 0x8820b5c8750396 0x17c291861109d6 0x1540ad816905a6)) (q (w 0x185427e403b8076 0x9e426b8599055e 0x1cc40e7803b195e 0x12b4027835b091a) (w 0x1974130882d089a 0x1b3434c88c30d46 0x28ac48486b90de2 0x1a7c3448b0b0802))) (q (q (w 0xcac05f804b14e2 0x5ac422889b1102 0x202c0e586f30fe2 0x83c364403b90ea) (w 0x28444d88750eae 0x25c0948228809f 0xee027803a80ab 0xfa027c0cb05ad)) (q (w 0x215c0078c9d032a 0x2cc4050405f80f2 0x1d5c2d6888b0ab2 0x12c25986b71186) (w 0x4f204bc757092e 0x11540538105005a 0x101c3988143039e 0xa62016c07907de)))) (q (q (q (w 0x25a053c33b0592 0x226c3ab8133005a 0xb601d880b10ea 0x21d4016821b1135) (w 0xb643a80ab0b5a 0x202a01dc201014d 0x12040234097802e 0x194c2ae8857008f)) (q (w 0xb444d8093113e 0x284445802d012e 0x59c042402d8b5a 0x199c455862b1a72) (w 0x60439882950cc2 0x41406981c70286 0xdcc1638325006e 0xde45ca84470032))) (q (q (w 0x10a4440849705c2 0x3c0ab813b0eae 0xb4416889303aa 0x3e42b82611016) (w 0x27c22183431101 0x1b42c94085890a 0x4742e1829d08b6 0x13c1248545027a)) (q (w 0xb8466f86f91102 0x3c042870b0eae 0x202c01687cb01ba 0x215c44587f110ea) (w 0x166c2ed400f913e 0x43408583b500fe 0x48c092843f13f6 0x1adc31289091186)))))) (q (q (q (q (q (w 0x100c25786c30d72 0x13e24b8133017e 0x71c17a80330129 0x5641c4831501f6) (w 0xce0ea814300e6 0x71c17a802f157d 0x5641c48315027a 0x7540a180730066)) (q (w 0x354196862e805f 0x9dc21f8a71031e 0x1974484828d051e 0xabc36186b90cd2) (w 0x100c02784af056e 0x125c170802f0e62 0x12c3e587570266 0x202c016882d1126))) (q (q (w 0x227c43a80bf04c2 0x13cc1a8846a809f 0xcb4193859f066a 0x196c350843f13f6) (w 0x1640a486610daa 0x227a02cc0bf04c2 0x220402c82a902e6 0x3c02780c10312)) (q (w 0x211401688930096 0x16b444587f110ea 0x13e37a8856801f 0x202c00b85b1001d) (w 0x21c16a8020801f 0x984159882d089a 0x11a010c00f027e 0x1d5a023c89f086a)))) (q (q (q (w 0x12943bc8731040a 0x178c1c186030796 0xb441688930096 0x188c5e0889f0566) (w 0x1574329865b1166 0x9840238857017e 0x222c0108875001e 0x180c1c1400f8142)) (q (w 0x3e2d6800e8043 0x1a0432582030351 0x35408581010bfe 0x1aa409180d301b6) (w 0x20403e86270c46 0x9c4329865b00fe 0x862023c26104f2 0xea4187817f000a))) (q (q (w 0x2fc39880470552 0x17c0178247086a 0x1fc4170889f0bca 0x734449882d0096) (w 0x1ec0ea82d302b6 0x1d5c24b8133005a 0x202c2d8800f00f2 0xbe1708756800b)) (q (w 0x220437c804799be 0x12e3f8800f004a 0x52432988b3008d 0x1ffc44083a90552) (w 0xb40258857017e 0x143f8888b1016 0x2ac2d8889f10ea 0x5c002c5ad10ea))))) (q (q (q (q (w 0x2324010802c802f 0x140e8885701de 0x5c405889f001e 0x102c1b0825e800b) (w 0x36c06a85fa801f 0x2c545e582e2802f 0x19d42b188c31222 0x8dc0568b470cda)) (q (w 0x8616c84970272 0x19a445587150085 0x12016c28f0cc2 0x16ac3f040058b52) (w 0x11e18882fa8087 0x3fa025c5ab0fbd 0x4e429840598be2 0x166c276405f892e))) (q (q (w 0x127c036c1fd04a6 0xfd447e407d86b2 0x1f2c103407f842a 0xee41f0408183aa) (w 0x216051858f0b2e 0x9cc218812b12dd 0x114c3f8856104ea 0x22bc2d781db117a)) (q (w 0xd5436186b70cba 0x12444458a51096a 0x14433882d0046 0x247a049c8450802) (w 0x268c13984310d62 0x22bc46188bd08a6 0x1b0c35b86690cba 0x222c52884b506aa)))) (q (q (w 0x224c41680230922 0x2114200800510ce 0x24e6b2889b0126 0x10bc093810b129d) (w 0x2414269818d0c5a 0x1c541fe86c70dd6 0x2c9411785591716 0x222c2658965035e)) (q (w 0x2561708893105a 0x11541b48cd901e1 0x12d439883ef0286 0x87438486b708e2) (w 0x12440128881012a 0x1d5c170828910ce 0x25e44f818700f2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,2040001),(2,1761333),(3,9335079445721493610551),(4,959366782899519542),(5,14631420108),(6,1153060607929049303),(7,1085485721589456936),(8,1013427027100229672),(9,100609676443681),(10,117110270591112),(11,14647012062339440762884),(13,3800484175735572308009),(14,124830741496161064767266878),(15,1153058408100331572),(16,144296839352545171771449372764369664073745),(17,508963389251969097),(18,15369674953),(19,4538394494720771809318),(21,495452588222111782),(22,18777394196584582472798217070954405910),(23,16643514423),(24,139104865755329),(25,77380587593311187350200360),(26,1753174),(28,1581108),(29,77380587539274592313999400),(30,15237762768151180484695),(31,9798992004),(33,136903425425462),(34,18777495630926100830656551799692263456),(35,532359555780377133958941769760),(36,9445872512798752882876),(37,136902620020790),(39,16644735030),(40,70126183936238790938525736),(41,9335137999664482885833),(42,34155733401256586763427881),(43,117111478468741),(44,76171514195257414724878376),(47,34155881083301065189040159),(48,1153060607593136180),(49,1139543211977056444),(50,1499222),(51,9195020328),(53,8892235973168259457064),(54,4169428086951623974982),(55,9195003944),(57,9731907624),(58,9335079439119793856599),(59,110510650499112),(60,13490004008),(61,132506789158952),(62,508963389520404559),(63,34155954870293305093644320),(64,626470504780333197503201017896),(65,12281716831),(66,5192923331156999240677201825824944),(67,53330676457503),(68,1040442026653679656),(69,767554863178799545422083964932),(70,16711950549),(71,539804728798110070748749037703),(72,15502680127),(73,74962256154035645231570966),(74,2765605483172758736957501482032233365719212054),(75,41210408802697804150409060009061384214),(76,51509734987502575441508606129801043986),(77,1491011),(84,262472608211071987804788867116),(85,136345951936565),(87,819708462857895989),(88,1139528367697477686),(92,71946615440029235647253069176223440900),(94,58492522465415955934110635123087515689),(97,10000425012),(99,959370085729984564),(100,10000310324),(102,14295408692),(103,8855446084306689687696),(104,180758893067900761519392292881),(107,11806425149670160588817),(113,1139543211641413805),(114,74962182511230063470780455),(115,12282159236),(117,2292182186367669239939420161327148),(122,126450683011127),(126,968384431541878919),(127,140754200109096),(131,1139540462862344353),(132,9335137998563561824449),(135,1026937826451685428),(136,4169428067157797150761),(137,3984960646211910934569),(138,14832582811),(139,3467903368067434568561540783340409361973633046),(140,4501501006573352706089),(141,76473450434695294607851575),(143,279805582297433748127946768416),(157,76473708761179273811206184),(158,136353871487108),(160,4169459609949992132625),(166,255046176679795871702692831273),(167,69519949751644097868275766),(168,626470506219318860588716105780),(169,1445708812538994720),(170,139103321989175),(174,3579060199205053571094),(182,139099831173160),(183,2039894),(184,90718635196456),(186,131951194325124),(187,1139536611417161780),(188,12617670708),(189,774709854475821097),(190,1026915284114505769),(191,1026915284114505781),(193,130870131137938629398536233),(195,139104865665236),(197,1860096054021251154),(200,111232981829720293580980269),(201,34155954870293303415611409),(202,14295834757),(203,100617059360808),(204,96218475716648),(205,127005338427432),(206,100616522227752),(207,8892371075659052679208),(208,127004801294376),(210,1035927981531652137),(211,1035923583015108649),(213,9150666052579048063017),(214,5030490701915357144668595395231775),(217,1117013668162224260),(219,1044926384022028328),(221,136905372803112),(222,2039893),(223,9664471073),(224,1860048775423705126),(225,128102298976296),(226,1080989819751538889),(227,792724804889280552),(228,42540326499458052276906483848052277434),(230,1044931881714384936),(231,106114751537192),(234,132504104607784),(236,12819284141),(239,255046176163273525740431646761),(240,9335065932723656401095),(241,12483674284),(242,136904835899432),(243,136904835670056),(244,132506789388328),(245,15237834825745218388055),(247,128108608659496),(249,9445818460808271995045),(250,1260136399559350903653513161179808075677532192),(251,1153060607929000124),(252,31133418915280305019871273),(255,139104932864213),(256,128108474212392),(260,1044926382142193701),(261,14905469169393964777511),(262,8376912495708016590183997720674308),(264,16643711031),(265,1035927981732978729),(270,128108608430120),(271,132503030849576),(274,1400681613432176678),(275,9335137994716411928752),(277,58488323989294119294436845049558171680),(278,9150621006129561059401),(279,15237519568273341603862),(282,292764215905878036),(287,277330607695589446404865884176),(288,97318524297256),(289,9150666052579047833641),(290,8560320682276898119721),(291,9445872482560102498477),(292,1139543212245393585),(293,864746109674258496),(294,136905372737576),(295,1044945625609961512),(296,16710942784),(298,9150584977888606601288),(299,70126184003809830262341765),(300,210013230948383),(301,1153054010859290769),(302,117659959296133),(305,1049455824588808340),(306,136905304703030),(307,1878034033922203674),(308,139103322218702),(309,103372308125991632708026390),(310,1117016417613045964),(311,123705125642280),(318,103914923008052),(319,12617809972),(320,12617678900),(321,11007066164),(322,103365100077108),(323,16644841665),(329,1139534415145738326),(333,12885696545),(334,131406069620886),(335,1139543211977195725),(336,105565935607861),(338,13577312604386650234897),(339,136905372770529),(341,117106914263080),(344,1139528367697559616),(348,72845824317529935047622789),(349,1008911879714799656),(350,139100906020916),(351,1544796801508032550),(352,2048704128861812795078699273936913),(353,9335137992517187502295),(354,15034138720),(355,117108055777320),(358,3189150858733464753756798055739965689267740694),(359,34155954888307702126534694),(360,4169428083101386858537),(361,1044931881580167208),(366,15237978961274930520126),(371,106115691372716),(372,12886466733),(373,125908376657972),(375,1396198901975277618),(376,140754200436776),(378,139101174472878),(383,15034146912),(384,11007057972),(385,125905154768936),(386,139104932995112),(388,103363018915880),(393,125904013918248),(395,139100905914420),(396,12987016787982040137745),(397,7748613365973900780923159406895112),(398,136904230830167),(399,70126183859667699789512744),(400,15033172055),(401,576944440986372041394181177384),(404,136902150586440),(407,1139534415010627648),(409,8892362091552159899794),(411,77380144799409572540940448),(412,9799016488),(414,9445818456958035304488),(416,76471679385118692879810695),(419,100059853537332),(420,1026932878649892996),(421,8892375605649576894609),(423,1720435537305149471),(427,1139532216055480524),(430,564553856996624082707566469160),(431,117107988775046),(434,14295867444),(435,108314177495172),(437,122060220784775),(438,1139543209829392544),(439,1035883995898322997),(441,14295310469),(442,56081603108917),(443,11806353092075787198481),(445,3800466164085841895465),(446,1139543211641413806),(447,15348515310529111973982),(448,76473708761177075257893024),(450,1153060609002799309),(451,1139543209829392529),(452,1139543209829449888),(455,968384434159108228),(458,1585329197751713869),(462,12101528030949210136644),(465,1391638675888308232),(468,1139543212245393596),(472,33854018585804027250196524),(473,1139536064413335652),(475,116561655029832),(479,14094708639879320035350),(482,9335137996365679403184),(486,9482765992151152566436),(487,136904499298358),(490,2398355982999265476630),(491,13134536689678197006341),(493,1860048774350102601),(497,16913473761),(511,2064480),(520,712789),(532,1139547059999383758),(534,1585384723088900128),(544,125359158239381),(548,8458787377351077360683886995341343),(551,508954591950872624),(554,110513871831185),(555,549492487027695647),(558,262470492037476332793527459884),(559,126035018123768025208995866),(571,123704789999668),(614,200118431785009),(618,16913187028),(632,13134969046239419998249),(634,3579082729298287919126),(635,1819512527936528430),(636,1080982121559097396),(638,279807395833728110513388732462),(641,626472923960237088608437010486),(645,1819512527668027438),(660,131948912115776),(662,193520556802079),(663,2064436),(665,16913473632),(667,1139533865390080096),(677,4058720597063177322528),(679,126038634221539773659914281),(681,141303956250688),(698,123625283051928447866822660),(699,34155954856764911877791785),(705,34155881083317008778846249),(714,16643530785),(720,14647106643980540108804),(722,136904298790984),(733,9335174030108284944436),(743,11437373169107428777991),(745,14227914836),(763,9335174030110769184968),(767,1823994134176776196),(771,1445681871416770596),(772,31133308234815862091358230),(773,9150634525732254580777),(775,14765695028),(777,508954591950872584),(779,1139543211977121952),(781,70126110207819734737518663),(788,14295793716),(790,3547423),(793,11611045940),(797,32038969464754120205443078),(798,9445872508401712857140),(799,3481897),(800,126037453125510951858634804),(802,14942340130748496445506),(803,1139542110049198132),(804,1783483730447679532),(805,1819512527466643500),(806,1842030525603495980),(808,118207835955252),(810,139103322153012),(814,3547445),(815,15237519568273341603878),(820,3547447),(821,14295531572),(827,3547457),(828,34155954888309350722748447),(830,1139537705760907317),(833,15369019444),(837,250083535267882063511752671273),(838,8560320691077555454004),(839,11363649245956488470569),(840,14610298737421724516418),(841,14295728180),(863,1139537163924963430),(866,125908847075461),(868,16644759654),(873,1761382),(875,3449191),(879,9445872508951536083157),(888,3481969),(894,633901773822875877823273894048),(895,3468280653922062196768),(898,3468280652822214918176),(900,1860038328989499414),(911,13577312605486631624745),(933,1441187617906696224),(934,1441187618040913952),(948,136351724003460),(952,15237519568273140015145),(976,15237474523479364083743),(997,141304224686144),(999,3578961118363849736228),(1000,13134536697925339521029),(1001,72544035579977141976752192),(1005,1441205211435089980),(1014,1657386791655301168),(1043,123709488226439),(1047,136349240836228),(1073,1010265461698437987236542169120),(1091,124825391327875845084078121),(1108,210013029818430),(1109,3416421),(1111,3383639),(1113,3383607),(1118,1540282755446104086),(1120,12987016787981905879113),(1121,3383679),(1138,176478999003198),(1148,4501428928088392564768),(1151,64987179143083960426365063),(1160,3514721),(1162,1445708813008764960),(1166,136902083084342),(1167,16644890678),(1173,1720442134173589559),(1176,4501500985682430394400),(1179,140754200436937),(1186,136349441753140),(1190,1080945831702069300),(1201,29319919473864323361013792),(1202,1720437186975481918),(1221,1031448024156020871),(1222,3383655),(1226,210013029646387),(1228,136904633532470),(1232,139104932995273),(1237,1441205211435073591),(1242,1396151622304153638),(1251,12987016787982040137801),(1252,1441205211434975263),(1253,3449161),(1256,423372453793161254),(1264,1387141674270367780),(1269,1589804757013643302),(1280,29319919527907518889558048),(1292,14362091615),(1304,31133566403654604560826376),(1320,29319919505397767626555414),(1366,140754467790909),(1376,1153060609002873020),(1377,1080990368634101844),(1387,117659959222405),(1388,77380144848943670346776751),(1390,279805581928377254618262143007),(1401,139103322153108),(1412,136905372737737),(1418,210013231210558),(1422,11806425149670160670752),(1427,193520556793888),(1431,8892375602350102446216),(1433,7674777890300112208007),(1435,1612350795918647366),(1438,1950094376470724646),(1457,210013029621815),(1459,623994323909329221329681359012),(1463,108312969494662),(1477,4169428086951623770150),(1482,1026937826451816580),(1484,70126110207819738898407560),(1485,1153060609002537133),(1491,31133566412661804285370376),(1520,255044968012293734397047472136),(1525,14093821435703349223455),(1526,34156213124709237045723168),(1531,1157562007659872340),(1539,4501442454832206561312),(1543,33249260510085932839911446),(1548,1855527031841275912),(1552,1603340847884836900),(1553,1396163716931960851),(1568,1441205211435032629),(1569,67),(1573,139103322153156),(1577,125908377215124),(1587,1080994217999245484),(1588,11806353092075787255839),(1590,13221675141),(1592,1139543212447015076),(1604,1441187618577842207),(1606,136353803935839),(1609,1720563079982800927),(1610,13577312605486161862673),(1617,12986944728737324982289),(1631,262470492037476332790507159556),(1641,120960574890117),(1644,10738622600),(1653,140754200338633),(1658,3800484172986658979881),(1664,15237474527328594370622),(1665,11843273617766036873278),(1668,11363464594523139940357),(1673,1387137825308483604),(1706,1044962118283944007),(1716,16643530815),(1719,136345280765975),(1739,9445602257236141539471),(1742,11363937476332505939988),(1749,16644497510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695528 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x17640c08d5508b1 0x22bc46182951152 0xc1c2e3409f9166 0x7ec08340a18616) (w 0x334c050808902fe 0x50c398831908d2 0x227c2488187004a 0x22600288671016)) (q (w 0x2d40d0820904f1 0x3364082825d105e 0x27c32986b70112 0x219c248889b043a) (w 0x1d5c17082610512 0x226002809300f2 0x226c04481330129 0x219c24880251102))) (q (q (w 0x227c0c380930eae 0xd9c22a4089800a 0xd341c58731067e 0x11460783ef080e) (w 0x132c3f880791126 0x2562ac80251102 0x15ec234853b020d 0x50c39884070632)) (q (w 0x25204fc6eb0d6e 0x1fc400a812d0922 0x1fc42d7888b00f2 0x219c4058089012b) (w 0x227c0c380931136 0xbc1474089800a 0x98434786531166 0x61c04980251102)))) (q (q (q (w 0xbe0448005113e 0xb2c375803d052d 0x101c11d81930b02 0x95c0a187690e62) (w 0x61c0418867002a 0x111a01ec88b0ab2 0xdfc06288ab09e2 0x1c4034876902ea)) (q (w 0x220444581ab007a 0x61c041889b004a 0xf62d7889f000a 0x22401780838fe2) (w 0x292017c80b0126 0xfbc03981431b2e 0x328c25a837d0e62 0x1c2427a86b708d2))) (q (q (w 0x1d5c099849103aa 0xc8c0e64073908a 0x2040cb80f701e6 0xe2418787f105ea) (w 0x1f2c03982cb05c2 0x1ce405875703aa 0x91c0bf8ad7058d 0x95c0f9817e8113)) (q (w 0x1ec1698089033e 0x1f2c433807300f2 0x61c405813b03aa 0x13ec0424073800a) (w 0x114a042c2490a8a 0x1abc368820d07ae 0x220434781830ca6 0x20b4304888b010a))))) (q (q (q (q (w 0x219c2b881871126 0x3422042c845000a 0x1974457820d117a 0x294436186b706a6) (w 0x4b439884031946 0x1fc41b683870eae 0x15c44168845010a 0x21600288670922)) (q (w 0x22cc46183bf0ead 0x94440868f0ca6 0x2cca044c005030e 0x171c02484410816) (w 0x404062803f0682 0xdb401281950ed2 0xa5a024c005030e 0x4540ee82e5034e))) (q (q (w 0x3dc41780b3088a 0x124038806901f2 0x16bc1b68005030e 0x21404480498fe2) (w 0x1cc00288670922 0x202c44f802f0f96 0x1c60028c8c805f 0x2160028d6f10cd)) (q (w 0x226c011888b123e 0x2260028867108a 0xb2c2d78d011115 0x1fc465180810d6e) (w 0x1d5c01980df0e62 0x227c24880890f96 0x211401780d31016 0x27a019c00510ce)))) (q (q (q (w 0xb2c2ac89651186 0x16bc14b889b1116 0x20bc3f8819d00d6 0x40c3ab80c501be) (w 0x61c24880570202 0x34c0028867113e 0x202c019806b80f2 0x221c60c4033805e)) (q (w 0x206201805d06a6 0x2264f08b630131 0x1964461863f0635 0x58405d827b0ca6) (w 0x11b434885a100b6 0x2782049c49108ea 0x184c22786530362 0xe8c689409f87b6))) (q (q (w 0x16c0b080bb0462 0x19142dc85a10c96 0x11b404f80930d22 0xbc449882d08ea) (w 0xcc02a800510ce 0x230c044405b908a 0x1b0c35b86690cba 0x124402a805b138e)) (q (w 0x36401988451126 0x226c0028867005e 0x219c0118daa80ab 0x211444d800500b7) (w 0x211402d889a8113 0x22604487f080b7 0x2f846d5405580aa 0x4b4398805d0806)))))) (q (q (q (q (q (w 0x202c44f836d070e 0x219c049c8450922 0x15404287f1000a 0x20a02ac02f0066) (w 0x14433875701be 0x154019802f1016 0xa5c0d181b28107 0x216071837d05ce)) (q (w 0x22ac610853b0211 0x102c6d5842d0d72 0x1fc404284690852 0x6fc3ab816301be) (w 0x9402b84551102 0x219c069889f030e 0xbc4058083000a 0x1ada017c0550066))) (q (q (w 0x11b425a864507b6 0x1244090850b08ea 0xb7c0fa40338802 0xcc090847508da) (w 0x100424882af056e 0x226c0178893105a 0xce422800510ce 0x22bc4618c930ead)) (q (w 0x226c01988c10d6e 0xce0028867108a 0x144338d6f00e5 0xb9a019c033113e) (w 0x227c3e5830f1736 0x1fc402d880b03aa 0x1401782a90066 0x1410888668067)))) (q (q (q (w 0x1fc4049808900ab 0x14433803300aa 0x61c04a88668067 0xcc0358005113e) (w 0x4dc04b40579016 0x1ac00287570e62 0x226c02b880b0066 0x764026835c80b7)) (q (w 0x97466c830d01e2 0x16c0a181cf08aa 0x202c03c80570512 0x9444d802f0552) (w 0xcc002889f030e 0xcc01e880a809b 0xb84016403d809a 0xf43f8826101be))) (q (q (w 0x226c416804d02c6 0x22043ab807110ce 0x1444f8187004a 0x1ac039402d8066) (w 0x227c01680331016 0x4cc08b828e807b 0x22043ab80df05c2 0xbc154889f0752)) (q (w 0x219c248802d1016 0x12401e8261000a 0xb43e58033007a 0x3102016c80b113e) (w 0x32fa017c13f122a 0x54c1fb80bb0b6e 0x3104017823511f2 0xb54248813f0566))))) (q (q (q (q (w 0xbe0ae80e101b2 0x230c2ff820b0bb1 0x59c05b80410b72 0xf5447c866d02d2) (w 0x31043e782350e0a 0xb54130813f0566 0x124468187da8067 0x106062835e807b)) (q (w 0x202a016c0ab0059 0x104442b4049850e 0x15602a87f0809b 0xb433e82d90039) (w 0x19b400ec00510ce 0x4440588451136 0xb443a80550eae 0x1d5c159889b01ae))) (q (q (w 0x15442b80111016 0x1cc444f802d10ea 0x15442b8015028a 0x227a02bc02d10ea) (w 0x16e19c80c515e6 0xb443a885700ae 0x15e00288670822 0x8f409681ad0ead)) (q (w 0xacc00a81450e62 0x1443380111016 0x21d402b80791136 0x219c0268055005a) (w 0x440274057800a 0x154144802d10ea 0x7a403183488023 0xa5c0e68c4b0542)))) (q (q (q (w 0xb1c0808041033a 0x6405c86ae809f 0x13c069876904d6 0x19b417c82230466) (w 0xb64250888b1a02 0x219c449882d0cfa 0x4b43ab8057000a 0x5415981450e62)) (q (w 0x202c016887500aa 0x16c44f88450022 0x219c026802d10ea 0x17bc19e4011800a) (w 0xa5c174817e802b 0x94020819d049e 0x14433841110ae 0x1546368101002a))) (q (q (w 0xb443a8079165e 0x5602b801100f6 0x543b4833f0099 0x4403c807b165e) (w 0x14433805500ae 0x21d2008c02d10ea 0x227a00ac02d050e 0x7444f40198c2e)) (q (w 0x4b458e87570cda 0xc94122401d8022 0x272c440839d0d8a 0x1c7c37686ef0a9e) (w 0x156424584c307de 0x19f44458243045a 0xb443a801110ce 0x202c00282b3003a))))))) (q (q (q (q (q (q (w 0x211444d8857002a 0x120444f4015913e 0x215c0168875002a 0x5600288670822) (w 0x8dc17987a10cd9 0x1d5c39882b305b2 0x4b40a381451016 0x21d4008800510ce)) (q (w 0x6442b401d805a 0xb443a80198822 0x740028867002a 0x219a00ac8451116) (w 0x19f444f40198032 0xb40028867002a 0x762408186802b 0x8dc16c86ff0d15))) (q (q (w 0x9440588810566 0x21d400881870062 0x219c2508015005a 0x1cc43ab812f000a) (w 0x165458e4041913e 0x2204159854f0cde 0xc400e81c51016 0x540088005030e)) (q (w 0x227c44d802d10ea 0x21d402081450032 0x9da008c005005a 0xdba00ac2730c76) (w 0x169c00187d30046 0x4400280350642 0xc3e980870eaa 0x169c00280350642)))) (q (q (q (w 0x1f4c04387450022 0x442d383210006 0xd200cc005006a 0xcc43c402d800a) (w 0x221435f8251004a 0x442d3809b000a 0x197c14589648063 0x142020c8c3045e)) (q (w 0x11141c880b51b3a 0x12c425a846907de 0x1e402086530d6e 0x142da85e10562) (w 0x440f382610b4e 0xb544728c40809f 0x13e018804f0ab2 0x8aa02ac0031009))) (q (q (w 0x1adc16f82db1a26 0x15e3b885770ca6 0xa4405d857510c5 0x89415f80570d6e) (w 0x98404d80550ee2 0x2e2a02bc1110312 0x2c9c054845d031a 0x10435b83950962)) (q (w 0x16d42f0824b00fa 0xacc15782b700aa 0xc402b81e7009e 0x10441b880110136) (w 0x15c00180588083 0x12442d38041111a 0x2bc3ec40418022 0x10600880410006))))) (q (q (q (q (w 0x442d380311119 0xb5447289aa8063 0x104016404f8ab2 0x314c43f40418032) (w 0x215411a8033016a 0x10444785290fde 0x104400c83710922 0xa6a020c02d0136)) (q (w 0xc40640578bc2 0x79c02b85b480b3 0x308c04c801480af 0x194c16f82db0b9e) (w 0x6243b88577044a 0xc3ec401584c2 0x124402c8057002a 0x4fc128852900aa))) (q (q (w 0x26c00c83710082 0x200200ac011005a 0x9444140198006 0x1062d58010805b) (w 0xc3fd4015802a 0x1400a82c480af 0x40ff832e802b 0x12ac0028533006a)) (q (w 0x202202dc0150022 0x7fc35f406b8006 0x7942da40718b4e 0x177c0ff80b1000e) (w 0x44002807080e7 0x7fc08880b080e3 0x44299807300e2 0x16c00a80050956)))) (q (q (q (w 0x10440ff883480e3 0x1c400884ab0a66 0x1040028035002a 0x1ce0ff885480e3) (w 0x4425585330822 0x54002803500e2 0x442ef80fe80e3 0x2c408886be80fb)) (q (w 0x169c002807d03fe 0x4400a84ab0a66 0x1cc020807100b6 0x1429980350002) (w 0x5600a80110956 0x3fc0f280071069 0x10602185df0b6a 0x1cfa02dc0030ff1))) (q (q (w 0x24dc41c40718006 0x20d2039c5dd03fe 0x14cc03985371612 0x154c00840738822) (w 0x540dd85b5002a 0xbc400a407d8022 0xbc3f940838022 0xd462185ab112e)) (q (w 0x5400885dd000a 0x8fa017c07d0106 0x33d40f882db05be 0x77c0408113029a) (w 0xd4c02a80150ae2 0xd4248801104a2 0x44001891d000a 0x7cc1a2817a80ab)))))) (q (q (q (q (q (w 0x1642a284e309c2 0x4428785a70aa6 0x4402a8019002a 0x66017801100ae) (w 0x169c42781f90085 0x442d580ae80ab 0xbc1ba81f900fb 0x6600280350032)) (q (w 0x5402d855301fd 0x1450c402f8022 0xc14016884680b7 0x441828014805b) (w 0x20444b80328103 0x54016802f1886 0xc143f9402d8022 0x4400a802d0b56))) (q (q (w 0x3fa016c01900b6 0x15c4016883517ee 0xb600c8011002a 0x92c0898aad0035) (w 0xca4128855300b2 0x6e00880150ae2 0x442d380311079 0xdec016402f8512)) (q (w 0xb402d801b005e 0x1f448e401b8032 0x6400d85710652 0x5200cc011002a) (w 0x4400282c5049a 0xb62f486de8037 0x1c743f3812d0581 0x96c2d586170e7a)))) (q (q (q (w 0x7dc00382a9123a 0x14cc0018481005a 0xb1400880150bd2 0xe00c801b000a) (w 0x1400a80730069 0xe00180190022 0x213c021811b0a65 0x169c00c82c50006)) (q (w 0x104400280150022 0x1ff2001c005006a 0xcbc42c40058526 0x1600288688023) (w 0x212a00ac48506ad 0xedc41b40198022 0xc0c0f48c708037 0x334189402d8006))) (q (q (w 0x181c634402f8006 0x1cc420985910446 0xa14010815b04c6 0x1c1415482b5055a) (w 0x4fc0c48893092e 0x222c62187570006 0x4f43f8829d1016 0xe406685450b52)) (q (w 0x16b40178469004a 0xc175860f002a 0x8e416a80468043 0x4fc3f880211136) (w 0x195443a80391016 0x4f42d6888b005e 0x16c400185a905d6 0x7a010c0030a5e))))) (q (q (q (q (w 0xc42280318bba 0xec433b874c8067 0xf2c15a82ad0d86 0x54500854b0962) (w 0x62a021c13f08d2 0x15ac33680e50b36 0xc5c4d5870511f2 0x4fc16a84910552)) (q (w 0x13ec02185c90006 0x15142b884911116 0x9401981f905aa 0xc0184043805e) (w 0x222c6b4803c8063 0x1fc434982a90b5e 0x9401980310086 0x4fc4b140338006))) (q (q (w 0x1004011888b0122 0x94422889b0472 0xf60198491005e 0x10e42182d11079) (w 0x124402181f901e9 0x240a787ee8087 0xf42d380430b56 0xbc01284cf0066)) (q (w 0x19541624009806a 0xc72004c0030012 0x2bcc128806b0046 0x2440587f90b76) (w 0x14bc0128021006a 0x2600180cd0072 0x8600182bd1581 0x7ac33686b70179)))) (q (q (q (w 0x156408c402580fe 0xfc037831e805f 0xc016852e8067 0x116c04e80ce807b) (w 0x14416980ed0722 0x1e427c803b0066 0xc0c18085ad0402 0xc5c13f403b8006)) (q (w 0xc03381b70332 0x6dc0cd8316808f 0xfc019806f0612 0x11e0018301008e) (w 0x1adc0e381810381 0x4fc5f684b70446 0x156416a840108e6 0x215c3f8889b108a))) (q (q (w 0x11c0f781c31116 0xc0c004852f0076 0xbb401e85f3006a 0x14ba01dc0030956) (w 0x2cf4361403d8006 0x14622b852d0b3a 0x2442b84730eae 0xec3f886c90312)) (q (w 0x624013403b90ce 0x222c013c559005e 0x1ff202cc89b0b5a 0x202a02dc0030072) (w 0xee001803b0072 0xee01d80090099 0xd42da800117ed 0x79429780090b52)))))))) (q (q (q (q (q (q (q (w 0x104401a40018006 0x1be5fb85b480cf 0x1ce0048515037a 0x14bc00485f710a9) (w 0x17da03ec00300e6 0x1443aa407f8012 0x1ac444818908e6 0x429785a700fe)) (q (w 0xc01d807d00e6 0x2429780730a06 0x9fa028c0030076 0x12441688303079a) (w 0x14542da85a9006a 0x16a4424406b8006 0x20d400485d30046 0x14bc00485d300d6))) (q (q (w 0x144001800900ae 0x6240e040578076 0x6f402b406b85aa 0x17c467540578076) (w 0x12ac00485a90162 0xbb401d80510ae2 0x1ce0018057068e 0xd203ec5a90075)) (q (w 0x1cc3ef807d0046 0xec2d380570fd2 0xa9c42b403b80a2 0xec00488551096) (w 0x15e001828280a3 0x30a039c0030501 0xc064407d8006 0x20600182bc80ff)))) (q (q (q (w 0x183a041c00304f9 0xc4a240858006 0x226001894c810f 0x18ca049c0030c51) (w 0xc18b40958006 0x266001863c812f 0x191a04ec0030c81 0xc328409f8006)) (q (w 0x28e001866a8143 0x9fa052c0030b75 0xc34140a78006 0x2b6001868c8157) (w 0x1a4a030c00300c1 0xc08740af8006 0x2d600181768167 0x13e205bc0030199))) (q (q (w 0xc06340b98006 0x2f600186548177 0x54205fc00308ed 0xc18140c18006) (w 0xe600180388187 0x5c2062c00302f1 0xc00940c78006 0x7e001801e8027)) (q (w 0x70a064c0030601 0xc18440cb8006 0x33e001816c819b 0xd9206ac0030555) (w 0x262c01940038006 0x35e06180c90402 0xf4000802d1135 0x1f405a81e28003))))) (q (q (q (q (w 0x14c1998021042e 0x16a443a85e3044e 0x51421186fc8043 0x2b02016c5e30b52) (w 0x18fc33982f30552 0x1cc411b805d0372 0x21143ab8131005a 0xb5401088750bc6)) (q (w 0x104401a85a90312 0x401e803b00a2 0xe401a85a91016 0x226a000c0510822) (w 0x104400088650b52 0x1b4c01a400180a2 0x600080510822 0x8606181ef008d))) (q (q (w 0x1fc200bc0170115 0x43f287ef054e 0xec17f40018076 0x6443f680ea808f) (w 0x1bac38f857d0b6e 0x1564168802f0cda 0xbe11c82d500d6 0xee01d80470589)) (q (w 0x116c07680ab007d 0x122c2cc84ef069a 0x230c2ac89650baa 0x4f41374047931a) (w 0x3254028c731017e 0x32442280470dd6 0x42ac80c30b52 0x842d480d71116)))) (q (q (q (w 0x5542d4880b05aa 0xb72010c03b007a 0x11e16a88b305de 0x2112029c5a900b1) (w 0x15c402940598b4a 0x202a010c0210002 0x55401080538b52 0x99a010c03b007a)) (q (w 0x22e156806b8216 0x11bc215810d08bd 0x2d9a055c5b7093a 0x16d427280a70bbe) (w 0x2441a88570402 0x8403340a78186 0x42b8803b014e 0x15640158010814f))) (q (q (w 0x19c00485d30312 0x84000803b014e 0x240c384d4814f 0x2b205fc021016b) (w 0x2406180bf03ca 0x1afa056c0a706e2 0x13542088011005e 0xd42d3809b099e)) (q (w 0x8405380ad017e 0x600480010076 0x4600085a90fe1 0x2400880670fc1) (w 0x2d42d880018002 0x23a000c0010b56 0x52c0d2821303a6 0x2607e806911fe)))))) (q (q (q (q (q (w 0x75c151817d0175 0x404280a1022a 0xdac1f680088023 0x102c008803f01da) (w 0xe00180b7032a 0x52c2b684130391 0x25c04085bf0b82 0x2e541b980cd020a)) (q (w 0x21400a80b7001e 0x104c0a540098002 0x1cc1b980c1020a 0x240018b950c16) (w 0x2dc042847d002a 0x226c01e85ad0002 0x14141a54003806a 0x16c400188568013))) (q (q (w 0x2dbc02b400390ce 0x2dc15d80ed01d2 0x17c3ab400f8126 0x444087f1001e) (w 0x21d443388570006 0xe43385b11016 0x1f403f838f1731 0x403d80790202)) (q (w 0x31c2d68032801f 0x1ec07680e9027a 0x1334268400f801e 0xcc437184b31392) (w 0x193445589110cda 0x198433388b30c8a 0x1c144da84f7056a 0x125c0c485650ac6)))) (q (q (q (w 0x26542cc86c908e6 0x2c541a782591256 0xb5444088930136 0x125c21a800f0fe2) (w 0x4600088750eae 0x5c44584cb0fa1 0xab439886490012 0xbdc1bb874d0e96)) (q (w 0x1c3433b86691156 0x26c3ab80110e2a 0x1fc416a88811126 0x421a800f10ea) (w 0x262004c875027e 0x13c364400f8002 0x125c01e800f0552 0x17cc44d88750eae))) (q (q (w 0x272004c7f10012 0x12c450086b90552 0xb5409c849708e6 0x4440832b0fe2) (w 0xc00488450eae 0x219c2d8880b10ea 0xe01a85a90072 0x2202004c1890055)) (q (w 0x11a4042400f8002 0x4fc3ab80df09ea 0x215c001880b05aa 0xaea008c0030822) (w 0x1fc406a802181ce 0xc2088857010e 0x16fc042402b8022 0xbe0f385b500e6))))) (q (q (q (q (w 0x340408080791085 0x12c427a86b701a6 0xb5409f808508d2 0xc1444488090112) (w 0x19c2d38491007a 0xce001844d0056 0xcc26a830510a9 0xc226802b00ce)) (q (w 0x994182803c8067 0x2ca015c02b0066 0xce00080a3018e 0x301c258859d13d5) (w 0x15942b182b50152 0x62400489d10e0a 0x24a004c13f05aa 0x28c04a817d006e))) (q (q (w 0xc208802b010e 0xc20888570002 0x222400482648077 0x169c24889a1111e) (w 0x10c13240099886 0xf400485a70062 0x2601d802b0006 0xc640480a51019)) (q (w 0x1ba004c03b0012 0x113403388550a36 0x10c02a801a8087 0xec004844d00ce) (w 0xec01880030056 0x2dc01040098072 0x8600887f101aa 0x8c0d582571089)))) (q (q (q (w 0x42b8844d09d6 0x19b4224866e8057 0x222c04882f90eae 0x56c0be80290056) (w 0x2bc05180950552 0x3c2488c43016e 0x8400082390026 0x443f880091016)) (q (w 0xc20888570006 0x2dc168802e8023 0x169c40088791076 0x2dc01740218002) (w 0x62433c80708053 0x82015c5831006 0x169c24888790046 0xa401940218002))) (q (q (w 0x82017c011007a 0xc248803d0056 0xbc00885a70012 0xa6014804a8043) (w 0x169c01480231331 0xae00083ce8053 0xad40c2862d0599 0x2fac56e8b8b0e2a)) (q (w 0x40439e80d305b2 0xff4203871d00ea 0x11a400a811f0796 0x1fa411c813f088a) (w 0x2dc2d587d90fd6 0x310c00085a70922 0x8401e80290056 0x5600880090006))))))) (q (q (q (q (q (w 0x1b5c063861b166d 0x1e40c0870f036e 0x124416a82cf12ca 0x6c0f3884d0ff6) (w 0x4403385d30046 0x54001844d0012 0x25c2e440218002 0x65c12081cc8053)) (q (w 0xe342348c670052 0x1c8c35b80770962 0x5040f583ef069a 0x33c009804500da) (w 0x12440f380210fc2 0x2b0c42887fb09aa 0x6c42685710b4e 0x4403385d30046))) (q (q (w 0x54001844d0012 0x4c01240118002 0x174c00882d10fc2 0x19c3fd88511026) (w 0x240018491089a 0x11341628039002a 0x16a444040038006 0xeca004c00110ba)) (q (w 0x24226800f03fe 0x2600080031106 0x3140058827007d 0x178c0068063019a) (w 0x178c00683368017 0x4e00b86488023 0x9a42e0840f15b1 0x40200ac0970bc6)))) (q (q (q (w 0x71c0638083027a 0xf142c980cb013e 0xb0c13684bb0a92 0x25c10f80150702) (w 0x16a444d85e30016 0xae401b80568017 0x95409e80f301ee 0x34161826903c2)) (q (w 0x16a420e86fd06e2 0x12e41c2400d8bc6 0x107437e800d04da 0x116a006c5a90bc6) (w 0x56c1a6805701e6 0x16b44458a31174e 0x462d4829f0022 0x19bc459806b0025))) (q (q (w 0xbcc0af81650cda 0x184154820301a2 0x1294136826900c6 0x2114195805d0022) (w 0x1cc409a8237001a 0x16a4016889310ae 0xb5400180bd0bc6 0x226c2d887570fe2)) (q (w 0xc01e800b0b52 0x2601a8c430012 0x2402d803900a5 0xf400e80848013) (w 0x2e026844d0006 0xc584800d8012 0x342f4801f0023 0x1c05840138006))))) (q (q (q (q (w 0x4402c83e30002 0x2422680030026 0x16ac0064011801a 0x23400640118022) (w 0x104442a400d8006 0x260048011001a 0x1674023400d804e 0x8f464489310cda)) (q (w 0xd405c81450e62 0x4c416c85710006 0xd2008c0090ab2 0x443f840138d92) (w 0x1c41b40118026 0x19dc64440018002 0x1e64a823d0dee 0x242ac805900a2))) (q (q (w 0x22c27e40138006 0x19cc05586f1054a 0x32242b0855f0cde 0x144004823d000e) (w 0x310c00985d300b2 0xc00080bd001e 0x3436440078fe2 0x1c3f880030002)) (q (w 0x1943ab803d0022 0x342e9400182de 0x16a402440078fc2 0x60018001000a) (w 0x12ac1ff80bd0005 0x10442b40058006 0xc255841107fe 0x260028001089a)))) (q (q (w 0x140048411000d 0x7fc00c40058002 0x12ac20883ff0092 0xe00280010006) (w 0xc2d5800b0001 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h28 h44 h52 h58 h59 h62 h63 h64 h76 h79 h92 h108 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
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
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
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
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695528 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4071,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1112 85),Z2028,Z3327⟩,⟨⟨(R u14 Z262 14),(R Z4145 u60 60),(R u14 Z262 14),(R u14 Z262 14)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2367,Z3651⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1635,Z2677,Z3861⟩,⟨Z936,(R (R Z1844 u44 44) u52 52),(R (R Z2884 u52 52) u64 64),Z4001⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4088,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1180,Z2056,Z3454⟩,⟨Z401,(R u85 Z1475 85),(R u63 Z2401 63),Z3713⟩,⟨(R u14 Z687 14),(R u101 (R u65 Z1692 65) 101),Z2693,Z3905⟩,⟨Z972,(R u101 Z1895 101),(R u57 Z2927 57),Z4020⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4109,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1213,Z2161,Z3514⟩,⟨Z479,Z1539,(R Z2482 u108 108),Z3763⟩,⟨Z797,Z1754,(R Z2777 u62 62),(R Z3967 u79 79)⟩,⟨Z1027,(R u101 Z1936 101),Z3204,Z4037⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4127,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u57 Z1239 57),(R u101 Z2304 101),Z3574⟩,⟨Z532,(R u63 Z1572 63),(R (R Z2588 u113 113) u122 122),Z3816⟩,⟨Z897,Z1796,(R u63 Z2815 63),Z3984⟩,⟨(R u85 Z1069 85),(R u101 Z1987 101),Z3303,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4075,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1133 21),Z2042,Z3335⟩,⟨⟨Z309,Z4150,Z309,Z309⟩,Z1341,(R Z2379 u78 78),Z3656⟩,⟨(R u14 Z619 14),Z1648,Z2681,Z3880⟩,⟨Z945,(R Z1865 u108 108),Z2900,Z4006⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4095,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1189,(R u57 Z2067 57),Z3463⟩,⟨(R u1 Z408 1),Z1500,(R (R Z2434 u79 79) u127 127),Z3719⟩,⟨Z748,Z1724,Z2697,Z3910⟩,⟨Z988,(R u101 (R Z1904 u69 69) 101),(R u123 (R u121 Z3028 121) 123),Z4024⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4114,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1217,(R (R Z2168 u105 105) u122 122),Z3521⟩,⟨(R u76 Z499 76),(R Z1550 u78 78),(R Z2487 u108 108),Z3776⟩,⟨Z823,Z1761,Z2793,(R Z3971 u79 79)⟩,⟨(R Z1037 u92 92),(R u101 Z1941 101),(R (R Z3209 u122 122) u125 125),Z4041⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4131 u62 62),(R u76 Z176 76),(R u76 Z176 76)⟩,(R u57 Z1251 57),Z2329,Z3579⟩,⟨(R u76 Z542 76),(R (R Z1603 u79 79) u127 127),(R Z2593 u122 122),Z3825⟩,⟨Z903,Z1801,Z2838,Z3988⟩,⟨(R u21 Z1080 21),(R u101 Z1997 101),Z3307,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4080,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1154,Z2046,Z3351⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4155,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R (R Z1365 u28 28) u59 59),(R u63 Z2388 63),Z3665⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R Z1655 u92 92),Z2685,Z3884⟩,⟨Z957,(R Z1869 u108 108),Z2908,Z4010⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4099 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1195,(R u57 Z2080 57),Z3491⟩,⟨(R u65 Z443 65),Z1511,(R (R Z2458 u44 44) u64 64),Z3733⟩,⟨(R u14 Z780 14),Z1729,(R u37 (R u21 Z2716 21) 37),(R Z3915 u60 60)⟩,⟨Z1001,(R u37 Z1910 37),(R u123 (R u121 Z3041 121) 123),Z4028⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4118,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1223,(R (R Z2191 u44 44) u59 59),Z3545⟩,⟨(R Z510 u78 78),Z1558,(R (R Z2562 u52 52) u58 58),Z3783⟩,⟨(R u21 (R u1 Z842 1) 21),Z1771,Z2802,(R Z3975 u79 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),(R u63 Z3231 63),Z4045⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4136,(R u76 Z182 76),(R u76 Z182 76)⟩,(R Z1309 u28 28),Z2340,Z3616⟩,⟨(R Z564 u79 79),Z1620,(R (R Z2616 u52 52) u59 59),Z3829⟩,⟨Z923,Z1818,Z2859,Z3993⟩,⟨(R u21 Z1085 21),Z2016,(R Z3314 u127 127),(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4084,Z35,Z35⟩,(R u85 Z1166 85),Z2051,Z3410⟩,⟨⟨Z359,(R Z4159 u62 62),Z359,Z359⟩,(R u21 Z1449 21),(R u63 Z2394 63),Z3707⟩,⟨(R u14 Z678 14),(R u37 (R u1 Z1666 1) 37),Z2689,Z3898⟩,⟨Z968,(R u101 Z1890 101),(R u57 Z2923 57),(R Z4014 u62 62)⟩⟩,⟨⟨⟨Z88,Z4105,Z88,Z88⟩,Z1200,(R (R Z2140 u44 44) u58 58),Z3508⟩,⟨(R u14 Z466 14),Z1527,Z2465,Z3759⟩,⟨Z787,Z1749,(R u101 (R u85 Z2742 85) 101),(R Z3963 u79 79)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1932 101),(R u63 (R u57 Z3118 57) 63),(R Z4032 u62 62)⟩⟩,⟨⟨⟨Z153,(R Z4122 u62 62),Z153,Z153⟩,Z1229,(R Z2196 u59 59),Z3568⟩,⟨Z528,(R u63 Z1563 63),Z2579,Z3789⟩,⟨(R u85 (R u65 Z868 65) 85),Z1782,(R u63 Z2811 63),(R (R Z3979 u62 62) u79 79)⟩,⟨(R u85 Z1064 85),(R u37 Z1974 37),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4050⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4141,(R u76 Z187 76),(R u76 Z187 76)⟩,(R Z1313 u58 58),Z2356,Z3620⟩,⟨(R u76 Z602 76),(R Z1630 u64 64),(R Z2643 u113 113),Z3833⟩,⟨Z929,Z1831,Z2875,Z3997⟩,⟨(R u85 Z1107 85),Z2023,Z3319,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4072,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1129,Z2029,Z3328⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4146 u62 62),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2369,Z3652⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1640,Z2678,Z3866⟩,⟨Z941,Z1850,(R (R Z2885 u52 52) u64 64),Z4002⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4089,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1182,Z2057,Z3456⟩,⟨Z402,(R u85 Z1481 85),Z2409,Z3715⟩,⟨(R u14 Z694 14),(R u101 (R u65 Z1698 65) 101),Z2694,Z3907⟩,⟨Z979,(R u101 Z1896 101),(R u57 Z2928 57),Z4021⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4110,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1214,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3515⟩,⟨(R u76 Z488 76),Z1541,(R Z2483 u108 108),Z3764⟩,⟨(R u76 Z820 76),Z1755,(R Z2778 u62 62),(R Z3968 u79 79)⟩,⟨Z1031,(R u101 Z1937 101),(R (R Z3205 u122 122) u125 125),Z4038⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4128,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u57 Z1242 57),(R u101 Z2311 101),Z3575⟩,⟨(R Z533 u12 12),(R u63 Z1573 63),(R (R Z2589 u113 113) u122 122),Z3817⟩,⟨Z898,Z1798,(R u63 Z2823 63),Z3985⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1988 101),Z3304,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4076 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1142 21),Z2043,Z3337⟩,⟨⟨(R Z322 u5 5),(R Z4151 u60 60),(R Z322 u5 5),(R Z322 u5 5)⟩,Z1358,Z2382,Z3658⟩,⟨(R u14 Z621 14),Z1652,Z2682,Z3881⟩,⟨Z946,(R Z1866 u108 108),Z2905,Z4007⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4096,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1191,(R u57 Z2070 57),Z3465⟩,⟨Z429,Z1501,Z2435,Z3721⟩,⟨Z749,Z1726,Z2698,Z3911⟩,⟨Z989,Z1905,(R u123 (R u121 Z3029 121) 123),Z4025⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4115,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1219,(R (R Z2169 u108 108) u122 122),Z3524⟩,⟨(R u76 Z500 76),Z1553,(R u57 Z2490 57),Z3778⟩,⟨(R (R Z827 u78 78) u79 79),Z1763,Z2794,(R Z3972 u79 79)⟩,⟨(R Z1039 u92 92),Z1958,(R Z3210 u122 122),Z4042⟩⟩,⟨⟨⟨Z177,Z4133,Z177,Z177⟩,Z1288,Z2330,Z3591⟩,⟨(R u76 Z546 76),(R (R Z1605 u79 79) u127 127),Z2594,Z3826⟩,⟨Z906,Z1809,Z2839,Z3990⟩,⟨(R u21 Z1081 21),(R u101 Z1998 101),Z3308,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4081,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1156 85),Z2047,Z3385⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z4156 u60 60),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R (R Z1366 u28 28) u59 59),Z2389,Z3668⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R Z1657 u92 92),Z2686,Z3885⟩,⟨Z959,(R Z1870 u108 108),Z2909,(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4100 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1196,(R u57 Z2083 57),Z3500⟩,⟨(R (R Z455 u89 89) u105 105),(R u14 Z1512 14),(R Z2459 u64 64),Z3735⟩,⟨(R u14 Z781 14),Z1732,(R u37 (R u21 Z2719 21) 37),(R Z3916 u62 62)⟩,⟨(R Z1010 u28 28),(R u37 Z1911 37),(R u123 Z3083 123),Z4029⟩⟩,⟨⟨⟨Z139,Z4119,Z139,Z139⟩,Z1225,(R (R Z2193 u44 44) u59 59),Z3563⟩,⟨Z512,Z1559,(R (R Z2563 u52 52) u58 58),Z3784⟩,⟨(R u21 (R u1 Z847 1) 21),Z1773,Z2803,(R Z3976 u79 79)⟩,⟨(R u85 Z1060 85),(R u37 Z1969 37),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4046⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4137,(R u76 Z184 76),(R u76 Z184 76)⟩,(R (R Z1310 u28 28) u58 58),(R u14 Z2342 14),Z3617⟩,⟨(R u76 Z592 76),(R Z1627 u28 28),(R (R Z2618 u52 52) u59 59),Z3830⟩,⟨Z924,Z1819,Z2862,Z3994⟩,⟨(R u85 Z1103 85),Z2017,(R Z3315 u127 127),(R Z4063 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4085,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1168 85),Z2052,Z3424⟩,⟨⟨Z396,(R Z4162 u60 60),Z396,Z396⟩,(R u21 Z1456 21),Z2395,Z3708⟩,⟨(R u14 Z681 14),(R u37 (R u1 Z1672 1) 37),Z2690,Z3899⟩,⟨Z969,(R u101 Z1891 101),(R u57 Z2924 57),Z4017⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4106,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1201,(R (R Z2141 u44 44) u58 58),Z3509⟩,⟨(R u14 Z476 14),Z1530,Z2470,Z3760⟩,⟨(R u14 Z791 14),Z1750,Z2753,(R Z3964 u79 79)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1933 101),(R u57 Z3124 57),Z4034⟩⟩,⟨⟨⟨Z157,Z4124,Z157,Z157⟩,Z1230,(R (R Z2218 u105 105) u108 108),Z3569⟩,⟨Z529,(R u63 Z1566 63),Z2580,Z3791⟩,⟨Z883,Z1785,Z2812,Z3981⟩,⟨(R u85 Z1065 85),Z1983,(R u63 (R Z3237 u59 59) 63),Z4051⟩⟩,⟨⟨⟨Z190,Z4142,Z190,Z190⟩,(R (R Z1314 u28 28) u58 58),Z2358,Z3632⟩,⟨(R (R u76 Z612 76) u92 92),(R (R Z1631 u28 28) u64 64),Z2674,Z3835⟩,⟨Z930,(R (R Z1839 u44 44) u52 52),(R (R Z2880 u52 52) u64 64),Z3998⟩,⟨(R u85 Z1109 85),Z2024,Z3321,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4073,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1130 21),Z2030,Z3331⟩,⟨⟨Z305,Z4148,Z305,Z305⟩,(R (R Z1339 u89 89) u122 122),Z2372,Z3653⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1641,Z2679,Z3868⟩,⟨Z943,Z1851,Z2897,Z4003⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4090,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1187,Z2060,Z3458⟩,⟨Z404,(R u85 Z1487 85),Z2413,Z3716⟩,⟨(R u14 Z697 14),Z1712,Z2695,Z3908⟩,⟨Z984,(R u101 Z1898 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4022⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4111 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1215,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3517⟩,⟨(R u76 Z489 76),Z1544,(R Z2484 u108 108),Z3774⟩,⟨(R u76 Z821 76),Z1758,Z2790,(R Z3969 u79 79)⟩,⟨Z1034,(R u101 Z1938 101),(R (R Z3206 u122 122) u125 125),Z4039⟩⟩,⟨⟨⟨Z174,Z4129,Z174,Z174⟩,(R u57 Z1245 57),(R u101 Z2317 101),Z3577⟩,⟨(R Z534 u12 12),Z1580,(R (R Z2591 u113 113) u122 122),Z3820⟩,⟨Z899,Z1799,(R u63 Z2824 63),Z3986⟩,⟨(R u21 Z1077 21),(R u101 Z1995 101),Z3305,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4077 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1144 21),Z2044,Z3339⟩,⟨⟨Z332,(R Z4152 u62 62),Z332,Z332⟩,(R (R Z1363 u28 28) u59 59),(R u63 Z2385 63),Z3661⟩,⟨(R u14 Z622 14),(R Z1653 u92 92),Z2683,Z3882⟩,⟨Z954,Z1867,Z2906,Z4008⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4097 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1193,(R u57 Z2074 57),Z3467⟩,⟨(R u65 Z434 65),(R u14 Z1503 14),(R (R Z2456 u44 44) u64 64),Z3722⟩,⟨Z777,Z1727,Z2699,Z3913⟩,⟨Z992,(R u37 Z1907 37),(R u123 (R u121 Z3039 121) 123),Z4026⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4116,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1221,Z2170,Z3525⟩,⟨(R u76 Z501 76),Z1554,Z2511,Z3780⟩,⟨Z830,Z1765,Z2796,(R Z3973 u79 79)⟩,⟨(R Z1040 u92 92),(R u37 Z1959 37),(R u63 Z3226 63),Z4043⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4134,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1293,(R u14 Z2333 14),Z3614⟩,⟨(R u76 Z547 76),Z1606,Z2607,Z3827⟩,⟨Z920,Z1814,Z2842,Z3991⟩,⟨(R u21 Z1082 21),(R u101 Z1999 101),Z3309,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4082,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1157 85),Z2048,Z3403⟩,⟨⟨Z353,(R Z4157 u60 60),Z353,Z353⟩,(R Z1367 u59 59),(R u63 Z2390 63),Z3670⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R Z1658 u92 92),Z2687,Z3886⟩,⟨Z962,(R u37 (R Z1888 u5 5) 37),Z2910,(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4103,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1197,Z2117,Z3501⟩,⟨Z459,(R u14 Z1514 14),(R (R Z2460 u44 44) u64 64),Z3756⟩,⟨Z785,Z1734,(R u37 (R u21 Z2720 21) 37),(R Z3961 u79 79)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1912 37),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4030⟩⟩,⟨⟨⟨Z141,Z4120,Z141,Z141⟩,Z1226,(R (R Z2194 u44 44) u59 59),Z3564⟩,⟨Z524,(R u63 Z1560 63),(R (R Z2565 u52 52) u58 58),Z3786⟩,⟨(R u21 (R u1 Z849 1) 21),Z1774,Z2804,(R Z3977 u79 79)⟩,⟨(R u85 Z1061 85),(R u37 Z1970 37),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z4047 u60 60)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4138 u60 60),(R u76 Z185 76),(R u76 Z185 76)⟩,(R (R Z1311 u28 28) u58 58),(R u14 Z2344 14),Z3618⟩,⟨(R u76 Z593 76),(R (R Z1628 u28 28) u64 64),(R (R Z2619 u52 52) u59 59),Z3831⟩,⟨Z925,Z1822,Z2863,Z3995⟩,⟨(R u85 Z1105 85),Z2019,Z3317,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4086,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1169 85),Z2054,Z3451⟩,⟨⟨Z399,(R Z4163 u62 62),Z399,Z399⟩,(R u21 Z1462 21),(R u63 Z2398 63),Z3710⟩,⟨(R u14 Z683 14),(R u37 (R u1 Z1677 1) 37),Z2691,Z3902⟩,⟨Z970,(R u101 Z1892 101),(R u57 Z2925 57),Z4018⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4107,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1202,(R Z2142 u58 58),Z3510⟩,⟨(R u14 Z477 14),Z1533,Z2477,Z3761⟩,⟨(R u14 Z792 14),Z1752,Z2765,(R Z3965 u79 79)⟩,⟨Z1018,(R u101 Z1934 101),Z3199,Z4035⟩⟩,⟨⟨⟨Z160,Z4125,Z160,Z160⟩,Z1231,(R u37 Z2278 37),Z3570⟩,⟨Z530,(R u63 Z1569 63),Z2583,Z3792⟩,⟨Z894,Z1788,Z2813,Z3982⟩,⟨(R u85 Z1066 85),(R u101 Z1985 101),Z3301,Z4052⟩⟩,⟨⟨⟨(R u14 Z258 14),Z4143,(R u14 Z258 14),(R u14 Z258 14)⟩,Z1331,Z2361,Z3635⟩,⟨(R (R u76 Z613 76) u108 108),(R (R Z1632 u28 28) u64 64),Z2675,Z3841⟩,⟨Z932,(R (R Z1842 u44 44) u52 52),(R (R Z2881 u52 52) u64 64),Z3999⟩,⟨(R u85 Z1110 85),Z2025,Z3322,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4074,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1131 21),Z2031,Z3333⟩,⟨⟨Z308,Z4149,Z308,Z308⟩,(R (R Z1340 u92 92) u122 122),(R Z2377 u78 78),Z3654⟩,⟨Z618,Z1646,Z2680,Z3875⟩,⟨Z944,Z1860,Z2898,Z4004⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4092,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1188,Z2061,Z3460⟩,⟨Z405,(R (R Z1496 u89 89) u125 125),(R (R Z2432 u79 79) u127 127),Z3718⟩,⟨Z747,Z1723,Z2696,Z3909⟩,⟨Z985,(R u101 Z1901 101),(R u123 (R u121 Z3027 121) 123),Z4023⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4112 u62 62),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1216,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3519⟩,⟨Z495,(R Z1547 u78 78),(R Z2486 u108 108),Z3775⟩,⟨(R u76 Z822 76),Z1760,Z2792,(R Z3970 u79 79)⟩,⟨(R Z1036 u92 92),(R u101 Z1939 101),(R (R Z3207 u122 122) u125 125),Z4040⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4130 u60 60),(R u76 Z175 76),(R u76 Z175 76)⟩,(R u57 Z1248 57),(R (R Z2325 u105 105) u125 125),Z3578⟩,⟨(R u76 Z541 76),Z1584,(R (R Z2592 u113 113) u122 122),Z3821⟩,⟨Z901,Z1800,Z2829,Z3987⟩,⟨(R u21 Z1078 21),(R u101 Z1996 101),Z3306,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4079,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1145 21),Z2045,Z3341⟩,⟨⟨Z333,Z4154,Z333,Z333⟩,(R (R Z1364 u28 28) u59 59),Z2387,Z3663⟩,⟨(R u14 Z625 14),(R Z1654 u92 92),Z2684,Z3883⟩,⟨Z956,(R Z1868 u108 108),Z2907,Z4009⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4098 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1194,(R u57 Z2076 57),Z3488⟩,⟨(R u65 Z437 65),(R u14 Z1506 14),(R Z2457 u44 44),Z3724⟩,⟨(R u14 Z779 14),Z1728,(R u37 (R u21 Z2710 21) 37),Z3914⟩,⟨Z995,(R u37 Z1908 37),(R u123 (R u121 Z3040 121) 123),Z4027⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4117,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1222,Z2188,Z3540⟩,⟨Z505,(R u63 Z1557 63),Z2541,Z3782⟩,⟨(R u21 (R u1 Z836 1) 21),Z1770,Z2797,(R Z3974 u79 79)⟩,⟨(R Z1041 u92 92),(R u37 Z1960 37),(R u63 Z3227 63),Z4044⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4135,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1305,(R u14 Z2336 14),Z3615⟩,⟨(R u76 Z548 76),Z1608,(R (R Z2615 u52 52) u59 59),Z3828⟩,⟨Z922,Z1817,(R Z2858 u127 127),Z3992⟩,⟨(R u21 Z1083 21),Z2011,Z3310,Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4083,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1159 85),Z2049,Z3408⟩,⟨⟨Z358,(R Z4158 u62 62),Z358,Z358⟩,(R (R Z1388 u89 89) u92 92),(R u63 Z2392 63),Z3680⟩,⟨(R u14 Z677 14),Z1659,Z2688,(R Z3897 u79 79)⟩,⟨Z967,(R u101 Z1889 101),Z2911,(R Z4013 u62 62)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4104,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1199,(R (R Z2138 u44 44) u58 58),Z3505⟩,⟨(R u14 Z465 14),(R u14 Z1517 14),(R (R Z2461 u44 44) u64 64),Z3758⟩,⟨Z786,Z1735,(R u101 (R u85 Z2736 85) 101),(R Z3962 u79 79)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1913 37),(R u63 (R u57 Z3117 57) 63),(R Z4031 u60 60)⟩⟩,⟨⟨⟨Z151,(R Z4121 u60 60),Z151,Z151⟩,Z1227,(R (R Z2195 u44 44) u59 59),Z3566⟩,⟨Z525,(R u63 Z1562 63),(R (R Z2567 u52 52) u58 58),Z3787⟩,⟨(R u85 (R u65 Z862 65) 85),Z1775,Z2806,(R (R Z3978 u60 60) u79 79)⟩,⟨(R u85 Z1062 85),(R u37 Z1971 37),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z4048 u62 62)⟩⟩,⟨⟨⟨Z186,(R Z4139 u62 62),Z186,Z186⟩,(R (R Z1312 u28 28) u58 58),(R u14 Z2347 14),Z3619⟩,⟨(R u76 Z596 76),(R (R Z1629 u28 28) u64 64),(R Z2620 u59 59),Z3832⟩,⟨Z927,Z1825,Z2869,Z3996⟩,⟨(R u85 Z1106 85),Z2022,Z3318,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4087,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1170 85),Z2055,Z3452⟩,⟨⟨Z400,(R (R Z4165 u60 60) u62 62),Z400,Z400⟩,Z1470,(R u63 Z2399 63),Z3712⟩,⟨(R u14 Z684 14),(R u37 (R u1 Z1678 1) 37),Z2692,Z3904⟩,⟨Z971,(R u101 Z1894 101),(R u57 Z2926 57),Z4019⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4108,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1206,(R (R Z2143 u44 44) u58 58),Z3512⟩,⟨(R u14 Z478 14),Z1537,Z2481,Z3762⟩,⟨(R u14 Z793 14),Z1753,Z2766,(R Z3966 u79 79)⟩,⟨Z1019,(R u101 Z1935 101),Z3200,Z4036⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4126,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1232,Z2299,Z3572⟩,⟨Z531,(R u63 Z1571 63),Z2586,Z3810⟩,⟨Z896,Z1791,(R u63 Z2814 63),Z3983⟩,⟨(R u85 Z1068 85),(R u101 Z1986 101),Z3302,Z4053⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4144,(R u14 Z261 14),(R u14 Z261 14)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2366,Z3642⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z1634,Z2676,Z3854⟩,⟨Z934,(R (R Z1843 u44 44) u52 52),(R Z2882 u52 52),Z4000⟩,⟨(R u85 Z1111 85),Z2026,Z3325,Z4070⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
